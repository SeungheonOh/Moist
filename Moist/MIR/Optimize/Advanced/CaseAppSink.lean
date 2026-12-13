import Moist.MIR.Optimize.Advanced.Records
import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra

namespace Moist.MIR.Advanced.CaseAppSink

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead knownBoolean knownInteger constructorPair
  shapeOf recordFuel recordDepth stripLams stripLams_size lambdas alternativeFacts
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)

/-! # Pass W2-M14: Case Application & Force Sinking (`sinkCaseApps`)

Sinks outer `.App` and `.Force` eliminators into `Case` alternatives under
dominating shape facts `Γ` (after `uniqueOptimizationBinders` + `wellScoped`):

1. **`.App (.Case scrut alts) arg`**:
   When `(knownUnit 64 Γ scrut && alts.length ≤ 1) ||
         (knownBoolean 64 Γ scrut && alts.length ≤ 2) ||
         knownInteger 64 Γ scrut`,
   `!alts.isEmpty`, `alts.any isLamOrError`, `!alts.all (· == .Error)`, AND:
   - either `alts.countP (· != .Error) ≤ 1` (zero duplication — any `arg`),
   - or `!(arg matches .Var _) && isPure arg && semanticTraceFree arg &&
         exprSize arg ≤ 8 && bindersAvoidList (freeVars arg) alts`
   ⟶ `.Case scrut (alts.map fun a => if a == .Error then .Error else .App a arg)`.

2. **`.Force (.Case scrut alts)`**:
   When `!alts.isEmpty`, `alts.any (· != .Error)`, and every non-`.Error` alt at
   index `tag` peels `k` leading lambdas (`stripLams k alt = some (ps, .Delay body)`)
   matching the exact field count `k` of `scrut` at `tag` under:
   - `knownUnit 64 Γ scrut` (`alts.length ≤ 1`, `k = 0`),
   - `knownList 64 Γ scrut` (`alts.length ≤ 2`, `k = [2, 0]`),
   - `constructorPair 64 Γ scrut` (`alts.length ≤ 1`, `k = 2`), or
   - `shapeOf recordFuel recordDepth Γ scrut` (`sh.atTag tag = .fields shapes`, `k = shapes.length`)
   ⟶ `.Case scrut alts'` (removing the `.Delay` under `lambdas ps`).
-/

/-- Remove shadowed entries for `binder` from `Γ`. -/
def envCleared (binder : VarId) (Γ : List (VarId × Expr)) : List (VarId × Expr) :=
  Γ.filter fun entry => !(entry.1 == binder)

/-- Check if an alternative is a `.Lam` or `.Error`. -/
def isLamOrError : Expr → Bool
  | .Lam _ _ | .Error => true
  | _ => false

/-- Check if an expression is a `.Var`. -/
def isVarExpr : Expr → Bool
  | .Var _ => true
  | _ => false

mutual
  /-- Conservative check that no binder inside `expression` occurs in `fv`. -/
  def bindersAvoid (fv : VarSet) : Expr → Bool
    | .Var _ | .Lit _ | .Builtin _ | .Error => true
    | .Lam y b | .Fix y b => !fv.contains y && bindersAvoid fv b
    | .App f a => bindersAvoid fv f && bindersAvoid fv a
    | .Force e | .Delay e => bindersAvoid fv e
    | .Constr _ es => bindersAvoidList fv es
    | .Case s alts => bindersAvoid fv s && bindersAvoidList fv alts
    | .Let bs body => bindersAvoidBinds fv bs && bindersAvoid fv body
  termination_by e => sizeOf e

  def bindersAvoidList (fv : VarSet) : List Expr → Bool
    | [] => true
    | e :: rest => bindersAvoid fv e && bindersAvoidList fv rest
  termination_by es => sizeOf es

  def bindersAvoidBinds (fv : VarSet) : List (VarId × Expr × Bool) → Bool
    | [] => true
    | (y, rhs, _) :: rest => !fv.contains y && bindersAvoid fv rhs && bindersAvoidBinds fv rest
  termination_by bs => sizeOf bs
end

/-- Rule 1: Sink `.App (.Case scrut alts) arg` into non-`.Error` alternatives of
    zero-field scrutinees (`knownUnit`, `knownBoolean`, `knownInteger`). -/
def appCaseRewrite (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.Case scrut alts) arg =>
    let scrutOk :=
      (EqualArmsAlgebra.knownUnit 64 Γ scrut && alts.length ≤ 1) ||
      (knownBoolean 64 Γ scrut && alts.length ≤ 2) ||
      knownInteger 64 Γ scrut
    let altsOk := !alts.isEmpty && alts.any isLamOrError && !alts.all (· == .Error)
    let argOk :=
      (alts.countP (· != .Error) ≤ 1) ||
      (!isVarExpr arg && isPure arg && ByteListAlgebra.semanticTraceFree arg &&
        exprSize arg ≤ 8 && bindersAvoidList (freeVars arg) alts)
    if scrutOk && altsOk && argOk then
      .Case scrut (alts.map fun a => if a == .Error then .Error else .App a arg)
    else
      expression
  | _ => expression

/-- Scrutinee classification for Rule 2 (`.Force (.Case scrut alts)`). -/
inductive ForceCaseKind where
  | unit
  | list
  | pair
  | shape (sh : Shape)

/-- Classify the scrutinee of `.Force (.Case scrut alts)`. -/
def classifyForceScrutinee (Γ : List (VarId × Expr)) (scrut : Expr) : ForceCaseKind :=
  if EqualArmsAlgebra.knownUnit 64 Γ scrut then .unit
  else if ByteListAlgebra.knownList 64 Γ scrut then .list
  else if constructorPair 64 Γ scrut then .pair
  else .shape (shapeOf recordFuel recordDepth Γ scrut)

/-- Exact field count expected at constructor `tag` for `kind`. -/
def fieldCountOf (kind : ForceCaseKind) (tag : Nat) : Option Nat :=
  match kind with
  | .unit => some 0
  | .list => some (if tag == 0 then 2 else 0)
  | .pair => some 2
  | .shape sh =>
    match sh.atTag tag with
    | .fields shapes => some shapes.length
    | _ => none

/-- Unwrap `.Delay` under `k` leading lambdas of a non-`.Error` alternative. -/
def unwrapForcedAlt (kind : ForceCaseKind) (tag : Nat) (alt : Expr) : Option Expr :=
  if alt == .Error then some .Error
  else
    match fieldCountOf kind tag with
    | some k =>
      match stripLams k alt with
      | some (ps, .Delay body) => some (lambdas ps body)
      | _ => none
    | none => none

/-- Unwrap all alternatives of `.Force (.Case scrut alts)` starting at `tag`. -/
def unwrapForcedAlts (kind : ForceCaseKind) : Nat → List Expr → Option (List Expr)
  | _, [] => some []
  | tag, alt :: rest => do
    let alt' ← unwrapForcedAlt kind tag alt
    let rest' ← unwrapForcedAlts kind (tag + 1) rest
    some (alt' :: rest')

/-- Rule 2: Sink `.Force (.Case scrut alts)` into alternatives matching exact
    field arity and wrapping `.Delay body` under their field lambdas. -/
def forceCaseRewrite (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Force (.Case scrut alts) =>
    if alts.isEmpty || !alts.any (· != .Error) then
      expression
    else
      let kind := classifyForceScrutinee Γ scrut
      let lengthOk : Bool := match kind with
        | .unit | .pair => decide (alts.length ≤ 1)
        | .list => decide (alts.length ≤ 2)
        | .shape _ => true
      if lengthOk then
        match unwrapForcedAlts kind 0 alts with
        | some alts' => .Case scrut alts'
        | none => expression
      else
        expression
  | _ => expression

set_option linter.unusedVariables false in
mutual
  /-- Bottom-up walk sinking `.App` and `.Force` into `Case` alternatives under
      dominating shape facts `Γ`. -/
  def caseAppSinkWalk (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (caseAppSinkWalk (envCleared binder Γ) body)
    | .Fix binder body =>
      .Fix binder (caseAppSinkWalk (envCleared binder Γ) body)
    | .App function argument =>
      appCaseRewrite Γ
        (.App (caseAppSinkWalk Γ function) (caseAppSinkWalk Γ argument))
    | .Force body =>
      forceCaseRewrite Γ (.Force (caseAppSinkWalk Γ body))
    | .Delay body => .Delay (caseAppSinkWalk Γ body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => caseAppSinkWalk Γ field)
    | .Let bindings body =>
      let (bindings', Γ') := caseAppSinkBinds Γ bindings
      .Let bindings' (caseAppSinkWalk Γ' body)
    | .Case scrutinee alternatives =>
      let scrutinee' := caseAppSinkWalk Γ scrutinee
      let shape := shapeOf recordFuel recordDepth Γ scrutinee
      let alternatives' := caseAppSinkAlts Γ scrutinee shape 0 alternatives
      .Case scrutinee' alternatives'
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)

  def caseAppSinkBinds (Γ : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], Γ)
    | (binder, rhs, erased) :: rest =>
      let rhs' := caseAppSinkWalk Γ rhs
      let (rest', Γ') := caseAppSinkBinds ((binder, rhs') :: envCleared binder Γ) rest
      ((binder, rhs', erased) :: rest', Γ')
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)

  def caseAppSinkAlts (Γ : List (VarId × Expr)) (scrutinee : Expr) (shape : Shape) (tag : Nat)
      (alternatives : List Expr) : List Expr :=
    match alternatives with
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      caseAppSinkAlt Γ scrutinee shape tag alt ::
        caseAppSinkAlts Γ scrutinee shape (tag + 1) rest
  termination_by (exprSizeList alternatives, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def caseAppSinkAlt (Γ : List (VarId × Expr)) (scrutinee : Expr) (shape : Shape)
      (tag : Nat) (alternative : Expr) : Expr :=
    match shape.atTag tag with
    | .fields shapes =>
      match hstrip : stripLams shapes.length alternative with
      | some (binders, body) =>
        if 0 < shapes.length then
          lambdas binders (caseAppSinkWalk (alternativeFacts scrutinee tag binders ++ Γ) body)
        else
          caseAppSinkWalk Γ alternative
      | none => caseAppSinkWalk Γ alternative
    | _ => caseAppSinkWalk Γ alternative
  termination_by (exprSize alternative, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left
         have := (stripLams_size _ _ _ _ hstrip).2
         omega)
      | exact Prod.Lex.right _ (by omega)
end

end Moist.MIR.Advanced.CaseAppSink

namespace Moist.MIR.Advanced

/-- Core Case-Application & Force Sinking walk without initial binder freshening.
    Protected by explicit `envCleared` shadowing and `bindersAvoidList` capture guards. -/
def sinkCaseAppsCore (expression : Expr) : Expr :=
  CaseAppSink.caseAppSinkWalk [] expression

/-- Pass W2-M14: Case Application & Force Sinking (`sinkCaseApps`).
    Establishes unique lexical binders and skips the rewrite if not well-scoped. -/
def sinkCaseApps (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (CaseAppSink.caseAppSinkWalk [] unique)
  else unique

end Moist.MIR.Advanced
