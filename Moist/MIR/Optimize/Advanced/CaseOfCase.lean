import Moist.MIR.Optimize.Advanced.Records

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # General Case-of-Case for Known-Shape Scrutinees (Pass 10)

At `.Case (.Case s innerAlts) outerAlts`, pushes `outerAlts` into the branches
of the inner `Case` whenever the runtime field count of `s` is known for every
non-`.Error` inner alternative and the rewrite respects code-size and
variable-hygiene guards:

* **Known scrutinee shapes**:
  - `knownBoolean 64 Γ s` → `0` fields per alternative
  - `knownInteger 64 Γ s` → `0` fields per alternative
  - `knownList 64 Γ s` → `[2, 0]`, ONLY when `innerAlts.length ≤ 2`
    (matching `CaseMerge.lean` for C vs Lean CEK consistency)
  - `constructorPair 64 Γ s` → `[2]`, ONLY when `innerAlts.length ≤ 1`
  - `shapeOf recordFuel recordDepth Γ s` → `sh.atTag i` (`shapes.length` fields
    for `.fields shapes`, unreachable branches left unchanged, `.unknown`
    rejected unless the alternative is `.Error`)
* **Static resolution of constant/nullary inner branches**:
  When a `0`-field inner branch is a statically known constant or nullary
  constructor (`Bool`, `Unit`, empty `ConstList`, or `Constr tag []`) whose
  selected `outerAlts[idx]` is valid in both native and Lean CEK semantics,
  it resolves directly to `outerAlts[idx]` without duplicating the remaining
  `outerAlts` (flattening `&&`/`||`/`not` patterns).
* **Profitability guard**:
  `outerAlts.all smallAlternative` OR for every `j < outerAlts.length`, either
  `smallAlternative outerAlts[j]` or `outerAlts[j]` is referenced at most once
  across all `actions` (counting `.push` against every `j`, `.resolve idx _`
  against `idx == j`, and `.error`/`.keep` against none).
* **Exact arity & hygiene**:
  Every rewritten non-`.Error`, non-resolved alternative must peel exact `k`
  lambdas via `stripLams k alt = some (binders, body)` whose `binders` are
  disjoint from `freeVarsList outerAlts` and fresh for `outerAlts`
  (`freshInExprList binders.reverse outerAlts`).
-/

inductive ScrutineeKind where
  | boolean
  | integer
  | list
  | pair
  | shape (sh : Shape)

def classifyScrutinee (Γ : List (VarId × Expr)) (s : Expr) : ScrutineeKind :=
  if knownBoolean 64 Γ s then .boolean
  else if knownInteger 64 Γ s then .integer
  else if knownList 64 Γ s then .list
  else if constructorPair 64 Γ s then .pair
  else .shape (shapeOf recordFuel recordDepth Γ s)

mutual
  def freshInExpr (avoid : List VarId) : Expr → Bool
    | .Var _ | .Lit _ | .Builtin _ | .Error => true
    | .Lam x body | .Fix x body => (envLookupT avoid x).isNone && freshInExpr (x :: avoid) body
    | .App f a => freshInExpr avoid f && freshInExpr avoid a
    | .Force e | .Delay e => freshInExpr avoid e
    | .Constr _ es => freshInExprList avoid es
    | .Case s alts => freshInExpr avoid s && freshInExprList avoid alts
    | .Let bs body => freshInExprLet avoid bs body
  termination_by e => sizeOf e

  def freshInExprList (avoid : List VarId) : List Expr → Bool
    | [] => true
    | e :: es => freshInExpr avoid e && freshInExprList avoid es
  termination_by es => sizeOf es

  def freshInExprLet (avoid : List VarId) : List (VarId × Expr × Bool) → Expr → Bool
    | [], body => freshInExpr avoid body
    | (x, rhs, _) :: rest, body =>
      freshInExpr avoid rhs && (envLookupT avoid x).isNone && freshInExprLet (x :: avoid) rest body
  termination_by bs body => sizeOf bs + sizeOf body
end

/-- Statically resolve `Case alt outerAlts` when `alt` is a constant/nullary
    value with `0` fields and `outerAlts` matches its constructor count in both
    native and Lean CEK semantics. -/
def resolveConstOuterAlt (outerAlts : List Expr) : Expr → Option (Nat × Expr)
  | .Lit (.Bool b, .AtomicType .TypeBool) =>
    let idx := if b then 1 else 0
    if outerAlts.length ≤ 2 then (outerAlts[idx]?).map (idx, ·) else none
  | .Lit (.Unit, .AtomicType .TypeUnit) =>
    if outerAlts.length ≤ 1 then (outerAlts[0]?).map (0, ·) else none
  | .Lit (.ConstList _ [], .TypeOperator (.TypeList _)) =>
    if outerAlts.length == 2 then (outerAlts[1]?).map (1, ·) else none
  | .Constr tag [] =>
    (outerAlts[tag]?).map (tag, ·)
  | _ => none

inductive AltAction where
  | error
  | keep (alt : Expr)
  | resolve (outerIdx : Nat) (result : Expr)
  | push (binders : List VarId) (body : Expr) (facts : List (VarId × Expr))

def planAlt (Γ : List (VarId × Expr)) (s : Expr) (kind : ScrutineeKind)
    (outerAlts : List Expr) (tag : Nat) (alt : Expr) : Option AltAction :=
  if alt == .Error then some .error
  else
    match kind with
    | .boolean | .integer =>
      match resolveConstOuterAlt outerAlts alt with
      | some (j, res) => some (.resolve j res)
      | none => some (.push [] alt Γ)
    | .list =>
      if tag == 0 then
        match stripLams 2 alt with
        | some (binders, body) =>
          if binders.all (fun b => !(freeVarsList outerAlts).contains b) &&
              freshInExprList binders.reverse outerAlts then
            some (.push binders body Γ)
          else none
        | none => none
      else
        match resolveConstOuterAlt outerAlts alt with
        | some (j, res) => some (.resolve j res)
        | none => some (.push [] alt Γ)
    | .pair =>
      match stripLams 2 alt with
      | some (binders, body) =>
        if binders.all (fun b => !(freeVarsList outerAlts).contains b) &&
            freshInExprList binders.reverse outerAlts then
          some (.push binders body Γ)
        else none
      | none => none
    | .shape sh =>
      match sh.atTag tag with
      | .unreachable => some (.keep alt)
      | .unknown => none
      | .fields shapes =>
        if shapes.isEmpty then
          match resolveConstOuterAlt outerAlts alt with
          | some (j, res) => some (.resolve j res)
          | none => some (.push [] alt Γ)
        else
          match stripLams shapes.length alt with
          | some (binders, body) =>
            if binders.all (fun b => !(freeVarsList outerAlts).contains b) &&
                freshInExprList binders.reverse outerAlts then
              let Γ' := if 0 < shapes.length then alternativeFacts s tag binders ++ Γ else Γ
              some (.push binders body Γ')
            else none
          | none => none

def planAlts (Γ : List (VarId × Expr)) (s : Expr) (kind : ScrutineeKind)
    (outerAlts : List Expr) : Nat → List Expr → Option (List AltAction)
  | _, [] => some []
  | tag, alt :: rest => do
    let action ← planAlt Γ s kind outerAlts tag alt
    let restActions ← planAlts Γ s kind outerAlts (tag + 1) rest
    some (action :: restActions)

def actionUsesOuterAlt (j : Nat) : AltAction → Bool
  | .push _ _ _ => true
  | .resolve idx _ => idx == j
  | .error | .keep _ => false

def profitableActions (outerAlts : List Expr) (actions : List AltAction) : Bool :=
  outerAlts.all smallAlternative ||
    (List.range outerAlts.length).all fun j =>
      smallAlternative (outerAlts.getD j .Error) ||
        (actions.filter (actionUsesOuterAlt j)).length ≤ 1

def tryPlanCaseOfCase (Γ : List (VarId × Expr)) (s : Expr) (innerAlts outerAlts : List Expr) :
    Option (List AltAction) := do
  let kind := classifyScrutinee Γ s
  let lengthOk := match kind with
    | .list => innerAlts.length ≤ 2
    | .pair => innerAlts.length ≤ 1
    | _ => true
  if !lengthOk then none
  else
    let actions ← planAlts Γ s kind outerAlts 0 innerAlts
    if profitableActions outerAlts actions then some actions else none

def pushOuterCase (fuel : Nat) (Γ : List (VarId × Expr)) (expr : Expr)
    (outerAlts : List Expr) : Expr :=
  match fuel with
  | 0 => .Case expr outerAlts
  | fuel' + 1 =>
    match expr with
    | .Case s innerAlts =>
      match tryPlanCaseOfCase Γ s innerAlts outerAlts with
      | some actions =>
        .Case s (actions.map fun action =>
          match action with
          | .error => .Error
          | .keep alt => alt
          | .resolve _ res => res
          | .push binders body Γ' =>
            lambdas binders (pushOuterCase fuel' Γ' body outerAlts))
      | none => .Case expr outerAlts
    | _ => .Case expr outerAlts

set_option linter.unusedVariables false in
mutual
  def caseOfCaseWalk (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body => .Lam binder (caseOfCaseWalk Γ body)
    | .Fix binder body => .Fix binder (caseOfCaseWalk Γ body)
    | .App function argument =>
      .App (caseOfCaseWalk Γ function) (caseOfCaseWalk Γ argument)
    | .Force body => .Force (caseOfCaseWalk Γ body)
    | .Delay body => .Delay (caseOfCaseWalk Γ body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => caseOfCaseWalk Γ field)
    | .Let bindings body =>
      let (bindings', Γ') := caseOfCaseBinds Γ bindings
      .Let bindings' (caseOfCaseWalk Γ' body)
    | .Case scrutinee alternatives =>
      let scrutinee' := caseOfCaseWalk Γ scrutinee
      let shape := shapeOf recordFuel recordDepth Γ scrutinee
      let alternatives' := caseOfCaseAlts Γ scrutinee shape 0 alternatives
      pushOuterCase 32 Γ scrutinee' alternatives'
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)

  def caseOfCaseBinds (Γ : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], Γ)
    | (binder, rhs, erased) :: rest =>
      let rhs' := caseOfCaseWalk Γ rhs
      let (rest', Γ') := caseOfCaseBinds ((binder, rhs') :: Γ) rest
      ((binder, rhs', erased) :: rest', Γ')
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)

  def caseOfCaseAlts (Γ : List (VarId × Expr)) (scrutinee : Expr) (shape : Shape) (tag : Nat)
      (alternatives : List Expr) : List Expr :=
    match alternatives with
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      caseOfCaseAlt Γ scrutinee shape tag alt ::
        caseOfCaseAlts Γ scrutinee shape (tag + 1) rest
  termination_by (exprSizeList alternatives, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def caseOfCaseAlt (Γ : List (VarId × Expr)) (scrutinee : Expr) (shape : Shape)
      (tag : Nat) (alternative : Expr) : Expr :=
    match shape.atTag tag with
    | .fields shapes =>
      match hstrip : stripLams shapes.length alternative with
      | some (binders, body) =>
        if hpos : 0 < shapes.length then
          lambdas binders (caseOfCaseWalk (alternativeFacts scrutinee tag binders ++ Γ) body)
        else
          caseOfCaseWalk Γ alternative
      | none => caseOfCaseWalk Γ alternative
    | _ => caseOfCaseWalk Γ alternative
  termination_by (exprSize alternative, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left
         have := (stripLams_size _ _ _ _ hstrip).2
         omega)
      | exact Prod.Lex.right _ (by omega)
end

/-- Core Case-of-Case walk without initial binder freshening.
    Protected by explicit `freeVarsList` and `freshInExprList` capture guards. -/
def caseOfCaseCore (expression : Expr) : Expr :=
  caseOfCaseWalk [] expression

/-- Pass 10: General Case-of-Case for known-shape scrutinees.
    Establishes unique lexical binders and skips the rewrite if not well-scoped. -/
def caseOfCase (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then uniqueOptimizationBinders (caseOfCaseWalk [] unique) else unique

end Moist.MIR.Advanced
