import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Extended Boolean Simplification, Asymmetric Case-of-Case & Branch Fact Propagation (Pass 9)

1. Non-duplicating Boolean Case inversion / constant mapping:
   - `Case (Case b [Bool false, Bool true]) [f, t]` ⟶ `Case b [f, t]`
   - `Case (Case b [Bool true, Bool false]) [f, t]` ⟶ `Case b [t, f]` (no size guard)
   - `Case (Case b [Bool c, Bool c]) [f, t]` ⟶ `retainEvalTraceFreeBF base Γ b (if c then t else f)`
2. Asymmetric Boolean Case-of-Case (zero duplication of large branches):
   - `Case (Case c [Bool false, b]) [altF, altT]` (when `smallAlternative altF`)
     ⟶ `Case c [altF, Case b [altF, altT]]`
   - `Case (Case c [b, Bool true]) [altF, altT]` (when `smallAlternative altT`)
     ⟶ `Case c [Case b [altF, altT], altT]`
   - Symmetric forms `[b, Bool false]` and `[Bool true, b]`.
3. Integer & Equality Branch Fact Propagation:
   - `Case (Var x) alts` when `knownInteger 64 Γ (.Var x)`:
     propagate `(x, Lit (.Integer (Int.ofNat k), .AtomicType .TypeInteger))` into `alts[k]`
     (and fold integer ops / cases when `x` resolves to an integer literal).
   - `Case (EqualsInteger (Var x) (Lit k)) [neqAlt, eqAlt]` (and symmetric)
     when `knownInteger 64 Γ (.Var x)`:
     propagate `(x, Lit (.Integer k, .AtomicType .TypeInteger))` into `eqAlt`.
4. General Fieldless `Force (Case ...)` and `App (Case ...) (Var y)`:
   - `Force (Case s alts)` when `knownBoolean 64 Γ s || knownInteger 64 Γ s`
     and all alternatives are `.Delay _` or `.Error` (with at least one `.Delay _`)
     ⟶ `Case s bodies`.
   - `App (Case s alts) (Var y)` when `knownBoolean 64 Γ s || knownInteger 64 Γ s`,
     `!alts.isEmpty`, `alts.any isLamOrError`, and `!alts.all (· == .Error)`
     ⟶ `Case s (alts.map fun a => if a == .Error then .Error else .App a (.Var y))`.
-/

mutual
  /-- Conservative semantic trace-freedom check: accepts pure expressions and
      saturated/partial builtin applications other than `Trace` whose
      subexpressions are also trace-free, while rejecting unknown
      `App`/`Force`/`Fix` nodes. -/
  def bfSemanticTraceFree : Expr → Bool
    | .Error | .Var _ | .Lit _ | .Builtin _ | .Lam _ _ | .Delay _ => true
    | .Fix _ _ => false
    | .Constr _ fields => bfSemanticTraceFreeList fields
    | .Force (.Delay body) => bfSemanticTraceFree body
    | .Force body => isForceable body && bfSemanticTraceFree body
    | .Case scrutinee alternatives =>
      bfSemanticTraceFree scrutinee && bfSemanticTraceFreeList alternatives
    | .Let bindings body =>
      bfSemanticTraceFreeBinds bindings && bfSemanticTraceFree body
    | .App function argument =>
      match builtinProtocolAfterSuccess function with
      | some (builtin, remaining) =>
        builtin != .Trace && remaining.head == .argV &&
          bfSemanticTraceFree function && bfSemanticTraceFree argument
      | none => false
  termination_by e => sizeOf e

  def bfSemanticTraceFreeList : List Expr → Bool
    | [] => true
    | e :: rest => bfSemanticTraceFree e && bfSemanticTraceFreeList rest
  termination_by es => sizeOf es

  def bfSemanticTraceFreeBinds : List (VarId × Expr × Bool) → Bool
    | [] => true
    | (_, rhs, _) :: rest => bfSemanticTraceFree rhs && bfSemanticTraceFreeBinds rest
  termination_by bs => sizeOf bs
end

/-- Drop `expression` only when it is both total under facts and semantically
    trace-free; otherwise evaluate it in a `Let` first. -/
def bfRetainEvaluation (base : Nat) (environment : List (VarId × Expr))
    (expression result : Expr) : Expr :=
  if totalWithFacts 64 environment expression && bfSemanticTraceFree expression then result
  else
    let unused : VarId := {
      uid := max base (max (maxUidExpr expression) (maxUidExpr result) + 1)
      origin := .gen
      hint := "evaluated" }
    .Let [(unused, expression, false)] result

def delayOrErrorBody : Expr → Option Expr
  | .Delay body => some body
  | .Error => some .Error
  | _ => none

def isDelayExpr : Expr → Bool
  | .Delay _ => true
  | _ => false

def isLamOrError : Expr → Bool
  | .Lam _ _ | .Error => true
  | _ => false

def isIntFoldBuiltin : BuiltinFun → Bool
  | .AddInteger | .SubtractInteger | .MultiplyInteger | .DivideInteger
  | .QuotientInteger | .RemainderInteger | .ModInteger | .EqualsInteger
  | .LessThanInteger | .LessThanEqualsInteger => true
  | _ => false

def resolveIntLit (environment : List (VarId × Expr)) : Expr → Option Int
  | .Lit (.Integer k, .AtomicType .TypeInteger) => some k
  | .Var binder =>
    match resolveHead 64 environment (.Var binder) with
    | .Lit (.Integer k, .AtomicType .TypeInteger) => some k
    | _ => none
  | _ => none

def isSmallFoldConst : Const → Bool
  | .Integer value => decide (value.natAbs < 2 ^ 256)
  | .Bool _ => true
  | _ => false

def foldIntBinOp (environment : List (VarId × Expr)) (builtin : BuiltinFun)
    (left right : Expr) : Option Expr :=
  if isIntFoldBuiltin builtin then do
    let v1 ← resolveIntLit environment left
    let v2 ← resolveIntLit environment right
    let result ← Moist.CEK.evalBuiltinAgreed builtin [.VCon (.Integer v2), .VCon (.Integer v1)]
    if isSmallFoldConst result then some (.Lit (result, constType result)) else none
  else none

def matchEqualsIntVarLit : Expr → Option (VarId × Int)
  | .App (.App (.Builtin .EqualsInteger) (.Var binder)) (.Lit (.Integer value, .AtomicType .TypeInteger)) =>
    some (binder, value)
  | .App (.App (.Builtin .EqualsInteger) (.Lit (.Integer value, .AtomicType .TypeInteger))) (.Var binder) =>
    some (binder, value)
  | _ => none

def asBoolLit : Expr → Option Bool
  | .Lit (.Bool value, .AtomicType .TypeBool) => some value
  | _ => none

def rewriteCaseOfCaseBool (base : Nat) (environment : List (VarId × Expr))
    (inner i0 i1 altFalse altTrue : Expr) : Option Expr :=
  if knownBoolean 64 environment inner then
    match asBoolLit i0, asBoolLit i1 with
    | some c0, some c1 =>
      if c0 == false && c1 == true then some (.Case inner [altFalse, altTrue])
      else if c0 == true && c1 == false then some (.Case inner [altTrue, altFalse])
      else some (bfRetainEvaluation base environment inner (if c0 then altTrue else altFalse))
    | some false, none =>
      if smallAlternative altFalse then
        some (.Case inner [altFalse, .Case i1 [altFalse, altTrue]])
      else none
    | none, some true =>
      if smallAlternative altTrue then
        some (.Case inner [.Case i0 [altFalse, altTrue], altTrue])
      else none
    | none, some false =>
      if smallAlternative altFalse then
        some (.Case inner [.Case i0 [altFalse, altTrue], altFalse])
      else none
    | some true, none =>
      if smallAlternative altTrue then
        some (.Case inner [altTrue, .Case i1 [altFalse, altTrue]])
      else none
    | none, none => none
  else none

/-- Case-level rewrites for literal scrutinees, Boolean case tables, and
    asymmetric Boolean case-of-case. -/
def branchFactsCaseRewrite (base : Nat) (environment : List (VarId × Expr)) (result : Expr) : Expr :=
  match result with
  | .Case (.Lit (.Bool value, .AtomicType .TypeBool)) [whenFalse, whenTrue] =>
    if value then whenTrue else whenFalse
  | .Case (.Lit (.Integer value, .AtomicType .TypeInteger)) alternatives =>
    if value ≥ 0 then (alternatives[value.toNat]?).getD .Error else .Error
  | .Case (.Case inner [i0, i1]) [altFalse, altTrue] =>
    (rewriteCaseOfCaseBool base environment inner i0 i1 altFalse altTrue).getD result
  | _ => result

/-- Local rewrites applied bottom-up after children are simplified. -/
def branchFactsRewrite (base : Nat) (environment : List (VarId × Expr)) (result : Expr) : Expr :=
  let result := branchFactsCaseRewrite base environment result
  match result with
  | .App (.App (.Builtin builtin) left) right =>
    (foldIntBinOp environment builtin left right).getD result
  | .Force (.Case scrutinee alternatives) =>
    if (knownBoolean 64 environment scrutinee || knownInteger 64 environment scrutinee) &&
        alternatives.any isDelayExpr then
      match alternatives.mapM delayOrErrorBody with
      | some bodies => .Case scrutinee bodies
      | none => result
    else result
  | .App (.Case scrutinee alternatives) (.Var arg) =>
    if (knownBoolean 64 environment scrutinee || knownInteger 64 environment scrutinee) &&
        !alternatives.isEmpty && alternatives.any isLamOrError &&
        !alternatives.all (· == .Error) then
      .Case scrutinee
        (alternatives.map fun alt => if alt == .Error then .Error else .App alt (.Var arg))
    else result
  | _ => result

mutual
  def branchFactsWalk (base : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := branchFactsBindings base environment bindings
      let body' := branchFactsWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      if walkBinder base binder then
        let env' := environment.filter (fun entry => !(entry.1 == binder))
        .Lam binder (branchFactsWalk base env' body)
      else expression
    | .Fix binder body =>
      if walkBinder base binder then
        let env' := environment.filter (fun entry => !(entry.1 == binder))
        .Fix binder (branchFactsWalk base env' body)
      else expression
    | .App function argument =>
      branchFactsRewrite base environment
        (.App (branchFactsWalk base environment function)
          (branchFactsWalk base environment argument))
    | .Force body =>
      branchFactsRewrite base environment (.Force (branchFactsWalk base environment body))
    | .Delay body =>
      .Delay (branchFactsWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => branchFactsWalk base environment field)
    | .Case (.Var binder) [whenFalse, whenTrue] =>
      match resolveHead 64 environment (.Var binder) with
      | .Lit (.Integer value, .AtomicType .TypeInteger) =>
        if value == 0 then branchFactsWalk base environment whenFalse
        else if value == 1 then branchFactsWalk base environment whenTrue
        else .Error
      | .Lit (.Bool value, .AtomicType .TypeBool) =>
        if value then branchFactsWalk base environment whenTrue
        else branchFactsWalk base environment whenFalse
      | _ =>
        if knownInteger 64 environment (.Var binder) then
          let alts' := branchFactsIntAlts base environment binder 0 [whenFalse, whenTrue]
          branchFactsRewrite base environment (.Case (.Var binder) alts')
        else if knownBoolean 64 environment (.Var binder) then
          let whenFalse' := branchFactsWalk base
            ((binder, .Lit (.Bool false, .AtomicType .TypeBool)) :: environment) whenFalse
          let whenTrue' := branchFactsWalk base
            ((binder, .Lit (.Bool true, .AtomicType .TypeBool)) :: environment) whenTrue
          branchFactsRewrite base environment (.Case (.Var binder) [whenFalse', whenTrue'])
        else
          let alts' := branchFactsList base environment [whenFalse, whenTrue]
          branchFactsRewrite base environment (.Case (.Var binder) alts')
    | .Case (.Var binder) alternatives =>
      match resolveHead 64 environment (.Var binder) with
      | .Lit (.Integer value, .AtomicType .TypeInteger) =>
        if value ≥ 0 then
          match hget : alternatives[value.toNat]? with
          | some alt =>
            have _hmem : alt ∈ alternatives := List.mem_of_getElem? hget
            branchFactsWalk base environment alt
          | none => .Error
        else .Error
      | _ =>
        if knownInteger 64 environment (.Var binder) then
          let alts' := branchFactsIntAlts base environment binder 0 alternatives
          branchFactsRewrite base environment (.Case (.Var binder) alts')
        else
          let alts' := branchFactsList base environment alternatives
          branchFactsRewrite base environment (.Case (.Var binder) alts')
    | .Case scrutinee [neqAlt, eqAlt] =>
      match matchEqualsIntVarLit scrutinee with
      | some (binder, value) =>
        if knownInteger 64 environment (.Var binder) then
          let scrutinee' := branchFactsWalk base environment scrutinee
          let neqAlt' := branchFactsWalk base environment neqAlt
          let eqAlt' := branchFactsWalk base
            ((binder, .Lit (.Integer value, .AtomicType .TypeInteger)) :: environment) eqAlt
          branchFactsRewrite base environment (.Case scrutinee' [neqAlt', eqAlt'])
        else
          let scrutinee' := branchFactsWalk base environment scrutinee
          let neqAlt' := branchFactsWalk base environment neqAlt
          let eqAlt' := branchFactsWalk base environment eqAlt
          branchFactsRewrite base environment (.Case scrutinee' [neqAlt', eqAlt'])
      | none =>
        let scrutinee' := branchFactsWalk base environment scrutinee
        let neqAlt' := branchFactsWalk base environment neqAlt
        let eqAlt' := branchFactsWalk base environment eqAlt
        branchFactsRewrite base environment (.Case scrutinee' [neqAlt', eqAlt'])
    | .Case scrutinee alternatives =>
      let scrutinee' := branchFactsWalk base environment scrutinee
      let alts' := branchFactsList base environment alternatives
      branchFactsRewrite base environment (.Case scrutinee' alts')
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (simp only [exprSize, exprSizeList]; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  def branchFactsBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := branchFactsWalk base available rhs
      let available' := (binder, rhs') :: available.filter (fun entry => !(entry.1 == binder))
      let processed := branchFactsBindings base available' rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)

  def branchFactsList (base : Nat) (environment : List (VarId × Expr)) :
      List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have _hpos := exprSize_pos alt
      branchFactsWalk base environment alt :: branchFactsList base environment rest
  termination_by alts => exprSizeList alts + 1
  decreasing_by
    all_goals (simp only [exprSizeList]; omega)

  def branchFactsIntAlts (base : Nat) (environment : List (VarId × Expr)) (binder : VarId)
      (index : Nat) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have _hpos := exprSize_pos alt
      branchFactsWalk base
        ((binder, .Lit (.Integer (Int.ofNat index), .AtomicType .TypeInteger)) :: environment) alt ::
        branchFactsIntAlts base environment binder (index + 1) rest
  termination_by alts => exprSizeList alts + 1
  decreasing_by
    all_goals (simp only [exprSizeList]; omega)
end

/-- Extended Boolean simplification, asymmetric case-of-case, branch fact
    propagation, and fieldless `Force`/`App` distribution over `Case`. -/
def branchFacts (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (branchFactsWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
