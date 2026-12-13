import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.BitwiseArrayValue

namespace Moist.MIR.Advanced.DelayForceDeep

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead knownBoolean exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (retainEvalTraceFree)
open Moist.MIR.Advanced.BitwiseArrayValue (knownUnit)

local notation "knownList" => Moist.MIR.Advanced.ByteListAlgebra.knownList

/-! # Pass W2-M33: Deep Delay / Force & Impure-Safe Unit Elimination (`simplifyDelayForceDeep`)

Lowers unforced delayed `IfThenElse` and `ChooseList` to `Case`, and eliminates
`ChooseUnit` and `Force (Case u [.Delay body])` even when `u` is impure/tracing
(retaining `u`'s evaluation and traces before `body` via `retainEvalTraceFree`):

1. Unforced delayed `IfThenElse`:
   `.App (.App (.App sel c) (.Delay t)) (.Delay f)` when
   `resolveHead 64 Γ sel == .Force (.Builtin .IfThenElse)` and `knownBoolean 64 Γ c`
   ⟶ `.Case c [.Delay f, .Delay t]`.
2. Unforced delayed `ChooseList`:
   `.App (.App (.App sel xs) (.Delay e)) (.Delay ne)` when
   `resolveHead 64 Γ sel == .Force (.Force (.Builtin .ChooseList))` and `knownList 64 Γ xs`
   ⟶ `.Case (.App (.Force (.Builtin .NullList)) xs) [.Delay ne, .Delay e]`.
3. Impure-safe `ChooseUnit`:
   `.App (.App sel u) body` when
   `resolveHead 64 Γ sel == .Force (.Builtin .ChooseUnit)` and `knownUnit 64 Γ u`
   (no purity requirement on `u`) ⟶ `retainEvalTraceFree base Γ u body`.
4. `Force (ChooseUnit u (Delay body))`:
   `.Force (.App (.App sel u) (.Delay body))` when
   `resolveHead 64 Γ sel == .Force (.Builtin .ChooseUnit)` and `knownUnit 64 Γ u`
   ⟶ `retainEvalTraceFree base Γ u body`.
5. `Force (Case u [.Delay body])`:
   `.Force (.Case u [.Delay body])` when `knownUnit 64 Γ u`
   ⟶ `retainEvalTraceFree base Γ u body`.
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- Rule 1: Unforced delayed `IfThenElse`. -/
def iteDelayRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App sel c) (.Delay t)) (.Delay f) =>
    if resolveHead 64 environment sel == .Force (.Builtin .IfThenElse) &&
        knownBoolean 64 environment c then
      .Case c [.Delay f, .Delay t]
    else expression
  | _ => expression

/-- Rule 2: Unforced delayed `ChooseList`. -/
def chooseListDelayRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App sel xs) (.Delay e)) (.Delay ne) =>
    if resolveHead 64 environment sel == .Force (.Force (.Builtin .ChooseList)) &&
        knownList 64 environment xs then
      .Case (.App (.Force (.Builtin .NullList)) xs) [.Delay ne, .Delay e]
    else expression
  | _ => expression

/-- Rule 3: Impure-safe `ChooseUnit` (no purity requirement on `u`). -/
def chooseUnitImpureRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  match expression with
  | .App (.App sel u) body =>
    if resolveHead 64 environment sel == .Force (.Builtin .ChooseUnit) &&
        knownUnit 64 environment u then
      retainEvalTraceFree base environment u body
    else expression
  | _ => expression

/-- Combined local rewrites at `.App` nodes (Rules 1–3) under dominating `environment`. -/
def delayForceAppRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  chooseUnitImpureRewrite base environment
    (chooseListDelayRewrite environment
      (iteDelayRewrite environment expression))

/-- Local rewrites at `.Force` nodes (Rules 4 & 5) under dominating `environment`. -/
def delayForceRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  match expression with
  | .Force (.App (.App sel u) (.Delay body)) =>
    if resolveHead 64 environment sel == .Force (.Builtin .ChooseUnit) &&
        knownUnit 64 environment u then
      retainEvalTraceFree base environment u body
    else expression
  | .Force (.Case u [.Delay body]) =>
    if knownUnit 64 environment u then
      retainEvalTraceFree base environment u body
    else expression
  | _ => expression

set_option linter.unusedVariables false in
mutual
  /-- Bottom-up deep delay/force simplification tracking dominating bindings,
      clearing shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambda arms. -/
  def delayForceDeepWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := delayForceDeepBindings base environment bindings
      let body' := delayForceDeepWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      .Lam binder (delayForceDeepWalk base (envCleared binder environment) body)
    | .Fix binder body =>
      .Fix binder (delayForceDeepWalk base (envCleared binder environment) body)
    | .App function argument =>
      delayForceAppRewrite base environment
        (.App (delayForceDeepWalk base environment function)
          (delayForceDeepWalk base environment argument))
    | .Force (.App (.App sel u) bodyExpr) =>
      let sel' := delayForceDeepWalk base environment sel
      let u' := delayForceDeepWalk base environment u
      let body' := delayForceDeepWalk base environment bodyExpr
      let fn' := delayForceAppRewrite base environment (.App sel' u')
      match fn', body' with
      | .App sel'' u'', .Delay innerBody =>
        if resolveHead 64 environment sel'' == .Force (.Builtin .ChooseUnit) &&
            knownUnit 64 environment u'' then
          retainEvalTraceFree base environment u'' innerBody
        else
          delayForceRewrite base environment
            (.Force (delayForceAppRewrite base environment (.App fn' body')))
      | _, _ =>
        delayForceRewrite base environment
          (.Force (delayForceAppRewrite base environment (.App fn' body')))
    | .Force body =>
      delayForceRewrite base environment (.Force (delayForceDeepWalk base environment body))
    | .Delay body => .Delay (delayForceDeepWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => delayForceDeepWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (delayForceDeepWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ =>
          delayForceDeepWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (subst_vars; simp only [exprSize]; omega)
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`
      while clearing any shadowed earlier binding for `binder`. -/
  def delayForceDeepBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := delayForceDeepWalk base available rhs
      let processed := delayForceDeepBindings base ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.DelayForceDeep

namespace Moist.MIR.Advanced

/-- Pass W2-M33: Deep delay/force and impure-safe `ChooseUnit` simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyDelayForceDeep (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (DelayForceDeep.delayForceDeepWalk (maxUidExpr unique + 1) [] unique)
  else unique

end Moist.MIR.Advanced
