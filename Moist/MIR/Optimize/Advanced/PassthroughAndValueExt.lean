import Moist.MIR.Optimize.Advanced.ValueAlgebra
import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra

namespace Moist.MIR.Advanced.PassthroughAndValueExt

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownData)
open Moist.MIR.Advanced.ValueAlgebra (knownWellFormedValue)
open Moist.MIR.Advanced.EqualArmsAlgebra (isDelay)

local notation "knownList" => Moist.MIR.Advanced.ByteListAlgebra.knownList

/-! # Pass `W2-M43`: Passthrough & Extended Value Algebra (`simplifyPassthroughValueExt`)

Bottom-up rewrites under dominating shape facts `Γ : List (VarId × Expr)` (clearing
shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambda arms), preserving
evaluation order, runtime errors (including `quantityOk` overflow and `Trace`
argument type checks), divergence, and `Trace` output order:

1. `UnionValue (.Var x) (.Var y)` when `x == y && knownWellFormedValue 64 Γ (.Var x)`
   ⟶ `.App (.App (.Builtin .ScaleValue) (.Lit (.Integer 2, .AtomicType .TypeInteger))) (.Var x)`.
2. Unforced equal-arms `ChooseList`:
   `.App (.App (.App sel xs) a) b` when
   `resolveHead 64 Γ sel == .Force (.Force (.Builtin .ChooseList))`,
   `!(isDelay a && isDelay b)`, `isPure a && isPure b`, `alphaEq a b`,
   `knownList 64 Γ xs`, `totalWithFacts 64 Γ xs`, and `semanticTraceFree xs`
   ⟶ `a`.
3. Unforced equal-arms `ChooseData`:
   `.App (.App (.App (.App (.App (.App sel d) c) m) l) i) b` when
   `resolveHead 64 Γ sel == .Force (.Builtin .ChooseData)`,
   `!(isDelay c && isDelay m && isDelay l && isDelay i && isDelay b)`,
   `[c, m, l, i, b].all isPure`, `[m, l, i, b].all (alphaEq c)`,
   `knownData 64 Γ d`, `totalWithFacts 64 Γ d`, and `semanticTraceFree d`
   ⟶ `c`.
4. `Force (.App (.App sel msg) (.Delay body))` when
   `resolveHead 64 Γ sel == .Force (.Builtin .Trace)` and
   `isPure body && semanticTraceFree body`
   ⟶ `.App (.App sel msg) body`.
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- Rule 1: `UnionValue (.Var x) (.Var y)` ⟶ `ScaleValue 2 (.Var x)`
    when `x == y && knownWellFormedValue 64 Γ (.Var x)`. -/
def unionSelfRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .UnionValue) (.Var x)) (.Var y) =>
    if x == y && knownWellFormedValue 64 environment (.Var x) then
      .App (.App (.Builtin .ScaleValue) (.Lit (.Integer 2, .AtomicType .TypeInteger))) (.Var x)
    else expression
  | _ => expression

/-- Rule 2: Unforced equal-arms `ChooseList`. -/
def chooseListUnforcedRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App sel xs) a) b =>
    if resolveHead 64 environment sel == .Force (.Force (.Builtin .ChooseList)) &&
        !(isDelay a && isDelay b) && isPure a && isPure b && alphaEq a b &&
        knownList 64 environment xs && totalWithFacts 64 environment xs &&
        semanticTraceFree xs then
      a
    else expression
  | _ => expression

/-- Rule 3: Unforced equal-arms `ChooseData`. -/
def chooseDataUnforcedRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.App (.App (.App (.App sel d) c) m) l) i) b =>
    if resolveHead 64 environment sel == .Force (.Builtin .ChooseData) &&
        !(isDelay c && isDelay m && isDelay l && isDelay i && isDelay b) &&
        [c, m, l, i, b].all isPure && [m, l, i, b].all (alphaEq c) &&
        knownData 64 environment d && totalWithFacts 64 environment d &&
        semanticTraceFree d then
      c
    else expression
  | _ => expression

/-- Combined local rewrites at `.App` nodes (Rules 1–3) under dominating `environment`. -/
def passthroughAppRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  chooseDataUnforcedRewrite environment
    (chooseListUnforcedRewrite environment
      (unionSelfRewrite environment expression))

/-- Rule 4: `Force (.App (.App sel msg) (.Delay body))` ⟶ `.App (.App sel msg) body`
    when `resolveHead 64 Γ sel == .Force (.Builtin .Trace)` and `isPure body && semanticTraceFree body`. -/
def passthroughForceRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Force (.App (.App sel msg) (.Delay body)) =>
    if resolveHead 64 environment sel == .Force (.Builtin .Trace) &&
        isPure body && semanticTraceFree body then
      .App (.App sel msg) body
    else expression
  | _ => expression

mutual
  /-- Bottom-up passthrough & extended Value simplification tracking dominating bindings,
      clearing shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambda arms. -/
  def passthroughValueWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := passthroughValueBindings environment bindings
      let body' := passthroughValueWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      .Lam binder (passthroughValueWalk (envCleared binder environment) body)
    | .Fix binder body =>
      .Fix binder (passthroughValueWalk (envCleared binder environment) body)
    | .App function argument =>
      passthroughAppRewrite environment
        (.App (passthroughValueWalk environment function)
          (passthroughValueWalk environment argument))
    | .Force body =>
      passthroughForceRewrite environment (.Force (passthroughValueWalk environment body))
    | .Delay body => .Delay (passthroughValueWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => passthroughValueWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (passthroughValueWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => passthroughValueWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`
      while clearing any shadowed earlier binding for `binder`. -/
  def passthroughValueBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := passthroughValueWalk available rhs
      let processed := passthroughValueBindings ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.PassthroughAndValueExt

namespace Moist.MIR.Advanced

/-- Pass `W2-M43`: Passthrough and extended Value simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyPassthroughValueExt (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (PassthroughAndValueExt.passthroughValueWalk [] unique)
  else unique

end Moist.MIR.Advanced
