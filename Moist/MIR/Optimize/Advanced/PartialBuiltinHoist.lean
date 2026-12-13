import Moist.MIR.Optimize.Purity
import Moist.MIR.Optimize.Safety
import Moist.MIR.Optimize.Advanced.Shapes
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.ANF

namespace Moist.MIR.Advanced.PartialBuiltinHoist

open Moist.Plutus.Term
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)

/-! # Pass W2-M31: Partial Builtin Let Hoisting (`hoistPartialBuiltinLets`)

Hoists `.Let` bindings out of the argument position of partial builtin
applications whose function head is non-builtin and guaranteed to evaluate
cleanly (without error, divergence, or traces) to a `VBuiltin` closure
expecting `.argV`:

```
App fn (Let bs arg)  ⟶  wrapLet bs (App fn arg)
```

when `!(fn matches .Builtin _)`, `(isTotalPartialBuiltin 64 Γ fn).any (·.head == .argV)`,
and `bs.all (fun b => !(freeVars fn).contains b.1)` (iterated cleanly over
nested `.Let`s). Entry runs `uniqueOptimizationBinders` + `wellScoped`, and
shadowed entries are cleared from `Γ` on every binder (`Lam`, `Fix`, `Let`,
and `Case` lambda arms). -/

/-- Clear a single shadowed binder from the dominating fact environment `Γ`. -/
def envCleared (binder : VarId) (Γ : List (VarId × Expr)) : List (VarId × Expr) :=
  Γ.filter (fun entry => !(entry.1 == binder))

/-- Checks whether `fn` is a total, trace-free partial builtin under dominating
    `Γ`, returning the remaining `ExpectedArgs` on success (or `none` if
    saturated, impure, fallible, tracing, or unknown). -/
def isTotalPartialBuiltin : Nat → List (VarId × Expr) → Expr → Option Moist.CEK.ExpectedArgs
  | 0, _, _ => none
  | fuel + 1, Γ, fn =>
    match fn with
    | .Builtin b => some (Moist.CEK.expectedArgs b)
    | .Var x =>
      (Γ.find? (fun entry => entry.1 == x)).bind fun entry =>
        isTotalPartialBuiltin fuel Γ entry.2
    | .Force inner =>
      match isTotalPartialBuiltin fuel Γ inner with
      | some rem =>
        if rem.head == .argQ then rem.tail else none
      | none => none
    | .App f a =>
      match isTotalPartialBuiltin fuel Γ f with
      | some rem =>
        if rem.head == .argV && (isPure a || (totalWithFacts 64 Γ a && semanticTraceFree a)) then
          rem.tail
        else none
      | none => none
    | _ => none

/-- Whether `fn` is a bare `.Builtin _` node (handled by `LetNormalize`). -/
def isBuiltinNode : Expr → Bool
  | .Builtin _ => true
  | _ => false

/-- Iteratively hoist `.Let` bindings out of `.App fn arg` once `fn` is
    verified to be a non-builtin total partial builtin expecting `.argV`. -/
def hoistAppInner (fn arg : Expr) : Expr :=
  match arg with
  | .Let bs arg' =>
    if bs.all (fun b => !(freeVars fn).contains b.1) then
      wrapLet bs (hoistAppInner fn arg')
    else
      .App fn (.Let bs arg')
  | _ => .App fn arg
termination_by sizeOf arg

/-- Local rewrite at `.App fn arg`: hoists `.Let` bindings out of `arg` when
    `fn` is not a bare `.Builtin`, `isTotalPartialBuiltin 64 Γ fn` expects
    `.argV`, and `fn` does not mention the hoisted binders free. -/
def hoistPartialBuiltinApp (Γ : List (VarId × Expr)) (fn arg : Expr) : Expr :=
  if !isBuiltinNode fn && (isTotalPartialBuiltin 64 Γ fn).any (·.head == .argV) then
    hoistAppInner fn arg
  else
    .App fn arg

mutual
  /-- Bottom-up partial builtin let hoisting tracking dominating bindings `Γ`
      and clearing shadowed binders on every binder (`Lam`, `Fix`, `Let`, and
      `Case` lambda arms). -/
  def partialBuiltinWalk (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := partialBuiltinBindings Γ bindings
      let body' := partialBuiltinWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (partialBuiltinWalk (envCleared binder Γ) body)
    | .Fix binder body => .Fix binder (partialBuiltinWalk (envCleared binder Γ) body)
    | .App function argument =>
      hoistPartialBuiltinApp Γ
        (partialBuiltinWalk Γ function)
        (partialBuiltinWalk Γ argument)
    | .Force body => .Force (partialBuiltinWalk Γ body)
    | .Delay body => .Delay (partialBuiltinWalk Γ body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => partialBuiltinWalk Γ field)
    | .Case scrutinee alternatives =>
      .Case (partialBuiltinWalk Γ scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => partialBuiltinWalk Γ alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`
      while clearing any shadowed earlier binding for `binder`. -/
  def partialBuiltinBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := partialBuiltinWalk available rhs
      let processed := partialBuiltinBindings ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.PartialBuiltinHoist

namespace Moist.MIR.Advanced

/-- Pass `W2-M31` (`PartialBuiltinHoist`): hoist `.Let` bindings out of
    arguments of non-builtin total partial builtin applications under
    dominating shape facts. Freshens binders first (`uniqueOptimizationBinders`)
    and checks `wellScoped` before traversing. -/
def hoistPartialBuiltinLets (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    PartialBuiltinHoist.partialBuiltinWalk [] unique
  else
    unique

end Moist.MIR.Advanced
