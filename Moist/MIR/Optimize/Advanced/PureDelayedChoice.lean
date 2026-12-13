import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

/-! # Pass 22: Lowering Pure & Var-Bound Delayed Choices (`lowerPureDelayedChoices`)

When `CSE` deduplicates a `Delay` shared across two branches (e.g. `NestedLists`
sharing `let d = delay (recurse ...)` across `chooseList`, `ifThenElse`, or
`case`), the selector receives a `.Var d` instead of a literal `.Delay _`.
Because `.Var d` and `.Delay _` are pure, forcing the selected arm can be
lowered directly to `Case`:

1. `Force (ChooseList scrut emptyArg nonemptyArg)` where both arms are pure
   and at least one arm is a `Delay` or resolves to a `Delay` in `environment`
   ⟶ `Case (NullList scrut) [unwrapForce nonemptyArg, unwrapForce emptyArg]`.
2. `Force (IfThenElse cond thenArg elseArg)` where `cond` is a known Boolean,
   both arms are pure, and at least one arm is a `Delay` or resolves to a `Delay`
   ⟶ `Case cond [unwrapForce elseArg, unwrapForce thenArg]`.
3. `Force (Case scrut alts)` where `scrut` is a known Boolean or known Integer
   (0-field constant cases), `alts` is non-empty, some arm is/resolves to a
   `Delay`, and every arm is `.Error`, a `Delay` / `Delay`-bound var, or pure
   ⟶ `Case scrut (alts.map fun a => if a == .Error then .Error else unwrapForce a)`.
-/

/-- Strip one outer `.Delay` when present, otherwise wrap in `.Force`. -/
def unwrapForce : Expr → Expr
  | .Delay body => body
  | other => .Force other

/-- Check whether `expression` is a literal `.Delay _` or resolves through
    dominating let-bindings in `environment` to a `.Delay _`. -/
def isDelayOrDelayVar (environment : List (VarId × Expr)) (expression : Expr) : Bool :=
  match resolveHead 64 environment expression with
  | .Delay _ => true
  | _ => false

/-- Check whether `expression` is an atomic value (`.Var _` or `.Lit _`), so
    re-referencing it at a use site cannot duplicate or reorder effects. -/
def isAtomicScrut : Expr → Bool
  | .Var _ | .Lit _ => true
  | _ => false

/-- Local rewrite at `.Force _` nodes after simplifying children. -/
def pureDelayedRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Force (.App (.App fn arg1) arg2) =>
    match fn with
    | .App selector scrut =>
      if resolveHead 64 environment selector == .Force (.Force (.Builtin .ChooseList)) &&
          isPure arg1 && isPure arg2 &&
          (isDelayOrDelayVar environment arg1 || isDelayOrDelayVar environment arg2) then
        .Case (.App (.Force (.Builtin .NullList)) scrut) [unwrapForce arg2, unwrapForce arg1]
      else if resolveHead 64 environment selector == .Force (.Builtin .IfThenElse) &&
          knownBoolean 64 environment scrut &&
          isPure arg1 && isPure arg2 &&
          (isDelayOrDelayVar environment arg1 || isDelayOrDelayVar environment arg2) then
        .Case scrut [unwrapForce arg2, unwrapForce arg1]
      else expression
    | .Var _ =>
      match resolveHead 64 environment fn with
      | .App selector scrut =>
        if isAtomicScrut scrut && isPure arg1 && isPure arg2 &&
            (isDelayOrDelayVar environment arg1 || isDelayOrDelayVar environment arg2) then
          if selector == .Force (.Force (.Builtin .ChooseList)) then
            .Case (.App (.Force (.Builtin .NullList)) scrut) [unwrapForce arg2, unwrapForce arg1]
          else if selector == .Force (.Builtin .IfThenElse) &&
              knownBoolean 64 environment scrut then
            .Case scrut [unwrapForce arg2, unwrapForce arg1]
          else expression
        else expression
      | _ => expression
    | _ => expression
  | .Force (.Case scrut alts) =>
    if (knownBoolean 64 environment scrut || knownInteger 64 environment scrut) &&
        !alts.isEmpty && alts.any (isDelayOrDelayVar environment) &&
        alts.all (fun a => a == .Error || isDelayOrDelayVar environment a || isPure a) then
      .Case scrut (alts.map fun a => if a == .Error then .Error else unwrapForce a)
    else expression
  | _ => expression

set_option linter.unusedVariables false in
def lowerPureDelayedChoicesWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Force body =>
    pureDelayedRewrite environment (.Force (lowerPureDelayedChoicesWalk environment body))
  | .Let [] body => lowerPureDelayedChoicesWalk environment body
  | .Let ((binder, rhs, erased) :: rest) body =>
    let rhs' := lowerPureDelayedChoicesWalk environment rhs
    .Let [(binder, rhs', erased)]
      (lowerPureDelayedChoicesWalk ((binder, rhs') :: environment) (.Let rest body))
  | .Lam binder body => .Lam binder (lowerPureDelayedChoicesWalk environment body)
  | .Fix binder body => .Fix binder (lowerPureDelayedChoicesWalk environment body)
  | .App function argument =>
    .App (lowerPureDelayedChoicesWalk environment function)
      (lowerPureDelayedChoicesWalk environment argument)
  | .Delay body => .Delay (lowerPureDelayedChoicesWalk environment body)
  | .Constr tag fields =>
    .Constr tag
      (fields.attach.map fun ⟨field, _⟩ => lowerPureDelayedChoicesWalk environment field)
  | .Case scrutinee alternatives =>
    .Case (lowerPureDelayedChoicesWalk environment scrutinee)
      (alternatives.attach.map fun ⟨alternative, _⟩ =>
        lowerPureDelayedChoicesWalk environment alternative)
  | .Var _ | .Lit _ | .Builtin _ | .Error => expression
termination_by exprSize expression
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos rhs; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

def lowerPureDelayedChoices (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then lowerPureDelayedChoicesWalk [] unique else unique

end Moist.MIR.Advanced
