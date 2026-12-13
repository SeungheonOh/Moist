import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

namespace RichBoolChoice

open Moist.Plutus.Term

/-! # Pass 25: Rich Boolean Choice Lowering & Simplification (`lowerRichBoolChoices`)

Recognizes expressions whose clean halting evaluations always produce a Boolean
constant (`knownBoolRich`) across:
- Boolean literals and `.Error` (vacuously Boolean)
- Environment-bound aliases
- Saturated Boolean-returning builtins (`booleanBuiltin`)
- Sequential `Let` bindings extending the dominating environment
- `Case` expressions where every alternative is `knownBoolRich`, as well as
  `Case` on `UnConstrData` pairs (`[Lam a (Lam b body)]`) and `knownList`
  lists (`[Lam h (Lam t body), nilAlt]`), clearing shadowed keys
- `Force (IfThenElse _ arg1 arg2)` / `Force (ChooseList _ arg1 arg2)` where both
  arms are `Delay` or `Delay`-bound variables whose bodies are `knownBoolRich`
- Fallback to `knownBoolean` (including recursive summaries in `knownBooleanResult`)

Rewrites bottom-up under dominating let-bindings:
1. `Force (IfThenElse cond arg1 arg2)` with `knownBoolRich cond`, pure arms, and
   at least one `Delay` / `Delay`-bound variable arm
   ⟶ `Case cond [unwrapForce arg2, unwrapForce arg1]`.
2. `Case cond [False, True]` with `knownBoolRich cond`
   ⟶ `cond` (preserving any error/trace in `cond`).
3. `Case cond [b, b]` with `isPure cond` and `knownBoolRich cond`
   ⟶ `Lit (.Bool b, .AtomicType .TypeBool)`.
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

/-- Remove facts for binders shadowed by a `Case` pattern telescope. -/
def envClearedFor (binders : List VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !binders.contains entry.1)

/-- Recognize expressions that, whenever they halt cleanly, produce a Boolean
    constant `.VCon (.Bool _)`. -/
def knownBoolRich : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    let core : Bool :=
      match expression with
      | .Lit (.Bool _, .AtomicType .TypeBool) | .Error => true
      | .Var binder =>
        (environment.find? (fun entry => entry.1 == binder)).any
          (fun entry => knownBoolRich fuel environment entry.2)
      | .App function _ =>
        let chooseDataOk :=
          match expression with
          | .App (.App (.App (.App (.App (.App sel _) c) m) l) i) b =>
            resolveHead fuel environment sel == .Force (.Builtin .ChooseData) &&
              [c, m, l, i, b].all (knownBoolRich fuel environment)
          | _ => false
        let ternarySelectOk :=
          match expression with
          | .App (.App (.App sel _) t) f =>
            (resolveHead fuel environment sel == .Force (.Builtin .IfThenElse) ||
              resolveHead fuel environment sel == .Force (.Force (.Builtin .ChooseList))) &&
              knownBoolRich fuel environment t && knownBoolRich fuel environment f
          | _ => false
        let binaryPassthroughOk :=
          match expression with
          | .App (.App sel _) b =>
            (resolveHead fuel environment sel == .Force (.Builtin .ChooseUnit) ||
              resolveHead fuel environment sel == .Force (.Builtin .Trace)) &&
              knownBoolRich fuel environment b
          | _ => false
        let builtinAppOk :=
          let head := resolveHead fuel environment function
          (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
            remaining.head == .argV && remaining.isFinal && booleanBuiltin builtin
        chooseDataOk || ternarySelectOk || binaryPassthroughOk || builtinAppOk
      | .Let [] body =>
        knownBoolRich fuel environment body
      | .Let ((binder, rhs, _) :: rest) body =>
        knownBoolRich fuel ((binder, rhs) :: environment) (.Let rest body)
      | .Case scrutinee alternatives =>
        if alternatives.isEmpty then false
        else if alternatives.all (knownBoolRich fuel environment) then true
        else if constructorPair fuel environment scrutinee && alternatives.length ≤ 1 then
          match alternatives with
          | [.Lam a (.Lam b body)] =>
            knownBoolRich fuel (envClearedFor [a, b] environment) body
          | _ => false
        else if knownList fuel environment scrutinee && alternatives.length == 2 then
          match alternatives with
          | [.Lam h (.Lam t body), nilAlt] =>
            knownBoolRich fuel (envClearedFor [h, t] environment) body &&
              knownBoolRich fuel environment nilAlt
          | _ => false
        else false
      | .Force (.App (.App (.App selector _) arg1) arg2) =>
        let sel := resolveHead fuel environment selector
        if sel == .Force (.Builtin .IfThenElse) ||
            sel == .Force (.Force (.Builtin .ChooseList)) then
          match resolveHead 64 environment arg1, resolveHead 64 environment arg2 with
          | .Delay d1, .Delay d2 =>
            knownBoolRich fuel environment d1 && knownBoolRich fuel environment d2
          | _, _ => false
        else false
      | _ => false
    core || knownBoolean (fuel + 1) environment expression

/-- Local rewrite at `.Force _` and `.Case _` nodes after simplifying children. -/
def richBoolRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Force (.App (.App (.App selector cond) arg1) arg2) =>
    if resolveHead 64 environment selector == .Force (.Builtin .IfThenElse) &&
        knownBoolRich 64 environment cond &&
        isPure arg1 && isPure arg2 &&
        (isDelayOrDelayVar environment arg1 || isDelayOrDelayVar environment arg2) then
      .Case cond [unwrapForce arg2, unwrapForce arg1]
    else expression
  | .Case cond [.Lit (.Bool false, .AtomicType .TypeBool), .Lit (.Bool true, .AtomicType .TypeBool)] =>
    if knownBoolRich 64 environment cond then cond else expression
  | .Case cond [.Lit (.Bool b, .AtomicType .TypeBool), .Lit (.Bool b', .AtomicType .TypeBool)] =>
    if b == b' && isPure cond && knownBoolRich 64 environment cond then
      .Lit (.Bool b, .AtomicType .TypeBool)
    else expression
  | _ => expression

set_option linter.unusedVariables false in
/-- Bottom-up walk carrying dominating let-binding facts. -/
def lowerRichBoolChoicesWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Force body =>
    let body' := lowerRichBoolChoicesWalk environment body
    richBoolRewrite environment (richBoolRewrite environment (.Force body'))
  | .Let [] body => lowerRichBoolChoicesWalk environment body
  | .Let ((binder, rhs, erased) :: rest) body =>
    let rhs' := lowerRichBoolChoicesWalk environment rhs
    .Let [(binder, rhs', erased)]
      (lowerRichBoolChoicesWalk ((binder, rhs') :: environment) (.Let rest body))
  | .Lam binder body => .Lam binder (lowerRichBoolChoicesWalk environment body)
  | .Fix binder body => .Fix binder (lowerRichBoolChoicesWalk environment body)
  | .App function argument =>
    .App (lowerRichBoolChoicesWalk environment function)
      (lowerRichBoolChoicesWalk environment argument)
  | .Delay body => .Delay (lowerRichBoolChoicesWalk environment body)
  | .Constr tag fields =>
    .Constr tag
      (fields.attach.map fun ⟨field, _⟩ => lowerRichBoolChoicesWalk environment field)
  | .Case scrutinee alternatives =>
    let scrutinee' := lowerRichBoolChoicesWalk environment scrutinee
    let alternatives' := alternatives.attach.map fun ⟨alternative, _⟩ =>
      lowerRichBoolChoicesWalk environment alternative
    richBoolRewrite environment (.Case scrutinee' alternatives')
  | .Var _ | .Lit _ | .Builtin _ | .Error => expression
termination_by exprSize expression
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos rhs; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

/-- Lower `IfThenElse` over rich Booleans and simplify identity/constant Boolean cases. -/
def lowerRichBoolChoices (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then lowerRichBoolChoicesWalk [] unique else unique

end RichBoolChoice

export RichBoolChoice (lowerRichBoolChoices)

end Moist.MIR.Advanced
