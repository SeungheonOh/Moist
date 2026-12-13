import Moist.MIR.Optimize.Purity
import Moist.MIR.Optimize.Advanced.Traversal
import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced

open Moist.Plutus.Term
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)

/-! # Error Propagation (`propagateErrors`)

Bottom-up local optimization pass (`errorPropRoot`) that propagates strict
`.Error` values through surrounding constructs when all preceding evaluated
sub-expressions are pure and trace-free:

1. `.Force .Error` ⟶ `.Error`
2. `.App .Error _` ⟶ `.Error`
3. `.App fn .Error` when `isPure fn && semanticTraceFree fn` ⟶ `.Error`
4. `.Constr _ fields` when `hasErrorAfterPurePrefix fields`
   (a prefix of `isPure && semanticTraceFree` expressions followed by `.Error`) ⟶ `.Error`
5. `.Let bindings body`:
   - if `bindings` has a prefix of `isPure` bindings followed by `(_, .Error, _)` ⟶ `.Error`
   - if `body == .Error` and `bindings.all (fun b => isPure b.2.1)` ⟶ `.Error`

Note: `.Case .Error _ ⟶ .Error` is intentionally NOT included here because
`constCaseReduce` already performs it.
-/

/-- `true` when `fields` starts with zero or more pure, trace-free expressions
    followed immediately by `.Error`. -/
def hasErrorAfterPurePrefix : List Expr → Bool
  | [] => false
  | .Error :: _ => true
  | field :: rest => isPure field && semanticTraceFree field && hasErrorAfterPurePrefix rest

/-- `true` when `bindings` starts with zero or more `isPure` bindings
    followed immediately by a binding whose RHS is `.Error`. -/
def hasErrorAfterPureBindPrefix : List (VarId × Expr × Bool) → Bool
  | [] => false
  | (_, .Error, _) :: _ => true
  | (_, rhs, _) :: rest => isPure rhs && hasErrorAfterPureBindPrefix rest

/-- Single-node error-propagation rewrite for `rewriteBottomUp`. -/
def errorPropRoot (expression : Expr) : Expr :=
  match expression with
  | .Force .Error => .Error
  | .App .Error _ => .Error
  | .App fn .Error =>
    if isPure fn && semanticTraceFree fn then .Error else expression
  | .Constr _ fields =>
    if hasErrorAfterPurePrefix fields then .Error else expression
  | .Let bindings body =>
    if hasErrorAfterPureBindPrefix bindings ||
        (body == .Error && bindings.all (fun b => isPure b.2.1)) then
      .Error
    else
      expression
  | _ => expression

/-- Bottom-up error-propagation pass (`W2-M12`). -/
def propagateErrors (expression : Expr) : Expr :=
  rewriteBottomUp errorPropRoot (exprSize expression) expression

end Moist.MIR.Advanced
