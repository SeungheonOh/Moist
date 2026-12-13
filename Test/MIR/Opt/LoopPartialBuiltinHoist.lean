import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.LoopPartialBuiltinHoist
import Moist.MIR.Compile
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.LoopPartialBuiltinHoist

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework
open Moist.MIR.Advanced.LoopPartialBuiltinHoist

private def fVar := sourceVar 9900
private def nVar := sourceVar 9901
private def accVar := sourceVar 9902
private def xVar := sourceVar 9903

private def binApp (b : BuiltinFun) (x y : Expr) : Expr :=
  .App (.App (.Builtin b) x) y

private def lowerChecked (expression : Expr) : IO Term :=
  match lowerExpr expression with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def evalResult (expression : Expr) : IO String := do
  let term ← lowerChecked expression
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def checkPreserves (label : String) (expression : Expr) : IO Unit := do
  let before ← evalResult expression
  let after ← evalResult (hoistLoopPartialBuiltins expression)
  checkEq s!"{label}/eval" after before
  let beforeTraced ← Soundness.tracedObservation expression
  let afterTraced ← Soundness.tracedObservation (hoistLoopPartialBuiltins expression)
  check s!"{label}/trace" (beforeTraced == afterTraced)

mutual
  private def hasPartialApp (b : BuiltinFun) (c : Int) : Expr → Bool
    | .App (.Builtin b') (.Lit (.Integer c', _)) => b' == b && c' == c
    | .Lam _ body | .Fix _ body | .Force body | .Delay body => hasPartialApp b c body
    | .App fn arg => hasPartialApp b c fn || hasPartialApp b c arg
    | .Constr _ es => hasPartialAppList b c es
    | .Case s alts => hasPartialApp b c s || hasPartialAppList b c alts
    | .Let binds body => hasPartialAppBinds b c binds || hasPartialApp b c body
    | _ => false
  termination_by e => sizeOf e

  private def hasPartialAppList (b : BuiltinFun) (c : Int) : List Expr → Bool
    | [] => false
    | e :: es => hasPartialApp b c e || hasPartialAppList b c es
  termination_by es => sizeOf es

  private def hasPartialAppBinds (b : BuiltinFun) (c : Int) : List (VarId × Expr × Bool) → Bool
    | [] => false
    | (_, rhs, _) :: bs => hasPartialApp b c rhs || hasPartialAppBinds b c bs
  termination_by bs => sizeOf bs
  private def unwrapHoistedLets (n : Nat := 0) : Expr → Nat × Expr
    | .Let _ body => unwrapHoistedLets (n + 1) body
    | e => (n, e)
end

def tests : TestTree := suite "loop partial builtin hoist" do
  test "factorial_naive_canonicalizes_and_hoists_partial_builtins" do
    -- fix f n => if n <= 0 then 1 else n * f (n - 1)
    let fact :=
      .Fix fVar (.Lam nVar (.Case (binApp .LessThanEqualsInteger (.Var nVar) (intLit 0))
        [binApp .MultiplyInteger (.Var nVar)
           (.App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1))),
         intLit 1]))
    let out := hoistLoopPartialBuiltins (.App fact (intLit 6))
    check "transformed" (!alphaEq (.App fact (intLit 6)) out)
    match out with
    | .App inner _ =>
      match unwrapHoistedLets 0 inner with
      | (count, .Fix _ body) =>
        check "hoisted_count" (count >= 2)
        check "no_lessThanInteger_const_inside_fix" (!hasPartialApp .LessThanInteger 0 body)
        check "no_addInteger_neg1_inside_fix" (!hasPartialApp .AddInteger (-1) body)
      | _ => throw (IO.userError s!"Expected hoisted Let around Fix, got: {repr out}")
    | _ => throw (IO.userError s!"Expected App wrapped hoisted Fix, got: {repr out}")
    for n in [0, 1, 5, 7] do
      checkPreserves s!"fact/{n}" (.App fact (intLit n))

  test "fibonacci_naive_dedups_and_hoists_partial_builtins" do
    -- fix f n => if n <= 1 then n else f (n - 1) + f (n - 2)
    let fib :=
      .Fix fVar (.Lam nVar (.Case (binApp .LessThanEqualsInteger (.Var nVar) (intLit 1))
        [binApp .AddInteger
           (.App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1)))
           (.App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 2))),
         .Var nVar]))
    let out := hoistLoopPartialBuiltins (.App fib (intLit 8))
    match out with
    | .App inner _ =>
      match unwrapHoistedLets 0 inner with
      | (count, .Fix _ body) =>
        check "3_distinct_hoisted_partials" (count >= 3)
        check "no_add_neg1" (!hasPartialApp .AddInteger (-1) body)
        check "no_add_neg2" (!hasPartialApp .AddInteger (-2) body)
        check "no_lt_1" (!hasPartialApp .LessThanInteger 1 body)
      | _ => throw (IO.userError s!"Expected hoisted Let around Fix, got: {repr out}")
    | _ => throw (IO.userError s!"Expected App wrapped hoisted Fix, got: {repr out}")
    for n in [0, 1, 2, 7] do
      checkPreserves s!"fib/{n}" (.App fib (intLit n))

  test "preserves_effects_and_errors_in_non_int_and_impure_args" do
    let traceLoop :=
      .Fix fVar (.Lam nVar (.Lam accVar (.Case
        (binApp .LessThanInteger (.Var nVar) (intLit 1))
        [binApp .AddInteger (.Var accVar) (intLit 3),
         .App (.App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1)))
           (binApp .AddInteger (.Var accVar) (.Var nVar))])))
    checkPreserves "lt_swap_loop" (.App (.App traceLoop (intLit 4)) (intLit 0))
    let errInLoop :=
      .Fix fVar (.Lam xVar
        (binApp .EqualsInteger
          (.App (.App (.Force (.Builtin .Trace)) (.Lit (.String "boom", .AtomicType .TypeString))) .Error)
          (intLit 5)))
    checkPreserves "error_in_operand" (.App errInLoop (intLit 0))
    checkPreserves "non_fix_untouched" (binApp .SubtractInteger (intLit 10) (intLit 3))

end Test.MIR.Opt.LoopPartialBuiltinHoist
