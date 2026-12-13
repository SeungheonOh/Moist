import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.RecursionPeeling
import Moist.MIR.FromUPLC
import Moist.Plutus.DecidableEq
import Moist.Plutus.Eval

namespace Test.MIR.Opt.RecursionPeeling

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.RecursionPeeling
open Moist.Plutus.Term Test.MIR Test.Framework

private local instance testSemVariant : Moist.CEK.SemVariant := .E

private def recur : VarId := sourceVar 1
private def counter : VarId := sourceVar 2
private def ignored : VarId := sourceVar 3
private def captured : VarId := sourceVar 4
private def acc : VarId := sourceVar 5

private def traceExpr (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def minusOne : Expr :=
  .App (.App (.Builtin .SubtractInteger) (.Var counter)) (intLit 1)

private def countdownExpr (step : Expr) : Expr :=
  .Fix recur (.Lam counter
    (.Case (.App (.App (.Builtin .LessThanEqualsInteger) (.Var counter)) (intLit 0))
      [step, intLit 0]))

private def lower (expression : Expr) : IO Term :=
  IO.ofExcept (lowerExpr expression)

private def callInt (worker : Term) (argument : Int) : Term :=
  .Apply worker (.Constant (.Integer argument, .AtomicType .TypeInteger))

private def stepMessages : Moist.CEK.State → List String
  | .ret (.funV (.VBuiltin .Trace [.VCon (.String message)] remaining) :: _) _ =>
    if remaining.head == .argV && remaining.isFinal then [message] else []
  | .ret (.applyArg _ :: _) (.VBuiltin .Trace [.VCon (.String message)] remaining) =>
    if remaining.head == .argV && remaining.isFinal then [message] else []
  | _ => []

private def tracedSteps : Nat → Moist.CEK.State → List String → Except String (String × List String)
  | 0, _, _ => .error "Trace observation exceeded its step limit"
  | fuel + 1, state, messages =>
    match state with
    | .halt value => .ok (Moist.Plutus.Pretty.prettyTerm (Moist.CEK.readbackValue value), messages)
    | .error => .ok ("failure", messages)
    | _ => tracedSteps fuel (Moist.CEK.step state) (messages ++ stepMessages state)

private def tracedTermObservation (term : Term) : IO (String × List String) := do
  match tracedSteps 20000 (.compute [] .nil term) [] with
  | .ok result => pure result
  | .error message => throw (IO.userError message)

private def observeNative (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable
    | .openTermEvaluated =>
      throw (IO.userError s!"Invalid native observation: {kind}: {message}")
    | _ => return "failure"

private def compareTermRuns (label : String) (baseline candidate : Term) : IO Unit := do
  let before ← tracedTermObservation baseline
  let after ← tracedTermObservation candidate
  checkEq s!"{label}/cek-result" after.1 before.1
  checkEq s!"{label}/cek-trace" after.2 before.2
  let liftedBefore ← Soundness.tracedObservation (liftUPLC baseline)
  let liftedAfter ← Soundness.tracedObservation (liftUPLC candidate)
  checkEq s!"{label}/soundness-tracedObservation" liftedAfter liftedBefore
  let nativeBefore ← observeNative baseline
  let nativeAfter ← observeNative candidate
  checkEq s!"{label}/native" nativeAfter nativeBefore

mutual
  private def hasLamVarRedex : Term → Bool
    | .Apply (.Lam _ _) (.Var _) => true
    | .Lam _ body | .Force body | .Delay body => hasLamVarRedex body
    | .Apply f a => hasLamVarRedex f || hasLamVarRedex a
    | .Constr _ fs => hasLamVarRedexList fs
    | .Case s bs => hasLamVarRedex s || hasLamVarRedexList bs
    | _ => false
  termination_by t => sizeOf t

  private def hasLamVarRedexList : List Term → Bool
    | [] => false
    | t :: ts => hasLamVarRedex t || hasLamVarRedexList ts
  termination_by ts => sizeOf ts
end

def tests : TestTree := suite "recursion peeling" do
  test "0/1/2/3 step peeling on guarded recursive Z-combinator worker" do
    let mirWorker := countdownExpr (.App (.Var recur) (traceExpr "step" minusOne))
    let baseline ← lower mirWorker
    let p0 := peelRecursion 0 baseline
    let p1 := peelRecursion 1 baseline
    let p2 := peelRecursion 2 baseline
    let p3 := peelRecursion 3 baseline
    check "0 steps is the identity" (decide (p0 = baseline))
    check "1 step changes baseline" (decide (p1 ≠ baseline))
    check "2 steps differs from 1 step" (decide (p2 ≠ p1))
    check "3 steps differs from 2 steps" (decide (p3 ≠ p2))
    check "peeled terms stay closed at 0"
      (Moist.Verified.closedAt 0 p1 && Moist.Verified.closedAt 0 p2 && Moist.Verified.closedAt 0 p3)
    for (depth, candidate) in [(0, p0), (1, p1), (2, p2), (3, p3)] do
      for input in [-2, 0, 1, 2, 3, 5] do
        compareTermRuns s!"depth={depth}/n={input}" (callInt baseline input) (callInt candidate input)
        let mirExpected ← Soundness.tracedObservation (.App mirWorker (intLit input))
        let termActual ← tracedTermObservation (callInt candidate input)
        checkEq s!"depth={depth}/n={input}/mir-trace" termActual mirExpected
      let malformed := Term.Constant (.Bool true, .AtomicType .TypeBool)
      compareTermRuns s!"depth={depth}/malformed" (.Apply baseline malformed) (.Apply candidate malformed)

  test "contractArgument contracts bound variable arguments and checks guards" do
    -- Unit checks on contractArgument
    let lamBody := Term.Apply (.Builtin .AddInteger) (.Var 1)
    check "contracts valid bound var within scope"
      (decide (contractArgument 2 (.Lam 0 lamBody) (.Var 2) = .Apply (.Builtin .AddInteger) (.Var 2)))
    check "rejects index > scope"
      (decide (contractArgument 1 (.Lam 0 lamBody) (.Var 2) = .Apply (.Lam 0 lamBody) (.Var 2)))
    check "rejects index = 0"
      (decide (contractArgument 2 (.Lam 0 lamBody) (.Var 0) = .Apply (.Lam 0 lamBody) (.Var 0)))
    check "rejects non-closed body"
      (decide (contractArgument 2 (.Lam 0 (.Var 5)) (.Var 1) = .Apply (.Lam 0 (.Var 5)) (.Var 1)))
    check "rejects non-zero lambda binder"
      (decide (contractArgument 2 (.Lam 1 lamBody) (.Var 1) = .Apply (.Lam 1 lamBody) (.Var 1)))
    let intConst := Term.Constant (.Integer 7, .AtomicType .TypeInteger)
    check "does not contract non-variable argument"
      (decide (contractArgument 2 (.Lam 0 lamBody) intConst = .Apply (.Lam 0 lamBody) intConst))

    -- End-to-end variable contraction inside a 2-arg Z-combinator worker:
    -- Fix recur (Lam acc (Lam counter (Case (counter ≤ 0) [recur acc (counter - 1), acc])))
    -- Note: recursive call passes bound variable `acc` directly as first argument,
    -- which contracts when peeled >= 2 steps, while `counter - 1` is non-atomic and stays uncontracted.
    let twoArgExpr : Expr :=
      .Fix recur (.Lam acc (.Lam counter
        (.Case (.App (.App (.Builtin .LessThanEqualsInteger) (.Var counter)) (intLit 0))
          [.App (.App (.Var recur) (.Var acc)) minusOne, .Var acc])))
    let baseline ← lower twoArgExpr
    let peeled2 := peelRecursion 2 baseline
    let peeled3 := peelRecursion 3 baseline
    check "2-step peel changed 2-arg worker" (decide (peeled2 ≠ baseline))
    check "3-step peel differs from 2-step" (decide (peeled3 ≠ peeled2))
    check "contractArgument eliminated (Lam 0 _) (Var _) redex on variable arg"
      (!hasLamVarRedex peeled2 && !hasLamVarRedex peeled3)
    for input in [0, 1, 2, 4] do
      let appBase := callInt (callInt baseline 42) input
      let appP2 := callInt (callInt peeled2 42) input
      let appP3 := callInt (callInt peeled3 42) input
      compareTermRuns s!"2arg/d2/n={input}" appBase appP2
      compareTermRuns s!"2arg/d3/n={input}" appBase appP3

    -- Worker nested under an outer lambda passing the outer captured variable
    let outerWorker : Expr :=
      .Lam captured (.Fix recur (.Lam counter
        (.Case (.App (.App (.Builtin .LessThanEqualsInteger) (.Var counter)) (intLit 0))
          [.App (.Var recur) minusOne, .Var captured])))
    let outerBase ← lower outerWorker
    let outerPeeled := peelRecursion 3 outerBase
    check "worker under outer binder was peeled" (decide (outerPeeled ≠ outerBase))
    for input in [0, 1, 3, 6] do
      compareTermRuns s!"outer/n={input}"
        (callInt (callInt outerBase 37) input)
        (callInt (callInt outerPeeled 37) input)

  test "negative and guard cases leave ineligible or open terms untouched" do
    -- 1. Unguarded self-application (not under a Case branch)
    let unguardedExpr : Expr := .Fix recur (.Lam counter (.App (.Var recur) minusOne))
    let unguarded ← lower unguardedExpr
    check "unguarded self-app untouched" (decide (peelRecursion 3 unguarded = unguarded))

    -- 2. Self-application inside Case scrutinee (still unguarded)
    let scrutSelfExpr : Expr :=
      .Fix recur (.Lam counter (.Case (.App (.Var recur) minusOne) [intLit 0, intLit 1]))
    let scrutSelf ← lower scrutSelfExpr
    check "self-app in Case scrutinee untouched" (decide (peelRecursion 3 scrutSelf = scrutSelf))

    -- 3. Multiple self-applications in one branch
    let twoCalls := Expr.App (.App (.Builtin .AddInteger) (.App (.Var recur) minusOne))
      (.App (.Var recur) minusOne)
    let nonlinear ← lower (countdownExpr twoCalls)
    check "multiple self-apps in same expression untouched" (decide (peelRecursion 3 nonlinear = nonlinear))

    -- 4. Self-applications in multiple branches
    let twoBranchCalls : Expr :=
      .Fix recur (.Lam counter
        (.Case (.App (.App (.Builtin .LessThanEqualsInteger) (.Var counter)) (intLit 0))
          [.App (.Var recur) minusOne, .App (.Var recur) minusOne]))
    let multiBranch ← lower twoBranchCalls
    check "self-apps across multiple branches untouched" (decide (peelRecursion 3 multiBranch = multiBranch))

    -- 5. Escaping self-reference (bare Var recur in branch)
    let escapingExpr : Expr :=
      .Fix recur (.Lam counter
        (.Case (.App (.App (.Builtin .LessThanEqualsInteger) (.Var counter)) (intLit 0))
          [.App (.Var recur) minusOne, .Var recur]))
    let escaping ← lower escapingExpr
    check "escaping self reference untouched" (decide (peelRecursion 3 escaping = escaping))

    -- 6. Open term (closedAt 0 = false) untouched
    let openZ := fixedPoint (.Lam 0
      (.Case (.Var 1) [.Apply (.Apply (.Var 2) (.Var 2)) (.Var 3), .Var 1]))
    check "open term is not closedAt 0" (!Moist.Verified.closedAt 0 openZ)
    check "open term untouched" (decide (peelRecursion 3 openZ = openZ))

    -- 7. Non-recursive term untouched
    let identity ← lower (.Lam counter (.Var counter))
    check "non-recursive term untouched" (decide (peelRecursion 3 identity = identity))

  test "non-atomic recursive argument is not contracted and preserves strict error/trace" do
    let step := Expr.App (.Var recur)
      (.App (.Lam ignored .Error) (traceExpr "before failure" (intLit 4)))
    let mirExpr := countdownExpr step
    let baseline ← lower mirExpr
    let candidate := peelRecursion 3 baseline
    check "peel reached the recursion" (decide (candidate ≠ baseline))
    compareTermRuns "strict-base-case" (callInt baseline 0) (callInt candidate 0)
    compareTermRuns "strict-recursive-case" (callInt baseline 1) (callInt candidate 1)
    let (result, messages) ← tracedTermObservation (callInt candidate 1)
    checkEq "error remains a failure" result "failure"
    checkEq "trace ran before error" messages ["before failure"]
    let nativeErr ← observeNative (callInt candidate 1)
    checkEq "native eval also fails" nativeErr "failure"

end Test.MIR.Opt.RecursionPeeling
