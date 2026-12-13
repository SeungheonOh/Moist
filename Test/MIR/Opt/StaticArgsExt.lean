import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.StaticArgsExt
import Moist.MIR.Compile
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.StaticArgsExt

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def recursive := sourceVar 9500
private def counter := sourceVar 9501
private def invariant := sourceVar 9502
private def invariant2 := sourceVar 9503
private def temporary := sourceVar 9504
private def helper := sourceVar 9505
private def partialVar := sourceVar 9506

private def trace (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def addInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) a) b

private def subInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) a) b

private def leInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .LessThanEqualsInteger) a) b

private def eqInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) a) b

private def secondLoop (base nextArg0 nextArg1 : Expr) : Expr :=
  .Fix recursive (.Lam counter (.Lam invariant
    (.Case (leInt (.Var counter) (intLit 0))
      [.App (.App (.Var recursive) nextArg0) nextArg1, base])))

private def lowerChecked (expression : Expr) : IO Term :=
  match lowerExpr expression with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def nativeObservation (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def compare (label : String) (expression : Expr) : IO Unit := do
  let baseline ← nativeObservation (← lowerChecked expression)
  let baselineTrace ← Soundness.tracedObservation expression
  for (name, candidate) in [
      ("staticArgsExt", Advanced.staticArgumentsExt expression),
      ("staticArgsSecond", Advanced.staticArgumentsSecond expression),
      ("combined", prepareForLowering (Advanced.staticArgumentsExt expression))] do
    checkEq s!"{label}/{name}/native" (← nativeObservation (← lowerChecked candidate)) baseline
    check s!"{label}/{name}/trace" ((← Soundness.tracedObservation candidate) == baselineTrace)

def tests : TestTree := suite "static args ext" do
  test "lifts_invariant_second_parameter_and_preserves_effects" do
    let worker := secondLoop
      (trace "base" (.Var invariant))
      (subInt (.Var counter) (intLit 1))
      (.Var invariant)
    let transformed := Advanced.staticArgumentsExt worker
    check "second param transformed" (!alphaEq worker transformed)
    check "idempotent" (alphaEq transformed (Advanced.staticArgumentsExt transformed))
    match transformed with
    | .Lam _ (.Lam _ (.App (.Fix _ (.Lam _ _)) (.Var _))) => pure ()
    | _ => throw (IO.userError s!"Unexpected transformed shape: {repr transformed}")
    for count in [0, 1, 4] do
      compare s!"effects/{count}"
        (.App (.App worker (trace "count" (intLit count))) (trace "inv" (intLit 7)))
    compare "deferred partial"
      (.Let [(temporary, .App worker (trace "count" (intLit 3)), false)] (intLit 9))
    compare "forced partial fails" (.Force (.App worker (intLit 3)))
    let returned := secondLoop (.Lam temporary (.Var invariant)) (subInt (.Var counter) (intLit 1)) (.Var invariant)
    compare "overapplication"
      (.App (.App (.App returned (intLit 3)) (intLit 7)) (trace "extra" (intLit 8)))

  test "lifts_nested_recursive_calls_in_arg0" do
    -- go n k = if n <= 0 then k else go (go (n - 1) k - 1) k  (Wait: keep it terminating cleanly)
    -- go n k = if n <= 0 then k else let m = go (n - 1) k in go (m - 1) k  (for small n: m = k)
    let nestedWorker : Expr :=
      .Fix recursive (.Lam counter (.Lam invariant
        (.Case (leInt (.Var counter) (intLit 0))
          [addInt (intLit 1)
            (.App (.App (.Var recursive)
              (subInt (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var invariant))
                (.Var invariant)))
              (.Var invariant)),
           .Var invariant])))
    -- Wait: in nestedWorker, if counter=1, inner call go 0 k = k, outer arg0 = k - k = 0, outer call go 0 k = k, + 1
    let transformed := Advanced.staticArgumentsExt nestedWorker
    check "nested call transformed" (!alphaEq nestedWorker transformed)
    check "nested idempotent" (alphaEq transformed (Advanced.staticArgumentsExt transformed))
    for count in [0, 1, 2] do
      for inv in [3, 5] do
        compare s!"nested/{count}/{inv}" (.App (.App nestedWorker (intLit count)) (intLit inv))

  test "multi_parameter_non_leading_lifting" do
    -- go n x y = if n <= 0 then x + y else go (n - 1) x y
    let worker3 : Expr :=
      .Fix recursive (.Lam counter (.Lam invariant (.Lam invariant2
        (.Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var invariant))
            (.Var invariant2),
           addInt (.Var invariant) (.Var invariant2)]))))
    let transformed := Advanced.staticArgumentsExt worker3
    check "multi-param transformed" (!alphaEq worker3 transformed)
    check "multi-param idempotent" (alphaEq transformed (Advanced.staticArgumentsExt transformed))
    for count in [0, 1, 3] do
      compare s!"multi/{count}" (.App (.App (.App worker3 (intLit count)) (intLit 10)) (intLit 20))

  test "multi_use_closure_partial_application" do
    -- let f = Fix r (Lam n (Lam x (if n <= 0 then x else add x (f (n - 1) x))))
    -- in let g = f 3 in (g 10, g 25)
    let sumWorker : Expr :=
      .Fix recursive (.Lam counter (.Lam invariant
        (.Case (leInt (.Var counter) (intLit 0))
          [addInt (.Var invariant)
            (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var invariant)),
           .Var invariant])))
    let program : Expr :=
      .Let [(helper, sumWorker, false),
            (partialVar, .App (.Var helper) (trace "apply_p0" (intLit 3)), false)]
        (.Constr 0
          [.App (.Var partialVar) (trace "call1" (intLit 10)),
           .App (.Var partialVar) (trace "call2" (intLit 25))])
    let transformed := Advanced.staticArgumentsExt program
    check "multi-use program transformed" (!alphaEq program transformed)
    compare "multi-use/pair" program
    -- Also test when g is applied first to a failing/tracing arg or different counts
    let programDiff : Expr :=
      .Let [(helper, sumWorker, false),
            (partialVar, .App (.Var helper) (intLit 2), false)]
        (eqInt (.App (.Var partialVar) (intLit 7)) (.App (.Var partialVar) (intLit 8)))
    compare "multi-use/eq" programDiff

  test "negative_and_guard_cases" do
    -- p1 varies in recursive call
    for nextArg1 in [intLit 4, trace "next" (.Var invariant), .App (.Builtin .UnIData) (.Var invariant),
        .Var counter, addInt (.Var invariant) (intLit 1)] do
      let worker := secondLoop (boolLit true) (subInt (.Var counter) (intLit 1)) nextArg1
      check "varying or effectful second arg rejected" (alphaEq worker (Advanced.staticArgumentsExt worker))
    -- Bare r escape, let-bound r escape, single-arg partial r, shadowing inside body
    for body in [Expr.Var recursive,
        .Let [(temporary, .Var recursive, false)] (.Var temporary),
        .App (.Var recursive) (.Var counter),
        .Lam invariant (.App (.App (.Var recursive) (.Var counter)) (.Var invariant)),
        .Lam recursive (.App (.App (.Var recursive) (.Var counter)) (.Var invariant)),
        .Let [(invariant, intLit 0, false)] (.App (.App (.Var recursive) (.Var counter)) (.Var invariant))] do
      let worker : Expr := .Fix recursive (.Lam counter (.Lam invariant body))
      check "escaping or shadowed recursion rejected" (alphaEq worker (Advanced.staticArgumentsExt worker))
    -- Non-distinct r / p0 / p1
    let dupR0 : Expr := .Fix recursive (.Lam recursive (.Lam invariant
      (.App (.App (.Var recursive) (.Var recursive)) (.Var invariant))))
    check "non-distinct r and p0 rejected" (alphaEq dupR0 (Advanced.staticArgumentsExt dupR0))
    compare "non-distinct r and p0 eval" (.App (.App dupR0 (intLit 5)) (intLit 9))
    let dupR1 : Expr := .Fix recursive (.Lam counter (.Lam recursive
      (.App (.App (.Var recursive) (.Var counter)) (.Var recursive))))
    check "non-distinct r and p1 rejected" (alphaEq dupR1 (Advanced.staticArgumentsExt dupR1))
    let dup01 : Expr := .Fix recursive (.Lam counter (.Lam counter
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var counter),
         .Var counter])))
    check "non-distinct p0 and p1 rejected by core" (alphaEq dup01 (Advanced.staticArgumentsSecondCore dup01))
    compare "non-distinct p0 and p1 eval" (.App (.App dup01 (intLit 2)) (intLit 0))
    -- Non-recursive Fix (r not free in body)
    let nonRec : Expr := .Fix recursive (.Lam counter (.Lam invariant (addInt (.Var counter) (.Var invariant))))
    check "non-recursive Fix rejected" (alphaEq nonRec (Advanced.staticArgumentsExt nonRec))
    -- Origin collision
    let originVariant : VarId := { invariant with origin := .gen }
    let originWorker : Expr := .Lam originVariant (secondLoop (addInt (.Var originVariant) (.Var invariant))
      (subInt (.Var counter) (intLit 1)) (.Var invariant))
    compare "origin collision" (.App (.App (.App originWorker (intLit 19)) (intLit 2)) (intLit 7))

  test "divergent_workers_remain_divergent" do
    let forever : Expr := .Fix recursive (.Lam counter (.Lam invariant
      (.App (.App (.Var recursive) (.Var counter)) (.Var invariant))))
    let application := .App (.App forever (intLit 0)) (boolLit true)
    check "divergent transformed" (!alphaEq forever (Advanced.staticArgumentsExt forever))
    for candidate in [application, Advanced.staticArgumentsExt application,
        prepareForLowering (Advanced.staticArgumentsExt application)] do
      let result ← Moist.Plutus.Eval.evalTerm (← lowerChecked candidate) 1000000 1000000
      match result with
      | .error (.outOfBudget, _, _) => pure ()
      | _ => throw (IO.userError "Divergent recursion unexpectedly completed")

end Test.MIR.Opt.StaticArgsExt
