import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.StaticArgsThird
import Moist.MIR.Compile
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.StaticArgsThird

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def recursive := sourceVar 9600
private def counter := sourceVar 9601
private def acc := sourceVar 9602
private def invariant := sourceVar 9603
private def invariant2 := sourceVar 9604
private def temporary := sourceVar 9605
private def helper := sourceVar 9606
private def partialVar := sourceVar 9607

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

private def thirdLoop (base nextArg0 nextArg1 nextArg2 : Expr) : Expr :=
  .Fix recursive (.Lam counter (.Lam acc (.Lam invariant
    (.Case (leInt (.Var counter) (intLit 0))
      [.App (.App (.App (.Var recursive) nextArg0) nextArg1) nextArg2, base]))))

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
      ("staticArgsThird", Advanced.staticArgumentsThird expression),
      ("staticArgsThirdCore", Advanced.staticArgumentsThirdCore expression),
      ("combined", prepareForLowering (Advanced.staticArgumentsThird expression))] do
    checkEq s!"{label}/{name}/native" (← nativeObservation (← lowerChecked candidate)) baseline
    check s!"{label}/{name}/trace" ((← Soundness.tracedObservation candidate) == baselineTrace)

def tests : TestTree := suite "static args third" do
  test "lifts_invariant_third_parameter_and_preserves_effects" do
    -- go n a k = if n <= 0 then trace "base" (a + k) else go (n - 1) (a + k) k
    let worker := thirdLoop
      (trace "base" (addInt (.Var acc) (.Var invariant)))
      (subInt (.Var counter) (intLit 1))
      (addInt (.Var acc) (.Var invariant))
      (.Var invariant)
    let transformed := Advanced.staticArgumentsThird worker
    check "third param transformed" (!alphaEq worker transformed)
    check "idempotent" (alphaEq transformed (Advanced.staticArgumentsThird transformed))
    match transformed with
    | .Lam _ (.Lam _ (.Lam _ (.App (.App (.Fix _ (.Lam _ (.Lam _ _))) (.Var _)) (.Var _)))) => pure ()
    | _ => throw (IO.userError s!"Unexpected transformed shape: {repr transformed}")
    for count in [0, 1, 4] do
      compare s!"effects/{count}"
        (.App (.App (.App worker (trace "count" (intLit count))) (trace "acc" (intLit 2)))
          (trace "inv" (intLit 7)))
    compare "deferred partial 1"
      (.Let [(temporary, .App worker (trace "count" (intLit 3)), false)] (intLit 9))
    compare "deferred partial 2"
      (.Let [(temporary, .App (.App worker (trace "count" (intLit 3))) (trace "acc" (intLit 1)), false)]
        (intLit 9))
    compare "forced partial fails" (.Force (.App (.App worker (intLit 3)) (intLit 1)))
    let returned := thirdLoop
      (.Lam temporary (addInt (.Var acc) (.Var invariant)))
      (subInt (.Var counter) (intLit 1))
      (addInt (.Var acc) (.Var invariant))
      (.Var invariant)
    compare "overapplication"
      (.App (.App (.App (.App returned (intLit 3)) (intLit 2)) (intLit 7)) (trace "extra" (intLit 8)))

  test "lifts_nested_recursive_calls_in_arg0_and_arg1" do
    let recCall (a0 a1 : Expr) : Expr :=
      .App (.App (.App (.Var recursive) a0) a1) (.Var invariant)
    let nestedWorker : Expr :=
      .Fix recursive (.Lam counter (.Lam acc (.Lam invariant
        (.Case (leInt (.Var counter) (intLit 0))
          [addInt (intLit 1)
            (recCall
              (subInt (subInt (.Var counter) (intLit 1))
                (subInt (recCall (subInt (.Var counter) (intLit 1)) (.Var acc))
                  (recCall (subInt (.Var counter) (intLit 1)) (.Var acc))))
              (addInt (.Var acc) (recCall (subInt (.Var counter) (intLit 1)) (.Var acc)))),
           addInt (.Var acc) (.Var invariant)]))))
    let transformed := Advanced.staticArgumentsThird nestedWorker
    check "nested call transformed" (!alphaEq nestedWorker transformed)
    check "nested idempotent" (alphaEq transformed (Advanced.staticArgumentsThird transformed))
    for count in [0, 1] do
      for a in [1, 4] do
        for inv in [3, 5] do
          compare s!"nested/{count}/{a}/{inv}"
            (.App (.App (.App nestedWorker (intLit count)) (intLit a)) (intLit inv))

  test "multi_parameter_third_and_fourth_lifting" do
    -- go n a x y = if n <= 0 then a + x + y else go (n - 1) (a + 1) x y
    let worker4 : Expr :=
      .Fix recursive (.Lam counter (.Lam acc (.Lam invariant (.Lam invariant2
        (.Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
            (addInt (.Var acc) (intLit 1))) (.Var invariant)) (.Var invariant2),
           addInt (.Var acc) (addInt (.Var invariant) (.Var invariant2))])))))
    let transformed := Advanced.staticArgumentsThird worker4
    check "multi-param transformed" (!alphaEq worker4 transformed)
    check "multi-param idempotent" (alphaEq transformed (Advanced.staticArgumentsThird transformed))
    for count in [0, 1, 3] do
      compare s!"multi/{count}"
        (.App (.App (.App (.App worker4 (intLit count)) (intLit 5)) (intLit 10)) (intLit 20))

  test "multi_use_closure_partial_application" do
    let sumWorker : Expr :=
      .Fix recursive (.Lam counter (.Lam acc (.Lam invariant
        (.Case (leInt (.Var counter) (intLit 0))
          [addInt (.Var invariant)
            (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
              (addInt (.Var acc) (intLit 1))) (.Var invariant)),
           addInt (.Var acc) (.Var invariant)]))))
    let program : Expr :=
      .Let [(helper, sumWorker, false),
            (partialVar, .App (.App (.Var helper) (trace "apply_p0" (intLit 3)))
              (trace "apply_p1" (intLit 2)), false)]
        (.Constr 0
          [.App (.Var partialVar) (trace "call1" (intLit 10)),
           .App (.Var partialVar) (trace "call2" (intLit 25))])
    let transformed := Advanced.staticArgumentsThird program
    check "multi-use program transformed" (!alphaEq program transformed)
    check "multi-use idempotent" (alphaEq transformed (Advanced.staticArgumentsThird transformed))
    compare "multi-use/pair" program
    let programDiff : Expr :=
      .Let [(helper, sumWorker, false),
            (partialVar, .App (.App (.Var helper) (intLit 2)) (intLit 4), false)]
        (eqInt (.App (.Var partialVar) (intLit 7)) (.App (.Var partialVar) (intLit 8)))
    compare "multi-use/eq" programDiff

  test "negative_and_guard_cases" do
    -- p2 varies in recursive call
    for nextArg2 in [intLit 4, trace "next" (.Var invariant), .App (.Builtin .UnIData) (.Var invariant),
        .Var counter, .Var acc, addInt (.Var invariant) (intLit 1)] do
      let worker := thirdLoop (boolLit true) (subInt (.Var counter) (intLit 1))
        (addInt (.Var acc) (intLit 1)) nextArg2
      check "varying or effectful third arg rejected"
        (alphaEq worker (Advanced.staticArgumentsThird worker))
    -- Bare r escape, let-bound r escape, 1-arg or 2-arg partial r, shadowing p2/r inside body
    for body in [Expr.Var recursive,
        .Let [(temporary, .Var recursive, false)] (.Var temporary),
        .App (.Var recursive) (.Var counter),
        .App (.App (.Var recursive) (.Var counter)) (.Var acc),
        .Lam invariant (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc)) (.Var invariant)),
        .Lam recursive (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc)) (.Var invariant)),
        .Let [(invariant, intLit 0, false)]
          (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc)) (.Var invariant))] do
      let worker : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam invariant body)))
      check "escaping or shadowed recursion rejected"
        (alphaEq worker (Advanced.staticArgumentsThird worker))
    -- Shadowing p0 or p1 is rejected by core; after freshening it stays semantically equivalent
    for body in [
        .Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
            (.App (.Lam acc (.Var acc)) (intLit 10))) (.Var invariant),
           addInt (.Var acc) (.Var invariant)],
        .Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
            (.App (.Lam counter (.Var counter)) (intLit 10))) (.Var invariant),
           addInt (.Var acc) (.Var invariant)]] do
      let worker : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam invariant body)))
      check "shadowed p0/p1 rejected by core"
        (alphaEq worker (Advanced.staticArgumentsThirdCore worker))
      compare "shadowed p0/p1 eval" (.App (.App (.App worker (intLit 1)) (intLit 2)) (intLit 3))
    -- Non-distinct r / p0 / p1 / p2
    let dupR0 : Expr := .Fix recursive (.Lam recursive (.Lam acc (.Lam invariant
      (.App (.App (.App (.Var recursive) (.Var recursive)) (.Var acc)) (.Var invariant)))))
    check "non-distinct r and p0 rejected" (alphaEq dupR0 (Advanced.staticArgumentsThird dupR0))
    compare "non-distinct r and p0 eval" (.App (.App (.App dupR0 (intLit 5)) (intLit 1)) (intLit 9))
    let dupR1 : Expr := .Fix recursive (.Lam counter (.Lam recursive (.Lam invariant
      (.App (.App (.App (.Var recursive) (.Var counter)) (.Var recursive)) (.Var invariant)))))
    check "non-distinct r and p1 rejected" (alphaEq dupR1 (Advanced.staticArgumentsThird dupR1))
    let dupR2 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam recursive
      (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc)) (.Var recursive)))))
    check "non-distinct r and p2 rejected" (alphaEq dupR2 (Advanced.staticArgumentsThird dupR2))
    let dup01 : Expr := .Fix recursive (.Lam counter (.Lam counter (.Lam invariant
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (intLit 0))
          (.Var invariant),
         addInt (.Var counter) (.Var invariant)]))))
    check "non-distinct p0 and p1 rejected by core"
      (alphaEq dup01 (Advanced.staticArgumentsThirdCore dup01))
    compare "non-distinct p0 and p1 eval" (.App (.App (.App dup01 (intLit 2)) (intLit 3)) (intLit 4))
    let dup12 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam acc
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var acc))
          (.Var acc),
         .Var acc]))))
    check "non-distinct p1 and p2 rejected by core"
      (alphaEq dup12 (Advanced.staticArgumentsThirdCore dup12))
    compare "non-distinct p1 and p2 eval" (.App (.App (.App dup12 (intLit 2)) (intLit 3)) (intLit 4))
    let dup02 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam counter
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var acc))
          (.Var counter),
         addInt (.Var counter) (.Var acc)]))))
    check "non-distinct p0 and p2 rejected by core"
      (alphaEq dup02 (Advanced.staticArgumentsThirdCore dup02))
    compare "non-distinct p0 and p2 eval" (.App (.App (.App dup02 (intLit 2)) (intLit 3)) (intLit 0))
    -- Non-recursive Fix (r not free in body)
    let nonRec : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam invariant
      (addInt (.Var counter) (addInt (.Var acc) (.Var invariant))))))
    check "non-recursive Fix rejected" (alphaEq nonRec (Advanced.staticArgumentsThird nonRec))
    -- Origin collision
    let originVariant : VarId := { invariant with origin := .gen }
    let originWorker : Expr := .Lam originVariant (thirdLoop
      (addInt (.Var originVariant) (addInt (.Var acc) (.Var invariant)))
      (subInt (.Var counter) (intLit 1))
      (addInt (.Var acc) (intLit 1))
      (.Var invariant))
    compare "origin collision"
      (.App (.App (.App (.App originWorker (intLit 19)) (intLit 2)) (intLit 3)) (intLit 7))

  test "divergent_workers_remain_divergent" do
    let forever : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam invariant
      (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc)) (.Var invariant)))))
    let application := .App (.App (.App forever (intLit 0)) (intLit 1)) (boolLit true)
    check "divergent transformed" (!alphaEq forever (Advanced.staticArgumentsThird forever))
    for candidate in [application, Advanced.staticArgumentsThird application,
        prepareForLowering (Advanced.staticArgumentsThird application)] do
      let result ← Moist.Plutus.Eval.evalTerm (← lowerChecked candidate) 1000000 1000000
      match result with
      | .error (.outOfBudget, _, _) => pure ()
      | _ => throw (IO.userError "Divergent recursion unexpectedly completed")

end Test.MIR.Opt.StaticArgsThird
