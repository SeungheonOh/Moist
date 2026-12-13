import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.StaticArgsFourth
import Moist.MIR.Compile
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.StaticArgsFourth

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def recursive := sourceVar 9700
private def counter := sourceVar 9701
private def acc := sourceVar 9702
private def step := sourceVar 9703
private def invariant := sourceVar 9704
private def invariant2 := sourceVar 9705
private def temporary := sourceVar 9706
private def helper := sourceVar 9707
private def partialVar := sourceVar 9708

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

private def fourthLoop (base nextArg0 nextArg1 nextArg2 nextArg3 : Expr) : Expr :=
  .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant
    (.Case (leInt (.Var counter) (intLit 0))
      [.App (.App (.App (.App (.Var recursive) nextArg0) nextArg1) nextArg2) nextArg3, base])))))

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
      ("staticArgsFourth", Advanced.staticArgumentsFourth expression),
      ("staticArgsFourthCore", Advanced.staticArgumentsFourthCore expression),
      ("combined", prepareForLowering (Advanced.staticArgumentsFourth expression))] do
    checkEq s!"{label}/{name}/native" (← nativeObservation (← lowerChecked candidate)) baseline
    check s!"{label}/{name}/trace" ((← Soundness.tracedObservation candidate) == baselineTrace)

def tests : TestTree := suite "static args fourth" do
  test "lifts_invariant_fourth_parameter_and_preserves_effects" do
    -- go n a s k = if n <= 0 then trace "base" (a + s + k) else go (n - 1) (a + k) (s + 1) k
    let worker := fourthLoop
      (trace "base" (addInt (addInt (.Var acc) (.Var step)) (.Var invariant)))
      (subInt (.Var counter) (intLit 1))
      (addInt (.Var acc) (.Var invariant))
      (addInt (.Var step) (intLit 1))
      (.Var invariant)
    let transformed := Advanced.staticArgumentsFourth worker
    check "fourth param transformed" (!alphaEq worker transformed)
    check "idempotent" (alphaEq transformed (Advanced.staticArgumentsFourth transformed))
    match transformed with
    | .Lam _ (.Lam _ (.Lam _ (.Lam _
        (.App (.App (.App (.Fix _ (.Lam _ (.Lam _ (.Lam _ _)))) (.Var _)) (.Var _)) (.Var _))))) =>
      pure ()
    | _ => throw (IO.userError s!"Unexpected transformed shape: {repr transformed}")
    for count in [0, 1, 4] do
      compare s!"effects/{count}"
        (.App (.App (.App (.App worker (trace "count" (intLit count)))
          (trace "acc" (intLit 2))) (trace "step" (intLit 5))) (trace "inv" (intLit 7)))
    compare "deferred partial 1"
      (.Let [(temporary, .App worker (trace "count" (intLit 3)), false)] (intLit 9))
    compare "deferred partial 2"
      (.Let [(temporary, .App (.App worker (trace "count" (intLit 3))) (trace "acc" (intLit 1)), false)]
        (intLit 9))
    compare "deferred partial 3"
      (.Let [(temporary,
        .App (.App (.App worker (trace "count" (intLit 3))) (trace "acc" (intLit 1)))
          (trace "step" (intLit 4)), false)]
        (intLit 9))
    compare "forced partial fails"
      (.Force (.App (.App (.App worker (intLit 3)) (intLit 1)) (intLit 2)))
    let returned := fourthLoop
      (.Lam temporary (addInt (addInt (.Var acc) (.Var step)) (.Var invariant)))
      (subInt (.Var counter) (intLit 1))
      (addInt (.Var acc) (.Var invariant))
      (addInt (.Var step) (intLit 1))
      (.Var invariant)
    compare "overapplication"
      (.App (.App (.App (.App (.App returned (intLit 3)) (intLit 2)) (intLit 5)) (intLit 7))
        (trace "extra" (intLit 8)))

  test "lifts_nested_recursive_calls_in_arg0_arg1_and_arg2" do
    let recCall (a0 a1 a2 : Expr) : Expr :=
      .App (.App (.App (.App (.Var recursive) a0) a1) a2) (.Var invariant)
    let nestedWorker : Expr :=
      .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant
        (.Case (leInt (.Var counter) (intLit 0))
          [addInt (intLit 1)
            (recCall
              (subInt (subInt (.Var counter) (intLit 1))
                (subInt (recCall (subInt (.Var counter) (intLit 1)) (.Var acc) (.Var step))
                  (recCall (subInt (.Var counter) (intLit 1)) (.Var acc) (.Var step))))
              (addInt (.Var acc) (recCall (subInt (.Var counter) (intLit 1)) (.Var acc) (.Var step)))
              (addInt (.Var step) (recCall (subInt (.Var counter) (intLit 1)) (.Var acc) (.Var step)))),
           addInt (addInt (.Var acc) (.Var step)) (.Var invariant)])))))
    let transformed := Advanced.staticArgumentsFourth nestedWorker
    check "nested call transformed" (!alphaEq nestedWorker transformed)
    check "nested idempotent" (alphaEq transformed (Advanced.staticArgumentsFourth transformed))
    for count in [0, 1] do
      for a in [1, 4] do
        for inv in [3, 5] do
          compare s!"nested/{count}/{a}/{inv}"
            (.App (.App (.App (.App nestedWorker (intLit count)) (intLit a)) (intLit 2)) (intLit inv))

  test "multi_parameter_fourth_and_fifth_lifting" do
    -- go n a s x y = if n <= 0 then a + s + x + y else go (n - 1) (a + 1) (s + 2) x y
    let worker5 : Expr :=
      .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant (.Lam invariant2
        (.Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
            (addInt (.Var acc) (intLit 1))) (addInt (.Var step) (intLit 2)))
            (.Var invariant)) (.Var invariant2),
           addInt (addInt (.Var acc) (.Var step)) (addInt (.Var invariant) (.Var invariant2))]))))))
    let transformed := Advanced.staticArgumentsFourth worker5
    check "multi-param transformed" (!alphaEq worker5 transformed)
    check "multi-param idempotent" (alphaEq transformed (Advanced.staticArgumentsFourth transformed))
    for count in [0, 1, 3] do
      compare s!"multi/{count}"
        (.App (.App (.App (.App (.App worker5 (intLit count)) (intLit 5)) (intLit 7))
          (intLit 10)) (intLit 20))

  test "multi_use_closure_partial_application" do
    let sumWorker : Expr :=
      .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant
        (.Case (leInt (.Var counter) (intLit 0))
          [addInt (.Var invariant)
            (.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
              (addInt (.Var acc) (intLit 1))) (addInt (.Var step) (intLit 2))) (.Var invariant)),
           addInt (addInt (.Var acc) (.Var step)) (.Var invariant)])))))
    let program : Expr :=
      .Let [(helper, sumWorker, false),
            (partialVar, .App (.App (.App (.Var helper) (trace "apply_p0" (intLit 3)))
              (trace "apply_p1" (intLit 2))) (trace "apply_p2" (intLit 1)), false)]
        (.Constr 0
          [.App (.Var partialVar) (trace "call1" (intLit 10)),
           .App (.Var partialVar) (trace "call2" (intLit 25))])
    let transformed := Advanced.staticArgumentsFourth program
    check "multi-use program transformed" (!alphaEq program transformed)
    check "multi-use idempotent" (alphaEq transformed (Advanced.staticArgumentsFourth transformed))
    compare "multi-use/pair" program
    let programDiff : Expr :=
      .Let [(helper, sumWorker, false),
            (partialVar, .App (.App (.App (.Var helper) (intLit 2)) (intLit 4)) (intLit 1), false)]
        (eqInt (.App (.Var partialVar) (intLit 7)) (.App (.Var partialVar) (intLit 8)))
    compare "multi-use/eq" programDiff

  test "negative_and_guard_cases" do
    -- p3 varies in recursive call
    for nextArg3 in [intLit 4, trace "next" (.Var invariant), .App (.Builtin .UnIData) (.Var invariant),
        .Var counter, .Var acc, .Var step, addInt (.Var invariant) (intLit 1)] do
      let worker := fourthLoop (boolLit true) (subInt (.Var counter) (intLit 1))
        (addInt (.Var acc) (intLit 1)) (addInt (.Var step) (intLit 1)) nextArg3
      check "varying or effectful fourth arg rejected"
        (alphaEq worker (Advanced.staticArgumentsFourth worker))
    -- Bare r escape, let-bound r escape, 1-arg, 2-arg, or 3-arg partial r, shadowing p3/r inside body
    for body in [Expr.Var recursive,
        .Let [(temporary, .Var recursive, false)] (.Var temporary),
        .App (.Var recursive) (.Var counter),
        .App (.App (.Var recursive) (.Var counter)) (.Var acc),
        .App (.App (.App (.Var recursive) (.Var counter)) (.Var acc)) (.Var step),
        .Lam invariant (.App (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc))
          (.Var step)) (.Var invariant)),
        .Lam recursive (.App (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc))
          (.Var step)) (.Var invariant)),
        .Let [(invariant, intLit 0, false)]
          (.App (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc))
            (.Var step)) (.Var invariant))] do
      let worker : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant body))))
      check "escaping or shadowed recursion rejected"
        (alphaEq worker (Advanced.staticArgumentsFourth worker))
    -- Shadowing p0, p1, or p2 is rejected by core; after freshening it stays semantically equivalent
    for body in [
        .Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
            (.App (.Lam acc (.Var acc)) (intLit 10))) (.Var step)) (.Var invariant),
           addInt (addInt (.Var acc) (.Var step)) (.Var invariant)],
        .Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
            (.App (.Lam counter (.Var counter)) (intLit 10))) (.Var step)) (.Var invariant),
           addInt (addInt (.Var acc) (.Var step)) (.Var invariant)],
        .Case (leInt (.Var counter) (intLit 0))
          [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1)))
            (.Var acc)) (.App (.Lam step (.Var step)) (intLit 10))) (.Var invariant),
           addInt (addInt (.Var acc) (.Var step)) (.Var invariant)]] do
      let worker : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant body))))
      check "shadowed p0/p1/p2 rejected by core"
        (alphaEq worker (Advanced.staticArgumentsFourthCore worker))
      compare "shadowed p0/p1/p2 eval"
        (.App (.App (.App (.App worker (intLit 1)) (intLit 2)) (intLit 3)) (intLit 4))
    -- Non-distinct r / p0 / p1 / p2 / p3
    let dupR0 : Expr := .Fix recursive (.Lam recursive (.Lam acc (.Lam step (.Lam invariant
      (.App (.App (.App (.App (.Var recursive) (.Var recursive)) (.Var acc))
        (.Var step)) (.Var invariant))))))
    check "non-distinct r and p0 rejected" (alphaEq dupR0 (Advanced.staticArgumentsFourth dupR0))
    compare "non-distinct r and p0 eval"
      (.App (.App (.App (.App dupR0 (intLit 5)) (intLit 1)) (intLit 2)) (intLit 9))
    let dupR1 : Expr := .Fix recursive (.Lam counter (.Lam recursive (.Lam step (.Lam invariant
      (.App (.App (.App (.App (.Var recursive) (.Var counter)) (.Var recursive))
        (.Var step)) (.Var invariant))))))
    check "non-distinct r and p1 rejected" (alphaEq dupR1 (Advanced.staticArgumentsFourth dupR1))
    let dupR2 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam recursive (.Lam invariant
      (.App (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc))
        (.Var recursive)) (.Var invariant))))))
    check "non-distinct r and p2 rejected" (alphaEq dupR2 (Advanced.staticArgumentsFourth dupR2))
    let dupR3 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam recursive
      (.App (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc))
        (.Var step)) (.Var recursive))))))
    check "non-distinct r and p3 rejected" (alphaEq dupR3 (Advanced.staticArgumentsFourth dupR3))
    let dup01 : Expr := .Fix recursive (.Lam counter (.Lam counter (.Lam step (.Lam invariant
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (intLit 0))
          (.Var step)) (.Var invariant),
         addInt (addInt (.Var counter) (.Var step)) (.Var invariant)])))))
    check "non-distinct p0 and p1 rejected by core"
      (alphaEq dup01 (Advanced.staticArgumentsFourthCore dup01))
    compare "non-distinct p0 and p1 eval"
      (.App (.App (.App (.App dup01 (intLit 2)) (intLit 3)) (intLit 4)) (intLit 5))
    let dup02 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam counter (.Lam invariant
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var acc))
          (intLit 0)) (.Var invariant),
         addInt (addInt (.Var counter) (.Var acc)) (.Var invariant)])))))
    check "non-distinct p0 and p2 rejected by core"
      (alphaEq dup02 (Advanced.staticArgumentsFourthCore dup02))
    compare "non-distinct p0 and p2 eval"
      (.App (.App (.App (.App dup02 (intLit 2)) (intLit 3)) (intLit 4)) (intLit 5))
    let dup03 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam counter
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var acc))
          (.Var step)) (.Var counter),
         addInt (addInt (.Var counter) (.Var acc)) (.Var step)])))))
    check "non-distinct p0 and p3 rejected by core"
      (alphaEq dup03 (Advanced.staticArgumentsFourthCore dup03))
    compare "non-distinct p0 and p3 eval"
      (.App (.App (.App (.App dup03 (intLit 2)) (intLit 3)) (intLit 4)) (intLit 0))
    let dup12 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam acc (.Lam invariant
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var acc))
          (.Var acc)) (.Var invariant),
         addInt (.Var acc) (.Var invariant)])))))
    check "non-distinct p1 and p2 rejected by core"
      (alphaEq dup12 (Advanced.staticArgumentsFourthCore dup12))
    compare "non-distinct p1 and p2 eval"
      (.App (.App (.App (.App dup12 (intLit 2)) (intLit 3)) (intLit 4)) (intLit 5))
    let dup13 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam acc
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var acc))
          (.Var step)) (.Var acc),
         addInt (.Var acc) (.Var step)])))))
    check "non-distinct p1 and p3 rejected by core"
      (alphaEq dup13 (Advanced.staticArgumentsFourthCore dup13))
    compare "non-distinct p1 and p3 eval"
      (.App (.App (.App (.App dup13 (intLit 2)) (intLit 3)) (intLit 4)) (intLit 5))
    let dup23 : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam step
      (.Case (leInt (.Var counter) (intLit 0))
        [.App (.App (.App (.App (.Var recursive) (subInt (.Var counter) (intLit 1))) (.Var acc))
          (.Var step)) (.Var step),
         addInt (.Var acc) (.Var step)])))))
    check "non-distinct p2 and p3 rejected by core"
      (alphaEq dup23 (Advanced.staticArgumentsFourthCore dup23))
    compare "non-distinct p2 and p3 eval"
      (.App (.App (.App (.App dup23 (intLit 2)) (intLit 3)) (intLit 4)) (intLit 5))
    -- Non-recursive Fix (r not free in body)
    let nonRec : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant
      (addInt (addInt (.Var counter) (.Var acc)) (addInt (.Var step) (.Var invariant)))))))
    check "non-recursive Fix rejected" (alphaEq nonRec (Advanced.staticArgumentsFourth nonRec))
    -- Origin collision
    let originVariant : VarId := { invariant with origin := .gen }
    let originWorker : Expr := .Lam originVariant (fourthLoop
      (addInt (.Var originVariant) (addInt (addInt (.Var acc) (.Var step)) (.Var invariant)))
      (subInt (.Var counter) (intLit 1))
      (addInt (.Var acc) (intLit 1))
      (addInt (.Var step) (intLit 1))
      (.Var invariant))
    compare "origin collision"
      (.App (.App (.App (.App (.App originWorker (intLit 19)) (intLit 2)) (intLit 3)) (intLit 4))
        (intLit 7))

  test "divergent_workers_remain_divergent" do
    let forever : Expr := .Fix recursive (.Lam counter (.Lam acc (.Lam step (.Lam invariant
      (.App (.App (.App (.App (.Var recursive) (.Var counter)) (.Var acc))
        (.Var step)) (.Var invariant))))))
    let application :=
      .App (.App (.App (.App forever (intLit 0)) (intLit 1)) (intLit 2)) (boolLit true)
    check "divergent transformed" (!alphaEq forever (Advanced.staticArgumentsFourth forever))
    for candidate in [application, Advanced.staticArgumentsFourth application,
        prepareForLowering (Advanced.staticArgumentsFourth application)] do
      let result ← Moist.Plutus.Eval.evalTerm (← lowerChecked candidate) 1000000 1000000
      match result with
      | .error (.outOfBudget, _, _) => pure ()
      | _ => throw (IO.userError "Divergent recursion unexpectedly completed")

end Test.MIR.Opt.StaticArgsFourth
