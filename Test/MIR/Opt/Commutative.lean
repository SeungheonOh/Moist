import Test.MIR.Opt.Soundness
import Moist.MIR.Compile
import Moist.MIR.Optimize.Advanced.Commutative

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.Commutative

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def bsLit (values : List UInt8) : Expr :=
  .Lit (.ByteString ⟨values.toArray⟩, .AtomicType .TypeByteString)

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def traceExpr (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def requireTerm (result : Except String Term) : IO Term :=
  match result with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def observeNative (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def checkSameEval (label : String) (before : Expr) (arguments : List (List Expr)) : IO Unit := do
  let after := canonicalizeCommutative before
  let rawBefore ← requireTerm (lowerExpr before)
  let rawAfter ← requireTerm (lowerExpr after)
  for (args, index) in arguments.zipIdx do
    let loweredArgs ← args.mapM fun arg => requireTerm (lowerExpr arg)
    let appliedBefore := loweredArgs.foldl Term.Apply rawBefore
    let appliedAfter := loweredArgs.foldl Term.Apply rawAfter
    checkEq s!"{label}/{index}/native" (← observeNative appliedAfter) (← observeNative appliedBefore)
    let beforeMir := args.foldl Expr.App before
    let afterMir := args.foldl Expr.App after
    checkEq s!"{label}/{index}/trace"
      (← Soundness.tracedObservation afterMir) (← Soundness.tracedObservation beforeMir)

def tests : TestTree := suite "commutative" do
  test "positive_lit_left_var_right_all_six_builtins" do
    let cases : List (String × BuiltinFun × Expr × List (List Expr)) :=
      [("AddInteger", .AddInteger, intLit 7,
        [[intLit 3], [intLit (-10)], [intLit 0]]),
       ("MultiplyInteger", .MultiplyInteger, intLit 6,
        [[intLit 7], [intLit (-2)], [intLit 0]]),
       ("EqualsInteger", .EqualsInteger, intLit 42,
        [[intLit 42], [intLit 41]]),
       ("EqualsByteString", .EqualsByteString, bsLit [1, 2, 3],
        [[bsLit [1, 2, 3]], [bsLit [1, 2]], [bsLit []]]),
       ("EqualsString", .EqualsString, strLit "hello",
        [[strLit "hello"], [strLit "world"]]),
       ("EqualsData", .EqualsData, dataLit (.I 5),
        [[dataLit (.I 5)], [dataLit (.B ⟨#[1, 2]⟩)]])]
    for (name, builtin, lit, args) in cases do
      let before := Expr.Lam x (binApp builtin lit (.Var x))
      let expected := Expr.Lam x (binApp builtin (.Var x) lit)
      let after := canonicalizeCommutative before
      checkEq s!"{name}/rewritten" (after == expected) true
      checkSameEval name before args

  test "positive_unordered_vars_and_origins" do
    let vLow : VarId := ⟨1, .source, "low"⟩
    let vHigh : VarId := ⟨2, .source, "high"⟩
    let vGen : VarId := ⟨0, .gen, "gen"⟩
    -- Higher uid on left -> swapped
    let beforeUids := Expr.Lam vLow (Expr.Lam vHigh (binApp .AddInteger (.Var vHigh) (.Var vLow)))
    let expectedUids := Expr.Lam vLow (Expr.Lam vHigh (binApp .AddInteger (.Var vLow) (.Var vHigh)))
    checkEq "uids_swapped" (canonicalizeCommutative beforeUids == expectedUids) true
    checkSameEval "uids_swapped" beforeUids [[intLit 10, intLit 25], [intLit (-3), intLit 8]]
    -- .gen origin on left, .source origin on right -> .source placed on left even with larger uid
    let beforeOrigins := Expr.Lam vHigh (Expr.Lam vGen (binApp .MultiplyInteger (.Var vGen) (.Var vHigh)))
    let expectedOrigins := Expr.Lam vHigh (Expr.Lam vGen (binApp .MultiplyInteger (.Var vHigh) (.Var vGen)))
    checkEq "origins_swapped" (canonicalizeCommutative beforeOrigins == expectedOrigins) true
    checkSameEval "origins_swapped" beforeOrigins [[intLit 4, intLit 9]]
    -- Already ordered vars stay unchanged
    checkEq "already_ordered" (canonicalizeCommutative expectedUids == expectedUids) true
    checkEq "already_ordered_origins" (canonicalizeCommutative expectedOrigins == expectedOrigins) true

  test "positive_nested_and_fix_lam_preserved" do
    let vLow : VarId := ⟨1, .source, "low"⟩
    let vHigh : VarId := ⟨2, .source, "high"⟩
    let nested := Expr.Lam vLow (Expr.Lam vHigh
      (binApp .EqualsInteger
        (intLit 10)
        (.Let [(z, binApp .AddInteger (.Var vHigh) (.Var vLow), false)] (.Var z))))
    -- Outer EqualsInteger has non-atom right (Let), so outer is NOT swapped;
    -- inner AddInteger has two atoms, so inner IS swapped.
    let expectedNested := Expr.Lam vLow (Expr.Lam vHigh
      (binApp .EqualsInteger
        (intLit 10)
        (.Let [(z, binApp .AddInteger (.Var vLow) (.Var vHigh), false)] (.Var z))))
    checkEq "nested_selective" (canonicalizeCommutative nested == expectedNested) true
    checkSameEval "nested_selective" nested [[intLit 3, intLit 7], [intLit 4, intLit 5]]
    -- Fix outer Lam must be preserved for lowering
    let fixExpr := Expr.Fix f (Expr.Lam x
      (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
        (binApp .EqualsInteger (intLit 0) (.Var x)))
        (.Delay (intLit 0)))
        (.Delay (binApp .AddInteger (intLit 1) (.App (.Var f) (binApp .SubtractInteger (.Var x) (intLit 1))))))))
    let fixAfter := canonicalizeCommutative fixExpr
    checkEq "fix_equals_swapped"
      (fixAfter == Expr.Fix f (Expr.Lam x
        (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
          (binApp .EqualsInteger (.Var x) (intLit 0)))
          (.Delay (intLit 0)))
          (.Delay (binApp .AddInteger (intLit 1) (.App (.Var f) (binApp .SubtractInteger (.Var x) (intLit 1))))))))) true
    checkSameEval "fix_lam" fixExpr [[intLit 3], [intLit 0]]

  test "negative_non_atomic_operands_not_swapped" do
    let tracedLeft := traceExpr "first" (intLit 1)
    let tracedRight := traceExpr "second" (intLit 2)
    let tracedBoth := binApp .AddInteger tracedLeft tracedRight
    checkEq "both_non_atom_unchanged" (canonicalizeCommutative tracedBoth == tracedBoth) true
    checkSameEval "both_non_atom_trace" tracedBoth [[]]

    let litLeftTracedRight := binApp .AddInteger (intLit 10) (traceExpr "boom" .Error)
    checkEq "lit_and_error_unchanged"
      (canonicalizeCommutative litLeftTracedRight == litLeftTracedRight) true
    checkSameEval "lit_and_error_trace" litLeftTracedRight [[]]

    let errLeftTracedRight := Expr.Lam x (binApp .EqualsInteger .Error (traceExpr "after" (.Var x)))
    checkEq "err_and_trace_unchanged"
      (canonicalizeCommutative errLeftTracedRight == errLeftTracedRight) true
    checkSameEval "err_and_trace" errLeftTracedRight [[intLit 5]]

    let appOperand := Expr.Lam x (Expr.Lam f (binApp .MultiplyInteger (intLit 3) (.App (.Var f) (.Var x))))
    checkEq "app_operand_unchanged" (canonicalizeCommutative appOperand == appOperand) true

  test "negative_non_commutative_builtins_not_swapped" do
    let nonComm : List (BuiltinFun × Expr × Expr × List (List Expr)) :=
      [(.SubtractInteger, intLit 10, .Var x, [[intLit 3]]),
       (.LessThanInteger, intLit 5, .Var x, [[intLit 3], [intLit 5], [intLit 8]]),
       (.LessThanEqualsInteger, intLit 5, .Var x, [[intLit 3], [intLit 5], [intLit 8]]),
       (.DivideInteger, intLit 20, .Var x, [[intLit 3], [intLit 0]]),
       (.AppendByteString, bsLit [1, 2], .Var x, [[bsLit [3, 4]]]),
       (.AppendString, strLit "ab", .Var x, [[strLit "cd"]]),
       (.LessThanByteString, bsLit [1], .Var x, [[bsLit [2]], [bsLit [0]]])]
    for (builtin, left, right, args) in nonComm do
      let expr := Expr.Lam x (binApp builtin left right)
      checkEq s!"non_comm_{reprStr builtin}" (canonicalizeCommutative expr == expr) true
      checkSameEval s!"non_comm_{reprStr builtin}" expr args

  test "negative_partial_application_and_variant_e_bounds" do
    let partialApp := Expr.App (.Builtin .AddInteger) (intLit 1)
    checkEq "partial_unchanged" (canonicalizeCommutative partialApp == partialApp) true
    -- Variant E huge ByteString failure must be preserved in both operand orders
    let hugeBs := bsLit (List.replicate 65537 0x41)
    let smallBs := bsLit [1]
    let eqHuge := Expr.Lam x (binApp .EqualsByteString hugeBs (.Var x))
    checkEq "huge_bs_swapped"
      (canonicalizeCommutative eqHuge == Expr.Lam x (binApp .EqualsByteString (.Var x) hugeBs)) true
    checkSameEval "huge_bs_fails_both" eqHuge [[smallBs], [hugeBs]]
    -- Variant E huge Integer failure must be preserved in both operand orders
    let hugeInt := intLit ((2 ^ 262144 : Nat) : Int)
    let addHuge := Expr.Lam x (binApp .AddInteger hugeInt (.Var x))
    checkSameEval "huge_int_fails_both" addHuge [[intLit 1]]

  test "idempotency" do
    let samples : List Expr :=
      [Expr.Lam x (binApp .AddInteger (intLit 1) (.Var x)),
       Expr.Lam x (Expr.Lam y (binApp .EqualsData (.Var y) (.Var x))),
       Expr.Lam x (binApp .EqualsString (strLit "a") (.Var x)),
       Expr.Lam x (binApp .MultiplyInteger (.Var x) (intLit 2)),
       Expr.Lam x (binApp .SubtractInteger (intLit 1) (.Var x)),
       Expr.Lam x (binApp .AddInteger (intLit 1) (traceExpr "t" (.Var x)))]
    for (expr, index) in samples.zipIdx do
      let once := canonicalizeCommutative expr
      let twice := canonicalizeCommutative once
      checkEq s!"idempotent/{index}" (twice == once) true

end Test.MIR.Opt.Commutative
