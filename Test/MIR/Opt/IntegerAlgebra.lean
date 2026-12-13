import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntegerAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.IntegerAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def bin (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def bsLit (values : List UInt8) : Expr :=
  .Lit (.ByteString ⟨values.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def idxBs (bs idx : Expr) : Expr :=
  bin .IndexByteString bs idx

private def unIData (d : Expr) : Expr :=
  .App (.Builtin .UnIData) d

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
      throw (IO.userError s!"Invalid native observation: {kind}: {message}")
    | _ => return "failure"

private def checkSameEval (label : String) (before : Expr) (arguments : List (List Expr)) : IO Unit := do
  let after := integerAlgebra before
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

def tests : TestTree := suite "integer algebra" do
  test "positive_double_negation_and_zero_subtraction" do
    let vx : VarId := ⟨9200, .source, "x"⟩
    let vy : VarId := ⟨9201, .source, "y"⟩
    let vd : VarId := ⟨9202, .source, "d"⟩
    let negX := bin .SubtractInteger (intLit 0) (.Var vx)
    let negY := bin .SubtractInteger (intLit 0) (.Var vy)
    -- Bound via literal let-bindings
    let dblNeg := Expr.Let [(vx, intLit 7, false)]
      (bin .SubtractInteger (intLit 0) negX)
    checkAlphaEq "double negation" (integerAlgebra dblNeg) (Expr.Let [(vx, intLit 7, false)] (.Var vx))
    checkSameEval "double_neg" dblNeg [[]]

    let addNegR := Expr.Let [(vx, intLit 10, false), (vy, intLit 3, false)]
      (bin .AddInteger (.Var vx) negY)
    checkAlphaEq "x + (0 - y) -> x - y" (integerAlgebra addNegR)
      (Expr.Let [(vx, intLit 10, false), (vy, intLit 3, false)]
        (bin .SubtractInteger (.Var vx) (.Var vy)))
    checkSameEval "add_neg_r" addNegR [[]]

    let addNegL := Expr.Let [(vx, intLit 10, false), (vy, intLit 3, false)]
      (bin .AddInteger negY (.Var vx))
    checkAlphaEq "(0 - y) + x -> x - y" (integerAlgebra addNegL)
      (Expr.Let [(vx, intLit 10, false), (vy, intLit 3, false)]
        (bin .SubtractInteger (.Var vx) (.Var vy)))
    checkSameEval "add_neg_l" addNegL [[]]

    let subNegR := Expr.Let [(vx, intLit 10, false), (vy, intLit 3, false)]
      (bin .SubtractInteger (.Var vx) negY)
    checkAlphaEq "x - (0 - y) -> x + y" (integerAlgebra subNegR)
      (Expr.Let [(vx, intLit 10, false), (vy, intLit 3, false)]
        (bin .AddInteger (.Var vx) (.Var vy)))
    checkSameEval "sub_neg_r" subNegR [[]]

    -- Bound via IndexByteString
    let bsProg := Expr.Lam vd (Expr.Let [(vx, idxBs (.Var vd) (intLit 0), false)]
      (bin .SubtractInteger (intLit 0) negX))
    checkAlphaEq "indexByteString double negation" (integerAlgebra bsProg)
      (Expr.Lam vd (Expr.Let [(vx, idxBs (.Var vd) (intLit 0), false)] (.Var vx)))
    checkSameEval "indexByteString_double_neg" bsProg
      [[bsLit [42, 99]], [bsLit [0]], [bsLit []]]

  test "positive_constant_reassociation" do
    let vx : VarId := ⟨9210, .source, "x"⟩
    let vbs : VarId := ⟨9211, .source, "bs"⟩
    let wrap (e : Expr) : Expr := Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] e)
    let expectedWrap (e : Expr) : Expr := Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] e)

    let addRR := wrap (bin .AddInteger (bin .AddInteger (.Var vx) (intLit 3)) (intLit 5))
    checkAlphaEq "(x + 3) + 5" (integerAlgebra addRR) (expectedWrap (bin .AddInteger (.Var vx) (intLit 8)))
    checkSameEval "add_rr" addRR [[bsLit [10]], [bsLit []]]

    let addLR := wrap (bin .AddInteger (bin .AddInteger (intLit 3) (.Var vx)) (intLit 5))
    checkAlphaEq "(3 + x) + 5" (integerAlgebra addLR) (expectedWrap (bin .AddInteger (.Var vx) (intLit 8)))
    checkSameEval "add_lr" addLR [[bsLit [10]]]

    let addRL := wrap (bin .AddInteger (intLit 5) (bin .AddInteger (.Var vx) (intLit 3)))
    checkAlphaEq "5 + (x + 3)" (integerAlgebra addRL) (expectedWrap (bin .AddInteger (.Var vx) (intLit 8)))
    checkSameEval "add_rl" addRL [[bsLit [10]]]

    let addLL := wrap (bin .AddInteger (intLit 5) (bin .AddInteger (intLit 3) (.Var vx)))
    checkAlphaEq "5 + (3 + x)" (integerAlgebra addLL) (expectedWrap (bin .AddInteger (.Var vx) (intLit 8)))
    checkSameEval "add_ll" addLL [[bsLit [10]]]

    let subAdd := wrap (bin .SubtractInteger (bin .AddInteger (.Var vx) (intLit 10)) (intLit 4))
    checkAlphaEq "(x + 10) - 4" (integerAlgebra subAdd) (expectedWrap (bin .AddInteger (.Var vx) (intLit 6)))
    checkSameEval "sub_add" subAdd [[bsLit [7]]]

    let addSub := wrap (bin .AddInteger (bin .SubtractInteger (.Var vx) (intLit 4)) (intLit 10))
    checkAlphaEq "(x - 4) + 10" (integerAlgebra addSub) (expectedWrap (bin .AddInteger (.Var vx) (intLit 6)))
    checkSameEval "add_sub" addSub [[bsLit [7]]]

    let addSubL := wrap (bin .AddInteger (intLit 10) (bin .SubtractInteger (.Var vx) (intLit 4)))
    checkAlphaEq "10 + (x - 4)" (integerAlgebra addSubL) (expectedWrap (bin .AddInteger (.Var vx) (intLit 6)))
    checkSameEval "add_sub_l" addSubL [[bsLit [7]]]

    let subSub := wrap (bin .SubtractInteger (bin .SubtractInteger (.Var vx) (intLit 4)) (intLit 10))
    checkAlphaEq "(x - 4) - 10" (integerAlgebra subSub) (expectedWrap (bin .SubtractInteger (.Var vx) (intLit 14)))
    checkSameEval "sub_sub" subSub [[bsLit [20]]]

    let mulRR := wrap (bin .MultiplyInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 5))
    checkAlphaEq "(x * 3) * 5" (integerAlgebra mulRR) (expectedWrap (bin .MultiplyInteger (.Var vx) (intLit 15)))
    checkSameEval "mul_rr" mulRR [[bsLit [7]]]

    let mulLL := wrap (bin .MultiplyInteger (intLit 5) (bin .MultiplyInteger (intLit 3) (.Var vx)))
    checkAlphaEq "5 * (3 * x)" (integerAlgebra mulLL) (expectedWrap (bin .MultiplyInteger (.Var vx) (intLit 15)))
    checkSameEval "mul_ll" mulLL [[bsLit [7]]]

    -- Chained bottom-up reassociation inside Fix/Lam
    let fId : VarId := ⟨9212, .source, "f"⟩
    let chained := Expr.Fix fId (Expr.Lam vbs
      (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
        (bin .AddInteger (bin .AddInteger (bin .AddInteger (.Var vx) (intLit 1)) (intLit 2)) (intLit 3))))
    let expectedChained := Expr.Fix fId (Expr.Lam vbs
      (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
        (bin .AddInteger (.Var vx) (intLit 6))))
    checkAlphaEq "chained bottom-up inside Fix/Lam" (integerAlgebra chained) expectedChained

  test "positive_comparison_normalization" do
    let vx : VarId := ⟨9220, .source, "x"⟩
    let vy : VarId := ⟨9221, .source, "y"⟩
    let vbs : VarId := ⟨9222, .source, "bs"⟩
    let wrap1 (e : Expr) : Expr := Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] e)
    let wrap2 (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false),
        (vy, idxBs (.Var vbs) (intLit 1), false)] e)

    for cmp in [BuiltinFun.EqualsInteger, .LessThanInteger, .LessThanEqualsInteger] do
      let addR := wrap1 (bin cmp (bin .AddInteger (.Var vx) (intLit 3)) (intLit 10))
      checkAlphaEq s!"{reprStr cmp} (x+3) 10" (integerAlgebra addR) (wrap1 (bin cmp (.Var vx) (intLit 7)))
      checkSameEval s!"cmp_add_r_{reprStr cmp}" addR [[bsLit [6]], [bsLit [7]], [bsLit [8]], [bsLit []]]

      let addL := wrap1 (bin cmp (bin .AddInteger (intLit 3) (.Var vx)) (intLit 10))
      checkAlphaEq s!"{reprStr cmp} (3+x) 10" (integerAlgebra addL) (wrap1 (bin cmp (.Var vx) (intLit 7)))
      checkSameEval s!"cmp_add_l_{reprStr cmp}" addL [[bsLit [6]], [bsLit [7]], [bsLit [8]]]

      let addSym := wrap1 (bin cmp (intLit 10) (bin .AddInteger (.Var vx) (intLit 3)))
      checkAlphaEq s!"{reprStr cmp} 10 (x+3)" (integerAlgebra addSym) (wrap1 (bin cmp (intLit 7) (.Var vx)))
      checkSameEval s!"cmp_add_sym_{reprStr cmp}" addSym [[bsLit [6]], [bsLit [7]], [bsLit [8]]]

      let subR := wrap1 (bin cmp (bin .SubtractInteger (.Var vx) (intLit 3)) (intLit 10))
      checkAlphaEq s!"{reprStr cmp} (x-3) 10" (integerAlgebra subR) (wrap1 (bin cmp (.Var vx) (intLit 13)))
      checkSameEval s!"cmp_sub_r_{reprStr cmp}" subR [[bsLit [12]], [bsLit [13]], [bsLit [14]]]

      let subSym := wrap1 (bin cmp (intLit 10) (bin .SubtractInteger (.Var vx) (intLit 3)))
      checkAlphaEq s!"{reprStr cmp} 10 (x-3)" (integerAlgebra subSym) (wrap1 (bin cmp (intLit 13) (.Var vx)))
      checkSameEval s!"cmp_sub_sym_{reprStr cmp}" subSym [[bsLit [12]], [bsLit [13]], [bsLit [14]]]

      let subZeroR := wrap2 (bin cmp (bin .SubtractInteger (.Var vx) (.Var vy)) (intLit 0))
      checkAlphaEq s!"{reprStr cmp} (x-y) 0" (integerAlgebra subZeroR) (wrap2 (bin cmp (.Var vx) (.Var vy)))
      checkSameEval s!"cmp_sub_zero_r_{reprStr cmp}" subZeroR
        [[bsLit [5, 5]], [bsLit [5, 8]], [bsLit [8, 5]], [bsLit [5]]]

      let subZeroL := wrap2 (bin cmp (intLit 0) (bin .SubtractInteger (.Var vx) (.Var vy)))
      checkAlphaEq s!"{reprStr cmp} 0 (x-y)" (integerAlgebra subZeroL) (wrap2 (bin cmp (.Var vy) (.Var vx)))
      checkSameEval s!"cmp_sub_zero_l_{reprStr cmp}" subZeroL
        [[bsLit [5, 5]], [bsLit [5, 8]], [bsLit [8, 5]]]

  test "negative_unbounded_unIData_not_rewritten" do
    let vd : VarId := ⟨9230, .source, "d"⟩
    let vx : VarId := ⟨9231, .source, "x"⟩
    let vy : VarId := ⟨9232, .source, "y"⟩
    let big := ((2 ^ 262144 : Nat) : Int)
    let wrapU (e : Expr) : Expr := Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false), (vy, intLit 1, false)] e)

    let cases : List Expr :=
      [wrapU (bin .SubtractInteger (intLit 0) (bin .SubtractInteger (intLit 0) (.Var vx))),
       wrapU (bin .AddInteger (.Var vx) (bin .SubtractInteger (intLit 0) (.Var vy))),
       wrapU (bin .SubtractInteger (.Var vx) (bin .SubtractInteger (intLit 0) (.Var vy))),
       wrapU (bin .AddInteger (bin .AddInteger (.Var vx) (intLit 1)) (intLit 2)),
       wrapU (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit 1)) (intLit 5)),
       wrapU (bin .LessThanInteger (bin .SubtractInteger (.Var vx) (.Var vy)) (intLit 0))]
    for (expr, idx) in cases.zipIdx do
      checkAlphaEq s!"unIData unchanged {idx}" (integerAlgebra expr) expr
      checkSameEval s!"unIData_eval_{idx}" expr [[dataLit (.I 5)], [dataLit (.I big)]]

  test "negative_huge_constants_and_overflow_not_rewritten" do
    let vx : VarId := ⟨9240, .source, "x"⟩
    let vbs : VarId := ⟨9241, .source, "bs"⟩
    let w64 : Int := (2 ^ 64 : Nat)
    let max64 : Int := (2 ^ 64 : Nat) - 1
    let wrap (e : Expr) : Expr := Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] e)
    let cases : List Expr :=
      [Expr.Let [(vx, intLit w64, false)] (bin .SubtractInteger (intLit 0) (bin .SubtractInteger (intLit 0) (.Var vx))),
       Expr.Let [(vx, intLit (-w64), false)] (bin .AddInteger (bin .AddInteger (.Var vx) (intLit 1)) (intLit 2)),
       wrap (bin .AddInteger (bin .AddInteger (.Var vx) (intLit w64)) (intLit 1)),
       wrap (bin .AddInteger (bin .AddInteger (.Var vx) (intLit max64)) (intLit 1)),
       wrap (bin .SubtractInteger (bin .SubtractInteger (.Var vx) (intLit max64)) (intLit 1)),
       wrap (bin .MultiplyInteger (bin .MultiplyInteger (.Var vx) (intLit max64)) (intLit 2)),
       wrap (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit (-1))) (intLit max64)),
       wrap (bin .LessThanInteger (bin .SubtractInteger (.Var vx) (intLit 1)) (intLit max64))]
    for (expr, idx) in cases.zipIdx do
      checkAlphaEq s!"huge constant unchanged {idx}" (integerAlgebra expr) expr
      checkSameEval s!"huge_const_eval_{idx}" expr [[bsLit [7]]]

  test "negative_wrong_literal_type_and_non_integer_not_rewritten" do
    let vx : VarId := ⟨9250, .source, "x"⟩
    let wrongZero : Expr := .Lit (.Integer 0, .AtomicType .TypeBool)
    let wrongLit : Expr := .Lit (.Integer 5, .AtomicType .TypeBool)
    let boolLitExpr : Expr := boolLit true
    let cases : List Expr :=
      [Expr.Let [(vx, intLit 3, false)] (bin .SubtractInteger wrongZero (bin .SubtractInteger wrongZero (.Var vx))),
       Expr.Let [(vx, intLit 3, false)] (bin .AddInteger (bin .AddInteger (.Var vx) wrongLit) (intLit 2)),
       Expr.Let [(vx, intLit 3, false)] (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit 2)) wrongLit),
       Expr.Let [(vx, boolLitExpr, false)] (bin .SubtractInteger (intLit 0) (bin .SubtractInteger (intLit 0) (.Var vx))),
       .App (.Builtin .AddInteger) (intLit 1),
       Expr.Let [(vx, intLit 3, false)] (bin .EqualsInteger (bin .SubtractInteger (.Var vx) (intLit 1)) (intLit 2))]
    for (expr, idx) in cases.zipIdx do
      if idx < 5 then
        checkAlphaEq s!"wrong type / partial unchanged {idx}" (integerAlgebra expr) expr
      else
        checkAlphaEq "cmp (x-1) 2 -> cmp x 3" (integerAlgebra expr)
          (Expr.Let [(vx, intLit 3, false)] (bin .EqualsInteger (.Var vx) (intLit 3)))

  test "negative_non_atomic_operands_not_reordered_and_traces_preserved" do
    let vbs : VarId := ⟨9260, .source, "bs"⟩
    let vy : VarId := ⟨9261, .source, "y"⟩
    let traceA := traced "A" (intLit 5)
    let traceB := traced "B" (intLit 3)
    -- Non-atomic operands must not be reordered in (0 - y) + x, x - (0 - y), or cmp 0 (x - y)
    let nonAtomAddL := Expr.Let [(vy, intLit 2, false)]
      (bin .AddInteger (bin .SubtractInteger (intLit 0) (.Var vy)) traceA)
    checkAlphaEq "non-atomic right in (0 - y) + x unchanged" (integerAlgebra nonAtomAddL) nonAtomAddL

    let nonAtomAddL2 := Expr.Lam vbs
      (bin .AddInteger (bin .SubtractInteger (intLit 0) (idxBs (.Var vbs) (intLit 0))) (idxBs (.Var vbs) (intLit 1)))
    checkAlphaEq "non-atomic indexByteString in (0 - y) + x unchanged" (integerAlgebra nonAtomAddL2) nonAtomAddL2
    checkSameEval "non_atom_idx_order" nonAtomAddL2 [[bsLit [1]], [bsLit []]]

    let nonAtomSubR := Expr.Lam vbs
      (bin .SubtractInteger (idxBs (.Var vbs) (intLit 0)) (bin .SubtractInteger (intLit 0) (idxBs (.Var vbs) (intLit 1))))
    checkAlphaEq "non-atomic indexByteString in x - (0 - y) unchanged" (integerAlgebra nonAtomSubR) nonAtomSubR

    let nonAtomCmp0 := Expr.Lam vbs
      (bin .LessThanInteger (intLit 0) (bin .SubtractInteger (idxBs (.Var vbs) (intLit 0)) (idxBs (.Var vbs) (intLit 1))))
    checkAlphaEq "non-atomic indexByteString in 0 < (x - y) unchanged" (integerAlgebra nonAtomCmp0) nonAtomCmp0

    let tracedCmp := bin .LessThanInteger traceA (bin .AddInteger traceB (intLit 1))
    checkAlphaEq "traced operand unchanged" (integerAlgebra tracedCmp) tracedCmp
    checkSameEval "traced_cmp_order" tracedCmp [[]]

    let errOperand := bin .EqualsInteger (bin .SubtractInteger .Error (intLit 1)) (intLit 2)
    checkAlphaEq "error operand unchanged" (integerAlgebra errOperand) errOperand
    checkSameEval "error_operand" errOperand [[]]

  test "hygiene_and_idempotency" do
    let vbs : VarId := ⟨9270, .source, "bs"⟩
    let shadowed := Expr.Lam vbs
      (Expr.Let [(x, intLit 4, false)]
        (Expr.Let [(x, idxBs (.Var vbs) (intLit 0), false)]
          (bin .LessThanEqualsInteger (bin .AddInteger (.Var x) (intLit 2)) (intLit 10))))
    checkSameEval "shadowed_binders" shadowed [[bsLit [5]], [bsLit [8]], [bsLit [9]], [bsLit []]]
    let once := integerAlgebra shadowed
    let twice := integerAlgebra once
    checkAlphaEq "idempotent" twice once

end Test.MIR.Opt.IntegerAlgebra
