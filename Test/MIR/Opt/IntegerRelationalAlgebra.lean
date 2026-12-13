import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntegerRelationalAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.IntegerRelationalAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def bin (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def neg0 (e : Expr) : Expr :=
  bin .SubtractInteger (intLit 0) e

private def bsLit (values : List UInt8) : Expr :=
  .Lit (.ByteString ⟨values.toArray⟩, .AtomicType .TypeByteString)

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

private def idxBs (bs idx : Expr) : Expr :=
  bin .IndexByteString bs idx

private def countSetBits (bs : Expr) : Expr :=
  .App (.Builtin .CountSetBits) bs

private def lenBs (bs : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) bs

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
  let after := simplifyIntRelational before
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

def tests : TestTree := suite "integer-relational-algebra" do
  test "rule1_reflexive_var_comparisons" do
    let vx : VarId := ⟨9500, .source, "x"⟩
    let vbs : VarId := ⟨9501, .source, "bs"⟩
    let vflag : VarId := ⟨9502, .source, "flag"⟩

    -- LessThanInteger (.Var x) (.Var x) under boundedIntVal ⟶ False
    let ltIdx := Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
      (bin .LessThanInteger (.Var vx) (.Var vx)))
    checkAlphaEq "lt x x (idxBs) -> false" (simplifyIntRelational ltIdx)
      (.Lam vbs (.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] (boolLit false)))
    checkSameEval "lt_idx" ltIdx [[bsLit [42]], [bsLit []]]

    -- LessThanEqualsInteger (.Var x) (.Var x) under boundedIntVal (CountSetBits) ⟶ True
    let leBits := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .LessThanEqualsInteger (.Var vx) (.Var vx)))
    checkAlphaEq "le x x (countSetBits) -> true" (simplifyIntRelational leBits)
      (.Lam vbs (.Let [(vx, countSetBits (.Var vbs), false)] (boolLit true)))
    checkSameEval "le_bits" leBits [[bsLit [0xff, 0x01]], [bsLit []]]

    -- LengthOfByteString on bounded ByteString literal & Case of boundedIntVal arms
    let leCase := Expr.Lam vflag (Expr.Lam vbs
      (Expr.Let [(vx, Expr.Case (.Var vflag)
          [lenBs (bsLit [1, 2, 3]), idxBs (.Var vbs) (intLit 0)], false)]
        (bin .LessThanEqualsInteger (.Var vx) (.Var vx))))
    checkAlphaEq "le x x (case boundedIntVal) -> true" (simplifyIntRelational leCase)
      (.Lam vflag (.Lam vbs
        (.Let [(vx, Expr.Case (.Var vflag)
            [lenBs (bsLit [1, 2, 3]), idxBs (.Var vbs) (intLit 0)], false)]
          (boolLit true))))
    checkSameEval "le_case" leCase
      [[boolLit false, bsLit [5]], [boolLit true, bsLit [5]], [boolLit true, bsLit []]]

    -- EqualsInteger (.Var x) (.Var x) is intentionally omitted (already handled by shapeDCE)
    let eqRefl := Expr.Let [(vx, intLit 7, false)] (bin .EqualsInteger (.Var vx) (.Var vx))
    checkAlphaEq "eq x x unchanged" (simplifyIntRelational eqRefl) eqRefl
    checkSameEval "eq_refl" eqRefl [[]]

  test "rule2_negated_operand_comparison_normalization" do
    let vx : VarId := ⟨9510, .source, "x"⟩
    let vy : VarId := ⟨9511, .source, "y"⟩
    let vbs : VarId := ⟨9512, .source, "bs"⟩
    let wrap2 (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let
        [(vx, idxBs (.Var vbs) (intLit 0), false),
         (vy, idxBs (.Var vbs) (intLit 1), false)] e)

    -- 2a: (0 - x) cmp (0 - y) with atomic .Var operands
    let eqNegNeg := wrap2 (bin .EqualsInteger (neg0 (.Var vx)) (neg0 (.Var vy)))
    checkAlphaEq "eq (0-x) (0-y) -> eq x y" (simplifyIntRelational eqNegNeg)
      (wrap2 (bin .EqualsInteger (.Var vx) (.Var vy)))
    checkSameEval "eq_neg_neg" eqNegNeg
      [[bsLit [5, 5]], [bsLit [5, 8]], [bsLit [5]]]

    let ltNegNeg := wrap2 (bin .LessThanInteger (neg0 (.Var vx)) (neg0 (.Var vy)))
    checkAlphaEq "lt (0-x) (0-y) -> lt y x" (simplifyIntRelational ltNegNeg)
      (wrap2 (bin .LessThanInteger (.Var vy) (.Var vx)))
    checkSameEval "lt_neg_neg" ltNegNeg
      [[bsLit [3, 7]], [bsLit [7, 7]], [bsLit [9, 2]], [bsLit []]]

    let leNegNeg := wrap2 (bin .LessThanEqualsInteger (neg0 (.Var vx)) (neg0 (.Var vy)))
    checkAlphaEq "le (0-x) (0-y) -> le y x" (simplifyIntRelational leNegNeg)
      (wrap2 (bin .LessThanEqualsInteger (.Var vy) (.Var vx)))
    checkSameEval "le_neg_neg" leNegNeg
      [[bsLit [3, 7]], [bsLit [7, 7]], [bsLit [9, 2]]]

    -- 2a: (0 - x) cmp (0 - y) with atomic .Var and bounded .Lit operands
    let ltVarLit := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .LessThanInteger (neg0 (.Var vx)) (neg0 (intLit 3))))
    checkAlphaEq "lt (0-x) (0-3) -> lt 3 x" (simplifyIntRelational ltVarLit)
      (.Lam vbs (.Let [(vx, countSetBits (.Var vbs), false)]
        (bin .LessThanInteger (intLit 3) (.Var vx))))
    checkSameEval "lt_var_lit" ltVarLit [[bsLit []], [bsLit [0x07]], [bsLit [0x0f]]]

    let leLitVar := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .LessThanEqualsInteger (neg0 (intLit 3)) (neg0 (.Var vx))))
    checkAlphaEq "le (0-3) (0-x) -> le x 3" (simplifyIntRelational leLitVar)
      (.Lam vbs (.Let [(vx, countSetBits (.Var vbs), false)]
        (bin .LessThanEqualsInteger (.Var vx) (intLit 3))))
    checkSameEval "le_lit_var" leLitVar [[bsLit []], [bsLit [0x07]], [bsLit [0x0f]]]

    -- 2a + Rule 1 single-pass composition: LessThanInteger (0 - x) (0 - x) ⟶ False
    let ltNegSelf := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .LessThanInteger (neg0 (.Var vx)) (neg0 (.Var vx))))
    checkAlphaEq "lt (0-x) (0-x) -> false in one pass" (simplifyIntRelational ltNegSelf)
      (.Lam vbs (.Let [(vx, countSetBits (.Var vbs), false)] (boolLit false)))
    checkSameEval "lt_neg_self" ltNegSelf [[bsLit [0x55]], [bsLit []]]

    -- 2b: (0 - x) cmp k and k cmp (0 - x) (including impure/failing x like idxBs)
    let wrap1 (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, intLit 0, false)] e)
    let impX := idxBs (.Var vbs) (intLit 0)

    for (k, negK) in [(5, -5), (-5, 5), (0, 0)] do
      let eqR := Expr.Lam vbs (bin .EqualsInteger (neg0 impX) (intLit k))
      checkAlphaEq s!"eq (0-x) {k}" (simplifyIntRelational eqR)
        (.Lam vbs (bin .EqualsInteger impX (intLit negK)))
      checkSameEval s!"eq_neg_k_{k}" eqR [[bsLit [5]], [bsLit [0]], [bsLit []]]

      let eqL := Expr.Lam vbs (bin .EqualsInteger (intLit k) (neg0 impX))
      checkAlphaEq s!"eq {k} (0-x)" (simplifyIntRelational eqL)
        (.Lam vbs (bin .EqualsInteger impX (intLit negK)))
      checkSameEval s!"eq_k_neg_{k}" eqL [[bsLit [5]], [bsLit [0]], [bsLit []]]

      let ltR := Expr.Lam vbs (bin .LessThanInteger (neg0 impX) (intLit k))
      checkAlphaEq s!"lt (0-x) {k}" (simplifyIntRelational ltR)
        (.Lam vbs (bin .LessThanInteger (intLit negK) impX))
      checkSameEval s!"lt_neg_k_{k}" ltR [[bsLit [4]], [bsLit [5]], [bsLit [6]], [bsLit []]]

      let ltL := Expr.Lam vbs (bin .LessThanInteger (intLit k) (neg0 impX))
      checkAlphaEq s!"lt {k} (0-x)" (simplifyIntRelational ltL)
        (.Lam vbs (bin .LessThanInteger impX (intLit negK)))
      checkSameEval s!"lt_k_neg_{k}" ltL [[bsLit [4]], [bsLit [5]], [bsLit [6]], [bsLit []]]

      let leR := Expr.Lam vbs (bin .LessThanEqualsInteger (neg0 impX) (intLit k))
      checkAlphaEq s!"le (0-x) {k}" (simplifyIntRelational leR)
        (.Lam vbs (bin .LessThanEqualsInteger (intLit negK) impX))
      checkSameEval s!"le_neg_k_{k}" leR [[bsLit [4]], [bsLit [5]], [bsLit [6]], [bsLit []]]

      let leL := Expr.Lam vbs (bin .LessThanEqualsInteger (intLit k) (neg0 impX))
      checkAlphaEq s!"le {k} (0-x)" (simplifyIntRelational leL)
        (.Lam vbs (bin .LessThanEqualsInteger impX (intLit negK)))
      checkSameEval s!"le_k_neg_{k}" leL [[bsLit [4]], [bsLit [5]], [bsLit [6]], [bsLit []]]

    -- Suppress unused warning on wrap1 if not used
    let _ := wrap1 (intLit 0)

  test "rule3_mul_nonzero_const_equals_zero" do
    let vx : VarId := ⟨9520, .source, "x"⟩
    let vbs : VarId := ⟨9521, .source, "bs"⟩
    let impX := idxBs (.Var vbs) (intLit 0)

    -- All 4 symmetric forms with positive and negative nonzero constants and impure idxBs
    let eq1 := Expr.Lam vbs (bin .EqualsInteger (bin .MultiplyInteger impX (intLit 7)) (intLit 0))
    checkAlphaEq "eq (x * 7) 0 -> eq x 0" (simplifyIntRelational eq1)
      (.Lam vbs (bin .EqualsInteger impX (intLit 0)))
    checkSameEval "mul_zero_eq1" eq1 [[bsLit [0]], [bsLit [3]], [bsLit []]]

    let eq2 := Expr.Lam vbs (bin .EqualsInteger (bin .MultiplyInteger (intLit (-3)) impX) (intLit 0))
    checkAlphaEq "eq (-3 * x) 0 -> eq x 0" (simplifyIntRelational eq2)
      (.Lam vbs (bin .EqualsInteger impX (intLit 0)))
    checkSameEval "mul_zero_eq2" eq2 [[bsLit [0]], [bsLit [3]], [bsLit []]]

    let eq3 := Expr.Lam vbs (bin .EqualsInteger (intLit 0) (bin .MultiplyInteger impX (intLit 9)))
    checkAlphaEq "eq 0 (x * 9) -> eq x 0" (simplifyIntRelational eq3)
      (.Lam vbs (bin .EqualsInteger impX (intLit 0)))
    checkSameEval "mul_zero_eq3" eq3 [[bsLit [0]], [bsLit [3]], [bsLit []]]

    let eq4 := Expr.Lam vbs (bin .EqualsInteger (intLit 0) (bin .MultiplyInteger (intLit (-11)) (.Var vx)))
    let eq4Wrapped := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .EqualsInteger (intLit 0) (bin .MultiplyInteger (intLit (-11)) (.Var vx))))
    checkAlphaEq "eq 0 (-11 * x) -> eq x 0" (simplifyIntRelational eq4Wrapped)
      (.Lam vbs (.Let [(vx, countSetBits (.Var vbs), false)]
        (bin .EqualsInteger (.Var vx) (intLit 0))))
    checkSameEval "mul_zero_eq4" eq4Wrapped [[bsLit []], [bsLit [0x01]]]
    let _ := eq4

  test "rule4_subtract_negated_pair" do
    let vx : VarId := ⟨9530, .source, "x"⟩
    let vy : VarId := ⟨9531, .source, "y"⟩
    let vbs : VarId := ⟨9532, .source, "bs"⟩
    let wrap2 (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let
        [(vx, idxBs (.Var vbs) (intLit 0), false),
         (vy, idxBs (.Var vbs) (intLit 1), false)] e)

    let subVV := wrap2 (bin .SubtractInteger (neg0 (.Var vx)) (neg0 (.Var vy)))
    checkAlphaEq "(0-x) - (0-y) -> y - x" (simplifyIntRelational subVV)
      (wrap2 (bin .SubtractInteger (.Var vy) (.Var vx)))
    checkSameEval "sub_vv" subVV [[bsLit [10, 3]], [bsLit [3, 10]], [bsLit [5]]]

    let subVL := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .SubtractInteger (neg0 (.Var vx)) (neg0 (intLit 12))))
    checkAlphaEq "(0-x) - (0-12) -> 12 - x" (simplifyIntRelational subVL)
      (.Lam vbs (.Let [(vx, countSetBits (.Var vbs), false)]
        (bin .SubtractInteger (intLit 12) (.Var vx))))
    checkSameEval "sub_vl" subVL [[bsLit [0xff]], [bsLit []]]

  test "negative_guards" do
    let vx : VarId := ⟨9540, .source, "x"⟩
    let vy : VarId := ⟨9541, .source, "y"⟩
    let vd : VarId := ⟨9542, .source, "d"⟩
    let vbs : VarId := ⟨9543, .source, "bs"⟩
    let vflag : VarId := ⟨9544, .source, "flag"⟩
    let w64 : Int := (2 ^ 64 : Nat)
    let big : Int := (2 ^ 262144 : Nat)

    -- 1. Impure / non-total / tracing / non-var guards in (0-x) cmp (0-y) & (0-x) - (0-y)
    let impCmpLt := Expr.Lam vbs
      (bin .LessThanInteger (neg0 (idxBs (.Var vbs) (intLit 0))) (neg0 (idxBs (.Var vbs) (intLit 1))))
    let impCmpEq := Expr.Lam vbs
      (bin .EqualsInteger (neg0 (idxBs (.Var vbs) (intLit 0))) (neg0 (idxBs (.Var vbs) (intLit 1))))
    let tracedCase := Expr.Case (traced "A" (boolLit true)) [intLit 1, intLit 2]
    let tracedCmp := bin .LessThanInteger (neg0 tracedCase) (neg0 (intLit 3))
    let nonAtomSub := Expr.Lam vflag
      (bin .SubtractInteger
        (neg0 (Expr.Case (.Var vflag) [intLit 1, intLit 2]))
        (neg0 (intLit 3)))
    let impSub := Expr.Lam vbs
      (bin .SubtractInteger (neg0 (idxBs (.Var vbs) (intLit 0))) (neg0 (idxBs (.Var vbs) (intLit 1))))

    -- 2. Rule 3 k = 0 and k.natAbs >= 2^64 guards
    let mulZero := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .EqualsInteger (bin .MultiplyInteger (.Var vx) (intLit 0)) (intLit 0)))
    let mulHugePos := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .EqualsInteger (bin .MultiplyInteger (.Var vx) (intLit w64)) (intLit 0)))
    let mulHugeNeg := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .EqualsInteger (bin .MultiplyInteger (intLit (-w64)) (.Var vx)) (intLit 0)))
    let mulNonZeroTarget := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .EqualsInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 1)))

    -- 3. Rule 2b k.natAbs >= 2^64 guards
    let cmpHugeKPos := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .LessThanInteger (neg0 (.Var vx)) (intLit w64)))
    let cmpHugeKNeg := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .EqualsInteger (intLit (-w64)) (neg0 (.Var vx))))

    -- 4. Unbounded UnIData & unknown lambda param & huge var guards across all rules
    let unIDataWrap (e : Expr) : Expr :=
      Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false), (vy, intLit 2, false)] e)
    let unIDataLtRefl := unIDataWrap (bin .LessThanInteger (.Var vx) (.Var vx))
    let unIDataLeRefl := unIDataWrap (bin .LessThanEqualsInteger (.Var vx) (.Var vx))
    let unIDataNegCmp := unIDataWrap (bin .LessThanInteger (neg0 (.Var vx)) (intLit 5))
    let unIDataNegBoth := unIDataWrap (bin .LessThanInteger (neg0 (.Var vx)) (neg0 (.Var vy)))
    let unIDataMulZero := unIDataWrap (bin .EqualsInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 0))
    let unIDataNegSub := unIDataWrap (bin .SubtractInteger (neg0 (.Var vx)) (neg0 (.Var vy)))

    let unknownParamLt := Expr.Lam vx (bin .LessThanInteger (.Var vx) (.Var vx))
    let distinctVarsLt := Expr.Let [(vx, intLit 5, false), (vy, intLit 5, false)]
      (bin .LessThanInteger (.Var vx) (.Var vy))
    let wrongLitType := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .LessThanInteger (neg0 (.Var vx)) (.Lit (.Integer 5, .AtomicType .TypeBool))))
    let partialCmp := .App (.Builtin .LessThanInteger) (intLit 0)

    for (label, expr) in [
        ("impure idxBs in lt (0-x) (0-y)", impCmpLt),
        ("impure idxBs in eq (0-x) (0-y)", impCmpEq),
        ("traced Case in lt (0-x) (0-y)", tracedCmp),
        ("non-atom Case in (0-x) - (0-y)", nonAtomSub),
        ("impure idxBs in (0-x) - (0-y)", impSub),
        ("mul by 0 in eq (x*0) 0", mulZero),
        ("mul by 2^64 in eq (x*2^64) 0", mulHugePos),
        ("mul by -2^64 in eq (-2^64*x) 0", mulHugeNeg),
        ("eq (x*3) 1 non-zero target", mulNonZeroTarget),
        ("lt (0-x) 2^64", cmpHugeKPos),
        ("eq (-2^64) (0-x)", cmpHugeKNeg),
        ("unIData lt x x", unIDataLtRefl),
        ("unIData le x x", unIDataLeRefl),
        ("unIData lt (0-x) 5", unIDataNegCmp),
        ("unIData lt (0-x) (0-y)", unIDataNegBoth),
        ("unIData eq (x*3) 0", unIDataMulZero),
        ("unIData (0-x) - (0-y)", unIDataNegSub),
        ("unknown param lt x x", unknownParamLt),
        ("distinct vars lt x y", distinctVarsLt),
        ("wrong lit type", wrongLitType),
        ("partial builtin", partialCmp)] do
      checkAlphaEq label (simplifyIntRelational expr) expr

    checkSameEval "neg_imp_cmp_lt" impCmpLt [[bsLit [1]], [bsLit [1, 2]]]
    checkSameEval "neg_traced_cmp" tracedCmp [[]]
    checkSameEval "neg_mul_zero" mulZero [[bsLit [0xff]], [bsLit []]]
    checkSameEval "neg_mul_huge" mulHugePos [[bsLit [0xff]], [bsLit []]]
    checkSameEval "neg_unidata_lt" unIDataLtRefl [[dataLit (.I 5)], [dataLit (.I big)]]
    checkSameEval "neg_unidata_mul" unIDataMulZero [[dataLit (.I 0)], [dataLit (.I big)]]
    checkSameEval "neg_unidata_negcmp" unIDataNegCmp [[dataLit (.I 5)], [dataLit (.I big)]]

  test "hygiene_and_idempotency" do
    let vx : VarId := ⟨9550, .source, "x"⟩
    let vy : VarId := ⟨9551, .source, "y"⟩
    let vbs : VarId := ⟨9552, .source, "bs"⟩
    let vd : VarId := ⟨9553, .source, "d"⟩
    let vf : VarId := ⟨9554, .source, "f"⟩
    let big : Int := (2 ^ 262144 : Nat)

    -- Shadowed binder: outer x is unbounded, inner x is bounded
    let shadowed1 := Expr.Lam vd (Expr.Lam vbs
      (Expr.Let [(vx, unIData (.Var vd), false)]
        (Expr.Let [(vx, countSetBits (.Var vbs), false)]
          (bin .LessThanInteger (neg0 (.Var vx)) (neg0 (.Var vx))))))
    checkSameEval "shadowed_inner_bounded" shadowed1
      [[dataLit (.I big), bsLit [0xff]], [dataLit (.I 1), bsLit []]]
    let once1 := simplifyIntRelational shadowed1
    checkAlphaEq "idempotent shadowed1" (simplifyIntRelational once1) once1

    -- Shadowed binder: outer x is bounded, inner x is unbounded (must NOT rewrite inner x!)
    let shadowed2 := Expr.Lam vd
      (Expr.Let [(vx, intLit 5, false)]
        (Expr.Let [(vx, unIData (.Var vd), false)]
          (bin .EqualsInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 0))))
    checkSameEval "shadowed_inner_unbounded" shadowed2
      [[dataLit (.I 0)], [dataLit (.I 5)], [dataLit (.I big)]]
    checkAlphaEq "shadowed inner unbounded unchanged" (simplifyIntRelational shadowed2) shadowed2

    -- Fix/Lam preservation + idempotency across combined rewrites
    let fixProg := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, countSetBits (.Var vbs), false),
                 (vy, idxBs (.Var vbs) (intLit 0), false)]
        (Expr.Constr 0
          [ bin .LessThanInteger (neg0 (.Var vx)) (neg0 (.Var vx))
          , bin .LessThanEqualsInteger (neg0 (.Var vx)) (intLit (-1))
          , bin .EqualsInteger (bin .MultiplyInteger (.Var vx) (intLit 5)) (intLit 0)
          , bin .SubtractInteger (neg0 (.Var vx)) (neg0 (.Var vy)) ])))
    let expectedFix := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, countSetBits (.Var vbs), false),
                 (vy, idxBs (.Var vbs) (intLit 0), false)]
        (Expr.Constr 0
          [ boolLit false
          , bin .LessThanEqualsInteger (intLit 1) (.Var vx)
          , bin .EqualsInteger (.Var vx) (intLit 0)
          , bin .SubtractInteger (.Var vy) (.Var vx) ])))
    let onceFix := simplifyIntRelational fixProg
    checkAlphaEq "Fix/Lam combined rewrite" onceFix expectedFix
    checkAlphaEq "idempotent Fix/Lam" (simplifyIntRelational onceFix) onceFix

end Test.MIR.Opt.IntegerRelationalAlgebra
