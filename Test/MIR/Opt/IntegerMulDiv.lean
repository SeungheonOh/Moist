import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntegerMulDiv
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.IntegerMulDiv

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def bin (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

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

private def findFirstSetBit (bs : Expr) : Expr :=
  .App (.Builtin .FindFirstSetBit) bs

private def lenBs (bs : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) bs

private def replicateByte (count byte : Expr) : Expr :=
  bin .ReplicateByte count byte

private def sliceBs (start len bs : Expr) : Expr :=
  .App (.App (.App (.Builtin .SliceByteString) start) len) bs

private def encodeUtf8 (s : Expr) : Expr :=
  .App (.Builtin .EncodeUtf8) s

private def unIData (d : Expr) : Expr :=
  .App (.Builtin .UnIData) d

private def unBData (d : Expr) : Expr :=
  .App (.Builtin .UnBData) d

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
  let after := simplifyIntMulDiv before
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

def tests : TestTree := suite "integer mul/div identities" do
  test "positive_add_sub_identities" do
    let vx : VarId := ⟨9300, .source, "x"⟩
    let vy : VarId := ⟨9301, .source, "y"⟩
    let vbs : VarId := ⟨9302, .source, "bs"⟩
    let wrap (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] e)

    -- AddInteger x 0 ⟶ x
    let addR := wrap (bin .AddInteger (.Var vx) (intLit 0))
    checkAlphaEq "add x 0" (simplifyIntMulDiv addR) (wrap (.Var vx))
    checkSameEval "add_r" addR [[bsLit [42]], [bsLit []]]

    -- AddInteger 0 x ⟶ x
    let addL := wrap (bin .AddInteger (intLit 0) (.Var vx))
    checkAlphaEq "add 0 x" (simplifyIntMulDiv addL) (wrap (.Var vx))
    checkSameEval "add_l" addL [[bsLit [42]], [bsLit []]]

    -- SubtractInteger x 0 ⟶ x
    let subR := wrap (bin .SubtractInteger (.Var vx) (intLit 0))
    checkAlphaEq "sub x 0" (simplifyIntMulDiv subR) (wrap (.Var vx))
    checkSameEval "sub_r" subR [[bsLit [42]], [bsLit []]]

    -- SubtractInteger (.Var x) (.Var x) ⟶ 0
    let subSelf := wrap (bin .SubtractInteger (.Var vx) (.Var vx))
    checkAlphaEq "sub x x" (simplifyIntMulDiv subSelf) (wrap (intLit 0))
    checkSameEval "sub_self" subSelf [[bsLit [42]], [bsLit []]]

    -- Distinct variables with different uid must not simplify
    let subDiff := Expr.Let [(vx, intLit 5, false), (vy, intLit 5, false)]
      (bin .SubtractInteger (.Var vx) (.Var vy))
    checkAlphaEq "sub x y unchanged" (simplifyIntMulDiv subDiff) subDiff
    checkSameEval "sub_diff" subDiff [[]]

  test "positive_mul_identities" do
    let vx : VarId := ⟨9310, .source, "x"⟩
    let vbs : VarId := ⟨9311, .source, "bs"⟩
    let wrapVar (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)] e)
    let wrapApp (e : Expr) : Expr := Expr.Lam vbs e

    -- MultiplyInteger x 1 and 1 x ⟶ x (works even on non-pure boundedIntVal App)
    let mulOneR := wrapApp (bin .MultiplyInteger (countSetBits (.Var vbs)) (intLit 1))
    checkAlphaEq "mul (countSetBits bs) 1" (simplifyIntMulDiv mulOneR)
      (wrapApp (countSetBits (.Var vbs)))
    checkSameEval "mul_one_r" mulOneR [[bsLit [0xff, 0x05]], [bsLit []]]

    let mulOneL := wrapApp (bin .MultiplyInteger (intLit 1) (findFirstSetBit (.Var vbs)))
    checkAlphaEq "mul 1 (findFirstSetBit bs)" (simplifyIntMulDiv mulOneL)
      (wrapApp (findFirstSetBit (.Var vbs)))
    checkSameEval "mul_one_l" mulOneL [[bsLit [0x00, 0x80]], [bsLit []]]

    -- MultiplyInteger x (-1) and (-1) x ⟶ SubtractInteger 0 x
    let mulNegOneR := wrapVar (bin .MultiplyInteger (.Var vx) (intLit (-1)))
    checkAlphaEq "mul x (-1)" (simplifyIntMulDiv mulNegOneR)
      (wrapVar (bin .SubtractInteger (intLit 0) (.Var vx)))
    checkSameEval "mul_neg_one_r" mulNegOneR [[bsLit [0xff, 0x01]], [bsLit []]]

    let mulNegOneL := wrapApp (bin .MultiplyInteger (intLit (-1)) (findFirstSetBit (.Var vbs)))
    checkAlphaEq "mul (-1) (findFirstSetBit bs)" (simplifyIntMulDiv mulNegOneL)
      (wrapApp (bin .SubtractInteger (intLit 0) (findFirstSetBit (.Var vbs))))
    checkSameEval "mul_neg_one_l" mulNegOneL [[bsLit [0x00, 0x01]], [bsLit []]]

    -- MultiplyInteger x 0 and 0 x when isPure x && boundedIntVal 64 Γ x ⟶ 0
    let mulZeroR := wrapVar (bin .MultiplyInteger (.Var vx) (intLit 0))
    checkAlphaEq "mul x 0 (pure var)" (simplifyIntMulDiv mulZeroR) (wrapVar (intLit 0))
    checkSameEval "mul_zero_r" mulZeroR [[bsLit [0x0f]], [bsLit []]]

    let mulZeroL := wrapVar (bin .MultiplyInteger (intLit 0) (.Var vx))
    checkAlphaEq "mul 0 x (pure var)" (simplifyIntMulDiv mulZeroL) (wrapVar (intLit 0))
    checkSameEval "mul_zero_l" mulZeroL [[bsLit [0x0f]], [bsLit []]]

    let mulZeroLit := bin .MultiplyInteger (intLit (-12345)) (intLit 0)
    checkAlphaEq "mul lit 0" (simplifyIntMulDiv mulZeroLit) (intLit 0)
    checkSameEval "mul_zero_lit" mulZeroLit [[]]

  test "positive_div_quot_mod_rem_identities" do
    let vx : VarId := ⟨9320, .source, "x"⟩
    let vbs : VarId := ⟨9321, .source, "bs"⟩
    let wrap (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, findFirstSetBit (.Var vbs), false)] e)

    -- DivideInteger / QuotientInteger by 1 ⟶ x
    let div1 := wrap (bin .DivideInteger (.Var vx) (intLit 1))
    checkAlphaEq "div x 1" (simplifyIntMulDiv div1) (wrap (.Var vx))
    checkSameEval "div_one" div1 [[bsLit [0x00]], [bsLit [0x08]], [bsLit []]]

    let quot1 := wrap (bin .QuotientInteger (.Var vx) (intLit 1))
    checkAlphaEq "quot x 1" (simplifyIntMulDiv quot1) (wrap (.Var vx))
    checkSameEval "quot_one" quot1 [[bsLit [0x00]], [bsLit [0x08]], [bsLit []]]

    -- ModInteger / RemainderInteger by 1 when isPure x ⟶ 0
    let mod1 := wrap (bin .ModInteger (.Var vx) (intLit 1))
    checkAlphaEq "mod x 1" (simplifyIntMulDiv mod1) (wrap (intLit 0))
    checkSameEval "mod_one" mod1 [[bsLit [0x00]], [bsLit [0x08]], [bsLit []]]

    let rem1 := wrap (bin .RemainderInteger (.Var vx) (intLit 1))
    checkAlphaEq "rem x 1" (simplifyIntMulDiv rem1) (wrap (intLit 0))
    checkSameEval "rem_one" rem1 [[bsLit [0x00]], [bsLit [0x08]], [bsLit []]]

    -- DivideInteger / QuotientInteger by -1 ⟶ SubtractInteger 0 x (including negative, 0, positive)
    let divNeg1 := wrap (bin .DivideInteger (.Var vx) (intLit (-1)))
    checkAlphaEq "div x (-1)" (simplifyIntMulDiv divNeg1)
      (wrap (bin .SubtractInteger (intLit 0) (.Var vx)))
    checkSameEval "div_neg_one" divNeg1 [[bsLit [0x00]], [bsLit [0x01]], [bsLit [0x80]], [bsLit []]]

    let quotNeg1 := wrap (bin .QuotientInteger (.Var vx) (intLit (-1)))
    checkAlphaEq "quot x (-1)" (simplifyIntMulDiv quotNeg1)
      (wrap (bin .SubtractInteger (intLit 0) (.Var vx)))
    checkSameEval "quot_neg_one" quotNeg1 [[bsLit [0x00]], [bsLit [0x01]], [bsLit [0x80]], [bsLit []]]

    -- ModInteger / RemainderInteger by -1 when isPure x ⟶ 0
    let modNeg1 := wrap (bin .ModInteger (.Var vx) (intLit (-1)))
    checkAlphaEq "mod x (-1)" (simplifyIntMulDiv modNeg1) (wrap (intLit 0))
    checkSameEval "mod_neg_one" modNeg1 [[bsLit [0x00]], [bsLit [0x01]], [bsLit [0x80]], [bsLit []]]

    let remNeg1 := wrap (bin .RemainderInteger (.Var vx) (intLit (-1)))
    checkAlphaEq "rem x (-1)" (simplifyIntMulDiv remNeg1) (wrap (intLit 0))
    checkSameEval "rem_neg_one" remNeg1 [[bsLit [0x00]], [bsLit [0x01]], [bsLit [0x80]], [bsLit []]]

    -- Literal negative, zero, positive with div/quot/mod/rem -1
    for val in [-7, -1, 0, 1, 7] do
      let d := bin .DivideInteger (intLit val) (intLit (-1))
      checkAlphaEq s!"div {val} (-1)" (simplifyIntMulDiv d) (bin .SubtractInteger (intLit 0) (intLit val))
      checkSameEval s!"div_lit_neg1_{val}" d [[]]
      let q := bin .QuotientInteger (intLit val) (intLit (-1))
      checkAlphaEq s!"quot {val} (-1)" (simplifyIntMulDiv q) (bin .SubtractInteger (intLit 0) (intLit val))
      checkSameEval s!"quot_lit_neg1_{val}" q [[]]
      let m := bin .ModInteger (intLit val) (intLit (-1))
      checkAlphaEq s!"mod {val} (-1)" (simplifyIntMulDiv m) (intLit 0)
      checkSameEval s!"mod_lit_neg1_{val}" m [[]]
      let r := bin .RemainderInteger (intLit val) (intLit (-1))
      checkAlphaEq s!"rem {val} (-1)" (simplifyIntMulDiv r) (intLit 0)
      checkSameEval s!"rem_lit_neg1_{val}" r [[]]

  test "positive_boundedIntVal_sources_and_case" do
    let vbs : VarId := ⟨9330, .source, "bs"⟩
    let vflag : VarId := ⟨9331, .source, "flag"⟩
    let vx : VarId := ⟨9332, .source, "x"⟩

    -- LengthOfByteString on boundedByteString sources: Lit, ReplicateByte, SliceByteString, EncodeUtf8
    let lenLit := bin .MultiplyInteger (lenBs (bsLit [1, 2, 3, 4])) (intLit 1)
    checkAlphaEq "len of bsLit * 1" (simplifyIntMulDiv lenLit) (lenBs (bsLit [1, 2, 3, 4]))
    checkSameEval "len_lit" lenLit [[]]

    let lenRep := Expr.Lam vbs
      (bin .DivideInteger (lenBs (replicateByte (intLit 5) (intLit 42))) (intLit (-1)))
    checkAlphaEq "len of replicateByte / (-1)" (simplifyIntMulDiv lenRep)
      (Expr.Lam vbs (bin .SubtractInteger (intLit 0) (lenBs (replicateByte (intLit 5) (intLit 42)))))
    checkSameEval "len_rep" lenRep [[bsLit []]]

    let lenSlice := Expr.Lam vbs
      (bin .AddInteger (lenBs (sliceBs (intLit 0) (intLit 3) (.Var vbs))) (intLit 0))
    checkAlphaEq "len of sliceByteString + 0" (simplifyIntMulDiv lenSlice)
      (Expr.Lam vbs (lenBs (sliceBs (intLit 0) (intLit 3) (.Var vbs))))
    checkSameEval "len_slice" lenSlice [[bsLit [10, 20, 30, 40]], [bsLit [1]]]

    let lenEnc := bin .SubtractInteger (lenBs (encodeUtf8 (strLit "hello"))) (intLit 0)
    checkAlphaEq "len of encodeUtf8 - 0" (simplifyIntMulDiv lenEnc) (lenBs (encodeUtf8 (strLit "hello")))
    checkSameEval "len_enc" lenEnc [[]]

    -- Case whose non-empty alternatives all satisfy boundedIntVal
    let caseExpr := Expr.Lam vflag (Expr.Lam vbs
      (Expr.Let [(vx, Expr.Case (.Var vflag)
          [countSetBits (.Var vbs), lenBs (bsLit [1, 2])], false)]
        (bin .QuotientInteger (.Var vx) (intLit 1))))
    let expectedCase := Expr.Lam vflag (Expr.Lam vbs
      (Expr.Let [(vx, Expr.Case (.Var vflag)
          [countSetBits (.Var vbs), lenBs (bsLit [1, 2])], false)]
        (.Var vx)))
    checkAlphaEq "case boundedIntVal" (simplifyIntMulDiv caseExpr) expectedCase
    checkSameEval "case_bounded" caseExpr
      [[boolLit false, bsLit [0xff]], [boolLit true, bsLit [0xff]], [boolLit false, bsLit []]]

  test "negative_variant_E_huge_int_and_unbounded_not_rewritten" do
    let vx : VarId := ⟨9340, .source, "x"⟩
    let vd : VarId := ⟨9341, .source, "d"⟩
    let vbs : VarId := ⟨9342, .source, "bs"⟩
    let w64 : Int := (2 ^ 64 : Nat)
    let big : Int := (2 ^ 262144 : Nat)

    let hugeCases : List Expr :=
      [Expr.Let [(vx, intLit w64, false)] (bin .AddInteger (.Var vx) (intLit 0)),
       Expr.Let [(vx, intLit (-w64), false)] (bin .SubtractInteger (.Var vx) (intLit 0)),
       Expr.Let [(vx, intLit big, false)] (bin .MultiplyInteger (.Var vx) (intLit 1)),
       Expr.Let [(vx, intLit big, false)] (bin .MultiplyInteger (.Var vx) (intLit 0)),
       Expr.Let [(vx, intLit big, false)] (bin .DivideInteger (.Var vx) (intLit 1)),
       Expr.Let [(vx, intLit big, false)] (bin .DivideInteger (.Var vx) (intLit (-1))),
       Expr.Let [(vx, intLit big, false)] (bin .ModInteger (.Var vx) (intLit (-1))),
       Expr.Let [(vx, intLit big, false)] (bin .SubtractInteger (.Var vx) (.Var vx))]
    for (expr, idx) in hugeCases.zipIdx do
      checkAlphaEq s!"huge int unchanged {idx}" (simplifyIntMulDiv expr) expr
      checkSameEval s!"huge_int_eval_{idx}" expr [[]]

    -- UnIData is unbounded under Variant E (big int fails inside AddInteger/MultiplyInteger/etc.)
    let wrapU (e : Expr) : Expr := Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false)] e)
    let unIDataCases : List Expr :=
      [wrapU (bin .AddInteger (.Var vx) (intLit 0)),
       wrapU (bin .SubtractInteger (.Var vx) (intLit 0)),
       wrapU (bin .SubtractInteger (.Var vx) (.Var vx)),
       wrapU (bin .MultiplyInteger (.Var vx) (intLit 1)),
       wrapU (bin .MultiplyInteger (.Var vx) (intLit (-1))),
       wrapU (bin .MultiplyInteger (.Var vx) (intLit 0)),
       wrapU (bin .DivideInteger (.Var vx) (intLit 1)),
       wrapU (bin .QuotientInteger (.Var vx) (intLit (-1))),
       wrapU (bin .ModInteger (.Var vx) (intLit 1)),
       wrapU (bin .RemainderInteger (.Var vx) (intLit (-1)))]
    for (expr, idx) in unIDataCases.zipIdx do
      checkAlphaEq s!"unIData unchanged {idx}" (simplifyIntMulDiv expr) expr
      checkSameEval s!"unIData_eval_{idx}" expr [[dataLit (.I 5)], [dataLit (.I big)]]

    -- LengthOfByteString of UnBData or unknown ByteString is NOT boundedByteString
    let unboundedLen := Expr.Lam vd (bin .MultiplyInteger (lenBs (unBData (.Var vd))) (intLit 1))
    checkAlphaEq "len of unBData unchanged" (simplifyIntMulDiv unboundedLen) unboundedLen
    checkSameEval "unbounded_len_unbdata" unboundedLen [[dataLit (.B ⟨#[1, 2, 3]⟩)]]

    let unknownLen := Expr.Lam vbs (bin .AddInteger (lenBs (.Var vbs)) (intLit 0))
    checkAlphaEq "len of param bs unchanged" (simplifyIntMulDiv unknownLen) unknownLen
    checkSameEval "unbounded_len_param" unknownLen [[bsLit [1, 2, 3]]]

  test "negative_non_int_and_impure_zero_not_rewritten" do
    let vx : VarId := ⟨9350, .source, "x"⟩
    let vbs : VarId := ⟨9351, .source, "bs"⟩
    let vflag : VarId := ⟨9352, .source, "flag"⟩
    let wrongZero : Expr := .Lit (.Integer 0, .AtomicType .TypeBool)
    let wrongOne : Expr := .Lit (.Integer 1, .AtomicType .TypeBool)
    let wrongNegOne : Expr := .Lit (.Integer (-1), .AtomicType .TypeBool)

    let nonIntCases : List Expr :=
      [Expr.Let [(vx, intLit 3, false)] (bin .AddInteger (.Var vx) wrongZero),
       Expr.Let [(vx, intLit 3, false)] (bin .MultiplyInteger (.Var vx) wrongOne),
       Expr.Let [(vx, intLit 3, false)] (bin .DivideInteger (.Var vx) wrongNegOne),
       Expr.Let [(vx, boolLit true, false)] (bin .AddInteger (.Var vx) (intLit 0)),
       Expr.Let [(vx, bsLit [1, 2], false)] (bin .MultiplyInteger (.Var vx) (intLit 1)),
       Expr.Let [(vx, boolLit true, false)] (bin .SubtractInteger (.Var vx) (.Var vx)),
       .App (.Builtin .MultiplyInteger) (intLit 0),
       -- Empty Case has !alts.isEmpty = false
       Expr.Lam vflag (bin .AddInteger (Expr.Case (.Var vflag) []) (intLit 0))]
    for (expr, idx) in nonIntCases.zipIdx do
      checkAlphaEq s!"non-int / partial unchanged {idx}" (simplifyIntMulDiv expr) expr

    -- Impure zero / mod 1 / rem 1 / mod -1 / rem -1 must NOT drop side effects, traces, or failures
    let tracedMulR := bin .MultiplyInteger (traced "T" (intLit 5)) (intLit 0)
    checkAlphaEq "traced * 0 unchanged" (simplifyIntMulDiv tracedMulR) tracedMulR
    checkSameEval "traced_mul_r" tracedMulR [[]]

    let tracedMulL := bin .MultiplyInteger (intLit 0) (traced "T" (intLit 5))
    checkAlphaEq "0 * traced unchanged" (simplifyIntMulDiv tracedMulL) tracedMulL
    checkSameEval "traced_mul_l" tracedMulL [[]]

    let impureIdxMul := Expr.Lam vbs (bin .MultiplyInteger (idxBs (.Var vbs) (intLit 0)) (intLit 0))
    checkAlphaEq "impure indexByteString * 0 unchanged" (simplifyIntMulDiv impureIdxMul) impureIdxMul
    checkSameEval "impure_idx_mul" impureIdxMul [[bsLit [9]], [bsLit []]]

    let impureCountMul := Expr.Lam vbs (bin .MultiplyInteger (intLit 0) (countSetBits (.Var vbs)))
    checkAlphaEq "0 * impure countSetBits unchanged" (simplifyIntMulDiv impureCountMul) impureCountMul
    checkSameEval "impure_count_mul" impureCountMul [[bsLit [9]], [bsLit []]]

    let impureMod1 := Expr.Lam vbs (bin .ModInteger (idxBs (.Var vbs) (intLit 0)) (intLit 1))
    checkAlphaEq "impure indexByteString % 1 unchanged" (simplifyIntMulDiv impureMod1) impureMod1
    checkSameEval "impure_mod_1" impureMod1 [[bsLit [9]], [bsLit []]]

    let impureRemNeg1 := Expr.Lam vbs (bin .RemainderInteger (idxBs (.Var vbs) (intLit 0)) (intLit (-1)))
    checkAlphaEq "impure indexByteString rem -1 unchanged" (simplifyIntMulDiv impureRemNeg1) impureRemNeg1
    checkSameEval "impure_rem_neg1" impureRemNeg1 [[bsLit [9]], [bsLit []]]

    let impureCaseMod := Expr.Lam vflag (bin .ModInteger (Expr.Case (.Var vflag) [intLit 1, intLit 2]) (intLit 1))
    checkAlphaEq "impure case % 1 unchanged" (simplifyIntMulDiv impureCaseMod) impureCaseMod
    checkSameEval "impure_case_mod" impureCaseMod [[boolLit false], [boolLit true]]

    let errMul := bin .MultiplyInteger .Error (intLit 0)
    checkAlphaEq "error * 0 unchanged" (simplifyIntMulDiv errMul) errMul
    checkSameEval "err_mul" errMul [[]]

    -- Left literal on non-commutative ops (1 / x, 1 % x, 0 - x) must NOT rewrite
    let nonComm := Expr.Let [(vx, intLit 4, false)]
      (bin .DivideInteger (intLit 1) (bin .ModInteger (intLit (-1)) (bin .SubtractInteger (intLit 0) (.Var vx))))
    checkAlphaEq "non-commutative left literals unchanged" (simplifyIntMulDiv nonComm) nonComm
    checkSameEval "non_comm" nonComm [[]]

  test "hygiene_bottom_up_and_idempotency" do
    let vx : VarId := ⟨9360, .source, "x"⟩
    let vbs : VarId := ⟨9361, .source, "bs"⟩
    let vf : VarId := ⟨9362, .source, "f"⟩

    -- Shadowed binder: outer x is unbounded unIData, inner x is bounded CountSetBits
    let shadowed := Expr.Lam vbs
      (Expr.Let [(vx, unIData (dataLit (.I 10)), false)]
        (Expr.Let [(vx, countSetBits (.Var vbs), false)]
          (bin .DivideInteger (bin .AddInteger (.Var vx) (intLit 0)) (intLit (-1)))))
    checkSameEval "shadowed_binders" shadowed [[bsLit [0xff]], [bsLit [0x00]], [bsLit []]]
    let once := simplifyIntMulDiv shadowed
    let twice := simplifyIntMulDiv once
    checkAlphaEq "idempotent shadowed" twice once

    -- Bottom-up chaining inside Fix/Lam
    let chained := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, lenBs (bsLit [1, 2, 3, 4]), false)]
        (bin .MultiplyInteger (bin .QuotientInteger (bin .AddInteger (.Var vx) (intLit 0)) (intLit 1)) (intLit 0))))
    let expectedChained := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, lenBs (bsLit [1, 2, 3, 4]), false)]
        (intLit 0)))
    checkAlphaEq "chained bottom-up inside Fix/Lam" (simplifyIntMulDiv chained) expectedChained
    checkAlphaEq "idempotent chained" (simplifyIntMulDiv expectedChained) expectedChained

end Test.MIR.Opt.IntegerMulDiv
