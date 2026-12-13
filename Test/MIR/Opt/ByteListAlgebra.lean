import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ByteListAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ByteListAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def pairDataLit (k v : Moist.Plutus.Data) : Expr :=
  .Lit (.Pair (.Data k, .Data v), pairDataType)

private def dataListLit (values : List Moist.Plutus.Data) : Expr :=
  .Lit (.dataList values, .TypeOperator (.TypeList dataType))

private def pairDataListLit (entries : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.pairDataList entries, .TypeOperator (.TypeList pairDataType))

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def f1App (builtin : BuiltinFun) (arg : Expr) : Expr :=
  .App (.Force (.Builtin builtin)) arg

private def f1BinApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Force (.Builtin builtin)) left) right

private def f2App (builtin : BuiltinFun) (arg : Expr) : Expr :=
  .App (.Force (.Force (.Builtin builtin))) arg

private def sliceApp (start len bs : Expr) : Expr :=
  .App (.App (.App (.Builtin .SliceByteString) start) len) bs

private def lenBs (bs : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) bs

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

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

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  let optimized := byteListAlgebra original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := byteListAlgebra fn
  let origTerm ← requireTerm (lowerExpr fn)
  let optTerm ← requireTerm (lowerExpr optFn)
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))
    let argTerm ← requireTerm (lowerExpr arg)
    checkEq s!"{label}/{idx}/native"
      (← observeNative (.Apply optTerm argTerm))
      (← observeNative (.Apply origTerm argTerm))

def tests : TestTree := suite "byte-list-algebra" do
  test "positive_shift_and_rotate_zero" do
    -- Literal & alias
    let shiftLit := binApp .ShiftByteString (bsLit [1, 2, 3]) (intLit 0)
    checkAlphaEq "shiftByteString lit 0" (byteListAlgebra shiftLit) (bsLit [1, 2, 3])

    let rotateAlias := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
      (binApp .RotateByteString (.Var x) (intLit 0)))
    checkAlphaEq "rotateByteString unBData alias 0"
      (byteListAlgebra rotateAlias)
      (.Lam d (.Let [(x, .App (.Builtin .UnBData) (.Var d), false)] (.Var x)))

    -- Direct unBData is knownByteString -> shiftByteString (unBData d) 0 -> unBData d
    let shiftUnB := Expr.Lam d (binApp .ShiftByteString (.App (.Builtin .UnBData) (.Var d)) (intLit 0))
    checkAlphaEq "shiftByteString unBData 0"
      (byteListAlgebra shiftUnB)
      (.Lam d (.App (.Builtin .UnBData) (.Var d)))

    -- Case where all branches are knownByteString
    let rotateCase := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [bsLit [1], bsLit [2]], false)]
        (binApp .RotateByteString (.Var x) (intLit 0)))
    checkAlphaEq "rotateByteString case 0"
      (byteListAlgebra rotateCase)
      (.Lam c (.Let [(x, .Case (.Var c) [bsLit [1], bsLit [2]], false)] (.Var x)))

  test "positive_slice_nonpos_and_length_identities" do
    -- sliceByteString start len bs -> #"" (pure total trace-free bs)
    let sliceZero := Expr.Let [(x, bsLit [10, 20, 30], false)]
      (sliceApp (intLit 2) (intLit 0) (.Var x))
    checkAlphaEq "slice len 0 pure"
      (byteListAlgebra sliceZero)
      (.Let [(x, bsLit [10, 20, 30], false)] (bsLit []))

    let sliceNeg := sliceApp (intLit (-5)) (intLit (-3)) (bsLit [1, 2])
    checkAlphaEq "slice neg len pure"
      (byteListAlgebra sliceNeg)
      (bsLit [])

    -- sliceByteString with non-total boundedByteString retains evaluation in Let
    let sliceImpureBs := Expr.Lam d
      (sliceApp (intLit 0) (intLit 0) (sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d))))
    checkAlphaEq "slice non-total bounded bs retains Let"
      (byteListAlgebra sliceImpureBs)
      (.Lam d (.Let [(t1, sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)), false)]
        (bsLit [])))

    -- lengthOfByteString (replicateByte n b) -> n
    let lenRep := lenBs (binApp .ReplicateByte (intLit 16) (intLit 0x41))
    checkAlphaEq "lengthOf (replicateByte 16 65)" (byteListAlgebra lenRep) (intLit 16)

    let lenRepZero := lenBs (binApp .ReplicateByte (intLit 0) (intLit 0))
    checkAlphaEq "lengthOf (replicateByte 0 0)" (byteListAlgebra lenRepZero) (intLit 0)

    let lenRepMax := lenBs (binApp .ReplicateByte (intLit 8192) (intLit 255))
    checkAlphaEq "lengthOf (replicateByte 8192 255)" (byteListAlgebra lenRepMax) (intLit 8192)

    -- lengthOfByteString (consByteString w bs) -> addInteger 1 (lengthOfByteString bs)
    let lenCons := Expr.Let [(x, bsLit [1, 2, 3], false)]
      (lenBs (binApp .ConsByteString (intLit 0xff) (.Var x)))
    checkAlphaEq "lengthOf (consByteString 255 x)"
      (byteListAlgebra lenCons)
      (.Let [(x, bsLit [1, 2, 3], false)] (binApp .AddInteger (intLit 1) (lenBs (.Var x))))

    -- lengthOfByteString (appendByteString a b) -> addInteger (lengthOfByteString a) (lengthOfByteString b)
    let lenAppend := Expr.Let
      [(a, strLit "cardano", false),
       (x, .App (.Builtin .EncodeUtf8) (.Var a), false),
       (y, binApp .ReplicateByte (intLit 5) (intLit 1), false)]
      (lenBs (binApp .AppendByteString (.Var x) (.Var y)))
    checkAlphaEq "lengthOf (appendByteString x y)"
      (byteListAlgebra lenAppend)
      (.Let
        [(a, strLit "cardano", false),
         (x, .App (.Builtin .EncodeUtf8) (.Var a), false),
         (y, binApp .ReplicateByte (intLit 5) (intLit 1), false)]
        (binApp .AddInteger (lenBs (.Var x)) (lenBs (.Var y))))

  test "positive_droplist_and_mkcons_destructor_identities" do
    -- dropList 0 xs -> xs & dropList (-3) xs -> xs
    let dropZero := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (f1BinApp .DropList (intLit 0) (.Var x)))
    checkAlphaEq "dropList 0 (unListData d)"
      (byteListAlgebra dropZero)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)] (.Var x)))

    let dropNeg := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnMapData) (.Var d), false)]
        (f1BinApp .DropList (intLit (-7)) (.Var x)))
    checkAlphaEq "dropList (-7) (unMapData d)"
      (byteListAlgebra dropNeg)
      (.Lam d (.Let [(x, .App (.Builtin .UnMapData) (.Var d), false)] (.Var x)))

    -- Data + DataList with pure/total trace-free operands
    let dList := dataListLit [.I 1, .I 2]
    let dElem := dataLit (.I 0)
    checkAlphaEq "headList (mkCons data dataList) pure"
      (byteListAlgebra (f1App .HeadList (f1BinApp .MkCons dElem dList)))
      dElem
    checkAlphaEq "tailList (mkCons data dataList) pure"
      (byteListAlgebra (f1App .TailList (f1BinApp .MkCons dElem dList)))
      dList
    checkAlphaEq "nullList (mkCons data dataList) pure"
      (byteListAlgebra (f1App .NullList (f1BinApp .MkCons dElem dList)))
      (boolLit false)

    -- Pair Data Data + PairDataList with let-bound variables and MkNilPairData
    let pList := .App (.Builtin .MkNilPairData) unitLit
    let pElem := pairDataLit (.I 1) (.B ⟨#[2]⟩)
    let mkPairProg := Expr.Let [(a, pElem, false), (b, pList, false)]
      (.Constr 0
        [ f1App .HeadList (f1BinApp .MkCons (.Var a) (.Var b))
        , f1App .TailList (f1BinApp .MkCons (.Var a) (.Var b))
        , f1App .NullList (f1BinApp .MkCons (.Var a) (.Var b)) ])
    checkAlphaEq "mkCons PairData + PairDataList"
      (byteListAlgebra mkPairProg)
      (.Let [(a, pElem, false), (b, pList, false)]
        (.Constr 0 [.Var a, .Var b, boolLit false]))

    -- Non-total / tracing h and t retain evaluation in exact h-then-t order
    let impureH := .App (.Builtin .IData) (.App (.Builtin .UnIData) (dataLit (.I 1)))
    let impureT := .App (.Builtin .UnListData) (dataLit (.List [.I 2]))
    checkAlphaEq "headList (mkCons impureH impureT) retains h then t"
      (byteListAlgebra (f1App .HeadList (f1BinApp .MkCons impureH impureT)))
      (.Let [(t1, impureH, false), (t2, impureT, false)] (.Var t1))
    checkAlphaEq "tailList (mkCons impureH impureT) retains h"
      (byteListAlgebra (f1App .TailList (f1BinApp .MkCons impureH impureT)))
      (.Let [(t1, impureH, false)] impureT)
    checkAlphaEq "nullList (mkCons impureH impureT) retains h then t"
      (byteListAlgebra (f1App .NullList (f1BinApp .MkCons impureH impureT)))
      (.Let [(t1, impureH, false)] (.Let [(t2, impureT, false)] (boolLit false)))

    -- Fix/Lam preserved
    let fixProg := Expr.Fix f (.Lam x
      (.Let [(y, bsLit [9], false)] (binApp .ShiftByteString (.Var y) (intLit 0))))
    checkAlphaEq "Fix/Lam preserved"
      (byteListAlgebra fixProg)
      (.Fix f (.Lam x (.Let [(y, bsLit [9], false)] (.Var y))))

  test "negative_unbdata_not_bounded_and_guards" do
    let unbRhs := Expr.App (.Builtin .UnBData) (.Var d)
    check "unBData is knownByteString" (ByteListAlgebra.knownByteString 64 [(x, unbRhs)] (.Var x))
    check "unBData is NOT boundedByteString" (!ByteListAlgebra.boundedByteString 64 [(x, unbRhs)] (.Var x))

    let sliceUnB := Expr.Lam d (Expr.Let [(x, unbRhs, false)] (sliceApp (intLit 0) (intLit 0) (.Var x)))
    let consUnB := Expr.Lam d (Expr.Let [(x, unbRhs, false)] (lenBs (binApp .ConsByteString (intLit 1) (.Var x))))
    let appendUnBL := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (lenBs (binApp .AppendByteString (.Var x) (bsLit [1]))))
    let appendUnBR := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (lenBs (binApp .AppendByteString (bsLit [1]) (.Var x))))

    -- Oversized literal > 65536
    let hugeBs := bsLit (List.replicate 65537 0x41)
    let sliceHuge := sliceApp (intLit 0) (intLit 0) hugeBs
    let consHuge := lenBs (binApp .ConsByteString (intLit 1) hugeBs)
    let appendHuge := lenBs (binApp .AppendByteString hugeBs (bsLit []))

    -- Non-zero shift/rotate, positive slice/dropList, out-of-range int64/word8/replicateByte
    let shiftOne := binApp .ShiftByteString (bsLit [1, 2]) (intLit 1)
    let rotateNeg := binApp .RotateByteString (bsLit [1, 2]) (intLit (-1))
    let slicePos := sliceApp (intLit 0) (intLit 1) (bsLit [1, 2])
    let sliceBadStart := sliceApp (intLit ((2 ^ 63 : Nat) : Int)) (intLit 0) (bsLit [1, 2])
    let sliceBadLen := sliceApp (intLit 0) (intLit (-((2 ^ 63 : Nat) : Int) - 1)) (bsLit [1, 2])
    let repNeg := lenBs (binApp .ReplicateByte (intLit (-1)) (intLit 0))
    let repOver := lenBs (binApp .ReplicateByte (intLit 8193) (intLit 0))
    let repBadByte := lenBs (binApp .ReplicateByte (intLit 4) (intLit 256))
    let repNegByte := lenBs (binApp .ReplicateByte (intLit 4) (intLit (-1)))
    let consBadByte := lenBs (binApp .ConsByteString (intLit 256) (bsLit [1]))
    let dropOne := Expr.Let [(x, dataListLit [.I 1], false)] (f1BinApp .DropList (intLit 1) (.Var x))
    let dropUnknown := Expr.Lam x (f1BinApp .DropList (intLit 0) (.Var x))

    -- mkCons mismatched types and unknown types
    let mkConsMismatch1 := f1App .HeadList (f1BinApp .MkCons (dataLit (.I 1)) (pairDataListLit []))
    let mkConsMismatch2 := f1App .TailList (f1BinApp .MkCons (pairDataLit (.I 1) (.I 2)) (dataListLit []))
    let mkConsMismatch3 := f1App .NullList (f1BinApp .MkCons (intLit 1) (dataListLit []))
    let mkConsUnknown := Expr.Lam x (Expr.Lam y (f1App .HeadList (f1BinApp .MkCons (.Var x) (.Var y))))

    -- Wrong literal type annotation
    let badZeroAnnot := binApp .ShiftByteString (bsLit [1]) (.Lit (.Integer 0, .AtomicType .TypeString))

    for (label, expr) in [
        ("unBData slice", sliceUnB),
        ("unBData cons length", consUnB),
        ("unBData append left length", appendUnBL),
        ("unBData append right length", appendUnBR),
        ("huge bs slice", sliceHuge),
        ("huge bs cons length", consHuge),
        ("huge bs append length", appendHuge),
        ("shift 1", shiftOne),
        ("rotate -1", rotateNeg),
        ("slice len 1", slicePos),
        ("slice bad start int64", sliceBadStart),
        ("slice bad len int64", sliceBadLen),
        ("replicate -1", repNeg),
        ("replicate 8193", repOver),
        ("replicate byte 256", repBadByte),
        ("replicate byte -1", repNegByte),
        ("cons byte 256", consBadByte),
        ("dropList 1", dropOne),
        ("dropList 0 unknown", dropUnknown),
        ("mkCons mismatch Data + PairDataList", mkConsMismatch1),
        ("mkCons mismatch PairData + DataList", mkConsMismatch2),
        ("mkCons mismatch Int + DataList", mkConsMismatch3),
        ("mkCons unknown types", mkConsUnknown),
        ("wrong type annotation 0", badZeroAnnot)] do
      checkAlphaEq label (byteListAlgebra expr) expr

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("shiftByteString 0",
          binApp .ShiftByteString (bsLit [0x12, 0x34, 0x56]) (intLit 0))
      , ("rotateByteString 0",
          binApp .RotateByteString (bsLit [0xab, 0xcd]) (intLit 0))
      , ("sliceByteString neg len pure",
          sliceApp (intLit 2) (intLit (-4)) (bsLit [1, 2, 3]))
      , ("sliceByteString 0 len traced",
          sliceApp (intLit 1) (intLit 0)
            (sliceApp (intLit 0) (intLit 2) (traced "slice-bs" (bsLit [1, 2, 3]))))
      , ("sliceByteString 0 len failing",
          sliceApp (intLit 0) (intLit 0)
            (sliceApp (intLit 0) (intLit 2) (.App (.Builtin .UnBData) (dataLit (.I 9)))))
      , ("lengthOf replicateByte 5 65",
          lenBs (binApp .ReplicateByte (intLit 5) (intLit 65)))
      , ("lengthOf replicateByte 0 0",
          lenBs (binApp .ReplicateByte (intLit 0) (intLit 0)))
      , ("lengthOf consByteString traced",
          lenBs (binApp .ConsByteString (intLit 42)
            (sliceApp (intLit 0) (intLit 2) (traced "cons-bs" (bsLit [1, 2, 3])))))
      , ("lengthOf appendByteString traced",
          lenBs (binApp .AppendByteString
            (sliceApp (intLit 0) (intLit 2) (traced "app-a" (bsLit [1, 2, 3])))
            (sliceApp (intLit 0) (intLit 3) (traced "app-b" (bsLit [4, 5, 6, 7])))))
      , ("lengthOf appendByteString error in second",
          lenBs (binApp .AppendByteString
            (sliceApp (intLit 0) (intLit 2) (traced "app-ok" (bsLit [1, 2, 3])))
            (sliceApp (intLit 0) (intLit 2) (.App (.Builtin .UnBData) (dataLit (.I 1))))))
      , ("dropList 0",
          f1BinApp .DropList (intLit 0) (dataListLit [.I 10, .I 20]))
      , ("dropList -5",
          f1BinApp .DropList (intLit (-5)) (pairDataListLit [(.I 1, .I 2)]))
      , ("headList mkCons pure",
          f1App .HeadList (f1BinApp .MkCons (dataLit (.I 7)) (dataListLit [.I 8])))
      , ("tailList mkCons pure",
          f1App .TailList (f1BinApp .MkCons (dataLit (.I 7)) (dataListLit [.I 8])))
      , ("nullList mkCons pure",
          f1App .NullList (f1BinApp .MkCons (dataLit (.I 7)) (dataListLit [.I 8])))
      , ("headList mkCons tracing h then t",
          f1App .HeadList (f1BinApp .MkCons
            (.App (.Builtin .IData) (traced "h-trace" (intLit 7)))
            (.App (.Builtin .UnListData) (traced "t-trace" (dataLit (.List [.I 8]))))))
      , ("tailList mkCons tracing h then failing t",
          f1App .TailList (f1BinApp .MkCons
            (.App (.Builtin .IData) (traced "h-trace" (intLit 7)))
            (.App (.Builtin .UnListData) (traced "t-fail" (dataLit (.I 8))))))
      , ("nullList mkCons tracing h then t",
          f1App .NullList (f1BinApp .MkCons
            (.App (.Builtin .IData) (traced "h-trace" (intLit 7)))
            (.App (.Builtin .UnListData) (traced "t-trace" (dataLit (.List [.I 8]))))))
      , ("headList mkCons failing h skips t trace",
          f1App .HeadList (f1BinApp .MkCons
            (.App (.Builtin .IData) (traced "h-err" .Error))
            (.App (.Builtin .UnListData) (traced "t-should-not-run" (dataLit (.List [.I 8]))))))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda on Data: tests small, oversized (>65536), and wrong-type data values
    let openBsFn := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
        (.Constr 0
          [ binApp .ShiftByteString (.Var x) (intLit 0)
          , binApp .RotateByteString (.Var x) (intLit 0)
          , sliceApp (intLit 0) (intLit 0) (.Var x)
          , lenBs (binApp .ConsByteString (intLit 1) (.Var x))
          , lenBs (binApp .AppendByteString (.Var x) (bsLit [1])) ]))
    checkAppTraceAndNative "open_unBData" openBsFn
      [ dataLit (.B ⟨#[1, 2, 3]⟩)
      , dataLit (.B ⟨#[]⟩)
      , dataLit (.B ⟨Array.replicate 65537 0x41⟩)
      , dataLit (.I 42) ]

    -- Open lambda for mkCons / dropList
    let openListFn := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (.Constr 0
          [ f1BinApp .DropList (intLit 0) (.Var x)
          , f1App .HeadList (f1BinApp .MkCons (dataLit (.I 99)) (.Var x))
          , f1App .TailList (f1BinApp .MkCons (dataLit (.I 99)) (.Var x))
          , f1App .NullList (f1BinApp .MkCons (dataLit (.I 99)) (.Var x)) ]))
    checkAppTraceAndNative "open_unListData" openListFn
      [ dataLit (.List [.I 1, .I 2])
      , dataLit (.List [])
      , dataLit (.I 42) ]

end Test.MIR.Opt.ByteListAlgebra
