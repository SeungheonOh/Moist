import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.Constants
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.ExtendedConstants

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (datum : Moist.Plutus.Data) : Expr :=
  .Lit (.Data datum, .AtomicType .TypeData)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def intType : BuiltinType := .AtomicType .TypeInteger
private def boolType : BuiltinType := .AtomicType .TypeBool
private def intListType : BuiltinType := .TypeOperator (.TypeList intType)

private def app1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin b) a1

private def app2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Builtin b) a1) a2

private def app3 (b : BuiltinFun) (a1 a2 a3 : Expr) : Expr :=
  .App (.App (.App (.Builtin b) a1) a2) a3

private def forceApp1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Force (.Builtin b)) a1

private def forceApp2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Force (.Builtin b)) a1) a2

private def force2App1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Force (.Force (.Builtin b))) a1

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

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

private def segment (e : Expr) : Expr :=
  Advanced.foldDataConstructors (Advanced.constantFold e)

private def positiveConstantFoldCases : List (String × Expr × Expr) :=
  [ ("ConsByteString",
      app2 .ConsByteString (intLit 65) (bsLit [66, 67]),
      bsLit [65, 66, 67]),
    ("SliceByteString",
      app3 .SliceByteString (intLit 1) (intLit 2) (bsLit [10, 20, 30, 40]),
      bsLit [20, 30]),
    ("IndexByteString",
      app2 .IndexByteString (bsLit [10, 20, 30]) (intLit 1),
      intLit 20),
    ("LessThanByteString/true",
      app2 .LessThanByteString (bsLit [1, 2]) (bsLit [1, 3]),
      boolLit true),
    ("LessThanByteString/false",
      app2 .LessThanByteString (bsLit [1, 3]) (bsLit [1, 2]),
      boolLit false),
    ("LessThanEqualsByteString/true",
      app2 .LessThanEqualsByteString (bsLit [1, 2]) (bsLit [1, 2]),
      boolLit true),
    ("IntegerToByteString/be",
      app3 .IntegerToByteString (boolLit true) (intLit 2) (intLit 258),
      bsLit [1, 2]),
    ("IntegerToByteString/le",
      app3 .IntegerToByteString (boolLit false) (intLit 2) (intLit 258),
      bsLit [2, 1]),
    ("ByteStringToInteger/be",
      app2 .ByteStringToInteger (boolLit true) (bsLit [1, 2]),
      intLit 258),
    ("ByteStringToInteger/le",
      app2 .ByteStringToInteger (boolLit false) (bsLit [2, 1]),
      intLit 258),
    ("AndByteString/nopad",
      app3 .AndByteString (boolLit false) (bsLit [0x0F, 0xF0]) (bsLit [0x33]),
      bsLit [0x03]),
    ("AndByteString/pad",
      app3 .AndByteString (boolLit true) (bsLit [0x0F, 0xF0]) (bsLit [0x33]),
      bsLit [0x03, 0xF0]),
    ("OrByteString/pad",
      app3 .OrByteString (boolLit true) (bsLit [0x0F, 0xF0]) (bsLit [0x30]),
      bsLit [0x3F, 0xF0]),
    ("XorByteString/nopad",
      app3 .XorByteString (boolLit false) (bsLit [0xFF, 0xAA]) (bsLit [0x0F]),
      bsLit [0xF0]),
    ("ComplementByteString",
      app1 .ComplementByteString (bsLit [0x00, 0xFF, 0x55]),
      bsLit [0xFF, 0x00, 0xAA]),
    ("ReadBit/true",
      app2 .ReadBit (bsLit [0x01, 0x00]) (intLit 8),
      boolLit true),
    ("ReadBit/false",
      app2 .ReadBit (bsLit [0x01, 0x00]) (intLit 0),
      boolLit false),
    ("ReplicateByte",
      app2 .ReplicateByte (intLit 4) (intLit 0xAB),
      bsLit [0xAB, 0xAB, 0xAB, 0xAB]),
    ("ShiftByteString/left",
      app2 .ShiftByteString (bsLit [0x01, 0x02]) (intLit 4),
      bsLit [0x10, 0x20]),
    ("ShiftByteString/right",
      app2 .ShiftByteString (bsLit [0x10, 0x20]) (intLit (-4)),
      bsLit [0x01, 0x02]),
    ("RotateByteString/left",
      app2 .RotateByteString (bsLit [0x80, 0x01]) (intLit 1),
      bsLit [0x00, 0x03]),
    ("CountSetBits",
      app1 .CountSetBits (bsLit [0x0F, 0x03]),
      intLit 6),
    ("FindFirstSetBit/present",
      app1 .FindFirstSetBit (bsLit [0x01, 0x00]),
      intLit 8),
    ("FindFirstSetBit/absent",
      app1 .FindFirstSetBit (bsLit [0x00, 0x00]),
      intLit (-1)),
    ("SerializeData",
      app1 .SerializeData (dataLit (.I 42)),
      .Lit (.ByteString (Moist.CEK.serialiseData (.I 42)), .AtomicType .TypeByteString)),
    ("EqualsData/true",
      app2 .EqualsData (dataLit (.Constr 1 [.I 7])) (dataLit (.Constr 1 [.I 7])),
      boolLit true),
    ("EqualsData/false",
      app2 .EqualsData (dataLit (.I 7)) (dataLit (.B ⟨#[7]⟩)),
      boolLit false),
    ("UnIData",
      app1 .UnIData (dataLit (.I (-17))),
      intLit (-17)),
    ("UnBData",
      app1 .UnBData (dataLit (.B ⟨#[1, 2, 3]⟩)),
      bsLit [1, 2, 3]),
    ("UnListData",
      app1 .UnListData (dataLit (.List [.I 1, .I 2])),
      .Lit (.dataList [.I 1, .I 2], Advanced.dataListType)),
    ("UnMapData",
      app1 .UnMapData (dataLit (.Map [(.I 1, .B ⟨#[9]⟩)])),
      .Lit (.pairDataList [(.I 1, .B ⟨#[9]⟩)], Advanced.pairDataListType)),
    ("UnConstrData",
      app1 .UnConstrData (dataLit (.Constr 3 [.I 7])),
      .Lit (.Pair (.Integer 3, .dataList [.I 7]),
        .TypeOperator (.TypePair intType Advanced.dataListType))),
    ("FstPair",
      force2App1 .FstPair (.Lit (.Pair (.Integer 10, .Bool true),
        .TypeOperator (.TypePair intType boolType))),
      intLit 10),
    ("SndPair",
      force2App1 .SndPair (.Lit (.Pair (.Integer 10, .Bool true),
        .TypeOperator (.TypePair intType boolType))),
      boolLit true),
    ("HeadList",
      forceApp1 .HeadList (.Lit (.ConstList intType [.Integer 5, .Integer 6], intListType)),
      intLit 5),
    ("TailList",
      forceApp1 .TailList (.Lit (.ConstList intType [.Integer 5, .Integer 6], intListType)),
      .Lit (.ConstList intType [.Integer 6], intListType)),
    ("NullList/empty",
      forceApp1 .NullList (.Lit (.ConstList intType [], intListType)),
      boolLit true),
    ("NullList/nonempty",
      forceApp1 .NullList (.Lit (.ConstList intType [.Integer 5], intListType)),
      boolLit false),
    ("DropList/positive",
      forceApp2 .DropList (intLit 2)
        (.Lit (.ConstList intType [.Integer 1, .Integer 2, .Integer 3], intListType)),
      .Lit (.ConstList intType [.Integer 3], intListType)),
    ("DropList/negative",
      forceApp2 .DropList (intLit (-3))
        (.Lit (.ConstList intType [.Integer 1, .Integer 2], intListType)),
      .Lit (.ConstList intType [.Integer 1, .Integer 2], intListType)),
    ("DropList/overflow",
      forceApp2 .DropList (intLit (2 ^ (64 : Nat)))
        (.Lit (.ConstList intType [.Integer 1], intListType)),
      .Lit (.ConstList intType [], intListType)) ]

def tests : TestTree := suite "extended constants" do
  test "positive_constant_folds" do
    for (label, input, expected) in positiveConstantFoldCases do
      checkAlphaEq s!"constantFold {label}" (Advanced.constantFold input) expected
    -- Nested composition across newly folded builtins
    let nested := app1 .UnIData (force2App1 .FstPair (forceApp1 .HeadList
      (app1 .UnMapData (dataLit (.Map [(.I 99, .B ⟨#[1]⟩)])))))
    checkAlphaEq "nested UnMapData/HeadList/FstPair/UnIData"
      (Advanced.constantFold nested) (intLit 99)

  test "positive_data_constructor_folds" do
    let nilPairs := app1 .MkNilPairData unitLit
    checkAlphaEq "MkNilPairData" (Advanced.foldDataConstructors nilPairs)
      (.Lit (.ConstList pairDataType [], Advanced.pairDataListType))
    let pairExpr := app2 .MkPairData (dataLit (.I 1)) (dataLit (.B ⟨#[2]⟩))
    checkAlphaEq "MkPairData" (Advanced.foldDataConstructors pairExpr)
      (.Lit (.pairData (.I 1, .B ⟨#[2]⟩), pairDataType))
    let consPair := forceApp2 .MkCons pairExpr nilPairs
    checkAlphaEq "MkCons pairDataList" (Advanced.foldDataConstructors consPair)
      (.Lit (.ConstList pairDataType [.pairData (.I 1, .B ⟨#[2]⟩)], Advanced.pairDataListType))
    let fullMap := app1 .MapData
      (forceApp2 .MkCons
        (app2 .MkPairData (app1 .IData (intLit 1)) (app1 .BData (bsLit [2])))
        nilPairs)
    checkAlphaEq "bottom-up MapData" (Advanced.foldDataConstructors fullMap)
      (dataLit (.Map [(.I 1, .B ⟨#[2]⟩)]))
    let combined := app2 .EqualsData fullMap (dataLit (.Map [(.I 1, .B ⟨#[2]⟩)]))
    checkAlphaEq "combined foldDataConstructors then constantFold"
      (Advanced.constantFold (Advanced.foldDataConstructors combined))
      (boolLit true)

  test "guards_reject_wrong_annotations_and_types" do
    -- Outer annotation mismatch on ConstList
    let wrongOuterList := Expr.Lit (.ConstList intType [.Integer 1],
      .TypeOperator (.TypeList boolType))
    -- Element type mismatch inside ConstList
    let wrongElemList := Expr.Lit (.ConstList intType [.Bool true], intListType)
    -- Outer annotation mismatch on Pair
    let wrongPair := Expr.Lit (.Pair (.Integer 1, .Bool true),
      .TypeOperator (.TypePair intType intType))
    -- Wrong data list / pair data annotations for foldDataConstructors
    let wrongDataList := Expr.Lit (.ConstList intType [.Integer 1], intListType)
    let wrongPairData := Expr.Lit (.Pair (.Data (.I 1), .Data (.I 2)),
      .TypeOperator (.TypePair intType intType))
    let untouchedConst :=
      [ forceApp1 .HeadList wrongOuterList,
        forceApp1 .NullList wrongOuterList,
        forceApp1 .HeadList wrongElemList,
        forceApp1 .TailList wrongElemList,
        forceApp1 .NullList wrongElemList,
        force2App1 .FstPair wrongPair,
        force2App1 .SndPair wrongPair ]
    for (expr, idx) in untouchedConst.zipIdx do
      checkAlphaEq s!"constantFold type guard {idx}" (Advanced.constantFold expr) expr
    let untouchedData :=
      [ app1 .MapData wrongDataList,
        app1 .MapData (.Lit (.ConstList dataType [.Data (.I 1)], Advanced.dataListType)),
        forceApp2 .MkCons wrongPairData (.Lit (.ConstList pairDataType [], Advanced.pairDataListType)),
        app2 .MkPairData (intLit 1) (dataLit (.I 2)),
        app2 .MkPairData (dataLit (.I 1)) (intLit 2) ]
    for (expr, idx) in untouchedData.zipIdx do
      checkAlphaEq s!"foldDataConstructors type guard {idx}"
        (Advanced.foldDataConstructors expr) expr

  test "guards_reject_oversized_constants" do
    let bigBS := ByteArray.mk (Array.replicate 1025 0x41)
    let maxBS := ByteArray.mk (Array.replicate 1024 0x41)
    let bigInt : Int := ((2 ^ (256 : Nat) : Nat) : Int)
    let bigDataBS := dataLit (.B bigBS)
    let bigDataInt := dataLit (.I bigInt)
    let bigDataList := dataLit (.List (List.replicate 257 (.I 0)))
    let deepSmallLeaves := dataLit (.List (List.replicate 200 (.B ⟨#[1, 2, 3, 4, 5, 6]⟩)))
    let bigConstList := Expr.Lit (.ConstList intType (List.replicate 257 (.Integer 1)), intListType)
    let cases :=
      [ app1 .LengthOfByteString (.Lit (.ByteString bigBS, .AtomicType .TypeByteString)),
        app1 .ComplementByteString (.Lit (.ByteString bigBS, .AtomicType .TypeByteString)),
        app2 .ConsByteString (intLit 1) (.Lit (.ByteString maxBS, .AtomicType .TypeByteString)),
        app2 .ReplicateByte (intLit 1025) (intLit 0),
        app3 .IntegerToByteString (boolLit false) (intLit 1025) (intLit 1),
        app1 .UnBData bigDataBS,
        app1 .UnIData bigDataInt,
        app1 .UnListData bigDataList,
        app1 .SerializeData bigDataBS,
        app1 .SerializeData deepSmallLeaves,
        forceApp1 .NullList bigConstList,
        forceApp1 .HeadList bigConstList ]
    for (expr, idx) in cases.zipIdx do
      checkAlphaEq s!"constantFold oversized guard {idx}" (Advanced.constantFold expr) expr
    let bigDataFoldCases :=
      [ app1 .BData (.Lit (.ByteString maxBS, .AtomicType .TypeByteString)),
        app1 .MapData (.Lit (.ConstList pairDataType
          (List.replicate 200 (.pairData (.B ⟨#[1, 2, 3, 4, 5, 6]⟩, .I 7))), Advanced.pairDataListType)) ]
    for (expr, idx) in bigDataFoldCases.zipIdx do
      checkAlphaEq s!"foldDataConstructors oversized guard {idx}"
        (Advanced.foldDataConstructors expr) expr

  test "guards_reject_variant_e_mismatches_via_evalBuiltinAgreed" do
    let bigIntE : Int := ((2 ^ (262143 : Nat) : Nat) : Int)
    let bigBSE := ByteArray.mk (Array.replicate 65537 0x01)
    let shiftOut := Int.ofNat (2 ^ 64)
    -- Direct evalBuiltinAgreed checks for C vs E disagreement
    let addArgs : List Moist.CEK.CekValue := [.VCon (.Integer 0), .VCon (.Integer bigIntE)]
    check "AddInteger 2^262143 succeeds in C"
      (Moist.CEK.evalBuiltin (sv := .C) .AddInteger addArgs |>.isSome)
    check "AddInteger 2^262143 fails in E"
      (Moist.CEK.evalBuiltin (sv := .E) .AddInteger addArgs |>.isNone)
    check "evalBuiltinAgreed rejects cIntegerOk mismatch"
      (Moist.CEK.evalBuiltinAgreed .AddInteger addArgs |>.isNone)
    let bsArgs : List Moist.CEK.CekValue := [.VCon (.ByteString bigBSE)]
    check "ComplementByteString 65537 bytes succeeds in C"
      (Moist.CEK.evalBuiltin (sv := .C) .ComplementByteString bsArgs |>.isSome)
    check "ComplementByteString 65537 bytes fails in E"
      (Moist.CEK.evalBuiltin (sv := .E) .ComplementByteString bsArgs |>.isNone)
    check "evalBuiltinAgreed rejects cByteStringOk mismatch"
      (Moist.CEK.evalBuiltinAgreed .ComplementByteString bsArgs |>.isNone)
    let shiftArgs : List Moist.CEK.CekValue := [.VCon (.Integer shiftOut), .VCon (.ByteString ⟨#[1]⟩)]
    check "ShiftByteString 2^64 succeeds in C"
      (Moist.CEK.evalBuiltin (sv := .C) .ShiftByteString shiftArgs |>.isSome)
    check "ShiftByteString 2^64 fails in E"
      (Moist.CEK.evalBuiltin (sv := .E) .ShiftByteString shiftArgs |>.isNone)
    check "evalBuiltinAgreed rejects ShiftByteString int64Ok mismatch"
      (Moist.CEK.evalBuiltinAgreed .ShiftByteString shiftArgs |>.isNone)
    -- constantFold keeps ShiftByteString/RotateByteString with 2^64 untouched (inputs pass smallScalar!)
    let shiftExpr := app2 .ShiftByteString (bsLit [1]) (intLit shiftOut)
    let rotateExpr := app2 .RotateByteString (bsLit [1]) (intLit shiftOut)
    checkAlphaEq "ShiftByteString 2^64 untouched" (Advanced.constantFold shiftExpr) shiftExpr
    checkAlphaEq "RotateByteString 2^64 untouched" (Advanced.constantFold rotateExpr) rotateExpr

  test "guards_keep_opaque_passthrough_failing_and_partial_untouched" do
    let untouched :=
      [ app1 .Sha2_256 (bsLit [1, 2]),
        app1 .Sha3_256 (bsLit [1, 2]),
        app1 .Blake2b_256 (bsLit [1, 2]),
        app1 .Blake2b_224 (bsLit [1, 2]),
        app1 .Keccak_256 (bsLit [1, 2]),
        app1 .Ripemd_160 (bsLit [1, 2]),
        app3 .VerifyEd25519Signature (bsLit [1]) (bsLit [2]) (bsLit [3]),
        app1 .Bls12_381_G1_compress (.Lit (.Bls12_381_G1_element ⟨#[1]⟩,
          .AtomicType .TypeBls12_381_G1_element)),
        .App (.App (.Force (.Builtin .Trace)) (.Lit (.String "hi", .AtomicType .TypeString))) (intLit 1),
        .App (.App (.App (.Force (.Builtin .IfThenElse)) (boolLit true)) (intLit 1)) (intLit 2),
        .App (.App (.Force (.Builtin .ChooseUnit)) unitLit) (intLit 1),
        forceApp1 .HeadList (.Lit (.ConstList intType [], intListType)),
        forceApp1 .TailList (.Lit (.ConstList intType [], intListType)),
        app2 .IndexByteString (bsLit [1]) (intLit 5),
        app2 .IndexByteString (bsLit [1]) (intLit (-1)),
        app2 .ConsByteString (intLit 256) (bsLit []),
        app1 .UnIData (dataLit (.B ⟨#[1]⟩)),
        app1 .UnBData (dataLit (.I 1)),
        app1 .UnListData (dataLit (.I 1)),
        app1 .UnMapData (dataLit (.I 1)),
        app1 .UnConstrData (dataLit (.I 1)),
        app3 .IntegerToByteString (boolLit true) (intLit 1) (intLit (-1)),
        .Force (.Builtin .HeadList),
        .Builtin .ConsByteString,
        .App (.Builtin .ConsByteString) (intLit 65) ]
    for (expr, idx) in untouched.zipIdx do
      checkAlphaEq s!"untouched case {idx}" (Advanced.constantFold expr) expr

  test "traced_observation_equivalence" do
    let traceAround := fun expr => traced "outer" (.App (.Lam x expr) (intLit 0))
    let ctorCases :=
      [ app2 .MkPairData (dataLit (.I 1)) (dataLit (.B ⟨#[2]⟩)),
        app1 .MkNilPairData unitLit,
        app1 .MapData (forceApp2 .MkCons
          (app2 .MkPairData (app1 .IData (intLit 1)) (app1 .BData (bsLit [2])))
          (app1 .MkNilPairData unitLit)),
        app2 .EqualsData
          (app1 .MapData (forceApp2 .MkCons
            (app2 .MkPairData (app1 .IData (intLit 1)) (app1 .BData (bsLit [2])))
            (app1 .MkNilPairData unitLit)))
          (dataLit (.Map [(.I 1, .B ⟨#[2]⟩)])) ]
    let failingCases :=
      [ forceApp1 .HeadList (.Lit (.ConstList intType [], intListType)),
        app2 .IndexByteString (bsLit [1]) (intLit 5),
        app1 .UnIData (dataLit (.B ⟨#[1]⟩)),
        app2 .ShiftByteString (bsLit [1]) (intLit (2 ^ (64 : Nat))) ]
    for (label, expr, _) in positiveConstantFoldCases do
      let before ← Soundness.tracedObservation (traceAround expr)
      let after ← Soundness.tracedObservation (traceAround (Advanced.constantFold expr))
      checkEq s!"traced constantFold {label}" after before
    for (expr, idx) in (ctorCases ++ failingCases).zipIdx do
      let before ← Soundness.tracedObservation (traceAround expr)
      let after ← Soundness.tracedObservation (traceAround (segment expr))
      checkEq s!"traced segment {idx}" after before

  test "native_evalTerm_equivalence" do
    let nativeCases :=
      (positiveConstantFoldCases.filterMap fun (l, e, _) =>
        if l == "DropList/overflow" then none else some (l, e)) ++
      [ ("DropList/past-end", forceApp2 .DropList (intLit 10)
          (.Lit (.ConstList intType [.Integer 1], intListType))),
        ("MkNilPairData", app1 .MkNilPairData unitLit),
        ("MkPairData", app2 .MkPairData (dataLit (.I 1)) (dataLit (.B ⟨#[2]⟩))),
        ("MapData", app1 .MapData (forceApp2 .MkCons
          (app2 .MkPairData (app1 .IData (intLit 1)) (app1 .BData (bsLit [2])))
          (app1 .MkNilPairData unitLit))),
        ("HeadList empty", forceApp1 .HeadList (.Lit (.ConstList intType [], intListType))),
        ("IndexByteString oob", app2 .IndexByteString (bsLit [1]) (intLit 5)),
        ("UnIData bad", app1 .UnIData (dataLit (.B ⟨#[1]⟩))),
        ("ShiftByteString 2^64", app2 .ShiftByteString (bsLit [1]) (intLit (2 ^ (64 : Nat)))),
        ("SerializeData large", app1 .SerializeData
          (dataLit (.List (List.replicate 200 (.B ⟨#[1, 2, 3, 4, 5, 6]⟩))))),
        ("ReplicateByte 1025", app2 .ReplicateByte (intLit 1025) (intLit 0)),
        ("MapData large", app1 .MapData (.Lit (.ConstList pairDataType
          (List.replicate 200 (.pairData (.B ⟨#[1, 2, 3, 4, 5, 6]⟩, .I 7))), Advanced.pairDataListType))) ]
    for (label, expr) in nativeCases do
      let origTerm ← requireTerm (lowerExpr expr)
      let optTerm ← requireTerm (lowerExpr (segment expr))
      let origObs ← observeNative origTerm
      let optObs ← observeNative optTerm
      checkEq s!"native evalTerm {label}" optObs origObs

end Test.MIR.Opt.ExtendedConstants
