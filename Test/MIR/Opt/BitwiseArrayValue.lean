import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BitwiseArrayValue
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.BitwiseArrayValue

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.BitwiseArrayValue
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def intType : BuiltinType := .AtomicType .TypeInteger
private def boolType : BuiltinType := .AtomicType .TypeBool
private def intListType : BuiltinType := .TypeOperator (.TypeList intType)
private def intArrayType : BuiltinType := .TypeOperator (.TypeArray intType)
private def unitArrayType : BuiltinType := .TypeOperator (.TypeArray (.AtomicType .TypeUnit))
private def valueType : BuiltinType := .AtomicType .TypeValue

private def intListLit (values : List Int) : Expr :=
  .Lit (.ConstList intType (values.map .Integer), intListType)

private def intArrayLit (values : List Int) : Expr :=
  .Lit (.ConstArray intType (values.map .Integer), intArrayType)

private def valLit (entries : Moist.Plutus.Value.Entries) : Expr :=
  .Lit (.Value entries, valueType)

private def bsOf (bytes : List UInt8) : ByteArray := ⟨bytes.toArray⟩

private def app1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin b) a1

private def app2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Builtin b) a1) a2

private def app3 (b : BuiltinFun) (a1 a2 a3 : Expr) : Expr :=
  .App (.App (.App (.Builtin b) a1) a2) a3

private def app4 (b : BuiltinFun) (a1 a2 a3 a4 : Expr) : Expr :=
  .App (.App (.App (.App (.Builtin b) a1) a2) a3) a4

private def forceApp1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Force (.Builtin b)) a1

private def forceApp2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Force (.Builtin b)) a1) a2

private def sliceApp (start len bs : Expr) : Expr :=
  app3 .SliceByteString start len bs

private def lenBs (bs : Expr) : Expr :=
  app1 .LengthOfByteString bs

private def chooseUnitApp (u body : Expr) : Expr :=
  forceApp2 .ChooseUnit u body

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

private def checkTrace (label : String) (original : Expr) : IO Unit := do
  let optimized := simplifyBitwiseArrayValue original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := simplifyBitwiseArrayValue original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyBitwiseArrayValue fn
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

private def sampleVal1 : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], 50), (bsOf [20], 100)])]

private def sampleVal2 : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], 25)]), (bsOf [2], [(bsOf [30], 7)])]

private def positiveConstantFoldCases : List (String × Expr × Expr) :=
  [ ("ListToArray",
      forceApp1 .ListToArray (intListLit [10, 20, 30]),
      intArrayLit [10, 20, 30]),
    ("LengthOfArray",
      forceApp1 .LengthOfArray (intArrayLit [10, 20, 30]),
      intLit 3),
    ("IndexArray",
      forceApp2 .IndexArray (intArrayLit [10, 20, 30]) (intLit 1),
      intLit 20),
    ("Nested LengthOfArray (ListToArray)",
      forceApp1 .LengthOfArray (forceApp1 .ListToArray (intListLit [7, 8, 9, 10])),
      intLit 4),
    ("Nested IndexArray (ListToArray)",
      forceApp2 .IndexArray (forceApp1 .ListToArray (intListLit [7, 8, 9])) (intLit 2),
      intLit 9),
    ("WriteBits/set",
      app3 .WriteBits (bsLit [0x00, 0x00]) (intListLit [0, 8]) (boolLit true),
      bsLit [0x01, 0x01]),
    ("WriteBits/clear",
      app3 .WriteBits (bsLit [0xFF]) (intListLit [1, 7]) (boolLit false),
      bsLit [0x7D]),
    ("ExpModInteger/pos",
      app3 .ExpModInteger (intLit 2) (intLit 10) (intLit 1000),
      intLit 24),
    ("ExpModInteger/zero_exp",
      app3 .ExpModInteger (intLit 5) (intLit 0) (intLit 7),
      intLit 1),
    ("ExpModInteger/mod_one",
      app3 .ExpModInteger (intLit 123) (intLit 45) (intLit 1),
      intLit 0),
    ("ExpModInteger/neg_exp",
      app3 .ExpModInteger (intLit 3) (intLit (-1)) (intLit 7),
      intLit 5),
    ("InsertCoin/new",
      app4 .InsertCoin (bsLit [1]) (bsLit [10]) (intLit 50) (valLit []),
      valLit [(bsOf [1], [(bsOf [10], 50)])]),
    ("InsertCoin/delete_zero",
      app4 .InsertCoin (bsLit [1]) (bsLit [10]) (intLit 0) (valLit sampleVal1),
      valLit [(bsOf [1], [(bsOf [20], 100)])]),
    ("LookupCoin/present",
      app3 .LookupCoin (bsLit [1]) (bsLit [20]) (valLit sampleVal1),
      intLit 100),
    ("LookupCoin/absent",
      app3 .LookupCoin (bsLit [9]) (bsLit [20]) (valLit sampleVal1),
      intLit 0),
    ("UnionValue",
      app2 .UnionValue (valLit sampleVal1) (valLit sampleVal2),
      valLit [(bsOf [1], [(bsOf [10], 75), (bsOf [20], 100)]), (bsOf [2], [(bsOf [30], 7)])]),
    ("ValueContains/true",
      app2 .ValueContains (valLit sampleVal1) (valLit [(bsOf [1], [(bsOf [10], 50)])]),
      boolLit true),
    ("ValueContains/false",
      app2 .ValueContains (valLit sampleVal1) (valLit sampleVal2),
      boolLit false),
    ("ValueData",
      app1 .ValueData (valLit [(bsOf [1], [(bsOf [10], 50)])]),
      dataLit (.Map [(.B (bsOf [1]), .Map [(.B (bsOf [10]), .I 50)])])),
    ("UnValueData",
      app1 .UnValueData (dataLit (.Map [(.B (bsOf [1]), .Map [(.B (bsOf [10]), .I 50)])])),
      valLit [(bsOf [1], [(bsOf [10], 50)])]),
    ("ScaleValue/pos",
      app2 .ScaleValue (intLit 3) (valLit [(bsOf [1], [(bsOf [10], 50)])]),
      valLit [(bsOf [1], [(bsOf [10], 150)])]),
    ("ScaleValue/zero",
      app2 .ScaleValue (intLit 0) (valLit sampleVal1),
      valLit []),
    ("Nested Value pipeline",
      app3 .LookupCoin (bsLit [1]) (bsLit [10])
        (app4 .InsertCoin (bsLit [1]) (bsLit [10]) (intLit 99)
          (app1 .UnValueData (app1 .ValueData (valLit sampleVal2)))),
      intLit 99) ]

def tests : TestTree := suite "bitwise-array-value" do
  test "positive_constant_folds" do
    for (label, input, expected) in positiveConstantFoldCases do
      checkAlphaEq s!"constantFold {label}" (simplifyBitwiseArrayValue input) expected

  test "positive_algebraic_identities" do
    -- 1. AppendByteString x #"" and #"" x when boundedByteString
    let appendRight := Expr.Lam n
      (Expr.Let [(x, app2 .ReplicateByte (.Var n) (intLit 65), false)]
        (app2 .AppendByteString (.Var x) (bsLit [])))
    checkAlphaEq "appendByteString x #\"\""
      (simplifyBitwiseArrayValue appendRight)
      (.Lam n (.Let [(x, app2 .ReplicateByte (.Var n) (intLit 65), false)] (.Var x)))

    let appendLeft := Expr.Lam d
      (Expr.Let [(x, sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)), false)]
        (app2 .AppendByteString (bsLit []) (.Var x)))
    checkAlphaEq "appendByteString #\"\" x"
      (simplifyBitwiseArrayValue appendLeft)
      (.Lam d (.Let [(x, sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)), false)] (.Var x)))

    let appendEncode := Expr.Let
      [(a, strLit "plutus", false), (x, app1 .EncodeUtf8 (.Var a), false)]
      (app2 .AppendByteString (.Var x) (bsLit []))
    checkAlphaEq "appendByteString (encodeUtf8 a) #\"\""
      (simplifyBitwiseArrayValue appendEncode)
      (.Let [(a, strLit "plutus", false), (x, app1 .EncodeUtf8 (.Var a), false)] (.Var x))

    -- 2. ComplementByteString (ComplementByteString x) -> x
    let compCompDirect := Expr.Let [(x, bsLit [1, 2, 3], false)]
      (app1 .ComplementByteString (app1 .ComplementByteString (.Var x)))
    checkAlphaEq "complement (complement x)"
      (simplifyBitwiseArrayValue compCompDirect)
      (.Let [(x, bsLit [1, 2, 3], false)] (.Var x))

    let compTriple := Expr.Lam n
      (Expr.Let [(x, app2 .ReplicateByte (.Var n) (intLit 0x55), false)]
        (app1 .ComplementByteString (app1 .ComplementByteString (app1 .ComplementByteString (.Var x)))))
    checkAlphaEq "triple complement reduces to single complement"
      (simplifyBitwiseArrayValue compTriple)
      (.Lam n (.Let [(x, app2 .ReplicateByte (.Var n) (intLit 0x55), false)]
        (app1 .ComplementByteString (.Var x))))

    -- 3. LengthOfByteString (ComplementByteString x) -> LengthOfByteString x
    let lenComp := Expr.Let [(x, bsLit [10, 20, 30, 40], false)]
      (lenBs (app1 .ComplementByteString (.Var x)))
    checkAlphaEq "lengthOfByteString (complement x)"
      (simplifyBitwiseArrayValue lenComp)
      (.Let [(x, bsLit [10, 20, 30, 40], false)] (lenBs (.Var x)))

    let lenCompCase := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [bsLit [1], bsLit [2, 3]], false)]
        (lenBs (app1 .ComplementByteString (.Var x))))
    checkAlphaEq "lengthOfByteString (complement case)"
      (simplifyBitwiseArrayValue lenCompCase)
      (.Lam c (.Let [(x, .Case (.Var c) [bsLit [1], bsLit [2, 3]], false)] (lenBs (.Var x))))

    -- 4. ChooseUnit u body when isPure u && knownUnit
    let chooseLit := chooseUnitApp unitLit (intLit 42)
    checkAlphaEq "chooseUnit () 42"
      (simplifyBitwiseArrayValue chooseLit)
      (intLit 42)

    let chooseAlias := Expr.Lam c
      (Expr.Let [(w, .Case (.Var c) [unitLit, unitLit], false)]
        (chooseUnitApp (.Var w) (app2 .AddInteger (intLit 1) (intLit 2))))
    checkAlphaEq "chooseUnit alias knownUnit"
      (simplifyBitwiseArrayValue chooseAlias)
      (.Lam c (.Let [(w, .Case (.Var c) [unitLit, unitLit], false)]
        (app2 .AddInteger (intLit 1) (intLit 2))))

    -- Composition: IndexArray [()] 0 folds to (), then ChooseUnit () body -> body
    let chooseFolded := chooseUnitApp
      (forceApp2 .IndexArray (.Lit (.ConstArray (.AtomicType .TypeUnit) [.Unit], unitArrayType)) (intLit 0))
      (intLit 77)
    checkAlphaEq "chooseUnit (IndexArray [()] 0) 77"
      (simplifyBitwiseArrayValue chooseFolded)
      (intLit 77)

    -- 5. SliceByteString 0 (LengthOfByteString x) x -> x when boundedByteString
    let sliceFull := Expr.Lam n
      (Expr.Let [(x, app2 .ReplicateByte (.Var n) (intLit 0xAB), false)]
        (sliceApp (intLit 0) (lenBs (.Var x)) (.Var x)))
    checkAlphaEq "slice 0 (lengthOf x) x"
      (simplifyBitwiseArrayValue sliceFull)
      (.Lam n (.Let [(x, app2 .ReplicateByte (.Var n) (intLit 0xAB), false)] (.Var x)))

  test "negative_guards_and_variant_e" do
    -- UnBData is NOT boundedByteString (can exceed 65536 bytes under Variant E)
    let unbRhs := app1 .UnBData (.Var d)
    check "unBData is NOT boundedByteString" (!BitwiseArrayValue.boundedByteString 64 [(x, unbRhs)] (.Var x))

    let unbAppendL := Expr.Lam d (Expr.Let [(x, unbRhs, false)] (app2 .AppendByteString (bsLit []) (.Var x)))
    let unbAppendR := Expr.Lam d (Expr.Let [(x, unbRhs, false)] (app2 .AppendByteString (.Var x) (bsLit [])))
    let unbComp := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (app1 .ComplementByteString (app1 .ComplementByteString (.Var x))))
    let unbLenComp := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (lenBs (app1 .ComplementByteString (.Var x))))
    let unbSlice := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (sliceApp (intLit 0) (lenBs (.Var x)) (.Var x)))

    -- Oversized literal > 65536 bytes
    let hugeBs := bsLit (List.replicate 65537 0x41)
    let hugeVar := Expr.Let [(x, hugeBs, false)]
    let hugeAppend := hugeVar (app2 .AppendByteString (.Var x) (bsLit []))
    let hugeComp := hugeVar (app1 .ComplementByteString (app1 .ComplementByteString (.Var x)))
    let hugeLenComp := hugeVar (lenBs (app1 .ComplementByteString (.Var x)))
    let hugeSlice := hugeVar (sliceApp (intLit 0) (lenBs (.Var x)) (.Var x))

    -- ChooseUnit with impure or unknown unit
    let chooseTraced := chooseUnitApp (traced "u" unitLit) (intLit 1)
    let chooseErr := chooseUnitApp .Error (intLit 1)
    let chooseUnknown := Expr.Lam w (chooseUnitApp (.Var w) (intLit 1))
    let chooseApp := Expr.Lam d (chooseUnitApp (app1 .UnIData (.Var d)) (intLit 1))

    -- Slice with different var or non-zero start
    let sliceDiffVar := Expr.Let [(x, bsLit [1, 2], false), (y, bsLit [3, 4], false)]
      (sliceApp (intLit 0) (lenBs (.Var x)) (.Var y))
    let sliceNonZero := Expr.Let [(x, bsLit [1, 2], false)]
      (sliceApp (intLit 1) (lenBs (.Var x)) (.Var x))

    -- Constant folding negative guards (Variant E WriteBits > 4096, malformed annotations/Values, failing ExpMod/IndexArray)
    let bigWriteBits := app3 .WriteBits (bsLit (List.replicate 4097 0)) (intListLit [0]) (boolLit true)
    let badArrayAnnot := forceApp1 .LengthOfArray
      (.Lit (.ConstArray intType [.Integer 1], intListType))
    let badArrayElem := forceApp1 .LengthOfArray
      (.Lit (.ConstArray intType [.Bool true], intArrayType))
    let unsortedValue := app2 .ScaleValue (intLit 2)
      (valLit [(bsOf [2], [(bsOf [1], 1)]), (bsOf [1], [(bsOf [1], 1)])])
    let zeroQtyValue := app2 .ScaleValue (intLit 2)
      (valLit [(bsOf [1], [(bsOf [1], 0)])])
    let bigKeyValue := app2 .ScaleValue (intLit 2)
      (valLit [(bsOf (List.replicate 33 1), [(bsOf [1], 1)])])
    let expModZeroDiv := app3 .ExpModInteger (intLit 0) (intLit (-1)) (intLit 7)
    let expModNotInv := app3 .ExpModInteger (intLit 2) (intLit (-1)) (intLit 4)
    let indexOob := forceApp2 .IndexArray (intArrayLit [10, 20]) (intLit 5)

    for (label, expr) in [
        ("unBData append left", unbAppendL),
        ("unBData append right", unbAppendR),
        ("unBData comp comp", unbComp),
        ("unBData len comp", unbLenComp),
        ("unBData slice full", unbSlice),
        ("huge bs append", hugeAppend),
        ("huge bs comp comp", hugeComp),
        ("huge bs len comp", hugeLenComp),
        ("huge bs slice full", hugeSlice),
        ("chooseUnit traced", chooseTraced),
        ("chooseUnit error", chooseErr),
        ("chooseUnit unknown var", chooseUnknown),
        ("chooseUnit impure app", chooseApp),
        ("slice diff var", sliceDiffVar),
        ("slice non-zero start", sliceNonZero),
        ("writeBits > 4096", bigWriteBits),
        ("bad ConstArray outer annotation", badArrayAnnot),
        ("bad ConstArray elem type", badArrayElem),
        ("unsorted Value", unsortedValue),
        ("zero quantity Value", zeroQtyValue),
        ("oversized Value key", bigKeyValue),
        ("expMod 0^(-1)", expModZeroDiv),
        ("expMod non-invertible", expModNotInv),
        ("indexArray oob", indexOob) ] do
      checkAlphaEq label (simplifyBitwiseArrayValue expr) expr

  test "traced_observation_and_native_eval_equivalence" do
    let cekOnlyCases : List (String × Expr) :=
      (positiveConstantFoldCases.filterMap fun (l, e, _) =>
        if l.startsWith "WriteBits" || l.startsWith "ExpModInteger" then none
        else some (s!"fold/{l}", e)) ++
      [ ("failing IndexArray oob",
          forceApp2 .IndexArray (intArrayLit [10, 20]) (intLit 5)) ]

    for (label, expr) in cekOnlyCases do
      checkTrace label expr

    let closedNativeCases : List (String × Expr) :=
      (positiveConstantFoldCases.filterMap fun (l, e, _) =>
        if l.startsWith "WriteBits" || l.startsWith "ExpModInteger" then some (s!"fold/{l}", e)
        else none) ++
      [ ("appendByteString traced right",
          app2 .AppendByteString
            (sliceApp (intLit 0) (intLit 2) (traced "app-r" (bsLit [1, 2, 3])))
            (bsLit []))
      , ("appendByteString traced left",
          app2 .AppendByteString
            (bsLit [])
            (sliceApp (intLit 0) (intLit 2) (traced "app-l" (bsLit [1, 2, 3]))))
      , ("complement complement traced",
          app1 .ComplementByteString (app1 .ComplementByteString
            (sliceApp (intLit 0) (intLit 2) (traced "comp-comp" (bsLit [0x0F, 0xF0, 0x55])))))
      , ("lengthOf complement traced",
          lenBs (app1 .ComplementByteString
            (sliceApp (intLit 0) (intLit 3) (traced "len-comp" (bsLit [1, 2, 3, 4])))))
      , ("lengthOf complement failing",
          lenBs (app1 .ComplementByteString
            (sliceApp (intLit 0) (intLit 2) (app1 .UnBData (dataLit (.I 9))))))
      , ("chooseUnit traced body",
          chooseUnitApp unitLit (traced "body" (intLit 123)))
      , ("chooseUnit failing body",
          chooseUnitApp unitLit (traced "before-err" .Error))
      , ("slice 0 (lengthOf x) x",
          Expr.Let [(x, sliceApp (intLit 0) (intLit 3) (traced "slice-src" (bsLit [5, 6, 7, 8])), false)]
            (sliceApp (intLit 0) (lenBs (.Var x)) (.Var x)))
      , ("failing ExpModInteger",
          app3 .ExpModInteger (intLit 2) (intLit (-1)) (intLit 4))
      , ("Variant E WriteBits > 4096",
          app3 .WriteBits (bsLit (List.replicate 4097 0)) (intListLit [0]) (boolLit true)) ]

    for (label, expr) in closedNativeCases do
      checkTraceAndNative label expr

    -- Open lambda on Data: tests small, oversized (>65536), and wrong-type data values
    let openBsFn := Expr.Lam d
      (Expr.Let [(x, app1 .UnBData (.Var d), false)]
        (.Constr 0
          [ app2 .AppendByteString (.Var x) (bsLit [])
          , app1 .ComplementByteString (app1 .ComplementByteString (.Var x))
          , lenBs (app1 .ComplementByteString (.Var x))
          , sliceApp (intLit 0) (lenBs (.Var x)) (.Var x) ]))
    checkAppTraceAndNative "open_unBData" openBsFn
      [ dataLit (.B ⟨#[1, 2, 3]⟩)
      , dataLit (.B ⟨#[]⟩)
      , dataLit (.B ⟨Array.replicate 65537 0x41⟩)
      , dataLit (.I 42) ]

    -- Open lambda on bounded SliceByteString
    let openBoundedFn := Expr.Lam d
      (Expr.Let [(x, sliceApp (intLit 0) (intLit 4) (app1 .UnBData (.Var d)), false)]
        (.Constr 0
          [ app2 .AppendByteString (.Var x) (bsLit [])
          , app1 .ComplementByteString (app1 .ComplementByteString (.Var x))
          , lenBs (app1 .ComplementByteString (.Var x))
          , sliceApp (intLit 0) (lenBs (.Var x)) (.Var x) ]))
    checkAppTraceAndNative "open_bounded_slice" openBoundedFn
      [ dataLit (.B ⟨#[1, 2, 3, 4, 5, 6]⟩)
      , dataLit (.B ⟨#[]⟩)
      , dataLit (.I 42) ]

end Test.MIR.Opt.BitwiseArrayValue
