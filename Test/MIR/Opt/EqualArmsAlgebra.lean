import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.EqualArmsAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.EqualArmsAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def dataListLit (values : List Moist.Plutus.Data) : Expr :=
  .Lit (.dataList values, .TypeOperator (.TypeList dataType))

private def intListLit (values : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (values.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def f1BinApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Force (.Builtin builtin)) left) right

private def iteDelayed (sel c t f : Expr) : Expr :=
  .Force (.App (.App (.App sel c) (.Delay t)) (.Delay f))

private def iteDirect (sel c t f : Expr) : Expr :=
  .App (.App (.App sel c) t) f

private def chooseListDelayed (sel xs e n : Expr) : Expr :=
  .Force (.App (.App (.App sel xs) (.Delay e)) (.Delay n))

private def chooseDataDelayed (sel d c m l i b : Expr) : Expr :=
  .Force (.App (.App (.App (.App (.App (.App sel d) (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b))

private def lenBs (bs : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) bs

private def popcountBs (bs : Expr) : Expr :=
  .App (.Builtin .CountSetBits) bs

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
  let optimized := simplifyEqualArms original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyEqualArms fn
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

def tests : TestTree := suite "equal-arms-algebra" do
  test "rule1_case_equal_arms_and_all_error" do
    -- Identical Error arms regardless of field count (total, trace-free scrutinee)
    let errConstrFields := Expr.Case (.Constr 0 [intLit 1, intLit 2]) [.Error, .Error]
    checkAlphaEq "case constr with fields all error" (simplifyEqualArms errConstrFields) .Error

    let errKnownList := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (.Case (.Var x) [.Error, .Error]))
    checkAlphaEq "case knownList var all error"
      (simplifyEqualArms errKnownList)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)] .Error))

    let errSingle := Expr.Case unitLit [.Error]
    checkAlphaEq "case single error" (simplifyEqualArms errSingle) .Error

    -- knownBoolean 2-arm alpha-equivalent branches
    let boolCaseLit := Expr.Case (boolLit true) [.Lam x (.Var x), .Lam y (.Var y)]
    checkAlphaEq "case bool alphaEq 2 arms"
      (simplifyEqualArms boolCaseLit)
      (.Lam x (.Var x))

    let boolCaseFact := Expr.Lam a (Expr.Lam b
      (Expr.Let [(c, binApp .EqualsInteger (.Var a) (.Var b), false)]
        (.Case (.Var c) [intLit 99, intLit 99])))
    checkAlphaEq "case knownBoolean fact"
      (simplifyEqualArms boolCaseFact)
      (.Lam a (.Lam b (.Let [(c, binApp .EqualsInteger (.Var a) (.Var b), false)] (intLit 99))))

    -- knownUnit single-arm
    let unitCase := Expr.Let [(x, unitLit, false)] (.Case (.Var x) [intLit 7])
    checkAlphaEq "case knownUnit single arm"
      (simplifyEqualArms unitCase)
      (.Let [(x, unitLit, false)] (intLit 7))

    -- Nullary Constr (direct and Var-resolved) with tag < alts.length
    let constrNullary := Expr.Case (.Constr 1 []) [intLit 5, intLit 5, intLit 5]
    checkAlphaEq "case nullary constr direct"
      (simplifyEqualArms constrNullary)
      (intLit 5)

    let constrVar := Expr.Let [(x, .Constr 0 [], false)]
      (.Case (.Var x) [.Lam a (.Var a), .Lam b (.Var b)])
    checkAlphaEq "case nullary constr var"
      (simplifyEqualArms constrVar)
      (.Let [(x, .Constr 0 [], false)] (.Lam a (.Var a)))

    -- Non-negative integer literal (direct and Var-resolved) with k.toNat < alts.length
    let intCase := Expr.Let [(x, intLit 1, false)]
      (.Case (.Var x) [intLit 12, intLit 12])
    checkAlphaEq "case non-neg int lit var"
      (simplifyEqualArms intCase)
      (.Let [(x, intLit 1, false)] (intLit 12))

  test "rule2_conditional_builtin_equal_arms" do
    let selIte := .Force (.Builtin .IfThenElse)
    let selList := .Force (.Force (.Builtin .ChooseList))
    let selData := .Force (.Builtin .ChooseData)

    -- Delayed IfThenElse (with impure/error/tracing identical arms and alpha-eq)
    let iteDel := Expr.Lam a
      (Expr.Let [(c, binApp .EqualsInteger (.Var a) (intLit 0), false)]
        (iteDelayed selIte (.Var c) (.Lam x (.Var x)) (.Lam y (.Var y))))
    checkAlphaEq "delayed IfThenElse alphaEq"
      (simplifyEqualArms iteDel)
      (.Lam a (.Let [(c, binApp .EqualsInteger (.Var a) (intLit 0), false)] (.Lam x (.Var x))))

    -- Delayed IfThenElse with let-bound selector and Error arm
    let iteSelVar := Expr.Let
      [(f, selIte, false), (c, boolLit false, false)]
      (iteDelayed (.Var f) (.Var c) .Error .Error)
    checkAlphaEq "delayed IfThenElse let-bound selector Error arms"
      (simplifyEqualArms iteSelVar)
      (.Let [(f, selIte, false), (c, boolLit false, false)] .Error)

    -- Unforced pure IfThenElse
    let itePure := Expr.Lam a
      (Expr.Let [(c, binApp .LessThanInteger (intLit 1) (intLit 2), false)]
        (iteDirect selIte (.Var c) (.Constr 0 [.Var a]) (.Constr 0 [.Var a])))
    checkAlphaEq "unforced pure IfThenElse"
      (simplifyEqualArms itePure)
      (.Lam a (.Let [(c, binApp .LessThanInteger (intLit 1) (intLit 2), false)] (.Constr 0 [.Var a])))

    -- Delayed ChooseList
    let chooseListExpr := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (chooseListDelayed selList (.Var x) (.Lam a (.Var a)) (.Lam b (.Var b))))
    checkAlphaEq "delayed ChooseList alphaEq"
      (simplifyEqualArms chooseListExpr)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)] (.Lam a (.Var a))))

    -- Delayed ChooseData
    let chooseDataExpr :=
      Expr.Let [(x, .App (.Builtin .IData) (intLit 7), false)]
        (chooseDataDelayed selData (.Var x)
          (.Lam y (.Var y)) (.Lam a (.Var a)) (.Lam b (.Var b)) (.Lam c (.Var c)) (.Lam f (.Var f)))
    checkAlphaEq "delayed ChooseData alphaEq"
      (simplifyEqualArms chooseDataExpr)
      (.Let [(x, .App (.Builtin .IData) (intLit 7), false)] (.Lam y (.Var y)))

    -- Bottom-up nested: inner ChooseList simplifies, enabling outer Case equal-arms
    let nested := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (.Case (boolLit true)
          [ chooseListDelayed selList (.Var x) (intLit 3) (intLit 3)
          , intLit 3 ]))
    checkAlphaEq "bottom-up ChooseList then Case"
      (simplifyEqualArms nested)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)] (intLit 3)))

  test "rule3_droplist_and_length_popcount_comparisons" do
    -- DropList n (DropList m xs) -> DropList (n + m) xs
    let dropFuse := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (f1BinApp .DropList (intLit 2) (f1BinApp .DropList (intLit 3) (.Var x))))
    checkAlphaEq "dropList fusion"
      (simplifyEqualArms dropFuse)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (f1BinApp .DropList (intLit 5) (.Var x))))

    -- DropList 0 (DropList 0 xs) -> DropList 0 xs
    let dropZeroFuse := f1BinApp .DropList (intLit 0) (f1BinApp .DropList (intLit 0) (intListLit [1, 2]))
    checkAlphaEq "dropList 0 fusion"
      (simplifyEqualArms dropZeroFuse)
      (f1BinApp .DropList (intLit 0) (intListLit [1, 2]))

    -- DropList n [] -> []
    let dropEmptyPos := f1BinApp .DropList (intLit 10) (intListLit [])
    checkAlphaEq "dropList pos empty list"
      (simplifyEqualArms dropEmptyPos)
      (intListLit [])

    let dropEmptyNeg := f1BinApp .DropList (intLit (-5)) (dataListLit [])
    checkAlphaEq "dropList neg empty list"
      (simplifyEqualArms dropEmptyNeg)
      (dataListLit [])

    -- Nested DropList n (DropList m []) collapses bottom-up to []
    let dropNestedEmpty := f1BinApp .DropList (intLit 2) (f1BinApp .DropList (intLit 3) (intListLit []))
    checkAlphaEq "nested dropList on empty list"
      (simplifyEqualArms dropNestedEmpty)
      (intListLit [])

    -- LessThanInteger (LengthOfByteString bs) 0 -> false
    let ltLenLit := binApp .LessThanInteger (lenBs (bsLit [1, 2, 3])) (intLit 0)
    checkAlphaEq "lt (lengthOfByteString lit) 0"
      (simplifyEqualArms ltLenLit)
      (boolLit false)

    -- LessThanEqualsInteger 0 (LengthOfByteString bs) -> true
    let leLenVar := Expr.Let
      [(a, strLit "cardano", false), (x, .App (.Builtin .EncodeUtf8) (.Var a), false)]
      (binApp .LessThanEqualsInteger (intLit 0) (lenBs (.Var x)))
    checkAlphaEq "le 0 (lengthOfByteString encodeUtf8)"
      (simplifyEqualArms leLenVar)
      (.Let [(a, strLit "cardano", false), (x, .App (.Builtin .EncodeUtf8) (.Var a), false)]
        (boolLit true))

    -- LessThanInteger (CountSetBits bs) 0 -> false
    let ltPopLit := binApp .LessThanInteger (popcountBs (bsLit [0xff, 0x01])) (intLit 0)
    checkAlphaEq "lt (countSetBits lit) 0"
      (simplifyEqualArms ltPopLit)
      (boolLit false)

    -- LessThanEqualsInteger 0 (CountSetBits bs) -> true
    let lePopVar := Expr.Let
      [(x, binApp .ReplicateByte (intLit 8) (intLit 0xaa), false)]
      (binApp .LessThanEqualsInteger (intLit 0) (popcountBs (.Var x)))
    checkAlphaEq "le 0 (countSetBits replicateByte)"
      (simplifyEqualArms lePopVar)
      (.Let [(x, binApp .ReplicateByte (intLit 8) (intLit 0xaa), false)] (boolLit true))

    -- Fix/Lam traversal preserved
    let fixProg := Expr.Fix f (.Lam x
      (binApp .LessThanInteger (popcountBs (bsLit [1])) (intLit 0)))
    checkAlphaEq "Fix/Lam preserved"
      (simplifyEqualArms fixProg)
      (.Fix f (.Lam x (boolLit false)))

  test "negative_guards" do
    let selIte := .Force (.Builtin .IfThenElse)
    let selList := .Force (.Force (.Builtin .ChooseList))
    let selData := .Force (.Builtin .ChooseData)

    -- Non-zero-field Constr case must NOT rewrite
    let nonNullaryConstr := Expr.Case (.Constr 0 [intLit 1]) [.Lam x (intLit 9), .Lam y (intLit 9)]
    -- Unit with >1 arms must NOT rewrite to arm
    let unitMultiArm := Expr.Case unitLit [intLit 1, intLit 1]
    -- Bool with >2 arms must NOT rewrite to arm
    let boolThreeArm := Expr.Case (boolLit true) [intLit 1, intLit 1, intLit 1]
    -- Out-of-bounds nullary Constr tag
    let oobConstr := Expr.Case (.Constr 2 []) [intLit 1, intLit 1]
    -- Negative or out-of-bounds integer scrutinee, or non-literal knownInteger expression
    let negIntCase := Expr.Case (intLit (-1)) [intLit 1, intLit 1]
    let oobIntCase := Expr.Case (intLit 2) [intLit 1, intLit 1]
    let computedIntCase := Expr.Case (binApp .AddInteger (intLit 0) (intLit 0)) [intLit 1, intLit 1]
    -- Tracing / impure scrutinees
    let tracedCase := Expr.Case (traced "scrut" (boolLit true)) [intLit 1, intLit 1]
    let tracedCaseErr := Expr.Case (traced "scrut" (boolLit true)) [.Error, .Error]
    let impureCase := Expr.Case (.App (.Var f) (intLit 0)) [intLit 1, intLit 1]
    let impureCaseErr := Expr.Case (.App (.Var f) (intLit 0)) [.Error, .Error]
    let tracedIte := iteDelayed selIte (traced "c" (boolLit true)) (intLit 1) (intLit 1)
    let impureList := chooseListDelayed selList (.App (.Builtin .UnListData) (dataLit (.I 1))) (intLit 1) (intLit 1)
    let impureData := chooseDataDelayed selData (.App (.Builtin .IData) (traced "d" (intLit 1)))
      (intLit 1) (intLit 1) (intLit 1) (intLit 1) (intLit 1)
    let impureUnforcedIte := iteDirect selIte (boolLit true) (.App (.Var f) (intLit 1)) (.App (.Var f) (intLit 1))
    -- Unequal arms
    let unequalCase := Expr.Case (boolLit true) [intLit 1, intLit 2]
    let unequalIte := iteDelayed selIte (boolLit true) (intLit 1) (intLit 2)
    let unequalList := chooseListDelayed selList (intListLit [1]) (intLit 1) (intLit 2)
    let unequalData := chooseDataDelayed selData (dataLit (.I 0))
      (intLit 1) (intLit 1) (intLit 2) (intLit 1) (intLit 1)
    -- DropList integer overflow (>= 2^63) and negative count
    let dropOverflow := f1BinApp .DropList (intLit (((2 ^ 63 : Nat) : Int) - 1))
      (f1BinApp .DropList (intLit 1) (intListLit [1, 2]))
    let dropNegLeft := f1BinApp .DropList (intLit (-1))
      (f1BinApp .DropList (intLit 2) (intListLit [1, 2]))
    let dropEmptyOverflow := f1BinApp .DropList (intLit ((2 ^ 63 : Nat) : Int)) (intListLit [])
    let dropNonEmpty := f1BinApp .DropList (intLit 1) (intListLit [1])
    let dropUnknownList := Expr.Lam x (f1BinApp .DropList (intLit 1) (f1BinApp .DropList (intLit 2) (.Var x)))
    -- Unbounded UnBData and oversized >65536 literal under Variant E for CountSetBits and LengthOfByteString
    let unbPopLt := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
      (binApp .LessThanInteger (popcountBs (.Var x)) (intLit 0)))
    let unbPopLe := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
      (binApp .LessThanEqualsInteger (intLit 0) (popcountBs (.Var x))))
    let unbLenLt := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
      (binApp .LessThanInteger (lenBs (.Var x)) (intLit 0)))
    let unbLenLe := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
      (binApp .LessThanEqualsInteger (intLit 0) (lenBs (.Var x))))
    let hugeBs := bsLit (List.replicate 65537 0x41)
    let hugePopLt := binApp .LessThanInteger (popcountBs hugeBs) (intLit 0)
    let hugeLenLt := binApp .LessThanInteger (lenBs hugeBs) (intLit 0)
    let tracedBsLen := binApp .LessThanInteger (lenBs (traced "bs" (bsLit [1]))) (intLit 0)

    for (label, expr) in [
        ("non-nullary constr", nonNullaryConstr),
        ("unit multi-arm", unitMultiArm),
        ("bool 3-arm", boolThreeArm),
        ("oob constr", oobConstr),
        ("neg int case", negIntCase),
        ("oob int case", oobIntCase),
        ("computed int case", computedIntCase),
        ("traced case", tracedCase),
        ("traced case all error", tracedCaseErr),
        ("impure case", impureCase),
        ("impure case all error", impureCaseErr),
        ("traced ite", tracedIte),
        ("impure chooseList", impureList),
        ("traced chooseData", impureData),
        ("impure unforced ite", impureUnforcedIte),
        ("unequal case", unequalCase),
        ("unequal ite", unequalIte),
        ("unequal chooseList", unequalList),
        ("unequal chooseData", unequalData),
        ("droplist overflow >= 2^63", dropOverflow),
        ("droplist neg left", dropNegLeft),
        ("droplist empty overflow", dropEmptyOverflow),
        ("droplist non-empty", dropNonEmpty),
        ("droplist unknown list", dropUnknownList),
        ("unBData countSetBits lt", unbPopLt),
        ("unBData countSetBits le", unbPopLe),
        ("unBData lengthOfByteString lt", unbLenLt),
        ("unBData lengthOfByteString le", unbLenLe),
        ("huge bs countSetBits lt", hugePopLt),
        ("huge bs lengthOfByteString lt", hugeLenLt),
        ("traced bs lengthOfByteString lt", tracedBsLen)] do
      checkAlphaEq label (simplifyEqualArms expr) expr

  test "traced_observation_and_native_eval_equivalence" do
    let selIte := .Force (.Builtin .IfThenElse)
    let selList := .Force (.Force (.Builtin .ChooseList))
    let selData := .Force (.Builtin .ChooseData)

    let closedCases : List (String × Expr) :=
      [ ("case constr fields error",
          .Case (.Constr 0 [intLit 1, intLit 2]) [.Error, .Error])
      , ("case bool alphaEq",
          .Case (boolLit false) [traced "arm" (intLit 42), traced "arm" (intLit 42)])
      , ("case unit single arm",
          .Case unitLit [intLit 7])
      , ("case nullary constr",
          .Case (.Constr 1 []) [intLit 11, intLit 11])
      , ("case non-neg int",
          .Case (intLit 0) [intLit 22, intLit 22])
      , ("delayed ite tracing arm",
          iteDelayed selIte (boolLit true) (traced "ite-arm" (intLit 5)) (traced "ite-arm" (intLit 5)))
      , ("delayed ite error arm",
          iteDelayed selIte (boolLit false) .Error .Error)
      , ("unforced pure ite",
          iteDirect selIte (boolLit true) (intLit 8) (intLit 8))
      , ("delayed chooseList",
          chooseListDelayed selList (intListLit [1, 2]) (traced "cl" (intLit 9)) (traced "cl" (intLit 9)))
      , ("delayed chooseData",
          chooseDataDelayed selData (dataLit (.I 3))
            (traced "cd" (intLit 4)) (traced "cd" (intLit 4)) (traced "cd" (intLit 4))
            (traced "cd" (intLit 4)) (traced "cd" (intLit 4)))
      , ("droplist fusion",
          f1BinApp .DropList (intLit 2) (f1BinApp .DropList (intLit 1) (intListLit [10, 20, 30, 40])))
      , ("droplist empty pos",
          f1BinApp .DropList (intLit 5) (intListLit []))
      , ("droplist empty neg",
          f1BinApp .DropList (intLit (-3)) (intListLit []))
      , ("lt len bs",
          binApp .LessThanInteger (lenBs (bsLit [1, 2, 3])) (intLit 0))
      , ("le 0 len bs",
          binApp .LessThanEqualsInteger (intLit 0) (lenBs (bsLit [])))
      , ("lt countSetBits",
          binApp .LessThanInteger (popcountBs (bsLit [0xff, 0x10])) (intLit 0))
      , ("le 0 countSetBits",
          binApp .LessThanEqualsInteger (intLit 0) (popcountBs (bsLit [])))
      -- Negative cases evaluated natively as well
      , ("neg guard unit 2-arm errors",
          .Case unitLit [intLit 1, intLit 1])
      , ("neg guard huge bs countSetBits errors",
          binApp .LessThanInteger (popcountBs (bsLit (List.replicate 65537 0x41))) (intLit 0))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda on Data exercising UnListData, ChooseList, ChooseData, DropList, UnBData negative guard
    let openDataFn := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (.Constr 0
          [ chooseListDelayed selList (.Var x) (intLit 1) (intLit 1)
          , f1BinApp .DropList (intLit 1) (f1BinApp .DropList (intLit 1) (.Var x))
          , chooseDataDelayed selData (.Var d) (intLit 2) (intLit 2) (intLit 2) (intLit 2) (intLit 2) ]))
    checkAppTraceAndNative "open_data" openDataFn
      [ dataLit (.List [.I 1, .I 2, .I 3])
      , dataLit (.List [])
      , dataLit (.I 42)
      , dataLit (.B ⟨#[1, 2]⟩)
      , dataLit (.Constr 0 [.I 5]) ]

    -- Open lambda on Data for UnBData negative guard (small vs oversized >65536 vs non-B)
    let openUnBFn := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
        (binApp .LessThanInteger (popcountBs (.Var x)) (intLit 0)))
    checkAppTraceAndNative "open_unBData_guard" openUnBFn
      [ dataLit (.B ⟨#[1, 2, 3]⟩)
      , dataLit (.B ⟨Array.replicate 65537 0x41⟩)
      , dataLit (.I 9) ]

end Test.MIR.Opt.EqualArmsAlgebra
