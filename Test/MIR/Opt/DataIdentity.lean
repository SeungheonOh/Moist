import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.DataIdentity
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.DataIdentity

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.DataIdentity
open Moist.Plutus.Term Test.MIR Test.Framework

private def u : VarId := ⟨12, .source, "u"⟩
private def t : VarId := ⟨13, .source, "t"⟩
private def fs : VarId := ⟨14, .source, "fs"⟩
private def k : VarId := ⟨15, .source, "k"⟩
private def p : VarId := ⟨16, .source, "p"⟩

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataListLit (items : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeData) (items.map Const.Data),
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

private def pairDataListLit (items : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))
      (items.map fun (l, r) => Const.Pair (.Data l, .Data r)),
    .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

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
  let optimized := simplifyDataIdentity original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "data-identity" do
  test "rule1_equalsData_bData_to_equalsByteString" do
    -- Bounded ByteString literals
    let directLit := binApp .EqualsData
      (.App (.Builtin .BData) (bsLit [1, 2, 3]))
      (.App (.Builtin .BData) (bsLit [1, 2, 3]))
    checkAlphaEq "bData literals"
      (simplifyDataIdentity directLit)
      (binApp .EqualsByteString (bsLit [1, 2, 3]) (bsLit [1, 2, 3]))

    -- Bounded aliases via ReplicateByte, EncodeUtf8, bitwise ops, ComplementByteString, SliceByteString, Case
    let complex := Expr.Lam n
      (Expr.Lam c
        (Expr.Let
          [ (a, binApp .ReplicateByte (.Var n) (intLit 0x41), false)
          , (b, .App (.Builtin .EncodeUtf8) (strLit "ada"), false)
          , (x, .App (.App (.App (.Builtin .AndByteString) (boolLit false)) (.Var a)) (.Var b), false)
          , (y, .App (.Builtin .ComplementByteString)
                  (.App (.App (.App (.Builtin .SliceByteString) (intLit 0)) (intLit 4)) (.Var b)), false)
          , (z, .Case (.Var c) [bsLit [9], .Var x], false)
          ]
          (binApp .EqualsData (.App (.Builtin .BData) (.Var z)) (.App (.Builtin .BData) (.Var y)))))
    let expectedComplex := Expr.Lam n
      (Expr.Lam c
        (Expr.Let
          [ (a, binApp .ReplicateByte (.Var n) (intLit 0x41), false)
          , (b, .App (.Builtin .EncodeUtf8) (strLit "ada"), false)
          , (x, .App (.App (.App (.Builtin .AndByteString) (boolLit false)) (.Var a)) (.Var b), false)
          , (y, .App (.Builtin .ComplementByteString)
                  (.App (.App (.App (.Builtin .SliceByteString) (intLit 0)) (intLit 4)) (.Var b)), false)
          , (z, .Case (.Var c) [bsLit [9], .Var x], false)
          ]
          (binApp .EqualsByteString (.Var z) (.Var y))))
    checkAlphaEq "bData bounded complex ops"
      (simplifyDataIdentity complex) expectedComplex

    -- Boundary 65536-byte literal IS bounded
    let maxBs := bsLit (List.replicate 65536 0x42)
    let maxExpr := binApp .EqualsData (.App (.Builtin .BData) maxBs) (.App (.Builtin .BData) (bsLit [1]))
    checkAlphaEq "bData 65536 bytes rewrites"
      (simplifyDataIdentity maxExpr)
      (binApp .EqualsByteString maxBs (bsLit [1]))

  test "rule1_negative_variant_e_oversized_unbounded" do
    -- Oversized literal (> 65536 bytes) must NOT rewrite
    let hugeBs := bsLit (List.replicate 65537 0x41)
    let hugeExpr := binApp .EqualsData (.App (.Builtin .BData) hugeBs) (.App (.Builtin .BData) (bsLit [1]))
    checkAlphaEq "bData >65536 bytes preserved" (simplifyDataIdentity hugeExpr) hugeExpr

    -- UnBData is NOT guaranteed <= 65536 bytes
    let unbExpr := Expr.Lam d
      (binApp .EqualsData
        (.App (.Builtin .BData) (.App (.Builtin .UnBData) (.Var d)))
        (.App (.Builtin .BData) (bsLit [1])))
    checkAlphaEq "bData unBData preserved" (simplifyDataIdentity unbExpr) unbExpr

    -- Opaque cryptographic hash outputs are NOT statically bounded in the kernel
    let shaExpr := Expr.Lam x
      (binApp .EqualsData
        (.App (.Builtin .BData) (.App (.Builtin .Sha2_256) (.Var x)))
        (.App (.Builtin .BData) (bsLit [0])))
    checkAlphaEq "bData sha2_256 preserved" (simplifyDataIdentity shaExpr) shaExpr

    -- Unknown parameter is NOT bounded
    let paramExpr := Expr.Lam x
      (binApp .EqualsData (.App (.Builtin .BData) (.Var x)) (.App (.Builtin .BData) (bsLit [1])))
    checkAlphaEq "bData unknown var preserved" (simplifyDataIdentity paramExpr) paramExpr

  test "rule2_disjoint_pureDataKind" do
    -- Literal vs literal and constructor vs constructor
    checkAlphaEq "Data.I vs Data.B"
      (simplifyDataIdentity (binApp .EqualsData (dataLit (.I 1)) (dataLit (.B ⟨#[1]⟩))))
      (boolLit false)
    checkAlphaEq "Data.List vs Data.Map"
      (simplifyDataIdentity (binApp .EqualsData (dataLit (.List [])) (dataLit (.Map []))))
      (boolLit false)
    checkAlphaEq "Data.Constr 0 vs Data.Constr 1"
      (simplifyDataIdentity (binApp .EqualsData (dataLit (.Constr 0 [])) (dataLit (.Constr 1 []))))
      (boolLit false)

    -- Builtin Data constructors with pure known operands and var lookup
    let viaVars := Expr.Let
      [ (a, .App (.Builtin .IData) (intLit 42), false)
      , (b, .App (.Builtin .ListData) (dataListLit [.I 1]), false)
      , (x, binApp .ConstrData (intLit 3) (dataListLit []), false)
      , (y, binApp .ConstrData (intLit 4) (dataListLit []), false)
      , (z, .App (.Builtin .MapData) (pairDataListLit []), false)
      ]
      (.Constr 0
        [ binApp .EqualsData (.Var a) (.Var b)
        , binApp .EqualsData (.Var x) (.Var y)
        , binApp .EqualsData (.Var z) (.App (.Builtin .BData) (bsLit [7]))
        ])
    let expectedViaVars := Expr.Let
      [ (a, .App (.Builtin .IData) (intLit 42), false)
      , (b, .App (.Builtin .ListData) (dataListLit [.I 1]), false)
      , (x, binApp .ConstrData (intLit 3) (dataListLit []), false)
      , (y, binApp .ConstrData (intLit 4) (dataListLit []), false)
      , (z, .App (.Builtin .MapData) (pairDataListLit []), false)
      ]
      (.Constr 0 [boolLit false, boolLit false, boolLit false])
    checkAlphaEq "disjoint pureDataKind via vars"
      (simplifyDataIdentity viaVars) expectedViaVars

    -- Same kind must NOT simplify to false
    let sameConstr := binApp .EqualsData
      (binApp .ConstrData (intLit 2) (dataListLit [.I 1]))
      (binApp .ConstrData (intLit 2) (dataListLit [.I 2]))
    checkAlphaEq "same constr tag preserved" (simplifyDataIdentity sameConstr) sameConstr

    -- Negative Variant E / purity / type guards for Rule 2
    let negTag := binApp .EqualsData
      (binApp .ConstrData (intLit (-1)) (dataListLit []))
      (dataLit (.I 0))
    let hugeTag := binApp .EqualsData
      (binApp .ConstrData (intLit (2 ^ 64)) (dataListLit []))
      (dataLit (.I 0))
    let impureOp := binApp .EqualsData
      (.App (.Builtin .IData) (traced "side" (intLit 1)))
      (dataLit (.B ⟨#[]⟩))
    let badArg := binApp .EqualsData
      (.App (.Builtin .IData) (bsLit [1]))
      (dataLit (.B ⟨#[]⟩))
    let unknownOp := Expr.Lam x
      (binApp .EqualsData (.App (.Builtin .IData) (.Var x)) (dataLit (.B ⟨#[]⟩)))
    for (label, expr) in [
        ("ConstrData negative tag", negTag),
        ("ConstrData >= 2^64 tag", hugeTag),
        ("impure IData", impureOp),
        ("wrong type IData", badArg),
        ("unknown param IData", unknownOp)] do
      checkAlphaEq label (simplifyDataIdentity expr) expr

  test "rule3_reflexive_var_comparisons" do
    let pos := Expr.Lam p
      (Expr.Let
        [ (d, .App (.Builtin .IData) (intLit 7), false)
        , (b, .App (.Builtin .ComplementByteString) (bsLit [1, 2]), false)
        , (x, .App (.Builtin .DecodeUtf8) (.Var p), false)
        ]
        (.Constr 0
          [ binApp .EqualsData (.Var d) (.Var d)
          , binApp .EqualsByteString (.Var b) (.Var b)
          , binApp .LessThanByteString (.Var b) (.Var b)
          , binApp .LessThanEqualsByteString (.Var b) (.Var b)
          , binApp .EqualsString (.Var x) (.Var x)
          ]))
    let expectedPos := Expr.Lam p
      (Expr.Let
        [ (d, .App (.Builtin .IData) (intLit 7), false)
        , (b, .App (.Builtin .ComplementByteString) (bsLit [1, 2]), false)
        , (x, .App (.Builtin .DecodeUtf8) (.Var p), false)
        ]
        (.Constr 0
          [ boolLit true
          , boolLit true
          , boolLit false
          , boolLit true
          , boolLit true
          ]))
    checkAlphaEq "reflexive var comparisons positive" (simplifyDataIdentity pos) expectedPos

    -- Negative reflexive cases: distinct vars, non-var expressions, unbounded BS, unknown types
    let distinctVars := Expr.Let
      [ (x, dataLit (.I 1), false)
      , (y, dataLit (.I 1), false)
      ]
      (binApp .EqualsData (.Var x) (.Var y))
    let nonVarExpr := Expr.Lam f (binApp .EqualsData (.App (.Var f) (intLit 1)) (.App (.Var f) (intLit 1)))
    let unboundedBs := Expr.Let
      [(x, bsLit (List.replicate 65537 0x41), false)]
      (binApp .EqualsByteString (.Var x) (.Var x))
    let unknownData := Expr.Lam x (binApp .EqualsData (.Var x) (.Var x))
    let unknownStr := Expr.Lam x (binApp .EqualsString (.Var x) (.Var x))
    for (label, expr) in [
        ("distinct vars", distinctVars),
        ("non-var equalsData", nonVarExpr),
        ("unbounded bs equalsByteString", unboundedBs),
        ("unknown data var", unknownData),
        ("unknown string var", unknownStr)] do
      checkAlphaEq label (simplifyDataIdentity expr) expr

  test "rule4_case_unConstrData_constrData" do
    -- Direct ConstrData with literal fields
    let direct := Expr.Case
      (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 5) (dataListLit [.I 10])))
      [.Lam t (.Lam f (binApp .AddInteger (.Var t) (.App (.Builtin .UnIData) (.App (.Force (.Builtin .HeadList)) (.Var f)))))]
    let expectedDirect := Expr.Let
      [ (t, intLit 5, false)
      , (f, dataListLit [.I 10], false)
      ]
      (binApp .AddInteger (.Var t) (.App (.Builtin .UnIData) (.App (.Force (.Builtin .HeadList)) (.Var f))))
    checkAlphaEq "direct Case(UnConstrData(ConstrData))"
      (simplifyDataIdentity direct) expectedDirect

    -- Bottom-up composition: MkNilData () -> [], then Case(UnConstrData(ConstrData 1 [])) -> Let
    let bottomUp := Expr.Case
      (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 1) (.App (.Builtin .MkNilData) unitLit)))
      [.Lam t (.Lam f (.Var t))]
    let expectedBottomUp := Expr.Let
      [ (t, intLit 1, false)
      , (f, dataListLit [], false)
      ]
      (.Var t)
    checkAlphaEq "bottom-up MkNilData inside Case(UnConstrData(ConstrData))"
      (simplifyDataIdentity bottomUp) expectedBottomUp

    -- Var bound in Γ to ConstrData with Var fields
    let viaVar := Expr.Let
      [ (fs, dataListLit [.I 7], false)
      , (v, binApp .ConstrData (intLit 2) (.Var fs), false)
      ]
      (Expr.Case (.App (.Builtin .UnConstrData) (.Var v))
        [.Lam t (.Lam f (binApp .MkCons (.App (.Builtin .IData) (.Var t)) (.Var f)))])
    let expectedViaVar := Expr.Let
      [ (fs, dataListLit [.I 7], false)
      , (v, binApp .ConstrData (intLit 2) (.Var fs), false)
      ]
      (Expr.Let
        [ (t, intLit 2, false)
        , (f, .Var fs, false)
        ]
        (binApp .MkCons (.App (.Builtin .IData) (.Var t)) (.Var f)))
    checkAlphaEq "var-bound ConstrData inside Case(UnConstrData)"
      (simplifyDataIdentity viaVar) expectedViaVar

    -- Negative guards for Rule 4
    let negTag := Expr.Case
      (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (-1)) (dataListLit [])))
      [.Lam t (.Lam f (.Var t))]
    let hugeTag := Expr.Case
      (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (2 ^ 64)) (dataListLit [])))
      [.Lam t (.Lam f (.Var t))]
    let impureFields := Expr.Case
      (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 0) (traced "eval" (dataListLit []))))
      [.Lam t (.Lam f (.Var t))]
    let nonAtomVarFields := Expr.Let
      [ (x, dataLit (.I 1), false)
      , (v, binApp .ConstrData (intLit 2) (binApp .MkCons (.Var x) (dataListLit [])), false)
      ]
      (Expr.Case (.App (.Builtin .UnConstrData) (.Var v)) [.Lam t (.Lam f (.Var t))])
    for (label, expr) in [
        ("Rule 4 negative tag", negTag),
        ("Rule 4 tag >= 2^64", hugeTag),
        ("Rule 4 impure fields", impureFields),
        ("Rule 4 var-bound non-atom/non-lit fields", nonAtomVarFields)] do
      checkAlphaEq label (simplifyDataIdentity expr) expr

    -- Direct rewrite helper avoids variable capture when `t` appears in `fields`
    let captureRisk := Expr.Case
      (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 0) (.Var t)))
      [.Lam t (.Lam f (.Var f))]
    checkAlphaEq "unConstrCaseRewrite avoids capture when t in freeVars fields"
      (unConstrCaseRewrite [(t, dataListLit [])] captureRisk) captureRisk

  test "rule5_mkNilData_and_mkNilPairData" do
    let directNil := .App (.Builtin .MkNilData) unitLit
    let directPairNil := .App (.Builtin .MkNilPairData) unitLit
    checkAlphaEq "mkNilData direct" (simplifyDataIdentity directNil) (dataListLit [])
    checkAlphaEq "mkNilPairData direct" (simplifyDataIdentity directPairNil) (pairDataListLit [])

    let viaUnitVar := Expr.Let
      [(u, unitLit, false)]
      (binApp .MkPairData
        (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) (.Var u)))
        (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) (.Var u))))
    let expectedViaUnitVar := Expr.Let
      [(u, unitLit, false)]
      (binApp .MkPairData
        (.App (.Builtin .ListData) (dataListLit []))
        (.App (.Builtin .MapData) (pairDataListLit [])))
    checkAlphaEq "mkNil via unit var" (simplifyDataIdentity viaUnitVar) expectedViaUnitVar

    -- Negative guards: traced unit, non-unit, unknown param
    let tracedNil := .App (.Builtin .MkNilData) (traced "u" unitLit)
    let tracedPairNil := .App (.Builtin .MkNilPairData) (traced "u2" unitLit)
    let nonUnitNil := .App (.Builtin .MkNilData) (intLit 1)
    let unknownNil := Expr.Lam u (.App (.Builtin .MkNilData) (.Var u))
    for (label, expr) in [
        ("traced mkNilData", tracedNil),
        ("traced mkNilPairData", tracedPairNil),
        ("non-unit mkNilData", nonUnitNil),
        ("unknown param mkNilData", unknownNil)] do
      checkAlphaEq label (simplifyDataIdentity expr) expr

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("rule1 bounded bData equals",
          Expr.Let
            [ (a, .App (.Builtin .EncodeUtf8) (strLit "hello"), false)
            , (b, binApp .ReplicateByte (intLit 5) (intLit 0x68), false)
            ]
            (binApp .EqualsData (.App (.Builtin .BData) (.Var a)) (.App (.Builtin .BData) (.Var b))))
      , ("rule1 oversized >65536 fails identically",
          binApp .EqualsData
            (.App (.Builtin .BData) (bsLit (List.replicate 65537 0x41)))
            (.App (.Builtin .BData) (bsLit [1])))
      , ("rule2 disjoint constr tags",
          binApp .EqualsData
            (binApp .ConstrData (intLit 0) (dataListLit [.I 1]))
            (binApp .ConstrData (intLit 1) (dataListLit [.I 1])))
      , ("rule2 invalid tag fails identically",
          binApp .EqualsData
            (binApp .ConstrData (intLit (-1)) (dataListLit []))
            (dataLit (.I 0)))
      , ("rule3 reflexive var tuple",
          Expr.Let
            [ (d, dataLit (.Constr 2 [.I 9]), false)
            , (b, bsLit [1, 2, 3], false)
            , (x, strLit "plutus", false)
            ]
            (.Constr 0
              [ binApp .EqualsData (.Var d) (.Var d)
              , binApp .EqualsByteString (.Var b) (.Var b)
              , binApp .LessThanByteString (.Var b) (.Var b)
              , binApp .LessThanEqualsByteString (.Var b) (.Var b)
              , binApp .EqualsString (.Var x) (.Var x)
              ]))
      , ("rule4 direct Case(UnConstrData(ConstrData))",
          Expr.Case
            (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 7) (dataListLit [.I 11, .I 22])))
            [.Lam t (.Lam f (binApp .AddInteger (.Var t) (.App (.Builtin .UnIData) (.App (.Force (.Builtin .HeadList)) (.Var f)))))])
      , ("rule4 var-bound Case(UnConstrData(ConstrData))",
          Expr.Let
            [ (fs, dataListLit [.I 3, .I 4], false)
            , (v, binApp .ConstrData (intLit 9) (.Var fs), false)
            ]
            (Expr.Case (.App (.Builtin .UnConstrData) (.Var v))
              [.Lam t (.Lam f (binApp .AddInteger (.Var t) (.App (.Builtin .UnIData) (.App (.Force (.Builtin .HeadList)) (.Var f)))))]))
      , ("rule4 negative tag fails identically",
          Expr.Case
            (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (-5)) (dataListLit [])))
            [.Lam t (.Lam f (.Var t))])
      , ("rule5 mkNilData & mkNilPairData",
          binApp .MkPairData
            (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) unitLit))
            (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) unitLit)))
      , ("rule5 traced unit preserves trace",
          .App (.Builtin .ListData) (.App (.Builtin .MkNilData) (traced "keep-trace" unitLit)))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

end Test.MIR.Opt.DataIdentity
