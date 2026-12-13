import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.DataEqualityAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.DataEqualityAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.DataEqualityAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def dVar : VarId := ⟨10, .source, "d"⟩
private def dVar2 : VarId := ⟨11, .source, "d2"⟩
private def pVar : VarId := ⟨12, .source, "p"⟩
private def qVar : VarId := ⟨13, .source, "q"⟩
private def fsVar : VarId := ⟨14, .source, "fs"⟩
private def xsVar : VarId := ⟨15, .source, "xs"⟩
private def psVar : VarId := ⟨16, .source, "ps"⟩
private def rVar : VarId := ⟨17, .source, "r"⟩

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def dataListLit (items : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeData) (items.map Const.Data),
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

private def pairDataListLit (items : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))
      (items.map fun (l, r) => Const.Pair (.Data l, .Data r)),
    .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))

private def dataPairLit (l r : Moist.Plutus.Data) : Expr :=
  .Lit (.Pair (.Data l, .Data r),
    .TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))

private def intPairLit (l r : Int) : Expr :=
  .Lit (.Pair (.Integer l, .Integer r),
    .TypeOperator (.TypePair (.AtomicType .TypeInteger) (.AtomicType .TypeInteger)))

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def fstPairE (e : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .FstPair))) e

private def sndPairE (e : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .SndPair))) e

private def nullListE (e : Expr) : Expr :=
  .App (.Force (.Builtin .NullList)) e

private def headListE (e : Expr) : Expr :=
  .App (.Force (.Builtin .HeadList)) e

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
  let optimized := simplifyDataEquality original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkIdempotent (label : String) (e : Expr) : IO Unit := do
  let once := simplifyDataEquality e
  let twice := simplifyDataEquality once
  checkAlphaEq s!"{label}/idempotent" twice once

def tests : TestTree := suite "data-equality-algebra" do
  test "rule1_equalsData_iData_literal" do
    -- Both orientations with literal, var, AddInteger, LengthOfByteString
    let fwd := binApp .EqualsData (.App (.Builtin .IData) (intLit 42)) (dataLit (.I 42))
    let sym := binApp .EqualsData (dataLit (.I 42)) (.App (.Builtin .IData) (intLit 42))
    checkAlphaEq "rule1 forward" (simplifyDataEquality fwd) (binApp .EqualsInteger (intLit 42) (intLit 42))
    checkAlphaEq "rule1 symmetric" (simplifyDataEquality sym) (binApp .EqualsInteger (intLit 42) (intLit 42))

    let withVar := Expr.Lam n
      (Expr.Let [(x, binApp .AddInteger (.Var n) (intLit 1), false)]
        (.Constr 0
          [ binApp .EqualsData (.App (.Builtin .IData) (.Var x)) (dataLit (.I 10))
          , binApp .EqualsData (dataLit (.I (-5))) (.App (.Builtin .IData) (.Var x))
          ]))
    let expectedWithVar := Expr.Lam n
      (Expr.Let [(x, binApp .AddInteger (.Var n) (intLit 1), false)]
        (.Constr 0
          [ binApp .EqualsInteger (.Var x) (intLit 10)
          , binApp .EqualsInteger (.Var x) (intLit (-5))
          ]))
    checkAlphaEq "rule1 var" (simplifyDataEquality withVar) expectedWithVar

  test "rule2_equalsData_bData_literal" do
    let fwd := binApp .EqualsData (.App (.Builtin .BData) (bsLit [1, 2, 3])) (dataLit (.B ⟨#[1, 2, 3]⟩))
    let sym := binApp .EqualsData (dataLit (.B ⟨#[1, 2, 3]⟩)) (.App (.Builtin .BData) (bsLit [1, 2, 3]))
    checkAlphaEq "rule2 forward" (simplifyDataEquality fwd) (binApp .EqualsByteString (bsLit [1, 2, 3]) (bsLit [1, 2, 3]))
    checkAlphaEq "rule2 symmetric" (simplifyDataEquality sym) (binApp .EqualsByteString (bsLit [1, 2, 3]) (bsLit [1, 2, 3]))

    -- Boundary 65536-byte ByteString on both sides
    let maxBytes : ByteArray := ⟨(List.replicate 65536 (0x41 : UInt8)).toArray⟩
    let maxExpr := binApp .EqualsData (.App (.Builtin .BData) (.Lit (.ByteString maxBytes, .AtomicType .TypeByteString)))
      (dataLit (.B maxBytes))
    checkAlphaEq "rule2 65536 boundary"
      (simplifyDataEquality maxExpr)
      (binApp .EqualsByteString (.Lit (.ByteString maxBytes, .AtomicType .TypeByteString))
        (.Lit (.ByteString maxBytes, .AtomicType .TypeByteString)))

    -- Bounded ops (EncodeUtf8, ReplicateByte, SliceByteString, AndByteString, ComplementByteString, Case)
    let boundedOps := Expr.Lam n
      (Expr.Lam c
        (Expr.Let
          [ (a, .App (.Builtin .EncodeUtf8) (strLit "abc"), false)
          , (b, binApp .ReplicateByte (.Var n) (intLit 0x41), false)
          , (x, .App (.App (.App (.Builtin .AndByteString) (boolLit false)) (.Var a)) (.Var b), false)
          , (y, .App (.Builtin .ComplementByteString)
                  (.App (.App (.App (.Builtin .SliceByteString) (intLit 0)) (intLit 2)) (.Var b)), false)
          , (z, .Case (.Var c) [.Var x, .Var y], false)
          ]
          (.Constr 0
            [ binApp .EqualsData (.App (.Builtin .BData) (.Var z)) (dataLit (.B ⟨#[0x41, 0x41]⟩))
            , binApp .EqualsData (dataLit (.B ⟨#[]⟩)) (.App (.Builtin .BData) (.Var a))
            ])))
    let expectedBounded := Expr.Lam n
      (Expr.Lam c
        (Expr.Let
          [ (a, .App (.Builtin .EncodeUtf8) (strLit "abc"), false)
          , (b, binApp .ReplicateByte (.Var n) (intLit 0x41), false)
          , (x, .App (.App (.App (.Builtin .AndByteString) (boolLit false)) (.Var a)) (.Var b), false)
          , (y, .App (.Builtin .ComplementByteString)
                  (.App (.App (.App (.Builtin .SliceByteString) (intLit 0)) (intLit 2)) (.Var b)), false)
          , (z, .Case (.Var c) [.Var x, .Var y], false)
          ]
          (.Constr 0
            [ binApp .EqualsByteString (.Var z) (bsLit [0x41, 0x41])
            , binApp .EqualsByteString (.Var a) (bsLit [])
            ])))
    checkAlphaEq "rule2 bounded ops" (simplifyDataEquality boundedOps) expectedBounded

  test "rule3_and_rule4_listData_mapData_empty" do
    let listFwd := Expr.Lam dVar
      (Expr.Let [(xsVar, .App (.Builtin .UnListData) (.Var dVar), false)]
        (binApp .EqualsData (.App (.Builtin .ListData) (.Var xsVar)) (dataLit (.List []))))
    let listSym := Expr.Lam dVar
      (Expr.Let [(xsVar, .App (.Builtin .UnListData) (.Var dVar), false)]
        (binApp .EqualsData (dataLit (.List [])) (.App (.Builtin .ListData) (.Var xsVar))))
    let expectedList := Expr.Lam dVar
      (Expr.Let [(xsVar, .App (.Builtin .UnListData) (.Var dVar), false)]
        (nullListE (.Var xsVar)))
    checkAlphaEq "rule3 forward" (simplifyDataEquality listFwd) expectedList
    checkAlphaEq "rule3 symmetric" (simplifyDataEquality listSym) expectedList

    let mapFwd := Expr.Lam dVar
      (Expr.Let [(psVar, .App (.Builtin .UnMapData) (.Var dVar), false)]
        (binApp .EqualsData (.App (.Builtin .MapData) (.Var psVar)) (dataLit (.Map []))))
    let mapSym := Expr.Lam dVar
      (Expr.Let [(psVar, .App (.Builtin .UnMapData) (.Var dVar), false)]
        (binApp .EqualsData (dataLit (.Map [])) (.App (.Builtin .MapData) (.Var psVar))))
    let expectedMap := Expr.Lam dVar
      (Expr.Let [(psVar, .App (.Builtin .UnMapData) (.Var dVar), false)]
        (nullListE (.Var psVar)))
    checkAlphaEq "rule4 forward" (simplifyDataEquality mapFwd) expectedMap
    checkAlphaEq "rule4 symmetric" (simplifyDataEquality mapSym) expectedMap

  test "rule5_and_rule6_fst_snd_unConstrData" do
    -- Rule 5 direct pure total trace-free
    let fstDirectPure := fstPairE (.App (.Builtin .UnConstrData)
      (binApp .ConstrData (intLit 7) (dataListLit [.I 1, .I 2])))
    checkAlphaEq "rule5 direct pure" (simplifyDataEquality fstDirectPure) (intLit 7)

    -- Rule 5 direct with non-total / tracing fs retains evaluation in Let
    let tracedFs := Expr.App (.Builtin .UnListData) (traced "keep-fs" (dataLit (.List [.I 9])))
    let fstDirectImpure := fstPairE (.App (.Builtin .UnConstrData)
      (binApp .ConstrData (intLit 3) tracedFs))
    let resFstImpure := simplifyDataEquality fstDirectImpure
    check "rule5 direct tracing retains Let" (resFstImpure matches .Let [(_, _, false)] (.Lit (.Integer 3, _)))

    -- Rule 5 via .Var d (including chained alias d2 = d)
    let fstVar := Expr.Lam dVar2
      (Expr.Let
        [ (dVar, binApp .ConstrData (intLit 5) (.App (.Builtin .UnListData) (.Var dVar2)), false)
        , (x, .Var dVar, false)
        ]
        (fstPairE (.App (.Builtin .UnConstrData) (.Var x))))
    let expectedFstVar := Expr.Lam dVar2
      (Expr.Let
        [ (dVar, binApp .ConstrData (intLit 5) (.App (.Builtin .UnListData) (.Var dVar2)), false)
        , (x, .Var dVar, false)
        ]
        (intLit 5))
    checkAlphaEq "rule5 var" (simplifyDataEquality fstVar) expectedFstVar

    -- Rule 6 direct (pure and tracing)
    let sndDirect := Expr.Lam dVar2
      (sndPairE (.App (.Builtin .UnConstrData)
        (binApp .ConstrData (intLit 4) (.App (.Builtin .UnListData) (.Var dVar2)))))
    checkAlphaEq "rule6 direct" (simplifyDataEquality sndDirect)
      (.Lam dVar2 (.App (.Builtin .UnListData) (.Var dVar2)))

    -- Rule 6 via .Var d with pure atom .Var fs and dataListLit
    let sndVarAtom := Expr.Let
      [ (fsVar, dataListLit [.I 10, .I 20], false)
      , (dVar, binApp .ConstrData (intLit 1) (.Var fsVar), false)
      ]
      (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar)))
    checkAlphaEq "rule6 var atom" (simplifyDataEquality sndVarAtom)
      (.Let
        [ (fsVar, dataListLit [.I 10, .I 20], false)
        , (dVar, binApp .ConstrData (intLit 1) (.Var fsVar), false)
        ]
        (.Var fsVar))

    let sndVarLit := Expr.Let
      [(dVar, binApp .ConstrData (intLit 2) (dataListLit [.I 3]), false)]
      (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar)))
    checkAlphaEq "rule6 var lit" (simplifyDataEquality sndVarLit)
      (.Let
        [(dVar, binApp .ConstrData (intLit 2) (dataListLit [.I 3]), false)]
        (dataListLit [.I 3]))

    -- Bottom-up composition: Rule 6 feeds Rule 3
    let composed := binApp .EqualsData
      (.App (.Builtin .ListData)
        (sndPairE (.App (.Builtin .UnConstrData)
          (binApp .ConstrData (intLit 0) (dataListLit [.I 1])))))
      (dataLit (.List []))
    checkAlphaEq "rule6 feeds rule3 bottom-up"
      (simplifyDataEquality composed)
      (nullListE (dataListLit [.I 1]))

  test "rule7_mkPairData_fst_snd" do
    let viaMkPair := Expr.Lam a
      (Expr.Lam b
        (Expr.Let [(pVar, binApp .MkPairData (.App (.Builtin .IData) (.Var a)) (.App (.Builtin .BData) (.Var b)), false)]
          (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar)))))
    checkAlphaEq "rule7 mkPairData var"
      (simplifyDataEquality viaMkPair)
      (.Lam a (.Lam b (.Let [(pVar, binApp .MkPairData (.App (.Builtin .IData) (.Var a)) (.App (.Builtin .BData) (.Var b)), false)]
        (.Var pVar))))

    let viaHeadList := Expr.Lam psVar
      (Expr.Let [(pVar, headListE (.App (.Builtin .UnMapData) (.Var psVar)), false)]
        (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar))))
    checkAlphaEq "rule7 headList pairDataList"
      (simplifyDataEquality viaHeadList)
      (.Lam psVar (.Let [(pVar, headListE (.App (.Builtin .UnMapData) (.Var psVar)), false)]
        (.Var pVar)))

    let viaLit := Expr.Let [(pVar, dataPairLit (.I 1) (.B ⟨#[2]⟩), false)]
      (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar)))
    checkAlphaEq "rule7 lit"
      (simplifyDataEquality viaLit)
      (.Let [(pVar, dataPairLit (.I 1) (.B ⟨#[2]⟩), false)] (.Var pVar))

  test "negative_guards" do
    -- Rule 1: non-Integer in IData, unknown var, wrong Data constructor
    let badIData := binApp .EqualsData (.App (.Builtin .IData) (bsLit [1])) (dataLit (.I 1))
    let unknownIData := Expr.Lam x (binApp .EqualsData (.App (.Builtin .IData) (.Var x)) (dataLit (.I 1)))
    let wrongDataTag1 := binApp .EqualsData (.App (.Builtin .IData) (intLit 1)) (dataLit (.B ⟨#[]⟩))

    -- Rule 2: 65537-byte ByteString (both in literal BData and in Data.B), UnBData, Sha2_256, unknown param
    let hugeArr : ByteArray := ⟨(List.replicate 65537 (0x42 : UInt8)).toArray⟩
    let hugeLitExpr := binApp .EqualsData (.App (.Builtin .BData) (bsLit [1])) (dataLit (.B hugeArr))
    let hugeArgExpr := binApp .EqualsData
      (.App (.Builtin .BData) (.Lit (.ByteString hugeArr, .AtomicType .TypeByteString)))
      (dataLit (.B ⟨#[1]⟩))
    let unBDataExpr := Expr.Lam dVar
      (binApp .EqualsData (.App (.Builtin .BData) (.App (.Builtin .UnBData) (.Var dVar))) (dataLit (.B ⟨#[]⟩)))
    let shaExpr := Expr.Lam x
      (binApp .EqualsData (.App (.Builtin .BData) (.App (.Builtin .Sha2_256) (.Var x))) (dataLit (.B ⟨#[]⟩)))
    let unknownBData := Expr.Lam x (binApp .EqualsData (.App (.Builtin .BData) (.Var x)) (dataLit (.B ⟨#[]⟩)))

    -- Rules 3 & 4: non-empty list/map, unknown var, wrong list element type
    let nonEmptyList := binApp .EqualsData (.App (.Builtin .ListData) (dataListLit [])) (dataLit (.List [.I 1]))
    let unknownList := Expr.Lam xsVar (binApp .EqualsData (.App (.Builtin .ListData) (.Var xsVar)) (dataLit (.List [])))
    let nonEmptyMap := binApp .EqualsData (.App (.Builtin .MapData) (pairDataListLit [])) (dataLit (.Map [(.I 1, .I 2)]))
    let unknownMap := Expr.Lam psVar (binApp .EqualsData (.App (.Builtin .MapData) (.Var psVar)) (dataLit (.Map [])))

    -- Rules 5 & 6: bad word64Ok tag (-1, 2^64) on both direct and .Var d
    let negTagDirectFst := fstPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (-1)) (dataListLit [])))
    let hugeTagDirectFst := fstPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (2 ^ 64)) (dataListLit [])))
    let negTagVarFst := Expr.Let [(dVar, binApp .ConstrData (intLit (-1)) (dataListLit []), false)]
      (fstPairE (.App (.Builtin .UnConstrData) (.Var dVar)))
    let hugeTagVarFst := Expr.Let [(dVar, binApp .ConstrData (intLit (2 ^ 64)) (dataListLit []), false)]
      (fstPairE (.App (.Builtin .UnConstrData) (.Var dVar)))
    let negTagDirectSnd := sndPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (-1)) (dataListLit [])))
    let hugeTagDirectSnd := sndPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (2 ^ 64)) (dataListLit [])))
    let negTagVarSnd := Expr.Let [(dVar, binApp .ConstrData (intLit (-1)) (dataListLit []), false)]
      (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar)))
    let hugeTagVarSnd := Expr.Let [(dVar, binApp .ConstrData (intLit (2 ^ 64)) (dataListLit []), false)]
      (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar)))

    -- Rules 5 & 6 direct: unknown fs
    let unknownFsDirectFst := Expr.Lam fsVar
      (fstPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 0) (.Var fsVar))))
    let unknownFsDirectSnd := Expr.Lam fsVar
      (sndPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 0) (.Var fsVar))))

    -- Rule 6 .Var d: non-pure / non-atom fs (MkCons, UnListData, traced)
    let mkConsFsVarSnd := Expr.Let
      [ (a, dataLit (.I 1), false)
      , (dVar, binApp .ConstrData (intLit 0) (.App (.App (.Force (.Builtin .MkCons)) (.Var a)) (dataListLit [])), false)
      ]
      (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar)))
    let unListFsVarSnd := Expr.Lam x
      (Expr.Let [(dVar, binApp .ConstrData (intLit 0) (.App (.Builtin .UnListData) (.Var x)), false)]
        (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar))))
    let tracedFsVarSnd := Expr.Let
      [(dVar, binApp .ConstrData (intLit 0) (traced "side" (dataListLit [])), false)]
      (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar)))

    -- Rule 7: distinct vars, non-pair p, unknown var p, non-var argument
    let distinctVars := Expr.Let
      [ (pVar, dataPairLit (.I 1) (.I 2), false)
      , (qVar, dataPairLit (.I 1) (.I 2), false)
      ]
      (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var qVar)))
    let intPairNonData := Expr.Let [(pVar, intPairLit 1 2, false)]
      (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar)))
    let unknownParamPair := Expr.Lam pVar
      (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar)))
    let nonVarPair := binApp .MkPairData
      (fstPairE (dataPairLit (.I 1) (.I 2)))
      (sndPairE (dataPairLit (.I 1) (.I 2)))

    for (label, expr) in [
        ("bad IData arg", badIData),
        ("unknown IData arg", unknownIData),
        ("wrong Data tag for IData", wrongDataTag1),
        ("65537-byte Data.B literal", hugeLitExpr),
        ("65537-byte BData arg", hugeArgExpr),
        ("UnBData in Rule 2", unBDataExpr),
        ("Sha2_256 in Rule 2", shaExpr),
        ("unknown BData arg", unknownBData),
        ("non-empty Data.List", nonEmptyList),
        ("unknown ListData arg", unknownList),
        ("non-empty Data.Map", nonEmptyMap),
        ("unknown MapData arg", unknownMap),
        ("Rule 5 direct tag -1", negTagDirectFst),
        ("Rule 5 direct tag 2^64", hugeTagDirectFst),
        ("Rule 5 var tag -1", negTagVarFst),
        ("Rule 5 var tag 2^64", hugeTagVarFst),
        ("Rule 6 direct tag -1", negTagDirectSnd),
        ("Rule 6 direct tag 2^64", hugeTagDirectSnd),
        ("Rule 6 var tag -1", negTagVarSnd),
        ("Rule 6 var tag 2^64", hugeTagVarSnd),
        ("Rule 5 direct unknown fs", unknownFsDirectFst),
        ("Rule 6 direct unknown fs", unknownFsDirectSnd),
        ("Rule 6 var non-atom MkCons fs", mkConsFsVarSnd),
        ("Rule 6 var non-atom UnListData fs", unListFsVarSnd),
        ("Rule 6 var traced fs", tracedFsVarSnd),
        ("Rule 7 distinct vars", distinctVars),
        ("Rule 7 int pair", intPairNonData),
        ("Rule 7 unknown var", unknownParamPair),
        ("Rule 7 non-var pair", nonVarPair)] do
      checkAlphaEq label (simplifyDataEquality expr) expr

  test "shadowing_fix_and_idempotency" do
    -- Shadowed binder: outer `dVar` is ConstrData 0 [], inner `Lam dVar` shadows it with unknown Data
    let shadowLam := Expr.Let [(dVar, binApp .ConstrData (intLit 0) (dataListLit []), false)]
      (.Lam dVar (fstPairE (.App (.Builtin .UnConstrData) (.Var dVar))))
    checkAlphaEq "shadowed lam dVar preserved" (simplifyDataEquality shadowLam) shadowLam

    -- Shadowed binder in Let: outer `dVar` is ConstrData 1 [], inner `dVar` is ConstrData 2 [.I 9]
    let shadowLet := Expr.Let
      [ (dVar, binApp .ConstrData (intLit 1) (dataListLit []), false)
      , (dVar, binApp .ConstrData (intLit 2) (dataListLit [.I 9]), false)
      ]
      (fstPairE (.App (.Builtin .UnConstrData) (.Var dVar)))
    checkTraceAndNative "shadowed let dVar parity" shadowLet
    let (resShadow, _) ← Soundness.tracedObservation (simplifyDataEquality shadowLet)
    checkEq "shadowed let returns 2" resShadow "(con integer 2)"

    -- Shadowed binder in Rule 7: outer `pVar` is DataPair, inner `pVar` is Int
    let shadowPair := Expr.Let [(pVar, dataPairLit (.I 1) (.I 2), false)]
      (.Lam pVar (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar))))
    checkAlphaEq "shadowed lam pVar preserved" (simplifyDataEquality shadowPair) shadowPair

    -- Fix node: retains outer Lam and simplifies inside Fix body
    let fixExpr := Expr.Fix f
      (.Lam n
        (.Case (binApp .EqualsInteger (.Var n) (intLit 0))
          [ binApp .AddInteger
              (fstPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 1) (dataListLit []))))
              (.App (.Var f) (binApp .SubtractInteger (.Var n) (intLit 1)))
          , .Case (binApp .EqualsData (.App (.Builtin .IData) (.Var n)) (dataLit (.I 0)))
              [intLit 99, intLit 0]
          ]))
    let optFix := simplifyDataEquality fixExpr
    check "fix retains outer Lam" (optFix matches .Fix _ (.Lam _ _))
    checkIdempotent "fixExpr" fixExpr
    checkTraceAndNative "fixExpr closed application" (.App fixExpr (intLit 3))

    -- Idempotency across composite cases
    let composite := Expr.Let
      [ (fsVar, dataListLit [.I 7], false)
      , (dVar, binApp .ConstrData (intLit 4) (.Var fsVar), false)
      , (pVar, dataPairLit (.I 1) (.B ⟨#[2]⟩), false)
      ]
      (.Constr 0
        [ binApp .EqualsData (.App (.Builtin .IData) (fstPairE (.App (.Builtin .UnConstrData) (.Var dVar))))
            (dataLit (.I 4))
        , binApp .EqualsData (.App (.Builtin .ListData) (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar))))
            (dataLit (.List []))
        , binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar))
        ])
    checkIdempotent "composite" composite
    checkTraceAndNative "composite parity" composite

  test "traced_observation_and_native_eval_equivalence" do
    let hugeArr : ByteArray := ⟨(List.replicate 65537 (0x41 : UInt8)).toArray⟩
    let closedCases : List (String × Expr) :=
      [ ("rule1 fwd true",
          binApp .EqualsData (.App (.Builtin .IData) (intLit 12)) (dataLit (.I 12)))
      , ("rule1 sym false",
          binApp .EqualsData (dataLit (.I 12)) (.App (.Builtin .IData) (intLit 13)))
      , ("rule1 traced operand",
          binApp .EqualsData (dataLit (.I 5))
            (.App (.Builtin .IData) (.App (.Builtin .UnIData) (traced "r1" (dataLit (.I 5))))))
      , ("rule2 fwd true",
          binApp .EqualsData (.App (.Builtin .BData) (bsLit [1, 2, 3])) (dataLit (.B ⟨#[1, 2, 3]⟩)))
      , ("rule2 sym false",
          binApp .EqualsData (dataLit (.B ⟨#[1, 2]⟩)) (.App (.Builtin .BData) (bsLit [1, 3])))
      , ("rule2 traced operand",
          binApp .EqualsData (dataLit (.B ⟨#[7]⟩))
            (.App (.Builtin .BData) (.App (.Builtin .ComplementByteString) (traced "r2" (bsLit [0xf8])))))
      , ("rule2 65537-byte literal fails identically in EqualsData vs preserved",
          binApp .EqualsData (.App (.Builtin .BData) (bsLit [1])) (dataLit (.B hugeArr)))
      , ("rule3 fwd empty",
          binApp .EqualsData (.App (.Builtin .ListData) (dataListLit [])) (dataLit (.List [])))
      , ("rule3 sym non-empty",
          binApp .EqualsData (dataLit (.List [])) (.App (.Builtin .ListData) (dataListLit [.I 1])))
      , ("rule3 traced",
          binApp .EqualsData (.App (.Builtin .ListData) (.App (.Builtin .UnListData) (traced "r3" (dataLit (.List [])))))
            (dataLit (.List [])))
      , ("rule4 fwd empty",
          binApp .EqualsData (.App (.Builtin .MapData) (pairDataListLit [])) (dataLit (.Map [])))
      , ("rule4 sym non-empty",
          binApp .EqualsData (dataLit (.Map [])) (.App (.Builtin .MapData) (pairDataListLit [(.I 1, .I 2)])))
      , ("rule4 traced",
          binApp .EqualsData (dataLit (.Map []))
            (.App (.Builtin .MapData) (.App (.Builtin .UnMapData) (traced "r4" (dataLit (.Map []))))))
      , ("rule5 direct pure",
          fstPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit 9) (dataListLit [.I 1]))))
      , ("rule5 direct traced",
          fstPairE (.App (.Builtin .UnConstrData)
            (binApp .ConstrData (intLit 9) (.App (.Builtin .UnListData) (traced "r5" (dataLit (.List [.I 1])))))))
      , ("rule5 direct negative tag fails identically",
          fstPairE (.App (.Builtin .UnConstrData) (binApp .ConstrData (intLit (-1)) (dataListLit []))))
      , ("rule5 var",
          Expr.Let [(dVar, binApp .ConstrData (intLit 11) (traced "r5v" (dataListLit [])), false)]
            (fstPairE (.App (.Builtin .UnConstrData) (.Var dVar))))
      , ("rule6 direct traced",
          sndPairE (.App (.Builtin .UnConstrData)
            (binApp .ConstrData (intLit 2) (.App (.Builtin .UnListData) (traced "r6" (dataLit (.List [.I 4])))))))
      , ("rule6 var atom",
          Expr.Let
            [ (fsVar, dataListLit [.I 5, .I 6], false)
            , (dVar, binApp .ConstrData (intLit 3) (.Var fsVar), false)
            ]
            (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar))))
      , ("rule6 var lit",
          Expr.Let [(dVar, binApp .ConstrData (intLit 4) (dataListLit [.I 8]), false)]
            (sndPairE (.App (.Builtin .UnConstrData) (.Var dVar))))
      , ("rule7 mkPairData",
          Expr.Let [(pVar, binApp .MkPairData (dataLit (.I 1)) (dataLit (.B ⟨#[2]⟩)), false)]
            (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar))))
      , ("rule7 headList",
          Expr.Let
            [ (psVar, pairDataListLit [(.I 3, .I 4)], false)
            , (pVar, headListE (.Var psVar), false)
            ]
            (binApp .MkPairData (fstPairE (.Var pVar)) (sndPairE (.Var pVar))))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

end Test.MIR.Opt.DataEqualityAlgebra
