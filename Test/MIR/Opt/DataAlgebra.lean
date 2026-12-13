import Test.MIR.Opt.Soundness
import Moist.MIR.Compile
import Moist.MIR.Optimize.Advanced.DataAlgebra

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.DataAlgebra

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def unitLit : Expr := .Lit (.Unit, .AtomicType .TypeUnit)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def dataListLit (ds : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeData) (ds.map Const.Data),
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

private def pairDataListLit (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))
      (ps.map Const.pairData),
    .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))

private def traced (msg : String) (e : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String msg, .AtomicType .TypeString))) e

private def iDataE (x : Expr) : Expr := .App (.Builtin .IData) x
private def unIDataE (x : Expr) : Expr := .App (.Builtin .UnIData) x
private def bDataE (x : Expr) : Expr := .App (.Builtin .BData) x
private def unBDataE (x : Expr) : Expr := .App (.Builtin .UnBData) x
private def equalsDataE (a b : Expr) : Expr := .App (.App (.Builtin .EqualsData) a) b
private def equalsIntE (a b : Expr) : Expr := .App (.App (.Builtin .EqualsInteger) a) b
private def mkPairDataE (a b : Expr) : Expr := .App (.App (.Builtin .MkPairData) a) b
private def fstPairE (p : Expr) : Expr := .App (.Force (.Force (.Builtin .FstPair))) p
private def sndPairE (p : Expr) : Expr := .App (.Force (.Force (.Builtin .SndPair))) p
private def mkNilDataE (u : Expr) : Expr := .App (.Builtin .MkNilData) u
private def mkNilPairDataE (u : Expr) : Expr := .App (.Builtin .MkNilPairData) u
private def nullListE (xs : Expr) : Expr := .App (.Force (.Builtin .NullList)) xs
private def listDataE (xs : Expr) : Expr := .App (.Builtin .ListData) xs
private def unListDataE (xs : Expr) : Expr := .App (.Builtin .UnListData) xs
private def mapDataE (xs : Expr) : Expr := .App (.Builtin .MapData) xs
private def unMapDataE (xs : Expr) : Expr := .App (.Builtin .UnMapData) xs
private def constrDataE (tag fields : Expr) : Expr := .App (.App (.Builtin .ConstrData) tag) fields
private def divIntE (a b : Expr) : Expr := .App (.App (.Builtin .DivideInteger) a) b

private def chooseDataDelayed (d c m l i b : Expr) : Expr :=
  .Force (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) d)
    (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b))

private def chooseDataDirect (d c m l i b : Expr) : Expr :=
  .App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) d) c) m) l) i) b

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
  let optimized := Advanced.dataAlgebra original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def hasVar : VarId := sourceVar 901
private def otherVar : VarId := sourceVar 902
private def thirdVar : VarId := sourceVar 903

def tests : TestTree := suite "data-algebra" do
  test "positive_unIData_unBData_equalsData_nullList" do
    -- 1. unIData (iData x)
    checkAlphaEq "unIData (iData lit)"
      (Advanced.dataAlgebra (unIDataE (iDataE (intLit 42))))
      (intLit 42)
    let addE := .App (.App (.Builtin .AddInteger) (intLit 3)) (intLit 4)
    checkAlphaEq "unIData (iData (3 + 4))"
      (Advanced.dataAlgebra (unIDataE (iDataE addE)))
      addE
    checkAlphaEq "unIData (iData let-var)"
      (Advanced.dataAlgebra (.Let [(hasVar, intLit 9, false)] (unIDataE (iDataE (.Var hasVar)))))
      (.Let [(hasVar, intLit 9, false)] (.Var hasVar))

    -- 2. unBData (bData x)
    let bs1 := bsLit [1, 2, 3]
    checkAlphaEq "unBData (bData lit)"
      (Advanced.dataAlgebra (unBDataE (bDataE bs1)))
      bs1
    let appBs := .App (.App (.Builtin .AppendByteString) (bsLit [1])) (bsLit [2])
    checkAlphaEq "unBData (bData append)"
      (Advanced.dataAlgebra (unBDataE (bDataE appBs)))
      appBs
    checkAlphaEq "unBData (bData let-var)"
      (Advanced.dataAlgebra (.Let [(hasVar, bs1, false)] (unBDataE (bDataE (.Var hasVar)))))
      (.Let [(hasVar, bs1, false)] (.Var hasVar))

    -- 2a. unMapData (mapData xs)
    let pdLit := pairDataListLit [(.B ⟨#[1]⟩, .I 42)]
    checkAlphaEq "unMapData (mapData lit)"
      (Advanced.dataAlgebra (unMapDataE (mapDataE pdLit)))
      pdLit
    let innerUnMap := unMapDataE (dataLit (.Map [(.I 1, .I 2)]))
    checkAlphaEq "unMapData (mapData (unMapData d))"
      (Advanced.dataAlgebra (unMapDataE (mapDataE innerUnMap)))
      innerUnMap
    checkAlphaEq "unMapData (mapData let-var)"
      (Advanced.dataAlgebra (.Let [(hasVar, pdLit, false)] (unMapDataE (mapDataE (.Var hasVar)))))
      (.Let [(hasVar, pdLit, false)] (.Var hasVar))

    -- 2b. unListData (listData xs)
    let dLit := dataListLit [.I 1, .B ⟨#[2]⟩]
    checkAlphaEq "unListData (listData lit)"
      (Advanced.dataAlgebra (unListDataE (listDataE dLit)))
      dLit
    let innerUnList := unListDataE (dataLit (.List [.I 1]))
    checkAlphaEq "unListData (listData (unListData d))"
      (Advanced.dataAlgebra (unListDataE (listDataE innerUnList)))
      innerUnList
    checkAlphaEq "unListData (listData let-var)"
      (Advanced.dataAlgebra (.Let [(hasVar, dLit, false)] (unListDataE (listDataE (.Var hasVar)))))
      (.Let [(hasVar, dLit, false)] (.Var hasVar))

    -- 3. equalsData (iData a) (iData b) (works for arbitrary integers too)
    let bigInt := intLit (2 ^ 80 + 7)
    checkAlphaEq "equalsData (iData a) (iData b)"
      (Advanced.dataAlgebra (equalsDataE (iDataE (intLit (-5))) (iDataE bigInt)))
      (equalsIntE (intLit (-5)) bigInt)

    -- 5. nullList (mkNilData u) and nullList (mkNilPairData u)
    checkAlphaEq "nullList (mkNilData ())"
      (Advanced.dataAlgebra (nullListE (mkNilDataE unitLit)))
      (boolLit true)
    checkAlphaEq "nullList (mkNilPairData ())"
      (Advanced.dataAlgebra (nullListE (mkNilPairDataE unitLit)))
      (boolLit true)
    checkAlphaEq "nullList (mkNilData let-unit)"
      (Advanced.dataAlgebra (.Let [(hasVar, unitLit, false)] (nullListE (mkNilDataE (.Var hasVar)))))
      (.Let [(hasVar, unitLit, false)] (boolLit true))

    -- Closed native & trace checks
    checkTraceAndNative "pos_unIData" (unIDataE (iDataE addE))
    checkTraceAndNative "pos_unBData" (unBDataE (bDataE appBs))
    checkTraceAndNative "pos_unMapData_mapData" (unMapDataE (mapDataE pdLit))
    checkTraceAndNative "pos_unListData_listData" (unListDataE (listDataE dLit))
    checkTraceAndNative "pos_equalsData_int_eq" (equalsDataE (iDataE bigInt) (iDataE bigInt))
    checkTraceAndNative "pos_equalsData_int_ne" (equalsDataE (iDataE (intLit (-5))) (iDataE bigInt))
    checkTraceAndNative "pos_nullList_data" (nullListE (mkNilDataE unitLit))
    checkTraceAndNative "pos_nullList_pair" (nullListE (mkNilPairDataE unitLit))

  test "positive_fstPair_sndPair_and_evaluation_order" do
    -- Pure total known Data literals collapse directly without extra let-bindings
    let lit1 := dataLit (.I 10)
    let lit2 := dataLit (.B ⟨#[4, 5]⟩)
    checkAlphaEq "fstPair pure total mkPairData"
      (Advanced.dataAlgebra (fstPairE (mkPairDataE lit1 lit2)))
      lit1
    checkAlphaEq "sndPair pure total mkPairData"
      (Advanced.dataAlgebra (sndPairE (mkPairDataE lit1 lit2)))
      lit2

    -- Known-Data App operands whose totality is not statically guaranteed retain a-then-b order
    let d1 := iDataE (intLit 10)
    let d2 := bDataE (bsLit [4, 5])
    checkTraceAndNative "fstPair_app_knownData_retains_order" (fstPairE (mkPairDataE d1 d2))
    checkTraceAndNative "sndPair_app_knownData_retains_order" (sndPairE (mkPairDataE d1 d2))

    -- Tracing / failing operands preserve exact a-then-b evaluation order
    let tA := iDataE (traced "a" (intLit 1))
    let tB := iDataE (traced "b" (intLit 2))
    let failA := iDataE (divIntE (intLit 1) (intLit 0))
    let failB := iDataE (divIntE (intLit 1) (intLit 0))

    -- fstPair must evaluate a BEFORE b!
    let fstTraceAB := fstPairE (mkPairDataE tA tB)
    checkTraceAndNative "fstPair_trace_a_then_b" fstTraceAB
    let (_, trFstAB) ← Soundness.tracedObservation (Advanced.dataAlgebra fstTraceAB)
    checkEq "fstPair_trace_order" trFstAB ["a", "b"]

    let fstFailA := fstPairE (mkPairDataE failA tB)
    checkTraceAndNative "fstPair_failA_before_traceB" fstFailA
    let (resFailA, trFailA) ← Soundness.tracedObservation (Advanced.dataAlgebra fstFailA)
    checkEq "fstPair_failA_res" resFailA "failure"
    checkEq "fstPair_failA_no_traceB" trFailA []

    let fstFailB := fstPairE (mkPairDataE tA failB)
    checkTraceAndNative "fstPair_traceA_before_failB" fstFailB
    let (resFailB, trFailB) ← Soundness.tracedObservation (Advanced.dataAlgebra fstFailB)
    checkEq "fstPair_failB_res" resFailB "failure"
    checkEq "fstPair_failB_saw_traceA" trFailB ["a"]

    -- sndPair must evaluate a BEFORE b!
    let sndTraceAB := sndPairE (mkPairDataE tA tB)
    checkTraceAndNative "sndPair_trace_a_then_b" sndTraceAB
    let (_, trSndAB) ← Soundness.tracedObservation (Advanced.dataAlgebra sndTraceAB)
    checkEq "sndPair_trace_order" trSndAB ["a", "b"]

    let sndFailA := sndPairE (mkPairDataE failA (iDataE (intLit 9)))
    checkTraceAndNative "sndPair_failA_preserved" sndFailA
    let (resSndFailA, _) ← Soundness.tracedObservation (Advanced.dataAlgebra sndFailA)
    checkEq "sndPair_failA_res" resSndFailA "failure"

    -- Let-bound variable aliases also work
    checkTraceAndNative "fstPair_let_alias"
      (.Let [(hasVar, d1, false), (otherVar, d2, false)]
        (fstPairE (mkPairDataE (.Var hasVar) (.Var otherVar))))
    checkTraceAndNative "sndPair_let_alias"
      (.Let [(hasVar, d1, false), (otherVar, d2, false)]
        (sndPairE (mkPairDataE (.Var hasVar) (.Var otherVar))))

  test "positive_chooseData_variants" do
    let armC := traced "armC" (intLit 100)
    let armM := traced "armM" (intLit 200)
    let armL := traced "armL" (intLit 300)
    let armI := traced "armI" (intLit 400)
    let armB := traced "armB" (intLit 500)

    -- Delayed chooseData over constructors (bottom-up rewrites inner ChooseData to Delay arm,
    -- and chooseDataRewrite collapses Force(ChooseData ...) directly at root)
    checkAlphaEq "chooseDataRewrite (iData x) delayed"
      (Advanced.chooseDataRewrite 0 [] (chooseDataDelayed (iDataE (intLit 7)) armC armM armL armI armB))
      armI
    checkAlphaEq "chooseData (iData x) delayed"
      (Advanced.dataAlgebra (chooseDataDelayed (iDataE (intLit 7)) armC armM armL armI armB))
      (.Force (.Delay armI))
    checkAlphaEq "chooseData (bData x) delayed"
      (Advanced.dataAlgebra (chooseDataDelayed (bDataE (bsLit [9])) armC armM armL armI armB))
      (.Force (.Delay armB))
    checkAlphaEq "chooseData (listData xs) delayed"
      (Advanced.dataAlgebra (chooseDataDelayed (listDataE (dataListLit [.I 1])) armC armM armL armI armB))
      (.Force (.Delay armL))
    checkAlphaEq "chooseData (mapData ps) delayed"
      (Advanced.dataAlgebra (chooseDataDelayed (mapDataE (pairDataListLit [(.I 1, .I 2)])) armC armM armL armI armB))
      (.Force (.Delay armM))
    checkAlphaEq "chooseData (constrData 0 dataListLit) delayed"
      (Advanced.dataAlgebra (chooseDataDelayed (constrDataE (intLit 0) (dataListLit [])) armC armM armL armI armB))
      (.Force (.Delay armC))
    checkTraceAndNative "chooseData_constr_0_mkNilData"
      (chooseDataDelayed (constrDataE (intLit 0) (mkNilDataE unitLit)) armC armM armL armI armB)
    checkAlphaEq "chooseData (constrData (2^64-1) fields) delayed"
      (Advanced.dataAlgebra
        (chooseDataDelayed (constrDataE (intLit (2 ^ 64 - 1)) (dataListLit [.I 1])) armC armM armL armI armB))
      (.Force (.Delay armC))

    -- Direct un-delayed chooseData with pure arms
    checkAlphaEq "chooseData (iData x) pure direct"
      (Advanced.dataAlgebra (chooseDataDirect (iDataE (intLit 7)) (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5)))
      (intLit 4)

    -- Tracing payload retains trace before arm
    let tracedIntChoose :=
      chooseDataDelayed (iDataE (traced "payload" (intLit 7))) armC armM armL armI armB
    checkTraceAndNative "chooseData_iData_traced_payload" tracedIntChoose
    let (_, trChoose) ← Soundness.tracedObservation (Advanced.dataAlgebra tracedIntChoose)
    checkEq "chooseData_iData_trace_order" trChoose ["payload", "armI"]

    -- Let-bound payload alias
    let letChoose :=
      .Let [(hasVar, bDataE (bsLit [1, 2]), false)]
        (chooseDataDelayed (.Var hasVar) armC armM armL armI armB)
    checkTraceAndNative "chooseData_let_alias" letChoose

    -- Closed native & trace parity across all 5 delayed heads
    checkTraceAndNative "chooseData_constr_word64"
      (chooseDataDelayed (constrDataE (intLit (2 ^ 64 - 1)) (dataListLit [.I 1])) armC armM armL armI armB)
    checkTraceAndNative "chooseData_map"
      (chooseDataDelayed (mapDataE (pairDataListLit [(.I 1, .I 2)])) armC armM armL armI armB)
    checkTraceAndNative "chooseData_list"
      (chooseDataDelayed (listDataE (dataListLit [.I 1])) armC armM armL armI armB)
    checkTraceAndNative "chooseData_int"
      (chooseDataDelayed (iDataE (intLit 7)) armC armM armL armI armB)
    checkTraceAndNative "chooseData_bs"
      (chooseDataDelayed (bDataE (bsLit [9])) armC armM armL armI armB)

  test "negative_and_guard_cases" do
    -- Unknown variable x must NOT be simplified away
    let unknownUnIData := unIDataE (iDataE (.Var hasVar))
    checkAlphaEq "unIData (iData unknown) untouched"
      (Advanced.dataAlgebra unknownUnIData) unknownUnIData

    let unknownUnBData := unBDataE (bDataE (.Var hasVar))
    checkAlphaEq "unBData (bData unknown) untouched"
      (Advanced.dataAlgebra unknownUnBData) unknownUnBData

    let unknownUnMapData := unMapDataE (mapDataE (.Var hasVar))
    checkAlphaEq "unMapData (mapData unknown) untouched"
      (Advanced.dataAlgebra unknownUnMapData) unknownUnMapData

    let unknownUnListData := unListDataE (listDataE (.Var hasVar))
    checkAlphaEq "unListData (listData unknown) untouched"
      (Advanced.dataAlgebra unknownUnListData) unknownUnListData

    let wrongMapData := unMapDataE (mapDataE (dataListLit [.I 1]))
    checkAlphaEq "unMapData (mapData dataList) untouched"
      (Advanced.dataAlgebra wrongMapData) wrongMapData

    let wrongListData := unListDataE (listDataE (pairDataListLit [(.I 1, .I 2)]))
    checkAlphaEq "unListData (listData pairDataList) untouched"
      (Advanced.dataAlgebra wrongListData) wrongListData

    let unknownEqLeft := equalsDataE (iDataE (.Var hasVar)) (iDataE (intLit 1))
    checkAlphaEq "equalsData (iData unknown) (iData 1) untouched"
      (Advanced.dataAlgebra unknownEqLeft) unknownEqLeft

    let unknownEqRight := equalsDataE (iDataE (intLit 1)) (iDataE (.Var hasVar))
    checkAlphaEq "equalsData (iData 1) (iData unknown) untouched"
      (Advanced.dataAlgebra unknownEqRight) unknownEqRight

    -- equalsData (bData a) (bData b) MUST NOT rewrite to equalsByteString (65536 bound)
    let eqBytes := equalsDataE (bDataE (bsLit [1, 2])) (bDataE (bsLit [1, 2]))
    checkAlphaEq "equalsData (bData a) (bData b) untouched"
      (Advanced.dataAlgebra eqBytes) eqBytes

    -- Wrong-typed literals fail type checks
    let wrongInt := unIDataE (iDataE (bsLit [1]))
    checkAlphaEq "unIData (iData bs) untouched"
      (Advanced.dataAlgebra wrongInt) wrongInt

    let wrongNull := nullListE (mkNilDataE (.Var hasVar))
    checkAlphaEq "nullList (mkNilData unknown) untouched"
      (Advanced.dataAlgebra wrongNull) wrongNull

    -- Non-pure arm on un-delayed chooseData must stay untouched
    let impureDirect :=
      chooseDataDirect (iDataE (intLit 7)) (intLit 1) (intLit 2) .Error (intLit 4) (intLit 5)
    checkAlphaEq "chooseData direct impure arm untouched"
      (Advanced.dataAlgebra impureDirect) impureDirect
    checkTraceAndNative "chooseData_direct_impure_arm_failure" impureDirect

    -- ConstrData negative tag or >= 2^64 must preserve Variant E failure!
    let negConstr :=
      chooseDataDelayed (constrDataE (intLit (-1)) (mkNilDataE unitLit))
        (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5)
    checkTraceAndNative "chooseData_constr_neg1_variantE_fail" negConstr
    let (resNeg, _) ← Soundness.tracedObservation (Advanced.dataAlgebra negConstr)
    checkEq "chooseData_constr_neg1_fails" resNeg "failure"

    let bigTagConstr :=
      chooseDataDelayed (constrDataE (intLit (2 ^ 64)) (mkNilDataE unitLit))
        (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5)
    checkTraceAndNative "chooseData_constr_2pow64_variantE_fail" bigTagConstr
    let (resBig, _) ← Soundness.tracedObservation (Advanced.dataAlgebra bigTagConstr)
    checkEq "chooseData_constr_2pow64_fails" resBig "failure"

    -- ConstrData with unknown tag or non-total fields must still evaluate payload
    let unknownTagConstr :=
      chooseDataDelayed (constrDataE (.Var hasVar) (mkNilDataE unitLit))
        (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5)
    check "chooseData_unknown_tag_does_not_drop_constrData"
      (match Advanced.dataAlgebra unknownTagConstr with
       | .Lit (.Integer 1, _) => false
       | _ => true)

    -- fstPair with unknown-typed operand does not rewrite MkPairData
    let unknownFst := fstPairE (mkPairDataE (.Var hasVar) (iDataE (intLit 2)))
    checkAlphaEq "fstPair with unknown Data operand untouched"
      (Advanced.dataAlgebra unknownFst) unknownFst

end Test.MIR.Opt.DataAlgebra
