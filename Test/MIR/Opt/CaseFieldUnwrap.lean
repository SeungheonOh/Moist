import Test.MIR.Opt.Soundness
import Moist.MIR.Compile
import Moist.MIR.Optimize.Advanced.CaseFieldUnwrap

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.CaseFieldUnwrap

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework
open Moist.MIR.Advanced.CaseFieldUnwrap

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def mapDataLit (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  dataLit (.Map ps)

private def traced (msg : String) (e : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String msg, .AtomicType .TypeString))) e

private def iDataE (x : Expr) : Expr := .App (.Builtin .IData) x
private def unIDataE (x : Expr) : Expr := .App (.Builtin .UnIData) x
private def bDataE (x : Expr) : Expr := .App (.Builtin .BData) x
private def unBDataE (x : Expr) : Expr := .App (.Builtin .UnBData) x
private def listDataE (x : Expr) : Expr := .App (.Builtin .ListData) x
private def unListDataE (x : Expr) : Expr := .App (.Builtin .UnListData) x
private def mapDataE (x : Expr) : Expr := .App (.Builtin .MapData) x
private def unMapDataE (x : Expr) : Expr := .App (.Builtin .UnMapData) x
private def fstPairE (x : Expr) : Expr := .App (.Force (.Force (.Builtin .FstPair))) x
private def sndPairE (x : Expr) : Expr := .App (.Force (.Force (.Builtin .SndPair))) x
private def headListE (x : Expr) : Expr := .App (.Force (.Builtin .HeadList)) x
private def tailListE (x : Expr) : Expr := .App (.Force (.Builtin .TailList)) x
private def unConstrE (x : Expr) : Expr := .App (.Builtin .UnConstrData) x
private def equalsDataE (a b : Expr) : Expr := .App (.App (.Builtin .EqualsData) a) b
private def equalsIntE (a b : Expr) : Expr := .App (.App (.Builtin .EqualsInteger) a) b
private def addIntE (a b : Expr) : Expr := .App (.App (.Builtin .AddInteger) a) b
private def appendBsE (a b : Expr) : Expr := .App (.App (.Builtin .AppendByteString) a) b

private def ifThenElseDelayed (c t f : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) c) (.Delay t)) (.Delay f))

private def chooseListDelayed (l e ne : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Force (.Builtin .ChooseList))) l) (.Delay e)) (.Delay ne))

private def ifThenElseDirect (c t f : Expr) : Expr :=
  .App (.App (.App (.Force (.Builtin .IfThenElse)) c) t) f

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
  let optimized := Advanced.simplifyCaseFieldUnwrap original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private partial def countUnMapData : Expr → Nat
  | .Builtin .UnMapData => 1
  | .Lam _ b | .Fix _ b | .Force b | .Delay b => countUnMapData b
  | .App f a => countUnMapData f + countUnMapData a
  | .Constr _ fs => (fs.map countUnMapData).foldl (· + ·) 0
  | .Case s alts => countUnMapData s + (alts.map countUnMapData).foldl (· + ·) 0
  | .Let bs b => (bs.map fun (_, r, _) => countUnMapData r).foldl (· + ·) 0 + countUnMapData b
  | _ => 0

private partial def countUnListData : Expr → Nat
  | .Builtin .UnListData => 1
  | .Lam _ b | .Fix _ b | .Force b | .Delay b => countUnListData b
  | .App f a => countUnListData f + countUnListData a
  | .Constr _ fs => (fs.map countUnListData).foldl (· + ·) 0
  | .Case s alts => countUnListData s + (alts.map countUnListData).foldl (· + ·) 0
  | .Let bs b => (bs.map fun (_, r, _) => countUnListData r).foldl (· + ·) 0 + countUnListData b
  | _ => 0

private partial def countUnIData : Expr → Nat
  | .Builtin .UnIData => 1
  | .Lam _ b | .Fix _ b | .Force b | .Delay b => countUnIData b
  | .App f a => countUnIData f + countUnIData a
  | .Constr _ fs => (fs.map countUnIData).foldl (· + ·) 0
  | .Case s alts => countUnIData s + (alts.map countUnIData).foldl (· + ·) 0
  | .Let bs b => (bs.map fun (_, r, _) => countUnIData r).foldl (· + ·) 0 + countUnIData b
  | _ => 0

private partial def countUnBData : Expr → Nat
  | .Builtin .UnBData => 1
  | .Lam _ b | .Fix _ b | .Force b | .Delay b => countUnBData b
  | .App f a => countUnBData f + countUnBData a
  | .Constr _ fs => (fs.map countUnBData).foldl (· + ·) 0
  | .Case s alts => countUnBData s + (alts.map countUnBData).foldl (· + ·) 0
  | .Let bs b => (bs.map fun (_, r, _) => countUnBData r).foldl (· + ·) 0 + countUnBData b
  | _ => 0

private partial def countIfThenElse : Expr → Nat
  | .Builtin .IfThenElse => 1
  | .Lam _ b | .Fix _ b | .Force b | .Delay b => countIfThenElse b
  | .App f a => countIfThenElse f + countIfThenElse a
  | .Constr _ fs => (fs.map countIfThenElse).foldl (· + ·) 0
  | .Case s alts => countIfThenElse s + (alts.map countIfThenElse).foldl (· + ·) 0
  | .Let bs b => (bs.map fun (_, r, _) => countIfThenElse r).foldl (· + ·) 0 + countIfThenElse b
  | _ => 0

private def vKey : VarId := sourceVar 950
private def vMap : VarId := sourceVar 951
private def vLookup : VarId := sourceVar 952
private def vXs : VarId := sourceVar 953
private def vHead : VarId := sourceVar 954
private def vTail : VarId := sourceVar 955
private def vRes : VarId := sourceVar 956
private def vField0 : VarId := sourceVar 957
private def vField1 : VarId := sourceVar 958
private def vOther : VarId := sourceVar 959
private def vSel : VarId := sourceVar 960
private def vOuter : VarId := sourceVar 961
private def vInner : VarId := sourceVar 962

/-- `AssocMap.lookup` / `ValueLookup`-style recursive `Fix` returning
    `Constr 0 []` (`none`) or `Constr 1 [UnMapData (sndPair h)]` (`some`). -/
private def assocMapLookupFix : Expr :=
  .Fix vLookup (.Lam vKey (.Lam vXs
    (chooseListDelayed (.Var vXs)
      (.Constr 0 [])
      (.Let [(vHead, headListE (.Var vXs), false), (vTail, tailListE (.Var vXs), false)]
        (ifThenElseDelayed
          (equalsDataE (fstPairE (.Var vHead)) (.Var vKey))
          (.Constr 1 [unMapDataE (sndPairE (.Var vHead))])
          (.App (.App (.Var vLookup) (.Var vKey)) (.Var vTail)))))))

def tests : TestTree := suite "case-field-unwrap" do
  test "valueLookup_fix_case_unMapData_mapData" do
    -- ValueLookup pattern: Fix lookup returns Constr 0 [] | Constr 1 [UnMapData _],
    -- then Case unpacks Constr 1 x -> UnMapData (MapData x)
    let lookupCall := .App (.App (.Var vLookup) (.Var vKey)) (unMapDataE (.Var vMap))
    let program (m k : Expr) : Expr :=
      .Let [(vMap, m, false), (vKey, k, false), (vLookup, assocMapLookupFix, false)]
        (.Case lookupCall
          [traced "miss" (intLit 0),
           .Lam vField0
             (traced "hit" (unMapDataE (mapDataE (.Var vField0))))])

    -- Check knownCaseFieldKind detects tag 1 field 0 is .pairDataList
    check "knownCaseFieldKind detects Fix call tag 1 field 0 is pairDataList"
      (knownCaseFieldKind 32 [(vLookup, assocMapLookupFix)] [] 1 0 .pairDataList lookupCall)

    -- Check UnMapData (MapData vField0) was simplified away
    let sampleMap := mapDataLit
      [(.B ⟨#[1]⟩, .Map [(.B ⟨#[10]⟩, .I 42)]),
       (.B ⟨#[2]⟩, .Map [(.B ⟨#[20]⟩, .I 99)])]
    let progHit := program sampleMap (dataLit (.B ⟨#[2]⟩))
    let optHit := Advanced.simplifyCaseFieldUnwrap progHit
    check "UnMapData count decreased (inner UnMapData in Fix stays, outer UnMapData(MapData) removed)"
      (countUnMapData optHit + 1 == countUnMapData progHit)
    checkTraceAndNative "valueLookup_hit" progHit

    let progMiss := program sampleMap (dataLit (.B ⟨#[3]⟩))
    checkTraceAndNative "valueLookup_miss" progMiss

    let progEmpty := program (mapDataLit []) (dataLit (.B ⟨#[1]⟩))
    checkTraceAndNative "valueLookup_empty" progEmpty

    -- EdgeValueLookup shape: Fix returns Option<Data>, Case wraps Constr 1 [UnMapData x],
    -- then outer Case destructs Constr 1 y -> UnMapData (MapData y)
    let edgeFix : Expr :=
      .Fix vLookup (.Lam vKey (.Lam vXs
        (chooseListDelayed (.Var vXs)
          (.Constr 0 [])
          (.Let [(vHead, headListE (.Var vXs), false), (vTail, tailListE (.Var vXs), false)]
            (ifThenElseDelayed
              (equalsDataE (fstPairE (.Var vHead)) (.Var vKey))
              (.Constr 1 [sndPairE (.Var vHead)])
              (.App (.App (.Var vLookup) (.Var vKey)) (.Var vTail)))))))
    let edgeScrut : Expr :=
      .Case (.App (.App (.Var vLookup) (.Var vKey)) (unMapDataE (.Var vMap)))
        [.Constr 0 [],
         .Lam vField1 (.Constr 1 [unMapDataE (.Var vField1)])]
    let edgeProgram (m k : Expr) : Expr :=
      .Let [(vMap, m, false), (vKey, k, false), (vLookup, edgeFix, false)]
        (.Case edgeScrut
          [traced "edge_miss" (intLit 0),
           .Lam vField0
             (traced "edge_hit" (unMapDataE (mapDataE (.Var vField0))))])
    let edgeHit := edgeProgram sampleMap (dataLit (.B ⟨#[2]⟩))
    let optEdgeHit := Advanced.simplifyCaseFieldUnwrap edgeHit
    check "EdgeValueLookup Case(Fix)[Constr 0 [], Lam x (Constr 1 [UnMapData x])] simplifies outer UnMapData(MapData)"
      (countUnMapData optEdgeHit + 1 == countUnMapData edgeHit)
    checkTraceAndNative "edgeValueLookup_hit" edgeHit
    checkTraceAndNative "edgeValueLookup_miss" (edgeProgram sampleMap (dataLit (.B ⟨#[3]⟩)))

  test "all_field_kinds_dataList_integer_byteString_bool" do
    -- 1. dataList field
    let scrutList := .Constr 0 [unListDataE (dataLit (.List [.I 1, .I 2]))]
    let progList := .Case scrutList [.Lam vField0 (unListDataE (listDataE (.Var vField0)))]
    check "dataList Case field unListData(listData x) simplified"
      (countUnListData (Advanced.simplifyCaseFieldUnwrap progList) == 1)
    checkTraceAndNative "dataList_case_field" progList

    -- 2. integer field
    let scrutInt := .Constr 0 [addIntE (intLit 10) (intLit 32)]
    let progInt := .Case scrutInt [.Lam vField0 (unIDataE (iDataE (.Var vField0)))]
    check "integer Case field unIData(iData x) simplified"
      (countUnIData (Advanced.simplifyCaseFieldUnwrap progInt) == 0)
    checkTraceAndNative "integer_case_field" progInt

    -- 3. byteString field
    let scrutBs := .Constr 0 [appendBsE (bsLit [1, 2]) (bsLit [3])]
    let progBs := .Case scrutBs [.Lam vField0 (unBDataE (bDataE (.Var vField0)))]
    check "byteString Case field unBData(bData x) simplified"
      (countUnBData (Advanced.simplifyCaseFieldUnwrap progBs) == 0)
    checkTraceAndNative "byteString_case_field" progBs

    -- 4. bool field -> Force (IfThenElse x (Delay t) (Delay f)) -> Case x [f, t]
    let scrutBool := .Constr 0 [equalsIntE (intLit 5) (intLit 5)]
    let progBool :=
      .Case scrutBool
        [.Lam vField0
          (ifThenElseDelayed (.Var vField0)
            (traced "then" (intLit 100))
            (traced "else" (intLit 200)))]
    check "bool Case field IfThenElse lowered to Case"
      (countIfThenElse (Advanced.simplifyCaseFieldUnwrap progBool) == 0)
    checkTraceAndNative "bool_case_field_true" progBool

    let scrutBoolFalse := .Constr 0 [equalsIntE (intLit 5) (intLit 6)]
    let progBoolFalse :=
      .Case scrutBoolFalse
        [.Lam vField0
          (ifThenElseDelayed (.Var vField0)
            (traced "then" (intLit 100))
            (traced "else" (intLit 200)))]
    checkTraceAndNative "bool_case_field_false" progBoolFalse

    -- 5. Direct / resolveHead-aliased builtins in App heads
    let aliasedProg :=
      .Let [(vOuter, .Builtin .UnIData, false), (vInner, .Builtin .IData, false)]
        (.Case (.Constr 0 [intLit 77])
          [.Lam vField0 (.App (.Var vOuter) (.App (.Var vInner) (.Var vField0)))])
    check "resolveHead-aliased UnIData(IData v) simplified"
      (countUnIData (Advanced.simplifyCaseFieldUnwrap aliasedProg) == 1)
    checkTraceAndNative "aliased_unIData_iData" aliasedProg

    -- 6. Unforced IfThenElse inside analyzed producer (tag 0 is Data, tag 1 is Integer)
    let unforcedBranch :=
      ifThenElseDirect (equalsIntE (intLit 1) (intLit 1))
        (.Constr 0 [iDataE (intLit 11)])
        (.Constr 1 [intLit 22])
    let progUnforced :=
      .Case unforcedBranch
        [.Lam vField0 (unIDataE (iDataE (.Var vField0))),
         .Lam vField1 (unIDataE (iDataE (.Var vField1)))]
    check "unforced IfThenElse branch tag 1 integer field simplified (tag 0 Data kept)"
      (countUnIData (Advanced.simplifyCaseFieldUnwrap progUnforced) == 1)
    checkTraceAndNative "unforced_ite_branch" progUnforced

    -- 7. knownList 2-alt Case & constructorPair 1-alt Case inside analyzed producer
    let knownListProducer :=
      .Case (sndPairE (unConstrE (dataLit (.Constr 7 [.I 42]))))
        [.Lam vHead (.Lam vTail (.Constr 1 [unIDataE (.Var vHead)])),
         .Constr 0 []]
    let progKnownListProd :=
      .Case knownListProducer
        [intLit 0, .Lam vField0 (unIDataE (iDataE (.Var vField0)))]
    check "knownList 2-alt Case producer simplifies outer UnIData(IData)"
      (countUnIData (Advanced.simplifyCaseFieldUnwrap progKnownListProd) == 1)
    checkTraceAndNative "knownList_producer_case" progKnownListProd

    let constrPairProducer :=
      .Case (unConstrE (dataLit (.Constr 7 [.I 99])))
        [.Lam vField0 (.Lam vField1 (.Constr 0 [unIDataE (headListE (.Var vField1))]))]
    let progConstrPairProd :=
      .Case constrPairProducer
        [.Lam vField0 (unIDataE (iDataE (.Var vField0)))]
    check "constructorPair 1-alt Case producer simplifies outer UnIData(IData)"
      (countUnIData (Advanced.simplifyCaseFieldUnwrap progConstrPairProd) == 1)
    checkTraceAndNative "constrPair_producer_case" progConstrPairProd

  test "negative_and_guard_cases" do
    -- 1. Wrong tag: tag 0 returns Constr 0 [IData 1], tag 1 returns Constr 1 [UnMapData ...];
    --    tag 0 alt should NOT get pairDataList fact, tag 1 alt should NOT get integer fact
    let twoTagScrut :=
      ifThenElseDelayed (equalsIntE (intLit 1) (intLit 2))
        (.Constr 0 [intLit 5])
        (.Constr 1 [unMapDataE (mapDataLit [(.I 1, .I 2)])])
    let wrongTagProg :=
      .Case twoTagScrut
        [.Lam vField0 (unMapDataE (mapDataE (.Var vField0))),
         .Lam vField1 (unIDataE (iDataE (.Var vField1)))]
    check "wrong tag keeps UnMapData and UnIData untouched"
      (countUnMapData (Advanced.simplifyCaseFieldUnwrap wrongTagProg) == 2 &&
        countUnIData (Advanced.simplifyCaseFieldUnwrap wrongTagProg) == 1)

    -- 2. Wrong field index: Constr 0 [intLit 1, unMapData ...]
    let twoFieldScrut :=
      .Constr 0 [intLit 1, unMapDataE (mapDataLit [(.I 1, .I 2)])]
    let wrongIdxProg : Expr :=
      .Case twoFieldScrut
        [.Lam vField0 (.Lam vField1
          (addIntE
            (unIDataE (iDataE (.Var vField0)))
            (sndPairE (.Var vField1))))]
    check "right field index simplifies UnIData (IData vField0)"
      (countUnIData (Advanced.simplifyCaseFieldUnwrap wrongIdxProg) == 0)
    -- vField0 is integer -> simplified; if we swap them:
    let wrongIdxSwapped :=
      .Case twoFieldScrut
        [.Lam vField0 (.Lam vField1
          (.Constr 0 [unMapDataE (mapDataE (.Var vField0)),
                      unIDataE (iDataE (.Var vField1))]))]
    check "wrong field index keeps both UnMapData and UnIData untouched"
      (countUnMapData (Advanced.simplifyCaseFieldUnwrap wrongIdxSwapped) == 2 &&
        countUnIData (Advanced.simplifyCaseFieldUnwrap wrongIdxSwapped) == 1)

    -- 3. Mixed Constr 1 returning integer in one arm and pairDataList in the other
    let mixedScrut :=
      ifThenElseDelayed (equalsIntE (intLit 1) (intLit 1))
        (.Constr 1 [intLit 42])
        (.Constr 1 [unMapDataE (mapDataLit [(.I 1, .I 2)])])
    let mixedProg :=
      .Case mixedScrut
        [.Error,
         .Lam vField0
           (.Constr 0 [unMapDataE (mapDataE (.Var vField0)),
                       unIDataE (iDataE (.Var vField0))])]
    check "mixed Constr 1 types infer neither integer nor pairDataList"
      (countUnMapData (Advanced.simplifyCaseFieldUnwrap mixedProg) == 2 &&
        countUnIData (Advanced.simplifyCaseFieldUnwrap mixedProg) == 1)

    -- 4. Shadowing by inner Lam / Let / Case clears fieldFacts
    let shadowedByLam :=
      .Case (.Constr 0 [intLit 5])
        [.Lam vField0
          (.App (.Lam vField0 (unIDataE (iDataE (.Var vField0)))) (iDataE (intLit 9)))]
    -- Note: uniqueOptimizationBinders renames inner vField0, AND even if not, clear works;
    -- test that evaluation stays exact (iData 9 is Data, not Integer, so unIData(iData (iData 9)) would fail if rewritten!)
    checkTraceAndNative "shadowed_by_lam_fails_as_expected" shadowedByLam

    let shadowedByLet :=
      .Case (.Constr 0 [intLit 5])
        [.Lam vField0
          (.Let [(vField0, iDataE (intLit 9), false)] (unIDataE (iDataE (.Var vField0))))]
    checkTraceAndNative "shadowed_by_let_preserves_failure" shadowedByLet

    -- 5. Impure / non-delayed IfThenElse on bool field is NOT lowered
    let impureIte :=
      .Case (.Constr 0 [equalsIntE (intLit 1) (intLit 1)])
        [.Lam vField0
          (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) (.Var vField0))
            (.Delay (intLit 1))) .Error))]
    check "impure IfThenElse arm is NOT lowered"
      (countIfThenElse (Advanced.simplifyCaseFieldUnwrap impureIte) == 1)
    checkTraceAndNative "impure_ite_preserved" impureIte

    let nonDelayedIte :=
      .Case (.Constr 0 [equalsIntE (intLit 1) (intLit 1)])
        [.Lam vField0
          (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) (.Var vField0))
            (.Var vOther)) (.Var vRes)))]
    check "non-delayed IfThenElse is NOT lowered"
      (countIfThenElse (Advanced.simplifyCaseFieldUnwrap nonDelayedIte) == 1)

end Test.MIR.Opt.CaseFieldUnwrap
