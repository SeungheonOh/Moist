import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ListConstructAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ListConstructAlgebra

open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.ListConstructAlgebra
open Moist.MIR.Advanced.ConstrPairReuse (emptyDataListLit emptyPairDataListLit)
open Moist.Plutus.Term
open Test.MIR
open Test.Framework

private def vU : VarId := sourceVar 9301
private def vXs : VarId := sourceVar 9302
private def vH : VarId := sourceVar 9303
private def vT : VarId := sourceVar 9304
private def vA : VarId := sourceVar 9305
private def vB : VarId := sourceVar 9306
private def vD : VarId := sourceVar 9307
private def vF : VarId := sourceVar 9308
private def vZ : VarId := sourceVar 9309

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def pairDataLit (fst snd : Moist.Plutus.Data) : Expr :=
  .Lit (.Pair (.Data fst, .Data snd),
    .TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))

private def dataListLit (values : List Moist.Plutus.Data) : Expr :=
  .Lit (.dataList values, .TypeOperator (.TypeList dataType))

private def pairDataListLit (values : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.pairDataList values, .TypeOperator (.TypeList pairDataType))

private def intListLit (values : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (values.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def mkConsApp (h t : Expr) : Expr :=
  .App (.App (.Force (.Builtin .MkCons)) h) t

private def dropListApp (n xs : Expr) : Expr :=
  .App (.App (.Force (.Builtin .DropList)) n) xs

private def mkNilDataApp (u : Expr) : Expr :=
  .App (.Builtin .MkNilData) u

private def mkNilPairDataApp (u : Expr) : Expr :=
  .App (.Builtin .MkNilPairData) u

private def mkPairDataApp (a b : Expr) : Expr :=
  .App (.App (.Builtin .MkPairData) a) b

private def iDataApp (x : Expr) : Expr :=
  .App (.Builtin .IData) x

private def unIDataApp (x : Expr) : Expr :=
  .App (.Builtin .UnIData) x

private def fstPairApp (p : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .FstPair))) p

private def sndPairApp (p : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .SndPair))) p

private def unListDataApp (d : Expr) : Expr :=
  .App (.Builtin .UnListData) d

private def unMapDataApp (d : Expr) : Expr :=
  .App (.Builtin .UnMapData) d

private def addInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def divInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .DivideInteger) lhs) rhs

private def traced (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) body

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
  let optimized := simplifyListConstruct original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyListConstruct fn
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

mutual
  private def hasDropList : Expr → Bool
    | .App (.App (.Force (.Builtin .DropList)) _) _ => true
    | .App f a => hasDropList f || hasDropList a
    | .Lam _ b | .Fix _ b | .Force b | .Delay b => hasDropList b
    | .Constr _ fs => hasDropListList fs
    | .Let bs b => hasDropListBinds bs || hasDropList b
    | .Case s alts => hasDropList s || hasDropListList alts
    | _ => false

  private def hasDropListList : List Expr → Bool
    | [] => false
    | e :: es => hasDropList e || hasDropListList es

  private def hasDropListBinds : List (VarId × Expr × Bool) → Bool
    | [] => false
    | (_, r, _) :: bs => hasDropList r || hasDropListBinds bs
end

mutual
  private def hasMkCons : Expr → Bool
    | .App (.App (.Force (.Builtin .MkCons)) _) _ => true
    | .App f a => hasMkCons f || hasMkCons a
    | .Lam _ b | .Fix _ b | .Force b | .Delay b => hasMkCons b
    | .Constr _ fs => hasMkConsList fs
    | .Let bs b => hasMkConsBinds bs || hasMkCons b
    | .Case s alts => hasMkCons s || hasMkConsList alts
    | _ => false

  private def hasMkConsList : List Expr → Bool
    | [] => false
    | e :: es => hasMkCons e || hasMkConsList es

  private def hasMkConsBinds : List (VarId × Expr × Bool) → Bool
    | [] => false
    | (_, r, _) :: bs => hasMkCons r || hasMkConsBinds bs
end

mutual
  private def countCases : Expr → Nat
    | .Case s alts => 1 + countCases s + countCasesList alts
    | .Lam _ b | .Fix _ b | .Force b | .Delay b => countCases b
    | .App f a => countCases f + countCases a
    | .Constr _ fs => countCasesList fs
    | .Let bs b => countCasesBinds bs + countCases b
    | _ => 0

  private def countCasesList : List Expr → Nat
    | [] => 0
    | e :: es => countCases e + countCasesList es

  private def countCasesBinds : List (VarId × Expr × Bool) → Nat
    | [] => 0
    | (_, r, _) :: bs => countCases r + countCasesBinds bs
end

def tests : TestTree := suite "list-construct-algebra" do
  test "rule1_droplist_one_mkcons_data_and_pair" do
    -- Total, trace-free head elided directly to tail (Data list)
    let drop1Data := dropListApp (intLit 1)
      (mkConsApp (dataLit (.I 10)) (dataListLit [.I 20, .I 30]))
    checkAlphaEq "dropList 1 (mkCons data)"
      (simplifyListConstruct drop1Data)
      (dataListLit [.I 20, .I 30])
    checkTraceAndNative "dropList 1 (mkCons data)" drop1Data

    -- Total, trace-free head via Let-bound IData (Data list)
    let drop1Bound := Expr.Let
      [(vH, iDataApp (intLit 7), false),
       (vT, dataListLit [.I 8], false)]
      (dropListApp (intLit 1) (mkConsApp (.Var vH) (.Var vT)))
    checkAlphaEq "dropList 1 (mkCons varIdata)"
      (simplifyListConstruct drop1Bound)
      (.Let [(vH, iDataApp (intLit 7), false), (vT, dataListLit [.I 8], false)] (.Var vT))
    checkTraceAndNative "dropList 1 (mkCons varIdata)" drop1Bound

    -- PairData list
    let drop1Pair := dropListApp (intLit 1)
      (mkConsApp (pairDataLit (.I 1) (.I 2)) (pairDataListLit [(.I 3, .I 4)]))
    checkAlphaEq "dropList 1 (mkCons pairData)"
      (simplifyListConstruct drop1Pair)
      (pairDataListLit [(.I 3, .I 4)])
    checkTraceAndNative "dropList 1 (mkCons pairData)" drop1Pair

    -- Traced head & tail: evaluation + trace order must be retained via retainEvalTraceFree
    let drop1Traced := dropListApp (intLit 1)
      (mkConsApp (iDataApp (traced "h-trace" (intLit 1)))
        (Expr.Case (traced "t-trace" (boolLit true))
          [dataListLit [.I 2, .I 3], dataListLit [.I 2, .I 3]]))
    check "dropList 1 traced retains evaluation" (!hasDropList (simplifyListConstruct drop1Traced))
    checkTraceAndNative "dropList 1 traced" drop1Traced

    -- Erroring head: failure must be retained
    let drop1ErrHead := dropListApp (intLit 1)
      (mkConsApp (iDataApp (divInt (intLit 1) (intLit 0)))
        (dataListLit [.I 9]))
    checkTraceAndNative "dropList 1 erroring head" drop1ErrHead

  test "rule2_droplist_succ_mkcons_and_fixpoint" do
    -- Single peel: DropList 3 (MkCons h t) -> DropList 2 t (when h is total+trace-free and t is knownDataList)
    let singlePeel := Expr.Lam vD
      (Expr.Let [(vT, unListDataApp (.Var vD), false)]
        (dropListApp (intLit 3) (mkConsApp (dataLit (.I 5)) (.Var vT))))
    checkAlphaEq "dropList 3 (mkCons pure t)"
      (simplifyListConstruct singlePeel)
      (.Lam vD (.Let [(vT, unListDataApp (.Var vD), false)]
        (dropListApp (intLit 2) (.Var vT))))
    checkAppTraceAndNative "dropList 3 (mkCons pure t)" singlePeel
      [dataListLit [], dataListLit [.I 1, .I 2, .I 3]]

    -- Multi-step fixpoint peel: DropList 2 (MkCons h1 (MkCons h2 tail)) -> tail
    let twoPeel := dropListApp (intLit 2)
      (mkConsApp (dataLit (.I 1))
        (mkConsApp (dataLit (.I 2)) (dataListLit [.I 3, .I 4])))
    checkAlphaEq "dropList 2 double mkCons fixpoint"
      (simplifyListConstruct twoPeel)
      (dataListLit [.I 3, .I 4])
    checkTraceAndNative "dropList 2 double mkCons fixpoint" twoPeel

    -- PairData multi-peel
    let pairPeel := dropListApp (intLit 2)
      (mkConsApp (pairDataLit (.I 1) (.I 2))
        (mkConsApp (pairDataLit (.I 3) (.I 4))
          (pairDataListLit [(.I 5, .I 6), (.I 7, .I 8)])))
    checkAlphaEq "dropList 2 double mkCons pairData"
      (simplifyListConstruct pairPeel)
      (pairDataListLit [(.I 5, .I 6), (.I 7, .I 8)])
    checkTraceAndNative "dropList 2 double mkCons pairData" pairPeel

    -- Near-max Int64 positive k (< 2^63): AST & Lean CEK trace check (Plutuz DropList charges linear CPU budget on 2^63-1)
    let nearMaxDrop := dropListApp (intLit (((2 ^ 63 : Nat) : Int) - 1))
      (mkConsApp (dataLit (.I 1)) (dataListLit [.I 2]))
    checkAlphaEq "dropList (2^63 - 1) mkCons"
      (simplifyListConstruct nearMaxDrop)
      (dropListApp (intLit (((2 ^ 63 : Nat) : Int) - 2)) (dataListLit [.I 2]))
    checkEq "dropList (2^63 - 1) mkCons/trace"
      (← Soundness.tracedObservation (simplifyListConstruct nearMaxDrop))
      (← Soundness.tracedObservation nearMaxDrop)

  test "rule3_droplist_mknil_data_and_pair" do
    -- MkNilData / MkNilPairData with negative, zero, and positive int64 k
    for (label, k) in [
        ("neg", (-5 : Int)),
        ("zero", (0 : Int)),
        ("pos", (42 : Int))] do
      let exprData := dropListApp (intLit k) (mkNilDataApp unitLit)
      checkAlphaEq s!"dropList {label} mkNilData"
        (simplifyListConstruct exprData) emptyDataListLit
      checkTraceAndNative s!"dropList {label} mkNilData" exprData

      let exprPair := dropListApp (intLit k) (mkNilPairDataApp unitLit)
      checkAlphaEq s!"dropList {label} mkNilPairData"
        (simplifyListConstruct exprPair) emptyPairDataListLit
      checkTraceAndNative s!"dropList {label} mkNilPairData" exprPair

    -- Int64 boundaries (-2^63 and 2^63 - 1): AST & Lean CEK trace check
    for (label, k) in [
        ("minInt64", -((2 ^ 63 : Nat) : Int)),
        ("maxInt64", ((2 ^ 63 : Nat) : Int) - 1)] do
      let exprData := dropListApp (intLit k) (mkNilDataApp unitLit)
      checkAlphaEq s!"dropList {label} mkNilData"
        (simplifyListConstruct exprData) emptyDataListLit
      checkEq s!"dropList {label} mkNilData/trace"
        (← Soundness.tracedObservation (simplifyListConstruct exprData))
        (← Soundness.tracedObservation exprData)

      let exprPair := dropListApp (intLit k) (mkNilPairDataApp unitLit)
      checkAlphaEq s!"dropList {label} mkNilPairData"
        (simplifyListConstruct exprPair) emptyPairDataListLit
      checkEq s!"dropList {label} mkNilPairData/trace"
        (← Soundness.tracedObservation (simplifyListConstruct exprPair))
        (← Soundness.tracedObservation exprPair)

    -- Impure/tracing knownUnit u retains evaluation before returning empty list
    let tracedUnit := Expr.Case (traced "nil-unit" (boolLit true)) [unitLit, unitLit]
    let dropTracedNilData := dropListApp (intLit 3) (mkNilDataApp tracedUnit)
    check "dropList mkNilData tracedUnit removes DropList"
      (!hasDropList (simplifyListConstruct dropTracedNilData))
    checkTraceAndNative "dropList mkNilData tracedUnit" dropTracedNilData

    let dropTracedNilPair := dropListApp (intLit (-2)) (mkNilPairDataApp tracedUnit)
    check "dropList mkNilPairData tracedUnit removes DropList"
      (!hasDropList (simplifyListConstruct dropTracedNilPair))
    checkTraceAndNative "dropList mkNilPairData tracedUnit" dropTracedNilPair

  test "rule4_case_mkcons_and_uid_freshness" do
    -- 2-arm Case on MkCons (Data list) with reverse-use alt & traced operands
    let consAlt := Expr.Lam vH (.Lam vT
      (mkConsApp (traced "use-h" (.Var vH)) (traced "use-t" (.Var vT))))
    let nilAlt := dataListLit []
    let caseCons2 := Expr.Case
      (mkConsApp (iDataApp (traced "eval-h" (intLit 1)))
        (Expr.Case (traced "eval-t" (boolLit true)) [dataListLit [.I 2], dataListLit [.I 2]]))
      [consAlt, nilAlt]
    let optCons2 := simplifyListConstruct caseCons2
    let eliminatedOuterCase := match optCons2 with
      | .Let [(_, _, false), (_, _, false)] _ => true
      | _ => false
    check "case mkCons 2-arm eliminates outer Case into 2-binding Let" eliminatedOuterCase
    checkTraceAndNative "case mkCons 2-arm trace order" caseCons2

    -- 1-arm Case on MkCons (PairData list) ignoring first arg to test evaluation order
    let pairAlt := Expr.Lam vH (.Lam vT (traced "use-tail" (.Var vT)))
    let caseCons1 := Expr.Case
      (mkConsApp (mkPairDataApp (iDataApp (traced "eval-pair-h" (intLit 1))) (dataLit (.I 2)))
        (Expr.Case (traced "eval-pair-t" (boolLit true))
          [pairDataListLit [(.I 3, .I 4)], pairDataListLit [(.I 3, .I 4)]]))
      [pairAlt]
    let eliminatedOuter1 := match simplifyListConstruct caseCons1 with
      | .Let [(_, _, false), (_, _, false)] _ => true
      | _ => false
    check "case mkCons 1-arm eliminates outer Case" eliminatedOuter1
    checkTraceAndNative "case mkCons 1-arm eval order" caseCons1

    -- Direct check of caseRewrite binder freshness strictly above base & maxUidExpr
    let bigVar : VarId := { uid := 500, origin := .source, hint := "big" }
    let bigCase := Expr.Case
      (mkConsApp (dataLit (.I 1)) (dataListLit [.I 2]))
      [.Lam bigVar (.Var bigVar)]
    match caseRewrite 100 [] bigCase with
    | .Let [(vh, _, false), (vt, _, false)] (.App (.App _ (.Var vh')) (.Var vt')) =>
      check "rule4 vh != vt" (vh != vt)
      check "rule4 vh == vh'" (vh == vh')
      check "rule4 vt == vt'" (vt == vt')
      check "rule4 vh.uid > base" (vh.uid > 100)
      check "rule4 vt.uid > base" (vt.uid > 100)
      check "rule4 vh.uid > maxUidExpr whole" (vh.uid > maxUidExpr bigCase)
      check "rule4 vt.uid > maxUidExpr whole" (vt.uid > maxUidExpr bigCase)
    | other => throw (IO.userError s!"Unexpected rule4 rewrite shape: {repr other}")

  test "rule5_case_mkpairdata_and_uid_freshness" do
    -- 1-arm Case on MkPairData with knownData operands (including tracing)
    let pairAlt := Expr.Lam vA (.Lam vB
      (addInt (unIDataApp (traced "read-b" (.Var vB))) (unIDataApp (traced "read-a" (.Var vA)))))
    let casePair := Expr.Case
      (mkPairDataApp (iDataApp (traced "eval-a" (intLit 10))) (iDataApp (traced "eval-b" (intLit 32))))
      [pairAlt]
    checkTraceAndNative "case mkPairData 1-arm trace order" casePair

    -- Direct check of caseRewrite binder freshness strictly above base & maxUidExpr
    let bigVar : VarId := { uid := 750, origin := .source, hint := "bigPair" }
    let bigCase := Expr.Case
      (mkPairDataApp (dataLit (.I 1)) (dataLit (.I 2)))
      [.Lam bigVar (.Var bigVar)]
    match caseRewrite 200 [] bigCase with
    | .Let [(va, _, false), (vb, _, false)] (.App (.App _ (.Var va')) (.Var vb')) =>
      check "rule5 va != vb" (va != vb)
      check "rule5 va == va'" (va == va')
      check "rule5 vb == vb'" (vb == vb')
      check "rule5 va.uid > base" (va.uid > 200)
      check "rule5 vb.uid > base" (vb.uid > 200)
      check "rule5 va.uid > maxUidExpr whole" (va.uid > maxUidExpr bigCase)
      check "rule5 vb.uid > maxUidExpr whole" (vb.uid > maxUidExpr bigCase)
    | other => throw (IO.userError s!"Unexpected rule5 rewrite shape: {repr other}")

  test "rule6_case_mknil_data_and_pair" do
    -- Pure Unit operand simplifies directly to nilAlt
    let caseNilData := Expr.Case (mkNilDataApp unitLit)
      [.Lam vH (.Lam vT (intLit 99)), intLit 7]
    checkAlphaEq "case mkNilData pure"
      (simplifyListConstruct caseNilData) (intLit 7)
    checkTraceAndNative "case mkNilData pure" caseNilData

    let caseNilPair := Expr.Case (mkNilPairDataApp unitLit)
      [.Lam vH (.Lam vT (intLit 99)), intLit 13]
    checkAlphaEq "case mkNilPairData pure"
      (simplifyListConstruct caseNilPair) (intLit 13)
    checkTraceAndNative "case mkNilPairData pure" caseNilPair

    -- Impure/tracing knownUnit u retains evaluation before nilAlt
    let tracedUnit := Expr.Case (traced "eval-nil-u" (boolLit true)) [unitLit, unitLit]
    let caseTracedNilData := Expr.Case (mkNilDataApp tracedUnit)
      [.Lam vH (.Lam vT (intLit 99)), traced "nil-alt" (intLit 7)]
    checkTraceAndNative "case mkNilData traced u" caseTracedNilData

    let caseTracedNilPair := Expr.Case (mkNilPairDataApp tracedUnit)
      [.Lam vH (.Lam vT (intLit 99)), traced "nil-pair-alt" (intLit 13)]
    checkTraceAndNative "case mkNilPairData traced u" caseTracedNilPair

  test "rule7_case_consfacts_data_and_pair" do
    -- Data list from UnListData d: MkCons h t inside Case (.Var xs) simplifies to .Var xs
    let dataListReconstruct := Expr.Lam vD
      (Expr.Let [(vXs, unListDataApp (.Var vD), false)]
        (Expr.Case (.Var vXs)
          [.Lam vH (.Lam vT (mkConsApp (.Var vH) (.Var vT))),
           dataListLit []]))
    check "rule7 dataList eliminates MkCons" (!hasMkCons (simplifyListConstruct dataListReconstruct))
    checkAppTraceAndNative "rule7 dataList" dataListReconstruct
      [dataLit (.List []), dataLit (.List [.I 1, .I 2, .I 3])]

    -- PairData list from UnMapData d, nested inside Constr with 1-arm Case
    let pairListReconstruct := Expr.Lam vD
      (Expr.Let [(vXs, unMapDataApp (.Var vD), false)]
        (Expr.Case (.Var vXs)
          [.Lam vH (.Lam vT
            (.Constr 0 [fstPairApp (.Var vH), mkConsApp (.Var vH) (.Var vT)]))]))
    check "rule7 pairDataList eliminates MkCons" (!hasMkCons (simplifyListConstruct pairListReconstruct))
    checkAppTraceAndNative "rule7 pairDataList" pairListReconstruct
      [dataLit (.Map [(.I 1, .I 2), (.I 3, .I 4)])]

    -- Data list from Case (MkCons ...) knownDataList via mkNilData + mkCons in Let binding
    let mkNilBound := Expr.Lam vZ
      (Expr.Let [(vXs, mkConsApp (iDataApp (.Var vZ)) (mkNilDataApp unitLit), false)]
        (Expr.Case (.Var vXs)
          [.Lam vH (.Lam vT (mkConsApp (.Var vH) (.Var vT))),
           dataListLit []]))
    let mkNilInnerEliminated := match simplifyListConstruct mkNilBound with
      | .Lam _ (.Let _ (.Case _ alts)) => !alts.any hasMkCons
      | _ => false
    check "rule7 knownDataList via MkCons eliminates inner MkCons" mkNilInnerEliminated
    checkAppTraceAndNative "rule7 knownDataList via MkCons" mkNilBound [intLit 42]

  test "negative_guards" do
    -- 1. DropList k >= 2^63 in Rule 2 (MkCons) and out-of-int64 in Rule 3 (MkNilData / MkNilPairData)
    let dropOverflowCons := dropListApp (intLit ((2 ^ 63 : Nat) : Int))
      (mkConsApp (dataLit (.I 1)) (dataListLit [.I 2]))
    let dropOverflowNil := dropListApp (intLit ((2 ^ 63 : Nat) : Int)) (mkNilDataApp unitLit)
    let dropUnderflowNil := dropListApp (intLit (-((2 ^ 63 : Nat) : Int) - 1)) (mkNilPairDataApp unitLit)
    -- 2. DropList k <= 0 on MkCons (Rule 2 requires 1 < k < 2^63)
    let dropZeroCons := dropListApp (intLit 0) (mkConsApp (dataLit (.I 1)) (dataListLit [.I 2]))
    let dropNegCons := dropListApp (intLit (-1)) (mkConsApp (dataLit (.I 1)) (dataListLit [.I 2]))
    -- 3. Case on list with alts.length > 2 must NEVER fold/reject (Rules 4, 6, 7)
    let threeArmMkCons := Expr.Case (mkConsApp (dataLit (.I 1)) (dataListLit [.I 2]))
      [.Lam vH (.Lam vT (.Var vH)), dataLit (.I 0), dataLit (.I 9)]
    let threeArmMkNil := Expr.Case (mkNilDataApp unitLit)
      [.Lam vH (.Lam vT (intLit 1)), intLit 2, intLit 3]
    let oneArmMkNil := Expr.Case (mkNilPairDataApp unitLit)
      [.Lam vH (.Lam vT (intLit 1))]
    let twoArmMkPair := Expr.Case (mkPairDataApp (dataLit (.I 1)) (dataLit (.I 2)))
      [.Lam vA (.Lam vB (.Var vA)), dataLit (.I 0)]
    let threeArmConsFact := Expr.Lam vD
      (Expr.Let [(vXs, unListDataApp (.Var vD), false)]
        (Expr.Case (.Var vXs)
          [.Lam vH (.Lam vT (mkConsApp (.Var vH) (.Var vT))), dataListLit [], dataListLit []]))
    -- 4. Incompatible MkCons types (mkConsCompatible false)
    let incompatDrop1 := dropListApp (intLit 1) (mkConsApp (intLit 1) (dataListLit [.I 2]))
    let incompatDrop2 := dropListApp (intLit 2) (mkConsApp (intLit 1) (dataListLit [.I 2]))
    let incompatCase := Expr.Case (mkConsApp (intLit 1) (dataListLit [.I 2]))
      [.Lam vH (.Lam vT (.Var vT)), dataListLit []]
    -- 5. Impure / tracing h in Rule 2
    let tracedHeadDrop2 := dropListApp (intLit 2)
      (mkConsApp (traced "impure-h" (dataLit (.I 1))) (dataListLit [.I 2, .I 3]))
    -- 6. Unknown u in Rules 3 and 6
    let unknownUnitDrop := Expr.Lam vU (dropListApp (intLit 1) (mkNilDataApp (.Var vU)))
    let unknownUnitCase := Expr.Lam vU (Expr.Case (mkNilPairDataApp (.Var vU))
      [.Lam vH (.Lam vT (intLit 1)), intLit 2])
    -- 7. Unknown a/b in Rule 5
    let unknownPairCase := Expr.Lam vA (Expr.Case (mkPairDataApp (.Var vA) (dataLit (.I 2)))
      [.Lam vA (.Lam vB (.Var vA))])
    -- 8. Shadowed dominating Γ (Lam/Fix/Let)
    let shadowedGammaNil := Expr.Let [(vU, unitLit, false)]
      (.Lam vU (dropListApp (intLit 1) (mkNilDataApp (.Var vU))))
    let shadowedGammaCons := Expr.Let [(vXs, dataListLit [.I 1], false)]
      (.Lam vXs (Expr.Case (.Var vXs)
        [.Lam vH (.Lam vT (mkConsApp (.Var vH) (.Var vT))), dataListLit []]))

    for (label, expr) in [
        ("drop k >= 2^63 mkCons", dropOverflowCons),
        ("drop k >= 2^63 mkNilData", dropOverflowNil),
        ("drop k < -2^63 mkNilPairData", dropUnderflowNil),
        ("drop k = 0 mkCons", dropZeroCons),
        ("drop k = -1 mkCons", dropNegCons),
        ("3-arm case mkCons", threeArmMkCons),
        ("3-arm case mkNilData", threeArmMkNil),
        ("1-arm case mkNilPairData", oneArmMkNil),
        ("2-arm case mkPairData", twoArmMkPair),
        ("3-arm case consFact", threeArmConsFact),
        ("incompatible mkCons drop1", incompatDrop1),
        ("incompatible mkCons drop2", incompatDrop2),
        ("incompatible mkCons case", incompatCase),
        ("traced head drop2", tracedHeadDrop2),
        ("unknown unit drop", unknownUnitDrop),
        ("unknown unit case", unknownUnitCase),
        ("unknown pair case", unknownPairCase),
        ("shadowed gamma nil", shadowedGammaNil),
        ("shadowed gamma consFact", shadowedGammaCons)] do
      checkAlphaEq s!"unchanged: {label}" (simplifyListConstruct expr) expr

    -- Check semantic preservation on well-formed Plutus negative cases too
    -- (2^63 / -2^63-1 overflow DropList checked on Lean CEK trace since Plutuz charges CPU per DropList count)
    checkEq "negative/dropOverflowCons/trace"
      (← Soundness.tracedObservation (simplifyListConstruct dropOverflowCons))
      (← Soundness.tracedObservation dropOverflowCons)
    checkEq "negative/dropOverflowNil/trace"
      (← Soundness.tracedObservation (simplifyListConstruct dropOverflowNil))
      (← Soundness.tracedObservation dropOverflowNil)
    checkEq "negative/dropUnderflowNil/trace"
      (← Soundness.tracedObservation (simplifyListConstruct dropUnderflowNil))
      (← Soundness.tracedObservation dropUnderflowNil)
    checkTraceAndNative "negative/dropZeroCons" dropZeroCons
    checkTraceAndNative "negative/dropNegCons" dropNegCons
    checkTraceAndNative "negative/threeArmMkCons" threeArmMkCons
    checkTraceAndNative "negative/threeArmMkNil" threeArmMkNil
    checkTraceAndNative "negative/oneArmMkNil" oneArmMkNil
    checkTraceAndNative "negative/twoArmMkPair" twoArmMkPair
    checkTraceAndNative "negative/tracedHeadDrop2" tracedHeadDrop2
    checkAppTraceAndNative "negative/threeArmConsFact" threeArmConsFact [dataLit (.List [.I 1])]

  test "rule7_aliasing_and_shadowing_guards" do
    -- Test walk directly (so uniqueOptimizationBinders does not alpha-rename shadowed binders away)
    let gamma := [(vXs, dataListLit [.I 1, .I 2])]
    -- h == t
    let aliasHT := Expr.Case (.Var vXs)
      [.Lam vH (.Lam vH (mkConsApp (.Var vH) (.Var vH))), dataListLit []]
    checkAlphaEq "walk h == t unchanged" (walk 10000 gamma [] aliasHT) aliasHT
    -- h == xs
    let aliasHXs := Expr.Case (.Var vXs)
      [.Lam vXs (.Lam vT (mkConsApp (.Var vXs) (.Var vT))), dataListLit []]
    checkAlphaEq "walk h == xs unchanged" (walk 10000 gamma [] aliasHXs) aliasHXs
    -- t == xs
    let aliasTXs := Expr.Case (.Var vXs)
      [.Lam vH (.Lam vXs (mkConsApp (.Var vH) (.Var vXs))), dataListLit []]
    checkAlphaEq "walk t == xs unchanged" (walk 10000 gamma [] aliasTXs) aliasTXs

    -- Shadowing consFacts by .Lam, .Fix, .Let, and nested Case lambda binders
    let shadowLam := Expr.Case (.Var vXs)
      [.Lam vH (.Lam vT (.Lam vH (mkConsApp (.Var vH) (.Var vT)))), dataListLit []]
    checkAlphaEq "walk shadowed by Lam" (walk 10000 gamma [] shadowLam) shadowLam

    let shadowFix := Expr.Case (.Var vXs)
      [.Lam vH (.Lam vT (.Fix vT (mkConsApp (.Var vH) (.Var vT)))), dataListLit []]
    checkAlphaEq "walk shadowed by Fix" (walk 10000 gamma [] shadowFix) shadowFix

    let shadowLet := Expr.Case (.Var vXs)
      [.Lam vH (.Lam vT
        (.Let [(vXs, dataListLit [.I 99], false)] (mkConsApp (.Var vH) (.Var vT)))),
       dataListLit []]
    checkAlphaEq "walk shadowed by Let binder" (walk 10000 gamma [] shadowLet) shadowLet

    let vH2 : VarId := sourceVar 9310
    let vT2 : VarId := sourceVar 9311
    let shadowCaseLam := Expr.Case (.Var vXs)
      [.Lam vH (.Lam vT
        (Expr.Case (.Var vT)
          [.Lam vH (.Lam vT2 (mkConsApp (.Var vH) (.Var vT))), dataListLit []])),
       dataListLit []]
    checkAlphaEq "walk shadowed by nested Case Lam"
      (walk 10000 gamma [] shadowCaseLam) shadowCaseLam

    -- Also verify simplifyListConstruct preserves semantics when inner Lam shadows h
    let shadowLamProg := Expr.Lam vD
      (Expr.Let [(vXs, unListDataApp (.Var vD), false)]
        (Expr.Case (.Var vXs)
          [.Lam vH (.Lam vT
            (.App (.Lam vH (mkConsApp (.Var vH) (.Var vT))) (dataLit (.I 99)))),
           dataListLit []]))
    check "simplifyListConstruct shadowed Lam keeps MkCons"
      (hasMkCons (simplifyListConstruct shadowLamProg))
    checkAppTraceAndNative "simplifyListConstruct shadowed Lam" shadowLamProg
      [dataLit (.List [.I 1, .I 2])]

    -- Fix binder shadowing xs in walk (no alpha-renaming) vs Fix binder shadowing h in simplifyListConstruct
    let shadowFixXs := Expr.Case (.Var vXs)
      [.Lam vH (.Lam vT (.Fix vXs (.Lam vH2 (mkConsApp (.Var vH) (.Var vT))))), dataListLit []]
    checkAlphaEq "walk shadowed xs by Fix" (walk 10000 gamma [] shadowFixXs) shadowFixXs

    let shadowFixProg := Expr.Lam vD
      (Expr.Let [(vXs, unListDataApp (.Var vD), false)]
        (Expr.Case (.Var vXs)
          [.Lam vH (.Lam vT
            (.App (.Fix vH (.Lam vH2
              (mkConsApp (.Var vH) (.Var vT)))) (intLit 0))),
           dataListLit []]))
    check "simplifyListConstruct shadowed Fix keeps MkCons"
      (hasMkCons (simplifyListConstruct shadowFixProg))
    checkAppTraceAndNative "simplifyListConstruct shadowed Fix" shadowFixProg
      [dataLit (.List [.I 1, .I 2])]

  test "idempotency_and_fix_traversal" do
    -- Composition of Rule 7 + Rule 1 + Rule 3:
    -- Inner MkCons (.Var vH) (.Var vT) -> .Var vXs via Rule 7,
    -- then outer DropList 1 (MkCons (iData 1) (.Var vXs)) -> .Var vXs via Rule 1,
    -- and nil arm DropList 3 (MkNilData unit) -> emptyDataListLit via Rule 3.
    let prog1 := Expr.Lam vD
      (Expr.Let [(vXs, unListDataApp (.Var vD), false)]
        (Expr.Case (.Var vXs)
          [.Lam vH (.Lam vT
            (dropListApp (intLit 1)
              (mkConsApp (iDataApp (intLit 1)) (mkConsApp (.Var vH) (.Var vT))))),
           dropListApp (intLit 3) (mkNilDataApp unitLit)]))
    let once1 := simplifyListConstruct prog1
    let twice1 := simplifyListConstruct once1
    checkAlphaEq "idempotency prog1" twice1 once1
    check "prog1 simplified completely eliminates DropList and MkCons"
      (!hasDropList once1 && !hasMkCons once1)
    checkAppTraceAndNative "prog1" prog1 [dataLit (.List []), dataLit (.List [.I 5, .I 6])]

    -- Recursive Fix program summing a Data list with Rule 6 + Rule 1 inside Fix
    let fixSum := Expr.Fix vF (.Lam vXs
      (Expr.Case (.Var vXs)
        [.Lam vH (.Lam vT
          (addInt (unIDataApp (.Var vH))
            (addInt
              (unIDataApp (Expr.Case (dropListApp (intLit 1) (mkConsApp (dataLit (.I 0)) (dataListLit [.I 0])))
                [.Lam vA (.Lam vB (.Var vA)), dataLit (.I 99)]))
              (.App (.Var vF) (.Var vT))))),
         Expr.Case (mkNilDataApp unitLit) [.Lam vH (.Lam vT (intLit 99)), intLit 0]]))
    let onceFix := simplifyListConstruct fixSum
    let twiceFix := simplifyListConstruct onceFix
    checkAlphaEq "idempotency fixSum" twiceFix onceFix
    check "fixSum eliminates DropList" (!hasDropList onceFix)
    checkAppTraceAndNative "fixSum" fixSum
      [dataListLit [], dataListLit [.I 10, .I 20, .I 12]]

end Test.MIR.Opt.ListConstructAlgebra
