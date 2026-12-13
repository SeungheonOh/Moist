import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.DataRoundTrip
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.DataRoundTrip

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.DataRoundTrip
open Moist.Plutus.Term Test.MIR Test.Framework

private def dVar : VarId := sourceVar 901 "d"
private def xVar : VarId := sourceVar 902 "x"
private def yVar : VarId := sourceVar 903 "y"
private def fVar : VarId := sourceVar 904 "f"
private def gVar : VarId := sourceVar 905 "g"
private def cVar : VarId := sourceVar 906 "c"
private def zVar : VarId := sourceVar 907 "z"
private def chVar : VarId := sourceVar 908 "ch"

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
private def listDataE (xs : Expr) : Expr := .App (.Builtin .ListData) xs
private def unListDataE (xs : Expr) : Expr := .App (.Builtin .UnListData) xs
private def mapDataE (xs : Expr) : Expr := .App (.Builtin .MapData) xs
private def unMapDataE (xs : Expr) : Expr := .App (.Builtin .UnMapData) xs
private def addIntE (a b : Expr) : Expr := .App (.App (.Builtin .AddInteger) a) b
private def divIntE (a b : Expr) : Expr := .App (.App (.Builtin .DivideInteger) a) b
private def appendBsE (a b : Expr) : Expr := .App (.App (.Builtin .AppendByteString) a) b
private def mkPairDataE (a b : Expr) : Expr := .App (.App (.Builtin .MkPairData) a) b
private def headListE (xs : Expr) : Expr := .App (.Force (.Builtin .HeadList)) xs
private def fstPairE (p : Expr) : Expr := .App (.Force (.Force (.Builtin .FstPair))) p
private def sndPairE (p : Expr) : Expr := .App (.Force (.Force (.Builtin .SndPair))) p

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
  let optimized := simplifyDataRoundTrip original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "data-round-trip" do
  test "positive_all_4_rewrap_eliminations" do
    -- 1. IData (UnIData d) with dominating witness x
    let eI := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)] (iDataE (.Var xVar)))
    checkAlphaEq "rewrap IData"
      (simplifyDataRoundTrip eI)
      (.Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)] (.Var dVar)))
    checkTraceAndNative "rewrap_IData_ok" (.App eI (dataLit (.I 42)))
    checkTraceAndNative "rewrap_IData_fail" (.App eI (dataLit (.B ⟨#[1]⟩)))

    -- 2. BData (UnBData d) including > 65536 byte ByteString under Variant E
    let eB := .Lam dVar (.Let [(xVar, unBDataE (.Var dVar), false)] (bDataE (.Var xVar)))
    checkAlphaEq "rewrap BData"
      (simplifyDataRoundTrip eB)
      (.Lam dVar (.Let [(xVar, unBDataE (.Var dVar), false)] (.Var dVar)))
    checkTraceAndNative "rewrap_BData_ok" (.App eB (dataLit (.B ⟨#[1, 2, 3]⟩)))
    let hugeBytes : ByteArray := ⟨Array.replicate 70000 0x42⟩
    checkTraceAndNative "rewrap_BData_huge_70000" (.App eB (dataLit (.B hugeBytes)))
    checkTraceAndNative "rewrap_BData_fail" (.App eB (dataLit (.I 7)))

    -- 3. ListData (UnListData d)
    let eL := .Lam dVar (.Let [(xVar, unListDataE (.Var dVar), false)] (listDataE (.Var xVar)))
    checkAlphaEq "rewrap ListData"
      (simplifyDataRoundTrip eL)
      (.Lam dVar (.Let [(xVar, unListDataE (.Var dVar), false)] (.Var dVar)))
    checkTraceAndNative "rewrap_ListData_ok" (.App eL (dataLit (.List [.I 1, .B ⟨#[2]⟩])))
    checkTraceAndNative "rewrap_ListData_fail" (.App eL (dataLit (.I 1)))

    -- 4. MapData (UnMapData d)
    let eM := .Lam dVar (.Let [(xVar, unMapDataE (.Var dVar), false)] (mapDataE (.Var xVar)))
    checkAlphaEq "rewrap MapData"
      (simplifyDataRoundTrip eM)
      (.Lam dVar (.Let [(xVar, unMapDataE (.Var dVar), false)] (.Var dVar)))
    checkTraceAndNative "rewrap_MapData_ok" (.App eM (dataLit (.Map [(.I 1, .B ⟨#[9]⟩)])))
    checkTraceAndNative "rewrap_MapData_fail" (.App eM (dataLit (.List [])))

  test "positive_duplicate_unwraps_and_across_scopes" do
    -- Duplicate unwraps across Case branches, Force/Delay, and alternative lambdas
    let dupCaseI := .Lam dVar (.Lam cVar
      (.Let [(xVar, unIDataE (.Var dVar), false)]
        (.Case (.Var cVar)
          [ addIntE (.Var xVar) (unIDataE (.Var dVar))
          , .Lam zVar (.Force (.Delay (addIntE (unIDataE (.Var dVar)) (.Var zVar)))) ])))
    let expectedCaseI := .Lam dVar (.Lam cVar
      (.Let [(xVar, unIDataE (.Var dVar), false)]
        (.Case (.Var cVar)
          [ addIntE (.Var xVar) (.Var xVar)
          , .Lam zVar (.Force (.Delay (addIntE (.Var xVar) (.Var zVar)))) ])))
    checkAlphaEq "duplicate UnIData across Case and Lam/Force/Delay"
      (simplifyDataRoundTrip dupCaseI) expectedCaseI
    checkTraceAndNative "dup_case_I_branch0" (.App (.App dupCaseI (dataLit (.I 10))) (boolLit false))
    checkTraceAndNative "dup_case_I_branch1"
      (.App (.App dupCaseI (dataLit (.I 10))) (.Constr 1 [intLit 5]))

    -- Duplicate UnBData across Case branches
    let dupB := .Lam dVar (.Lam cVar
      (.Let [(xVar, unBDataE (.Var dVar), false)]
        (.Case (.Var cVar)
          [ appendBsE (.Var xVar) (unBDataE (.Var dVar))
          , unBDataE (.Var dVar) ])))
    let expectedB := .Lam dVar (.Lam cVar
      (.Let [(xVar, unBDataE (.Var dVar), false)]
        (.Case (.Var cVar)
          [ appendBsE (.Var xVar) (.Var xVar)
          , .Var xVar ])))
    checkAlphaEq "duplicate UnBData across Case"
      (simplifyDataRoundTrip dupB) expectedB
    checkTraceAndNative "dup_case_B_branch0"
      (.App (.App dupB (dataLit (.B ⟨#[1, 2]⟩))) (boolLit false))
    checkTraceAndNative "dup_case_B_branch1"
      (.App (.App dupB (dataLit (.B ⟨#[1, 2]⟩))) (boolLit true))

    -- Duplicate UnListData and UnMapData
    let dupL := .Lam dVar (.Let [(xVar, unListDataE (.Var dVar), false)]
      (headListE (unListDataE (.Var dVar))))
    checkAlphaEq "duplicate UnListData"
      (simplifyDataRoundTrip dupL)
      (.Lam dVar (.Let [(xVar, unListDataE (.Var dVar), false)] (headListE (.Var xVar))))
    checkTraceAndNative "dup_UnListData" (.App dupL (dataLit (.List [.I 77])))

    let dupM := .Lam dVar (.Let [(xVar, unMapDataE (.Var dVar), false)]
      (fstPairE (headListE (unMapDataE (.Var dVar)))))
    checkAlphaEq "duplicate UnMapData"
      (simplifyDataRoundTrip dupM)
      (.Lam dVar (.Let [(xVar, unMapDataE (.Var dVar), false)] (fstPairE (headListE (.Var xVar)))))
    checkTraceAndNative "dup_UnMapData" (.App dupM (dataLit (.Map [(.I 33, .I 44)])))

  test "positive_resolved_heads_and_chained_aliases" do
    -- resolveHead 64 Γ for UnIData, IData, and alias chain y = f d; x = y
    let resolved := .Lam dVar
      (.Let [(fVar, .Builtin .UnIData, false),
             (gVar, .Builtin .IData, false),
             (yVar, .App (.Var fVar) (.Var dVar), false),
             (xVar, .Var yVar, false)]
        (mkPairDataE (.App (.Var gVar) (.Var xVar)) (iDataE (.App (.Var fVar) (.Var dVar)))))
    let expectedResolved := .Lam dVar
      (.Let [(fVar, .Builtin .UnIData, false),
             (gVar, .Builtin .IData, false),
             (yVar, .App (.Var fVar) (.Var dVar), false),
             (xVar, .Var yVar, false)]
        (mkPairDataE (.Var dVar) (.Var dVar)))
    checkAlphaEq "resolved heads and chained alias"
      (simplifyDataRoundTrip resolved) expectedResolved
    checkTraceAndNative "resolved_heads_alias" (.App resolved (dataLit (.I 55)))

  test "positive_chooseData_elimination" do
    let armC := traced "c" (intLit 100)
    let armM := traced "m" (intLit 200)
    let armL := traced "l" (intLit 300)
    let armI := traced "i" (intLit 400)
    let armB := traced "b" (intLit 500)

    -- Delayed ChooseData for each of the 4 unwrap kinds
    let chI := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)]
      (chooseDataDelayed (.Var dVar) armC armM armL armI armB))
    checkAlphaEq "chooseData delayed i"
      (simplifyDataRoundTrip chI)
      (.Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)] armI))
    checkTraceAndNative "chooseData_delayed_i" (.App chI (dataLit (.I 9)))

    let chB := .Lam dVar (.Let [(xVar, unBDataE (.Var dVar), false)]
      (chooseDataDelayed (.Var dVar) armC armM armL armI armB))
    checkAlphaEq "chooseData delayed b"
      (simplifyDataRoundTrip chB)
      (.Lam dVar (.Let [(xVar, unBDataE (.Var dVar), false)] armB))
    checkTraceAndNative "chooseData_delayed_b" (.App chB (dataLit (.B ⟨#[1]⟩)))

    let chL := .Lam dVar (.Let [(xVar, unListDataE (.Var dVar), false)]
      (chooseDataDelayed (.Var dVar) armC armM armL armI armB))
    checkAlphaEq "chooseData delayed list"
      (simplifyDataRoundTrip chL)
      (.Lam dVar (.Let [(xVar, unListDataE (.Var dVar), false)] armL))
    checkTraceAndNative "chooseData_delayed_list" (.App chL (dataLit (.List [.I 1])))

    let chM := .Lam dVar (.Let [(xVar, unMapDataE (.Var dVar), false)]
      (chooseDataDelayed (.Var dVar) armC armM armL armI armB))
    checkAlphaEq "chooseData delayed map"
      (simplifyDataRoundTrip chM)
      (.Lam dVar (.Let [(xVar, unMapDataE (.Var dVar), false)] armM))
    checkTraceAndNative "chooseData_delayed_map" (.App chM (dataLit (.Map [(.I 1, .I 2)])))

    -- Unforced pure ChooseData (not all Delay)
    let chDirectI := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)]
      (chooseDataDirect (.Var dVar) (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5)))
    checkAlphaEq "chooseData direct pure i"
      (simplifyDataRoundTrip chDirectI)
      (.Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)] (intLit 4)))
    checkTraceAndNative "chooseData_direct_pure_i" (.App chDirectI (dataLit (.I 9)))

    -- Resolved ChooseData head via Let
    let chAliasHead := .Lam dVar
      (.Let [(chVar, .Force (.Builtin .ChooseData), false),
             (xVar, unBDataE (.Var dVar), false)]
        (.Force (.App (.App (.App (.App (.App (.App (.Var chVar) (.Var dVar))
          (.Delay armC)) (.Delay armM)) (.Delay armL)) (.Delay armI)) (.Delay armB))))
    checkAlphaEq "chooseData resolved head"
      (simplifyDataRoundTrip chAliasHead)
      (.Lam dVar (.Let [(chVar, .Force (.Builtin .ChooseData), false),
                        (xVar, unBDataE (.Var dVar), false)] armB))
    checkTraceAndNative "chooseData_resolved_head" (.App chAliasHead (dataLit (.B ⟨#[7]⟩)))

  test "negative_guards" do
    -- 1. Bare IData (UnIData d) without dominating witness MUST NOT be eliminated!
    let bareI := .Lam dVar (iDataE (unIDataE (.Var dVar)))
    checkAlphaEq "bare IData (UnIData d) untouched" (simplifyDataRoundTrip bareI) bareI
    checkTraceAndNative "bare_IData_UnIData_ok" (.App bareI (dataLit (.I 5)))
    checkTraceAndNative "bare_IData_UnIData_fail_on_B" (.App bareI (dataLit (.B ⟨#[1]⟩)))
    let (resBareFail, _) ← Soundness.tracedObservation
      (simplifyDataRoundTrip (.App bareI (dataLit (.B ⟨#[1]⟩))))
    checkEq "bare_IData_UnIData_must_fail_on_B" resBareFail "failure"

    let bareB := .Lam dVar (bDataE (unBDataE (.Var dVar)))
    checkAlphaEq "bare BData (UnBData d) untouched" (simplifyDataRoundTrip bareB) bareB
    checkTraceAndNative "bare_BData_UnBData_fail_on_I" (.App bareB (dataLit (.I 5)))

    let bareL := .Lam dVar (listDataE (unListDataE (.Var dVar)))
    checkAlphaEq "bare ListData (UnListData d) untouched" (simplifyDataRoundTrip bareL) bareL

    let bareM := .Lam dVar (mapDataE (unMapDataE (.Var dVar)))
    checkAlphaEq "bare MapData (UnMapData d) untouched" (simplifyDataRoundTrip bareM) bareM

    -- 2. Shadowing:
    -- 2a. Inner `d` shadows outer `d`: unIData on inner `d` must NOT reuse outer `x`
    let shadowLet := .Let
      [ (dVar, dataLit (.I 1), false)
      , (xVar, unIDataE (.Var dVar), false)
      , (dVar, dataLit (.I 2), false) ]
      (unIDataE (.Var dVar))
    checkTraceAndNative "shadow_let_parity" shadowLet
    let (resShadow, _) ← Soundness.tracedObservation (simplifyDataRoundTrip shadowLet)
    checkEq "shadow_let_returns_2" resShadow "(con integer 2)"

    -- 2b. Direct walk with un-freshened shadowing binders drops fact mentioning shadowed binder
    let shadowLamWalk := .Let [(xVar, unIDataE (.Var dVar), false)] (.Lam dVar (iDataE (.Var xVar)))
    checkAlphaEq "walk drops fact when Lam shadows d"
      (dataRoundTripWalk [] [] shadowLamWalk) shadowLamWalk

    let shadowFixWalk := .Let [(xVar, unIDataE (.Var dVar), false)] (.Fix dVar (iDataE (.Var xVar)))
    checkAlphaEq "walk drops fact when Fix shadows d"
      (dataRoundTripWalk [] [] shadowFixWalk) shadowFixWalk

    let shadowLetWalk := .Let [(xVar, unIDataE (.Var dVar), false)]
      (.Let [(dVar, dataLit (.I 99), false)] (iDataE (.Var xVar)))
    checkAlphaEq "walk drops fact when Let shadows d"
      (dataRoundTripWalk [] [] shadowLetWalk) shadowLetWalk

    let shadowXWalk := .Let [(xVar, unIDataE (.Var dVar), false)] (.Lam xVar (iDataE (.Var xVar)))
    checkAlphaEq "walk drops fact when Lam shadows x"
      (dataRoundTripWalk [] [] shadowXWalk) shadowXWalk

    -- 3. Wrong constructor (UnIData vs BData / ListData / MapData)
    let wrongRewrap := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)] (bDataE (.Var xVar)))
    checkAlphaEq "wrong rewrap BData on UnIData untouched"
      (simplifyDataRoundTrip wrongRewrap) wrongRewrap

    let wrongDupUnwrap := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)] (unBDataE (.Var dVar)))
    checkAlphaEq "wrong dup UnBData on UnIData untouched"
      (simplifyDataRoundTrip wrongDupUnwrap) wrongDupUnwrap
    checkTraceAndNative "wrong_dup_unwrap_fails" (.App wrongDupUnwrap (dataLit (.I 5)))

    let wrongListMap := .Lam dVar (.Let [(xVar, unListDataE (.Var dVar), false)] (mapDataE (.Var xVar)))
    checkAlphaEq "wrong rewrap MapData on UnListData untouched"
      (simplifyDataRoundTrip wrongListMap) wrongListMap

    -- 4. Impure ChooseData arms NOT eliminated
    let impureDirect := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)]
      (chooseDataDirect (.Var dVar) (intLit 1) (intLit 2) .Error (intLit 4) (intLit 5)))
    checkAlphaEq "impure direct ChooseData untouched"
      (simplifyDataRoundTrip impureDirect) impureDirect
    checkTraceAndNative "impure_direct_chooseData_fails" (.App impureDirect (dataLit (.I 7)))

    let tracedDirect := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)]
      (chooseDataDirect (.Var dVar) (traced "c" (intLit 1)) (intLit 2) (intLit 3) (intLit 4) (intLit 5)))
    checkAlphaEq "traced direct ChooseData untouched"
      (simplifyDataRoundTrip tracedDirect) tracedDirect
    checkTraceAndNative "traced_direct_chooseData_keeps_trace" (.App tracedDirect (dataLit (.I 7)))

    let divDirect := .Lam dVar (.Let [(xVar, unIDataE (.Var dVar), false)]
      (chooseDataDirect (.Var dVar) (divIntE (intLit 1) (intLit 0))
        (intLit 2) (intLit 3) (intLit 4) (intLit 5)))
    checkAlphaEq "div-by-zero direct ChooseData untouched"
      (simplifyDataRoundTrip divDirect) divDirect
    checkTraceAndNative "div_direct_chooseData_fails" (.App divDirect (dataLit (.I 7)))

    -- 5. Non-dominating unwrap in one Case branch must NOT leak to sibling branch
    let nonDomBranch := .Lam dVar (.Lam cVar
      (.Case (.Var cVar)
        [ .Let [(xVar, unIDataE (.Var dVar), false)] (.Var xVar)
        , unIDataE (.Var dVar) ]))
    checkAlphaEq "non-dominating Case branch unwrap does not leak"
      (simplifyDataRoundTrip nonDomBranch) nonDomBranch
    checkTraceAndNative "non_dom_branch_fail"
      (.App (.App nonDomBranch (dataLit (.B ⟨#[1]⟩))) (boolLit true))

end Test.MIR.Opt.DataRoundTrip
