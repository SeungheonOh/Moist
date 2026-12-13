import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ControlChoiceAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ControlChoiceAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def unitLit : Expr := .Lit (.Unit, .AtomicType .TypeUnit)

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def dataListLit (ds : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstList dataType (ds.map Const.Data),
    .TypeOperator (.TypeList dataType))

private def pairDataListLit (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.ConstList pairDataType (ps.map Const.pairData),
    .TypeOperator (.TypeList pairDataType))

private def valueLit (entries : Moist.Plutus.Value.Entries) : Expr :=
  .Lit (.Value entries, .AtomicType .TypeValue)

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

private def bin (builtin : BuiltinFun) (a b : Expr) : Expr :=
  .App (.App (.Builtin builtin) a) b

private def un (builtin : BuiltinFun) (a : Expr) : Expr :=
  .App (.Builtin builtin) a

private def mkCons (h t : Expr) : Expr :=
  .App (.App (.Force (.Builtin .MkCons)) h) t

private def mkNilData (u : Expr) : Expr :=
  .App (.Builtin .MkNilData) u

private def mkNilPairData (u : Expr) : Expr :=
  .App (.Builtin .MkNilPairData) u

private def chooseListDirect (xs e n : Expr) : Expr :=
  .App (.App (.App (.Force (.Force (.Builtin .ChooseList))) xs) e) n

private def chooseDataDirect (d c m l i b : Expr) : Expr :=
  .App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) d) c) m) l) i) b

private def chooseUnitDirect (u body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .ChooseUnit)) u) body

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

private def checkSameEval (label : String) (before : Expr) (arguments : List (List Expr)) : IO Unit := do
  let after := simplifyControlChoice before
  let rawBefore ← requireTerm (lowerExpr before)
  let rawAfter ← requireTerm (lowerExpr after)
  for (args, index) in arguments.zipIdx do
    let loweredArgs ← args.mapM fun arg => requireTerm (lowerExpr arg)
    let appliedBefore := loweredArgs.foldl Term.Apply rawBefore
    let appliedAfter := loweredArgs.foldl Term.Apply rawAfter
    checkEq s!"{label}/{index}/native" (← observeNative appliedAfter) (← observeNative appliedBefore)
    let beforeMir := args.foldl Expr.App before
    let afterMir := args.foldl Expr.App after
    checkEq s!"{label}/{index}/trace"
      (← Soundness.tracedObservation afterMir) (← Soundness.tracedObservation beforeMir)

-- Native Plutuz does not decode CIP-0153 Batch 7 `.Value` type tag 13,
-- so expressions containing `.Value` literals are verified via Lean CEK `tracedObservation`.
private def checkSameTrace (label : String) (before : Expr) (arguments : List (List Expr)) : IO Unit := do
  let after := simplifyControlChoice before
  for (args, index) in arguments.zipIdx do
    let beforeMir := args.foldl Expr.App before
    let afterMir := args.foldl Expr.App after
    checkEq s!"{label}/{index}/trace"
      (← Soundness.tracedObservation afterMir) (← Soundness.tracedObservation beforeMir)

def tests : TestTree := suite "control-choice-algebra" do
  test "rule1_unforced_pure_chooseList" do
    let vsel : VarId := ⟨9600, .source, "sel"⟩
    let vd : VarId := ⟨9601, .source, "d"⟩
    let vxs : VarId := ⟨9602, .source, "xs"⟩
    let vp : VarId := ⟨9603, .source, "p"⟩
    let vflag : VarId := ⟨9604, .source, "flag"⟩

    -- Literal empty / non-empty list (including one Delay arm + one non-Delay arm)
    let litEmpty := chooseListDirect (intListLit []) (.Delay (intLit 10)) (intLit 20)
    checkAlphaEq "chooseList [] -> e" (simplifyControlChoice litEmpty) (.Delay (intLit 10))
    checkSameEval "cl_lit_empty" litEmpty [[]]

    let litNonEmpty := chooseListDirect (intListLit [1, 2]) (intLit 10) (.Delay (intLit 20))
    checkAlphaEq "chooseList [1,2] -> n" (simplifyControlChoice litNonEmpty) (.Delay (intLit 20))
    checkSameEval "cl_lit_nonempty" litNonEmpty [[]]

    -- Let-bound selector
    let letSel := Expr.Let [(vsel, .Force (.Force (.Builtin .ChooseList)), false)]
      (.App (.App (.App (.Var vsel) (intListLit [])) (intLit 1)) (intLit 2))
    checkAlphaEq "chooseList via let-bound selector" (simplifyControlChoice letSel)
      (.Let [(vsel, .Force (.Force (.Builtin .ChooseList)), false)] (intLit 1))
    checkSameEval "cl_let_sel" letSel [[]]

    -- MkCons with pure h and pure t (Data + DataList) -> drops h, t
    let mkConsPure := chooseListDirect
      (mkCons (dataLit (.I 5)) (dataListLit [.I 6]))
      (intLit 1) (intLit 2)
    checkAlphaEq "chooseList (mkCons pure) -> n" (simplifyControlChoice mkConsPure) (intLit 2)
    checkSameEval "cl_mkcons_pure" mkConsPure [[]]

    -- MkCons with PairData + PairDataList and tracing h, impure t -> retains h then t evaluation
    let hImpure := bin .MkPairData (un .IData (traced "head-tr" (intLit 1))) (dataLit (.I 2))
    let tImpure := un .UnMapData (dataLit (.Map [(.I 3, .I 4)]))
    let mkConsImpure := chooseListDirect (mkCons hImpure tImpure) (intLit 11) (intLit 22)
    let mkConsOpt := simplifyControlChoice mkConsImpure
    let u1 : VarId := ⟨1, .gen, "evaluated"⟩
    let u2 : VarId := ⟨2, .gen, "evaluated"⟩
    checkAlphaEq "mkCons impure retains h then t" mkConsOpt
      (.Let [(u1, hImpure, false)] (.Let [(u2, tImpure, false)] (intLit 22)))
    checkSameEval "cl_mkcons_impure_ok" mkConsImpure [[]]

    -- MkCons where h fails preserves failure before t's trace
    let hErr := un .IData (un .UnIData (dataLit (.B ⟨#[]⟩)))
    let tTr := un .UnListData (traced "tail-should-not-run" (dataLit (.List [])))
    let mkConsErr := chooseListDirect (mkCons hErr tTr) (intLit 1) (intLit 2)
    checkSameEval "cl_mkcons_err_order" mkConsErr [[]]

    -- MkNilData / MkNilPairData with pure unit -> e
    let nilPure := chooseListDirect (mkNilData unitLit) (intLit 7) (intLit 8)
    checkAlphaEq "chooseList (mkNilData ()) -> e" (simplifyControlChoice nilPure) (intLit 7)
    checkSameEval "cl_mknil_pure" nilPure [[]]

    let nilPairVar := Expr.Let [(vp, unitLit, false)]
      (chooseListDirect (mkNilPairData (.Var vp)) (intLit 9) (intLit 10))
    checkAlphaEq "chooseList (mkNilPairData u) -> e" (simplifyControlChoice nilPairVar)
      (.Let [(vp, unitLit, false)] (intLit 9))
    checkSameEval "cl_mknilpair_var" nilPairVar [[]]

    -- MkNilData with tracing knownUnit -> retains trace before e
    let uTraced := Expr.Case (traced "unit-tr" (boolLit true)) [unitLit, unitLit]
    let nilTraced := chooseListDirect (mkNilData uTraced) (intLit 33) (intLit 44)
    checkSameEval "cl_mknil_traced" nilTraced [[]]

    -- General knownList -> Case (NullList xs) [n, e]
    let genUnList := Expr.Lam vd
      (chooseListDirect (un .UnListData (.Var vd)) (intLit 100) (intLit 200))
    checkAlphaEq "chooseList (unListData d) -> Case (NullList ...)" (simplifyControlChoice genUnList)
      (.Lam vd (.Case (.App (.Force (.Builtin .NullList)) (un .UnListData (.Var vd))) [intLit 200, intLit 100]))
    checkSameEval "cl_gen_unlist" genUnList
      [[dataLit (.List [])], [dataLit (.List [.I 1, .I 2])], [dataLit (.I 99)]]

    -- General knownList via SndPair (UnConstrData d) and Case of lists
    let genCaseList := Expr.Lam vflag (Expr.Lam vd
      (Expr.Let [(vxs, Expr.Case (.Var vflag)
          [dataListLit [], un .UnListData (.Var vd)], false)]
        (chooseListDirect (.Var vxs) (intLit 0) (intLit 1))))
    checkAlphaEq "chooseList (var case-list) -> Case (NullList xs)" (simplifyControlChoice genCaseList)
      (.Lam vflag (.Lam vd
        (.Let [(vxs, .Case (.Var vflag)
            [dataListLit [], un .UnListData (.Var vd)], false)]
          (.Case (.App (.Force (.Builtin .NullList)) (.Var vxs)) [intLit 1, intLit 0]))))
    checkSameEval "cl_gen_case_list" genCaseList
      [ [boolLit false, dataLit (.List [])]
      , [boolLit true, dataLit (.List [])]
      , [boolLit true, dataLit (.List [.I 5])]
      , [boolLit true, dataLit (.I 0)] ]

    -- Incompatible mkCons (e.g. Int + IntList) falls back to Case (NullList ...) [n, e]
    let intMkCons := chooseListDirect (mkCons (intLit 1) (intListLit [])) (intLit 10) (intLit 20)
    checkAlphaEq "incompatible mkCons falls back to Case NullList" (simplifyControlChoice intMkCons)
      (.Case (.App (.Force (.Builtin .NullList)) (mkCons (intLit 1) (intListLit []))) [intLit 20, intLit 10])
    checkSameEval "cl_int_mkcons" intMkCons [[]]

  test "rule2_unforced_pure_chooseData" do
    let vsel : VarId := ⟨9610, .source, "sel"⟩
    let vd : VarId := ⟨9611, .source, "d"⟩
    let vv : VarId := ⟨9612, .source, "v"⟩
    let vflag : VarId := ⟨9613, .source, "flag"⟩

    -- Literal Data across all 5 constructors (with one arm delayed, 4 non-delayed)
    let cArm := .Delay (intLit 1)
    let mArm := intLit 2
    let lArm := intLit 3
    let iArm := intLit 4
    let bArm := intLit 5
    for (label, datum, expected) in
        [ ("constr", Moist.Plutus.Data.Constr 0 [.I 1], cArm)
        , ("map", Moist.Plutus.Data.Map [(.I 1, .I 2)], mArm)
        , ("list", Moist.Plutus.Data.List [.I 1], lArm)
        , ("int", Moist.Plutus.Data.I 42, iArm)
        , ("bytes", Moist.Plutus.Data.B ⟨#[7, 8]⟩, bArm) ] do
      let expr := chooseDataDirect (dataLit datum) cArm mArm lArm iArm bArm
      checkAlphaEq s!"chooseData {label}" (simplifyControlChoice expr) expected
      checkSameEval s!"cd_lit_{label}" expr [[]]

    -- Let-bound ChooseData selector
    let letSel := Expr.Let [(vsel, .Force (.Builtin .ChooseData), false)]
      (.App (.App (.App (.App (.App (.App (.Var vsel) (dataLit (.I 0))) cArm) mArm) lArm) iArm) bArm)
    checkAlphaEq "chooseData let-bound sel" (simplifyControlChoice letSel)
      (.Let [(vsel, .Force (.Builtin .ChooseData), false)] iArm)
    checkSameEval "cd_let_sel" letSel [[]]

    -- ValueData with well-formed Value literal
    let wfVal : Moist.Plutus.Value.Entries := [(⟨#[1, 2]⟩, [(⟨#[3]⟩, 100)])]
    let dValLit := un .ValueData (valueLit wfVal)
    let cdValLit := chooseDataDirect dValLit cArm mArm lArm iArm bArm
    let u1 : VarId := ⟨1, .gen, "evaluated"⟩
    checkAlphaEq "chooseData (valueData wfLit) -> retain d m"
      (simplifyControlChoice cdValLit) (.Let [(u1, dValLit, false)] mArm)
    checkSameTrace "cd_valuedata_lit" cdValLit [[]]

    -- ValueData with UnValueData (both succeeding and failing Data)
    let cdUnVal := Expr.Lam vd
      (chooseDataDirect (un .ValueData (un .UnValueData (.Var vd))) cArm mArm lArm iArm bArm)
    checkAlphaEq "chooseData (valueData (unValueData d)) -> retain d m"
      (simplifyControlChoice cdUnVal)
      (.Lam vd (.Let [(u1, un .ValueData (un .UnValueData (.Var vd)), false)] mArm))
    let validValueData : Moist.Plutus.Data := .Map [(.B ⟨#[1]⟩, .Map [(.B ⟨#[2]⟩, .I 5)])]
    checkSameEval "cd_valuedata_unvaluedata" cdUnVal
      [[dataLit validValueData], [dataLit (.I 0)]]

    -- ValueData with InsertCoin, ScaleValue, UnionValue, Case, and Var
    let insTerm := .App (.App (.App (.App (.Builtin .InsertCoin) (bsLit [1])) (bsLit [2])) (intLit 5))
      (un .UnValueData (.Var vd))
    let cdIns := Expr.Lam vd
      (chooseDataDirect (un .ValueData insTerm) cArm mArm lArm iArm bArm)
    checkAlphaEq "chooseData (valueData (insertCoin ...)) -> retain d m"
      (simplifyControlChoice cdIns)
      (.Lam vd (.Let [(u1, un .ValueData insTerm, false)] mArm))
    checkSameEval "cd_valuedata_insert" cdIns [[dataLit validValueData], [dataLit (.I 9)]]

    let caseValTerm := Expr.Case (.Var vflag)
      [ bin .ScaleValue (intLit 2) (.Var vv)
      , bin .UnionValue (.Var vv) (valueLit [(⟨#[4]⟩, [(⟨#[5]⟩, 3)])]) ]
    let cdScaleUnionCase := Expr.Lam vflag
      (Expr.Let [(vv, valueLit wfVal, false)]
        (chooseDataDirect (un .ValueData caseValTerm) cArm mArm lArm iArm bArm))
    checkAlphaEq "chooseData (valueData (case [scale, union])) -> retain d m"
      (simplifyControlChoice cdScaleUnionCase)
      (.Lam vflag (.Let [(vv, valueLit wfVal, false)]
        (.Let [(u1, un .ValueData caseValTerm, false)] mArm)))
    checkSameTrace "cd_valuedata_scale_union_case" cdScaleUnionCase
      [[boolLit false], [boolLit true]]

    -- ValueData with oversized key inside InsertCoin (must still fail identically)
    let badKey33 := bsLit (List.replicate 33 0x41)
    let cdInsertFail := chooseDataDirect
      (un .ValueData (.App (.App (.App (.App (.Builtin .InsertCoin) badKey33) (bsLit [1])) (intLit 5)) (valueLit [])))
      cArm mArm lArm iArm bArm
    checkSameTrace "cd_valuedata_insert_fail" cdInsertFail [[]]

  test "rule3_and_rule4_unit_elimination_pure_and_impure" do
    let vsel : VarId := ⟨9620, .source, "sel"⟩
    let vu : VarId := ⟨9621, .source, "u"⟩
    let vx : VarId := ⟨9622, .source, "x"⟩

    -- Rule 3: pure ChooseUnit u () -> u
    let cuPure := chooseUnitDirect unitLit unitLit
    checkAlphaEq "chooseUnit () () -> ()" (simplifyControlChoice cuPure) unitLit
    checkSameEval "cu_pure" cuPure [[]]

    -- Rule 3: let-bound selector and let-bound var u
    let cuVar := Expr.Let [(vsel, .Force (.Builtin .ChooseUnit), false), (vu, unitLit, false)]
      (.App (.App (.Var vsel) (.Var vu)) unitLit)
    checkAlphaEq "chooseUnit var () -> var" (simplifyControlChoice cuVar)
      (.Let [(vsel, .Force (.Builtin .ChooseUnit), false), (vu, unitLit, false)] (.Var vu))
    checkSameEval "cu_var" cuVar [[]]

    -- Rule 3: IMPURE & TRACING & ERRORING u (no purity requirement on u!)
    let uTraced := Expr.Case (traced "impure-u-trace" (boolLit true)) [unitLit, unitLit]
    let cuImpureTrace := chooseUnitDirect uTraced unitLit
    checkAlphaEq "chooseUnit (impure traced unit) () -> u" (simplifyControlChoice cuImpureTrace) uTraced
    checkSameEval "cu_impure_trace" cuImpureTrace [[]]

    let uErr := Expr.Lam vx
      (Expr.Case (bin .EqualsInteger (bin .DivideInteger (intLit 1) (.Var vx)) (intLit 0)) [unitLit, unitLit])
    let cuImpureErr := Expr.Lam vx
      (chooseUnitDirect
        (Expr.Case (bin .EqualsInteger (bin .DivideInteger (intLit 1) (.Var vx)) (intLit 0)) [unitLit, unitLit])
        unitLit)
    checkAlphaEq "chooseUnit (impure div unit) () -> u" (simplifyControlChoice cuImpureErr) uErr
    checkSameEval "cu_impure_err" cuImpureErr [[intLit 1], [intLit 0]]

    -- Rule 4: pure Case u [()] -> u
    let caseUnitPure := Expr.Case unitLit [unitLit]
    checkAlphaEq "case () [()] -> ()" (simplifyControlChoice caseUnitPure) unitLit
    checkSameEval "case_u_pure" caseUnitPure [[]]

    let caseUnitVar := Expr.Let [(vu, unitLit, false)] (Expr.Case (.Var vu) [unitLit])
    checkAlphaEq "case vu [()] -> vu" (simplifyControlChoice caseUnitVar)
      (.Let [(vu, unitLit, false)] (.Var vu))
    checkSameEval "case_u_var" caseUnitVar [[]]

    -- Rule 4: IMPURE & TRACING & ERRORING u (no purity requirement on u!)
    let caseUnitTraced := Expr.Case uTraced [unitLit]
    checkAlphaEq "case (impure traced unit) [()] -> u"
      (simplifyControlChoice caseUnitTraced) uTraced
    checkSameEval "case_u_impure_trace" caseUnitTraced [[]]

    let caseUnitErr := Expr.Lam vx
      (Expr.Case
        (Expr.Case (bin .EqualsInteger (bin .DivideInteger (intLit 1) (.Var vx)) (intLit 0)) [unitLit, unitLit])
        [unitLit])
    checkAlphaEq "case (impure div unit) [()] -> u"
      (simplifyControlChoice caseUnitErr) uErr
    checkSameEval "case_u_impure_err" caseUnitErr [[intLit 1], [intLit 0]]

  test "rule5_invalid_constructor_count_case" do
    let vx : VarId := ⟨9630, .source, "x"⟩
    let vb : VarId := ⟨9631, .source, "b"⟩
    let vu : VarId := ⟨9632, .source, "u"⟩
    let vd : VarId := ⟨9633, .source, "d"⟩
    let vp : VarId := ⟨9634, .source, "p"⟩

    -- Bool with 3 arms -> .Error
    let bool3 := Expr.Case (boolLit true) [intLit 1, intLit 2, intLit 3]
    checkAlphaEq "case true [1,2,3] -> Error" (simplifyControlChoice bool3) .Error
    checkSameEval "case_bool3" bool3 [[]]

    let boolOp3 := Expr.Let [(vx, intLit 5, false), (vb, bin .EqualsInteger (.Var vx) (intLit 5), false)]
      (Expr.Case (.Var vb) [intLit 1, intLit 2, intLit 3])
    checkAlphaEq "case eq-var [1,2,3] -> Error" (simplifyControlChoice boolOp3)
      (.Let [(vx, intLit 5, false), (vb, bin .EqualsInteger (.Var vx) (intLit 5), false)] .Error)
    checkSameEval "case_bool_op3" boolOp3 [[]]

    let boolDirectOp3 := Expr.Let [(vx, intLit 5, false)]
      (Expr.Case (bin .LessThanInteger (.Var vx) (intLit 10)) [intLit 1, intLit 2, intLit 3])
    checkAlphaEq "case (x < 10) [1,2,3] -> Error" (simplifyControlChoice boolDirectOp3)
      (.Let [(vx, intLit 5, false)] .Error)
    checkSameEval "case_bool_direct_op3" boolDirectOp3 [[]]

    -- Unit with 2 arms -> .Error
    let unit2 := Expr.Let [(vu, unitLit, false)]
      (Expr.Case (.Var vu) [intLit 1, intLit 2])
    checkAlphaEq "case unit-var [1,2] -> Error" (simplifyControlChoice unit2)
      (.Let [(vu, unitLit, false)] .Error)
    checkSameEval "case_unit2" unit2 [[]]

    -- constructorPair var with 2 arms -> .Error
    let pair2 := Expr.Lam vd
      (Expr.Let [(vp, un .UnConstrData (.Var vd), false)]
        (Expr.Case (.Var vp) [intLit 1, intLit 2]))
    checkAlphaEq "case pair-var [1,2] -> Error" (simplifyControlChoice pair2)
      (.Lam vd (.Let [(vp, un .UnConstrData (.Var vd), false)] .Error))
    checkSameEval "case_pair2" pair2
      [[dataLit (.Constr 0 [.I 1])], [dataLit (.I 0)]]

  test "negative_guards" do
    let vx : VarId := ⟨9640, .source, "x"⟩
    let vy : VarId := ⟨9641, .source, "y"⟩
    let vd : VarId := ⟨9642, .source, "d"⟩
    let vf : VarId := ⟨9643, .source, "f"⟩

    -- 1. All-delayed branches in Rule 1 & Rule 2
    let clAllDelayed := chooseListDirect (intListLit []) (.Delay (intLit 1)) (.Delay (intLit 2))
    let cdAllDelayed := chooseDataDirect (dataLit (.I 1))
      (.Delay (intLit 1)) (.Delay (intLit 2)) (.Delay (intLit 3))
      (.Delay (intLit 4)) (.Delay (intLit 5))

    -- 2. Impure branches in Rule 1 & Rule 2
    let clImpureE := chooseListDirect (intListLit []) (traced "e" (intLit 1)) (intLit 2)
    let clImpureN := chooseListDirect (intListLit [1]) (intLit 1) (.App (.Var vf) (intLit 2))
    let clImpureErr := chooseListDirect (intListLit []) .Error (intLit 2)
    let cdImpureArm := chooseDataDirect (dataLit (.I 1))
      (intLit 1) (traced "m" (intLit 2)) (intLit 3) (intLit 4) (intLit 5)
    let cdErrArm := chooseDataDirect (dataLit (.I 1))
      (intLit 1) (intLit 2) (intLit 3) .Error (intLit 5)

    -- 3. Wrong scrutinee / partial applications / wrong target in Rules 1, 2, 3, 4
    let clNonList := chooseListDirect (intLit 1) (intLit 1) (intLit 2)
    let cuNonUnitTarget := chooseUnitDirect unitLit (intLit 1)
    let cuUnknownScrut := Expr.Lam vx (chooseUnitDirect (.Var vx) unitLit)
    let caseUnitWrongTarget := Expr.Case unitLit [intLit 1]
    let caseUnknownUnit := Expr.Lam vx (Expr.Case (.Var vx) [unitLit])

    -- 4. Rule 5 explicitly EXCLUDES knownList with alts.length > 2!
    let list3Lit := Expr.Case (intListLit [1]) [intLit 1, intLit 2, intLit 3]
    let list3UnList := Expr.Lam vd
      (Expr.Let [(vx, un .UnListData (.Var vd), false)]
        (Expr.Case (.Var vx) [intLit 1, intLit 2, intLit 3]))

    -- 5. Rule 5 exact arity boundaries & impure/tracing scrutinee guards
    let bool2 := Expr.Case (boolLit true) [intLit 1, intLit 2]
    let unit1 := Expr.Case unitLit [intLit 9]
    let pair1 := Expr.Lam vd
      (Expr.Let [(vx, un .UnConstrData (.Var vd), false)]
        (Expr.Case (.Var vx) [.Lam vx (.Lam vy (.Var vx))]))
    let impureConstrScrut := Expr.Lam vd
      (Expr.Case (un .UnConstrData (.Var vd)) [intLit 1, intLit 2])
    let tracedBoolScrut := Expr.Case
      (Expr.Case (traced "s" (boolLit true)) [boolLit true, boolLit false])
      [intLit 1, intLit 2, intLit 3]
    let int3 := Expr.Case (intLit 0) [intLit 1, intLit 2, intLit 3]

    -- 6. Rule 2 unverified Value var
    let cdUnknownValueVar := Expr.Lam vx
      (chooseDataDirect (un .ValueData (.Var vx))
        (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5))

    for (label, expr) in [
        ("Rule 1 all-delayed", clAllDelayed),
        ("Rule 2 all-delayed", cdAllDelayed),
        ("Rule 1 impure traced e", clImpureE),
        ("Rule 1 impure app n", clImpureN),
        ("Rule 1 error e", clImpureErr),
        ("Rule 2 impure traced arm", cdImpureArm),
        ("Rule 2 error arm", cdErrArm),
        ("Rule 1 non-list xs", clNonList),
        ("Rule 3 non-unit body", cuNonUnitTarget),
        ("Rule 3 unknown param u", cuUnknownScrut),
        ("Rule 4 non-unit arm", caseUnitWrongTarget),
        ("Rule 4 unknown param u", caseUnknownUnit),
        ("Rule 5 excludes knownList lit >2 alts", list3Lit),
        ("Rule 5 excludes knownList var >2 alts", list3UnList),
        ("Rule 5 bool 2 alts unchanged", bool2),
        ("Rule 5 unit 1 alt unchanged", unit1),
        ("Rule 5 pair 1 alt unchanged", pair1),
        ("Rule 5 impure UnConstrData scrut", impureConstrScrut),
        ("Rule 5 tracing Bool scrut", tracedBoolScrut),
        ("Rule 5 int 3 alts unchanged", int3),
        ("Rule 2 unverified Value var", cdUnknownValueVar)] do
      checkAlphaEq label (simplifyControlChoice expr) expr

    -- Also verify malformed .Value literals in Rule 2 are NOT rewritten
    let k1 : Moist.Plutus.ByteString := ⟨#[1]⟩
    let k2 : Moist.Plutus.ByteString := ⟨#[2]⟩
    let badKey33 : Moist.Plutus.ByteString := ⟨Array.replicate 33 0x41⟩
    let malformedValues : List (String × Moist.Plutus.Value.Entries) :=
      [ ("unsorted outer keys", [(k2, [(k1, 1)]), (k1, [(k1, 1)])])
      , ("zero amount", [(k1, [(k1, 0)])])
      , ("empty inner map", [(k1, [])])
      , ("oversized >32-byte key", [(badKey33, [(k1, 1)])])
      , ("duplicate inner keys", [(k1, [(k1, 1), (k1, 2)])]) ]
    for (label, entries) in malformedValues do
      let expr := chooseDataDirect (un .ValueData (valueLit entries))
        (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5)
      checkAlphaEq s!"Rule 2 malformed Value ({label})" (simplifyControlChoice expr) expr

    -- Verify native/trace equivalence on key negative guards
    checkSameEval "neg_cl_all_delayed" clAllDelayed [[]]
    checkSameEval "neg_cd_all_delayed" cdAllDelayed [[]]
    checkSameEval "neg_cl_impure_e" clImpureE [[]]
    checkSameEval "neg_cd_impure" cdImpureArm [[]]
    checkSameEval "neg_impure_constr_scrut" impureConstrScrut [[dataLit (.Constr 0 [])], [dataLit (.I 1)]]
    checkSameEval "neg_traced_bool_scrut" tracedBoolScrut [[]]

  test "hygiene_shadowing_and_idempotency" do
    let vx : VarId := ⟨9650, .source, "x"⟩
    let vf : VarId := ⟨9651, .source, "f"⟩
    let vu : VarId := ⟨9652, .source, "u"⟩

    -- Shadowed by Lam
    let shadowLam := Expr.Let [(vx, unitLit, false)]
      (Expr.Lam vx (chooseUnitDirect (.Var vx) unitLit))
    checkAlphaEq "shadowed by Lam unchanged" (simplifyControlChoice shadowLam) shadowLam
    checkAlphaEq "direct walk shadowed by Lam unchanged"
      (ControlChoiceAlgebra.controlChoiceWalk 10000 [] shadowLam) shadowLam
    checkSameEval "shadow_lam" (Expr.App shadowLam (intLit 5)) [[]]

    -- Shadowed by Let
    let shadowLet := Expr.Let [(vx, unitLit, false)]
      (Expr.Let [(vx, intLit 1, false)] (chooseUnitDirect (.Var vx) unitLit))
    checkAlphaEq "shadowed by Let unchanged" (simplifyControlChoice shadowLet) shadowLet
    checkAlphaEq "direct walk shadowed by Let unchanged"
      (ControlChoiceAlgebra.controlChoiceWalk 10000 [] shadowLet) shadowLet
    checkSameEval "shadow_let" shadowLet [[]]

    -- Shadowed by Case Lam arm
    let shadowCaseLam := Expr.Let [(vx, boolLit true, false)]
      (Expr.Case (intLit 0) [Expr.Lam vx (Expr.Case (.Var vx) [intLit 1, intLit 2, intLit 3])])
    checkAlphaEq "shadowed by Case Lam unchanged" (simplifyControlChoice shadowCaseLam) shadowCaseLam
    checkAlphaEq "direct walk shadowed by Case Lam unchanged"
      (ControlChoiceAlgebra.controlChoiceWalk 10000 [] shadowCaseLam) shadowCaseLam

    -- Fix/Lam preservation and idempotency
    let fixProg := Expr.Fix vf (Expr.Lam vu
      (Expr.Let [(vx, unitLit, false)]
        (chooseListDirect (mkNilData (.Var vx))
          (chooseUnitDirect (.Var vx) unitLit)
          (intLit 99))))
    let expectedFix := Expr.Fix vf (Expr.Lam vu
      (Expr.Let [(vx, unitLit, false)] (.Var vx)))
    let once := simplifyControlChoice fixProg
    let twice := simplifyControlChoice once
    checkAlphaEq "Fix/Lam simplified" once expectedFix
    checkAlphaEq "Fix/Lam idempotent" twice once

    -- Idempotency on Case (NullList xs) [n, e] and ValueData retainEvalTraceFree
    let nullListRes := Expr.Lam vx
      (chooseListDirect (un .UnListData (.Var vx)) (intLit 1) (intLit 2))
    let onceNL := simplifyControlChoice nullListRes
    checkAlphaEq "idempotent NullList lowering" (simplifyControlChoice onceNL) onceNL

    let wfVal : Moist.Plutus.Value.Entries := [(⟨#[1]⟩, [(⟨#[2]⟩, 3)])]
    let vdRes := chooseDataDirect (un .ValueData (valueLit wfVal))
      (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5)
    let onceVD := simplifyControlChoice vdRes
    checkAlphaEq "idempotent ValueData lowering" (simplifyControlChoice onceVD) onceVD

end Test.MIR.Opt.ControlChoiceAlgebra
