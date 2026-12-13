import Test.MIR.Opt.Soundness
import Moist.MIR.Compile
import Moist.MIR.Optimize.Advanced.RichBoolChoice

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.RichBoolChoice

open Moist.MIR Moist.Plutus Moist.Plutus.Term Test.MIR Test.Framework

private def x := sourceVar 951
private def y := sourceVar 952
private def a := sourceVar 953
private def b := sourceVar 954
private def h := sourceVar 955
private def t := sourceVar 956
private def d := sourceVar 957
private def d2 := sourceVar 958
private def sel := sourceVar 959

private def trace (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def addInt (u v : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) u) v

private def eqInt (u v : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) u) v

private def unIData (v : Expr) : Expr := .App (.Builtin .UnIData) v
private def unConstrData (v : Expr) : Expr := .App (.Builtin .UnConstrData) v
private def fstPair (v : Expr) : Expr := .App (.Force (.Force (.Builtin .FstPair))) v

private def chooseListSel : Expr := .Force (.Force (.Builtin .ChooseList))
private def chooseDataSel : Expr := .Force (.Builtin .ChooseData)
private def chooseUnitSel : Expr := .Force (.Builtin .ChooseUnit)
private def iteSel : Expr := .Force (.Builtin .IfThenElse)
private def unitLit : Expr := .Lit (.Unit, .AtomicType .TypeUnit)

private def chooseData (scrut c m l i bs : Expr) : Expr :=
  .App (.App (.App (.App (.App (.App chooseDataSel scrut) c) m) l) i) bs

private def dataIntList (vals : List Int) : Expr :=
  .Lit (.dataList (vals.map fun n => .I n),
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

private def dataLit (dt : Data) : Expr :=
  .Lit (.Data dt, .AtomicType .TypeData)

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
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def compareExpr (label : String) (script : Expr) (arguments : List Expr) : IO Unit := do
  let optimized := Advanced.lowerRichBoolChoices script
  let rawTerm ← requireTerm (lowerExpr script)
  let optTerm ← requireTerm (lowerExpr optimized)
  for (arg, idx) in arguments.zipIdx do
    let appliedOrig := Expr.App script arg
    let appliedOpt := Expr.App optimized arg
    let argTerm ← requireTerm (lowerExpr arg)
    let expectedNative ← observeNative (.Apply rawTerm argTerm)
    let actualNative ← observeNative (.Apply optTerm argTerm)
    checkEq s!"{label}/{idx}/native" actualNative expectedNative
    let expectedTrace ← Soundness.tracedObservation appliedOrig
    let actualTrace ← Soundness.tracedObservation appliedOpt
    check s!"{label}/{idx}/trace" (actualTrace == expectedTrace)

private partial def containsBuiltin : BuiltinFun → Expr → Bool
  | target, .Builtin fn => fn == target
  | target, .Let binds body =>
    containsBuiltin target body || binds.any (fun (_, rhs, _) => containsBuiltin target rhs)
  | target, .Lam _ body | target, .Fix _ body | target, .Force body | target, .Delay body =>
    containsBuiltin target body
  | target, .App fn arg => containsBuiltin target fn || containsBuiltin target arg
  | target, .Constr _ fields => fields.any (containsBuiltin target)
  | target, .Case scrut alts =>
    containsBuiltin target scrut || alts.any (containsBuiltin target)
  | _, _ => false

def tests : TestTree := suite "rich-bool-choice" do
  test "crowdfund_style_rich_bool_ite" do
    -- Crowdfund-style guard:
    -- Force (IfThenElse (Case (App _ _) [False, Case (UnConstrData _) [Lam a (Lam b (Let ...))]])
    --   (Delay ()) (Delay Error))
    let richGuard : Expr :=
      .Case (eqInt (fstPair (unConstrData (.Var x))) (intLit 1))
        [boolLit false,
         .Case (unConstrData (.Var x))
           [.Lam a (.Lam b
              (.Let [(y, addInt (.Var a) (intLit 1), false)]
                (eqInt (.Var y) (intLit 2))))]]
    let crowdfundScript : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel richGuard) (.Delay unitLit)) (.Delay .Error)))
    let opt := Advanced.lowerRichBoolChoices crowdfundScript
    check "Crowdfund IfThenElse lowered to Case" (!containsBuiltin .IfThenElse opt)
    compareExpr "crowdfund_ite" crowdfundScript
      [dataLit (.Constr 1 []), dataLit (.Constr 0 []), dataLit (.I 5), intLit 0]

    -- Var-bound Delay arm and ChooseList + knownList Case inside rich Bool guard
    let xs := sourceVar 960
    let chooseGuard : Expr :=
      .Let [(xs, .App (.Builtin .UnListData) (.Var x), false)]
        (.Force (.App (.App (.App chooseListSel (.Var xs))
          (.Delay (boolLit false)))
          (.Delay (.Case (.Var xs)
            [.Lam h (.Lam t (eqInt (unIData (.Var h)) (intLit 7))),
             boolLit false]))))
    let varDelayScript : Expr :=
      .Lam x (.Let [(d, .Delay unitLit, false)]
        (.Force (.App (.App (.App iteSel chooseGuard) (.Var d)) (.Delay .Error))))
    let optVar := Advanced.lowerRichBoolChoices varDelayScript
    check "ChooseList + knownList Case Bool guard lowered" (!containsBuiltin .IfThenElse optVar)
    compareExpr "choose_list_rich_ite" varDelayScript
      [dataLit (.List []), dataLit (.List [.I 7]), dataLit (.List [.I 3, .I 7]), dataLit (.I 1)]

    -- Force (IfThenElse richCond (Delay True) (Delay False)) cascades Rule 1 -> Rule 2 -> richCond
    let cascadeScript : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel richGuard) (.Delay (boolLit true))) (.Delay (boolLit false))))
    let optCascade := Advanced.lowerRichBoolChoices cascadeScript
    check "ITE(rich, Delay True, Delay False) cascades to richGuard"
      (alphaEq optCascade (.Lam x richGuard))
    compareExpr "cascade_ite_id" cascadeScript
      [dataLit (.Constr 1 []), dataLit (.Constr 0 []), dataLit (.I 5)]

  test "identity_bool_case" do
    -- Identity Bool Case on Let-bound rich Bool
    let letCond : Expr :=
      .Let [(y, addInt (.Var x) (intLit 3), false)] (eqInt (.Var y) (intLit 10))
    let idLet : Expr := .Lam x (.Case letCond [boolLit false, boolLit true])
    let optLet := Advanced.lowerRichBoolChoices idLet
    check "Identity Bool Case on Let eliminated" (alphaEq optLet (.Lam x letCond))
    compareExpr "id_case_let" idLet [intLit 7, intLit 8, boolLit true]

    -- Identity Bool Case on UnConstrData Case
    let caseCond : Expr :=
      .Case (unConstrData (.Var x)) [.Lam a (.Lam b (eqInt (.Var a) (intLit 2)))]
    let idCase : Expr := .Lam x (.Case caseCond [boolLit false, boolLit true])
    let optCase := Advanced.lowerRichBoolChoices idCase
    check "Identity Bool Case on UnConstrData Case eliminated" (alphaEq optCase (.Lam x caseCond))
    compareExpr "id_case_unconstr" idCase
      [dataLit (.Constr 2 []), dataLit (.Constr 0 []), dataLit (.I 0)]

    -- Identity Bool Case on Let-bound tracing + EqualsInteger cond preserved
    let tracedCond : Expr :=
      .Let [(y, trace "check x == 0" (intLit 0), false)] (eqInt (.Var x) (.Var y))
    let idTraced : Expr := .Lam x (.Case tracedCond [boolLit false, boolLit true])
    let optTraced := Advanced.lowerRichBoolChoices idTraced
    check "Identity Bool Case on traced EqualsInteger Let eliminated"
      (alphaEq optTraced (.Lam x tracedCond))
    compareExpr "id_case_traced_eq" idTraced [intLit 0, intLit 1, boolLit false]

    -- Identity Bool Case on Case with Error branch preserved
    let errCond : Expr := .Case (eqInt (.Var x) (intLit 0)) [.Error, boolLit true]
    let idErr : Expr := .Lam x (.Case errCond [boolLit false, boolLit true])
    let optErr := Advanced.lowerRichBoolChoices idErr
    check "Identity Bool Case on erroring Case eliminated" (alphaEq optErr (.Lam x errCond))
    compareExpr "id_case_error_branch" idErr [intLit 0, intLit 1, boolLit true]

  test "constant_pure_bool_case_vs_impure" do
    -- Pure rich Bool scrutinee in Case cond [True, True] IS folded to True
    let pureLetCond : Expr :=
      .Let [(y, boolLit false, false)] (.Var y)
    let constPureTrue : Expr := .Lam x (.Case pureLetCond [boolLit true, boolLit true])
    let optPureTrue := Advanced.lowerRichBoolChoices constPureTrue
    check "Pure rich Bool Case [True, True] folded to True"
      (alphaEq optPureTrue (.Lam x (boolLit true)))
    compareExpr "const_pure_true" constPureTrue [intLit 0, boolLit false]

    -- Pure let-bound variable referencing pure rich Bool in Case [False, False]
    let constPureFalse : Expr :=
      .Lam x (.Let [(y, boolLit true, false)] (.Case (.Var y) [boolLit false, boolLit false]))
    let optPureFalse := Advanced.lowerRichBoolChoices constPureFalse
    check "Pure Var-aliased rich Bool Case [False, False] folded to False"
      (alphaEq optPureFalse (.Lam x (.Let [(y, boolLit true, false)] (boolLit false))))
    compareExpr "const_pure_false" constPureFalse [intLit 42]

    -- Impure rich Bool scrutinee (EqualsInteger) MUST NOT be folded when branches are [True, True]
    let impureEq : Expr := .Lam x (.Case (eqInt (.Var x) (intLit 0)) [boolLit true, boolLit true])
    check "Impure EqualsInteger Case [True, True] NOT folded"
      (alphaEq impureEq (Advanced.lowerRichBoolChoices impureEq))
    compareExpr "const_impure_eq" impureEq [intLit 0, intLit 1, boolLit true]

    -- Impure tracing rich Bool scrutinee MUST NOT be folded
    let impureTrace : Expr :=
      .Lam x (.Case (trace "must keep trace" (boolLit true)) [boolLit true, boolLit true])
    check "Impure traced Bool Case [True, True] NOT folded"
      (alphaEq impureTrace (Advanced.lowerRichBoolChoices impureTrace))
    compareExpr "const_impure_trace" impureTrace [intLit 0]

    -- Impure Case scrutinee MUST NOT be folded
    let impureCaseCond : Expr :=
      .Lam x (.Case (.Case (unConstrData (.Var x)) [.Lam a (.Lam b (boolLit true))])
        [boolLit false, boolLit false])
    check "Impure Case-scrutinee [False, False] NOT folded"
      (alphaEq impureCaseCond (Advanced.lowerRichBoolChoices impureCaseCond))
    compareExpr "const_impure_case" impureCaseCond [dataLit (.Constr 0 []), dataLit (.I 9)]

  test "negative_non_bool_and_guard_cases" do
    -- Non-Bool literal scrutinee Case (Int 0) [False, True] stays untouched
    let intScrutCase : Expr := .Case (intLit 0) [boolLit false, boolLit true]
    check "Case (Int 0) [False, True] stays untouched"
      (alphaEq intScrutCase (Advanced.lowerRichBoolChoices intScrutCase))
    compareExpr "neg_int_scrut_id" (.Lam x intScrutCase) [intLit 0]

    -- Non-Bool literal scrutinee Case (Int 0) [True, True] stays untouched
    let intScrutConst : Expr := .Case (intLit 0) [boolLit true, boolLit true]
    check "Case (Int 0) [True, True] stays untouched"
      (alphaEq intScrutConst (Advanced.lowerRichBoolChoices intScrutConst))
    compareExpr "neg_int_scrut_const" (.Lam x intScrutConst) [intLit 0]

    -- Unknown variable scrutinee in Case [False, True] stays untouched
    let unknownCase : Expr := .Lam x (.Case (.Var x) [boolLit false, boolLit true])
    check "Unknown Var Case [False, True] stays untouched"
      (alphaEq unknownCase (Advanced.lowerRichBoolChoices unknownCase))
    compareExpr "neg_unknown_case" unknownCase [boolLit true, boolLit false, intLit 0]

    -- Unknown variable condition in ITE stays untouched
    let unknownIte : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel (.Var x)) (.Delay unitLit)) (.Delay .Error)))
    check "Unknown Var ITE stays untouched"
      (alphaEq unknownIte (Advanced.lowerRichBoolChoices unknownIte))
    compareExpr "neg_unknown_ite" unknownIte [boolLit true, boolLit false, intLit 0]

    -- Impure arm in ITE stays untouched
    let impureIte : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel (eqInt (.Var x) (intLit 0)))
        (trace "impure" (.Delay unitLit))) (.Delay .Error)))
    check "Impure arm ITE stays untouched"
      (alphaEq impureIte (Advanced.lowerRichBoolChoices impureIte))
    compareExpr "neg_impure_ite" impureIte [intLit 0, intLit 1]

    -- Non-delay arms in ITE stay untouched
    let nonDelayIte : Expr :=
      .Lam x (.Lam a (.Lam b (.Force (.App (.App (.App iteSel (eqInt (.Var x) (intLit 0))) (.Var a)) (.Var b)))))
    check "Non-delay arms ITE stays untouched"
      (alphaEq nonDelayIte (Advanced.lowerRichBoolChoices nonDelayIte))

    -- ChooseData with a non-Bool Integer arm MUST NOT be recognized as Bool
    let mixedChooseData : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel
        (chooseData (.Var x) (boolLit true) (boolLit false) (intLit 99) (boolLit false) (boolLit false)))
        (.Delay (intLit 1))) (.Delay (intLit 2))))
    check "ChooseData with Integer arm NOT lowered"
      (alphaEq mixedChooseData (Advanced.lowerRichBoolChoices mixedChooseData))
    compareExpr "neg_choose_data_int_arm" mixedChooseData
      [dataLit (.Constr 0 []), dataLit (.I 1), dataLit (.List []), intLit 0]

  test "hydra_and_passthrough_bool_choices" do
    -- Hydra-style: Force (IfThenElse (ChooseData d True False False False False) (Delay t) (Delay f))
    let isConstrCond : Expr :=
      chooseData (.Var x) (boolLit true) (boolLit false) (boolLit false) (boolLit false) (boolLit false)
    let hydraScript : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel isConstrCond) (.Delay (intLit 10))) (.Delay (intLit 20))))
    let optHydra := Advanced.lowerRichBoolChoices hydraScript
    check "Hydra ChooseData IfThenElse lowered to Case"
      (alphaEq optHydra (.Lam x (.Case isConstrCond [intLit 20, intLit 10])))
    compareExpr "hydra_choose_data" hydraScript
      [dataLit (.Constr 0 []), dataLit (.Map []), dataLit (.List []), dataLit (.I 5), dataLit (.B ByteArray.empty), intLit 0]

    -- Aliased ChooseData selector with Bool arms
    let hydraAliased : Expr :=
      .Lam x (.Let [(sel, chooseDataSel, false)]
        (.Force (.App (.App (.App iteSel
          (.App (.App (.App (.App (.App (.App (.Var sel) (.Var x))
            (boolLit false)) (boolLit true)) (boolLit false)) (boolLit false)) (boolLit false)))
          (.Delay unitLit)) (.Delay .Error))))
    check "Aliased ChooseData IfThenElse lowered"
      (!containsBuiltin .IfThenElse (Advanced.lowerRichBoolChoices hydraAliased))
    compareExpr "hydra_choose_data_aliased" hydraAliased
      [dataLit (.Map []), dataLit (.Constr 0 []), dataLit (.I 0)]

    -- Unforced IfThenElse returning Bool
    let unforcedIteCond : Expr :=
      .App (.App (.App iteSel (eqInt (.Var x) (intLit 0))) (boolLit true)) (boolLit false)
    let unforcedIteScript : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel unforcedIteCond) (.Delay (intLit 1))) (.Delay (intLit 2))))
    check "Unforced IfThenElse Bool condition lowered"
      (alphaEq (Advanced.lowerRichBoolChoices unforcedIteScript)
        (.Lam x (.Case unforcedIteCond [intLit 2, intLit 1])))
    compareExpr "unforced_ite_cond" unforcedIteScript [intLit 0, intLit 5, boolLit true]

    -- Unforced ChooseList returning Bool
    let unforcedChooseListCond : Expr :=
      .App (.App (.App chooseListSel (.Var x)) (boolLit true)) (boolLit false)
    let unforcedChooseListScript : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel unforcedChooseListCond) (.Delay (intLit 11))) (.Delay (intLit 22))))
    check "Unforced ChooseList Bool condition lowered"
      (alphaEq (Advanced.lowerRichBoolChoices unforcedChooseListScript)
        (.Lam x (.Case unforcedChooseListCond [intLit 22, intLit 11])))
    compareExpr "unforced_chooselist_cond" unforcedChooseListScript
      [Const.ConstList (.AtomicType .TypeInteger) [] |> fun c => .Lit (c, .TypeOperator (.TypeList (.AtomicType .TypeInteger))),
       dataIntList [1], intLit 0]

    -- Unforced ChooseUnit returning Bool
    let unforcedChooseUnitCond : Expr :=
      .App (.App chooseUnitSel unitLit) (eqInt (.Var x) (intLit 3))
    let unforcedChooseUnitScript : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel unforcedChooseUnitCond) (.Delay (intLit 100))) (.Delay (intLit 200))))
    check "Unforced ChooseUnit Bool condition lowered"
      (alphaEq (Advanced.lowerRichBoolChoices unforcedChooseUnitScript)
        (.Lam x (.Case unforcedChooseUnitCond [intLit 200, intLit 100])))
    compareExpr "unforced_chooseunit_cond" unforcedChooseUnitScript [intLit 3, intLit 4, unitLit]

    -- Unforced Trace returning Bool (including in Identity Bool Case)
    let unforcedTraceCond : Expr := trace "trace-bool" (eqInt (.Var x) (intLit 9))
    let unforcedTraceScript : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel unforcedTraceCond) (.Delay (intLit 7))) (.Delay (intLit 8))))
    check "Unforced Trace Bool condition lowered"
      (alphaEq (Advanced.lowerRichBoolChoices unforcedTraceScript)
        (.Lam x (.Case unforcedTraceCond [intLit 8, intLit 7])))
    compareExpr "unforced_trace_cond" unforcedTraceScript [intLit 9, intLit 10, boolLit false]

    let idTraceCase : Expr := .Lam x (.Case unforcedTraceCond [boolLit false, boolLit true])
    check "Identity Bool Case on unforced Trace eliminated"
      (alphaEq (Advanced.lowerRichBoolChoices idTraceCase) (.Lam x unforcedTraceCond))
    compareExpr "id_case_unforced_trace" idTraceCase [intLit 9, intLit 10, boolLit false]

end Test.MIR.Opt.RichBoolChoice
