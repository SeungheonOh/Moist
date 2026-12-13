import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.DelayForceDeep
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.DelayForceDeep

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def unitLit : Expr := .Lit (.Unit, .AtomicType .TypeUnit)

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def dataListLit (ds : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstList dataType (ds.map Const.Data),
    .TypeOperator (.TypeList dataType))

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

private def bin (builtin : BuiltinFun) (a b : Expr) : Expr :=
  .App (.App (.Builtin builtin) a) b

private def un (builtin : BuiltinFun) (a : Expr) : Expr :=
  .App (.Builtin builtin) a

private def iteDirect (c t f : Expr) : Expr :=
  .App (.App (.App (.Force (.Builtin .IfThenElse)) c) t) f

private def chooseListDirect (xs e n : Expr) : Expr :=
  .App (.App (.App (.Force (.Force (.Builtin .ChooseList))) xs) e) n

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
  let after := simplifyDelayForceDeep before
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

def tests : TestTree := suite "delay-force-deep" do
  test "rule1_unforced_delayed_ifThenElse" do
    let vsel : VarId := ⟨9700, .source, "sel"⟩
    let vx : VarId := ⟨9701, .source, "x"⟩
    let vb : VarId := ⟨9702, .source, "b"⟩

    -- Direct IfThenElse on comparison with traced/erroring delayed branches
    let tBranch := traced "then-branch" (intLit 10)
    let fBranch := bin .DivideInteger (intLit 1) (intLit 0)
    let iteCmp := Expr.Lam vx
      (iteDirect (bin .EqualsInteger (.Var vx) (intLit 0)) (.Delay tBranch) (.Delay fBranch))
    checkAlphaEq "ite delayed -> Case" (simplifyDelayForceDeep iteCmp)
      (.Lam vx (.Case (bin .EqualsInteger (.Var vx) (intLit 0)) [.Delay fBranch, .Delay tBranch]))
    checkSameEval "ite_cmp_forced" (Expr.Lam vx (.Force (Expr.App iteCmp (.Var vx))))
      [[intLit 0], [intLit 1]]

    -- Let-bound IfThenElse selector + let-bound Bool scrutinee + tracing scrutinee
    let condTraced := Expr.Case (traced "cond-tr" (boolLit true)) [boolLit false, boolLit true]
    let iteLetSel := Expr.Let
      [ (vsel, .Force (.Builtin .IfThenElse), false)
      , (vb, condTraced, false) ]
      (.Force (.App (.App (.App (.Var vsel) (.Var vb)) (.Delay (traced "t" (intLit 1)))) (.Delay .Error)))
    checkAlphaEq "ite let-bound sel + let-bound bool" (simplifyDelayForceDeep iteLetSel)
      (.Let
        [ (vsel, .Force (.Builtin .IfThenElse), false)
        , (vb, condTraced, false) ]
        (.Force (.Case (.Var vb) [.Delay .Error, .Delay (traced "t" (intLit 1))])))
    checkSameEval "ite_let_sel" iteLetSel [[]]

    -- Failing condition evaluates identically before selecting Delay
    let iteFailCond := iteDirect
      (bin .EqualsInteger (bin .DivideInteger (intLit 1) (intLit 0)) (intLit 0))
      (.Delay (intLit 1)) (.Delay (intLit 2))
    checkSameEval "ite_fail_cond" iteFailCond [[]]

  test "rule2_unforced_delayed_chooseList" do
    let vsel : VarId := ⟨9710, .source, "sel"⟩
    let vd : VarId := ⟨9711, .source, "d"⟩
    let vxs : VarId := ⟨9712, .source, "xs"⟩
    let vflag : VarId := ⟨9713, .source, "flag"⟩

    -- Direct ChooseList on UnListData with delayed tracing/failing branches
    let clUnList := Expr.Lam vd
      (chooseListDirect (un .UnListData (.Var vd))
        (.Delay (traced "empty" (intLit 0)))
        (.Delay (traced "nonempty" (intLit 1))))
    checkAlphaEq "chooseList delayed -> Case (NullList ...)" (simplifyDelayForceDeep clUnList)
      (.Lam vd (.Case (.App (.Force (.Builtin .NullList)) (un .UnListData (.Var vd)))
        [.Delay (traced "nonempty" (intLit 1)), .Delay (traced "empty" (intLit 0))]))
    checkSameEval "cl_unlist_forced" (Expr.Lam vd (.Force (Expr.App clUnList (.Var vd))))
      [[dataLit (.List [])], [dataLit (.List [.I 5])], [dataLit (.I 99)]]
    checkSameEval "cl_unlist_unforced" clUnList
      [[dataLit (.List [])], [dataLit (.List [.I 5])], [dataLit (.I 99)]]

    -- Let-bound ChooseList selector + let-bound Case of lists
    let clLetSel := Expr.Lam vflag (Expr.Lam vd
      (Expr.Let
        [ (vsel, .Force (.Force (.Builtin .ChooseList)), false)
        , (vxs, Expr.Case (.Var vflag) [dataListLit [], un .UnListData (.Var vd)], false) ]
        (.App (.App (.App (.Var vsel) (.Var vxs))
          (.Delay (intLit 10))) (.Delay (intLit 20)))))
    checkAlphaEq "chooseList let-bound sel + case-list" (simplifyDelayForceDeep clLetSel)
      (.Lam vflag (.Lam vd
        (.Let
          [ (vsel, .Force (.Force (.Builtin .ChooseList)), false)
          , (vxs, Expr.Case (.Var vflag) [dataListLit [], un .UnListData (.Var vd)], false) ]
          (.Case (.App (.Force (.Builtin .NullList)) (.Var vxs))
            [.Delay (intLit 20), .Delay (intLit 10)]))))
    checkSameEval "cl_let_sel" (Expr.Lam vflag (Expr.Lam vd (.Force (Expr.App (.App clLetSel (.Var vflag)) (.Var vd)))))
      [ [boolLit false, dataLit (.List [])]
      , [boolLit true, dataLit (.List [])]
      , [boolLit true, dataLit (.List [.I 1])]
      , [boolLit true, dataLit (.I 0)] ]

    -- ChooseList via SndPair (UnConstrData d)
    let clSndPair := Expr.Lam vd
      (chooseListDirect (.App (.Force (.Force (.Builtin .SndPair))) (un .UnConstrData (.Var vd)))
        (.Delay (intLit 1)) (.Delay (intLit 2)))
    checkAlphaEq "chooseList SndPair (UnConstrData d)" (simplifyDelayForceDeep clSndPair)
      (.Lam vd (.Case (.App (.Force (.Builtin .NullList))
          (.App (.Force (.Force (.Builtin .SndPair))) (un .UnConstrData (.Var vd))))
        [.Delay (intLit 2), .Delay (intLit 1)]))
    checkSameEval "cl_snd_pair" (Expr.Lam vd (.Force (Expr.App clSndPair (.Var vd))))
      [[dataLit (.Constr 0 [])], [dataLit (.Constr 0 [.I 1])], [dataLit (.I 0)]]

  test "rule3_impure_safe_chooseUnit" do
    let vsel : VarId := ⟨9720, .source, "sel"⟩
    let vu : VarId := ⟨9721, .source, "u"⟩
    let vx : VarId := ⟨9722, .source, "x"⟩

    -- Pure total trace-free u -> drops u cleanly
    let cuPure := Expr.Let [(vu, unitLit, false)]
      (chooseUnitDirect (.Var vu) (traced "body" (intLit 42)))
    checkAlphaEq "chooseUnit pure var -> body" (simplifyDelayForceDeep cuPure)
      (.Let [(vu, unitLit, false)] (traced "body" (intLit 42)))
    checkSameEval "cu_pure" cuPure [[]]

    -- Impure/tracing u + tracing body -> retains u evaluation before body
    let uTraced := Expr.Case (traced "u-tr" (boolLit true)) [unitLit, unitLit]
    let bodyTraced := traced "body-tr" (intLit 99)
    let cuTraced := chooseUnitDirect uTraced bodyTraced
    let u1 : VarId := ⟨1, .gen, "evaluated"⟩
    checkAlphaEq "chooseUnit traced u -> Let [(evaluated, u)] body" (simplifyDelayForceDeep cuTraced)
      (.Let [(u1, uTraced, false)] bodyTraced)
    checkSameEval "cu_traced_order" cuTraced [[]]

    -- Let-bound ChooseUnit selector + impure failing u before tracing body
    let uDiv := Expr.Case (bin .EqualsInteger (bin .DivideInteger (intLit 1) (.Var vx)) (intLit 0))
      [unitLit, unitLit]
    let cuFailOrder := Expr.Lam vx
      (Expr.Let [(vsel, .Force (.Builtin .ChooseUnit), false)]
        (.App (.App (.Var vsel) uDiv) (traced "must-not-run-on-zero" (intLit 7))))
    checkAlphaEq "chooseUnit let-bound sel + div u" (simplifyDelayForceDeep cuFailOrder)
      (.Lam vx (.Let [(vsel, .Force (.Builtin .ChooseUnit), false)]
        (.Let [(u1, uDiv, false)] (traced "must-not-run-on-zero" (intLit 7)))))
    checkSameEval "cu_fail_order" cuFailOrder [[intLit 1], [intLit 0]]

  test "rule4_force_chooseUnit_delay" do
    let vsel : VarId := ⟨9730, .source, "sel"⟩
    let vu : VarId := ⟨9731, .source, "u"⟩
    let vx : VarId := ⟨9732, .source, "x"⟩

    -- Pure u -> body directly
    let fcuPure := Expr.Let [(vsel, .Force (.Builtin .ChooseUnit), false), (vu, unitLit, false)]
      (.Force (.App (.App (.Var vsel) (.Var vu)) (.Delay (bin .AddInteger (intLit 10) (intLit 20)))))
    checkAlphaEq "Force (ChooseUnit pure (Delay body)) -> body" (simplifyDelayForceDeep fcuPure)
      (.Let [(vsel, .Force (.Builtin .ChooseUnit), false), (vu, unitLit, false)]
        (bin .AddInteger (intLit 10) (intLit 20)))
    checkSameEval "fcu_pure" fcuPure [[]]

    -- Impure/tracing u -> Let [(evaluated, u)] body (not Force (Let ... (Delay body))!)
    let uTraced := Expr.Case (traced "fcu-u" (boolLit false)) [unitLit, unitLit]
    let bodyExpr := traced "fcu-body" (intLit 55)
    let fcuTraced := .Force (chooseUnitDirect uTraced (.Delay bodyExpr))
    let u1 : VarId := ⟨1, .gen, "evaluated"⟩
    checkAlphaEq "Force (ChooseUnit traced u (Delay body)) -> Let [(evaluated, u)] body"
      (simplifyDelayForceDeep fcuTraced)
      (.Let [(u1, uTraced, false)] bodyExpr)
    checkSameEval "fcu_traced" fcuTraced [[]]

    -- Impure failing u before tracing body inside Delay
    let uDiv := Expr.Case (bin .EqualsInteger (bin .DivideInteger (intLit 1) (.Var vx)) (intLit 0))
      [unitLit, unitLit]
    let fcuFail := Expr.Lam vx
      (.Force (chooseUnitDirect uDiv (.Delay (traced "after-u" (.Var vx)))))
    checkAlphaEq "Force (ChooseUnit div u (Delay body)) -> Let" (simplifyDelayForceDeep fcuFail)
      (.Lam vx (.Let [(u1, uDiv, false)] (traced "after-u" (.Var vx))))
    checkSameEval "fcu_fail" fcuFail [[intLit 1], [intLit 0]]

    -- Nested: Force (ChooseUnit u1 (ChooseUnit u2 (Delay body))) with pure u1, traced u2
    let uTr2 := Expr.Case (traced "u2" (boolLit true)) [unitLit, unitLit]
    let fcuNested := .Force (chooseUnitDirect unitLit (chooseUnitDirect uTr2 (.Delay (intLit 123))))
    checkSameEval "fcu_nested" fcuNested [[]]

  test "rule5_force_case_unit_delay" do
    let vu : VarId := ⟨9740, .source, "u"⟩
    let vx : VarId := ⟨9741, .source, "x"⟩

    -- Pure Unit scrutinee
    let fcPure := Expr.Let [(vu, unitLit, false)]
      (.Force (.Case (.Var vu) [.Delay (bin .MultiplyInteger (intLit 6) (intLit 7))]))
    checkAlphaEq "Force (Case vu [Delay body]) -> body" (simplifyDelayForceDeep fcPure)
      (.Let [(vu, unitLit, false)] (bin .MultiplyInteger (intLit 6) (intLit 7)))
    checkSameEval "fc_pure" fcPure [[]]

    -- Impure/tracing Unit scrutinee -> retains trace before body
    let uTraced := Expr.Case (traced "case-u-tr" (boolLit true)) [unitLit, unitLit]
    let fcTraced := Expr.Force (.Case uTraced [.Delay (traced "case-body-tr" (intLit 88))])
    let u1 : VarId := ⟨1, .gen, "evaluated"⟩
    checkAlphaEq "Force (Case traced-u [Delay body]) -> Let [(evaluated, u)] body"
      (simplifyDelayForceDeep fcTraced)
      (.Let [(u1, uTraced, false)] (traced "case-body-tr" (intLit 88)))
    checkSameEval "fc_traced" fcTraced [[]]

    -- Impure failing Unit scrutinee
    let uDiv := Expr.Case (bin .EqualsInteger (bin .DivideInteger (intLit 1) (.Var vx)) (intLit 0))
      [unitLit, unitLit]
    let fcFail := Expr.Lam vx (.Force (.Case uDiv [.Delay (traced "never-on-0" (.Var vx))]))
    checkAlphaEq "Force (Case div-u [Delay body]) -> Let"
      (simplifyDelayForceDeep fcFail)
      (.Lam vx (.Let [(u1, uDiv, false)] (traced "never-on-0" (.Var vx))))
    checkSameEval "fc_fail" fcFail [[intLit 1], [intLit 0]]

    -- Non-Bool Case / Force interaction: Force (Case bool [Delay f, Delay t]) preserved by this pass
    let fcBool2 := Expr.Force (.Case (boolLit true) [.Delay (intLit 1), .Delay (intLit 2)])
    checkAlphaEq "Force (Case bool [Delay, Delay]) unchanged" (simplifyDelayForceDeep fcBool2) fcBool2
    checkSameEval "fc_bool2" fcBool2 [[]]

  test "negative_guards" do
    let vx : VarId := ⟨9750, .source, "x"⟩
    let vf : VarId := ⟨9751, .source, "f"⟩

    -- 1. Unknown c / xs / u
    let unkIte := Expr.Lam vx (iteDirect (.Var vx) (.Delay (intLit 1)) (.Delay (intLit 2)))
    let unkCL := Expr.Lam vx (chooseListDirect (.Var vx) (.Delay (intLit 1)) (.Delay (intLit 2)))
    let unkCU := Expr.Lam vx (chooseUnitDirect (.Var vx) (intLit 1))
    let unkFCU := Expr.Lam vx (.Force (chooseUnitDirect (.Var vx) (.Delay (intLit 1))))
    let unkFC := Expr.Lam vx (.Force (.Case (.Var vx) [.Delay (intLit 1)]))

    -- 2. Wrong selector force count
    let ite0Forces := .App (.App (.App (.Builtin .IfThenElse) (boolLit true))
      (.Delay (intLit 1))) (.Delay (intLit 2))
    let ite2Forces := .App (.App (.App (.Force (.Force (.Builtin .IfThenElse))) (boolLit true))
      (.Delay (intLit 1))) (.Delay (intLit 2))
    let cl1Force := .App (.App (.App (.Force (.Builtin .ChooseList)) (intListLit []))
      (.Delay (intLit 1))) (.Delay (intLit 2))
    let cu0Forces := .App (.App (.Builtin .ChooseUnit) unitLit) (intLit 1)
    let cu2Forces := .App (.App (.Force (.Force (.Builtin .ChooseUnit))) unitLit) (intLit 1)

    -- 3. Non-Delay arm in Rule 1 & Rule 2
    let iteOneNonDelay := iteDirect (boolLit true) (intLit 1) (.Delay (intLit 2))
    let clOneNonDelay := chooseListDirect (intListLit []) (.Delay (intLit 1)) (intLit 2)

    -- 4. Case u with > 1 arm, non-Delay arm, or without Force
    let caseUnit2Arms := Expr.Force (.Case unitLit [.Delay (intLit 1), .Delay (intLit 2)])
    let caseUnitNonDelay := Expr.Force (.Case unitLit [intLit 1])
    let caseUnitNoForce := Expr.Case unitLit [.Delay (intLit 1)]

    for (label, expr) in [
        ("unknown bool c", unkIte),
        ("unknown list xs", unkCL),
        ("unknown unit u (Rule 3)", unkCU),
        ("unknown unit u (Rule 4)", unkFCU),
        ("unknown unit u (Rule 5)", unkFC),
        ("IfThenElse 0 forces", ite0Forces),
        ("IfThenElse 2 forces", ite2Forces),
        ("ChooseList 1 force", cl1Force),
        ("ChooseUnit 0 forces", cu0Forces),
        ("ChooseUnit 2 forces", cu2Forces),
        ("IfThenElse non-Delay arm", iteOneNonDelay),
        ("ChooseList non-Delay arm", clOneNonDelay),
        ("Case unit >1 arm", caseUnit2Arms),
        ("Case unit non-Delay arm", caseUnitNonDelay),
        ("Case unit without Force", caseUnitNoForce)] do
      checkAlphaEq label (simplifyDelayForceDeep expr) expr

    -- 5. Force (ChooseUnit u nonDelayBody): Rule 3 fires, NOT Rule 4!
    let fcuNonDelay := Expr.Lam vf (.Force (chooseUnitDirect unitLit (.Var vf)))
    checkAlphaEq "Force (ChooseUnit () var) fires Rule 3 only -> Force var"
      (simplifyDelayForceDeep fcuNonDelay) (.Lam vf (.Force (.Var vf)))
    checkSameEval "fcu_nondelay" fcuNonDelay [[.Delay (intLit 77)]]

  test "hygiene_shadowing_fix_and_idempotency" do
    let vx : VarId := ⟨9760, .source, "x"⟩
    let vf : VarId := ⟨9761, .source, "f"⟩
    let vu : VarId := ⟨9762, .source, "u"⟩

    -- Shadowed by Lam
    let shadowLam := Expr.Let [(vx, unitLit, false)]
      (Expr.Lam vx (chooseUnitDirect (.Var vx) (intLit 1)))
    checkAlphaEq "shadowed by Lam unchanged" (simplifyDelayForceDeep shadowLam) shadowLam
    checkAlphaEq "direct walk shadowed by Lam unchanged"
      (DelayForceDeep.delayForceDeepWalk 10000 [] shadowLam) shadowLam
    checkSameEval "shadow_lam" (Expr.App shadowLam (intLit 5)) [[]]

    -- Shadowed by Let
    let shadowLet := Expr.Let [(vx, unitLit, false)]
      (Expr.Let [(vx, intLit 1, false)] (chooseUnitDirect (.Var vx) (intLit 2)))
    checkAlphaEq "shadowed by Let unchanged" (simplifyDelayForceDeep shadowLet) shadowLet
    checkAlphaEq "direct walk shadowed by Let unchanged"
      (DelayForceDeep.delayForceDeepWalk 10000 [] shadowLet) shadowLet

    -- Shadowed by Fix
    let shadowFix := Expr.Let [(vx, boolLit true, false)]
      (Expr.Fix vx (Expr.Lam vu (iteDirect (.Var vx) (.Delay (intLit 1)) (.Delay (intLit 2)))))
    checkAlphaEq "shadowed by Fix unchanged" (simplifyDelayForceDeep shadowFix) shadowFix
    checkAlphaEq "direct walk shadowed by Fix unchanged"
      (DelayForceDeep.delayForceDeepWalk 10000 [] shadowFix) shadowFix

    -- Shadowed by Case Lam arm
    let shadowCaseLam := Expr.Let [(vx, unitLit, false)]
      (Expr.Case (intLit 0) [Expr.Lam vx (.Force (.Case (.Var vx) [.Delay (intLit 9)]))])
    checkAlphaEq "shadowed by Case Lam unchanged" (simplifyDelayForceDeep shadowCaseLam) shadowCaseLam
    checkAlphaEq "direct walk shadowed by Case Lam unchanged"
      (DelayForceDeep.delayForceDeepWalk 10000 [] shadowCaseLam) shadowCaseLam

    -- Fix/Lam outer lambda preservation + combined rules + idempotency
    let uTr := Expr.Case (traced "fix-u" (boolLit true)) [unitLit, unitLit]
    let fixProg := Expr.Fix vf (Expr.Lam vx
      (.Force (iteDirect (bin .EqualsInteger (.Var vx) (intLit 0))
        (.Delay (.Force (.Case uTr [.Delay (intLit 0)])))
        (.Delay (.Force (chooseUnitDirect unitLit (.Delay (.App (.Var vf) (bin .SubtractInteger (.Var vx) (intLit 1))))))))))
    let once := simplifyDelayForceDeep fixProg
    let twice := simplifyDelayForceDeep once
    checkAlphaEq "Fix/Lam idempotent" twice once
    check "Fix outer Lam preserved" (match once with | .Fix _ (.Lam _ _) => true | _ => false)
    checkSameEval "fix_prog" fixProg [[intLit 0], [intLit 2]]

    -- Idempotency on all 5 rule outputs
    let allFive := Expr.Lam vx
      (.Force (iteDirect (bin .EqualsInteger (.Var vx) (intLit 0))
        (.Delay (.Force (chooseListDirect (intListLit [1]) (.Delay (intLit 1)) (.Delay (intLit 2)))))
        (.Delay (chooseUnitDirect uTr (.Force (.Case unitLit [.Delay (intLit 3)]))))))
    let onceAll := simplifyDelayForceDeep allFive
    checkAlphaEq "All-5 idempotent" (simplifyDelayForceDeep onceAll) onceAll
    checkSameEval "all_five" allFive [[intLit 0], [intLit 1]]

end Test.MIR.Opt.DelayForceDeep
