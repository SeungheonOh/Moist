import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.SumCaseFacts
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.SumCaseFacts

open Moist.MIR Moist.MIR.Advanced Moist.Plutus Moist.Plutus.Term Test.MIR Test.Framework

private def vx : VarId := sourceVar 9501
private def vy : VarId := sourceVar 9502
private def vflag : VarId := sourceVar 9503
private def vinp : VarId := sourceVar 9504
private def vf : VarId := sourceVar 9505
private def va : VarId := sourceVar 9506
private def vb : VarId := sourceVar 9507
private def vc : VarId := sourceVar 9508
private def vd : VarId := sourceVar 9509
private def vg0 : VarId := sourceVar 9510
private def vg1 : VarId := sourceVar 9511
private def vh0 : VarId := sourceVar 9512
private def vh1 : VarId := sourceVar 9513
private def vi0 : VarId := sourceVar 9514
private def vj0 : VarId := sourceVar 9515
private def vk0 : VarId := sourceVar 9516

private def addIntExpr (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def mulIntExpr (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .MultiplyInteger) lhs) rhs

private def eqIntExpr (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) value

private def lowerChecked (expression : Expr) : IO Term :=
  match lowerExpr expression with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def nativeObservation (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def compare (label : String) (expression : Expr) : IO Unit := do
  let optimized := simplifySumCaseFacts expression
  let baseline ← nativeObservation (← lowerChecked expression)
  let optNative ← nativeObservation (← lowerChecked optimized)
  checkEq s!"{label}/native" optNative baseline
  let baselineTrace ← Soundness.tracedObservation expression
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace baselineTrace

private def compareApp (label : String) (fn : Expr) (argsList : List (List Expr)) : IO Unit := do
  let optimized := simplifySumCaseFacts fn
  for (args, idx) in argsList.zipIdx do
    let before := args.foldl Expr.App fn
    let after := args.foldl Expr.App optimized
    let baseline ← nativeObservation (← lowerChecked before)
    let optNative ← nativeObservation (← lowerChecked after)
    checkEq s!"{label}/{idx}/native" optNative baseline
    let baselineTrace ← Soundness.tracedObservation before
    let optTrace ← Soundness.tracedObservation after
    checkEq s!"{label}/{idx}/trace" optTrace baselineTrace

private partial def countCases : Expr → Nat
  | .Case scrut alts => alts.foldl (fun n alt => n + countCases alt) (1 + countCases scrut)
  | .Let bindings body => bindings.foldl (fun n (_, rhs, _) => n + countCases rhs) (countCases body)
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countCases body
  | .App fn arg => countCases fn + countCases arg
  | .Constr _ fields => fields.foldl (fun n fld => n + countCases fld) 0
  | _ => 0

private partial def containsError : Expr → Bool
  | .Error => true
  | .Let bindings body =>
    containsError body || bindings.any (fun (_, rhs, _) => containsError rhs)
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => containsError body
  | .App fn arg => containsError fn || containsError arg
  | .Constr _ fields => fields.any containsError
  | .Case scrut alts => containsError scrut || alts.any containsError
  | _ => false

def tests : TestTree := suite "sum-case-facts" do
  test "multi_constructor_adt_outer_inner_case_specialization" do
    -- 3-constructor ADT: tag 0 has 2 fields, tag 1 has 1 field, tag 2 has 0 fields.
    let mkAdt (tagExpr : Expr) : Expr :=
      .Case tagExpr
        [ .Constr 0 [intLit 10, intLit 20]
        , .Constr 1 [intLit 7]
        , .Constr 2 [] ]
    let prog : Expr :=
      .Lam vflag
        (.Let [(vx, mkAdt (.Var vflag), false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam vb
                (addIntExpr (.Var va)
                  (.Case (.Var vx)
                    [ .Lam vg0 (.Lam vg1 (mulIntExpr (.Var vg0) (.Var vg1)))
                    , .Lam vi0 (.Var vi0)
                    , intLit 999 ])))
            , .Lam vc
                (.Case (.Var vx)
                  [ .Lam vg0 (.Lam vg1 (intLit 888))
                  , .Lam vi0 (addIntExpr (.Var vc) (.Var vi0))
                  , intLit 777 ])
            , .Case (.Var vx)
                [ .Lam vg0 (.Lam vg1 (intLit 111))
                , .Lam vi0 (intLit 222)
                , intLit 42 ] ]))
    let expected : Expr :=
      .Lam vflag
        (.Let [(vx, mkAdt (.Var vflag), false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam vb
                (addIntExpr (.Var va)
                  (.App (.App (.Lam vg0 (.Lam vg1 (mulIntExpr (.Var vg0) (.Var vg1)))) (.Var va)) (.Var vb))))
            , .Lam vc
                (.App (.Lam vi0 (addIntExpr (.Var vc) (.Var vi0))) (.Var vc))
            , intLit 42 ]))
    let opt := simplifySumCaseFacts prog
    checkAlphaEq "all 3 inner Case (.Var x) specialized" opt expected
    checkEq "only tag-dispatch and outer ADT case remain" (countCases opt) 2
    compareApp "multi_ctor" prog [[intLit 0], [intLit 1], [intLit 2], [intLit 3]]

  test "trace_order_preserved_under_specialization" do
    let prog : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag)
            [ .Let [(vh0, traced "mk0" (intLit 3), false)] (.Constr 0 [.Var vh0, intLit 4])
            , .Let [(vh1, traced "mk1" (intLit 9), false)] (.Constr 1 [.Var vh1]) ], false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam vb
                (addIntExpr (traced "outer0" (.Var va))
                  (.Case (.Var vx)
                    [ .Lam vg0 (.Lam vg1 (traced "inner0" (addIntExpr (.Var vg0) (.Var vg1))))
                    , .Lam vi0 (traced "inner1_dead" (.Var vi0)) ])))
            , .Lam vc
                (.Case (.Var vx)
                  [ .Lam vg0 (.Lam vg1 (traced "inner0_dead" (intLit 0)))
                  , .Lam vi0 (traced "inner1" (.Var vi0)) ]) ]))
    let opt := simplifySumCaseFacts prog
    checkEq "inner Case (.Var x) eliminated while keeping outer cases" (countCases opt) 2
    compareApp "trace_order" prog [[intLit 0], [intLit 1]]

  test "missing_inner_arm_reduces_to_error" do
    -- Outer tag 1 has no corresponding arm in innerAlts (only 1 arm [alt0]), so inner Case reduces to .Error.
    let prog : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 5], .Constr 1 [intLit 6]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Case (.Var vx) [.Lam vg0 (addIntExpr (.Var va) (.Var vg0))])
            , .Lam vb (.Case (.Var vx) [.Lam vg0 (.Var vg0)]) ]))
    let expected : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 5], .Constr 1 [intLit 6]], false)]
          (.Case (.Var vx)
            [ .Lam va (.App (.Lam vg0 (addIntExpr (.Var va) (.Var vg0))) (.Var va))
            , .Lam vb .Error ]))
    let opt := simplifySumCaseFacts prog
    checkAlphaEq "missing inner arm becomes Error" opt expected
    check "contains Error in missing arm branch" (containsError opt)
    compareApp "missing_inner_arm" prog [[intLit 0], [intLit 1]]

  test "recursive_walking_of_specialized_alt_and_nested_3_level_cases" do
    -- 3-level nested Case (.Var x) where level 2's chosen arm itself contains level 3's Case (.Var x),
    -- plus a separate sum variable y inside the specialized arm!
    let prog3Level : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag)
            [.Constr 0 [intLit 2, intLit 3], .Constr 1 [intLit 11]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam vb
                (.Case (.Var vx)
                  [ .Lam vg0 (.Lam vg1
                      (addIntExpr (.Var vg0)
                        (.Case (.Var vx)
                          [ .Lam vh0 (.Lam vh1 (mulIntExpr (.Var vh0) (.Var vh1)))
                          , .Lam vi0 (intLit 0) ])))
                  , .Lam vi0 (intLit 100) ]))
            , .Lam vc
                (.Case (.Var vx)
                  [ .Lam vg0 (.Lam vg1 (intLit 200))
                  , .Lam vj0
                      (.Case (.Var vx)
                        [ .Lam vh0 (.Lam vh1 (intLit 300))
                        , .Lam vk0 (addIntExpr (.Var vj0) (.Var vk0)) ]) ]) ]))
    let opt3 := simplifySumCaseFacts prog3Level
    checkEq "3-level nested Case (.Var x) collapses all inner cases" (countCases opt3) 2
    compareApp "nested_3_level" prog3Level [[intLit 0], [intLit 1]]

    -- Specialized arm of Case (.Var x) also simplifies an inner Case (.Var y) via recursive walk of alt.
    let progTwoVars : Expr :=
      .Lam vflag
        (.Let [ (vx, .Case (.Var vflag) [.Constr 0 [intLit 4], .Constr 1 [intLit 5, intLit 6]], false)
              , (vy, .Case (.Var vflag) [.Constr 1 [intLit 10], .Constr 2 []], false) ]
          (.Case (.Var vy)
            [ .Lam vg0 (intLit 0)
            , .Lam vc
                (.Case (.Var vx)
                  [ .Lam va (.Case (.Var vy)
                      [ .Lam vh0 (intLit 1)
                      , .Lam vi0 (addIntExpr (.Var va) (.Var vi0))
                      , intLit 2 ])
                  , .Lam va (.Lam vb (.Var va)) ])
            , intLit 99 ]))
    let optTwo := simplifySumCaseFacts progTwoVars
    checkEq "innermost Case (.Var y) inside specialized alt is also reduced" (countCases optTwo) 4
    compareApp "recursive_walk_alt" progTwoVars [[intLit 0], [intLit 1]]

  test "negative_and_shadowing_guards" do
    -- 1. tagZeroOnly shapes MUST be skipped (left to SameScrutineeCase)
    let tagZeroRec : Expr :=
      .Let [(vx, .Constr 0 [intLit 10, intLit 20], false)]
        (.Case (.Var vx)
          [.Lam va (.Lam vb
            (addIntExpr (.Var va)
              (.Case (.Var vx) [.Lam vg0 (.Lam vg1 (addIntExpr (.Var vg0) (.Var vg1)))])))])
    checkAlphaEq "tagZeroOnly record unchanged" (simplifySumCaseFacts tagZeroRec) tagZeroRec
    compare "tag_zero_record" tagZeroRec

    let tagZeroUnion : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 1], .Constr 0 [intLit 2]], false)]
          (.Case (.Var vx)
            [.Lam va (.Case (.Var vx) [.Lam vg0 (addIntExpr (.Var va) (.Var vg0))])]))
    checkAlphaEq "tagZeroOnly union unchanged" (simplifySumCaseFacts tagZeroUnion) tagZeroUnion
    compareApp "tag_zero_union" tagZeroUnion [[intLit 0], [intLit 1]]

    -- 2. Unknown scrutinee skipped
    let unknownScrut : Expr :=
      .Lam vinp (.Case (.Var vinp) [.Lam va (.Case (.Var vinp) [.Lam vg0 (.Var vg0)]), intLit 0])
    checkAlphaEq "unknown scrutinee unchanged" (simplifySumCaseFacts unknownScrut) unknownScrut

    -- 3. Wrong lambda count (stripLams returns none): 2-field constructor with 1-lam alt
    let wrongArity : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag)
            [.Constr 0 [intLit 1, intLit 2], .Constr 1 [intLit 3]], false)]
          (.Case (.Var vx)
            [ .Lam va
                (.Let [(vb, .Case (.Var vx) [.Lam vg0 (.Lam vg1 (addIntExpr (.Var vg0) (.Var vg1))), intLit 0], false)]
                  (.Lam vg0 (addIntExpr (.Var va) (.Var vb))))
            , .Lam vc (.Var vc) ]))
    checkAlphaEq "wrong lambda count before body skipped"
      (simplifySumCaseFacts wrongArity) wrongArity
    compareApp "wrong_arity" wrongArity [[intLit 0], [intLit 1]]

    -- 4. Duplicate binder names in raw sumCaseWalk skipped (`namesDistinctBool` false)
    let dupBinders : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag)
            [.Constr 0 [intLit 1, intLit 2], .Constr 1 [intLit 3]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam va (.Case (.Var vx) [.Lam vg0 (.Lam vg1 (.Var vg0)), intLit 0]))
            , .Lam vc (.Var vc) ]))
    checkAlphaEq "raw sumCaseWalk skips duplicate binders"
      (SumCaseFacts.sumCaseWalk 2000 [] [] dupBinders) dupBinders
    compareApp "dup_binders" dupBinders [[intLit 0], [intLit 1]]

    -- 5. `binders.contains x` in raw sumCaseWalk skipped
    let binderIsX : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag)
            [.Constr 0 [intLit 1], .Constr 1 [intLit 2]], false)]
          (.Case (.Var vx)
            [ .Lam vx (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 0])
            , .Lam vc (.Var vc) ]))
    checkAlphaEq "raw sumCaseWalk skips binder equal to scrutinee x"
      (SumCaseFacts.sumCaseWalk 2000 [] [] binderIsX) binderIsX
    compareApp "binder_contains_x" binderIsX [[intLit 0], [intLit 1]]

    -- 6. Shadowed scrutinee `x` by Lam / Let / Fix / Case binder clears `sumFacts`
    let shadowedXLam : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 1], .Constr 1 [intLit 2]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam vx (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 9]))
            , .Lam vc (intLit 3) ]))
    checkEq "shadowed x by Lam keeps inner case"
      (countCases (simplifySumCaseFacts shadowedXLam)) 3
    compareApp "shadowed_x_lam"
      (.Lam vflag (.App (.App shadowedXLam (.Var vflag)) (.Constr 1 []))) [[intLit 0], [intLit 1]]

    let shadowedXLet : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 1], .Constr 1 [intLit 2]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Let [(vx, .Constr 1 [], false)] (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 9]))
            , .Lam vc (intLit 3) ]))
    checkEq "shadowed x by Let keeps inner case"
      (countCases (simplifySumCaseFacts shadowedXLet)) 3
    compareApp "shadowed_x_let" shadowedXLet [[intLit 0], [intLit 1]]

    let shadowedXFix : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 1], .Constr 1 [intLit 2]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Fix vx (.Lam vinp (.Case (.Var vinp) [intLit 5, intLit 6])))
            , .Lam vc (intLit 3) ]))
    checkEq "shadowed x by Fix keeps inner case"
      (countCases (simplifySumCaseFacts shadowedXFix)) 3
    compareApp "shadowed_x_fix"
      (.Lam vflag (.App (.App shadowedXFix (.Var vflag)) (boolLit true))) [[intLit 0], [intLit 1]]

    -- 6b. Shadowed `x` and shadowed field binder `va` by Case lambda binder
    let shadowedCaseX : Expr :=
      .Lam vflag
        (.Let [ (vx, .Case (.Var vflag) [.Constr 0 [intLit 1], .Constr 1 [intLit 2]], false)
              , (vy, .Constr 0 [.Constr 1 [intLit 99]], false) ]
          (.Case (.Var vx)
            [ .Lam va (.Case (.Var vy) [.Lam vx (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 77])])
            , .Lam vc (intLit 3) ]))
    checkAlphaEq "raw sumCaseWalk drops sumFacts when x is shadowed by Case binder"
      (SumCaseFacts.sumCaseWalk 2000 [] [] shadowedCaseX) shadowedCaseX
    compareApp "shadowed_case_x" shadowedCaseX [[intLit 0], [intLit 1]]

    let shadowedCaseField : Expr :=
      .Lam vflag
        (.Let [ (vx, .Case (.Var vflag) [.Constr 0 [intLit 10], .Constr 1 [intLit 20]], false)
              , (vy, .Constr 0 [intLit 55], false) ]
          (.Case (.Var vx)
            [ .Lam va (.Case (.Var vy)
                [.Lam va (addIntExpr (.Var va) (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 0]))])
            , .Lam vc (.Var vc) ]))
    checkAlphaEq "raw sumCaseWalk drops sumFacts when field binder va is shadowed by Case binder"
      (SumCaseFacts.sumCaseWalk 2000 [] [] shadowedCaseField) shadowedCaseField
    compareApp "shadowed_case_field" shadowedCaseField [[intLit 0], [intLit 1]]

    -- 7. Shadowed field binder `va` clears `sumFacts` in raw `sumCaseWalk`,
    --    while `simplifySumCaseFacts` freshens via `uniqueOptimizationBinders` and remains sound!
    let shadowedFieldLam : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 10], .Constr 1 [intLit 20]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam va (addIntExpr (.Var va) (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 0])))
            , .Lam vc (.Var vc) ]))
    checkAlphaEq "raw sumCaseWalk drops sumFacts when field binder is shadowed by Lam"
      (SumCaseFacts.sumCaseWalk 2000 [] [] shadowedFieldLam) shadowedFieldLam
    compareApp "shadowed_field_lam"
      (.Lam vflag (.App (.App shadowedFieldLam (.Var vflag)) (intLit 100))) [[intLit 0], [intLit 1]]

    let shadowedFieldLet : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 10], .Constr 1 [intLit 20]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Let [(va, intLit 50, false)]
                (addIntExpr (.Var va) (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 0])))
            , .Lam vc (.Var vc) ]))
    checkAlphaEq "raw sumCaseWalk drops sumFacts when field binder is shadowed by Let"
      (SumCaseFacts.sumCaseWalk 2000 [] [] shadowedFieldLet) shadowedFieldLet
    compareApp "shadowed_field_let" shadowedFieldLet [[intLit 0], [intLit 1]]

    -- 8. `walkBinder` `.gen` guard in raw `sumCaseWalk`
    let genHi : VarId := ⟨500, .gen, "g"⟩
    let genGuardProg : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 1], .Constr 1 [intLit 2]], false)]
          (.Case (.Var vx)
            [ .Lam genHi (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 0])
            , .Lam vc (.Var vc) ]))
    checkAlphaEq "raw sumCaseWalk skips .gen binder >= base"
      (SumCaseFacts.sumCaseWalk 100 [] [] genGuardProg) genGuardProg

  test "hygiene_fix_and_idempotency" do
    -- Fix/Lam preservation + specialization inside Fix body
    let fixProg : Expr :=
      .Fix vf (.Lam vflag
        (.Case (.Var vflag)
          [ intLit 0
          , .Let [(vx, .Case (eqIntExpr (.Var vflag) (intLit 1))
              [.Constr 0 [intLit 10], .Constr 1 [intLit 2, intLit 3]], false)]
              (.Case (.Var vx)
                [ .Lam va (addIntExpr (.Var va)
                    (.Case (.Var vx) [.Lam vg0 (.Var vg0), .Lam vh0 (.Lam vh1 (intLit 0))]))
                , .Lam vb (.Lam vc
                    (addIntExpr
                      (.Case (.Var vx) [.Lam vg0 (intLit 0), .Lam vh0 (.Lam vh1 (mulIntExpr (.Var vh0) (.Var vh1)))])
                      (.App (.Var vf) (addIntExpr (.Var vflag) (intLit (-1)))))) ]) ]))
    let optFix := simplifySumCaseFacts fixProg
    -- Inner cases on vx are eliminated: only outer Case flag, Case eqInt, Case vx remain (3 cases vs 5)
    checkEq "Fix/Lam preserves Fix structure and simplifies inner cases" (countCases optFix) 3
    checkAlphaEq "idempotent on Fix/Lam program" (simplifySumCaseFacts optFix) optFix
    compareApp "fix_sum_case" fixProg [[intLit 0], [intLit 1], [intLit 2]]

    -- Non-well-scoped input handled safely and idempotently
    let dupOuter : Expr :=
      .Lam vflag
        (.Let [(vx, .Case (.Var vflag) [.Constr 0 [intLit 10], .Constr 1 [intLit 20]], false)]
          (.Case (.Var vx)
            [ .Lam va (.Lam va (addIntExpr (.Var va) (.Case (.Var vx) [.Lam vg0 (.Var vg0), intLit 0])))
            , .Lam vc (.Var vc) ]))
    let once := simplifySumCaseFacts dupOuter
    let twice := simplifySumCaseFacts once
    checkAlphaEq "idempotent after uniqueOptimizationBinders" twice once

end Test.MIR.Opt.SumCaseFacts
