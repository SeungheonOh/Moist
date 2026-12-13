import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BranchShare
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.BranchShare

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def p0 := sourceVar 950
private def p1 := sourceVar 951
private def q0 := sourceVar 952
private def q1 := sourceVar 953
private def recF := sourceVar 954
private def recG := sourceVar 955

private def addInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def subInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) lhs) rhs

private def eqInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def openLamHandler (outer : VarId) (param : VarId) (k : Int) : Expr :=
  .Lam param (addInt (.Var param) (addInt (.Var outer) (intLit k)))

private def openDelayHandler (outer : VarId) (k : Int) : Expr :=
  .Delay (addInt (.Var outer) (addInt (.Var outer) (intLit k)))

private def openFixHandler (outer : VarId) (fn param : VarId) (k : Int) : Expr :=
  .Fix fn (.Lam param
    (.Case (eqInt (.Var param) (intLit 0))
      [addInt (.Var outer) (intLit k),
       .App (.Var fn) (subInt (.Var param) (intLit 1))]))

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
  let optimized := Advanced.shareCaseBranches original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "branch-share" do
  test "shares_repeated_open_lam_branches_alpha_eq" do
    let handlerA := openLamHandler p0 q0 7
    let handlerB := openLamHandler p0 q1 7
    let other := .Lam q0 (intLit 99)
    let expr :=
      .Lam p0
        (.Case (.Constr 1 [intLit 10])
          [handlerA, other, handlerB])
    let shared := Advanced.shareCaseBranches expr
    let expected :=
      .Lam p0
        (.Let [(t1, handlerA, false)]
          (.Case (.Constr 1 [intLit 10])
            [.Var t1, other, .Var t1]))
    checkAlphaEq "open lam branches shared" shared expected
    checkTraceAndNative "open_lam_c1" (.App expr (intLit 5))
    let exprC0 :=
      .Lam p0
        (.Case (.Constr 0 [intLit 10])
          [handlerA, other, handlerB])
    checkTraceAndNative "open_lam_c0" (.App exprC0 (intLit 5))
    let exprC2 :=
      .Lam p0
        (.Case (.Constr 2 [intLit 10])
          [handlerA, other, handlerB])
    checkTraceAndNative "open_lam_c2" (.App exprC2 (intLit 5))

  test "shares_repeated_open_delay_branches" do
    let delayHandler := openDelayHandler p0 11
    let other := .Delay (intLit 3)
    let expr :=
      .Lam p0
        (.Force (.Case (.Constr 2 []) [delayHandler, delayHandler, other]))
    let shared := Advanced.shareCaseBranches expr
    let expected :=
      .Lam p0
        (.Force
          (.Let [(t1, delayHandler, false)]
            (.Case (.Constr 2 []) [.Var t1, .Var t1, other])))
    checkAlphaEq "open delay branches shared" shared expected
    checkTraceAndNative "open_delay_match" (.App expr (intLit 4))

  test "shares_repeated_open_fix_lam_branches" do
    let fixA := openFixHandler p0 recF q0 42
    let fixB := openFixHandler p0 recG q1 42
    let other := .Lam q0 (intLit 0)
    let expr :=
      .Lam p0
        (.Case (.Constr 1 [intLit 3]) [fixA, other, fixB])
    let shared := Advanced.shareCaseBranches expr
    let expected :=
      .Lam p0
        (.Let [(t1, fixA, false)]
          (.Case (.Constr 1 [intLit 3]) [.Var t1, other, .Var t1]))
    checkAlphaEq "open fix lam branches shared" shared expected
    checkTraceAndNative "open_fix_lam" (.App expr (intLit 8))

  test "shares_multiple_distinct_groups_in_one_case" do
    let lamA := openLamHandler p0 q0 1
    let lamB := openLamHandler p0 q1 1
    let delayA := openDelayHandler p0 2
    let delayB := openDelayHandler p0 2
    let distinct := openLamHandler p0 q0 99
    let expr :=
      .Lam p0
        (.Case (.Constr 0 [])
          [lamA, delayA, distinct, lamB, delayB])
    let shared := Advanced.shareCaseBranches expr
    let expected :=
      .Lam p0
        (.Let [(t1, lamA, false), (t2, delayA, false)]
          (.Case (.Constr 0 [])
            [.Var t1, .Var t2, distinct, .Var t1, .Var t2]))
    checkAlphaEq "multiple distinct shared groups" shared expected
    checkTraceAndNative "multi_group_c0" (.App expr (intLit 10))
    let exprSelectDelay :=
      .Lam p0
        (.Force (.Case (.Constr 1 [])
          [lamA, delayA, distinct, lamB, delayB]))
    checkTraceAndNative "multi_group_c1" (.App exprSelectDelay (intLit 10))

  test "shares_nested_cases_without_uid_collision" do
    let innerLam := openLamHandler p0 q0 5
    let innerCase := .Case (.Constr 0 [intLit 1]) [innerLam, innerLam]
    let outerLamA := .Lam q1 innerCase
    let outerLamB := .Lam q0 innerCase
    let expr :=
      .Lam p0
        (.Case (.Constr 0 [intLit 2]) [outerLamA, outerLamB])
    let shared := Advanced.shareCaseBranches expr
    let innerExpected :=
      .Let [(t2, innerLam, false)]
        (.Case (.Constr 0 [intLit 1]) [.Var t2, .Var t2])
    let expected :=
      .Lam p0
        (.Let [(t1, .Lam q1 innerExpected, false)]
          (.Case (.Constr 0 [intLit 2]) [.Var t1, .Var t1]))
    checkAlphaEq "nested case branches shared cleanly" shared expected
    check "output wellScoped" (wellScoped shared)
    checkTraceAndNative "nested_cases" (.App expr (intLit 6))

  test "guards_small_and_single_branches" do
    let smallLam := .Lam q0 (addInt (.Var q0) (.Var p0))
    check "smallLam size < 8" (exprSize smallLam < 8)
    let smallDelay := .Delay (addInt (.Var p0) (intLit 1))
    check "smallDelay size < 8" (exprSize smallDelay < 8)
    let bigSingle := openLamHandler p0 q0 17
    check "bigSingle size >= 8" (exprSize bigSingle >= 8)
    let expr :=
      .Lam p0
        (.Case (.Constr 0 [intLit 1])
          [smallLam, smallLam, smallDelay, smallDelay, bigSingle])
    let shared := Advanced.shareCaseBranches expr
    checkAlphaEq "small and single branches untouched" shared expr
    checkTraceAndNative "guards_small_single" (.App expr (intLit 3))

  test "guards_non_value_branches" do
    let bigCase := .Case (.Var p0) [addInt (.Var p0) (intLit 1), addInt (.Var p0) (intLit 2)]
    let bigApp := addInt (addInt (.Var p0) (intLit 1)) (addInt (.Var p0) (intLit 2))
    check "bigCase size >= 8" (exprSize bigCase >= 8)
    check "bigApp size >= 8" (exprSize bigApp >= 8)
    let expr :=
      .Lam p0
        (.Case (.Constr 0 [])
          [bigCase, bigCase, bigApp, bigApp, .Error, .Error])
    let shared := Advanced.shareCaseBranches expr
    checkAlphaEq "non-value branches untouched" shared expr
    checkTraceAndNative "guards_non_values" (.App expr (intLit 7))

  test "preserves_scrutinee_traces_and_errors" do
    let lamA := openLamHandler p0 q0 3
    let lamB := openLamHandler p0 q1 3
    let errorScrut :=
      .Lam p0
        (.Case (traced "scrut-err" .Error) [lamA, lamB])
    checkTraceAndNative "scrut_error_trace" (.App errorScrut (intLit 9))

    let tracedScrut :=
      .Lam p0
        (.Case
          (traced "scrut-ok" (.Constr 1 [traced "field" (intLit 2)]))
          [.Lam q0 (traced "branch-hit" (addInt (.Var q0) (addInt (.Var p0) (intLit 3)))),
           .Lam q1 (traced "branch-hit" (addInt (.Var q1) (addInt (.Var p0) (intLit 3))))])
    let shared := Advanced.shareCaseBranches tracedScrut
    check "traced branch is shared" (shared != tracedScrut)
    checkTraceAndNative "scrut_success_trace" (.App tracedScrut (intLit 9))

    let nonUnique :=
      .Lam p0
        (.Case (.Constr 0 [intLit 4])
          [openLamHandler p0 p0 10, openLamHandler p0 p1 10])
    checkTraceAndNative "shadowed_binders_unique_guard" (.App nonUnique (intLit 5))

end Test.MIR.Opt.BranchShare
