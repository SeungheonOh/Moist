import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ThunkBranchShare
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.ThunkBranchShare

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def p0 := sourceVar 960
private def p1 := sourceVar 961
private def q0 := sourceVar 962
private def q1 := sourceVar 963
private def recF := sourceVar 964

private def addInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def subInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) lhs) rhs

private def eqInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def fstPair (e : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .FstPair))) e

private def sndPair (e : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .SndPair))) e

private def headList (e : Expr) : Expr :=
  .App (.Force (.Builtin .HeadList)) e

private def unConstrTag (d : Expr) : Expr :=
  fstPair (.App (.Builtin .UnConstrData) d)

private def unConstrFirstInt (d : Expr) : Expr :=
  .App (.Builtin .UnIData) (headList (sndPair (.App (.Builtin .UnConstrData) d)))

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

private def checkTraceAndNative (label : String) (original : Expr)
    (minSize : Nat := 16) : IO Unit := do
  let optimized := Advanced.shareThunkBranches minSize original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "thunk-branch-share" do
  test "shares_certifying_style_repeated_case_branches" do
    -- Simulates Certifying: Deleg (tag 1) and RegDeleg (tag 2) share an identical
    -- effectful Case (unConstrData ...) body while tag 0 does something else.
    let sharedCaseBranch :=
      .Case (unConstrTag (.Var p1))
        [traced "cert-0" (addInt (unConstrFirstInt (.Var p1)) (intLit 100)),
         traced "cert-1" (addInt (unConstrFirstInt (.Var p1)) (intLit 200))]
    check "sharedCaseBranch size >= 16" (exprSize sharedCaseBranch >= 16)
    let distinctBranch := traced "other-cert" (intLit 7)
    let expr :=
      .Lam p0
        (.Lam p1
          (.Case (unConstrTag (.Var p0))
            [distinctBranch, sharedCaseBranch, sharedCaseBranch]))
    let shared := Advanced.shareThunkBranches 16 expr
    let expected :=
      .Lam p0
        (.Lam p1
          (.Let [(t1, .Delay sharedCaseBranch, false)]
            (.Case (unConstrTag (.Var p0))
              [distinctBranch, .Force (.Var t1), .Force (.Var t1)])))
    checkAlphaEq "certifying style case branches shared as thunk" shared expected
    -- Tag 0: shared branch must NOT execute or trace
    checkTraceAndNative "certifying_tag0"
      (.App (.App expr (dataLit (.Constr 0 []))) (dataLit (.Constr 0 [.I 5])))
    -- Tag 1 (Deleg): shared branch executes inner tag 1
    checkTraceAndNative "certifying_tag1"
      (.App (.App expr (dataLit (.Constr 1 []))) (dataLit (.Constr 1 [.I 9])))
    -- Tag 2 (RegDeleg): shared branch executes inner tag 0
    checkTraceAndNative "certifying_tag2"
      (.App (.App expr (dataLit (.Constr 2 []))) (dataLit (.Constr 0 [.I 12])))
    -- Invalid inner data: error is preserved lazily only on tags 1 and 2
    checkTraceAndNative "certifying_tag0_bad_p1"
      (.App (.App expr (dataLit (.Constr 0 []))) (dataLit (.I 99)))
    checkTraceAndNative "certifying_tag1_bad_p1"
      (.App (.App expr (dataLit (.Constr 1 []))) (dataLit (.I 99)))

  test "shares_repeated_traced_error_branches_lazily" do
    -- Explicit Trace "hi" Error (small minSize) and padded Trace "hi" Error (default minSize)
    let smallTracedError := traced "hi" .Error
    let smallExpr :=
      .Lam p0
        (.Case (.Var p0)
          [traced "ok-branch" (intLit 42), smallTracedError, smallTracedError])
    let smallShared := Advanced.shareThunkBranches 6 smallExpr
    let smallExpected :=
      .Lam p0
        (.Let [(t1, .Delay smallTracedError, false)]
          (.Case (.Var p0)
            [traced "ok-branch" (intLit 42), .Force (.Var t1), .Force (.Var t1)]))
    checkAlphaEq "small Trace hi Error shared with minSize=6" smallShared smallExpected
    -- Selecting tag 0 succeeds without emitting "hi" or failing
    checkTraceAndNative "small_traced_err_tag0" (.App smallExpr (intLit 0)) 6
    checkEq "small_traced_err_tag0_msgs"
      (← Soundness.tracedObservation (.App smallShared (intLit 0))).2 ["ok-branch"]
    -- Selecting tag 1 or 2 emits "hi" and fails identically
    checkTraceAndNative "small_traced_err_tag1" (.App smallExpr (intLit 1)) 6
    checkTraceAndNative "small_traced_err_tag2" (.App smallExpr (intLit 2)) 6

    -- Default minSize = 16: effectful tracing + erroring branch
    let bigTracedError :=
      .Case (eqInt (.Var p0) (intLit 0))
        [traced "hi" .Error,
         traced "hi" (addInt (addInt (.Var p0) (intLit 1)) .Error)]
    check "bigTracedError size >= 16" (exprSize bigTracedError >= 16)
    let bigExpr :=
      .Lam p0
        (.Case (.Var p0)
          [traced "safe" (intLit 11), bigTracedError, bigTracedError])
    let bigShared := Advanced.shareThunkBranches 16 bigExpr
    let bigExpected :=
      .Lam p0
        (.Let [(t1, .Delay bigTracedError, false)]
          (.Case (.Var p0)
            [traced "safe" (intLit 11), .Force (.Var t1), .Force (.Var t1)]))
    checkAlphaEq "big traced Error branch shared at default minSize" bigShared bigExpected
    checkTraceAndNative "big_traced_err_tag0" (.App bigExpr (intLit 0))
    checkTraceAndNative "big_traced_err_tag1" (.App bigExpr (intLit 1))
    checkTraceAndNative "big_traced_err_tag2" (.App bigExpr (intLit 2))

  test "shares_multiple_distinct_groups_in_one_case" do
    let groupA :=
      addInt
        (addInt (addInt (.Var p0) (intLit 1)) (addInt (.Var p0) (intLit 2)))
        (addInt (.Var p0) (intLit 3))
    let groupB :=
      traced "group-b"
        (addInt (addInt (.Var p0) (intLit 10)) (addInt (.Var p0) (intLit 20)))
    let uniqueBranch := traced "unique" (intLit 55)
    check "groupA size >= 16" (exprSize groupA >= 16)
    check "groupB size >= 16" (exprSize groupB >= 16)
    let expr :=
      .Lam p0
        (.Case (.Var p0)
          [groupA, groupB, uniqueBranch, groupA, groupB])
    let shared := Advanced.shareThunkBranches 16 expr
    let expected :=
      .Lam p0
        (.Let [(t1, .Delay groupA, false), (t2, .Delay groupB, false)]
          (.Case (.Var p0)
            [.Force (.Var t1), .Force (.Var t2), uniqueBranch,
             .Force (.Var t1), .Force (.Var t2)]))
    checkAlphaEq "multiple distinct thunk groups shared" shared expected
    for tag in [0, 1, 2, 3, 4] do
      checkTraceAndNative s!"multi_group_tag{tag}" (.App expr (intLit tag))

  test "shares_nested_cases_and_alpha_eq_let_branches" do
    let mkAlphaBranch (v : VarId) :=
      .Let [(v, addInt (.Var p0) (intLit 4), false)]
        (addInt (addInt (.Var v) (intLit 5)) (addInt (.Var v) (intLit 6)))
    let branchA := mkAlphaBranch q0
    let branchB := mkAlphaBranch q1
    check "branchA size >= 16" (exprSize branchA >= 16)
    let innerCase := .Case (.Var p0) [branchA, branchB]
    let outerExpr :=
      .Lam p0
        (.Case (.Constr 0 [intLit 1])
          [innerCase, innerCase])
    let shared := Advanced.shareThunkBranches 16 outerExpr
    let innerExpected :=
      .Let [(t2, .Delay branchA, false)]
        (.Case (.Var p0) [.Force (.Var t2), .Force (.Var t2)])
    let expected :=
      .Lam p0
        (.Let [(t1, .Delay innerExpected, false)]
          (.Case (.Constr 0 [intLit 1]) [.Force (.Var t1), .Force (.Var t1)]))
    checkAlphaEq "nested case thunk sharing" shared expected
    check "nested output wellScoped" (wellScoped shared)
    checkTraceAndNative "nested_thunk_tag0" (.App outerExpr (intLit 0))
    checkTraceAndNative "nested_thunk_tag1" (.App outerExpr (intLit 1))

  test "guards_small_single_values_atoms_and_error" do
    -- Below minSize (size < 16)
    let smallApp := addInt (addInt (.Var p0) (intLit 1)) (intLit 2)
    check "smallApp size < 16" (exprSize smallApp < 16)
    -- Single occurrence above minSize
    let bigSingle :=
      addInt
        (addInt (addInt (.Var p0) (intLit 1)) (addInt (.Var p0) (intLit 2)))
        (addInt (.Var p0) (intLit 9))
    check "bigSingle size >= 16" (exprSize bigSingle >= 16)
    -- Pure values above minSize (handled by BranchShare, must stay untouched)
    let bigLam :=
      .Lam q0
        (addInt
          (addInt (addInt (.Var q0) (.Var p0)) (addInt (.Var p0) (intLit 1)))
          (addInt (.Var q0) (intLit 2)))
    let bigDelay :=
      .Delay
        (addInt
          (addInt (addInt (.Var p0) (intLit 1)) (addInt (.Var p0) (intLit 2)))
          (addInt (.Var p0) (intLit 3)))
    let bigFix :=
      .Fix recF
        (.Lam q0
          (.Case (eqInt (.Var q0) (intLit 0))
            [addInt (.Var p0) (intLit 1),
             .App (.Var recF) (subInt (.Var q0) (intLit 1))]))
    check "bigLam size >= 16" (exprSize bigLam >= 16)
    check "bigDelay size >= 16" (exprSize bigDelay >= 16)
    check "bigFix size >= 16" (exprSize bigFix >= 16)

    let expr :=
      .Lam p0
        (.Case (.Constr 0 [])
          [smallApp, smallApp, bigSingle, bigLam, bigLam, bigDelay, bigDelay, bigFix, bigFix])
    let shared := Advanced.shareThunkBranches 16 expr
    checkAlphaEq "small, single, and value branches untouched" shared expr
    checkTraceAndNative "guards_small_single_values" (.App expr (intLit 3))

    -- Atoms and Error untouched even when minSize = 1
    let atomErrorExpr :=
      .Lam p0
        (.Case (.Constr 0 [])
          [.Var p0, .Var p0, intLit 7, intLit 7, .Builtin .AddInteger, .Builtin .AddInteger, .Error, .Error])
    let atomErrorShared := Advanced.shareThunkBranches 1 atomErrorExpr
    checkAlphaEq "atoms and Error untouched even with minSize=1" atomErrorShared atomErrorExpr

  test "preserves_scrutinee_errors_traces_and_shadowed_binders" do
    let bigBranch :=
      traced "branch-eval"
        (addInt (addInt (.Var p0) (intLit 1)) (addInt (.Var p0) (intLit 2)))
    check "bigBranch size >= 16" (exprSize bigBranch >= 16)

    -- Scrutinee error + trace must run before any branch and must not be duplicated
    let errorScrut :=
      .Lam p0
        (.Case (traced "scrut-err" .Error) [bigBranch, bigBranch])
    let sharedErrScrut := Advanced.shareThunkBranches 16 errorScrut
    check "scrut-err case still shares branches" (sharedErrScrut != errorScrut)
    checkTraceAndNative "scrut_error_trace" (.App errorScrut (intLit 9))

    -- Scrutinee trace followed by shared branch trace
    let tracedScrut :=
      .Lam p0
        (.Case (traced "scrut-ok" (.Constr 1 [traced "field" (intLit 2)]))
          [bigBranch, bigBranch])
    checkTraceAndNative "scrut_success_trace" (.App tracedScrut (intLit 9))

    -- Non-well-scoped shadowed binders are freshened safely via uniqueOptimizationBinders
    let shadowed :=
      .Lam p0
        (.Case (.Constr 0 [intLit 4])
          [.Let [(p0, addInt (.Var p0) (intLit 1), false)]
            (addInt (addInt (.Var p0) (intLit 2)) (addInt (.Var p0) (intLit 3))),
           .Let [(p0, addInt (.Var p0) (intLit 1), false)]
            (addInt (addInt (.Var p0) (intLit 2)) (addInt (.Var p0) (intLit 3)))])
    let sharedShadowed := Advanced.shareThunkBranches 16 shadowed
    check "shadowed output wellScoped" (wellScoped sharedShadowed)
    checkTraceAndNative "shadowed_binders" (.App shadowed (intLit 5))

end Test.MIR.Opt.ThunkBranchShare
