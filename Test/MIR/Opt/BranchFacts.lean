import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BranchFacts
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.BranchFacts

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def p0 := sourceVar 910
private def p1 := sourceVar 911
private def p2 := sourceVar 912
private def bVar := sourceVar 913
private def cVar := sourceVar 914
private def xVar := sourceVar 915
private def yVar := sourceVar 916
private def kVar := sourceVar 917
private def uVar := sourceVar 918
private def vVar := sourceVar 919

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def eqInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def addInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def unIData (d : Expr) : Expr :=
  .App (.Builtin .UnIData) d

/-- Build a large expression (>12 nodes) without foldable constant pairs so `smallAlternative` is `false`. -/
private def largeBranch (tag : Int) (arg : Expr) : Expr :=
  addInt (addInt (addInt (intLit tag) arg) (addInt arg (intLit 3)))
    (addInt (addInt arg (intLit 5)) (addInt arg (intLit 7)))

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
  let optimized := Advanced.branchFacts original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "branch-facts" do
  test "family1_non_duplicating_bool_case_inversion_and_const" do
    let bigF := largeBranch 100 (.Var p0)
    let bigT := largeBranch 200 (.Var p0)
    let knownBoolScrut := eqInt (.Var p0) (intLit 0)

    -- [false, true] eliminates outer Case without duplicating big branches
    let idExpr :=
      .Lam p0 (.Case (.Case knownBoolScrut [boolLit false, boolLit true]) [bigF, bigT])
    checkAlphaEq "bool table [false, true]"
      (Advanced.branchFacts idExpr)
      (.Lam p0 (.Case knownBoolScrut [bigF, bigT]))

    -- [true, false] flips outer Case branches without size guard
    let invExpr :=
      .Lam p0 (.Case (.Case knownBoolScrut [boolLit true, boolLit false]) [bigF, bigT])
    checkAlphaEq "bool table [true, false]"
      (Advanced.branchFacts invExpr)
      (.Lam p0 (.Case knownBoolScrut [bigT, bigF]))

    -- [true, true] with total & trace-free known boolean drops scrutinee
    let constDropTrue :=
      .Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 0), false)]
        (.Case (.Case (eqInt (.Var xVar) (intLit 5)) [boolLit true, boolLit true])
          [bigF, bigT]))
    let constDropExpected :=
      .Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 0), false)] bigT)
    checkAlphaEq "bool table [true, true] pure drops scrutinee"
      (Advanced.branchFacts constDropTrue) constDropExpected

    -- [false, false] with non-total known boolean retains evaluation in a Let
    let impureKnownBool := eqInt (.Var p0) (.Var p1)
    let constRetain :=
      .Lam p0 (.Lam p1
        (.Case (.Case impureKnownBool [boolLit false, boolLit false]) [intLit 10, intLit 20]))
    let retainedOut := Advanced.branchFacts constRetain
    let isLetRetained := match retainedOut with
      | .Lam _ (.Lam _ (.Let [(_, rhs, false)] (.Lit (.Integer 10, _)))) =>
        rhs == impureKnownBool
      | _ => false
    checkEq "bool table [false, false] non-total retains Let" isLetRetained true

  test "family2_asymmetric_bool_case_of_case" do
    let bigT := largeBranch 10 (.Var p0)
    let bigF := largeBranch 20 (.Var p0)
    let smallF := .Var p1
    let smallT := .Error
    let scrutC := eqInt (.Var p0) (intLit 0)
    let scrutB := eqInt (.Var p0) (intLit 1)

    -- [false, b] with small altF and huge altT
    let asym1 := .Lam p0 (.Lam p1 (.Case (.Case scrutC [boolLit false, scrutB]) [smallF, bigT]))
    checkAlphaEq "asym [false, b]"
      (Advanced.branchFacts asym1)
      (.Lam p0 (.Lam p1 (.Case scrutC [smallF, .Case scrutB [smallF, bigT]])))

    -- [b, true] with small altT and huge altF
    let asym2 := .Lam p0 (.Case (.Case scrutC [scrutB, boolLit true]) [bigF, smallT])
    checkAlphaEq "asym [b, true]"
      (Advanced.branchFacts asym2)
      (.Lam p0 (.Case scrutC [.Case scrutB [bigF, smallT], smallT]))

    -- [b, false] with small altF and huge altT
    let asym3 := .Lam p0 (.Lam p1 (.Case (.Case scrutC [scrutB, boolLit false]) [smallF, bigT]))
    checkAlphaEq "asym [b, false]"
      (Advanced.branchFacts asym3)
      (.Lam p0 (.Lam p1 (.Case scrutC [.Case scrutB [smallF, bigT], smallF])))

    -- [true, b] with small altT and huge altF
    let asym4 := .Lam p0 (.Case (.Case scrutC [boolLit true, scrutB]) [bigF, smallT])
    checkAlphaEq "asym [true, b]"
      (Advanced.branchFacts asym4)
      (.Lam p0 (.Case scrutC [smallT, .Case scrutB [bigF, smallT]]))

  test "family3_integer_and_equality_branch_fact_propagation" do
    -- Case (.Var x) alts with knownInteger x propagates (x -> k) into alts[k]
    let intCase :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (.Var xVar)
          [ addInt (.Var xVar) (intLit 10)
          , .Case (.Var xVar) [intLit 100, intLit 200, intLit 300]
          , eqInt (.Var xVar) (intLit 2) ]))
    let intCaseExpected :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (.Var xVar)
          [ intLit 10
          , intLit 200
          , boolLit true ]))
    checkAlphaEq "int case branch fact propagation"
      (Advanced.branchFacts intCase) intCaseExpected

    -- Case (EqualsInteger (.Var x) (.Lit k)) [neqAlt, eqAlt] propagates (x -> k) into eqAlt
    let eqCase1 :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (eqInt (.Var xVar) (intLit 7))
          [ addInt (.Var xVar) (intLit 1)
          , addInt (.Var xVar) (intLit 5) ]))
    let eqCase1Expected :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (eqInt (.Var xVar) (intLit 7))
          [ addInt (.Var xVar) (intLit 1)
          , intLit 12 ]))
    checkAlphaEq "eqInt branch fact propagation (var, lit)"
      (Advanced.branchFacts eqCase1) eqCase1Expected

    -- Symmetric argument order (EqualsInteger (.Lit k) (.Var x))
    let eqCase2 :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (eqInt (intLit 9) (.Var xVar))
          [ .Var xVar
          , addInt (.Var xVar) (intLit 1) ]))
    let eqCase2Expected :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (eqInt (intLit 9) (.Var xVar))
          [ .Var xVar
          , intLit 10 ]))
    checkAlphaEq "eqInt branch fact propagation (lit, var)"
      (Advanced.branchFacts eqCase2) eqCase2Expected

  test "family4_fieldless_force_and_app" do
    -- Force (Case s alts) with Delay and Error under knownInteger
    let forceInt :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Force (.Case (.Var xVar) [.Delay (intLit 10), .Error, .Delay (intLit 30)])))
    checkAlphaEq "fieldless Force (Case int [Delay, Error, Delay])"
      (Advanced.branchFacts forceInt)
      (.Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (.Var xVar) [intLit 10, .Error, intLit 30])))

    -- Force (Case s alts) under knownBoolean
    let forceBool :=
      .Lam p0 (.Force (.Case (eqInt (.Var p0) (intLit 0))
        [.Delay (intLit 1), .Delay (intLit 2)]))
    checkAlphaEq "fieldless Force (Case bool [Delay, Delay])"
      (Advanced.branchFacts forceBool)
      (.Lam p0 (.Case (eqInt (.Var p0) (intLit 0)) [intLit 1, intLit 2]))

    -- App (Case s alts) (.Var y) under knownBoolean / knownInteger
    let appCase :=
      .Lam p0 (.Lam yVar
        (.App (.Case (eqInt (.Var p0) (intLit 0))
          [.Lam bVar (addInt (.Var bVar) (intLit 1)), .Error])
          (.Var yVar)))
    checkAlphaEq "fieldless App (Case bool [Lam, Error]) (Var y)"
      (Advanced.branchFacts appCase)
      (.Lam p0 (.Lam yVar
        (.Case (eqInt (.Var p0) (intLit 0))
          [.App (.Lam bVar (addInt (.Var bVar) (intLit 1))) (.Var yVar), .Error])))

  test "negative_and_guard_cases" do
    let bigF := largeBranch 100 (.Var uVar)
    let bigT := largeBranch 200 (.Var uVar)

    -- Unknown scrutinee NOT treated as fieldless for Force / App / Case-of-Case
    let unknownForce :=
      .Lam uVar (.Force (.Case (.Var uVar) [.Delay (intLit 1), .Delay (intLit 2)]))
    checkAlphaEq "unknown scrutinee Force (Case) unchanged"
      (Advanced.branchFacts unknownForce) unknownForce

    let unknownApp :=
      .Lam uVar (.Lam yVar
        (.App (.Case (.Var uVar) [.Lam bVar (.Var bVar), .Lam cVar (intLit 2)]) (.Var yVar)))
    checkAlphaEq "unknown scrutinee App (Case) unchanged"
      (Advanced.branchFacts unknownApp) unknownApp

    let unknownBoolTable :=
      .Lam uVar (.Case (.Case (.Var uVar) [boolLit true, boolLit false]) [bigF, bigT])
    checkAlphaEq "unknown scrutinee Bool table unchanged"
      (Advanced.branchFacts unknownBoolTable) unknownBoolTable

    -- Unknown var equality does not propagate without knownInteger
    let unknownEq :=
      .Lam uVar (.Case (eqInt (.Var uVar) (intLit 5))
        [intLit 0, addInt (.Var uVar) (intLit 1)])
    checkAlphaEq "unknown var EqualsInteger does not propagate"
      (Advanced.branchFacts unknownEq) unknownEq

    -- Constructor scrutinee NOT treated as fieldless
    let constrForce :=
      .Lam uVar (.Force (.Case (.Constr 0 [.Var uVar]) [.Delay (intLit 1)]))
    checkAlphaEq "constructor scrutinee Force (Case) unchanged"
      (Advanced.branchFacts constrForce) constrForce

    let constrApp :=
      .Lam uVar (.Lam yVar (.App (.Case (.Constr 0 [.Var uVar]) [.Lam bVar (.Var bVar)]) (.Var yVar)))
    checkAlphaEq "constructor scrutinee App (Case) unchanged"
      (Advanced.branchFacts constrApp) constrApp

    -- All-Error alternatives NOT rewritten by Force / App
    let allErrForce :=
      .Lam p0 (.Force (.Case (eqInt (.Var p0) (intLit 0)) [.Error, .Error]))
    checkAlphaEq "all-Error Force (Case) unchanged"
      (Advanced.branchFacts allErrForce) allErrForce

    let allErrApp :=
      .Lam p0 (.Lam yVar (.App (.Case (eqInt (.Var p0) (intLit 0)) [.Error, .Error]) (.Var yVar)))
    checkAlphaEq "all-Error App (Case) unchanged"
      (Advanced.branchFacts allErrApp) allErrApp

    -- Asymmetric Case-of-Case when duplicated branch is huge stays unchanged
    let largeDupAsym :=
      .Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 0))
        [boolLit false, eqInt (.Var p0) (intLit 1)]) [bigF, bigT])
    checkAlphaEq "huge altF not duplicated in asym case-of-case"
      (Advanced.branchFacts largeDupAsym) largeDupAsym

    -- Shadowed inner binder does not pick up outer branch fact `xVar -> 1`
    let shadowedFact :=
      .Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (.Var xVar)
          [ addInt (.Var xVar) (intLit 10)
          , .Lam xVar (addInt (.Var xVar) (intLit 5)) ]))
    checkAlphaEq "shadowed binder does not inherit outer integer branch fact"
      (Advanced.branchFacts shadowedFact)
      (.Lam p0 (.Let [(xVar, unIData (.Var p0), false)]
        (.Case (.Var xVar)
          [ intLit 10
          , .Lam yVar (addInt (.Var yVar) (intLit 5)) ])))

    -- Free-vs-bound name collision is safely freshened and remains wellScoped
    let freeVsBound :=
      .App (.Var uVar)
        (.Lam uVar (.Force (.Case (eqInt (.Var uVar) (intLit 0)) [.Delay (intLit 1), .Delay (intLit 2)])))
    let freeVsBoundOpt := Advanced.branchFacts freeVsBound
    checkEq "free-vs-bound collision yields wellScoped result"
      (wellScoped freeVsBoundOpt) true
    checkAlphaEq "free-vs-bound collision preserves free outer var"
      freeVsBoundOpt
      (.App (.Var uVar)
        (.Lam yVar (.Case (eqInt (.Var yVar) (intLit 0)) [intLit 1, intLit 2])))

  test "traced_observation_and_native_eval_equivalence" do
    let bigF := largeBranch 10 (.Var p0)
    let bigT := largeBranch 20 (.Var p0)

    let closedCases : List (String × Expr) :=
      [ ("bool inversion true",
          .App (.Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 3)) [boolLit true, boolLit false])
            [traced "f" (intLit 1), traced "t" (intLit 2)])) (intLit 3))
      , ("bool inversion false",
          .App (.Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 3)) [boolLit true, boolLit false])
            [traced "f" (intLit 1), traced "t" (intLit 2)])) (intLit 4))
      , ("bool constant non-total retains side effects",
          .App (.App (.Lam p0 (.Lam p1
            (.Case (.Case (eqInt (.Var p0) (.Var p1)) [boolLit true, boolLit true])
              [traced "f" (intLit 1), traced "t" (intLit 2)])))
            (intLit 5)) (intLit 5))
      , ("bool constant pure drops scrutinee",
          .App (.Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 1), false)]
            (.Case (.Case (eqInt (.Var xVar) (intLit 4)) [boolLit false, boolLit false])
              [traced "f" (intLit 11), traced "t" (intLit 22)]))) (intLit 3))
      , ("asym false left",
          .App (.Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 0))
            [boolLit false, eqInt (.Var p0) (intLit 1)]) [boolLit false, bigT])) (intLit 1))
      , ("asym true right",
          .App (.Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 0))
            [eqInt (.Var p0) (intLit 1), boolLit true]) [bigF, boolLit true])) (intLit 1))
      , ("asym false right",
          .App (.Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 0))
            [eqInt (.Var p0) (intLit 1), boolLit false]) [boolLit false, bigT])) (intLit 0))
      , ("asym true left",
          .App (.Lam p0 (.Case (.Case (eqInt (.Var p0) (intLit 0))
            [boolLit true, eqInt (.Var p0) (intLit 1)]) [bigF, boolLit true])) (intLit 0))
      , ("int case branch propagation k=1",
          .App (.Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 0), false)]
            (.Case (.Var xVar)
              [ addInt (.Var xVar) (intLit 10)
              , traced "one" (addInt (.Var xVar) (intLit 20))
              , addInt (.Var xVar) (intLit 30) ]))) (intLit 1))
      , ("eqInt branch propagation equal",
          .App (.Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 0), false)]
            (.Case (eqInt (.Var xVar) (intLit 5))
              [ traced "neq" (.Var xVar)
              , traced "eq" (addInt (.Var xVar) (intLit 10)) ]))) (intLit 5))
      , ("eqInt branch propagation not equal",
          .App (.Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 0), false)]
            (.Case (eqInt (.Var xVar) (intLit 5))
              [ traced "neq" (.Var xVar)
              , traced "eq" (addInt (.Var xVar) (intLit 10)) ]))) (intLit 6))
      , ("fieldless Force Case with Error arm ok",
          .App (.Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 0), false)]
            (.Force (.Case (.Var xVar)
              [.Delay (traced "d0" (intLit 7)), .Error, .Delay (traced "d2" (intLit 9))]))))
            (intLit 2))
      , ("fieldless Force Case with Error arm failing",
          .App (.Lam p0 (.Let [(xVar, addInt (.Var p0) (intLit 0), false)]
            (.Force (.Case (.Var xVar)
              [.Delay (traced "d0" (intLit 7)), .Error, .Delay (traced "d2" (intLit 9))]))))
            (intLit 1))
      , ("fieldless App Case var",
          .App (.App (.Lam p0 (.Lam yVar
            (.App (.Case (eqInt (.Var p0) (intLit 0))
              [.Lam bVar (traced "f" (addInt (.Var bVar) (intLit 1)))
              , .Lam cVar (traced "t" (addInt (.Var cVar) (intLit 2)))])
              (.Var yVar)))) (intLit 0)) (intLit 40))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

end Test.MIR.Opt.BranchFacts
