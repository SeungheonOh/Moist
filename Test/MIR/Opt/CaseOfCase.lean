import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.CaseOfCase
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.CaseOfCase

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def add (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def sub (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) lhs) rhs

private def eqInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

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
  let origTrace ← Soundness.tracedObservation original
  let origTerm ← requireTerm (lowerExpr original)
  let origNative ← observeNative origTerm
  for (name, candidate) in [
      ("core", Advanced.caseOfCaseCore original),
      ("full", Advanced.caseOfCase original)] do
    let optTrace ← Soundness.tracedObservation candidate
    checkEq s!"{label}/{name}/trace" optTrace origTrace
    let optTerm ← requireTerm (lowerExpr candidate)
    let optNative ← observeNative optTerm
    checkEq s!"{label}/{name}/native" optNative origNative

def tests : TestTree := suite "case-of-case" do
  test "positive_maybe_either_sop_record_rewrites" do
    -- Maybe scrutinee: Just x = Constr 0 [x], Nothing = Constr 1 []
    let maybeExpr := Expr.Let
      [(v, .Case (eqInt (.Var a) (intLit 0)) [.Constr 1 [], .Constr 0 [.Var a]], false)]
      (.Case (.Case (.Var v) [.Lam x (.Constr 0 [.Var x]), .Constr 1 []]) [.Var z, .Error])
    let maybeExpected := Expr.Let
      [(v, .Case (eqInt (.Var a) (intLit 0)) [.Constr 1 [], .Constr 0 [.Var a]], false)]
      (.Case (.Var v)
        [.Lam x (.Case (.Constr 0 [.Var x]) [.Var z, .Error]),
         .Error])
    checkAlphaEq "Maybe case-of-case" (Advanced.caseOfCase maybeExpr) maybeExpected

    -- Either scrutinee: Left x = Constr 0 [x], Right y = Constr 1 [y]
    let eitherExpr := Expr.Let
      [(v, .Case (eqInt (.Var a) (intLit 0))
             [.Constr 1 [intLit 42], .Constr 0 [.Var a]], false)]
      (.Case (.Case (.Var v)
               [.Lam x (.Constr 0 [add (.Var x) (intLit 1)]),
                .Lam y (.Constr 1 [sub (.Var y) (intLit 2)])])
             [boolLit false, boolLit true])
    let eitherExpected := Expr.Let
      [(v, .Case (eqInt (.Var a) (intLit 0))
             [.Constr 1 [intLit 42], .Constr 0 [.Var a]], false)]
      (.Case (.Var v)
        [.Lam x (.Case (.Constr 0 [add (.Var x) (intLit 1)]) [boolLit false, boolLit true]),
         .Lam y (.Case (.Constr 1 [sub (.Var y) (intLit 2)]) [boolLit false, boolLit true])])
    checkAlphaEq "Either case-of-case" (Advanced.caseOfCase eitherExpr) eitherExpected

    -- SOP record scrutinee with single inner alternative and large outerAlts
    let largeOuter := [Expr.Lam c (add (.Var c) (intLit 10)), .Error]
    let sopExpr := Expr.Let
      [(v, .Constr 0 [.Var a, .Var b], false)]
      (.Case (.Case (.Var v) [.Lam x (.Lam y (.Constr 0 [add (.Var x) (.Var y)]))]) largeOuter)
    let sopExpected := Expr.Let
      [(v, .Constr 0 [.Var a, .Var b], false)]
      (.Case (.Var v)
        [.Lam x (.Lam y (.Case (.Constr 0 [add (.Var x) (.Var y)]) largeOuter))])
    checkAlphaEq "SOP record case-of-case" (Advanced.caseOfCase sopExpr) sopExpected

  test "positive_knownList_constructorPair_bool_int_and_single_non_error" do
    -- knownList via UnListData
    let listExpr := Expr.Let
      [(v, .App (.Builtin .UnListData) (.Var d), false)]
      (.Case (.Case (.Var v)
               [.Lam x (.Lam y (eqInt (.Var x) (intLit 1))), boolLit false])
             [boolLit false, boolLit true])
    let listExpected := Expr.Let
      [(v, .App (.Builtin .UnListData) (.Var d), false)]
      (.Case (.Var v)
        [.Lam x (.Lam y (.Case (eqInt (.Var x) (intLit 1)) [boolLit false, boolLit true])),
         boolLit false])
    checkAlphaEq "knownList case-of-case" (Advanced.caseOfCase listExpr) listExpected

    -- constructorPair via UnConstrData
    let pairExpr := Expr.Let
      [(v, .App (.Builtin .UnConstrData) (.Var d), false)]
      (.Case (.Case (.Var v) [.Lam x (.Lam y (eqInt (.Var x) (intLit 0)))])
             [boolLit false, boolLit true])
    let pairExpected := Expr.Let
      [(v, .App (.Builtin .UnConstrData) (.Var d), false)]
      (.Case (.Var v)
        [.Lam x (.Lam y (.Case (eqInt (.Var x) (intLit 0)) [boolLit false, boolLit true]))])
    checkAlphaEq "constructorPair case-of-case" (Advanced.caseOfCase pairExpr) pairExpected

    -- Single non-Error inner alt with large outerAlts on Maybe
    let largeOuter := [Expr.Lam c (add (.Var c) (intLit 100)), Expr.Lam w (sub (.Var w) (intLit 1))]
    let singleNonErrExpr := Expr.Let
      [(v, .Case (eqInt (.Var a) (intLit 0)) [.Constr 1 [], .Constr 0 [.Var a]], false)]
      (.Case (.Case (.Var v) [.Lam x (.Constr 0 [.Var x]), .Error]) largeOuter)
    let singleNonErrExpected := Expr.Let
      [(v, .Case (eqInt (.Var a) (intLit 0)) [.Constr 1 [], .Constr 0 [.Var a]], false)]
      (.Case (.Var v)
        [.Lam x (.Case (.Constr 0 [.Var x]) largeOuter), .Error])
    checkAlphaEq "single non-error inner alt with large outerAlts"
      (Advanced.caseOfCase singleNonErrExpr) singleNonErrExpected

    -- knownBoolean and knownInteger
    let boolExpr := Expr.Case (.Case (eqInt (.Var a) (intLit 0)) [boolLit true, .Error])
      [intLit 10, intLit 20]
    let boolExpected := Expr.Case (eqInt (.Var a) (intLit 0))
      [intLit 20, .Error]
    checkAlphaEq "knownBoolean single non-error" (Advanced.caseOfCase boolExpr) boolExpected

    let intExpr := Expr.Case (.Case (add (.Var a) (intLit 1)) [boolLit false, boolLit true])
      [.Var z, .Error]
    let intExpected := Expr.Case (add (.Var a) (intLit 1))
      [.Var z, .Error]
    checkAlphaEq "knownInteger small outer" (Advanced.caseOfCase intExpr) intExpected

  test "boolean_and_not_static_resolve_rewrites" do
    -- Nested && chain with large outer branch flattens completely without duplicating bigBody
    let c1 := eqInt (.Var a) (intLit 0)
    let c2 := eqInt (.Var b) (intLit 1)
    let c3 := eqInt (.Var c) (intLit 2)
    let bigBody := Expr.Lam x (add (.Var x) (intLit 123))
    let andChain := Expr.Case
      (.Case c1 [boolLit false, .Case c2 [boolLit false, c3]])
      [boolLit false, bigBody]
    let andExpected := Expr.Case c1
      [boolLit false, .Case c2 [boolLit false, .Case c3 [boolLit false, bigBody]]]
    checkAlphaEq "nested && chain flattens without duplicating bigBody"
      (Advanced.caseOfCase andChain) andExpected

    -- `not` elimination with two large outer branches inverts directly without duplication
    let bigFalse := Expr.Lam x (add (.Var x) (intLit 10))
    let bigTrue := Expr.Lam y (sub (.Var y) (intLit 20))
    let notExpr := Expr.Case (.Case c1 [boolLit true, boolLit false]) [bigFalse, bigTrue]
    let notExpected := Expr.Case c1 [bigTrue, bigFalse]
    checkAlphaEq "not around Case inverts without duplicating branches"
      (Advanced.caseOfCase notExpr) notExpected

  test "negative_and_guard_cases_not_rewritten" do
    -- Unknown scrutinee NOT rewritten
    let unknownScrut := Expr.Case
      (.Case (.Var x) [.Lam y (.Constr 0 [.Var y]), .Constr 1 []])
      [boolLit false, boolLit true]
    checkAlphaEq "unknown scrutinee unchanged" (Advanced.caseOfCase unknownScrut) unknownScrut

    -- Under-applied lambda alt NOT rewritten (SOP 2-field Constr with 1-lam alt)
    let underAppliedSop := Expr.Let
      [(v, .Constr 0 [.Lam z (.Constr 0 [.Var z]), intLit 5], false)]
      (.Case (.Case (.Var v) [.Lam f (.Var f)]) [boolLit false, boolLit true])
    checkAlphaEq "under-applied SOP lambda alt unchanged"
      (Advanced.caseOfCase underAppliedSop) underAppliedSop

    -- Under-applied lambda alt on knownList (2-field cons with 1-lam alt)
    let underAppliedList := Expr.Let
      [(v, .App (.Builtin .UnListData) (.Var d), false)]
      (.Case (.Case (.Var v) [.Lam x (.Var x), boolLit false]) [boolLit false, boolLit true])
    checkAlphaEq "under-applied list lambda alt unchanged"
      (Advanced.caseOfCase underAppliedList) underAppliedList

    -- Under-applied lambda alt on constructorPair (2-field pair with 1-lam alt)
    let underAppliedPair := Expr.Let
      [(v, .App (.Builtin .UnConstrData) (.Var d), false)]
      (.Case (.Case (.Var v) [.Lam x (.Var x)]) [boolLit false, boolLit true])
    checkAlphaEq "under-applied pair lambda alt unchanged"
      (Advanced.caseOfCase underAppliedPair) underAppliedPair

    -- knownList with > 2 alternatives NOT rewritten
    let listThreeAlts := Expr.Let
      [(v, .App (.Builtin .UnListData) (.Var d), false)]
      (.Case (.Case (.Var v)
               [.Lam x (.Lam y (boolLit true)), boolLit false, boolLit false])
             [boolLit false, boolLit true])
    checkAlphaEq "knownList > 2 alts unchanged"
      (Advanced.caseOfCase listThreeAlts) listThreeAlts

    -- constructorPair with > 1 alternative NOT rewritten
    let pairTwoAlts := Expr.Let
      [(v, .App (.Builtin .UnConstrData) (.Var d), false)]
      (.Case (.Case (.Var v)
               [.Lam x (.Lam y (boolLit true)), boolLit false])
             [boolLit false, boolLit true])
    checkAlphaEq "constructorPair > 1 alt unchanged"
      (Advanced.caseOfCase pairTwoAlts) pairTwoAlts

    -- Large outerAlts with >= 2 non-constant (.push) inner alts NOT duplicated
    let largeOuter := [Expr.Lam c (add (.Var c) (intLit 10)), intLit 99]
    let multiNonErrLargeOuter := Expr.Let
      [(v, .Case (eqInt (.Var a) (intLit 0)) [.Constr 1 [], .Constr 0 [.Var a]], false)]
      (.Case (.Case (.Var v) [.Lam x (.Constr 0 [.Var x]), .Var z]) largeOuter)
    checkAlphaEq "large outerAlts >= 2 non-constant inner alts unchanged"
      (Advanced.caseOfCase multiNonErrLargeOuter) multiNonErrLargeOuter

    -- Duplicate static-resolve target: two False branches must NOT duplicate non-small big0
    let big0 := Expr.Lam x (add (.Var x) (intLit 10))
    let big1 := Expr.Lam y (sub (.Var y) (intLit 20))
    let dupResolveGuard := Expr.Case
      (.Case (eqInt (.Var a) (intLit 0)) [boolLit false, boolLit false])
      [big0, big1]
    checkAlphaEq "duplicate static resolve to non-small outer[0] unchanged"
      (Advanced.caseOfCase dupResolveGuard) dupResolveGuard

    -- Binder-capture guard: caseOfCaseCore refuses to push when inner binder appears free in outerAlts
    let captureFree := Expr.Lam x
      (.Let [(v, .Constr 0 [intLit 7], false)]
        (.Case (.Case (.Var v) [.Lam x (.Constr 0 [.Var x])]) [.Lam y (.Var x)]))
    checkAlphaEq "binder-capture guard blocks free var capture in core"
      (Advanced.caseOfCaseCore captureFree) captureFree
    -- With uniqueOptimizationBinders, full caseOfCase safely alpha-renames and rewrites!
    let captureFreeSafe := Expr.Lam x
      (.Let [(v, .Constr 0 [intLit 7], false)]
        (.Case (.Var v) [.Lam t1 (.Case (.Constr 0 [.Var t1]) [.Lam y (.Var x)])]))
    checkAlphaEq "full caseOfCase alpha-renames to avoid capture"
      (Advanced.caseOfCase captureFree) captureFreeSafe

    -- Binder-capture guard: caseOfCaseCore also blocks colliding bound var in outerAlts
    let captureBound := Expr.Let [(v, .Constr 0 [intLit 7], false)]
      (.Case (.Case (.Var v) [.Lam x (.Constr 0 [.Var x])]) [.Lam x (.Var x)])
    checkAlphaEq "binder-capture guard blocks bound var shadowing in core"
      (Advanced.caseOfCaseCore captureBound) captureBound

  test "traced_observation_and_native_eval_equivalence" do
    -- Closed Maybe / Either / SOP record with traces
    let maybeClosed (k : Int) : Expr :=
      .Let [(v, traced "mkMaybe"
              (.Case (eqInt (intLit k) (intLit 0)) [.Constr 1 [], .Constr 0 [intLit k]]), false)]
        (.Case (.Case (.Var v)
                 [.Lam x (traced "just" (.Constr 0 [add (.Var x) (intLit 1)])),
                  traced "nothing" (.Constr 1 [])])
               [.Var a, .Error])
    checkTraceAndNative "maybe/just" (Expr.App (.Lam a (maybeClosed 5)) (intLit 100))
    checkTraceAndNative "maybe/nothing" (Expr.App (.Lam a (maybeClosed 0)) (intLit 100))

    -- Closed single non-Error branch with large outerAlts and traces
    let singleClosed (k : Int) : Expr :=
      .Let [(v, .Case (eqInt (intLit k) (intLit 0)) [.Constr 1 [], .Constr 0 [intLit k]], false)]
        (.Case (.Case (.Var v)
                 [.Lam x (traced "inner" (.Constr 0 [.Var x])), .Error])
               [.Lam y (traced "outer0" (add (.Var y) (intLit 10))),
                .Lam z (traced "outer1" (.Var z))])
    checkTraceAndNative "singleNonErr/just" (singleClosed 3)
    checkTraceAndNative "singleNonErr/nothing" (singleClosed 0)

    -- Closed SOP record
    let sopClosed : Expr :=
      .Let [(v, .Constr 0 [traced "f0" (intLit 4), traced "f1" (intLit 6)], false)]
        (.Case (.Case (.Var v)
                 [.Lam x (.Lam y (traced "sum" (.Constr 0 [add (.Var x) (.Var y)])))])
               [.Lam c (traced "out" (add (.Var c) (intLit 1)))])
    checkTraceAndNative "sop_record" sopClosed

    -- Closed knownList (cons, nil, and >2 alts preserved)
    let listClosed (xs : List Int) : Expr :=
      .Let [(v, traced "mkList" (intListLit xs), false)]
        (.Case (.Case (.Var v)
                 [.Lam x (.Lam y (traced "cons" (eqInt (.Var x) (intLit 1)))),
                  traced "nil" (boolLit false)])
               [.Lit (.Bool false, .AtomicType .TypeBool), .Lit (.Bool true, .AtomicType .TypeBool)])
    checkTraceAndNative "knownList/cons_hit" (listClosed [1, 2])
    checkTraceAndNative "knownList/cons_miss" (listClosed [9, 2])
    checkTraceAndNative "knownList/nil" (listClosed [])

    -- Closed constructorPair via UnConstrData
    let pairClosed : Expr :=
      .Let [(v, .App (.Builtin .UnConstrData) (dataLit (.Constr 2 [.I 10, .I 20])), false)]
        (.Case (.Case (.Var v)
                 [.Lam x (.Lam y (traced "pair" (eqInt (.Var x) (intLit 2))))])
               [boolLit false, boolLit true])
    checkTraceAndNative "constructorPair" pairClosed

    -- Closed under-applied lambda alt preserved (must not break partial application!)
    let underAppliedClosed : Expr :=
      .Let [(v, .Constr 0 [.Lam z (traced "partial" (eqInt (.Var z) (intLit 9))), intLit 9], false)]
        (.Case (.Case (.Var v) [.Lam f (.Var f)]) [boolLit false, boolLit true])
    checkTraceAndNative "underApplied" underAppliedClosed

    -- Closed binder capture safety with traces
    let captureClosed : Expr :=
      .App (.Lam x
        (.Let [(v, .Constr 0 [intLit 7], false)]
          (.Case (.Case (.Var v) [.Lam x (traced "inner" (.Constr 0 [.Var x]))])
                 [.Lam y (traced "outer" (add (.Var x) (.Var y)))])))
        (intLit 50)
    checkTraceAndNative "binderCapture" captureClosed

    -- Closed nested && chain and not elimination with traces
    let andClosed (k1 k2 k3 : Int) : Expr :=
      .Case
        (.Case (eqInt (intLit k1) (intLit 0))
          [boolLit false,
           .Case (eqInt (intLit k2) (intLit 1)) [boolLit false, eqInt (intLit k3) (intLit 2)]])
        [traced "andFalse" (intLit 0),
         traced "andTrue" (add (intLit k1) (intLit k2))]
    checkTraceAndNative "andChain/ttt" (andClosed 0 1 2)
    checkTraceAndNative "andChain/ftt" (andClosed 9 1 2)
    checkTraceAndNative "andChain/tff" (andClosed 0 9 9)

    let notClosed (k : Int) : Expr :=
      .Case (.Case (eqInt (intLit k) (intLit 0)) [boolLit true, boolLit false])
        [traced "wasFalse" (add (intLit k) (intLit 10)),
         traced "wasTrue" (sub (intLit k) (intLit 20))]
    checkTraceAndNative "notElim/true" (notClosed 0)
    checkTraceAndNative "notElim/false" (notClosed 7)

end Test.MIR.Opt.CaseOfCase
