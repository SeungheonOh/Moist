import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BranchSinking
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.BranchSinking

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def addInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) a) b

private def divInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .DivideInteger) a) b

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def iteDelayed (cond t f : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) cond) (.Delay t)) (.Delay f))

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
  let optimized := Advanced.sinkBranchLets original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "branch-sinking" do
  test "positive_case_non_lambda_sinking" do
    -- Pure non-atomic rhs used only in alternative 1 sinks into alternative 1.
    let rhs := addInt (intLit 1) (intLit 2)
    let expr := Expr.Lam a
      (.Let [(x, rhs, false)]
        (.Case (.Var a) [intLit 99, addInt (.Var x) (intLit 10)]))
    let expected := Expr.Lam a
      (.Case (.Var a) [intLit 99, .Let [(x, rhs, false)] (addInt (.Var x) (intLit 10))])
    checkAlphaEq "case non-lambda single alt" (Advanced.sinkBranchLets expr) expected

    -- Nested recursive sinking across outer and inner Case alternatives.
    let nested := Expr.Lam a (.Lam b
      (.Let [(x, rhs, false)]
        (.Case (.Var a)
          [.Case (.Var b) [addInt (.Var x) (intLit 1), intLit 5], intLit 7])))
    let expectedNested := Expr.Lam a (.Lam b
      (.Case (.Var a)
        [.Case (.Var b) [.Let [(x, rhs, false)] (addInt (.Var x) (intLit 1)), intLit 5], intLit 7]))
    checkAlphaEq "nested case recursive sink" (Advanced.sinkBranchLets nested) expectedNested

  test "positive_case_known_saturated_field_lambdas" do
    -- `unListData` delivers 2 fields to cons branch (index 0) and 0 to nil (index 1).
    let rhs := addInt (intLit 1) (intLit 2)
    let expr := Expr.Lam d
      (.Let [(x, rhs, false)]
        (.Case (.App (.Builtin .UnListData) (.Var d))
          [.Lam f (.Lam g (addInt (.Var x) (.App (.Builtin .UnIData) (.Var f)))),
           intLit 0]))
    let expected := Expr.Lam d
      (.Case (.App (.Builtin .UnListData) (.Var d))
        [.Lam f (.Lam g (.Let [(x, rhs, false)] (addInt (.Var x) (.App (.Builtin .UnIData) (.Var f))))),
         intLit 0])
    checkAlphaEq "unListData saturated field lambdas" (Advanced.sinkBranchLets expr) expected

    -- `unConstrData` delivers 2 fields to its single branch.
    let constrExpr := Expr.Lam d
      (.Let [(x, rhs, false)]
        (.Case (.App (.Builtin .UnConstrData) (.Var d))
          [.Lam f (.Lam g (addInt (.Var x) (.Var f)))]))
    let constrExpected := Expr.Lam d
      (.Case (.App (.Builtin .UnConstrData) (.Var d))
        [.Lam f (.Lam g (.Let [(x, rhs, false)] (addInt (.Var x) (.Var f))))])
    checkAlphaEq "unConstrData saturated field lambdas" (Advanced.sinkBranchLets constrExpr) constrExpected

    -- Value rhs (e.g. lambda) sinks at outer alt, NOT inside saturated field lambdas.
    let lamRhs := Expr.Lam w (addInt (.Var w) (intLit 1))
    let lamValExpr := Expr.Lam d
      (.Let [(x, lamRhs, false)]
        (.Case (.App (.Builtin .UnListData) (.Var d))
          [.Lam f (.Lam g (.App (.Var x) (.App (.Builtin .UnIData) (.Var f)))),
           intLit 0]))
    let lamValExpected := Expr.Lam d
      (.Case (.App (.Builtin .UnListData) (.Var d))
        [.Let [(x, lamRhs, false)]
           (.Lam f (.Lam g (.App (.Var x) (.App (.Builtin .UnIData) (.Var f))))),
         intLit 0])
    checkAlphaEq "value rhs not pushed past field lambdas" (Advanced.sinkBranchLets lamValExpr) lamValExpected

  test "positive_ite_delayed_branches_and_multi_let" do
    let rhs := addInt (intLit 3) (intLit 4)
    let leftExpr := Expr.Lam a
      (.Let [(x, rhs, false)]
        (iteDelayed (.Var a) (addInt (.Var x) (intLit 10)) (intLit 20)))
    let leftExpected := Expr.Lam a
      (iteDelayed (.Var a) (.Let [(x, rhs, false)] (addInt (.Var x) (intLit 10))) (intLit 20))
    checkAlphaEq "ite delayed left branch" (Advanced.sinkBranchLets leftExpr) leftExpected

    let rightExpr := Expr.Lam a
      (.Let [(x, rhs, false)]
        (iteDelayed (.Var a) (intLit 20) (addInt (.Var x) (intLit 10))))
    let rightExpected := Expr.Lam a
      (iteDelayed (.Var a) (intLit 20) (.Let [(x, rhs, false)] (addInt (.Var x) (intLit 10))))
    checkAlphaEq "ite delayed right branch" (Advanced.sinkBranchLets rightExpr) rightExpected

    -- Multi-binding Let: independent outer binding sinks past later binding whose RHS does not use x.
    let rhs1 := addInt (intLit 1) (intLit 2)
    let rhs2 := addInt (intLit 5) (intLit 6)
    let multiExpr := Expr.Lam a
      (.Let [(x, rhs1, false), (y, rhs2, false)]
        (.Case (.Var a) [addInt (.Var x) (intLit 10), addInt (.Var y) (intLit 20)]))
    let multiExpected := Expr.Lam a
      (.Case (.Var a)
        [.Let [(x, rhs1, false)] (addInt (.Var x) (intLit 10)),
         .Let [(y, rhs2, false)] (addInt (.Var y) (intLit 20))])
    checkAlphaEq "multi-let sinks both independently" (Advanced.sinkBranchLets multiExpr) multiExpected

  test "negative_guards_do_not_sink" do
    let pureRhs := addInt (intLit 1) (intLit 2)

    -- Used in Case scrutinee: must NOT sink.
    let usedInScrut := Expr.Lam a
      (.Let [(x, pureRhs, false)]
        (.Case (addInt (.Var x) (.Var a)) [addInt (.Var x) (intLit 1), intLit 0]))
    checkAlphaEq "used in case scrutinee" (Advanced.sinkBranchLets usedInScrut) usedInScrut

    -- Used in IfThenElse condition: must NOT sink.
    let usedInCond := Expr.Lam a
      (.Let [(x, .App (.App (.Builtin .EqualsInteger) (.Var a)) (intLit 0), false)]
        (iteDelayed (.Var x) (.Var x) (boolLit false)))
    checkAlphaEq "used in ite cond" (Advanced.sinkBranchLets usedInCond) usedInCond

    -- Used in >= 2 Case alternatives: must NOT sink.
    let usedInTwoAlts := Expr.Lam a
      (.Let [(x, pureRhs, false)]
        (.Case (.Var a) [addInt (.Var x) (intLit 1), addInt (.Var x) (intLit 2)]))
    checkAlphaEq "used in two case alts" (Advanced.sinkBranchLets usedInTwoAlts) usedInTwoAlts

    -- Used in both IfThenElse branches: must NOT sink.
    let usedInBothIte := Expr.Lam a
      (.Let [(x, pureRhs, false)]
        (iteDelayed (.Var a) (addInt (.Var x) (intLit 1)) (addInt (.Var x) (intLit 2))))
    checkAlphaEq "used in both ite branches" (Advanced.sinkBranchLets usedInBothIte) usedInBothIte

    -- Impure / partial rhs (DivideInteger by unknown or 0) must NOT sink.
    let partialRhs := divInt (intLit 1) (intLit 0)
    let partialCase := Expr.Lam a
      (.Let [(x, partialRhs, false)]
        (.Case (.Var a) [intLit 0, addInt (.Var x) (intLit 1)]))
    checkAlphaEq "partial divideInteger rhs not sunk" (Advanced.sinkBranchLets partialCase) partialCase

    -- Unknown App rhs must NOT sink.
    let appRhs := Expr.App (.Var f) (intLit 1)
    let unknownAppCase := Expr.Lam f (.Lam a
      (.Let [(x, appRhs, false)]
        (.Case (.Var a) [intLit 0, addInt (.Var x) (intLit 1)])))
    checkAlphaEq "unknown app rhs not sunk" (Advanced.sinkBranchLets unknownAppCase) unknownAppCase

    -- Tracing rhs (even if total!) must NOT sink.
    let traceRhs := traced "evaluating rhs" (intLit 42)
    let traceCase := Expr.Lam a
      (.Let [(x, traceRhs, false)]
        (.Case (.Var a) [intLit 0, addInt (.Var x) (intLit 1)]))
    checkAlphaEq "tracing rhs not sunk" (Advanced.sinkBranchLets traceCase) traceCase

    -- Unknown-arity lambda alt: sinks at outer alt, MUST NOT enter past lambda.
    let unknownLamAlt := Expr.Lam a
      (.Let [(x, pureRhs, false)]
        (.Case (.Var a) [intLit 0, .Lam w (addInt (.Var x) (.Var w))]))
    let expectedUnknownLamAlt := Expr.Lam a
      (.Case (.Var a) [intLit 0, .Let [(x, pureRhs, false)] (.Lam w (addInt (.Var x) (.Var w)))])
    checkAlphaEq "unknown-arity lambda alt sinks at outer alt only"
      (Advanced.sinkBranchLets unknownLamAlt) expectedUnknownLamAlt

    -- Atomic rhs is not sunk.
    let atomExpr := Expr.Lam a
      (.Let [(x, intLit 5, false)]
        (.Case (.Var a) [intLit 0, addInt (.Var x) (intLit 1)]))
    checkAlphaEq "atomic rhs not sunk" (Advanced.sinkBranchLets atomExpr) atomExpr

  test "traced_observation_and_native_eval_equivalence" do
    let pureRhs := addInt (intLit 10) (intLit 20)
    let listData := dataLit (.List [.I 7, .I 8])
    let emptyListData := dataLit (.List [])
    let constrData := dataLit (.Constr 0 [.I 42, .I 99])

    let closedCases : List (String × Expr) :=
      [ ("case bool true skips rhs",
          .Let [(x, pureRhs, false)]
            (.Case (boolLit true) [traced "false" (addInt (.Var x) (intLit 1)), traced "true" (intLit 2)]))
      , ("case bool false uses rhs",
          .Let [(x, pureRhs, false)]
            (.Case (boolLit false) [traced "false" (addInt (.Var x) (intLit 1)), traced "true" (intLit 2)]))
      , ("unListData cons",
          .Let [(x, pureRhs, false)]
            (.Case (.App (.Builtin .UnListData) listData)
              [.Lam f (.Lam g (traced "cons" (addInt (.Var x) (.App (.Builtin .UnIData) (.Var f))))),
               traced "nil" (intLit 0)]))
      , ("unListData nil",
          .Let [(x, pureRhs, false)]
            (.Case (.App (.Builtin .UnListData) emptyListData)
              [.Lam f (.Lam g (traced "cons" (addInt (.Var x) (.App (.Builtin .UnIData) (.Var f))))),
               traced "nil" (intLit 0)]))
      , ("unConstrData pair",
          .Let [(x, pureRhs, false)]
            (.Case (.App (.Builtin .UnConstrData) constrData)
              [.Lam f (.Lam g (traced "constr" (addInt (.Var x) (.Var f))))]))
      , ("ite true sinks into false only",
          .Let [(x, pureRhs, false)]
            (iteDelayed (boolLit true) (traced "t" (intLit 1)) (traced "f" (addInt (.Var x) (intLit 2)))))
      , ("ite false sinks into false only",
          .Let [(x, pureRhs, false)]
            (iteDelayed (boolLit false) (traced "t" (intLit 1)) (traced "f" (addInt (.Var x) (intLit 2)))))
      , ("traced rhs preserved on unused branch",
          .Let [(x, traced "side-effect" (intLit 5), false)]
            (iteDelayed (boolLit true) (intLit 9) (addInt (.Var x) (intLit 1))))
      , ("failing rhs preserved on unused branch",
          .Let [(x, divInt (intLit 1) (intLit 0), false)]
            (iteDelayed (boolLit true) (intLit 9) (addInt (.Var x) (intLit 1))))
      , ("multi-let preserved semantics",
          .Let [(x, addInt (intLit 1) (intLit 2), false), (y, addInt (intLit 3) (intLit 4), false)]
            (.Case (boolLit false)
              [traced "b0" (addInt (.Var x) (intLit 10)),
               traced "b1" (addInt (.Var y) (intLit 20))]))
      , ("intList literal case",
          .Let [(x, pureRhs, false)]
            (.Case (intListLit [5, 6])
              [.Lam f (.Lam g (addInt (.Var x) (.Var f))), intLit 0]))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

end Test.MIR.Opt.BranchSinking
