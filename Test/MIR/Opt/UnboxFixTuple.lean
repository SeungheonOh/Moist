import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.UnboxFixTuple
import Moist.MIR.Compile
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.UnboxFixTuple

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def fVar := sourceVar 9800
private def pVar := sourceVar 9801
private def p2Var := sourceVar 9802
private def rVar := sourceVar 9803
private def r2Var := sourceVar 9804
private def x1Var := sourceVar 9805
private def x2Var := sourceVar 9806
private def x3Var := sourceVar 9807
private def tmpVar := sourceVar 9808

private def addInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) a) b

private def subInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) a) b

private def leInt (a b : Expr) : Expr :=
  .App (.App (.Builtin .LessThanEqualsInteger) a) b

private def lowerChecked (expression : Expr) : IO Term :=
  match lowerExpr expression with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def evalResult (expression : Expr) : IO String := do
  let term ← lowerChecked expression
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def checkPreserves (label : String) (expression : Expr) : IO Unit := do
  let before ← evalResult expression
  let after ← evalResult (Advanced.unboxFixTuple expression)
  checkEq s!"{label}/eval" after before
  let beforeTraced ← Soundness.tracedObservation expression
  let afterTraced ← Soundness.tracedObservation (Advanced.unboxFixTuple expression)
  check s!"{label}/trace" (beforeTraced == afterTraced)

def tests : TestTree := suite "unbox fix tuple" do
  test "unboxes_2arg_continuation_fix" do
    -- fix f p => (case p of [λx1 x2 r => if x1 <= 0 then x2 else r (x1 - 1, x2 + x1)]) f (5, 0)
    let body := .Case (leInt (.Var x1Var) (intLit 0))
      [.App (.Var rVar) (.Constr 0 [subInt (.Var x1Var) (intLit 1), addInt (.Var x2Var) (.Var x1Var)]),
       .Var x2Var]
    let expr :=
      .App (.Fix fVar (.Lam pVar (.App
        (.Case (.Var pVar) [.Lam x1Var (.Lam x2Var (.Lam rVar body))])
        (.Var fVar))))
        (.Constr 0 [intLit 5, intLit 0])
    let out := Advanced.unboxFixTuple expr
    check "transformed" (!alphaEq expr out)
    match out with
    | .App (.App (.Fix _ (.Lam _ (.Lam _ _))) _) _ => pure ()
    | _ => throw (IO.userError s!"Unexpected shape for 2-arg cont unbox: {repr out}")
    checkPreserves "2arg_cont" expr

  test "unboxes_2arg_direct_fix" do
    -- fix f p => (case p of [λx1 x2 => if x1 <= 0 then x2 else f (x1 - 1, x2 + x1)]) (5, 0)
    let body := .Case (leInt (.Var x1Var) (intLit 0))
      [.App (.Var fVar) (.Constr 0 [subInt (.Var x1Var) (intLit 1), addInt (.Var x2Var) (.Var x1Var)]),
       .Var x2Var]
    let expr :=
      .App (.Fix fVar (.Lam pVar
        (.Case (.Var pVar) [.Lam x1Var (.Lam x2Var body)])))
        (.Constr 0 [intLit 5, intLit 0])
    let out := Advanced.unboxFixTuple expr
    check "transformed" (!alphaEq expr out)
    match out with
    | .App (.App (.Fix _ (.Lam _ (.Lam _ _))) _) _ => pure ()
    | _ => throw (IO.userError s!"Unexpected shape for 2-arg direct unbox: {repr out}")
    checkPreserves "2arg_direct" expr

  test "unboxes_3arg_nested_pair_fix" do
    let body := .Case (leInt (.Var x1Var) (intLit 0))
      [.App (.Var r2Var) (.Constr 0 [subInt (.Var x1Var) (intLit 1),
        .Constr 0 [addInt (.Var x2Var) (.Var x1Var), addInt (.Var x3Var) (intLit 1)]]),
       addInt (.Var x2Var) (.Var x3Var)]
    let expr :=
      .App (.Fix fVar (.Lam pVar (.App
        (.Case (.Var pVar) [.Lam x1Var (.Lam p2Var (.Lam rVar
          (.App (.Case (.Var p2Var) [.Lam x2Var (.Lam x3Var (.Lam r2Var body))])
            (.Var rVar))))])
        (.Var fVar))))
        (.Constr 0 [intLit 4, .Constr 0 [intLit 10, intLit 100]])
    let out := Advanced.unboxFixTuple expr
    check "transformed" (!alphaEq expr out)
    match out with
    | .App (.App (.App (.Fix _ (.Lam _ (.Lam _ (.Lam _ _)))) _) _) _ => pure ()
    | _ => throw (IO.userError s!"Unexpected shape for 3-arg unbox: {repr out}")
    checkPreserves "3arg_nested" expr

  test "preserves_semantics_when_inner_shadow_or_f_occurs_inside" do
    -- Case where r2 is called in non-pair position (negative guard test)
    let nonPairCallBody := .Case (leInt (.Var x1Var) (intLit 0))
      [.App (.Var rVar) (.Var pVar), .Var x2Var]
    let nonPairExpr :=
      .App (.Fix fVar (.Lam pVar (.App
        (.Case (.Var pVar) [.Lam x1Var (.Lam x2Var (.Lam rVar nonPairCallBody))])
        (.Var fVar))))
        (.Constr 0 [intLit 3, intLit 7])
    check "non-pair call not unboxed" (alphaEq nonPairExpr (Advanced.unboxFixTuple nonPairExpr))
    -- Negative `notBound` / capture-avoidance guard on raw `unboxFixTupleRoot`:
    -- inner lambda binds `fVar` and references `fVar` inside (would be captured if rewritten).
    let shadowedBody := .App (.Lam tmpVar (addInt (.Var tmpVar) (.Var fVar)))
      (.Case (leInt (.Var x1Var) (intLit 0))
        [.App (.Var rVar) (.Constr 0 [subInt (.Var x1Var) (intLit 1), addInt (.Var x2Var) (intLit 1)]),
         .Var x2Var])
    let guardedRaw :=
      .App (.Fix fVar (.Lam pVar (.App
        (.Case (.Var pVar) [.Lam x1Var (.Lam x2Var (.Lam rVar shadowedBody))])
        (.Var fVar))))
        (.Constr 0 [intLit 2, intLit 3])
    check "root skips f-capturing body" (alphaEq guardedRaw (Advanced.UnboxFixTuple.unboxFixTupleRoot guardedRaw))
    -- Inner Let binds fVar: `notBound` rejects even on raw root
    let shadowBindBody := .Let [(fVar, intLit 99, false)]
      (.Case (leInt (.Var x1Var) (intLit 0))
        [.App (.Var rVar) (.Constr 0 [subInt (.Var x1Var) (intLit 1), addInt (.Var x2Var) (.Var fVar)]),
         .Var x2Var])
    let shadowBindExpr :=
      .App (.Fix fVar (.Lam pVar (.App
        (.Case (.Var pVar) [.Lam x1Var (.Lam x2Var (.Lam rVar shadowBindBody))])
        (.Var fVar))))
        (.Constr 0 [intLit 2, intLit 3])
    check "root skips notBound=false" (alphaEq shadowBindExpr (Advanced.UnboxFixTuple.unboxFixTupleRoot shadowBindExpr))
    checkPreserves "shadow_alpha" shadowBindExpr

end Test.MIR.Opt.UnboxFixTuple
