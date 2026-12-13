import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.LetNormalize

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.LetNormalize

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def trace (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def add (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def sub (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) lhs) rhs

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

private def verifyEquivalent (label : String) (expression : Expr) : IO Unit := do
  let baseNative ← nativeObservation (← lowerChecked expression)
  let baseTrace ← Soundness.tracedObservation expression
  for (name, candidate) in [
      ("core", Advanced.normalizeLetsCore expression),
      ("full", Advanced.normalizeLets expression)] do
    let candNative ← nativeObservation (← lowerChecked candidate)
    let candTrace ← Soundness.tracedObservation candidate
    checkEq s!"{label}/{name}/native" candNative baseNative
    check s!"{label}/{name}/trace: expected {repr baseTrace}, got {repr candTrace}"
      (candTrace == baseTrace)

def tests : TestTree := suite "let normalize" do
  test "empty_let_removed" do
    let expr := Expr.Let [] (add (intLit 1) (intLit 2))
    let expected := add (intLit 1) (intLit 2)
    checkAlphaEq "core empty let" (Advanced.normalizeLetsCore expr) expected
    checkAlphaEq "full empty let" (Advanced.normalizeLets expr) expected
    verifyEquivalent "empty_let" expr

  test "nested_let_body_flattened" do
    let expr := Expr.Let [(a, intLit 10, false)]
      (.Let [(b, add (.Var a) (intLit 5), false)] (sub (.Var b) (intLit 3)))
    let expected := Expr.Let
      [(a, intLit 10, false), (b, add (.Var a) (intLit 5), false)]
      (sub (.Var b) (intLit 3))
    checkAlphaEq "core nested let body" (Advanced.normalizeLetsCore expr) expected
    checkAlphaEq "full nested let body" (Advanced.normalizeLets expr) expected
    verifyEquivalent "nested_let_body" expr

  test "let_rhs_head_and_middle_flattened" do
    let expr := Expr.Let
      [(a, trace "first" (intLit 1), false),
       (b, .Let [(c, trace "inner1" (intLit 2), false),
                 (d, trace "inner2" (add (.Var c) (intLit 3)), false)]
             (add (.Var d) (.Var a)), false),
       (w, trace "after" (add (.Var b) (intLit 4)), false)]
      (add (.Var w) (.Var b))
    let expected := Expr.Let
      [(a, trace "first" (intLit 1), false),
       (c, trace "inner1" (intLit 2), false),
       (d, trace "inner2" (add (.Var c) (intLit 3)), false),
       (b, add (.Var d) (.Var a), false),
       (w, trace "after" (add (.Var b) (intLit 4)), false)]
      (add (.Var w) (.Var b))
    checkAlphaEq "core rhs flatten" (Advanced.normalizeLetsCore expr) expected
    checkAlphaEq "full rhs flatten" (Advanced.normalizeLets expr) expected
    verifyEquivalent "let_rhs_flatten" expr

  test "case_let_hoist" do
    let expr := Expr.Case
      (.Let [(a, trace "scrut-bind" (intLit 1), false)]
        (add (.Var a) (intLit 0)))
      [intLit 10, intLit 20]
    let expected := Expr.Let
      [(a, trace "scrut-bind" (intLit 1), false)]
      (.Case (add (.Var a) (intLit 0)) [intLit 10, intLit 20])
    checkAlphaEq "core case hoist" (Advanced.normalizeLetsCore expr) expected
    checkAlphaEq "full case hoist" (Advanced.normalizeLets expr) expected
    verifyEquivalent "case_let_hoist" expr

  test "app_let_hoist_left_and_atom_right" do
    let leftExpr := Expr.App
      (.Let [(a, trace "fn-bind" (intLit 10), false)]
        (.Lam x (add (.Var a) (.Var x))))
      (trace "arg" (intLit 5))
    let leftExpected := Expr.Let
      [(a, trace "fn-bind" (intLit 10), false)]
      (.App (.Lam x (add (.Var a) (.Var x))) (trace "arg" (intLit 5)))
    checkAlphaEq "core app left hoist" (Advanced.normalizeLetsCore leftExpr) leftExpected
    checkAlphaEq "full app left hoist" (Advanced.normalizeLets leftExpr) leftExpected
    verifyEquivalent "app_left_hoist" leftExpr

    let bothExpr := Expr.Let [(f, .Lam x (.Lam y (sub (.Var x) (.Var y))), false)]
      (.App (.Let [(a, trace "lhs" (intLit 20), false)] (.App (.Var f) (.Var a)))
            (intLit 7))
    let bothExpected := Expr.Let
      [(f, .Lam x (.Lam y (sub (.Var x) (.Var y))), false),
       (a, trace "lhs" (intLit 20), false)]
      (.App (.App (.Var f) (.Var a)) (intLit 7))
    checkAlphaEq "core app chain hoist" (Advanced.normalizeLetsCore bothExpr) bothExpected
    verifyEquivalent "app_chain_hoist" bothExpr

    let atomRight := Expr.Let [(f, .Lam x (add (.Var x) (intLit 1)), false)]
      (.App (.Let [(a, trace "f-side" (intLit 0), false)] (.Var f))
            (.Let [(b, trace "a-side" (intLit 9), false)] (.Var b)))
    let atomRightExpected := Expr.Let
      [(f, .Lam x (add (.Var x) (intLit 1)), false),
       (a, trace "f-side" (intLit 0), false),
       (b, trace "a-side" (intLit 9), false)]
      (.App (.Var f) (.Var b))
    checkAlphaEq "core atom right hoist" (Advanced.normalizeLetsCore atomRight) atomRightExpected
    checkAlphaEq "full atom right hoist" (Advanced.normalizeLets atomRight) atomRightExpected
    verifyEquivalent "atom_right_hoist" atomRight

  test "force_let_hoist" do
    let expr := Expr.Force
      (.Let [(a, trace "delay-bind" (intLit 3), false)]
        (.Delay (add (.Var a) (intLit 4))))
    let expected := Expr.Let
      [(a, trace "delay-bind" (intLit 3), false)]
      (.Force (.Delay (add (.Var a) (intLit 4))))
    checkAlphaEq "core force hoist" (Advanced.normalizeLetsCore expr) expected
    checkAlphaEq "full force hoist" (Advanced.normalizeLets expr) expected
    verifyEquivalent "force_let_hoist" expr

  test "capture_guards_block_core_and_freshen_allows_full" do
    -- Case 1: inner binder `y` in RHS would capture `y` in `rest`
    let rhsRestCapture := Expr.Let
      [(y, intLit 100, false)]
      (.Let [(a, .Let [(y, intLit 1, false)] (add (.Var y) (intLit 2)), false),
             (b, add (.Var y) (intLit 3), false)]
        (add (.Var a) (.Var b)))
    let coreRhsRest := Advanced.normalizeLetsCore rhsRestCapture
    let fullRhsRest := Advanced.normalizeLets rhsRestCapture
    -- Core must NOT flatten inner `y` past `(b, y + 3)`; full freshens and flattens
    check "core refuses inner-rest capture" (!alphaEq coreRhsRest fullRhsRest)
    verifyEquivalent "rhs_rest_capture" rhsRestCapture

    -- Case 2: inner binder `y` in RHS would capture `y` in `body`
    let rhsBodyCapture := Expr.Let
      [(y, intLit 50, false)]
      (.Let [(a, .Let [(y, intLit 2, false)] (add (.Var y) (intLit 1)), false)]
        (sub (.Var y) (.Var a)))
    let coreRhsBody := Advanced.normalizeLetsCore rhsBodyCapture
    let fullRhsBody := Advanced.normalizeLets rhsBodyCapture
    check "core refuses inner-body capture" (!alphaEq coreRhsBody fullRhsBody)
    verifyEquivalent "rhs_body_capture" rhsBodyCapture

    -- Case 3: `Case (.Let [(y, ...)] s) alts` where `y` is free in `alts`
    let caseCapture := Expr.Let [(y, intLit 7, false)]
      (.Case (.Let [(y, intLit 0, false)] (.Var y)) [.Var y, intLit 99])
    let coreCase := Advanced.normalizeLetsCore caseCapture
    let fullCase := Advanced.normalizeLets caseCapture
    check "core refuses case capture" (!alphaEq coreCase fullCase)
    verifyEquivalent "case_capture" caseCapture

    -- Case 4: `App (.Let [(y, ...)] f) a` where `y` is free in `a`
    let appLeftCapture := Expr.Let [(y, intLit 10, false)]
      (.App (.Let [(y, intLit 1, false)] (.Lam z (sub (.Var z) (.Var y)))) (.Var y))
    let coreAppLeft := Advanced.normalizeLetsCore appLeftCapture
    let fullAppLeft := Advanced.normalizeLets appLeftCapture
    check "core refuses app-left capture" (!alphaEq coreAppLeft fullAppLeft)
    verifyEquivalent "app_left_capture" appLeftCapture

    -- Case 5: `App (.Var y) (.Let [(y, ...)] a)` where `y` is bound in the hoisted let
    let appRightCapture := Expr.Let [(y, .Lam z (add (.Var z) (intLit 1)), false)]
      (.App (.Var y) (.Let [(y, intLit 41, false)] (.Var y)))
    let coreAppRight := Advanced.normalizeLetsCore appRightCapture
    let fullAppRight := Advanced.normalizeLets appRightCapture
    check "core refuses app-right capture" (!alphaEq coreAppRight fullAppRight)
    verifyEquivalent "app_right_capture" appRightCapture

  test "does_not_hoist_past_non_atom_fn_or_deferred_contexts" do
    -- Non-atom function `add (trace "fn" 1)` must evaluate before `trace "arg"`
    let nonAtomApp := Expr.App
      (trace "fn" (.App (.Builtin .AddInteger) (intLit 10)))
      (.Let [(a, trace "arg-bind" (intLit 5), false)] (.Var a))
    checkAlphaEq "non-atom fn blocks right hoist"
      (Advanced.normalizeLets nonAtomApp) nonAtomApp
    verifyEquivalent "non_atom_app_order" nonAtomApp

    -- Deferred contexts: Lam, Delay, Fix outer Lam
    let lamExpr := Expr.Lam x (.Let [(a, trace "inside-lam" (intLit 1), false)] (add (.Var x) (.Var a)))
    checkAlphaEq "lam keeps internal let" (Advanced.normalizeLets lamExpr) lamExpr
    verifyEquivalent "lam_applied" (.App lamExpr (intLit 2))

    let delayExpr := Expr.Delay (.Let [(a, trace "inside-delay" (intLit 3), false)] (add (.Var a) (intLit 4)))
    checkAlphaEq "delay keeps internal let" (Advanced.normalizeLets delayExpr) delayExpr
    verifyEquivalent "delay_forced" (.Force delayExpr)

    let fixExpr := Expr.Fix f (.Lam x
      (.Case (.Let [(a, intLit 0, false)] (.App (.App (.Builtin .EqualsInteger) (.Var x)) (.Var a)))
        [.App (.Var f) (sub (.Var x) (intLit 1)), intLit 42]))
    let normFix := Advanced.normalizeLets fixExpr
    match normFix with
    | .Fix _ (.Lam _ _) => pure ()
    | _ => throw (IO.userError s!"Fix lost outer Lam: {pretty normFix}")
    verifyEquivalent "fix_preserved" (.App fixExpr (intLit 3))

  test "error_order_preserved" do
    let errCase := Expr.Case (.Let [(a, .Error, false)] (.Var a)) [intLit 1, intLit 2]
    verifyEquivalent "error_in_case" errCase

    let errApp := Expr.App
      (.Let [(a, trace "before-err" (intLit 1), false)] (.Lam x (intLit 99)))
      (.Let [(b, .Error, false)] (.Var b))
    verifyEquivalent "trace_before_arg_error" errApp

end Test.MIR.Opt.LetNormalize
