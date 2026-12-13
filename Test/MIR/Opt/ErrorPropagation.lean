import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ErrorPropagation
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.ErrorPropagation

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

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
  let simplified := propagateErrors original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation simplified
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr simplified)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "error-propagation" do
  test "positive_error_propagation_rules_1_to_5" do
    let positiveToError : List (String × Expr) :=
      [ ("rule1_force_error", .Force .Error)
      , ("rule1_force_force_error", .Force (.Force .Error))
      , ("rule2_app_error_lit", .App .Error (intLit 1))
      , ("rule2_app_error_traced", .App .Error (traced "never-logged" (intLit 7)))
      , ("rule3_app_lam_error", .App (.Lam x (.Var x)) .Error)
      , ("rule3_app_delay_error", .App (.Delay (intLit 1)) .Error)
      , ("rule3_app_builtin_error", .App (.Builtin .AddInteger) .Error)
      , ("rule3_app_force_trace_error", .App (.Force (.Builtin .Trace)) .Error)
      , ("rule4_constr_error_head", .Constr 0 [.Error])
      , ("rule4_constr_error_after_pure", .Constr 1 [intLit 1, .Delay .Error, .Lam x (.Var x), .Error])
      , ("rule4_constr_error_before_trace", .Constr 0 [intLit 1, .Error, traced "never-logged" (intLit 2)])
      , ("rule5a_let_error_head", .Let [(x, .Error, false)] (intLit 1))
      , ("rule5a_let_delay_error_then_error",
          .Let [(x, .Delay .Error, false), (y, .Error, false)] (traced "never-logged" (intLit 2)))
      , ("rule5a_let_error_before_trace",
          .Let [(x, .Error, false), (y, traced "never-logged" (intLit 1), false)] (intLit 2))
      , ("rule5b_let_empty_error", .Let [] .Error)
      , ("rule5b_let_all_pure_body_error",
          .Let [(x, intLit 1, false), (y, .Lam a (.Var a), false), (z, .Delay .Error, false)] .Error)
      , ("bottom_up_app_force_error", .App (.Force .Error) (traced "never-logged" (intLit 3)))
      , ("bottom_up_let_nested_error", .Let [(x, .App .Error (intLit 1), false)] (intLit 2))
      , ("bottom_up_constr_nested_error", .Constr 0 [intLit 1, .Force .Error])
      ]
    for (label, expr) in positiveToError do
      checkAlphaEq label (propagateErrors expr) .Error
      checkTraceAndNative label expr

    -- Propagates inside Fix / Lam while preserving Fix-Lam structure
    let fixWrapped := Expr.Fix f (.Lam x (.App (.Lam y (.Var y)) (.Force .Error)))
    checkAlphaEq "bottom_up_fix_lam_error"
      (propagateErrors fixWrapped) (.Fix f (.Lam x .Error))
    checkTraceAndNative "bottom_up_fix_lam_error_applied" (.App fixWrapped (intLit 0))

  test "negative_guards_and_excluded_rules" do
    let untouched : List (String × Expr) :=
      [ ("app_traced_fn_error", .App (traced "msg" (.Lam x (.Var x))) .Error)
      , ("app_impure_app_error", .App (.App (.Builtin .AddInteger) (intLit 1)) .Error)
      , ("app_case_fn_error",
          .App (.Case (boolLit true) [.Lam x (.Var x), .Lam x (.Var x)]) .Error)
      , ("app_fix_fn_error", .App (.Fix f (.Lam x (.Var x))) .Error)
      , ("constr_traced_before_error", .Constr 0 [traced "msg" (intLit 1), .Error])
      , ("constr_impure_app_before_error",
          .Constr 0 [.App (.Builtin .AddInteger) (intLit 1), .Error])
      , ("let_traced_before_error_bind",
          .Let [(x, traced "msg" (intLit 1), false), (y, .Error, false)] (intLit 2))
      , ("let_traced_bind_body_error",
          .Let [(x, traced "msg" (intLit 1), false)] .Error)
      , ("let_impure_app_bind_body_error",
          .Let [(x, .App (.Builtin .AddInteger) (intLit 1), false)] .Error)
      , ("delay_error_untouched", .Delay .Error)
      , ("lam_error_untouched", .Lam x .Error)
      , ("fix_lam_error_untouched", .Fix f (.Lam x .Error))
      , ("case_error_untouched_no_rule6", .Case .Error [intLit 1])
      , ("case_lit_error_alt_untouched", .Case (intLit 0) [.Error])
      ]
    for (label, expr) in untouched do
      checkAlphaEq label (propagateErrors expr) expr
      checkTraceAndNative label expr

    -- errorPropRoot preserves Lam definitionally
    let lamWithErr := Expr.Lam x (.Force .Error)
    checkAlphaEq "errorPropRoot preserves Lam" (errorPropRoot lamWithErr) lamWithErr

  test "open_expressions_and_idempotency" do
    let openCases : List (String × Expr) :=
      [ ("open_app_var_error", .Lam x (.App (.Var x) .Error))
      , ("open_constr_var_error", .Lam x (.Constr 0 [.Var x, .Error]))
      , ("open_let_var_error", .Lam x (.Let [(y, .Var x, false)] .Error))
      , ("open_let_traced_preserved",
          .Lam x (.Let [(y, traced "keep" (.Var x), false)] .Error))
      ]
    for (label, fnExpr) in openCases do
      let optFn := propagateErrors fnExpr
      -- Check idempotency
      checkAlphaEq s!"{label}_idempotent" (propagateErrors optFn) optFn
      -- Check semantic equivalence under application
      let origTerm ← requireTerm (lowerExpr fnExpr)
      let optTerm ← requireTerm (lowerExpr optFn)
      for (arg, idx) in [intLit 0, intLit 42].zipIdx do
        let origApp := Expr.App fnExpr arg
        let optApp := Expr.App optFn arg
        checkEq s!"{label}_{idx}/trace"
          (← Soundness.tracedObservation optApp) (← Soundness.tracedObservation origApp)
        let argTerm ← requireTerm (lowerExpr arg)
        checkEq s!"{label}_{idx}/native"
          (← observeNative (.Apply optTerm argTerm)) (← observeNative (.Apply origTerm argTerm))

    -- Check idempotency on nested multi-rule expressions
    let complexExpr := Expr.Lam x
      (.Let [(y, .Constr 0 [.Var x, .Force (.App .Error (intLit 1))], false)]
        (traced "never" (.Var y)))
    let once := propagateErrors complexExpr
    checkAlphaEq "complex_simplified" once (.Lam x .Error)
    checkAlphaEq "complex_idempotent" (propagateErrors once) once

end Test.MIR.Opt.ErrorPropagation
