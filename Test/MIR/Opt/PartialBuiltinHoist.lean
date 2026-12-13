import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.PartialBuiltinHoist

namespace Test.MIR.Opt.PartialBuiltinHoist

open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.PartialBuiltinHoist
open Moist.Plutus.Term
open Moist.Plutus.Eval (evalTerm)
open Moist.Plutus.Pretty (prettyTerm)
open Test.Framework
open Test.MIR

private local instance testSemVariant : Moist.CEK.SemVariant := .E

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def traceExpr (msg : String) (val : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit msg)) val

private def lowerClosed (e : Expr) : IO Moist.Plutus.Term.Term := do
  match Moist.MIR.lowerExpr e with
  | .ok t => pure t
  | .error err => throw (.userError s!"lowering failed: {err}")

private def nativeObservation (e : Expr) : IO String := do
  let term ← lowerClosed e
  match ← evalTerm term with
  | .ok r => pure s!"ok:{prettyTerm r.term}"
  | .error _ => pure "err"

private def checkRuntimeEquiv (name : String) (e₁ e₂ : Expr) : IO Unit := do
  let obs₁ ← Soundness.tracedObservation e₁
  let obs₂ ← Soundness.tracedObservation e₂
  checkEq s!"{name}_cek_traced" obs₂ obs₁
  let nat₁ ← nativeObservation e₁
  let nat₂ ← nativeObservation e₂
  checkEq s!"{name}_native" nat₂ nat₁

private def checkPositive (name : String) (input expected : Expr) : TreeBuilder Unit :=
  test name do
    let out := hoistPartialBuiltinLets input
    checkAlphaEq s!"{name}_ast" out expected
    checkRuntimeEquiv name input out
    let out2 := hoistPartialBuiltinLets out
    checkAlphaEq s!"{name}_idempotent" out2 out

private def checkNegative (name : String) (input : Expr) : TreeBuilder Unit :=
  test name do
    let out := hoistPartialBuiltinLets input
    checkAlphaEq s!"{name}_unchanged" out input
    checkRuntimeEquiv name input out

def tests : TestTree :=
  suite "PartialBuiltinHoist" do
    group "positive" do
      -- AddInteger x (Let bs y)
      checkPositive "addInteger_var_let"
        (.Let [(x, intLit 10, false)]
          (.App (.App (.Builtin .AddInteger) (.Var x))
            (.Let [(y, intLit 32, false)] (.Var y))))
        (.Let [(x, intLit 10, false)]
          (.Let [(y, intLit 32, false)]
            (.App (.App (.Builtin .AddInteger) (.Var x)) (.Var y))))

      -- Force (Builtin IfThenElse) partial applications at 1st, 2nd, and 3rd args
      checkPositive "ifThenElse_arg1_cond_let"
        (.App
          (.App
            (.App (.Force (.Builtin .IfThenElse))
              (.Let [(b, boolLit true, false)] (.Var b)))
            (intLit 7))
          (intLit 8))
        (.App
          (.App
            (.Let [(b, boolLit true, false)]
              (.App (.Force (.Builtin .IfThenElse)) (.Var b)))
            (intLit 7))
          (intLit 8))

      checkPositive "ifThenElse_arg2_then_let"
        (.Let [(b, boolLit true, false)]
          (.App
            (.App
              (.App (.Force (.Builtin .IfThenElse)) (.Var b))
              (.Let [(x, intLit 7, false)] (.Var x)))
            (intLit 8)))
        (.Let [(b, boolLit true, false)]
          (.App
            (.Let [(x, intLit 7, false)]
              (.App (.App (.Force (.Builtin .IfThenElse)) (.Var b)) (.Var x)))
            (intLit 8)))

      checkPositive "ifThenElse_arg3_else_let"
        (.Let [(b, boolLit false, false)]
          (.App
            (.App
              (.App (.Force (.Builtin .IfThenElse)) (.Var b))
              (intLit 7))
            (.Let [(y, intLit 8, false)] (.Var y))))
        (.Let [(b, boolLit false, false)]
          (.Let [(y, intLit 8, false)]
            (.App
              (.App
                (.App (.Force (.Builtin .IfThenElse)) (.Var b))
                (intLit 7))
              (.Var y))))

      -- Let-bound builtin heads (dominating Γ lookup and chained partial apps)
      checkPositive "let_bound_addInteger_partial"
        (.Let [(f, .App (.Builtin .AddInteger) (intLit 10), false)]
          (.App (.Var f) (.Let [(y, intLit 5, false)] (.Var y))))
        (.Let [(f, .App (.Builtin .AddInteger) (intLit 10), false)]
          (.Let [(y, intLit 5, false)]
            (.App (.Var f) (.Var y))))

      checkPositive "let_bound_ite_chained_force_and_apps"
        (.Let [(f, .Builtin .IfThenElse, false),
               (g, .Force (.Var f), false),
               (c, .App (.Var g) (boolLit true), false),
               (d, .App (.Var c) (intLit 11), false)]
          (.App (.Var d) (.Let [(z, intLit 22, false)] (.Var z))))
        (.Let [(f, .Builtin .IfThenElse, false),
               (g, .Force (.Var f), false),
               (c, .App (.Var g) (boolLit true), false),
               (d, .App (.Var c) (intLit 11), false)]
          (.Let [(z, intLit 22, false)]
            (.App (.Var d) (.Var z))))

      -- Let-bound builtin with total (non-pure) arg inside fn: AddInteger (AddInteger 1 2)
      checkPositive "addInteger_total_nonpure_fn_arg"
        (.App (.App (.Builtin .AddInteger)
                (.App (.App (.Builtin .AddInteger) (intLit 1)) (intLit 2)))
          (.Let [(y, intLit 39, false)] (.Var y)))
        (.Let [(y, intLit 39, false)]
          (.App (.App (.Builtin .AddInteger)
                  (.App (.App (.Builtin .AddInteger) (intLit 1)) (intLit 2)))
            (.Var y)))

      -- Nested Lets and multi-binding Lets
      checkPositive "nested_lets_in_arg"
        (.App (.App (.Builtin .AddInteger) (intLit 1))
          (.Let [(a, intLit 2, false)]
            (.Let [(b, intLit 3, false)]
              (.App (.App (.Builtin .AddInteger) (.Var a)) (.Var b)))))
        (.Let [(a, intLit 2, false)]
          (.Let [(b, intLit 3, false)]
            (.App (.App (.Builtin .AddInteger) (intLit 1))
              (.App (.App (.Builtin .AddInteger) (.Var a)) (.Var b)))))

      checkPositive "multi_binding_let_in_arg"
        (.App (.App (.Builtin .AddInteger) (intLit 1))
          (.Let [(a, intLit 2, false), (b, intLit 3, false)]
            (.App (.App (.Builtin .AddInteger) (.Var a)) (.Var b))))
        (.Let [(a, intLit 2, false), (b, intLit 3, false)]
          (.App (.App (.Builtin .AddInteger) (intLit 1))
            (.App (.App (.Builtin .AddInteger) (.Var a)) (.Var b))))

      -- Error ordering: arg contains Error binding in Let
      checkPositive "error_in_hoisted_let_rhs"
        (.App (.App (.Builtin .AddInteger) (intLit 1))
          (.Let [(y, .Error, false)] (.Var y)))
        (.Let [(y, .Error, false)]
          (.App (.App (.Builtin .AddInteger) (intLit 1)) (.Var y)))

      -- Shadowed binder renamed by uniqueOptimizationBinders so hoisting stays sound
      test "shadowed_binder_renamed_and_hoisted" do
        let prog :=
          .App
            (.Lam x
              (.App (.App (.Builtin .AddInteger) (.Var x))
                (.Let [(x, intLit 1, false)] (.Var x))))
            (intLit 10)
        let out := hoistPartialBuiltinLets prog
        checkRuntimeEquiv "shadowed_binder_renamed_and_hoisted" prog out
        let out2 := hoistPartialBuiltinLets out
        checkAlphaEq "shadowed_binder_idempotent" out2 out

      -- Direct trace-bearing RHS when fn is clean (AddInteger 1)
      checkPositive "trace_in_hoisted_arg_only"
        (.App (.App (.Builtin .AddInteger) (intLit 1))
          (.Let [(y, traceExpr "arg-rhs" (intLit 4), false)] (.Var y)))
        (.Let [(y, traceExpr "arg-rhs" (intLit 4), false)]
          (.App (.App (.Builtin .AddInteger) (intLit 1)) (.Var y)))

    group "negative_guards" do
      -- Bare .Builtin must not hoist
      checkNegative "bare_builtin_unchanged"
        (.App (.Builtin .AddInteger) (.Let [(x, intLit 1, false)] (.Var x)))

      -- Saturated builtin cannot take another arg as partial builtin
      checkNegative "saturated_builtin_unchanged"
        (.App (.App (.App (.Builtin .AddInteger) (intLit 1)) (intLit 2))
          (.Let [(x, intLit 3, false)] (.Var x)))

      -- Wrong ExpectedArgs kind: .argQ expecting Force, not .argV
      checkNegative "wrong_argQ_expecting_force_ifThenElse"
        (.App (.Builtin .IfThenElse) (.Let [(x, boolLit true, false)] (.Var x)))

      checkNegative "wrong_argQ_expecting_force_headList"
        (.App (.Builtin .HeadList) (.Let [(x, intLit 1, false)] (.Var x)))

      -- Impure / partial / tracing arg inside fn
      checkNegative "impure_divideByZero_in_fn"
        (.App (.App (.Builtin .AddInteger)
                (.App (.App (.Builtin .DivideInteger) (intLit 1)) (intLit 0)))
          (.Let [(y, traceExpr "rhs" (intLit 2), false)] (.Var y)))

      checkNegative "error_in_fn"
        (.App (.App (.Builtin .AddInteger) .Error)
          (.Let [(y, traceExpr "rhs" (intLit 2), false)] (.Var y)))

      checkNegative "tracing_in_fn_preserves_trace_order"
        (.App (.App (.Builtin .AddInteger) (traceExpr "left" (intLit 1)))
          (.Let [(y, traceExpr "right" (intLit 2), false)] (.Var y)))

      -- Unknown Var in fn
      checkNegative "unknown_var_in_fn_lam"
        (.Lam f (.App (.Var f) (.Let [(y, intLit 1, false)] (.Var y))))

      -- Direct freeVars fn collision check on hoistPartialBuiltinApp
      test "freeVars_fn_collision_direct_guard" do
        let fn := Expr.App (.Builtin .AddInteger) (.Var x)
        let arg := Expr.Let [(x, intLit 1, false)] (.Var x)
        let out := hoistPartialBuiltinApp [] fn arg
        checkAlphaEq "freeVars_collision_unchanged" out (.App fn arg)

      test "freeVars_fn_nested_collision_stops_at_colliding_let" do
        let fn := Expr.App (.Builtin .AddInteger) (.Var x)
        let arg := Expr.Let [(y, intLit 1, false)]
          (.Let [(x, intLit 2, false)] (.App (.App (.Builtin .AddInteger) (.Var y)) (.Var x)))
        let out := hoistPartialBuiltinApp [] fn arg
        let expected := Expr.Let [(y, intLit 1, false)]
          (.App fn (.Let [(x, intLit 2, false)] (.App (.App (.Builtin .AddInteger) (.Var y)) (.Var x))))
        checkAlphaEq "nested_collision_partial_hoist" out expected

      -- Shadowed Γ binder tests across Lam, Fix, Let, Case lambda arm
      checkNegative "shadowed_gamma_lam"
        (.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
          (.App
            (.Lam f (.App (.Var f) (.Let [(y, intLit 2, false)] (.Var y))))
            (.Lam z (.Var z))))

      checkNegative "shadowed_gamma_fix"
        (.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
          (.App
            (.Fix f (.Lam x
              (.Force
                (.App
                  (.App
                    (.App (.Force (.Builtin .IfThenElse))
                      (.App (.App (.Builtin .EqualsInteger) (.Var x)) (intLit 0)))
                    (.Delay (intLit 42)))
                  (.Delay (.App (.Var f) (.Let [(y, intLit 0, false)] (.Var y))))))))
            (intLit 1)))

      checkNegative "shadowed_gamma_let"
        (.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
          (.Let [(f, .Lam x (.Var x), false)]
            (.App (.Var f) (.Let [(y, intLit 2, false)] (.Var y)))))

      checkNegative "shadowed_gamma_case_arm"
        (.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
          (.Case (.Constr 0 [.Delay (intLit 99)])
            [.Lam f (.App (.Var f) (.Let [(y, traceExpr "after-delay" (intLit 2), false)] (.Var y)))]))

      -- Unbound free variable in fn with colliding binder in arg: hygiene renames bound x so hoisting is safe
      test "open_freeVar_collision_renamed_and_hoisted" do
        let inp := Expr.App (.App (.Builtin .AddInteger) (.Var x))
          (.Let [(x, intLit 1, false)] (.Var x))
        let out := hoistPartialBuiltinLets inp
        let expected := Expr.Let [(y, intLit 1, false)]
          (.App (.App (.Builtin .AddInteger) (.Var x)) (.Var y))
        checkAlphaEq "open_freeVar_renamed_hoist" out expected
        checkAlphaEq "open_freeVar_idempotent" (hoistPartialBuiltinLets out) out

    group "fix_and_idempotency" do
      -- Outer Fix containing partial builtin hoist inside its body
      test "fix_outer_hoist_body_and_runtime" do
        let prog :=
          .App
            (.Fix g
              (.Lam n
                (.App
                  (.App (.Builtin .AddInteger) (.Var n))
                  (.Let [(y, intLit 1, false)] (.Var y)))))
            (intLit 41)
        let expected :=
          .App
            (.Fix g
              (.Lam n
                (.Let [(y, intLit 1, false)]
                  (.App (.App (.Builtin .AddInteger) (.Var n)) (.Var y)))))
            (intLit 41)
        let out := hoistPartialBuiltinLets prog
        checkAlphaEq "fix_outer_hoist_ast" out expected
        checkRuntimeEquiv "fix_outer_hoist" prog out
        checkEq "fix_outer_hoist_val" (← nativeObservation out) "ok:(con integer 42)"
        checkAlphaEq "fix_outer_hoist_idempotent" (hoistPartialBuiltinLets out) out

      -- Fix recursive countdown using hoisted partial builtin inside branch
      test "fix_recursive_partial_builtin_hoist" do
        let body :=
          .Force
            (.App
              (.App
                (.App (.Force (.Builtin .IfThenElse))
                  (.App (.App (.Builtin .EqualsInteger) (.Var n)) (intLit 0)))
                (.Delay (intLit 0)))
              (.Delay
                (.Let [(a, .App (.Var g)
                          (.App (.App (.Builtin .SubtractInteger) (.Var n)) (intLit 1)), false)]
                  (.App (.App (.Builtin .AddInteger) (.Var n))
                    (.Let [(y, .Var a, false)] (.Var y))))))
        let prog := .App (.Fix g (.Lam n body)) (intLit 5)
        let out := hoistPartialBuiltinLets prog
        checkRuntimeEquiv "fix_recursive_hoist" prog out
        checkEq "fix_recursive_hoist_val" (← nativeObservation out) "ok:(con integer 15)"
        checkAlphaEq "fix_recursive_idempotent" (hoistPartialBuiltinLets out) out

end Test.MIR.Opt.PartialBuiltinHoist
