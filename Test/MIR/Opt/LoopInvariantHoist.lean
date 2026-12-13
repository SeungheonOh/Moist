import Test.MIR.Helpers
import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.LoopInvariantHoist
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.LoopInvariantHoist

open Moist.MIR
open Moist.MIR.Advanced
open Moist.Plutus.Term
open Moist.Plutus.Eval
open Test.MIR
open Test.Framework

private def bsLit (bytes : Array UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes⟩, .AtomicType .TypeByteString)

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def addInt (e₁ e₂ : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) e₁) e₂

private def subInt (e₁ e₂ : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) e₁) e₂

private def divInt (e₁ e₂ : Expr) : Expr :=
  .App (.App (.Builtin .DivideInteger) e₁) e₂

private def eqInt (e₁ e₂ : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) e₁) e₂

private def iData (e : Expr) : Expr :=
  .App (.Builtin .IData) e

private def unIData (e : Expr) : Expr :=
  .App (.Builtin .UnIData) e

private def lenBS (e : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) e

private def idxBS (e₁ e₂ : Expr) : Expr :=
  .App (.App (.Builtin .IndexByteString) e₁) e₂

private def eqData (e₁ e₂ : Expr) : Expr :=
  .App (.App (.Builtin .EqualsData) e₁) e₂

private def traceExpr (msg : String) (e : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit msg)) e

private def ifThenElse (cond t f : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) cond) (.Delay t)) (.Delay f))

private def observeNative (e : Expr) : IO String := do
  match Moist.MIR.lower [] e with
  | .error err => return s!"lower-err:{reprStr err}"
  | .ok term =>
    match ← evalTerm term with
    | .ok r => return s!"ok:{reprStr r.term}"
    | .error (err, _, _) => return s!"eval-err:{err}"

private def checkEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

private def checkSemanticsPreserved (name : String) (e : Expr) : IO Unit := do
  let e' := hoistLoopInvariants e
  let natBefore ← observeNative e
  let natAfter ← observeNative e'
  checkEq s!"{name}_native" natAfter natBefore
  let cekBefore ← Test.MIR.Opt.Soundness.tracedObservation e
  let cekAfter ← Test.MIR.Opt.Soundness.tracedObservation e'
  checkEq s!"{name}_cek_res" cekAfter.1 cekBefore.1
  checkEq s!"{name}_cek_traces" cekAfter.2 cekBefore.2

private def checkUnchanged (name : String) (e : Expr) : IO Unit := do
  checkAlphaEq s!"{name}_ast" (hoistLoopInvariants e) e
  checkSemanticsPreserved name e

private def checkIdempotent (name : String) (e : Expr) : IO Unit := do
  let once := hoistLoopInvariants e
  let twice := hoistLoopInvariants once
  checkAlphaEq s!"{name}_idempotent" twice once

def tests : TestTree := suite "loopInvariantHoist" do
  test "leaves_unchanged" do
    let leaves : List (String × Expr) :=
      [("var", .Var x), ("lit", intLit 42),
       ("builtin", .Builtin .AddInteger), ("error", .Error)]
    for (name, e) in leaves do
      checkAlphaEq name (hoistLoopInvariants e) e

  -- Positive tests: AST + native Plutuz + Lean CEK traces

  test "hoist_addInteger_out_of_lam" do
    let e := Expr.Let [(a, intLit 10, false), (b, intLit 20, false)]
      (.Lam x (.Let [(c, addInt (.Var a) (.Var b), false)] (addInt (.Var c) (.Var x))))
    let expected := Expr.Let
      [(a, intLit 10, false), (b, intLit 20, false), (c, addInt (.Var a) (.Var b), false)]
      (.Lam x (addInt (.Var c) (.Var x)))
    checkAlphaEq "hoist_addInteger_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_addInteger_app" (.App e (intLit 5))
    checkIdempotent "hoist_addInteger" e

  test "hoist_iData_out_of_lam" do
    let e := Expr.Lam x
      (.Let [(a, iData (intLit 7), false)] (.App (.Lam y (.Var y)) (.Var a)))
    let expected := Expr.Let [(a, iData (intLit 7), false)]
      (.Lam x (.App (.Lam y (.Var y)) (.Var a)))
    checkAlphaEq "hoist_iData_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_iData_app" (.App e (intLit 0))

  test "hoist_lengthOfByteString_out_of_lam" do
    let e := Expr.Let [(a, bsLit #[1, 2, 3, 4], false)]
      (.Lam x (.Let [(b, lenBS (.Var a), false)] (addInt (.Var b) (.Var x))))
    let expected := Expr.Let
      [(a, bsLit #[1, 2, 3, 4], false), (b, lenBS (.Var a), false)]
      (.Lam x (addInt (.Var b) (.Var x)))
    checkAlphaEq "hoist_lengthOfByteString_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_lengthOfByteString_app" (.App e (intLit 8))

  test "hoist_equalsData_out_of_lam" do
    let rhs := eqData (iData (intLit 1)) (iData (intLit 2))
    let e := Expr.Lam x
      (.Let [(a, rhs, false)] (.App (.Lam y (.Var x)) (.Var a)))
    let expected := Expr.Let [(a, rhs, false)]
      (.Lam x (.App (.Lam y (.Var x)) (.Var a)))
    checkAlphaEq "hoist_equalsData_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_equalsData_app" (.App e (intLit 11))

  test "hoist_chained_invariants_out_of_lam" do
    let rhs₁ := iData (intLit 1)
    let rhs₂ := eqData (.Var a) (iData (intLit 2))
    let body := ifThenElse (.Var b) (.Var x) (addInt (.Var x) (intLit 1))
    let e := Expr.Lam x
      (.Let [(a, rhs₁, false), (b, rhs₂, false)] body)
    let expected := Expr.Let [(a, rhs₁, false), (b, rhs₂, false)]
      (.Lam x body)
    checkAlphaEq "hoist_chained_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_chained_app" (.App e (intLit 4))
    checkIdempotent "hoist_chained" e

  test "hoist_past_staying_binding" do
    let e := Expr.Lam x
      (.Let [(a, addInt (.Var x) (intLit 1), false), (b, addInt (intLit 10) (intLit 20), false)]
        (addInt (.Var a) (.Var b)))
    let expected := Expr.Let [(b, addInt (intLit 10) (intLit 20), false)]
      (.Lam x (.Let [(a, addInt (.Var x) (intLit 1), false)] (addInt (.Var a) (.Var b))))
    checkAlphaEq "hoist_past_staying_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_past_staying_app" (.App e (intLit 5))
    checkIdempotent "hoist_past_staying" e

  test "hoist_staying_depends_on_floated" do
    let e := Expr.Lam x
      (.Let [(a, addInt (intLit 10) (intLit 20), false), (b, addInt (.Var x) (.Var a), false)]
        (.Var b))
    let expected := Expr.Let [(a, addInt (intLit 10) (intLit 20), false)]
      (.Lam x (.Let [(b, addInt (.Var x) (.Var a), false)] (.Var b)))
    checkAlphaEq "hoist_staying_uses_floated_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_staying_uses_floated_app" (.App e (intLit 5))

  test "hoist_out_of_fix_preserving_outer_lam" do
    let cRhs := addInt (intLit 10) (intLit 20)
    let e := Expr.Fix f
      (.Lam n
        (.Let [(c, cRhs, false)]
          (ifThenElse (eqInt (.Var n) (intLit 0))
            (.Var c)
            (addInt (.Var c) (.App (.Var f) (subInt (.Var n) (intLit 1)))))))
    let expected := Expr.Let [(c, cRhs, false)]
      (.Fix f
        (.Lam n
          (ifThenElse (eqInt (.Var n) (intLit 0))
            (.Var c)
            (addInt (.Var c) (.App (.Var f) (subInt (.Var n) (intLit 1)))))))
    checkAlphaEq "hoist_fix_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_fix_app" (.App e (intLit 3))
    checkIdempotent "hoist_fix" e

  test "hoist_nested_lam" do
    let rhs := addInt (intLit 3) (intLit 4)
    let e := Expr.Lam x (.Lam y (.Let [(a, rhs, false)] (addInt (.Var a) (addInt (.Var x) (.Var y)))))
    let expected := Expr.Let [(a, rhs, false)]
      (.Lam x (.Lam y (addInt (.Var a) (addInt (.Var x) (.Var y)))))
    checkAlphaEq "hoist_nested_lam_ast" (hoistLoopInvariants e) expected
    checkSemanticsPreserved "hoist_nested_lam_app" (.App (.App e (intLit 1)) (intLit 2))
    checkIdempotent "hoist_nested_lam" e

  -- Negative guard tests

  test "no_hoist_isPure_int" do
    let e := Expr.Lam x (.Let [(a, intLit 42, false)] (addInt (.Var a) (.Var x)))
    checkUnchanged "no_hoist_pure_int" (.App e (intLit 1))
    checkAlphaEq "no_hoist_pure_int_only" (hoistLoopInvariants e) e

  test "no_hoist_isPure_lam" do
    let e := Expr.Lam x (.Let [(a, .Lam y (addInt (.Var y) (intLit 1)), false)] (.App (.Var a) (.Var x)))
    checkAlphaEq "no_hoist_pure_lam_ast" (hoistLoopInvariants e) e
    checkSemanticsPreserved "no_hoist_pure_lam" (.App e (intLit 2))

  test "no_hoist_isPure_var" do
    let e := Expr.Let [(y, intLit 5, false)]
      (.Lam x (.Let [(a, .Var y, false)] (addInt (.Var a) (.Var x))))
    checkAlphaEq "no_hoist_pure_var_ast" (hoistLoopInvariants e) e
    checkSemanticsPreserved "no_hoist_pure_var" (.App e (intLit 2))

  test "no_hoist_divide_by_zero_uncalled" do
    let lamExpr := Expr.Lam x (.Let [(a, divInt (intLit 10) (intLit 0), false)] (addInt (.Var a) (.Var x)))
    let prog := Expr.Let [(g, lamExpr, false)] (intLit 99)
    checkUnchanged "no_hoist_div_zero" prog

  test "no_hoist_divide_unknown_uncalled" do
    let prog := Expr.App
      (.Lam y (.Let [(g, .Lam x (.Let [(a, divInt (intLit 10) (.Var y), false)] (addInt (.Var a) (.Var x))), false)]
        (intLit 77)))
      (intLit 0)
    checkUnchanged "no_hoist_div_unknown" prog

  test "no_hoist_unIData" do
    let prog := Expr.App
      (.Lam y (.Let [(g, .Lam x (.Let [(a, unIData (.Var y), false)] (addInt (.Var a) (.Var x))), false)]
        (intLit 55)))
      (bsLit #[1, 2])
    checkUnchanged "no_hoist_unIData" prog

  test "no_hoist_indexByteString_oob" do
    let lamExpr := Expr.Lam x
      (.Let [(a, idxBS (bsLit #[1, 2]) (intLit 5), false)] (addInt (.Var a) (.Var x)))
    let prog := Expr.Let [(g, lamExpr, false)] (intLit 33)
    checkUnchanged "no_hoist_indexByteString" prog

  test "no_hoist_trace_uncalled_and_called" do
    let lamExpr := Expr.Lam x
      (.Let [(a, traceExpr "loop-trace" (intLit 42), false)] (addInt (.Var a) (.Var x)))
    checkAlphaEq "no_hoist_trace_lam" (hoistLoopInvariants lamExpr) lamExpr
    let uncalled := Expr.Let [(g, lamExpr, false)] (intLit 12)
    checkUnchanged "no_hoist_trace_uncalled" uncalled
    let calledTwice := Expr.Let [(g, lamExpr, false)]
      (addInt (.App (.Var g) (intLit 1)) (.App (.Var g) (intLit 2)))
    checkUnchanged "no_hoist_trace_called_twice" calledTwice

  test "no_hoist_depends_on_lam_binder" do
    let e := Expr.Lam x (.Let [(a, addInt (.Var x) (intLit 1), false)] (.Var a))
    checkAlphaEq "no_hoist_dep_lam_ast" (hoistLoopInvariants e) e
    checkSemanticsPreserved "no_hoist_dep_lam" (.App e (intLit 4))

  test "no_hoist_depends_on_fix_binder" do
    let e := Expr.Fix f
      (.Lam n (.Let [(a, .App (.Lam y (.Var f)) (intLit 1), false)] (.App (.Var a) (intLit 0))))
    checkAlphaEq "no_hoist_dep_fix_ast" (hoistLoopInvariants e) e

  test "no_hoist_depends_on_staying_binder" do
    let e := Expr.Lam x
      (.Let [(a, addInt (.Var x) (intLit 1), false), (b, addInt (.Var a) (intLit 2), false)]
        (.Var b))
    checkAlphaEq "no_hoist_dep_staying_ast" (hoistLoopInvariants e) e
    checkSemanticsPreserved "no_hoist_dep_staying" (.App e (intLit 3))

  test "uncalled_lam_pure_vs_total_impure" do
    let pureUncalled := Expr.Let
      [(g, .Lam x (.Let [(a, intLit 42, false)] (.Var a)), false)]
      (intLit 7)
    checkUnchanged "uncalled_pure" pureUncalled
    let impureUncalled := Expr.Let
      [(g, .Lam x (.Let [(a, addInt (intLit 10) (intLit 20), false)] (.Var a)), false)]
      (intLit 7)
    let expectedImpure := Expr.Let
      [(g, .Let [(a, addInt (intLit 10) (intLit 20), false)] (.Lam x (.Var a)), false)]
      (intLit 7)
    -- `g`'s RHS is a Let now, not inside a nested Let directly unless g is bound inside Let;
    -- wait: in `Let [(g, ...)] body`, `hoistLoopInvariantsBindings` does NOT flatten g's RHS into outer Let!
    checkAlphaEq "uncalled_impure_ast" (hoistLoopInvariants impureUncalled) expectedImpure
    checkSemanticsPreserved "uncalled_impure_eval" impureUncalled

  test "shadowed_binder_clears_outer_fact" do
    let e := Expr.Let [(x, iData (intLit 5), false)]
      (.Lam x (.Let [(a, addInt (.Var x) (intLit 1), false)] (.Var a)))
    checkAlphaEq "shadowed_binder_ast" (hoistLoopInvariants e) e
    checkSemanticsPreserved "shadowed_binder_eval" (.App e (intLit 9))

end Test.MIR.Opt.LoopInvariantHoist
