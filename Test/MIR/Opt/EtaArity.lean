import Moist.MIR.Optimize.Advanced.EtaArity
import Moist.MIR.Lower
import Moist.Plutus.Eval
import Test.Framework
import Test.MIR.Helpers
import Test.MIR.Opt.Soundness

namespace Test.MIR.Opt.EtaArity

open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.EtaArity
open Moist.Plutus.Term
open Moist.Plutus.Eval (evalTerm)
open Test.Framework
open Test.MIR
open Test.MIR.Opt.Soundness

private def r : VarId := ⟨12, .source, "r"⟩
private def h : VarId := ⟨13, .source, "h"⟩
private def loop : VarId := ⟨14, .source, "loop"⟩
private def u : VarId := ⟨15, .source, "u"⟩

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def bsLit (bytes : Array UInt8) : Expr :=
  .Lit (.ByteString (ByteArray.mk bytes), .AtomicType .TypeByteString)

private def addExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) e1) e2

private def subExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) e1) e2

private def mulExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .MultiplyInteger) e1) e2

private def eqIntExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) e1) e2

private def traceExpr (msg : String) (e : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit msg)) e

private def checkPlutuzOutcome (name : String) (orig opt : Expr) : IO Unit := do
  let tm1 ← match lowerExpr orig with
    | .ok tm => pure tm
    | .error err => throw (.userError s!"FAIL: {name}_orig lowering failed: {repr err}")
  let tm2 ← match lowerExpr opt with
    | .ok tm => pure tm
    | .error err => throw (.userError s!"FAIL: {name}_opt lowering failed: {repr err}")
  match (← evalTerm tm1), (← evalTerm tm2) with
  | .ok r1, .ok r2 =>
    unless r1.term == r2.term do
      throw (.userError s!"FAIL: {name} plutuz mismatch\n  orig: {repr r1.term}\n  opt:  {repr r2.term}")
  | .error _, .error _ => pure ()
  | res1, res2 =>
    throw (.userError s!"FAIL: {name} plutuz outcome mismatch\n  orig: {repr res1}\n  opt:  {repr res2}")

private def checkCekTrace (name : String) (orig opt : Expr) : IO Unit := do
  let resOrig ← tracedObservation orig
  let resOpt ← tracedObservation opt
  unless resOrig == resOpt do
    throw (.userError s!"FAIL: {name} CEK trace mismatch\n  orig: {repr resOrig}\n  opt:  {repr resOpt}")

private def checkIdempotent (name : String) (e : Expr) : IO Unit := do
  let once := etaReduceArity e
  let twice := etaReduceArity once
  checkAlphaEq s!"{name}_idempotent" twice once

private def checkOptAndEquiv (name : String) (e expected : Expr)
    (wrapClosed : Expr → Expr := id) : IO Unit := do
  let opt := etaReduceArity e
  checkAlphaEq s!"{name}_ast" opt expected
  checkIdempotent name e
  let cOrig := wrapClosed e
  let cOpt := wrapClosed opt
  checkPlutuzOutcome s!"{name}_plutuz" cOrig cOpt
  checkCekTrace s!"{name}_cek" cOrig cOpt

private def checkUnchangedAndEquiv (name : String) (e : Expr)
    (wrapClosed : Expr → Expr := id) : IO Unit := do
  let opt := etaReduceArity e
  checkAlphaEq s!"{name}_unchanged" opt e
  checkIdempotent name e
  let cOrig := wrapClosed e
  let cOpt := wrapClosed opt
  checkPlutuzOutcome s!"{name}_plutuz" cOrig cOpt
  checkCekTrace s!"{name}_cek" cOrig cOpt

def tests : TestTree := suite "eta-arity" do

  -- ## Positive Tests

  test "pos_lam_2arg_builtin" do
    let e := Expr.Lam a (.Lam b (addExpr (.Var a) (.Var b)))
    let expected := Expr.Builtin .AddInteger
    checkOptAndEquiv "pos_lam_2arg_builtin" e expected
      (fun fn => .App (.App fn (intLit 10)) (intLit 32))

  test "pos_lam_3arg_builtin" do
    let e := Expr.Lam a (.Lam b (.Lam c
      (.App (.App (.App (.Builtin .SliceByteString) (.Var a)) (.Var b)) (.Var c))))
    let expected := Expr.Builtin .SliceByteString
    checkOptAndEquiv "pos_lam_3arg_builtin" e expected
      (fun fn => .App (.App (.App fn (intLit 1)) (intLit 2)) (bsLit #[65, 66, 67, 68]))

  test "pos_lam_2arg_nested_lam" do
    let innerLam := Expr.Lam x (.Lam y (subExpr (.Var y) (.Var x)))
    let e := Expr.Lam a (.Lam b (.App (.App innerLam (.Var a)) (.Var b)))
    checkOptAndEquiv "pos_lam_2arg_nested_lam" e innerLam
      (fun fn => .App (.App fn (intLit 3)) (intLit 10))

  test "pos_lam_3arg_nested_lam" do
    let innerLam := Expr.Lam x (.Lam y (.Lam z (addExpr (mulExpr (.Var x) (.Var y)) (.Var z))))
    let e := Expr.Lam a (.Lam b (.Lam c
      (.App (.App (.App innerLam (.Var a)) (.Var b)) (.Var c))))
    checkOptAndEquiv "pos_lam_3arg_nested_lam" e innerLam
      (fun fn => .App (.App (.App fn (intLit 4)) (intLit 5)) (intLit 6))

  test "pos_let_aliased_lam_2arg" do
    let lamRhs := Expr.Lam x (.Lam y (subExpr (.Var y) (.Var x)))
    let e := Expr.Let [(f, lamRhs, false)]
      (.Lam a (.Lam b (.App (.App (.Var f) (.Var a)) (.Var b))))
    let expected := Expr.Let [(f, lamRhs, false)] (.Var f)
    checkOptAndEquiv "pos_let_aliased_lam_2arg" e expected
      (fun fn => .App (.App fn (intLit 3)) (intLit 10))

  test "pos_let_aliased_lam_3arg" do
    let lamRhs := Expr.Lam x (.Lam y (.Lam z (addExpr (.Var x) (subExpr (.Var y) (.Var z)))))
    let e := Expr.Let [(f, lamRhs, false)]
      (.Lam a (.Lam b (.Lam c (.App (.App (.App (.Var f) (.Var a)) (.Var b)) (.Var c)))))
    let expected := Expr.Let [(f, lamRhs, false)] (.Var f)
    checkOptAndEquiv "pos_let_aliased_lam_3arg" e expected
      (fun fn => .App (.App (.App fn (intLit 2)) (intLit 9)) (intLit 4))

  test "pos_let_aliased_fix_2arg" do
    let fixRhs := Expr.Fix r (.Lam x (.Lam y
      (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
        (eqIntExpr (.Var x) (intLit 0)))
        (.Delay (.Var y)))
        (.Delay (.App (.App (.Var r) (subExpr (.Var x) (intLit 1))) (addExpr (.Var y) (.Var x))))))))
    let e := Expr.Let [(f, fixRhs, false)]
      (.Lam a (.Lam b (.App (.App (.Var f) (.Var a)) (.Var b))))
    let expected := Expr.Let [(f, fixRhs, false)] (.Var f)
    checkOptAndEquiv "pos_let_aliased_fix_2arg" e expected
      (fun fn => .App (.App fn (intLit 4)) (intLit 0))

  test "pos_partial_builtin_addInteger_var" do
    let e := Expr.Let [(f, .Builtin .AddInteger, false)]
      (.Lam a (.App (.App (.Var f) (intLit 1)) (.Var a)))
    let expected := Expr.Let [(f, .Builtin .AddInteger, false)]
      (.App (.Var f) (intLit 1))
    checkOptAndEquiv "pos_partial_builtin_addInteger_var" e expected
      (fun fn => .App fn (intLit 41))

  test "pos_partial_builtin_addInteger_1" do
    let rhs := Expr.App (.Builtin .AddInteger) (intLit 1)
    let e := Expr.Let [(f, rhs, false)] (.Lam a (.App (.Var f) (.Var a)))
    let expected := Expr.Let [(f, rhs, false)] (.Var f)
    checkOptAndEquiv "pos_partial_builtin_addInteger_1" e expected
      (fun fn => .App fn (intLit 41))

  test "pos_partial_builtin_totalWithFacts_arg" do
    let arg := addExpr (.Var n) (intLit 5)
    let rhs := Expr.App (.Builtin .AddInteger) arg
    let e := Expr.Let [(n, intLit 10, false), (f, rhs, false)]
      (.Lam a (.App (.Var f) (.Var a)))
    let expected := Expr.Let [(n, intLit 10, false), (f, rhs, false)] (.Var f)
    checkOptAndEquiv "pos_partial_builtin_totalWithFacts_arg" e expected
      (fun fn => .App fn (intLit 27))

  test "pos_force_builtin_ifThenElse" do
    let ite := Expr.Force (.Builtin .IfThenElse)
    let e := Expr.Lam c (.Lam t1 (.Lam t2
      (.App (.App (.App ite (.Var c)) (.Var t1)) (.Var t2))))
    checkOptAndEquiv "pos_force_builtin_ifThenElse" e ite
      (fun fn => .App (.App (.App fn (boolLit true)) (intLit 7)) (intLit 9))

  test "pos_app_lam_partial" do
    let innerLam := Expr.Lam x (.Lam y (subExpr (.Var y) (.Var x)))
    let e := Expr.Lam a (.App (.App innerLam (intLit 5)) (.Var a))
    let expected := Expr.App innerLam (intLit 5)
    checkOptAndEquiv "pos_app_lam_partial" e expected
      (fun fn => .App fn (intLit 12))

  test "pos_case_arms" do
    let e := Expr.Case (eqIntExpr (intLit 1) (intLit 1))
      [Expr.Lam a (.Lam b (subExpr (.Var a) (.Var b))),
       Expr.Lam a (.Lam b (addExpr (.Var a) (.Var b)))]
    let expected := Expr.Case (eqIntExpr (intLit 1) (intLit 1))
      [.Builtin .SubtractInteger, .Builtin .AddInteger]
    checkOptAndEquiv "pos_case_arms" e expected
      (fun fn => .App (.App fn (intLit 20)) (intLit 22))

  test "pos_case_arm_with_binders_and_outer_let" do
    let e := Expr.Let [(g, .Builtin .AddInteger, false)]
      (.Case (.Constr 0 [intLit 99])
        [Expr.Lam v (.Lam a (.Lam b (addExpr (.Var a) (.Var b)))),
         Expr.Lam v (.Lam a (.App (.App (.Var g) (intLit 1)) (.Var a)))])
    let expected := Expr.Let [(g, .Builtin .AddInteger, false)]
      (.Case (.Constr 0 [intLit 99])
        [Expr.Lam v (.Builtin .AddInteger),
         Expr.Lam v (.App (.Var g) (intLit 1))])
    checkOptAndEquiv "pos_case_arm_with_binders_and_outer_let" e expected
      (fun fn => .App (.App fn (intLit 41)) (intLit 1))

  test "pos_case_arm_1_with_binders_and_outer_let" do
    let e := Expr.Let [(g, .Builtin .AddInteger, false)]
      (.Case (.Constr 1 [intLit 99])
        [Expr.Lam v (.Lam a (.Lam b (addExpr (.Var a) (.Var b)))),
         Expr.Lam v (.Lam a (.App (.App (.Var g) (intLit 1)) (.Var a)))])
    let expected := Expr.Let [(g, .Builtin .AddInteger, false)]
      (.Case (.Constr 1 [intLit 99])
        [Expr.Lam v (.Builtin .AddInteger),
         Expr.Lam v (.App (.Var g) (intLit 1))])
    checkOptAndEquiv "pos_case_arm_1_with_binders_and_outer_let" e expected
      (fun fn => .App fn (intLit 41))

  -- ## Negative Guard Tests

  test "neg_fix_preserves_outer_lam" do
    let e := Expr.Fix r (.Lam x (.App (.App (.Builtin .AddInteger) (intLit 1)) (.Var x)))
    checkUnchangedAndEquiv "neg_fix_preserves_outer_lam" e
      (fun fn => .App fn (intLit 41))

  test "neg_fix_preserves_outer_lam_let_aliased" do
    let e := Expr.Let [(g, .Lam y (.Var y), false)]
      (.Fix r (.Lam x (.App (.Var g) (.Var x))))
    checkUnchangedAndEquiv "neg_fix_preserves_outer_lam_let_aliased" e
      (fun fn => .App fn (intLit 42))

  test "neg_app_fn_error_arg" do
    let e := Expr.Lam x (.App (.App (.Builtin .AddInteger) .Error) (.Var x))
    checkUnchangedAndEquiv "neg_app_fn_error_arg" e
      (fun fn => .Let [(h, fn, false)] (intLit 42))

  test "neg_app_fn_trace_arg" do
    let tracedArg := traceExpr "boom" (intLit 1)
    let e := Expr.Lam x (.App (.App (.Builtin .AddInteger) tracedArg) (.Var x))
    checkUnchangedAndEquiv "neg_app_fn_trace_arg" e
      (fun fn => .Let [(h, fn, false)] (intLit 42))
    let (_, msgs) ← tracedObservation (.Let [(h, etaReduceArity e, false)] (intLit 42))
    checkEq "neg_app_fn_trace_arg_no_boom" msgs []

  test "neg_app_fn_diverge_arg" do
    let loopDef := Expr.Fix r (.Lam z (.App (.Var r) (.Var z)))
    let e := Expr.Let [(loop, loopDef, false)]
      (.Lam x (.App (.App (.Builtin .AddInteger) (.App (.Var loop) (intLit 0))) (.Var x)))
    checkUnchangedAndEquiv "neg_app_fn_diverge_arg" e
      (fun fn => .Let [(h, fn, false)] (intLit 42))

  test "neg_x_free_in_fn" do
    let e := Expr.Lam x (.App (.App (.Builtin .AddInteger) (.Var x)) (.Var x))
    checkUnchangedAndEquiv "neg_x_free_in_fn" e
      (fun fn => .App fn (intLit 21))

  test "neg_arity0_var" do
    let e := Expr.Lam f (.Lam x (.App (.Var f) (.Var x)))
    checkUnchangedAndEquiv "neg_arity0_var" e
      (fun fn => .App (.App fn (.Builtin .LengthOfByteString)) (bsLit #[1, 2, 3]))

  test "neg_arity1_applied_to_2_lams" do
    let e := Expr.Let [(f, .Lam x (.Var x), false)]
      (.Lam a (.Lam b (.App (.App (.Var f) (.Var a)) (.Var b))))
    checkUnchangedAndEquiv "neg_arity1_applied_to_2_lams" e
      (fun fn => .App (.App fn (.Lam z (.Var z))) (intLit 42))

  test "neg_shadowed_lam" do
    let e := Expr.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
      (.Lam f (.Lam x (.App (.Var f) (.Var x))))
    checkUnchangedAndEquiv "neg_shadowed_lam" e
      (fun fn => .App (.App fn (.Lam z (.Var z))) (intLit 42))

  test "neg_shadowed_fix" do
    let e := Expr.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
      (.Fix f (.Lam x (.App (.Var f) (.Var x))))
    checkUnchangedAndEquiv "neg_shadowed_fix" e
      (fun fn => .Let [(h, fn, false)] (intLit 42))

  test "neg_shadowed_let" do
    let e := Expr.Let
      [(f, .App (.Builtin .AddInteger) (intLit 1), false),
       (f, intLit 99, false)]
      (.Lam x (.App (.Var f) (.Var x)))
    checkUnchangedAndEquiv "neg_shadowed_let" e
      (fun fn => .Let [(h, fn, false)] (intLit 42))

  test "neg_shadowed_case_arm" do
    let e := Expr.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
      (.Case (.Constr 0 [intLit 7])
        [.Lam f (.Lam x (.App (.Var f) (.Var x)))])
    checkUnchangedAndEquiv "neg_shadowed_case_arm" e
      (fun fn => .App fn (intLit 1))

  test "neg_param_mismatch" do
    let e := Expr.Lam y (.Lam x (.App (.App (.Builtin .AddInteger) (intLit 1)) (.Var y)))
    checkUnchangedAndEquiv "neg_param_mismatch" e
      (fun fn => .App (.App fn (intLit 41)) (intLit 0))

  test "neg_var_bound_to_error_let" do
    let e := Expr.Let [(u, intLit 0, false), (f, .App (.Builtin .AddInteger) .Error, false)]
      (.Lam x (.App (.Var f) (.Var x)))
    checkUnchangedAndEquiv "neg_var_bound_to_error_let" e
      (fun fn => fn)

  test "neg_let_shadow_var_same_uid_freshened" do
    -- Duplicate source binder `f` gets freshened by uniqueOptimizationBinders;
    -- semantic behavior and non-reduction of the shadowed inner binder must hold.
    let e := Expr.Let [(f, .App (.Builtin .AddInteger) (intLit 1), false)]
      (.Lam f (.Lam x (.App (.Var f) (.Var x))))
    let opt := etaReduceArity e
    checkIdempotent "neg_let_shadow_var_same_uid_freshened" e
    checkPlutuzOutcome "neg_let_shadow_var_same_uid_freshened_plutuz"
      (.App (.App e (.Lam z (.Var z))) (intLit 42))
      (.App (.App opt (.Lam z (.Var z))) (intLit 42))
    checkCekTrace "neg_let_shadow_var_same_uid_freshened_cek"
      (.App (.App e (.Lam z (.Var z))) (intLit 42))
      (.App (.App opt (.Lam z (.Var z))) (intLit 42))

end Test.MIR.Opt.EtaArity
