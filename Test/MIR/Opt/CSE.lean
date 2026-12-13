import Test.MIR.Helpers
import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize

namespace Test.MIR.Opt.CSE

open Moist.MIR
open Test.MIR
open Test.Framework

def tests : TestTree := suite "cse" do
  test "cse_dup_app" do
    let e := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false),
                        (b, .App (.Builtin .AddInteger) (.Var x), false)]
                (.App (.Var a) (.Var b))
    let expected := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false)]
                      (.App (.Var a) (.Var a))
    checkPassResult "cse_dup_app" (cse [] e) expected true
  test "cse_no_dup" do
    let e := Expr.Let [(a, .App (.Var f) (.Var x), false),
                        (b, .App (.Var f) (.Var y), false)]
                (.App (.Var a) (.Var b))
    checkPassResult "cse_no_dup" (cse [] e) e false
  test "cse_triple_dup" do
    let e := Expr.Let [(a, .Force (.Builtin .HeadList), false),
                        (b, .Force (.Builtin .HeadList), false),
                        (c, .Force (.Builtin .HeadList), false)]
                (.Constr 0 [.Var a, .Var b, .Var c])
    let expected := Expr.Let [(a, .Force (.Builtin .HeadList), false)]
                      (.Constr 0 [.Var a, .Var a, .Var a])
    checkPassResult "cse_triple_dup" (cse [] e) expected true
  test "cse_dup_var" do
    let e := Expr.Let [(a, .Var x, false), (b, .Var x, false)]
                (.App (.Var a) (.Var b))
    let expected := Expr.Let [(a, .Var x, false)]
                      (.App (.Var a) (.Var a))
    checkPassResult "cse_dup_var" (cse [] e) expected true
  test "cse_dup_delay" do
    let e := Expr.Let [(a, .Delay (.Var x), false), (b, .Delay (.Var x), false)]
                (.App (.Var a) (.Var b))
    let expected := Expr.Let [(a, .Delay (.Var x), false)]
                      (.App (.Var a) (.Var a))
    checkPassResult "cse_dup_delay" (cse [] e) expected true
  test "cse_dup_constr" do
    let e := Expr.Let [(a, .Constr 0 [.Var x, .Var y], false),
                        (b, .Constr 0 [.Var x, .Var y], false)]
                (.App (.Var a) (.Var b))
    let expected := Expr.Let [(a, .Constr 0 [.Var x, .Var y], false)]
                      (.App (.Var a) (.Var a))
    checkPassResult "cse_dup_constr" (cse [] e) expected true
  test "cse_dup_renames_rest" do
    let e := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false),
                        (b, .App (.Builtin .AddInteger) (.Var x), false),
                        (c, .App (.Var g) (.Var b), false)]
                (.Var c)
    let expected := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false),
                               (c, .App (.Var g) (.Var a), false)]
                      (.Var c)
    checkPassResult "cse_dup_renames_rest" (cse [] e) expected true
  test "cse_single_binding" do
    let e := Expr.Let [(a, .App (.Var f) (.Var x), false)] (.Var a)
    checkPassResult "cse_single_binding" (cse [] e) e false
  test "cse_recurse_lam" do
    let e := Expr.Lam z
      (.Let [(a, .App (.Builtin .AddInteger) (.Var z), false), (b, .App (.Builtin .AddInteger) (.Var z), false)]
        (.App (.Var a) (.Var b)))
    let expected := Expr.Lam z
      (.Let [(a, .App (.Builtin .AddInteger) (.Var z), false)]
        (.App (.Var a) (.Var a)))
    checkPassResult "cse_recurse_lam" (cse [] e) expected true
  test "cse_recurse_fix" do
    let e := Expr.Fix g
      (.Let [(a, .Var x, false), (b, .Var x, false)]
        (.App (.Var a) (.Var b)))
    let expected := Expr.Fix g
      (.Let [(a, .Var x, false)]
        (.App (.Var a) (.Var a)))
    checkPassResult "cse_recurse_fix" (cse [] e) expected true
  test "cse_recurse_let_rhs" do
    let e := Expr.Let
      [(c, .Let [(a, .Var x, false), (b, .Var x, false)] (.App (.Var a) (.Var b)), false)]
      (.Var c)
    let expected := Expr.Let
      [(c, .Let [(a, .Var x, false)] (.App (.Var a) (.Var a)), false)]
      (.Var c)
    checkPassResult "cse_recurse_let_rhs" (cse [] e) expected true
  test "cse_recurse_case_alt" do
    let e := Expr.Case (.Var x)
      [.Let [(a, .Var y, false), (b, .Var y, false)] (.App (.Var a) (.Var b))]
    let expected := Expr.Case (.Var x)
      [.Let [(a, .Var y, false)] (.App (.Var a) (.Var a))]
    checkPassResult "cse_recurse_case_alt" (cse [] e) expected true
  test "cse_recurse_delay" do
    let e := Expr.Delay
      (.Let [(a, .Var x, false), (b, .Var x, false)] (.App (.Var a) (.Var b)))
    let expected := Expr.Delay
      (.Let [(a, .Var x, false)] (.App (.Var a) (.Var a)))
    checkPassResult "cse_recurse_delay" (cse [] e) expected true
  test "cse_recurse_app" do
    let e := Expr.App
      (.Let [(a, .Var x, false), (b, .Var x, false)] (.App (.Var a) (.Var b)))
      (.Var y)
    let expected := Expr.App
      (.Let [(a, .Var x, false)] (.App (.Var a) (.Var a)))
      (.Var y)
    checkPassResult "cse_recurse_app" (cse [] e) expected true
  -- Scope-aware: nested Let blocks now deduplicate against outer scope
  test "cse_cross_scope_nested_let" do
    let e := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false)]
      (.Let [(b, .App (.Builtin .AddInteger) (.Var x), false)]
        (.App (.Var a) (.Var b)))
    let expected := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false)]
      (.App (.Var a) (.Var a))
    checkPassResult "cse_cross_scope_nested_let" (cse [] e) expected true
  -- Scope-aware: case alternative deduplicates against outer binding
  test "cse_cross_scope_case_alt" do
    let e := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false)]
      (.Case (.Var y)
        [.Let [(b, .App (.Builtin .AddInteger) (.Var x), false)] (.App (.Var a) (.Var b))])
    let expected := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false)]
      (.Case (.Var y) [.App (.Var a) (.Var a)])
    checkPassResult "cse_cross_scope_case_alt" (cse [] e) expected true
  -- Scope-aware: Lam body deduplicates against outer binding
  test "cse_cross_scope_lam" do
    let e := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false)]
      (.Lam z
        (.Let [(b, .App (.Builtin .AddInteger) (.Var x), false)] (.App (.Var b) (.Var z))))
    let expected := Expr.Let [(a, .App (.Builtin .AddInteger) (.Var x), false)]
      (.Lam z (.App (.Var a) (.Var z)))
    checkPassResult "cse_cross_scope_lam" (cse [] e) expected true
  -- filterSeen: Lam binder shadows variable used in seen RHS — no false match
  test "cse_lam_shadows_seen_rhs" do
    -- outer: a = f x. Then Lam x rebinds x, so "f x" inside means different x.
    let e := Expr.Let [(a, .App (.Var f) (.Var x), false)]
      (.Lam x
        (.Let [(b, .App (.Var f) (.Var x), false)] (.Var b)))
    -- b = f x inside the lambda refers to the lambda's x, NOT the outer x.
    -- So b should NOT be deduplicated against a.
    checkPassResult "cse_lam_shadows_seen_rhs" (cse [] e) e false
  test "cse_atom_var" do
    let (r, ch) := cse [] (.Var x)
    checkAlphaEq "cse_atom_var" r (.Var x)
    check "cse_atom_var_unchanged" (!ch)
  test "cse_dup_pure_case" do
    let scrutCase := Expr.Case (.Var x)
      [.Lam y (.Lam z (.App (.App (.Builtin .AddInteger) (.Var y)) (.Var z))),
       .Lam y (.Constr 0 [.Var y])]
    let e := Expr.Let [(a, scrutCase, false), (b, scrutCase, false)]
                (.App (.Var a) (.Var b))
    let expected := Expr.Let [(a, scrutCase, false)]
                      (.App (.Var a) (.Var a))
    checkPassResult "cse_dup_pure_case" (cse [] e) expected true
  test "cse_no_dup_case_trace_alt" do
    let traceLit := Expr.Lit (.String "hi", .AtomicType .TypeString)
    let traceCase := Expr.Case (.Var x)
      [.Lam y (.App (.App (.Force (.Builtin .Trace)) traceLit) (.Var y))]
    let e := Expr.Let [(a, traceCase, false), (b, traceCase, false)]
                (.App (.Var a) (.Var b))
    checkPassResult "cse_no_dup_case_trace_alt" (cse [] e) e false
  test "cse_no_dup_case_unknown_app_alt" do
    let appCase := Expr.Case (.Var x) [.Lam y (.App (.Var g) (.Var y))]
    let e := Expr.Let [(a, appCase, false), (b, appCase, false)]
                (.App (.Var a) (.Var b))
    checkPassResult "cse_no_dup_case_unknown_app_alt" (cse [] e) e false
  test "cse_no_dup_case_var_alt_trace" do
    let boom : Expr := .App (.App (.Force (.Builtin .Trace))
      (.Lit (.String "boom", .AtomicType .TypeString))) (.Var y)
    let caseExpr := Expr.Case (.Constr 0 [intLit 1]) [.Var g]
    let e := Expr.Lam g (.Let [(a, caseExpr, false), (b, caseExpr, false)]
      (.Constr 0 [.Var a, .Var b]))
    checkPassResult "cse_no_dup_case_var_alt_trace" (cse [] e) e false
    let app := Expr.App e (.Lam y boom)
    let origObs ← Soundness.tracedObservation app
    let optObs ← Soundness.tracedObservation (Expr.App (cse [] e).1 (.Lam y boom))
    checkEq "cse_no_dup_case_var_alt_trace_obs" optObs origObs
    checkEq "cse_no_dup_case_var_alt_trace_msgs" optObs.2 ["boom", "boom"]
  test "cse_no_dup_case_fix_alt_trace" do
    let boom : Expr := .App (.App (.Force (.Builtin .Trace))
      (.Lit (.String "boom", .AtomicType .TypeString))) (.Var y)
    let caseExpr := Expr.Case (.Constr 0 [intLit 1]) [.Fix f (.Lam y boom)]
    let e := Expr.Let [(a, caseExpr, false), (b, caseExpr, false)] (.Constr 0 [.Var a, .Var b])
    checkPassResult "cse_no_dup_case_fix_alt_trace" (cse [] e) e false
    let origObs ← Soundness.tracedObservation e
    let optObs ← Soundness.tracedObservation (cse [] e).1
    checkEq "cse_no_dup_case_fix_alt_trace_obs" optObs origObs
    checkEq "cse_no_dup_case_fix_alt_trace_msgs" optObs.2 ["boom", "boom"]
  test "cse_no_dup_case_force_trace_alt" do
    let strBoom := Expr.Lit (.String "boom", .AtomicType .TypeString)
    let caseExpr := Expr.Case (.Constr 0 [strBoom, intLit 1]) [.Force (.Builtin .Trace)]
    let e := Expr.Let [(a, caseExpr, false), (b, caseExpr, false)] (.Constr 0 [.Var a, .Var b])
    checkPassResult "cse_no_dup_case_force_trace_alt" (cse [] e) e false
    let origObs ← Soundness.tracedObservation e
    let optObs ← Soundness.tracedObservation (cse [] e).1
    checkEq "cse_no_dup_case_force_trace_alt_obs" optObs origObs
    checkEq "cse_no_dup_case_force_trace_alt_msgs" optObs.2 ["boom", "boom"]
  test "cse_no_dup_case_let_lam_alt_trace" do
    let boom : Expr := .App (.App (.Force (.Builtin .Trace))
      (.Lit (.String "boom", .AtomicType .TypeString))) (.Var y)
    let caseExpr := Expr.Case (.Constr 0 [intLit 1])
      [.Let [(z, intLit 0, false)] (.Lam y boom)]
    let e := Expr.Let [(a, caseExpr, false), (b, caseExpr, false)] (.Constr 0 [.Var a, .Var b])
    checkPassResult "cse_no_dup_case_let_lam_alt_trace" (cse [] e) e false
    let origObs ← Soundness.tracedObservation e
    let optObs ← Soundness.tracedObservation (cse [] e).1
    checkEq "cse_no_dup_case_let_lam_alt_trace_obs" optObs origObs
    checkEq "cse_no_dup_case_let_lam_alt_trace_msgs" optObs.2 ["boom", "boom"]
  test "cse_no_dup_case_app_lam_lam_alt_trace" do
    let boom : Expr := .App (.App (.Force (.Builtin .Trace))
      (.Lit (.String "boom", .AtomicType .TypeString))) (.Var y)
    let caseExpr := Expr.Case (.Constr 0 [intLit 1])
      [.App (.Lam z (.Lam y boom)) (intLit 0)]
    let e := Expr.Let [(a, caseExpr, false), (b, caseExpr, false)] (.Constr 0 [.Var a, .Var b])
    checkPassResult "cse_no_dup_case_app_lam_lam_alt_trace" (cse [] e) e false
    let origObs ← Soundness.tracedObservation e
    let optObs ← Soundness.tracedObservation (cse [] e).1
    checkEq "cse_no_dup_case_app_lam_lam_alt_trace_obs" optObs origObs
    checkEq "cse_no_dup_case_app_lam_lam_alt_trace_msgs" optObs.2 ["boom", "boom"]
  test "cse_no_dup_case_overapplied_var_alt_trace" do
    let boom : Expr := .App (.App (.Force (.Builtin .Trace))
      (.Lit (.String "boom", .AtomicType .TypeString))) (.Var y)
    let caseExpr := Expr.Case (.Constr 0 [.Lam y boom, intLit 1]) [.Lam z (.Var z)]
    let e := Expr.Let [(a, caseExpr, false), (b, caseExpr, false)] (.Constr 0 [.Var a, .Var b])
    checkPassResult "cse_no_dup_case_overapplied_var_alt_trace" (cse [] e) e false
    let origObs ← Soundness.tracedObservation e
    let optObs ← Soundness.tracedObservation (cse [] e).1
    checkEq "cse_no_dup_case_overapplied_var_alt_trace_obs" optObs origObs
    checkEq "cse_no_dup_case_overapplied_var_alt_trace_msgs" optObs.2 ["boom", "boom"]

end Test.MIR.Opt.CSE
