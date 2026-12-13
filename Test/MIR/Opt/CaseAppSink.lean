import Moist.MIR.Optimize.Advanced.CaseAppSink
import Moist.MIR.Lower
import Moist.Plutus.Eval
import Test.Framework
import Test.MIR.Helpers
import Test.MIR.Opt.Soundness

namespace Test.MIR.Opt.CaseAppSink

open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.CaseAppSink
open Moist.Plutus.Term
open Moist.Plutus.Eval (evalTerm)
open Test.Framework
open Test.MIR
open Test.MIR.Opt.Soundness

private def p : VarId := ⟨12, .source, "p"⟩
private def u : VarId := ⟨13, .source, "u"⟩

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataInt (k : Int) : Expr :=
  .App (.Builtin .IData) (intLit k)

private def mkNilDataExpr : Expr :=
  .App (.Builtin .MkNilData) unitLit

private def mkConsDataExpr (h t : Expr) : Expr :=
  .App (.App (.Force (.Builtin .MkCons)) h) t

private def addExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) e1) e2

private def traceIntExpr (msg : String) (v : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String msg, .AtomicType .TypeString))) v

private def bigPureArg : Expr :=
  addExpr (addExpr (intLit 1) (intLit 2)) (addExpr (intLit 3) (addExpr (intLit 4) (intLit 5)))

private def evalPlutus (name : String) (e : Expr) : IO (Moist.Plutus.Eval.EvalResult) := do
  let term ← match lowerExpr e with
    | .ok tm => pure tm
    | .error err => throw (.userError s!"FAIL: {name} lowering failed: {repr err}")
  match ← evalTerm term with
  | .ok res => pure res
  | .error (err, _, msg) => throw (.userError s!"FAIL: {name} plutuz eval failed: {err} {msg}")

private def checkPlutuzMatch (name : String) (orig opt : Expr) : IO Unit := do
  let r1 ← evalPlutus s!"{name}_orig" orig
  let r2 ← evalPlutus s!"{name}_opt" opt
  unless r1.term == r2.term do
    throw (.userError s!"FAIL: {name} plutuz mismatch\n  orig: {repr r1.term}\n  opt:  {repr r2.term}")

private def checkCekTrace (name : String) (orig opt : Expr) : IO Unit := do
  let resOrig ← tracedObservation orig
  let resOpt ← tracedObservation opt
  unless resOrig == resOpt do
    throw (.userError s!"FAIL: {name} CEK traced observation mismatch\n  orig: {repr resOrig}\n  opt:  {repr resOpt}")

private def checkUnchanged (name : String) (e : Expr) : IO Unit := do
  let res := sinkCaseAppsCore e
  checkAlphaEq s!"{name}_core" res e
  let full := sinkCaseApps e
  checkAlphaEq s!"{name}_full" full e

def tests : TestTree := suite "case-app-sink" do

  -- ## Positive Rule 1: `.App (.Case scrut alts) arg`

  test "rule1_unit_var_arg" do
    let scrut := unitLit
    let alts := [Expr.Lam x (addExpr (.Var x) (intLit 1))]
    let input := .App (.Case scrut alts) (.Var a)
    let wrapped := .Lam a input
    let expected := .Lam a (.Case scrut [.App (.Lam x (addExpr (.Var x) (intLit 1))) (.Var a)])
    let actual := sinkCaseApps wrapped
    checkAlphaEq "rule1_unit_var_arg_ast" actual expected
    let closedOrig := .App wrapped (intLit 41)
    let closedOpt := .App actual (intLit 41)
    checkPlutuzMatch "rule1_unit_var_arg_plutuz" closedOrig closedOpt
    checkCekTrace "rule1_unit_var_arg_cek" closedOrig closedOpt

  test "rule1_bool_two_alts_pure_nonvar" do
    let e := .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Lam x (addExpr (.Var x) (intLit 1)),
          .Lam y (addExpr (.Var y) (intLit 2))
        ]) (intLit 10))
    let opt := sinkCaseApps e
    let expected := .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Lam x (addExpr (.Var x) (intLit 1))) (intLit 10),
          .App (.Lam y (addExpr (.Var y) (intLit 2))) (intLit 10)
        ])
    checkAlphaEq "rule1_bool_two_alts_ast" opt expected
    for pv in [0, 1] do
      let cOrig := .App e (intLit pv)
      let cOpt := .App opt (intLit pv)
      checkPlutuzMatch s!"rule1_bool_p{pv}" cOrig cOpt
      checkCekTrace s!"rule1_bool_p{pv}_cek" cOrig cOpt

  test "rule1_bool_single_non_error_zero_dup_tracing_arg" do
    -- Zero duplication (`countP (· != .Error) ≤ 1`) allows even tracing/var args
    let arg := traceIntExpr "eval_arg" (.Var a)
    let e := .Lam p <| .Lam a <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Error,
          .Lam x (addExpr (.Var x) (intLit 5))
        ]) arg)
    let opt := sinkCaseApps e
    let expected := .Lam p <| .Lam a <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.Case (.Var b) [
          .Error,
          .App (.Lam x (addExpr (.Var x) (intLit 5))) arg
        ])
    checkAlphaEq "rule1_bool_zero_dup_ast" opt expected
    for pv in [0, 1] do
      let cOrig := .App (.App e (intLit pv)) (intLit 7)
      let cOpt := .App (.App opt (intLit pv)) (intLit 7)
      checkCekTrace s!"rule1_bool_zero_dup_p{pv}_cek" cOrig cOpt
    -- Non-error case (p = 0 -> Bool true -> index 1) also matches Plutuz
    checkPlutuzMatch "rule1_bool_zero_dup_ok"
      (.App (.App e (intLit 0)) (intLit 7))
      (.App (.App opt (intLit 0)) (intLit 7))

  test "rule1_int_three_alts" do
    let e := .Lam p <|
      .Let [(n, addExpr (.Var p) (intLit 0), false)]
        (.App (.Case (.Var n) [
          .Lam x (addExpr (.Var x) (intLit 10)),
          .Lam y (addExpr (.Var y) (intLit 20)),
          .Lam z (addExpr (.Var z) (intLit 30))
        ]) (intLit 5))
    let opt := sinkCaseApps e
    let expected := .Lam p <|
      .Let [(n, addExpr (.Var p) (intLit 0), false)]
        (.Case (.Var n) [
          .App (.Lam x (addExpr (.Var x) (intLit 10))) (intLit 5),
          .App (.Lam y (addExpr (.Var y) (intLit 20))) (intLit 5),
          .App (.Lam z (addExpr (.Var z) (intLit 30))) (intLit 5)
        ])
    checkAlphaEq "rule1_int_three_alts_ast" opt expected
    for pv in [0, 1, 2, 5] do
      checkCekTrace s!"rule1_int_p{pv}_cek" (.App e (intLit pv)) (.App opt (intLit pv))
    for pv in [0, 1, 2] do
      checkPlutuzMatch s!"rule1_int_p{pv}_plutuz" (.App e (intLit pv)) (.App opt (intLit pv))

  -- ## Positive Rule 2: `.Force (.Case scrut alts)`

  test "rule2_unit_delay_unwrap" do
    let e := .Let [(u, unitLit, false)] (.Force (.Case (.Var u) [.Delay (intLit 42)]))
    let opt := sinkCaseApps e
    let expected := .Let [(u, unitLit, false)] (.Case (.Var u) [intLit 42])
    checkAlphaEq "rule2_unit_ast" opt expected
    checkPlutuzMatch "rule2_unit_plutuz" e opt
    checkCekTrace "rule2_unit_cek" e opt

  test "rule2_list_cons_and_nil_unwrap" do
    let eCons := .Let [(n, mkNilDataExpr, false),
                       (w, mkConsDataExpr (dataInt 41) (.Var n), false)]
      (.Force (.Case (.Var w) [
        .Lam a (.Lam b (.Delay (addExpr (.App (.Builtin .UnIData) (.Var a)) (intLit 1)))),
        .Delay (intLit 99)
      ]))
    let optCons := sinkCaseApps eCons
    let expCons := .Let [(n, mkNilDataExpr, false),
                         (w, mkConsDataExpr (dataInt 41) (.Var n), false)]
      (.Case (.Var w) [
        .Lam a (.Lam b (addExpr (.App (.Builtin .UnIData) (.Var a)) (intLit 1))),
        intLit 99
      ])
    checkAlphaEq "rule2_list_cons_ast" optCons expCons
    checkPlutuzMatch "rule2_list_cons_plutuz" eCons optCons
    checkCekTrace "rule2_list_cons_cek" eCons optCons

    let eNil := .Let [(n, mkNilDataExpr, false)]
      (.Force (.Case (.Var n) [
        .Lam a (.Lam b (.Delay (addExpr (.App (.Builtin .UnIData) (.Var a)) (intLit 1)))),
        .Delay (intLit 99)
      ]))
    let optNil := sinkCaseApps eNil
    let expNil := .Let [(n, mkNilDataExpr, false)]
      (.Case (.Var n) [
        .Lam a (.Lam b (addExpr (.App (.Builtin .UnIData) (.Var a)) (intLit 1))),
        intLit 99
      ])
    checkAlphaEq "rule2_list_nil_ast" optNil expNil
    checkPlutuzMatch "rule2_list_nil_plutuz" eNil optNil
    checkCekTrace "rule2_list_nil_cek" eNil optNil

  test "rule2_constructor_pair_unwrap" do
    let e := .Let [(c, .App (.Builtin .UnConstrData)
        (.App (.App (.Builtin .ConstrData) (intLit 7))
          (mkConsDataExpr (dataInt 10) (mkConsDataExpr (dataInt 20) mkNilDataExpr))), false)]
      (.Force (.Case (.Var c) [
        .Lam a (.Lam b (.Delay (addExpr (.Var a) (.App (.Builtin .UnIData) (.App (.Force (.Builtin .HeadList)) (.Var b))))))
      ]))
    let opt := sinkCaseApps e
    let expected := .Let [(c, .App (.Builtin .UnConstrData)
        (.App (.App (.Builtin .ConstrData) (intLit 7))
          (mkConsDataExpr (dataInt 10) (mkConsDataExpr (dataInt 20) mkNilDataExpr))), false)]
      (.Case (.Var c) [
        .Lam a (.Lam b (addExpr (.Var a) (.App (.Builtin .UnIData) (.App (.Force (.Builtin .HeadList)) (.Var b)))))
      ])
    checkAlphaEq "rule2_pair_ast" opt expected
    checkPlutuzMatch "rule2_pair_plutuz" e opt
    checkCekTrace "rule2_pair_cek" e opt

  test "rule2_shapeOf_constr_single_and_multitag" do
    -- Single tag 0 with 2 fields
    let eSingle := .Let [(c, .Constr 0 [intLit 10, intLit 20], false)]
      (.Force (.Case (.Var c) [.Lam x (.Lam y (.Delay (addExpr (.Var x) (.Var y))))]))
    let optSingle := sinkCaseApps eSingle
    let expSingle := .Let [(c, .Constr 0 [intLit 10, intLit 20], false)]
      (.Case (.Var c) [.Lam x (.Lam y (addExpr (.Var x) (.Var y)))])
    checkAlphaEq "rule2_shape_single_ast" optSingle expSingle
    checkPlutuzMatch "rule2_shape_single_plutuz" eSingle optSingle
    checkCekTrace "rule2_shape_single_cek" eSingle optSingle

    -- Multi-tag shape via Case producing Constr 0 [x] or Constr 1 [x, y]
    let eMulti := .Lam p <|
      .Let [(v, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false),
            (c, .Case (.Var v) [
              .Constr 0 [intLit 5],
              .Constr 1 [intLit 10, intLit 20]
            ], false)]
        (.Force (.Case (.Var c) [
          .Lam x (.Delay (addExpr (.Var x) (intLit 1))),
          .Lam a (.Lam b (.Delay (addExpr (.Var a) (.Var b))))
        ]))
    let optMulti := sinkCaseApps eMulti
    let expMulti := .Lam p <|
      .Let [(v, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false),
            (c, .Case (.Var v) [
              .Constr 0 [intLit 5],
              .Constr 1 [intLit 10, intLit 20]
            ], false)]
        (.Case (.Var c) [
          .Lam x (addExpr (.Var x) (intLit 1)),
          .Lam a (.Lam b (addExpr (.Var a) (.Var b)))
        ])
    checkAlphaEq "rule2_shape_multi_ast" optMulti expMulti
    for pv in [0, 1] do
      checkPlutuzMatch s!"rule2_shape_multi_p{pv}_plutuz" (.App eMulti (intLit pv)) (.App optMulti (intLit pv))
      checkCekTrace s!"rule2_shape_multi_p{pv}_cek" (.App eMulti (intLit pv)) (.App optMulti (intLit pv))

  test "rule2_with_error_alt" do
    let e := .Let [(c, .Constr 1 [intLit 3, intLit 4], false)]
      (.Force (.Case (.Var c) [
        .Error,
        .Lam x (.Lam y (.Delay (addExpr (.Var x) (.Var y))))
      ]))
    let opt := sinkCaseApps e
    let expected := .Let [(c, .Constr 1 [intLit 3, intLit 4], false)]
      (.Case (.Var c) [
        .Error,
        .Lam x (.Lam y (addExpr (.Var x) (.Var y)))
      ])
    checkAlphaEq "rule2_with_error_ast" opt expected
    checkPlutuzMatch "rule2_with_error_plutuz" e opt
    checkCekTrace "rule2_with_error_cek" e opt

  test "rule2_then_rule1_chained_one_pass" do
    -- Bottom-up: `.Force (.Case ...)` unwraps `.Delay` first, then outer `.App` sinks `10`
    let e := .Let [(u, unitLit, false)]
      (.App (.Force (.Case (.Var u) [.Delay (.Lam x (addExpr (.Var x) (intLit 1)))])) (intLit 10))
    let opt := sinkCaseApps e
    let expected := .Let [(u, unitLit, false)]
      (.Case (.Var u) [.App (.Lam x (addExpr (.Var x) (intLit 1))) (intLit 10)])
    checkAlphaEq "rule2_then_rule1_ast" opt expected
    checkPlutuzMatch "rule2_then_rule1_plutuz" e opt
    checkCekTrace "rule2_then_rule1_cek" e opt

  -- ## Negative Guard Tests

  test "guard_all_error_alts" do
    let e1 := .App (.Case unitLit [.Error]) (intLit 1)
    let e2 := .Force (.Case unitLit [.Error])
    checkUnchanged "guard_all_error_rule1" e1
    checkUnchanged "guard_all_error_rule2" e2

  test "guard_empty_alts" do
    let e1 := .App (.Case unitLit []) (intLit 1)
    let e2 := .Force (.Case unitLit [])
    checkUnchanged "guard_empty_rule1" e1
    checkUnchanged "guard_empty_rule2" e2

  test "guard_no_lam_or_error" do
    let e := .Let [(b, boolLit true, false)]
      (.App (.Case (.Var b) [intLit 1, intLit 2]) (intLit 3))
    checkUnchanged "guard_no_lam_or_error" e

  test "guard_var_arg_on_bool_two_non_error" do
    let e := .Lam p <| .Lam a <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Lam x (addExpr (.Var x) (intLit 1)),
          .Lam y (addExpr (.Var y) (intLit 2))
        ]) (.Var a))
    checkUnchanged "guard_var_arg_bool" e

  test "guard_var_arg_on_int_two_non_error" do
    let e := .Lam p <| .Lam a <|
      .Let [(n, addExpr (.Var p) (intLit 0), false)]
        (.App (.Case (.Var n) [
          .Lam x (addExpr (.Var x) (intLit 1)),
          .Lam y (addExpr (.Var y) (intLit 2))
        ]) (.Var a))
    checkUnchanged "guard_var_arg_int" e

  test "guard_tracing_arg_two_non_error" do
    let arg := traceIntExpr "tr" (intLit 1)
    let e := .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Lam x (addExpr (.Var x) (intLit 1)),
          .Lam y (addExpr (.Var y) (intLit 2))
        ]) arg)
    checkUnchanged "guard_tracing_arg" e

  test "guard_impure_arg_two_non_error" do
    let arg := .App (.App (.Builtin .DivideInteger) (intLit 10)) (intLit 0)
    let e := .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Lam x (addExpr (.Var x) (intLit 1)),
          .Lam y (addExpr (.Var y) (intLit 2))
        ]) arg)
    checkUnchanged "guard_impure_arg" e

  test "guard_oversized_arg_two_non_error" do
    let e := .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Lam x (addExpr (.Var x) (intLit 1)),
          .Lam y (addExpr (.Var y) (intLit 2))
        ]) bigPureArg)
    checkUnchanged "guard_oversized_arg" e

  test "guard_alts_too_long_unit_and_bool" do
    let eUnit := .App (.Case unitLit [.Lam x (.Var x), .Error]) (intLit 1)
    let eBool := .App (.Case (boolLit true) [.Lam x (.Var x), .Lam y (.Var y), .Error]) (intLit 1)
    checkUnchanged "guard_unit_len2" eUnit
    checkUnchanged "guard_bool_len3" eBool

  test "guard_force_alts_too_long_unit_list_pair" do
    let eUnit := .Force (.Case unitLit [.Delay (intLit 1), .Error])
    let eList := .Let [(n, mkNilDataExpr, false)]
      (.Force (.Case (.Var n) [.Lam a (.Lam b (.Delay (intLit 1))), .Delay (intLit 2), .Error]))
    let ePair := .Let [(c, .App (.Builtin .UnConstrData) (.App (.Builtin .IData) (intLit 0)), false)]
      (.Force (.Case (.Var c) [.Lam a (.Lam b (.Delay (intLit 1))), .Error]))
    checkUnchanged "guard_force_unit_len2" eUnit
    checkUnchanged "guard_force_list_len3" eList
    checkUnchanged "guard_force_pair_len2" ePair

  test "guard_force_wrong_arity_and_nondelay" do
    let eListWrongArity := .Let [(n, mkNilDataExpr, false)]
      (.Force (.Case (.Var n) [.Lam a (.Delay (intLit 1)), .Delay (intLit 2)]))
    let eConstrWrongArity := .Let [(c, .Constr 0 [intLit 1, intLit 2], false)]
      (.Force (.Case (.Var c) [.Lam x (.Delay (.Var x))]))
    let eNoDelay := .Let [(c, .Constr 0 [intLit 1], false)]
      (.Force (.Case (.Var c) [.Lam x (.Var x)]))
    checkUnchanged "guard_force_list_arity" eListWrongArity
    checkUnchanged "guard_force_constr_arity" eConstrWrongArity
    checkUnchanged "guard_force_no_delay" eNoDelay

  test "guard_binder_capture_core_vs_full" do
    -- `arg` mentions free `x`, while `alts` binds `x`:
    -- `sinkCaseAppsCore` refuses via `bindersAvoidList`; `sinkCaseApps` alpha-renames first and safely sinks!
    let arg := addExpr (.Var x) (intLit 1)
    let e := .Lam x <| .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Lam x (addExpr (.Var x) (intLit 10)),
          .Lam y (addExpr (.Var y) (intLit 20))
        ]) arg)
    checkAlphaEq "guard_capture_core" (sinkCaseAppsCore e) e
    let opt := sinkCaseApps e
    for pv in [0, 1] do
      let cOrig := .App (.App e (intLit 5)) (intLit pv)
      let cOpt := .App (.App opt (intLit 5)) (intLit pv)
      checkPlutuzMatch s!"guard_capture_full_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"guard_capture_full_p{pv}_cek" cOrig cOpt

  test "guard_shadowed_binder_in_lam_and_fix" do
    let eLam := .Let [(x, unitLit, false)]
      (.Lam x (.App (.Case (.Var x) [.Lam y (.Var y)]) (intLit 5)))
    let eFix := .Let [(x, unitLit, false)]
      (.Fix x (.Lam y (.Force (.Case (.Var x) [.Delay (.Var y)]))))
    checkUnchanged "guard_shadowed_lam" eLam
    checkUnchanged "guard_shadowed_fix" eFix

  -- ## Fix & Idempotency Tests

  test "fix_body_sinking_and_preservation" do
    let arg := Expr.Delay (addExpr (.Var p) (intLit (-1)))
    let loop := .Fix f <| .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.App (.Case (.Var b) [
          .Lam y (.App (.Var f) (.Force (.Var y))),
          .Lam x (addExpr (intLit 100) (.Force (.Var x)))
        ]) arg)
    -- arg has exprSize = 6 ≤ 8, isPure = true, semanticTraceFree = true, non-Var
    let opt := sinkCaseApps loop
    let expected := .Fix f <| .Lam p <|
      .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Lam y (.App (.Var f) (.Force (.Var y)))) arg,
          .App (.Lam x (addExpr (intLit 100) (.Force (.Var x)))) arg
        ])
    checkAlphaEq "fix_body_ast" opt expected
    let cOrig := .App loop (intLit 3)
    let cOpt := .App opt (intLit 3)
    checkPlutuzMatch "fix_body_plutuz" cOrig cOpt
    checkCekTrace "fix_body_cek" cOrig cOpt

  test "idempotency" do
    let samples : List Expr := [
      .App (.Case unitLit [.Lam x (addExpr (.Var x) (intLit 1))]) (intLit 41),
      .Let [(c, .Constr 0 [intLit 1, intLit 2], false)]
        (.Force (.Case (.Var c) [.Lam x (.Lam y (.Delay (addExpr (.Var x) (.Var y))))])),
      .Let [(u, unitLit, false)]
        (.App (.Force (.Case (.Var u) [.Delay (.Lam x (addExpr (.Var x) (intLit 1)))])) (intLit 10)),
      .Lam p <|
        .Let [(b, .App (.App (.Builtin .EqualsInteger) (.Var p)) (intLit 0), false)]
          (.App (.Case (.Var b) [.Lam x (.Var x), .Lam y (addExpr (.Var y) (intLit 1))]) (intLit 5))
    ]
    for (s, i) in samples.zipIdx do
      let once := sinkCaseApps s
      let twice := sinkCaseApps once
      checkAlphaEq s!"idempotent_{i}" twice once

end Test.MIR.Opt.CaseAppSink
