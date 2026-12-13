import Moist.MIR.Optimize.Advanced.CaseWrapperFactor
import Moist.MIR.Lower
import Moist.Plutus.Eval
import Test.Framework
import Test.MIR.Helpers
import Test.MIR.Opt.Soundness

namespace Test.MIR.Opt.CaseWrapperFactor

open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.CaseWrapperFactor
open Moist.Plutus.Term
open Moist.Plutus.Eval (evalTerm)
open Test.Framework
open Test.MIR
open Test.MIR.Opt.Soundness

private def p : VarId := ⟨12, .source, "p"⟩
private def u : VarId := ⟨13, .source, "u"⟩
private def s : VarId := ⟨14, .source, "s"⟩
private def k : VarId := ⟨15, .source, "k"⟩
private def h : VarId := ⟨16, .source, "h"⟩
private def t : VarId := ⟨17, .source, "t"⟩

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def strLit (sv : String) : Expr :=
  .Lit (.String sv, .AtomicType .TypeString)

private def bsLit (bytes : Array UInt8) : Expr :=
  .Lit (.ByteString (ByteArray.mk bytes), .AtomicType .TypeByteString)

private def dataInt (val : Int) : Expr :=
  .App (.Builtin .IData) (intLit val)

private def mkNilDataExpr : Expr :=
  .App (.Builtin .MkNilData) unitLit

private def mkConsDataExpr (hd tl : Expr) : Expr :=
  .App (.App (.Force (.Builtin .MkCons)) hd) tl

private def addExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) e1) e2

private def subExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) e1) e2

private def mulExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .MultiplyInteger) e1) e2

private def eqIntExpr (e1 e2 : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) e1) e2

private def traceExpr (msg : String) (v : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit msg)) v

private def emptyValueLit : Expr :=
  .Lit (.Value [], .AtomicType .TypeValue)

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
  | r1, r2 =>
    throw (.userError s!"FAIL: {name} plutuz outcome mismatch\n  orig: {repr r1}\n  opt:  {repr r2}")

private def checkCekTrace (name : String) (orig opt : Expr) : IO Unit := do
  let resOrig ← tracedObservation orig
  let resOpt ← tracedObservation opt
  unless resOrig == resOpt do
    throw (.userError s!"FAIL: {name} CEK traced observation mismatch\n  orig: {repr resOrig}\n  opt:  {repr resOpt}")

private def checkUnchanged (name : String) (e : Expr) : IO Unit := do
  checkAlphaEq s!"{name}_core" (factorCaseWrappersCore e) e
  checkAlphaEq s!"{name}_full" (factorCaseWrappers e) e

def tests : TestTree := suite "case-wrapper-factor" do

  -- ## Positive Rule 1: Unary final builtin wrapper

  test "rule1_unary_0force_bool_idata" do
    let e := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Builtin .IData) (.Var x),
          .App (.Builtin .IData) (.Var y)
        ])
    let opt := factorCaseWrappers e
    let expected := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.App (.Builtin .IData) (.Case (.Var b) [.Var x, .Var y]))
    checkAlphaEq "rule1_0force_ast" opt expected
    for pv in [0, 1] do
      let cOrig := .App (.App (.App e (intLit pv)) (intLit 11)) (intLit 22)
      let cOpt := .App (.App (.App opt (intLit pv)) (intLit 11)) (intLit 22)
      checkPlutuzMatch s!"rule1_0force_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule1_0force_p{pv}_cek" cOrig cOpt

  test "rule1_unary_1force_headList_with_error_arm" do
    let hd := Expr.Force (.Builtin .HeadList)
    let e := .Lam p <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .Error,
          .App hd (.Var x)
        ])
    let opt := factorCaseWrappers e
    let expected := .Lam p <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.App hd (.Case (.Var b) [.Error, .Var x]))
    checkAlphaEq "rule1_1force_ast" opt expected
    let xs := mkConsDataExpr (dataInt 77) mkNilDataExpr
    for pv in [0, 1] do
      let cOrig := .App (.App e (intLit pv)) xs
      let cOpt := .App (.App opt (intLit pv)) xs
      checkPlutuzOutcome s!"rule1_1force_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule1_1force_p{pv}_cek" cOrig cOpt

  test "rule1_unary_2force_fstPair_bool" do
    let fstP := Expr.Force (.Force (.Builtin .FstPair))
    let e := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App fstP (.Var x),
          .App fstP (.Var y)
        ])
    let opt := factorCaseWrappers e
    let expected := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.App fstP (.Case (.Var b) [.Var x, .Var y]))
    checkAlphaEq "rule1_2force_ast" opt expected
    let p1 := .App (.App (.Builtin .MkPairData) (dataInt 10)) (dataInt 20)
    let p2 := .App (.App (.Builtin .MkPairData) (dataInt 30)) (dataInt 40)
    for pv in [0, 1] do
      let cOrig := .App (.App (.App e (intLit pv)) p1) p2
      let cOpt := .App (.App (.App opt (intLit pv)) p1) p2
      checkPlutuzMatch s!"rule1_2force_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule1_2force_p{pv}_cek" cOrig cOpt

  test "rule1_integer_scrut_three_arms_and_oob_negative" do
    let e := .Lam p <| .Lam x <| .Lam y <| .Lam z <|
      .Let [(n, addExpr (.Var p) (intLit 0), false)]
        (.Case (.Var n) [
          .App (.Builtin .UnIData) (.Var x),
          .Error,
          .App (.Builtin .UnIData) (.Var z)
        ])
    let opt := factorCaseWrappers e
    let expected := .Lam p <| .Lam x <| .Lam y <| .Lam z <|
      .Let [(n, addExpr (.Var p) (intLit 0), false)]
        (.App (.Builtin .UnIData) (.Case (.Var n) [.Var x, .Error, .Var z]))
    checkAlphaEq "rule1_int_ast" opt expected
    for pv in [-1, 0, 1, 2, 5] do
      let cOrig := .App (.App (.App (.App e (intLit pv)) (dataInt 100)) (dataInt 200)) (dataInt 300)
      let cOpt := .App (.App (.App (.App opt (intLit pv)) (dataInt 100)) (dataInt 200)) (dataInt 300)
      checkPlutuzOutcome s!"rule1_int_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule1_int_p{pv}_cek" cOrig cOpt

  -- ## Positive Rule 2: Unary `.Constr tag [arg_i]` wrapper

  test "rule2_unary_constr_and_error_arm" do
    let e := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .Constr 3 [.Var x],
          .Constr 3 [.Var y]
        ])
    let opt := factorCaseWrappers e
    let expected := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Constr 3 [.Case (.Var b) [.Var x, .Var y]])
    checkAlphaEq "rule2_constr_ast" opt expected
    for pv in [0, 1] do
      let cOrig := .App (.App (.App e (intLit pv)) (intLit 7)) (intLit 9)
      let cOpt := .App (.App (.App opt (intLit pv)) (intLit 7)) (intLit 9)
      checkPlutuzMatch s!"rule2_constr_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule2_constr_p{pv}_cek" cOrig cOpt

    let eErr := .Lam p <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .Constr 2 [.Var x],
          .Error
        ])
    let optErr := factorCaseWrappers eErr
    let expErr := .Lam p <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Constr 2 [.Case (.Var b) [.Var x, .Error]])
    checkAlphaEq "rule2_constr_err_ast" optErr expErr
    for pv in [0, 1] do
      let cOrig := .App (.App eErr (intLit pv)) (intLit 42)
      let cOpt := .App (.App optErr (intLit pv)) (intLit 42)
      checkPlutuzOutcome s!"rule2_constr_err_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule2_constr_err_p{pv}_cek" cOrig cOpt

  -- ## Positive Rule 3: Binary builtin wrapper with identical pure atom

  test "rule3_binary_left_lit_and_var" do
    let eLit := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          addExpr (intLit 10) (.Var x),
          addExpr (intLit 10) (.Var y)
        ])
    let optLit := factorCaseWrappers eLit
    let expLit := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (addExpr (intLit 10) (.Case (.Var b) [.Var x, .Var y]))
    checkAlphaEq "rule3_left_lit_ast" optLit expLit
    for pv in [0, 1] do
      let cOrig := .App (.App (.App eLit (intLit pv)) (intLit 3)) (intLit 4)
      let cOpt := .App (.App (.App optLit (intLit pv)) (intLit 3)) (intLit 4)
      checkPlutuzMatch s!"rule3_left_lit_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule3_left_lit_p{pv}_cek" cOrig cOpt

    let eVar := .Lam p <| .Lam a <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          subExpr (.Var a) (.Var x),
          subExpr (.Var a) (.Var y)
        ])
    let optVar := factorCaseWrappers eVar
    let expVar := .Lam p <| .Lam a <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (subExpr (.Var a) (.Case (.Var b) [.Var x, .Var y]))
    checkAlphaEq "rule3_left_var_ast" optVar expVar
    for pv in [0, 1] do
      let cOrig := .App (.App (.App (.App eVar (intLit pv)) (intLit 100)) (intLit 3)) (intLit 4)
      let cOpt := .App (.App (.App (.App optVar (intLit pv)) (intLit 100)) (intLit 3)) (intLit 4)
      checkPlutuzMatch s!"rule3_left_var_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule3_left_var_p{pv}_cek" cOrig cOpt

  test "rule3_binary_right_lit_and_var_with_error" do
    -- With `.Error` arm and non-atom left arg (`traceExpr`), Rule 3b factors right `fixed` (`.Var a`)
    let lhs := traceExpr "rhs_arm" (.Var x)
    let eRightErr := .Lam p <| .Lam a <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .Error,
          subExpr lhs (.Var a)
        ])
    let optRightErr := factorCaseWrappers eRightErr
    let expRightErr := .Lam p <| .Lam a <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (subExpr (.Case (.Var b) [.Error, lhs]) (.Var a))
    checkAlphaEq "rule3_right_var_err_ast" optRightErr expRightErr
    for pv in [0, 1] do
      let cOrig := .App (.App (.App eRightErr (intLit pv)) (intLit 5)) (intLit 50)
      let cOpt := .App (.App (.App optRightErr (intLit pv)) (intLit 5)) (intLit 50)
      checkPlutuzOutcome s!"rule3_right_var_err_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule3_right_var_err_p{pv}_cek" cOrig cOpt

    -- Multi-layer Rule 3b: `subExpr (addExpr x 1) a` with `.Error` factors both layers
    let eRightMulti := .Lam p <| .Lam a <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .Error,
          subExpr (addExpr (.Var x) (intLit 1)) (.Var a)
        ])
    let optRightMulti := factorCaseWrappers eRightMulti
    let expRightMulti := .Lam p <| .Lam a <| .Lam x <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (subExpr (addExpr (.Case (.Var b) [.Error, .Var x]) (intLit 1)) (.Var a))
    checkAlphaEq "rule3_right_multi_ast" optRightMulti expRightMulti
    for pv in [0, 1] do
      let cOrig := .App (.App (.App eRightMulti (intLit pv)) (intLit 5)) (intLit 50)
      let cOpt := .App (.App (.App optRightMulti (intLit pv)) (intLit 5)) (intLit 50)
      checkPlutuzOutcome s!"rule3_right_multi_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule3_right_multi_p{pv}_cek" cOrig cOpt

    -- Two pure-atom left arms with identical right `.Lit` `fixed`
    let eRightLit := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          subExpr (.Var x) (intLit 5),
          subExpr (.Var y) (intLit 5)
        ])
    let optRightLit := factorCaseWrappers eRightLit
    let expRightLit := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (subExpr (.Case (.Var b) [.Var x, .Var y]) (intLit 5))
    checkAlphaEq "rule3_right_lit_ast" optRightLit expRightLit
    for pv in [0, 1] do
      let cOrig := .App (.App (.App eRightLit (intLit pv)) (intLit 50)) (intLit 60)
      let cOpt := .App (.App (.App optRightLit (intLit pv)) (intLit 50)) (intLit 60)
      checkPlutuzMatch s!"rule3_right_lit_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule3_right_lit_p{pv}_cek" cOrig cOpt

    -- 1-force binary builtin (`MkCons`)
    let eCons := .Lam p <| .Lam h <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          mkConsDataExpr (.Var h) (.Var x),
          mkConsDataExpr (.Var h) (.Var y)
        ])
    let optCons := factorCaseWrappers eCons
    let expCons := .Lam p <| .Lam h <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (mkConsDataExpr (.Var h) (.Case (.Var b) [.Var x, .Var y]))
    checkAlphaEq "rule3_1force_mkCons_ast" optCons expCons
    for pv in [0, 1] do
      let cOrig := .App (.App (.App (.App eCons (intLit pv)) (dataInt 9)) mkNilDataExpr)
        (mkConsDataExpr (dataInt 1) mkNilDataExpr)
      let cOpt := .App (.App (.App (.App optCons (intLit pv)) (dataInt 9)) mkNilDataExpr)
        (mkConsDataExpr (dataInt 1) mkNilDataExpr)
      checkPlutuzMatch s!"rule3_1force_mkCons_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"rule3_1force_mkCons_p{pv}_cek" cOrig cOpt

  test "scrut_erroring_and_tracing_preserved" do
    -- `scrut` is `knownInteger` (`AddInteger (trace ...) 0`) that emits a trace, with Rule 3a `.Var` fixed
    let tracedScrut := addExpr (traceExpr "scrut_tr" (.Var p)) (intLit 0)
    let eTrace := .Lam p <| .Lam a <| .Lam x <| .Lam y <|
      .Let [(n, tracedScrut, false)]
        (.Case (.Var n) [
          mulExpr (.Var a) (traceExpr "arm0" (.Var x)),
          mulExpr (.Var a) (traceExpr "arm1" (.Var y))
        ])
    let optTrace := factorCaseWrappers eTrace
    let expTrace := .Lam p <| .Lam a <| .Lam x <| .Lam y <|
      .Let [(n, tracedScrut, false)]
        (mulExpr (.Var a) (.Case (.Var n) [
          traceExpr "arm0" (.Var x),
          traceExpr "arm1" (.Var y)
        ]))
    checkAlphaEq "scrut_trace_ast" optTrace expTrace
    for pv in [-1, 0, 1, 2] do
      let cOrig := .App (.App (.App (.App eTrace (intLit pv)) (intLit 6)) (intLit 7)) (intLit 8)
      let cOpt := .App (.App (.App (.App optTrace (intLit pv)) (intLit 6)) (intLit 7)) (intLit 8)
      checkPlutuzOutcome s!"scrut_trace_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"scrut_trace_p{pv}_cek" cOrig cOpt

    -- Direct `Case` scrutinee that traces and is `knownBoolean` (without binding `scrut` in a `Let`)
    let directTracedBool := Expr.Case (traceExpr "direct_scrut_tr" (.Var b)) [boolLit false, boolLit true]
    let eDirectTrace := .Lam p <| .Lam a <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case directTracedBool [
          mulExpr (.Var a) (traceExpr "d_arm0" (.Var x)),
          mulExpr (.Var a) (traceExpr "d_arm1" (.Var y))
        ])
    let optDirectTrace := factorCaseWrappers eDirectTrace
    let expDirectTrace := .Lam p <| .Lam a <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (mulExpr (.Var a) (.Case directTracedBool [
          traceExpr "d_arm0" (.Var x),
          traceExpr "d_arm1" (.Var y)
        ]))
    checkAlphaEq "direct_scrut_trace_ast" optDirectTrace expDirectTrace
    for pv in [0, 1] do
      let cOrig := .App (.App (.App (.App eDirectTrace (intLit pv)) (intLit 6)) (intLit 7)) (intLit 8)
      let cOpt := .App (.App (.App (.App optDirectTrace (intLit pv)) (intLit 6)) (intLit 7)) (intLit 8)
      checkPlutuzMatch s!"direct_scrut_trace_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"direct_scrut_trace_p{pv}_cek" cOrig cOpt

    -- `scrut` directly traces and then errors (division by zero) inside `AddInteger` (`knownInteger`)
    let divZero := .App (.App (.Builtin .DivideInteger) (intLit 1)) (intLit 0)
    let errScrut := addExpr (traceExpr "before_err" divZero) (intLit 0)
    let eScrutErr := .Lam a <| .Lam x <| .Lam y <|
      (.Case errScrut [
        addExpr (.Var a) (traceExpr "unreachable0" (.Var x)),
        addExpr (.Var a) (traceExpr "unreachable1" (.Var y))
      ])
    let optScrutErr := factorCaseWrappers eScrutErr
    let expScrutErr := .Lam a <| .Lam x <| .Lam y <|
      (addExpr (.Var a) (.Case errScrut [
        traceExpr "unreachable0" (.Var x),
        traceExpr "unreachable1" (.Var y)
      ]))
    checkAlphaEq "scrut_err_ast" optScrutErr expScrutErr
    let cOrigErr := .App (.App (.App eScrutErr (intLit 10)) (intLit 1)) (intLit 2)
    let cOptErr := .App (.App (.App optScrutErr (intLit 10)) (intLit 1)) (intLit 2)
    checkPlutuzOutcome "scrut_err_plutuz" cOrigErr cOptErr
    checkCekTrace "scrut_err_cek" cOrigErr cOptErr

  test "multi_layer_nested_wrappers_one_pass" do
    let e := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .Constr 0 [.App (.Builtin .IData) (.Var x)],
          .Constr 0 [.App (.Builtin .IData) (.Var y)]
        ])
    let opt := factorCaseWrappers e
    let expected := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Constr 0 [.App (.Builtin .IData) (.Case (.Var b) [.Var x, .Var y])])
    checkAlphaEq "multi_layer_ast" opt expected
    for pv in [0, 1] do
      let cOrig := .App (.App (.App e (intLit pv)) (intLit 1)) (intLit 2)
      let cOpt := .App (.App (.App opt (intLit pv)) (intLit 1)) (intLit 2)
      checkPlutuzMatch s!"multi_layer_p{pv}_plutuz" cOrig cOpt
      checkCekTrace s!"multi_layer_p{pv}_cek" cOrig cOpt

  -- ## Negative Guard Tests

  test "guard_multifield_constr_scrut_not_factored" do
    let e1 := .Let [(c, .Constr 0 [intLit 1, intLit 2], false)]
      (.Case (.Var c) [
        .Lam x (.Lam y (.App (.Builtin .IData) (.Var x))),
        .Lam x (.Lam y (.App (.Builtin .IData) (.Var y)))
      ])
    let e2 := .Let [(c, .Constr 0 [intLit 1, intLit 2], false)]
      (.Case (.Var c) [
        .App (.Builtin .IData) (.Var a),
        .App (.Builtin .IData) (.Var b)
      ])
    checkUnchanged "guard_constr_lams" e1
    checkUnchanged "guard_constr_direct" e2

  test "guard_list_and_pair_scrut_not_factored" do
    let eList := .Lam x <| .Lam y <|
      .Let [(s, mkNilDataExpr, false)]
        (.Case (.Var s) [
          .App (.Builtin .IData) (.Var x),
          .App (.Builtin .IData) (.Var y)
        ])
    let ePair := .Lam x <| .Lam y <|
      .Let [(s, .App (.Builtin .UnConstrData) (dataInt 0), false)]
        (.Case (.Var s) [
          .App (.Builtin .IData) (.Var x),
          .App (.Builtin .IData) (.Var y)
        ])
    checkUnchanged "guard_list_scrut" eList
    checkUnchanged "guard_pair_scrut" ePair

  test "guard_all_lits_unwrapped_not_factored" do
    let eRule1 := .Lam p <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [dataInt 1, dataInt 2])
    let eRule1WithErr := .Lam p <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [.Error, dataInt 2])
    let eRule2 := .Lam p <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [.Constr 1 [intLit 10], .Constr 1 [intLit 20]])
    let eRule3 := .Lam p <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [addExpr (intLit 1) (intLit 2), addExpr (intLit 1) (intLit 3)])
    checkUnchanged "guard_all_lits_r1" eRule1
    checkUnchanged "guard_all_lits_r1_err" eRule1WithErr
    checkUnchanged "guard_all_lits_r2" eRule2
    checkUnchanged "guard_all_lits_r3" eRule3

  test "guard_noIntoCasePingPong_not_factored" do
    let eUnI := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Builtin .UnIData) (dataInt 1),
          .App (.Builtin .UnIData) (.App (.Builtin .IData) (.Var y))
        ])
    let eUnConstr := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Builtin .UnConstrData) (.App (.App (.Builtin .ConstrData) (intLit 0)) (.Var x)),
          .App (.Builtin .UnConstrData) (.App (.App (.Builtin .ConstrData) (intLit 1)) (.Var y))
        ])
    let eHeadList := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Force (.Builtin .HeadList)) (mkConsDataExpr (.Var x) mkNilDataExpr),
          .App (.Force (.Builtin .HeadList)) mkNilDataExpr
        ])
    let eFstPair := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Force (.Force (.Builtin .FstPair))) (.App (.App (.Builtin .MkPairData) (.Var x)) (.Var y)),
          .Error
        ])
    let eLenBS := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Builtin .LengthOfByteString) (.App (.App (.Builtin .ReplicateByte) (intLit 4)) (.Var x)),
          .App (.Builtin .LengthOfByteString) (.App (.Builtin .EncodeUtf8) (.Var y))
        ])
    let eLenArr := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Builtin .LengthOfArray) (.App (.Force (.Builtin .ListToArray)) (.Var x)),
          .App (.Builtin .LengthOfArray) (.App (.Force (.Builtin .ListToArray)) (.Var y))
        ])
    let eUnVal := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.Builtin .UnValueData) (.App (.Builtin .ValueData) (.Var x)),
          .App (.Builtin .UnValueData) (.App (.Builtin .ValueData) emptyValueLit)
        ])
    let eEqData := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.App (.Builtin .EqualsData) (.App (.Builtin .IData) (.Var x))) (.Lit (.Data (.I 0), .AtomicType .TypeData)),
          .App (.App (.Builtin .EqualsData) (.App (.Builtin .BData) (.Var y))) (.Lit (.Data (.I 0), .AtomicType .TypeData))
        ])
    checkUnchanged "guard_pingpong_unidata" eUnI
    checkUnchanged "guard_pingpong_unconstrdata" eUnConstr
    checkUnchanged "guard_pingpong_headlist" eHeadList
    checkUnchanged "guard_pingpong_fstpair" eFstPair
    checkUnchanged "guard_pingpong_lenbs" eLenBS
    checkUnchanged "guard_pingpong_lenarr" eLenArr
    checkUnchanged "guard_pingpong_unval" eUnVal
    checkUnchanged "guard_pingpong_eqdata" eEqData

  test "guard_passthrough_and_trace_builtins_not_factored" do
    let eTrace := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          traceExpr "msg" (.Var x),
          traceExpr "msg" (.Var y)
        ])
    let eChooseUnit := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.App (.Force (.Builtin .ChooseUnit)) unitLit) (.Var x),
          .App (.App (.Force (.Builtin .ChooseUnit)) unitLit) (.Var y)
        ])
    let eIte := .Lam p <| .Lam a <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          .App (.App (.App (.Force (.Builtin .IfThenElse)) (.Var a)) (.Var x)) (.Var y),
          .App (.App (.App (.Force (.Builtin .IfThenElse)) (.Var a)) (.Var y)) (.Var x)
        ])
    checkUnchanged "guard_trace_not_factored" eTrace
    checkUnchanged "guard_chooseUnit_not_factored" eChooseUnit
    checkUnchanged "guard_ite_not_factored" eIte

  test "guard_mismatched_wrappers_nonatom_and_branch_counts" do
    let eDiffTag := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [.Constr 0 [.Var x], .Constr 1 [.Var y]])
    let eArity2 := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [.Constr 0 [.Var x, .Var y], .Constr 0 [.Var y, .Var x]])
    let eNonAtomFixed := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          addExpr (addExpr (intLit 1) (intLit 2)) (.Var x),
          addExpr (addExpr (intLit 1) (intLit 2)) (.Var y)
        ])
    let eMixedSlots := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          addExpr (intLit 1) (.Var x),
          addExpr (.Var y) (intLit 1)
        ])
    let eBoolLen3 := .Lam p <| .Lam x <| .Lam y <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [dataInt 1, .App (.Builtin .IData) (.Var x), .App (.Builtin .IData) (.Var y)])
    let eAllErr := .Let [(n, intLit 0, false)] (.Case (.Var n) [.Error, .Error])
    checkUnchanged "guard_diff_tag" eDiffTag
    checkUnchanged "guard_constr_arity2" eArity2
    checkUnchanged "guard_nonatom_fixed" eNonAtomFixed
    checkUnchanged "guard_mixed_slots" eMixedSlots
    checkUnchanged "guard_bool_len3" eBoolLen3
    checkUnchanged "guard_all_error" eAllErr

  test "guard_shadowed_binders_in_lam_fix_let_case" do
    -- `x` is bound to `boolLit true` in outer `Let`, then shadowed by `.Lam x`, `.Fix x`, `.Let`, `Case` `.Lam`
    let eLam := .Let [(x, boolLit true, false)]
      (.Lam x (.Case (.Var x) [
        .App (.Builtin .IData) (.Var a),
        .App (.Builtin .IData) (.Var b)
      ]))
    let eFix := .Let [(x, boolLit true, false)]
      (.Fix x (.Lam y (.Case (.Var x) [
        .App (.Builtin .IData) (.Var y),
        .App (.Builtin .IData) (.Var b)
      ])))
    let eLet := .Let [(x, boolLit true, false), (x, .Constr 0 [], false)]
      (.Case (.Var x) [
        .App (.Builtin .IData) (.Var a),
        .App (.Builtin .IData) (.Var b)
      ])
    let eCaseLam := .Let [(x, boolLit true, false)]
      (.Case (.Constr 0 [intLit 1]) [
        .Lam x (.Case (.Var x) [
          .App (.Builtin .IData) (.Var a),
          .App (.Builtin .IData) (.Var b)
        ])
      ])
    checkAlphaEq "guard_shadow_lam_core" (factorCaseWrappersCore eLam) eLam
    checkAlphaEq "guard_shadow_fix_core" (factorCaseWrappersCore eFix) eFix
    checkAlphaEq "guard_shadow_let_core" (factorCaseWrappersCore eLet) eLet
    checkAlphaEq "guard_shadow_caselam_core" (factorCaseWrappersCore eCaseLam) eCaseLam
    checkAlphaEq "guard_shadow_let_full" (factorCaseWrappers eLet) eLet

  -- ## Fix & Idempotency Tests

  test "fix_body_factoring_and_outer_lam_preserved" do
    let loop := .Fix f <| .Lam p <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (.Case (.Var b) [
          addExpr (intLit 10) (.App (.Var f) (subExpr (.Var p) (intLit 1))),
          addExpr (intLit 10) (intLit 0)
        ])
    let opt := factorCaseWrappers loop
    let expected := .Fix f <| .Lam p <|
      .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
        (addExpr (intLit 10) (.Case (.Var b) [
          .App (.Var f) (subExpr (.Var p) (intLit 1)),
          intLit 0
        ]))
    checkAlphaEq "fix_body_ast" opt expected
    let cOrig := .App loop (intLit 3)
    let cOpt := .App opt (intLit 3)
    checkPlutuzMatch "fix_body_plutuz" cOrig cOpt
    checkCekTrace "fix_body_cek" cOrig cOpt

  test "idempotency" do
    let samples : List Expr := [
      .Lam p <| .Lam x <| .Lam y <|
        .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
          (.Case (.Var b) [.App (.Builtin .IData) (.Var x), .App (.Builtin .IData) (.Var y)]),
      .Lam p <| .Lam x <| .Lam y <|
        .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
          (.Case (.Var b) [.Constr 3 [.Var x], .Constr 3 [.Var y]]),
      .Lam p <| .Lam a <| .Lam x <| .Lam y <|
        .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
          (.Case (.Var b) [subExpr (.Var a) (.Var x), subExpr (.Var a) (.Var y)]),
      .Lam p <| .Lam x <| .Lam y <|
        .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
          (.Case (.Var b) [
            .Constr 0 [.App (.Builtin .IData) (.Var x)],
            .Constr 0 [.App (.Builtin .IData) (.Var y)]
          ]),
      .Fix f <| .Lam p <|
        .Let [(b, eqIntExpr (.Var p) (intLit 0), false)]
          (.Case (.Var b) [
            addExpr (intLit 10) (.App (.Var f) (subExpr (.Var p) (intLit 1))),
            addExpr (intLit 10) (intLit 0)
          ])
    ]
    for (sample, i) in samples.zipIdx do
      let once := factorCaseWrappers sample
      let twice := factorCaseWrappers once
      checkAlphaEq s!"idempotent_{i}" twice once

end Test.MIR.Opt.CaseWrapperFactor
