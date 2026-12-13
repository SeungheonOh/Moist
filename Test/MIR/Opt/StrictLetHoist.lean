import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.StrictLetHoist

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.StrictLetHoist

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def traced (message : String) (body : Expr) : Expr :=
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
      ("core", hoistStrictLetsCore expression),
      ("full", hoistStrictLets expression)] do
    let candNative ← nativeObservation (← lowerChecked candidate)
    let candTrace ← Soundness.tracedObservation candidate
    checkEq s!"{label}/{name}/native" candNative baseNative
    check s!"{label}/{name}/trace: expected {repr baseTrace}, got {repr candTrace}"
      (candTrace == baseTrace)

def tests : TestTree := suite "strict-let-hoist" do
  test "positive_app_non_atom_pure_fn_hoists" do
    -- 1. Lam fn
    let appLam := Expr.App
      (.Lam x (add (.Var x) (intLit 1)))
      (.Let [(a, traced "arg-bind" (intLit 10), false)] (.Var a))
    let appLamExpected := Expr.Let
      [(a, traced "arg-bind" (intLit 10), false)]
      (.App (.Lam x (add (.Var x) (intLit 1))) (.Var a))
    checkAlphaEq "core app lam" (hoistStrictLetsCore appLam) appLamExpected
    checkAlphaEq "full app lam" (hoistStrictLets appLam) appLamExpected
    verifyEquivalent "app_lam" appLam

    -- 2. Force (Delay (Lam ...)) fn + multi-binding sequential Let
    let appForceDelay := Expr.App
      (.Force (.Delay (.Lam x (sub (.Var x) (intLit 2)))))
      (.Let [(a, traced "step1" (intLit 5), false),
             (b, traced "step2" (add (.Var a) (intLit 3)), false)]
        (.Var b))
    let appForceDelayExpected := Expr.Let
      [(a, traced "step1" (intLit 5), false),
       (b, traced "step2" (add (.Var a) (intLit 3)), false)]
      (.App (.Force (.Delay (.Lam x (sub (.Var x) (intLit 2))))) (.Var b))
    checkAlphaEq "core app force delay" (hoistStrictLetsCore appForceDelay) appForceDelayExpected
    checkAlphaEq "full app force delay" (hoistStrictLets appForceDelay) appForceDelayExpected
    verifyEquivalent "app_force_delay" appForceDelay

    -- 3. Force (Builtin HeadList) fn
    let nilData : Expr :=
      .Lit (.ConstList (.AtomicType .TypeData) [], .TypeOperator (.TypeList (.AtomicType .TypeData)))
    let consData (h t : Expr) : Expr :=
      .App (.App (.Force (.Builtin .MkCons)) (.App (.Builtin .IData) h)) t
    let appForceBuiltin := Expr.App
      (.Force (.Builtin .HeadList))
      (.Let [(a, traced "head-bind" (intLit 42), false)] (consData (.Var a) nilData))
    let appForceBuiltinExpected := Expr.Let
      [(a, traced "head-bind" (intLit 42), false)]
      (.App (.Force (.Builtin .HeadList)) (consData (.Var a) nilData))
    checkAlphaEq "core app force builtin" (hoistStrictLetsCore appForceBuiltin) appForceBuiltinExpected
    checkAlphaEq "full app force builtin" (hoistStrictLets appForceBuiltin) appForceBuiltinExpected
    verifyEquivalent "app_force_builtin" appForceBuiltin

    -- 4. Nested Let in App argument
    let appNested := Expr.App
      (.Lam x (add (.Var x) (intLit 1)))
      (.Let [(a, traced "n1" (intLit 3), false)]
        (.Let [(b, traced "n2" (add (.Var a) (intLit 4)), false)] (.Var b)))
    let appNestedExpected := Expr.Let
      [(a, traced "n1" (intLit 3), false)]
      (.Let [(b, traced "n2" (add (.Var a) (intLit 4)), false)]
        (.App (.Lam x (add (.Var x) (intLit 1))) (.Var b)))
    checkAlphaEq "core app nested" (hoistStrictLetsCore appNested) appNestedExpected
    checkAlphaEq "full app nested" (hoistStrictLets appNested) appNestedExpected
    verifyEquivalent "app_nested" appNested

    -- 5. Hoisted Error in App argument preserves failure
    let appErr := Expr.App
      (.Lam x (intLit 99))
      (.Let [(a, .Error, false)] (.Var a))
    verifyEquivalent "app_error_bind" appErr

  test "positive_constr_pure_prefix_hoists" do
    -- 1. Pure non-atomic prefix before Let
    let constrMid := Expr.Constr 0
      [intLit 1,
       .Lam x (.Var x),
       .Delay (intLit 2),
       .Let [(a, traced "field-bind" (intLit 10), false)] (add (.Var a) (intLit 3)),
       intLit 99]
    let constrMidExpected := Expr.Let
      [(a, traced "field-bind" (intLit 10), false)]
      (.Constr 0 [intLit 1, .Lam x (.Var x), .Delay (intLit 2), add (.Var a) (intLit 3), intLit 99])
    checkAlphaEq "core constr mid" (hoistStrictLetsCore constrMid) constrMidExpected
    checkAlphaEq "full constr mid" (hoistStrictLets constrMid) constrMidExpected
    verifyEquivalent "constr_mid" constrMid

    -- 2. Multiple hoistable Let fields with pure trace-free middle
    let constrMulti := Expr.Constr 1
      [intLit 1,
       .Let [(a, traced "f1" (intLit 2), false)] (.Var a),
       .Lam x (.Var x),
       .Let [(b, traced "f2" (intLit 3), false)] (.Var b)]
    let constrMultiExpected := Expr.Let
      [(a, traced "f1" (intLit 2), false)]
      (.Let [(b, traced "f2" (intLit 3), false)]
        (.Constr 1 [intLit 1, .Var a, .Lam x (.Var x), .Var b]))
    checkAlphaEq "core constr multi" (hoistStrictLetsCore constrMulti) constrMultiExpected
    checkAlphaEq "full constr multi" (hoistStrictLets constrMulti) constrMultiExpected
    verifyEquivalent "constr_multi" constrMulti

    -- 3. Nested Let inside Constr field
    let constrNested := Expr.Constr 0
      [.Lam x (.Var x),
       .Let [(a, traced "outer" (intLit 4), false)]
         (.Let [(b, traced "inner" (add (.Var a) (intLit 5)), false)] (.Var b))]
    let constrNestedExpected := Expr.Let
      [(a, traced "outer" (intLit 4), false)]
      (.Let [(b, traced "inner" (add (.Var a) (intLit 5)), false)]
        (.Constr 0 [.Lam x (.Var x), .Var b]))
    checkAlphaEq "core constr nested" (hoistStrictLetsCore constrNested) constrNestedExpected
    checkAlphaEq "full constr nested" (hoistStrictLets constrNested) constrNestedExpected
    verifyEquivalent "constr_nested" constrNested

    -- 4. Head Let in Constr
    let constrHead := Expr.Constr 2
      [.Let [(a, traced "head" (intLit 5), false)] (.Var a), intLit 6]
    let constrHeadExpected := Expr.Let
      [(a, traced "head" (intLit 5), false)]
      (.Constr 2 [.Var a, intLit 6])
    checkAlphaEq "core constr head" (hoistStrictLetsCore constrHead) constrHeadExpected
    checkAlphaEq "full constr head" (hoistStrictLets constrHead) constrHeadExpected
    verifyEquivalent "constr_head" constrHead

    -- 5. Error in hoisted Constr Let skips trailing trace in suffix
    let constrErr := Expr.Constr 0
      [intLit 1,
       .Let [(a, .Error, false)] (.Var a),
       traced "never-logged" (intLit 2)]
    verifyEquivalent "constr_error_suffix" constrErr

  test "negative_guards_atomic_impure_tracing" do
    -- 1. Atomic fn (.Var, .Lit, .Builtin) must NOT be rewritten by StrictLetHoist
    let atomicVar := Expr.Let [(f, .Lam x (add (.Var x) (intLit 1)), false)]
      (.App (.Var f) (.Let [(a, traced "arg" (intLit 2), false)] (.Var a)))
    checkAlphaEq "atomic var fn untouched" (hoistStrictLets atomicVar) atomicVar
    verifyEquivalent "atomic_var_fn" atomicVar

    let atomicBuiltin := Expr.App
      (.Builtin .AddInteger)
      (.Let [(a, intLit 1, false)] (.Var a))
    checkAlphaEq "atomic builtin fn untouched" (hoistStrictLets atomicBuiltin) atomicBuiltin

    -- 2. Impure fn in App (.App, .Case, .Fix, .Error)
    let impureAppFn := Expr.App
      (.App (.Builtin .AddInteger) (intLit 1))
      (.Let [(a, traced "arg" (intLit 2), false)] (.Var a))
    checkAlphaEq "impure app fn untouched" (hoistStrictLets impureAppFn) impureAppFn
    verifyEquivalent "impure_app_fn" impureAppFn

    let impureCaseFn := Expr.App
      (.Case (boolLit true) [.Lam x (.Var x), .Lam x (add (.Var x) (intLit 1))])
      (.Let [(a, traced "arg" (intLit 2), false)] (.Var a))
    checkAlphaEq "impure case fn untouched" (hoistStrictLets impureCaseFn) impureCaseFn
    verifyEquivalent "impure_case_fn" impureCaseFn

    let impureFixFn := Expr.App
      (.Fix f (.Lam x (.Var x)))
      (.Let [(a, traced "arg" (intLit 2), false)] (.Var a))
    checkAlphaEq "impure fix fn untouched" (hoistStrictLets impureFixFn) impureFixFn
    verifyEquivalent "impure_fix_fn" impureFixFn

    let errorFn := Expr.App
      .Error
      (.Let [(a, traced "arg" (intLit 2), false)] (.Var a))
    checkAlphaEq "error fn untouched" (hoistStrictLets errorFn) errorFn
    verifyEquivalent "error_fn" errorFn

    -- 3. Tracing fn in App (must evaluate fn trace before arg trace)
    let tracingFn := Expr.App
      (traced "fn-first" (.Lam x (add (.Var x) (intLit 1))))
      (.Let [(a, traced "arg-second" (intLit 2), false)] (.Var a))
    checkAlphaEq "tracing fn untouched" (hoistStrictLets tracingFn) tracingFn
    verifyEquivalent "tracing_fn" tracingFn

    -- 4. Tracing prefix in Constr (must evaluate prefix trace before let trace)
    let tracingConstr := Expr.Constr 0
      [traced "prefix-first" (intLit 1),
       .Let [(a, traced "let-second" (intLit 2), false)] (.Var a)]
    checkAlphaEq "tracing constr prefix untouched" (hoistStrictLets tracingConstr) tracingConstr
    verifyEquivalent "tracing_constr" tracingConstr

    -- 5. Impure prefix in Constr (.App, .Error, .Case)
    let impureConstrApp := Expr.Constr 0
      [.App (.App (.Builtin .AddInteger) (intLit 1)) (intLit 2),
       .Let [(a, traced "let-second" (intLit 3), false)] (.Var a)]
    checkAlphaEq "impure app constr prefix untouched"
      (hoistStrictLets impureConstrApp) impureConstrApp
    verifyEquivalent "impure_constr_app" impureConstrApp

    let impureConstrErr := Expr.Constr 0
      [.Error,
       .Let [(a, traced "never" (intLit 3), false)] (.Var a)]
    checkAlphaEq "error constr prefix untouched"
      (hoistStrictLets impureConstrErr) impureConstrErr
    verifyEquivalent "impure_constr_err" impureConstrErr

    let impureConstrCase := Expr.Constr 0
      [.Case (boolLit true) [intLit 1, intLit 2],
       .Let [(a, traced "let-second" (intLit 3), false)] (.Var a)]
    checkAlphaEq "case constr prefix untouched"
      (hoistStrictLets impureConstrCase) impureConstrCase
    verifyEquivalent "impure_constr_case" impureConstrCase

    -- 6. Non-pure field after hoisted Let blocks later Let in Constr
    let blockedLaterLet := Expr.Constr 0
      [intLit 1,
       .Let [(a, traced "first-let" (intLit 2), false)] (.App (.Builtin .AddInteger) (.Var a)),
       .Let [(b, traced "second-let" (intLit 3), false)] (.Var b)]
    let blockedLaterLetExpected := Expr.Let
      [(a, traced "first-let" (intLit 2), false)]
      (.Constr 0
        [intLit 1,
         .App (.Builtin .AddInteger) (.Var a),
         .Let [(b, traced "second-let" (intLit 3), false)] (.Var b)])
    checkAlphaEq "partial constr hoist stops at impure result"
      (hoistStrictLets blockedLaterLet) blockedLaterLetExpected

  test "capture_guards_and_freshening" do
    -- 1. App: binder `a` collides with free `a` in `fn`
    let appCapture := Expr.Let [(a, intLit 100, false)]
      (.App (.Lam x (add (.Var x) (.Var a)))
        (.Let [(a, traced "inner-a" (intLit 5), false)] (.Var a)))
    let appCore := hoistStrictLetsCore appCapture
    let appFull := hoistStrictLets appCapture
    check "core refuses app capture" (!alphaEq appCore appFull)
    verifyEquivalent "app_capture" appCapture

    -- 2. Constr prefix collision: binder `a` collides with free `a` in prefix
    let constrPrefixCapture := Expr.Let [(a, intLit 100, false)]
      (.Constr 0
        [.Lam x (add (.Var x) (.Var a)),
         .Let [(a, traced "inner-a" (intLit 5), false)] (.Var a)])
    let constrPrefCore := hoistStrictLetsCore constrPrefixCapture
    let constrPrefFull := hoistStrictLets constrPrefixCapture
    check "core refuses constr prefix capture" (!alphaEq constrPrefCore constrPrefFull)
    verifyEquivalent "constr_prefix_capture" constrPrefixCapture

    -- 3. Constr suffix collision: binder `a` collides with free `a` in suffix
    let constrSuffixCapture := Expr.Let [(a, intLit 100, false)]
      (.Constr 0
        [intLit 1,
         .Let [(a, traced "inner-a" (intLit 5), false)] (.Var a),
         add (.Var a) (intLit 2)])
    let constrSuffCore := hoistStrictLetsCore constrSuffixCapture
    let constrSuffFull := hoistStrictLets constrSuffixCapture
    check "core refuses constr suffix capture" (!alphaEq constrSuffCore constrSuffFull)
    verifyEquivalent "constr_suffix_capture" constrSuffixCapture

    -- 4. Open expression where outer free `a` is in `fn`
    let openCapture := Expr.App
      (.Lam x (add (.Var x) (.Var a)))
      (.Let [(a, intLit 5, false)] (.Var a))
    checkAlphaEq "core refuses open capture" (hoistStrictLetsCore openCapture) openCapture
    let openFull := hoistStrictLets openCapture
    verifyEquivalent "open_capture_applied" (.App (.Lam a openCapture) (intLit 100))
    check "full preserves open semantics" (alphaEq (hoistStrictLets openFull) openFull)

  test "idempotency_and_fix_lam_preservation" do
    -- 1. Fix-Lam structure preserved while hoisting inside body
    let fixExpr := Expr.Fix f (.Lam x
      (.Case (.App (.App (.Builtin .EqualsInteger) (.Var x)) (intLit 0))
        [.App (.Lam y (add (.Var y) (intLit 1)))
          (.Let [(a, intLit 10, false)] (.App (.Var f) (sub (.Var x) (intLit 1)))),
         .Constr 0 [intLit 1, .Let [(b, intLit 2, false)] (.Var b)]]))
    let optFix := hoistStrictLets fixExpr
    match optFix with
    | .Fix _ (.Lam _ _) => pure ()
    | _ => throw (IO.userError s!"Fix lost outer Lam: {pretty optFix}")
    checkAlphaEq "fix idempotent" (hoistStrictLets optFix) optFix
    verifyEquivalent "fix_applied" (.App fixExpr (intLit 2))

    -- 2. hoistStrictLetsRoot preserves Lam definitionally
    let lamExpr := Expr.Lam x (.App (.Lam y (.Var y)) (.Let [(a, intLit 1, false)] (.Var a)))
    checkAlphaEq "root preserves Lam" (hoistStrictLetsRoot lamExpr) lamExpr

    -- 3. General idempotency across complex nested terms
    let complexExpr := Expr.Constr 0
      [.Lam x (.Var x),
       .Let [(a, traced "c1" (intLit 1), false)]
         (.App (.Lam y (add (.Var y) (.Var a)))
           (.Let [(b, traced "c2" (intLit 2), false)] (.Var b))),
       .Let [(c, traced "c3" (intLit 3), false)] (.Var c)]
    let once := hoistStrictLets complexExpr
    let twice := hoistStrictLets once
    checkAlphaEq "complex idempotent" twice once
    verifyEquivalent "complex_equiv" complexExpr

end Test.MIR.Opt.StrictLetHoist
