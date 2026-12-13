import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.StructuralClean
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.StructuralClean

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def trace (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) body

private def add (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def sub (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) lhs) rhs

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

private def verifyEquivalent (label : String) (expression : Expr) : IO Unit := do
  let cleaned := Advanced.structuralClean expression
  let baseTrace ← Soundness.tracedObservation expression
  let cleanTrace ← Soundness.tracedObservation cleaned
  check s!"{label}/trace: expected {repr baseTrace}, got {repr cleanTrace}"
    (cleanTrace == baseTrace)
  let baseNative ← observeNative (← requireTerm (lowerExpr expression))
  let cleanNative ← observeNative (← requireTerm (lowerExpr cleaned))
  checkEq s!"{label}/native" cleanNative baseNative

def tests : TestTree := suite "structural-clean" do
  test "copy_propagation_chain" do
    -- let a = x in let b = a in f b  ==>  f x
    let expr := Expr.Let
      [(a, .Var x, false), (b, .Var a, false)]
      (.App (.Var f) (.Var b))
    let expected := Expr.App (.Var f) (.Var x)
    checkAlphaEq "copy prop chain" (Advanced.structuralClean expr) expected

    -- Closed verification under lambda
    let closed := Expr.Lam f (.Lam x expr)
    checkAlphaEq "closed copy prop"
      (Advanced.structuralClean closed) (.Lam f (.Lam x (.App (.Var f) (.Var x))))
    verifyEquivalent "copy_prop_closed" (.App (.App closed (.Lam z (add (.Var z) (intLit 1)))) (intLit 41))

  test "transitive_dead_pure_and_keep_impure" do
    -- let a = 1 in let b = 2 in c  ==>  c
    let deadConsts := Expr.Let
      [(a, intLit 1, false), (b, intLit 2, false)]
      (.Var c)
    checkAlphaEq "dead pure constants" (Advanced.structuralClean deadConsts) (.Var c)

    -- Transitive dead pure chain: let a = delay 1 in let b = Constr 0 [a, 2] in c  ==>  c
    -- `a` is referenced by `b`, so `a` looks live during the forward scan; once `b` is
    -- dropped as dead pure, `a` becomes dead on return and is dropped transitively.
    let transDead := Expr.Let
      [(a, .Delay (intLit 1), false), (b, .Constr 0 [.Var a, intLit 2], false)]
      (.Var c)
    checkAlphaEq "transitive dead pure chain" (Advanced.structuralClean transDead) (.Var c)

    -- Dead impure / error unused bindings MUST be kept
    let deadError := Expr.Let
      [(a, .Error, false), (b, intLit 2, false)]
      (.Var c)
    checkAlphaEq "keeps dead error drops dead pure"
      (Advanced.structuralClean deadError) (.Let [(a, .Error, false)] (.Var c))
    verifyEquivalent "dead_error_kept" (.App (.Lam c deadError) (intLit 0))

    let deadImpureApp := Expr.Lam f (.Lam x (.Lam c
      (.Let [(a, .App (.Var f) (.Var x), false), (b, intLit 9, false)] (.Var c))))
    let cleanedImpure := Advanced.structuralClean deadImpureApp
    match cleanedImpure with
    | .Lam _ (.Lam _ (.Lam _ (.Let [(_, .App (.Var _) (.Var _), false)] (.Var _)))) => pure ()
    | other => throw (IO.userError s!"Expected impure binding kept, got: {pretty other}")
    verifyEquivalent "dead_impure_app_kept" (.App (.App (.App deadImpureApp (.Lam z .Error)) (intLit 1)) (intLit 2))

  test "single_use_lit_and_builtin_inlining" do
    -- Single-use Lit and Builtin are inlined and their bindings dropped
    let singleUse := Expr.Let
      [(a, intLit 10, false), (b, .Builtin .AddInteger, false)]
      (.App (.App (.Var b) (.Var a)) (.Var x))
    let expected := Expr.App (.App (.Builtin .AddInteger) (intLit 10)) (.Var x)
    checkAlphaEq "single-use lit and builtin" (Advanced.structuralClean singleUse) expected
    verifyEquivalent "single_use_closed" (.App (.Lam x singleUse) (intLit 32))

    -- Multi-use Lit and Builtin are NOT duplicated
    let multiLit := Expr.Let
      [(a, intLit 10, false)]
      (add (.Var a) (.Var a))
    checkAlphaEq "multi-use lit preserved" (Advanced.structuralClean multiLit) multiLit
    verifyEquivalent "multi_lit_closed" multiLit

    let multiBuiltin := Expr.Let
      [(b, .Builtin .AddInteger, false)]
      (add (.App (.App (.Var b) (intLit 1)) (intLit 2))
           (.App (.App (.Var b) (intLit 3)) (intLit 4)))
    checkAlphaEq "multi-use builtin preserved" (Advanced.structuralClean multiBuiltin) multiBuiltin
    verifyEquivalent "multi_builtin_closed" multiBuiltin

  test "force_delay_and_atomic_beta" do
    -- Force (Delay e) cancellation
    let fd := Expr.Force (.Delay (add (intLit 20) (intLit 22)))
    checkAlphaEq "force delay" (Advanced.structuralClean fd) (add (intLit 20) (intLit 22))
    verifyEquivalent "force_delay" fd

    -- Atomic beta with Var: (λx. x + x) y  ==>  y + y
    let betaVar := Expr.App (.Lam x (add (.Var x) (.Var x))) (.Var y)
    checkAlphaEq "atomic beta var" (Advanced.structuralClean betaVar) (add (.Var y) (.Var y))
    verifyEquivalent "atomic_beta_var" (.App (.Lam y betaVar) (intLit 21))

    -- Single-use literal beta: (λx. x + 1) 41  ==>  41 + 1
    let betaLitSingle := Expr.App (.Lam x (add (.Var x) (intLit 1))) (intLit 41)
    checkAlphaEq "single-use lit beta" (Advanced.structuralClean betaLitSingle) (add (intLit 41) (intLit 1))
    verifyEquivalent "single_use_lit_beta" betaLitSingle

    -- Multi-use literal beta is NOT contracted (no duplication)
    let betaLitMulti := Expr.App (.Lam x (add (.Var x) (.Var x))) (intLit 41)
    checkAlphaEq "multi-use lit beta preserved" (Advanced.structuralClean betaLitMulti) betaLitMulti
    verifyEquivalent "multi_use_lit_beta" betaLitMulti

    -- Combined: copy propagation + Force (Delay _) + atomic beta
    let combined := Expr.Lam y
      (.Let [(a, .Var y, false)]
        (.Force (.Delay (.App (.Lam x (add (.Var x) (.Var x))) (.Var a)))))
    checkAlphaEq "combined cleanup"
      (Advanced.structuralClean combined) (.Lam y (add (.Var y) (.Var y)))
    verifyEquivalent "combined_cleanup" (.App combined (intLit 15))

  test "nested_let_flattening_and_capture_avoidance" do
    -- Empty let and nested let flattening
    let nested := Expr.Let []
      (.Let [(a, trace "t1" (intLit 1), false)]
        (.Let [(b, trace "t2" (add (.Var a) (intLit 2)), false)]
          (add (.Var a) (.Var b))))
    let expectedNested := Expr.Let
      [(a, trace "t1" (intLit 1), false),
       (b, trace "t2" (add (.Var a) (intLit 2)), false)]
      (add (.Var a) (.Var b))
    checkAlphaEq "nested let flattened" (Advanced.structuralClean nested) expectedNested
    verifyEquivalent "nested_let" nested

    -- Shadowing / non-wellScoped binder capture avoidance:
    -- let a = y in (λy. a + y) 5
    let shadowed := Expr.Lam y
      (.Let [(a, .Var y, false)]
        (.App (.Lam y (add (.Var a) (.Var y))) (intLit 5)))
    verifyEquivalent "capture_avoiding_copy_prop" (.App shadowed (intLit 100))

  test "trace_and_error_order_preservation" do
    -- Trace order preserved across kept impure bindings and Force (Delay ...)
    let traced := Expr.Let
      [(a, trace "first" (intLit 1), false),
       (b, intLit 99, false),
       (c, .Force (.Delay (trace "second" (intLit 2))), false)]
      (trace "third" (add (.Var a) (.Var c)))
    verifyEquivalent "trace_order_preserved" traced

    -- Dead error before trace must error first (no trace emitted)
    let errFirst := Expr.Let
      [(a, .Error, false),
       (b, trace "never" (intLit 1), false)]
      (.Var b)
    verifyEquivalent "error_before_trace" errFirst

    -- Trace before dead error must emit trace before error
    let traceBeforeErr := Expr.Let
      [(a, trace "first" (intLit 1), false),
       (b, .Error, false)]
      (.Var a)
    verifyEquivalent "trace_before_error" traceBeforeErr

end Test.MIR.Opt.StructuralClean
