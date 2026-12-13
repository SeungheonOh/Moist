import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.TailListToDropList
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.TailListToDropList

open Moist.MIR
open Moist.MIR.Advanced
open Moist.Plutus.Term
open Test.MIR
open Test.Framework

private def strLit (s : String) : Expr :=
  .Lit (.String s, .AtomicType .TypeString)

private def intListLit (values : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (values.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def headListApp (xs : Expr) : Expr :=
  .App (.Force (.Builtin .HeadList)) xs

private def tailListApp (xs : Expr) : Expr :=
  .App (.Force (.Builtin .TailList)) xs

private def dropListApp (n : Int) (xs : Expr) : Expr :=
  .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, .AtomicType .TypeInteger))) xs

private def tailChain (k : Nat) (xs : Expr) : Expr :=
  applyTailList k xs

private def traced (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) body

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
  let optimized := simplifyTailListToDropList original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyTailListToDropList fn
  let origTerm ← requireTerm (lowerExpr fn)
  let optTerm ← requireTerm (lowerExpr optFn)
  for (arg, idx) in args.zipIdx do
    let origApp := Expr.App fn arg
    let optApp := Expr.App optFn arg
    checkEq s!"{label}_{idx}/trace"
      (← Soundness.tracedObservation optApp) (← Soundness.tracedObservation origApp)
    let argTerm ← requireTerm (lowerExpr arg)
    checkEq s!"{label}_{idx}/native"
      (← observeNative (.Apply optTerm argTerm)) (← observeNative (.Apply origTerm argTerm))

private def checkAppTraceOnly (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyTailListToDropList fn
  for (arg, idx) in args.zipIdx do
    let origApp := Expr.App fn arg
    let optApp := Expr.App optFn arg
    checkEq s!"{label}_{idx}/trace"
      (← Soundness.tracedObservation optApp) (← Soundness.tracedObservation origApp)

private def maxInt64 : Int := ((2 ^ 63 : Nat) : Int) - 1

def tests : TestTree := suite "tail-list-to-drop-list" do
  test "positive_tail_chains_k2_and_k7" do
    let list3 := intListLit [10, 20, 30]
    let list8 := intListLit [1, 2, 3, 4, 5, 6, 7, 8, 9]

    let h2 := headListApp (tailChain 2 (.Var x))
    let h2Exp := headListApp (dropListApp 2 (.Var x))
    checkAlphaEq "head_tail2_ast" (simplifyTailListToDropList (.Lam x h2)) (.Lam x h2Exp)

    let h7 := headListApp (tailChain 7 (.Var x))
    let h7Exp := headListApp (dropListApp 7 (.Var x))
    checkAlphaEq "head_tail7_ast" (simplifyTailListToDropList (.Lam x h7)) (.Lam x h7Exp)

    let t2 := tailListApp (tailChain 2 (.Var x))
    let t2Exp := tailListApp (dropListApp 2 (.Var x))
    checkAlphaEq "tail_tail2_ast" (simplifyTailListToDropList (.Lam x t2)) (.Lam x t2Exp)

    let t7 := tailListApp (tailChain 7 (.Var x))
    let t7Exp := tailListApp (dropListApp 7 (.Var x))
    checkAlphaEq "tail_tail7_ast" (simplifyTailListToDropList (.Lam x t7)) (.Lam x t7Exp)

    checkTraceAndNative "head_tail2_list3" (headListApp (tailChain 2 list3))
    checkTraceAndNative "head_tail7_list8" (headListApp (tailChain 7 list8))
    checkTraceAndNative "tail_tail2_list3" (tailListApp (tailChain 2 list3))
    checkTraceAndNative "tail_tail7_list8" (tailListApp (tailChain 7 list8))

  test "positive_droplist_coalescing" do
    let list5 := intListLit [10, 20, 30, 40, 50]

    let cases : List (String × Expr × Expr) :=
      [ ("head_tail_drop_2",
          headListApp (tailListApp (dropListApp 2 (.Var x))),
          headListApp (dropListApp 3 (.Var x)))
      , ("head_drop_tail_2",
          headListApp (dropListApp 2 (tailListApp (.Var x))),
          headListApp (dropListApp 3 (.Var x)))
      , ("tail_tail_drop_2",
          tailListApp (tailListApp (dropListApp 2 (.Var x))),
          tailListApp (dropListApp 3 (.Var x)))
      , ("tail_drop_tail_2",
          tailListApp (dropListApp 2 (tailListApp (.Var x))),
          tailListApp (dropListApp 3 (.Var x)))
      , ("head_tail_drop_0",
          headListApp (tailListApp (dropListApp 0 (.Var x))),
          headListApp (dropListApp 1 (.Var x)))
      , ("head_drop_tail_0",
          headListApp (dropListApp 0 (tailListApp (.Var x))),
          headListApp (dropListApp 1 (.Var x)))
      ]
    for (label, input, expected) in cases do
      checkAlphaEq s!"{label}_ast"
        (simplifyTailListToDropList (.Lam x input)) (.Lam x expected)
      checkAppTraceAndNative s!"{label}_eval" (.Lam x input)
        [intListLit [], intListLit [1], intListLit [1, 2], list5]

    -- Boundary n = 2^63 - 2 -> 2^63 - 1 (AST + Lean CEK trace; DropList cost scales with n in native Plutuz)
    let nearMaxCases : List (String × Expr × Expr) :=
      [ ("head_tail_drop_max_minus_2",
          headListApp (tailListApp (dropListApp (maxInt64 - 1) (.Var x))),
          headListApp (dropListApp maxInt64 (.Var x)))
      , ("head_drop_max_minus_2_tail",
          headListApp (dropListApp (maxInt64 - 1) (tailListApp (.Var x))),
          headListApp (dropListApp maxInt64 (.Var x)))
      , ("tail_tail_drop_max_minus_2",
          tailListApp (tailListApp (dropListApp (maxInt64 - 1) (.Var x))),
          tailListApp (dropListApp maxInt64 (.Var x)))
      , ("tail_drop_max_minus_2_tail",
          tailListApp (dropListApp (maxInt64 - 1) (tailListApp (.Var x))),
          tailListApp (dropListApp maxInt64 (.Var x)))
      ]
    for (label, input, expected) in nearMaxCases do
      checkAlphaEq s!"{label}_ast"
        (simplifyTailListToDropList (.Lam x input)) (.Lam x expected)
      checkAppTraceOnly s!"{label}_cek" (.Lam x input)
        [intListLit [], intListLit [1, 2], list5]

  test "short_empty_error_and_tracing_xs_preservation" do
    let shortLists := [intListLit [], intListLit [1], intListLit [1, 2], intListLit [1, 2, 3]]
    for (xs, idx) in shortLists.zipIdx do
      checkTraceAndNative s!"short_head_tail2_{idx}" (headListApp (tailChain 2 xs))
      checkTraceAndNative s!"short_tail_tail2_{idx}" (tailListApp (tailChain 2 xs))
      checkTraceAndNative s!"short_head_tail7_{idx}" (headListApp (tailChain 7 xs))
      checkTraceAndNative s!"short_head_tail_drop2_{idx}"
        (headListApp (tailListApp (dropListApp 2 xs)))
      checkTraceAndNative s!"short_head_drop2_tail_{idx}"
        (headListApp (dropListApp 2 (tailListApp xs)))
      checkTraceAndNative s!"short_tail_drop0_tail_{idx}"
        (tailListApp (dropListApp 0 (tailListApp xs)))

    -- Erroring and non-list xs
    checkTraceAndNative "error_xs_head_tail2" (headListApp (tailChain 2 .Error))
    checkTraceAndNative "nonlist_xs_tail_drop2" (tailListApp (tailListApp (dropListApp 2 (intLit 7))))

    -- Tracing xs preservation (success, short-list error, and inner error)
    let tracedOk := traced "eval-xs" (intListLit [10, 20, 30, 40])
    let tracedShort := traced "eval-short" (intListLit [10])
    let tracedEmpty := traced "eval-empty" (intListLit [])
    checkTraceAndNative "traced_ok_head_tail2" (headListApp (tailChain 2 tracedOk))
    checkTraceAndNative "traced_short_head_tail2" (headListApp (tailChain 2 tracedShort))
    checkTraceAndNative "traced_empty_drop0_tail" (headListApp (dropListApp 0 (tailListApp tracedEmpty)))
    checkTraceAndNative "traced_short_tail_drop2" (tailListApp (tailListApp (dropListApp 2 tracedShort)))

  test "nested_fix_lam_preservation" do
    let fixExpr := Expr.Fix f (.Lam x (headListApp (tailChain 2 (.Var x))))
    let expectedFix := Expr.Fix f (.Lam x (headListApp (dropListApp 2 (.Var x))))
    checkAlphaEq "fix_lam_ast" (simplifyTailListToDropList fixExpr) expectedFix
    checkAppTraceAndNative "fix_lam_eval" fixExpr
      [intListLit [], intListLit [1, 2], intListLit [10, 20, 30, 40]]

    let lamCoalesce := Expr.Lam x (tailListApp (tailListApp (dropListApp 2 (.Var x))))
    checkAlphaEq "lam_coalesce_ast"
      (simplifyTailListToDropList lamCoalesce)
      (.Lam x (tailListApp (dropListApp 3 (.Var x))))
    checkAppTraceAndNative "lam_coalesce_eval" lamCoalesce
      [intListLit [1, 2], intListLit [1, 2, 3, 4, 5]]

  test "negative_guards_untouched" do
    let untouchedSmall : List (String × Expr) :=
      [ ("standalone_single_tail", tailListApp (.Var x))
      , ("standalone_tail_tail", tailListApp (tailListApp (.Var x)))
      , ("standalone_tail_drop2", tailListApp (dropListApp 2 (.Var x)))
      , ("standalone_drop2_tail", dropListApp 2 (tailListApp (.Var x)))
      , ("head_single_tail", headListApp (tailListApp (.Var x)))
      , ("head_tail_drop_neg1", headListApp (tailListApp (dropListApp (-1) (.Var x))))
      , ("head_drop_neg1_tail", headListApp (dropListApp (-1) (tailListApp (.Var x))))
      , ("tail_tail_drop_neg5", tailListApp (tailListApp (dropListApp (-5) (.Var x))))
      , ("tail_drop_neg5_tail", tailListApp (dropListApp (-5) (tailListApp (.Var x))))
      ]
    for (label, body) in untouchedSmall do
      let lamExpr := Expr.Lam x body
      checkAlphaEq label (simplifyTailListToDropList lamExpr) lamExpr
      checkAppTraceAndNative s!"{label}_eval" lamExpr
        [intListLit [], intListLit [10], intListLit [10, 20, 30]]

    let untouchedBoundary : List (String × Expr) :=
      [ ("head_tail_drop_maxInt64", headListApp (tailListApp (dropListApp maxInt64 (.Var x))))
      , ("head_drop_maxInt64_tail", headListApp (dropListApp maxInt64 (tailListApp (.Var x))))
      , ("tail_tail_drop_maxInt64", tailListApp (tailListApp (dropListApp maxInt64 (.Var x))))
      , ("tail_drop_maxInt64_tail", tailListApp (dropListApp maxInt64 (tailListApp (.Var x))))
      , ("head_tail_drop_2pow63", headListApp (tailListApp (dropListApp (maxInt64 + 1) (.Var x))))
      ]
    for (label, body) in untouchedBoundary do
      let lamExpr := Expr.Lam x body
      checkAlphaEq label (simplifyTailListToDropList lamExpr) lamExpr
      checkAppTraceOnly s!"{label}_cek" lamExpr
        [intListLit [], intListLit [10], intListLit [10, 20, 30]]

  test "single_pass_fixpoint_and_idempotency" do
    let nested1 := headListApp (tailListApp (dropListApp 2 (tailListApp (.Var x))))
    let exp1 := headListApp (dropListApp 4 (.Var x))
    let opt1 := simplifyTailListToDropList (.Lam x nested1)
    checkAlphaEq "nested_head_tail_drop2_tail" opt1 (.Lam x exp1)
    checkAlphaEq "nested_head_tail_drop2_tail_idempotent"
      (simplifyTailListToDropList opt1) opt1

    let nested2 := tailListApp (tailListApp (dropListApp 2 (tailListApp (.Var x))))
    let exp2 := tailListApp (dropListApp 4 (.Var x))
    let opt2 := simplifyTailListToDropList (.Lam x nested2)
    checkAlphaEq "nested_tail_tail_drop2_tail" opt2 (.Lam x exp2)
    checkAlphaEq "nested_tail_tail_drop2_tail_idempotent"
      (simplifyTailListToDropList opt2) opt2

    let nested3 := headListApp (dropListApp 2 (tailListApp (tailListApp (.Var x))))
    let opt3 := simplifyTailListToDropList (.Lam x nested3)
    checkAlphaEq "nested_head_drop2_tail_tail" opt3 (.Lam x exp1)
    checkAlphaEq "nested_head_drop2_tail_tail_idempotent"
      (simplifyTailListToDropList opt3) opt3

    let nested4 := headListApp (tailListApp (tailListApp (dropListApp 2 (tailListApp (.Var x)))))
    let exp4 := headListApp (dropListApp 5 (.Var x))
    let opt4 := simplifyTailListToDropList (.Lam x nested4)
    checkAlphaEq "nested_head_tail_tail_drop2_tail" opt4 (.Lam x exp4)
    checkAlphaEq "nested_head_tail_tail_drop2_tail_idempotent"
      (simplifyTailListToDropList opt4) opt4

    for (label, fn) in [("nested1", Expr.Lam x nested1), ("nested2", Expr.Lam x nested2),
                        ("nested3", Expr.Lam x nested3), ("nested4", Expr.Lam x nested4)] do
      checkAppTraceAndNative label fn
        [intListLit [], intListLit [1, 2, 3], intListLit [1, 2, 3, 4, 5, 6, 7]]

end Test.MIR.Opt.TailListToDropList
