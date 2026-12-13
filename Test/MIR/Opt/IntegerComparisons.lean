import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntegerComparisons
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.IntegerComparisons

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def compare (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def traced (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String "operand", .AtomicType .TypeString))) value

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

def tests : TestTree := suite "integer comparisons" do
  test "rewrites_saturated_comparisons" do
    let input := sourceVar 9100
    let operand := Expr.Var input
    let original := compare .LessThanInteger operand (intLit 2)
    let inclusive := compare .LessThanEqualsInteger operand (intLit 1)
    check "right literal decrements" (Advanced.integerComparisonRoot original == inclusive)
    check "left literal increments" (Advanced.integerComparisonRoot
      (compare .LessThanInteger (intLit (-1)) operand) ==
        compare .LessThanEqualsInteger (intLit 0) operand)
    check "right zero decrements to -1" (Advanced.integerComparisonRoot
      (compare .LessThanInteger operand (intLit 0)) ==
        compare .LessThanEqualsInteger operand (intLit (-1)))
    check "left zero increments to 1" (Advanced.integerComparisonRoot
      (compare .LessThanInteger (intLit 0) operand) ==
        compare .LessThanEqualsInteger (intLit 1) operand)
    check "right 2^64 - 1 decrements to 2^64 - 2" (Advanced.integerComparisonRoot
      (compare .LessThanInteger operand (intLit (2 ^ (64 : Nat) - 1))) ==
        compare .LessThanEqualsInteger operand (intLit (2 ^ (64 : Nat) - 2)))
    check "left -(2^64 - 1) increments to -(2^64 - 2)" (Advanced.integerComparisonRoot
      (compare .LessThanInteger (intLit (1 - 2 ^ (64 : Nat))) operand) ==
        compare .LessThanEqualsInteger (intLit (2 - 2 ^ (64 : Nat))) operand)
    checkAlphaEq "bottom-up rewrites inside Lam and Fix"
      (Advanced.normalizeIntegerComparisons (.Fix f (.Lam input original)))
      (.Fix f (.Lam input inclusive))

  test "leaves_partial_wrong_type_or_threshold_boundary_comparisons" do
    let operand := Expr.Var (sourceVar 9100)
    let partialLit := Expr.App (.Builtin .LessThanInteger) (intLit 2)
    let partialVar := Expr.App (.Builtin .LessThanInteger) operand
    let highLeft := compare .LessThanInteger (intLit (2 ^ (64 : Nat) - 1)) operand
    let lowRight := compare .LessThanInteger operand (intLit (1 - 2 ^ (64 : Nat)))
    let outOfWordRight := compare .LessThanInteger operand (intLit (2 ^ (64 : Nat)))
    let outOfWordLeft := compare .LessThanInteger (intLit (2 ^ (64 : Nat))) operand
    let negWordRight := compare .LessThanInteger operand (intLit (-(2 ^ (64 : Nat))))
    let negWordLeft := compare .LessThanInteger (intLit (-(2 ^ (64 : Nat)))) operand
    let wrongType := compare .LessThanInteger operand (.Lit (.Integer 2, .AtomicType .TypeBool))
    let boolLitWrong := compare .LessThanInteger operand (boolLit true)
    let alreadyInclusive := compare .LessThanEqualsInteger operand (intLit 2)
    let equalsCmp := compare .EqualsInteger operand (intLit 2)
    for candidate in [partialLit, partialVar, highLeft, lowRight, outOfWordRight,
        outOfWordLeft, negWordRight, negWordLeft, wrongType, boolLitWrong,
        alreadyInclusive, equalsCmp] do
      check "ineligible comparison unchanged"
        (Advanced.normalizeIntegerComparisons candidate == candidate)

  test "preserves_operand_traces_values_and_failure" do
    let large := intLit (2 ^ (64 : Nat) + 1)
    let thresholds : List Int :=
      [2, 0, -1, 2 ^ (64 : Nat) - 1, 1 - 2 ^ (64 : Nat), -(2 ^ (64 : Nat))]
    for k in thresholds do
      for operand in [traced (intLit (-2)), traced (intLit 1), traced (intLit 2),
          traced (intLit (2 ^ (64 : Nat) - 1)), traced (intLit (1 - 2 ^ (64 : Nat))),
          traced large, traced (boolLit true), .Error] do
        for original in [compare .LessThanInteger operand (intLit k),
            compare .LessThanInteger (intLit k) operand] do
          let revised := Advanced.normalizeIntegerComparisons original
          check "same traces and result" ((← Soundness.tracedObservation revised) ==
            (← Soundness.tracedObservation original))

  test "native_evalTerm_equivalence" do
    let param := sourceVar 9101
    let thresholds : List Int :=
      [-5, -1, 0, 1, 2, 2 ^ (64 : Nat) - 1, 1 - 2 ^ (64 : Nat), -(2 ^ (64 : Nat)), 2 ^ (64 : Nat)]
    let argExprs : List Expr :=
      [intLit (-(2 ^ (64 : Nat)) - 1), intLit (-(2 ^ (64 : Nat))), intLit (1 - 2 ^ (64 : Nat)),
       intLit (2 - 2 ^ (64 : Nat)), intLit (-6), intLit (-5), intLit (-1), intLit 0,
       intLit 1, intLit 2, intLit 3, intLit (2 ^ (64 : Nat) - 2), intLit (2 ^ (64 : Nat) - 1),
       intLit (2 ^ (64 : Nat)), intLit (2 ^ (64 : Nat) + 1), boolLit true]
    let argTerms ← argExprs.mapM fun arg => requireTerm (lowerExpr arg)
    for k in thresholds do
      for fn in [Expr.Lam param (compare .LessThanInteger (.Var param) (intLit k)),
                 Expr.Lam param (compare .LessThanInteger (intLit k) (.Var param))] do
        let optFn := Advanced.normalizeIntegerComparisons fn
        let origTerm ← requireTerm (lowerExpr fn)
        let optTerm ← requireTerm (lowerExpr optFn)
        for (argTerm, idx) in argTerms.zipIdx do
          let origRes ← observeNative (.Apply origTerm argTerm)
          let optRes ← observeNative (.Apply optTerm argTerm)
          checkEq s!"native eval k={k} argIdx={idx}" optRes origRes
    -- Also check direct closed Error operand under native evalTerm
    for k in [2, -1] do
      for original in [compare .LessThanInteger .Error (intLit k),
          compare .LessThanInteger (intLit k) .Error] do
        let revised := Advanced.normalizeIntegerComparisons original
        let origTerm ← requireTerm (lowerExpr original)
        let optTerm ← requireTerm (lowerExpr revised)
        checkEq s!"native error k={k}" (← observeNative optTerm) (← observeNative origTerm)

end Test.MIR.Opt.IntegerComparisons
