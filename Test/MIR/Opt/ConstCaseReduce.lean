import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ConstCaseReduce
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.ConstCaseReduce

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def unitLit : Expr := .Lit (.Unit, .AtomicType .TypeUnit)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def intBoolPairLit (n : Int) (flag : Bool) : Expr :=
  .Lit (.Pair (.Integer n, .Bool flag),
    .TypeOperator (.TypePair (.AtomicType .TypeInteger) (.AtomicType .TypeBool)))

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
  let simplified := Advanced.constCaseReduce original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation simplified
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr simplified)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "const-case-reduce" do
  test "positive_constant_constructor_and_cleanup_reductions" do
    -- Constitution motivation: Case (Bool true) [Error, Unit] -> Unit
    checkAlphaEq "case bool true [error, unit]"
      (Advanced.constCaseRoot (.Case (boolLit true) [.Error, unitLit])) unitLit
    checkAlphaEq "case bool false"
      (Advanced.constCaseRoot (.Case (boolLit false) [intLit 10, intLit 20])) (intLit 10)
    checkAlphaEq "case bool true out of range"
      (Advanced.constCaseRoot (.Case (boolLit true) [intLit 10])) .Error
    checkAlphaEq "case bool too many alts"
      (Advanced.constCaseRoot (.Case (boolLit true) [intLit 1, intLit 2, intLit 3])) .Error

    checkAlphaEq "case unit"
      (Advanced.constCaseRoot (.Case unitLit [intLit 42])) (intLit 42)
    checkAlphaEq "case unit too many alts"
      (Advanced.constCaseRoot (.Case unitLit [intLit 1, intLit 2])) .Error

    let intAlts := [intLit 10, intLit 20, intLit 30]
    checkAlphaEq "case integer 0"
      (Advanced.constCaseRoot (.Case (intLit 0) intAlts)) (intLit 10)
    checkAlphaEq "case integer 1"
      (Advanced.constCaseRoot (.Case (intLit 1) intAlts)) (intLit 20)
    checkAlphaEq "case integer 2"
      (Advanced.constCaseRoot (.Case (intLit 2) intAlts)) (intLit 30)
    checkAlphaEq "case integer 0 [lam x error]"
      (Advanced.constCaseRoot (.Case (intLit 0) [.Lam x .Error])) (.Lam x .Error)
    checkAlphaEq "case integer 99 out of range"
      (Advanced.constCaseRoot (.Case (intLit 99) intAlts)) .Error
    checkAlphaEq "case integer -1"
      (Advanced.constCaseRoot (.Case (intLit (-1)) intAlts)) .Error

    -- Constr case reduction (atomic and non-atomic fields)
    let alt0 := Expr.Lam a (.Lam b (.Var a))
    let alt1 := Expr.Lam a (.Lam b (.App (.App (.Builtin .AddInteger) (.Var a)) (.Var b)))
    checkAlphaEq "case constr 1 [x, y]"
      (Advanced.constCaseRoot (.Case (.Constr 1 [.Var x, .Var y]) [alt0, alt1]))
      (.App (.App alt1 (.Var x)) (.Var y))

    let nonAtomConstr := Expr.Case (.Constr 1 [.App (.Var f) (intLit 1), .Var y]) [alt0, alt1]
    let nonAtomReduced := Advanced.constCaseRoot nonAtomConstr
    match nonAtomReduced with
    | .Let [(bound, .App (.Var f') _, false)] (.App (.App _ (.Var v')) (.Var y')) =>
      check "non-atom constr bound matches arg" (bound == v' && f' == f && y' == y)
    | other => throw (.userError s!"unexpected non-atom constr reduction: {pretty other}")

    -- ConstList (Cons = 0, Nil = 1)
    checkAlphaEq "case ConstList empty"
      (Advanced.constCaseRoot (.Case (intListLit []) [alt0, intLit 99])) (intLit 99)
    checkAlphaEq "case ConstList empty single alt"
      (Advanced.constCaseRoot (.Case (intListLit []) [alt0])) .Error
    checkAlphaEq "case ConstList cons"
      (Advanced.constCaseRoot (.Case (intListLit [1, 2]) [alt0, intLit 99]))
      (.App (.App alt0 (intLit 1)) (intListLit [2]))

    -- Pair (tag = 0, ctorCount = 1)
    let pairAlt := Expr.Lam a (.Lam b (.Constr 0 [.Var a, .Var b]))
    checkAlphaEq "case Pair 1 alt"
      (Advanced.constCaseRoot (.Case (intBoolPairLit 7 true) [pairAlt]))
      (.App (.App pairAlt (intLit 7)) (boolLit true))
    checkAlphaEq "case Pair >1 alt"
      (Advanced.constCaseRoot (.Case (intBoolPairLit 7 true) [pairAlt, intLit 0])) .Error

    -- Dead scrutinees and pure all-error
    let deadCases : List Expr :=
      [ .Case .Error [intLit 1]
      , .Case (.Lam x (intLit 1)) [intLit 1]
      , .Case (.Delay (intLit 1)) [intLit 1]
      , .Case (.Builtin .AddInteger) [intLit 1]
      , .Case (.Lit (.ByteString ⟨#[1, 2]⟩, .AtomicType .TypeByteString)) [intLit 1]
      , .Case (.Lit (.String "hi", .AtomicType .TypeString)) [intLit 1]
      , .Case (.Lit (.Data (.I 3), .AtomicType .TypeData)) [intLit 1]
      , .Case (intLit 0) []
      , .Case (.Var x) [.Error, .Error]
      , .Case (.Let [(y, intLit 1, false)] (.Var y)) [.Error]
      ]
    for (expr, idx) in deadCases.zipIdx do
      checkAlphaEq s!"dead case {idx}" (Advanced.constCaseRoot expr) .Error

    -- Force (Delay e) and Let [] body
    checkAlphaEq "force delay"
      (Advanced.constCaseRoot (.Force (.Delay (.App (.Var f) (.Var x)))))
      (.App (.Var f) (.Var x))
    checkAlphaEq "let nil"
      (Advanced.constCaseRoot (.Let [] (.Var x))) (.Var x)

    -- Bottom-up nested reduction inside Lam and Fix
    let nested := Expr.Fix f (.Lam x
      (.Force (.Delay (.Case (boolLit true) [.Error, .Let [] (.Var x)]))))
    checkAlphaEq "bottom-up nested"
      (Advanced.constCaseReduce nested) (.Fix f (.Lam x (.Var x)))

  test "negative_and_guard_cases_stay_unchanged" do
    let listExtraAltsEmpty := Expr.Case (intListLit []) [intLit 1, intLit 2, intLit 3]
    let listExtraAltsCons := Expr.Case (intListLit [1, 2])
      [.Lam a (.Lam b (.Var a)), intLit 2, intLit 3]
    let pureVarLamErr := Expr.Case (.Var v) [.Lam x .Error]
    let pureVarDelayErr := Expr.Case (.Var v) [.Delay .Error]
    let impureErrTraced := Expr.Case (traced "scrut" (intLit 0)) [.Error]
    let impureErrApp := Expr.Case (.App (.Var f) (.Var x)) [.Error]
    let impureErrForce := Expr.Case (.Force (.Var z)) [.Error]
    let impureErrFix := Expr.Case (.Fix f (.Lam x (.Var x))) [.Error]
    let wrongListTyEmpty := Expr.Case
      (.Lit (.ConstList (.AtomicType .TypeInteger) [], .AtomicType .TypeInteger))
      [intLit 1, intLit 2]
    let wrongListTyCons := Expr.Case
      (.Lit (.ConstList (.AtomicType .TypeInteger) [.Integer 1], .AtomicType .TypeInteger))
      [.Lam a (.Lam b (.Var a)), intLit 2]
    let wrongPairTy := Expr.Case
      (.Lit (.Pair (.Integer 1, .Bool true), .AtomicType .TypeInteger))
      [.Lam a (.Lam b (.Var a))]

    let untouched : List (String × Expr) :=
      [ ("ConstList empty > 2 alts", listExtraAltsEmpty)
      , ("ConstList cons > 2 alts", listExtraAltsCons)
      , ("Case var [Lam x Error]", pureVarLamErr)
      , ("Case var [Delay Error]", pureVarDelayErr)
      , ("impure traced scrutinee with Error alt", impureErrTraced)
      , ("impure app scrutinee with Error alt", impureErrApp)
      , ("impure force scrutinee with Error alt", impureErrForce)
      , ("impure fix scrutinee with Error alt", impureErrFix)
      , ("wrong list type annotation empty", wrongListTyEmpty)
      , ("wrong list type annotation cons", wrongListTyCons)
      , ("wrong pair type annotation", wrongPairTy)
      ]
    for (label, expr) in untouched do
      checkAlphaEq label (Advanced.constCaseReduce expr) expr

    -- constCaseRoot preserves Lam definitionally
    let lamExpr := Expr.Lam x (.Case (boolLit true) [.Error, unitLit])
    checkAlphaEq "constCaseRoot preserves Lam" (Advanced.constCaseRoot lamExpr) lamExpr

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("constitution bool true", .Case (boolLit true) [.Error, unitLit])
      , ("bool false with traces",
          .Case (boolLit false) [traced "f" (intLit 10), traced "t" (intLit 20)])
      , ("bool true out of bounds", .Case (boolLit true) [intLit 10])
      , ("bool too many alts", .Case (boolLit true) [intLit 1, intLit 2, intLit 3])
      , ("unit", .Case unitLit [traced "u" (intLit 42)])
      , ("unit too many alts", .Case unitLit [intLit 1, intLit 2])
      , ("integer 0", .Case (intLit 0) [intLit 10, intLit 20, intLit 30])
      , ("integer 2", .Case (intLit 2) [intLit 10, intLit 20, intLit 30])
      , ("integer 99", .Case (intLit 99) [intLit 10, intLit 20, intLit 30])
      , ("integer -1", .Case (intLit (-1)) [intLit 10, intLit 20])
      , ("constr 1 atomic",
          .Case (.Constr 1 [intLit 3, intLit 4])
            [.Lam a (.Lam b (.Var a)),
             .Lam a (.Lam b (.App (.App (.Builtin .AddInteger) (.Var a)) (.Var b)))])
      , ("constr 1 non-atomic traced",
          .Case (.Constr 1 [traced "f0" (intLit 3), traced "f1" (intLit 4)])
            [.Lam a (.Lam b (.Var a)),
             .Lam a (.Lam b (.App (.App (.Builtin .AddInteger) (.Var a)) (.Var b)))])
      , ("constr out of bounds non-atomic",
          .Case (.Constr 2 [traced "eval-me" (intLit 3)]) [.Lam a (.Var a)])
      , ("ConstList empty",
          .Case (intListLit []) [.Lam a (.Lam b (.Var a)), traced "nil" (intLit 99)])
      , ("ConstList cons",
          .Case (intListLit [10, 20])
            [.Lam a (.Lam b (.Var a)), traced "nil" (intLit 99)])
      , ("ConstList > 2 alts preserved",
          .Case (intListLit [10, 20])
            [.Lam a (.Lam b (.Var a)), intLit 99, intLit 0])
      , ("Pair 1 alt",
          .Case (intBoolPairLit 55 false)
            [.Lam a (.Lam b (.App (.App (.Force (.Builtin .IfThenElse)) (.Var b))
              (.Var a)))])
      , ("Pair > 1 alt",
          .Case (intBoolPairLit 55 false) [.Lam a (.Lam b (.Var a)), intLit 0])
      , ("case 0 [lam x error] reduced", .Case (intLit 0) [.Lam x .Error])
      , ("impure traced scrutinee preserved", .Case (traced "scrut" (intLit 0)) [.Error])
      , ("force delay traced", .Force (.Delay (traced "fd" (intLit 7))))
      , ("let nil traced", .Let [] (traced "ln" (intLit 8)))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open expression closed by a lambda and applied to values
    let openBody := Expr.Lam x
      (.Force (.Delay (.Let [] (.Case (.Var x) [.Error, .Error]))))
    let optOpen := Advanced.constCaseReduce openBody
    let origTerm ← requireTerm (lowerExpr openBody)
    let optTerm ← requireTerm (lowerExpr optOpen)
    for (arg, idx) in [intLit 0, intLit (-1), boolLit true, boolLit false].zipIdx do
      let origApp := Expr.App openBody arg
      let optApp := Expr.App optOpen arg
      checkEq s!"open app {idx}/trace"
        (← Soundness.tracedObservation optApp) (← Soundness.tracedObservation origApp)
      let argTerm ← requireTerm (lowerExpr arg)
      checkEq s!"open app {idx}/native"
        (← observeNative (.Apply optTerm argTerm)) (← observeNative (.Apply origTerm argTerm))

end Test.MIR.Opt.ConstCaseReduce
