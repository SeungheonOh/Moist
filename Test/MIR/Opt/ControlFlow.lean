import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ControlFlow
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.ControlFlow

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def unitLit : Expr := .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, .AtomicType .TypeData)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def iteDelayed (cond t f : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) cond) (.Delay t)) (.Delay f))

private def iteDirect (cond t f : Expr) : Expr :=
  .App (.App (.App (.Force (.Builtin .IfThenElse)) cond) t) f

private def chooseUnitApp (u body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .ChooseUnit)) u) body

private def chooseListDelayed (xs empty nonEmpty : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Force (.Builtin .ChooseList))) xs)
    (.Delay empty)) (.Delay nonEmpty))

private def chooseDataDelayed (d c m l i b : Expr) : Expr :=
  .Force (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) d)
    (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b))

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
  let simplified := Advanced.simplifyControl original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation simplified
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr simplified)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "control-flow" do
  test "dead_case_scrutinees_rewrite_to_error" do
    let nonEmptyAlts := [intLit 1, intLit 2]
    let nonCaseConsts : List Const :=
      [.Integer (-1), .Integer (-100), .ByteString ⟨#[1, 2]⟩, .String "hi",
       .Data (.I 5), .ConstArray (.AtomicType .TypeInteger) [],
       .Bls12_381_G1_element ⟨#[]⟩, .Bls12_381_G2_element ⟨#[]⟩,
       .Bls12_381_MlResult ⟨#[]⟩, .Value []]
    let deadCases : List Expr :=
      [ .Case .Error nonEmptyAlts
      , .Case (.Lam x (intLit 1)) nonEmptyAlts
      , .Case (.Delay (intLit 1)) nonEmptyAlts
      , .Case (.Builtin .AddInteger) nonEmptyAlts
      , .Case (intLit 0) []
      , .Case (intLit 0) [.Error, .Error]
      , .Case (.Var x) []
      , .Case (.Var x) [.Error]
      , .Case (.Constr 0 [intLit 1]) [.Error]
      , .Case (.Force (.Delay (.Var x))) [.Error, .Error]
      , .Case (.Let [(y, intLit 1, false)] (.Var y)) [.Error]
      ] ++ nonCaseConsts.map (fun c => .Case (.Lit (c, constType c)) nonEmptyAlts)
    for (expr, idx) in deadCases.zipIdx do
      checkAlphaEq s!"dead case {idx}" (Advanced.controlRoot expr) .Error
      checkAlphaEq s!"dead case simplifyControl {idx}" (Advanced.simplifyControl expr) .Error

  test "pass_through_builtins_rewrite_positively" do
    let impureT := traced "t" (.App (.Var f) (intLit 1))
    let impureF := .Error
    checkAlphaEq "ite delayed true"
      (Advanced.controlRoot (iteDelayed (boolLit true) impureT impureF)) impureT
    checkAlphaEq "ite delayed false"
      (Advanced.controlRoot (iteDelayed (boolLit false) impureT impureF)) impureF
    checkAlphaEq "simplifyControl ite delayed true"
      (Advanced.simplifyControl (iteDelayed (boolLit true) impureT impureF)) impureT
    checkAlphaEq "simplifyControl ite delayed false"
      (Advanced.simplifyControl (iteDelayed (boolLit false) impureT impureF)) impureF

    let pureT := .Let [(a, intLit 1, false)] (.Var a)
    let pureF := .Constr 0 [.Var x, .Delay (intLit 2)]
    checkAlphaEq "ite pure direct true"
      (Advanced.controlRoot (iteDirect (boolLit true) pureT pureF)) pureT
    checkAlphaEq "ite pure direct false"
      (Advanced.controlRoot (iteDirect (boolLit false) pureT pureF)) pureF

    checkAlphaEq "chooseUnit impure"
      (Advanced.controlRoot (chooseUnitApp unitLit impureT)) impureT
    checkAlphaEq "chooseUnit error"
      (Advanced.controlRoot (chooseUnitApp unitLit .Error)) .Error

    checkAlphaEq "chooseList empty"
      (Advanced.controlRoot (chooseListDelayed (intListLit []) impureT impureF)) impureT
    checkAlphaEq "chooseList nonEmpty"
      (Advanced.controlRoot (chooseListDelayed (intListLit [10, 20]) impureT impureF)) impureF

    let bC := traced "c" (intLit 1)
    let bM := traced "m" (intLit 2)
    let bL := traced "l" (intLit 3)
    let bI := traced "i" (intLit 4)
    let bB := .Error
    checkAlphaEq "chooseData constr"
      (Advanced.controlRoot (chooseDataDelayed (dataLit (.Constr 0 [])) bC bM bL bI bB)) bC
    checkAlphaEq "chooseData map"
      (Advanced.controlRoot (chooseDataDelayed (dataLit (.Map [])) bC bM bL bI bB)) bM
    checkAlphaEq "chooseData list"
      (Advanced.controlRoot (chooseDataDelayed (dataLit (.List [])) bC bM bL bI bB)) bL
    checkAlphaEq "chooseData int"
      (Advanced.controlRoot (chooseDataDelayed (dataLit (.I 7)) bC bM bL bI bB)) bI
    checkAlphaEq "chooseData bytes"
      (Advanced.controlRoot (chooseDataDelayed (dataLit (.B ⟨#[]⟩)) bC bM bL bI bB)) bB

    -- Bottom-up and Fix/Lam preservation
    let nested := Expr.Fix f (.Lam x (chooseUnitApp unitLit (iteDelayed (boolLit true) (.Var x) .Error)))
    checkAlphaEq "bottom-up inside Fix/Lam"
      (Advanced.simplifyControl nested) (.Fix f (.Lam x (.Var x)))
    checkAlphaEq "controlRoot preserves Lam"
      (Advanced.controlRoot (.Lam x (.Case .Error [intLit 1]))) (.Lam x (.Case .Error [intLit 1]))

  test "negative_and_guard_cases_stay_unchanged" do
    let nonRewriteCases : List (String × Expr) :=
      [ ("case 0 [lam x error]", .Case (intLit 0) [.Lam x .Error])
      , ("case 0 [delay error]", .Case (intLit 0) [.Delay .Error])
      , ("case bool [error, 1]", .Case (boolLit true) [.Error, intLit 1])
      , ("impure case scrutinee traced", .Case (traced "s" (intLit 0)) [.Error])
      , ("impure case scrutinee app", .Case (.App (.Var f) (.Var x)) [.Error])
      , ("impure case scrutinee builtin app", .Case (.App (.Builtin .AddInteger) (.Var x)) [.Error])
      , ("impure case scrutinee force var", .Case (.Force (.Var z)) [.Error])
      , ("impure case scrutinee fix", .Case (.Fix f (.Lam x (.Var x))) [.Error])
      , ("impure ite direct error t", iteDirect (boolLit true) .Error (intLit 1))
      , ("impure ite direct error f", iteDirect (boolLit true) (intLit 1) .Error)
      , ("impure ite direct traced t", iteDirect (boolLit false) (traced "t" (intLit 1)) (intLit 2))
      , ("impure ite direct app", iteDirect (boolLit true) (intLit 1) (.App (.Var f) (.Var x)))
      , ("impure ite direct fix", iteDirect (boolLit true) (intLit 1) (.Fix f (.Lam x (.Var x))))
      , ("wrong type ite delayed",
          iteDelayed (.Lit (.Bool true, .AtomicType .TypeInteger)) (intLit 1) (intLit 2))
      , ("wrong type ite direct",
          iteDirect (.Lit (.Bool false, .AtomicType .TypeUnit)) (intLit 1) (intLit 2))
      , ("wrong type chooseUnit",
          chooseUnitApp (.Lit (.Unit, .AtomicType .TypeBool)) (intLit 1))
      , ("wrong type chooseList",
          chooseListDelayed (.Lit (.ConstList (.AtomicType .TypeInteger) [], .AtomicType .TypeInteger))
            (intLit 1) (intLit 2))
      , ("wrong type chooseData",
          chooseDataDelayed (.Lit (.Data (.I 1), .AtomicType .TypeInteger))
            (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5))
      , ("wrong const kind ite",
          iteDelayed (intLit 1) (intLit 1) (intLit 2))
      , ("wrong const kind chooseUnit",
          chooseUnitApp (boolLit true) (intLit 1))
      , ("partial ite 1 arg",
          .App (.Force (.Builtin .IfThenElse)) (boolLit true))
      , ("partial ite 2 args",
          .App (.App (.Force (.Builtin .IfThenElse)) (boolLit true)) (.Delay (intLit 1)))
      , ("unforced ite delayed",
          .App (.App (.App (.Force (.Builtin .IfThenElse)) (boolLit true))
            (.Delay (intLit 1))) (.Delay (intLit 2))) -- Wait: Delay IS pure! Check without Delay/pure:
      , ("partial chooseUnit 1 arg",
          .App (.Force (.Builtin .ChooseUnit)) unitLit)
      , ("partial chooseList 2 args",
          .App (.App (.Force (.Force (.Builtin .ChooseList))) (intListLit [])) (.Delay (intLit 1)))
      , ("unforced chooseList",
          .App (.App (.App (.Force (.Force (.Builtin .ChooseList))) (intListLit []))
            (.Delay (intLit 1))) (.Delay (intLit 2)))
      , ("missing inner force chooseList",
          .Force (.App (.App (.App (.Force (.Builtin .ChooseList)) (intListLit []))
            (.Delay (intLit 1))) (.Delay (intLit 2))))
      , ("partial chooseData 5 args",
          .App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) (dataLit (.I 1)))
            (.Delay (intLit 1))) (.Delay (intLit 2))) (.Delay (intLit 3))) (.Delay (intLit 4)))
      , ("unforced chooseData",
          .App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) (dataLit (.I 1)))
            (.Delay (intLit 1))) (.Delay (intLit 2))) (.Delay (intLit 3)))
            (.Delay (intLit 4))) (.Delay (intLit 5)))
      ]
    for (label, expr) in nonRewriteCases do
      if label == "unforced ite delayed" then
        -- `Delay` is pure so `iteDirect` with `Delay` does reduce to `Delay` — check unforced with impure instead!
        let unforcedImpure := .App (.App (.App (.Force (.Builtin .IfThenElse)) (boolLit true))
          (.Delay (intLit 1))) (.Error)
        checkAlphaEq label (Advanced.simplifyControl unforcedImpure) unforcedImpure
      else
        checkAlphaEq label (Advanced.simplifyControl expr) expr

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("case error", .Case .Error [traced "a" (intLit 1)])
      , ("case lam", .Case (.Lam x (intLit 1)) [intLit 2])
      , ("case delay", .Case (.Delay (intLit 1)) [intLit 2])
      , ("case builtin", .Case (.Builtin .AddInteger) [intLit 2])
      , ("case neg int", .Case (intLit (-1)) [intLit 2])
      , ("case bytestring", .Case (.Lit (.ByteString ⟨#[1]⟩, .AtomicType .TypeByteString)) [intLit 2])
      , ("case empty alts", .Case (intLit 0) [])
      , ("case all error alts", .Case (boolLit true) [.Error, .Error])
      , ("case 0 [lam x error] preserved", .Case (intLit 0) [.Lam x .Error])
      , ("case impure traced scrutinee preserved", .Case (traced "scrut" (intLit 0)) [.Error])
      , ("ite delayed true with traces",
          iteDelayed (boolLit true) (traced "then" (intLit 10)) (traced "else" .Error))
      , ("ite delayed false with traces",
          iteDelayed (boolLit false) (traced "then" .Error) (traced "else" (intLit 20)))
      , ("ite pure direct true",
          iteDirect (boolLit true) (.Let [(a, intLit 3, false)] (.Var a)) (intLit 9))
      , ("ite pure direct false",
          iteDirect (boolLit false) (intLit 9) (.Force (.Delay (intLit 4))))
      , ("ite impure direct preserved",
          iteDirect (boolLit true) (traced "t" (intLit 1)) (traced "f" (intLit 2)))
      , ("chooseUnit traced",
          chooseUnitApp unitLit (traced "u" (intLit 42)))
      , ("chooseUnit error",
          chooseUnitApp unitLit .Error)
      , ("chooseList empty",
          chooseListDelayed (intListLit []) (traced "empty" (intLit 1)) (traced "cons" .Error))
      , ("chooseList cons",
          chooseListDelayed (intListLit [1, 2]) (traced "empty" .Error) (traced "cons" (intLit 2)))
      , ("chooseData constr",
          chooseDataDelayed (dataLit (.Constr 0 [.I 1]))
            (traced "c" (intLit 1)) (traced "m" .Error) (traced "l" .Error)
            (traced "i" .Error) (traced "b" .Error))
      , ("chooseData map",
          chooseDataDelayed (dataLit (.Map [(.I 1, .I 2)]))
            (traced "c" .Error) (traced "m" (intLit 2)) (traced "l" .Error)
            (traced "i" .Error) (traced "b" .Error))
      , ("chooseData list",
          chooseDataDelayed (dataLit (.List [.I 1]))
            (traced "c" .Error) (traced "m" .Error) (traced "l" (intLit 3))
            (traced "i" .Error) (traced "b" .Error))
      , ("chooseData int",
          chooseDataDelayed (dataLit (.I 9))
            (traced "c" .Error) (traced "m" .Error) (traced "l" .Error)
            (traced "i" (intLit 4)) (traced "b" .Error))
      , ("chooseData bytes",
          chooseDataDelayed (dataLit (.B ⟨#[7]⟩))
            (traced "c" .Error) (traced "m" .Error) (traced "l" .Error)
            (traced "i" .Error) (traced "b" (intLit 5)))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Also test open expressions closed by a lambda and applied to values
    let openBody := Expr.Lam x
      (chooseUnitApp unitLit
        (iteDelayed (boolLit true)
          (.Case (.Var x) [.Error, .Error])
          (intLit 99)))
    let optOpen := Advanced.simplifyControl openBody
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

end Test.MIR.Opt.ControlFlow
