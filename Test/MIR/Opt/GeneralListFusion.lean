import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.GeneralListFusion
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.GeneralListFusion

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def lVar : VarId := sourceVar 700
private def hVar : VarId := sourceVar 701
private def tVar : VarId := sourceVar 702
private def m1Var : VarId := sourceVar 703
private def m2Var : VarId := sourceVar 704
private def dVar : VarId := sourceVar 705
private def kVar : VarId := sourceVar 706
private def hdFnVar : VarId := sourceVar 707
private def tlVar : VarId := sourceVar 708

private def letSeq : List (VarId × Expr × Bool) → Expr → Expr
  | [], body => body
  | b :: bs, body => .Let [b] (letSeq bs body)

private def headApp (e : Expr) : Expr := .App (.Force (.Builtin .HeadList)) e
private def tailApp (e : Expr) : Expr := .App (.Force (.Builtin .TailList)) e
private def unListApp (e : Expr) : Expr := .App (.Builtin .UnListData) e
private def unIApp (e : Expr) : Expr := .App (.Builtin .UnIData) e
private def unConstrApp (e : Expr) : Expr := .App (.Builtin .UnConstrData) e
private def addInt (lhs rhs : Expr) : Expr := .App (.App (.Builtin .AddInteger) lhs) rhs
private def mulInt (lhs rhs : Expr) : Expr := .App (.App (.Builtin .MultiplyInteger) lhs) rhs
private def eqInt (lhs rhs : Expr) : Expr := .App (.App (.Builtin .EqualsInteger) lhs) rhs
private def divInt (lhs rhs : Expr) : Expr := .App (.App (.Builtin .DivideInteger) lhs) rhs
private def nullApp (e : Expr) : Expr := .App (.Force (.Builtin .NullList)) e

private def traceExpr (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def dataListLit (xs : List Moist.Plutus.Data) : Expr :=
  .Lit (.Data (.List xs), .AtomicType .TypeData)

mutual
  private def countCases : Expr → Nat
    | .Case s alts => 1 + countCases s + countCasesList alts
    | .Lam _ b | .Fix _ b | .Force b | .Delay b => countCases b
    | .App f a => countCases f + countCases a
    | .Constr _ fs => countCasesList fs
    | .Let bs b => countCasesBinds bs + countCases b
    | _ => 0

  private def countCasesList : List Expr → Nat
    | [] => 0
    | e :: es => countCases e + countCasesList es

  private def countCasesBinds : List (VarId × Expr × Bool) → Nat
    | [] => 0
    | (_, r, _) :: bs => countCases r + countCasesBinds bs
end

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
  let simplified := Advanced.generalListFusion original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation simplified
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr simplified)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "general-list-fusion" do
  test "swapped_tail_head_fuses" do
    let expr := Expr.Let
      [(lVar, intListLit [10, 20, 30], false),
       (tVar, tailApp (.Var lVar), false),
       (hVar, headApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var tVar])
    let expected := Expr.Let
      [(lVar, intListLit [10, 20, 30], false)]
      (.Case (.Var lVar) [.Lam hVar (.Lam tVar (.Constr 0 [.Var hVar, .Var tVar])), .Error])
    checkAlphaEq "swapped tail; head" (Advanced.generalListFusion expr) expected
    checkTraceAndNative "swapped_tail_head_nonempty" expr

  test "adjacent_head_tail_fuses" do
    let expr := Expr.Let
      [(lVar, intListLit [5, 6], false),
       (hVar, headApp (.Var lVar), false),
       (tVar, tailApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var tVar])
    let expected := Expr.Let
      [(lVar, intListLit [5, 6], false)]
      (.Case (.Var lVar) [.Lam hVar (.Lam tVar (.Constr 0 [.Var hVar, .Var tVar])), .Error])
    checkAlphaEq "adjacent head; tail" (Advanced.generalListFusion expr) expected
    checkTraceAndNative "adjacent_head_tail" expr

  test "non_adjacent_head_unIData_tail_fuses" do
    let expr := Expr.Let
      [(dVar, dataListLit [.I 10, .I 20], false),
       (lVar, unListApp (.Var dVar), false),
       (hVar, headApp (.Var lVar), false),
       (m1Var, unIApp (.Var hVar), false),
       (tVar, tailApp (.Var lVar), false)]
      (.Constr 0 [.Var m1Var, nullApp (.Var tVar)])
    let expected := letSeq
      [(dVar, dataListLit [.I 10, .I 20], false),
       (lVar, unListApp (.Var dVar), false)]
      (.Case (.Var lVar)
        [.Lam hVar (.Lam tVar
          (.Let [(m1Var, unIApp (.Var hVar), false)]
            (.Constr 0 [.Var m1Var, nullApp (.Var tVar)]))),
         .Error])
    checkAlphaEq "non-adjacent head; unIData h; tail" (Advanced.generalListFusion expr) expected
    checkTraceAndNative "non_adjacent_head_unIData_tail" expr

  test "non_adjacent_head_trace_and_impure_tail_fuse" do
    let exprTrace := Expr.Let
      [(lVar, intListLit [10, 20], false),
       (hVar, headApp (.Var lVar), false),
       (m1Var, traceExpr "mid" (addInt (.Var hVar) (intLit 5)), false),
       (tVar, tailApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var m1Var, .Var tVar])
    let expectedTrace := Expr.Let
      [(lVar, intListLit [10, 20], false)]
      (.Case (.Var lVar)
        [.Lam hVar (.Lam tVar
          (.Let [(m1Var, traceExpr "mid" (addInt (.Var hVar) (intLit 5)), false)]
            (.Constr 0 [.Var hVar, .Var m1Var, .Var tVar]))),
         .Error])
    checkAlphaEq "non-adjacent head; trace; tail" (Advanced.generalListFusion exprTrace) expectedTrace
    checkTraceAndNative "non_adjacent_head_trace_tail" exprTrace

    let exprDiv := Expr.Let
      [(lVar, intListLit [1, 2], false),
       (kVar, intLit 10, false),
       (hVar, headApp (.Var lVar), false),
       (m1Var, divInt (.Var kVar) (intLit 0), false),
       (tVar, tailApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var m1Var, .Var tVar])
    let expectedDiv := letSeq
      [(lVar, intListLit [1, 2], false),
       (kVar, intLit 10, false)]
      (.Case (.Var lVar)
        [.Lam hVar (.Lam tVar
          (.Let [(m1Var, divInt (.Var kVar) (intLit 0), false)]
            (.Constr 0 [.Var hVar, .Var m1Var, .Var tVar]))),
         .Error])
    checkAlphaEq "non-adjacent head; divideInteger; tail" (Advanced.generalListFusion exprDiv) expectedDiv
    checkTraceAndNative "non_adjacent_head_div_tail" exprDiv

    let exprUnknown := Expr.Lam f (Expr.Let
      [(lVar, intListLit [1, 2], false),
       (tVar, tailApp (.Var lVar), false),
       (m1Var, .App (.Var f) (intLit 1), false),
       (hVar, headApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var m1Var, .Var tVar]))
    let expectedUnknown := Expr.Lam f (Expr.Let
      [(lVar, intListLit [1, 2], false)]
      (.Case (.Var lVar)
        [.Lam hVar (.Lam tVar
          (.Let [(m1Var, .App (.Var f) (intLit 1), false)]
            (.Constr 0 [.Var hVar, .Var m1Var, .Var tVar]))),
         .Error]))
    checkAlphaEq "non-adjacent tail; unknown app; head"
      (Advanced.generalListFusion exprUnknown) expectedUnknown

  test "non_adjacent_tail_pure_head_fuses" do
    let expr := Expr.Let
      [(lVar, intListLit [7, 8, 9], false),
       (kVar, intLit 2, false),
       (tVar, tailApp (.Var lVar), false),
       (m1Var, mulInt (.Var kVar) (intLit 5), false),
       (m2Var, .Delay (intLit 99), false),
       (hVar, headApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var m1Var, .Force (.Var m2Var), .Var tVar])
    let expected := letSeq
      [(lVar, intListLit [7, 8, 9], false),
       (kVar, intLit 2, false)]
      (.Case (.Var lVar)
        [.Lam hVar (.Lam tVar
          (letSeq [(m1Var, mulInt (.Var kVar) (intLit 5), false),
                   (m2Var, .Delay (intLit 99), false)]
            (.Constr 0 [.Var hVar, .Var m1Var, .Force (.Var m2Var), .Var tVar]))),
         .Error])
    checkAlphaEq "non-adjacent tail; total; head" (Advanced.generalListFusion expr) expected
    checkTraceAndNative "non_adjacent_tail_pure_head" expr

  test "aliased_destructors_and_nested_fix_fuse" do
    let expr := Expr.Fix f (.Lam dVar
      (.Let [(lVar, unListApp (.Var dVar), false),
             (hdFnVar, .Force (.Builtin .HeadList), false),
             (tlVar, tailApp (.Var lVar), false),
             (tVar, .Var tlVar, false),
             (m1Var, intLit 100, false),
             (hVar, .App (.Var hdFnVar) (.Var lVar), false)]
        (.Constr 0 [unIApp (.Var hVar), .Var m1Var, nullApp (.Var tVar)])))
    let expected := Expr.Fix f (.Lam dVar
      (letSeq [(lVar, unListApp (.Var dVar), false),
               (hdFnVar, .Force (.Builtin .HeadList), false)]
        (.Case (.Var lVar)
          [.Lam hVar (.Lam tlVar
            (letSeq [(tVar, .Var tlVar, false),
                     (m1Var, intLit 100, false)]
              (.Constr 0 [unIApp (.Var hVar), .Var m1Var, nullApp (.Var tVar)]))),
           .Error])))
    let fused := Advanced.generalListFusion expr
    checkAlphaEq "aliased destructors inside Fix/Lam" fused expected
    for (arg, idx) in
        [dataListLit [],
         dataListLit [.I 42],
         dataListLit [.I 7, .I 8],
         dataListLit [.B ByteArray.empty, .I 1],
         .Lit (.Data (.I 1), .AtomicType .TypeData)].zipIdx do
      let origApp := Expr.App expr arg
      let optApp := Expr.App fused arg
      checkEq s!"aliased_destructors {idx}/trace"
        (← Soundness.tracedObservation optApp) (← Soundness.tracedObservation origApp)
      let origTerm ← requireTerm (lowerExpr origApp)
      let optTerm ← requireTerm (lowerExpr optApp)
      checkEq s!"aliased_destructors {idx}/native"
        (← observeNative optTerm) (← observeNative origTerm)

  test "negative_and_guard_cases_not_fused" do
    -- 1. Unknown non-list variable is NOT fused
    let unknownList := Expr.Lam z (letSeq
      [(tVar, tailApp (.Var z), false),
       (hVar, headApp (.Var z), false)]
      (.Constr 0 [.Var hVar, .Var tVar]))
    checkAlphaEq "unknown non-list not fused" (Advanced.generalListFusion unknownList) unknownList

    -- 2. `r2` depending on `middle` binder `m` is NOT fused
    let depOnMiddle := letSeq
      [(lVar, intListLit [10, 20], false),
       (hVar, headApp (.Var lVar), false),
       (m1Var, .Force (.Builtin .TailList), false),
       (tVar, .App (.Var m1Var) (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var tVar])
    checkAlphaEq "r2 depending on middle not fused"
      (Advanced.generalListFusion depOnMiddle) depOnMiddle
    checkEq "r2 depending on middle case count"
      (countCases (Advanced.generalListFusion depOnMiddle)) 0

    -- 3. Shadowing binder (`let l = ...` between `headList l` and `tailList l`) is NOT fused
    let shadowList := Expr.Let
      [(lVar, intListLit [1, 2], false),
       (hVar, headApp (.Var lVar), false),
       (lVar, intListLit [3, 4], false),
       (tVar, tailApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var tVar])
    checkEq "shadowing list binder not fused" (countCases (Advanced.generalListFusion shadowList)) 0

    -- 4. Same-kind destructors (`head; head`) are NOT fused
    let sameKind := letSeq
      [(lVar, intListLit [1, 2], false),
       (hVar, headApp (.Var lVar), false),
       (tVar, headApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var tVar])
    checkAlphaEq "same-kind head; head not fused" (Advanced.generalListFusion sameKind) sameKind

    -- 5. Partial / unforced builtin is NOT fused
    let partialBuiltin := letSeq
      [(lVar, intListLit [1, 2], false),
       (hVar, .App (.Builtin .HeadList) (.Var lVar), false),
       (tVar, tailApp (.Var lVar), false)]
      (.Constr 0 [.Var hVar, .Var tVar])
    checkAlphaEq "unforced HeadList not fused"
      (Advanced.generalListFusion partialBuiltin) partialBuiltin

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("swapped nonempty",
          Expr.Let
            [(lVar, intListLit [10, 20], false),
             (tVar, tailApp (.Var lVar), false),
             (hVar, headApp (.Var lVar), false)]
            (traceExpr "cons" (addInt (.Var hVar) (intLit 1))))
      , ("swapped empty fails",
          Expr.Let
            [(lVar, intListLit [], false),
             (tVar, tailApp (.Var lVar), false),
             (hVar, headApp (.Var lVar), false)]
            (traceExpr "unreachable" (.Var hVar)))
      , ("non-adjacent head-unIData-tail empty fails without trace",
          Expr.Let
            [(dVar, dataListLit [], false),
             (lVar, unListApp (.Var dVar), false),
             (hVar, headApp (.Var lVar), false),
             (m1Var, traceExpr "after-head" (unIApp (.Var hVar)), false),
             (tVar, tailApp (.Var lVar), false)]
            (traceExpr "unreachable" (addInt (.Var m1Var) (intLit 1))))
      , ("non-adjacent head-unIData-tail bad element fails after head",
          Expr.Let
            [(dVar, dataListLit [.B ByteArray.empty], false),
             (lVar, unListApp (.Var dVar), false),
             (hVar, headApp (.Var lVar), false),
             (m1Var, unIApp (.Var hVar), false),
             (tVar, tailApp (.Var lVar), false)]
            (traceExpr "unreachable" (.Var m1Var)))
      , ("non-adjacent head-trace-tail preserves trace order",
          Expr.Let
            [(lVar, intListLit [1, 2], false),
             (hVar, headApp (.Var lVar), false),
             (m1Var, traceExpr "first" (addInt (.Var hVar) (intLit 5)), false),
             (tVar, tailApp (.Var lVar), false)]
            (traceExpr "second" (addInt (.Var hVar) (.Var m1Var))))
      , ("non-adjacent tail-unConstrData-head nonempty",
          Expr.Let
            [(dVar, dataListLit [.Constr 0 [.I 3], .Constr 1 []], false),
             (lVar, unListApp (.Var dVar), false),
             (tVar, tailApp (.Var lVar), false),
             (m1Var, traceExpr "mid" (nullApp (.Var tVar)), false),
             (hVar, headApp (.Var lVar), false)]
            (traceExpr "done" (.Constr 0 [unConstrApp (.Var hVar), .Var m1Var])))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open function mimicking EnumDispatch/Vesting: `headList l; unIData h; trace; tailList l`
    let openProgram := Expr.Lam dVar
      (.Let [(lVar, unListApp (.Var dVar), false),
             (hVar, headApp (.Var lVar), false),
             (m1Var, unIApp (.Var hVar), false),
             (m2Var, traceExpr "elem" (.Var m1Var), false),
             (tVar, tailApp (.Var lVar), false)]
        (traceExpr "tail-empty" (.Constr 0 [.Var m2Var, nullApp (.Var tVar)])))
    let optProgram := Advanced.generalListFusion openProgram
    for (arg, idx) in
        [dataListLit [],
         dataListLit [.I 42],
         dataListLit [.I 7, .I 8, .I 9],
         dataListLit [.B ByteArray.empty, .I 1],
         .Lit (.Data (.I 1), .AtomicType .TypeData)].zipIdx do
      let origApp := Expr.App openProgram arg
      let optApp := Expr.App optProgram arg
      checkEq s!"open app {idx}/trace"
        (← Soundness.tracedObservation optApp) (← Soundness.tracedObservation origApp)
      let origTerm ← requireTerm (lowerExpr origApp)
      let optTerm ← requireTerm (lowerExpr optApp)
      checkEq s!"open app {idx}/native"
        (← observeNative optTerm) (← observeNative origTerm)

end Test.MIR.Opt.GeneralListFusion
