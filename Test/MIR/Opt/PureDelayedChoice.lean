import Test.MIR.Opt.Soundness
import Moist.MIR.Compile
import Moist.MIR.Optimize.Advanced.PureDelayedChoice

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.PureDelayedChoice

open Moist.MIR Moist.Plutus Moist.Plutus.Term Test.MIR Test.Framework

private def x := sourceVar 901
private def y := sourceVar 902
private def d := sourceVar 903
private def d2 := sourceVar 904
private def b := sourceVar 905
private def sel := sourceVar 906
private def rec := sourceVar 907
private def xs := sourceVar 908
private def hd := sourceVar 909
private def tl := sourceVar 910
private def f := sourceVar 911
private def p := sourceVar 912

private def trace (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def addInt (a c : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) a) c

private def eqInt (a c : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) a) c

private def headList (v : Expr) : Expr := .App (.Force (.Builtin .HeadList)) v
private def tailList (v : Expr) : Expr := .App (.Force (.Builtin .TailList)) v
private def unIData (v : Expr) : Expr := .App (.Builtin .UnIData) v

private def chooseListSel : Expr := .Force (.Force (.Builtin .ChooseList))
private def iteSel : Expr := .Force (.Builtin .IfThenElse)

private def intList (vals : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (vals.map .Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def dataIntList (vals : List Int) : Expr :=
  .Lit (.dataList (vals.map fun n => .I n),
    .TypeOperator (.TypeList (.AtomicType .TypeData)))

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
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def compareExpr (label : String) (script : Expr) (arguments : List Expr) : IO Unit := do
  let optimized := Advanced.lowerPureDelayedChoices script
  let rawTerm ← requireTerm (lowerExpr script)
  let optTerm ← requireTerm (lowerExpr optimized)
  for (arg, idx) in arguments.zipIdx do
    let appliedOrig := Expr.App script arg
    let appliedOpt := Expr.App optimized arg
    let argTerm ← requireTerm (lowerExpr arg)
    let expectedNative ← observeNative (.Apply rawTerm argTerm)
    let actualNative ← observeNative (.Apply optTerm argTerm)
    checkEq s!"{label}/{idx}/native" actualNative expectedNative
    let expectedTrace ← Soundness.tracedObservation appliedOrig
    let actualTrace ← Soundness.tracedObservation appliedOpt
    check s!"{label}/{idx}/trace" (actualTrace == expectedTrace)

private partial def containsBuiltin : BuiltinFun → Expr → Bool
  | target, .Builtin fn => fn == target
  | target, .Let binds body =>
    containsBuiltin target body || binds.any (fun (_, rhs, _) => containsBuiltin target rhs)
  | target, .Lam _ body | target, .Fix _ body | target, .Force body | target, .Delay body =>
    containsBuiltin target body
  | target, .App fn arg => containsBuiltin target fn || containsBuiltin target arg
  | target, .Constr _ fields => fields.any (containsBuiltin target)
  | target, .Case scrut alts =>
    containsBuiltin target scrut || alts.any (containsBuiltin target)
  | _, _ => false

def tests : TestTree := suite "pure-delayed-choice" do
  test "chooseList_var_bound_delay_arms" do
    -- CSE-style shared delay variable in empty arm and literal Delay in nonempty arm
    let script1 : Expr :=
      .Lam x (.Let [(d, .Delay (intLit 100), false)]
        (.Force (.App (.App (.App chooseListSel (.Var x)) (.Var d))
          (.Delay (addInt (headList (.Var x)) (intLit 1))))))
    let opt1 := Advanced.lowerPureDelayedChoices script1
    check "chooseList lowered to NullList Case" (!containsBuiltin .ChooseList opt1)
    check "NullList introduced" (containsBuiltin .NullList opt1)
    compareExpr "chooseList_var_empty" script1
      [intList [], intList [5], intList [7, 8], intLit 42, boolLit true]

    -- CSE-style shared delay variable in BOTH arms (with aliased selector)
    let script2 : Expr :=
      .Lam x (.Let
        [(sel, chooseListSel, false),
         (d, .Delay (intLit 10), false),
         (d2, .Delay (addInt (headList (.Var x)) (intLit 20)), false)]
        (.Force (.App (.App (.App (.Var sel) (.Var x)) (.Var d)) (.Var d2))))
    let opt2 := Advanced.lowerPureDelayedChoices script2
    let expected2 : Expr :=
      .Lam x (.Let [(sel, chooseListSel, false)]
        (.Let [(d, .Delay (intLit 10), false)]
          (.Let [(d2, .Delay (addInt (headList (.Var x)) (intLit 20)), false)]
            (.Case (.App (.Force (.Builtin .NullList)) (.Var x)) [.Force (.Var d2), .Force (.Var d)]))))
    check "both var-bound delays lowered" (alphaEq opt2 expected2)
    compareExpr "chooseList_both_vars" script2
      [intList [], intList [3], intList [9, 10], intLit 0]

    -- NestedLists-style recursive worker sharing `let d = delay (rec (tail xs))` across chooseList & ite
    let nestedWorker : Expr :=
      .Fix rec (.Lam xs
        (.Let [(d, .Delay (.App (.Var rec) (tailList (.Var xs))), false)]
          (.Force (.App (.App (.App chooseListSel (.Var xs)) (.Delay (intLit 0)))
            (.Delay (.Force (.App (.App (.App iteSel (eqInt (unIData (headList (.Var xs))) (intLit 0)))
              (.Var d))
              (.Delay (addInt (unIData (headList (.Var xs))) (.Force (.Var d)))))))))))
    let optWorker := Advanced.lowerPureDelayedChoices nestedWorker
    check "NestedLists worker eliminates ChooseList" (!containsBuiltin .ChooseList optWorker)
    check "NestedLists worker eliminates IfThenElse" (!containsBuiltin .IfThenElse optWorker)
    compareExpr "nested_lists_worker" nestedWorker
      [dataIntList [], dataIntList [0], dataIntList [3, 0, 4], dataIntList [0, 5, 0, 6], intLit 9]

  test "ifThenElse_var_bound_delay_arms" do
    -- Known boolean via comparison, CSE-shared delay in then-arm
    let script1 : Expr :=
      .Lam x (.Let [(d, .Delay (addInt (.Var x) (intLit 10)), false)]
        (.Force (.App (.App (.App iteSel (eqInt (.Var x) (intLit 0))) (.Var d))
          (.Delay (addInt (.Var x) (intLit 1))))))
    let opt1 := Advanced.lowerPureDelayedChoices script1
    check "ite with var-bound delay lowered" (!containsBuiltin .IfThenElse opt1)
    compareExpr "ite_var_then" script1 [intLit (-1), intLit 0, intLit 1, intLit 5]

    -- Known boolean via let-bound variable, aliased selector, both arms var-bound delays
    let script2 : Expr :=
      .Lam x (.Let
        [(sel, iteSel, false),
         (b, eqInt (.Var x) (intLit 7), false),
         (d, .Delay (intLit 111), false),
         (d2, .Delay (intLit 222), false)]
        (.Force (.App (.App (.App (.Var sel) (.Var b)) (.Var d)) (.Var d2))))
    let opt2 := Advanced.lowerPureDelayedChoices script2
    let expected2 : Expr :=
      .Lam x (.Let [(sel, iteSel, false)]
        (.Let [(b, eqInt (.Var x) (intLit 7), false)]
          (.Let [(d, .Delay (intLit 111), false)]
            (.Let [(d2, .Delay (intLit 222), false)]
              (.Case (.Var b) [.Force (.Var d2), .Force (.Var d)])))))
    check "ite with let-bound bool and both delay vars lowered" (alphaEq opt2 expected2)
    compareExpr "ite_both_vars" script2 [intLit 0, intLit 7, intLit 8]

  test "let_bound_partial_applications" do
    -- ProgrammableLogicGlobal-style: let p = ChooseList xs in Force (p (Delay False) (Delay body))
    let partialChoose : Expr :=
      .Lam xs (.Let [(p, .App chooseListSel (.Var xs), false)]
        (.Force (.App (.App (.Var p) (.Delay (boolLit false)))
          (.Delay (eqInt (headList (.Var xs)) (intLit 3))))))
    let optPartialChoose := Advanced.lowerPureDelayedChoices partialChoose
    let expectedPartialChoose : Expr :=
      .Lam xs (.Let [(p, .App chooseListSel (.Var xs), false)]
        (.Case (.App (.Force (.Builtin .NullList)) (.Var xs))
          [eqInt (headList (.Var xs)) (intLit 3), boolLit false]))
    check "let-bound partial ChooseList lowered" (alphaEq optPartialChoose expectedPartialChoose)
    compareExpr "partial_chooseList_var" partialChoose
      [intList [], intList [3], intList [4, 5], intLit 0]

    -- Let-bound partial ChooseList with aliased selector, aliased p, and var-bound delay arm
    let partialChooseVarDelay : Expr :=
      .Lam xs (.Let [(sel, chooseListSel, false)]
        (.Let [(p, .App (.Var sel) (.Var xs), false)]
          (.Let [(d, .Delay (intLit 0), false)]
            (.Force (.App (.App (.Var p) (.Var d)) (.Delay (headList (.Var xs))))))))
    let optPartialChooseVar := Advanced.lowerPureDelayedChoices partialChooseVarDelay
    let expectedPartialChooseVar : Expr :=
      .Lam xs (.Let [(sel, chooseListSel, false)]
        (.Let [(p, .App (.Var sel) (.Var xs), false)]
          (.Let [(d, .Delay (intLit 0), false)]
            (.Case (.App (.Force (.Builtin .NullList)) (.Var xs))
              [headList (.Var xs), .Force (.Var d)]))))
    check "let-bound partial ChooseList with var delay lowered"
      (alphaEq optPartialChooseVar expectedPartialChooseVar)
    compareExpr "partial_chooseList_var_delay" partialChooseVarDelay
      [intList [], intList [7], intList [8, 9]]

    -- Let-bound partial IfThenElse on known-Boolean Var: let p = IfThenElse cond in Force (p (Delay t) (Delay f))
    let partialIte : Expr :=
      .Lam x (.Let [(b, eqInt (.Var x) (intLit 0), false)]
        (.Let [(p, .App iteSel (.Var b), false)]
          (.Force (.App (.App (.Var p) (.Delay (intLit 10))) (.Delay (intLit 20))))))
    let optPartialIte := Advanced.lowerPureDelayedChoices partialIte
    let expectedPartialIte : Expr :=
      .Lam x (.Let [(b, eqInt (.Var x) (intLit 0), false)]
        (.Let [(p, .App iteSel (.Var b), false)]
          (.Case (.Var b) [intLit 20, intLit 10])))
    check "let-bound partial IfThenElse lowered" (alphaEq optPartialIte expectedPartialIte)
    compareExpr "partial_ite_var" partialIte [intLit (-1), intLit 0, intLit 1]

    -- Let-bound partial IfThenElse on Bool literal with var-bound delay arm
    let partialIteLit : Expr :=
      .Lam x (.Let [(p, .App iteSel (boolLit true), false)]
        (.Let [(d, .Delay (addInt (.Var x) (intLit 5)), false)]
          (.Force (.App (.App (.Var p) (.Var d)) (.Delay (intLit 0))))))
    let optPartialIteLit := Advanced.lowerPureDelayedChoices partialIteLit
    let expectedPartialIteLit : Expr :=
      .Lam x (.Let [(p, .App iteSel (boolLit true), false)]
        (.Let [(d, .Delay (addInt (.Var x) (intLit 5)), false)]
          (.Case (boolLit true) [intLit 0, .Force (.Var d)])))
    check "let-bound partial IfThenElse on Bool literal lowered"
      (alphaEq optPartialIteLit expectedPartialIteLit)
    compareExpr "partial_ite_lit" partialIteLit [intLit 3, intLit 9]

  test "force_case_zero_field_scrutinee" do
    -- Known boolean scrutinee with mixed Delay, var-bound Delay, and Error
    let scriptBool : Expr :=
      .Lam x (.Let [(d, .Delay (addInt (.Var x) (intLit 100)), false)]
        (.Force (.Case (eqInt (.Var x) (intLit 0)) [.Var d, .Delay (intLit 42)])))
    let optBool := Advanced.lowerPureDelayedChoices scriptBool
    check "boolean Force (Case ...) unwrapped" (alphaEq optBool
      (.Lam x (.Let [(d, .Delay (addInt (.Var x) (intLit 100)), false)]
        (.Case (eqInt (.Var x) (intLit 0)) [.Force (.Var d), intLit 42]))))
    compareExpr "force_case_bool" scriptBool [intLit 0, intLit 1, intLit (-3)]

    -- Known boolean scrutinee with Error and var-bound Delay
    let scriptBoolErr : Expr :=
      .Lam x (.Let [(d, .Delay (intLit 99), false)]
        (.Force (.Case (eqInt (.Var x) (intLit 0)) [.Error, .Var d])))
    let optBoolErr := Advanced.lowerPureDelayedChoices scriptBoolErr
    check "boolean Force (Case ...) preserves Error" (alphaEq optBoolErr
      (.Lam x (.Let [(d, .Delay (intLit 99), false)]
        (.Case (eqInt (.Var x) (intLit 0)) [.Error, .Force (.Var d)]))))
    compareExpr "force_case_bool_err" scriptBoolErr [intLit 0, intLit 1]

    -- Known integer scrutinee with mixed Delay, var-bound Delay, Error
    let scriptInt : Expr :=
      .Lam x (.Let [(d, .Delay (intLit 20), false)]
        (.Force (.Case (addInt (.Var x) (intLit 0)) [.Delay (intLit 10), .Var d, .Error])))
    let optInt := Advanced.lowerPureDelayedChoices scriptInt
    check "integer Force (Case ...) unwrapped" (alphaEq optInt
      (.Lam x (.Let [(d, .Delay (intLit 20), false)]
        (.Case (addInt (.Var x) (intLit 0)) [intLit 10, .Force (.Var d), .Error]))))
    compareExpr "force_case_int" scriptInt [intLit (-1), intLit 0, intLit 1, intLit 2, intLit 3]

  test "negative_and_guard_cases" do
    -- 1. Impure branch NOT lowered before ChooseList / IfThenElse
    let impureChoose1 : Expr :=
      .Lam x (.Force (.App (.App (.App chooseListSel (.Var x))
        (trace "impure empty" (.Delay (intLit 1)))) (.Delay (intLit 2))))
    check "impure empty ChooseList untouched"
      (alphaEq impureChoose1 (Advanced.lowerPureDelayedChoices impureChoose1))
    compareExpr "impure_choose_empty" impureChoose1 [intList [], intList [1], intLit 0]

    let impureChoose2 : Expr :=
      .Lam x (.Force (.App (.App (.App chooseListSel (.Var x))
        (.Delay (intLit 1))) .Error))
    check "impure error ChooseList untouched"
      (alphaEq impureChoose2 (Advanced.lowerPureDelayedChoices impureChoose2))
    compareExpr "impure_choose_error" impureChoose2 [intList [], intList [1]]

    let impureIte : Expr :=
      .Lam x (.Force (.App (.App (.App iteSel (eqInt (.Var x) (intLit 0)))
        (trace "impure then" (.Delay (intLit 1)))) (.Delay (intLit 2))))
    check "impure IfThenElse untouched"
      (alphaEq impureIte (Advanced.lowerPureDelayedChoices impureIte))
    compareExpr "impure_ite" impureIte [intLit 0, intLit 1]

    -- 2. Unknown / non-boolean IfThenElse condition NOT lowered to Case
    let unknownIte : Expr :=
      .Lam x (.Let [(d, .Delay (intLit 1), false)]
        (.Force (.App (.App (.App iteSel (.Var x)) (.Var d)) (.Delay (intLit 2)))))
    check "unknown IfThenElse condition untouched"
      (alphaEq unknownIte (Advanced.lowerPureDelayedChoices unknownIte))
    compareExpr "unknown_ite_cond" unknownIte [boolLit true, boolLit false, intLit 0]

    -- 3. Constructor Case NOT unwrapped by Force (Case ...)
    let constrCase : Expr :=
      .Lam x (.Force (.Case (.Constr 0 [.Var x]) [.Lam y (.Delay (.Var y))]))
    check "constructor Case untouched"
      (alphaEq constrCase (Advanced.lowerPureDelayedChoices constrCase))
    compareExpr "constr_case" constrCase [intLit 5]

    let unknownCase : Expr :=
      .Lam x (.Force (.Case (.Var x) [.Delay (intLit 1), .Delay (intLit 2)]))
    check "unknown scrutinee Case untouched"
      (alphaEq unknownCase (Advanced.lowerPureDelayedChoices unknownCase))
    compareExpr "unknown_scrut_case" unknownCase [boolLit true, boolLit false, .Constr 0 []]

    let impureCaseAlt : Expr :=
      .Lam x (.Force (.Case (eqInt (.Var x) (intLit 0))
        [.Delay (intLit 1), .App (.Builtin .AddInteger) (intLit 1)]))
    check "impure non-Error Case alternative untouched"
      (alphaEq impureCaseAlt (Advanced.lowerPureDelayedChoices impureCaseAlt))

    -- 4. Non-delay arguments untouched
    let nonDelayChoose : Expr :=
      .Lam x (.Lam y (.Lam b (.Force (.App (.App (.App chooseListSel (.Var x)) (.Var y)) (.Var b)))))
    check "non-delay ChooseList args untouched"
      (alphaEq nonDelayChoose (Advanced.lowerPureDelayedChoices nonDelayChoose))

    let nonDelayIte : Expr :=
      .Lam x (.Lam y (.Lam b (.Force (.App (.App (.App iteSel (eqInt (.Var x) (intLit 0))) (.Var y)) (.Var b)))))
    check "non-delay IfThenElse args untouched"
      (alphaEq nonDelayIte (Advanced.lowerPureDelayedChoices nonDelayIte))

    let nonDelayCase : Expr :=
      .Lam x (.Lam y (.Lam b (.Force (.Case (eqInt (.Var x) (intLit 0)) [.Var y, .Var b]))))
    check "non-delay Case args untouched"
      (alphaEq nonDelayCase (Advanced.lowerPureDelayedChoices nonDelayCase))

    -- Non-delay lit in ChooseList untouched
    let litChoose : Expr :=
      .Lam x (.Force (.App (.App (.App chooseListSel (.Var x)) (intLit 1)) (intLit 2)))
    check "literal non-delay ChooseList untouched"
      (alphaEq litChoose (Advanced.lowerPureDelayedChoices litChoose))
    compareExpr "lit_choose" litChoose [intList [], intList [1]]

    -- 5. Non-atomic scrutinee in let-bound partial ChooseList / IfThenElse NOT lowered
    let nonAtomicPartialChoose : Expr :=
      .Lam xs (.Let [(p, .App chooseListSel (trace "eval list" (tailList (.Var xs))), false)]
        (.Force (.App (.App (.Var p) (.Delay (intLit 1))) (.Delay (intLit 2)))))
    check "non-atomic partial ChooseList scrutinee untouched"
      (alphaEq nonAtomicPartialChoose (Advanced.lowerPureDelayedChoices nonAtomicPartialChoose))
    compareExpr "non_atomic_partial_choose" nonAtomicPartialChoose
      [intList [1], intList [1, 2], intList []]

    let nonAtomicPartialIte : Expr :=
      .Lam x (.Let [(p, .App iteSel (trace "eval cond" (eqInt (.Var x) (intLit 0))), false)]
        (.Force (.App (.App (.Var p) (.Delay (intLit 1))) (.Delay (intLit 2)))))
    check "non-atomic partial IfThenElse scrutinee untouched"
      (alphaEq nonAtomicPartialIte (Advanced.lowerPureDelayedChoices nonAtomicPartialIte))
    compareExpr "non_atomic_partial_ite" nonAtomicPartialIte [intLit 0, intLit 1]

    -- Unknown / non-boolean var scrutinee in let-bound partial IfThenElse NOT lowered
    let unknownPartialIte : Expr :=
      .Lam x (.Let [(p, .App iteSel (.Var x), false)]
        (.Force (.App (.App (.Var p) (.Delay (intLit 1))) (.Delay (intLit 2)))))
    check "unknown var in partial IfThenElse untouched"
      (alphaEq unknownPartialIte (Advanced.lowerPureDelayedChoices unknownPartialIte))
    compareExpr "unknown_partial_ite" unknownPartialIte [boolLit true, boolLit false, intLit 0]

end Test.MIR.Opt.PureDelayedChoice
