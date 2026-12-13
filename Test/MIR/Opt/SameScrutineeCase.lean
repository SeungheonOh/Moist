import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.SameScrutineeCase
import Moist.MIR.Compile

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.SameScrutineeCase

open Moist.MIR Moist.Plutus Moist.Plutus.Term Test.MIR Test.Framework

private def x := sourceVar 1001
private def h := sourceVar 1002
private def t := sourceVar 1003
private def h2 := sourceVar 1004
private def t2 := sourceVar 1005
private def a := sourceVar 1006
private def b := sourceVar 1007
private def a2 := sourceVar 1008
private def b2 := sourceVar 1009
private def r := sourceVar 1010
private def f0 := sourceVar 1011
private def f1 := sourceVar 1012
private def f2 := sourceVar 1013
private def g0 := sourceVar 1014
private def g1 := sourceVar 1015
private def g2 := sourceVar 1016
private def fnVar := sourceVar 1017
private def p := sourceVar 1018
private def inp := sourceVar 1019

private def integerList (values : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (values.map .Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

private def nullListExpr (e : Expr) : Expr :=
  .App (.Force (.Builtin .NullList)) e

private def headListExpr (e : Expr) : Expr :=
  .App (.Force (.Builtin .HeadList)) e

private def tailListExpr (e : Expr) : Expr :=
  .App (.Force (.Builtin .TailList)) e

private def fstPairExpr (e : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .FstPair))) e

private def sndPairExpr (e : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .SndPair))) e

private def eqIntExpr (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def addIntExpr (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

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

private def compare (label : String) (expression : Expr) : IO Unit := do
  let optimized := Advanced.sameScrutineeCase expression
  let baseline ← nativeObservation (← lowerChecked expression)
  let optNative ← nativeObservation (← lowerChecked optimized)
  checkEq s!"{label}/native" optNative baseline
  let baselineTrace ← Soundness.tracedObservation expression
  let optTrace ← Soundness.tracedObservation optimized
  check s!"{label}/trace" (optTrace == baselineTrace)

private partial def countCases : Expr → Nat
  | .Case scrut alts => alts.foldl (fun n alt => n + countCases alt) (1 + countCases scrut)
  | .Let bindings body => bindings.foldl (fun n (_, rhs, _) => n + countCases rhs) (countCases body)
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countCases body
  | .App fn arg => countCases fn + countCases arg
  | .Constr _ fields => fields.foldl (fun n fld => n + countCases fld) 0
  | _ => 0

private partial def containsBuiltin : BuiltinFun → Expr → Bool
  | target, .Builtin b => b == target
  | target, .Let bindings body =>
    containsBuiltin target body || bindings.any (fun (_, rhs, _) => containsBuiltin target rhs)
  | target, .Lam _ body | target, .Fix _ body | target, .Force body | target, .Delay body =>
    containsBuiltin target body
  | target, .App fn arg => containsBuiltin target fn || containsBuiltin target arg
  | target, .Constr _ fields => fields.any (containsBuiltin target)
  | target, .Case scrut alts =>
    containsBuiltin target scrut || alts.any (containsBuiltin target)
  | _, _ => false

def tests : TestTree := suite "same scrutinee case" do
  test "list_cons_and_nil_rewrites" do
    -- Inside cons branch: nested Case, NullList, HeadList, TailList (including via resolveHead) are eliminated
    let consBody : Expr :=
      .Let [(fnVar, .Force (.Builtin .NullList), false)]
        (addIntExpr
          (addIntExpr (headListExpr (.Var x))
            (.Case (.Var x) [.Lam h2 (.Lam t2 (addIntExpr (.Var h2) (headListExpr (tailListExpr (.Var x))))), intLit 0]))
          (.Case (.App (.Var fnVar) (.Var x)) [intLit 10, intLit 20]))
    let prog (vals : List Int) : Expr :=
      .Let [(x, integerList vals, false)]
        (.Case (.Var x)
          [.Lam h (.Lam t consBody),
           .Case (.Var x)
             [intLit 99,
              .Case (nullListExpr (.Var x)) [intLit 1, intLit 42]]])
    let opt := Advanced.sameScrutineeCase (prog [3, 4, 5])
    checkEq "outer list case and folded Bool cases remain (inner Var x cases eliminated)" (countCases opt) 3
    check "direct NullList on cons and nil branches eliminated" (!containsBuiltin .NullList (Advanced.sameScrutineeCase
      (.Let [(x, integerList [3, 4], false)]
        (.Case (.Var x) [.Lam h (.Lam t (nullListExpr (.Var x))), nullListExpr (.Var x)]))))
    check "HeadList on cons scrutinee eliminated" (!containsBuiltin .HeadList (Advanced.sameScrutineeCase
      (.Let [(x, integerList [3, 4], false)]
        (.Case (.Var x) [.Lam h (.Lam t (headListExpr (.Var x))), intLit 0]))))
    check "TailList on cons scrutinee eliminated" (!containsBuiltin .TailList (Advanced.sameScrutineeCase
      (.Let [(x, integerList [3, 4], false)]
        (.Case (.Var x) [.Lam h (.Lam t (headListExpr (tailListExpr (.Var x)))), intLit 0]))))
    -- Nil branch headList / tailList become Error
    let nilHead := Advanced.sameScrutineeCase
      (.Let [(x, integerList [], false)]
        (.Case (.Var x) [.Lam h (.Lam t (.Var h)), headListExpr (.Var x)]))
    check "HeadList on nil branch becomes Error" (!containsBuiltin .HeadList nilHead)
    let nilTail := Advanced.sameScrutineeCase
      (.Let [(x, integerList [], false)]
        (.Case (.Var x) [.Lam h (.Lam t (.Var h)), tailListExpr (.Var x)]))
    check "TailList on nil branch becomes Error" (!containsBuiltin .TailList nilTail)
    for vals in [[3, 4, 5], [7], []] do
      compare s!"list/{vals}" (prog vals)
    compare "list/nil head error" (.Let [(x, integerList [], false)]
      (.Case (.Var x) [.Lam h (.Lam t (.Var h)), headListExpr (.Var x)]))
    compare "list/nil tail error" (.Let [(x, integerList [], false)]
      (.Case (.Var x) [.Lam h (.Lam t (.Var h)), tailListExpr (.Var x)]))

  test "pair_rewrites" do
    let dataTerm : Expr := .Lit (.Data (.Constr 7 [.I 10, .I 20]), .AtomicType .TypeData)
    let prog : Expr :=
      .Let [(p, .App (.Builtin .UnConstrData) dataTerm, false)]
        (.Case (.Var p)
          [.Lam a (.Lam b
            (addIntExpr
              (addIntExpr (fstPairExpr (.Var p)) (headListExpr (sndPairExpr (.Var p))))
              (.Case (.Var p) [.Lam a2 (.Lam b2 (.Var a2))])))])
    let opt := Advanced.sameScrutineeCase prog
    checkEq "only outer pair Case remains" (countCases opt) 1
    check "FstPair eliminated" (!containsBuiltin .FstPair opt)
    check "SndPair eliminated" (!containsBuiltin .SndPair opt)
    compare "pair/unconstr" prog

  test "bool_rewrites" do
    let prog (flag : Bool) : Expr :=
      .Let [(x, eqIntExpr (intLit (if flag then 1 else 0)) (intLit 1), false)]
        (.Case (.Var x)
          [.Case (.Var x) [intLit 100, intLit 200],
           .Case (.Var x) [intLit 300, intLit 400]])
    let opt := Advanced.sameScrutineeCase (prog true)
    checkEq "inner Bool cases eliminated" (countCases opt) 1
    compare "bool/false" (prog false)
    compare "bool/true" (prog true)

  test "int_rewrites" do
    let prog (k : Int) : Expr :=
      .Let [(x, addIntExpr (intLit k) (intLit 0), false)]
        (.Case (.Var x)
          [.Case (.Var x) [intLit 10, intLit 11, intLit 12],
           .Case (eqIntExpr (.Var x) (intLit 1))
             [intLit 99, .Case (.Var x) [intLit 20, intLit 21, intLit 22]],
           .Case (eqIntExpr (intLit 5) (.Var x))
             [.Case (.Var x) [intLit 30, intLit 31, intLit 32], intLit 88]])
    let opt := Advanced.sameScrutineeCase (prog 1)
    checkEq "outer integer Case and folded Bool cases remain (inner Var x cases eliminated)" (countCases opt) 3
    check "EqualsInteger eliminated inside integer branches" (!containsBuiltin .EqualsInteger opt)
    for k in [0, 1, 2, 5, -1] do
      compare s!"int/{k}" (prog k)

  test "record_rewrites" do
    let prog : Expr :=
      .Let [(r, .Constr 0 [intLit 10, intLit 20, intLit 30], false)]
        (.Case (.Var r)
          [.Lam f0 (.Lam f1 (.Lam f2
            (addIntExpr (.Var f0)
              (.Case (.Var r) [.Lam g0 (.Lam g1 (.Lam g2 (addIntExpr (.Var g1) (.Var g2))))]))))])
    let opt := Advanced.sameScrutineeCase prog
    checkEq "only outer record Case remains" (countCases opt) 1
    compare "record/constr0" prog

  test "negative_and_shadowing_guards" do
    -- Unknown scrutinee NOT rewritten
    let unknownInner : Expr :=
      .Lam inp (.Case (.Var inp) [.Case (.Var inp) [intLit 1, intLit 2], intLit 3])
    checkEq "unknown scrutinee keeps both cases" (countCases (Advanced.sameScrutineeCase unknownInner)) 2

    -- Shadowed scrutinee `x` by Lam NOT rewritten
    let shadowedX : Expr :=
      .Let [(x, eqIntExpr (intLit 0) (intLit 0), false)]
        (.Case (.Var x)
          [.Lam x (.Case (.Var x) [intLit 1, intLit 2]),
           intLit 3])
    checkEq "shadowed x by Lam keeps inner case" (countCases (Advanced.sameScrutineeCase shadowedX)) 2
    compare "shadowed_x_lam" (.App shadowedX (boolLit false))

    -- Shadowed scrutinee `x` by Let NOT rewritten
    let shadowedXLet : Expr :=
      .Let [(x, eqIntExpr (intLit 0) (intLit 0), false)]
        (.Case (.Var x)
          [.Let [(x, boolLit false, false)] (.Case (.Var x) [intLit 1, intLit 2]),
           intLit 3])
    checkEq "shadowed x by Let keeps inner case" (countCases (Advanced.sameScrutineeCase shadowedXLet)) 2
    compare "shadowed_x_let" shadowedXLet

    -- Shadowed `x` inside cons branch keeps HeadList
    let shadowedXHead : Expr :=
      .Let [(x, integerList [5, 6], false)]
        (.Case (.Var x)
          [.Lam h (.Lam t (.Lam x (headListExpr (.Var x)))),
           .Lam inp (intLit 0)])
    check "shadowed x inside cons branch keeps HeadList"
      (containsBuiltin .HeadList (Advanced.sameScrutineeCase shadowedXHead))
    compare "shadowed_x_head" (.App shadowedXHead (integerList [9, 10]))

    -- Shadowed field binder `h` drops `(x, .cons h t)` fact in `sameScrutineeWalk` (no alpha-renaming),
    -- while `sameScrutineeCase` preserves lexical scope via `uniqueOptimizationBinders`
    let shadowedH : Expr :=
      .Let [(x, integerList [5, 6], false)]
        (.Case (.Var x)
          [.Lam h (.Lam t
            (.Lam h (addIntExpr (.Var h) (headListExpr (.Var x))))),
           .Lam inp (intLit 0)])
    check "raw walk drops fact when field binder h is shadowed"
      (containsBuiltin .HeadList (Advanced.sameScrutineeWalk 2000 [] [] shadowedH))
    compare "shadowed_h_field" (.App shadowedH (intLit 100))

    -- List with > 2 alts untouched
    let listThreeAlts : Expr :=
      .Let [(x, integerList [1, 2], false)]
        (.Case (.Var x)
          [.Lam h (.Lam t (headListExpr (.Var x))),
           intLit 0,
           intLit 1])
    check "list with > 2 alts keeps HeadList" (containsBuiltin .HeadList (Advanced.sameScrutineeCase listThreeAlts))
    compare "list_3_alts" listThreeAlts

    -- Pair with > 1 alt untouched
    let dataTerm : Expr := .Lit (.Data (.Constr 1 [.I 9]), .AtomicType .TypeData)
    let pairTwoAlts : Expr :=
      .Let [(p, .App (.Builtin .UnConstrData) dataTerm, false)]
        (.Case (.Var p)
          [.Lam a (.Lam b (fstPairExpr (.Var p))),
           intLit 0])
    check "pair with > 1 alt keeps FstPair" (containsBuiltin .FstPair (Advanced.sameScrutineeCase pairTwoAlts))
    compare "pair_2_alts" pairTwoAlts

end Test.MIR.Opt.SameScrutineeCase
