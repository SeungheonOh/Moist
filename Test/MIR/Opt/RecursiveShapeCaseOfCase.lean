import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.RecursiveShapeCaseOfCase
import Moist.MIR.Lower
import Moist.Plutus.Eval

namespace Test.MIR.Opt.RecursiveShapeCaseOfCase

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace))
    (.Lit (.String message, .AtomicType .TypeString))) value

private def add (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .AddInteger) lhs) rhs

private def sub (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .SubtractInteger) lhs) rhs

private def eqInt (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsInteger) lhs) rhs

private def eqData (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .EqualsData) lhs) rhs

private def unIData (d : Expr) : Expr :=
  .App (.Builtin .UnIData) d

private def unListData (d : Expr) : Expr :=
  .App (.Builtin .UnListData) d

private def unMapData (d : Expr) : Expr :=
  .App (.Builtin .UnMapData) d

private def unConstrData (d : Expr) : Expr :=
  .App (.Builtin .UnConstrData) d

private def fstPair (p : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .FstPair))) p

private def sndPair (p : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .SndPair))) p

private def ifThenElse (c t e : Expr) : Expr :=
  .Force (.App (.App (.App (.Force (.Builtin .IfThenElse)) c) (.Delay t)) (.Delay e))

private def dataList (xs : List Int) : Expr :=
  .Lit (.Data (.List (xs.map .I)), .AtomicType .TypeData)

private def dataMap (kvs : List (Int × Int)) : Expr :=
  .Lit (.Data (.Map (kvs.map fun (k, v) => (.I k, .I v))), .AtomicType .TypeData)

private def intListLit (xs : List Int) : Expr :=
  .Lit (.ConstList (.AtomicType .TypeInteger) (xs.map Const.Integer),
    .TypeOperator (.TypeList (.AtomicType .TypeInteger)))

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
  let origTrace ← Soundness.tracedObservation original
  let origTerm ← requireTerm (lowerExpr original)
  let origNative ← observeNative origTerm
  for (name, candidate) in [
      ("core", Advanced.simplifyRecursiveShapeCaseCore original),
      ("full", Advanced.simplifyRecursiveShapeCase original)] do
    let optTrace ← Soundness.tracedObservation candidate
    checkEq s!"{label}/{name}/trace" optTrace origTrace
    let optTerm ← requireTerm (lowerExpr candidate)
    let optNative ← observeNative optTerm
    checkEq s!"{label}/{name}/native" optNative origNative

-- Distinct test variables
private def rec := sourceVar 950
private def key := sourceVar 951
private def xs := sourceVar 952
private def hd := sourceVar 953
private def tl := sourceVar 954
private def res := sourceVar 955
private def val := sourceVar 956
private def fn := sourceVar 957
private def zeroVar := sourceVar 958
private def out := sourceVar 959
private def extra := sourceVar 960

/-- 2-arg `Fix` simulating `AssocMap.lookup`:
    returns `Constr 0 []` on miss (`Nothing`) and `Constr 1 [sndPair hd]` on hit (`Just v`). -/
private def assocLookupFix : Expr :=
  .Fix rec (.Lam key (.Lam xs
    (.Case (.Var xs)
      [.Lam hd (.Lam tl
         (.Case (eqData (.Var key) (fstPair (.Var hd)))
           [.App (.App (.Var rec) (.Var key)) (.Var tl),
            .Constr 1 [sndPair (.Var hd)]])),
       .Constr 0 []])))

/-- 1-arg `Fix` returning `Option Int` (`Constr 0 []` | `Constr 1 [x]`) with an `.Error` branch. -/
private def findPositiveFix : Expr :=
  .Fix rec (.Lam xs
    (.Case (.Var xs)
      [.Lam hd (.Lam tl
         (.Case (eqInt (.Var hd) (intLit 0))
           [.Case (eqInt (.Var hd) (intLit (-1)))
              [.Constr 1 [.Var hd], .Error],
            .App (.Var rec) (.Var tl)])),
       .Constr 0 []]))

def tests : TestTree := suite "recursive-shape-case-of-case" do
  test "positive_option_fix_lookup_and_multi_arg_fix" do
    -- Single-arg Fix returning Option (`Constr 0 []` / `Constr 1 [x]`) fused into outer Case
    let expr1 := Expr.Let
      [(res, .App findPositiveFix (intListLit [0, 7, 0]), false)]
      (.Case (.Case (.Var res) [.Constr 0 [], .Lam x (.Constr 1 [add (.Var x) (intLit 10)])])
             [boolLit false, .Lam y (eqInt (.Var y) (intLit 17))])
    let expected1 := Expr.Let
      [(res, .App findPositiveFix (intListLit [0, 7, 0]), false)]
      (.Case (.Var res)
        [boolLit false,
         .Lam x (.Case (.Constr 1 [add (.Var x) (intLit 10)])
           [boolLit false, .Lam y (eqInt (.Var y) (intLit 17))])])
    checkAlphaEq "1-arg Fix Option case-of-case"
      (Advanced.simplifyRecursiveShapeCase expr1) expected1

    -- Multi-arg Fix (`assocLookupFix`) via Let-bound function
    let expr2 := Expr.Let
      [(fn, assocLookupFix, false),
       (res, .App (.App (.Var fn) (.Lit (.Data (.I 2), .AtomicType .TypeData)))
               (unMapData (dataMap [(1, 10), (2, 20)])), false)]
      (.Case (.Case (.Var res) [.Constr 0 [], .Lam x (.Constr 1 [unIData (.Var x)])])
             [boolLit false, .Lam y (eqInt (.Var y) (intLit 20))])
    let expected2 := Expr.Let
      [(fn, assocLookupFix, false),
       (res, .App (.App (.Var fn) (.Lit (.Data (.I 2), .AtomicType .TypeData)))
               (unMapData (dataMap [(1, 10), (2, 20)])), false)]
      (.Case (.Var res)
        [boolLit false,
         .Lam x (.Case (.Constr 1 [unIData (.Var x)])
           [boolLit false, .Lam y (eqInt (.Var y) (intLit 20))])])
    checkAlphaEq "2-arg Fix AssocMap.lookup case-of-case"
      (Advanced.simplifyRecursiveShapeCase expr2) expected2

    -- Inline multi-arg Fix (not let-bound) directly in Case scrutinee
    let expr3 := Expr.Case
      (.Case (.App (.App assocLookupFix (.Lit (.Data (.I 1), .AtomicType .TypeData)))
                (unMapData (dataMap [(1, 42)])))
        [.Constr 0 [], .Lam x (.Constr 1 [unIData (.Var x)])])
      [.Var zeroVar, .Lam y (add (.Var y) (intLit 1))]
    let expected3 := Expr.Case
      (.App (.App assocLookupFix (.Lit (.Data (.I 1), .AtomicType .TypeData)))
        (unMapData (dataMap [(1, 42)])))
      [.Var zeroVar,
       .Lam x (.Case (.Constr 1 [unIData (.Var x)])
         [.Var zeroVar, .Lam y (add (.Var y) (intLit 1))])]
    checkAlphaEq "inline 2-arg Fix case-of-case"
      (Advanced.simplifyRecursiveShapeCase expr3) expected3

  test "positive_force_delay_and_unreachable_tag_keep" do
    -- Force (IfThenElse c (Delay (App findPositiveFix xs)) (Delay (Constr 0 [])))
    let forcedScrut := ifThenElse (eqInt (.Var a) (intLit 0))
      (.App findPositiveFix (intListLit [5]))
      (.Constr 0 [])
    let exprForce := Expr.Case
      (.Case forcedScrut [.Constr 0 [], .Lam x (.Constr 1 [.Var x])])
      [boolLit false, boolLit true]
    let expectedForce := Expr.Case forcedScrut
      [boolLit false, .Lam x (.Case (.Constr 1 [.Var x]) [boolLit false, boolLit true])]
    checkAlphaEq "Force IfThenElse Fix case-of-case"
      (Advanced.simplifyRecursiveShapeCase exprForce) expectedForce

    -- Unreachable tag 0 (`none`) kept unchanged while tag 1 (`some 1`) pushes
    let onlyTag1Fix := Expr.Fix rec (.Lam xs
      (.Case (.Var xs)
        [.Lam hd (.Lam tl (.Constr 1 [.Var hd])),
         .Error]))
    let exprKeep := Expr.Case
      (.Case (.App onlyTag1Fix (intListLit [9]))
        [.Lam z (.Constr 0 [.Var z]), .Lam x (.Constr 1 [add (.Var x) (intLit 1)])])
      [boolLit false, boolLit true]
    let expectedKeep := Expr.Case (.App onlyTag1Fix (intListLit [9]))
      [.Lam z (.Constr 0 [.Var z]),
       .Lam x (.Case (.Constr 1 [add (.Var x) (intLit 1)]) [boolLit false, boolLit true])]
    checkAlphaEq "unreachable tag 0 kept while reachable tag 1 pushes"
      (Advanced.simplifyRecursiveShapeCase exprKeep) expectedKeep

  test "positive_traced_cek_and_native_eval_equivalence" do
    -- Closed Option-returning Fix lookup (hit, miss, and divergent/erroring branch)
    let closedLookup (k : Int) : Expr :=
      .Let [(fn, assocLookupFix, false),
            (res, traced "lookup"
              (.App (.App (.Var fn) (.Lit (.Data (.I k), .AtomicType .TypeData)))
                (unMapData (dataMap [(1, 100), (2, 200)]))), false)]
        (.Case (.Case (.Var res)
                 [traced "none" (.Constr 0 []),
                  .Lam x (traced "some" (.Constr 1 [add (unIData (.Var x)) (intLit 5)]))])
               [traced "out0" (intLit 0),
                .Lam y (traced "out1" (.Var y))])
    -- With small outer alts (Vars) so profitability triggers
    let closedLookupProfitable (k : Int) : Expr :=
      .Let [(zeroVar, intLit 0, false),
            (fn, assocLookupFix, false),
            (res, traced "lookup"
              (.App (.App (.Var fn) (.Lit (.Data (.I k), .AtomicType .TypeData)))
                (unMapData (dataMap [(1, 100), (2, 200)]))), false)]
        (.Case (.Case (.Var res)
                 [traced "none" (.Constr 0 []),
                  .Lam x (traced "some" (.Constr 1 [add (unIData (.Var x)) (intLit 5)]))])
               [.Var zeroVar,
                .Lam y (traced "out1" (.Var y))])
    checkTraceAndNative "assocLookup/hit" (closedLookupProfitable 2)
    checkTraceAndNative "assocLookup/miss" (closedLookupProfitable 9)
    checkTraceAndNative "assocLookup/nonprofit" (closedLookup 2)

    -- Divergent / erroring Fix branch preserving exact failure & traces
    let erroringFix (xsVals : List Int) : Expr :=
      .Let [(zeroVar, intLit 0, false),
            (res, traced "find" (.App findPositiveFix (intListLit xsVals)), false)]
        (.Case (.Case (.Var res)
                 [.Constr 0 [],
                  .Lam x (traced "found" (.Constr 1 [add (.Var x) (intLit 1)]))])
               [.Var zeroVar,
                .Lam y (traced "out" (.Var y))])
    checkTraceAndNative "findPos/hit" (erroringFix [0, 7, -1])
    checkTraceAndNative "findPos/miss" (erroringFix [0, 0])
    checkTraceAndNative "findPos/error_in_fix" (erroringFix [0, -1, 7])

    -- Erroring inner alt inside Case
    let errorInnerAlt (xsVals : List Int) : Expr :=
      .Let [(res, .App findPositiveFix (intListLit xsVals), false)]
        (.Case (.Case (.Var res)
                 [.Error,
                  .Lam x (traced "ok" (.Constr 1 [.Var x]))])
               [traced "outer0" (intLit 10),
                .Lam y (traced "outer1" (add (.Var y) (intLit 20)))])
    checkTraceAndNative "errorInnerAlt/hit" (errorInnerAlt [5])
    checkTraceAndNative "errorInnerAlt/miss_errors" (errorInnerAlt [])

    -- Multi-level nested Case pushing through 2 recursive shapes
    let nestedExpr (xsVals : List Int) : Expr :=
      .Let [(zeroVar, intLit 0, false),
            (res, .App findPositiveFix (intListLit xsVals), false)]
        (.Case
          (.Case (.Case (.Var res)
                   [.Constr 0 [],
                    .Lam x (.Constr 1 [add (.Var x) (intLit 1)])])
                 [.Constr 0 [],
                  .Lam y (.Constr 1 [add (.Var y) (intLit 2)])])
          [.Var zeroVar, .Lam z (traced "final" (.Var z))])
    checkTraceAndNative "nested/hit" (nestedExpr [3])
    checkTraceAndNative "nested/miss" (nestedExpr [])

    -- Binder capture safety with traces (Core keeps, full alpha-renames)
    let captureExpr : Expr :=
      .App (.Lam x
        (.Let [(res, .App findPositiveFix (intListLit [7]), false)]
          (.Case (.Case (.Var res)
                   [.Error,
                    .Lam x (traced "inner" (.Constr 1 [.Var x]))])
                 [.Error, .Lam y (traced "outer" (add (.Var x) (.Var y)))])))
        (intLit 50)
    checkTraceAndNative "binderCapture" captureExpr

  test "negative_guards_and_precision_checks" do
    -- 1. < k lambdas in Case arm rejected (2-field Constr with 1-lam arm)
    let underApplied := Expr.Let
      [(res, .App (Expr.Fix rec (.Lam xs (.Constr 0 [.Lam z (.Var z), intLit 5]))) (intListLit []), false)]
      (.Case (.Case (.Var res) [.Lam fn (.Var fn)]) [boolLit false, boolLit true])
    check "knownCtorArities rejects < k lambdas in Case arm"
      (Advanced.knownCtorArities 64 [] []
        (.Case (.Constr 0 [.Lam z (.Var z), intLit 5]) [.Lam fn (.Var fn)]) |>.isNone)
    checkAlphaEq "< k lambdas in Case arm unchanged"
      (Advanced.simplifyRecursiveShapeCase underApplied) underApplied

    -- 2. Incompatible branch arities (Constr 0 [] vs Constr 0 [x]) rejected
    let incompat := Expr.Fix rec (.Lam xs
      (.Case (eqInt (.Var xs) (intLit 0)) [.Constr 0 [], .Constr 0 [.Var xs]]))
    check "knownCtorArities rejects incompatible branch arities"
      (Advanced.knownCtorArities 64 [] [] (.App incompat (intLit 1)) |>.isNone)
    let incompatCase := Expr.Case (.Case (.App incompat (intLit 1)) [.Constr 0 []])
      [boolLit false, boolLit true]
    checkAlphaEq "incompatible branch arities unchanged"
      (Advanced.simplifyRecursiveShapeCase incompatCase) incompatCase

    -- 3. Non-profitable duplication: large outer[0] used by both `.resolve 0` and `.push`
    let nonProfit := Expr.Let
      [(res, .App findPositiveFix (intListLit [1]), false)]
      (.Case (.Case (.Var res) [.Constr 0 [], .Lam x (.Constr 1 [.Var x])])
             [intLit 99, .Lam y (add (.Var y) (intLit 1))])
    checkAlphaEq "non-profitable duplication unchanged"
      (Advanced.simplifyRecursiveShapeCase nonProfit) nonProfit

    -- 4. Shadowed summaries & Γ:
    -- 4a. `rec` shadowed by Let inside Fix body
    let shadowedByLet := Expr.App
      (.Fix rec (.Lam xs
        (.Let [(rec, .Lam y (intLit 42), false)]
          (.App (.Var rec) (.Var xs)))))
      (intLit 1)
    check "shadowed Fix rec by Let rejected"
      (Advanced.knownCtorArities 64 [] [] shadowedByLet |>.isNone)

    -- 4b. `rec` shadowed by Fix's own parameter `Lam xs (Lam rec ...)`
    let shadowedByParam := Expr.App
      (.Fix rec (.Lam xs (.Lam rec (.App (.App (.Var rec) (intLit 1)) (intLit 2)))))
      (intLit 1)
    check "shadowed Fix rec by inner Lam parameter rejected"
      (Advanced.knownCtorArities 64 [] [] (.App shadowedByParam (intLit 2)) |>.isNone)

    -- 4c. `Γ` variable shadowed by Lam parameter
    let shadowedGammaLam := Expr.Let
      [(res, .Constr 0 [], false)]
      (.App (.Lam res (.Var res)) (intLit 9))
    check "shadowed Γ by Lam parameter rejected"
      (Advanced.knownCtorArities 64 [] [] shadowedGammaLam |>.isNone)

    -- 4d. `rec` shadowed by Case lambda binder
    let shadowedByCaseLam := Expr.App
      (.Fix rec (.Lam xs
        (.Case (unListData (.Var xs))
          [.Lam rec (.Lam tl (.App (.Var rec) (.Var tl))), .Constr 0 []])))
      (unListData (dataList [1]))
    check "shadowed Fix rec by Case lambda binder rejected"
      (Advanced.knownCtorArities 64 [] [] shadowedByCaseLam |>.isNone)

    -- 5. > 8 tags (`Constr 8 []` rejected, `Constr 7 []` accepted)
    check "Constr 7 accepted"
      ((Advanced.knownCtorArities 64 [] [] (.Constr 7 [])).isSome)
    check "Constr 8 rejected (> 8 tags)"
      ((Advanced.knownCtorArities 64 [] [] (.Constr 8 [])).isNone)
    let over8Case := Expr.Case (.Case (.Constr 8 []) (List.replicate 9 (.Constr 0 [])))
      [boolLit false, boolLit true]
    checkAlphaEq "> 8 tags unchanged"
      (Advanced.simplifyRecursiveShapeCase over8Case) over8Case

    -- 6. CEK numCtors bounds inside knownCtorArities
    check "knownBoolean with 3 alts rejected"
      ((Advanced.knownCtorArities 64 [] []
        (.Case (boolLit true) [.Constr 0 [], .Constr 0 [], .Constr 0 []])).isNone)
    check "knownList with 3 alts rejected"
      ((Advanced.knownCtorArities 64 [] []
        (.Case (intListLit [1]) [.Lam hd (.Lam tl (.Constr 0 [])), .Constr 0 [], .Constr 0 []])).isNone)
    check "constructorPair with 2 alts rejected"
      ((Advanced.knownCtorArities 64 [] []
        (.Case (unConstrData (.Var a)) [.Lam hd (.Lam tl (.Constr 0 [])), .Constr 0 []])).isNone)

    -- 7. Binder capture guard in Core vs full alpha-rename
    let captureCore := Expr.Lam x
      (.Let [(res, .App findPositiveFix (intListLit [7]), false)]
        (.Case (.Case (.Var res) [.Error, .Lam x (.Constr 1 [.Var x])])
               [.Error, .Lam y (.Var x)]))
    checkAlphaEq "binder capture guard blocks rewrite in Core"
      (Advanced.simplifyRecursiveShapeCaseCore captureCore) captureCore
    check "full simplifyRecursiveShapeCase rewrites capture-safely"
      (!(alphaEq (Advanced.simplifyRecursiveShapeCase captureCore) captureCore))

  test "idempotency" do
    let e1 := Expr.Let
      [(fn, assocLookupFix, false),
       (res, .App (.App (.Var fn) (.Lit (.Data (.I 2), .AtomicType .TypeData)))
               (unMapData (dataMap [(1, 10), (2, 20)])), false)]
      (.Case (.Case (.Var res) [.Constr 0 [], .Lam x (.Constr 1 [unIData (.Var x)])])
             [boolLit false, .Lam y (eqInt (.Var y) (intLit 20))])
    let once1 := Advanced.simplifyRecursiveShapeCase e1
    let twice1 := Advanced.simplifyRecursiveShapeCase once1
    checkAlphaEq "idempotent on 2-arg Fix Option lookup" twice1 once1

    let e2 := Expr.Let
      [(zeroVar, intLit 0, false),
       (res, .App findPositiveFix (intListLit [3]), false)]
      (.Case
        (.Case (.Case (.Var res) [.Constr 0 [], .Lam x (.Constr 1 [add (.Var x) (intLit 1)])])
               [.Constr 0 [], .Lam y (.Constr 1 [add (.Var y) (intLit 2)])])
        [.Var zeroVar, .Lam z (.Var z)])
    let once2 := Advanced.simplifyRecursiveShapeCase e2
    let twice2 := Advanced.simplifyRecursiveShapeCase once2
    checkAlphaEq "idempotent on nested Case" twice2 once2

    let e3 := Expr.Lam x
      (.Let [(res, .App findPositiveFix (intListLit [7]), false)]
        (.Case (.Case (.Var res) [.Error, .Lam x (.Constr 1 [.Var x])])
               [.Error, .Lam y (.Var x)]))
    let once3 := Advanced.simplifyRecursiveShapeCase e3
    let twice3 := Advanced.simplifyRecursiveShapeCase once3
    checkAlphaEq "idempotent with alpha-renamed binders" twice3 once3

end Test.MIR.Opt.RecursiveShapeCaseOfCase
