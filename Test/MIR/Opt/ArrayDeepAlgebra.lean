import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ArrayDeepAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ArrayDeepAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ArrayDeepAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def pairDataLit (k v : Moist.Plutus.Data) : Expr :=
  .Lit (.Pair (.Data k, .Data v), pairDataType)

private def intType : BuiltinType := .AtomicType .TypeInteger
private def intListType : BuiltinType := .TypeOperator (.TypeList intType)
private def dataListType : BuiltinType := .TypeOperator (.TypeList dataType)
private def intArrayType : BuiltinType := .TypeOperator (.TypeArray intType)
private def dataArrayType : BuiltinType := .TypeOperator (.TypeArray dataType)

private def intListLit (values : List Int) : Expr :=
  .Lit (.ConstList intType (values.map .Integer), intListType)

private def dataListLit (values : List Moist.Plutus.Data) : Expr :=
  .Lit (.dataList values, dataListType)

private def pairDataListLit (entries : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.pairDataList entries, .TypeOperator (.TypeList pairDataType))

private def intArrayLit (values : List Int) : Expr :=
  .Lit (.ConstArray intType (values.map .Integer), intArrayType)

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def f1App (builtin : BuiltinFun) (arg : Expr) : Expr :=
  .App (.Force (.Builtin builtin)) arg

private def f1BinApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Force (.Builtin builtin)) left) right

private def lenArr (arr : Expr) : Expr :=
  f1App .LengthOfArray arr

private def listToArr (xs : Expr) : Expr :=
  f1App .ListToArray xs

private def idxArr (arr i : Expr) : Expr :=
  f1BinApp .IndexArray arr i

private def dropLst (n xs : Expr) : Expr :=
  f1BinApp .DropList n xs

private def mkConsApp (h t : Expr) : Expr :=
  f1BinApp .MkCons h t

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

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

private def checkTrace (label : String) (original : Expr) : IO Unit := do
  let optimized := simplifyArrayDeep original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := simplifyArrayDeep original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTrace (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyArrayDeep fn
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyArrayDeep fn
  let origTerm ← requireTerm (lowerExpr fn)
  let optTerm ← requireTerm (lowerExpr optFn)
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))
    let argTerm ← requireTerm (lowerExpr arg)
    checkEq s!"{label}/{idx}/native"
      (← observeNative (.Apply optTerm argTerm))
      (← observeNative (.Apply origTerm argTerm))

private def checkIdempotent (label : String) (expr : Expr) : IO Unit := do
  let once := simplifyArrayDeep expr
  let twice := simplifyArrayDeep once
  checkAlphaEq s!"{label}/idempotent" twice once

def tests : TestTree := suite "array-deep-algebra" do
  test "positive_rules_1_and_2_list_to_array_const_list" do
    -- Rule 1: LengthOfArray (ListToArray (.Lit (.ConstList ...))) including >256 elements
    checkAlphaEq "rule1 empty int list"
      (simplifyArrayDeep (lenArr (listToArr (intListLit [])))) (intLit 0)
    checkAlphaEq "rule1 small int list"
      (simplifyArrayDeep (lenArr (listToArr (intListLit [10, 20, 30])))) (intLit 3)
    let largeInts := (List.range 300).map Int.ofNat
    checkAlphaEq "rule1 >256 (300) int list"
      (simplifyArrayDeep (lenArr (listToArr (intListLit largeInts)))) (intLit 300)
    checkAlphaEq "rule1 data list"
      (simplifyArrayDeep (lenArr (listToArr (dataListLit [.I 1, .I 2])))) (intLit 2)
    checkAlphaEq "rule1 pairData list"
      (simplifyArrayDeep (lenArr (listToArr (pairDataListLit [(.I 1, .I 2)])))) (intLit 1)

    -- Rule 2: IndexArray (ListToArray (.Lit (.ConstList ...))) i
    checkAlphaEq "rule2 idx 0"
      (simplifyArrayDeep (idxArr (listToArr (intListLit [10, 20, 30])) (intLit 0))) (intLit 10)
    checkAlphaEq "rule2 idx 2"
      (simplifyArrayDeep (idxArr (listToArr (intListLit [10, 20, 30])) (intLit 2))) (intLit 30)
    checkAlphaEq "rule2 >256 idx 299"
      (simplifyArrayDeep (idxArr (listToArr (intListLit largeInts)) (intLit 299))) (intLit 299)
    checkAlphaEq "rule2 data list"
      (simplifyArrayDeep (idxArr (listToArr (dataListLit [.I 7, .B ⟨#[1, 2]⟩])) (intLit 1)))
      (dataLit (.B ⟨#[1, 2]⟩))

  test "positive_rule_3_index_list_to_array_drop_list" do
    -- Rule 3 with UnListData in Let
    let dropUnList := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit 2) (.Var x))) (intLit 3)))
    checkAlphaEq "rule3 dropList on UnListData var"
      (simplifyArrayDeep dropUnList)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (.Var x)) (intLit 5))))

    -- Rule 3 with n = 0
    let dropZero := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit 0) (.Var x))) (intLit 1)))
    checkAlphaEq "rule3 n = 0"
      (simplifyArrayDeep dropZero)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (.Var x)) (intLit 1))))

    -- Rule 3 with Case of knownLists
    let dropCase := Expr.Lam c (Expr.Lam d
      (Expr.Let [(x, .Case (.Var c) [.App (.Builtin .UnListData) (.Var d), dataListLit [.I 1, .I 2]], false)]
        (idxArr (listToArr (dropLst (intLit 1) (.Var x))) (intLit 0))))
    checkAlphaEq "rule3 Case of knownLists"
      (simplifyArrayDeep dropCase)
      (.Lam c (.Lam d (.Let [(x, .Case (.Var c) [.App (.Builtin .UnListData) (.Var d), dataListLit [.I 1, .I 2]], false)]
        (idxArr (listToArr (.Var x)) (intLit 1)))))

    -- Chained DropList collapses completely in one pass, and DropList + ConstList folds via Rule 2
    let chainedDrop := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit 1) (dropLst (intLit 2) (.Var x)))) (intLit 4)))
    checkAlphaEq "rule3 chained DropList"
      (simplifyArrayDeep chainedDrop)
      (.Lam d (.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (.Var x)) (intLit 7))))

    let dropConst := idxArr (listToArr (dropLst (intLit 2) (intListLit [10, 20, 30, 40]))) (intLit 1)
    checkAlphaEq "rule3 + rule2 DropList on ConstList"
      (simplifyArrayDeep dropConst) (intLit 40)

  test "positive_rule_4_negative_array_index" do
    -- Pure ConstArray / ListToArray ConstList -> .Error
    checkAlphaEq "rule4 neg idx on ConstArray"
      (simplifyArrayDeep (idxArr (intArrayLit [10, 20]) (intLit (-1)))) .Error
    checkAlphaEq "rule4 neg idx on ListToArray ConstList"
      (simplifyArrayDeep (idxArr (listToArr (intListLit [10, 20])) (intLit (-5))))
      (.Let [(t1, listToArr (intListLit [10, 20]), false)] .Error)
    checkAlphaEq "rule4 huge neg idx on ConstArray"
      (simplifyArrayDeep (idxArr (intArrayLit [10]) (intLit (-((2 ^ 63 : Nat) : Int) - 1)))) .Error

    -- Var bound to ListToArray / ConstArray -> .Error
    let varArr := Expr.Let [(x, intArrayLit [1, 2], false)] (idxArr (.Var x) (intLit (-1)))
    checkAlphaEq "rule4 var ConstArray"
      (simplifyArrayDeep varArr)
      (.Let [(x, intArrayLit [1, 2], false)] .Error)

    -- Case of knownArrays -> retains evaluation in Let if not pure/total/trace-free
    let tracedArr := Expr.Case (traced "arr-trace" (boolLit true))
      [intArrayLit [1, 2], listToArr (intListLit [3])]
    checkAlphaEq "rule4 traced knownArray retains Let"
      (simplifyArrayDeep (idxArr tracedArr (intLit (-1))))
      (.Let [(t1, tracedArr, false)] .Error)

    -- ListToArray (UnListData d) -> retains evaluation in Let
    let unListArr := Expr.Lam d (idxArr (listToArr (.App (.Builtin .UnListData) (.Var d))) (intLit (-2)))
    checkAlphaEq "rule4 ListToArray (UnListData d) retains Let"
      (simplifyArrayDeep unListArr)
      (.Lam d (.Let [(t1, listToArr (.App (.Builtin .UnListData) (.Var d)), false)] .Error))

  test "positive_rule_5_strict_negative_bounds" do
    let bigNeg : Int := -(((2 ^ 64 : Nat) : Int) - 1)

    -- Direct ConstArray literal
    checkAlphaEq "rule5 lt neg ConstArray"
      (simplifyArrayDeep (binApp .LessThanInteger (intLit (-1)) (lenArr (intArrayLit [1, 2]))))
      (boolLit true)
    checkAlphaEq "rule5 le neg ConstArray"
      (simplifyArrayDeep (binApp .LessThanEqualsInteger (lenArr (intArrayLit [1, 2])) (intLit (-1))))
      (boolLit false)
    checkAlphaEq "rule5 eq (len arr) neg ConstArray"
      (simplifyArrayDeep (binApp .EqualsInteger (lenArr (intArrayLit [1, 2])) (intLit (-7))))
      (boolLit false)
    checkAlphaEq "rule5 eq neg (len arr) ConstArray"
      (simplifyArrayDeep (binApp .EqualsInteger (intLit bigNeg) (lenArr (intArrayLit []))))
      (boolLit false)

    -- Var bound to ListToArray (MkCons ...)
    let varBoundedArr := Expr.Let
      [(x, listToArr (mkConsApp (dataLit (.I 1)) (.App (.Builtin .MkNilData) unitLit)), false)]
      (.Constr 0
        [ binApp .LessThanInteger (intLit (-3)) (lenArr (.Var x))
        , binApp .LessThanEqualsInteger (lenArr (.Var x)) (intLit (-1))
        , binApp .EqualsInteger (lenArr (.Var x)) (intLit (-2))
        , binApp .EqualsInteger (intLit (-99)) (lenArr (.Var x)) ])
    checkAlphaEq "rule5 all 4 shapes on bounded Var"
      (simplifyArrayDeep varBoundedArr)
      (.Let
        [(x, listToArr (mkConsApp (dataLit (.I 1)) (.App (.Builtin .MkNilData) unitLit)), false)]
        (.Constr 0 [boolLit true, boolLit false, boolLit false, boolLit false]))

    -- Var bound to Case of bounded arrays
    let varCaseArr := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [intArrayLit [1], listToArr (dataListLit [.I 2, .I 3])], false)]
        (binApp .LessThanInteger (intLit (-1)) (lenArr (.Var x))))
    checkAlphaEq "rule5 var Case of bounded arrays"
      (simplifyArrayDeep varCaseArr)
      (.Lam c (.Let [(x, .Case (.Var c) [intArrayLit [1], listToArr (dataListLit [.I 2, .I 3])], false)]
        (boolLit true)))

  test "negative_guards" do
    let overInt64 : Int := ((2 ^ 63 : Nat) : Int)
    let halfMax64 : Int := ((2 ^ 62 : Nat) : Int)
    let neg2Pow64 : Int := -((2 ^ 64 : Nat) : Int)

    -- Rules 1 & 2 type mismatches and OOB / int64Ok overflow
    let r1BadOuter := lenArr (listToArr (.Lit (.ConstList intType [.Integer 1], intArrayType)))
    let r1MismatchElem := lenArr (listToArr (.Lit (.ConstList intType [.Integer 1], dataListType)))
    let r2MismatchElem := idxArr (listToArr (.Lit (.ConstList intType [.Integer 1], dataListType))) (intLit 0)
    let r2BadConstTy := idxArr (listToArr (.Lit (.ConstList intType [.Bool true], intListType))) (intLit 0)
    let r2Oob := idxArr (listToArr (intListLit [10, 20])) (intLit 2)
    let r2OverInt64 := idxArr (listToArr (intListLit [10, 20])) (intLit overInt64)

    -- Rule 3 guards: n < 0, !int64Ok n, !int64Ok i, !int64Ok (n + i), unknown xs
    let r3NegN := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit (-1)) (.Var x))) (intLit 0)))
    let r3OverN := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit overInt64) (.Var x))) (intLit 0)))
    let r3OverI := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit 1) (.Var x))) (intLit overInt64)))
    let r3OverflowSum := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit halfMax64) (.Var x))) (intLit halfMax64)))
    let r3UnknownXs := Expr.Lam x
      (idxArr (listToArr (dropLst (intLit 1) (.Var x))) (intLit 2))
    let r3BadXs := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnIData) (.Var d), false)]
        (idxArr (listToArr (dropLst (intLit 1) (.Var x))) (intLit 2)))

    -- Rule 4 guards: i >= 0, unknown arr
    let r4NonNegZero := idxArr (intArrayLit [10, 20]) (intLit 0)
    let r4NonNegPos := idxArr (intArrayLit [10, 20]) (intLit 1)
    let r4UnknownArr := Expr.Lam x (idxArr (.Var x) (intLit (-1)))
    let r4UnIDataArr := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnIData) (.Var d), false)]
        (idxArr (.Var x) (intLit (-1))))

    -- Rule 5 guards: unbounded arr, k >= 0, k.natAbs >= 2^64, impure/tracing arr
    let r5LamVarLt := Expr.Lam x (binApp .LessThanInteger (intLit (-1)) (lenArr (.Var x)))
    let r5LamVarLe := Expr.Lam x (binApp .LessThanEqualsInteger (lenArr (.Var x)) (intLit (-1)))
    let r5LamVarEq := Expr.Lam x (binApp .EqualsInteger (lenArr (.Var x)) (intLit (-1)))
    let r5UnList := Expr.Lam d
      (Expr.Let [(x, listToArr (.App (.Builtin .UnListData) (.Var d)), false)]
        (binApp .LessThanInteger (intLit (-1)) (lenArr (.Var x))))
    let r5CaseUnbound := Expr.Lam c (Expr.Lam d
      (Expr.Let [(x, .Case (.Var c) [intArrayLit [1], listToArr (.App (.Builtin .UnListData) (.Var d))], false)]
        (binApp .EqualsInteger (intLit (-1)) (lenArr (.Var x)))))
    let r5ZeroLt := binApp .LessThanInteger (intLit 0) (lenArr (intArrayLit [1]))
    let r5PosLe := binApp .LessThanEqualsInteger (lenArr (intArrayLit [1])) (intLit 0)
    let r5ZeroEq1 := binApp .EqualsInteger (lenArr (intArrayLit [1])) (intLit 0)
    let r5PosEq2 := binApp .EqualsInteger (intLit 1) (lenArr (intArrayLit [1]))
    let r5TooSmallLt := binApp .LessThanInteger (intLit neg2Pow64) (lenArr (intArrayLit [1]))
    let r5TooSmallLe := binApp .LessThanEqualsInteger (lenArr (intArrayLit [1])) (intLit neg2Pow64)
    let r5TooSmallEq1 := binApp .EqualsInteger (lenArr (intArrayLit [1])) (intLit neg2Pow64)
    let r5TooSmallEq2 := binApp .EqualsInteger (intLit neg2Pow64) (lenArr (intArrayLit [1]))
    let r5TracedArr := binApp .LessThanInteger (intLit (-1)) (lenArr (traced "arr" (intArrayLit [1])))
    let r5ImpureArr := Expr.Lam d
      (binApp .LessThanEqualsInteger
        (lenArr (listToArr (mkConsApp (.App (.Builtin .IData) (.App (.Builtin .UnIData) (.Var d))) (dataListLit []))))
        (intLit (-1)))

    for (label, expr) in [
        ("rule1 bad outer type", r1BadOuter),
        ("rule1 elemTy mismatch", r1MismatchElem),
        ("rule2 elemTy mismatch", r2MismatchElem),
        ("rule2 bad element const type", r2BadConstTy),
        ("rule2 oob idx", r2Oob),
        ("rule2 idx >= 2^63", r2OverInt64),
        ("rule3 n < 0", r3NegN),
        ("rule3 n >= 2^63", r3OverN),
        ("rule3 i >= 2^63", r3OverI),
        ("rule3 n + i >= 2^63", r3OverflowSum),
        ("rule3 unknown xs", r3UnknownXs),
        ("rule3 UnIData xs", r3BadXs),
        ("rule4 i = 0", r4NonNegZero),
        ("rule4 i > 0", r4NonNegPos),
        ("rule4 unknown arr", r4UnknownArr),
        ("rule4 UnIData arr", r4UnIDataArr),
        ("rule5 lambda var lt", r5LamVarLt),
        ("rule5 lambda var le", r5LamVarLe),
        ("rule5 lambda var eq", r5LamVarEq),
        ("rule5 listToArray (UnListData)", r5UnList),
        ("rule5 case unbounded arm", r5CaseUnbound),
        ("rule5 k = 0 lt", r5ZeroLt),
        ("rule5 k = 0 le", r5PosLe),
        ("rule5 k = 0 eq1", r5ZeroEq1),
        ("rule5 k = 1 eq2", r5PosEq2),
        ("rule5 |k| = 2^64 lt", r5TooSmallLt),
        ("rule5 |k| = 2^64 le", r5TooSmallLe),
        ("rule5 |k| = 2^64 eq1", r5TooSmallEq1),
        ("rule5 |k| = 2^64 eq2", r5TooSmallEq2),
        ("rule5 traced arr", r5TracedArr),
        ("rule5 impure arr", r5ImpureArr) ] do
      checkAlphaEq label (simplifyArrayDeep expr) expr
      checkIdempotent label expr

  test "shadowed_binders_fix_lam_case_and_idempotency" do
    let vx : VarId := ⟨9301, .source, "x"⟩
    let vd : VarId := ⟨9302, .source, "d"⟩
    let vf : VarId := ⟨9303, .source, "f"⟩
    let vs : VarId := ⟨9304, .source, "s"⟩

    -- Let shadowing: outer x is bounded ConstArray, inner x is UnListData (must NOT fire!)
    let shadowLetUnbound := Expr.Lam vd
      (Expr.Let [(vx, intArrayLit [1, 2], false)]
        (Expr.Let [(vx, listToArr (.App (.Builtin .UnListData) (.Var vd)), false)]
          (binApp .LessThanInteger (intLit (-1)) (lenArr (.Var vx)))))
    checkAlphaEq "let shadow prevents rule 5" (simplifyArrayDeep shadowLetUnbound) shadowLetUnbound
    checkIdempotent "let shadow unbound" shadowLetUnbound

    -- Let shadowing: outer x is unbounded, inner x is bounded ConstArray (DOES fire!)
    let shadowLetBounded := Expr.Lam vd
      (Expr.Let [(vx, listToArr (.App (.Builtin .UnListData) (.Var vd)), false)]
        (Expr.Let [(vx, intArrayLit [1, 2, 3], false)]
          (binApp .LessThanInteger (intLit (-1)) (lenArr (.Var vx)))))
    let resShadow2 := simplifyArrayDeep shadowLetBounded
    check "let shadow inner bounded fires rule 5"
      (match resShadow2 with
       | .Lam _ (.Let _ (.Let [(_, _, _)] (.Lit (.Bool true, _)))) => true
       | _ => false)
    checkIdempotent "let shadow bounded" shadowLetBounded
    checkAppTrace "let_shadow_bounded_cek" shadowLetBounded [dataLit (.List [.I 9]), dataLit (.I 0)]

    -- Lam shadowing: outer Let x = bounded, inner Lam x uses x (must NOT fire!)
    let shadowLam := Expr.Let [(vx, intArrayLit [1, 2], false)]
      (Expr.Lam vx (binApp .LessThanInteger (intLit (-1)) (lenArr (.Var vx))))
    checkAlphaEq "lam shadow prevents rule 5" (simplifyArrayDeep shadowLam) shadowLam

    -- Fix shadowing: outer Let f = bounded, inner Fix f (Lam x ...) uses f (must NOT fire!)
    let shadowFix := Expr.Let [(vf, intArrayLit [1, 2], false)]
      (Expr.Fix vf (Expr.Lam vx (idxArr (.Var vf) (intLit (-1)))))
    checkAlphaEq "fix shadow prevents rule 4" (simplifyArrayDeep shadowFix) shadowFix

    -- Case lambda arm shadowing: outer Let x = bounded, Case arm Lam x uses x (must NOT fire!)
    let shadowCaseLam := Expr.Lam vs
      (Expr.Let [(vx, intArrayLit [1, 2], false)]
        (.Case (.Var vs)
          [ .Lam vx (binApp .EqualsInteger (lenArr (.Var vx)) (intLit (-1)))
          , .Lam vd (binApp .EqualsInteger (lenArr (.Var vx)) (intLit (-1))) ]))
    let resCaseLam := simplifyArrayDeep shadowCaseLam
    check "case lambda arm shadows x, non-shadowed arm folds"
      (match resCaseLam with
       | .Lam _ (.Let _ (.Case _ [.Lam _ (.App (.App (.Builtin .EqualsInteger) _) _),
                                   .Lam _ (.Lit (.Bool false, _))])) => true
       | _ => false)
    checkIdempotent "case lambda shadow" shadowCaseLam

    -- Fix/Lam preservation & multi-rule idempotency
    let fixProg := Expr.Fix vf (Expr.Lam vx
      (.Let [(y, intArrayLit [8, 9], false)]
        (.Constr 0
          [ lenArr (listToArr (intListLit [1, 2, 3, 4]))
          , idxArr (listToArr (intListLit [5, 6, 7])) (intLit 1)
          , idxArr (listToArr (dropLst (intLit 1) (intListLit [10, 20, 30]))) (intLit 1)
          , idxArr (.Var y) (intLit (-1))
          , binApp .LessThanInteger (intLit (-5)) (lenArr (.Var y)) ])))
    let expectedFix := Expr.Fix vf (Expr.Lam vx
      (.Let [(y, intArrayLit [8, 9], false)]
        (.Constr 0
          [ intLit 4
          , intLit 6
          , intLit 30
          , .Error
          , boolLit true ])))
    checkAlphaEq "Fix/Lam preserved" (simplifyArrayDeep fixProg) expectedFix
    checkIdempotent "Fix/Lam idempotent" fixProg

  test "traced_observation_and_native_eval_equivalence" do
    -- Batch 7 array builtins / ConstArray are verified on the Lean CEK machine
    -- (`Soundness.tracedObservation`), since Plutuz does not yet decode Batch 7 array type tags.
    let cekCases : List (String × Expr) :=
      [ ("rule1 len empty", lenArr (listToArr (intListLit [])))
      , ("rule1 len large (300)", lenArr (listToArr (intListLit ((List.range 300).map Int.ofNat))))
      , ("rule2 idx 1", idxArr (listToArr (intListLit [10, 20, 30])) (intLit 1))
      , ("rule2 idx oob fails", idxArr (listToArr (intListLit [10, 20])) (intLit 4))
      , ("rule3 drop + const", idxArr (listToArr (dropLst (intLit 1) (intListLit [10, 20, 30]))) (intLit 1))
      , ("rule3 drop oob fails", idxArr (listToArr (dropLst (intLit 2) (intListLit [10, 20]))) (intLit 0))
      , ("rule4 neg idx ConstArray", idxArr (intArrayLit [1, 2]) (intLit (-1)))
      , ("rule4 neg idx traced array",
          idxArr (.Case (traced "arr-neg" (boolLit true)) [intArrayLit [1], intArrayLit [2]]) (intLit (-3)))
      , ("rule5 lt neg len", binApp .LessThanInteger (intLit (-1)) (lenArr (intArrayLit [1, 2])))
      , ("rule5 le len neg", binApp .LessThanEqualsInteger (lenArr (intArrayLit [])) (intLit (-1)))
      , ("rule5 eq len neg", binApp .EqualsInteger (lenArr (intArrayLit [1])) (intLit (-2)))
      , ("rule5 eq neg len", binApp .EqualsInteger (intLit (-2)) (lenArr (intArrayLit [1]))) ]

    for (label, expr) in cekCases do
      checkTrace label expr

    -- Open lambda on Data exercising Rule 3, Rule 4 (with Let evaluation retention), and negative guards
    let openDataFn := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (.Constr 0
          [ idxArr (listToArr (dropLst (intLit 1) (.Var x))) (intLit 1)
          , idxArr (listToArr (.Var x)) (intLit (-1))
          , binApp .LessThanInteger (intLit (-1)) (lenArr (listToArr (.Var x))) ]))
    checkAppTrace "open_data" openDataFn
      [ dataLit (.List [.I 10, .I 20, .I 30])
      , dataLit (.List [.I 10])
      , dataLit (.List [])
      , dataLit (.I 99) ]

    -- Native Plutuz sanity checks on non-Batch-7 terms (pass-through)
    checkTraceAndNative "native non-array pass-through"
      (traced "native-ok" (binApp .AddInteger (intLit 20) (intLit 22)))
    let openNativeFn := Expr.Lam d (binApp .AddInteger (.App (.Builtin .UnIData) (.Var d)) (intLit 1))
    checkAppTraceAndNative "open_native_passthrough" openNativeFn [dataLit (.I 41), dataLit (.B ⟨#[1]⟩)]

end Test.MIR.Opt.ArrayDeepAlgebra
