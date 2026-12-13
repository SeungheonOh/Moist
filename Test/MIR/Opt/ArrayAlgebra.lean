import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ArrayAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ArrayAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ArrayAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def pairDataLit (k v : Moist.Plutus.Data) : Expr :=
  .Lit (.Pair (.Data k, .Data v), pairDataType)

private def dataListLit (values : List Moist.Plutus.Data) : Expr :=
  .Lit (.dataList values, .TypeOperator (.TypeList dataType))

private def pairDataListLit (entries : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
  .Lit (.pairDataList entries, .TypeOperator (.TypeList pairDataType))

private def intType : BuiltinType := .AtomicType .TypeInteger
private def intListType : BuiltinType := .TypeOperator (.TypeList intType)
private def intArrayType : BuiltinType := .TypeOperator (.TypeArray intType)
private def dataArrayType : BuiltinType := .TypeOperator (.TypeArray dataType)

private def intArrayLit (values : List Int) : Expr :=
  .Lit (.ConstArray intType (values.map .Integer), intArrayType)

private def dataArrayLit (values : List Moist.Plutus.Data) : Expr :=
  .Lit (.ConstArray dataType (values.map .Data), dataArrayType)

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
  let optimized := simplifyArrayAlgebra original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := simplifyArrayAlgebra original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTrace (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyArrayAlgebra fn
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyArrayAlgebra fn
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

def tests : TestTree := suite "array-algebra" do
  test "positive_rules_1_and_2_const_array" do
    -- Rule 1: LengthOfArray on small and large (>256) ConstArray
    checkAlphaEq "lengthOfArray empty" (simplifyArrayAlgebra (lenArr (intArrayLit []))) (intLit 0)
    checkAlphaEq "lengthOfArray small" (simplifyArrayAlgebra (lenArr (intArrayLit [10, 20, 30]))) (intLit 3)

    let largeInts := List.range 300 |>.map Int.ofNat
    checkAlphaEq "lengthOfArray >256 (300)" (simplifyArrayAlgebra (lenArr (intArrayLit largeInts))) (intLit 300)

    -- Rule 2: IndexArray on ConstArray (small & >256)
    checkAlphaEq "indexArray 0" (simplifyArrayAlgebra (idxArr (intArrayLit [10, 20, 30]) (intLit 0))) (intLit 10)
    checkAlphaEq "indexArray 2" (simplifyArrayAlgebra (idxArr (intArrayLit [10, 20, 30]) (intLit 2))) (intLit 30)
    checkAlphaEq "indexArray >256 at 299"
      (simplifyArrayAlgebra (idxArr (intArrayLit largeInts) (intLit 299))) (intLit 299)
    checkAlphaEq "indexArray data"
      (simplifyArrayAlgebra (idxArr (dataArrayLit [.I 7, .B ⟨#[1, 2]⟩]) (intLit 1)))
      (dataLit (.B ⟨#[1, 2]⟩))

  test "positive_rules_3_and_4_length_list_to_array" do
    -- Rule 3: LengthOfArray (ListToArray (MkCons h t)) with Data + DataList
    let hData := dataLit (.I 42)
    let tDataLit := dataListLit [.I 1, .I 2]
    checkAlphaEq "rule3 data lit tail"
      (simplifyArrayAlgebra (lenArr (listToArr (mkConsApp hData tDataLit))))
      (binApp .AddInteger (intLit 1) (lenArr (listToArr tDataLit)))

    -- Rule 3 with let-bound bounded list (MkNilData) and PairData + PairDataList
    let pairNil := .App (.Builtin .MkNilPairData) unitLit
    let pairElem := pairDataLit (.I 1) (.B ⟨#[2]⟩)
    let rule3Pair := Expr.Let [(a, pairElem, false), (b, pairNil, false)]
      (lenArr (listToArr (mkConsApp (.Var a) (.Var b))))
    checkAlphaEq "rule3 pair var tail"
      (simplifyArrayAlgebra rule3Pair)
      (.Let [(a, pairElem, false), (b, pairNil, false)]
        (binApp .AddInteger (intLit 1) (lenArr (listToArr (.Var b)))))

    -- Rule 3 with Case of bounded lists as tail
    let rule3CaseTail := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [dataListLit [.I 1], .App (.Builtin .MkNilData) unitLit], false)]
        (lenArr (listToArr (mkConsApp hData (.Var x)))))
    checkAlphaEq "rule3 case bounded tail"
      (simplifyArrayAlgebra rule3CaseTail)
      (.Lam c (.Let [(x, .Case (.Var c) [dataListLit [.I 1], .App (.Builtin .MkNilData) unitLit], false)]
        (binApp .AddInteger (intLit 1) (lenArr (listToArr (.Var x))))))

    -- Rule 4: LengthOfArray (ListToArray (MkNilData u)) / (MkNilPairData u)
    checkAlphaEq "rule4 MkNilData pure unit"
      (simplifyArrayAlgebra (lenArr (listToArr (.App (.Builtin .MkNilData) unitLit))))
      (intLit 0)
    checkAlphaEq "rule4 MkNilPairData pure unit"
      (simplifyArrayAlgebra (lenArr (listToArr (.App (.Builtin .MkNilPairData) unitLit))))
      (intLit 0)

    let rule4Alias := Expr.Let [(x, unitLit, false)]
      (lenArr (listToArr (.App (.Builtin .MkNilData) (.Var x))))
    checkAlphaEq "rule4 MkNilData unit alias"
      (simplifyArrayAlgebra rule4Alias)
      (.Let [(x, unitLit, false)] (intLit 0))

    -- Rule 4 with tracing knownUnit retains evaluation in Let
    let tracedUnit := Expr.Case (traced "unit-scrut" (boolLit true)) [unitLit, unitLit]
    checkAlphaEq "rule4 MkNilData traced unit retains Let"
      (simplifyArrayAlgebra (lenArr (listToArr (.App (.Builtin .MkNilData) tracedUnit))))
      (.Let [(t1, tracedUnit, false)] (intLit 0))

  test "positive_rules_5_and_6_index_list_to_array" do
    let d1 := dataLit (.I 10)
    let dList := dataListLit [.I 20, .I 30]
    let p1 := pairDataLit (.I 1) (.I 2)
    let pList := pairDataListLit [(.I 3, .I 4)]

    -- Rule 5: k == 0 -> h (even when h traces/is impure, as long as t is total & trace-free)
    checkAlphaEq "rule5 index 0 pure"
      (simplifyArrayAlgebra (idxArr (listToArr (mkConsApp d1 dList)) (intLit 0)))
      d1
    let tracedH := Expr.Case (traced "head-trace" (boolLit true)) [d1, dataLit (.I 11)]
    checkAlphaEq "rule5 index 0 traced head"
      (simplifyArrayAlgebra (idxArr (listToArr (mkConsApp tracedH dList)) (intLit 0)))
      tracedH
    checkAlphaEq "rule5 index 0 pairData"
      (simplifyArrayAlgebra (idxArr (listToArr (mkConsApp p1 pList)) (intLit 0)))
      p1

    -- Rule 6: k > 0 -> IndexArray (ListToArray t) (k - 1)
    checkAlphaEq "rule6 index 1"
      (simplifyArrayAlgebra (idxArr (listToArr (mkConsApp d1 dList)) (intLit 1)))
      (idxArr (listToArr dList) (intLit 0))
    checkAlphaEq "rule6 index 2 pairData"
      (simplifyArrayAlgebra (idxArr (listToArr (mkConsApp p1 pList)) (intLit 2)))
      (idxArr (listToArr pList) (intLit 1))

  test "positive_rule_7_length_bounds_comparisons" do
    -- Let-bound ConstArray (Rule 1 does not fire on Var arr, so Rule 7 fires!)
    let varConstArr := Expr.Let [(x, intArrayLit [1, 2], false)]
      (.Constr 0
        [ binApp .LessThanInteger (lenArr (.Var x)) (intLit 0)
        , binApp .LessThanEqualsInteger (intLit 0) (lenArr (.Var x)) ])
    checkAlphaEq "rule7 var ConstArray"
      (simplifyArrayAlgebra varConstArr)
      (.Let [(x, intArrayLit [1, 2], false)]
        (.Constr 0 [boolLit false, boolLit true]))

    -- Var bound to ListToArray of bounded list
    let varBoundedList := Expr.Let
      [(x, listToArr (mkConsApp (dataLit (.I 1)) (.App (.Builtin .MkNilData) unitLit)), false)]
      (.Constr 0
        [ binApp .LessThanInteger (lenArr (.Var x)) (intLit 0)
        , binApp .LessThanEqualsInteger (intLit 0) (lenArr (.Var x)) ])
    checkAlphaEq "rule7 var ListToArray (MkCons ...)"
      (simplifyArrayAlgebra varBoundedList)
      (.Let
        [(x, listToArr (mkConsApp (dataLit (.I 1)) (.App (.Builtin .MkNilData) unitLit)), false)]
        (.Constr 0 [boolLit false, boolLit true]))

    -- Var bound to Case of bounded arrays
    let varCaseArr := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [intArrayLit [1], listToArr (dataListLit [.I 2, .I 3])], false)]
        (binApp .LessThanInteger (lenArr (.Var x)) (intLit 0)))
    checkAlphaEq "rule7 var Case of bounded arrays"
      (simplifyArrayAlgebra varCaseArr)
      (.Lam c (.Let [(x, .Case (.Var c) [intArrayLit [1], listToArr (dataListLit [.I 2, .I 3])], false)]
        (boolLit false)))

  test "negative_guards" do
    -- Unbounded list variables in Rule 3 (lambda param, UnListData, UnMapData, TailList, Case with unbounded arm)
    let rule3LamVar := Expr.Lam x (lenArr (listToArr (mkConsApp (dataLit (.I 1)) (.Var x))))
    let rule3UnList := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
      (lenArr (listToArr (mkConsApp (dataLit (.I 1)) (.Var x)))))
    let rule3UnMap := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnMapData) (.Var d), false)]
      (lenArr (listToArr (mkConsApp (pairDataLit (.I 1) (.I 2)) (.Var x)))))
    let rule3Tail := Expr.Lam d (Expr.Let [(x, f1App .TailList (.App (.Builtin .UnListData) (.Var d)), false)]
      (lenArr (listToArr (mkConsApp (dataLit (.I 1)) (.Var x)))))
    let rule3CaseUnbound := Expr.Lam c (Expr.Lam d
      (Expr.Let [(x, .Case (.Var c) [dataListLit [.I 1], .App (.Builtin .UnListData) (.Var d)], false)]
        (lenArr (listToArr (mkConsApp (dataLit (.I 1)) (.Var x))))))

    -- Unbounded array variables in Rule 7 (lambda param, ListToArray (UnListData d), Case with unbounded arm)
    let rule7LamVarLt := Expr.Lam x (binApp .LessThanInteger (lenArr (.Var x)) (intLit 0))
    let rule7LamVarLe := Expr.Lam x (binApp .LessThanEqualsInteger (intLit 0) (lenArr (.Var x)))
    let rule7UnList := Expr.Lam d (Expr.Let [(x, listToArr (.App (.Builtin .UnListData) (.Var d)), false)]
      (binApp .LessThanInteger (lenArr (.Var x)) (intLit 0)))
    let rule7CaseUnbound := Expr.Lam c (Expr.Lam d
      (Expr.Let [(x, .Case (.Var c) [intArrayLit [1], listToArr (.App (.Builtin .UnListData) (.Var d))], false)]
        (binApp .LessThanEqualsInteger (intLit 0) (lenArr (.Var x)))))

    -- Negative / out-of-bounds / non-int64Ok indices (Rules 2 & 6)
    let rule2NegIdx := idxArr (intArrayLit [10, 20]) (intLit (-1))
    let rule2OobIdx := idxArr (intArrayLit [10, 20]) (intLit 2)
    let rule2OverInt64 := idxArr (intArrayLit [10, 20]) (intLit ((2 ^ 63 : Nat) : Int))
    let rule6NegIdx := idxArr (listToArr (mkConsApp (dataLit (.I 1)) (dataListLit []))) (intLit (-1))
    let rule6OverInt64 := idxArr (listToArr (mkConsApp (dataLit (.I 1)) (dataListLit [])))
      (intLit ((2 ^ 63 : Nat) : Int))

    -- elemTy mismatch & malformed ConstArray (Rules 1 & 2)
    let badOuterTy := lenArr (.Lit (.ConstArray intType [.Integer 1], intListType))
    let mismatchElemTy1 := lenArr (.Lit (.ConstArray intType [.Integer 1], dataArrayType))
    let mismatchElemTy2 := idxArr (.Lit (.ConstArray intType [.Integer 1], dataArrayType)) (intLit 0)
    let badElemConst := idxArr (.Lit (.ConstArray intType [.Bool true], intArrayType)) (intLit 0)

    -- mkCons type mismatches (Rules 3, 5, 6)
    let mismatchConsLen := lenArr (listToArr (mkConsApp (dataLit (.I 1)) (pairDataListLit [])))
    let mismatchConsIdx0 := idxArr (listToArr (mkConsApp (pairDataLit (.I 1) (.I 2)) (dataListLit []))) (intLit 0)
    let mismatchConsIdx1 := idxArr (listToArr (mkConsApp (intLit 1) (dataListLit []))) (intLit 1)

    -- Impure / tracing operands
    let rule3TracedH := lenArr (listToArr (mkConsApp (traced "h" (dataLit (.I 1))) (dataListLit [])))
    let rule3ImpureH := Expr.Lam d (lenArr (listToArr (mkConsApp (.App (.Builtin .BData) (.Var d)) (dataListLit []))))
    let rule4UnknownU := Expr.Lam x (lenArr (listToArr (.App (.Builtin .MkNilData) (.Var x))))
    let rule5TracedT := idxArr (listToArr (mkConsApp (dataLit (.I 1)) (traced "t" (dataListLit [])))) (intLit 0)
    let rule5ImpureT := Expr.Lam d (idxArr (listToArr (mkConsApp (dataLit (.I 1)) (.App (.Builtin .UnListData) (.Var d)))) (intLit 0))
    let rule6TracedH := idxArr (listToArr (mkConsApp (traced "h" (dataLit (.I 1))) (dataListLit [.I 2]))) (intLit 1)
    let rule6ImpureH := Expr.Lam d (idxArr (listToArr (mkConsApp (.App (.Builtin .IData) (.Var d)) (dataListLit [.I 2]))) (intLit 1))
    let rule7ImpureArr := Expr.Lam d (binApp .LessThanInteger
      (lenArr (listToArr (mkConsApp (.App (.Builtin .IData) (.App (.Builtin .UnIData) (.Var d))) (dataListLit []))))
      (intLit 0))
    let rule7TracedArr := binApp .LessThanEqualsInteger (intLit 0) (lenArr (traced "arr" (intArrayLit [1])))

    for (label, expr) in [
        ("rule3 lambda var tail", rule3LamVar),
        ("rule3 unListData tail", rule3UnList),
        ("rule3 unMapData tail", rule3UnMap),
        ("rule3 tailList tail", rule3Tail),
        ("rule3 case unbounded arm", rule3CaseUnbound),
        ("rule7 lambda var lt", rule7LamVarLt),
        ("rule7 lambda var le", rule7LamVarLe),
        ("rule7 listToArray (unListData) lt", rule7UnList),
        ("rule7 case unbounded arm", rule7CaseUnbound),
        ("rule2 neg idx", rule2NegIdx),
        ("rule2 oob idx", rule2OobIdx),
        ("rule2 idx >= 2^63", rule2OverInt64),
        ("rule6 neg idx", rule6NegIdx),
        ("rule6 idx >= 2^63", rule6OverInt64),
        ("rule1 bad outer type", badOuterTy),
        ("rule1 elemTy mismatch", mismatchElemTy1),
        ("rule2 elemTy mismatch", mismatchElemTy2),
        ("rule2 bad element const type", badElemConst),
        ("rule3 mkCons type mismatch", mismatchConsLen),
        ("rule5 mkCons type mismatch", mismatchConsIdx0),
        ("rule6 mkCons type mismatch", mismatchConsIdx1),
        ("rule3 traced h", rule3TracedH),
        ("rule3 impure h", rule3ImpureH),
        ("rule4 unknown u", rule4UnknownU),
        ("rule5 traced t", rule5TracedT),
        ("rule5 impure t", rule5ImpureT),
        ("rule6 traced h", rule6TracedH),
        ("rule6 impure h", rule6ImpureH),
        ("rule7 non-total arr", rule7ImpureArr),
        ("rule7 traced arr", rule7TracedArr) ] do
      checkAlphaEq label (simplifyArrayAlgebra expr) expr

  test "shadowed_binders_fix_lam_and_idempotency" do
    let vx : VarId := ⟨9201, .source, "x"⟩
    let vd : VarId := ⟨9202, .source, "d"⟩
    let vf : VarId := ⟨9203, .source, "f"⟩

    -- Shadowed binder: outer x is bounded [10], inner x is unbounded UnListData d (must NOT fire!)
    let shadowUnboundInner := Expr.Lam vd
      (Expr.Let [(vx, dataListLit [.I 10], false)]
        (Expr.Let [(vx, .App (.Builtin .UnListData) (.Var vd), false)]
          (lenArr (listToArr (mkConsApp (dataLit (.I 1)) (.Var vx))))))
    let resShadow1 := simplifyArrayAlgebra shadowUnboundInner
    -- Because inner x shadows outer x, Rule 3 must NOT rewrite the body
    check "shadowed inner unbounded prevents Rule 3"
      (match resShadow1 with
       | .Lam _ (.Let _ (.Let [(_, _, _)] body)) =>
         match body with
         | .App (.Force (.Builtin .LengthOfArray)) _ => true
         | _ => false
       | _ => false)
    checkAlphaEq "idempotent shadow 1" (simplifyArrayAlgebra resShadow1) resShadow1

    -- Shadowed binder: outer x is unbounded UnListData d, inner x is bounded ConstArray (fires!)
    let shadowBoundedInner := Expr.Lam vd
      (Expr.Let [(vx, listToArr (.App (.Builtin .UnListData) (.Var vd)), false)]
        (Expr.Let [(vx, intArrayLit [1, 2, 3], false)]
          (binApp .LessThanInteger (lenArr (.Var vx)) (intLit 0))))
    let resShadow2 := simplifyArrayAlgebra shadowBoundedInner
    check "shadowed inner bounded fires Rule 7"
      (match resShadow2 with
       | .Lam _ (.Let _ (.Let [(_, _, _)] (.Lit (.Bool false, _)))) => true
       | _ => false)
    checkAlphaEq "idempotent shadow 2" (simplifyArrayAlgebra resShadow2) resShadow2
    checkAppTrace "shadow_bounded_inner_cek" shadowBoundedInner [dataLit (.List [.I 9]), dataLit (.I 0)]

    -- Fix/Lam preservation & idempotency
    let fixProg := Expr.Fix vf (Expr.Lam vx
      (.Let [(y, intArrayLit [8, 9], false)]
        (.Constr 0
          [ lenArr (intArrayLit [1, 2, 3, 4])
          , idxArr (intArrayLit [5, 6, 7]) (intLit 1)
          , lenArr (listToArr (.App (.Builtin .MkNilData) unitLit))
          , idxArr (listToArr (mkConsApp (dataLit (.I 99)) (dataListLit [.I 100]))) (intLit 0)
          , binApp .LessThanEqualsInteger (intLit 0) (lenArr (.Var y)) ])))
    let expectedFix := Expr.Fix vf (Expr.Lam vx
      (.Let [(y, intArrayLit [8, 9], false)]
        (.Constr 0
          [ intLit 4
          , intLit 6
          , intLit 0
          , dataLit (.I 99)
          , boolLit true ])))
    checkAlphaEq "Fix/Lam preserved" (simplifyArrayAlgebra fixProg) expectedFix
    checkAlphaEq "idempotent Fix/Lam" (simplifyArrayAlgebra expectedFix) expectedFix

    -- Nested MkCons peels cleanly to fixed point across repeated passes
    let nestedCons := lenArr (listToArr
      (mkConsApp (dataLit (.I 1)) (mkConsApp (dataLit (.I 2)) (.App (.Builtin .MkNilData) unitLit))))
    let step1 := simplifyArrayAlgebra nestedCons
    let step2 := simplifyArrayAlgebra step1
    let step3 := simplifyArrayAlgebra step2
    let step4 := simplifyArrayAlgebra step3
    checkAlphaEq "nested MkCons reaches 1 + (1 + 0) in 3 steps"
      step3 (binApp .AddInteger (intLit 1) (binApp .AddInteger (intLit 1) (intLit 0)))
    checkAlphaEq "nested MkCons step3 == step4 (fixed point)" step4 step3

  test "traced_observation_and_native_eval_equivalence" do
    -- Batch 7 array builtins / ConstArray are verified on the Lean CEK machine
    -- (`Soundness.tracedObservation`), since Plutuz does not yet decode Batch 7 array type tags.
    let cekOnlyCases : List (String × Expr) :=
      [ ("rule1 len empty array", lenArr (intArrayLit []))
      , ("rule1 len large array (300)", lenArr (intArrayLit ((List.range 300).map Int.ofNat)))
      , ("rule2 idx array", idxArr (intArrayLit [10, 20, 30]) (intLit 1))
      , ("rule2 oob idx fails", idxArr (intArrayLit [10, 20]) (intLit 5))
      , ("rule3 len mkCons", lenArr (listToArr (mkConsApp (dataLit (.I 1)) (dataListLit [.I 2, .I 3]))))
      , ("rule4 len mkNilData", lenArr (listToArr (.App (.Builtin .MkNilData) unitLit)))
      , ("rule4 len mkNilData traced",
          lenArr (listToArr (.App (.Builtin .MkNilData)
            (.Case (traced "u-trace" (boolLit true)) [unitLit, unitLit]))))
      , ("rule5 idx 0 traced head",
          idxArr (listToArr (mkConsApp
            (.Case (traced "h-trace" (boolLit true)) [dataLit (.I 77), dataLit (.I 78)])
            (dataListLit [.I 88]))) (intLit 0))
      , ("rule6 idx 1",
          idxArr (listToArr (mkConsApp (dataLit (.I 10)) (dataListLit [.I 20, .I 30]))) (intLit 1))
      , ("rule6 idx oob fails",
          idxArr (listToArr (mkConsApp (dataLit (.I 10)) (dataListLit [.I 20]))) (intLit 5))
      , ("rule7 lt (len arr) 0",
          binApp .LessThanInteger (lenArr (intArrayLit [1, 2])) (intLit 0))
      , ("rule7 le 0 (len arr)",
          binApp .LessThanEqualsInteger (intLit 0) (lenArr (intArrayLit [])))
      , ("rule7 var ListToArray",
          Expr.Let [(x, listToArr (mkConsApp (dataLit (.I 1)) (.App (.Builtin .MkNilData) unitLit)), false)]
            (binApp .LessThanInteger (lenArr (.Var x)) (intLit 0))) ]

    for (label, expr) in cekOnlyCases do
      checkTrace label expr

    -- Open lambda on Data exercising negative guards + positive rewrites
    let openDataFn := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnListData) (.Var d), false)]
        (.Constr 0
          [ lenArr (listToArr (mkConsApp (dataLit (.I 1)) (.Var x)))
          , idxArr (listToArr (mkConsApp (dataLit (.I 42)) (dataListLit [.I 43]))) (intLit 0)
          , idxArr (listToArr (mkConsApp (dataLit (.I 10)) (dataListLit [.I 20, .I 30]))) (intLit 2)
          , binApp .LessThanInteger (lenArr (listToArr (.Var x))) (intLit 0) ]))
    checkAppTrace "open_data" openDataFn
      [ dataLit (.List [.I 1, .I 2])
      , dataLit (.List [])
      , dataLit (.I 99) ]

    -- Native Plutuz sanity check on a non-Batch-7 expression (pass-through)
    checkTraceAndNative "native non-array pass-through"
      (traced "native-ok" (binApp .AddInteger (intLit 20) (intLit 22)))
    let openNativeFn := Expr.Lam d (binApp .AddInteger (.App (.Builtin .UnIData) (.Var d)) (intLit 1))
    checkAppTraceAndNative "open_native_passthrough" openNativeFn [dataLit (.I 41), dataLit (.B ⟨#[1]⟩)]

end Test.MIR.Opt.ArrayAlgebra
