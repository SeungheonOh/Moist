import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ValueDeepAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ValueDeepAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ValueDeepAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def valLit (entries : Moist.Plutus.Value.Entries) : Expr :=
  .Lit (.Value entries, .AtomicType .TypeValue)

private def bsOf (bytes : List UInt8) : ByteArray := ⟨bytes.toArray⟩

private def app1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin b) a1

private def app2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Builtin b) a1) a2

private def app3 (b : BuiltinFun) (a1 a2 a3 : Expr) : Expr :=
  .App (.App (.App (.Builtin b) a1) a2) a3

private def app4 (b : BuiltinFun) (a1 a2 a3 a4 : Expr) : Expr :=
  .App (.App (.App (.App (.Builtin b) a1) a2) a3) a4

private def scaleVal (k v : Expr) : Expr := app2 .ScaleValue k v
private def unionVal (a b : Expr) : Expr := app2 .UnionValue a b
private def lookupCoin (c t v : Expr) : Expr := app3 .LookupCoin c t v
private def insertCoin (c t a v : Expr) : Expr := app4 .InsertCoin c t a v
private def valContains (a b : Expr) : Expr := app2 .ValueContains a b
private def valData (v : Expr) : Expr := app1 .ValueData v
private def unValData (d : Expr) : Expr := app1 .UnValueData d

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
  let optimized := simplifyValueDeep original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := simplifyValueDeep original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTrace (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyValueDeep fn
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  checkAppTrace label fn args
  let optFn := simplifyValueDeep fn
  for (arg, idx) in args.zipIdx do
    let origTerm ← requireTerm (lowerExpr (.App fn arg))
    let optTerm ← requireTerm (lowerExpr (.App optFn arg))
    checkEq s!"{label}/{idx}/native" (← observeNative optTerm) (← observeNative origTerm)

private def validVal1 : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], 50), (bsOf [20], 100)])]

private def validVal2 : Moist.Plutus.Value.Entries :=
  [(bsOf [2], [(bsOf [30], 7)])]

private def validValNeg : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], -5), (bsOf [20], 100)])]

private def validValData1 : Moist.Plutus.Data :=
  .Map [(.B (bsOf [1]), .Map [(.B (bsOf [10]), .I 50)])]

private def largeEntries (n : Nat) : Moist.Plutus.Value.Entries :=
  let tokens := (List.range n).map fun i =>
    (bsOf [(i / 256).toUInt8, (i % 256).toUInt8], 1)
  [(bsOf [1], tokens)]

def tests : TestTree := suite "value-deep-algebra" do
  test "positive_rule1_scale_empty_and_rule2_3_contains" do
    -- Rule 1: ScaleValue k (Value []) -> retainEvalTraceFree k (Value [])
    checkAlphaEq "rule 1 lit k"
      (simplifyValueDeep (scaleVal (intLit 99) (valLit [])))
      (valLit [])

    let r1Total := Expr.Let [(n, intLit 5, false)]
      (scaleVal (app2 .AddInteger (.Var n) (intLit 1)) (valLit []))
    checkAlphaEq "rule 1 total add k"
      (simplifyValueDeep r1Total)
      (.Let [(n, intLit 5, false)] (valLit []))

    let r1UnknownArg := Expr.Lam a (scaleVal (app1 .LengthOfByteString (.Var a)) (valLit []))
    check "rule 1 unknown arg LengthOfByteString retains Let"
      (simplifyValueDeep r1UnknownArg matches .Lam _ (.Let [(_, _, false)] (.Lit (.Value [], _))))

    let r1Impure := Expr.Lam d (scaleVal (app1 .UnIData (.Var d)) (valLit []))
    check "rule 1 impure UnIData retains Let"
      (simplifyValueDeep r1Impure matches .Lam _ (.Let [(_, _, false)] (.Lit (.Value [], _))))

    -- Rule 2: ValueContains big (Value []) -> retainEvalTraceFree big true
    -- via InsertCoin (non-neg), ScaleValue (non-neg), UnionValue (non-neg), Case
    let r2Lit := valContains (valLit validVal1) (valLit [])
    checkAlphaEq "rule 2 nonneg lit" (simplifyValueDeep r2Lit) (boolLit true)

    let r2Ins := Expr.Lam d (valContains
      (insertCoin (bsLit [1]) (bsLit [2]) (intLit 10) (valLit validVal1)) (valLit []))
    check "rule 2 InsertCoin nonneg retains Let"
      (simplifyValueDeep r2Ins matches .Lam _ (.Let [(_, _, false)] (.Lit (.Bool true, _))))

    let r2InsPure := Expr.Let [(x, insertCoin (bsLit [1]) (bsLit [2]) (intLit 10) (valLit validVal1), false)]
      (valContains (.Var x) (valLit []))
    checkAlphaEq "rule 2 bound InsertCoin nonneg var"
      (simplifyValueDeep r2InsPure)
      (.Let [(x, insertCoin (bsLit [1]) (bsLit [2]) (intLit 10) (valLit validVal1), false)]
        (boolLit true))

    let r2Scale := Expr.Let [(x, scaleVal (intLit 3) (valLit validVal1), false)]
      (valContains (.Var x) (valLit []))
    checkAlphaEq "rule 2 bound ScaleValue nonneg var"
      (simplifyValueDeep r2Scale)
      (.Let [(x, scaleVal (intLit 3) (valLit validVal1), false)] (boolLit true))

    let r2Union := Expr.Let [(x, unionVal (valLit validVal1) (valLit validVal2), false)]
      (valContains (.Var x) (valLit []))
    checkAlphaEq "rule 2 bound UnionValue nonneg var"
      (simplifyValueDeep r2Union)
      (.Let [(x, unionVal (valLit validVal1) (valLit validVal2), false)] (boolLit true))

    let r2Case := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [valLit validVal1, valLit []], false)]
        (valContains (.Var x) (valLit [])))
    checkAlphaEq "rule 2 bound Case nonneg var"
      (simplifyValueDeep r2Case)
      (.Lam c (.Let [(x, .Case (.Var c) [valLit validVal1, valLit []], false)] (boolLit true)))

    -- Rule 3: ValueContains (Value []) (Value entries) -> false
    checkAlphaEq "rule 3 non-empty nonneg"
      (simplifyValueDeep (valContains (valLit []) (valLit validVal1)))
      (boolLit false)

  test "positive_rule4_lookup_after_insert_nonzero" do
    -- Literal keys of length <= 32
    let key32 := bsLit (List.replicate 32 0x41)
    let r4Lit := lookupCoin key32 (bsLit [10])
      (insertCoin key32 (bsLit [10]) (intLit 42) (valLit validVal1))
    checkAlphaEq "rule 4 literal keys 32B" (simplifyValueDeep r4Lit) (intLit 42)

    -- Var keys via ReplicateByte and SliceByteString
    let repKey := app2 .ReplicateByte (intLit 32) (intLit 0x41)
    let sliceKey := app3 .SliceByteString (intLit 0) (intLit 16) (bsLit (List.replicate 40 0x42))
    let r4Vars := Expr.Let [(a, repKey, false), (b, sliceKey, false), (x, valLit validVal1, false)]
      (lookupCoin (.Var a) (.Var b)
        (insertCoin (.Var a) (.Var b) (intLit (-77)) (.Var x)))
    checkAlphaEq "rule 4 shortKey vars + bound wellFormedValue var"
      (simplifyValueDeep r4Vars)
      (.Let [(a, repKey, false), (b, sliceKey, false), (x, valLit validVal1, false)]
        (intLit (-77)))

    -- Non-total v (UnValueData) retains evaluation
    let r4UnVal := Expr.Lam d (Expr.Let [(a, bsLit [1], false)]
      (lookupCoin (.Var a) (bsLit [10])
        (insertCoin (.Var a) (bsLit [10]) (intLit 5) (unValData (.Var d)))))
    check "rule 4 unValueData retains Let"
      (simplifyValueDeep r4UnVal matches .Lam _ (.Let [(_, _, false)] (.Let [(_, _, false)] (.Lit (.Integer 5, _)))))

  test "positive_rule5_insert_overwrite_and_rule6_unvaluedata_valuedata" do
    -- Rule 5: InsertCoin c t a1 (InsertCoin c t a2 v) -> InsertCoin c t a1 v
    -- Case A: a2 == 0 with arbitrary knownByteString (including > 32B!)
    let longKey := bsLit (List.replicate 40 0x41)
    let r5ZeroLong := Expr.Lam n
      (Expr.Let [(a, longKey, false), (b, bsLit [10], false), (x, valLit validVal1, false)]
        (insertCoin (.Var a) (.Var b) (.Var n)
          (insertCoin (.Var a) (.Var b) (intLit 0) (.Var x))))
    checkAlphaEq "rule 5 unknown n rejected" (simplifyValueDeep r5ZeroLong) r5ZeroLong
    let r5ZeroLongKnown := Expr.Let
      [(a, longKey, false), (b, bsLit [10], false), (n, app1 .LengthOfByteString (bsLit [1, 2, 3]), false)]
      (insertCoin (.Var a) (.Var b) (.Var n)
        (insertCoin (.Var a) (.Var b) (intLit 0) (valLit validVal1)))
    checkAlphaEq "rule 5 a2=0 oversized keys"
      (simplifyValueDeep r5ZeroLongKnown)
      (.Let [(a, longKey, false), (b, bsLit [10], false), (n, app1 .LengthOfByteString (bsLit [1, 2, 3]), false)]
        (insertCoin (.Var a) (.Var b) (.Var n) (valLit validVal1)))

    -- Case B: a2 != 0 with quantityOk a2 and knownShortKey
    let r5NonZero := Expr.Lam d
      (Expr.Let [(a, bsLit [1], false), (b, bsLit [10], false)]
        (insertCoin (.Var a) (.Var b) (intLit 99)
          (insertCoin (.Var a) (.Var b) (intLit (-12)) (unValData (.Var d)))))
    checkAlphaEq "rule 5 non-zero overwrite"
      (simplifyValueDeep r5NonZero)
      (.Lam d (.Let [(a, bsLit [1], false), (b, bsLit [10], false)]
        (insertCoin (.Var a) (.Var b) (intLit 99) (unValData (.Var d)))))

    -- Rule 6: UnValueData (ValueData v) -> v
    let r6Lit := unValData (valData (valLit validVal1))
    checkAlphaEq "rule 6 lit" (simplifyValueDeep r6Lit) (valLit validVal1)

    let r6Compound := Expr.Let
      [ (x, valLit validVal1, false)
      , (y, insertCoin (bsLit [2]) (bsLit [30]) (intLit 5) (.Var x), false)
      , (z, scaleVal (intLit 2) (unionVal (.Var y) (valLit validVal2)), false) ]
      (unValData (valData (.Var z)))
    checkAlphaEq "rule 6 compound bounded size"
      (simplifyValueDeep r6Compound)
      (.Let
        [ (x, valLit validVal1, false)
        , (y, insertCoin (bsLit [2]) (bsLit [30]) (intLit 5) (.Var x), false)
        , (z, scaleVal (intLit 2) (unionVal (.Var y) (valLit validVal2)), false) ]
        (.Var z))

    let r6Case := Expr.Lam c
      (unValData (valData (.Case (.Var c) [valLit validVal1, valLit validVal2])))
    checkAlphaEq "rule 6 case"
      (simplifyValueDeep r6Case)
      (.Lam c (.Case (.Var c) [valLit validVal1, valLit validVal2]))

  test "negative_guards" do
    -- Malformed Value literals
    let unsortedOuter := valLit [(bsOf [2], [(bsOf [1], 1)]), (bsOf [1], [(bsOf [1], 1)])]
    let dupOuter := valLit [(bsOf [1], [(bsOf [10], 5)]), (bsOf [1], [(bsOf [10], 20)])]
    let emptyInner := valLit [(bsOf [1], [])]
    let zeroQty := valLit [(bsOf [1], [(bsOf [10], 0)])]
    let hugeQty := valLit [(bsOf [1], [(bsOf [10], Moist.Plutus.Value.maxQuantity + 1)])]
    let bigKey := valLit [(bsOf (List.replicate 33 1), [(bsOf [10], 1)])]

    for (label, bad) in [
        ("unsorted outer", unsortedOuter),
        ("dup outer", dupOuter),
        ("empty inner", emptyInner),
        ("zero qty", zeroQty),
        ("huge qty", hugeQty),
        ("oversized key", bigKey) ] do
      let eR2 := valContains bad (valLit [])
      let eR4 := lookupCoin (bsLit [1]) (bsLit [10]) (insertCoin (bsLit [1]) (bsLit [10]) (intLit 5) bad)
      let eR5 := insertCoin (bsLit [1]) (bsLit [10]) (intLit 3) (insertCoin (bsLit [1]) (bsLit [10]) (intLit 5) bad)
      let eR6 := unValData (valData bad)
      checkAlphaEq s!"{label}/rule2" (simplifyValueDeep eR2) eR2
      checkAlphaEq s!"{label}/rule4" (simplifyValueDeep eR4) eR4
      checkAlphaEq s!"{label}/rule5" (simplifyValueDeep eR5) eR5
      checkAlphaEq s!"{label}/rule6" (simplifyValueDeep eR6) eR6

    -- Rule 3 malformed / empty / negative
    let r3Empty := valContains (valLit []) (valLit []) -- Note: Rule 2 matches and simplifies to true!
    checkAlphaEq "rule 2/3 empty empty -> true" (simplifyValueDeep r3Empty) (boolLit true)
    let r3Neg := valContains (valLit []) (valLit validValNeg)
    let r3Bad := valContains (valLit []) unsortedOuter
    checkAlphaEq "rule 3 neg rejected" (simplifyValueDeep r3Neg) r3Neg
    checkAlphaEq "rule 3 malformed rejected" (simplifyValueDeep r3Bad) r3Bad

    -- Rule 2 negative Value (literal, InsertCoin negative, ScaleValue negative, UnionValue with neg)
    let r2NegLit := valContains (valLit validValNeg) (valLit [])
    let r2NegIns := valContains (insertCoin (bsLit [1]) (bsLit [2]) (intLit (-1)) (valLit validVal1)) (valLit [])
    let r2NegScale := valContains (scaleVal (intLit (-1)) (valLit validVal1)) (valLit [])
    let r2NegUnion := valContains (unionVal (valLit validVal1) (valLit validValNeg)) (valLit [])
    checkAlphaEq "rule 2 neg lit" (simplifyValueDeep r2NegLit) r2NegLit
    checkAlphaEq "rule 2 neg insert" (simplifyValueDeep r2NegIns) r2NegIns
    checkAlphaEq "rule 2 neg scale" (simplifyValueDeep r2NegScale) r2NegScale
    checkAlphaEq "rule 2 neg union" (simplifyValueDeep r2NegUnion) r2NegUnion

    -- Rule 4 & 5: keyOk > 32 bytes, ReplicateByte 33, SliceByteString 33, SliceByteString with UnBData
    let key33 := bsLit (List.replicate 33 0x41)
    let rep33 := app2 .ReplicateByte (intLit 33) (intLit 0x41)
    let slice33 := app3 .SliceByteString (intLit 0) (intLit 33) (bsLit (List.replicate 40 0x41))
    let sliceUnB := Expr.Lam d (Expr.Let [(a, app3 .SliceByteString (intLit 0) (intLit 10) (app1 .UnBData (.Var d)), false)]
      (lookupCoin (.Var a) (bsLit [1]) (insertCoin (.Var a) (bsLit [1]) (intLit 5) (valLit []))))
    checkAlphaEq "rule 4 key33"
      (simplifyValueDeep (lookupCoin key33 (bsLit [1]) (insertCoin key33 (bsLit [1]) (intLit 5) (valLit []))))
      (lookupCoin key33 (bsLit [1]) (insertCoin key33 (bsLit [1]) (intLit 5) (valLit [])))
    checkAlphaEq "rule 4 rep33"
      (simplifyValueDeep (Expr.Let [(a, rep33, false)]
        (lookupCoin (.Var a) (bsLit [1]) (insertCoin (.Var a) (bsLit [1]) (intLit 5) (valLit [])))))
      (Expr.Let [(a, rep33, false)]
        (lookupCoin (.Var a) (bsLit [1]) (insertCoin (.Var a) (bsLit [1]) (intLit 5) (valLit []))))
    checkAlphaEq "rule 4 slice33"
      (simplifyValueDeep (Expr.Let [(a, slice33, false)]
        (lookupCoin (.Var a) (bsLit [1]) (insertCoin (.Var a) (bsLit [1]) (intLit 5) (valLit [])))))
      (Expr.Let [(a, slice33, false)]
        (lookupCoin (.Var a) (bsLit [1]) (insertCoin (.Var a) (bsLit [1]) (intLit 5) (valLit []))))
    checkAlphaEq "rule 4 slice UnBData not boundedByteString"
      (simplifyValueDeep sliceUnB) sliceUnB
    checkAlphaEq "rule 5 non-zero key33"
      (simplifyValueDeep (insertCoin key33 (bsLit [1]) (intLit 2) (insertCoin key33 (bsLit [1]) (intLit 5) (valLit []))))
      (insertCoin key33 (bsLit [1]) (intLit 2) (insertCoin key33 (bsLit [1]) (intLit 5) (valLit [])))

    -- Rule 4 & 5: quantityOk overflow & a=0 in Rule 4
    let overQty := Moist.Plutus.Value.maxQuantity + 1
    let underQty := Moist.Plutus.Value.minQuantity - 1
    let r4Over := lookupCoin (bsLit [1]) (bsLit [10])
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit overQty) (valLit validVal1))
    let r4Under := lookupCoin (bsLit [1]) (bsLit [10])
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit underQty) (valLit validVal1))
    let r4Zero := lookupCoin (bsLit [1]) (bsLit [10])
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0) (valLit validVal1))
    let r5Over := insertCoin (bsLit [1]) (bsLit [10]) (intLit 3)
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit overQty) (valLit validVal1))
    checkAlphaEq "rule 4 overflow qty" (simplifyValueDeep r4Over) r4Over
    checkAlphaEq "rule 4 underflow qty" (simplifyValueDeep r4Under) r4Under
    checkAlphaEq "rule 4 zero qty" (simplifyValueDeep r4Zero) r4Zero
    checkAlphaEq "rule 5 overflow a2" (simplifyValueDeep r5Over) r5Over

    -- Rule 4 & 5: non-Var/non-BS-lit c1/t1, impure or tracing a1 in Rule 5
    let r4NonAtom := lookupCoin (app2 .ReplicateByte (intLit 2) (intLit 1)) (bsLit [1])
      (insertCoin (app2 .ReplicateByte (intLit 2) (intLit 1)) (bsLit [1]) (intLit 5) (valLit []))
    let r5ImpureA1 := Expr.Lam d (insertCoin (bsLit [1]) (bsLit [10]) (app1 .UnIData (.Var d))
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit 5) (valLit [])))
    let r5TracedA1 := insertCoin (bsLit [1]) (bsLit [10]) (traced "a1" (intLit 3))
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit 5) (valLit []))
    checkAlphaEq "rule 4 non-atom key" (simplifyValueDeep r4NonAtom) r4NonAtom
    checkAlphaEq "rule 5 impure a1" (simplifyValueDeep r5ImpureA1) r5ImpureA1
    checkAlphaEq "rule 5 traced a1" (simplifyValueDeep r5TracedA1) r5TracedA1

    -- Rule 6: maxValueSize > valueDataMaxSize (40000) and UnValueData (unbounded size)
    let tooBig := valLit (largeEntries 40001)
    let r6TooBig := unValData (valData tooBig)
    let r6UnVal := Expr.Lam d (unValData (valData (unValData (.Var d))))
    checkAlphaEq "rule 6 > 40000 rejected" (simplifyValueDeep r6TooBig) r6TooBig
    checkAlphaEq "rule 6 UnValueData unbounded rejected" (simplifyValueDeep r6UnVal) r6UnVal

    -- Rule 1: non-integer k rejected
    let r1Unknown := Expr.Lam x (scaleVal (.Var x) (valLit []))
    checkAlphaEq "rule 1 unknown k" (simplifyValueDeep r1Unknown) r1Unknown

  test "hygiene_shadowing_fix_and_idempotency" do
    -- Shadowed binders in Lam, Let, Fix
    let shadowedLam := Expr.Let [(x, valLit validVal1, false)]
      (.Lam x (valContains (.Var x) (valLit [])))
    checkAlphaEq "shadowed lam var not simplified" (simplifyValueDeep shadowedLam) shadowedLam

    let shadowedLet := Expr.Let [(x, valLit validVal1, false), (x, intLit 5, false)]
      (unValData (valData (.Var x)))
    checkAlphaEq "shadowed let var not simplified" (simplifyValueDeep shadowedLet) shadowedLet

    let shadowedFix := Expr.Let [(x, valLit validVal1, false)]
      (.Fix x (.Lam y (valContains (.Var x) (valLit []))))
    checkAlphaEq "shadowed fix var not simplified" (simplifyValueDeep shadowedFix) shadowedFix

    -- Fix with mandatory outer Lam preserved and body simplified
    let fixExpr := Expr.Fix f (.Lam d
      (unValData (valData (insertCoin (bsLit [1]) (bsLit [2]) (intLit 3) (valLit validVal1)))))
    let expectedFix := Expr.Fix f (.Lam d
      (insertCoin (bsLit [1]) (bsLit [2]) (intLit 3) (valLit validVal1)))
    checkAlphaEq "fix outer lam preserved" (simplifyValueDeep fixExpr) expectedFix

    -- Idempotency across complex nested expression
    let complex := Expr.Lam d (Expr.Let
      [ (a, bsLit [1], false)
      , (b, bsLit [10], false)
      , (x, valLit validVal1, false)
      , (y, insertCoin (.Var a) (.Var b) (intLit 5) (.Var x), false) ]
      (.Constr 0
        [ scaleVal (app1 .UnIData (.Var d)) (valLit [])
        , valContains (.Var y) (valLit [])
        , valContains (valLit []) (valLit validVal1)
        , lookupCoin (.Var a) (.Var b) (insertCoin (.Var a) (.Var b) (intLit 77) (unValData (.Var d)))
        , insertCoin (.Var a) (.Var b) (intLit 9) (insertCoin (.Var a) (.Var b) (intLit 2) (.Var x))
        , unValData (valData (.Var y)) ]))
    let once := simplifyValueDeep complex
    let twice := simplifyValueDeep once
    checkAlphaEq "idempotent alphaEq" twice once
    checkEq "idempotent structural" (twice == once) true

  test "traced_observation_and_eval_equivalence" do
    -- CEK traced observation for all 6 rules including traces & failures
    let cekCases : List (String × Expr) :=
      [ ("rule 1 traced k",
          scaleVal (traced "k" (intLit 7)) (valLit []))
      , ("rule 1 failing k",
          scaleVal (traced "k-err" (app1 .UnIData (dataLit (.B (bsOf [1]))))) (valLit []))
      , ("rule 2 nonneg traced big",
          valContains (traced "big" (insertCoin (bsLit [1]) (bsLit [2]) (intLit 3) (valLit validVal1))) (valLit []))
      , ("rule 2 nonneg failing big",
          valContains (insertCoin (bsLit [1]) (bsLit [2]) (intLit 3) (unValData (dataLit (.I 1)))) (valLit []))
      , ("rule 3 empty left nonneg",
          valContains (valLit []) (valLit validVal1))
      , ("rule 4 traced v",
          lookupCoin (bsLit [1]) (bsLit [10])
            (insertCoin (bsLit [1]) (bsLit [10]) (intLit 42)
              (traced "v4" (unValData (dataLit validValData1)))))
      , ("rule 4 failing v",
          lookupCoin (bsLit [1]) (bsLit [10])
            (insertCoin (bsLit [1]) (bsLit [10]) (intLit 42)
              (unValData (dataLit (.I 99)))))
      , ("rule 5 zero overwrite traced v",
          insertCoin (bsLit [1]) (bsLit [10]) (intLit 9)
            (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0)
              (traced "v5z" (unValData (dataLit validValData1)))))
      , ("rule 5 nonzero overwrite failing v",
          insertCoin (bsLit [1]) (bsLit [10]) (intLit 9)
            (insertCoin (bsLit [1]) (bsLit [10]) (intLit 5)
              (unValData (dataLit (.I 99)))))
      , ("rule 6 unValueData (valueData v) valid",
          Expr.Let [(x, valLit validVal1, false)] (unValData (valData (.Var x))))
      , ("rule 6 unValueData (valueData v) traced",
          Expr.Let [(x, valLit validVal1, false)]
            (unValData (valData (traced "v6" (scaleVal (intLit 2) (.Var x)))))) ]

    for (label, expr) in cekCases do
      checkTrace label expr

    -- Open lambda tests over Data inputs
    let openDataFn := Expr.Lam d
      (Expr.Let
        [ (a, bsLit [1], false)
        , (b, bsLit [10], false)
        , (x, unValData (.Var d), false) ]
        (.Constr 0
          [ scaleVal (app1 .UnIData (.Var d)) (valLit [])
          , lookupCoin (.Var a) (.Var b)
              (insertCoin (.Var a) (.Var b) (intLit 11) (.Var x))
          , insertCoin (.Var a) (.Var b) (intLit 22)
              (insertCoin (.Var a) (.Var b) (intLit 0) (.Var x)) ]))
    checkAppTrace "open_unValueData" openDataFn
      [ dataLit validValData1
      , dataLit (.Map [])
      , dataLit (.Map [(.B (bsOf [1]), .Map [(.B (bsOf [10]), .I (-5))])])
      , dataLit (.I 7) ]

    -- Native Plutuz sanity check on Value-free pass-through expressions
    -- (Plutuz does not decode CIP-0153 Batch 7 `.Value` type tag 13, so Value builtins
    -- are verified above via Lean CEK `tracedObservation`.)
    checkTraceAndNative "native non-value pass-through"
      (traced "native-ok" (.App (.App (.Builtin .AddInteger) (intLit 20)) (intLit 22)))
    let openNativeFn := Expr.Lam d
      (.App (.App (.Builtin .AddInteger) (.App (.Builtin .UnIData) (.Var d))) (intLit 1))
    checkAppTraceAndNative "open_native_passthrough" openNativeFn [dataLit (.I 41), dataLit (.B (bsOf [1]))]

end Test.MIR.Opt.ValueDeepAlgebra
