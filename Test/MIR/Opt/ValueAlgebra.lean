import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ValueAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ValueAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ValueAlgebra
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
  let optimized := simplifyValueAlgebra original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := simplifyValueAlgebra original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTrace (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyValueAlgebra fn
  for (arg, idx) in args.zipIdx do
    checkEq s!"{label}/{idx}/trace"
      (← Soundness.tracedObservation (.App optFn arg))
      (← Soundness.tracedObservation (.App fn arg))

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  checkAppTrace label fn args
  let optFn := simplifyValueAlgebra fn
  for (arg, idx) in args.zipIdx do
    let origTerm ← requireTerm (lowerExpr (.App fn arg))
    let optTerm ← requireTerm (lowerExpr (.App optFn arg))
    checkEq s!"{label}/{idx}/native" (← observeNative optTerm) (← observeNative origTerm)

private def validVal1 : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], 50), (bsOf [20], 100)])]

private def validValNeg : Moist.Plutus.Value.Entries :=
  [(bsOf [1], [(bsOf [10], -5), (bsOf [20], 100)])]

private def validValData1 : Moist.Plutus.Data :=
  .Map [(.B (bsOf [1]), .Map [(.B (bsOf [10]), .I 50)])]

def tests : TestTree := suite "value-algebra" do
  test "positive_scale_value_zero_and_one" do
    -- Rule 1: ScaleValue 0 v -> Value [] (when v is total & trace-free)
    let s0Lit := scaleVal (intLit 0) (valLit validVal1)
    checkAlphaEq "scale 0 lit" (simplifyValueAlgebra s0Lit) (valLit [])

    -- Rule 1: ScaleValue 0 on malformed Value literal still simplifies
    let badVal := valLit [(bsOf [2], [(bsOf [1], 1)]), (bsOf [1], [(bsOf [1], 1)])]
    checkAlphaEq "scale 0 malformed lit" (simplifyValueAlgebra (scaleVal (intLit 0) badVal)) (valLit [])

    -- Rule 1: ScaleValue 0 on non-total UnValueData retains evaluation in Let
    let s0UnVal := Expr.Lam d (scaleVal (intLit 0) (unValData (.Var d)))
    let resS0UnVal := simplifyValueAlgebra s0UnVal
    check "scale 0 unValueData retains Let" (resS0UnVal matches .Lam _ (.Let [(_, _, false)] (.Lit (.Value [], _))))

    -- Rule 1: ScaleValue 0 on knownValue Var from Case
    let s0Case := Expr.Lam c (Expr.Let [(x, .Case (.Var c) [valLit validVal1, valLit []], false)]
      (scaleVal (intLit 0) (.Var x)))
    checkAlphaEq "scale 0 knownValue case var"
      (simplifyValueAlgebra s0Case)
      (.Lam c (.Let [(x, .Case (.Var c) [valLit validVal1, valLit []], false)] (valLit [])))

    -- Rule 2: ScaleValue 1 v -> v on knownWellFormedValue
    let s1Lit := scaleVal (intLit 1) (valLit validVal1)
    checkAlphaEq "scale 1 valid lit" (simplifyValueAlgebra s1Lit) (valLit validVal1)

    let s1UnVal := Expr.Lam d (scaleVal (intLit 1) (unValData (.Var d)))
    checkAlphaEq "scale 1 unValueData"
      (simplifyValueAlgebra s1UnVal)
      (.Lam d (unValData (.Var d)))

    let s1Ins := Expr.Lam d (scaleVal (intLit 1)
      (insertCoin (bsLit [1]) (bsLit [2]) (intLit 9) (unValData (.Var d))))
    checkAlphaEq "scale 1 insertCoin (unValueData)"
      (simplifyValueAlgebra s1Ins)
      (.Lam d (insertCoin (bsLit [1]) (bsLit [2]) (intLit 9) (unValData (.Var d))))

    let s1Union := Expr.Lam d (Expr.Let [(x, unValData (.Var d), false)]
      (scaleVal (intLit 1) (unionVal (.Var x) (valLit validVal1))))
    checkAlphaEq "scale 1 unionVal"
      (simplifyValueAlgebra s1Union)
      (.Lam d (.Let [(x, unValData (.Var d), false)] (unionVal (.Var x) (valLit validVal1))))

    -- Rule 2: ScaleValue 1 with negative well-formed Value is still valid
    let s1Neg := scaleVal (intLit 1) (valLit validValNeg)
    checkAlphaEq "scale 1 negative well-formed lit"
      (simplifyValueAlgebra s1Neg) (valLit validValNeg)

  test "positive_union_value_empty" do
    -- Rule 3: UnionValue v (Value []) -> v and UnionValue (Value []) v -> v
    let uRightLit := unionVal (valLit validVal1) (valLit [])
    checkAlphaEq "union right lit" (simplifyValueAlgebra uRightLit) (valLit validVal1)

    let uLeftLit := unionVal (valLit []) (valLit validVal1)
    checkAlphaEq "union left lit" (simplifyValueAlgebra uLeftLit) (valLit validVal1)

    let uRightUnVal := Expr.Lam d (unionVal (unValData (.Var d)) (valLit []))
    checkAlphaEq "union right unValueData"
      (simplifyValueAlgebra uRightUnVal)
      (.Lam d (unValData (.Var d)))

    let uLeftCase := Expr.Lam c (Expr.Lam d
      (unionVal (valLit []) (.Case (.Var c) [valLit validVal1, unValData (.Var d)])))
    checkAlphaEq "union left case well-formed"
      (simplifyValueAlgebra uLeftCase)
      (.Lam c (.Lam d (.Case (.Var c) [valLit validVal1, unValData (.Var d)])))

  test "positive_lookup_and_insert_empty" do
    -- Rule 4: LookupCoin c t (Value []) -> 0 (including >32 and >65536 byte keys)
    let bigKey := bsLit (List.replicate 40 0x41)
    let hugeKey := bsLit (List.replicate 65537 0x42)
    checkAlphaEq "lookupCoin empty oversized keys"
      (simplifyValueAlgebra (lookupCoin bigKey hugeKey (valLit [])))
      (intLit 0)

    let lookPureVar := Expr.Lam a
      (Expr.Let [(x, app1 .EncodeUtf8 (.Var a), false), (y, bsLit [1, 2], false)]
        (lookupCoin (.Var x) (.Var y) (valLit [])))
    checkAlphaEq "lookupCoin empty pure var"
      (simplifyValueAlgebra lookPureVar)
      (.Lam a (.Let [(x, app1 .EncodeUtf8 (.Var a), false), (y, bsLit [1, 2], false)] (intLit 0)))

    -- Rule 4 with non-total UnBData operand retains evaluation
    let lookImpure := Expr.Lam d (lookupCoin (app1 .UnBData (.Var d)) (bsLit [1]) (valLit []))
    check "lookupCoin empty impure c retains Let"
      (simplifyValueAlgebra lookImpure matches .Lam _ (.Let [(_, _, false)] (.Lit (.Integer 0, _))))

    -- Rule 5: InsertCoin c t 0 (Value []) -> Value [] (including >32 and >65536 byte keys)
    checkAlphaEq "insertCoin 0 empty oversized keys"
      (simplifyValueAlgebra (insertCoin bigKey hugeKey (intLit 0) (valLit [])))
      (valLit [])

    let insImpure := Expr.Lam d (insertCoin (bsLit [1]) (app1 .UnBData (.Var d)) (intLit 0) (valLit []))
    check "insertCoin 0 empty impure t retains Let"
      (simplifyValueAlgebra insImpure matches .Lam _ (.Let [(_, _, false)] (.Lit (.Value [], _))))

  test "positive_lookup_after_insert_zero_and_contains" do
    -- Rule 6: LookupCoin c1 t1 (InsertCoin c2 t2 0 v) -> retainEvalTraceFree v 0
    let r6Lit := lookupCoin (bsLit [1]) (bsLit [10])
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0) (valLit validVal1))
    checkAlphaEq "rule 6 matching lits" (simplifyValueAlgebra r6Lit) (intLit 0)

    let r6Var := Expr.Let [(a, bsLit [1], false), (b, bsLit [10], false)]
      (lookupCoin (.Var a) (.Var b)
        (insertCoin (.Var a) (.Var b) (intLit 0) (valLit validVal1)))
    checkAlphaEq "rule 6 matching vars"
      (simplifyValueAlgebra r6Var)
      (.Let [(a, bsLit [1], false), (b, bsLit [10], false)] (intLit 0))

    let r6UnVal := Expr.Lam d (Expr.Let [(a, bsLit [1], false)]
      (lookupCoin (.Var a) (bsLit [10])
        (insertCoin (.Var a) (bsLit [10]) (intLit 0) (unValData (.Var d)))))
    let resR6UnVal := simplifyValueAlgebra r6UnVal
    check "rule 6 unValueData retains Let"
      (resR6UnVal matches .Lam _ (.Let [(_, _, false)] (.Let [(_, _, false)] (.Lit (.Integer 0, _)))))

    -- Rule 7: ValueContains (.Var x) (.Var x) -> true when knownNonNegValue
    let vcLit := Expr.Let [(x, valLit validVal1, false)] (valContains (.Var x) (.Var x))
    checkAlphaEq "valueContains self valid nonneg"
      (simplifyValueAlgebra vcLit)
      (.Let [(x, valLit validVal1, false)] (boolLit true))

    let vcEmpty := Expr.Let [(x, valLit [], false)] (valContains (.Var x) (.Var x))
    checkAlphaEq "valueContains self empty"
      (simplifyValueAlgebra vcEmpty)
      (.Let [(x, valLit [], false)] (boolLit true))

    let vcCase := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [valLit [], valLit validVal1], false)]
        (valContains (.Var x) (.Var x)))
    checkAlphaEq "valueContains self case nonneg"
      (simplifyValueAlgebra vcCase)
      (.Lam c (.Let [(x, .Case (.Var c) [valLit [], valLit validVal1], false)] (boolLit true)))

  test "negative_guards" do
    -- Malformed Value literals
    let unsortedOuter := valLit [(bsOf [2], [(bsOf [1], 1)]), (bsOf [1], [(bsOf [1], 1)])]
    let dupOuter := valLit [(bsOf [1], [(bsOf [10], 5)]), (bsOf [1], [(bsOf [10], 20)])]
    let unsortedInner := valLit [(bsOf [1], [(bsOf [2], 1), (bsOf [1], 1)])]
    let dupInner := valLit [(bsOf [1], [(bsOf [10], 5), (bsOf [10], 20)])]
    let emptyInner := valLit [(bsOf [1], [])]
    let zeroQty := valLit [(bsOf [1], [(bsOf [10], 0)])]
    let hugeQty := valLit [(bsOf [1], [(bsOf [10], Moist.Plutus.Value.maxQuantity + 1)])]
    let bigKey := valLit [(bsOf (List.replicate 33 1), [(bsOf [10], 1)])]

    for (label, bad) in [
        ("unsorted outer", unsortedOuter),
        ("duplicate outer", dupOuter),
        ("unsorted inner", unsortedInner),
        ("duplicate inner", dupInner),
        ("empty inner", emptyInner),
        ("zero quantity", zeroQty),
        ("huge quantity", hugeQty),
        ("oversized key >32", bigKey) ] do
      let eScale1 := scaleVal (intLit 1) bad
      let eUnionR := unionVal bad (valLit [])
      let eUnionL := unionVal (valLit []) bad
      let eR6 := lookupCoin (bsLit [1]) (bsLit [10]) (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0) bad)
      let eVC := Expr.Let [(x, bad, false)] (valContains (.Var x) (.Var x))
      checkAlphaEq s!"{label}/scale1" (simplifyValueAlgebra eScale1) eScale1
      checkAlphaEq s!"{label}/unionR" (simplifyValueAlgebra eUnionR) eUnionR
      checkAlphaEq s!"{label}/unionL" (simplifyValueAlgebra eUnionL) eUnionL
      checkAlphaEq s!"{label}/rule6" (simplifyValueAlgebra eR6) eR6
      checkAlphaEq s!"{label}/valueContains" (simplifyValueAlgebra eVC) eVC

    -- Negative well-formed Value is rejected by ValueContains self rule
    let negVC := Expr.Let [(x, valLit validValNeg, false)] (valContains (.Var x) (.Var x))
    checkAlphaEq "negative value rejected by valueContains" (simplifyValueAlgebra negVC) negVC

    -- Unverified lambda Var is rejected by all Value rules
    let lamScale0 := Expr.Lam x (scaleVal (intLit 0) (.Var x))
    let lamScale1 := Expr.Lam x (scaleVal (intLit 1) (.Var x))
    let lamUnionR := Expr.Lam x (unionVal (.Var x) (valLit []))
    let lamUnionL := Expr.Lam x (unionVal (valLit []) (.Var x))
    let lamR6 := Expr.Lam x (lookupCoin (bsLit [1]) (bsLit [10])
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0) (.Var x)))
    let lamVC := Expr.Lam x (valContains (.Var x) (.Var x))
    let diffVC := Expr.Let [(x, valLit validVal1, false), (y, valLit validVal1, false)]
      (valContains (.Var x) (.Var y))

    -- Non-saturated builtins / ill-typed Force
    let partialScale := Expr.Lam x (scaleVal (intLit 1) (.App (.Builtin .ScaleValue) (intLit 2)))
    let forcedUnVal := Expr.Lam d (scaleVal (intLit 1) (.App (.Force (.Builtin .UnValueData)) (.Var d)))
    let wrongAnnotScale0 := scaleVal (intLit 0) (.Lit (.Value [], .AtomicType .TypeInteger))

    -- Non-matching keys or non-zero amount in Rule 6
    let r6DiffKey := lookupCoin (bsLit [1]) (bsLit [10])
      (insertCoin (bsLit [1]) (bsLit [20]) (intLit 0) (valLit validVal1))
    let r6NonZero := lookupCoin (bsLit [1]) (bsLit [10])
      (insertCoin (bsLit [1]) (bsLit [10]) (intLit 5) (valLit validVal1))

    -- Non-ByteString keys in Rules 4 and 5
    let r4UnknownKey := Expr.Lam a (lookupCoin (.Var a) (bsLit [1]) (valLit []))
    let r5UnknownKey := Expr.Lam a (insertCoin (.Var a) (bsLit [1]) (intLit 0) (valLit []))

    for (label, expr) in [
        ("lam scale0", lamScale0),
        ("lam scale1", lamScale1),
        ("lam unionR", lamUnionR),
        ("lam unionL", lamUnionL),
        ("lam rule6", lamR6),
        ("lam valueContains", lamVC),
        ("diff var valueContains", diffVC),
        ("partial ScaleValue", partialScale),
        ("forced UnValueData", forcedUnVal),
        ("wrong annot ScaleValue 0", wrongAnnotScale0),
        ("rule6 diff key", r6DiffKey),
        ("rule6 non-zero amount", r6NonZero),
        ("rule4 unknown key", r4UnknownKey),
        ("rule5 unknown key", r5UnknownKey) ] do
      checkAlphaEq label (simplifyValueAlgebra expr) expr

  test "hygiene_shadowing_fix_and_idempotency" do
    -- Shadowed binders: inner x shadows outer Value with an Int, must not apply Value rules!
    let shadowed := Expr.Let [(x, valLit validVal1, false)]
      (.Lam x (valContains (.Var x) (.Var x)))
    checkAlphaEq "shadowed lam var not simplified" (simplifyValueAlgebra shadowed) shadowed

    let shadowedLet := Expr.Let [(x, valLit validVal1, false), (x, intLit 5, false)]
      (scaleVal (intLit 1) (.Var x))
    checkAlphaEq "shadowed let var not simplified" (simplifyValueAlgebra shadowedLet) shadowedLet

    -- Fix with mandatory outer Lam preserved and body simplified
    let fixExpr := Expr.Fix f (.Lam d
      (unionVal (unValData (.Var d)) (valLit [])))
    let expectedFix := Expr.Fix f (.Lam d (unValData (.Var d)))
    checkAlphaEq "fix outer lam preserved" (simplifyValueAlgebra fixExpr) expectedFix

    -- Idempotency across complex nested expression
    let complex := Expr.Lam d (Expr.Let [(x, valLit validVal1, false)]
      (.Constr 0
        [ scaleVal (intLit 0) (unValData (.Var d))
        , scaleVal (intLit 1) (unionVal (unValData (.Var d)) (valLit []))
        , lookupCoin (bsLit [1]) (bsLit [10]) (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0) (.Var x))
        , valContains (.Var x) (.Var x) ]))
    let once := simplifyValueAlgebra complex
    let twice := simplifyValueAlgebra once
    checkAlphaEq "idempotent alphaEq" twice once
    checkEq "idempotent structural" (twice == once) true

  test "traced_observation_and_eval_equivalence" do
    -- CEK traced observation for Value builtins (including traces & failures)
    let cekCases : List (String × Expr) :=
      [ ("scale 0 traced value",
          scaleVal (intLit 0) (traced "v-eval" (valLit validVal1)))
      , ("scale 0 error value",
          scaleVal (intLit 0) (traced "before-err" .Error))
      , ("scale 0 unValueData failing",
          scaleVal (intLit 0) (unValData (dataLit (.I 42))))
      , ("scale 1 traced unValueData",
          scaleVal (intLit 1) (traced "s1" (unValData (dataLit validValData1))))
      , ("union empty right traced",
          unionVal (traced "u-r" (unValData (dataLit validValData1))) (valLit []))
      , ("union empty left traced",
          unionVal (valLit []) (traced "u-l" (unValData (dataLit validValData1))))
      , ("lookupCoin empty traced c and t",
          lookupCoin (traced "c" (bsLit [1])) (traced "t" (bsLit [2])) (valLit []))
      , ("lookupCoin empty error in c",
          lookupCoin (traced "c-err" .Error) (traced "t-unreached" (bsLit [2])) (valLit []))
      , ("insertCoin 0 empty traced c and t",
          insertCoin (traced "ic" (bsLit [1])) (traced "it" (bsLit [2])) (intLit 0) (valLit []))
      , ("rule 6 traced v",
          lookupCoin (bsLit [1]) (bsLit [10])
            (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0)
              (traced "inner-v" (unValData (dataLit validValData1)))))
      , ("rule 6 failing v",
          lookupCoin (bsLit [1]) (bsLit [10])
            (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0)
              (unValData (dataLit (.I 99)))))
      , ("rule 7 valueContains self",
          Expr.Let [(x, valLit validVal1, false)] (valContains (.Var x) (.Var x)))
      , ("insertCoin error in c",
          insertCoin (traced "c-err" .Error) (bsLit [2]) (intLit 0) (valLit [])) ]

    for (label, expr) in cekCases do
      checkTrace label expr

    -- Open lambda tests over Data inputs (valid Map, empty Map, negative amount Map, invalid Data)
    let openDataFn := Expr.Lam d
      (Expr.Let [(x, unValData (.Var d), false)]
        (.Constr 0
          [ scaleVal (intLit 0) (.Var x)
          , scaleVal (intLit 1) (.Var x)
          , unionVal (.Var x) (valLit [])
          , unionVal (valLit []) (.Var x)
          , lookupCoin (bsLit [1]) (bsLit [10])
              (insertCoin (bsLit [1]) (bsLit [10]) (intLit 0) (.Var x)) ]))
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

end Test.MIR.Opt.ValueAlgebra
