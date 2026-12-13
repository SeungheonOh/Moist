import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.TextAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.TextAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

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

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  let optimized := textAlgebra original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

def tests : TestTree := suite "text-algebra" do
  test "positive_string_identities_and_self_eq" do
    -- appendString "" x -> x (via alias and DecodeUtf8)
    let leftAlias := Expr.Let
      [(x, strLit "hello", false)]
      (binApp .AppendString (strLit "") (.Var x))
    checkAlphaEq "appendString empty left alias"
      (textAlgebra leftAlias)
      (.Let [(x, strLit "hello", false)] (.Var x))

    let rightDecode := Expr.Lam y
      (Expr.Let
        [(x, .App (.Builtin .DecodeUtf8) (.Var y), false)]
        (binApp .AppendString (.Var x) (strLit "")))
    checkAlphaEq "appendString empty right decodeUtf8"
      (textAlgebra rightDecode)
      (.Lam y (.Let [(x, .App (.Builtin .DecodeUtf8) (.Var y), false)] (.Var x)))

    -- equalsString x x -> true on knownString var
    let eqStr := Expr.Let
      [(x, binApp .AppendString (strLit "a") (strLit "b"), false)]
      (binApp .EqualsString (.Var x) (.Var x))
    checkAlphaEq "equalsString self"
      (textAlgebra eqStr)
      (.Let [(x, binApp .AppendString (strLit "a") (strLit "b"), false)] (boolLit true))

    -- Case where all branches are knownString
    let caseStr := Expr.Lam c
      (Expr.Let
        [(x, .Case (.Var c) [strLit "no", strLit "yes"], false)]
        (binApp .AppendString (strLit "") (.Var x)))
    checkAlphaEq "appendString empty left on Case knownString"
      (textAlgebra caseStr)
      (.Lam c (.Let [(x, .Case (.Var c) [strLit "no", strLit "yes"], false)] (.Var x)))

  test "positive_bytestring_identities_and_comparisons" do
    -- bounded literal & alias
    let bsLeft := Expr.Let
      [(x, bsLit [1, 2, 3], false)]
      (binApp .AppendByteString (bsLit []) (.Var x))
    checkAlphaEq "appendByteString empty left alias"
      (textAlgebra bsLeft)
      (.Let [(x, bsLit [1, 2, 3], false)] (.Var x))

    -- encodeUtf8 of bounded String literal / alias
    let encRight := Expr.Let
      [(a, strLit "cardano", false),
       (x, .App (.Builtin .EncodeUtf8) (.Var a), false)]
      (binApp .AppendByteString (.Var x) (bsLit []))
    checkAlphaEq "appendByteString empty right encodeUtf8"
      (textAlgebra encRight)
      (.Let [(a, strLit "cardano", false),
             (x, .App (.Builtin .EncodeUtf8) (.Var a), false)] (.Var x))

    -- replicateByte & sliceByteString
    let repEq := Expr.Lam n
      (Expr.Let
        [(x, binApp .ReplicateByte (.Var n) (intLit 65), false)]
        (binApp .EqualsByteString (.Var x) (.Var x)))
    checkAlphaEq "equalsByteString self on replicateByte"
      (textAlgebra repEq)
      (.Lam n (.Let [(x, binApp .ReplicateByte (.Var n) (intLit 65), false)] (boolLit true)))

    let sliceLt := Expr.Lam d
      (Expr.Let
        [(x, .App (.App (.App (.Builtin .SliceByteString) (intLit 0)) (intLit 4))
               (.App (.Builtin .UnBData) (.Var d)), false)]
        (binApp .LessThanByteString (.Var x) (.Var x)))
    checkAlphaEq "lessThanByteString self on sliceByteString"
      (textAlgebra sliceLt)
      (.Lam d
        (.Let [(x, .App (.App (.App (.Builtin .SliceByteString) (intLit 0)) (intLit 4))
                     (.App (.Builtin .UnBData) (.Var d)), false)]
          (boolLit false)))

    let litLe := Expr.Let
      [(x, bsLit [0xaa, 0xbb], false)]
      (binApp .LessThanEqualsByteString (.Var x) (.Var x))
    checkAlphaEq "lessThanEqualsByteString self on bounded literal"
      (textAlgebra litLe)
      (.Let [(x, bsLit [0xaa, 0xbb], false)] (boolLit true))

    -- Fix/Lam preservation
    let fixExpr := Expr.Fix f (.Lam d
      (.Let [(x, bsLit [7], false)] (binApp .AppendByteString (bsLit []) (.Var x))))
    checkAlphaEq "Fix/Lam preserved"
      (textAlgebra fixExpr)
      (.Fix f (.Lam d (.Let [(x, bsLit [7], false)] (.Var x))))

  test "negative_unbdata_not_bounded_under_variant_e" do
    let unbRhs := Expr.App (.Builtin .UnBData) (.Var d)
    check "unBData is knownByteString" (knownByteString 64 [(x, unbRhs)] (.Var x))
    check "unBData is NOT boundedByteString" (!boundedByteString 64 [(x, unbRhs)] (.Var x))

    let unbLeft := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .AppendByteString (bsLit []) (.Var x)))
    let unbRight := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .AppendByteString (.Var x) (bsLit [])))
    let unbEq := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .EqualsByteString (.Var x) (.Var x)))
    let unbLt := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .LessThanByteString (.Var x) (.Var x)))
    let unbLe := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .LessThanEqualsByteString (.Var x) (.Var x)))
    for (label, expr) in [("unBData append left", unbLeft), ("unBData append right", unbRight),
        ("unBData eq", unbEq), ("unBData lt", unbLt), ("unBData le", unbLe)] do
      checkAlphaEq label (textAlgebra expr) expr

  test "negative_oversized_bytestring_and_multibyte_utf8" do
    -- ByteString > 65536 bytes
    let hugeBs := bsLit (List.replicate 65537 0x41)
    check "huge bs is knownByteString" (knownByteString 64 [] hugeBs)
    check "huge bs is NOT boundedByteString" (!boundedByteString 64 [] hugeBs)
    let hugeAppend := binApp .AppendByteString (bsLit []) hugeBs
    let hugeVarEq := Expr.Let [(x, hugeBs, false)] (binApp .EqualsByteString (.Var x) (.Var x))
    checkAlphaEq "huge bs append unchanged" (textAlgebra hugeAppend) hugeAppend
    checkAlphaEq "huge bs eq unchanged" (textAlgebra hugeVarEq) hugeVarEq

    -- Boundary: exactly 65536 bytes IS bounded
    let maxBs := bsLit (List.replicate 65536 0x41)
    check "65536-byte bs IS boundedByteString" (boundedByteString 64 [] maxBs)

    -- String whose character length <= 65536 (20000 chars) but utf8ByteSize = 80000 > 65536
    let fourByteChar := Char.ofNat 0x1F600
    let longUtf8 := String.mk (List.replicate 20000 fourByteChar)
    check "longUtf8 length <= 65536" (longUtf8.length == 20000)
    check "longUtf8 utf8ByteSize > 65536" (longUtf8.utf8ByteSize > 65536)
    let encLong := Expr.App (.Builtin .EncodeUtf8) (strLit longUtf8)
    check "encodeUtf8 of >65536 UTF-8 bytes is NOT boundedByteString"
      (!boundedByteString 64 [] encLong)
    let encLongExpr := Expr.Let [(x, encLong, false)]
      (binApp .AppendByteString (bsLit []) (.Var x))
    checkAlphaEq "encodeUtf8 >65536 bytes unchanged" (textAlgebra encLongExpr) encLongExpr

  test "negative_non_var_non_empty_wrong_type_unknown_and_partial" do
    let nonVarStr := Expr.Lam f (Expr.Lam x
      (binApp .EqualsString (.App (.Var f) (.Var x)) (.App (.Var f) (.Var x))))
    let nonVarBs := Expr.Lam f (Expr.Lam x
      (binApp .EqualsByteString (.App (.Var f) (.Var x)) (.App (.Var f) (.Var x))))
    let nonVarLt := Expr.Lam f (Expr.Lam x
      (binApp .LessThanByteString (.App (.Var f) (.Var x)) (.App (.Var f) (.Var x))))
    let nonEmptyStr := Expr.Let [(x, strLit "b", false)] (binApp .AppendString (strLit "a") (.Var x))
    let nonEmptyBs := Expr.Let [(x, bsLit [2], false)] (binApp .AppendByteString (bsLit [1]) (.Var x))
    let wrongTypeStr := Expr.Let [(x, strLit "ok", false)]
      (binApp .AppendString (.Lit (.String "", .AtomicType .TypeInteger)) (.Var x))
    let wrongTypeBs := Expr.Let [(x, bsLit [1], false)]
      (binApp .AppendByteString (.Lit (.ByteString ⟨#[]⟩, .AtomicType .TypeString)) (.Var x))
    let unknownStr := Expr.Lam x (binApp .AppendString (strLit "") (.Var x))
    let unknownStrEq := Expr.Lam x (binApp .EqualsString (.Var x) (.Var x))
    let unknownBs := Expr.Lam x (binApp .AppendByteString (bsLit []) (.Var x))
    let unknownBsEq := Expr.Lam x (binApp .EqualsByteString (.Var x) (.Var x))
    let partialStr := Expr.App (.Builtin .AppendString) (strLit "")
    let partialBs := Expr.App (.Builtin .AppendByteString) (bsLit [])
    let impureBadType := binApp .AppendString (strLit "") (traced "boom" (intLit 5))
    for (label, expr) in [
        ("non-var equalsString", nonVarStr),
        ("non-var equalsByteString", nonVarBs),
        ("non-var lessThanByteString", nonVarLt),
        ("non-empty string", nonEmptyStr),
        ("non-empty bytestring", nonEmptyBs),
        ("wrong type empty string", wrongTypeStr),
        ("wrong type empty bytestring", wrongTypeBs),
        ("unknown param appendString", unknownStr),
        ("unknown param equalsString", unknownStrEq),
        ("unknown param appendByteString", unknownBs),
        ("unknown param equalsByteString", unknownBsEq),
        ("partial appendString", partialStr),
        ("partial appendByteString", partialBs),
        ("impure non-string operand", impureBadType)] do
      checkAlphaEq label (textAlgebra expr) expr

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("appendString empty left traced",
          binApp .AppendString (strLit "") (traced "s1" (strLit "abc")))
      , ("appendString empty right traced",
          binApp .AppendString (traced "s2" (strLit "xyz")) (strLit ""))
      , ("appendString empty left error",
          binApp .AppendString (strLit "")
            (binApp .AppendString (traced "before-err" (strLit "a")) .Error))
      , ("equalsString self",
          Expr.Let [(x, binApp .AppendString (traced "mk" (strLit "a")) (strLit "b"), false)]
            (binApp .EqualsString (.Var x) (.Var x)))
      , ("appendByteString empty left encodeUtf8",
          Expr.Let [(a, strLit "hello", false),
                    (x, .App (.Builtin .EncodeUtf8) (.Var a), false)]
            (binApp .AppendByteString (bsLit []) (.Var x)))
      , ("appendByteString empty right replicateByte",
          Expr.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 0x42), false)]
            (binApp .AppendByteString (.Var x) (bsLit [])))
      , ("equals/lt/le bytestring self",
          Expr.Let [(x, bsLit [1, 2, 3], false)]
            (.Constr 0 [binApp .EqualsByteString (.Var x) (.Var x),
                        binApp .LessThanByteString (.Var x) (.Var x),
                        binApp .LessThanEqualsByteString (.Var x) (.Var x)]))
      , ("unBData oversized >65536 fails equivalently",
          Expr.Let [(x, .App (.Builtin .UnBData) (dataLit (.B ⟨Array.replicate 65537 0x41⟩)), false)]
            (binApp .AppendByteString (bsLit []) (.Var x)))
      , ("unBData oversized eq fails equivalently",
          Expr.Let [(x, .App (.Builtin .UnBData) (dataLit (.B ⟨Array.replicate 65537 0x41⟩)), false)]
            (binApp .EqualsByteString (.Var x) (.Var x)))
      , ("non-var traced equalsString preserved",
          Expr.Lam f (binApp .EqualsString (.App (.Var f) (strLit "a")) (.App (.Var f) (strLit "a"))))
      , ("decodeUtf8 encodeUtf8 short lit",
          Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit "hello utf8")))
      , ("decodeUtf8 encodeUtf8 mid multibyte 2000 bytes",
          let s2000 := String.mk (List.replicate 500 (Char.ofNat 0x1F600))
          Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit s2000)))
      , ("decodeUtf8 encodeUtf8 direct case traced",
          Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8)
            (.Case (traced "scrut" (.Constr 0 [])) [strLit "left", strLit "right"])))
      , ("decodeUtf8 encodeUtf8 direct case error",
          Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8)
            (.Case (traced "err-scrut" .Error) [strLit "a"])))
      , ("decodeUtf8 encodeUtf8 oversized >65536 fails equivalently",
          let sHuge := String.mk (List.replicate 65537 'a')
          Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit sHuge)))
      , ("decodeUtf8 encodeUtf8 var alias",
          Expr.Let [(x, strLit "alias", false),
                    (y, .App (.Builtin .EncodeUtf8) (.Var x), false)]
            (.App (.Builtin .DecodeUtf8) (.Var y)))
      , ("decodeUtf8 encodeUtf8 lit alias",
          Expr.Let [(y, .App (.Builtin .EncodeUtf8) (strLit "lit-alias"), false)]
            (.App (.Builtin .DecodeUtf8) (.Var y)))
      , ("decodeUtf8 encodeUtf8 aliased case scrutinee trace once",
          Expr.Let [(y, .App (.Builtin .EncodeUtf8)
                      (.Case (traced "scrut-alias" (.Constr 0 [])) [strLit "ok"]), false)]
            (.App (.Builtin .DecodeUtf8) (.Var y)))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda applied to small, oversized (> 65536), and wrong-type data values
    let openFn := Expr.Lam d
      (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
        (.Constr 0
          [ binApp .AppendByteString (bsLit []) (.Var x)
          , binApp .EqualsByteString (.Var x) (.Var x)
          , binApp .LessThanByteString (.Var x) (.Var x)
          , binApp .LessThanEqualsByteString (.Var x) (.Var x) ]))
    let optOpenFn := textAlgebra openFn
    let origTerm ← requireTerm (lowerExpr openFn)
    let optTerm ← requireTerm (lowerExpr optOpenFn)
    for (arg, idx) in [
        dataLit (.B ⟨#[1, 2, 3]⟩),
        dataLit (.B ⟨#[]⟩),
        dataLit (.B ⟨Array.replicate 65537 0x41⟩),
        dataLit (.I 42)].zipIdx do
      checkEq s!"open unBData fn {idx}/trace"
        (← Soundness.tracedObservation (.App optOpenFn arg))
        (← Soundness.tracedObservation (.App openFn arg))
      let argTerm ← requireTerm (lowerExpr arg)
      checkEq s!"open unBData fn {idx}/native"
        (← observeNative (.Apply optTerm argTerm))
        (← observeNative (.Apply origTerm argTerm))

    -- Open lambda for DecodeUtf8 (EncodeUtf8 ...) on bounded Case vs unknown String param
    let openUtf8Fn := Expr.Lam c
      (.Constr 0
        [ .App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8)
            (.Case (.Var c) [strLit "zero", strLit "one"]))
        , Expr.Let [(x, .Case (.Var c) [strLit "a", strLit "b"], false),
                    (y, .App (.Builtin .EncodeUtf8) (.Var x), false)]
            (.App (.Builtin .DecodeUtf8) (.Var y))
        ])
    let optOpenUtf8Fn := textAlgebra openUtf8Fn
    let origUtf8Term ← requireTerm (lowerExpr openUtf8Fn)
    let optUtf8Term ← requireTerm (lowerExpr optOpenUtf8Fn)
    for (arg, idx) in [.Constr 0 [], .Constr 1 [], .Constr 2 []].zipIdx do
      checkEq s!"open utf8 fn {idx}/trace"
        (← Soundness.tracedObservation (.App optOpenUtf8Fn arg))
        (← Soundness.tracedObservation (.App openUtf8Fn arg))
      let argTerm ← requireTerm (lowerExpr arg)
      checkEq s!"open utf8 fn {idx}/native"
        (← observeNative (.Apply optUtf8Term argTerm))
        (← observeNative (.Apply origUtf8Term argTerm))

  test "decode_encode_utf8_positive" do
    -- Short literal (≤ 1024)
    let shortExpr := Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit "hello"))
    checkAlphaEq "decode(encode short)" (textAlgebra shortExpr) (strLit "hello")

    -- Mid literal (1024 < utf8ByteSize ≤ 65536), multibyte and exact boundary 65536
    let midUtf8 := String.mk (List.replicate 500 (Char.ofNat 0x1F600))
    check "midUtf8 > 1024 and <= 65536" (1024 < midUtf8.utf8ByteSize && midUtf8.utf8ByteSize ≤ 65536)
    let midExpr := Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit midUtf8))
    checkAlphaEq "decode(encode mid multibyte)" (textAlgebra midExpr) (strLit midUtf8)

    let maxStr := String.mk (List.replicate 65536 'a')
    check "maxStr utf8ByteSize == 65536" (maxStr.utf8ByteSize == 65536)
    let maxExpr := Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit maxStr))
    checkAlphaEq "decode(encode boundary 65536)" (textAlgebra maxExpr) (strLit maxStr)

    -- boundedString Var alias (direct and aliased EncodeUtf8)
    let varDirect := Expr.Let [(x, strLit "bound", false)]
      (.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (.Var x)))
    let varDirectExp := Expr.Let [(x, strLit "bound", false)] (.Var x)
    checkAlphaEq "decode(encode var direct)" (textAlgebra varDirect) varDirectExp

    let varAliased := Expr.Let [(x, strLit "bound", false),
                                (y, .App (.Builtin .EncodeUtf8) (.Var x), false)]
      (.App (.Builtin .DecodeUtf8) (.Var y))
    let varAliasedExp := Expr.Let [(x, strLit "bound", false),
                                   (y, .App (.Builtin .EncodeUtf8) (.Var x), false)]
      (.Var x)
    checkAlphaEq "decode(encode var aliased)" (textAlgebra varAliased) varAliasedExp

    let litAliased := Expr.Let [(y, .App (.Builtin .EncodeUtf8) (strLit midUtf8), false)]
      (.App (.Builtin .DecodeUtf8) (.Var y))
    let litAliasedExp := Expr.Let [(y, .App (.Builtin .EncodeUtf8) (strLit midUtf8), false)]
      (strLit midUtf8)
    checkAlphaEq "decode(encode lit aliased)" (textAlgebra litAliased) litAliasedExp

    let encFnAliased := Expr.Let [(f, .Builtin .EncodeUtf8, false), (x, strLit "fn", false)]
      (.App (.Builtin .DecodeUtf8) (.App (.Var f) (.Var x)))
    let encFnAliasedExp := Expr.Let [(f, .Builtin .EncodeUtf8, false), (x, strLit "fn", false)]
      (.Var x)
    checkAlphaEq "decode(encFn var)" (textAlgebra encFnAliased) encFnAliasedExp

    -- boundedString Case form (direct) and Case-bound Var alias
    let caseDirect := Expr.Lam c
      (.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8)
        (.Case (.Var c) [strLit "a", strLit "b"])))
    let caseDirectExp := Expr.Lam c (.Case (.Var c) [strLit "a", strLit "b"])
    checkAlphaEq "decode(encode case direct)" (textAlgebra caseDirect) caseDirectExp

    let caseVarAlias := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [strLit "a", strLit "b"], false),
                 (y, .App (.Builtin .EncodeUtf8) (.Var x), false)]
        (.App (.Builtin .DecodeUtf8) (.Var y)))
    let caseVarAliasExp := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [strLit "a", strLit "b"], false),
                 (y, .App (.Builtin .EncodeUtf8) (.Var x), false)]
        (.Var x))
    checkAlphaEq "decode(encode case var alias)" (textAlgebra caseVarAlias) caseVarAliasExp

  test "decode_encode_utf8_negative" do
    -- > 65536 UTF-8 bytes under Variant E (multibyte 80000 and ASCII 65537)
    let hugeUtf8 := String.mk (List.replicate 20000 (Char.ofNat 0x1F600))
    check "hugeUtf8 > 65536" (hugeUtf8.utf8ByteSize > 65536)
    let hugeUtf8Expr := Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit hugeUtf8))
    checkAlphaEq "decode(encode >65536 multibyte) unchanged" (textAlgebra hugeUtf8Expr) hugeUtf8Expr

    let hugeAscii := String.mk (List.replicate 65537 'a')
    let hugeAsciiExpr := Expr.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (strLit hugeAscii))
    checkAlphaEq "decode(encode 65537) unchanged" (textAlgebra hugeAsciiExpr) hugeAsciiExpr

    let hugeAliased := Expr.Let [(x, strLit hugeAscii, false),
                                 (y, .App (.Builtin .EncodeUtf8) (.Var x), false)]
      (.App (.Builtin .DecodeUtf8) (.Var y))
    checkAlphaEq "decode(encode 65537 aliased) unchanged" (textAlgebra hugeAliased) hugeAliased

    -- Unknown Var String parameter
    let unknownParam := Expr.Lam x (.App (.Builtin .DecodeUtf8) (.App (.Builtin .EncodeUtf8) (.Var x)))
    checkAlphaEq "unknown string param unchanged" (textAlgebra unknownParam) unknownParam

    -- Non-EncodeUtf8 bytestring sources (UnBData, ReplicateByte, raw ByteString literal)
    let unbDecode := Expr.Lam d (Expr.Let [(x, .App (.Builtin .UnBData) (.Var d), false)]
      (.App (.Builtin .DecodeUtf8) (.Var x)))
    checkAlphaEq "decode(unBData) unchanged" (textAlgebra unbDecode) unbDecode

    let repDecode := Expr.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 0x41), false)]
      (.App (.Builtin .DecodeUtf8) (.Var x))
    checkAlphaEq "decode(replicateByte) unchanged" (textAlgebra repDecode) repDecode

    let rawBsDecode := Expr.App (.Builtin .DecodeUtf8) (bsLit [0xff, 0xfe])
    checkAlphaEq "decode(raw invalid bs) unchanged" (textAlgebra rawBsDecode) rawBsDecode

    -- Aliased EncodeUtf8 of tracing Case must NOT duplicate Case scrutinee
    let aliasedTracingCase := Expr.Let
      [(y, .App (.Builtin .EncodeUtf8) (.Case (traced "t" (.Constr 0 [])) [strLit "a", strLit "b"]), false)]
      (.App (.Builtin .DecodeUtf8) (.Var y))
    checkAlphaEq "aliased tracing Case unchanged" (textAlgebra aliasedTracingCase) aliasedTracingCase

end Test.MIR.Opt.TextAlgebra
