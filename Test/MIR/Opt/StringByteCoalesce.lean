import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.StringByteCoalesce
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.StringByteCoalesce

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.StringByteCoalesce
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def bsRepLit (count : Nat) (byte : UInt8) : Expr :=
  .Lit (.ByteString ⟨Array.replicate count byte⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def app1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin b) a1

private def binApp (b : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin b) left) right

private def sliceApp (start len bs : Expr) : Expr :=
  .App (.App (.App (.Builtin .SliceByteString) start) len) bs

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
  let optimized := simplifyStringByteCoalesce original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  checkTrace label original
  let optimized := simplifyStringByteCoalesce original
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyStringByteCoalesce fn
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

def tests : TestTree := suite "string-byte-coalesce" do
  test "positive_rule1_appendByteString_left_assoc" do
    -- Literal x + Var alias
    let r1Alias := Expr.Let
      [(x, bsLit [5, 6], false)]
      (binApp .AppendByteString (bsLit [1, 2]) (binApp .AppendByteString (bsLit [3, 4]) (.Var x)))
    checkAlphaEq "rule1 alias"
      (simplifyStringByteCoalesce r1Alias)
      (.Let [(x, bsLit [5, 6], false)] (binApp .AppendByteString (bsLit [1, 2, 3, 4]) (.Var x)))

    -- ReplicateByte x (maxByteStringSize = some 4)
    let r1Rep := Expr.Lam n
      (Expr.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 0x41), false)]
        (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit [2]) (.Var x))))
    checkAlphaEq "rule1 replicateByte"
      (simplifyStringByteCoalesce r1Rep)
      (.Lam n (.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 0x41), false)]
        (binApp .AppendByteString (bsLit [1, 2]) (.Var x))))

    -- SliceByteString with bounded literal len
    let r1Slice := Expr.Lam d
      (Expr.Let [(x, sliceApp (intLit 0) (intLit 8) (app1 .UnBData (.Var d)), false)]
        (binApp .AppendByteString (bsLit [0xaa]) (binApp .AppendByteString (bsLit [0xbb]) (.Var x))))
    checkAlphaEq "rule1 sliceByteString lit len"
      (simplifyStringByteCoalesce r1Slice)
      (.Lam d (.Let [(x, sliceApp (intLit 0) (intLit 8) (app1 .UnBData (.Var d)), false)]
        (binApp .AppendByteString (bsLit [0xaa, 0xbb]) (.Var x))))

    -- ConsByteString + AppendByteString inside maxByteStringSize
    let r1Cons := Expr.Let
      [(x, binApp .ConsByteString (intLit 9) (bsLit [10, 11]), false)]
      (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit [2, 3]) (.Var x)))
    checkAlphaEq "rule1 consByteString"
      (simplifyStringByteCoalesce r1Cons)
      (.Let [(x, binApp .ConsByteString (intLit 9) (bsLit [10, 11]), false)]
        (binApp .AppendByteString (bsLit [1, 2, 3]) (.Var x)))

    -- Case with bounded arms
    let r1Case := Expr.Lam c
      (binApp .AppendByteString (bsLit [1])
        (binApp .AppendByteString (bsLit [2]) (.Case (.Var c) [bsLit [3], bsLit [4, 5]])))
    checkAlphaEq "rule1 case"
      (simplifyStringByteCoalesce r1Case)
      (.Lam c (binApp .AppendByteString (bsLit [1, 2]) (.Case (.Var c) [bsLit [3], bsLit [4, 5]])))

    -- Empty middle literal b2 = #"" allows coalescing even with 65536-byte x or EncodeUtf8 x
    let r1EmptyB2Huge := Expr.Let
      [(x, bsRepLit 65536 0x41, false)]
      (binApp .AppendByteString (bsLit [1, 2]) (binApp .AppendByteString (bsLit []) (.Var x)))
    checkAlphaEq "rule1 empty b2 on 65536-byte x"
      (simplifyStringByteCoalesce r1EmptyB2Huge)
      (.Let [(x, bsRepLit 65536 0x41, false)] (binApp .AppendByteString (bsLit [1, 2]) (.Var x)))

    let r1EmptyB2Enc := Expr.Let
      [(a, strLit "ok", false), (x, app1 .EncodeUtf8 (.Var a), false)]
      (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit []) (.Var x)))
    checkAlphaEq "rule1 empty b2 on encodeUtf8 x"
      (simplifyStringByteCoalesce r1EmptyB2Enc)
      (.Let [(a, strLit "ok", false), (x, app1 .EncodeUtf8 (.Var a), false)]
        (binApp .AppendByteString (bsLit [1]) (.Var x)))

    -- Multi-step bottom-up coalescing
    let r1Chain := Expr.Let
      [(x, bsLit [9], false)]
      (binApp .AppendByteString (bsLit [1])
        (binApp .AppendByteString (bsLit [2])
          (binApp .AppendByteString (bsLit [3, 4]) (.Var x))))
    checkAlphaEq "rule1 chain"
      (simplifyStringByteCoalesce r1Chain)
      (.Let [(x, bsLit [9], false)] (binApp .AppendByteString (bsLit [1, 2, 3, 4]) (.Var x)))

  test "positive_rule2_appendByteString_right_assoc" do
    let r2Alias := Expr.Let
      [(x, bsLit [1, 2], false)]
      (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [3, 4])) (bsLit [5, 6]))
    checkAlphaEq "rule2 alias"
      (simplifyStringByteCoalesce r2Alias)
      (.Let [(x, bsLit [1, 2], false)] (binApp .AppendByteString (.Var x) (bsLit [3, 4, 5, 6])))

    let r2Rep := Expr.Lam n
      (Expr.Let [(x, binApp .ReplicateByte (intLit 3) (intLit 0x20), false)]
        (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [1])) (bsLit [2])))
    checkAlphaEq "rule2 replicateByte"
      (simplifyStringByteCoalesce r2Rep)
      (.Lam n (.Let [(x, binApp .ReplicateByte (intLit 3) (intLit 0x20), false)]
        (binApp .AppendByteString (.Var x) (bsLit [1, 2]))))

    -- Empty b1 = #"" on 65536-byte x
    let r2EmptyB1Huge := Expr.Let
      [(x, bsRepLit 65536 0x42, false)]
      (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [])) (bsLit [7, 8]))
    checkAlphaEq "rule2 empty b1 on 65536-byte x"
      (simplifyStringByteCoalesce r2EmptyB1Huge)
      (.Let [(x, bsRepLit 65536 0x42, false)] (binApp .AppendByteString (.Var x) (bsLit [7, 8])))

    -- Multi-step right-associative chain
    let r2Chain := Expr.Let
      [(x, bsLit [0], false)]
      (binApp .AppendByteString
        (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [1])) (bsLit [2]))
        (bsLit [3, 4]))
    checkAlphaEq "rule2 chain"
      (simplifyStringByteCoalesce r2Chain)
      (.Let [(x, bsLit [0], false)] (binApp .AppendByteString (.Var x) (bsLit [1, 2, 3, 4])))

  test "positive_rules3_4_appendString" do
    -- Rule 3 on Var alias, DecodeUtf8, Case, and exact 1024-byte coalesced string
    let r3Alias := Expr.Let
      [(x, strLit "!", false)]
      (binApp .AppendString (strLit "hello ") (binApp .AppendString (strLit "world") (.Var x)))
    checkAlphaEq "rule3 alias"
      (simplifyStringByteCoalesce r3Alias)
      (.Let [(x, strLit "!", false)] (binApp .AppendString (strLit "hello world") (.Var x)))

    let r3Dec := Expr.Lam y
      (Expr.Let [(x, app1 .DecodeUtf8 (.Var y), false)]
        (binApp .AppendString (strLit "p:") (binApp .AppendString (strLit "q:") (.Var x))))
    checkAlphaEq "rule3 decodeUtf8"
      (simplifyStringByteCoalesce r3Dec)
      (.Lam y (.Let [(x, app1 .DecodeUtf8 (.Var y), false)]
        (binApp .AppendString (strLit "p:q:") (.Var x))))

    let s512 := String.mk (List.replicate 512 'a')
    let r3Boundary := Expr.Let
      [(x, strLit "end", false)]
      (binApp .AppendString (strLit s512) (binApp .AppendString (strLit s512) (.Var x)))
    checkAlphaEq "rule3 1024-byte boundary"
      (simplifyStringByteCoalesce r3Boundary)
      (.Let [(x, strLit "end", false)] (binApp .AppendString (strLit (s512 ++ s512)) (.Var x)))

    -- Rule 4 on Var alias and Case
    let r4Case := Expr.Lam c
      (binApp .AppendString
        (binApp .AppendString (.Case (.Var c) [strLit "A", strLit "B"]) (strLit "-1"))
        (strLit "-2"))
    checkAlphaEq "rule4 case"
      (simplifyStringByteCoalesce r4Case)
      (.Lam c (binApp .AppendString (.Case (.Var c) [strLit "A", strLit "B"]) (strLit "-1-2")))

  test "positive_rule5_cons_appendByteString" do
    let r5Basic := Expr.Let
      [(x, bsLit [3, 4], false)]
      (binApp .ConsByteString (intLit 0xff) (binApp .AppendByteString (bsLit [1, 2]) (.Var x)))
    checkAlphaEq "rule5 basic"
      (simplifyStringByteCoalesce r5Basic)
      (.Let [(x, bsLit [3, 4], false)] (binApp .AppendByteString (bsLit [0xff, 1, 2]) (.Var x)))

    -- Empty b allows 65536-byte x
    let r5EmptyB := Expr.Let
      [(x, bsRepLit 65536 0x41, false)]
      (binApp .ConsByteString (intLit 0) (binApp .AppendByteString (bsLit []) (.Var x)))
    checkAlphaEq "rule5 empty b on 65536-byte x"
      (simplifyStringByteCoalesce r5EmptyB)
      (.Let [(x, bsRepLit 65536 0x41, false)] (binApp .AppendByteString (bsLit [0]) (.Var x)))

    -- Composition: AppendByteString b0 (ConsByteString w (AppendByteString b1 x)) -> AppendByteString (b0 ++ [w] ++ b1) x
    let r5Compose := Expr.Let
      [(x, bsLit [9], false)]
      (binApp .AppendByteString (bsLit [1, 2])
        (binApp .ConsByteString (intLit 3) (binApp .AppendByteString (bsLit [4, 5]) (.Var x))))
    checkAlphaEq "rule5 composes with rule1"
      (simplifyStringByteCoalesce r5Compose)
      (.Let [(x, bsLit [9], false)] (binApp .AppendByteString (bsLit [1, 2, 3, 4, 5]) (.Var x)))

  test "positive_rule6_encodeUtf8_coalesce" do
    let r6Lit := binApp .AppendByteString
      (app1 .EncodeUtf8 (strLit "hello "))
      (app1 .EncodeUtf8 (strLit "world"))
    checkAlphaEq "rule6 literals"
      (simplifyStringByteCoalesce r6Lit)
      (app1 .EncodeUtf8 (binApp .AppendString (strLit "hello ") (strLit "world")))

    let r6Aliases := Expr.Lam c
      (Expr.Let [(a, strLit "left", false),
                 (b, .Case (.Var c) [strLit "r0", strLit "r1"], false),
                 (f, .Builtin .EncodeUtf8, false)]
        (binApp .AppendByteString (.App (.Var f) (.Var a)) (app1 .EncodeUtf8 (.Var b))))
    checkAlphaEq "rule6 aliases and Case"
      (simplifyStringByteCoalesce r6Aliases)
      (.Lam c (.Let [(a, strLit "left", false),
                     (b, .Case (.Var c) [strLit "r0", strLit "r1"], false),
                     (f, .Builtin .EncodeUtf8, false)]
        (app1 .EncodeUtf8 (binApp .AppendString (.Var a) (.Var b)))))

    -- Two 40000-byte strings: each <= 65536, sum 80000 > 65536 (valid in both C and E)
    let s40k := String.mk (List.replicate 40000 'x')
    let r6SumGt65536 := binApp .AppendByteString
      (app1 .EncodeUtf8 (strLit s40k))
      (app1 .EncodeUtf8 (strLit s40k))
    checkAlphaEq "rule6 40k+40k"
      (simplifyStringByteCoalesce r6SumGt65536)
      (app1 .EncodeUtf8 (binApp .AppendString (strLit s40k) (strLit s40k)))

  test "negative_variant_e_size_bounds_65536" do
    -- 65536-byte x in Rules 1, 2, 5 with non-empty inner literal MUST NOT fire
    let huge65536 := bsRepLit 65536 0x41
    let negR1 := Expr.Let [(x, huge65536, false)]
      (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit [2]) (.Var x)))
    let negR2 := Expr.Let [(x, huge65536, false)]
      (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [1])) (bsLit [2]))
    let negR5 := Expr.Let [(x, huge65536, false)]
      (binApp .ConsByteString (intLit 65) (binApp .AppendByteString (bsLit [1]) (.Var x)))

    -- 65535-byte x where total > 65536 MUST NOT fire
    let almost65535 := bsRepLit 65535 0x41
    let negR1_65535 := Expr.Let [(x, almost65535, false)]
      (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit [2]) (.Var x)))
    let negR2_65535 := Expr.Let [(x, almost65535, false)]
      (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [1])) (bsLit [2]))
    let negR5_65535 := Expr.Let [(x, almost65535, false)]
      (binApp .ConsByteString (intLit 65) (binApp .AppendByteString (bsLit [1]) (.Var x)))

    -- > 65536-byte string in Rule 6 MUST NOT fire
    let hugeStr65537 := strLit (String.mk (List.replicate 65537 'a'))
    let hugeUtf8 := strLit (String.mk (List.replicate 20000 (Char.ofNat 0x1F600)))
    let negR6_ascii := binApp .AppendByteString (app1 .EncodeUtf8 hugeStr65537) (app1 .EncodeUtf8 (strLit "a"))
    let negR6_utf8 := binApp .AppendByteString (app1 .EncodeUtf8 (strLit "a")) (app1 .EncodeUtf8 hugeUtf8)

    for (label, expr) in [
        ("65536 rule1", negR1), ("65536 rule2", negR2), ("65536 rule5", negR5),
        ("65535+2 rule1", negR1_65535), ("65535+2 rule2", negR2_65535), ("65535+2 rule5", negR5_65535),
        ("65537 rule6 ascii", negR6_ascii), ("80000 rule6 multibyte", negR6_utf8)] do
      checkAlphaEq label (simplifyStringByteCoalesce expr) expr
      checkTraceAndNative label expr

  test "negative_coalesced_size_gt_1024_and_bad_word8" do
    let b512 := bsRepLit 512 0x11
    let b513 := bsRepLit 513 0x22
    let b1024 := bsRepLit 1024 0x33
    let s512 := strLit (String.mk (List.replicate 512 'a'))
    let s513 := strLit (String.mk (List.replicate 513 'b'))
    let sMb300 := strLit (String.mk (List.replicate 300 (Char.ofNat 0x1F600))) -- 1200 UTF-8 bytes

    let r1Gt1024 := Expr.Let [(x, bsLit [1], false)]
      (binApp .AppendByteString b512 (binApp .AppendByteString b513 (.Var x)))
    let r2Gt1024 := Expr.Let [(x, bsLit [1], false)]
      (binApp .AppendByteString (binApp .AppendByteString (.Var x) b512) b513)
    let r3Gt1024 := Expr.Let [(x, strLit "z", false)]
      (binApp .AppendString s512 (binApp .AppendString s513 (.Var x)))
    let r4Gt1024 := Expr.Let [(x, strLit "z", false)]
      (binApp .AppendString (binApp .AppendString (.Var x) sMb300) (strLit "a"))
    let r5Gt1024 := Expr.Let [(x, bsLit [1], false)]
      (binApp .ConsByteString (intLit 65) (binApp .AppendByteString b1024 (.Var x)))
    let r5BadWordNeg := Expr.Let [(x, bsLit [1], false)]
      (binApp .ConsByteString (intLit (-1)) (binApp .AppendByteString (bsLit [2]) (.Var x)))
    let r5BadWord256 := Expr.Let [(x, bsLit [1], false)]
      (binApp .ConsByteString (intLit 256) (binApp .AppendByteString (bsLit [2]) (.Var x)))

    for (label, expr) in [
        ("rule1 >1024", r1Gt1024), ("rule2 >1024", r2Gt1024),
        ("rule3 >1024", r3Gt1024), ("rule4 >1024 multibyte", r4Gt1024),
        ("rule5 >1024", r5Gt1024), ("rule5 word8 -1", r5BadWordNeg), ("rule5 word8 256", r5BadWord256)] do
      checkAlphaEq label (simplifyStringByteCoalesce expr) expr

  test "negative_unbdata_decodeutf8_impure_and_unknown" do
    -- UnBData is NOT boundedByteString (even with empty b2/b1/b)
    let unb := app1 .UnBData (.Var d)
    let unbR1 := Expr.Lam d (Expr.Let [(x, unb, false)]
      (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit []) (.Var x))))
    let unbR2 := Expr.Lam d (Expr.Let [(x, unb, false)]
      (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [])) (bsLit [2])))
    let unbR5 := Expr.Lam d (Expr.Let [(x, unb, false)]
      (binApp .ConsByteString (intLit 65) (binApp .AppendByteString (bsLit []) (.Var x))))

    -- DecodeUtf8 is NOT boundedByteString in Rules 1/2/5 and NOT boundedString in Rule 6
    let dec := app1 .DecodeUtf8 (.Var y)
    let decR1 := Expr.Lam y (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit []) dec))
    let decR6 := Expr.Lam y (binApp .AppendByteString (app1 .EncodeUtf8 dec) (app1 .EncodeUtf8 (strLit "a")))

    -- Impure / tracing operands directly
    let trR1 := binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit []) (traced "t1" (bsLit [2])))
    let trR2 := binApp .AppendByteString (binApp .AppendByteString (traced "t2" (bsLit [1])) (bsLit [])) (bsLit [2])
    let trR3 := binApp .AppendString (strLit "a") (binApp .AppendString (strLit "b") (traced "t3" (strLit "c")))
    let trR4 := binApp .AppendString (binApp .AppendString (traced "t4" (strLit "a")) (strLit "b")) (strLit "c")
    let trR5 := binApp .ConsByteString (intLit 65) (binApp .AppendByteString (bsLit []) (traced "t5" (bsLit [1])))
    let trR6 := binApp .AppendByteString (app1 .EncodeUtf8 (traced "t6" (strLit "a"))) (app1 .EncodeUtf8 (strLit "b"))
    let trFnR6 := Expr.Let [(f, traced "boom" (.Builtin .EncodeUtf8), false)]
      (binApp .AppendByteString (.App (.Var f) (strLit "a")) (app1 .EncodeUtf8 (strLit "b")))

    -- Unknown params
    let unkR1 := Expr.Lam x (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit []) (.Var x)))
    let unkR3 := Expr.Lam x (binApp .AppendString (strLit "a") (binApp .AppendString (strLit "b") (.Var x)))
    let unkR6 := Expr.Lam x (binApp .AppendByteString (app1 .EncodeUtf8 (.Var x)) (app1 .EncodeUtf8 (strLit "b")))

    for (label, expr) in [
        ("unBData rule1", unbR1), ("unBData rule2", unbR2), ("unBData rule5", unbR5),
        ("decodeUtf8 rule1", decR1), ("decodeUtf8 rule6", decR6),
        ("trace rule1", trR1), ("trace rule2", trR2), ("trace rule3", trR3),
        ("trace rule4", trR4), ("trace rule5", trR5), ("trace rule6", trR6),
        ("trace fn rule6", trFnR6),
        ("unknown rule1", unkR1), ("unknown rule3", unkR3), ("unknown rule6", unkR6)] do
      checkAlphaEq label (simplifyStringByteCoalesce expr) expr

  test "negative_shadowed_binders" do
    -- Outer x is bounded ByteString, inner Lam x shadows x with unknown parameter
    let shadowLamBs := Expr.Let [(x, bsLit [1, 2], false)]
      (.Lam x (binApp .AppendByteString (bsLit [3]) (binApp .AppendByteString (bsLit [4]) (.Var x))))
    checkAlphaEq "shadowed lam bytestring" (simplifyStringByteCoalesce shadowLamBs) shadowLamBs

    -- Outer x is String, inner Lam x shadows x
    let shadowLamStr := Expr.Let [(x, strLit "ok", false)]
      (.Lam x (binApp .AppendString (strLit "a") (binApp .AppendString (strLit "b") (.Var x))))
    checkAlphaEq "shadowed lam string" (simplifyStringByteCoalesce shadowLamStr) shadowLamStr

    -- Outer x is bounded small ByteString (len 2), inner Let x shadows x with 65536-byte ByteString
    let shadowLetHuge := Expr.Let [(x, bsLit [1, 2], false)]
      (.Let [(x, bsRepLit 65536 0x41, false)]
        (binApp .AppendByteString (bsLit [3]) (binApp .AppendByteString (bsLit [4]) (.Var x))))
    checkAlphaEq "shadowed let 65536-byte x" (simplifyStringByteCoalesce shadowLetHuge) shadowLetHuge

    -- Outer x is bounded String, inner Lam x shadows x in Rule 6
    let shadowRule6 := Expr.Let [(x, strLit "safe", false)]
      (.Lam x (binApp .AppendByteString (app1 .EncodeUtf8 (.Var x)) (app1 .EncodeUtf8 (strLit "y"))))
    checkAlphaEq "shadowed lam rule6" (simplifyStringByteCoalesce shadowRule6) shadowRule6

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("rule1 basic",
          Expr.Let [(x, bsLit [5, 6], false)]
            (binApp .AppendByteString (bsLit [1, 2]) (binApp .AppendByteString (bsLit [3, 4]) (.Var x))))
      , ("rule1 tracing Case scrutinee",
          binApp .AppendByteString (bsLit [1])
            (binApp .AppendByteString (bsLit [2])
              (.Case (traced "c1" (.Constr 0 [])) [bsLit [3], bsLit [4]])))
      , ("rule1 erroring Case scrutinee",
          binApp .AppendByteString (bsLit [1])
            (binApp .AppendByteString (bsLit [2])
              (.Case (traced "err1" .Error) [bsLit [3]])))
      , ("rule1 empty b2 on 65536-byte x",
          Expr.Let [(x, bsRepLit 65536 0x41, false)]
            (binApp .AppendByteString (bsLit [1, 2]) (binApp .AppendByteString (bsLit []) (.Var x))))
      , ("rule2 basic",
          Expr.Let [(x, bsLit [1, 2], false)]
            (binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [3, 4])) (bsLit [5, 6])))
      , ("rule2 tracing Case scrutinee",
          binApp .AppendByteString
            (binApp .AppendByteString (.Case (traced "c2" (.Constr 1 [])) [bsLit [1], bsLit [2]]) (bsLit [3]))
            (bsLit [4]))
      , ("rule3 basic",
          Expr.Let [(x, strLit "!", false)]
            (binApp .AppendString (strLit "hi ") (binApp .AppendString (strLit "there") (.Var x))))
      , ("rule3 tracing Case scrutinee",
          binApp .AppendString (strLit "p:")
            (binApp .AppendString (strLit "q:")
              (.Case (traced "c3" (.Constr 0 [])) [strLit "a", strLit "b"])))
      , ("rule4 basic",
          Expr.Let [(x, strLit "head", false)]
            (binApp .AppendString (binApp .AppendString (.Var x) (strLit "-mid")) (strLit "-tail")))
      , ("rule5 basic",
          Expr.Let [(x, bsLit [3, 4], false)]
            (binApp .ConsByteString (intLit 0xff) (binApp .AppendByteString (bsLit [1, 2]) (.Var x))))
      , ("rule5 empty b on 65536-byte x",
          Expr.Let [(x, bsRepLit 65536 0x41, false)]
            (binApp .ConsByteString (intLit 0x42) (binApp .AppendByteString (bsLit []) (.Var x))))
      , ("rule6 basic",
          binApp .AppendByteString (app1 .EncodeUtf8 (strLit "abc")) (app1 .EncodeUtf8 (strLit "def")))
      , ("rule6 40k+40k",
          let s40k := strLit (String.mk (List.replicate 40000 'a'))
          binApp .AppendByteString (app1 .EncodeUtf8 s40k) (app1 .EncodeUtf8 s40k))
      , ("rule6 tracing Case scrutinees preserve order",
          binApp .AppendByteString
            (app1 .EncodeUtf8 (.Case (traced "left" (.Constr 0 [])) [strLit "L"]))
            (app1 .EncodeUtf8 (.Case (traced "right" (.Constr 0 [])) [strLit "R"])))
      , ("rule6 left error short-circuits before right trace",
          binApp .AppendByteString
            (app1 .EncodeUtf8 (.Case (traced "l-err" .Error) [strLit "L"]))
            (app1 .EncodeUtf8 (.Case (traced "r-unreached" (.Constr 0 [])) [strLit "R"])))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda equivalence on UnBData (small, oversized, wrong type)
    let openUnBData := Expr.Lam d
      (Expr.Let [(x, app1 .UnBData (.Var d), false)]
        (.Constr 0
          [ binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit [2]) (.Var x))
          , binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [3])) (bsLit [4])
          , binApp .ConsByteString (intLit 65) (binApp .AppendByteString (bsLit [5]) (.Var x)) ]))
    checkAppTraceAndNative "open unBData" openUnBData
      [ dataLit (.B ⟨#[10, 20]⟩)
      , dataLit (.B ⟨Array.replicate 65537 0x41⟩)
      , dataLit (.I 42) ]

    -- Open lambda equivalence on Case scrutinees
    let openCase := Expr.Lam c
      (.Constr 0
        [ binApp .AppendByteString (bsLit [1])
            (binApp .AppendByteString (bsLit [2]) (.Case (.Var c) [bsLit [3], bsLit [4]]))
        , binApp .AppendByteString
            (app1 .EncodeUtf8 (.Case (.Var c) [strLit "zero", strLit "one"]))
            (app1 .EncodeUtf8 (strLit "!")) ])
    checkAppTraceAndNative "open case" openCase
      [ .Constr 0 [], .Constr 1 [], .Constr 2 [] ]

  test "idempotency_and_fix_preservation" do
    let fixExpr := Expr.Fix f (.Lam d
      (Expr.Let [(x, binApp .ReplicateByte (intLit 2) (intLit 0x55), false)]
        (.Constr 0
          [ binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit [2]) (.Var x))
          , binApp .AppendByteString (binApp .AppendByteString (.Var x) (bsLit [3])) (bsLit [4])
          , binApp .AppendString (strLit "a") (binApp .AppendString (strLit "b") (strLit "c"))
          , binApp .ConsByteString (intLit 7) (binApp .AppendByteString (bsLit [8]) (.Var x))
          , binApp .AppendByteString (app1 .EncodeUtf8 (strLit "x")) (app1 .EncodeUtf8 (strLit "y"))
          ])))
    let expectedFix := Expr.Fix f (.Lam d
      (Expr.Let [(x, binApp .ReplicateByte (intLit 2) (intLit 0x55), false)]
        (.Constr 0
          [ binApp .AppendByteString (bsLit [1, 2]) (.Var x)
          , binApp .AppendByteString (.Var x) (bsLit [3, 4])
          , binApp .AppendString (strLit "ab") (strLit "c")
          , binApp .AppendByteString (bsLit [7, 8]) (.Var x)
          , app1 .EncodeUtf8 (binApp .AppendString (strLit "x") (strLit "y"))
          ])))
    let once := simplifyStringByteCoalesce fixExpr
    checkAlphaEq "fix/lam preserved" once expectedFix
    checkAlphaEq "idempotency on fix" (simplifyStringByteCoalesce once) once

    -- Idempotency across boundary and chained expressions
    let samples : List Expr :=
      [ Expr.Let [(x, bsLit [9], false)]
          (binApp .AppendByteString (bsLit [1])
            (binApp .AppendByteString (bsLit [2])
              (binApp .ConsByteString (intLit 3) (binApp .AppendByteString (bsLit [4]) (.Var x)))))
      , Expr.Let [(x, bsRepLit 65536 0x41, false)]
          (binApp .AppendByteString (bsLit [1]) (binApp .AppendByteString (bsLit []) (.Var x)))
      , Expr.Let [(x, strLit "tail", false)]
          (binApp .AppendString (strLit "a") (binApp .AppendString (strLit "b") (.Var x)))
      , binApp .AppendByteString (app1 .EncodeUtf8 (strLit "left")) (app1 .EncodeUtf8 (strLit "right"))
      , Expr.Let [(x, bsLit [1], false)]
          (.Lam x (binApp .AppendByteString (bsLit [2]) (binApp .AppendByteString (bsLit [3]) (.Var x))))
      ]
    for (expr, idx) in samples.zipIdx do
      let p1 := simplifyStringByteCoalesce expr
      let p2 := simplifyStringByteCoalesce p1
      checkAlphaEq s!"idempotency/{idx}" p2 p1

end Test.MIR.Opt.StringByteCoalesce
