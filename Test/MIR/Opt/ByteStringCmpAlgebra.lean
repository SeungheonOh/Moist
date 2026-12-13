import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ByteStringCmpAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ByteStringCmpAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ByteStringCmpAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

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

private def checkTraceAndNative (label : String) (original : Expr) : IO Unit := do
  let optimized := simplifyByteCmp original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyByteCmp fn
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

def tests : TestTree := suite "byte-string-cmp-algebra" do
  test "positive_lessThan_and_lessThanEquals_empty" do
    -- Rule 1: LessThanByteString bs #"" -> False (pure, total, trace-free bounded)
    let ltLit := binApp .LessThanByteString (bsLit [1, 2, 3]) (bsLit [])
    checkAlphaEq "ltByteString lit #" (simplifyByteCmp ltLit) (boolLit false)

    let ltAlias := Expr.Let [(x, bsLit [0xaa], false)]
      (binApp .LessThanByteString (.Var x) (bsLit []))
    checkAlphaEq "ltByteString alias #"
      (simplifyByteCmp ltAlias)
      (.Let [(x, bsLit [0xaa], false)] (boolLit false))

    let ltEnc := Expr.Let [(a, strLit "hello", false),
                           (x, .App (.Builtin .EncodeUtf8) (.Var a), false)]
      (binApp .LessThanByteString (.Var x) (bsLit []))
    checkAlphaEq "ltByteString encodeUtf8 alias #"
      (simplifyByteCmp ltEnc)
      (.Let [(a, strLit "hello", false),
             (x, .App (.Builtin .EncodeUtf8) (.Var a), false)] (boolLit false))

    let ltCase := Expr.Lam c
      (Expr.Let [(x, .Case (.Var c) [bsLit [1], bsLit []], false)]
        (binApp .LessThanByteString (.Var x) (bsLit [])))
    checkAlphaEq "ltByteString case #"
      (simplifyByteCmp ltCase)
      (.Lam c (.Let [(x, .Case (.Var c) [bsLit [1], bsLit []], false)] (boolLit false)))

    -- Rule 2: LessThanEqualsByteString #"" bs -> True (pure, total, trace-free bounded)
    let leLeftLit := binApp .LessThanEqualsByteString (bsLit []) (bsLit [1, 2])
    checkAlphaEq "leByteString # lit" (simplifyByteCmp leLeftLit) (boolLit true)

    let leLeftEmpty := binApp .LessThanEqualsByteString (bsLit []) (bsLit [])
    checkAlphaEq "leByteString # #" (simplifyByteCmp leLeftEmpty) (boolLit true)

    let leLeftAlias := Expr.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 9), false)]
      (binApp .LessThanEqualsByteString (bsLit []) (.Var x))
    checkAlphaEq "leByteString # replicate alias"
      (simplifyByteCmp leLeftAlias)
      (.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 9), false)] (boolLit true))

    -- Rule 3: LessThanEqualsByteString bs #"" -> EqualsByteString bs #""
    let leRightAlias := Expr.Lam d
      (Expr.Let [(x, sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)), false)]
        (binApp .LessThanEqualsByteString (.Var x) (bsLit [])))
    checkAlphaEq "leByteString slice # -> eqByteString"
      (simplifyByteCmp leRightAlias)
      (.Lam d
        (.Let [(x, sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)), false)]
          (binApp .EqualsByteString (.Var x) (bsLit []))))

    let leRightNonTotal := Expr.Lam d
      (binApp .LessThanEqualsByteString
        (sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)))
        (bsLit []))
    checkAlphaEq "leByteString non-total slice # -> eqByteString"
      (simplifyByteCmp leRightNonTotal)
      (.Lam d
        (binApp .EqualsByteString
          (sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)))
          (bsLit [])))

    -- Rule 3 composed with Rules 4 and 7 in a single pass
    let leCons := binApp .LessThanEqualsByteString
      (binApp .ConsByteString (intLit 65) (bsLit [1, 2])) (bsLit [])
    checkAlphaEq "leByteString (consByteString ..) # -> False"
      (simplifyByteCmp leCons) (boolLit false)

    let leRep := binApp .LessThanEqualsByteString
      (binApp .ReplicateByte (intLit 3) (intLit 0)) (bsLit [])
    checkAlphaEq "leByteString (replicateByte 3 0) # -> False"
      (simplifyByteCmp leRep) (boolLit false)

  test "positive_cons_replicate_and_encodeUtf8_rules" do
    -- Rule 4: EqualsByteString (ConsByteString w a) #"" and symmetric
    let maxStrict := bsLit (List.replicate 65535 0x41)
    check "65535-byte bs IS strictlyBoundedByteString"
      (ByteStringCmpAlgebra.strictlyBoundedByteString 64 [] maxStrict)

    let eqConsEmptyL := Expr.Let
      [(x, maxStrict, false),
       (y, binApp .IndexByteString (bsLit [10, 20]) (intLit 0), false)]
      (binApp .EqualsByteString (binApp .ConsByteString (.Var y) (.Var x)) (bsLit []))
    checkAlphaEq "eq (cons indexVar x_65535) #"
      (simplifyByteCmp eqConsEmptyL)
      (.Let [(x, maxStrict, false),
             (y, binApp .IndexByteString (bsLit [10, 20]) (intLit 0), false)]
        (boolLit false))

    let eqConsEmptyR := Expr.Let
      [(x, binApp .ReplicateByte (intLit 5) (intLit 1), false)]
      (binApp .EqualsByteString (bsLit []) (binApp .ConsByteString (intLit 0xff) (.Var x)))
    checkAlphaEq "eq # (cons 255 repAlias)"
      (simplifyByteCmp eqConsEmptyR)
      (.Let [(x, binApp .ReplicateByte (intLit 5) (intLit 1), false)]
        (boolLit false))

    -- Rule 5: EqualsByteString (ConsByteString w1 a) (ConsByteString w2 b)
    let eqConsCons := Expr.Let
      [(a, maxStrict, false),
       (b, binApp .AppendByteString (bsLit [1]) (bsLit [2]), false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 0) (.Var a))
        (binApp .ConsByteString (intLit 1) (.Var b)))
    checkAlphaEq "eq (cons 0 a_65535) (cons 1 b)"
      (simplifyByteCmp eqConsCons)
      (.Let [(a, maxStrict, false),
             (b, binApp .AppendByteString (bsLit [1]) (bsLit [2]), false)]
        (boolLit false))

    -- Rule 6: EqualsByteString (ConsByteString w a) lit and symmetric
    let eqConsLitL := Expr.Let [(a, bsLit [2, 3], false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 1) (.Var a))
        (bsLit [9, 2, 3]))
    checkAlphaEq "eq (cons 1 a) [9,2,3]"
      (simplifyByteCmp eqConsLitL)
      (.Let [(a, bsLit [2, 3], false)] (boolLit false))

    let eqConsLitR := Expr.Let [(a, maxStrict, false)]
      (binApp .EqualsByteString
        (bsLit (List.replicate 65536 0x42))
        (binApp .ConsByteString (intLit 0x41) (.Var a)))
    checkAlphaEq "eq bs_65536 (cons 0x41 a_65535)"
      (simplifyByteCmp eqConsLitR)
      (.Let [(a, maxStrict, false)] (boolLit false))

    -- Rule 7: EqualsByteString (ReplicateByte n b) #"" and symmetric
    let eqRepEmptyL := binApp .EqualsByteString
      (binApp .ReplicateByte (intLit 1) (intLit 0)) (bsLit [])
    checkAlphaEq "eq (replicate 1 0) #" (simplifyByteCmp eqRepEmptyL) (boolLit false)

    let eqRepEmptyR := binApp .EqualsByteString
      (bsLit []) (binApp .ReplicateByte (intLit 8192) (intLit 255))
    checkAlphaEq "eq # (replicate 8192 255)" (simplifyByteCmp eqRepEmptyR) (boolLit false)

    -- Rule 8: EqualsByteString (EncodeUtf8 s1) (EncodeUtf8 s2) -> EqualsString s1 s2
    let eqEncLit := binApp .EqualsByteString
      (.App (.Builtin .EncodeUtf8) (strLit "alice"))
      (.App (.Builtin .EncodeUtf8) (strLit "bob"))
    checkAlphaEq "eq (encodeUtf8 a) (encodeUtf8 b)"
      (simplifyByteCmp eqEncLit)
      (binApp .EqualsString (strLit "alice") (strLit "bob"))

    let eqEncCaseTraced := Expr.Lam c
      (Expr.Let [(x, strLit "ok", false)]
        (binApp .EqualsByteString
          (.App (.Builtin .EncodeUtf8) (.Case (traced "s1" (.Var c)) [strLit "a", strLit "b"]))
          (.App (.Builtin .EncodeUtf8) (.Var x))))
    checkAlphaEq "eq (encodeUtf8 traced-case) (encodeUtf8 var)"
      (simplifyByteCmp eqEncCaseTraced)
      (.Lam c
        (.Let [(x, strLit "ok", false)]
          (binApp .EqualsString (.Case (traced "s1" (.Var c)) [strLit "a", strLit "b"]) (.Var x))))

    -- Fix/Lam preserved
    let fixProg := Expr.Fix f (.Lam x
      (.Let [(y, bsLit [1, 2], false)]
        (binApp .LessThanByteString (.Var y) (bsLit []))))
    checkAlphaEq "Fix/Lam preserved"
      (simplifyByteCmp fixProg)
      (.Fix f (.Lam x (.Let [(y, bsLit [1, 2], false)] (boolLit false))))

  test "negative_bounds_hashes_impure_utf8_and_shadowing" do
    -- 65536-byte ByteString is boundedByteString, NOT strictlyBoundedByteString
    let bs65536 := bsLit (List.replicate 65536 0x41)
    check "65536-byte bs IS boundedByteString"
      (ByteStringCmpAlgebra.boundedByteString 64 [] bs65536)
    check "65536-byte bs is NOT strictlyBoundedByteString"
      (!ByteStringCmpAlgebra.strictlyBoundedByteString 64 [] bs65536)

    let cons65536Empty := Expr.Let [(x, bs65536, false)]
      (binApp .EqualsByteString (binApp .ConsByteString (intLit 1) (.Var x)) (bsLit []))
    let cons65536Cons := Expr.Let [(x, bs65536, false), (y, bsLit [1], false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 1) (.Var x))
        (binApp .ConsByteString (intLit 2) (.Var y)))
    let cons65536Lit := Expr.Let [(x, bs65536, false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 1) (.Var x))
        (bsLit [2]))

    -- 65537-byte ByteString is NOT boundedByteString
    let bs65537 := bsLit (List.replicate 65537 0x41)
    check "65537-byte bs is NOT boundedByteString"
      (!ByteStringCmpAlgebra.boundedByteString 64 [] bs65537)
    let lt65537 := binApp .LessThanByteString bs65537 (bsLit [])
    let le65537L := binApp .LessThanEqualsByteString (bsLit []) bs65537
    let le65537R := binApp .LessThanEqualsByteString bs65537 (bsLit [])
    let consLit65537 := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 1) (bsLit [2])) bs65537

    -- Multibyte & oversized UTF-8 strings (> 65536 bytes)
    let hugeUtf8 := String.mk (List.replicate 20000 (Char.ofNat 0x1F600))
    check "hugeUtf8 utf8ByteSize > 65536" (hugeUtf8.utf8ByteSize > 65536)
    let eqHugeUtf8 := binApp .EqualsByteString
      (.App (.Builtin .EncodeUtf8) (strLit hugeUtf8))
      (.App (.Builtin .EncodeUtf8) (strLit "ok"))
    let ltHugeUtf8 := Expr.Let [(x, .App (.Builtin .EncodeUtf8) (strLit hugeUtf8), false)]
      (binApp .LessThanByteString (.Var x) (bsLit []))

    -- Invalid UTF-8 / DecodeUtf8 vs EncodeUtf8 (Rule 8 requires EncodeUtf8 on both sides)
    let invalidUtf8Eq := binApp .EqualsByteString
      (.App (.Builtin .EncodeUtf8) (strLit "a"))
      (bsLit [0xff, 0xfe])
    let decodeVsEncode := Expr.Lam x
      (binApp .EqualsByteString
        (.App (.Builtin .EncodeUtf8) (.App (.Builtin .DecodeUtf8) (.Var x)))
        (.App (.Builtin .EncodeUtf8) (strLit "a")))

    -- ReplicateByte 0 and out-of-range
    let repZeroL := binApp .EqualsByteString (binApp .ReplicateByte (intLit 0) (intLit 0)) (bsLit [])
    let repZeroR := binApp .EqualsByteString (bsLit []) (binApp .ReplicateByte (intLit 0) (intLit 65))
    let repNeg := binApp .EqualsByteString (binApp .ReplicateByte (intLit (-1)) (intLit 0)) (bsLit [])
    let repOver := binApp .EqualsByteString (binApp .ReplicateByte (intLit 8193) (intLit 0)) (bsLit [])
    let repBadByte := binApp .EqualsByteString (binApp .ReplicateByte (intLit 4) (intLit 256)) (bsLit [])

    -- UnBData & Hash builtins excluded from boundedByteString / strictlyBoundedByteString
    let unbRhs := Expr.App (.Builtin .UnBData) (.Var d)
    check "unBData is NOT boundedByteString" (!ByteStringCmpAlgebra.boundedByteString 64 [(x, unbRhs)] (.Var x))
    check "unBData is NOT strictlyBoundedByteString"
      (!ByteStringCmpAlgebra.strictlyBoundedByteString 64 [(x, unbRhs)] (.Var x))
    let ltUnB := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .LessThanByteString (.Var x) (bsLit [])))
    let leUnB := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .LessThanEqualsByteString (.Var x) (bsLit [])))
    let consUnB := Expr.Lam d (Expr.Let [(x, unbRhs, false)]
      (binApp .EqualsByteString (binApp .ConsByteString (intLit 1) (.Var x)) (bsLit [])))

    for hashB in [BuiltinFun.Sha2_256, .Sha3_256, .Blake2b_256, .Blake2b_224, .Keccak_256, .Ripemd_160] do
      let hashExpr := Expr.App (.Builtin hashB) (bsLit [1, 2, 3])
      check s!"{repr hashB} is NOT boundedByteString"
        (!ByteStringCmpAlgebra.boundedByteString 64 [(x, hashExpr)] (.Var x))
      check s!"{repr hashB} is NOT strictlyBoundedByteString"
        (!ByteStringCmpAlgebra.strictlyBoundedByteString 64 [(x, hashExpr)] (.Var x))

    let ltSha := Expr.Let [(x, .App (.Builtin .Sha2_256) (bsLit [1]), false)]
      (binApp .LessThanByteString (.Var x) (bsLit []))

    -- Impure / tracing operands
    let ltTraced := binApp .LessThanByteString (traced "t" (bsLit [1])) (bsLit [])
    let leTraced := binApp .LessThanEqualsByteString (bsLit []) (traced "t" (bsLit [1]))
    let ltNonTotal := Expr.Lam d
      (binApp .LessThanByteString
        (sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)))
        (bsLit []))
    let consTracedW := binApp .EqualsByteString
      (binApp .ConsByteString (traced "w" (intLit 1)) (bsLit [2])) (bsLit [])
    let consTracedA := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 1) (traced "a" (bsLit [2]))) (bsLit [])
    let consSameByte := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 5) (bsLit [1]))
      (binApp .ConsByteString (intLit 5) (bsLit [2]))
    let consBadWord8 := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 256) (bsLit [1])) (bsLit [])
    let consLitSameFirst := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 9) (bsLit [1])) (bsLit [9, 2])
    let consLitEmpty := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 256) (bsLit [1])) (bsLit [])

    -- Shadowed binders
    let shadowedBs := Expr.Let [(x, bsLit [1, 2], false)]
      (.Lam x (binApp .LessThanByteString (.Var x) (bsLit [])))
    let shadowedStr := Expr.Let [(x, strLit "a", false)]
      (.Lam x (binApp .EqualsByteString
        (.App (.Builtin .EncodeUtf8) (strLit "b"))
        (.App (.Builtin .EncodeUtf8) (.Var x))))

    -- Wrong type annotation on #""
    let badEmptyAnnot := binApp .LessThanByteString (bsLit [1])
      (.Lit (.ByteString ⟨#[]⟩, .AtomicType .TypeString))

    for (label, expr) in [
        ("cons 65536 empty", cons65536Empty),
        ("cons 65536 cons", cons65536Cons),
        ("cons 65536 lit", cons65536Lit),
        ("lt 65537", lt65537),
        ("le left 65537", le65537L),
        ("le right 65537", le65537R),
        ("cons lit 65537", consLit65537),
        ("encodeUtf8 >65536 multibyte", eqHugeUtf8),
        ("lt encodeUtf8 >65536", ltHugeUtf8),
        ("encodeUtf8 vs raw invalid utf8", invalidUtf8Eq),
        ("decodeUtf8 in encodeUtf8", decodeVsEncode),
        ("replicate 0 left", repZeroL),
        ("replicate 0 right", repZeroR),
        ("replicate -1", repNeg),
        ("replicate 8193", repOver),
        ("replicate byte 256", repBadByte),
        ("unBData lt", ltUnB),
        ("unBData le", leUnB),
        ("unBData cons empty", consUnB),
        ("sha2_256 lt", ltSha),
        ("lt traced bs", ltTraced),
        ("le traced bs", leTraced),
        ("lt non-total bs", ltNonTotal),
        ("cons traced w", consTracedW),
        ("cons traced a", consTracedA),
        ("cons same byte", consSameByte),
        ("cons bad word8 256", consBadWord8),
        ("cons lit same first byte", consLitSameFirst),
        ("cons lit empty bad word8", consLitEmpty),
        ("shadowed bs var", shadowedBs),
        ("shadowed str var", shadowedStr),
        ("bad empty annot", badEmptyAnnot)] do
      checkAlphaEq label (simplifyByteCmp expr) expr

  test "idempotency_across_rules" do
    let samples : List (String × Expr) :=
      [ ("lt empty", binApp .LessThanByteString (bsLit [1, 2]) (bsLit []))
      , ("le left empty", binApp .LessThanEqualsByteString (bsLit []) (bsLit [1]))
      , ("le right empty var", Expr.Lam d
          (Expr.Let [(x, sliceApp (intLit 0) (intLit 2) (.App (.Builtin .UnBData) (.Var d)), false)]
            (binApp .LessThanEqualsByteString (.Var x) (bsLit []))))
      , ("le cons empty", binApp .LessThanEqualsByteString
          (binApp .ConsByteString (intLit 7) (bsLit [1])) (bsLit []))
      , ("le replicate empty", binApp .LessThanEqualsByteString
          (binApp .ReplicateByte (intLit 3) (intLit 0)) (bsLit []))
      , ("eq cons empty", binApp .EqualsByteString
          (binApp .ConsByteString (intLit 1) (bsLit [2])) (bsLit []))
      , ("eq cons cons", binApp .EqualsByteString
          (binApp .ConsByteString (intLit 1) (bsLit [2]))
          (binApp .ConsByteString (intLit 2) (bsLit [2])))
      , ("eq cons lit", binApp .EqualsByteString
          (binApp .ConsByteString (intLit 1) (bsLit [2])) (bsLit [3, 2]))
      , ("eq replicate empty", binApp .EqualsByteString
          (binApp .ReplicateByte (intLit 4) (intLit 65)) (bsLit []))
      , ("eq encodeUtf8", binApp .EqualsByteString
          (.App (.Builtin .EncodeUtf8) (strLit "abc"))
          (.App (.Builtin .EncodeUtf8) (strLit "abc")))
      , ("fix lam", Expr.Fix f (.Lam x
          (binApp .LessThanEqualsByteString
            (binApp .ConsByteString (intLit 0) (bsLit [1])) (bsLit []))))
      ]
    for (label, expr) in samples do
      let once := simplifyByteCmp expr
      let twice := simplifyByteCmp once
      checkAlphaEq s!"idempotent/{label}" twice once

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("lt empty lit", binApp .LessThanByteString (bsLit [1, 2, 3]) (bsLit []))
      , ("lt empty empty", binApp .LessThanByteString (bsLit []) (bsLit []))
      , ("le empty left", binApp .LessThanEqualsByteString (bsLit []) (bsLit [1, 2]))
      , ("le empty right non-empty", binApp .LessThanEqualsByteString (bsLit [1]) (bsLit []))
      , ("le empty right empty", binApp .LessThanEqualsByteString (bsLit []) (bsLit []))
      , ("le cons empty", binApp .LessThanEqualsByteString
          (binApp .ConsByteString (intLit 42) (bsLit [1])) (bsLit []))
      , ("le replicate empty", binApp .LessThanEqualsByteString
          (binApp .ReplicateByte (intLit 5) (intLit 0)) (bsLit []))
      , ("le non-total traced bs",
          binApp .LessThanEqualsByteString
            (sliceApp (intLit 0) (intLit 2) (traced "slice-tr" (bsLit [1, 2, 3])))
            (bsLit []))
      , ("le failing slice",
          binApp .LessThanEqualsByteString
            (sliceApp (intLit 0) (intLit 2) (.App (.Builtin .UnBData) (dataLit (.I 9))))
            (bsLit []))
      , ("eq cons empty left",
          Expr.Let [(y, binApp .IndexByteString (bsLit [7, 8]) (intLit 0), false)]
            (binApp .EqualsByteString (binApp .ConsByteString (.Var y) (bsLit [1])) (bsLit [])))
      , ("eq cons empty right",
          binApp .EqualsByteString (bsLit []) (binApp .ConsByteString (intLit 0) (bsLit [])))
      , ("eq cons 65536 fails equivalently",
          Expr.Let [(x, bsLit (List.replicate 65536 0x41), false)]
            (binApp .EqualsByteString (binApp .ConsByteString (intLit 1) (.Var x)) (bsLit [])))
      , ("eq cons cons diff",
          binApp .EqualsByteString
            (binApp .ConsByteString (intLit 10) (bsLit [1, 2]))
            (binApp .ConsByteString (intLit 11) (bsLit [1, 2])))
      , ("eq cons lit diff",
          binApp .EqualsByteString
            (binApp .ConsByteString (intLit 10) (bsLit [1, 2]))
            (bsLit [11, 1, 2]))
      , ("eq replicate 4 0 vs empty",
          binApp .EqualsByteString (binApp .ReplicateByte (intLit 4) (intLit 0)) (bsLit []))
      , ("eq empty vs replicate 0 0",
          binApp .EqualsByteString (bsLit []) (binApp .ReplicateByte (intLit 0) (intLit 0)))
      , ("eq encodeUtf8 equal",
          binApp .EqualsByteString
            (.App (.Builtin .EncodeUtf8) (strLit "cardano-🚀"))
            (.App (.Builtin .EncodeUtf8) (strLit "cardano-🚀")))
      , ("eq encodeUtf8 diff",
          binApp .EqualsByteString
            (.App (.Builtin .EncodeUtf8) (strLit "café"))
            (.App (.Builtin .EncodeUtf8) (strLit "cafe")))
      , ("eq encodeUtf8 traced order",
          binApp .EqualsByteString
            (.App (.Builtin .EncodeUtf8) (traced "t1" (strLit "a")))
            (.App (.Builtin .EncodeUtf8) (traced "t2" (strLit "a"))))
      , ("eq encodeUtf8 first fails skips second trace",
          binApp .EqualsByteString
            (.App (.Builtin .EncodeUtf8) (traced "err1" .Error))
            (.App (.Builtin .EncodeUtf8) (traced "should-not-run" (strLit "a"))))
      , ("eq encodeUtf8 second fails after first trace",
          binApp .EqualsByteString
            (.App (.Builtin .EncodeUtf8) (traced "ok1" (strLit "a")))
            (.App (.Builtin .EncodeUtf8) (traced "err2" .Error)))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda on Data testing bounded vs oversized vs non-ByteString
    let openCmpFn := Expr.Lam d
      (Expr.Let [(x, sliceApp (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)), false)]
        (.Constr 0
          [ binApp .LessThanEqualsByteString (.Var x) (bsLit [])
          , binApp .EqualsByteString (binApp .ConsByteString (intLit 1) (.Var x)) (bsLit [])
          , binApp .EqualsByteString (binApp .ConsByteString (intLit 1) (.Var x)) (bsLit [2, 3]) ]))
    checkAppTraceAndNative "open_slice_cmp" openCmpFn
      [ dataLit (.B ⟨#[1, 2, 3]⟩)
      , dataLit (.B ⟨#[]⟩)
      , dataLit (.B ⟨Array.replicate 65537 0x41⟩)
      , dataLit (.I 42) ]

    -- Open lambda for Rule 8 on Case over bounded Strings
    let openUtf8CmpFn := Expr.Lam c
      (binApp .EqualsByteString
        (.App (.Builtin .EncodeUtf8) (.Case (.Var c) [strLit "alpha", strLit "beta"]))
        (.App (.Builtin .EncodeUtf8) (strLit "beta")))
    checkAppTraceAndNative "open_utf8_cmp" openUtf8CmpFn
      [ .Constr 0 [], .Constr 1 [], .Constr 2 [] ]

end Test.MIR.Opt.ByteStringCmpAlgebra
