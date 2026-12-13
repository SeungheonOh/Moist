import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ByteStringDeepAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ByteStringDeepAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ByteStringDeepAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def p : VarId := ⟨100, .source, "p"⟩
private def s : VarId := ⟨101, .source, "s"⟩

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def ternApp (builtin : BuiltinFun) (a b c : Expr) : Expr :=
  .App (.App (.App (.Builtin builtin) a) b) c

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
  let optimized := simplifyByteDeep original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyByteDeep fn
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

def tests : TestTree := suite "byte-string-deep-algebra" do
  test "positive_and_pad_and_append_cancellation" do
    -- Rule 1: AndByteString true #"" x / AndByteString true x #"" -> x
    let andLeft := ternApp .AndByteString (boolLit true) (bsLit []) (bsLit [1, 2, 3])
    checkAlphaEq "andByteString true # bs" (simplifyByteDeep andLeft) (bsLit [1, 2, 3])

    let andRight := Expr.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 0xaa), false)]
      (ternApp .AndByteString (boolLit true) (.Var x) (bsLit []))
    checkAlphaEq "andByteString true x #"
      (simplifyByteDeep andRight)
      (.Let [(x, binApp .ReplicateByte (intLit 4) (intLit 0xaa), false)] (.Var x))

    let andTracedX := ternApp .AndByteString (boolLit true) (bsLit [])
      (ternApp .SliceByteString (intLit 0) (intLit 2) (traced "slice" (bsLit [10, 20, 30])))
    checkAlphaEq "andByteString true # traced-slice"
      (simplifyByteDeep andTracedX)
      (ternApp .SliceByteString (intLit 0) (intLit 2) (traced "slice" (bsLit [10, 20, 30])))

    -- Rule 2a: Prefix cancellation (Var and Lit, exact 65536 boundary)
    let bs32768 := bsLit (List.replicate 32768 0x41)
    let eqPrefixVar := Expr.Let
      [(p, bs32768, false),
       (a, bs32768, false),
       (b, bsLit [1, 2, 3], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (.Var p) (.Var a))
        (binApp .AppendByteString (.Var p) (.Var b)))
    checkAlphaEq "eq prefix cancel var 32768+32768"
      (simplifyByteDeep eqPrefixVar)
      (.Let [(p, bs32768, false), (a, bs32768, false), (b, bsLit [1, 2, 3], false)]
        (binApp .EqualsByteString (.Var a) (.Var b)))

    let eqPrefixLit := Expr.Let
      [(a, bsLit [1, 2], false),
       (b, bsLit [1, 3], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (bsLit [0xff, 0xfe]) (.Var a))
        (binApp .AppendByteString (bsLit [0xff, 0xfe]) (.Var b)))
    checkAlphaEq "eq prefix cancel lit"
      (simplifyByteDeep eqPrefixLit)
      (.Let [(a, bsLit [1, 2], false), (b, bsLit [1, 3], false)]
        (binApp .EqualsByteString (.Var a) (.Var b)))

    -- Rule 2b: Suffix cancellation (Var and Lit, impure/traced a, b allowed)
    let eqSuffixVar := Expr.Let [(s, bsLit [9, 8], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString
          (ternApp .SliceByteString (intLit 0) (intLit 2) (traced "a" (bsLit [1, 2, 3]))) (.Var s))
        (binApp .AppendByteString
          (ternApp .SliceByteString (intLit 0) (intLit 2) (traced "b" (bsLit [1, 2, 3]))) (.Var s)))
    checkAlphaEq "eq suffix cancel var traced"
      (simplifyByteDeep eqSuffixVar)
      (.Let [(s, bsLit [9, 8], false)]
        (binApp .EqualsByteString
          (ternApp .SliceByteString (intLit 0) (intLit 2) (traced "a" (bsLit [1, 2, 3])))
          (ternApp .SliceByteString (intLit 0) (intLit 2) (traced "b" (bsLit [1, 2, 3])))))

    let eqSuffixLit := Expr.Let [(a, bsLit [5], false), (b, bsLit [6], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (.Var a) (bsLit [0, 1]))
        (binApp .AppendByteString (.Var b) (bsLit [0, 1])))
    checkAlphaEq "eq suffix cancel lit"
      (simplifyByteDeep eqSuffixLit)
      (.Let [(a, bsLit [5], false), (b, bsLit [6], false)]
        (binApp .EqualsByteString (.Var a) (.Var b)))

  test "positive_append_lit_cons_readbit_and_shift" do
    -- Rule 3: Literal prefix/suffix matching (forward, symmetric, match, mismatch, length mismatch)
    let prefMatchL := Expr.Let [(a, bsLit [3, 4], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (bsLit [1, 2]) (.Var a))
        (bsLit [1, 2, 3, 4]))
    checkAlphaEq "append lit prefix match L"
      (simplifyByteDeep prefMatchL)
      (.Let [(a, bsLit [3, 4], false)]
        (binApp .EqualsByteString (.Var a) (bsLit [3, 4])))

    let prefMatchR := Expr.Let [(a, bsLit [3, 4], false)]
      (binApp .EqualsByteString
        (bsLit [1, 2, 3, 4])
        (binApp .AppendByteString (bsLit [1, 2]) (.Var a)))
    checkAlphaEq "append lit prefix match R"
      (simplifyByteDeep prefMatchR)
      (.Let [(a, bsLit [3, 4], false)]
        (binApp .EqualsByteString (.Var a) (bsLit [3, 4])))

    let sufMatchL := Expr.Let [(a, bsLit [1, 2], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (.Var a) (bsLit [3, 4]))
        (bsLit [1, 2, 3, 4]))
    checkAlphaEq "append lit suffix match L"
      (simplifyByteDeep sufMatchL)
      (.Let [(a, bsLit [1, 2], false)]
        (binApp .EqualsByteString (.Var a) (bsLit [1, 2])))

    let sufMatchR := Expr.Let [(a, bsLit [1, 2], false)]
      (binApp .EqualsByteString
        (bsLit [1, 2, 3, 4])
        (binApp .AppendByteString (.Var a) (bsLit [3, 4])))
    checkAlphaEq "append lit suffix match R"
      (simplifyByteDeep sufMatchR)
      (.Let [(a, bsLit [1, 2], false)]
        (binApp .EqualsByteString (.Var a) (bsLit [1, 2])))

    let prefMismatch := Expr.Let [(a, bsLit [3, 4], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (bsLit [1, 9]) (.Var a))
        (bsLit [1, 2, 3, 4]))
    checkAlphaEq "append lit prefix mismatch"
      (simplifyByteDeep prefMismatch)
      (.Let [(a, bsLit [3, 4], false)] (boolLit false))

    let sufMismatchShort := Expr.Let [(a, bsLit [1], false)]
      (binApp .EqualsByteString
        (bsLit [3])
        (binApp .AppendByteString (.Var a) (bsLit [2, 3])))
    checkAlphaEq "append lit suffix short mismatch R"
      (simplifyByteDeep sufMismatchShort)
      (.Let [(a, bsLit [1], false)] (boolLit false))

    -- Rule 4a: ConsByteString matching-head comparison congruence (=, <, <=)
    let maxStrict := bsLit (List.replicate 65535 0x41)
    let consEqSame := Expr.Let [(a, maxStrict, false), (b, bsLit [1, 2], false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 65) (.Var a))
        (binApp .ConsByteString (intLit 65) (.Var b)))
    checkAlphaEq "cons eq same head 65535"
      (simplifyByteDeep consEqSame)
      (.Let [(a, maxStrict, false), (b, bsLit [1, 2], false)]
        (binApp .EqualsByteString (.Var a) (.Var b)))

    let consLtSame := Expr.Let [(a, bsLit [1], false), (b, bsLit [2], false)]
      (binApp .LessThanByteString
        (binApp .ConsByteString (intLit 7) (.Var a))
        (binApp .ConsByteString (intLit 7) (.Var b)))
    checkAlphaEq "cons lt same head"
      (simplifyByteDeep consLtSame)
      (.Let [(a, bsLit [1], false), (b, bsLit [2], false)]
        (binApp .LessThanByteString (.Var a) (.Var b)))

    let consLeSame := Expr.Let [(a, bsLit [1], false), (b, bsLit [2], false)]
      (binApp .LessThanEqualsByteString
        (binApp .ConsByteString (intLit 7) (.Var a))
        (binApp .ConsByteString (intLit 7) (.Var b)))
    checkAlphaEq "cons le same head"
      (simplifyByteDeep consLeSame)
      (.Let [(a, bsLit [1], false), (b, bsLit [2], false)]
        (binApp .LessThanEqualsByteString (.Var a) (.Var b)))

    let consLtDiff := Expr.Let [(a, bsLit [9], false), (b, bsLit [1], false)]
      (binApp .LessThanByteString
        (binApp .ConsByteString (intLit 3) (.Var a))
        (binApp .ConsByteString (intLit 4) (.Var b)))
    checkAlphaEq "cons lt diff head -> true"
      (simplifyByteDeep consLtDiff)
      (.Let [(a, bsLit [9], false), (b, bsLit [1], false)] (boolLit true))

    let consLeDiff := Expr.Let [(a, bsLit [1], false), (b, bsLit [9], false)]
      (binApp .LessThanEqualsByteString
        (binApp .ConsByteString (intLit 4) (.Var a))
        (binApp .ConsByteString (intLit 3) (.Var b)))
    checkAlphaEq "cons le diff head -> false"
      (simplifyByteDeep consLeDiff)
      (.Let [(a, bsLit [1], false), (b, bsLit [9], false)] (boolLit false))

    -- Rule 4b: EqualsByteString (ConsByteString w a) lit (and symmetric)
    let consLitMatchL := Expr.Let [(a, maxStrict, false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 0x41) (.Var a))
        (bsLit (List.replicate 65536 0x41)))
    checkAlphaEq "cons lit match L 65535/65536"
      (simplifyByteDeep consLitMatchL)
      (.Let [(a, maxStrict, false)]
        (binApp .EqualsByteString (.Var a) maxStrict))

    let consLitMatchR := Expr.Let [(a, bsLit [2, 3], false)]
      (binApp .EqualsByteString
        (bsLit [1, 2, 3])
        (binApp .ConsByteString (intLit 1) (.Var a)))
    checkAlphaEq "cons lit match R"
      (simplifyByteDeep consLitMatchR)
      (.Let [(a, bsLit [2, 3], false)]
        (binApp .EqualsByteString (.Var a) (bsLit [2, 3])))

    -- Rule 5: ReadBit (ComplementByteString bs) idx -> Case (ReadBit bs idx) [true, false]
    let readComp := Expr.Lam x
      (Expr.Let [(a, binApp .ReplicateByte (intLit 2) (intLit 0x0f), false)]
        (binApp .ReadBit (.App (.Builtin .ComplementByteString) (.Var a))
          (binApp .AddInteger (.Var x) (intLit 1))))
    checkAlphaEq "readBit complement"
      (simplifyByteDeep readComp)
      (.Lam x
        (.Let [(a, binApp .ReplicateByte (intLit 2) (intLit 0x0f), false)]
          (.Case (binApp .ReadBit (.Var a) (binApp .AddInteger (.Var x) (intLit 1)))
            [boolLit true, boolLit false])))

    -- Rule 6: ShiftByteString (ReplicateByte n b) shift -> ReplicateByte n 0 (pos, neg, exact, zero)
    let shPos := binApp .ShiftByteString (binApp .ReplicateByte (intLit 2) (intLit 0xab)) (intLit 16)
    checkAlphaEq "shift replicate pos exact"
      (simplifyByteDeep shPos) (binApp .ReplicateByte (intLit 2) (intLit 0))

    let shNeg := binApp .ShiftByteString (binApp .ReplicateByte (intLit 3) (intLit 0xff)) (intLit (-25))
    checkAlphaEq "shift replicate neg over"
      (simplifyByteDeep shNeg) (binApp .ReplicateByte (intLit 3) (intLit 0))

    let shZero := binApp .ShiftByteString (binApp .ReplicateByte (intLit 0) (intLit 42)) (intLit 0)
    checkAlphaEq "shift replicate 0 0"
      (simplifyByteDeep shZero) (binApp .ReplicateByte (intLit 0) (intLit 0))

    -- Multi-step chained reduction + Fix/Lam preserved
    let chained := Expr.Fix f (.Lam x
      (.Let [(a, bsLit [3], false)]
        (binApp .EqualsByteString
          (binApp .ConsByteString (intLit 1) (binApp .AppendByteString (bsLit [2]) (.Var a)))
          (bsLit [1, 2, 3]))))
    checkAlphaEq "chained cons+append in Fix/Lam"
      (simplifyByteDeep chained)
      (.Fix f (.Lam x (.Let [(a, bsLit [3], false)]
        (binApp .EqualsByteString (.Var a) (bsLit [3])))))

  test "negative_guards_hashes_bounds_impure_and_shadowing" do
    let bs65536 := bsLit (List.replicate 65536 0x41)
    let bs65537 := bsLit (List.replicate 65537 0x41)
    let bs32769 := bsLit (List.replicate 32769 0x42)
    let bs32768 := bsLit (List.replicate 32768 0x41)

    -- 65536-byte a on ConsByteString (Rule 4a & 4b)
    let cons65536Eq := Expr.Let [(a, bs65536, false), (b, bsLit [1], false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 1) (.Var a))
        (binApp .ConsByteString (intLit 1) (.Var b)))
    let cons65536Lt := Expr.Let [(a, bs65536, false), (b, bsLit [1], false)]
      (binApp .LessThanByteString
        (binApp .ConsByteString (intLit 1) (.Var a))
        (binApp .ConsByteString (intLit 2) (.Var b)))
    let cons65536Lit := Expr.Let [(a, bs65536, false)]
      (binApp .EqualsByteString
        (binApp .ConsByteString (intLit 0x41) (.Var a))
        (bsLit (List.replicate 65536 0x41)))

    -- AppendByteString total size > 65536 (Rule 2 & Rule 3)
    let appOverCancel := Expr.Let [(p, bs32769, false), (a, bs32768, false), (b, bsLit [1], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (.Var p) (.Var a))
        (binApp .AppendByteString (.Var p) (.Var b)))
    let appOverLit := Expr.Let [(a, bs32768, false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString bs32769 (.Var a))
        (bsLit [1, 2]))
    let appB2Over := Expr.Let [(a, bsLit [1], false)]
      (binApp .EqualsByteString
        (binApp .AppendByteString (bsLit [1]) (.Var a))
        bs65537)
    let appNonVarPrefix := Expr.Lam d
      (binApp .EqualsByteString
        (binApp .AppendByteString (ternApp .SliceByteString (intLit 0) (intLit 2) (.Var d)) (bsLit [1]))
        (binApp .AppendByteString (ternApp .SliceByteString (intLit 0) (intLit 2) (.Var d)) (bsLit [2])))

    -- Rule 6 bounds: n * 8 > shift.natAbs, bad n, bad b, non-int64 shift
    let shTooSmallPos := binApp .ShiftByteString (binApp .ReplicateByte (intLit 2) (intLit 1)) (intLit 15)
    let shTooSmallNeg := binApp .ShiftByteString (binApp .ReplicateByte (intLit 2) (intLit 1)) (intLit (-15))
    let shZeroNonEmpty := binApp .ShiftByteString (binApp .ReplicateByte (intLit 1) (intLit 1)) (intLit 0)
    let shOverN := binApp .ShiftByteString (binApp .ReplicateByte (intLit 8193) (intLit 0)) (intLit 100000)
    let shNegN := binApp .ShiftByteString (binApp .ReplicateByte (intLit (-1)) (intLit 0)) (intLit 16)
    let shBadByte := binApp .ShiftByteString (binApp .ReplicateByte (intLit 2) (intLit 256)) (intLit 16)
    let shBigShift := binApp .ShiftByteString
      (binApp .ReplicateByte (intLit 2) (intLit 1)) (intLit (2 ^ 63))

    -- Opaque.hash and UnBData excluded
    for hashB in [BuiltinFun.Sha2_256, .Sha3_256, .Blake2b_256, .Blake2b_224, .Keccak_256, .Ripemd_160] do
      let hExpr := Expr.App (.Builtin hashB) (bsLit [1, 2, 3])
      check s!"{repr hashB} NOT boundedByteString" (!Advanced.boundedByteString 64 [(x, hExpr)] (.Var x))
      check s!"{repr hashB} maxByteStringSize is none" ((Advanced.ByteStringCmpAlgebra.maxByteStringSize 64 [(x, hExpr)] (.Var x)).isNone)
    let unbExpr := Expr.App (.Builtin .UnBData) (.Var d)
    check "unBData NOT boundedByteString" (!Advanced.boundedByteString 64 [(x, unbExpr)] (.Var x))

    let andSha := Expr.Let [(x, .App (.Builtin .Sha2_256) (bsLit [1]), false)]
      (ternApp .AndByteString (boolLit true) (bsLit []) (.Var x))
    let andUnB := Expr.Lam d (Expr.Let [(x, unbExpr, false)]
      (ternApp .AndByteString (boolLit true) (bsLit []) (.Var x)))
    let readCompSha := Expr.Let [(x, .App (.Builtin .Sha3_256) (bsLit [1]), false)]
      (binApp .ReadBit (.App (.Builtin .ComplementByteString) (.Var x)) (intLit 0))
    let readCompUnB := Expr.Lam d (Expr.Let [(x, unbExpr, false)]
      (binApp .ReadBit (.App (.Builtin .ComplementByteString) (.Var x)) (intLit 0)))

    -- Impure / tracing / wrong-pad / wrong-type guards
    let andFalse := ternApp .AndByteString (boolLit false) (bsLit []) (bsLit [1, 2])
    let appMismatchTraced := binApp .EqualsByteString
      (binApp .AppendByteString (bsLit [1]) (ternApp .SliceByteString (intLit 0) (intLit 1) (traced "a" (bsLit [2]))))
      (bsLit [9, 2])
    let consLtTraced := binApp .LessThanByteString
      (binApp .ConsByteString (intLit 1) (ternApp .SliceByteString (intLit 0) (intLit 1) (traced "a" (bsLit [2]))))
      (binApp .ConsByteString (intLit 2) (bsLit [3]))
    let consEqDiff := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 1) (bsLit [2]))
      (binApp .ConsByteString (intLit 2) (bsLit [2]))
    let consLitEmpty := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 1) (bsLit [2])) (bsLit [])
    let consLitDiffByte := binApp .EqualsByteString
      (binApp .ConsByteString (intLit 1) (bsLit [2])) (bsLit [9, 2])
    let readBitUnknownIdx := Expr.Lam x
      (binApp .ReadBit (.App (.Builtin .ComplementByteString) (bsLit [1, 2])) (.Var x))

    -- Shadowing on Lam, Fix, Let, Case lambda
    let shadowLam := Expr.Let [(x, bsLit [1, 2], false)]
      (.Lam x (ternApp .AndByteString (boolLit true) (bsLit []) (.Var x)))
    let shadowFix := Expr.Let [(x, bsLit [1, 2], false)]
      (.Fix x (.Lam y (ternApp .AndByteString (boolLit true) (bsLit []) (.Var x))))
    let shadowLet := Expr.Let [(x, bsLit [1, 2], false), (x, unbExpr, false)]
      (ternApp .AndByteString (boolLit true) (bsLit []) (.Var x))
    let shadowCaseLam := Expr.Let [(x, bsLit [1, 2], false)]
      (.Case (bsLit [1]) [.Lam x (ternApp .AndByteString (boolLit true) (bsLit []) (.Var x))])

    for (label, expr) in [
        ("cons 65536 eq", cons65536Eq),
        ("cons 65536 lt", cons65536Lt),
        ("cons 65536 lit", cons65536Lit),
        ("append over cancel", appOverCancel),
        ("append over lit", appOverLit),
        ("append b2 65537", appB2Over),
        ("append non-var prefix", appNonVarPrefix),
        ("shift too small pos", shTooSmallPos),
        ("shift too small neg", shTooSmallNeg),
        ("shift zero non-empty", shZeroNonEmpty),
        ("shift replicate > 8192", shOverN),
        ("shift replicate < 0", shNegN),
        ("shift bad byte 256", shBadByte),
        ("shift >= 2^63", shBigShift),
        ("and sha2_256", andSha),
        ("and unBData", andUnB),
        ("readBit comp sha3_256", readCompSha),
        ("readBit comp unBData", readCompUnB),
        ("and false pad", andFalse),
        ("append mismatch traced", appMismatchTraced),
        ("cons lt traced", consLtTraced),
        ("cons eq diff head", consEqDiff),
        ("cons lit empty", consLitEmpty),
        ("cons lit diff byte", consLitDiffByte),
        ("readBit unknown idx", readBitUnknownIdx),
        ("shadow Lam", shadowLam),
        ("shadow Fix", shadowFix),
        ("shadow Let", shadowLet),
        ("shadow Case lam", shadowCaseLam)] do
      checkAlphaEq label (simplifyByteDeep expr) expr

  test "idempotency_across_rules" do
    let samples : List (String × Expr) :=
      [ ("and true # left", ternApp .AndByteString (boolLit true) (bsLit []) (bsLit [1, 2]))
      , ("and true # right", ternApp .AndByteString (boolLit true) (bsLit [1, 2]) (bsLit []))
      , ("eq append prefix", binApp .EqualsByteString
          (binApp .AppendByteString (bsLit [1, 2]) (bsLit [3]))
          (binApp .AppendByteString (bsLit [1, 2]) (bsLit [4])))
      , ("eq append suffix", binApp .EqualsByteString
          (binApp .AppendByteString (bsLit [3]) (bsLit [1, 2]))
          (binApp .AppendByteString (bsLit [4]) (bsLit [1, 2])))
      , ("eq append lit match", binApp .EqualsByteString
          (binApp .AppendByteString (bsLit [1]) (bsLit [2])) (bsLit [1, 2]))
      , ("eq append lit mismatch", binApp .EqualsByteString
          (binApp .AppendByteString (bsLit [1]) (bsLit [2])) (bsLit [9, 2]))
      , ("cons eq same", binApp .EqualsByteString
          (binApp .ConsByteString (intLit 1) (bsLit [2]))
          (binApp .ConsByteString (intLit 1) (bsLit [3])))
      , ("cons lt diff", binApp .LessThanByteString
          (binApp .ConsByteString (intLit 1) (bsLit [2]))
          (binApp .ConsByteString (intLit 2) (bsLit [3])))
      , ("cons lit match", binApp .EqualsByteString
          (binApp .ConsByteString (intLit 1) (bsLit [2, 3])) (bsLit [1, 2, 3]))
      , ("readBit comp", binApp .ReadBit
          (.App (.Builtin .ComplementByteString) (bsLit [0x0f])) (intLit 2))
      , ("shift rep", binApp .ShiftByteString
          (binApp .ReplicateByte (intLit 4) (intLit 7)) (intLit (-32)))
      , ("fix lam", Expr.Fix f (.Lam x
          (binApp .ReadBit (.App (.Builtin .ComplementByteString) (bsLit [0xaa])) (.Var x))))
      ]
    for (label, expr) in samples do
      let once := simplifyByteDeep expr
      let twice := simplifyByteDeep once
      checkAlphaEq s!"idempotent/{label}" twice once

  test "traced_observation_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("and true # left", ternApp .AndByteString (boolLit true) (bsLit []) (bsLit [1, 2, 3]))
      , ("and true # right", ternApp .AndByteString (boolLit true) (bsLit [4, 5]) (bsLit []))
      , ("and true # traced slice",
          ternApp .AndByteString (boolLit true) (bsLit [])
            (ternApp .SliceByteString (intLit 0) (intLit 2) (traced "s" (bsLit [1, 2, 3]))))
      , ("and true # failing slice",
          ternApp .AndByteString (boolLit true) (bsLit [])
            (ternApp .SliceByteString (intLit 0) (intLit 2) (.App (.Builtin .UnBData) (dataLit (.I 1)))))
      , ("eq prefix cancel eq",
          Expr.Let [(p, bsLit [10, 20], false)]
            (binApp .EqualsByteString
              (binApp .AppendByteString (.Var p) (bsLit [1, 2]))
              (binApp .AppendByteString (.Var p) (bsLit [1, 2]))))
      , ("eq prefix cancel neq",
          binApp .EqualsByteString
            (binApp .AppendByteString (bsLit [10, 20]) (bsLit [1, 2]))
            (binApp .AppendByteString (bsLit [10, 20]) (bsLit [1, 3])))
      , ("eq suffix cancel traced order",
          Expr.Let [(s, bsLit [99], false)]
            (binApp .EqualsByteString
              (binApp .AppendByteString
                (ternApp .SliceByteString (intLit 0) (intLit 1) (traced "t1" (bsLit [1, 2]))) (.Var s))
              (binApp .AppendByteString
                (ternApp .SliceByteString (intLit 0) (intLit 1) (traced "t2" (bsLit [1, 2]))) (.Var s))))
      , ("eq suffix cancel first fails skips second",
          Expr.Let [(s, bsLit [99], false)]
            (binApp .EqualsByteString
              (binApp .AppendByteString
                (ternApp .SliceByteString (intLit 0) (intLit 1) (traced "e1" .Error)) (.Var s))
              (binApp .AppendByteString
                (ternApp .SliceByteString (intLit 0) (intLit 1) (traced "skip" (bsLit [1]))) (.Var s))))
      , ("eq append lit prefix match",
          binApp .EqualsByteString
            (binApp .AppendByteString (bsLit [1, 2]) (bsLit [3, 4]))
            (bsLit [1, 2, 3, 4]))
      , ("eq append lit prefix match sym",
          binApp .EqualsByteString
            (bsLit [1, 2, 3, 4])
            (binApp .AppendByteString (bsLit [1, 2]) (bsLit [3, 4])))
      , ("eq append lit suffix match",
          binApp .EqualsByteString
            (binApp .AppendByteString (bsLit [1, 2]) (bsLit [3, 4]))
            (bsLit [1, 2, 3, 4]))
      , ("eq append lit suffix mismatch",
          binApp .EqualsByteString
            (binApp .AppendByteString (bsLit [1, 2]) (bsLit [3, 9]))
            (bsLit [1, 2, 3, 4]))
      , ("eq append lit short mismatch",
          binApp .EqualsByteString
            (bsLit [1])
            (binApp .AppendByteString (bsLit [1, 2]) (bsLit [3])))
      , ("cons eq same head true",
          binApp .EqualsByteString
            (binApp .ConsByteString (intLit 42) (bsLit [1, 2]))
            (binApp .ConsByteString (intLit 42) (bsLit [1, 2])))
      , ("cons lt same head",
          binApp .LessThanByteString
            (binApp .ConsByteString (intLit 42) (bsLit [1, 2]))
            (binApp .ConsByteString (intLit 42) (bsLit [1, 3])))
      , ("cons le same head",
          binApp .LessThanEqualsByteString
            (binApp .ConsByteString (intLit 42) (bsLit [1, 2]))
            (binApp .ConsByteString (intLit 42) (bsLit [1, 2])))
      , ("cons lt diff head",
          binApp .LessThanByteString
            (binApp .ConsByteString (intLit 10) (bsLit [9]))
            (binApp .ConsByteString (intLit 20) (bsLit [1])))
      , ("cons le diff head",
          binApp .LessThanEqualsByteString
            (binApp .ConsByteString (intLit 20) (bsLit [1]))
            (binApp .ConsByteString (intLit 10) (bsLit [9])))
      , ("cons lit match L",
          binApp .EqualsByteString
            (binApp .ConsByteString (intLit 5) (bsLit [6, 7]))
            (bsLit [5, 6, 7]))
      , ("cons lit match R",
          binApp .EqualsByteString
            (bsLit [5])
            (binApp .ConsByteString (intLit 5) (bsLit [])))
      , ("readBit comp in-bounds bit 0",
          binApp .ReadBit (.App (.Builtin .ComplementByteString) (bsLit [0x01])) (intLit 0))
      , ("readBit comp in-bounds bit 7",
          binApp .ReadBit (.App (.Builtin .ComplementByteString) (bsLit [0x01])) (intLit 7))
      , ("readBit comp out-of-bounds idx 8",
          binApp .ReadBit (.App (.Builtin .ComplementByteString) (bsLit [0x01])) (intLit 8))
      , ("readBit comp negative idx",
          binApp .ReadBit (.App (.Builtin .ComplementByteString) (bsLit [0x01])) (intLit (-1)))
      , ("readBit comp empty bs",
          binApp .ReadBit (.App (.Builtin .ComplementByteString) (bsLit [])) (intLit 0))
      , ("readBit comp traced bs and idx",
          binApp .ReadBit
            (.App (.Builtin .ComplementByteString)
              (ternApp .SliceByteString (intLit 0) (intLit 1) (traced "bs" (bsLit [0xaa]))))
            (binApp .AddInteger (traced "idx" (intLit 1)) (intLit 2)))
      , ("shift rep pos exact",
          binApp .ShiftByteString (binApp .ReplicateByte (intLit 4) (intLit 0xff)) (intLit 32))
      , ("shift rep neg over",
          binApp .ShiftByteString (binApp .ReplicateByte (intLit 4) (intLit 0x55)) (intLit (-40)))
      , ("shift rep zero",
          binApp .ShiftByteString (binApp .ReplicateByte (intLit 0) (intLit 7)) (intLit 0))
      ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda for ReadBit (ComplementByteString bs) idx testing all index cases
    let openReadBitFn := Expr.Lam x
      (binApp .ReadBit
        (.App (.Builtin .ComplementByteString) (bsLit [0x80, 0x01]))
        (.Var x))
    checkAppTraceAndNative "open_readBit_complement" openReadBitFn
      [ intLit (-1), intLit 0, intLit 1, intLit 15, intLit 16, intLit 100 ]

    -- Open lambda for Rule 2/3/4 on bounded SliceByteString
    let openCmpFn := Expr.Lam d
      (Expr.Let [(x, ternApp .SliceByteString (intLit 0) (intLit 4) (.App (.Builtin .UnBData) (.Var d)), false)]
        (.Constr 0
          [ ternApp .AndByteString (boolLit true) (bsLit []) (.Var x)
          , binApp .EqualsByteString
              (binApp .AppendByteString (bsLit [1, 2]) (.Var x))
              (bsLit [1, 2, 3, 4])
          , binApp .EqualsByteString
              (binApp .ConsByteString (intLit 1) (.Var x))
              (bsLit [1, 3, 4]) ]))
    checkAppTraceAndNative "open_slice_deep_cmp" openCmpFn
      [ dataLit (.B ⟨#[3, 4]⟩)
      , dataLit (.B ⟨#[9, 9]⟩)
      , dataLit (.B ⟨#[]⟩)
      , dataLit (.I 7) ]

end Test.MIR.Opt.ByteStringDeepAlgebra
