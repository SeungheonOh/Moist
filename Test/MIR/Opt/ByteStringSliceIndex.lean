import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ByteStringSliceIndex
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ByteStringSliceIndex

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ByteStringSliceIndex
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def app1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin b) a1

private def app2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Builtin b) a1) a2

private def app3 (b : BuiltinFun) (a1 a2 a3 : Expr) : Expr :=
  .App (.App (.App (.Builtin b) a1) a2) a3

private def sliceApp (s l bs : Expr) : Expr :=
  app3 .SliceByteString s l bs

private def idxApp (bs i : Expr) : Expr :=
  app2 .IndexByteString bs i

private def consApp (w bs : Expr) : Expr :=
  app2 .ConsByteString w bs

private def repApp (n b : Expr) : Expr :=
  app2 .ReplicateByte n b

private def appendApp (a b : Expr) : Expr :=
  app2 .AppendByteString a b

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
  let optimized := simplifyByteSliceIndex original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyByteSliceIndex fn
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

private def bs65535 : Expr := bsLit (List.replicate 65535 0x41)
private def bs65536 : Expr := bsLit (List.replicate 65536 0x41)
private def bs65537 : Expr := bsLit (List.replicate 65537 0x41)

private def positiveCases : List (String × Expr × Expr) :=
  [ -- Rule 1: IndexByteString (ConsByteString w bs) 0 -> w
    ("Rule1 lit w and lit bs",
      idxApp (consApp (intLit 0x42) (bsLit [1, 2, 3])) (intLit 0),
      intLit 0x42),
    ("Rule1 IndexByteString w and traced w preserved",
      .Let [(x, bsLit [0xAA, 0xBB], false)]
        (idxApp (consApp (traced "w-trace" (idxApp (.Var x) (intLit 1))) (bsLit [9])) (intLit 0)),
      .Let [(x, bsLit [0xAA, 0xBB], false)]
        (traced "w-trace" (idxApp (.Var x) (intLit 1)))),
    ("Rule1 max strictlyBoundedByteString 65535",
      idxApp (consApp (intLit 7) bs65535) (intLit 0),
      intLit 7),
    ("Rule1 ReplicateByte + Var + Case bs",
      .Lam c (.Let [(x, .Case (.Var c) [repApp (intLit 4) (intLit 1), sliceApp (intLit 0) (intLit 10) (bsLit [1, 2])], false)]
        (idxApp (consApp (intLit 99) (.Var x)) (intLit 0))),
      .Lam c (.Let [(x, .Case (.Var c) [repApp (intLit 4) (intLit 1), sliceApp (intLit 0) (intLit 10) (bsLit [1, 2])], false)]
        (intLit 99))),

    -- Rule 2: IndexByteString (ConsByteString w bs) k -> IndexByteString bs (k - 1)
    ("Rule2 single step on var bs",
      .Lam c (.Let [(x, sliceApp (intLit 0) (intLit 4) (.Case (.Var c) [bsLit [10, 20], bsLit [30, 40]]), false)]
        (idxApp (consApp (intLit 5) (.Var x)) (intLit 2))),
      .Lam c (.Let [(x, sliceApp (intLit 0) (intLit 4) (.Case (.Var c) [bsLit [10, 20], bsLit [30, 40]]), false)]
        (idxApp (.Var x) (intLit 1)))),
    ("Rule2 nested ConsByteString reduces via Rule 2 + Rule 1",
      idxApp (consApp (intLit 10) (consApp (intLit 20) (consApp (intLit 30) (bsLit [40])))) (intLit 2),
      intLit 30),
    ("Rule2 into ReplicateByte reduces via Rule 2 + Rule 3",
      idxApp (consApp (intLit 10) (repApp (intLit 5) (intLit 77))) (intLit 3),
      intLit 77),
    ("Rule2 with impure UnBData-backed slice bs (still total w, strictlyBounded bs)",
      .Lam d (idxApp (consApp (intLit 1) (sliceApp (intLit 0) (intLit 8) (app1 .UnBData (.Var d)))) (intLit 4)),
      .Lam d (idxApp (sliceApp (intLit 0) (intLit 8) (app1 .UnBData (.Var d))) (intLit 3))),

    -- Rule 3: IndexByteString (ReplicateByte n b) idx -> b
    ("Rule3 lit n, idx, b",
      idxApp (repApp (intLit 10) (intLit 0x55)) (intLit 7),
      intLit 0x55),
    ("Rule3 boundary n=8192, idx=8191",
      idxApp (repApp (intLit 8192) (intLit 255)) (intLit 8191),
      intLit 255),
    ("Rule3 traced knownWord8 b preserved",
      .Let [(x, bsLit [11, 22], false)]
        (idxApp (repApp (intLit 3) (traced "b-trace" (idxApp (.Var x) (intLit 0)))) (intLit 2)),
      .Let [(x, bsLit [11, 22], false)]
        (traced "b-trace" (idxApp (.Var x) (intLit 0)))),

    -- Rule 4: SliceByteString s1 l1 (SliceByteString s2 l2 bs)
    ("Rule4 overlapping slices on lit",
      sliceApp (intLit 2) (intLit 5) (sliceApp (intLit 1) (intLit 6) (bsLit [0, 1, 2, 3, 4, 5, 6, 7])),
      sliceApp (intLit 3) (intLit 4) (bsLit [0, 1, 2, 3, 4, 5, 6, 7])),
    ("Rule4 s1 >= l2 clamps length to 0",
      sliceApp (intLit 5) (intLit 3) (sliceApp (intLit 2) (intLit 4) (bsLit [0, 1, 2, 3, 4, 5])),
      sliceApp (intLit 7) (intLit 0) (bsLit [0, 1, 2, 3, 4, 5])),
    ("Rule4 EncodeUtf8 bounded bs",
      .Let [(a, strLit "hello world", false), (x, app1 .EncodeUtf8 (.Var a), false)]
        (sliceApp (intLit 1) (intLit 4) (sliceApp (intLit 2) (intLit 10) (.Var x))),
      .Let [(a, strLit "hello world", false), (x, app1 .EncodeUtf8 (.Var a), false)]
        (sliceApp (intLit 3) (intLit 4) (.Var x))),
    ("Rule4 SliceByteString of SliceByteString(UnBData) inside outer SliceByteString",
      .Lam d (sliceApp (intLit 1) (intLit 2)
        (sliceApp (intLit 0) (intLit 5)
          (sliceApp (intLit 0) (intLit 10) (app1 .UnBData (.Var d))))),
      .Lam d (sliceApp (intLit 1) (intLit 2)
        (sliceApp (intLit 0) (intLit 10) (app1 .UnBData (.Var d))))),

    -- Rule 5: SliceByteString s len (ConsByteString w bs)
    ("Rule5 s=1 on var bs",
      .Lam c (.Let [(x, .Case (.Var c) [bsLit [10, 20, 30], repApp (intLit 3) (intLit 9)], false)]
        (sliceApp (intLit 1) (intLit 2) (consApp (intLit 0) (.Var x)))),
      .Lam c (.Let [(x, .Case (.Var c) [bsLit [10, 20, 30], repApp (intLit 3) (intLit 9)], false)]
        (sliceApp (intLit 0) (intLit 2) (.Var x)))),
    ("Rule5 s=3 with negative len",
      .Let [(x, bsLit [1, 2, 3, 4], false)]
        (sliceApp (intLit 3) (intLit (-2)) (consApp (intLit 9) (.Var x))),
      .Let [(x, bsLit [1, 2, 3, 4], false)]
        (sliceApp (intLit 2) (intLit (-2)) (.Var x))),
    ("Rule5 nested ConsByteString + Rule 6 AppendByteString",
      .Let [(x, repApp (intLit 5) (intLit 0), false)]
        (sliceApp (intLit 2) (intLit 2)
          (consApp (intLit 1) (consApp (intLit 2) (appendApp (bsLit [10, 20, 30]) (.Var x))))),
      .Let [(x, repApp (intLit 5) (intLit 0), false)]
        (bsLit [10, 20])),

    -- Rule 6: SliceByteString 0 len (AppendByteString aLit b) -> aLit.extract 0 len
    ("Rule6 full prefix of a",
      .Let [(x, repApp (intLit 10) (intLit 0xFF), false)]
        (sliceApp (intLit 0) (intLit 3) (appendApp (bsLit [1, 2, 3]) (.Var x))),
      .Let [(x, repApp (intLit 10) (intLit 0xFF), false)]
        (bsLit [1, 2, 3])),
    ("Rule6 partial prefix of a with AppendByteString b",
      .Let [(x, appendApp (bsLit [4, 5]) (bsLit [6, 7]), false)]
        (sliceApp (intLit 0) (intLit 2) (appendApp (bsLit [1, 2, 3]) (.Var x))),
      .Let [(x, appendApp (bsLit [4, 5]) (bsLit [6, 7]), false)]
        (bsLit [1, 2])),
    ("Rule6 boundary sum 65536",
      sliceApp (intLit 0) (intLit 1) (appendApp bs65535 (bsLit [0x99])),
      bsLit [0x41]),
    ("Rule6 zero len",
      .Let [(x, repApp (intLit 4) (intLit 0), false)]
        (sliceApp (intLit 0) (intLit 0) (appendApp (bsLit [1, 2, 3]) (.Var x))),
      .Let [(x, repApp (intLit 4) (intLit 0), false)]
        (bsLit [])) ]

private def negativeCases : List (String × Expr) :=
  [ -- 65536-byte ByteString on ConsByteString (exceeds 65535 for strictlyBoundedByteString)
    ("Rule1 65536-byte bs in ConsByteString",
      idxApp (consApp (intLit 1) bs65536) (intLit 0)),
    ("Rule2 65536-byte bs in ConsByteString",
      idxApp (consApp (intLit 1) bs65536) (intLit 2)),
    ("Rule5 65536-byte bs in ConsByteString",
      sliceApp (intLit 1) (intLit 2) (consApp (intLit 1) bs65536)),

    -- AppendByteString overflow (> 65536)
    ("Rule6 AppendByteString overflow 65535 + 2",
      sliceApp (intLit 0) (intLit 1) (appendApp bs65535 (bsLit [1, 2]))),
    ("Rule6 AppendByteString overflow 40000 + 30000",
      sliceApp (intLit 0) (intLit 2)
        (appendApp (bsLit (List.replicate 40000 1)) (bsLit (List.replicate 30000 2)))),
    ("Rule4 UnBData (not boundedByteString)",
      .Lam d (sliceApp (intLit 1) (intLit 2) (sliceApp (intLit 0) (intLit 5) (app1 .UnBData (.Var d))))),
    ("Rule6 AppendByteString UnBData (unknown size)",
      .Lam d (sliceApp (intLit 0) (intLit 1) (appendApp (bsLit [1, 2]) (app1 .UnBData (.Var d))))),
    ("Rule6 AppendByteString Sha2_256 (opaque hash excluded from maxByteStringSize)",
      .Let [(x, app1 .Sha2_256 (bsLit [1, 2]), false)]
        (sliceApp (intLit 0) (intLit 1) (appendApp (bsLit [1, 2]) (.Var x)))),

    -- Negative / OOB / int64 overflow indices & lengths
    ("Rule2 negative k",
      idxApp (consApp (intLit 1) (bsLit [2, 3])) (intLit (-1))),
    ("Rule2 k = 2^63 (not int64Ok)",
      idxApp (consApp (intLit 1) (bsLit [2, 3])) (intLit (2 ^ 63 : Nat))),
    ("Rule3 n = -1",
      idxApp (repApp (intLit (-1)) (intLit 1)) (intLit 0)),
    ("Rule3 n = 8193",
      idxApp (repApp (intLit 8193) (intLit 1)) (intLit 0)),
    ("Rule3 idx = -1",
      idxApp (repApp (intLit 4) (intLit 1)) (intLit (-1))),
    ("Rule3 idx = n (OOB)",
      idxApp (repApp (intLit 4) (intLit 1)) (intLit 4)),
    ("Rule4 negative s1",
      sliceApp (intLit (-1)) (intLit 2) (sliceApp (intLit 0) (intLit 4) (bsLit [1, 2, 3, 4]))),
    ("Rule4 negative l1",
      sliceApp (intLit 1) (intLit (-1)) (sliceApp (intLit 0) (intLit 4) (bsLit [1, 2, 3, 4]))),
    ("Rule4 negative s2",
      sliceApp (intLit 1) (intLit 2) (sliceApp (intLit (-1)) (intLit 4) (bsLit [1, 2, 3, 4]))),
    ("Rule4 negative l2",
      sliceApp (intLit 1) (intLit 2) (sliceApp (intLit 0) (intLit (-1)) (bsLit [1, 2, 3, 4]))),
    ("Rule4 s2 + s1 overflows int64",
      sliceApp (intLit ((2 ^ 63 : Nat) - 1)) (intLit 2)
        (sliceApp (intLit 1) (intLit 4) (bsLit [1, 2, 3, 4]))),
    ("Rule4 UnBData unbounded bs",
      .Lam d (sliceApp (intLit 1) (intLit 2) (sliceApp (intLit 0) (intLit 4) (app1 .UnBData (.Var d))))),
    ("Rule4 65537-byte literal bs",
      sliceApp (intLit 1) (intLit 2) (sliceApp (intLit 0) (intLit 4) bs65537)),
    ("Rule5 s = 0",
      sliceApp (intLit 0) (intLit 2) (consApp (intLit 1) (bsLit [2, 3]))),
    ("Rule5 s = 2^63",
      sliceApp (intLit (2 ^ 63 : Nat)) (intLit 2) (consApp (intLit 1) (bsLit [2, 3]))),
    ("Rule5 len = -2^63 - 1",
      sliceApp (intLit 1) (intLit (-((2 ^ 63 : Nat) : Int) - 1)) (consApp (intLit 1) (bsLit [2, 3]))),
    ("Rule6 non-zero start",
      sliceApp (intLit 1) (intLit 1) (appendApp (bsLit [1, 2]) (bsLit [3, 4]))),
    ("Rule6 negative len",
      sliceApp (intLit 0) (intLit (-1)) (appendApp (bsLit [1, 2]) (bsLit [3, 4]))),
    ("Rule6 len > a.size",
      sliceApp (intLit 0) (intLit 3) (appendApp (bsLit [1, 2]) (bsLit [3, 4]))),

    -- Invalid word8
    ("Rule1 word8 = 256",
      idxApp (consApp (intLit 256) (bsLit [1, 2])) (intLit 0)),
    ("Rule1 word8 = -1",
      idxApp (consApp (intLit (-1)) (bsLit [1, 2])) (intLit 0)),
    ("Rule2 word8 = UnIData",
      .Lam d (idxApp (consApp (app1 .UnIData (.Var d)) (bsLit [1, 2])) (intLit 1))),
    ("Rule3 word8 = 256",
      idxApp (repApp (intLit 4) (intLit 256)) (intLit 0)),
    ("Rule5 word8 = 256",
      sliceApp (intLit 1) (intLit 1) (consApp (intLit 256) (bsLit [1, 2]))),

    -- Impure / tracing operands
    ("Rule1 traced bs",
      idxApp (consApp (intLit 1) (traced "bs" (bsLit [2, 3]))) (intLit 0)),
    ("Rule1 impure SliceByteString (UnBData d) as bs",
      .Lam d (idxApp (consApp (intLit 1) (sliceApp (intLit 0) (intLit 2) (app1 .UnBData (.Var d)))) (intLit 0))),
    ("Rule2 traced w",
      idxApp (consApp (traced "w" (intLit 1)) (bsLit [2, 3])) (intLit 1)),
    ("Rule2 impure IndexByteString w",
      .Lam d (idxApp (consApp (idxApp (app1 .UnBData (.Var d)) (intLit 0)) (bsLit [2, 3])) (intLit 1))),
    ("Rule5 traced w",
      sliceApp (intLit 1) (intLit 1) (consApp (traced "w" (intLit 1)) (bsLit [2, 3]))),
    ("Rule5 impure IndexByteString w",
      .Lam d (sliceApp (intLit 1) (intLit 1) (consApp (idxApp (app1 .UnBData (.Var d)) (intLit 0)) (bsLit [2, 3])))),
    ("Rule6 traced b",
      sliceApp (intLit 0) (intLit 1) (appendApp (bsLit [1, 2]) (traced "b" (bsLit [3, 4])))),
    ("Rule6 impure SliceByteString (UnBData d) as b",
      .Lam d (sliceApp (intLit 0) (intLit 1) (appendApp (bsLit [1, 2]) (sliceApp (intLit 0) (intLit 2) (app1 .UnBData (.Var d)))))) ]

def tests : TestTree := suite "bytestring-slice-index" do
  test "predicates_and_bounds" do
    check "65535 is strictlyBoundedByteString" (strictlyBoundedByteString 64 [] bs65535)
    check "65536 is NOT strictlyBoundedByteString" (!strictlyBoundedByteString 64 [] bs65536)
    check "65536 is boundedByteString" (ByteStringSliceIndex.boundedByteString 64 [] bs65536)
    check "65537 is NOT boundedByteString" (!ByteStringSliceIndex.boundedByteString 64 [] bs65537)
    check "maxByteStringSize ConsByteString 65535 = some 65536"
      (maxByteStringSize 64 [] (consApp (intLit 1) bs65535) == some 65536)
    check "maxByteStringSize ConsByteString 65536 = none"
      (maxByteStringSize 64 [] (consApp (intLit 1) bs65536) == none)
    check "maxByteStringSize AppendByteString 40000 + 30000 = none"
      (maxByteStringSize 64 [] (appendApp (bsLit (List.replicate 40000 1)) (bsLit (List.replicate 30000 2))) == none)
    check "maxByteStringSize empty Case = none"
      (maxByteStringSize 64 [] (.Case (boolLit true) []) == none)
    check "maxByteStringSize Sha2_256 = none"
      (maxByteStringSize 64 [] (app1 .Sha2_256 (bsLit [1])) == none)
    check "knownWord8 IndexByteString = true"
      (knownWord8 64 [] (idxApp (bsLit [1, 2]) (intLit 0)))
    check "knownWord8 256 = false"
      (!knownWord8 64 [] (intLit 256))

  test "positive_ast_rewrites" do
    for (label, input, expected) in positiveCases do
      checkAlphaEq s!"pos {label}" (simplifyByteSliceIndex input) expected

  test "negative_guards" do
    for (label, expr) in negativeCases do
      checkAlphaEq s!"neg {label}" (simplifyByteSliceIndex expr) expr

  test "shadowed_binders_and_fix_preservation" do
    let shadowedLam := Expr.Let [(x, bsLit [1, 2], false)]
      (.Lam x (idxApp (consApp (intLit 7) (.Var x)) (intLit 0)))
    checkAlphaEq "shadowed lam binder not confused with outer strictlyBoundedByteString"
      (simplifyByteSliceIndex shadowedLam) shadowedLam

    let shadowedLet := Expr.Let [(x, intLit 42, false)]
      (.Let [(x, intLit 300, false)]
        (idxApp (repApp (intLit 4) (.Var x)) (intLit 0)))
    checkAlphaEq "shadowed let binder not confused with outer knownWord8"
      (simplifyByteSliceIndex shadowedLet) shadowedLet

    let fixExpr := Expr.Fix f (.Lam x
      (idxApp (consApp (intLit 9) (bsLit [1, 2])) (intLit 0)))
    let fixExpected := Expr.Fix f (.Lam x (intLit 9))
    checkAlphaEq "fix preserves outer lam"
      (simplifyByteSliceIndex fixExpr) fixExpected

  test "idempotency" do
    for (label, input, _) in positiveCases do
      let once := simplifyByteSliceIndex input
      let twice := simplifyByteSliceIndex once
      checkAlphaEq s!"idem pos {label}" twice once
    for (label, expr) in negativeCases do
      let once := simplifyByteSliceIndex expr
      let twice := simplifyByteSliceIndex once
      checkAlphaEq s!"idem neg {label}" twice once

  test "trace_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("Rule1 lit",
          idxApp (consApp (intLit 0x42) (bsLit [1, 2, 3])) (intLit 0))
      , ("Rule1 traced w",
          idxApp (consApp (traced "w1" (intLit 0x7F)) (bsLit [1, 2])) (intLit 0))
      , ("Rule2 in-bounds",
          idxApp (consApp (intLit 10) (bsLit [20, 30, 40])) (intLit 2))
      , ("Rule2 out-of-bounds fails identically",
          idxApp (consApp (intLit 10) (traced "oob-bs" (bsLit [20]))) (intLit 5))
      , ("Rule2 nested ConsByteString",
          idxApp (consApp (intLit 10) (consApp (intLit 20) (consApp (intLit 30) (bsLit [40])))) (intLit 2))
      , ("Rule3 ReplicateByte",
          idxApp (repApp (intLit 10) (traced "rep-b" (intLit 0x55))) (intLit 7))
      , ("Rule4 SliceByteString compose overlap",
          sliceApp (intLit 2) (intLit 4) (sliceApp (intLit 1) (intLit 5) (traced "s4" (bsLit [10, 20, 30, 40, 50, 60, 70]))))
      , ("Rule4 SliceByteString compose clamp to 0",
          sliceApp (intLit 6) (intLit 3) (sliceApp (intLit 1) (intLit 4) (bsLit [10, 20, 30, 40, 50, 60])))
      , ("Rule5 SliceByteString ConsByteString",
          sliceApp (intLit 2) (intLit 3) (consApp (intLit 9) (traced "s5" (bsLit [1, 2, 3, 4, 5]))))
      , ("Rule5 SliceByteString ConsByteString neg len",
          sliceApp (intLit 1) (intLit (-2)) (consApp (intLit 9) (traced "s5-neg" (bsLit [1, 2, 3]))))
      , ("Rule6 SliceByteString AppendByteString prefix",
          sliceApp (intLit 0) (intLit 2) (appendApp (bsLit [11, 22, 33]) (repApp (intLit 5) (intLit 0))))
      , ("Rule6 negative 65535+2 overflow unchanged",
          sliceApp (intLit 0) (intLit 1) (appendApp bs65535 (bsLit [1, 2])))
      , ("Rule1 negative 65536-byte bs unchanged",
          idxApp (consApp (intLit 7) bs65536) (intLit 0)) ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda on Data testing small, empty, oversized (>65536), and wrong-type
    let openDataFn := Expr.Lam d
      (.Constr 0
        [ idxApp (consApp (intLit 9) (sliceApp (intLit 0) (intLit 4) (app1 .UnBData (.Var d)))) (intLit 2)
        , sliceApp (intLit 1) (intLit 2) (sliceApp (intLit 0) (intLit 5) (app1 .UnBData (.Var d)))
        , sliceApp (intLit 1) (intLit 3) (consApp (intLit 0xAA) (sliceApp (intLit 0) (intLit 4) (app1 .UnBData (.Var d)))) ])
    checkAppTraceAndNative "open_data" openDataFn
      [ dataLit (.B ⟨#[1, 2, 3, 4, 5, 6]⟩)
      , dataLit (.B ⟨#[1]⟩)
      , dataLit (.B ⟨#[]⟩)
      , dataLit (.B ⟨Array.replicate 65537 0x41⟩)
      , dataLit (.I 42) ]

    -- Open lambda on Word8/Int testing valid, invalid (>255 / <0)
    let openWordFn := Expr.Lam w
      (idxApp (repApp (intLit 4) (.Var w)) (intLit 2))
    checkAppTraceAndNative "open_word" openWordFn
      [ intLit 0
      , intLit 42
      , intLit 255
      , intLit 256
      , intLit (-1) ]

end Test.MIR.Opt.ByteStringSliceIndex
