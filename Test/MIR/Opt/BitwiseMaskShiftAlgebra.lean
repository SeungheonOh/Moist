import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BitwiseMaskShiftAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.BitwiseMaskShiftAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.BitwiseMaskShiftAlgebra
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

private def btiApp (endian bs : Expr) : Expr :=
  app2 .ByteStringToInteger endian bs

private def itbApp (endian width n : Expr) : Expr :=
  app3 .IntegerToByteString endian width n

private def lenApp (bs : Expr) : Expr :=
  app1 .LengthOfByteString bs

private def andApp (pad a b : Expr) : Expr :=
  app3 .AndByteString pad a b

private def orApp (pad a b : Expr) : Expr :=
  app3 .OrByteString pad a b

private def xorApp (pad a b : Expr) : Expr :=
  app3 .XorByteString pad a b

private def compApp (bs : Expr) : Expr :=
  app1 .ComplementByteString bs

private def shiftApp (bs sh : Expr) : Expr :=
  app2 .ShiftByteString bs sh

private def rotApp (bs rot : Expr) : Expr :=
  app2 .RotateByteString bs rot

private def sliceApp (s len bs : Expr) : Expr :=
  app3 .SliceByteString s len bs

private def repApp (n b : Expr) : Expr :=
  app2 .ReplicateByte n b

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
  let optimized := simplifyBitwiseMaskShift original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyBitwiseMaskShift fn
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

private def bsA : Expr := bsLit [0xAA, 0xBB, 0xCC]
private def bsB : Expr := bsLit [0x0F, 0xF0]
private def u64Max : Int := 18446744073709551615
private def i64Min : Int := -9223372036854775808
private def i64Max : Int := 9223372036854775807

private def positiveCases : List (String × Expr × Expr) :=
  [ -- Rule 1: Nonzero-width ByteStringToInteger e1 (IntegerToByteString e2 w x) -> x
    ("Rule1 BE width 8 zero",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 8) (intLit 0)),
      intLit 0),
    ("Rule1 BE width 8 u64Max",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 8) (intLit u64Max)),
      intLit u64Max),
    ("Rule1 LE width 64 integer",
      btiApp (boolLit false) (itbApp (boolLit false) (intLit 64) (intLit 123456789)),
      intLit 123456789),
    ("Rule1 BE width 8192 let-bound LengthOfByteString",
      .Let [(x, lenApp (bsLit [1, 2, 3, 4, 5]), false)]
        (btiApp (boolLit true) (itbApp (boolLit true) (intLit 8192) (.Var x))),
      .Let [(x, lenApp (bsLit [1, 2, 3, 4, 5]), false)] (.Var x)),
    ("Rule1 LE traced IndexByteString word64 preserved",
      .Let [(x, app2 .IndexByteString (traced "bs-trace" (bsLit [0x10, 0x20])) (intLit 1), false)]
        (btiApp (boolLit false) (itbApp (boolLit false) (intLit 16) (.Var x))),
      .Let [(x, app2 .IndexByteString (traced "bs-trace" (bsLit [0x10, 0x20])) (intLit 1), false)] (.Var x)),
    ("Rule1 BE direct traced IndexByteString preserved",
      btiApp (boolLit true)
        (itbApp (boolLit true) (intLit 8)
          (app2 .IndexByteString (traced "direct-idx-trace" (bsLit [0x2A])) (intLit 0))),
      app2 .IndexByteString (traced "direct-idx-trace" (bsLit [0x2A])) (intLit 0)),

    -- Rule 2: LengthOfByteString (IntegerToByteString endian w x) -> w
    ("Rule2 BE width 8 zero",
      lenApp (itbApp (boolLit true) (intLit 8) (intLit 0)),
      intLit 8),
    ("Rule2 LE width 8192 u64Max",
      lenApp (itbApp (boolLit false) (intLit 8192) (intLit u64Max)),
      intLit 8192),
    ("Rule2 computed pure endian and IndexByteString x",
      .Let [(a, app2 .EqualsInteger (intLit 7) (intLit 7), false),
            (b, app2 .IndexByteString (bsLit [0x12, 0x34]) (intLit 1), false)]
        (lenApp (itbApp (.Var a) (intLit 32) (.Var b))),
      .Let [(a, app2 .EqualsInteger (intLit 7) (intLit 7), false),
            (b, app2 .IndexByteString (bsLit [0x12, 0x34]) (intLit 1), false)]
        (intLit 32)),

    -- Rule 3: AndByteString / OrByteString absorption across all 4 forms and both pads
    ("Rule3 And pad=false form1 (op pad x y) y",
      .Let [(y, bsB, false)]
        (andApp (boolLit false) (andApp (boolLit false) bsA (.Var y)) (.Var y)),
      .Let [(y, bsB, false)]
        (andApp (boolLit false) bsA (.Var y))),
    ("Rule3 And pad=true form2 (op pad y x) y",
      .Let [(y, bsB, false)]
        (andApp (boolLit true) (andApp (boolLit true) (.Var y) bsA) (.Var y)),
      .Let [(y, bsB, false)]
        (andApp (boolLit true) bsA (.Var y))),
    ("Rule3 Or pad=false form3 y (op pad x y)",
      .Let [(y, bsB, false)]
        (orApp (boolLit false) (.Var y) (orApp (boolLit false) bsA (.Var y))),
      .Let [(y, bsB, false)]
        (orApp (boolLit false) bsA (.Var y))),
    ("Rule3 Or pad=true form4 y (op pad y x)",
      .Let [(y, bsB, false)]
        (orApp (boolLit true) (.Var y) (orApp (boolLit true) (.Var y) bsA)),
      .Let [(y, bsB, false)]
        (orApp (boolLit true) bsA (.Var y))),
    ("Rule3 And with Complement/Shift/Rotate/IntegerToBS boundedByteString",
      .Let [(y, rotApp bsB (intLit 3), false),
            (a, shiftApp (compApp bsA) (intLit 2), false),
            (c, app2 .EqualsInteger (intLit 1) (intLit 2), false)]
        (andApp (.Var c) (.Var y) (andApp (.Var c) (.Var a) (.Var y))),
      .Let [(y, rotApp bsB (intLit 3), false),
            (a, shiftApp (compApp bsA) (intLit 2), false),
            (c, app2 .EqualsInteger (intLit 1) (intLit 2), false)]
        (andApp (.Var c) (.Var a) (.Var y))),
    ("Rule3 Or with IntegerToByteString boundedByteString",
      .Let [(y, itbApp (boolLit true) (intLit 8) (intLit 255), false)]
        (orApp (boolLit true)
          (orApp (boolLit true) (xorApp (boolLit false) bsA bsB) (.Var y))
          (.Var y)),
      .Let [(y, itbApp (boolLit true) (intLit 8) (intLit 255), false)]
        (orApp (boolLit true) (xorApp (boolLit false) bsA bsB) (.Var y))),

    -- Rule 4: SliceByteString s len (ReplicateByte n b)
    ("Rule4 partial middle slice",
      sliceApp (intLit 2) (intLit 3) (repApp (intLit 8) (intLit 0x41)),
      repApp (intLit 3) (intLit 0x41)),
    ("Rule4 negative start clamped to 0",
      sliceApp (intLit (-5)) (intLit 4) (repApp (intLit 10) (intLit 0x7F)),
      repApp (intLit 4) (intLit 0x7F)),
    ("Rule4 slice past end clamped to n - start",
      sliceApp (intLit 8000) (intLit 500) (repApp (intLit 8192) (intLit 0x00)),
      repApp (intLit 192) (intLit 0x00)),
    ("Rule4 negative len -> empty",
      sliceApp (intLit 2) (intLit (-3)) (repApp (intLit 10) (intLit 0x41)),
      bsLit []),
    ("Rule4 start >= n -> empty",
      sliceApp (intLit 12) (intLit 4) (repApp (intLit 10) (intLit 0x41)),
      bsLit []),
    ("Rule4 n = 0 -> empty",
      sliceApp (intLit 0) (intLit 5) (repApp (intLit 0) (intLit 0x41)),
      bsLit []),
    ("Rule4 empty slice retains traced b side effect",
      sliceApp (intLit 5) (intLit 0) (repApp (intLit 3) (traced "b-trace" (intLit 0x41))),
      retainEvalTraceFree 1 [] (traced "b-trace" (intLit 0x41)) (bsLit [])),

    -- Fixpoint chaining
    ("Fixpoint double absorption + slice-replicate inside",
      .Let [(y, bsB, false)]
        (andApp (boolLit false)
          (andApp (boolLit false)
            (andApp (boolLit false)
              (sliceApp (intLit 1) (intLit 3) (repApp (intLit 6) (intLit 0xAA)))
              (.Var y))
            (.Var y))
          (.Var y)),
      .Let [(y, bsB, false)]
        (andApp (boolLit false) (repApp (intLit 3) (intLit 0xAA)) (.Var y))),
    ("Fixpoint Rule1 over Rule2",
      btiApp (boolLit true)
        (itbApp (boolLit true) (intLit 16)
          (lenApp (itbApp (boolLit false) (intLit 32) (intLit 7)))),
      intLit 32)
  ]

private def negativeNoChangeCases : List (String × Expr) :=
  [ -- Rule 1 negative guards
    ("Neg Rule1 width 0 (arbitrary length)",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 0) (intLit 42))),
    ("Neg Rule1 width 7 (< 8)",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 7) (intLit 42))),
    ("Neg Rule1 width 8193 (> 8192)",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 8193) (intLit 42))),
    ("Neg Rule1 mismatched endianness true/false",
      btiApp (boolLit true) (itbApp (boolLit false) (intLit 8) (intLit 258))),
    ("Neg Rule1 mismatched endianness false/true",
      btiApp (boolLit false) (itbApp (boolLit true) (intLit 8) (intLit 258))),
    ("Neg Rule1 negative integer",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 8) (intLit (-1)))),
    ("Neg Rule1 integer >= 2^64",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 16) (intLit (u64Max + 1)))),
    ("Neg Rule1 traced x rejected by nonNegBoundedInt64",
      btiApp (boolLit true) (itbApp (boolLit true) (intLit 8) (traced "x-trace" (intLit 99)))),

    -- Rule 2 negative guards
    ("Neg Rule2 width 0",
      lenApp (itbApp (boolLit true) (intLit 0) (intLit 42))),
    ("Neg Rule2 width 7",
      lenApp (itbApp (boolLit true) (intLit 7) (intLit 42))),
    ("Neg Rule2 width 8193",
      lenApp (itbApp (boolLit true) (intLit 8193) (intLit 42))),
    ("Neg Rule2 tracing endian",
      lenApp (itbApp (traced "end" (boolLit true)) (intLit 8) (intLit 42))),
    ("Neg Rule2 tracing x",
      lenApp (itbApp (boolLit true) (intLit 8) (traced "x" (intLit 42)))),
    ("Neg Rule2 negative x",
      lenApp (itbApp (boolLit true) (intLit 8) (intLit (-1)))),
    ("Neg Rule2 x >= 2^64",
      lenApp (itbApp (boolLit true) (intLit 16) (intLit (u64Max + 1)))),

    -- Rule 3 negative guards
    ("Neg Rule3 mismatched op And/Or",
      .Let [(y, bsB, false)]
        (andApp (boolLit false) (orApp (boolLit false) bsA (.Var y)) (.Var y))),
    ("Neg Rule3 mismatched pad",
      .Let [(y, bsB, false)]
        (andApp (boolLit false) (andApp (boolLit true) bsA (.Var y)) (.Var y))),
    ("Neg Rule3 mismatched variable",
      .Let [(y, bsB, false), (a, bsA, false)]
        (andApp (boolLit false) (andApp (boolLit false) bsA (.Var y)) (.Var a))),
    ("Neg Rule3 tracing pad",
      .Let [(y, bsB, false)]
        (andApp (traced "pad" (boolLit false)) (andApp (boolLit false) bsA (.Var y)) (.Var y))),
    ("Neg Rule3 Blake2b_256 (Opaque.hash) excluded from boundedByteString (x)",
      .Let [(y, bsB, false), (a, app1 .Blake2b_256 bsA, false)]
        (andApp (boolLit false) (andApp (boolLit false) (.Var a) (.Var y)) (.Var y))),
    ("Neg Rule3 Sha2_256 (Opaque.hash) excluded from boundedByteString (y)",
      .Let [(y, app1 .Sha2_256 bsB, false)]
        (andApp (boolLit false) (andApp (boolLit false) bsA (.Var y)) (.Var y))),
    ("Neg Rule3 UnBData excluded from boundedByteString",
      .Let [(y, bsB, false),
            (d, dataLit (.B ⟨#[1, 2]⟩), false),
            (a, app1 .UnBData (.Var d), false)]
        (andApp (boolLit false) (andApp (boolLit false) (.Var a) (.Var y)) (.Var y))),

    -- Rule 4 negative guards
    ("Neg Rule4 n = -1",
      sliceApp (intLit 0) (intLit 2) (repApp (intLit (-1)) (intLit 0x41))),
    ("Neg Rule4 n = 8193 (> 8192)",
      sliceApp (intLit 0) (intLit 2) (repApp (intLit 8193) (intLit 0x41))),
    ("Neg Rule4 s < i64Min",
      sliceApp (intLit (i64Min - 1)) (intLit 2) (repApp (intLit 8) (intLit 0x41))),
    ("Neg Rule4 len > i64Max",
      sliceApp (intLit 0) (intLit (i64Max + 1)) (repApp (intLit 8) (intLit 0x41))),
    ("Neg Rule4 b = -1 (not word8Ok)",
      sliceApp (intLit 0) (intLit 2) (repApp (intLit 8) (intLit (-1)))),
    ("Neg Rule4 b = 256 (not word8Ok)",
      sliceApp (intLit 0) (intLit 2) (repApp (intLit 8) (intLit 256)))
  ]

private def shadowedBinderTests : IO Unit := do
  -- Lam shadowing: outer `Let [(x, intLit 42, false)]`, inner `.Lam x` binds `x` -> cleared!
  let lamShadow :=
    .Let [(x, intLit 42, false)]
      (.Lam x (btiApp (boolLit true) (itbApp (boolLit true) (intLit 8) (.Var x))))
  checkAlphaEq "shadow/Lam unchanged" (simplifyBitwiseMaskShift lamShadow) lamShadow
  checkAppTraceAndNative "shadow/Lam obs" lamShadow [intLit (-1), intLit (u64Max + 1), intLit 7]

  -- Fix shadowing: outer `x` and `f` cleared inside `.Fix f (.Lam x ...)`
  let fixShadow :=
    .Let [(f, boolLit true, false), (x, bsB, false)]
      (.Fix f (.Lam x
        (andApp (boolLit false)
          (andApp (boolLit false) (itbApp (.Var f) (intLit 8) (intLit 1)) (.Var x))
          (.Var x))))
  checkAlphaEq "shadow/Fix unchanged" (simplifyBitwiseMaskShift fixShadow) fixShadow
  checkAppTraceAndNative "shadow/Fix obs" fixShadow [bsA, bsB]

  -- Let shadowing: outer `x = 42` shadowed by inner `Let [(x, intLit (-1), false)]`
  let letShadow :=
    .Let [(x, intLit 42, false)]
      (.Let [(x, intLit (-1), false)]
        (btiApp (boolLit true) (itbApp (boolLit true) (intLit 8) (.Var x))))
  checkAlphaEq "shadow/Let unchanged" (simplifyBitwiseMaskShift letShadow) letShadow
  checkTraceAndNative "shadow/Let obs" letShadow

  -- Case lambda arm shadowing: Case (Constr 0 [intLit (-1)]) [.Lam x (Rule 1 on x)]
  let caseArmShadow :=
    .Let [(x, intLit 42, false)]
      (.Case (.Constr 0 [intLit (-1)])
        [.Lam x (btiApp (boolLit true) (itbApp (boolLit true) (intLit 8) (.Var x)))])
  checkAlphaEq "shadow/CaseLam unchanged" (simplifyBitwiseMaskShift caseArmShadow) caseArmShadow
  checkTraceAndNative "shadow/CaseLam obs" caseArmShadow

def tests : TestTree :=
  suite "bitwise-mask-shift-algebra" do
    test "positive rewrite, trace & native parity cases" do
      for (name, input, expected) in positiveCases do
        checkAlphaEq s!"{name}/ast" (simplifyBitwiseMaskShift input) expected
        checkTraceAndNative name input

    test "negative guard cases remain unchanged with parity" do
      for (name, input) in negativeNoChangeCases do
        checkAlphaEq s!"{name}/ast" (simplifyBitwiseMaskShift input) input
        checkTraceAndNative name input

    test "shadowed binders (.Lam, .Fix, .Let, Case lambda arms)" shadowedBinderTests

    test "idempotency across all cases" do
      for (name, input, _) in positiveCases do
        let once := simplifyBitwiseMaskShift input
        let twice := simplifyBitwiseMaskShift once
        checkAlphaEq s!"{name}/idempotent" twice once
      for (name, input) in negativeNoChangeCases do
        let once := simplifyBitwiseMaskShift input
        let twice := simplifyBitwiseMaskShift once
        checkAlphaEq s!"{name}/neg-idempotent" twice once

end Test.MIR.Opt.BitwiseMaskShiftAlgebra
