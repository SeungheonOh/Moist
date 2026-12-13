import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BitwiseByteAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.BitwiseByteAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.BitwiseByteAlgebra
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def intType : BuiltinType := .AtomicType .TypeInteger
private def intListType : BuiltinType := .TypeOperator (.TypeList intType)

private def intListLit (values : List Int) : Expr :=
  .Lit (.ConstList intType (values.map .Integer), intListType)

private def app1 (b : BuiltinFun) (a1 : Expr) : Expr :=
  .App (.Builtin b) a1

private def app2 (b : BuiltinFun) (a1 a2 : Expr) : Expr :=
  .App (.App (.Builtin b) a1) a2

private def app3 (b : BuiltinFun) (a1 a2 a3 : Expr) : Expr :=
  .App (.App (.App (.Builtin b) a1) a2) a3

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
  let optimized := simplifyBitwiseByte original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyBitwiseByte fn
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

private def positiveCases : List (String × Expr × Expr) :=
  [ -- Rule 1: And/OrByteString pad x x -> x
    ("Rule1 AndByteString true var self",
      .Let [(x, bsLit [0xAA, 0xBB], false)] (app3 .AndByteString (boolLit true) (.Var x) (.Var x)),
      .Let [(x, bsLit [0xAA, 0xBB], false)] (.Var x)),
    ("Rule1 OrByteString false var self",
      .Let [(x, bsLit [0x12, 0x34, 0x56], false)] (app3 .OrByteString (boolLit false) (.Var x) (.Var x)),
      .Let [(x, bsLit [0x12, 0x34, 0x56], false)] (.Var x)),
    ("Rule1 AndByteString pure equalsInteger pad",
      .Let [(c, intLit 1, false), (x, app2 .ReplicateByte (intLit 4) (intLit 0xFF), false)]
        (app3 .AndByteString (app2 .EqualsInteger (.Var c) (intLit 1)) (.Var x) (.Var x)),
      .Let [(c, intLit 1, false), (x, app2 .ReplicateByte (intLit 4) (intLit 0xFF), false)]
        (.Var x)),

    -- Rule 2: And/Or/XorByteString false #"" x / x #"" -> #""
    ("Rule2 AndByteString false empty left",
      .Let [(x, bsLit [1, 2, 3], false)] (app3 .AndByteString (boolLit false) (bsLit []) (.Var x)),
      .Let [(x, bsLit [1, 2, 3], false)] (bsLit [])),
    ("Rule2 AndByteString false empty right",
      .Let [(x, bsLit [1, 2, 3], false)] (app3 .AndByteString (boolLit false) (.Var x) (bsLit [])),
      .Let [(x, bsLit [1, 2, 3], false)] (bsLit [])),
    ("Rule2 OrByteString false empty left",
      .Let [(x, bsLit [4, 5], false)] (app3 .OrByteString (boolLit false) (bsLit []) (.Var x)),
      .Let [(x, bsLit [4, 5], false)] (bsLit [])),
    ("Rule2 OrByteString false empty right",
      .Let [(x, bsLit [4, 5], false)] (app3 .OrByteString (boolLit false) (.Var x) (bsLit [])),
      .Let [(x, bsLit [4, 5], false)] (bsLit [])),
    ("Rule2 XorByteString false empty left",
      .Let [(x, bsLit [6, 7], false)] (app3 .XorByteString (boolLit false) (bsLit []) (.Var x)),
      .Let [(x, bsLit [6, 7], false)] (bsLit [])),
    ("Rule2 XorByteString false empty right",
      .Let [(x, bsLit [6, 7], false)] (app3 .XorByteString (boolLit false) (.Var x) (bsLit [])),
      .Let [(x, bsLit [6, 7], false)] (bsLit [])),

    -- Rule 3: Or/XorByteString true #"" x / x #"" -> x (even with traced x!)
    ("Rule3 OrByteString true empty left",
      app3 .OrByteString (boolLit true) (bsLit []) (bsLit [9, 10]),
      bsLit [9, 10]),
    ("Rule3 OrByteString true empty right",
      app3 .OrByteString (boolLit true) (app3 .SliceByteString (intLit 0) (intLit 2) (traced "or-r" (bsLit [1, 2, 3]))) (bsLit []),
      app3 .SliceByteString (intLit 0) (intLit 2) (traced "or-r" (bsLit [1, 2, 3]))),
    ("Rule3 XorByteString true empty left",
      app3 .XorByteString (boolLit true) (bsLit []) (app2 .ReplicateByte (intLit 3) (intLit 7)),
      app2 .ReplicateByte (intLit 3) (intLit 7)),
    ("Rule3 XorByteString true empty right",
      app3 .XorByteString (boolLit true) (app3 .SliceByteString (intLit 0) (intLit 2) (traced "xor-r" (bsLit [4, 5, 6]))) (bsLit []),
      app3 .SliceByteString (intLit 0) (intLit 2) (traced "xor-r" (bsLit [4, 5, 6]))),

    -- Rule 4: XorByteString false (Complement a) (Complement b) -> XorByteString false a b
    ("Rule4 XorByteString false complement complement",
      .Let [(a, bsLit [0xF0, 0x0F], false), (b, bsLit [0xAA, 0x55], false)]
        (app3 .XorByteString (boolLit false)
          (app1 .ComplementByteString (.Var a))
          (app1 .ComplementByteString (.Var b))),
      .Let [(a, bsLit [0xF0, 0x0F], false), (b, bsLit [0xAA, 0x55], false)]
        (app3 .XorByteString (boolLit false) (.Var a) (.Var b))),
    ("Rule4 XorByteString false traced operands",
      app3 .XorByteString (boolLit false)
        (app1 .ComplementByteString (app3 .SliceByteString (intLit 0) (intLit 2) (traced "xor-a" (bsLit [1, 2, 3]))))
        (app1 .ComplementByteString (app3 .SliceByteString (intLit 0) (intLit 2) (traced "xor-b" (bsLit [4, 5, 6])))),
      app3 .XorByteString (boolLit false)
        (app3 .SliceByteString (intLit 0) (intLit 2) (traced "xor-a" (bsLit [1, 2, 3])))
        (app3 .SliceByteString (intLit 0) (intLit 2) (traced "xor-b" (bsLit [4, 5, 6])))),

    -- Rule 5: ComplementByteString (ReplicateByte n b) -> ReplicateByte n (255 - b)
    ("Rule5 ComplementByteString (ReplicateByte 4 0x0F)",
      app1 .ComplementByteString (app2 .ReplicateByte (intLit 4) (intLit 0x0F)),
      app2 .ReplicateByte (intLit 4) (intLit 240)),
    ("Rule5 ComplementByteString (ReplicateByte 0 0)",
      app1 .ComplementByteString (app2 .ReplicateByte (intLit 0) (intLit 0)),
      app2 .ReplicateByte (intLit 0) (intLit 255)),
    ("Rule5 ComplementByteString (ReplicateByte 8192 255)",
      app1 .ComplementByteString (app2 .ReplicateByte (intLit 8192) (intLit 255)),
      app2 .ReplicateByte (intLit 8192) (intLit 0)),

    -- Rule 6: LengthOfByteString (Shift/RotateByteString bs n) -> LengthOfByteString bs
    ("Rule6 LengthOfByteString (ShiftByteString bs 3)",
      .Let [(x, bsLit [1, 2, 3, 4], false)]
        (app1 .LengthOfByteString (app2 .ShiftByteString (.Var x) (intLit 3))),
      .Let [(x, bsLit [1, 2, 3, 4], false)] (app1 .LengthOfByteString (.Var x))),
    ("Rule6 LengthOfByteString (RotateByteString unBData (-5))",
      .Lam d (app1 .LengthOfByteString
        (app2 .RotateByteString (app1 .UnBData (.Var d)) (intLit (-5)))),
      .Lam d (app1 .LengthOfByteString (app1 .UnBData (.Var d)))),

    -- Rule 7: RotateByteString (RotateByteString bs n) m
    ("Rule7 RotateByteString compose nonzero",
      .Let [(x, bsLit [0x12, 0x34], false)]
        (app2 .RotateByteString (app2 .RotateByteString (.Var x) (intLit 3)) (intLit 5)),
      .Let [(x, bsLit [0x12, 0x34], false)]
        (app2 .RotateByteString (.Var x) (intLit 8))),
    ("Rule7 RotateByteString inverse cancels to bs",
      .Let [(x, bsLit [0x12, 0x34], false)]
        (app2 .RotateByteString (app2 .RotateByteString (.Var x) (intLit 5)) (intLit (-5))),
      .Let [(x, bsLit [0x12, 0x34], false)] (.Var x)),
    ("Rule7 RotateByteString traced bs",
      app2 .RotateByteString
        (app2 .RotateByteString (app1 .UnBData (traced "rot" (dataLit (.B ⟨#[0xAB, 0xCD]⟩)))) (intLit 7))
        (intLit (-2)),
      app2 .RotateByteString (app1 .UnBData (traced "rot" (dataLit (.B ⟨#[0xAB, 0xCD]⟩)))) (intLit 5)),

    -- Rule 8: ShiftByteString (ShiftByteString bs n) m (same sign)
    ("Rule8 ShiftByteString non-neg",
      .Let [(x, bsLit [0x12, 0x34, 0x56], false)]
        (app2 .ShiftByteString (app2 .ShiftByteString (.Var x) (intLit 3)) (intLit 4)),
      .Let [(x, bsLit [0x12, 0x34, 0x56], false)]
        (app2 .ShiftByteString (.Var x) (intLit 7))),
    ("Rule8 ShiftByteString non-pos",
      .Let [(x, bsLit [0x12, 0x34, 0x56], false)]
        (app2 .ShiftByteString (app2 .ShiftByteString (.Var x) (intLit (-2))) (intLit (-5))),
      .Let [(x, bsLit [0x12, 0x34, 0x56], false)]
        (app2 .ShiftByteString (.Var x) (intLit (-7)))),

    -- Rule 9: CountSetBits / FindFirstSetBit (ReplicateByte n 0)
    ("Rule9 CountSetBits (ReplicateByte 16 0)",
      app1 .CountSetBits (app2 .ReplicateByte (intLit 16) (intLit 0)),
      intLit 0),
    ("Rule9 CountSetBits (ReplicateByte 0 0)",
      app1 .CountSetBits (app2 .ReplicateByte (intLit 0) (intLit 0)),
      intLit 0),
    ("Rule9 FindFirstSetBit (ReplicateByte 8192 0)",
      app1 .FindFirstSetBit (app2 .ReplicateByte (intLit 8192) (intLit 0)),
      intLit (-1)),
    ("Rule9 FindFirstSetBit (ReplicateByte 0 0)",
      app1 .FindFirstSetBit (app2 .ReplicateByte (intLit 0) (intLit 0)),
      intLit (-1)),
    ("Rule9+5 CountSetBits (ComplementByteString (ReplicateByte 10 255))",
      app1 .CountSetBits (app1 .ComplementByteString (app2 .ReplicateByte (intLit 10) (intLit 255))),
      intLit 0),

    -- Rule 10: WriteBits bs [] val -> bs
    ("Rule10 WriteBits lit 4096 [] true",
      app3 .WriteBits (bsLit (List.replicate 4096 0xAA)) (intListLit []) (boolLit true),
      bsLit (List.replicate 4096 0xAA)),
    ("Rule10 WriteBits replicate 4096 [] false",
      app3 .WriteBits (app2 .ReplicateByte (intLit 4096) (intLit 1)) (intListLit []) (boolLit false),
      app2 .ReplicateByte (intLit 4096) (intLit 1)),
    ("Rule10 WriteBits slice 4096 [] pure var",
      .Lam d (.Let [(v, boolLit true, false)]
        (app3 .WriteBits (app3 .SliceByteString (intLit 0) (intLit 4096) (app1 .UnBData (.Var d)))
          (intListLit []) (.Var v))),
      .Lam d (.Let [(v, boolLit true, false)]
        (app3 .SliceByteString (intLit 0) (intLit 4096) (app1 .UnBData (.Var d))))),
    ("Rule10 WriteBits cons on 4095",
      app3 .WriteBits
        (app2 .ConsByteString (intLit 7) (bsLit (List.replicate 4095 0x11)))
        (intListLit []) (boolLit true),
      app2 .ConsByteString (intLit 7) (bsLit (List.replicate 4095 0x11))),
    ("Rule10 WriteBits integerToByteString fixed width",
      .Lam n (app3 .WriteBits
        (app3 .IntegerToByteString (boolLit true) (intLit 32) (.Var n))
        (intListLit []) (boolLit false)),
      .Lam n (app3 .IntegerToByteString (boolLit true) (intLit 32) (.Var n))),
    ("Rule10 WriteBits integerToByteString width 0 on nonNegBoundedInt64",
      .Lam x (app3 .WriteBits
        (app3 .IntegerToByteString (boolLit false) (intLit 0)
          (app1 .LengthOfByteString (app3 .SliceByteString (intLit 0) (intLit 16) (app1 .UnBData (.Var x)))))
        (intListLit []) (boolLit true)),
      .Lam x (app3 .IntegerToByteString (boolLit false) (intLit 0)
        (app1 .LengthOfByteString (app3 .SliceByteString (intLit 0) (intLit 16) (app1 .UnBData (.Var x)))))),

    -- Rule 11: ByteStringToInteger e (IntegerToByteString e 0 x) -> x
    ("Rule11 big-endian lit 0",
      app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 0) (intLit 0)),
      intLit 0),
    ("Rule11 little-endian lit 2^64 - 1",
      app2 .ByteStringToInteger (boolLit false)
        (app3 .IntegerToByteString (boolLit false) (intLit 0) (intLit ((2 ^ 64 : Nat) - 1))),
      intLit ((2 ^ 64 : Nat) - 1)),
    ("Rule11 big-endian IndexByteString",
      .Lam d (app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 0)
          (app2 .IndexByteString (app1 .UnBData (.Var d)) (intLit 0)))),
      .Lam d (app2 .IndexByteString (app1 .UnBData (.Var d)) (intLit 0))),
    ("Rule11 little-endian LengthOfByteString bounded",
      .Lam c (.Let [(x, app2 .ReplicateByte (.Var c) (intLit 0x55), false)]
        (app2 .ByteStringToInteger (boolLit false)
          (app3 .IntegerToByteString (boolLit false) (intLit 0) (app1 .LengthOfByteString (.Var x))))),
      .Lam c (.Let [(x, app2 .ReplicateByte (.Var c) (intLit 0x55), false)]
        (app1 .LengthOfByteString (.Var x)))),
    ("Rule11 big-endian CountSetBits bounded",
      .Let [(x, bsLit [0xFF, 0x0F], false)]
        (app2 .ByteStringToInteger (boolLit true)
          (app3 .IntegerToByteString (boolLit true) (intLit 0) (app1 .CountSetBits (.Var x)))),
      .Let [(x, bsLit [0xFF, 0x0F], false)] (app1 .CountSetBits (.Var x))),
    ("Rule11 big-endian Case of nonNegBoundedInt64",
      .Lam c (.Let [(x, .Case (.Var c) [intLit 1, intLit 258], false)]
        (app2 .ByteStringToInteger (boolLit true)
          (app3 .IntegerToByteString (boolLit true) (intLit 0) (.Var x)))),
      .Lam c (.Let [(x, .Case (.Var c) [intLit 1, intLit 258], false)] (.Var x))) ]

private def negativeCases : List (String × Expr) :=
  [ -- Rule 1 negatives
    ("XorByteString self is NOT simplified",
      .Let [(x, bsLit [1, 2], false)] (app3 .XorByteString (boolLit false) (.Var x) (.Var x))),
    ("AndByteString self with traced pad",
      .Let [(x, bsLit [1, 2], false)] (app3 .AndByteString (traced "pad" (boolLit true)) (.Var x) (.Var x))),
    ("AndByteString self with Case pad (not totalWithFacts)",
      .Let [(c, boolLit true, false), (x, app2 .ReplicateByte (intLit 4) (intLit 0xFF), false)]
        (app3 .AndByteString (.Case (.Var c) [boolLit false, boolLit true]) (.Var x) (.Var x))),
    ("AndByteString self with unbounded UnBData",
      .Lam d (.Let [(x, app1 .UnBData (.Var d), false)] (app3 .AndByteString (boolLit true) (.Var x) (.Var x)))),
    ("AndByteString self with >65536 literal",
      .Let [(x, bsLit (List.replicate 65537 0x41), false)] (app3 .AndByteString (boolLit false) (.Var x) (.Var x))),

    -- Rule 2 negatives
    ("AndByteString false #\"\" with traced x",
      app3 .AndByteString (boolLit false) (bsLit []) (traced "x" (bsLit [1, 2]))),
    ("AndByteString false #\"\" with impure ReplicateByte",
      .Lam n (app3 .AndByteString (boolLit false) (bsLit []) (app2 .ReplicateByte (.Var n) (intLit 1)))),
    ("XorByteString false x #\"\" with UnBData",
      .Lam d (.Let [(x, app1 .UnBData (.Var d), false)] (app3 .XorByteString (boolLit false) (.Var x) (bsLit [])))),

    -- Rule 3 negatives
    ("AndByteString true #\"\" x is NOT x",
      .Let [(x, bsLit [1, 2], false)] (app3 .AndByteString (boolLit true) (bsLit []) (.Var x))),
    ("OrByteString true #\"\" unbounded",
      .Lam d (.Let [(x, app1 .UnBData (.Var d), false)] (app3 .OrByteString (boolLit true) (bsLit []) (.Var x)))),

    -- Rule 4 negatives
    ("XorByteString true (comp a) (comp b)",
      .Let [(a, bsLit [1], false), (b, bsLit [2], false)]
        (app3 .XorByteString (boolLit true) (app1 .ComplementByteString (.Var a)) (app1 .ComplementByteString (.Var b)))),
    ("XorByteString false (comp unbounded) (comp b)",
      .Lam d (.Let [(a, app1 .UnBData (.Var d), false), (b, bsLit [2], false)]
        (app3 .XorByteString (boolLit false) (app1 .ComplementByteString (.Var a)) (app1 .ComplementByteString (.Var b))))),

    -- Rule 5 & 9 negatives (ReplicateByte bounds)
    ("ComplementByteString (ReplicateByte 8193 1)",
      app1 .ComplementByteString (app2 .ReplicateByte (intLit 8193) (intLit 1))),
    ("ComplementByteString (ReplicateByte (-1) 1)",
      app1 .ComplementByteString (app2 .ReplicateByte (intLit (-1)) (intLit 1))),
    ("ComplementByteString (ReplicateByte 4 256)",
      app1 .ComplementByteString (app2 .ReplicateByte (intLit 4) (intLit 256))),
    ("CountSetBits (ReplicateByte 8193 0)",
      app1 .CountSetBits (app2 .ReplicateByte (intLit 8193) (intLit 0))),
    ("FindFirstSetBit (ReplicateByte 8193 0)",
      app1 .FindFirstSetBit (app2 .ReplicateByte (intLit 8193) (intLit 0))),
    ("CountSetBits (ReplicateByte 4 1)",
      app1 .CountSetBits (app2 .ReplicateByte (intLit 4) (intLit 1))),

    -- Rule 6, 7, 8 negatives
    ("LengthOfByteString (ShiftByteString bs 2^63)",
      app1 .LengthOfByteString (app2 .ShiftByteString (bsLit [1, 2]) (intLit (2 ^ 63 : Nat)))),
    ("RotateByteString compose overflow int64Ok",
      app2 .RotateByteString
        (app2 .RotateByteString (bsLit [1, 2]) (intLit ((2 ^ 63 : Nat) - 1)))
        (intLit 1)),
    ("ShiftByteString mixed sign pos then neg",
      app2 .ShiftByteString (app2 .ShiftByteString (bsLit [0xFF, 0xFF]) (intLit 4)) (intLit (-2))),
    ("ShiftByteString mixed sign neg then pos",
      app2 .ShiftByteString (app2 .ShiftByteString (bsLit [0xFF, 0xFF]) (intLit (-4))) (intLit 2)),
    ("ShiftByteString compose overflow int64Ok",
      app2 .ShiftByteString
        (app2 .ShiftByteString (bsLit [1, 2]) (intLit (-((2 ^ 63 : Nat) : Int))))
        (intLit (-1))),

    -- Rule 10 negatives (WriteBits > 4096, non-empty indices, traced val, UnBData)
    ("WriteBits > 4096 literal",
      app3 .WriteBits (bsLit (List.replicate 4097 0)) (intListLit []) (boolLit true)),
    ("WriteBits > 4096 ReplicateByte",
      app3 .WriteBits (app2 .ReplicateByte (intLit 4097) (intLit 0)) (intListLit []) (boolLit true)),
    ("WriteBits > 4096 SliceByteString",
      .Lam d (app3 .WriteBits (app3 .SliceByteString (intLit 0) (intLit 4097) (app1 .UnBData (.Var d)))
        (intListLit []) (boolLit true))),
    ("WriteBits ConsByteString on 4096",
      app3 .WriteBits (app2 .ConsByteString (intLit 1) (bsLit (List.replicate 4096 0)))
        (intListLit []) (boolLit true)),
    ("WriteBits IntegerToByteString width 4097",
      app3 .WriteBits (app3 .IntegerToByteString (boolLit true) (intLit 4097) (intLit 1))
        (intListLit []) (boolLit true)),
    ("WriteBits UnBData",
      .Lam d (app3 .WriteBits (app1 .UnBData (.Var d)) (intListLit []) (boolLit true))),
    ("WriteBits non-empty indices",
      app3 .WriteBits (bsLit [0, 0]) (intListLit [0]) (boolLit true)),
    ("WriteBits traced bool",
      app3 .WriteBits (bsLit [0, 0]) (intListLit []) (traced "wb" (boolLit true))),

    -- Rule 11 negatives (mismatched endianness, negative/too-large x, non-zero width, unbounded bs)
    ("ByteStringToInteger mismatched endianness",
      app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit false) (intLit 0) (intLit 42))),
    ("ByteStringToInteger negative x",
      app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 0) (intLit (-1)))),
    ("ByteStringToInteger x = 2^64",
      app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 0) (intLit (2 ^ 64 : Nat)))),
    ("ByteStringToInteger non-zero width",
      app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 8) (intLit 42))),
    ("ByteStringToInteger LengthOfByteString (UnBData)",
      .Lam d (app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 0)
          (app1 .LengthOfByteString (app1 .UnBData (.Var d)))))),
    ("ByteStringToInteger CountSetBits (UnBData)",
      .Lam d (app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 0)
          (app1 .CountSetBits (app1 .UnBData (.Var d)))))),
    ("ByteStringToInteger CountSetBits (SliceByteString var (UnBData))",
      .Lam d (.Lam n (app2 .ByteStringToInteger (boolLit true)
        (app3 .IntegerToByteString (boolLit true) (intLit 0)
          (app1 .CountSetBits (app3 .SliceByteString (intLit 0) (.Var n) (app1 .UnBData (.Var d)))))))) ]

def tests : TestTree := suite "bitwise-byte-algebra" do
  test "positive_ast_rewrites" do
    for (label, input, expected) in positiveCases do
      checkAlphaEq s!"pos {label}" (simplifyBitwiseByte input) expected

  test "negative_guards" do
    for (label, expr) in negativeCases do
      checkAlphaEq s!"neg {label}" (simplifyBitwiseByte expr) expr

  test "shadowed_binders_and_fix_preservation" do
    -- Outer x is bounded ByteString, inner lambda shadows x with unknown parameter
    let shadowed := Expr.Let [(x, bsLit [1, 2], false)]
      (.Lam x (app3 .AndByteString (boolLit true) (.Var x) (.Var x)))
    checkAlphaEq "shadowed lam binder not confused with outer fact"
      (simplifyBitwiseByte shadowed) shadowed

    -- Outer x is nonNegBoundedInt64, inner let shadows x with negative int
    let shadowedInt := Expr.Let [(x, intLit 5, false)]
      (.Let [(x, intLit (-1), false)]
        (app2 .ByteStringToInteger (boolLit true)
          (app3 .IntegerToByteString (boolLit true) (intLit 0) (.Var x))))
    checkAlphaEq "shadowed let binder does not inherit outer nonNegBoundedInt64"
      (simplifyBitwiseByte shadowedInt) shadowedInt

    -- Fix preserves outer Lam while simplifying inside
    let fixExpr := Expr.Fix f (.Lam x
      (app1 .CountSetBits (app2 .ReplicateByte (intLit 4) (intLit 0))))
    let fixExpected := Expr.Fix f (.Lam x (intLit 0))
    checkAlphaEq "fix preserves outer lam"
      (simplifyBitwiseByte fixExpr) fixExpected

  test "idempotency" do
    for (label, input, _) in positiveCases do
      let once := simplifyBitwiseByte input
      let twice := simplifyBitwiseByte once
      checkAlphaEq s!"idem pos {label}" twice once
    for (label, expr) in negativeCases do
      let once := simplifyBitwiseByte expr
      let twice := simplifyBitwiseByte once
      checkAlphaEq s!"idem neg {label}" twice once

  test "trace_and_native_eval_equivalence" do
    let closedCases : List (String × Expr) :=
      [ ("Rule1 AndByteString true",
          .Let [(x, bsLit [0xAA, 0xBB], false)] (app3 .AndByteString (boolLit true) (.Var x) (.Var x)))
      , ("Rule2 XorByteString false empty",
          .Let [(x, bsLit [1, 2], false)] (app3 .XorByteString (boolLit false) (bsLit []) (.Var x)))
      , ("Rule3 OrByteString true traced",
          app3 .OrByteString (boolLit true) (app3 .SliceByteString (intLit 0) (intLit 2) (traced "or-t" (bsLit [1, 2, 3]))) (bsLit []))
      , ("Rule4 XorByteString false comp comp traced",
          app3 .XorByteString (boolLit false)
            (app1 .ComplementByteString (app3 .SliceByteString (intLit 0) (intLit 2) (traced "xc-a" (bsLit [0xF0, 0x0F]))))
            (app1 .ComplementByteString (app3 .SliceByteString (intLit 0) (intLit 2) (traced "xc-b" (bsLit [0xAA, 0x55])))))
      , ("Rule5 ComplementByteString ReplicateByte",
          app1 .ComplementByteString (app2 .ReplicateByte (intLit 5) (intLit 0x33)))
      , ("Rule6 LengthOfByteString ShiftByteString traced",
          app1 .LengthOfByteString (app2 .ShiftByteString (traced "len-sh" (bsLit [1, 2, 3])) (intLit 3)))
      , ("Rule7 RotateByteString nonzero",
          app2 .RotateByteString (app2 .RotateByteString (traced "rot-nz" (bsLit [0x12, 0x34])) (intLit 3)) (intLit 5))
      , ("Rule7 RotateByteString cancel",
          app2 .RotateByteString (app2 .RotateByteString (traced "rot-0" (bsLit [0x12, 0x34])) (intLit 5)) (intLit (-5)))
      , ("Rule8 ShiftByteString non-neg",
          app2 .ShiftByteString (app2 .ShiftByteString (traced "sh-pos" (bsLit [0x12, 0x34])) (intLit 3)) (intLit 4))
      , ("Rule8 ShiftByteString non-pos",
          app2 .ShiftByteString (app2 .ShiftByteString (traced "sh-neg" (bsLit [0x12, 0x34])) (intLit (-3))) (intLit (-4)))
      , ("Rule8 negative mixed sign",
          app2 .ShiftByteString (app2 .ShiftByteString (traced "sh-mix" (bsLit [0xFF, 0xF0])) (intLit 4)) (intLit (-2)))
      , ("Rule9 CountSetBits ReplicateByte 0",
          app1 .CountSetBits (app2 .ReplicateByte (intLit 16) (intLit 0)))
      , ("Rule9 FindFirstSetBit ReplicateByte 0",
          app1 .FindFirstSetBit (app2 .ReplicateByte (intLit 16) (intLit 0)))
      , ("Rule10 WriteBits empty small",
          app3 .WriteBits (app3 .SliceByteString (intLit 0) (intLit 3) (traced "wb" (bsLit [1, 2, 3, 4])))
            (intListLit []) (boolLit true))
      , ("Rule10 negative WriteBits > 4096",
          app3 .WriteBits (bsLit (List.replicate 4097 0)) (intListLit []) (boolLit true))
      , ("Rule11 ByteStringToInteger IntegerToByteString BE",
          app2 .ByteStringToInteger (boolLit true)
            (app3 .IntegerToByteString (boolLit true) (intLit 0) (traced "b2i" (intLit 123456789))))
      , ("Rule11 ByteStringToInteger IntegerToByteString LE 0",
          app2 .ByteStringToInteger (boolLit false)
            (app3 .IntegerToByteString (boolLit false) (intLit 0) (intLit 0)))
      , ("Rule11 negative mismatched endian",
          app2 .ByteStringToInteger (boolLit true)
            (app3 .IntegerToByteString (boolLit false) (intLit 0) (intLit 12345)))
      , ("Rule11 negative negative int",
          app2 .ByteStringToInteger (boolLit true)
            (app3 .IntegerToByteString (boolLit true) (intLit 0) (intLit (-1)))) ]
    for (label, expr) in closedCases do
      checkTraceAndNative label expr

    -- Open lambda on Data testing small, empty, oversized (>4096 & >65536), and wrong-type
    let openDataFn := Expr.Lam d
      (.Constr 0
        [ app1 .LengthOfByteString (app2 .ShiftByteString (app1 .UnBData (.Var d)) (intLit 3))
        , app3 .WriteBits (app3 .SliceByteString (intLit 0) (intLit 10) (app1 .UnBData (.Var d)))
            (intListLit []) (boolLit true)
        , app2 .ByteStringToInteger (boolLit true)
            (app3 .IntegerToByteString (boolLit true) (intLit 0)
              (app2 .IndexByteString (app1 .UnBData (.Var d)) (intLit 0))) ])
    checkAppTraceAndNative "open_data" openDataFn
      [ dataLit (.B ⟨#[1, 2, 3, 4]⟩)
      , dataLit (.B ⟨#[]⟩)
      , dataLit (.B ⟨Array.replicate 5000 0x41⟩)
      , dataLit (.I 42) ]

    -- Open lambda on Integer testing 0, positive, negative, and >= 2^64
    let openIntFn := Expr.Lam n
      (app3 .WriteBits
        (app3 .IntegerToByteString (boolLit true) (intLit 4) (.Var n))
        (intListLit []) (boolLit false))
    checkAppTraceAndNative "open_int_width4" openIntFn
      [ intLit 0
      , intLit 42
      , intLit (-1)
      , intLit (2 ^ 32 : Nat) ]

end Test.MIR.Opt.BitwiseByteAlgebra
