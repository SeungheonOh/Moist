import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntCasePrune
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.IntCasePrune

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.IntCasePrune
open Moist.Plutus.Term Test.MIR Test.Framework

private def intType : BuiltinType := .AtomicType .TypeInteger
private def bsType : BuiltinType := .AtomicType .TypeByteString
private def strType : BuiltinType := .AtomicType .TypeString
private def dataType : BuiltinType := .AtomicType .TypeData
private def boolType : BuiltinType := .AtomicType .TypeBool

private def intLit (n : Int) : Expr :=
  .Lit (.Integer n, intType)

private def bsLit (bs : ByteArray) : Expr :=
  .Lit (.ByteString bs, bsType)

private def strLit (s : String) : Expr :=
  .Lit (.String s, strType)

private def dataLit (d : Moist.Plutus.Data) : Expr :=
  .Lit (.Data d, dataType)

private def boolLit (b : Bool) : Expr :=
  .Lit (.Bool b, boolType)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def traceExpr (msg : String) (e : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit msg)) e

private def binApp (b : BuiltinFun) (l r : Expr) : Expr :=
  .App (.App (.Builtin b) l) r

private def unApp (b : BuiltinFun) (a : Expr) : Expr :=
  .App (.Builtin b) a

private def triApp (b : BuiltinFun) (x y z : Expr) : Expr :=
  .App (.App (.App (.Builtin b) x) y) z

private def f1App (b : BuiltinFun) (a : Expr) : Expr :=
  .App (.Force (.Builtin b)) a

private def sliceExpr (bsExpr : Expr) : Expr :=
  triApp .SliceByteString (intLit 0) (intLit 100) bsExpr

private def intListLit (ns : List Int) : Expr :=
  .Lit (.ConstList intType (ns.map .Integer), .TypeOperator (.TypeList intType))

private def v (uid : Nat) (name : String := "v") : VarId :=
  ⟨uid, .source, name⟩

private def bigInt : Int := ((2 ^ 64 : Nat) : Int) + 7

private def smallBS1 : ByteArray := ByteArray.mk #[0x01, 0x02]
private def smallBS2 : ByteArray := ByteArray.mk #[0x00, 0x05]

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
  let optimized := pruneIntCases original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := pruneIntCases fn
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

private def checkIdempotent (label : String) (e : Expr) : IO Unit := do
  let once := pruneIntCases e
  let twice := pruneIntCases once
  checkAlphaEq s!"{label}/idempotent" twice once

def tests : TestTree := suite "int-case-prune" do
  test "rule1_out_of_range_to_error" do
    -- 1. x < 0 from LessThanInteger on UnIData -> .Error
    let dVar := v 1 "d"
    let xVar := v 2 "x"
    let eNeg : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 0))
          [ traceExpr "nonneg" (intLit 100)
          , .Case (.Var xVar) [traceExpr "a0" (intLit 0), traceExpr "a1" (intLit 1)] ]))
    let expectedNeg : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 0))
          [ traceExpr "nonneg" (intLit 100)
          , .Error ]))
    checkAlphaEq "x < 0 -> Error" (pruneIntCases eNeg) expectedNeg
    checkAppTraceAndNative "x < 0 -> Error" eNeg [dataLit (.I (-1)), dataLit (.I 0), dataLit (.I 5)]
    checkIdempotent "x < 0 -> Error" eNeg

    -- 2. LengthOfByteString (0 <= x) + (x >= 3) -> Case x [a0, a1, a2] => Error
    let sVar := v 3 "s"
    let lenVar := v 4 "len"
    let eGeLen : Expr :=
      .Lam sVar (.Let [(lenVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var lenVar) (intLit 3))
          [ .Case (.Var lenVar) [intLit 10, intLit 20, intLit 30]
          , intLit 99 ]))
    let expectedGeLen : Expr :=
      .Lam sVar (.Let [(lenVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var lenVar) (intLit 3))
          [ .Error
          , intLit 99 ]))
    checkAlphaEq "x >= alts.length -> Error" (pruneIntCases eGeLen) expectedGeLen
    checkAppTraceAndNative "x >= alts.length -> Error" eGeLen
      [bsLit ByteArray.empty, bsLit smallBS1, bsLit (ByteArray.mk #[1, 2, 3])]
    checkIdempotent "x >= alts.length -> Error" eGeLen

    -- 3. All tags excluded via neq on UnIData (x != 0 && x != 1 on 2-alt Case) -> Error
    let eAllNeq : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 0))
          [ .Case (binApp .EqualsInteger (.Var xVar) (intLit 1))
              [ .Case (.Var xVar) [intLit 10, intLit 20]
              , intLit 1 ]
          , intLit 0 ]))
    let expectedAllNeq : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 0))
          [ .Case (binApp .EqualsInteger (.Var xVar) (intLit 1))
              [ .Error
              , intLit 1 ]
          , intLit 0 ]))
    checkAlphaEq "all tags excluded by neq -> Error" (pruneIntCases eAllNeq) expectedAllNeq
    checkAppTraceAndNative "all tags excluded by neq" eAllNeq
      [dataLit (.I 0), dataLit (.I 1), dataLit (.I 2), dataLit (.I (-1))]

    -- 4. Empty alts [] on knownInteger -> Error
    let eEmpty : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (.Var xVar) []))
    let expectedEmpty : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)] .Error)
    checkAlphaEq "empty alts knownInteger -> Error" (pruneIntCases eEmpty) expectedEmpty
    checkAppTraceAndNative "empty alts knownInteger" eEmpty [dataLit (.I 0), dataLit (.I (-1))]

    -- 5. CountSetBits (0 <= x) and LengthOfArray (0 <= x) seeding + FindFirstSetBit (-1 <= x)
    let cVar := v 5 "cnt"
    let nVar := v 6 "n"
    let eCount : Expr :=
      .Lam nVar (.Let [(cVar, unApp .CountSetBits (binApp .ReplicateByte (.Var nVar) (intLit 0xff)), false)]
        (.Case (binApp .LessThanEqualsInteger (intLit 2) (.Var cVar))
          [ intLit 0
          , .Case (.Var cVar) [intLit 10, intLit 20] ]))
    let expectedCount : Expr :=
      .Lam nVar (.Let [(cVar, unApp .CountSetBits (binApp .ReplicateByte (.Var nVar) (intLit 0xff)), false)]
        (.Case (binApp .LessThanEqualsInteger (intLit 2) (.Var cVar))
          [ intLit 0
          , .Error ]))
    checkAlphaEq "countSetBits x >= 2 -> Error" (pruneIntCases eCount) expectedCount
    checkAppTraceAndNative "countSetBits x >= 2" eCount [intLit 0, intLit 1]

    let aVar := v 7 "arrlen"
    let eArr : Expr :=
      .Let [(aVar, f1App .LengthOfArray (f1App .ListToArray (intListLit [10, 20])), false)]
        (.Case (binApp .LessThanEqualsInteger (intLit 2) (.Var aVar))
          [ intLit 1
          , .Case (.Var aVar) [intLit 10, intLit 20] ])
    let expectedArr : Expr :=
      .Let [(aVar, f1App .LengthOfArray (f1App .ListToArray (intListLit [10, 20])), false)]
        (.Case (binApp .LessThanEqualsInteger (intLit 2) (.Var aVar))
          [ intLit 1
          , .Error ])
    checkAlphaEq "lengthOfArray x >= 2 -> Error" (pruneIntCases eArr) expectedArr
    checkTraceAndNative "lengthOfArray x >= 2" eArr

  test "rule2_singleton_collapse" do
    -- 1. IndexByteString (0 <= x <= 255) + (x <= 0) => x == 0, collapse Case x [a0, a1] -> a0
    let bsVar := v 10 "bs"
    let idxVar := v 11 "idx"
    let eIdx : Expr :=
      .Lam bsVar (.Let [(idxVar, binApp .IndexByteString (.Var bsVar) (intLit 0), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var idxVar) (intLit 0))
          [ intLit 99
          , .Case (.Var idxVar) [traceExpr "zero" (intLit 42), traceExpr "one" (intLit 7)] ]))
    let expectedIdx : Expr :=
      .Lam bsVar (.Let [(idxVar, binApp .IndexByteString (.Var bsVar) (intLit 0), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var idxVar) (intLit 0))
          [ intLit 99
          , traceExpr "zero" (intLit 42) ]))
    checkAlphaEq "IndexByteString + x <= 0 collapse" (pruneIntCases eIdx) expectedIdx
    checkAppTraceAndNative "IndexByteString + x <= 0" eIdx [bsLit smallBS2, bsLit smallBS1]
    checkIdempotent "IndexByteString + x <= 0" eIdx

    -- 2. EqualsInteger (1 == x) trueAlt collapses Case x [a0, a1, a2] -> a1
    let dVar := v 12 "d"
    let xVar := v 13 "x"
    let eEq : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (intLit 1) (.Var xVar))
          [ intLit 0
          , .Case (.Var xVar) [traceExpr "0" (intLit 10), traceExpr "1" (intLit 20), traceExpr "2" (intLit 30)] ]))
    let expectedEq : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (intLit 1) (.Var xVar))
          [ intLit 0
          , traceExpr "1" (intLit 20) ]))
    checkAlphaEq "1 == x collapse to a1" (pruneIntCases eEq) expectedEq
    checkAppTraceAndNative "1 == x collapse" eEq [dataLit (.I 0), dataLit (.I 1), dataLit (.I 2)]

    -- 3. 0 <= x <= 1 (LengthOfByteString + x < 2) and x != 0 tightens to x == 1 -> a1
    let sVar := v 14 "s"
    let lenVar := v 15 "len"
    let eTight : Expr :=
      .Lam sVar (.Let [(lenVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var lenVar) (intLit 2))
          [ intLit 99
          , .Case (binApp .EqualsInteger (.Var lenVar) (intLit 0))
              [ .Case (.Var lenVar) [traceExpr "0" (intLit 10), traceExpr "1" (intLit 20)]
              , intLit 0 ] ]))
    let expectedTight : Expr :=
      .Lam sVar (.Let [(lenVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var lenVar) (intLit 2))
          [ intLit 99
          , .Case (binApp .EqualsInteger (.Var lenVar) (intLit 0))
              [ traceExpr "1" (intLit 20)
              , intLit 0 ] ]))
    checkAlphaEq "tighten 0 <= x <= 1 && x != 0 -> x == 1" (pruneIntCases eTight) expectedTight
    checkAppTraceAndNative "tighten to x == 1" eTight
      [bsLit ByteArray.empty, bsLit (ByteArray.mk #[0x41]), bsLit smallBS1]

    -- 4. Bounded literal x = 2 collapses Case (.Var x) [a0, a1, a2] -> a2
    let litVar := v 16 "lit"
    let eLit : Expr :=
      .Let [(litVar, intLit 2, false)]
        (.Case (.Var litVar) [traceExpr "0" (intLit 10), traceExpr "1" (intLit 20), traceExpr "2" (intLit 30)])
    let expectedLit : Expr :=
      .Let [(litVar, intLit 2, false)] (traceExpr "2" (intLit 30))
    checkAlphaEq "bounded literal collapse" (pruneIntCases eLit) expectedLit
    checkTraceAndNative "bounded literal collapse" eLit

  test "rule3_prune_arms_and_nested_propagation" do
    let dVar := v 20 "d"
    let xVar := v 21 "x"
    -- 1. 0 < x (x >= 1) prunes arm 0 to .Error in 3-alt Case
    let eLt : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .LessThanInteger (intLit 0) (.Var xVar))
          [ intLit 99
          , .Case (.Var xVar) [traceExpr "a0" (intLit 10), traceExpr "a1" (intLit 20), traceExpr "a2" (intLit 30)] ]))
    let expectedLt : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .LessThanInteger (intLit 0) (.Var xVar))
          [ intLit 99
          , .Case (.Var xVar) [.Error, traceExpr "a1" (intLit 20), traceExpr "a2" (intLit 30)] ]))
    checkAlphaEq "0 < x prunes arm 0" (pruneIntCases eLt) expectedLt
    checkAppTraceAndNative "0 < x prunes arm 0" eLt
      [dataLit (.I 0), dataLit (.I 1), dataLit (.I 2), dataLit (.I 3)]
    checkIdempotent "0 < x prunes arm 0" eLt

    -- 2. FindFirstSetBit (-1 <= x) + x <= 1 prunes arm 2 in [a0, a1, a2]
    let bsVar := v 22 "bs"
    let ffsVar := v 23 "ffs"
    let eFfs : Expr :=
      .Lam bsVar (.Let [(ffsVar, unApp .FindFirstSetBit (.Var bsVar), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var ffsVar) (intLit 1))
          [ intLit 99
          , .Case (.Var ffsVar) [traceExpr "0" (intLit 10), traceExpr "1" (intLit 20), traceExpr "2" (intLit 30)] ]))
    let expectedFfs : Expr :=
      .Lam bsVar (.Let [(ffsVar, unApp .FindFirstSetBit (.Var bsVar), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var ffsVar) (intLit 1))
          [ intLit 99
          , .Case (.Var ffsVar) [traceExpr "0" (intLit 10), traceExpr "1" (intLit 20), .Error] ]))
    checkAlphaEq "FindFirstSetBit x <= 1 prunes arm 2" (pruneIntCases eFfs) expectedFfs
    checkAppTraceAndNative "FindFirstSetBit x <= 1" eFfs
      [bsLit ByteArray.empty, bsLit (ByteArray.mk #[0x01]), bsLit (ByteArray.mk #[0x02]), bsLit (ByteArray.mk #[0x04])]

    -- 3. Single-alt Case (EqualsInteger x 0) [Case x [a0, a1]] prunes arm 0 via !=
    let eSingle : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 0))
          [ .Case (.Var xVar) [traceExpr "a0" (intLit 10), traceExpr "a1" (intLit 20)] ]))
    let expectedSingle : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 0))
          [ .Case (.Var xVar) [.Error, traceExpr "a1" (intLit 20)] ]))
    checkAlphaEq "single-alt falseAlt prunes arm 0" (pruneIntCases eSingle) expectedSingle
    checkAppTraceAndNative "single-alt falseAlt" eSingle [dataLit (.I 1), dataLit (.I 2), dataLit (.I 0)]

    -- 4. Nested Case (.Var x) arm tag propagation
    let eNested : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (.Var xVar)
          [ .Case (.Var xVar) [traceExpr "00" (intLit 100), traceExpr "01" (intLit 101)]
          , .Case (.Var xVar) [traceExpr "10" (intLit 200), traceExpr "11" (intLit 201)] ]))
    let expectedNested : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (.Var xVar)
          [ traceExpr "00" (intLit 100)
          , traceExpr "11" (intLit 201) ]))
    checkAlphaEq "nested Case (.Var x) arm tag propagation" (pruneIntCases eNested) expectedNested
    checkAppTraceAndNative "nested Case (.Var x)" eNested
      [dataLit (.I 0), dataLit (.I 1), dataLit (.I 2), dataLit (.I (-1))]
    checkIdempotent "nested Case (.Var x)" eNested

  test "negative_guards" do
    let sVar := v 30 "s"
    let xVar := v 31 "x"
    let dVar := v 32 "d"

    -- 1. Constr scrutinee / unknown parameter x must NOT record x == tag or prune
    let eConstr : Expr :=
      .Lam xVar
        (.Case (.Var xVar)
          [ .Case (.Var xVar) [intLit 1, intLit 2]
          , .Case (.Var xVar) [intLit 3, intLit 4] ])
    checkAlphaEq "unknown/Constr scrutinee unchanged" (pruneIntCases eConstr) eConstr
    checkAppTraceAndNative "Constr scrutinee" eConstr [.Constr 0 [], .Constr 1 [], intLit 0]

    -- 2. alts.length > 2 on LessThanInteger Case must NOT refine intBounds
    let eThreeAlts : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 1))
          [ .Case (.Var xVar) [intLit 10, intLit 20]
          , .Case (.Var xVar) [intLit 30, intLit 40]
          , unitLit ]))
    let expectedThreeAlts : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 1))
          [ .Case (.Var xVar) [intLit 10, intLit 20]
          , .Case (.Var xVar) [intLit 30, intLit 40]
          , unitLit ]))
    checkAlphaEq "alts.length > 2 does not refine" (pruneIntCases eThreeAlts) expectedThreeAlts

    -- 3. k.natAbs >= 2^64 must NOT refine intBounds or seed bounded literals
    let eBigCmp : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit bigInt))
          [ .Case (.Var xVar) [intLit 1, intLit 2]
          , .Case (.Var xVar) [intLit 3, intLit 4] ]))
    checkAlphaEq "k >= 2^64 does not refine" (pruneIntCases eBigCmp) eBigCmp

    let eBigLit : Expr :=
      .Let [(xVar, intLit bigInt, false)]
        (.Case (.Var xVar) [intLit 1, intLit 2])
    checkAlphaEq "bigInt literal not seeded" (pruneIntCases eBigLit) eBigLit

    -- 4. Unknown x (Lam binder) must NOT prune even inside EqualsInteger trueAlt
    let eUnknown : Expr :=
      .Lam xVar
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 1))
          [ unitLit
          , .Case (.Var xVar) [intLit 10, intLit 20] ])
    checkAlphaEq "unknown x not pruned" (pruneIntCases eUnknown) eUnknown
    checkAppTraceAndNative "unknown x not pruned" eUnknown [intLit 0, intLit 1, intLit 2]

    -- 5. Sha2_256 (Opaque.hash) excluded from boundedByteString -> LengthOfByteString does NOT seed 0 <= x
    -- Therefore under x <= 0, Case x [10, 20] prunes arm 1 (x != 1) to .Error, NOT collapsing to 10!
    -- (By contrast, sliceExpr IS boundedByteString, so x <= 0 collapses Case x [10, 20] to 10.)
    let eHash : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (unApp .Sha2_256 (unApp .EncodeUtf8 (.Var sVar))), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var xVar) (intLit 0))
          [ unitLit
          , .Case (.Var xVar) [intLit 10, intLit 20] ]))
    let expectedHash : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (unApp .Sha2_256 (unApp .EncodeUtf8 (.Var sVar))), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var xVar) (intLit 0))
          [ unitLit
          , .Case (.Var xVar) [intLit 10, .Error] ]))
    checkAlphaEq "Sha2_256 excluded from boundedByteString (no 0 <= x collapse)"
      (pruneIntCases eHash) expectedHash
    checkAppTraceAndNative "Sha2_256 excluded from boundedByteString" eHash [strLit "abc"]

    let eSliceContrast : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var xVar) (intLit 0))
          [ unitLit
          , .Case (.Var xVar) [intLit 10, intLit 20] ]))
    let expectedSliceContrast : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var xVar) (intLit 0))
          [ unitLit
          , intLit 10 ]))
    checkAlphaEq "sliceExpr boundedByteString DOES seed 0 <= x and collapse"
      (pruneIntCases eSliceContrast) expectedSliceContrast

    -- 6. Shadowed Γ / intBounds cleared on .Lam, .Fix, .Let, and Case lambda binders
    let fVar := v 33 "f"
    let eShadowLam : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 1))
          [ unitLit
          , .Lam xVar (.Case (.Var xVar) [intLit 10, intLit 20]) ]))
    checkAlphaEq "shadowed Lam binder unchanged" (pruneIntCases eShadowLam) eShadowLam
    checkAppTraceAndNative "shadowed Lam binder" eShadowLam [dataLit (.I 1)]

    -- Direct walk without uniqueOptimizationBinders to verify clearing on Lam, Fix, Let, Case lambda
    let directLam : Expr :=
      IntCasePrune.walk [] []
        (.Let [(xVar, intLit 1, false)]
          (.Lam xVar (.Case (.Var xVar) [intLit 10, intLit 20])))
    let expectedDirectLam : Expr :=
      .Let [(xVar, intLit 1, false)]
        (.Lam xVar (.Case (.Var xVar) [intLit 10, intLit 20]))
    checkAlphaEq "walk directly clears shadowed Lam" directLam expectedDirectLam

    let directFix : Expr :=
      IntCasePrune.walk [] []
        (.Let [(xVar, intLit 1, false)]
          (.Fix xVar (.Lam fVar (.Case (.Var xVar) [intLit 10, intLit 20]))))
    let expectedDirectFix : Expr :=
      .Let [(xVar, intLit 1, false)]
        (.Fix xVar (.Lam fVar (.Case (.Var xVar) [intLit 10, intLit 20])))
    checkAlphaEq "walk directly clears shadowed Fix" directFix expectedDirectFix

    let directLet : Expr :=
      IntCasePrune.walk [] []
        (.Let [(xVar, intLit 1, false), (xVar, unApp .UnIData (dataLit (.I 0)), false)]
          (.Case (.Var xVar) [intLit 10, intLit 20]))
    let expectedDirectLet : Expr :=
      .Let [(xVar, intLit 1, false), (xVar, unApp .UnIData (dataLit (.I 0)), false)]
        (.Case (.Var xVar) [intLit 10, intLit 20])
    checkAlphaEq "walk directly clears shadowed Let" directLet expectedDirectLet

    let directCaseLam : Expr :=
      IntCasePrune.walk [] []
        (.Let [(xVar, intLit 1, false)]
          (.Case (.Constr 0 [intLit 0])
            [ .Lam xVar (.Case (.Var xVar) [intLit 10, intLit 20]) ]))
    let expectedDirectCaseLam : Expr :=
      .Let [(xVar, intLit 1, false)]
        (.Case (.Constr 0 [intLit 0])
          [ .Lam xVar (.Case (.Var xVar) [intLit 10, intLit 20]) ])
    checkAlphaEq "walk directly clears shadowed Case lambda" directCaseLam expectedDirectCaseLam

  test "idempotency_and_fix" do
    let fVar := v 40 "f"
    let nVar := v 41 "n"
    let dVar := v 42 "d"
    let xVar := v 43 "x"
    -- Recursive Fix with integer Case pruning inside
    let eFix : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.App
          (.Fix fVar (.Lam nVar
            (.Case (binApp .EqualsInteger (.Var nVar) (intLit 0))
              [ .Case (binApp .LessThanInteger (intLit 0) (.Var xVar))
                  [ traceExpr "nonpos" (intLit 99)
                  , .Case (.Var xVar)
                      [ traceExpr "dead0" (intLit 0)
                      , .App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1))
                      , traceExpr "two" (intLit 2) ] ]
              , traceExpr "done" (intLit 42) ])))
          (intLit 2)))
    let expectedFix : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.App
          (.Fix fVar (.Lam nVar
            (.Case (binApp .EqualsInteger (.Var nVar) (intLit 0))
              [ .Case (binApp .LessThanInteger (intLit 0) (.Var xVar))
                  [ traceExpr "nonpos" (intLit 99)
                  , .Case (.Var xVar)
                      [ .Error
                      , .App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1))
                      , traceExpr "two" (intLit 2) ] ]
              , traceExpr "done" (intLit 42) ])))
          (intLit 2)))
    checkAlphaEq "fix with int case prune" (pruneIntCases eFix) expectedFix
    checkAppTraceAndNative "fix with int case prune" eFix
      [dataLit (.I 0), dataLit (.I 1), dataLit (.I 2), dataLit (.I 3)]
    checkIdempotent "fix with int case prune" eFix

end Test.MIR.Opt.IntCasePrune
