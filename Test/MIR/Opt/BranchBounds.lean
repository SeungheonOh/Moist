import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.BranchBounds
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.BranchBounds

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.BranchBounds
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

private def binApp (b : BuiltinFun) (l r : Expr) : Expr :=
  .App (.App (.Builtin b) l) r

private def unApp (b : BuiltinFun) (a : Expr) : Expr :=
  .App (.Builtin b) a

private def triApp (b : BuiltinFun) (x y z : Expr) : Expr :=
  .App (.App (.App (.Builtin b) x) y) z

private def sliceExpr (bsExpr : Expr) : Expr :=
  triApp .SliceByteString (intLit 0) (intLit 100) bsExpr

private def f1App (b : BuiltinFun) (a : Expr) : Expr :=
  .App (.Force (.Builtin b)) a

private def intListLit (ns : List Int) : Expr :=
  .Lit (.ConstList intType (ns.map .Integer), .TypeOperator (.TypeList intType))

private def v (uid : Nat) (name : String := "v") : VarId :=
  ⟨uid, .source, name⟩

private def bigInt : Int := ((2 ^ 64 : Nat) : Int) + 7

private def hugeBS : ByteArray :=
  ByteArray.mk (Array.replicate 65537 0x41)

private def smallBS1 : ByteArray := ByteArray.mk #[0x01, 0x02]
private def smallBS2 : ByteArray := ByteArray.mk #[0x03, 0x04]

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
  let optimized := simplifyBranchBounds original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyBranchBounds fn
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
  let once := simplifyBranchBounds e
  let twice := simplifyBranchBounds once
  checkAlphaEq s!"{label}/idempotent" twice once

def tests : TestTree := suite "branch-bounds" do
  test "seeded_length_count_ffs_index_array_positive" do
    -- LengthOfByteString: 0 ≤ len ≤ 65536 (when input is universalBoundedByteString)
    let lenVar := v 1 "len"
    let sVar := v 2 "s"
    let eLen : Expr :=
      .Lam sVar (.Let [(lenVar, unApp .LengthOfByteString (binApp .ReplicateByte (.Var sVar) (intLit 0x41)), false)]
        (.Constr 0
          [ binApp .LessThanInteger (.Var lenVar) (intLit 0)
          , binApp .LessThanEqualsInteger (intLit 0) (.Var lenVar)
          , binApp .LessThanEqualsInteger (.Var lenVar) (intLit 65536) ]))
    let expectedLen : Expr :=
      .Lam sVar (.Let [(lenVar, unApp .LengthOfByteString (binApp .ReplicateByte (.Var sVar) (intLit 0x41)), false)]
        (.Constr 0 [boolLit false, boolLit true, boolLit true]))
    checkAlphaEq "lengthOfByteString(replicateByte)" (simplifyBranchBounds eLen) expectedLen
    checkAppTraceAndNative "lengthOfByteString(replicateByte)" eLen [intLit 0, intLit 5, intLit (-1)]

    -- CountSetBits on ReplicateByte: 0 ≤ c ≤ 524288
    let cVar := v 3 "cnt"
    let nVar := v 4 "n"
    let eCount : Expr :=
      .Lam nVar (.Let [(cVar, unApp .CountSetBits (binApp .ReplicateByte (.Var nVar) (intLit 0xff)), false)]
        (.Constr 0
          [ binApp .LessThanInteger (.Var cVar) (intLit 0)
          , binApp .LessThanEqualsInteger (.Var cVar) (intLit 524288) ]))
    let expectedCount : Expr :=
      .Lam nVar (.Let [(cVar, unApp .CountSetBits (binApp .ReplicateByte (.Var nVar) (intLit 0xff)), false)]
        (.Constr 0 [boolLit false, boolLit true]))
    checkAlphaEq "countSetBits(replicateByte)" (simplifyBranchBounds eCount) expectedCount
    checkAppTraceAndNative "countSetBits(replicateByte)" eCount [intLit 0, intLit 4, intLit (-1)]

    -- FindFirstSetBit on ByteString literal: -1 ≤ ffs ≤ 524287
    let ffsVar := v 5 "ffs"
    let eFfs : Expr :=
      .Let [(ffsVar, unApp .FindFirstSetBit (bsLit smallBS1), false)]
        (.Constr 0
          [ binApp .LessThanInteger (.Var ffsVar) (intLit (-1))
          , binApp .LessThanEqualsInteger (intLit (-1)) (.Var ffsVar)
          , binApp .LessThanEqualsInteger (.Var ffsVar) (intLit 524287) ])
    let expectedFfs : Expr :=
      .Let [(ffsVar, unApp .FindFirstSetBit (bsLit smallBS1), false)]
        (.Constr 0 [boolLit false, boolLit true, boolLit true])
    checkAlphaEq "findFirstSetBit(bsLit)" (simplifyBranchBounds eFfs) expectedFfs
    checkTraceAndNative "findFirstSetBit(bsLit)" eFfs

    -- IndexByteString: 0 ≤ byte ≤ 255
    let idxVar := v 6 "idx"
    let bVar := v 7 "bs"
    let eIdx : Expr :=
      .Lam bVar (.Let [(idxVar, binApp .IndexByteString (.Var bVar) (intLit 0), false)]
        (.Constr 0
          [ binApp .LessThanInteger (.Var idxVar) (intLit 0)
          , binApp .LessThanEqualsInteger (.Var idxVar) (intLit 255)
          , binApp .EqualsInteger (.Var idxVar) (intLit 256) ]))
    let expectedIdx : Expr :=
      .Lam bVar (.Let [(idxVar, binApp .IndexByteString (.Var bVar) (intLit 0), false)]
        (.Constr 0 [boolLit false, boolLit true, boolLit false]))
    checkAlphaEq "indexByteString" (simplifyBranchBounds eIdx) expectedIdx
    checkAppTraceAndNative "indexByteString" eIdx [bsLit smallBS1, bsLit ByteArray.empty]

    -- LengthOfArray on ListToArray: 0 ≤ arrlen ≤ 2^64 - 1
    let aVar := v 8 "arrlen"
    let eArr : Expr :=
      .Let [(aVar, f1App .LengthOfArray (f1App .ListToArray (intListLit [10, 20, 30])), false)]
        (.Constr 0
          [ binApp .LessThanInteger (.Var aVar) (intLit 0)
          , binApp .LessThanEqualsInteger (intLit 0) (.Var aVar) ])
    let expectedArr : Expr :=
      .Let [(aVar, f1App .LengthOfArray (f1App .ListToArray (intListLit [10, 20, 30])), false)]
        (.Constr 0 [boolLit false, boolLit true])
    checkAlphaEq "lengthOfArray(listToArray)" (simplifyBranchBounds eArr) expectedArr
    checkTraceAndNative "lengthOfArray(listToArray)" eArr

  test "transitive_int_bounds_and_reversed_order" do
    -- Case (x < 10) [..., Case (x <= 9) [...]] and reversed: 10 < x -> 11 <= x
    let bsVar := v 10 "bs"
    let xVar := v 11 "x"
    let eTrans : Expr :=
      .Lam bsVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var bsVar)), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 10))
          [ binApp .LessThanEqualsInteger (intLit 10) (.Var xVar)
          , .Constr 0
              [ binApp .LessThanEqualsInteger (.Var xVar) (intLit 9)
              , binApp .EqualsInteger (.Var xVar) (intLit 10) ] ]))
    let expectedTrans : Expr :=
      .Lam bsVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var bsVar)), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 10))
          [ boolLit true
          , .Constr 0 [boolLit true, boolLit false] ]))
    checkAlphaEq "transitive x < 10 -> x <= 9" (simplifyBranchBounds eTrans) expectedTrans
    checkAppTraceAndNative "transitive x < 10" eTrans [bsLit smallBS1, bsLit (ByteArray.mk (Array.replicate 16 0x41))]

    -- Reversed comparison: 5 < x -> x >= 6 and !(x <= 5), plus falseAlt -> x <= 5
    let eRev : Expr :=
      .Lam bsVar (.Let [(xVar, binApp .IndexByteString (.Var bsVar) (intLit 0), false)]
        (.Case (binApp .LessThanInteger (intLit 5) (.Var xVar))
          [ binApp .LessThanEqualsInteger (.Var xVar) (intLit 5)
          , .Constr 0
              [ binApp .LessThanEqualsInteger (intLit 6) (.Var xVar)
              , binApp .LessThanEqualsInteger (.Var xVar) (intLit 5) ] ]))
    let expectedRev : Expr :=
      .Lam bsVar (.Let [(xVar, binApp .IndexByteString (.Var bsVar) (intLit 0), false)]
        (.Case (binApp .LessThanInteger (intLit 5) (.Var xVar))
          [ boolLit true
          , .Constr 0 [boolLit true, boolLit false] ]))
    checkAlphaEq "reversed 5 < x" (simplifyBranchBounds eRev) expectedRev
    checkAppTraceAndNative "reversed 5 < x" eRev [bsLit smallBS1, bsLit (ByteArray.mk #[42])]

  test "false_alt_disequality_and_endpoint_tightening" do
    -- x == 0 in falseAlt => x != 0; combined with 0 <= x (LengthOfByteString) => 1 <= x!
    let sVar := v 20 "s"
    let xVar := v 21 "x"
    let eTight : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 0))
          [ .Constr 0
              [ binApp .EqualsInteger (intLit 0) (.Var xVar)
              , binApp .LessThanEqualsInteger (intLit 1) (.Var xVar) ]
          , binApp .EqualsInteger (.Var xVar) (intLit 0) ]))
    let expectedTight : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 0))
          [ .Constr 0 [boolLit false, boolLit true]
          , boolLit true ]))
    checkAlphaEq "tighten 0 <= x ∧ x != 0 -> 1 <= x" (simplifyBranchBounds eTight) expectedTight
    checkAppTraceAndNative "tighten" eTight [bsLit ByteArray.empty, bsLit smallBS1]

    -- Single-alt Case [falseAlt] refines falseAlt!
    let eSingle : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var xVar) (intLit 3))
          [ binApp .LessThanEqualsInteger (intLit 4) (.Var xVar) ]))
    let expectedSingle : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanEqualsInteger (.Var xVar) (intLit 3))
          [ boolLit true ]))
    checkAlphaEq "single-alt falseAlt" (simplifyBranchBounds eSingle) expectedSingle
    checkAppTraceAndNative "single-alt falseAlt" eSingle [bsLit smallBS1, bsLit (ByteArray.mk #[1, 2, 3, 4])]

  test "bytestring_string_data_positive_and_negative" do
    -- ByteString: EqualsByteString positive and negative, both arg orders
    let aVar := v 30 "a"
    let bsVar := v 31 "bs"
    let eBS : Expr :=
      .Lam aVar (.Let [(bsVar, sliceExpr (.Var aVar), false)]
        (.Case (binApp .EqualsByteString (.Var bsVar) (bsLit smallBS1))
          [ binApp .EqualsByteString (bsLit smallBS1) (.Var bsVar)
          , .Constr 0
              [ binApp .EqualsByteString (bsLit smallBS1) (.Var bsVar)
              , binApp .EqualsByteString (.Var bsVar) (bsLit smallBS2) ] ]))
    let expectedBS : Expr :=
      .Lam aVar (.Let [(bsVar, sliceExpr (.Var aVar), false)]
        (.Case (binApp .EqualsByteString (.Var bsVar) (bsLit smallBS1))
          [ boolLit false
          , .Constr 0 [boolLit true, boolLit false] ]))
    checkAlphaEq "EqualsByteString facts" (simplifyBranchBounds eBS) expectedBS
    checkAppTraceAndNative "EqualsByteString facts" eBS [bsLit smallBS1, bsLit smallBS2]

    -- String: EqualsString positive and negative, both arg orders
    let sVar := v 32 "s"
    let eStr : Expr :=
      .Lam aVar (.Let [(sVar, unApp .DecodeUtf8 (unApp .EncodeUtf8 (.Var aVar)), false)]
        (.Case (binApp .EqualsString (strLit "alice") (.Var sVar))
          [ binApp .EqualsString (.Var sVar) (strLit "alice")
          , .Constr 0
              [ binApp .EqualsString (.Var sVar) (strLit "alice")
              , binApp .EqualsString (strLit "bob") (.Var sVar) ] ]))
    let expectedStr : Expr :=
      .Lam aVar (.Let [(sVar, unApp .DecodeUtf8 (unApp .EncodeUtf8 (.Var aVar)), false)]
        (.Case (binApp .EqualsString (strLit "alice") (.Var sVar))
          [ boolLit false
          , .Constr 0 [boolLit true, boolLit false] ]))
    checkAlphaEq "EqualsString facts" (simplifyBranchBounds eStr) expectedStr
    checkAppTraceAndNative "EqualsString facts" eStr [strLit "alice", strLit "bob"]

    -- Data: EqualsData positive and negative, both arg orders
    let dVar := v 33 "d"
    let d1 : Moist.Plutus.Data := .I 1
    let d2 : Moist.Plutus.Data := .I 2
    let eData : Expr :=
      .Lam aVar (.Let [(dVar, unApp .IData (unApp .LengthOfByteString (unApp .EncodeUtf8 (.Var aVar))), false)]
        (.Case (binApp .EqualsData (.Var dVar) (dataLit d1))
          [ binApp .EqualsData (dataLit d1) (.Var dVar)
          , .Constr 0
              [ binApp .EqualsData (dataLit d1) (.Var dVar)
              , binApp .EqualsData (.Var dVar) (dataLit d2) ] ]))
    let expectedData : Expr :=
      .Lam aVar (.Let [(dVar, unApp .IData (unApp .LengthOfByteString (unApp .EncodeUtf8 (.Var aVar))), false)]
        (.Case (binApp .EqualsData (.Var dVar) (dataLit d1))
          [ boolLit false
          , .Constr 0 [boolLit true, boolLit false] ]))
    checkAlphaEq "EqualsData facts" (simplifyBranchBounds eData) expectedData
    checkAppTraceAndNative "EqualsData facts" eData [strLit "a", strLit "ab"]

  test "negative_guards" do
    let sVar := v 40 "s"
    let xVar := v 41 "x"
    -- 1. c.natAbs >= 2^64 in < and <= must NOT simplify or refine
    let eBig : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit bigInt))
          [ binApp .LessThanEqualsInteger (intLit bigInt) (.Var xVar)
          , binApp .LessThanInteger (.Var xVar) (intLit bigInt) ]))
    checkAlphaEq "c >= 2^64 guard unchanged" (simplifyBranchBounds eBig) eBig
    checkAppTraceAndNative "c >= 2^64 guard" eBig [bsLit smallBS1]

    -- 2. bs.size > 65536 in EqualsByteString must NOT refine or simplify
    let bsVar := v 42 "bs"
    let eHugeBS : Expr :=
      .Lam sVar (.Let [(bsVar, sliceExpr (.Var sVar), false)]
        (.Case (binApp .EqualsByteString (.Var bsVar) (bsLit hugeBS))
          [ binApp .EqualsByteString (.Var bsVar) (bsLit hugeBS)
          , binApp .EqualsByteString (.Var bsVar) (bsLit hugeBS) ]))
    checkAlphaEq "bs.size > 65536 guard unchanged" (simplifyBranchBounds eHugeBS) eHugeBS
    checkAppTraceAndNative "bs.size > 65536 guard" eHugeBS [bsLit smallBS1]

    -- 3. UnIData / UnBData / Opaque.hash must NOT be considered bounded
    let dVar := v 43 "d"
    let eUnIData : Expr :=
      .Lam dVar (.Let [(xVar, unApp .UnIData (.Var dVar), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 10))
          [ unitLit
          , binApp .LessThanInteger (.Var xVar) (intLit 20) ]))
    checkAlphaEq "UnIData not boundedIntVal" (simplifyBranchBounds eUnIData) eUnIData

    let eUnBData : Expr :=
      .Lam dVar (.Let [(bsVar, unApp .UnBData (.Var dVar), false)]
        (.Case (binApp .EqualsByteString (.Var bsVar) (bsLit smallBS1))
          [ unitLit
          , binApp .EqualsByteString (.Var bsVar) (bsLit smallBS1) ]))
    checkAlphaEq "UnBData not boundedByteString" (simplifyBranchBounds eUnBData) eUnBData

    let eHash : Expr :=
      .Lam sVar (.Let [(bsVar, unApp .Sha2_256 (unApp .EncodeUtf8 (.Var sVar)), false)]
        (.Case (binApp .EqualsByteString (.Var bsVar) (bsLit smallBS1))
          [ unitLit
          , binApp .EqualsByteString (.Var bsVar) (bsLit smallBS1) ]))
    checkAlphaEq "Sha2_256 (Opaque.hash) excluded from boundedByteString"
      (simplifyBranchBounds eHash) eHash

    -- 4. Shadowed binders clear intBounds, constFacts, and Γ
    -- Note: uniqueOptimizationBinders renames inner shadowed binders, which also isolates them;
    -- we test both same-VarId shadowing AND verify walk directly clears shadowed facts.
    let eShadowLam : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 1))
          [ unitLit
          , .Lam xVar (binApp .EqualsInteger (.Var xVar) (intLit 1)) ]))
    let optShadow := simplifyBranchBounds eShadowLam
    -- The inner `.EqualsInteger` inside `.Lam` MUST NOT be simplified to `boolLit true`.
    checkAlphaEq "shadowed lam binder unchanged" optShadow eShadowLam
    checkAppTraceAndNative "shadowed lam binder" eShadowLam [bsLit smallBS1]
    checkIdempotent "shadowed lam binder" eShadowLam
    -- Also test `BranchBounds.walk` directly without `uniqueOptimizationBinders` to prove clearing
    let directShadow : Expr :=
      BranchBounds.walk [] [] []
        (.Let [(xVar, unApp .LengthOfByteString (bsLit smallBS1), false)]
          (.Case (binApp .EqualsInteger (.Var xVar) (intLit 2))
            [ unitLit
            , .Lam xVar (binApp .EqualsInteger (.Var xVar) (intLit 2)) ]))
    let expectedDirectShadow : Expr :=
      .Let [(xVar, unApp .LengthOfByteString (bsLit smallBS1), false)]
        (.Case (binApp .EqualsInteger (.Var xVar) (intLit 2))
          [ unitLit
          , .Lam xVar (binApp .EqualsInteger (.Var xVar) (intLit 2)) ])
    checkAlphaEq "walk directly clears shadowed Lam binder" directShadow expectedDirectShadow

    -- 5. Case with alts.length > 2 must NOT refine
    let eThreeAlts : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.Case (binApp .LessThanInteger (.Var xVar) (intLit 5))
          [ binApp .LessThanInteger (.Var xVar) (intLit 5)
          , binApp .LessThanInteger (.Var xVar) (intLit 5)
          , unitLit ]))
    checkAlphaEq "alts.length > 2 does not refine" (simplifyBranchBounds eThreeAlts) eThreeAlts

  test "idempotency_and_fix" do
    let fVar := v 50 "f"
    let nVar := v 51 "n"
    let xVar := v 52 "x"
    let sVar := v 53 "s"
    -- Recursive Fix with branch bounds inside
    let eFix : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.App
          (.Fix fVar (.Lam nVar
            (.Case (binApp .EqualsInteger (.Var nVar) (intLit 0))
              [ .Case (binApp .LessThanInteger (.Var xVar) (intLit 5))
                  [ .App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1))
                  , binApp .LessThanEqualsInteger (.Var xVar) (intLit 4) ]
              , boolLit true ])))
          (intLit 2)))
    let expectedFix : Expr :=
      .Lam sVar (.Let [(xVar, unApp .LengthOfByteString (sliceExpr (.Var sVar)), false)]
        (.App
          (.Fix fVar (.Lam nVar
            (.Case (binApp .EqualsInteger (.Var nVar) (intLit 0))
              [ .Case (binApp .LessThanInteger (.Var xVar) (intLit 5))
                  [ .App (.Var fVar) (binApp .SubtractInteger (.Var nVar) (intLit 1))
                  , boolLit true ]
              , boolLit true ])))
          (intLit 2)))
    checkAlphaEq "fix with branch bounds" (simplifyBranchBounds eFix) expectedFix
    checkAppTraceAndNative "fix with branch bounds" eFix [bsLit smallBS1, bsLit (ByteArray.mk (Array.replicate 10 0x41))]
    checkIdempotent "fix with branch bounds" eFix

end Test.MIR.Opt.BranchBounds
