import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ByteLengthBounds
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ByteLengthBounds

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ByteLengthBounds
open Moist.Plutus.Term Test.MIR Test.Framework

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def bsLit (bytes : List UInt8) : Expr :=
  .Lit (.ByteString ⟨bytes.toArray⟩, .AtomicType .TypeByteString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def unitLit : Expr :=
  .Lit (.Unit, .AtomicType .TypeUnit)

private def binApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def unApp (builtin : BuiltinFun) (arg : Expr) : Expr :=
  .App (.Builtin builtin) arg

private def triApp (builtin : BuiltinFun) (a b c : Expr) : Expr :=
  .App (.App (.App (.Builtin builtin) a) b) c

private def lenBs (bs : Expr) : Expr := unApp .LengthOfByteString bs
private def cntBs (bs : Expr) : Expr := unApp .CountSetBits bs
private def ffsBs (bs : Expr) : Expr := unApp .FindFirstSetBit bs

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

private def v (uid : Nat) (name : String := "v") : VarId :=
  ⟨uid, .source, name⟩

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
  let optimized := simplifyByteLengthBounds original
  let origTrace ← Soundness.tracedObservation original
  let optTrace ← Soundness.tracedObservation optimized
  checkEq s!"{label}/trace" optTrace origTrace
  let origTerm ← requireTerm (lowerExpr original)
  let optTerm ← requireTerm (lowerExpr optimized)
  checkEq s!"{label}/native" (← observeNative optTerm) (← observeNative origTerm)

private def checkAppTraceAndNative (label : String) (fn : Expr) (args : List Expr) : IO Unit := do
  let optFn := simplifyByteLengthBounds fn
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

private def checkIdempotent (label : String) (expr : Expr) : IO Unit := do
  let once := simplifyByteLengthBounds expr
  let twice := simplifyByteLengthBounds once
  checkAlphaEq s!"{label}/idempotent" twice once

def tests : TestTree := suite "byte-length-bounds" do
  test "rule1_lengthOfByteString_negative_bounds" do
    let bigNeg : Int := -(((2 ^ 64 : Nat) : Int) - 1)
    let bsVar := v 1 "bs"
    let sVar := v 2 "s"

    -- Direct ByteString literal (all 4 forms)
    let directExpr : Expr :=
      .Constr 0
        [ binApp .LessThanInteger (intLit (-1)) (lenBs (bsLit []))
        , binApp .LessThanEqualsInteger (lenBs (bsLit [1, 2, 3])) (intLit (-1))
        , binApp .EqualsInteger (lenBs (bsLit [1])) (intLit (-5))
        , binApp .EqualsInteger (intLit bigNeg) (lenBs (bsLit [1, 2])) ]
    checkAlphaEq "length direct lit"
      (simplifyByteLengthBounds directExpr)
      (.Constr 0 [boolLit true, boolLit false, boolLit false, boolLit false])
    checkIdempotent "length direct lit" directExpr
    checkTraceAndNative "length direct lit" directExpr

    -- Let-bound Var from EncodeUtf8 (on bounded string / Case of bounded strings), ReplicateByte, SliceByteString, and Case of bounded BS
    let boundVarExpr : Expr :=
      .Lam c (.Let
        [ (sVar, .Case (.Var c) [strLit "ada", strLit "cardano"], false)
        , (bsVar, unApp .EncodeUtf8 (.Var sVar), false) ]
        (.Constr 0
          [ binApp .LessThanInteger (intLit (-1)) (lenBs (.Var bsVar))
          , binApp .LessThanEqualsInteger (lenBs (.Var bsVar)) (intLit (-10))
          , binApp .EqualsInteger (lenBs (.Var bsVar)) (intLit (-1))
          , binApp .EqualsInteger (intLit (-99)) (lenBs (.Var bsVar)) ]))
    let expectedBound : Expr :=
      .Lam c (.Let
        [ (sVar, .Case (.Var c) [strLit "ada", strLit "cardano"], false)
        , (bsVar, unApp .EncodeUtf8 (.Var sVar), false) ]
        (.Constr 0 [boolLit true, boolLit false, boolLit false, boolLit false]))
    checkAlphaEq "length encodeUtf8 var" (simplifyByteLengthBounds boundVarExpr) expectedBound
    checkIdempotent "length encodeUtf8 var" boundVarExpr
    checkAppTraceAndNative "length encodeUtf8 var" boundVarExpr [boolLit false, boolLit true]

    let repSliceCaseExpr : Expr :=
      .Lam a (.Let
        [ (b, triApp .SliceByteString (intLit 0) (intLit 4) (.Var a), false)
        , (c, binApp .ReplicateByte (intLit 8) (intLit 0x41), false)
        , (x, .Case (boolLit true) [.Var b, .Var c], false) ]
        (binApp .LessThanInteger (intLit (-3)) (lenBs (.Var x))))
    let expectedRepSliceCase : Expr :=
      .Lam a (.Let
        [ (b, triApp .SliceByteString (intLit 0) (intLit 4) (.Var a), false)
        , (c, binApp .ReplicateByte (intLit 8) (intLit 0x41), false)
        , (x, .Case (boolLit true) [.Var b, .Var c], false) ]
        (boolLit true))
    checkAlphaEq "length case(slice, replicate)" (simplifyByteLengthBounds repSliceCaseExpr) expectedRepSliceCase
    checkAppTraceAndNative "length case(slice, replicate)" repSliceCaseExpr [bsLit [], bsLit [1, 2, 3, 4, 5]]

  test "rule2_countSetBits_negative_bounds" do
    let bigNeg : Int := -(((2 ^ 64 : Nat) : Int) - 1)
    let directExpr : Expr :=
      .Constr 0
        [ binApp .LessThanInteger (intLit (-1)) (cntBs (bsLit []))
        , binApp .LessThanEqualsInteger (cntBs (bsLit [0xff, 0x0f])) (intLit (-1))
        , binApp .EqualsInteger (cntBs (bsLit [0x01])) (intLit (-42))
        , binApp .EqualsInteger (intLit bigNeg) (cntBs (bsLit [])) ]
    checkAlphaEq "countSetBits direct lit"
      (simplifyByteLengthBounds directExpr)
      (.Constr 0 [boolLit true, boolLit false, boolLit false, boolLit false])
    checkIdempotent "countSetBits direct lit" directExpr
    checkTraceAndNative "countSetBits direct lit" directExpr

    let varExpr : Expr :=
      .Lam a (.Let
        [ (x, triApp .SliceByteString (intLit 0) (intLit 16) (.Var a), false) ]
        (.Constr 0
          [ binApp .LessThanInteger (intLit (-2)) (cntBs (.Var x))
          , binApp .LessThanEqualsInteger (cntBs (.Var x)) (intLit (-1))
          , binApp .EqualsInteger (cntBs (.Var x)) (intLit (-1))
          , binApp .EqualsInteger (intLit (-7)) (cntBs (.Var x)) ]))
    let expectedVar : Expr :=
      .Lam a (.Let
        [ (x, triApp .SliceByteString (intLit 0) (intLit 16) (.Var a), false) ]
        (.Constr 0 [boolLit true, boolLit false, boolLit false, boolLit false]))
    checkAlphaEq "countSetBits slice var" (simplifyByteLengthBounds varExpr) expectedVar
    checkIdempotent "countSetBits slice var" varExpr
    checkAppTraceAndNative "countSetBits slice var" varExpr
      [bsLit [], bsLit [0xff, 0x00, 0xaa], bsLit (List.replicate 20 0x55)]

  test "rule3_findFirstSetBit_bounds" do
    let bigNeg : Int := -(((2 ^ 64 : Nat) : Int) - 1)

    -- Subcase k ≤ -1 (including k = -1 on empty bs where ffs = -1, and non-empty bs where ffs ≥ 0)
    let leNegOneExpr : Expr :=
      .Constr 0
        [ binApp .LessThanInteger (ffsBs (bsLit [])) (intLit (-1))
        , binApp .LessThanEqualsInteger (intLit (-1)) (ffsBs (bsLit []))
        , binApp .LessThanInteger (ffsBs (bsLit [0x00, 0x04])) (intLit (-1))
        , binApp .LessThanEqualsInteger (intLit (-1)) (ffsBs (bsLit [0x00, 0x04]))
        , binApp .LessThanInteger (ffsBs (bsLit [])) (intLit (-5))
        , binApp .LessThanEqualsInteger (intLit bigNeg) (ffsBs (bsLit [0x01])) ]
    checkAlphaEq "findFirstSetBit k <= -1"
      (simplifyByteLengthBounds leNegOneExpr)
      (.Constr 0 [boolLit false, boolLit true, boolLit false, boolLit true, boolLit false, boolLit true])
    checkIdempotent "findFirstSetBit k <= -1" leNegOneExpr
    checkTraceAndNative "findFirstSetBit k <= -1" leNegOneExpr

    -- Subcase k < -1 (all 4 forms)
    let ltNegOneExpr : Expr :=
      .Constr 0
        [ binApp .LessThanInteger (intLit (-2)) (ffsBs (bsLit []))
        , binApp .LessThanEqualsInteger (ffsBs (bsLit [])) (intLit (-2))
        , binApp .EqualsInteger (ffsBs (bsLit [])) (intLit (-2))
        , binApp .EqualsInteger (intLit (-2)) (ffsBs (bsLit [0x80]))
        , binApp .LessThanInteger (intLit bigNeg) (ffsBs (bsLit [0x00])) ]
    checkAlphaEq "findFirstSetBit k < -1"
      (simplifyByteLengthBounds ltNegOneExpr)
      (.Constr 0 [boolLit true, boolLit false, boolLit false, boolLit false, boolLit true])
    checkIdempotent "findFirstSetBit k < -1" ltNegOneExpr
    checkTraceAndNative "findFirstSetBit k < -1" ltNegOneExpr

    -- Open lambda with Let-bound SliceByteString covering both k = -1 and k < -1
    let openFfsExpr : Expr :=
      .Lam a (.Let
        [ (x, triApp .SliceByteString (intLit 0) (intLit 8) (.Var a), false) ]
        (.Constr 0
          [ binApp .LessThanInteger (ffsBs (.Var x)) (intLit (-1))
          , binApp .LessThanEqualsInteger (intLit (-1)) (ffsBs (.Var x))
          , binApp .LessThanInteger (intLit (-2)) (ffsBs (.Var x))
          , binApp .LessThanEqualsInteger (ffsBs (.Var x)) (intLit (-2))
          , binApp .EqualsInteger (ffsBs (.Var x)) (intLit (-3))
          , binApp .EqualsInteger (intLit (-3)) (ffsBs (.Var x)) ]))
    let expectedOpenFfs : Expr :=
      .Lam a (.Let
        [ (x, triApp .SliceByteString (intLit 0) (intLit 8) (.Var a), false) ]
        (.Constr 0 [boolLit false, boolLit true, boolLit true, boolLit false, boolLit false, boolLit false]))
    checkAlphaEq "findFirstSetBit open slice" (simplifyByteLengthBounds openFfsExpr) expectedOpenFfs
    checkAppTraceAndNative "findFirstSetBit open slice" openFfsExpr
      [bsLit [], bsLit [0x00, 0x00], bsLit [0x01, 0x00]]

  test "negative_guards" do
    let tooNeg : Int := -((2 ^ 64 : Nat) : Int)
    let hugeBs := bsLit (List.replicate 65537 0x41)
    let smallBs := bsLit [1, 2, 3]

    -- k >= 0 on LengthOfByteString & CountSetBits (all 4 shapes)
    let lenZeroLt := binApp .LessThanInteger (intLit 0) (lenBs smallBs)
    let lenZeroLe := binApp .LessThanEqualsInteger (lenBs smallBs) (intLit 0)
    let lenZeroEq1 := binApp .EqualsInteger (lenBs smallBs) (intLit 0)
    let lenPosEq2 := binApp .EqualsInteger (intLit 1) (lenBs smallBs)
    let cntZeroLt := binApp .LessThanInteger (intLit 0) (cntBs smallBs)
    let cntZeroLe := binApp .LessThanEqualsInteger (cntBs smallBs) (intLit 0)
    let cntZeroEq1 := binApp .EqualsInteger (cntBs smallBs) (intLit 0)
    let cntPosEq2 := binApp .EqualsInteger (intLit 2) (cntBs smallBs)

    -- k = -1 on FindFirstSetBit for < (k < ffs), <= (ffs <= k), == (both orders), and k = 0 for <=/-1<
    let ffsNegOneLt := binApp .LessThanInteger (intLit (-1)) (ffsBs smallBs)
    let ffsNegOneLe := binApp .LessThanEqualsInteger (ffsBs smallBs) (intLit (-1))
    let ffsNegOneEq1 := binApp .EqualsInteger (ffsBs smallBs) (intLit (-1))
    let ffsNegOneEq2 := binApp .EqualsInteger (intLit (-1)) (ffsBs smallBs)
    let ffsZeroLt := binApp .LessThanInteger (ffsBs smallBs) (intLit 0)
    let ffsZeroLe := binApp .LessThanEqualsInteger (intLit 0) (ffsBs smallBs)

    -- k.natAbs >= 2^64 across all 3 rule groups
    let lenTooNegLt := binApp .LessThanInteger (intLit tooNeg) (lenBs smallBs)
    let lenTooNegLe := binApp .LessThanEqualsInteger (lenBs smallBs) (intLit tooNeg)
    let lenTooNegEq := binApp .EqualsInteger (lenBs smallBs) (intLit tooNeg)
    let cntTooNegLt := binApp .LessThanInteger (intLit tooNeg) (cntBs smallBs)
    let ffsTooNegLt1 := binApp .LessThanInteger (ffsBs smallBs) (intLit tooNeg)
    let ffsTooNegLe1 := binApp .LessThanEqualsInteger (intLit tooNeg) (ffsBs smallBs)
    let ffsTooNegLt2 := binApp .LessThanInteger (intLit tooNeg) (ffsBs smallBs)
    let ffsTooNegEq := binApp .EqualsInteger (intLit tooNeg) (ffsBs smallBs)

    -- UnBData and Opaque.hash excluded from boundedByteString
    let unBDataLen := Expr.Lam d (.Let [(x, unApp .UnBData (.Var d), false)]
      (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var x))))
    let unBDataCnt := Expr.Lam d (.Let [(x, unApp .UnBData (.Var d), false)]
      (binApp .LessThanEqualsInteger (cntBs (.Var x)) (intLit (-1))))
    let unBDataFfs := Expr.Lam d (.Let [(x, unApp .UnBData (.Var d), false)]
      (binApp .LessThanEqualsInteger (intLit (-1)) (ffsBs (.Var x))))
    let sha256Len := Expr.Lam a (.Let [(x, unApp .Sha2_256 (.Var a), false)]
      (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var x))))
    let sha3Cnt := Expr.Lam a (.Let [(x, unApp .Sha3_256 (.Var a), false)]
      (binApp .EqualsInteger (cntBs (.Var x)) (intLit (-1))))
    let blake2bFfs := Expr.Lam a (.Let [(x, unApp .Blake2b_256 (.Var a), false)]
      (binApp .LessThanInteger (ffsBs (.Var x)) (intLit (-1))))
    let keccakLen := Expr.Lam a (.Let [(x, unApp .Keccak_256 (.Var a), false)]
      (binApp .LessThanEqualsInteger (lenBs (.Var x)) (intLit (-1))))
    let ripemdFfs := Expr.Lam a (.Let [(x, unApp .Ripemd_160 (.Var a), false)]
      (binApp .EqualsInteger (intLit (-2)) (ffsBs (.Var x))))

    -- Oversized literal (> 65536), unknown Lam var, non-total direct App, tracing bs
    let hugeLen := binApp .LessThanInteger (intLit (-1)) (lenBs hugeBs)
    let hugeCnt := binApp .LessThanInteger (intLit (-1)) (cntBs hugeBs)
    let hugeFfs := binApp .LessThanEqualsInteger (intLit (-1)) (ffsBs hugeBs)
    let unknownEncodeUtf8 := Expr.Lam a (.Let [(x, unApp .EncodeUtf8 (.Var a), false)]
      (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var x))))
    let unknownLam := Expr.Lam x (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var x)))
    let directApp := Expr.Lam a (binApp .LessThanInteger (intLit (-1))
      (lenBs (triApp .SliceByteString (intLit 0) (intLit 4) (.Var a))))
    let tracedBs := binApp .LessThanInteger (intLit (-1))
      (lenBs (.Case (traced "obs" (boolLit true)) [bsLit [1], bsLit [2]]))
    let tracedFfs := binApp .LessThanEqualsInteger (intLit (-1))
      (ffsBs (traced "obs-ffs" (bsLit [1])))

    for (label, expr) in [
        ("len k=0 lt", lenZeroLt),
        ("len k=0 le", lenZeroLe),
        ("len k=0 eq1", lenZeroEq1),
        ("len k=1 eq2", lenPosEq2),
        ("cnt k=0 lt", cntZeroLt),
        ("cnt k=0 le", cntZeroLe),
        ("cnt k=0 eq1", cntZeroEq1),
        ("cnt k=2 eq2", cntPosEq2),
        ("ffs k=-1 lt", ffsNegOneLt),
        ("ffs k=-1 le", ffsNegOneLe),
        ("ffs k=-1 eq1", ffsNegOneEq1),
        ("ffs k=-1 eq2", ffsNegOneEq2),
        ("ffs k=0 lt", ffsZeroLt),
        ("ffs k=0 le", ffsZeroLe),
        ("len |k|=2^64 lt", lenTooNegLt),
        ("len |k|=2^64 le", lenTooNegLe),
        ("len |k|=2^64 eq", lenTooNegEq),
        ("cnt |k|=2^64 lt", cntTooNegLt),
        ("ffs |k|=2^64 ffs<k", ffsTooNegLt1),
        ("ffs |k|=2^64 k<=ffs", ffsTooNegLe1),
        ("ffs |k|=2^64 k<ffs", ffsTooNegLt2),
        ("ffs |k|=2^64 eq", ffsTooNegEq),
        ("UnBData len", unBDataLen),
        ("UnBData cnt", unBDataCnt),
        ("UnBData ffs", unBDataFfs),
        ("Sha2_256 len", sha256Len),
        ("Sha3_256 cnt", sha3Cnt),
        ("Blake2b_256 ffs", blake2bFfs),
        ("Keccak_256 len", keccakLen),
        ("Ripemd_160 ffs", ripemdFfs),
        ("huge bs len", hugeLen),
        ("huge bs cnt", hugeCnt),
        ("huge bs ffs", hugeFfs),
        ("unknown encodeUtf8 lam string", unknownEncodeUtf8),
        ("unknown lam var", unknownLam),
        ("non-total direct slice app", directApp),
        ("traced case bs", tracedBs),
        ("traced ffs bs", tracedFfs) ] do
      checkAlphaEq label (simplifyByteLengthBounds expr) expr
      checkIdempotent label expr

    -- Verify negative guards preserve native/CEK behavior too
    checkTraceAndNative "neg guard ffs k=-1 eq on empty"
      (binApp .EqualsInteger (ffsBs (bsLit [])) (intLit (-1)))
    checkTraceAndNative "neg guard huge bs fails" hugeLen
    checkTraceAndNative "neg guard traced bs preserves trace" tracedBs
    checkAppTraceAndNative "neg guard sha256" sha256Len [bsLit [1, 2, 3]]
    checkAppTraceAndNative "neg guard UnBData" unBDataLen [dataLit (.B ⟨#[1, 2]⟩), dataLit (.I 5)]

  test "shadowed_binders_fix_lam_case_and_idempotency" do
    let vx := v 9401 "x"
    let vd := v 9402 "d"
    let vf := v 9403 "f"
    let vs := v 9404 "s"
    let vy := v 9405 "y"

    -- Let shadowing: outer x is bounded, inner x is UnBData (must NOT fire!)
    let shadowLetUnbound : Expr :=
      .Lam vd (.Let [(vx, bsLit [1, 2], false)]
        (.Let [(vx, unApp .UnBData (.Var vd), false)]
          (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var vx)))))
    checkAlphaEq "let shadow prevents rewrite" (simplifyByteLengthBounds shadowLetUnbound) shadowLetUnbound
    checkIdempotent "let shadow unbound" shadowLetUnbound
    checkAppTraceAndNative "let shadow unbound" shadowLetUnbound
      [dataLit (.B ⟨Array.replicate 65537 0x41⟩), dataLit (.B ⟨#[1]⟩)]

    -- Let shadowing: outer x is UnBData, inner x is bounded (DOES fire!)
    let shadowLetBounded : Expr :=
      .Lam vd (.Let [(vx, unApp .UnBData (.Var vd), false)]
        (.Let [(vx, bsLit [1, 2, 3], false)]
          (binApp .LessThanInteger (intLit (-1)) (cntBs (.Var vx)))))
    let resShadowBounded := simplifyByteLengthBounds shadowLetBounded
    check "let shadow inner bounded fires"
      (match resShadowBounded with
       | .Lam _ (.Let _ (.Let [(_, _, _)] (.Lit (.Bool true, _)))) => true
       | _ => false)
    checkIdempotent "let shadow bounded" shadowLetBounded
    checkAppTraceAndNative "let shadow bounded" shadowLetBounded [dataLit (.B ⟨#[1, 2]⟩), dataLit (.I 0)]

    -- Lam shadowing (both via simplifyByteLengthBounds and direct byteLengthWalk [])
    let shadowLam : Expr :=
      .Let [(vx, bsLit [1, 2], false)]
        (.Lam vx (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var vx))))
    checkAlphaEq "lam shadow unchanged" (simplifyByteLengthBounds shadowLam) shadowLam
    checkAlphaEq "direct walk clears shadowed Lam"
      (ByteLengthBounds.byteLengthWalk [] shadowLam) shadowLam

    -- Fix shadowing (both via simplifyByteLengthBounds and direct byteLengthWalk [])
    let shadowFix : Expr :=
      .Let [(vf, bsLit [1, 2], false)]
        (.Fix vf (.Lam vx (binApp .LessThanEqualsInteger (intLit (-1)) (ffsBs (.Var vf)))))
    checkAlphaEq "fix shadow unchanged" (simplifyByteLengthBounds shadowFix) shadowFix
    checkAlphaEq "direct walk clears shadowed Fix"
      (ByteLengthBounds.byteLengthWalk [] shadowFix) shadowFix

    -- Case lambda arm shadowing: arm 0 shadows vx, arm 1 does not
    let shadowCaseLam : Expr :=
      .Lam vs (.Let [(vx, bsLit [1, 2], false)]
        (.Case (.Var vs)
          [ .Lam vx (binApp .EqualsInteger (lenBs (.Var vx)) (intLit (-1)))
          , .Lam vy (binApp .EqualsInteger (lenBs (.Var vx)) (intLit (-1))) ]))
    let resCaseLam := simplifyByteLengthBounds shadowCaseLam
    check "case lambda arm shadows vx, non-shadowed arm folds"
      (match resCaseLam with
       | .Lam _ (.Let _ (.Case _ [.Lam _ (.App (.App (.Builtin .EqualsInteger) _) _),
                                   .Lam _ (.Lit (.Bool false, _))])) => true
       | _ => false)
    checkIdempotent "case lambda shadow" shadowCaseLam

    -- Direct walk test for Case lambda arm clearing without uniqueOptimizationBinders
    let directCaseShadow :=
      ByteLengthBounds.byteLengthWalk []
        (.Let [(vx, bsLit [1, 2], false)]
          (.Case unitLit
            [ .Lam vx (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var vx))) ]))
    checkAlphaEq "direct walk clears shadowed Case lambda arm"
      directCaseShadow
      (.Let [(vx, bsLit [1, 2], false)]
        (.Case unitLit
          [ .Lam vx (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var vx))) ]))

    -- Recursive Fix program exercising all 3 rule groups + idempotency + native eval
    let fixProg : Expr :=
      .Lam vs (.Let [(vx, triApp .SliceByteString (intLit 0) (intLit 16) (.Var vs), false)]
        (.App
          (.Fix vf (.Lam vy
            (.Case (binApp .EqualsInteger (.Var vy) (intLit 0))
              [ .Case (binApp .LessThanInteger (intLit (-1)) (lenBs (.Var vx)))
                  [ .App (.Var vf) (binApp .SubtractInteger (.Var vy) (intLit 1))
                  , .Constr 0
                      [ binApp .LessThanEqualsInteger (cntBs (.Var vx)) (intLit (-1))
                      , binApp .LessThanEqualsInteger (intLit (-1)) (ffsBs (.Var vx))
                      , binApp .EqualsInteger (intLit (-2)) (ffsBs (.Var vx)) ] ]
              , .Constr 0 [boolLit true, boolLit true, boolLit false] ])))
          (intLit 2)))
    let expectedFix : Expr :=
      .Lam vs (.Let [(vx, triApp .SliceByteString (intLit 0) (intLit 16) (.Var vs), false)]
        (.App
          (.Fix vf (.Lam vy
            (.Case (binApp .EqualsInteger (.Var vy) (intLit 0))
              [ .Case (boolLit true)
                  [ .App (.Var vf) (binApp .SubtractInteger (.Var vy) (intLit 1))
                  , .Constr 0 [boolLit false, boolLit true, boolLit false] ]
              , .Constr 0 [boolLit true, boolLit true, boolLit false] ])))
          (intLit 2)))
    checkAlphaEq "fix prog folds all 3 rule groups" (simplifyByteLengthBounds fixProg) expectedFix
    checkIdempotent "fix prog" fixProg
    checkAppTraceAndNative "fix prog" fixProg [bsLit [], bsLit [0x01, 0x02]]

end Test.MIR.Opt.ByteLengthBounds
