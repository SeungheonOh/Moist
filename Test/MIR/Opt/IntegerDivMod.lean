import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntegerDivMod
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.IntegerDivMod

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def bin (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def bsLit (values : List UInt8) : Expr :=
  .Lit (.ByteString ⟨values.toArray⟩, .AtomicType .TypeByteString)

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

private def idxBs (bs idx : Expr) : Expr :=
  bin .IndexByteString bs idx

private def countSetBits (bs : Expr) : Expr :=
  .App (.Builtin .CountSetBits) bs

private def lenBs (bs : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) bs

private def sliceBs (start len bs : Expr) : Expr :=
  .App (.App (.App (.Builtin .SliceByteString) start) len) bs

private def unIData (d : Expr) : Expr :=
  .App (.Builtin .UnIData) d

private def unBData (d : Expr) : Expr :=
  .App (.Builtin .UnBData) d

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

private def checkSameEval (label : String) (before : Expr) (arguments : List (List Expr)) : IO Unit := do
  let after := simplifyIntDivMod before
  let rawBefore ← requireTerm (lowerExpr before)
  let rawAfter ← requireTerm (lowerExpr after)
  for (args, index) in arguments.zipIdx do
    let loweredArgs ← args.mapM fun arg => requireTerm (lowerExpr arg)
    let appliedBefore := loweredArgs.foldl Term.Apply rawBefore
    let appliedAfter := loweredArgs.foldl Term.Apply rawAfter
    checkEq s!"{label}/{index}/native" (← observeNative appliedAfter) (← observeNative appliedBefore)
    let beforeMir := args.foldl Expr.App before
    let afterMir := args.foldl Expr.App after
    checkEq s!"{label}/{index}/trace"
      (← Soundness.tracedObservation afterMir) (← Soundness.tracedObservation beforeMir)

def tests : TestTree := suite "integer div/mod & cancellation" do
  test "positive_self_div_quot_mod_rem" do
    let vx : VarId := ⟨9400, .source, "x"⟩
    let vy : VarId := ⟨9401, .source, "y"⟩
    let vbs : VarId := ⟨9402, .source, "bs"⟩
    let vflag : VarId := ⟨9403, .source, "flag"⟩

    -- Nonzero literal bound in Γ
    for val in [-9, -1, 1, 7] do
      let wrapLit (e : Expr) : Expr := Expr.Let [(vx, intLit val, false)] e
      checkAlphaEq s!"div x x ({val})" (simplifyIntDivMod (wrapLit (bin .DivideInteger (.Var vx) (.Var vx))))
        (wrapLit (intLit 1))
      checkSameEval s!"div_self_lit_{val}" (wrapLit (bin .DivideInteger (.Var vx) (.Var vx))) [[]]

      checkAlphaEq s!"quot x x ({val})" (simplifyIntDivMod (wrapLit (bin .QuotientInteger (.Var vx) (.Var vx))))
        (wrapLit (intLit 1))
      checkSameEval s!"quot_self_lit_{val}" (wrapLit (bin .QuotientInteger (.Var vx) (.Var vx))) [[]]

      checkAlphaEq s!"mod x x ({val})" (simplifyIntDivMod (wrapLit (bin .ModInteger (.Var vx) (.Var vx))))
        (wrapLit (intLit 0))
      checkSameEval s!"mod_self_lit_{val}" (wrapLit (bin .ModInteger (.Var vx) (.Var vx))) [[]]

      checkAlphaEq s!"rem x x ({val})" (simplifyIntDivMod (wrapLit (bin .RemainderInteger (.Var vx) (.Var vx))))
        (wrapLit (intLit 0))
      checkSameEval s!"rem_self_lit_{val}" (wrapLit (bin .RemainderInteger (.Var vx) (.Var vx))) [[]]

    -- AddInteger (LengthOfByteString bs) k and symmetric k + LengthOfByteString bs
    let wrapLen (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, bin .AddInteger (lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs))) (intLit 1), false)] e)
    checkAlphaEq "div (len+1) (len+1)" (simplifyIntDivMod (wrapLen (bin .DivideInteger (.Var vx) (.Var vx))))
      (wrapLen (intLit 1))
    checkSameEval "div_len_pos" (wrapLen (bin .DivideInteger (.Var vx) (.Var vx))) [[bsLit []], [bsLit [1, 2, 3]]]

    let wrapLenSym (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, bin .AddInteger (intLit 3) (lenBs (bsLit [10, 20])), false)] e)
    checkAlphaEq "mod (3+len) (3+len)" (simplifyIntDivMod (wrapLenSym (bin .ModInteger (.Var vx) (.Var vx))))
      (wrapLenSym (intLit 0))
    checkSameEval "mod_len_sym" (wrapLenSym (bin .ModInteger (.Var vx) (.Var vx))) [[bsLit []]]

    -- AddInteger (CountSetBits bs) k
    let wrapCount (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, bin .AddInteger (countSetBits (sliceBs (intLit 0) (intLit 2) (.Var vbs))) (intLit 2), false)] e)
    checkAlphaEq "quot (count+2) (count+2)" (simplifyIntDivMod (wrapCount (bin .QuotientInteger (.Var vx) (.Var vx))))
      (wrapCount (intLit 1))
    checkSameEval "quot_count_pos" (wrapCount (bin .QuotientInteger (.Var vx) (.Var vx))) [[bsLit []], [bsLit [0xff, 0x0f]]]

    -- AddInteger (IndexByteString bs idx) k
    let wrapIdx (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, bin .AddInteger (idxBs (.Var vbs) (intLit 0)) (intLit 1), false)] e)
    checkAlphaEq "rem (idx+1) (idx+1)" (simplifyIntDivMod (wrapIdx (bin .RemainderInteger (.Var vx) (.Var vx))))
      (wrapIdx (intLit 0))
    checkSameEval "rem_idx_pos" (wrapIdx (bin .RemainderInteger (.Var vx) (.Var vx))) [[bsLit [42]], [bsLit []]]

    -- Case of knownNonZeroBoundedInt + transitive Var in Γ
    let wrapCase (e : Expr) : Expr :=
      Expr.Lam vflag (Expr.Lam vbs
        (Expr.Let [(vx, Expr.Case (.Var vflag)
            [bin .AddInteger (idxBs (.Var vbs) (intLit 0)) (intLit 1), intLit (-5)], false),
          (vy, .Var vx, false)] e))
    checkAlphaEq "div case transitive var" (simplifyIntDivMod (wrapCase (bin .DivideInteger (.Var vy) (.Var vy))))
      (wrapCase (intLit 1))
    checkSameEval "div_case_trans" (wrapCase (bin .DivideInteger (.Var vy) (.Var vy)))
      [[boolLit false, bsLit [9]], [boolLit true, bsLit [9]], [boolLit false, bsLit []]]

  test "positive_zero_numerator" do
    let vx : VarId := ⟨9410, .source, "x"⟩
    let vbs : VarId := ⟨9411, .source, "bs"⟩

    for b in [BuiltinFun.DivideInteger, .QuotientInteger, .ModInteger, .RemainderInteger] do
      let litCase := bin b (intLit 0) (intLit (-7))
      checkAlphaEq s!"0 op -7 ({repr b})" (simplifyIntDivMod litCase) (intLit 0)
      checkSameEval s!"zero_lit_{repr b}" litCase [[]]

      let varCase := Expr.Lam vbs
        (Expr.Let [(vx, bin .AddInteger (lenBs (sliceBs (intLit 0) (intLit 8) (.Var vbs))) (intLit 1), false)]
          (bin b (intLit 0) (.Var vx)))
      let expectedVar := Expr.Lam vbs
        (Expr.Let [(vx, bin .AddInteger (lenBs (sliceBs (intLit 0) (intLit 8) (.Var vbs))) (intLit 1), false)]
          (intLit 0))
      checkAlphaEq s!"0 op x ({repr b})" (simplifyIntDivMod varCase) expectedVar
      checkSameEval s!"zero_var_{repr b}" varCase [[bsLit []], [bsLit [1, 2, 3]]]

  test "positive_nested_mod_and_rem" do
    let vd : VarId := ⟨9420, .source, "d"⟩
    let vbs : VarId := ⟨9421, .source, "bs"⟩

    -- ModInteger (ModInteger x 12) 4 ⟶ ModInteger x 4 (for arbitrary x, including unIData & traced)
    let modDvd := Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit 12)) (intLit 4))
    checkAlphaEq "mod (mod (unIData d) 12) 4" (simplifyIntDivMod modDvd)
      (Expr.Lam vd (bin .ModInteger (unIData (.Var vd)) (intLit 4)))
    checkSameEval "mod_dvd" modDvd
      [[dataLit (.I 25)], [dataLit (.I (-25))], [dataLit (.I 0)], [dataLit (.I (-12))],
       [dataLit (.B ⟨#[1]⟩)], [dataLit (.I ((2 ^ 262144 : Nat) : Int))]]

    -- ModInteger (ModInteger x (-7)) (-7) ⟶ ModInteger x (-7) (k1 == k2 < 0)
    let modEqNeg := Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit (-7))) (intLit (-7)))
    checkAlphaEq "mod (mod x -7) -7" (simplifyIntDivMod modEqNeg)
      (Expr.Lam vd (bin .ModInteger (unIData (.Var vd)) (intLit (-7))))
    checkSameEval "mod_eq_neg" modEqNeg
      [[dataLit (.I 17)], [dataLit (.I (-17))], [dataLit (.I 0)], [dataLit (.I (-7))]]

    -- ModInteger with traced arbitrary x
    let modTraced := bin .ModInteger (bin .ModInteger (traced "M" (intLit (-23))) (intLit 10)) (intLit 5)
    checkAlphaEq "mod (mod (trace) 10) 5" (simplifyIntDivMod modTraced)
      (bin .ModInteger (traced "M" (intLit (-23))) (intLit 5))
    checkSameEval "mod_traced" modTraced [[]]

    -- RemainderInteger (RemainderInteger x k1) k2 with k1.tmod k2 == 0 across signs
    for (k1, k2) in [(12, 4), (-12, 4), (12, -4), (-12, -4), (-5, -5)] do
      let remNest := Expr.Lam vd (bin .RemainderInteger (bin .RemainderInteger (unIData (.Var vd)) (intLit k1)) (intLit k2))
      checkAlphaEq s!"rem (rem x {k1}) {k2}" (simplifyIntDivMod remNest)
        (Expr.Lam vd (bin .RemainderInteger (unIData (.Var vd)) (intLit k2)))
      checkSameEval s!"rem_nest_{k1}_{k2}" remNest
        [[dataLit (.I 27)], [dataLit (.I (-27))], [dataLit (.I 0)], [dataLit (.I 12)],
         [dataLit (.B ⟨#[1]⟩)], [dataLit (.I ((2 ^ 262144 : Nat) : Int))]]

    -- RemainderInteger on impure IndexByteString
    let remIdx := Expr.Lam vbs (bin .RemainderInteger (bin .RemainderInteger (idxBs (.Var vbs) (intLit 0)) (intLit 6)) (intLit 3))
    checkAlphaEq "rem (rem (idx) 6) 3" (simplifyIntDivMod remIdx)
      (Expr.Lam vbs (bin .RemainderInteger (idxBs (.Var vbs) (intLit 0)) (intLit 3)))
    checkSameEval "rem_idx" remIdx [[bsLit [7]], [bsLit []]]

  test "positive_cancellation_and_mul_neg" do
    let vx : VarId := ⟨9430, .source, "x"⟩
    let vy : VarId := ⟨9431, .source, "y"⟩
    let vbs : VarId := ⟨9432, .source, "bs"⟩
    let wrapVars (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false),
        (vy, countSetBits (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)] e)

    -- SubtractInteger (AddInteger x y) y ⟶ x (both Var y and Lit y, including impure boundedIntVal x)
    let subAddR := wrapVars (bin .SubtractInteger (bin .AddInteger (.Var vx) (.Var vy)) (.Var vy))
    checkAlphaEq "(x + y) - y" (simplifyIntDivMod subAddR) (wrapVars (.Var vx))
    checkSameEval "sub_add_r" subAddR [[bsLit [11, 22]]]

    let subAddRLit := Expr.Lam vbs (bin .SubtractInteger (bin .AddInteger (idxBs (.Var vbs) (intLit 0)) (intLit 42)) (intLit 42))
    checkAlphaEq "(idx + 42) - 42" (simplifyIntDivMod subAddRLit) (Expr.Lam vbs (idxBs (.Var vbs) (intLit 0)))
    checkSameEval "sub_add_r_lit" subAddRLit [[bsLit [7]], [bsLit []]]

    -- SubtractInteger (AddInteger y x) y ⟶ x
    let subAddL := wrapVars (bin .SubtractInteger (bin .AddInteger (.Var vy) (.Var vx)) (.Var vy))
    checkAlphaEq "(y + x) - y" (simplifyIntDivMod subAddL) (wrapVars (.Var vx))
    checkSameEval "sub_add_l" subAddL [[bsLit [11, 22]]]

    -- AddInteger (SubtractInteger x y) y ⟶ x
    let addSubL := wrapVars (bin .AddInteger (bin .SubtractInteger (.Var vx) (.Var vy)) (.Var vy))
    checkAlphaEq "(x - y) + y" (simplifyIntDivMod addSubL) (wrapVars (.Var vx))
    checkSameEval "add_sub_l" addSubL [[bsLit [11, 22]]]

    -- AddInteger y (SubtractInteger x y) ⟶ x
    let addSubR := wrapVars (bin .AddInteger (.Var vy) (bin .SubtractInteger (.Var vx) (.Var vy)))
    checkAlphaEq "y + (x - y)" (simplifyIntDivMod addSubR) (wrapVars (.Var vx))
    checkSameEval "add_sub_r" addSubR [[bsLit [11, 22]]]

    -- SubtractInteger (.Var x) (SubtractInteger (.Var x) y) ⟶ y
    let subSub := Expr.Lam vbs (Expr.Let [(vx, intLit 100, false)]
      (bin .SubtractInteger (.Var vx) (bin .SubtractInteger (.Var vx) (idxBs (.Var vbs) (intLit 0)))))
    checkAlphaEq "x - (x - idx)" (simplifyIntDivMod subSub)
      (Expr.Lam vbs (Expr.Let [(vx, intLit 100, false)] (idxBs (.Var vbs) (intLit 0))))
    checkSameEval "sub_sub" subSub [[bsLit [77]], [bsLit []]]

    -- MultiplyInteger (SubtractInteger 0 x) (SubtractInteger 0 y) ⟶ MultiplyInteger x y
    let mulNegVar := wrapVars (bin .MultiplyInteger
      (bin .SubtractInteger (intLit 0) (.Var vx))
      (bin .SubtractInteger (intLit 0) (.Var vy)))
    checkAlphaEq "(-x) * (-y)" (simplifyIntDivMod mulNegVar) (wrapVars (bin .MultiplyInteger (.Var vx) (.Var vy)))
    checkSameEval "mul_neg_var" mulNegVar [[bsLit [5, 0x0f]]]

    let mulNegLit := wrapVars (bin .MultiplyInteger
      (bin .SubtractInteger (intLit 0) (.Var vx))
      (bin .SubtractInteger (intLit 0) (intLit (-9))))
    checkAlphaEq "(-x) * (-(-9))" (simplifyIntDivMod mulNegLit) (wrapVars (bin .MultiplyInteger (.Var vx) (intLit (-9))))
    checkSameEval "mul_neg_lit" mulNegLit [[bsLit [5]]]

  test "negative_guards" do
    let vx : VarId := ⟨9440, .source, "x"⟩
    let vy : VarId := ⟨9441, .source, "y"⟩
    let vd : VarId := ⟨9442, .source, "d"⟩
    let vbs : VarId := ⟨9443, .source, "bs"⟩
    let vflag : VarId := ⟨9444, .source, "flag"⟩
    let w64 : Int := (2 ^ 64 : Nat)
    let big : Int := (2 ^ 262144 : Nat)

    -- Potential 0 divisor must NOT rewrite
    let zeroDivCases : List Expr :=
      [Expr.Let [(vx, intLit 0, false)] (bin .DivideInteger (.Var vx) (.Var vx)),
       Expr.Let [(vx, intLit 0, false)] (bin .ModInteger (.Var vx) (.Var vx)),
       Expr.Let [(vx, intLit 0, false)] (bin .DivideInteger (intLit 0) (.Var vx)),
       Expr.Lam vbs (Expr.Let [(vx, lenBs (bsLit []), false)] (bin .DivideInteger (.Var vx) (.Var vx))),
       Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] (bin .QuotientInteger (.Var vx) (.Var vx))),
       Expr.Lam vbs (Expr.Let [(vx, countSetBits (bsLit [0]), false)] (bin .RemainderInteger (.Var vx) (.Var vx))),
       Expr.Lam vx (bin .DivideInteger (.Var vx) (.Var vx)),
       Expr.Lam vx (bin .ModInteger (intLit 0) (.Var vx)),
       Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false)] (bin .DivideInteger (.Var vx) (.Var vx))),
       bin .DivideInteger (intLit 0) (intLit 0)]
    for (expr, idx) in zeroDivCases.zipIdx do
      checkAlphaEq s!"zero divisor unchanged {idx}" (simplifyIntDivMod expr) expr

    checkSameEval "zero_div_lam_param" (Expr.Lam vx (bin .DivideInteger (.Var vx) (.Var vx)))
      [[intLit 0], [intLit 5]]

    -- ModInteger mixed signs / non-divisible / 0 divisor must NOT rewrite
    let badModCases : List Expr :=
      [Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit (-12))) (intLit 4)),
       Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit 12)) (intLit (-4))),
       Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit (-12))) (intLit (-4))),
       Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit 10)) (intLit 4)),
       Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit 0)) (intLit 4)),
       Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit 4)) (intLit 0)),
       Expr.Lam vd (bin .RemainderInteger (bin .RemainderInteger (unIData (.Var vd)) (intLit 10)) (intLit 4)),
       Expr.Lam vd (bin .RemainderInteger (bin .RemainderInteger (unIData (.Var vd)) (intLit 0)) (intLit 4)),
       Expr.Lam vd (bin .RemainderInteger (bin .RemainderInteger (unIData (.Var vd)) (intLit 4)) (intLit 0))]
    for (expr, idx) in badModCases.zipIdx do
      checkAlphaEq s!"bad nested mod/rem unchanged {idx}" (simplifyIntDivMod expr) expr
      checkSameEval s!"bad_mod_rem_{idx}" expr [[dataLit (.I 11)], [dataLit (.I (-11))]]

    -- Variant E bounds >= 2^64 and unbounded UnIData / UnBData must NOT rewrite
    let overflowCases : List Expr :=
      [Expr.Let [(vx, intLit w64, false)] (bin .DivideInteger (.Var vx) (.Var vx)),
       Expr.Let [(vx, intLit big, false)] (bin .DivideInteger (intLit 0) (.Var vx)),
       Expr.Lam vd (bin .ModInteger (bin .ModInteger (unIData (.Var vd)) (intLit w64)) (intLit w64)),
       Expr.Lam vd (bin .RemainderInteger (bin .RemainderInteger (unIData (.Var vd)) (intLit w64)) (intLit w64)),
       Expr.Lam vbs (Expr.Let [(vx, bin .AddInteger (lenBs (bsLit [1])) (intLit w64), false)]
         (bin .DivideInteger (.Var vx) (.Var vx))),
       Expr.Lam vd (Expr.Let [(vx, bin .AddInteger (lenBs (unBData (.Var vd))) (intLit 1), false)]
         (bin .DivideInteger (.Var vx) (.Var vx))),
       Expr.Let [(vx, intLit 5, false)] (bin .SubtractInteger (bin .AddInteger (.Var vx) (intLit w64)) (intLit w64)),
       Expr.Let [(vx, intLit big, false)] (bin .SubtractInteger (bin .AddInteger (.Var vx) (intLit 1)) (intLit 1)),
       Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false)]
         (bin .SubtractInteger (bin .AddInteger (.Var vx) (intLit 1)) (intLit 1))),
       Expr.Let [(vx, intLit w64, false)]
         (bin .MultiplyInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (bin .SubtractInteger (intLit 0) (intLit 2)))]
    for (expr, idx) in overflowCases.zipIdx do
      checkAlphaEq s!"overflow / unbounded unchanged {idx}" (simplifyIntDivMod expr) expr

    -- Impure / tracing / non-atomic operands and empty Case must NOT rewrite
    let impureCases : List Expr :=
      [bin .DivideInteger (intLit 0) (traced "T" (intLit 5)),
       bin .ModInteger (intLit 0) (bin .AddInteger (lenBs (bsLit [1])) (intLit 1)),
       Expr.Let [(vx, intLit 3, false)]
         (bin .SubtractInteger (bin .AddInteger (.Var vx) (traced "T" (intLit 1))) (traced "T" (intLit 1))),
       Expr.Lam vbs (Expr.Let [(vx, intLit 3, false)]
         (bin .SubtractInteger (bin .AddInteger (.Var vx) (idxBs (.Var vbs) (intLit 0))) (idxBs (.Var vbs) (intLit 0)))),
       Expr.Lam vbs (bin .MultiplyInteger
         (bin .SubtractInteger (intLit 0) (idxBs (.Var vbs) (intLit 0)))
         (bin .SubtractInteger (intLit 0) (intLit 2))),
       Expr.Lam vflag (Expr.Let [(vx, Expr.Case (.Var vflag) [], false)]
         (bin .DivideInteger (.Var vx) (.Var vx))),
       Expr.Let [(vx, intLit 3, false), (vy, intLit 4, false)]
         (bin .AddInteger (bin .SubtractInteger (.Var vx) (.Var vy)) (intLit 4))]
    for (expr, idx) in impureCases.zipIdx do
      checkAlphaEq s!"impure / mismatch unchanged {idx}" (simplifyIntDivMod expr) expr

    checkSameEval "impure_zero_traced" (bin .DivideInteger (intLit 0) (traced "T" (intLit 5))) [[]]

  test "hygiene_bottom_up_and_idempotency" do
    let vx : VarId := ⟨9450, .source, "x"⟩
    let vbs : VarId := ⟨9451, .source, "bs"⟩
    let vf : VarId := ⟨9452, .source, "f"⟩

    -- Shadowed binder: outer x is nonzero, inner x is 0 (must NOT rewrite inner DivideInteger)
    let shadowZero := Expr.Lam vbs
      (Expr.Let [(vx, intLit 5, false)]
        (Expr.Let [(vx, intLit 0, false)]
          (bin .DivideInteger (.Var vx) (.Var vx))))
    checkAlphaEq "shadowed zero unchanged" (simplifyIntDivMod shadowZero) shadowZero
    checkSameEval "shadow_zero" shadowZero [[bsLit []]]

    -- Shadowed binder: outer x is 0, inner x is nonzero
    let shadowNonZero := Expr.Lam vbs
      (Expr.Let [(vx, intLit 0, false)]
        (Expr.Let [(vx, bin .AddInteger (lenBs (bsLit [1, 2])) (intLit 1), false)]
          (bin .DivideInteger (.Var vx) (.Var vx))))
    checkSameEval "shadow_nonzero" shadowNonZero [[bsLit []]]
    let once := simplifyIntDivMod shadowNonZero
    let twice := simplifyIntDivMod once
    checkAlphaEq "idempotent shadowed" twice once

    -- Bottom-up chaining inside Fix/Lam + idempotency
    let vy : VarId := ⟨9453, .source, "y"⟩
    let chained := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vy, idxBs (.Var vbs) (intLit 0), false),
                 (vx, bin .AddInteger (idxBs (.Var vbs) (intLit 0)) (intLit 1), false)]
        (bin .ModInteger
          (bin .ModInteger
            (bin .SubtractInteger
              (bin .AddInteger (.Var vy) (bin .DivideInteger (.Var vx) (.Var vx)))
              (bin .DivideInteger (.Var vx) (.Var vx)))
            (intLit 12))
          (intLit 4))))
    let expectedChained := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vy, idxBs (.Var vbs) (intLit 0), false),
                 (vx, bin .AddInteger (idxBs (.Var vbs) (intLit 0)) (intLit 1), false)]
        (bin .ModInteger (.Var vy) (intLit 4))))
    checkAlphaEq "chained bottom-up inside Fix/Lam" (simplifyIntDivMod chained) expectedChained
    checkAlphaEq "idempotent chained" (simplifyIntDivMod expectedChained) expectedChained

    let chainedCancel := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
        (bin .ModInteger
          (bin .ModInteger
            (bin .SubtractInteger
              (bin .AddInteger (.Var vx) (intLit 5))
              (intLit 5))
            (intLit 12))
          (intLit 4))))
    let expectedChainedCancel := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
        (bin .ModInteger (.Var vx) (intLit 4))))
    checkAlphaEq "chained cancel + mod inside Fix/Lam" (simplifyIntDivMod chainedCancel) expectedChainedCancel
    checkAlphaEq "idempotent chainedCancel" (simplifyIntDivMod expectedChainedCancel) expectedChainedCancel
    checkSameEval "chained_cancel" chainedCancel [[bsLit [42]], [bsLit []]]

end Test.MIR.Opt.IntegerDivMod
