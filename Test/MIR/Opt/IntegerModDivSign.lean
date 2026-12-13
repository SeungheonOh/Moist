import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntegerModDivSign
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.IntegerModDivSign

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
  let after := simplifyIntModDivSign before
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

def tests : TestTree := suite "integer-mod-div-sign" do
  test "rule1_sub_sub_var_cancel" do
    let vx : VarId := ⟨9700, .source, "x"⟩
    let vy : VarId := ⟨9701, .source, "y"⟩
    let vbs : VarId := ⟨9702, .source, "bs"⟩

    -- y as .Var (bounded via idxBs) and x as .Var (bounded via countSetBits or negative lit)
    let subVar := Expr.Lam vbs (Expr.Let
      [(vx, countSetBits (.Var vbs), false), (vy, idxBs (.Var vbs) (intLit 0), false)]
      (bin .SubtractInteger (bin .SubtractInteger (.Var vx) (.Var vy)) (.Var vx)))
    checkAlphaEq "(x - y) - x -> 0 - y (vars)" (simplifyIntModDivSign subVar)
      (Expr.Lam vbs (Expr.Let
        [(vx, countSetBits (.Var vbs), false), (vy, idxBs (.Var vbs) (intLit 0), false)]
        (bin .SubtractInteger (intLit 0) (.Var vy))))
    checkSameEval "sub_sub_var" subVar [[bsLit [42]], [bsLit [0xff, 0x05]], [bsLit []]]

    -- Negative x and negative/positive literal y
    for (xv, yv) in [(-15, 7), (-15, -7), (15, -7), (0, 9)] do
      let subLit := Expr.Let [(vx, intLit xv, false)]
        (bin .SubtractInteger (bin .SubtractInteger (.Var vx) (intLit yv)) (.Var vx))
      checkAlphaEq s!"({xv} - {yv}) - {xv} -> 0 - {yv}" (simplifyIntModDivSign subLit)
        (Expr.Let [(vx, intLit xv, false)] (bin .SubtractInteger (intLit 0) (intLit yv)))
      checkSameEval s!"sub_sub_lit_{xv}_{yv}" subLit [[]]

  test "rule2_add_neg_var_zero" do
    let vx : VarId := ⟨9710, .source, "x"⟩
    let vbs : VarId := ⟨9711, .source, "bs"⟩

    let addNegL := Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
      (bin .AddInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (.Var vx)))
    checkAlphaEq "(0 - x) + x -> 0" (simplifyIntModDivSign addNegL)
      (Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] (intLit 0)))
    checkSameEval "add_neg_l" addNegL [[bsLit [17]], [bsLit [0]], [bsLit []]]

    let addNegR := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .AddInteger (.Var vx) (bin .SubtractInteger (intLit 0) (.Var vx))))
    checkAlphaEq "x + (0 - x) -> 0" (simplifyIntModDivSign addNegR)
      (Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)] (intLit 0)))
    checkSameEval "add_neg_r" addNegR [[bsLit [0x55]], [bsLit []]]

    for xv in [-42, 0, 42] do
      let litNeg := Expr.Let [(vx, intLit xv, false)]
        (bin .AddInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (.Var vx))
      checkAlphaEq s!"(0 - {xv}) + {xv} -> 0" (simplifyIntModDivSign litNeg)
        (Expr.Let [(vx, intLit xv, false)] (intLit 0))
      checkSameEval s!"add_neg_lit_{xv}" litNeg [[]]

  test "rule3_distributive_common_factor" do
    let va : VarId := ⟨9720, .source, "a"⟩
    let vb : VarId := ⟨9721, .source, "b"⟩
    let vc : VarId := ⟨9722, .source, "c"⟩
    let vbs : VarId := ⟨9723, .source, "bs"⟩
    let wrap3 (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let
        [(va, idxBs (.Var vbs) (intLit 0), false),
         (vb, countSetBits (.Var vbs), false),
         (vc, lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)] e)

    -- All 4 operand-order combinations for AddInteger
    let addVariants : List (String × Expr) :=
      [ ("(a*c)+(b*c)", wrap3 (bin .AddInteger (bin .MultiplyInteger (.Var va) (.Var vc))
          (bin .MultiplyInteger (.Var vb) (.Var vc))))
      , ("(c*a)+(b*c)", wrap3 (bin .AddInteger (bin .MultiplyInteger (.Var vc) (.Var va))
          (bin .MultiplyInteger (.Var vb) (.Var vc))))
      , ("(a*c)+(c*b)", wrap3 (bin .AddInteger (bin .MultiplyInteger (.Var va) (.Var vc))
          (bin .MultiplyInteger (.Var vc) (.Var vb))))
      , ("(c*a)+(c*b)", wrap3 (bin .AddInteger (bin .MultiplyInteger (.Var vc) (.Var va))
          (bin .MultiplyInteger (.Var vc) (.Var vb)))) ]
    let expectedAdd := wrap3 (bin .MultiplyInteger (bin .AddInteger (.Var va) (.Var vb)) (.Var vc))
    for (label, expr) in addVariants do
      checkAlphaEq label (simplifyIntModDivSign expr) expectedAdd
      checkSameEval s!"dist_add_{label}" expr [[bsLit [5, 7]], [bsLit []]]

    -- All 4 operand-order combinations for SubtractInteger (including negative literals)
    let subVariants : List (String × Expr) :=
      [ ("(a*c)-(b*c)", wrap3 (bin .SubtractInteger (bin .MultiplyInteger (.Var va) (.Var vc))
          (bin .MultiplyInteger (.Var vb) (.Var vc))))
      , ("(c*a)-(b*c)", wrap3 (bin .SubtractInteger (bin .MultiplyInteger (.Var vc) (.Var va))
          (bin .MultiplyInteger (.Var vb) (.Var vc))))
      , ("(a*c)-(c*b)", wrap3 (bin .SubtractInteger (bin .MultiplyInteger (.Var va) (.Var vc))
          (bin .MultiplyInteger (.Var vc) (.Var vb))))
      , ("(c*a)-(c*b)", wrap3 (bin .SubtractInteger (bin .MultiplyInteger (.Var vc) (.Var va))
          (bin .MultiplyInteger (.Var vc) (.Var vb)))) ]
    let expectedSub := wrap3 (bin .MultiplyInteger (bin .SubtractInteger (.Var va) (.Var vb)) (.Var vc))
    for (label, expr) in subVariants do
      checkAlphaEq label (simplifyIntModDivSign expr) expectedSub
      checkSameEval s!"dist_sub_{label}" expr [[bsLit [12, 3]], [bsLit [2, 255]], [bsLit []]]

    -- Mixed bounded literals (positive & negative) and negative common factor c
    let mixedLit := Expr.Let [(vc, intLit (-6), false), (va, intLit (-4), false)]
      (bin .SubtractInteger
        (bin .MultiplyInteger (.Var vc) (.Var va))
        (bin .MultiplyInteger (intLit 9) (.Var vc)))
    checkAlphaEq "(-6*-4) - (9*-6) -> (-4 - 9) * -6" (simplifyIntModDivSign mixedLit)
      (Expr.Let [(vc, intLit (-6), false), (va, intLit (-4), false)]
        (bin .MultiplyInteger (bin .SubtractInteger (.Var va) (intLit 9)) (.Var vc)))
    checkSameEval "dist_mixed_neg" mixedLit [[]]

  test "rule4_mod_shift_invariance" do
    let vbs : VarId := ⟨9731, .source, "bs"⟩
    let impX := idxBs (.Var vbs) (intLit 0)

    -- ModInteger (AddInteger x k1) k2, AddInteger k1 x, SubtractInteger x k1 across signs
    for (k1, k2) in [(10, 5), (-10, 5), (10, -5), (-10, -5), (0, 3)] do
      let modAddR := Expr.Lam vbs (bin .ModInteger (bin .AddInteger impX (intLit k1)) (intLit k2))
      checkAlphaEq s!"mod (idx + {k1}) {k2}" (simplifyIntModDivSign modAddR)
        (Expr.Lam vbs (bin .ModInteger impX (intLit k2)))
      checkSameEval s!"mod_add_r_{k1}_{k2}" modAddR [[bsLit [17]], [bsLit [0]], [bsLit []]]

      let modAddL := Expr.Lam vbs (bin .ModInteger (bin .AddInteger (intLit k1) impX) (intLit k2))
      checkAlphaEq s!"mod ({k1} + idx) {k2}" (simplifyIntModDivSign modAddL)
        (Expr.Lam vbs (bin .ModInteger impX (intLit k2)))
      checkSameEval s!"mod_add_l_{k1}_{k2}" modAddL [[bsLit [17]], [bsLit [0]], [bsLit []]]

      let modSubR := Expr.Lam vbs (bin .ModInteger (bin .SubtractInteger impX (intLit k1)) (intLit k2))
      checkAlphaEq s!"mod (idx - {k1}) {k2}" (simplifyIntModDivSign modSubR)
        (Expr.Lam vbs (bin .ModInteger impX (intLit k2)))
      checkSameEval s!"mod_sub_r_{k1}_{k2}" modSubR [[bsLit [17]], [bsLit [0]], [bsLit []]]

    -- Negative x with trace preservation (Case over traced scrutinee satisfies boundedIntVal)
    let tracedX := Expr.Case (traced "S" (boolLit true)) [intLit (-13), intLit 5]
    let modTraced := bin .ModInteger (bin .AddInteger tracedX (intLit 12)) (intLit (-4))
    checkAlphaEq "mod (trace(-13) + 12) (-4)" (simplifyIntModDivSign modTraced)
      (bin .ModInteger tracedX (intLit (-4)))
    checkSameEval "mod_traced_shift" modTraced [[]]

  test "rule5_mod_rem_multiple_zero" do
    let vx : VarId := ⟨9740, .source, "x"⟩
    let vbs : VarId := ⟨9741, .source, "bs"⟩
    let vflag : VarId := ⟨9742, .source, "flag"⟩

    -- ModInteger (MultiplyInteger x k1) k2 and symmetric across signs (x positive, negative, zero)
    for xv in [-17, 0, 17] do
      for (k1, k2) in [(12, 4), (-12, 4), (12, -4), (-12, -4), (0, 5)] do
        let modMulR := Expr.Let [(vx, intLit xv, false)]
          (bin .ModInteger (bin .MultiplyInteger (.Var vx) (intLit k1)) (intLit k2))
        checkAlphaEq s!"mod ({xv} * {k1}) {k2} -> 0" (simplifyIntModDivSign modMulR)
          (Expr.Let [(vx, intLit xv, false)] (intLit 0))
        checkSameEval s!"mod_mul_r_{xv}_{k1}_{k2}" modMulR [[]]

        let modMulL := Expr.Let [(vx, intLit xv, false)]
          (bin .ModInteger (bin .MultiplyInteger (intLit k1) (.Var vx)) (intLit k2))
        checkAlphaEq s!"mod ({k1} * {xv}) {k2} -> 0" (simplifyIntModDivSign modMulL)
          (Expr.Let [(vx, intLit xv, false)] (intLit 0))
        checkSameEval s!"mod_mul_l_{xv}_{k1}_{k2}" modMulL [[]]

        let remMulR := Expr.Let [(vx, intLit xv, false)]
          (bin .RemainderInteger (bin .MultiplyInteger (.Var vx) (intLit k1)) (intLit k2))
        checkAlphaEq s!"rem ({xv} * {k1}) {k2} -> 0" (simplifyIntModDivSign remMulR)
          (Expr.Let [(vx, intLit xv, false)] (intLit 0))
        checkSameEval s!"rem_mul_r_{xv}_{k1}_{k2}" remMulR [[]]

        let remMulL := Expr.Let [(vx, intLit xv, false)]
          (bin .RemainderInteger (bin .MultiplyInteger (intLit k1) (.Var vx)) (intLit k2))
        checkAlphaEq s!"rem ({k1} * {xv}) {k2} -> 0" (simplifyIntModDivSign remMulL)
          (Expr.Let [(vx, intLit xv, false)] (intLit 0))
        checkSameEval s!"rem_mul_l_{xv}_{k1}_{k2}" remMulL [[]]

    -- Total Var x bound to idxBs (Var is total & trace-free!)
    let modTotalVar := Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
      (bin .ModInteger (bin .MultiplyInteger (.Var vx) (intLit (-6))) (intLit 3)))
    checkAlphaEq "mod (var_idx * -6) 3 -> 0" (simplifyIntModDivSign modTotalVar)
      (Expr.Lam vbs (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)] (intLit 0)))
    checkSameEval "mod_mul_var_idx" modTotalVar [[bsLit [7]], [bsLit [0]]]
    let _ := vflag

  test "rule6_div_quot_mul_cancel" do
    let vx : VarId := ⟨9750, .source, "x"⟩
    let vbs : VarId := ⟨9751, .source, "bs"⟩

    -- Positive & negative x, positive & negative k, both DivideInteger and QuotientInteger
    for xv in [-19, -1, 0, 1, 23] do
      for kv in [-7, -1, 1, 7] do
        for b in [BuiltinFun.DivideInteger, .QuotientInteger] do
          let eR := Expr.Let [(vx, intLit xv, false)]
            (bin b (bin .MultiplyInteger (.Var vx) (intLit kv)) (intLit kv))
          checkAlphaEq s!"{repr b} ({xv} * {kv}) {kv} -> x" (simplifyIntModDivSign eR)
            (Expr.Let [(vx, intLit xv, false)] (.Var vx))
          checkSameEval s!"div_mul_r_{repr b}_{xv}_{kv}" eR [[]]

          let eL := Expr.Let [(vx, intLit xv, false)]
            (bin b (bin .MultiplyInteger (intLit kv) (.Var vx)) (intLit kv))
          checkAlphaEq s!"{repr b} ({kv} * {xv}) {kv} -> x" (simplifyIntModDivSign eL)
            (Expr.Let [(vx, intLit xv, false)] (.Var vx))
          checkSameEval s!"div_mul_l_{repr b}_{xv}_{kv}" eL [[]]

    -- Impure & traced x preserved
    let impDiv := Expr.Lam vbs
      (bin .DivideInteger (bin .MultiplyInteger (idxBs (.Var vbs) (intLit 0)) (intLit (-5))) (intLit (-5)))
    checkAlphaEq "div (idx * -5) -5 -> idx" (simplifyIntModDivSign impDiv)
      (Expr.Lam vbs (idxBs (.Var vbs) (intLit 0)))
    checkSameEval "div_mul_imp" impDiv [[bsLit [42]], [bsLit []]]

    let tracedX := Expr.Case (traced "Q" (boolLit true)) [intLit (-11), intLit 7]
    let tracedQuot := bin .QuotientInteger (bin .MultiplyInteger (intLit 9) tracedX) (intLit 9)
    checkAlphaEq "quot (9 * trace(x)) 9 -> trace(x)" (simplifyIntModDivSign tracedQuot) tracedX
    checkSameEval "quot_mul_traced" tracedQuot [[]]

  test "rule7_positive_mod_range_bounds" do
    let vx : VarId := ⟨9760, .source, "x"⟩
    let vbs : VarId := ⟨9761, .source, "bs"⟩

    for xv in [-13, -5, -1, 0, 1, 5, 13] do
      let m := bin .ModInteger (.Var vx) (intLit 5)
      let wrap (e : Expr) : Expr := Expr.Let [(vx, intLit xv, false)] e

      checkAlphaEq s!"mod {xv} 5 < 0 -> false" (simplifyIntModDivSign (wrap (bin .LessThanInteger m (intLit 0))))
        (wrap (boolLit false))
      checkSameEval s!"mod_lt0_{xv}" (wrap (bin .LessThanInteger m (intLit 0))) [[]]

      checkAlphaEq s!"0 <= mod {xv} 5 -> true" (simplifyIntModDivSign (wrap (bin .LessThanEqualsInteger (intLit 0) m)))
        (wrap (boolLit true))
      checkSameEval s!"zero_le_mod_{xv}" (wrap (bin .LessThanEqualsInteger (intLit 0) m)) [[]]

      checkAlphaEq s!"mod {xv} 5 < 5 -> true" (simplifyIntModDivSign (wrap (bin .LessThanInteger m (intLit 5))))
        (wrap (boolLit true))
      checkSameEval s!"mod_ltk_{xv}" (wrap (bin .LessThanInteger m (intLit 5))) [[]]

      checkAlphaEq s!"5 <= mod {xv} 5 -> false" (simplifyIntModDivSign (wrap (bin .LessThanEqualsInteger (intLit 5) m)))
        (wrap (boolLit false))
      checkSameEval s!"k_le_mod_{xv}" (wrap (bin .LessThanEqualsInteger (intLit 5) m)) [[]]

    -- Total Var x bound to CountSetBits
    let bitsMod := Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
      (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit 7)) (intLit 7)))
    checkAlphaEq "mod bits 7 < 7 -> true" (simplifyIntModDivSign bitsMod)
      (Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)] (boolLit true)))
    checkSameEval "bits_mod_ltk" bitsMod [[bsLit []], [bsLit [0xff, 0xaa]]]

  test "negative_guards" do
    let vx : VarId := ⟨9770, .source, "x"⟩
    let vy : VarId := ⟨9771, .source, "y"⟩
    let vc : VarId := ⟨9772, .source, "c"⟩
    let vd : VarId := ⟨9773, .source, "d"⟩
    let vbs : VarId := ⟨9774, .source, "bs"⟩
    let w64 : Int := (2 ^ 64 : Nat)
    let big : Int := (2 ^ 262144 : Nat)

    let wrapBounded (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let
        [(vx, countSetBits (.Var vbs), false),
         (vy, idxBs (.Var vbs) (intLit 0), false),
         (vc, lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)] e)

    let wrapUnIData (e : Expr) : Expr :=
      Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false), (vy, intLit 3, false), (vc, intLit 5, false)] e)

    let guardCases : List (String × Expr) :=
      [ -- 1. k = 0 guards
        ("r4 mod (x + 6) 0", wrapBounded (bin .ModInteger (bin .AddInteger (.Var vx) (intLit 6)) (intLit 0)))
      , ("r5 mod (x * 6) 0", wrapBounded (bin .ModInteger (bin .MultiplyInteger (.Var vx) (intLit 6)) (intLit 0)))
      , ("r5 rem (x * 6) 0", wrapBounded (bin .RemainderInteger (bin .MultiplyInteger (.Var vx) (intLit 6)) (intLit 0)))
      , ("r6 div (x * 0) 0", wrapBounded (bin .DivideInteger (bin .MultiplyInteger (.Var vx) (intLit 0)) (intLit 0)))
      , ("r6 quot (x * 0) 0", wrapBounded (bin .QuotientInteger (bin .MultiplyInteger (.Var vx) (intLit 0)) (intLit 0)))
      , ("r7 lt (mod x 0) 0", wrapBounded (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit 0)) (intLit 0)))
        -- 2. Negative k in Rule 7
      , ("r7 lt (mod x -5) 0", wrapBounded (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit (-5))) (intLit 0)))
      , ("r7 le 0 (mod x -5)", wrapBounded (bin .LessThanEqualsInteger (intLit 0) (bin .ModInteger (.Var vx) (intLit (-5)))))
      , ("r7 lt (mod x -5) -5", wrapBounded (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit (-5))) (intLit (-5))))
      , ("r7 le -5 (mod x -5)", wrapBounded (bin .LessThanEqualsInteger (intLit (-5)) (bin .ModInteger (.Var vx) (intLit (-5)))))
        -- 3. k.natAbs >= 2^64 guards
      , ("r1 (x - 2^64) - x", wrapBounded (bin .SubtractInteger (bin .SubtractInteger (.Var vx) (intLit w64)) (.Var vx)))
      , ("r3 (2^64 * c) + (y * c)", wrapBounded (bin .AddInteger (bin .MultiplyInteger (intLit w64) (.Var vc))
          (bin .MultiplyInteger (.Var vy) (.Var vc))))
      , ("r4 mod (x + 2^64) 2", wrapBounded (bin .ModInteger (bin .AddInteger (.Var vx) (intLit w64)) (intLit 2)))
      , ("r4 mod (x + 2) 2^64", wrapBounded (bin .ModInteger (bin .AddInteger (.Var vx) (intLit 2)) (intLit w64)))
      , ("r5 mod (x * 2^64) 2", wrapBounded (bin .ModInteger (bin .MultiplyInteger (.Var vx) (intLit w64)) (intLit 2)))
      , ("r5 rem (x * 2^64) -2^64", wrapBounded (bin .RemainderInteger (bin .MultiplyInteger (.Var vx) (intLit w64)) (intLit (-w64))))
      , ("r6 div (x * 2^64) 2^64", wrapBounded (bin .DivideInteger (bin .MultiplyInteger (.Var vx) (intLit w64)) (intLit w64)))
      , ("r7 lt (mod x 2^64) 2^64", wrapBounded (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit w64)) (intLit w64)))
        -- 4. Unbounded UnIData & unknown Lam parameter guards across all 7 rules
      , ("r1 unIData (x - y) - x", wrapUnIData (bin .SubtractInteger (bin .SubtractInteger (.Var vx) (.Var vy)) (.Var vx)))
      , ("r2 unIData (0 - x) + x", wrapUnIData (bin .AddInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (.Var vx)))
      , ("r3 unIData (x * c) + (y * c)", wrapUnIData (bin .AddInteger (bin .MultiplyInteger (.Var vx) (.Var vc))
          (bin .MultiplyInteger (.Var vy) (.Var vc))))
      , ("r4 unIData mod (x + 4) 2", wrapUnIData (bin .ModInteger (bin .AddInteger (.Var vx) (intLit 4)) (intLit 2)))
      , ("r5 unIData mod (x * 4) 2", wrapUnIData (bin .ModInteger (bin .MultiplyInteger (.Var vx) (intLit 4)) (intLit 2)))
      , ("r6 unIData div (x * 3) 3", wrapUnIData (bin .DivideInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 3)))
      , ("r7 unIData lt (mod x 5) 0", wrapUnIData (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit 5)) (intLit 0)))
      , ("r2 lam param (0 - x) + x", Expr.Lam vx (bin .AddInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (.Var vx)))
        -- 5. Non-total / tracing x in Rules 5 & 7
      , ("r5 mod (idxBs * 4) 2", Expr.Lam vbs (bin .ModInteger (bin .MultiplyInteger (idxBs (.Var vbs) (intLit 0)) (intLit 4)) (intLit 2)))
      , ("r5 rem (idxBs * 4) 2", Expr.Lam vbs (bin .RemainderInteger (bin .MultiplyInteger (idxBs (.Var vbs) (intLit 0)) (intLit 4)) (intLit 2)))
      , ("r5 mod (traced * 4) 2", bin .ModInteger (bin .MultiplyInteger (traced "T" (intLit 3)) (intLit 4)) (intLit 2))
      , ("r7 lt (mod idxBs 5) 0", Expr.Lam vbs (bin .LessThanInteger (bin .ModInteger (idxBs (.Var vbs) (intLit 0)) (intLit 5)) (intLit 0)))
      , ("r7 le 0 (mod traced 5)", bin .LessThanEqualsInteger (intLit 0) (bin .ModInteger (traced "T" (intLit 3)) (intLit 5)))
      , ("r7 le 0 (mod tracedCase 5)", bin .LessThanEqualsInteger (intLit 0)
          (bin .ModInteger (Expr.Case (traced "T" (boolLit true)) [intLit 3, intLit 5]) (intLit 5)))
      , ("r5 mod (tracedCase * 4) 2", bin .ModInteger
          (bin .MultiplyInteger (Expr.Case (traced "T" (boolLit true)) [intLit 3, intLit 5]) (intLit 4)) (intLit 2))
      , ("r3 unbounded lenBs lam param", Expr.Lam vbs (Expr.Let
          [(vx, countSetBits (.Var vbs), false), (vy, idxBs (.Var vbs) (intLit 0), false),
           (vc, lenBs (.Var vbs), false)]
          (bin .AddInteger (bin .MultiplyInteger (.Var vx) (.Var vc)) (bin .MultiplyInteger (.Var vy) (.Var vc)))))
        -- 6. Non-divisible k1, k2 & mismatched k / direction / non-atom guards
      , ("r4 mod (x + 10) 4", wrapBounded (bin .ModInteger (bin .AddInteger (.Var vx) (intLit 10)) (intLit 4)))
      , ("r4 mod (10 - x) 5", wrapBounded (bin .ModInteger (bin .SubtractInteger (intLit 10) (.Var vx)) (intLit 5)))
      , ("r5 mod (x * 10) 4", wrapBounded (bin .ModInteger (bin .MultiplyInteger (.Var vx) (intLit 10)) (intLit 4)))
      , ("r5 rem (x * 10) 4", wrapBounded (bin .RemainderInteger (bin .MultiplyInteger (.Var vx) (intLit 10)) (intLit 4)))
      , ("r6 div (x * 3) 5", wrapBounded (bin .DivideInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 5)))
      , ("r7 lt (mod x 5) 4", wrapBounded (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit 5)) (intLit 4)))
      , ("r7 le 4 (mod x 5)", wrapBounded (bin .LessThanEqualsInteger (intLit 4) (bin .ModInteger (.Var vx) (intLit 5))))
      , ("r3 lit common factor", wrapBounded (bin .AddInteger (bin .MultiplyInteger (.Var vx) (intLit 3))
          (bin .MultiplyInteger (.Var vy) (intLit 3))))
      , ("r3 non-atom factor", wrapBounded (bin .AddInteger
          (bin .MultiplyInteger (bin .AddInteger (.Var vx) (intLit 1)) (.Var vc))
          (bin .MultiplyInteger (.Var vy) (.Var vc))))
      , ("r1 non-atom y", wrapBounded (bin .SubtractInteger
          (bin .SubtractInteger (.Var vx) (bin .AddInteger (.Var vy) (intLit 1))) (.Var vx)))
      , ("wrong lit type", wrapBounded (bin .LessThanInteger (bin .ModInteger (.Var vx) (.Lit (.Integer 5, .AtomicType .TypeBool))) (intLit 0))) ]

    for (label, expr) in guardCases do
      checkAlphaEq label (simplifyIntModDivSign expr) expr

    checkSameEval "neg_r5_idx_oob"
      (Expr.Lam vbs (bin .ModInteger (bin .MultiplyInteger (idxBs (.Var vbs) (intLit 0)) (intLit 4)) (intLit 2)))
      [[bsLit [3]], [bsLit []]]
    checkSameEval "neg_r5_traced"
      (bin .ModInteger (bin .MultiplyInteger (traced "T" (intLit 3)) (intLit 4)) (intLit 2))
      [[]]
    checkSameEval "neg_r7_idx_oob"
      (Expr.Lam vbs (bin .LessThanInteger (bin .ModInteger (idxBs (.Var vbs) (intLit 0)) (intLit 5)) (intLit 0)))
      [[bsLit [3]], [bsLit []]]
    checkSameEval "neg_r6_unidata_big"
      (wrapUnIData (bin .DivideInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 3)))
      [[dataLit (.I 7)], [dataLit (.I big)]]

  test "hygiene_shadowing_fix_and_idempotency" do
    let vx : VarId := ⟨9780, .source, "x"⟩
    let vy : VarId := ⟨9781, .source, "y"⟩
    let vc : VarId := ⟨9782, .source, "c"⟩
    let vd : VarId := ⟨9783, .source, "d"⟩
    let vbs : VarId := ⟨9784, .source, "bs"⟩
    let vf : VarId := ⟨9785, .source, "f"⟩
    let big : Int := (2 ^ 262144 : Nat)

    -- Shadowed binder: outer x bounded, inner x unbounded via Let/Lam/Fix (must NOT rewrite inner!)
    let shadowLet := Expr.Lam vd
      (Expr.Let [(vx, intLit 5, false)]
        (Expr.Let [(vx, unIData (.Var vd), false)]
          (bin .DivideInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 3))))
    checkAlphaEq "shadowed Let unbounded unchanged" (simplifyIntModDivSign shadowLet) shadowLet
    checkSameEval "shadow_let" shadowLet [[dataLit (.I 4)], [dataLit (.I big)]]

    let shadowLam := Expr.Let [(vx, intLit 5, false)]
      (Expr.Lam vx (bin .AddInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (.Var vx)))
    checkAlphaEq "shadowed Lam unchanged" (simplifyIntModDivSign shadowLam) shadowLam

    let shadowFix := Expr.Let [(vf, intLit 5, false)]
      (Expr.Fix vf (Expr.Lam vx
        (bin .LessThanInteger (bin .ModInteger (.Var vf) (intLit 5)) (intLit 0))))
    checkAlphaEq "shadowed Fix unchanged" (simplifyIntModDivSign shadowFix) shadowFix

    -- Shadowed binder: outer x unbounded, inner x bounded -> inner rewrites cleanly
    let shadowInnerBounded := Expr.Lam vd (Expr.Lam vbs
      (Expr.Let [(vx, unIData (.Var vd), false)]
        (Expr.Let [(vx, countSetBits (.Var vbs), false)]
          (bin .LessThanInteger (bin .ModInteger (.Var vx) (intLit 7)) (intLit 7)))))
    checkSameEval "shadow_inner_bounded" shadowInnerBounded
      [[dataLit (.I big), bsLit [0xff]], [dataLit (.I 1), bsLit []]]
    let onceShadow := simplifyIntModDivSign shadowInnerBounded
    checkAlphaEq "idempotent shadowInnerBounded" (simplifyIntModDivSign onceShadow) onceShadow

    -- Combined Fix/Lam multi-rule chaining + idempotency
    let fixProg := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, countSetBits (.Var vbs), false),
                 (vy, idxBs (.Var vbs) (intLit 0), false),
                 (vc, lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)]
        (Expr.Constr 0
          [ bin .LessThanInteger
              (bin .ModInteger
                (bin .AddInteger (bin .DivideInteger (bin .MultiplyInteger (.Var vx) (intLit 3)) (intLit 3)) (intLit 10))
                (intLit 5))
              (intLit 5)
          , bin .AddInteger
              (bin .SubtractInteger (bin .SubtractInteger (.Var vx) (.Var vy)) (.Var vx))
              (.Var vy)
          , bin .SubtractInteger
              (bin .MultiplyInteger (.Var vc) (.Var vx))
              (bin .MultiplyInteger (.Var vy) (.Var vc))
          , bin .RemainderInteger (bin .MultiplyInteger (.Var vx) (intLit (-12))) (intLit 4) ])))
    let expectedFix := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, countSetBits (.Var vbs), false),
                 (vy, idxBs (.Var vbs) (intLit 0), false),
                 (vc, lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)]
        (Expr.Constr 0
          [ boolLit true
          , intLit 0
          , bin .MultiplyInteger (bin .SubtractInteger (.Var vx) (.Var vy)) (.Var vc)
          , intLit 0 ])))
    let onceFix := simplifyIntModDivSign fixProg
    checkAlphaEq "Fix/Lam combined rewrite" onceFix expectedFix
    checkAlphaEq "idempotent Fix/Lam" (simplifyIntModDivSign onceFix) onceFix

end Test.MIR.Opt.IntegerModDivSign
