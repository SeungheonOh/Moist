import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.IntegerSignParityAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.IntegerSignParityAlgebra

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
  let after := simplifyIntSignParity before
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

def tests : TestTree := suite "integer-sign-parity-algebra" do
  test "rule1_left_literal_reassociation" do
    let vx : VarId := ⟨9800, .source, "x"⟩
    let vbs : VarId := ⟨9801, .source, "bs"⟩
    let impX := idxBs (.Var vbs) (intLit 0)
    let tracedX := Expr.Case (traced "R1" (boolLit true)) [intLit (-9), intLit 4]

    for (c1, c2) in [(5, 12), (-5, 12), (5, -12), (-5, -12)] do
      for xv in [-11, 0, 11] do
        let wrap (e : Expr) : Expr := Expr.Let [(vx, intLit xv, false)] e
        -- 1a: c2 - (x + c1) -> (c2 - c1) - x
        let e1 := wrap (bin .SubtractInteger (intLit c2) (bin .AddInteger (.Var vx) (intLit c1)))
        checkAlphaEq s!"{c2} - (x + {c1})" (simplifyIntSignParity e1)
          (wrap (bin .SubtractInteger (intLit (c2 - c1)) (.Var vx)))
        checkSameEval s!"r1a_{c1}_{c2}_{xv}" e1 [[]]

        -- 1b: c2 - (c1 + x) -> (c2 - c1) - x
        let e2 := wrap (bin .SubtractInteger (intLit c2) (bin .AddInteger (intLit c1) (.Var vx)))
        checkAlphaEq s!"{c2} - ({c1} + x)" (simplifyIntSignParity e2)
          (wrap (bin .SubtractInteger (intLit (c2 - c1)) (.Var vx)))
        checkSameEval s!"r1b_{c1}_{c2}_{xv}" e2 [[]]

        -- 1c: c2 - (c1 - x) -> (c2 - c1) + x
        let e3 := wrap (bin .SubtractInteger (intLit c2) (bin .SubtractInteger (intLit c1) (.Var vx)))
        checkAlphaEq s!"{c2} - ({c1} - x)" (simplifyIntSignParity e3)
          (wrap (bin .AddInteger (intLit (c2 - c1)) (.Var vx)))
        checkSameEval s!"r1c_{c1}_{c2}_{xv}" e3 [[]]

        -- 1d: c2 - (x - c1) -> (c2 + c1) - x
        let e4 := wrap (bin .SubtractInteger (intLit c2) (bin .SubtractInteger (.Var vx) (intLit c1)))
        checkAlphaEq s!"{c2} - (x - {c1})" (simplifyIntSignParity e4)
          (wrap (bin .SubtractInteger (intLit (c2 + c1)) (.Var vx)))
        checkSameEval s!"r1d_{c1}_{c2}_{xv}" e4 [[]]

        -- 1e: (c1 - x) - c2 -> (c1 - c2) - x
        let e5 := wrap (bin .SubtractInteger (bin .SubtractInteger (intLit c1) (.Var vx)) (intLit c2))
        checkAlphaEq s!"({c1} - x) - {c2}" (simplifyIntSignParity e5)
          (wrap (bin .SubtractInteger (intLit (c1 - c2)) (.Var vx)))
        checkSameEval s!"r1e_{c1}_{c2}_{xv}" e5 [[]]

        -- 1f1: (c1 - x) + c2 -> (c1 + c2) - x
        let e6 := wrap (bin .AddInteger (bin .SubtractInteger (intLit c1) (.Var vx)) (intLit c2))
        checkAlphaEq s!"({c1} - x) + {c2}" (simplifyIntSignParity e6)
          (wrap (bin .SubtractInteger (intLit (c1 + c2)) (.Var vx)))
        checkSameEval s!"r1f1_{c1}_{c2}_{xv}" e6 [[]]

        -- 1f2: c2 + (c1 - x) -> (c1 + c2) - x
        let e7 := wrap (bin .AddInteger (intLit c2) (bin .SubtractInteger (intLit c1) (.Var vx)))
        checkAlphaEq s!"{c2} + ({c1} - x)" (simplifyIntSignParity e7)
          (wrap (bin .SubtractInteger (intLit (c1 + c2)) (.Var vx)))
        checkSameEval s!"r1f2_{c1}_{c2}_{xv}" e7 [[]]

    -- Impure & traced operands preserved
    let impE := Expr.Lam vbs (bin .SubtractInteger (intLit 20) (bin .SubtractInteger (intLit 7) impX))
    checkAlphaEq "20 - (7 - idx)" (simplifyIntSignParity impE)
      (Expr.Lam vbs (bin .AddInteger (intLit 13) impX))
    checkSameEval "r1_imp" impE [[bsLit [9]], [bsLit []]]

    let trE := bin .AddInteger (intLit (-4)) (bin .SubtractInteger (intLit 10) tracedX)
    checkAlphaEq "-4 + (10 - traced)" (simplifyIntSignParity trE)
      (bin .SubtractInteger (intLit 6) tracedX)
    checkSameEval "r1_traced" trE [[]]

  test "rule2_negated_factor_absorption" do
    let vx : VarId := ⟨9810, .source, "x"⟩
    let vbs : VarId := ⟨9811, .source, "bs"⟩
    let impX := idxBs (.Var vbs) (intLit 0)
    let tracedX := Expr.Case (traced "R2" (boolLit false)) [intLit (-6), intLit 5]

    for xv in [-13, 0, 13] do
      for cv in [-7, 0, 1, 7] do
        let wrap (e : Expr) : Expr := Expr.Let [(vx, intLit xv, false)] e
        let eL := wrap (bin .MultiplyInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (intLit cv))
        checkAlphaEq s!"(0 - {xv}) * {cv}" (simplifyIntSignParity eL)
          (wrap (bin .MultiplyInteger (.Var vx) (intLit (-cv))))
        checkSameEval s!"r2_l_{xv}_{cv}" eL [[]]

        let eR := wrap (bin .MultiplyInteger (intLit cv) (bin .SubtractInteger (intLit 0) (.Var vx)))
        checkAlphaEq s!"{cv} * (0 - {xv})" (simplifyIntSignParity eR)
          (wrap (bin .MultiplyInteger (.Var vx) (intLit (-cv))))
        checkSameEval s!"r2_r_{xv}_{cv}" eR [[]]

    let impMul := Expr.Lam vbs (bin .MultiplyInteger (intLit (-3)) (bin .SubtractInteger (intLit 0) impX))
    checkAlphaEq "-3 * (0 - idx)" (simplifyIntSignParity impMul)
      (Expr.Lam vbs (bin .MultiplyInteger impX (intLit 3)))
    checkSameEval "r2_imp" impMul [[bsLit [42]], [bsLit []]]

    let trMul := bin .MultiplyInteger (bin .SubtractInteger (intLit 0) tracedX) (intLit 9)
    checkAlphaEq "(0 - traced) * 9" (simplifyIntSignParity trMul)
      (bin .MultiplyInteger tracedX (intLit (-9)))
    checkSameEval "r2_traced" trMul [[]]

  test "rule3_left_sub_comparison_normalization" do
    let vx : VarId := ⟨9820, .source, "x"⟩
    let vbs : VarId := ⟨9821, .source, "bs"⟩
    let impX := idxBs (.Var vbs) (intLit 0)
    let tracedX := Expr.Case (traced "R3" (boolLit true)) [intLit 3, intLit (-4)]

    for (c1, c2) in [(10, 3), (10, 10), (-5, 7), (-5, -12)] do
      for xv in [-2, 0, 7, 17] do
        let wrap (e : Expr) : Expr := Expr.Let [(vx, intLit xv, false)] e
        let sub := bin .SubtractInteger (intLit c1) (.Var vx)

        let eqL := wrap (bin .EqualsInteger sub (intLit c2))
        checkAlphaEq s!"({c1} - x) == {c2}" (simplifyIntSignParity eqL)
          (wrap (bin .EqualsInteger (.Var vx) (intLit (c1 - c2))))
        checkSameEval s!"r3_eq_l_{c1}_{c2}_{xv}" eqL [[]]

        let eqR := wrap (bin .EqualsInteger (intLit c2) sub)
        checkAlphaEq s!"{c2} == ({c1} - x)" (simplifyIntSignParity eqR)
          (wrap (bin .EqualsInteger (.Var vx) (intLit (c1 - c2))))
        checkSameEval s!"r3_eq_r_{c1}_{c2}_{xv}" eqR [[]]

        let ltL := wrap (bin .LessThanInteger sub (intLit c2))
        checkAlphaEq s!"({c1} - x) < {c2}" (simplifyIntSignParity ltL)
          (wrap (bin .LessThanInteger (intLit (c1 - c2)) (.Var vx)))
        checkSameEval s!"r3_lt_l_{c1}_{c2}_{xv}" ltL [[]]

        let ltR := wrap (bin .LessThanInteger (intLit c2) sub)
        checkAlphaEq s!"{c2} < ({c1} - x)" (simplifyIntSignParity ltR)
          (wrap (bin .LessThanInteger (.Var vx) (intLit (c1 - c2))))
        checkSameEval s!"r3_lt_r_{c1}_{c2}_{xv}" ltR [[]]

        let leL := wrap (bin .LessThanEqualsInteger sub (intLit c2))
        checkAlphaEq s!"({c1} - x) <= {c2}" (simplifyIntSignParity leL)
          (wrap (bin .LessThanEqualsInteger (intLit (c1 - c2)) (.Var vx)))
        checkSameEval s!"r3_le_l_{c1}_{c2}_{xv}" leL [[]]

        let leR := wrap (bin .LessThanEqualsInteger (intLit c2) sub)
        checkAlphaEq s!"{c2} <= ({c1} - x)" (simplifyIntSignParity leR)
          (wrap (bin .LessThanEqualsInteger (.Var vx) (intLit (c1 - c2))))
        checkSameEval s!"r3_le_r_{c1}_{c2}_{xv}" leR [[]]

    let impCmp := Expr.Lam vbs (bin .LessThanInteger (intLit 10) (bin .SubtractInteger (intLit 25) impX))
    checkAlphaEq "10 < (25 - idx)" (simplifyIntSignParity impCmp)
      (Expr.Lam vbs (bin .LessThanInteger impX (intLit 15)))
    checkSameEval "r3_imp" impCmp [[bsLit [14]], [bsLit [15]], [bsLit []]]

    let trCmp := bin .LessThanEqualsInteger (bin .SubtractInteger (intLit 8) tracedX) (intLit 5)
    checkAlphaEq "(8 - traced) <= 5" (simplifyIntSignParity trCmp)
      (bin .LessThanEqualsInteger (intLit 3) tracedX)
    checkSameEval "r3_traced" trCmp [[]]

  test "rule4_mod_and_div_multiple_elimination" do
    let va : VarId := ⟨9830, .source, "a"⟩
    let vb : VarId := ⟨9831, .source, "b"⟩
    let vbs : VarId := ⟨9832, .source, "bs"⟩
    let impB := idxBs (.Var vbs) (intLit 0)
    let tracedA := Expr.Case (traced "R4A" (boolLit true)) [intLit (-3), intLit 4]
    let tracedB := Expr.Case (traced "R4B" (boolLit false)) [intLit 2, intLit 7]

    -- 4a: ModInteger (all 4 Add/Mul orders, positive/negative literals & operands)
    for (av, bv) in [(-7, -3), (-7, 5), (0, 0), (9, -11), (9, 11)] do
      for (k, k') in [(12, 4), (-12, 4), (12, -4), (-12, -4), (0, 3)] do
        let wrap (e : Expr) : Expr := Expr.Let [(va, intLit av, false), (vb, intLit bv, false)] e
        let variants : List (String × Expr) :=
          [ ("(a*k)+b", wrap (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit k)) (.Var vb)) (intLit k')))
          , ("(k*a)+b", wrap (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (intLit k) (.Var va)) (.Var vb)) (intLit k')))
          , ("b+(a*k)", wrap (bin .ModInteger (bin .AddInteger (.Var vb) (bin .MultiplyInteger (.Var va) (intLit k))) (intLit k')))
          , ("b+(k*a)", wrap (bin .ModInteger (bin .AddInteger (.Var vb) (bin .MultiplyInteger (intLit k) (.Var va))) (intLit k'))) ]
        let expected := wrap (bin .ModInteger (.Var vb) (intLit k'))
        for (lbl, expr) in variants do
          checkAlphaEq s!"mod_{lbl}_{av}_{bv}_{k}_{k'}" (simplifyIntSignParity expr) expected
          checkSameEval s!"mod_{lbl}_{av}_{bv}_{k}_{k'}" expr [[]]

    -- 4a with total Var a (bound to CountSetBits) and impure/traced b
    let modImpB1 := Expr.Lam vbs (Expr.Let [(va, countSetBits (.Var vbs), false)]
      (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit (-6))) impB) (intLit 3)))
    checkAlphaEq "mod ((a*-6) + idx) 3" (simplifyIntSignParity modImpB1)
      (Expr.Lam vbs (Expr.Let [(va, countSetBits (.Var vbs), false)] (bin .ModInteger impB (intLit 3))))
    checkSameEval "mod_imp_b1" modImpB1 [[bsLit [0xff, 0x12]], [bsLit []]]

    let modImpB2 := Expr.Lam vbs (Expr.Let [(va, countSetBits (.Var vbs), false)]
      (bin .ModInteger (bin .AddInteger impB (bin .MultiplyInteger (intLit 6) (.Var va))) (intLit 3)))
    checkAlphaEq "mod (idx + (6*a)) 3" (simplifyIntSignParity modImpB2)
      (Expr.Lam vbs (Expr.Let [(va, countSetBits (.Var vbs), false)] (bin .ModInteger impB (intLit 3))))
    checkSameEval "mod_imp_b2" modImpB2 [[bsLit [0xff, 0x12]], [bsLit []]]

    let modTrB := bin .ModInteger
      (bin .AddInteger (bin .MultiplyInteger (intLit 10) (intLit (-3))) tracedB) (intLit 5)
    checkAlphaEq "mod ((10*-3) + tracedB) 5" (simplifyIntSignParity modTrB)
      (bin .ModInteger tracedB (intLit 5))
    checkSameEval "mod_tr_b" modTrB [[]]

    -- 4b: DivideInteger (all 4 Add/Mul orders, positive/negative a, 0 ≤ b < k, k == k' > 0)
    for av in [-13, -1, 0, 1, 13] do
      for (k, b) in [(5, 0), (5, 4), (1, 0), (7, 3)] do
        let wrap (e : Expr) : Expr := Expr.Let [(va, intLit av, false)] e
        let divVariants : List (String × Expr) :=
          [ ("(a*k)+b", wrap (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit k)) (intLit b)) (intLit k)))
          , ("(k*a)+b", wrap (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (intLit k) (.Var va)) (intLit b)) (intLit k)))
          , ("b+(a*k)", wrap (bin .DivideInteger (bin .AddInteger (intLit b) (bin .MultiplyInteger (.Var va) (intLit k))) (intLit k)))
          , ("b+(k*a)", wrap (bin .DivideInteger (bin .AddInteger (intLit b) (bin .MultiplyInteger (intLit k) (.Var va))) (intLit k))) ]
        let expectedDiv := wrap (.Var va)
        for (lbl, expr) in divVariants do
          checkAlphaEq s!"div_{lbl}_{av}_{k}_{b}" (simplifyIntSignParity expr) expectedDiv
          checkSameEval s!"div_{lbl}_{av}_{k}_{b}" expr [[]]

    -- 4b with impure & traced a preserved
    let divImpA := Expr.Lam vbs
      (bin .DivideInteger (bin .AddInteger (intLit 3) (bin .MultiplyInteger (intLit 5) impB)) (intLit 5))
    checkAlphaEq "div (3 + (5 * idx)) 5" (simplifyIntSignParity divImpA)
      (Expr.Lam vbs impB)
    checkSameEval "div_imp_a" divImpA [[bsLit [42]], [bsLit []]]

    let divTrA := bin .DivideInteger
      (bin .AddInteger (bin .MultiplyInteger tracedA (intLit 4)) (intLit 3)) (intLit 4)
    checkAlphaEq "div ((tracedA * 4) + 3) 4" (simplifyIntSignParity divTrA) tracedA
    checkSameEval "div_tr_a" divTrA [[]]

  test "negative_guards" do
    let vx : VarId := ⟨9840, .source, "x"⟩
    let va : VarId := ⟨9841, .source, "a"⟩
    let vb : VarId := ⟨9842, .source, "b"⟩
    let vd : VarId := ⟨9843, .source, "d"⟩
    let vbs : VarId := ⟨9844, .source, "bs"⟩
    let w64 : Int := (2 ^ 64 : Nat)
    let w64m1 : Int := w64 - 1
    let negw64m1 : Int := -(w64 - 1)
    let big : Int := (2 ^ 262144 : Nat)

    let wrapBounded (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let
        [(vx, countSetBits (.Var vbs), false),
         (va, idxBs (.Var vbs) (intLit 0), false),
         (vb, lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)] e)

    let wrapUnIData (e : Expr) : Expr :=
      Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false), (va, intLit 3, false), (vb, intLit 5, false)] e)

    let guardCases : List (String × Expr) :=
      [ -- 1. Input/output literal natAbs >= 2^64 guards
        ("r1 in lit >= 2^64", wrapBounded (bin .SubtractInteger (intLit w64) (bin .AddInteger (.Var vx) (intLit 1))))
      , ("r1 out (c2 - c1) >= 2^64", wrapBounded (bin .SubtractInteger (intLit w64m1) (bin .AddInteger (.Var vx) (intLit (-1)))))
      , ("r1 out (c2 + c1) >= 2^64", wrapBounded (bin .SubtractInteger (intLit w64m1) (bin .SubtractInteger (.Var vx) (intLit 1))))
      , ("r1 out (c1 - c2) <= -2^64", wrapBounded (bin .SubtractInteger (bin .SubtractInteger (intLit negw64m1) (.Var vx)) (intLit 1)))
      , ("r1 out (c1 + c2) >= 2^64", wrapBounded (bin .AddInteger (bin .SubtractInteger (intLit w64m1) (.Var vx)) (intLit 1)))
      , ("r2 in c >= 2^64", wrapBounded (bin .MultiplyInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (intLit w64)))
      , ("r3 out (c1 - c2) >= 2^64", wrapBounded (bin .LessThanInteger (bin .SubtractInteger (intLit w64m1) (.Var vx)) (intLit (-1))))
      , ("r4 mod k >= 2^64", wrapBounded (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit w64)) (.Var vb)) (intLit 2)))
      , ("r4 mod k' >= 2^64", wrapBounded (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit w64)) (.Var vb)) (intLit w64)))
      , ("r4 div k >= 2^64", wrapBounded (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit w64)) (intLit 1)) (intLit w64)))
        -- 2. k' = 0, non-divisible, non-positive k, mismatched k, out-of-range b
      , ("r4 mod k' = 0", wrapBounded (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 4)) (.Var vb)) (intLit 0)))
      , ("r4 mod k % k' != 0", wrapBounded (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 10)) (.Var vb)) (intLit 4)))
      , ("r4 div k' = 0", wrapBounded (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 0)) (intLit 0)) (intLit 0)))
      , ("r4 div k < 0", wrapBounded (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit (-5))) (intLit 1)) (intLit (-5))))
      , ("r4 div k != k'", wrapBounded (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 10)) (intLit 2)) (intLit 5)))
      , ("r4 div b < 0", wrapBounded (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 5)) (intLit (-1))) (intLit 5)))
      , ("r4 div b == k", wrapBounded (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 5)) (intLit 5)) (intLit 5)))
      , ("r4 div b > k", wrapBounded (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 5)) (intLit 6)) (intLit 5)))
        -- 3. Non-total or tracing a in ModInteger
      , ("r4 mod non-total idxBs a", Expr.Lam vbs (Expr.Let [(vb, intLit 3, false)]
          (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (idxBs (.Var vbs) (intLit 0)) (intLit 4)) (.Var vb)) (intLit 2))))
      , ("r4 mod Error a", wrapBounded (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger .Error (intLit 4)) (.Var vb)) (intLit 2)))
      , ("r4 mod traced a", wrapBounded (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (traced "T" (intLit 3)) (intLit 4)) (.Var vb)) (intLit 2)))
      , ("r4 mod tracedCase a", wrapBounded (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (Expr.Case (traced "T" (boolLit true)) [intLit 3, intLit 5]) (intLit 4)) (.Var vb)) (intLit 2)))
        -- 4. Unbounded UnIData, unknown Lam param, unbounded lenBs
      , ("r1 unIData", wrapUnIData (bin .SubtractInteger (intLit 10) (bin .AddInteger (.Var vx) (intLit 3))))
      , ("r2 unIData", wrapUnIData (bin .MultiplyInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (intLit 5)))
      , ("r3 unIData", wrapUnIData (bin .LessThanInteger (bin .SubtractInteger (intLit 10) (.Var vx)) (intLit 3)))
      , ("r4 mod unIData a", wrapUnIData (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var vx) (intLit 4)) (.Var vb)) (intLit 2)))
      , ("r4 mod unIData b", Expr.Lam vd (Expr.Let [(va, intLit 3, false), (vb, unIData (.Var vd), false)]
          (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 4)) (.Var vb)) (intLit 2))))
      , ("r4 div unIData a", wrapUnIData (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var vx) (intLit 5)) (intLit 2)) (intLit 5)))
      , ("r2 lam param", Expr.Lam vx (bin .MultiplyInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (intLit 4)))
      , ("r3 unbounded lenBs", Expr.Lam vbs (bin .EqualsInteger (bin .SubtractInteger (intLit 10) (lenBs (.Var vbs))) (intLit 3)))
      , ("wrong lit type", wrapBounded (bin .LessThanInteger (bin .SubtractInteger (.Lit (.Integer 10, .AtomicType .TypeBool)) (.Var vx)) (intLit 3))) ]

    for (label, expr) in guardCases do
      checkAlphaEq label (simplifyIntSignParity expr) expr

    checkSameEval "neg_mod_idx_oob"
      (Expr.Lam vbs (Expr.Let [(vb, intLit 3, false)]
        (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (idxBs (.Var vbs) (intLit 0)) (intLit 4)) (.Var vb)) (intLit 2))))
      [[bsLit [1]], [bsLit []]]
    checkSameEval "neg_mod_traced_a"
      (Expr.Let [(vb, intLit 3, false)]
        (bin .ModInteger (bin .AddInteger (bin .MultiplyInteger (traced "T" (intLit 3)) (intLit 4)) (.Var vb)) (intLit 2)))
      [[]]
    checkSameEval "neg_div_unidata_big"
      (wrapUnIData (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var vx) (intLit 5)) (intLit 2)) (intLit 5)))
      [[dataLit (.I 7)], [dataLit (.I big)]]

  test "hygiene_shadowing_case_arms_fix_and_idempotency" do
    let vx : VarId := ⟨9850, .source, "x"⟩
    let va : VarId := ⟨9851, .source, "a"⟩
    let vb : VarId := ⟨9852, .source, "b"⟩
    let vd : VarId := ⟨9853, .source, "d"⟩
    let vbs : VarId := ⟨9854, .source, "bs"⟩
    let vf : VarId := ⟨9855, .source, "f"⟩
    let big : Int := (2 ^ 262144 : Nat)

    -- Shadowed Let: outer x bounded, inner x unbounded -> must NOT rewrite inner
    let shadowLet := Expr.Lam vd
      (Expr.Let [(vx, intLit 5, false)]
        (Expr.Let [(vx, unIData (.Var vd), false)]
          (bin .MultiplyInteger (bin .SubtractInteger (intLit 0) (.Var vx)) (intLit 3))))
    checkAlphaEq "shadowed Let unchanged" (simplifyIntSignParity shadowLet) shadowLet
    checkSameEval "shadow_let" shadowLet [[dataLit (.I 4)], [dataLit (.I big)]]

    -- Shadowed Lam: outer x bounded, inner x unknown Lam param -> must NOT rewrite inner
    let shadowLam := Expr.Let [(vx, intLit 5, false)]
      (Expr.Lam vx (bin .LessThanInteger (bin .SubtractInteger (intLit 10) (.Var vx)) (intLit 3)))
    checkAlphaEq "shadowed Lam unchanged" (simplifyIntSignParity shadowLam) shadowLam

    -- Shadowed Fix: outer f bounded, inner f recursive Fix binder -> must NOT rewrite inner
    let shadowFix := Expr.Let [(vf, intLit 5, false)]
      (Expr.Fix vf (Expr.Lam vx
        (bin .DivideInteger (bin .AddInteger (bin .MultiplyInteger (.Var vf) (intLit 5)) (intLit 2)) (intLit 5))))
    checkAlphaEq "shadowed Fix unchanged" (simplifyIntSignParity shadowFix) shadowFix

    -- Shadowed Case lambda arm: outer x bounded, Case arm binds x -> must NOT rewrite arm body
    let shadowCaseArm := Expr.Let [(vx, intLit 5, false)]
      (Expr.Case (.Constr 0 [intLit big])
        [Expr.Lam vx (bin .SubtractInteger (intLit 20) (bin .AddInteger (.Var vx) (intLit 4)))])
    checkAlphaEq "shadowed Case lambda arm unchanged" (simplifyIntSignParity shadowCaseArm) shadowCaseArm

    -- Outer x unbounded, inner x bounded -> inner rewrites cleanly
    let shadowInnerBounded := Expr.Lam vd (Expr.Lam vbs
      (Expr.Let [(vx, unIData (.Var vd), false)]
        (Expr.Let [(vx, countSetBits (.Var vbs), false)]
          (bin .EqualsInteger (bin .SubtractInteger (intLit 12) (.Var vx)) (intLit 5)))))
    checkSameEval "shadow_inner_bounded" shadowInnerBounded
      [[dataLit (.I big), bsLit [0xff]], [dataLit (.I 1), bsLit []]]
    let onceShadow := simplifyIntSignParity shadowInnerBounded
    checkAlphaEq "idempotent shadowInnerBounded" (simplifyIntSignParity onceShadow) onceShadow

    -- Combined Fix / Lam / Case multi-rule chaining + idempotency
    let fixProg := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(va, countSetBits (.Var vbs), false),
                 (vb, idxBs (.Var vbs) (intLit 0), false)]
        (Expr.Constr 0
          [ bin .SubtractInteger (intLit 20)
              (bin .AddInteger (bin .DivideInteger
                (bin .AddInteger (bin .MultiplyInteger (.Var va) (intLit 5)) (intLit 3)) (intLit 5)) (intLit 7))
          , bin .MultiplyInteger (bin .SubtractInteger (intLit 0) (.Var vb)) (intLit (-4))
          , bin .LessThanInteger (bin .SubtractInteger (intLit 15) (.Var va)) (intLit 6)
          , bin .ModInteger (bin .AddInteger (.Var vb) (bin .MultiplyInteger (intLit 12) (.Var va))) (intLit 4) ])))
    let expectedFix := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(va, countSetBits (.Var vbs), false),
                 (vb, idxBs (.Var vbs) (intLit 0), false)]
        (Expr.Constr 0
          [ bin .SubtractInteger (intLit 13) (.Var va)
          , bin .MultiplyInteger (.Var vb) (intLit 4)
          , bin .LessThanInteger (intLit 9) (.Var va)
          , bin .ModInteger (.Var vb) (intLit 4) ])))
    let onceFix := simplifyIntSignParity fixProg
    checkAlphaEq "Fix/Lam combined rewrite" onceFix expectedFix
    checkAlphaEq "idempotent Fix/Lam" (simplifyIntSignParity onceFix) onceFix

end Test.MIR.Opt.IntegerSignParityAlgebra
