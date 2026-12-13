import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ComparisonNegation
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ComparisonNegation

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def bin (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def app2 (fn left right : Expr) : Expr :=
  .App (.App fn left) right

private def bsLit (values : List UInt8) : Expr :=
  .Lit (.ByteString ⟨values.toArray⟩, .AtomicType .TypeByteString)

private def strLit (value : String) : Expr :=
  .Lit (.String value, .AtomicType .TypeString)

private def dataLit (value : Moist.Plutus.Data) : Expr :=
  .Lit (.Data value, .AtomicType .TypeData)

private def traced (message : String) (value : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (strLit message)) value

private def negBoolCase (scrut : Expr) : Expr :=
  .Case scrut [boolLit true, boolLit false]

private def iteDirect (sel cond t f : Expr) : Expr :=
  .App (.App (.App sel cond) t) f

private def countSetBits (bs : Expr) : Expr :=
  .App (.Builtin .CountSetBits) bs

private def idxBs (bs idx : Expr) : Expr :=
  bin .IndexByteString bs idx

private def lenBs (bs : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) bs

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
  let after := simplifyComparisonNegation before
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

def tests : TestTree := suite "comparison-negation" do
  test "rule1_negated_comparison_elimination" do
    let vx : VarId := ⟨9400, .source, "x"⟩
    let vy : VarId := ⟨9401, .source, "y"⟩
    let vcmp : VarId := ⟨9402, .source, "cmp"⟩
    let vbs1 : VarId := ⟨9403, .source, "bs1"⟩
    let vbs2 : VarId := ⟨9404, .source, "bs2"⟩

    -- not (x < y) ⟶ y <= x
    let ltInt := Expr.Lam vx (Expr.Lam vy (negBoolCase (bin .LessThanInteger (.Var vx) (.Var vy))))
    checkAlphaEq "not (x < y)" (simplifyComparisonNegation ltInt)
      (.Lam vx (.Lam vy (bin .LessThanEqualsInteger (.Var vy) (.Var vx))))
    checkSameEval "lt_int" ltInt
      [[intLit 1, intLit 2], [intLit 2, intLit 2], [intLit 3, intLit 2], [intLit (-5), intLit 0]]

    -- not (x <= y) ⟶ y < x (with let-bound comparison resolved via resolveHead and total+trace-free AddInteger)
    let leInt := Expr.Lam vy
      (Expr.Let [(vx, intLit 5, false), (vcmp, .Builtin .LessThanEqualsInteger, false)]
        (negBoolCase (app2 (.Var vcmp) (bin .AddInteger (.Var vx) (intLit 1)) (.Var vy))))
    checkAlphaEq "not (x + 1 <= y) via let-bound cmp" (simplifyComparisonNegation leInt)
      (.Lam vy
        (.Let [(vx, intLit 5, false), (vcmp, .Builtin .LessThanEqualsInteger, false)]
          (bin .LessThanInteger (.Var vy) (bin .AddInteger (.Var vx) (intLit 1)))))
    checkSameEval "le_int" leInt
      [[intLit 5], [intLit 6], [intLit 7]]

    -- not (bs1 < bs2) ⟶ bs2 <= bs1
    let ltBs := Expr.Lam vbs1 (Expr.Lam vbs2
      (negBoolCase (bin .LessThanByteString (.Var vbs1) (.Var vbs2))))
    checkAlphaEq "not (bs1 < bs2)" (simplifyComparisonNegation ltBs)
      (.Lam vbs1 (.Lam vbs2 (bin .LessThanEqualsByteString (.Var vbs2) (.Var vbs1))))
    checkSameEval "lt_bs" ltBs
      [ [bsLit [1], bsLit [2]]
      , [bsLit [1, 2], bsLit [1, 2]]
      , [bsLit [1, 2], bsLit [1]]
      , [bsLit [], bsLit [0]]
      , [bsLit [], bsLit []] ]

    -- not (bs1 <= bs2) ⟶ bs2 < bs1
    let leBs := Expr.Lam vbs1 (Expr.Lam vbs2
      (negBoolCase (bin .LessThanEqualsByteString (.Var vbs1) (.Var vbs2))))
    checkAlphaEq "not (bs1 <= bs2)" (simplifyComparisonNegation leBs)
      (.Lam vbs1 (.Lam vbs2 (bin .LessThanByteString (.Var vbs2) (.Var vbs1))))
    checkSameEval "le_bs" leBs
      [ [bsLit [1], bsLit [2]]
      , [bsLit [1, 2], bsLit [1, 2]]
      , [bsLit [1, 2], bsLit [1]]
      , [bsLit [], bsLit [0]]
      , [bsLit [], bsLit []] ]

    -- Variant E huge int / huge bytestring on both operands still matches (both error identically)
    let bigInt : Int := (2 ^ 262144 : Nat)
    let hugeIntCmp := negBoolCase (bin .LessThanInteger (intLit bigInt) (intLit 0))
    checkAlphaEq "huge int cmp flips" (simplifyComparisonNegation hugeIntCmp)
      (bin .LessThanEqualsInteger (intLit 0) (intLit bigInt))
    checkSameEval "huge_int_cmp" hugeIntCmp [[]]

    let hugeBs := bsLit (List.replicate 65537 0x41)
    let hugeBsCmp := negBoolCase (bin .LessThanByteString hugeBs (bsLit [0x41]))
    checkAlphaEq "huge bs cmp flips" (simplifyComparisonNegation hugeBsCmp)
      (bin .LessThanEqualsByteString (bsLit [0x41]) hugeBs)
    checkSameEval "huge_bs_cmp" hugeBsCmp [[]]

  test "rule2_unforced_ite_bool_normalization" do
    let vx : VarId := ⟨9410, .source, "x"⟩
    let vy : VarId := ⟨9411, .source, "y"⟩
    let vd : VarId := ⟨9412, .source, "d"⟩
    let vsel : VarId := ⟨9413, .source, "sel"⟩
    let vb : VarId := ⟨9414, .source, "b"⟩
    let selIte := .Force (.Builtin .IfThenElse)

    -- IfThenElse cond True False ⟶ cond (with let-bound selector)
    let iteTF := Expr.Lam vx (Expr.Lam vy
      (Expr.Let [(vsel, selIte, false)]
        (iteDirect (.Var vsel) (bin .EqualsInteger (.Var vx) (.Var vy)) (boolLit true) (boolLit false))))
    checkAlphaEq "ite cond True False" (simplifyComparisonNegation iteTF)
      (.Lam vx (.Lam vy
        (.Let [(vsel, selIte, false)] (bin .EqualsInteger (.Var vx) (.Var vy)))))
    checkSameEval "ite_tf" iteTF [[intLit 3, intLit 3], [intLit 3, intLit 4]]

    -- IfThenElse cond False True when cond does not reduce via Rule 1 ⟶ Case cond [True, False]
    let iteFT_eq := Expr.Lam vx (Expr.Lam vy
      (iteDirect selIte (bin .EqualsInteger (.Var vx) (.Var vy)) (boolLit false) (boolLit true)))
    checkAlphaEq "ite eq False True -> Case eq [True, False]" (simplifyComparisonNegation iteFT_eq)
      (.Lam vx (.Lam vy (negBoolCase (bin .EqualsInteger (.Var vx) (.Var vy)))))
    checkSameEval "ite_ft_eq" iteFT_eq [[intLit 3, intLit 3], [intLit 3, intLit 4]]

    -- IfThenElse (a < b) False True ⟶ immediately applies Rule 1 to b <= a!
    let iteFT_lt := Expr.Lam vx (Expr.Lam vy
      (iteDirect selIte (bin .LessThanInteger (.Var vx) (.Var vy)) (boolLit false) (boolLit true)))
    checkAlphaEq "ite (x < y) False True -> y <= x" (simplifyComparisonNegation iteFT_lt)
      (.Lam vx (.Lam vy (bin .LessThanEqualsInteger (.Var vy) (.Var vx))))
    checkSameEval "ite_ft_lt" iteFT_lt [[intLit 1, intLit 2], [intLit 2, intLit 2], [intLit 3, intLit 2]]

    -- IfThenElse (bs1 <= bs2) False True ⟶ bs2 < bs1
    let iteFT_leBs := Expr.Lam vx (Expr.Lam vy
      (iteDirect selIte (bin .LessThanEqualsByteString (.Var vx) (.Var vy)) (boolLit false) (boolLit true)))
    checkAlphaEq "ite (bs1 <= bs2) False True -> bs2 < bs1" (simplifyComparisonNegation iteFT_leBs)
      (.Lam vx (.Lam vy (bin .LessThanByteString (.Var vy) (.Var vx))))
    checkSameEval "ite_ft_le_bs" iteFT_leBs [[bsLit [1], bsLit [2]], [bsLit [2], bsLit [1]]]

    -- IfThenElse on error-prone knownBoolean (EqualsByteString (UnBData d) #"") preserves failure
    let iteErrCond := Expr.Lam vd
      (iteDirect selIte (bin .EqualsByteString (unBData (.Var vd)) (bsLit [])) (boolLit true) (boolLit false))
    checkAlphaEq "ite err-prone knownBool preserves error" (simplifyComparisonNegation iteErrCond)
      (.Lam vd (bin .EqualsByteString (unBData (.Var vd)) (bsLit [])))
    checkSameEval "ite_err_cond" iteErrCond [[dataLit (.B ⟨#[]⟩)], [dataLit (.B ⟨#[1]⟩)], [dataLit (.I 0)]]

    -- Let-bound knownBoolean variable
    let iteVarCond := Expr.Lam vx
      (Expr.Let [(vb, bin .LessThanInteger (.Var vx) (intLit 10), false)]
        (iteDirect selIte (.Var vb) (boolLit false) (boolLit true)))
    checkAlphaEq "ite let-bound knownBool False True" (simplifyComparisonNegation iteVarCond)
      (.Lam vx
        (.Let [(vb, bin .LessThanInteger (.Var vx) (intLit 10), false)]
          (negBoolCase (.Var vb))))
    checkSameEval "ite_var_cond" iteVarCond [[intLit 5], [intLit 15]]

  test "rule3_bounded_int_offset_comparisons" do
    let vx : VarId := ⟨9420, .source, "x"⟩
    let vbs : VarId := ⟨9421, .source, "bs"⟩
    let vflag : VarId := ⟨9422, .source, "flag"⟩
    let vcmp : VarId := ⟨9423, .source, "cmp"⟩
    let vadd : VarId := ⟨9424, .source, "add"⟩

    let wrap (e : Expr) : Expr :=
      Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)] e)

    -- EqualsInteger (AddInteger x k) x and symmetric, k != 0 (pos and neg), both AddInteger orders
    let eqPosL := wrap (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit 1)) (.Var vx))
    checkAlphaEq "eq (x + 1) x -> false" (simplifyComparisonNegation eqPosL) (wrap (boolLit false))
    checkSameEval "eq_pos_l" eqPosL [[bsLit [0xff]], [bsLit []]]

    let eqNegR := wrap (bin .EqualsInteger (.Var vx) (bin .AddInteger (intLit (-5)) (.Var vx)))
    checkAlphaEq "eq x (-5 + x) -> false" (simplifyComparisonNegation eqNegR) (wrap (boolLit false))
    checkSameEval "eq_neg_r" eqNegR [[bsLit [0x0f]], [bsLit []]]

    -- Resolved heads for cmp and addOp via let-bindings
    let eqResolved := Expr.Lam vbs
      (Expr.Let
        [ (vx, lenBs (bsLit [1, 2, 3]), false)
        , (vcmp, .Builtin .EqualsInteger, false)
        , (vadd, .Builtin .AddInteger, false) ]
        (app2 (.Var vcmp) (app2 (.Var vadd) (intLit 7) (.Var vx)) (.Var vx)))
    checkAlphaEq "eq resolved heads -> false" (simplifyComparisonNegation eqResolved)
      (.Lam vbs
        (.Let
          [ (vx, lenBs (bsLit [1, 2, 3]), false)
          , (vcmp, .Builtin .EqualsInteger, false)
          , (vadd, .Builtin .AddInteger, false) ]
          (boolLit false)))
    checkSameEval "eq_resolved" eqResolved [[bsLit []]]

    -- LessThanInteger x (AddInteger x k) and (AddInteger k x), 0 < k -> true
    let ltPosR1 := wrap (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 3)))
    checkAlphaEq "lt x (x + 3) -> true" (simplifyComparisonNegation ltPosR1) (wrap (boolLit true))
    checkSameEval "lt_pos_r1" ltPosR1 [[bsLit [0xaa]], [bsLit []]]

    let ltPosR2 := wrap (bin .LessThanInteger (.Var vx) (bin .AddInteger (intLit 1) (.Var vx)))
    checkAlphaEq "lt x (1 + x) -> true" (simplifyComparisonNegation ltPosR2) (wrap (boolLit true))
    checkSameEval "lt_pos_r2" ltPosR2 [[bsLit [0xaa]], [bsLit []]]

    -- LessThanInteger (AddInteger x k) x and (AddInteger k x), 0 < k -> false
    let ltPosL1 := wrap (bin .LessThanInteger (bin .AddInteger (.Var vx) (intLit 2)) (.Var vx))
    checkAlphaEq "lt (x + 2) x -> false" (simplifyComparisonNegation ltPosL1) (wrap (boolLit false))
    checkSameEval "lt_pos_l1" ltPosL1 [[bsLit [0xaa]], [bsLit []]]

    let ltPosL2 := wrap (bin .LessThanInteger (bin .AddInteger (intLit 4) (.Var vx)) (.Var vx))
    checkAlphaEq "lt (4 + x) x -> false" (simplifyComparisonNegation ltPosL2) (wrap (boolLit false))
    checkSameEval "lt_pos_l2" ltPosL2 [[bsLit [0xaa]], [bsLit []]]

    -- LessThanEqualsInteger x (AddInteger x k) and (AddInteger k x), 0 ≤ k -> true (including k = 0!)
    let leZeroR := wrap (bin .LessThanEqualsInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 0)))
    checkAlphaEq "le x (x + 0) -> true" (simplifyComparisonNegation leZeroR) (wrap (boolLit true))
    checkSameEval "le_zero_r" leZeroR [[bsLit [0xaa]], [bsLit []]]

    let lePosR := wrap (bin .LessThanEqualsInteger (.Var vx) (bin .AddInteger (intLit 9) (.Var vx)))
    checkAlphaEq "le x (9 + x) -> true" (simplifyComparisonNegation lePosR) (wrap (boolLit true))
    checkSameEval "le_pos_r" lePosR [[bsLit [0xaa]], [bsLit []]]

    -- Case of boundedIntVal arms also satisfies boundedIntVal
    let caseBounded := Expr.Lam vflag (Expr.Lam vbs
      (Expr.Let [(vx, Expr.Case (.Var vflag) [intLit 10, idxBs (.Var vbs) (intLit 0)], false)]
        (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 1)))))
    checkAlphaEq "case boundedIntVal offset -> true" (simplifyComparisonNegation caseBounded)
      (.Lam vflag (.Lam vbs
        (.Let [(vx, Expr.Case (.Var vflag) [intLit 10, idxBs (.Var vbs) (intLit 0)], false)]
          (boolLit true))))
    checkSameEval "case_bounded_offset" caseBounded
      [[boolLit false, bsLit [5]], [boolLit true, bsLit [5]], [boolLit false, bsLit []]]

    -- Composition: IfThenElse (LessThanEqualsInteger (x + 1) x) False True ⟶ LessThanInteger x (x + 1) ⟶ True
    let composed := Expr.Let [(vx, intLit 42, false)]
      (iteDirect (.Force (.Builtin .IfThenElse))
        (bin .LessThanEqualsInteger (bin .AddInteger (.Var vx) (intLit 1)) (.Var vx))
        (boolLit false) (boolLit true))
    checkAlphaEq "composed ite + negatedCmp + offset -> true" (simplifyComparisonNegation composed)
      (.Let [(vx, intLit 42, false)] (boolLit true))
    checkSameEval "composed_rules" composed [[]]

  test "negative_guards" do
    let vx : VarId := ⟨9430, .source, "x"⟩
    let vy : VarId := ⟨9431, .source, "y"⟩
    let vd : VarId := ⟨9432, .source, "d"⟩
    let vf : VarId := ⟨9433, .source, "f"⟩
    let selIte := .Force (.Builtin .IfThenElse)

    -- 1. Impure / tracing operand swap guards for Rule 1
    let tracedL := negBoolCase (bin .LessThanInteger (traced "A" (intLit 1)) (traced "B" (intLit 2)))
    let tracedOne := negBoolCase (bin .LessThanInteger (traced "A" (intLit 1)) (intLit 2))
    let impureDiv := Expr.Lam vx (Expr.Lam vy
      (negBoolCase (bin .LessThanInteger (bin .DivideInteger (.Var vx) (.Var vy)) (intLit 0))))
    let impureUnIData := Expr.Lam vd
      (negBoolCase (bin .LessThanInteger (unIData (.Var vd)) (intLit 5)))
    let unboundedAddSwap := Expr.Lam vx (Expr.Lam vy
      (negBoolCase (bin .LessThanEqualsInteger (bin .AddInteger (.Var vx) (intLit 1)) (.Var vy))))
    let wrongArms := negBoolCase (bin .EqualsInteger (intLit 1) (intLit 2))
    let flippedArms := Expr.Case (bin .LessThanInteger (intLit 1) (intLit 2)) [boolLit false, boolLit true]

    for (label, expr) in [
        ("traced both operands", tracedL),
        ("traced one operand", tracedOne),
        ("impure DivideInteger operand", impureDiv),
        ("impure UnIData operand", impureUnIData),
        ("unbounded AddInteger param operand", unboundedAddSwap),
        ("EqualsInteger not in Rule 1", wrongArms),
        ("Case [False, True] not in Rule 1", flippedArms)] do
      checkAlphaEq label (simplifyComparisonNegation expr) expr
    checkSameEval "neg_traced_both" tracedL [[]]
    checkSameEval "neg_traced_one" tracedOne [[]]
    checkSameEval "neg_impure_div" impureDiv [[intLit 4, intLit 2], [intLit 4, intLit 0]]
    checkSameEval "neg_impure_unidata" impureUnIData [[dataLit (.I 3)], [dataLit (.B ⟨#[]⟩)]]

    -- 2. Non-Bool / unknown-type / forced / wrong-arms IfThenElse guards for Rule 2
    let unknownCond := Expr.Lam vx (iteDirect selIte (.Var vx) (boolLit true) (boolLit false))
    let intCond := iteDirect selIte (intLit 1) (boolLit true) (boolLit false)
    let forcedIte := .Force (iteDirect selIte (boolLit true) (.Delay (boolLit true)) (.Delay (boolLit false)))
    let delayedArms := iteDirect selIte (boolLit true) (.Delay (boolLit true)) (.Delay (boolLit false))
    let sameArms := iteDirect selIte (boolLit true) (boolLit true) (boolLit true)
    let intArms := iteDirect selIte (boolLit true) (intLit 1) (intLit 0)

    for (label, expr) in [
        ("unknown param cond", unknownCond),
        ("int cond", intCond),
        ("forced IfThenElse with delayed arms", forcedIte),
        ("delayed arms", delayedArms),
        ("same True True arms", sameArms),
        ("int arms", intArms)] do
      checkAlphaEq label (simplifyComparisonNegation expr) expr
    checkSameEval "neg_unknown_cond" unknownCond [[boolLit true], [intLit 1]]
    checkSameEval "neg_int_cond" intCond [[]]

    -- 3. Variant E huge-int >= 2^64, unbounded, distinct vars, and k sign guards for Rule 3
    let w64 : Int := (2 ^ 64 : Nat)
    let big : Int := (2 ^ 262144 : Nat)

    let hugeVarEq := Expr.Let [(vx, intLit w64, false)]
      (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit 1)) (.Var vx))
    let hugeVarLt := Expr.Let [(vx, intLit (-w64), false)]
      (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 1)))
    let hugeVarBig := Expr.Let [(vx, intLit big, false)]
      (bin .LessThanEqualsInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 0)))
    let hugeOffsetEq := Expr.Let [(vx, intLit 5, false)]
      (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit w64)) (.Var vx))
    let hugeOffsetLt := Expr.Let [(vx, intLit 5, false)]
      (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit w64)))
    let hugeOffsetNeg := Expr.Let [(vx, intLit 5, false)]
      (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit (-w64))) (.Var vx))
    let unboundedUnIData := Expr.Lam vd
      (Expr.Let [(vx, unIData (.Var vd), false)]
        (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 1))))
    let unknownParam := Expr.Lam vx
      (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 1)))
    let eqZeroOffset := Expr.Let [(vx, intLit 5, false)]
      (bin .EqualsInteger (bin .AddInteger (.Var vx) (intLit 0)) (.Var vx))
    let ltZeroOffset := Expr.Let [(vx, intLit 5, false)]
      (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 0)))
    let ltNegOffset := Expr.Let [(vx, intLit 5, false)]
      (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit (-1))))
    let ltLeftNegOffset := Expr.Let [(vx, intLit 5, false)]
      (bin .LessThanInteger (bin .AddInteger (.Var vx) (intLit (-1))) (.Var vx))
    let leNegOffset := Expr.Let [(vx, intLit 5, false)]
      (bin .LessThanEqualsInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit (-1))))
    let distinctVars := Expr.Let [(vx, intLit 5, false), (vy, intLit 5, false)]
      (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vy) (intLit 1)))
    let wrongLitType := Expr.Let [(vx, intLit 5, false)]
      (bin .LessThanInteger (.Var vx)
        (bin .AddInteger (.Var vx) (.Lit (.Integer 1, .AtomicType .TypeBool))))

    for (label, expr) in [
        ("huge var >= 2^64 eq", hugeVarEq),
        ("huge var <= -2^64 lt", hugeVarLt),
        ("huge var >= 2^262144 le", hugeVarBig),
        ("huge offset >= 2^64 eq", hugeOffsetEq),
        ("huge offset >= 2^64 lt", hugeOffsetLt),
        ("huge neg offset <= -2^64 eq", hugeOffsetNeg),
        ("unbounded UnIData var", unboundedUnIData),
        ("unbounded lambda param", unknownParam),
        ("EqualsInteger (x + 0) x", eqZeroOffset),
        ("LessThanInteger x (x + 0)", ltZeroOffset),
        ("LessThanInteger x (x + (-1))", ltNegOffset),
        ("LessThanInteger (x + (-1)) x", ltLeftNegOffset),
        ("LessThanEqualsInteger x (x + (-1))", leNegOffset),
        ("distinct vars x != y", distinctVars),
        ("wrong lit type", wrongLitType)] do
      checkAlphaEq label (simplifyComparisonNegation expr) expr
    checkSameEval "neg_huge_var_eq" hugeVarEq [[]]
    checkSameEval "neg_huge_var_big" hugeVarBig [[]]
    checkSameEval "neg_huge_offset_lt" hugeOffsetLt [[]]
    checkSameEval "neg_unbounded_unidata" unboundedUnIData [[dataLit (.I 5)], [dataLit (.I big)]]

    -- Unapplied builtin does not crash or mis-rewrite
    let partialBuiltin := .App (.Builtin .LessThanInteger) (intLit 0)
    checkAlphaEq "partial builtin unchanged" (simplifyComparisonNegation partialBuiltin) partialBuiltin

    -- Impure function head does not rewrite
    let unknownFun := Expr.Lam vf
      (negBoolCase (app2 (.Var vf) (intLit 1) (intLit 2)))
    checkAlphaEq "unknown fun cmp unchanged" (simplifyComparisonNegation unknownFun) unknownFun

  test "hygiene_and_idempotency" do
    let vx : VarId := ⟨9440, .source, "x"⟩
    let vbs : VarId := ⟨9441, .source, "bs"⟩
    let vf : VarId := ⟨9442, .source, "f"⟩

    -- Shadowed binder: outer x is unbounded, inner x is bounded
    let shadowed := Expr.Lam vbs
      (Expr.Let [(vx, unIData (dataLit (.I 10)), false)]
        (Expr.Let [(vx, countSetBits (.Var vbs), false)]
          (negBoolCase (bin .LessThanInteger (bin .AddInteger (.Var vx) (intLit 1)) (.Var vx)))))
    checkSameEval "shadowed_binders" shadowed [[bsLit [0xff]], [bsLit []]]
    let once := simplifyComparisonNegation shadowed
    let twice := simplifyComparisonNegation once
    checkAlphaEq "idempotent shadowed" twice once

    -- Fix/Lam traversal preserved
    let fixProg := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, countSetBits (.Var vbs), false)]
        (iteDirect (.Force (.Builtin .IfThenElse))
          (bin .LessThanInteger (.Var vx) (bin .AddInteger (.Var vx) (intLit 2)))
          (boolLit true) (boolLit false))))
    let expectedFix := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, countSetBits (.Var vbs), false)]
        (boolLit true)))
    checkAlphaEq "Fix/Lam preserved" (simplifyComparisonNegation fixProg) expectedFix
    checkAlphaEq "idempotent Fix/Lam" (simplifyComparisonNegation expectedFix) expectedFix

end Test.MIR.Opt.ComparisonNegation
