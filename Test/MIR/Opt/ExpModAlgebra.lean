import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ExpModAlgebra
import Moist.MIR.Lower
import Moist.Plutus.Eval

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ExpModAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Test.MIR Test.Framework

private def bin (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

private def expMod (b e m : Expr) : Expr :=
  .App (.App (.App (.Builtin .ExpModInteger) b) e) m

private def modInt (b m : Expr) : Expr :=
  bin .ModInteger b m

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

private def findFirstSetBit (bs : Expr) : Expr :=
  .App (.Builtin .FindFirstSetBit) bs

private def lenBs (bs : Expr) : Expr :=
  .App (.Builtin .LengthOfByteString) bs

private def replicateByte (count byte : Expr) : Expr :=
  bin .ReplicateByte count byte

private def sliceBs (start len bs : Expr) : Expr :=
  .App (.App (.App (.Builtin .SliceByteString) start) len) bs

private def encodeUtf8 (s : Expr) : Expr :=
  .App (.Builtin .EncodeUtf8) s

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
  let after := simplifyExpMod before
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

def tests : TestTree := suite "expModInteger algebra" do
  test "positive_rule1_modulus_one" do
    let vb : VarId := ⟨9400, .source, "b"⟩
    let ve : VarId := ⟨9401, .source, "e"⟩
    let big : Int := (2 ^ 262144 : Nat)

    -- Literals (including 0, negative exponent, huge integers beyond expModBound)
    let eLit := expMod (intLit 7) (intLit 3) (intLit 1)
    checkAlphaEq "expMod 7 3 1 -> 0" (simplifyExpMod eLit) (intLit 0)
    checkSameEval "rule1_lit" eLit [[]]

    let eZeroNeg := expMod (intLit 0) (intLit (-5)) (intLit 1)
    checkAlphaEq "expMod 0 (-5) 1 -> 0" (simplifyExpMod eZeroNeg) (intLit 0)
    checkSameEval "rule1_zero_neg" eZeroNeg [[]]

    let eHuge := expMod (intLit big) (intLit (-big)) (intLit 1)
    checkAlphaEq "expMod big (-big) 1 -> 0" (simplifyExpMod eHuge) (intLit 0)
    checkSameEval "rule1_huge" eHuge [[]]

    -- Total knownInteger expressions via let-bound vars and bounded arithmetic
    let eVars := Expr.Let [(vb, intLit 42, false), (ve, intLit (-9), false)]
      (expMod (.Var vb) (.Var ve) (intLit 1))
    checkAlphaEq "expMod vb ve 1 -> 0" (simplifyExpMod eVars)
      (Expr.Let [(vb, intLit 42, false), (ve, intLit (-9), false)] (intLit 0))
    checkSameEval "rule1_vars" eVars [[]]

    let eArith := Expr.Let [(vb, intLit 10, false), (ve, intLit 20, false)]
      (expMod (bin .AddInteger (.Var vb) (intLit 3)) (bin .SubtractInteger (.Var ve) (intLit 5)) (intLit 1))
    checkAlphaEq "expMod arith 1 -> 0" (simplifyExpMod eArith)
      (Expr.Let [(vb, intLit 10, false), (ve, intLit 20, false)] (intLit 0))
    checkSameEval "rule1_arith" eArith [[]]

  test "positive_rule2_base_one" do
    let ve : VarId := ⟨9410, .source, "e"⟩
    let vbs : VarId := ⟨9411, .source, "bs"⟩
    let vflag : VarId := ⟨9412, .source, "flag"⟩

    -- Positive, zero, and negative exponent literals
    for expVal in [-7, -1, 0, 1, 13] do
      let e := expMod (intLit 1) (intLit expVal) (intLit 97)
      checkAlphaEq s!"expMod 1 {expVal} 97 -> 1" (simplifyExpMod e) (intLit 1)
      checkSameEval s!"rule2_lit_{expVal}" e [[]]

    -- Large modulus up to expModBound
    let eMaxMod := expMod (intLit 1) (intLit (-3)) (intLit Moist.CEK.expModBound)
    checkAlphaEq "expMod 1 (-3) expModBound -> 1" (simplifyExpMod eMaxMod) (intLit 1)
    checkSameEval "rule2_max_mod" eMaxMod [[]]

    -- Let-bound universalBoundedInt64 (IndexByteString, CountSetBits of boundedBS, Case)
    let eVar := Expr.Lam vbs
      (Expr.Let [(ve, countSetBits (replicateByte (intLit 3) (intLit 0x5a)), false)]
        (expMod (intLit 1) (.Var ve) (intLit 17)))
    checkAlphaEq "expMod 1 ve 17 -> 1" (simplifyExpMod eVar)
      (Expr.Lam vbs
        (Expr.Let [(ve, countSetBits (replicateByte (intLit 3) (intLit 0x5a)), false)]
          (intLit 1)))
    checkSameEval "rule2_var_count" eVar [[bsLit []]]

    let eCase := Expr.Lam vflag (Expr.Lam vbs
      (Expr.Let [(ve, Expr.Case (.Var vflag) [intLit (-2), lenBs (encodeUtf8 (strLit "abc"))], false)]
        (expMod (intLit 1) (.Var ve) (intLit 19))))
    checkAlphaEq "expMod 1 case 19 -> 1" (simplifyExpMod eCase)
      (Expr.Lam vflag (Expr.Lam vbs
        (Expr.Let [(ve, Expr.Case (.Var vflag) [intLit (-2), lenBs (encodeUtf8 (strLit "abc"))], false)]
          (intLit 1))))
    checkSameEval "rule2_case" eCase [[boolLit false, bsLit []], [boolLit true, bsLit []]]

  test "positive_rule3_exp_zero" do
    let vb : VarId := ⟨9420, .source, "b"⟩
    let vbs : VarId := ⟨9421, .source, "bs"⟩

    -- b = 0, negative, positive, and max modulus
    for bVal in [-100, 0, 1, 999] do
      let e := expMod (intLit bVal) (intLit 0) (intLit 23)
      checkAlphaEq s!"expMod {bVal} 0 23 -> 1" (simplifyExpMod e) (intLit 1)
      checkSameEval s!"rule3_lit_{bVal}" e [[]]

    let eMaxMod := expMod (intLit 0) (intLit 0) (intLit Moist.CEK.expModBound)
    checkAlphaEq "expMod 0 0 expModBound -> 1" (simplifyExpMod eMaxMod) (intLit 1)
    checkSameEval "rule3_max_mod" eMaxMod [[]]

    -- Let-bound universalBoundedInt64 (LengthOfByteString of SliceByteString, FindFirstSetBit of lit)
    let eSliceLen := Expr.Lam vbs
      (Expr.Let [(vb, lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)]
        (expMod (.Var vb) (intLit 0) (intLit 31)))
    checkAlphaEq "expMod (len slice) 0 31 -> 1" (simplifyExpMod eSliceLen)
      (Expr.Lam vbs
        (Expr.Let [(vb, lenBs (sliceBs (intLit 0) (intLit 4) (.Var vbs)), false)]
          (intLit 1)))
    checkSameEval "rule3_slice_len" eSliceLen [[bsLit [1, 2, 3, 4, 5]], [bsLit []]]

    let eFfs := Expr.Let [(vb, findFirstSetBit (bsLit [0x00, 0x08]), false)]
      (expMod (.Var vb) (intLit 0) (intLit 37))
    checkAlphaEq "expMod ffs 0 37 -> 1" (simplifyExpMod eFfs)
      (Expr.Let [(vb, findFirstSetBit (bsLit [0x00, 0x08]), false)] (intLit 1))
    checkSameEval "rule3_ffs" eFfs [[]]

  test "positive_rule4_base_zero_pos_exp" do
    let ve : VarId := ⟨9430, .source, "e"⟩
    let vlen : VarId := ⟨9431, .source, "len"⟩
    let vbs : VarId := ⟨9432, .source, "bs"⟩
    let vflag : VarId := ⟨9433, .source, "flag"⟩

    let eLit := expMod (intLit 0) (intLit 5) (intLit 41)
    checkAlphaEq "expMod 0 5 41 -> 0" (simplifyExpMod eLit) (intLit 0)
    checkSameEval "rule4_lit" eLit [[]]

    let eMaxMod := expMod (intLit 0) (intLit 9) (intLit Moist.CEK.expModBound)
    checkAlphaEq "expMod 0 9 expModBound -> 0" (simplifyExpMod eMaxMod) (intLit 0)
    checkSameEval "rule4_max_mod" eMaxMod [[]]

    -- AddInteger (LengthOfByteString bs) k and symmetric k + LengthOfByteString bs
    let eAddL := Expr.Lam vbs
      (Expr.Let [(vlen, lenBs (sliceBs (intLit 0) (intLit 5) (.Var vbs)), false),
                 (ve, bin .AddInteger (.Var vlen) (intLit 1), false)]
        (expMod (intLit 0) (.Var ve) (intLit 43)))
    checkAlphaEq "expMod 0 (len+1) 43 -> 0" (simplifyExpMod eAddL)
      (Expr.Lam vbs
        (Expr.Let [(vlen, lenBs (sliceBs (intLit 0) (intLit 5) (.Var vbs)), false),
                   (ve, bin .AddInteger (.Var vlen) (intLit 1), false)]
          (intLit 0)))
    checkSameEval "rule4_add_l" eAddL [[bsLit [1, 2, 3]], [bsLit []]]

    let eAddR := Expr.Let [(ve, bin .AddInteger (intLit 2) (lenBs (bsLit [1, 2, 3])), false)]
      (expMod (intLit 0) (.Var ve) (intLit 47))
    checkAlphaEq "expMod 0 (2+len) 47 -> 0" (simplifyExpMod eAddR)
      (Expr.Let [(ve, bin .AddInteger (intLit 2) (lenBs (bsLit [1, 2, 3])), false)] (intLit 0))
    checkSameEval "rule4_add_r" eAddR [[]]

    -- Case of knownPosBoundedInt
    let eCase := Expr.Lam vflag
      (Expr.Let [(ve, Expr.Case (.Var vflag)
          [intLit 2, bin .AddInteger (lenBs (replicateByte (intLit 4) (intLit 1))) (intLit 3)], false)]
        (expMod (intLit 0) (.Var ve) (intLit 53)))
    checkAlphaEq "expMod 0 case 53 -> 0" (simplifyExpMod eCase)
      (Expr.Lam vflag
        (Expr.Let [(ve, Expr.Case (.Var vflag)
            [intLit 2, bin .AddInteger (lenBs (replicateByte (intLit 4) (intLit 1))) (intLit 3)], false)]
          (intLit 0)))
    checkSameEval "rule4_case" eCase [[boolLit false], [boolLit true]]

  test "positive_rule5_exp_one" do
    let vbs : VarId := ⟨9440, .source, "bs"⟩

    -- Literal negative & positive bases
    let eLit := expMod (intLit (-5)) (intLit 1) (intLit 13)
    checkAlphaEq "expMod (-5) 1 13 -> mod (-5) 13" (simplifyExpMod eLit) (modInt (intLit (-5)) (intLit 13))
    checkSameEval "rule5_lit" eLit [[]]

    -- Non-pure / possibly-failing / tracing universalBoundedInt64 base is preserved!
    let eIdx := Expr.Lam vbs (expMod (idxBs (.Var vbs) (intLit 0)) (intLit 1) (intLit 17))
    checkAlphaEq "expMod (idxBs bs 0) 1 17 -> mod (idxBs bs 0) 17" (simplifyExpMod eIdx)
      (Expr.Lam vbs (modInt (idxBs (.Var vbs) (intLit 0)) (intLit 17)))
    checkSameEval "rule5_idx" eIdx [[bsLit [42]], [bsLit []]]

    let eCount := expMod (countSetBits (bsLit [0xff, 0x05])) (intLit 1) (intLit 7)
    checkAlphaEq "expMod countSetBits 1 7 -> mod countSetBits 7" (simplifyExpMod eCount)
      (modInt (countSetBits (bsLit [0xff, 0x05])) (intLit 7))
    checkSameEval "rule5_count" eCount [[]]

  test "positive_rule6_mod_base" do
    let vbs : VarId := ⟨9450, .source, "bs"⟩

    -- Positive, zero, negative (coprime), negative (divisible), negative (non-coprime)
    let ePos := Expr.Lam vbs
      (expMod (modInt (idxBs (.Var vbs) (intLit 0)) (intLit 13)) (intLit 5) (intLit 13))
    checkAlphaEq "expMod (mod (idx bs 0) 13) 5 13 -> expMod (idx bs 0) 5 13"
      (simplifyExpMod ePos)
      (Expr.Lam vbs (expMod (idxBs (.Var vbs) (intLit 0)) (intLit 5) (intLit 13)))
    checkSameEval "rule6_idx" ePos [[bsLit [20]], [bsLit [0]], [bsLit []]]

    let eNegCoprime := expMod (modInt (intLit (-10)) (intLit 13)) (intLit (-3)) (intLit 13)
    checkAlphaEq "expMod (mod (-10) 13) (-3) 13" (simplifyExpMod eNegCoprime)
      (expMod (intLit (-10)) (intLit (-3)) (intLit 13))
    checkSameEval "rule6_neg_coprime" eNegCoprime [[]]

    -- Divisible base with negative exponent: both sides must fail!
    let eNegDiv := expMod (modInt (intLit 14) (intLit 7)) (intLit (-2)) (intLit 7)
    checkAlphaEq "expMod (mod 14 7) (-2) 7" (simplifyExpMod eNegDiv)
      (expMod (intLit 14) (intLit (-2)) (intLit 7))
    checkSameEval "rule6_neg_div" eNegDiv [[]]

    -- Non-coprime base with negative exponent: both sides must fail!
    let eNegGcd := expMod (modInt (intLit 6) (intLit 9)) (intLit (-1)) (intLit 9)
    checkAlphaEq "expMod (mod 6 9) (-1) 9" (simplifyExpMod eNegGcd)
      (expMod (intLit 6) (intLit (-1)) (intLit 9))
    checkSameEval "rule6_neg_gcd" eNegGcd [[]]

    -- Chaining Rule 6 into Rule 2 / Rule 5 in one pass
    let eChain2 := expMod (modInt (intLit 1) (intLit 7)) (intLit 5) (intLit 7)
    checkAlphaEq "rule6 chains into rule2" (simplifyExpMod eChain2) (intLit 1)
    checkSameEval "rule6_chain2" eChain2 [[]]

    let eChain5 := Expr.Lam vbs
      (expMod (modInt (idxBs (.Var vbs) (intLit 0)) (intLit 7)) (intLit 1) (intLit 7))
    checkAlphaEq "rule6 chains into rule5" (simplifyExpMod eChain5)
      (Expr.Lam vbs (modInt (idxBs (.Var vbs) (intLit 0)) (intLit 7)))
    checkSameEval "rule6_chain5" eChain5 [[bsLit [15]], [bsLit []]]

  test "negative_guards" do
    let vx : VarId := ⟨9460, .source, "x"⟩
    let vd : VarId := ⟨9461, .source, "d"⟩
    let vbs : VarId := ⟨9462, .source, "bs"⟩
    let vflag : VarId := ⟨9463, .source, "flag"⟩
    let w64 : Int := (2 ^ 64 : Nat)
    let overBound : Int := Moist.CEK.expModBound + 1

    let unchangedCases : List Expr :=
      [ -- b = 0, e = 0 via var must NOT trigger Rule 4 (0^0 mod m = 1, not 0!)
        Expr.Let [(vx, intLit 0, false)] (expMod (intLit 0) (.Var vx) (intLit 7)),
        -- m ≤ 0 must NEVER rewrite
        expMod (intLit 2) (intLit 3) (intLit 0),
        expMod (intLit 1) (intLit 3) (intLit 0),
        expMod (intLit 2) (intLit 0) (intLit (-1)),
        expMod (intLit 0) (intLit 3) (intLit (-7)),
        expMod (intLit 2) (intLit 1) (intLit 0),
        expMod (modInt (intLit 2) (intLit (-5))) (intLit 3) (intLit (-5)),
        -- m > expModBound must NEVER rewrite
        expMod (intLit 1) (intLit 3) (intLit overBound),
        expMod (intLit 2) (intLit 0) (intLit overBound),
        expMod (intLit 0) (intLit 3) (intLit overBound),
        expMod (intLit 2) (intLit 1) (intLit overBound),
        -- Rule 6 requires m < 2^64 and m == m'
        expMod (modInt (intLit 2) (intLit w64)) (intLit 3) (intLit w64),
        expMod (modInt (intLit 2) (intLit 7)) (intLit 3) (intLit 11),
        -- Rule 4 with e < 0 must NOT rewrite (error!)
        expMod (intLit 0) (intLit (-1)) (intLit 7),
        Expr.Let [(vx, intLit (-2), false)] (expMod (intLit 0) (.Var vx) (intLit 7)),
        -- Rule 4 with unbounded ByteString length (UnBData) must NOT rewrite
        Expr.Lam vd (Expr.Let [(vx, bin .AddInteger (lenBs (unBData (.Var vd))) (intLit 1), false)]
          (expMod (intLit 0) (.Var vx) (intLit 7))),
        -- Unconstrained CountSetBits / FindFirstSetBit / LengthOfByteString under .C must NOT rewrite
        Expr.Lam vbs (Expr.Let [(vx, countSetBits (.Var vbs), false)]
          (expMod (intLit 1) (.Var vx) (intLit 7))),
        Expr.Lam vbs (Expr.Let [(vx, findFirstSetBit (.Var vbs), false)]
          (expMod (.Var vx) (intLit 0) (intLit 7))),
        Expr.Lam vbs (expMod (lenBs (.Var vbs)) (intLit 1) (intLit 7)),
        Expr.Lam vbs (expMod (modInt (countSetBits (.Var vbs)) (intLit 7)) (intLit 3) (intLit 7)),
        -- Unbounded UnIData and ≥ 2^64 literals
        Expr.Lam vd (Expr.Let [(vx, unIData (.Var vd), false)] (expMod (intLit 1) (.Var vx) (intLit 7))),
        Expr.Let [(vx, intLit w64, false)] (expMod (.Var vx) (intLit 0) (intLit 7)),
        Expr.Let [(vx, intLit (-w64), false)] (expMod (.Var vx) (intLit 1) (intLit 7)),
        -- Wrong types / partial / empty Case
        expMod (intLit 1) (intLit 2) (.Lit (.Integer 1, .AtomicType .TypeBool)),
        Expr.Lam vflag (expMod (intLit 1) (Expr.Case (.Var vflag) []) (intLit 7)),
        .App (.Builtin .ExpModInteger) (intLit 1) ]
    for (expr, idx) in unchangedCases.zipIdx do
      checkAlphaEq s!"negative guard {idx}" (simplifyExpMod expr) expr

    -- Direct b = 0, e = 0 must NOT trigger Rule 4 (-> 0); Rule 3 simplifies it to 1
    checkAlphaEq "expMod 0 0 7 -> 1 (not 0)"
      (simplifyExpMod (expMod (intLit 0) (intLit 0) (intLit 7))) (intLit 1)
    checkSameEval "neg_0_0_7" (expMod (intLit 0) (intLit 0) (intLit 7)) [[]]
    checkSameEval "neg_0_var0_7"
      (Expr.Let [(vx, intLit 0, false)] (expMod (intLit 0) (.Var vx) (intLit 7))) [[]]
    checkSameEval "neg_m_zero" (expMod (intLit 1) (intLit 3) (intLit 0)) [[]]
    checkSameEval "neg_m_over" (expMod (intLit 1) (intLit 3) (intLit overBound)) [[]]
    checkSameEval "neg_r4_neg_e" (expMod (intLit 0) (intLit (-1)) (intLit 7)) [[]]
    checkSameEval "neg_r6_m_diff" (expMod (modInt (intLit 2) (intLit 7)) (intLit 3) (intLit 11)) [[]]
    checkSameEval "neg_unconstrained_count"
      (Expr.Lam vbs (expMod (countSetBits (.Var vbs)) (intLit 1) (intLit 7))) [[bsLit [0xff, 0x01]]]

    -- Impure / tracing operands must NOT be dropped by Rules 1–4
    let impureCases : List Expr :=
      [ expMod (traced "Tb" (intLit 2)) (intLit 3) (intLit 1),
        expMod (intLit 2) (traced "Te" (intLit 3)) (intLit 1),
        expMod (intLit 1) (traced "Te" (intLit 3)) (intLit 7),
        expMod (traced "Tb" (intLit 2)) (intLit 0) (intLit 7),
        expMod (intLit 0) (traced "Te" (intLit 3)) (intLit 7),
        Expr.Lam vbs (expMod (idxBs (.Var vbs) (intLit 0)) (intLit 0) (intLit 7)),
        expMod .Error (intLit 3) (intLit 1) ]
    for (expr, idx) in impureCases.zipIdx do
      checkAlphaEq s!"impure/tracing unchanged {idx}" (simplifyExpMod expr) expr
    checkSameEval "impure_trace_r1" (expMod (traced "Tb" (intLit 2)) (intLit 3) (intLit 1)) [[]]
    checkSameEval "impure_trace_r2" (expMod (intLit 1) (traced "Te" (intLit 3)) (intLit 7)) [[]]
    checkSameEval "impure_trace_r3" (expMod (traced "Tb" (intLit 2)) (intLit 0) (intLit 7)) [[]]
    checkSameEval "impure_idx_r3"
      (Expr.Lam vbs (expMod (idxBs (.Var vbs) (intLit 0)) (intLit 0) (intLit 7))) [[bsLit [5]], [bsLit []]]

  test "hygiene_fix_and_idempotency" do
    let vx : VarId := ⟨9470, .source, "x"⟩
    let vbs : VarId := ⟨9471, .source, "bs"⟩
    let vf : VarId := ⟨9472, .source, "f"⟩

    -- Shadowed binder: outer x is unbounded unIData, inner x is universalBoundedInt64
    let shadowed := Expr.Lam vbs
      (Expr.Let [(vx, unIData (dataLit (.I 10)), false)]
        (Expr.Let [(vx, idxBs (.Var vbs) (intLit 0), false)]
          (expMod (modInt (.Var vx) (intLit 7)) (intLit 1) (intLit 7))))
    checkSameEval "shadowed_binders" shadowed [[bsLit [10]], [bsLit []]]
    let once := simplifyExpMod shadowed
    let twice := simplifyExpMod once
    checkAlphaEq "idempotent shadowed" twice once

    -- Bottom-up chaining inside Fix/Lam
    let insideFix := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, lenBs (bsLit [1, 2, 3, 4]), false)]
        (expMod (modInt (intLit 1) (intLit 7)) (.Var vx) (intLit 7))))
    let expectedFix := Expr.Fix vf (Expr.Lam vbs
      (Expr.Let [(vx, lenBs (bsLit [1, 2, 3, 4]), false)]
        (intLit 1)))
    checkAlphaEq "chained bottom-up inside Fix/Lam" (simplifyExpMod insideFix) expectedFix
    checkAlphaEq "idempotent Fix/Lam" (simplifyExpMod expectedFix) expectedFix

end Test.MIR.Opt.ExpModAlgebra
