import Lean
import Moist.MIR.Optimize.Advanced.IntegerRelationalAlgebra
import Moist.Verified.IntegerMulDivSoundness
import Moist.Verified.IntegerAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Integer Relational & Negated-Operand Normalization (`simplifyIntRelational`)

Proves `Moist.Verified.IntegerRelationalAlgebra.simplifyIntRelational_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyIntRelational e)`
for every `SemVariant` (`C` and `E`):

1. `reflexiveCmpRewrite_factRel`: `LessThanInteger (.Var x) (.Var y)` ⟶ `False` and
   `LessThanEqualsInteger (.Var x) (.Var y)` ⟶ `True` when `x == y` and `boundedIntVal 64 Γ (.Var x)`.
2. `negCmpRewrite_factRel`: negated-operand comparison normalization (`0 - x` vs `0 - y`
   under atomicity or totality + trace-freedom, and `0 - x` vs bounded integer literal `k`).
3. `mulZeroEqRewrite_factRel`: `EqualsInteger (MultiplyInteger x k) 0` (and symmetric forms)
   ⟶ `EqualsInteger x 0` when `k != 0`, `k.natAbs < 2^64`, and `boundedIntVal 64 Γ x`.
4. `negSubRewrite_factRel`: `SubtractInteger (0 - x) (0 - y)` ⟶ `SubtractInteger y x`
   when `isVarOrIntLit` and `boundedIntVal 64 Γ` hold on both `x` and `y`.
5. Freshness preservation, `FactRel` for `intRelationalWalk`, and `simplifyIntRelational_refines`.
-/

namespace Moist.Verified.ShapeFacts.IntegerRelationalAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.IntegerRelationalAlgebra
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal zeroIntLit)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.IntegerMulDiv (BoundedIntVal boundedIntVal_sound
  lowerTotalExpr_zeroIntLit eval_sub_zero_left_ok)

/-! ## Small helpers -/

private theorem cIntegerOk_neg_of_bounded {ix : Int} (hE : sv = .E → ix.natAbs < 2 ^ 64) :
    cIntegerOk sv (-ix) = true := by
  cases sv with
  | C => rfl
  | E => exact cIntegerOk_neg (sv := .E) ix (hE rfl)

theorem isVarOrIntLit_boundedVal_halts {Γ : List (VarId × Expr)} {e : Expr} {env : List VarId}
    {ρ : CekEnv} {t : Term} (hatom : isVarOrIntLit e = true)
    (hbounded : boundedIntVal 64 Γ e = true) (hfacts : FactsHold PF Γ env ρ)
    (hd : EnvDistinct env) (henv : EnvWellFormed env.length ρ)
    (hlow : lowerTotalExpr env e = some t) :
    ∃ i, Halts ρ t (.VCon (.Integer i)) ∧ cIntegerOk sv i = true ∧ (sv = .E → i.natAbs < 2 ^ 64) := by
  cases e with
  | Var x =>
    obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some hlow
    have hidx_lt := envLookupT_bound env x idx hidx
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega) (by omega)
    have hhalts := halts_var_of_lookup hw
    obtain ⟨i, rfl, hok, hE⟩ := boundedIntVal_sound PF_produces 64 Γ (.Var x) hbounded hfacts hd
      hlow hhalts
    exact ⟨i, hhalts, hok, hE⟩
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c <;> (try cases ty) <;> simp [isVarOrIntLit] at hatom
    rename_i k aty
    cases aty <;> simp at hatom
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    have hhalts : Halts ρ (.Constant (.Integer k, .AtomicType .TypeInteger)) (.VCon (.Integer k)) :=
      halts_constant_of _ _
    obtain ⟨i, hi_eq, hok, hE⟩ := boundedIntVal_sound PF_produces 64 Γ _ hbounded hfacts hd
      (lowerTotalExpr_lit env (.Integer k) (.AtomicType .TypeInteger)) hhalts
    cases hi_eq
    exact ⟨k, hhalts, hok, hE⟩
  | _ => simp [isVarOrIntLit] at hatom

theorem atomOrTotal_boundedVal_halts {Γ : List (VarId × Expr)} {e : Expr} {env : List VarId}
    {ρ : CekEnv} {t : Term}
    (hguard : isVarOrIntLit e = true ∨ totalWithFacts 64 Γ e = true)
    (hbounded : boundedIntVal 64 Γ e = true) (hfacts : FactsHold PF Γ env ρ)
    (hd : EnvDistinct env) (hfresh : freshIn env e = true)
    (henv : EnvWellFormed env.length ρ) (hlow : lowerTotalExpr env e = some t) :
    ∃ i, Halts ρ t (.VCon (.Integer i)) ∧ cIntegerOk sv i = true ∧ (sv = .E → i.natAbs < 2 ^ 64) := by
  rcases hguard with hatom | htot
  · exact isVarOrIntLit_boundedVal_halts hatom hbounded hfacts hd henv hlow
  · obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ e htot hfacts hd hfresh
      (wellSized_of_wellFormed henv) hlow
    obtain ⟨i, rfl, hok, hE⟩ := boundedIntVal_sound PF_produces 64 Γ e hbounded hfacts hd hlow hv
    exact ⟨i, hv, hok, hE⟩

/-! ## Rule 1: `reflexiveCmpRewrite` soundness -/

theorem reflexiveCmp_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun}
    {x y : VarId} {res : Bool} (hb : isIntComparison b = true)
    (hxy : (x == y) = true) (hbounded : boundedIntVal 64 Γ (.Var x) = true)
    (hev : ∀ ix : Int, cIntegerOk sv ix = true →
      evalBuiltin b [.VCon (.Integer ix), .VCon (.Integer ix)] = some (.VCon (.Bool res))) :
    FactRel G PF Γ (.App (.App (.Builtin b) (.Var x)) (.Var y)) (boolLitExpr res) := by
  have hb_bin : binaryInteger b := isIntComparison_binary hb
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tx, ty, htx, hty, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some htx
  rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hidx] at hty; cases hty
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega)
    (by have := envLookupT_bound env x idx hidx; omega)
  obtain ⟨ix, rfl, hix_ok, _⟩ := boundedIntVal_sound PF_produces 64 Γ (.Var x) hbounded hF hd htx
    (halts_var_of_lookup hw)
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin b) (.Var (idx + 1))) (.Var (idx + 1))))
      (.ret π (.VCon (.Bool res))) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
      (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
        (reaches_trans (reaches_of_steps 2 (bin_mid hb_bin π ρ _ _))
          (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
            (reaches_of_steps 1 (bin_final (hev ix hix_ok))))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem reflexiveCmpRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (reflexiveCmpRewrite Γ e) := by
  unfold reflexiveCmpRewrite
  split
  · rename_i x y
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact reflexiveCmp_factRel rfl hcond.1 hcond.2 (fun ix hix => by
        rw [eval_cmp_ok rfl hix hix]
        simp [evalCmpBool])
    · exact FactRel.refl _ _ _ _
  · rename_i x y
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact reflexiveCmp_factRel rfl hcond.1 hcond.2 (fun ix hix => by
        rw [eval_cmp_ok rfl hix hix]
        simp [evalCmpBool])
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 2: `negCmpRewrite` soundness -/

omit sv in
private theorem evalCmpBool_neg_neg_eq (x y : Int) :
    evalCmpBool .EqualsInteger (-x) (-y) = evalCmpBool .EqualsInteger x y := by
  simp only [evalCmpBool]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  omega

omit sv in
private theorem evalCmpBool_neg_neg_lt (x y : Int) :
    evalCmpBool .LessThanInteger (-x) (-y) = evalCmpBool .LessThanInteger y x := by
  simp only [evalCmpBool]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

omit sv in
private theorem evalCmpBool_neg_neg_le (x y : Int) :
    evalCmpBool .LessThanEqualsInteger (-x) (-y) = evalCmpBool .LessThanEqualsInteger y x := by
  simp only [evalCmpBool]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

omit sv in
private theorem evalCmpBool_neg_left {b : BuiltinFun} (hb : isIntComparison b = true) (x k : Int) :
    evalCmpBool b (-x) k =
      match b with
      | .EqualsInteger => evalCmpBool .EqualsInteger x (-k)
      | .LessThanInteger => evalCmpBool .LessThanInteger (-k) x
      | .LessThanEqualsInteger => evalCmpBool .LessThanEqualsInteger (-k) x
      | _ => false := by
  cases b <;> simp [isIntComparison] at hb <;> simp only [evalCmpBool] <;>
    rw [Bool.eq_iff_iff] <;> simp only [beq_iff_eq, decide_eq_true_eq] <;> omega

omit sv in
private theorem evalCmpBool_neg_right {b : BuiltinFun} (hb : isIntComparison b = true) (k x : Int) :
    evalCmpBool b k (-x) = evalCmpBool b x (-k) := by
  cases b <;> simp [isIntComparison] at hb <;> simp only [evalCmpBool] <;>
    rw [Bool.eq_iff_iff] <;> simp only [beq_iff_eq, decide_eq_true_eq] <;> omega

theorem negCmp_both_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {x y : Expr} {swap : Bool}
    (hb : isIntComparison b = true)
    (hx : boundedIntVal 64 Γ x = true) (hy : boundedIntVal 64 Γ y = true)
    (hgx : isVarOrIntLit x = true ∨ totalWithFacts 64 Γ x = true)
    (hgy : isVarOrIntLit y = true ∨ totalWithFacts 64 Γ y = true)
    (heq : ∀ ix iy : Int, evalCmpBool b (-ix) (-iy) =
      if swap then evalCmpBool b iy ix else evalCmpBool b ix iy) :
    FactRel G PF Γ
      (intBinApp b (intBinApp .SubtractInteger (intLit 0) x)
        (intBinApp .SubtractInteger (intLit 0) y))
      (if swap then intBinApp b y x else intBinApp b x y) := by
  have hb_bin : binaryInteger b := isIntComparison_binary hb
  intro env t hG hd hfresh hk hsc hlow
  simp only [intBinApp, intLit, freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨_, hfl⟩, hfr⟩ := hfresh
  have hfx : freshIn env x = true := hfl.2
  have hfy : freshIn env y = true := hfr.2
  obtain ⟨tl, tr, htl, htr, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨t0a, tx, ht0a, htx, rfl⟩ := lowerTotalExpr_binary htl
  rw [lowerTotalExpr_intLit] at ht0a; cases ht0a
  obtain ⟨t0b, ty, ht0b, hty, rfl⟩ := lowerTotalExpr_binary htr
  rw [lowerTotalExpr_intLit] at ht0b; cases ht0b
  refine ⟨if swap then .Apply (.Apply (.Builtin b) ty) tx else .Apply (.Apply (.Builtin b) tx) ty,
    by cases swap <;> simp [lowerTotalExpr_intBinApp, htx, hty], ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ix, hvx, hix_ok, hix_E⟩ :=
    atomOrTotal_boundedVal_halts hgx hx hF hd hfx henv htx
  obtain ⟨iy, hvy, hiy_ok, hiy_E⟩ :=
    atomOrTotal_boundedVal_halts hgy hy hF hd hfy henv hty
  have hnegx_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg_of_bounded hix_E
  have hnegy_ok : cIntegerOk sv (-iy) = true := cIntegerOk_neg_of_bounded hiy_E
  have hevx : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-ix))) := eval_sub_zero_left_ok ix hix_ok
  have hevy : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-iy))) := eval_sub_zero_left_ok iy hiy_ok
  have hcmpL : evalBuiltin b [.VCon (.Integer (-iy)), .VCon (.Integer (-ix))] =
      some (.VCon (.Bool (evalCmpBool b (-ix) (-iy)))) := eval_cmp_ok hb hnegx_ok hnegy_ok
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin b)
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx))
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) ty)))
      (.ret π (.VCon (.Bool (evalCmpBool b (-ix) (-iy))))) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
      (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
        (reaches_trans (halts_on_stack hvx _)
          (reaches_trans (reaches_of_steps 1 (bin_final hevx))
            (reaches_trans (reaches_of_steps 2 (bin_mid hb_bin π ρ _ _))
              (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 ty)
                (reaches_trans (halts_on_stack hvy _)
                  (reaches_trans (reaches_of_steps 1 (bin_final hevy))
                    (reaches_of_steps 1 (bin_final hcmpL)))))))))
  cases swap
  · have heq' : ∀ ix iy : Int, evalCmpBool b (-ix) (-iy) = evalCmpBool b ix iy := fun ix iy => by
      simpa using heq ix iy
    have hcmpR : evalBuiltin b [.VCon (.Integer iy), .VCon (.Integer ix)] =
        some (.VCon (.Bool (evalCmpBool b ix iy))) := eval_cmp_ok hb hix_ok hiy_ok
    rw [heq' ix iy] at hcmpL hsrc
    have htgt : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b) tx) ty))
        (.ret π (.VCon (.Bool (evalCmpBool b ix iy)))) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ tx ty))
        (reaches_trans (halts_on_stack hvx _)
          (reaches_trans (reaches_of_steps 2 (bin_mid hb_bin π ρ ty _))
            (reaches_trans (halts_on_stack hvy _)
              (reaches_of_steps 1 (bin_final hcmpR)))))
    exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
  · have heq' : ∀ ix iy : Int, evalCmpBool b (-ix) (-iy) = evalCmpBool b iy ix := fun ix iy => by
      simpa using heq ix iy
    have hcmpR : evalBuiltin b [.VCon (.Integer ix), .VCon (.Integer iy)] =
        some (.VCon (.Bool (evalCmpBool b iy ix))) := eval_cmp_ok hb hiy_ok hix_ok
    rw [heq' ix iy] at hcmpL hsrc
    have htgt : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b) ty) tx))
        (.ret π (.VCon (.Bool (evalCmpBool b iy ix)))) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ ty tx))
        (reaches_trans (halts_on_stack hvy _)
          (reaches_trans (reaches_of_steps 2 (bin_mid hb_bin π ρ tx _))
            (reaches_trans (halts_on_stack hvx _)
              (reaches_of_steps 1 (bin_final hcmpR)))))
    exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

theorem negCmp_lit_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {x : Expr} {k : Int} {rhsLeft : Bool}
    (hb : isIntComparison b = true) (hx : boundedIntVal 64 Γ x = true)
    (hk : k.natAbs < 2 ^ 64)
    (heq : ∀ ix : Int, evalCmpBool b (-ix) k =
      if rhsLeft then evalCmpBool b (-k) ix else evalCmpBool b ix (-k)) :
    FactRel G PF Γ
      (intBinApp b (intBinApp .SubtractInteger (intLit 0) x) (intLit k))
      (if rhsLeft then intBinApp b (intLit (-k)) x else intBinApp b x (intLit (-k))) := by
  have hb_bin : binaryInteger b := isIntComparison_binary hb
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  have hnegk_ok : cIntegerOk sv (-k) = true := cIntegerOk_neg k hk
  intro env t hG hd hfresh hkB hsc hlow
  obtain ⟨tl, tk, htl, htk, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk; cases htk
  obtain ⟨t0, tx, ht0, htx, rfl⟩ := lowerTotalExpr_binary htl
  rw [lowerTotalExpr_intLit] at ht0; cases ht0
  cases rhsLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
    refine ⟨.Apply (.Apply (.Builtin b) tx) (.Constant (.Integer (-k), .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b)
          (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer k, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer 0)] (.one .argV)) ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
        (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
    refine obsRefines_of_reaches hreachL (reaches_of_steps 4 (bin_head b π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hnegx_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg_of_bounded hix_E
    have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
        some (.VCon (.Integer (-ix))) := eval_sub_zero_left_ok ix hix_ok
    have hcmpL : evalBuiltin b [.VCon (.Integer k), .VCon (.Integer (-ix))] =
        some (.VCon (.Bool (evalCmpBool b (-ix) k))) := eval_cmp_ok hb hnegx_ok hk_ok
    have hcmpR : evalBuiltin b [.VCon (.Integer (-k)), .VCon (.Integer ix)] =
        some (.VCon (.Bool (evalCmpBool b ix (-k)))) := eval_cmp_ok hb hix_ok hnegk_ok
    rw [heq] at hcmpL
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hev0)) (right_literal_finish hb_bin hcmpL))
      (right_literal_finish hb_bin hcmpR) (obsRefines_refl _)
  · simp only [↓reduceIte] at heq ⊢
    refine ⟨.Apply (.Apply (.Builtin b) (.Constant (.Integer (-k), .AtomicType .TypeInteger))) tx,
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b)
          (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer k, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer 0)] (.one .argV)) ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
        (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
    refine obsRefines_of_reaches hreachL (left_literal_reaches hb_bin π ρ (-k) tx) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hnegx_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg_of_bounded hix_E
    have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
        some (.VCon (.Integer (-ix))) := eval_sub_zero_left_ok ix hix_ok
    have hcmpL : evalBuiltin b [.VCon (.Integer k), .VCon (.Integer (-ix))] =
        some (.VCon (.Bool (evalCmpBool b (-ix) k))) := eval_cmp_ok hb hnegx_ok hk_ok
    have hcmpR : evalBuiltin b [.VCon (.Integer ix), .VCon (.Integer (-k))] =
        some (.VCon (.Bool (evalCmpBool b (-k) ix))) := eval_cmp_ok hb hnegk_ok hix_ok
    rw [heq] at hcmpL
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hev0)) (right_literal_finish hb_bin hcmpL))
      (reaches_of_steps 1 (bin_final hcmpR)) (obsRefines_refl _)

theorem negCmp_lit_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {k : Int} {x : Expr}
    (hb : isIntComparison b = true) (hx : boundedIntVal 64 Γ x = true)
    (hk : k.natAbs < 2 ^ 64) :
    FactRel G PF Γ
      (intBinApp b (intLit k) (intBinApp .SubtractInteger (intLit 0) x))
      (intBinApp b x (intLit (-k))) := by
  have hb_bin : binaryInteger b := isIntComparison_binary hb
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  have hnegk_ok : cIntegerOk sv (-k) = true := cIntegerOk_neg k hk
  intro env t hG hd hfresh hkB hsc hlow
  obtain ⟨tk, tr, htk, htr, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk; cases htk
  obtain ⟨t0, tx, ht0, htx, rfl⟩ := lowerTotalExpr_binary htr
  rw [lowerTotalExpr_intLit] at ht0; cases ht0
  refine ⟨.Apply (.Apply (.Builtin b) tx) (.Constant (.Integer (-k), .AtomicType .TypeInteger)),
    by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
  intro ρ π henv hlen hπ hF
  have hreachL : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant (.Integer k, .AtomicType .TypeInteger)))
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx)))
      (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer 0)] (.one .argV)) ::
        .funV (.VBuiltin b [.VCon (.Integer k)] (.one .argV)) :: π) ρ tx) :=
    reaches_trans (left_literal_reaches hb_bin π ρ k _)
      (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
  refine obsRefines_of_reaches hreachL (reaches_of_steps 4 (bin_head b π ρ tx _)) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
  have hnegx_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg_of_bounded hix_E
  have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-ix))) := eval_sub_zero_left_ok ix hix_ok
  have hcmpL : evalBuiltin b [.VCon (.Integer (-ix)), .VCon (.Integer k)] =
      some (.VCon (.Bool (evalCmpBool b k (-ix)))) := eval_cmp_ok hb hk_ok hnegx_ok
  have hcmpR : evalBuiltin b [.VCon (.Integer (-k)), .VCon (.Integer ix)] =
      some (.VCon (.Bool (evalCmpBool b ix (-k)))) := eval_cmp_ok hb hix_ok hnegk_ok
  rw [evalCmpBool_neg_right hb] at hcmpL
  exact obsRefines_of_reaches
    (reaches_trans (reaches_of_steps 1 (bin_final hev0)) (reaches_of_steps 1 (bin_final hcmpL)))
    (right_literal_finish hb_bin hcmpR) (obsRefines_refl _)

theorem negCmpRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (negCmpRewrite Γ e) := by
  unfold negCmpRewrite
  split
  · rename_i builtin left right
    split
    · rename_i hcmp
      cases h1 : matchZeroNeg left with
      | some x =>
        cases h2 : matchZeroNeg right with
        | some y =>
          rw [matchZeroNeg_some h1, matchZeroNeg_some h2]
          dsimp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
            obtain ⟨⟨hbx, hby⟩, hguard⟩ := hcond
            have hgx : isVarOrIntLit x = true ∨ totalWithFacts 64 Γ x = true := by
              rcases hguard with ⟨hx1, _⟩ | ⟨⟨⟨hx1, _⟩, _⟩, _⟩
              · exact .inl hx1
              · exact .inr hx1
            have hgy : isVarOrIntLit y = true ∨ totalWithFacts 64 Γ y = true := by
              rcases hguard with ⟨_, hy1⟩ | ⟨⟨_, hy1⟩, _⟩
              · exact .inl hy1
              · exact .inr hy1
            cases builtin <;> simp [isIntComparison] at hcmp
            · exact negCmp_both_factRel (swap := false) rfl hbx hby hgx hgy
                (fun ix iy => by simp [evalCmpBool_neg_neg_eq])
            · exact negCmp_both_factRel (swap := true) rfl hbx hby hgx hgy
                (fun ix iy => by simp [evalCmpBool_neg_neg_lt])
            · exact negCmp_both_factRel (swap := true) rfl hbx hby hgx hgy
                (fun ix iy => by simp [evalCmpBool_neg_neg_le])
          · exact FactRel.refl _ _ _ _
        | none =>
          rw [matchZeroNeg_some h1]
          dsimp only
          cases hk : asBoundedIntLit right with
          | none => exact FactRel.refl _ _ _ _
          | some k =>
            obtain ⟨rfl, hk64⟩ := asBoundedIntLit_some hk
            dsimp only
            split
            · rename_i hbx
              cases builtin <;> simp [isIntComparison] at hcmp
              · exact negCmp_lit_right_factRel (rhsLeft := false) rfl hbx hk64
                  (fun ix => by simpa using evalCmpBool_neg_left (b := .EqualsInteger) rfl ix k)
              · exact negCmp_lit_right_factRel (rhsLeft := true) rfl hbx hk64
                  (fun ix => by simpa using evalCmpBool_neg_left (b := .LessThanInteger) rfl ix k)
              · exact negCmp_lit_right_factRel (rhsLeft := true) rfl hbx hk64
                  (fun ix => by simpa using evalCmpBool_neg_left (b := .LessThanEqualsInteger) rfl ix k)
            · exact FactRel.refl _ _ _ _
      | none =>
        cases h2 : matchZeroNeg right with
        | none => exact FactRel.refl _ _ _ _
        | some x =>
          rw [matchZeroNeg_some h2]
          dsimp only
          cases hk : asBoundedIntLit left with
          | none => exact FactRel.refl _ _ _ _
          | some k =>
            obtain ⟨rfl, hk64⟩ := asBoundedIntLit_some hk
            dsimp only
            split
            · rename_i hbx
              exact negCmp_lit_left_factRel hcmp hbx hk64
            · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 3: `mulZeroEqRewrite` soundness -/

omit sv in
theorem matchMulNonZeroBoundedConst_some {Γ : List (VarId × Expr)} {e x : Expr}
    (h : matchMulNonZeroBoundedConst Γ e = some x) :
    ∃ k : Int, k ≠ 0 ∧ k.natAbs < 2 ^ 64 ∧ boundedIntVal 64 Γ x = true ∧
      (e = intBinApp .MultiplyInteger x (intLit k) ∨
       e = intBinApp .MultiplyInteger (intLit k) x) := by
  unfold matchMulNonZeroBoundedConst at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some k =>
      simp only [h2] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        obtain ⟨rfl, hk64⟩ := asBoundedIntLit_some h2
        exact ⟨k, hcond.1, hk64, hcond.2, .inl rfl⟩
      · cases h
    | none =>
      simp only [h2] at h
      cases h1 : asBoundedIntLit a1 with
      | none => simp [h1] at h
      | some k =>
        simp only [h1] at h
        split at h
        · rename_i hcond
          cases h
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
          obtain ⟨rfl, hk64⟩ := asBoundedIntLit_some h1
          exact ⟨k, hcond.1, hk64, hcond.2, .inr rfl⟩
        · cases h
  · cases h

omit sv in
private theorem int_mul_eq_zero_iff (ix k : Int) (hk : k ≠ 0) :
    (ix * k == 0) = (ix == 0) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Int.mul_eq_zero]
  exact ⟨fun h => h.resolve_right hk, fun h => .inl h⟩

theorem mulZeroEq_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} {k : Int} {mulLeft : Bool}
    (hk_ne : k ≠ 0) (hk64 : k.natAbs < 2 ^ 64) (hx : boundedIntVal 64 Γ x = true) :
    FactRel G PF Γ
      (intBinApp .EqualsInteger
        (if mulLeft then intBinApp .MultiplyInteger x (intLit k)
         else intBinApp .MultiplyInteger (intLit k) x)
        zeroIntLit)
      (intBinApp .EqualsInteger x zeroIntLit) := by
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk64
  intro env t hG hd hfresh hkB hsc hlow
  obtain ⟨tl, t0, htl, ht0, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_zeroIntLit] at ht0; cases ht0
  cases mulLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at htl ⊢
    obtain ⟨tk, tx, htk, htx, rfl⟩ := lowerTotalExpr_binary htl
    rw [lowerTotalExpr_intLit] at htk; cases htk
    refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) tx)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)),
      by rw [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_zeroIntLit]; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger)
          (.Apply (.Apply (.Builtin .MultiplyInteger) (.Constant (.Integer k, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer 0, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .MultiplyInteger [.VCon (.Integer k)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsInteger [] (expectedArgs .EqualsInteger)) ::
          .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head .EqualsInteger π ρ _ _))
        (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k tx)
    refine obsRefines_of_reaches hreachL (reaches_of_steps 4 (bin_head .EqualsInteger π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, _⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ix), .VCon (.Integer k)] =
        some (.VCon (.Integer (k * ix))) := eval_mul_ok hk_ok hix_ok
    have hevEqL : evalBuiltin .EqualsInteger [.VCon (.Integer 0), .VCon (.Integer (k * ix))] =
        some (.VCon (.Bool (k * ix == 0))) := rfl
    have hevEqR : evalBuiltin .EqualsInteger [.VCon (.Integer 0), .VCon (.Integer ix)] =
        some (.VCon (.Bool (ix == 0))) := rfl
    have hbool : (k * ix == 0) = (ix == 0) := by
      rw [Int.mul_comm]
      exact int_mul_eq_zero_iff ix k hk_ne
    rw [hbool] at hevEqL
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hevM))
        (right_literal_finish (b := .EqualsInteger) rfl hevEqL))
      (right_literal_finish (b := .EqualsInteger) rfl hevEqR) (obsRefines_refl _)
  · simp only [↓reduceIte] at htl ⊢
    obtain ⟨tx, tk, htx, htk, rfl⟩ := lowerTotalExpr_binary htl
    rw [lowerTotalExpr_intLit] at htk; cases htk
    refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) tx)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)),
      by rw [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_zeroIntLit]; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger)
          (.Apply (.Apply (.Builtin .MultiplyInteger) tx) (.Constant (.Integer k, .AtomicType .TypeInteger))))
          (.Constant (.Integer 0, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .MultiplyInteger [] (expectedArgs .MultiplyInteger)) ::
          .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin .EqualsInteger [] (expectedArgs .EqualsInteger)) ::
          .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head .EqualsInteger π ρ _ _))
        (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ tx _))
    refine obsRefines_of_reaches hreachL (reaches_of_steps 4 (bin_head .EqualsInteger π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, _⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer k), .VCon (.Integer ix)] =
        some (.VCon (.Integer (ix * k))) := eval_mul_ok hix_ok hk_ok
    have hevEqL : evalBuiltin .EqualsInteger [.VCon (.Integer 0), .VCon (.Integer (ix * k))] =
        some (.VCon (.Bool (ix * k == 0))) := rfl
    have hevEqR : evalBuiltin .EqualsInteger [.VCon (.Integer 0), .VCon (.Integer ix)] =
        some (.VCon (.Bool (ix == 0))) := rfl
    rw [int_mul_eq_zero_iff ix k hk_ne] at hevEqL
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
        (right_literal_finish (b := .EqualsInteger) rfl hevEqL))
      (right_literal_finish (b := .EqualsInteger) rfl hevEqR) (obsRefines_refl _)

theorem mulZeroEq_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} {k : Int} {mulLeft : Bool}
    (hk_ne : k ≠ 0) (hk64 : k.natAbs < 2 ^ 64) (hx : boundedIntVal 64 Γ x = true) :
    FactRel G PF Γ
      (intBinApp .EqualsInteger
        zeroIntLit
        (if mulLeft then intBinApp .MultiplyInteger x (intLit k)
         else intBinApp .MultiplyInteger (intLit k) x))
      (intBinApp .EqualsInteger x zeroIntLit) := by
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk64
  intro env t hG hd hfresh hkB hsc hlow
  obtain ⟨t0, tr, ht0, htr, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_zeroIntLit] at ht0; cases ht0
  cases mulLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at htr ⊢
    obtain ⟨tk, tx, htk, htx, rfl⟩ := lowerTotalExpr_binary htr
    rw [lowerTotalExpr_intLit] at htk; cases htk
    refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) tx)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)),
      by rw [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_zeroIntLit]; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger)
          (.Constant (.Integer 0, .AtomicType .TypeInteger)))
          (.Apply (.Apply (.Builtin .MultiplyInteger) (.Constant (.Integer k, .AtomicType .TypeInteger))) tx)))
        (.compute (.funV (.VBuiltin .MultiplyInteger [.VCon (.Integer k)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsInteger [.VCon (.Integer 0)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches (b := .EqualsInteger) rfl π ρ 0 _)
        (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k tx)
    refine obsRefines_of_reaches hreachL (reaches_of_steps 4 (bin_head .EqualsInteger π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, _⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ix), .VCon (.Integer k)] =
        some (.VCon (.Integer (k * ix))) := eval_mul_ok hk_ok hix_ok
    have hevEqL : evalBuiltin .EqualsInteger [.VCon (.Integer (k * ix)), .VCon (.Integer 0)] =
        some (.VCon (.Bool (0 == k * ix))) := rfl
    have hevEqR : evalBuiltin .EqualsInteger [.VCon (.Integer 0), .VCon (.Integer ix)] =
        some (.VCon (.Bool (ix == 0))) := rfl
    have h0eq : (0 == k * ix) = (ix == 0) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact ⟨fun h => (Int.mul_eq_zero.mp h.symm).resolve_left hk_ne, fun h => by simp [h]⟩
    rw [h0eq] at hevEqL
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hevM)) (reaches_of_steps 1 (bin_final hevEqL)))
      (right_literal_finish (b := .EqualsInteger) rfl hevEqR) (obsRefines_refl _)
  · simp only [↓reduceIte] at htr ⊢
    obtain ⟨tx, tk, htx, htk, rfl⟩ := lowerTotalExpr_binary htr
    rw [lowerTotalExpr_intLit] at htk; cases htk
    refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) tx)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)),
      by rw [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_zeroIntLit]; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger)
          (.Constant (.Integer 0, .AtomicType .TypeInteger)))
          (.Apply (.Apply (.Builtin .MultiplyInteger) tx) (.Constant (.Integer k, .AtomicType .TypeInteger)))))
        (.compute (.funV (.VBuiltin .MultiplyInteger [] (expectedArgs .MultiplyInteger)) ::
          .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin .EqualsInteger [.VCon (.Integer 0)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches (b := .EqualsInteger) rfl π ρ 0 _)
        (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ tx _))
    refine obsRefines_of_reaches hreachL (reaches_of_steps 4 (bin_head .EqualsInteger π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, _⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer k), .VCon (.Integer ix)] =
        some (.VCon (.Integer (ix * k))) := eval_mul_ok hix_ok hk_ok
    have hevEqL : evalBuiltin .EqualsInteger [.VCon (.Integer (ix * k)), .VCon (.Integer 0)] =
        some (.VCon (.Bool (0 == ix * k))) := rfl
    have hevEqR : evalBuiltin .EqualsInteger [.VCon (.Integer 0), .VCon (.Integer ix)] =
        some (.VCon (.Bool (ix == 0))) := rfl
    have h0eq : (0 == ix * k) = (ix == 0) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact ⟨fun h => (Int.mul_eq_zero.mp h.symm).resolve_right hk_ne, fun h => by simp [h]⟩
    rw [h0eq] at hevEqL
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
        (reaches_of_steps 1 (bin_final hevEqL)))
      (right_literal_finish (b := .EqualsInteger) rfl hevEqR) (obsRefines_refl _)

theorem mulZeroEqRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (mulZeroEqRewrite Γ e) := by
  unfold mulZeroEqRewrite
  split
  · rename_i left right
    split
    · rename_i hr0
      cases hm : matchMulNonZeroBoundedConst Γ left with
      | none => exact FactRel.refl _ _ _ _
      | some x =>
        obtain ⟨k, hk_ne, hk64, hbx, hform⟩ := matchMulNonZeroBoundedConst_some hm
        rw [isIntegerLiteral_eq hr0]
        rcases hform with rfl | rfl
        · exact mulZeroEq_left_factRel (mulLeft := true) hk_ne hk64 hbx
        · exact mulZeroEq_left_factRel (mulLeft := false) hk_ne hk64 hbx
    · split
      · rename_i hl0
        cases hm : matchMulNonZeroBoundedConst Γ right with
        | none => exact FactRel.refl _ _ _ _
        | some x =>
          obtain ⟨k, hk_ne, hk64, hbx, hform⟩ := matchMulNonZeroBoundedConst_some hm
          rw [isIntegerLiteral_eq hl0]
          rcases hform with rfl | rfl
          · exact mulZeroEq_right_factRel (mulLeft := true) hk_ne hk64 hbx
          · exact mulZeroEq_right_factRel (mulLeft := false) hk_ne hk64 hbx
      · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 4: `negSubRewrite` soundness -/

theorem negSub_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (hxAtom : isVarOrIntLit x = true) (hyAtom : isVarOrIntLit y = true)
    (hx : boundedIntVal 64 Γ x = true) (hy : boundedIntVal 64 Γ y = true) :
    FactRel G PF Γ
      (intBinApp .SubtractInteger
        (intBinApp .SubtractInteger (intLit 0) x)
        (intBinApp .SubtractInteger (intLit 0) y))
      (intBinApp .SubtractInteger y x) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tl, tr, htl, htr, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨t0a, tx, ht0a, htx, rfl⟩ := lowerTotalExpr_binary htl
  rw [lowerTotalExpr_intLit] at ht0a; cases ht0a
  obtain ⟨t0b, ty, ht0b, hty, rfl⟩ := lowerTotalExpr_binary htr
  rw [lowerTotalExpr_intLit] at ht0b; cases ht0b
  refine ⟨.Apply (.Apply (.Builtin .SubtractInteger) ty) tx,
    by simp [lowerTotalExpr_intBinApp, htx, hty], ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ix, hvx, hix_ok, hix_E⟩ := isVarOrIntLit_boundedVal_halts hxAtom hx hF hd henv htx
  obtain ⟨iy, hvy, hiy_ok, hiy_E⟩ := isVarOrIntLit_boundedVal_halts hyAtom hy hF hd henv hty
  have hnegx_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg_of_bounded hix_E
  have hnegy_ok : cIntegerOk sv (-iy) = true := cIntegerOk_neg_of_bounded hiy_E
  have hevx : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-ix))) := eval_sub_zero_left_ok ix hix_ok
  have hevy : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-iy))) := eval_sub_zero_left_ok iy hiy_ok
  have hev_neg_sub : evalBuiltin .SubtractInteger [.VCon (.Integer (-iy)), .VCon (.Integer (-ix))] =
      some (.VCon (.Integer (iy - ix))) := by
    rw [eval_sub_ok hnegx_ok hnegy_ok, Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg]
  have hev_sub : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer iy)] =
      some (.VCon (.Integer (iy - ix))) := eval_sub_ok hiy_ok hix_ok
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger)
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx))
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) ty)))
      (.ret π (.VCon (.Integer (iy - ix)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ _ _))
      (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
        (reaches_trans (halts_on_stack hvx _)
          (reaches_trans (reaches_of_steps 1 (bin_final hevx))
            (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ _ _))
              (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 ty)
                (reaches_trans (halts_on_stack hvy _)
                  (reaches_trans (reaches_of_steps 1 (bin_final hevy))
                    (reaches_of_steps 1 (bin_final hev_neg_sub)))))))))
  have htgt : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger) ty) tx))
      (.ret π (.VCon (.Integer (iy - ix)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ ty tx))
      (reaches_trans (halts_on_stack hvy _)
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ tx _))
          (reaches_trans (halts_on_stack hvx _)
            (reaches_of_steps 1 (bin_final hev_sub)))))
  exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

theorem negSubRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (negSubRewrite Γ e) := by
  unfold negSubRewrite
  split
  · rename_i left right
    cases h1 : matchZeroNeg left with
    | none => exact FactRel.refl _ _ _ _
    | some x =>
      cases h2 : matchZeroNeg right with
      | none => exact FactRel.refl _ _ _ _
      | some y =>
        rw [matchZeroNeg_some h1, matchZeroNeg_some h2]
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact negSub_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
        · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Freshness preservation & combined walk `FactRel` -/

omit sv in
theorem boolLitExpr_fresh (avoid : List VarId) (b : Bool) :
    freshIn avoid (boolLitExpr b) = true := by
  simp [boolLitExpr, freshIn]

omit sv in
theorem reflexiveCmpRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (reflexiveCmpRewrite Γ e) = true := by
  unfold reflexiveCmpRewrite
  split
  · split
    · exact boolLitExpr_fresh _ _
    · exact hf
  · split
    · exact boolLitExpr_fresh _ _
    · exact hf
  · exact hf

omit sv in
theorem negCmpRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (negCmpRewrite Γ e) = true := by
  unfold negCmpRewrite
  split
  · rename_i builtin left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    have horig : freshIn avoid (.App (.App (.Builtin builtin) left) right) = true := by
      simp [freshIn, hfl, hfr]
    split
    · rename_i hcmp
      have hcmp_cases :
          builtin = .EqualsInteger ∨ builtin = .LessThanInteger ∨ builtin = .LessThanEqualsInteger := by
        cases builtin <;> simp [isIntComparison] at hcmp <;> simp
      cases h1 : matchZeroNeg left with
      | some x =>
        rw [matchZeroNeg_some h1] at hfl
        simp only [intBinApp, intLit, freshIn, Bool.and_eq_true] at hfl
        cases h2 : matchZeroNeg right with
        | some y =>
          rw [matchZeroNeg_some h2] at hfr
          simp only [intBinApp, intLit, freshIn, Bool.and_eq_true] at hfr
          dsimp only
          split
          · rcases hcmp_cases with rfl | rfl | rfl <;> simp [intBinApp, freshIn, hfl.2, hfr.2]
          · exact horig
        | none =>
          dsimp only
          cases hk : asBoundedIntLit right with
          | none => exact horig
          | some k =>
            dsimp only
            split
            · rcases hcmp_cases with rfl | rfl | rfl <;>
                simp [intBinApp, freshIn, intLitExpr, hfl.2]
            · exact horig
      | none =>
        cases h2 : matchZeroNeg right with
        | none => exact horig
        | some x =>
          rw [matchZeroNeg_some h2] at hfr
          simp only [intBinApp, intLit, freshIn, Bool.and_eq_true] at hfr
          dsimp only
          cases hk : asBoundedIntLit left with
          | none => exact horig
          | some k =>
            dsimp only
            split
            · simp [intBinApp, freshIn, intLitExpr, hfr.2]
            · exact horig
    · exact horig
  · exact hf

omit sv in
theorem mulZeroEqRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (mulZeroEqRewrite Γ e) = true := by
  unfold mulZeroEqRewrite
  split
  · rename_i left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    have horig : freshIn avoid (.App (.App (.Builtin .EqualsInteger) left) right) = true := by
      simp [freshIn, hfl, hfr]
    split
    · cases hm : matchMulNonZeroBoundedConst Γ left with
      | none => exact horig
      | some x =>
        obtain ⟨k, _, _, _, hform⟩ := matchMulNonZeroBoundedConst_some hm
        have hfx : freshIn avoid x = true := by
          rcases hform with rfl | rfl <;>
            simp only [intBinApp, freshIn, Bool.and_eq_true] at hfl
          · exact hfl.1.2
          · exact hfl.2
        simp [intBinApp, zeroIntLit, freshIn, hfx]
    · split
      · cases hm : matchMulNonZeroBoundedConst Γ right with
        | none => exact horig
        | some x =>
          obtain ⟨k, _, _, _, hform⟩ := matchMulNonZeroBoundedConst_some hm
          have hfx : freshIn avoid x = true := by
            rcases hform with rfl | rfl <;>
              simp only [intBinApp, freshIn, Bool.and_eq_true] at hfr
            · exact hfr.1.2
            · exact hfr.2
          simp [intBinApp, zeroIntLit, freshIn, hfx]
      · exact horig
  · exact hf

omit sv in
theorem negSubRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (negSubRewrite Γ e) = true := by
  unfold negSubRewrite
  split
  · rename_i left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    have horig : freshIn avoid (.App (.App (.Builtin .SubtractInteger) left) right) = true := by
      simp [freshIn, hfl, hfr]
    cases h1 : matchZeroNeg left with
    | none => exact horig
    | some x =>
      cases h2 : matchZeroNeg right with
      | none => exact horig
      | some y =>
        rw [matchZeroNeg_some h1] at hfl
        rw [matchZeroNeg_some h2] at hfr
        simp only [intBinApp, intLit, freshIn, Bool.and_eq_true] at hfl hfr
        dsimp only
        split
        · simp [intBinApp, freshIn, hfl.2, hfr.2]
        · exact horig
  · exact hf

omit sv in
theorem intRelationalRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (intRelationalRewrite Γ e) = true :=
  reflexiveCmpRewrite_fresh (negSubRewrite_fresh (mulZeroEqRewrite_fresh (negCmpRewrite_fresh hf)))

theorem intRelationalRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (intRelationalRewrite Γ e) :=
  (((negCmpRewrite_factRel Γ e).trans (mulZeroEqRewrite_factRel Γ _)
    (fun _ _ hf => negCmpRewrite_fresh hf)).trans
    (negSubRewrite_factRel Γ _)
    (fun _ _ hf => mulZeroEqRewrite_fresh (negCmpRewrite_fresh hf))).trans
    (reflexiveCmpRewrite_factRel Γ _)
    (fun _ _ hf => negSubRewrite_fresh (mulZeroEqRewrite_fresh (negCmpRewrite_fresh hf)))

omit sv in
mutual
  theorem intRelationalWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (intRelationalWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [intRelationalWalk]
      exact intRelationalBindings_fresh body
        (fun Γ' avoid' hf' => intRelationalWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => intRelationalWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [intRelationalWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intRelationalWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [intRelationalWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intRelationalWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .App f a =>
      rw [intRelationalWalk]
      apply intRelationalRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨intRelationalWalk_fresh f Γ avoid hf.1, intRelationalWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [intRelationalWalk]
      simp only [freshIn] at hf ⊢
      exact intRelationalWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [intRelationalWalk]
      simp only [freshIn] at hf ⊢
      exact intRelationalWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [intRelationalWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intRelationalWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [intRelationalWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨intRelationalWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intRelationalWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      rw [intRelationalWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem intRelationalBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (intRelationalWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (intRelationalWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (intRelationalBindings Γ bindings).1
            (intRelationalWalk (intRelationalBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [intRelationalBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [intRelationalBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        intRelationalBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, intRelationalWalk Γ r) :: Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

theorem intRelationalBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (intRelationalWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (intRelationalWalk Γ b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (intRelationalBindings Γ bindings).1
            (intRelationalWalk (intRelationalBindings Γ bindings).2 body))
  | [], _, Γ => by
    rw [intRelationalBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, Γ => by
    rw [intRelationalBindings]
    simp only []
    have ih := intRelationalBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((x, intRelationalWalk Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (intRelationalWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, intRelationalWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem intRelationalWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) PF Γ e (intRelationalWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [intRelationalWalk]
    exact intRelationalBindings_factRel body
      (fun Γ' => intRelationalWalk_factRel body Γ')
      bindings (fun b _ Γ' => intRelationalWalk_factRel b.2.1 Γ') Γ
  | .Lam x b =>
    rw [intRelationalWalk]
    exact (intRelationalWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [intRelationalWalk]
    cases b with
    | Lam x inner =>
      rw [intRelationalWalk]
      exact (intRelationalWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [intRelationalWalk]
    refine ((intRelationalWalk_factRel f Γ).app (intRelationalWalk_factRel a Γ)).trans
      (intRelationalRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨intRelationalWalk_fresh f Γ env hf.1, intRelationalWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [intRelationalWalk]
    exact (intRelationalWalk_factRel b Γ).force
  | .Delay b =>
    rw [intRelationalWalk]
    exact (intRelationalWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [intRelationalWalk]
    exact FactRel.constr
      (listRel_attach_map fields _ fun c _ => intRelationalWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [intRelationalWalk]
    exact FactRel.case (intRelationalWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => intRelationalWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [intRelationalWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.IntegerRelationalAlgebra

namespace Moist.Verified.IntegerRelationalAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.IntegerRelationalAlgebra

/-- `W2-M20` (`simplifyIntRelational`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyIntRelational_refines (e : Expr) :
    MIRCtxRefines e (simplifyIntRelational e) := by
  unfold simplifyIntRelational
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (intRelationalWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.IntegerRelationalAlgebra
