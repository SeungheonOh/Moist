import Lean
import Moist.MIR.Optimize.Advanced.IntegerModDivSign
import Moist.Verified.IntegerDivModSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Integer Modulo, Division & Sign-Algebra Simplification (`simplifyIntModDivSign`)

Proves `Moist.Verified.IntegerModDivSign.simplifyIntModDivSign_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyIntModDivSign e)`
across every semantics variant (`C` and `E`):

1. Mathematical identities for `haskellDiv`, `haskellMod`, `Int.tdiv`, `Int.tmod`:
   - `haskellMod (a + b * m) b = haskellMod a b` for `b ≠ 0` (covering both positive
     and negative moduli `b`, shift-invariance Rule 4, and multiple-zeroing Rule 5).
   - `(a * k).tmod k = 0`, `(a * k).tdiv k = a`, and `haskellDiv (a * k) k = a`
     for `k ≠ 0` (covering both signs of `a` and `k` in Rule 6).
   - `0 ≤ haskellMod a k < k` for `0 < k` (Rule 7).
2. `FactRel` soundness of all 7 rewrite rules in `intModDivSignRewrite`.
3. Freshness preservation (`intModDivSignWalk_fresh`), `FactRel` for `intModDivSignWalk`
   with `envCleared` binder hygiene, and top-level `simplifyIntModDivSign_refines`.
-/

namespace Moist.Verified.ShapeFacts.IntegerModDivSign

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.IntegerModDivSign
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal zeroIntLit)
open Moist.MIR.Advanced.IntegerDivMod (isVarOrBoundedIntLit asPosBoundedIntLit asNonZeroBoundedIntLit)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.IntegerMulDiv (BoundedIntVal boundedIntVal_sound lowerTotalExpr_zeroIntLit)
open Moist.Verified.ShapeFacts.IntegerDivMod (isVarOrBoundedIntLit_bounded_halts
  asPosBoundedIntLit_eq asNonZeroBoundedIntLit_eq)

/-! ## Private-unfolding mathematical & builtin evaluation lemmas -/

section PrivateUnfold

open Lean Meta Elab Tactic in
local elab "delta_suffix " suf:str : tactic => do
  let sufStr := suf.getString
  liftMetaTactic fun mvarId => do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgt' ← Core.transform tgt fun e => do
      if let .const n _ := e.getAppFn then
        if n.toString.endsWith sufStr then
          if let some e' ← unfoldDefinition? e then
            return .visit e'
      return .continue
    let mvarId' ← mvarId.replaceTargetDefEq tgt'
    return [mvarId']

omit sv in
private theorem int_tmod_nonpos_of_nonpos (a k : Int) (ha : a ≤ 0) : a.tmod k ≤ 0 := by
  have h := Int.tmod_nonneg k (show 0 ≤ -a by omega)
  rw [Int.neg_tmod] at h
  omega

omit sv in
private theorem hmod_pos_bounds (a b : Int) (hb : 0 < b) :
    let q := a.tdiv b
    let r := a.tmod b
    let m := a - b * (if r == 0 || (a >= 0) == (b >= 0) then q else q - 1)
    0 ≤ m ∧ m < b := by
  dsimp only
  have hne : b ≠ 0 := by omega
  have hsum : b * a.tdiv b + a.tmod b = a := Int.mul_tdiv_add_tmod a b
  have h_abs : (a.tmod b).natAbs < b.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hne)
  have h_abs' : ((a.tmod b).natAbs : Int) < (b.natAbs : Int) := Int.ofNat_lt.mpr h_abs
  have hb_nat : (b.natAbs : Int) = b := Int.natAbs_of_nonneg (by omega)
  rw [hb_nat] at h_abs'
  have hb_ge : decide (b ≥ 0) = true := decide_eq_true (by omega)
  by_cases hr0 : a.tmod b = 0
  · have hcond : (a.tmod b == 0 || decide (a ≥ 0) == decide (b ≥ 0)) = true := by simp [hr0]
    rw [if_pos (by simpa using hcond)]
    omega
  · by_cases ha : a ≥ 0
    · have ha_ge : decide (a ≥ 0) = true := decide_eq_true ha
      have hcond : (a.tmod b == 0 || decide (a ≥ 0) == decide (b ≥ 0)) = true := by
        simp [ha_ge, hb_ge]
      rw [if_pos (by simpa using hcond)]
      have htmod_nn : 0 ≤ a.tmod b := Int.tmod_nonneg _ ha
      have hta : ((a.tmod b).natAbs : Int) = a.tmod b := Int.natAbs_of_nonneg htmod_nn
      rw [hta] at h_abs'
      omega
    · have ha_ge : decide (a ≥ 0) = false := decide_eq_false ha
      have hcond : (a.tmod b == 0 || decide (a ≥ 0) == decide (b ≥ 0)) = false := by
        simp [hr0, ha_ge, hb_ge]
      rw [if_neg (by simp [hcond])]
      have htmod_np : a.tmod b ≤ 0 := int_tmod_nonpos_of_nonpos a b (by omega)
      have hta : ((a.tmod b).natAbs : Int) = -(a.tmod b) := Int.ofNat_natAbs_of_nonpos htmod_np
      rw [hta] at h_abs'
      rw [Int.mul_sub, Int.mul_one]
      omega

omit sv in
private theorem hmod_neg_bounds (a b : Int) (hb : b < 0) :
    let q := a.tdiv b
    let r := a.tmod b
    let m := a - b * (if r == 0 || (a >= 0) == (b >= 0) then q else q - 1)
    b < m ∧ m ≤ 0 := by
  dsimp only
  have hne : b ≠ 0 := by omega
  have hsum : b * a.tdiv b + a.tmod b = a := Int.mul_tdiv_add_tmod a b
  have h_abs : (a.tmod b).natAbs < b.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hne)
  have h_abs' : ((a.tmod b).natAbs : Int) < (b.natAbs : Int) := Int.ofNat_lt.mpr h_abs
  have hb_nat : (b.natAbs : Int) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
  rw [hb_nat] at h_abs'
  have hb_ge : decide (b ≥ 0) = false := decide_eq_false (by omega)
  by_cases hr0 : a.tmod b = 0
  · have hcond : (a.tmod b == 0 || decide (a ≥ 0) == decide (b ≥ 0)) = true := by simp [hr0]
    rw [if_pos (by simpa using hcond)]
    omega
  · by_cases ha : a ≥ 0
    · have ha_ge : decide (a ≥ 0) = true := decide_eq_true ha
      have hcond : (a.tmod b == 0 || decide (a ≥ 0) == decide (b ≥ 0)) = false := by
        simp [hr0, ha_ge, hb_ge]
      rw [if_neg (by simp [hcond])]
      have htmod_nn : 0 ≤ a.tmod b := Int.tmod_nonneg _ ha
      have hta : ((a.tmod b).natAbs : Int) = a.tmod b := Int.natAbs_of_nonneg htmod_nn
      rw [hta] at h_abs'
      rw [Int.mul_sub, Int.mul_one]
      omega
    · have ha_ge : decide (a ≥ 0) = false := decide_eq_false ha
      have hcond : (a.tmod b == 0 || decide (a ≥ 0) == decide (b ≥ 0)) = true := by
        simp [ha_ge, hb_ge]
      rw [if_pos (by simpa using hcond)]
      have htmod_np : a.tmod b ≤ 0 := int_tmod_nonpos_of_nonpos a b (by omega)
      have hta : ((a.tmod b).natAbs : Int) = -(a.tmod b) := Int.ofNat_natAbs_of_nonpos htmod_np
      rw [hta] at h_abs'
      omega

omit sv in
private theorem hmod_add_mul_eq (a b m : Int) (hb : b ≠ 0) :
    (let q1 := (a + b * m).tdiv b
     let r1 := (a + b * m).tmod b
     (a + b * m) - b * (if r1 == 0 || ((a + b * m) >= 0) == (b >= 0) then q1 else q1 - 1)) =
    (let q2 := a.tdiv b
     let r2 := a.tmod b
     a - b * (if r2 == 0 || (a >= 0) == (b >= 0) then q2 else q2 - 1)) := by
  dsimp only
  let q1 := if (a + b * m).tmod b == 0 || decide ((a + b * m) ≥ 0) == decide (b ≥ 0)
    then (a + b * m).tdiv b else (a + b * m).tdiv b - 1
  let q2 := if a.tmod b == 0 || decide (a ≥ 0) == decide (b ≥ 0)
    then a.tdiv b else a.tdiv b - 1
  let m1 := (a + b * m) - b * q1
  let m2 := a - b * q2
  change m1 = m2
  have hdiff : m1 - m2 = b * (m + q2 - q1) := by
    dsimp [m1, m2]
    rw [Int.mul_sub, Int.mul_add]
    omega
  have hdvd : b.natAbs ∣ (m1 - m2).natAbs := by
    rw [hdiff, Int.natAbs_mul]
    exact Nat.dvd_mul_right _ _
  have hlt : (m1 - m2).natAbs < b.natAbs := by
    by_cases hbpos : 0 < b
    · have h1 := hmod_pos_bounds (a + b * m) b hbpos
      have h2 := hmod_pos_bounds a b hbpos
      change 0 ≤ m1 ∧ m1 < b at h1
      change 0 ≤ m2 ∧ m2 < b at h2
      omega
    · have hbneg : b < 0 := by omega
      have h1 := hmod_neg_bounds (a + b * m) b hbneg
      have h2 := hmod_neg_bounds a b hbneg
      change b < m1 ∧ m1 ≤ 0 at h1
      change b < m2 ∧ m2 ≤ 0 at h2
      omega
  have hzero_nat : (m1 - m2).natAbs = 0 := by
    rcases Nat.eq_zero_or_pos (m1 - m2).natAbs with h0 | hpos
    · exact h0
    · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  have hzero : m1 - m2 = 0 := Int.natAbs_eq_zero.mp hzero_nat
  omega

omit sv in
private theorem int_mul_tmod_cancel_eq (a k : Int) : (a * k).tmod k = 0 :=
  Int.natAbs_eq_zero.mp (by rw [Int.natAbs_tmod, Int.natAbs_mul]; exact Nat.mul_mod_left _ _)

omit sv in
private theorem int_mul_tmod_zero (a b m : Int) : (a * (b * m)).tmod b = 0 := by
  have h : a * (b * m) = (a * m) * b := by rw [Int.mul_assoc, Int.mul_comm b m, ← Int.mul_assoc]
  rw [h]
  exact int_mul_tmod_cancel_eq (a * m) b

omit sv in
private theorem int_mul_tdiv_cancel_eq (a k : Int) (hk : k ≠ 0) : (a * k).tdiv k = a :=
  Int.mul_tdiv_cancel a hk

theorem eval_mod_add_ok {ix k1 k2 : Int} (hix : cIntegerOk sv ix = true)
    (hixE : sv = .E → ix.natAbs < 2 ^ 64)
    (hk1 : k1.natAbs < 2 ^ 64) (hk2_ne : k2 ≠ 0) (hk2 : k2.natAbs < 2 ^ 64)
    (hdvd : k1 % k2 = 0) (swapInner : Bool) :
    ∃ r,
      (if swapInner then
        evalBuiltin .AddInteger [.VCon (.Integer ix), .VCon (.Integer k1)]
       else
        evalBuiltin .AddInteger [.VCon (.Integer k1), .VCon (.Integer ix)]) =
        some (.VCon (.Integer (ix + k1))) ∧
      evalBuiltin .ModInteger [.VCon (.Integer k2), .VCon (.Integer (ix + k1))] =
        some (.VCon (.Integer r)) ∧
      evalBuiltin .ModInteger [.VCon (.Integer k2), .VCon (.Integer ix)] =
        some (.VCon (.Integer r)) := by
  have hk1_ok : cIntegerOk sv k1 = true := cIntegerOk_of_natAbs_lt sv k1 hk1
  have hk2_ok : cIntegerOk sv k2 = true := cIntegerOk_of_natAbs_lt sv k2 hk2
  have hk2_bne : (k2 != 0) = true := bne_iff_ne.mpr hk2_ne
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hdvd
  have hsum_ok : cIntegerOk sv (ix + k1) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_add (sv := .E) (hixE rfl) hk1
  have hev_inner : (if swapInner then
      evalBuiltin .AddInteger [.VCon (.Integer ix), .VCon (.Integer k1)]
    else
      evalBuiltin .AddInteger [.VCon (.Integer k1), .VCon (.Integer ix)]) =
      some (.VCon (.Integer (ix + k1))) := by
    cases swapInner
    · exact eval_add_ok hix hk1_ok
    · simp only [↓reduceIte, eval_add_ok hk1_ok hix, Int.add_comm]
  have hc1 : (cIntegerOk sv (ix + k1) && cIntegerOk sv k2 && (k2 != 0)) = true := by
    simp [hsum_ok, hk2_ok, hk2_bne]
  have hc2 : (cIntegerOk sv ix && cIntegerOk sv k2 && (k2 != 0)) = true := by
    simp [hix, hk2_ok, hk2_bne]
  rw [eval_binary_consts .ModInteger (ix + k1) k2 rfl,
      eval_binary_consts .ModInteger ix k2 rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos hc1, if_pos hc2]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  refine ⟨_, hev_inner, rfl, ?_⟩
  congr 3
  rw [hm]
  exact (hmod_add_mul_eq ix k2 m hk2_ne).symm

theorem eval_mod_sub_ok {ix k1 k2 : Int} (hix : cIntegerOk sv ix = true)
    (hixE : sv = .E → ix.natAbs < 2 ^ 64)
    (hk1 : k1.natAbs < 2 ^ 64) (hk2_ne : k2 ≠ 0) (hk2 : k2.natAbs < 2 ^ 64)
    (hdvd : k1 % k2 = 0) :
    ∃ r,
      evalBuiltin .SubtractInteger [.VCon (.Integer k1), .VCon (.Integer ix)] =
        some (.VCon (.Integer (ix - k1))) ∧
      evalBuiltin .ModInteger [.VCon (.Integer k2), .VCon (.Integer (ix - k1))] =
        some (.VCon (.Integer r)) ∧
      evalBuiltin .ModInteger [.VCon (.Integer k2), .VCon (.Integer ix)] =
        some (.VCon (.Integer r)) := by
  have hk1_ok : cIntegerOk sv k1 = true := cIntegerOk_of_natAbs_lt sv k1 hk1
  have hk2_ok : cIntegerOk sv k2 = true := cIntegerOk_of_natAbs_lt sv k2 hk2
  have hk2_bne : (k2 != 0) = true := bne_iff_ne.mpr hk2_ne
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hdvd
  have hdiff_ok : cIntegerOk sv (ix - k1) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_sub (sv := .E) (hixE rfl) hk1
  have hsub_eq : ix - k1 = ix + k2 * (-m) := by
    rw [hm, Int.mul_neg]; omega
  have hc1 : (cIntegerOk sv (ix - k1) && cIntegerOk sv k2 && (k2 != 0)) = true := by
    simp [hdiff_ok, hk2_ok, hk2_bne]
  have hc2 : (cIntegerOk sv ix && cIntegerOk sv k2 && (k2 != 0)) = true := by
    simp [hix, hk2_ok, hk2_bne]
  rw [eval_binary_consts .ModInteger (ix - k1) k2 rfl,
      eval_binary_consts .ModInteger ix k2 rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos hc1, if_pos hc2]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  refine ⟨_, eval_sub_ok hix hk1_ok, rfl, ?_⟩
  congr 3
  rw [hsub_eq]
  exact (hmod_add_mul_eq ix k2 (-m) hk2_ne).symm

theorem eval_mod_mul_zero_ok {ix k1 k2 : Int} (hix : cIntegerOk sv ix = true)
    (hixE : sv = .E → ix.natAbs < 2 ^ 64)
    (hk1 : k1.natAbs < 2 ^ 64) (hk2_ne : k2 ≠ 0) (hk2 : k2.natAbs < 2 ^ 64)
    (hdvd : k1 % k2 = 0) :
    evalBuiltin .ModInteger [.VCon (.Integer k2), .VCon (.Integer (ix * k1))] =
      some (.VCon (.Integer 0)) := by
  have hk2_ok : cIntegerOk sv k2 = true := cIntegerOk_of_natAbs_lt sv k2 hk2
  have hk2_bne : (k2 != 0) = true := bne_iff_ne.mpr hk2_ne
  have hmul_ok : cIntegerOk sv (ix * k1) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_mul (sv := .E) (hixE rfl) hk1
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hdvd
  rw [eval_binary_consts .ModInteger (ix * k1) k2 rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hmul_ok, hk2_ok, hk2_bne])]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  congr 3
  have hmul_eq : ix * k1 = 0 + k2 * (ix * m) := by
    rw [hm, Int.zero_add, Int.mul_left_comm]
  rw [hmul_eq, hmod_add_mul_eq 0 k2 (ix * m) hk2_ne]
  simp [Int.zero_tdiv, Int.zero_tmod]

theorem eval_rem_mul_zero_ok {ix k1 k2 : Int}
    (hixE : sv = .E → ix.natAbs < 2 ^ 64)
    (hk1 : k1.natAbs < 2 ^ 64) (hk2_ne : k2 ≠ 0) (hk2 : k2.natAbs < 2 ^ 64)
    (hdvd : k1.tmod k2 = 0) :
    evalBuiltin .RemainderInteger [.VCon (.Integer k2), .VCon (.Integer (ix * k1))] =
      some (.VCon (.Integer 0)) := by
  have hk2_ok : cIntegerOk sv k2 = true := cIntegerOk_of_natAbs_lt sv k2 hk2
  have hk2_bne : (k2 != 0) = true := bne_iff_ne.mpr hk2_ne
  have hmul_ok : cIntegerOk sv (ix * k1) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_mul (sv := .E) (hixE rfl) hk1
  have hk1_eq : k1 = k2 * k1.tdiv k2 := by
    have h := Int.mul_tdiv_add_tmod k1 k2
    rw [hdvd, Int.add_zero] at h
    exact h.symm
  rw [eval_binary_consts .RemainderInteger (ix * k1) k2 rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hmul_ok, hk2_ok, hk2_bne])]
  simp only [Option.map_some]
  congr 3
  rw [hk1_eq, int_mul_tmod_zero ix k2 (k1.tdiv k2)]

theorem eval_div_mul_cancel_ok {ix k : Int}
    (hixE : sv = .E → ix.natAbs < 2 ^ 64)
    (hk_ne : k ≠ 0) (hk : k.natAbs < 2 ^ 64) :
    evalBuiltin .DivideInteger [.VCon (.Integer k), .VCon (.Integer (ix * k))] =
      some (.VCon (.Integer ix)) := by
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  have hk_bne : (k != 0) = true := bne_iff_ne.mpr hk_ne
  have hmul_ok : cIntegerOk sv (ix * k) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_mul (sv := .E) (hixE rfl) hk
  rw [eval_binary_consts .DivideInteger (ix * k) k rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hmul_ok, hk_ok, hk_bne])]
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  congr 3
  rw [int_mul_tmod_cancel_eq ix k, int_mul_tdiv_cancel_eq ix k hk_ne]
  simp

theorem eval_quot_mul_cancel_ok {ix k : Int}
    (hixE : sv = .E → ix.natAbs < 2 ^ 64)
    (hk_ne : k ≠ 0) (hk : k.natAbs < 2 ^ 64) :
    evalBuiltin .QuotientInteger [.VCon (.Integer k), .VCon (.Integer (ix * k))] =
      some (.VCon (.Integer ix)) := by
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  have hk_bne : (k != 0) = true := bne_iff_ne.mpr hk_ne
  have hmul_ok : cIntegerOk sv (ix * k) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_mul (sv := .E) (hixE rfl) hk
  rw [eval_binary_consts .QuotientInteger (ix * k) k rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hmul_ok, hk_ok, hk_bne])]
  simp [int_mul_tdiv_cancel_eq ix k hk_ne]

theorem eval_mod_pos_bounds_ok {ix k : Int} (hix : cIntegerOk sv ix = true)
    (hk_pos : 0 < k) (hk : k.natAbs < 2 ^ 64) :
    ∃ m : Int,
      evalBuiltin .ModInteger [.VCon (.Integer k), .VCon (.Integer ix)] =
        some (.VCon (.Integer m)) ∧
      0 ≤ m ∧ m < k ∧ cIntegerOk sv m = true := by
  have hk_ne : k ≠ 0 := by omega
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  have hk_bne : (k != 0) = true := bne_iff_ne.mpr hk_ne
  rw [eval_binary_consts .ModInteger ix k rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hix, hk_ok, hk_bne])]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  obtain ⟨hm_ge, hm_lt⟩ := hmod_pos_bounds ix k hk_pos
  have hm_abs : (ix - k * (if ix.tmod k == 0 || (ix >= 0) == (k >= 0) then ix.tdiv k else ix.tdiv k - 1)).natAbs < 2 ^ 64 := by
    omega
  exact ⟨_, rfl, hm_ge, hm_lt, cIntegerOk_of_natAbs_lt sv _ hm_abs⟩

end PrivateUnfold

/-! ## Small structural and inversion helpers -/

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

omit sv in
theorem checkCommonVar_some {Γ : List (VarId × Expr)} {a vc b vc' a' b' : Expr} {c : VarId}
    (h : checkCommonVar Γ a vc b vc' = some (a', b', c)) :
    a' = a ∧ b' = b ∧ vc = .Var c ∧ (∃ c', vc' = .Var c' ∧ (c == c') = true) ∧
      isVarOrBoundedIntLit a = true ∧ isVarOrBoundedIntLit b = true ∧
      boundedIntVal 64 Γ a = true ∧ boundedIntVal 64 Γ b = true ∧
      boundedIntVal 64 Γ (.Var c) = true := by
  unfold checkCommonVar at h
  split at h
  · rename_i c0 c0'
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact ⟨rfl, rfl, rfl, ⟨c0', rfl, hcond.1.1.1.1.1⟩, hcond.1.1.1.1.2, hcond.1.1.1.2,
        hcond.1.1.2, hcond.1.2, hcond.2⟩
    · cases h
  · cases h

omit sv in
theorem matchMulCommonVar_some {Γ : List (VarId × Expr)} {left right a b : Expr} {c : VarId}
    (h : matchMulCommonVar Γ left right = some (a, b, c)) :
    isVarOrBoundedIntLit a = true ∧ isVarOrBoundedIntLit b = true ∧
    boundedIntVal 64 Γ a = true ∧ boundedIntVal 64 Γ b = true ∧
    boundedIntVal 64 Γ (.Var c) = true ∧
    (left = intBinApp .MultiplyInteger a (.Var c) ∨
      left = intBinApp .MultiplyInteger (.Var c) a) ∧
    (∃ c', (c == c') = true ∧
      (right = intBinApp .MultiplyInteger b (.Var c') ∨
       right = intBinApp .MultiplyInteger (.Var c') b)) := by
  unfold matchMulCommonVar at h
  split at h
  · rename_i l1 l2 r1 r2
    cases h1 : checkCommonVar Γ l1 l2 r1 r2 with
    | some p =>
      rw [h1] at h
      obtain ⟨rfl, rfl, hvc, ⟨c', hvc', hcc⟩, ha, hb, hba, hbb, hbc⟩ := checkCommonVar_some h1
      cases h; subst hvc; subst hvc'
      exact ⟨ha, hb, hba, hbb, hbc, .inl rfl, ⟨c', hcc, .inl rfl⟩⟩
    | none =>
      rw [h1] at h
      cases h2 : checkCommonVar Γ l2 l1 r1 r2 with
      | some p =>
        rw [h2] at h
        obtain ⟨rfl, rfl, hvc, ⟨c', hvc', hcc⟩, ha, hb, hba, hbb, hbc⟩ := checkCommonVar_some h2
        cases h; subst hvc; subst hvc'
        exact ⟨ha, hb, hba, hbb, hbc, .inr rfl, ⟨c', hcc, .inl rfl⟩⟩
      | none =>
        rw [h2] at h
        cases h3 : checkCommonVar Γ l1 l2 r2 r1 with
        | some p =>
          rw [h3] at h
          obtain ⟨rfl, rfl, hvc, ⟨c', hvc', hcc⟩, ha, hb, hba, hbb, hbc⟩ := checkCommonVar_some h3
          cases h; subst hvc; subst hvc'
          exact ⟨ha, hb, hba, hbb, hbc, .inl rfl, ⟨c', hcc, .inr rfl⟩⟩
        | none =>
          rw [h3] at h
          have h4 : checkCommonVar Γ l2 l1 r2 r1 = some (a, b, c) := by
            simpa [Option.orElse] using h
          obtain ⟨rfl, rfl, hvc, ⟨c', hvc', hcc⟩, ha, hb, hba, hbb, hbc⟩ := checkCommonVar_some h4
          subst hvc; subst hvc'
          exact ⟨ha, hb, hba, hbb, hbc, .inr rfl, ⟨c', hcc, .inr rfl⟩⟩
  · cases h

omit sv in
theorem matchPosModTotal_some {Γ : List (VarId × Expr)} {e x : Expr} {k : Int}
    (h : matchPosModTotal Γ e = some (x, k)) :
    e = intBinApp .ModInteger x (intLit k) ∧ 0 < k ∧ k < ((2 ^ 64 : Nat) : Int) ∧
      boundedIntVal 64 Γ x = true ∧ totalWithFacts 64 Γ x = true ∧ semanticTraceFree x = true := by
  unfold matchPosModTotal at h
  split at h
  · rename_i x0 kExpr
    cases hk : asPosBoundedIntLit kExpr with
    | none => simp [hk] at h
    | some k0 =>
      simp only [hk] at h
      by_cases hcond : (boundedIntVal 64 Γ x0 && totalWithFacts 64 Γ x0 &&
          semanticTraceFree x0) = true
      · rw [if_pos hcond] at h
        cases h
        obtain ⟨rfl, hk_pos, hk_lt⟩ := asPosBoundedIntLit_eq hk
        simp only [Bool.and_eq_true] at hcond
        exact ⟨rfl, hk_pos, hk_lt, hcond.1.1, hcond.1.2, hcond.2⟩
      · rw [if_neg hcond] at h; cases h
  · cases h

omit sv in
theorem matchModShift_some {Γ : List (VarId × Expr)} {left : Expr} {k2 : Int} {x : Expr}
    (h : matchModShift Γ left k2 = some x) :
    boundedIntVal 64 Γ x = true ∧
    ∃ k1 : Int, k1.natAbs < 2 ^ 64 ∧ k1 % k2 = 0 ∧
      (left = intBinApp .AddInteger x (intLit k1) ∨
       left = intBinApp .AddInteger (intLit k1) x ∨
       left = intBinApp .SubtractInteger x (intLit k1)) := by
  unfold matchModShift at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some k1 =>
      rw [h2] at h
      dsimp only at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hk1⟩ := asBoundedIntLit_some h2
        exact ⟨hcond.2, k1, hk1, hcond.1, .inl rfl⟩
      · cases h1 : asBoundedIntLit a1 with
        | none => simp [h1] at h
        | some k1' =>
          simp only [h1] at h
          split at h
          · rename_i hcond'
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond'
            obtain ⟨rfl, hk1'⟩ := asBoundedIntLit_some h1
            exact ⟨hcond'.2, k1', hk1', hcond'.1, .inr (.inl rfl)⟩
          · cases h
    | none =>
      rw [h2] at h
      dsimp only at h
      cases h1 : asBoundedIntLit a1 with
      | none => simp [h1] at h
      | some k1 =>
        simp only [h1] at h
        split at h
        · rename_i hcond
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, hk1⟩ := asBoundedIntLit_some h1
          exact ⟨hcond.2, k1, hk1, hcond.1, .inr (.inl rfl)⟩
        · cases h
  · rename_i x0 a2
    cases h2 : asBoundedIntLit a2 with
    | none => simp [h2] at h
    | some k1 =>
      simp only [h2] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hk1⟩ := asBoundedIntLit_some h2
        exact ⟨hcond.2, k1, hk1, hcond.1, .inr (.inr rfl)⟩
      · cases h
  · cases h

omit sv in
theorem matchMulBoundedLit_some {Γ : List (VarId × Expr)} {pred : Int → Bool} {e x : Expr}
    (h : matchMulBoundedLit Γ pred e = some x) :
    boundedIntVal 64 Γ x = true ∧
    ∃ k : Int, k.natAbs < 2 ^ 64 ∧ pred k = true ∧
      (e = intBinApp .MultiplyInteger x (intLit k) ∨
       e = intBinApp .MultiplyInteger (intLit k) x) := by
  unfold matchMulBoundedLit at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some k =>
      rw [h2] at h
      dsimp only at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨rfl, hk⟩ := asBoundedIntLit_some h2
        exact ⟨hcond.2, k, hk, hcond.1, .inl rfl⟩
      · cases h1 : asBoundedIntLit a1 with
        | none => simp [h1] at h
        | some k' =>
          simp only [h1] at h
          split at h
          · rename_i hcond'
            cases h
            simp only [Bool.and_eq_true] at hcond'
            obtain ⟨rfl, hk'⟩ := asBoundedIntLit_some h1
            exact ⟨hcond'.2, k', hk', hcond'.1, .inr rfl⟩
          · cases h
    | none =>
      rw [h2] at h
      dsimp only at h
      cases h1 : asBoundedIntLit a1 with
      | none => simp [h1] at h
      | some k =>
        simp only [h1] at h
        split at h
        · rename_i hcond
          cases h
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨rfl, hk⟩ := asBoundedIntLit_some h1
          exact ⟨hcond.2, k, hk, hcond.1, .inr rfl⟩
        · cases h
  · cases h

/-! ## `FactRel` schemas for Rules 1 – 7 -/

/-- Rule 1: `SubtractInteger (SubtractInteger (.Var x) y) (.Var x')` ⟶ `SubtractInteger 0 y`. -/
theorem sub_sub_var_cancel_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x x' : VarId} {y : Expr}
    (hxx : (x == x') = true) (hyAtom : isVarOrBoundedIntLit y = true)
    (hx : boundedIntVal 64 Γ (.Var x) = true) (hy : boundedIntVal 64 Γ y = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .SubtractInteger)
        (.App (.App (.Builtin .SubtractInteger) (.Var x)) y)) (.Var x'))
      (intBinApp .SubtractInteger zeroIntLit y) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tl, tx', htl, htx', rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tx, ty, htx, hty, rfl⟩ := lowerTotalExpr_binary htl
  obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some htx
  rw [lowerTotalExpr_var, ← envLookupT_congr hxx, hidx] at htx'; cases htx'
  refine ⟨.Apply (.Apply (.Builtin .SubtractInteger)
      (.Constant (.Integer 0, .AtomicType .TypeInteger))) ty,
    by rw [lowerTotalExpr_intBinApp, lowerTotalExpr_zeroIntLit, hty]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega)
    (by have := envLookupT_bound env x idx hidx; omega)
  have hF' := hF.mono PF_produces
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ (.Var x) hx hF hd htx
    (halts_var_of_lookup hw)
  obtain ⟨iy, hvy, hiy_ok, hiy_E⟩ := isVarOrBoundedIntLit_bounded_halts hyAtom hy hF' hd henv hlen hty
  have h0_ok : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hdiff_ok : cIntegerOk sv (ix - iy) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_sub (sv := .E) (hix_E rfl) (hiy_E rfl)
  have hev1 : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Integer (ix - iy))) := eval_sub_ok hix_ok hiy_ok
  have hev2 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer (ix - iy))] =
      some (.VCon (.Integer (-iy))) := by
    rw [eval_sub_ok hdiff_ok hix_ok, show ix - iy - ix = -iy by omega]
  have hevR : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-iy))) := by
    rw [eval_sub_ok h0_ok hiy_ok, Int.zero_sub]
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger)
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Var (idx + 1))) ty)) (.Var (idx + 1))))
      (.ret π (.VCon (.Integer (-iy)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ _ _))
      (reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger _ ρ _ ty))
        (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
          (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl _ ρ ty _))
            (reaches_trans (halts_on_stack hvy _)
              (reaches_trans (reaches_of_steps 1 (bin_final hev1))
                (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ _ _))
                  (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
                    (reaches_of_steps 1 (bin_final hev2)))))))))
  have htgt : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger)
        (.Constant (.Integer 0, .AtomicType .TypeInteger))) ty))
      (.ret π (.VCon (.Integer (-iy)))) :=
    reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl π ρ 0 ty)
      (reaches_trans (halts_on_stack hvy _) (reaches_of_steps 1 (bin_final hevR)))
  exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-- Rule 2: `AddInteger (SubtractInteger 0 (.Var x)) (.Var x')` and
    `AddInteger (.Var x') (SubtractInteger 0 (.Var x))` ⟶ `0`. -/
theorem add_neg_var_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x x' : VarId} (negLeft : Bool) (hxx : (x == x') = true)
    (hx : boundedIntVal 64 Γ (.Var x) = true) :
    FactRel G PF Γ
      (if negLeft then
        .App (.App (.Builtin .AddInteger)
          (.App (.App (.Builtin .SubtractInteger) (intLit 0)) (.Var x))) (.Var x')
       else
        .App (.App (.Builtin .AddInteger) (.Var x'))
          (.App (.App (.Builtin .SubtractInteger) (intLit 0)) (.Var x)))
      zeroIntLit := by
  intro env t hG hd hfresh hk hsc hlow
  cases negLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlow
    obtain ⟨tx', ts, htx', hts, rfl⟩ := lowerTotalExpr_binary hlow
    obtain ⟨t0, tx, ht0, htx, rfl⟩ := lowerTotalExpr_binary hts
    rw [lowerTotalExpr_intLit] at ht0; cases ht0
    obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some htx
    rw [lowerTotalExpr_var, ← envLookupT_congr hxx, hidx] at htx'; cases htx'
    refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_zeroIntLit env, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega)
      (by have := envLookupT_bound env x idx hidx; omega)
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ (.Var x) hx hF hd htx
      (halts_var_of_lookup hw)
    have h0_ok : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
    have hneg_ok : cIntegerOk sv (-ix) = true := by
      cases sv
      · rfl
      · exact cIntegerOk_neg (sv := .E) ix (hix_E rfl)
    have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
        some (.VCon (.Integer (-ix))) := by
      rw [eval_sub_ok h0_ok hix_ok, Int.zero_sub]
    have hevA : evalBuiltin .AddInteger [.VCon (.Integer (-ix)), .VCon (.Integer ix)] =
        some (.VCon (.Integer 0)) := by
      rw [eval_add_ok hix_ok hneg_ok, Int.add_right_neg]
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .AddInteger) (.Var (idx + 1)))
          (.Apply (.Apply (.Builtin .SubtractInteger)
            (.Constant (.Integer 0, .AtomicType .TypeInteger))) (.Var (idx + 1)))))
        (.ret π (.VCon (.Integer 0))) :=
      reaches_trans (reaches_of_steps 4 (bin_head .AddInteger π ρ _ _))
        (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
          (reaches_trans (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl π ρ _ _))
            (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 _)
              (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
                (reaches_trans (reaches_of_steps 1 (bin_final hev0))
                  (reaches_of_steps 1 (bin_final hevA)))))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · simp only [↓reduceIte] at hlow
    obtain ⟨ts, tx', hts, htx', rfl⟩ := lowerTotalExpr_binary hlow
    obtain ⟨t0, tx, ht0, htx, rfl⟩ := lowerTotalExpr_binary hts
    rw [lowerTotalExpr_intLit] at ht0; cases ht0
    obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some htx
    rw [lowerTotalExpr_var, ← envLookupT_congr hxx, hidx] at htx'; cases htx'
    refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_zeroIntLit env, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega)
      (by have := envLookupT_bound env x idx hidx; omega)
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ (.Var x) hx hF hd htx
      (halts_var_of_lookup hw)
    have h0_ok : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
    have hneg_ok : cIntegerOk sv (-ix) = true := by
      cases sv
      · rfl
      · exact cIntegerOk_neg (sv := .E) ix (hix_E rfl)
    have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
        some (.VCon (.Integer (-ix))) := by
      rw [eval_sub_ok h0_ok hix_ok, Int.zero_sub]
    have hevA : evalBuiltin .AddInteger [.VCon (.Integer ix), .VCon (.Integer (-ix))] =
        some (.VCon (.Integer 0)) := by
      rw [eval_add_ok hneg_ok hix_ok, Int.add_left_neg]
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .AddInteger)
          (.Apply (.Apply (.Builtin .SubtractInteger)
            (.Constant (.Integer 0, .AtomicType .TypeInteger))) (.Var (idx + 1))))
          (.Var (idx + 1))))
        (.ret π (.VCon (.Integer 0))) :=
      reaches_trans (reaches_of_steps 4 (bin_head .AddInteger π ρ _ _))
        (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 _)
          (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
            (reaches_trans (reaches_of_steps 1 (bin_final hev0))
              (reaches_trans (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl π ρ _ _))
                (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
                  (reaches_of_steps 1 (bin_final hevA)))))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

private theorem bin_halts_reaches {b : BuiltinFun} (hb : binaryInteger b) {π : Stack} {ρ : CekEnv}
    {t1 t2 : Term} {i1 i2 : Int} {r : CekValue}
    (h1 : Halts ρ t1 (.VCon (.Integer i1))) (h2 : Halts ρ t2 (.VCon (.Integer i2)))
    (hev : evalBuiltin b [.VCon (.Integer i2), .VCon (.Integer i1)] = some r) :
    Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) t1) t2)) (.ret π r) :=
  reaches_trans (reaches_of_steps 4 (bin_head b π ρ t1 t2))
    (reaches_trans (halts_on_stack h1 _)
      (reaches_trans (reaches_of_steps 2 (bin_mid hb π ρ t2 _))
        (reaches_trans (halts_on_stack h2 _)
          (reaches_of_steps 1 (bin_final hev)))))

/-- Rule 3: Distributive common-factor factoring for `AddInteger` and `SubtractInteger`
    across all 4 operand-order combinations of the two `MultiplyInteger` subterms. -/
theorem dist_mul_common_var_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {op : BuiltinFun} (hop : op = .AddInteger ∨ op = .SubtractInteger)
    {left right a b : Expr} {c c' : VarId}
    (hcc : (c == c') = true)
    (haAtom : isVarOrBoundedIntLit a = true) (hbAtom : isVarOrBoundedIntLit b = true)
    (ha : boundedIntVal 64 Γ a = true) (hb : boundedIntVal 64 Γ b = true)
    (hc : boundedIntVal 64 Γ (.Var c) = true)
    (hleft : left = intBinApp .MultiplyInteger a (.Var c) ∨
             left = intBinApp .MultiplyInteger (.Var c) a)
    (hright : right = intBinApp .MultiplyInteger b (.Var c') ∨
              right = intBinApp .MultiplyInteger (.Var c') b) :
    FactRel G PF Γ
      (.App (.App (.Builtin op) left) right)
      (intBinApp .MultiplyInteger (intBinApp op a b) (.Var c)) := by
  have hop_bin : binaryInteger op := by rcases hop with rfl | rfl <;> rfl
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tl, tr, htl, htr, rfl⟩ := lowerTotalExpr_binary hlow
  have ha_low : ∃ ta, lowerTotalExpr env a = some ta := by
    rcases hleft with rfl | rfl
    · obtain ⟨ta, _, hta, _, _⟩ := lowerTotalExpr_binary htl; exact ⟨ta, hta⟩
    · obtain ⟨_, ta, _, hta, _⟩ := lowerTotalExpr_binary htl; exact ⟨ta, hta⟩
  have hb_low : ∃ tb, lowerTotalExpr env b = some tb := by
    rcases hright with rfl | rfl
    · obtain ⟨tb, _, htb, _, _⟩ := lowerTotalExpr_binary htr; exact ⟨tb, htb⟩
    · obtain ⟨_, tb, _, htb, _⟩ := lowerTotalExpr_binary htr; exact ⟨tb, htb⟩
  have hc_low : ∃ idx, envLookupT env c = some idx ∧
      lowerTotalExpr env (.Var c) = some (.Var (idx + 1)) ∧
      lowerTotalExpr env (.Var c') = some (.Var (idx + 1)) := by
    rcases hleft with rfl | rfl
    · obtain ⟨_, tc, _, htc, _⟩ := lowerTotalExpr_binary htl
      obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some htc
      exact ⟨idx, hidx, by rw [lowerTotalExpr_var, hidx]; rfl,
        by rw [lowerTotalExpr_var, ← envLookupT_congr hcc, hidx]; rfl⟩
    · obtain ⟨tc, _, htc, _, _⟩ := lowerTotalExpr_binary htl
      obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some htc
      exact ⟨idx, hidx, by rw [lowerTotalExpr_var, hidx]; rfl,
        by rw [lowerTotalExpr_var, ← envLookupT_congr hcc, hidx]; rfl⟩
  obtain ⟨ta, hta⟩ := ha_low
  obtain ⟨tb, htb⟩ := hb_low
  obtain ⟨idx, hidx, htc, htc'⟩ := hc_low
  refine ⟨.Apply (.Apply (.Builtin .MultiplyInteger) (.Apply (.Apply (.Builtin op) ta) tb))
      (.Var (idx + 1)),
    by simp [lowerTotalExpr_intBinApp, hta, htb, htc], ?_⟩
  intro ρ π henv hlen hπ hF
  have hF' := hF.mono PF_produces
  obtain ⟨ia, hva, hia_ok, hia_E⟩ := isVarOrBoundedIntLit_bounded_halts haAtom ha hF' hd henv hlen hta
  obtain ⟨ib, hvb, hib_ok, hib_E⟩ := isVarOrBoundedIntLit_bounded_halts hbAtom hb hF' hd henv hlen htb
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega)
    (by have := envLookupT_bound env c idx hidx; omega)
  have hvc := halts_var_of_lookup hw
  obtain ⟨ic, rfl, hic_ok, hic_E⟩ := boundedIntVal_sound PF_produces 64 Γ (.Var c) hc hF hd htc hvc
  have hmul_ac_ok : cIntegerOk sv (ia * ic) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_mul (sv := .E) (hia_E rfl) (hic_E rfl)
  have hmul_bc_ok : cIntegerOk sv (ib * ic) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_mul (sv := .E) (hib_E rfl) (hic_E rfl)
  have hleft_reaches : ∀ π', Reaches (.compute π' ρ tl) (.ret π' (.VCon (.Integer (ia * ic)))) := by
    intro π'
    rcases hleft with rfl | rfl
    · obtain ⟨ta', tc', hta', htc'', rfl⟩ := lowerTotalExpr_binary htl
      rw [hta] at hta'; cases hta'
      rw [htc] at htc''; cases htc''
      exact bin_halts_reaches (b := .MultiplyInteger) rfl hva hvc (eval_mul_ok hia_ok hic_ok)
    · obtain ⟨tc', ta', htc'', hta', rfl⟩ := lowerTotalExpr_binary htl
      rw [hta] at hta'; cases hta'
      rw [htc] at htc''; cases htc''
      have hev := eval_mul_ok hic_ok hia_ok
      rw [Int.mul_comm] at hev
      exact bin_halts_reaches (b := .MultiplyInteger) rfl hvc hva hev
  have hright_reaches : ∀ π', Reaches (.compute π' ρ tr) (.ret π' (.VCon (.Integer (ib * ic)))) := by
    intro π'
    rcases hright with rfl | rfl
    · obtain ⟨tb', tc', htb', htc'', rfl⟩ := lowerTotalExpr_binary htr
      rw [htb] at htb'; cases htb'
      rw [htc'] at htc''; cases htc''
      exact bin_halts_reaches (b := .MultiplyInteger) rfl hvb hvc (eval_mul_ok hib_ok hic_ok)
    · obtain ⟨tc', tb', htc'', htb', rfl⟩ := lowerTotalExpr_binary htr
      rw [htb] at htb'; cases htb'
      rw [htc'] at htc''; cases htc''
      have hev := eval_mul_ok hic_ok hib_ok
      rw [Int.mul_comm] at hev
      exact bin_halts_reaches (b := .MultiplyInteger) rfl hvc hvb hev
  rcases hop with rfl | rfl
  · have hsum_ab_ok : cIntegerOk sv (ia + ib) = true := by
      cases sv
      · rfl
      · exact cIntegerOk_add (sv := .E) (hia_E rfl) (hib_E rfl)
    have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .AddInteger) tl) tr))
        (.ret π (.VCon (.Integer (ia * ic + ib * ic)))) :=
      reaches_trans (reaches_of_steps 4 (bin_head .AddInteger π ρ tl tr))
        (reaches_trans (hleft_reaches _)
          (reaches_trans (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl π ρ tr _))
            (reaches_trans (hright_reaches _)
              (reaches_of_steps 1 (bin_final (eval_add_ok hmul_ac_ok hmul_bc_ok))))))
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ic), .VCon (.Integer (ia + ib))] =
        some (.VCon (.Integer (ia * ic + ib * ic))) := by
      rw [eval_mul_ok hsum_ab_ok hic_ok, Int.add_mul]
    have htgt : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .MultiplyInteger)
        (.Apply (.Apply (.Builtin .AddInteger) ta) tb)) (.Var (idx + 1))))
        (.ret π (.VCon (.Integer (ia * ic + ib * ic)))) :=
      reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger π ρ _ _))
        (reaches_trans (bin_halts_reaches (b := .AddInteger) rfl hva hvb (eval_add_ok hia_ok hib_ok))
          (reaches_trans (reaches_of_steps 2 (bin_mid (b := .MultiplyInteger) rfl π ρ _ _))
            (reaches_trans (halts_on_stack hvc _)
              (reaches_of_steps 1 (bin_final hevM)))))
    exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
  · have hsub_ab_ok : cIntegerOk sv (ia - ib) = true := by
      cases sv
      · rfl
      · exact cIntegerOk_sub (sv := .E) (hia_E rfl) (hib_E rfl)
    have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger) tl) tr))
        (.ret π (.VCon (.Integer (ia * ic - ib * ic)))) :=
      reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ tl tr))
        (reaches_trans (hleft_reaches _)
          (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ tr _))
            (reaches_trans (hright_reaches _)
              (reaches_of_steps 1 (bin_final (eval_sub_ok hmul_ac_ok hmul_bc_ok))))))
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ic), .VCon (.Integer (ia - ib))] =
        some (.VCon (.Integer (ia * ic - ib * ic))) := by
      rw [eval_mul_ok hsub_ab_ok hic_ok, Int.sub_mul]
    have htgt : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .MultiplyInteger)
        (.Apply (.Apply (.Builtin .SubtractInteger) ta) tb)) (.Var (idx + 1))))
        (.ret π (.VCon (.Integer (ia * ic - ib * ic)))) :=
      reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger π ρ _ _))
        (reaches_trans (bin_halts_reaches (b := .SubtractInteger) rfl hva hvb (eval_sub_ok hia_ok hib_ok))
          (reaches_trans (reaches_of_steps 2 (bin_mid (b := .MultiplyInteger) rfl π ρ _ _))
            (reaches_trans (halts_on_stack hvc _)
              (reaches_of_steps 1 (bin_final hevM)))))
    exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-- Rule 4a: `ModInteger (AddInteger x k1) k2` and `ModInteger (AddInteger k1 x) k2` ⟶ `ModInteger x k2`. -/
theorem mod_add_shift_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} {k1 k2 : Int} (swapInner : Bool)
    (hx : boundedIntVal 64 Γ x = true)
    (hk1 : k1.natAbs < 2 ^ 64) (hk2_ne : k2 ≠ 0) (hk2 : k2.natAbs < 2 ^ 64)
    (hdvd : k1 % k2 = 0) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ModInteger)
        (if swapInner then intBinApp .AddInteger (intLit k1) x
         else intBinApp .AddInteger x (intLit k1))) (intLit k2))
      (intBinApp .ModInteger x (intLit k2)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, tk2, htinner, htk2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk2; cases htk2
  cases swapInner
  · simp only [Bool.false_eq_true, ↓reduceIte] at htinner
    obtain ⟨tx, tk1, htx, htk1, rfl⟩ := lowerTotalExpr_binary htinner
    rw [lowerTotalExpr_intLit] at htk1; cases htk1
    refine ⟨.Apply (.Apply (.Builtin .ModInteger) tx) (.Constant (.Integer k2, .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hl_head : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger)
          (.Apply (.Apply (.Builtin .AddInteger) tx) (.Constant (.Integer k1, .AtomicType .TypeInteger))))
          (.Constant (.Integer k2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .AddInteger [] (expectedArgs .AddInteger)) ::
          .arg (.Constant (.Integer k1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head .ModInteger π ρ _ _))
        (reaches_of_steps 4 (bin_head .AddInteger _ ρ tx _))
    have hr_head : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger) tx)
          (.Constant (.Integer k2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_of_steps 4 (bin_head .ModInteger π ρ tx _)
    refine obsRefines_of_reaches hl_head hr_head ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    obtain ⟨r, hev1, hev2, hev3⟩ := eval_mod_add_ok hix_ok hix_E hk1 hk2_ne hk2 hdvd false
    simp only [Bool.false_eq_true, ↓reduceIte] at hev1
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish (b := .AddInteger) rfl hev1)
        (right_literal_finish (b := .ModInteger) rfl hev2))
      (right_literal_finish (b := .ModInteger) rfl hev3)
      (obsRefines_refl _)
  · simp only [↓reduceIte] at htinner
    obtain ⟨tk1, tx, htk1, htx, rfl⟩ := lowerTotalExpr_binary htinner
    rw [lowerTotalExpr_intLit] at htk1; cases htk1
    refine ⟨.Apply (.Apply (.Builtin .ModInteger) tx) (.Constant (.Integer k2, .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hl_head : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger)
          (.Apply (.Apply (.Builtin .AddInteger) (.Constant (.Integer k1, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer k2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .AddInteger [.VCon (.Integer k1)] (.one .argV)) ::
          .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head .ModInteger π ρ _ _))
        (left_literal_reaches (b := .AddInteger) rfl _ ρ k1 tx)
    have hr_head : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger) tx)
          (.Constant (.Integer k2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_of_steps 4 (bin_head .ModInteger π ρ tx _)
    refine obsRefines_of_reaches hl_head hr_head ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    obtain ⟨r, hev1, hev2, hev3⟩ := eval_mod_add_ok hix_ok hix_E hk1 hk2_ne hk2 hdvd true
    simp only [↓reduceIte] at hev1
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hev1))
        (right_literal_finish (b := .ModInteger) rfl hev2))
      (right_literal_finish (b := .ModInteger) rfl hev3)
      (obsRefines_refl _)

/-- Rule 4b: `ModInteger (SubtractInteger x k1) k2` ⟶ `ModInteger x k2`. -/
theorem mod_sub_shift_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} {k1 k2 : Int} (hx : boundedIntVal 64 Γ x = true)
    (hk1 : k1.natAbs < 2 ^ 64) (hk2_ne : k2 ≠ 0) (hk2 : k2.natAbs < 2 ^ 64)
    (hdvd : k1 % k2 = 0) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ModInteger) (intBinApp .SubtractInteger x (intLit k1))) (intLit k2))
      (intBinApp .ModInteger x (intLit k2)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, tk2, htinner, htk2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk2; cases htk2
  obtain ⟨tx, tk1, htx, htk1, rfl⟩ := lowerTotalExpr_binary htinner
  rw [lowerTotalExpr_intLit] at htk1; cases htk1
  refine ⟨.Apply (.Apply (.Builtin .ModInteger) tx) (.Constant (.Integer k2, .AtomicType .TypeInteger)),
    by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
  intro ρ π henv hlen hπ hF
  have hl_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger)
        (.Apply (.Apply (.Builtin .SubtractInteger) tx) (.Constant (.Integer k1, .AtomicType .TypeInteger))))
        (.Constant (.Integer k2, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin .SubtractInteger [] (expectedArgs .SubtractInteger)) ::
        .arg (.Constant (.Integer k1, .AtomicType .TypeInteger)) ρ ::
        .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
        .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 4 (bin_head .ModInteger π ρ _ _))
      (reaches_of_steps 4 (bin_head .SubtractInteger _ ρ tx _))
  have hr_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger) tx)
        (.Constant (.Integer k2, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
        .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
    reaches_of_steps 4 (bin_head .ModInteger π ρ tx _)
  refine obsRefines_of_reaches hl_head hr_head ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
  obtain ⟨r, hev1, hev2, hev3⟩ := eval_mod_sub_ok hix_ok hix_E hk1 hk2_ne hk2 hdvd
  exact obsRefines_of_reaches
    (reaches_trans (right_literal_finish (b := .SubtractInteger) rfl hev1)
      (right_literal_finish (b := .ModInteger) rfl hev2))
    (right_literal_finish (b := .ModInteger) rfl hev3)
    (obsRefines_refl _)

/-- Rule 5: `ModInteger (MultiplyInteger x k1) k2` / `RemainderInteger (MultiplyInteger x k1) k2`
    (and symmetric in `MultiplyInteger`) ⟶ `0` when `totalWithFacts 64 Γ x`. -/
theorem mod_rem_mul_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} (hb : b = .ModInteger ∨ b = .RemainderInteger)
    {x : Expr} {k1 k2 : Int} (swapInner : Bool)
    (hx : boundedIntVal 64 Γ x = true) (htot : totalWithFacts 64 Γ x = true)
    (hk1 : k1.natAbs < 2 ^ 64) (_hk2_ne : k2 ≠ 0) (_hk2 : k2.natAbs < 2 ^ 64)
    (heval : ∀ ix : Int, cIntegerOk sv ix = true → (sv = .E → ix.natAbs < 2 ^ 64) →
      evalBuiltin b [.VCon (.Integer k2), .VCon (.Integer (ix * k1))] = some (.VCon (.Integer 0))) :
    FactRel G PF Γ
      (.App (.App (.Builtin b)
        (if swapInner then intBinApp .MultiplyInteger (intLit k1) x
         else intBinApp .MultiplyInteger x (intLit k1))) (intLit k2))
      zeroIntLit := by
  have hb_bin : binaryInteger b := by rcases hb with rfl | rfl <;> rfl
  have hk1_ok : cIntegerOk sv k1 = true := cIntegerOk_of_natAbs_lt sv k1 hk1
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, tk2, htinner, htk2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk2; cases htk2
  refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_zeroIntLit env, ?_⟩
  intro ρ π henv hlen hπ hF
  cases swapInner
  · simp only [Bool.false_eq_true, ↓reduceIte] at htinner hfresh
    simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
    have hfx : freshIn env x = true := hfresh.1.2.1.2
    obtain ⟨tx, tk1, htx, htk1, rfl⟩ := lowerTotalExpr_binary htinner
    rw [lowerTotalExpr_intLit] at htk1; cases htk1
    obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ x htot hF hd hfx
      (wellSized_of_wellFormed henv) htx
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM := eval_mul_ok hix_ok hk1_ok
    have hevB := heval ix hix_ok hix_E
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b)
          (.Apply (.Apply (.Builtin .MultiplyInteger) tx) (.Constant (.Integer k1, .AtomicType .TypeInteger))))
          (.Constant (.Integer k2, .AtomicType .TypeInteger))))
        (.ret π (.VCon (.Integer 0))) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
        (reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ tx _))
          (reaches_trans (halts_on_stack hv _)
            (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
              (right_literal_finish hb_bin hevB))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · simp only [↓reduceIte] at htinner hfresh
    simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
    have hfx : freshIn env x = true := hfresh.1.2.2
    obtain ⟨tk1, tx, htk1, htx, rfl⟩ := lowerTotalExpr_binary htinner
    rw [lowerTotalExpr_intLit] at htk1; cases htk1
    obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ x htot hF hd hfx
      (wellSized_of_wellFormed henv) htx
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ix), .VCon (.Integer k1)] =
        some (.VCon (.Integer (ix * k1))) := by
      rw [eval_mul_ok hk1_ok hix_ok, Int.mul_comm]
    have hevB := heval ix hix_ok hix_E
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b)
          (.Apply (.Apply (.Builtin .MultiplyInteger) (.Constant (.Integer k1, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer k2, .AtomicType .TypeInteger))))
        (.ret π (.VCon (.Integer 0))) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
        (reaches_trans (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k1 tx)
          (reaches_trans (halts_on_stack hv _)
            (reaches_trans (reaches_of_steps 1 (bin_final hevM))
              (right_literal_finish hb_bin hevB))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 6: `DivideInteger (MultiplyInteger x k) k` / `QuotientInteger (MultiplyInteger x k) k`
    (and symmetric in `MultiplyInteger`) ⟶ `x` (preserving arbitrary `x` error/divergence/traces). -/
theorem div_quot_mul_cancel_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} (hb : b = .DivideInteger ∨ b = .QuotientInteger)
    {x : Expr} {k : Int} (swapInner : Bool)
    (hx : boundedIntVal 64 Γ x = true)
    (hk_ne : k ≠ 0) (hk : k.natAbs < 2 ^ 64) :
    FactRel G PF Γ
      (.App (.App (.Builtin b)
        (if swapInner then intBinApp .MultiplyInteger (intLit k) x
         else intBinApp .MultiplyInteger x (intLit k))) (intLit k))
      x := by
  have hb_bin : binaryInteger b := by rcases hb with rfl | rfl <;> rfl
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  intro env t hG hd hfresh hkB hsc hlow
  obtain ⟨tinner, tk2, htinner, htk2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk2; cases htk2
  cases swapInner
  · simp only [Bool.false_eq_true, ↓reduceIte] at htinner
    obtain ⟨tx, tk1, htx, htk1, rfl⟩ := lowerTotalExpr_binary htinner
    rw [lowerTotalExpr_intLit] at htk1; cases htk1
    refine ⟨tx, htx, ?_⟩
    intro ρ π henv hlen hπ hF
    have hl_head : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b)
          (.Apply (.Apply (.Builtin .MultiplyInteger) tx) (.Constant (.Integer k, .AtomicType .TypeInteger))))
          (.Constant (.Integer k, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .MultiplyInteger [] (expectedArgs .MultiplyInteger)) ::
          .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
        (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ tx _))
    refine obsRefines_of_reaches hl_head (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM := eval_mul_ok hix_ok hk_ok
    have hevB : evalBuiltin b [.VCon (.Integer k), .VCon (.Integer (ix * k))] =
        some (.VCon (.Integer ix)) := by
      rcases hb with rfl | rfl
      · exact eval_div_mul_cancel_ok hix_E hk_ne hk
      · exact eval_quot_mul_cancel_ok hix_E hk_ne hk
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
        (right_literal_finish hb_bin hevB))
      (reaches_refl _) (obsRefines_refl _)
  · simp only [↓reduceIte] at htinner
    obtain ⟨tk1, tx, htk1, htx, rfl⟩ := lowerTotalExpr_binary htinner
    rw [lowerTotalExpr_intLit] at htk1; cases htk1
    refine ⟨tx, htx, ?_⟩
    intro ρ π henv hlen hπ hF
    have hl_head : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b)
          (.Apply (.Apply (.Builtin .MultiplyInteger) (.Constant (.Integer k, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer k, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .MultiplyInteger [.VCon (.Integer k)] (.one .argV)) ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
        (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k tx)
    refine obsRefines_of_reaches hl_head (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ix), .VCon (.Integer k)] =
        some (.VCon (.Integer (ix * k))) := by
      rw [eval_mul_ok hk_ok hix_ok, Int.mul_comm]
    have hevB : evalBuiltin b [.VCon (.Integer k), .VCon (.Integer (ix * k))] =
        some (.VCon (.Integer ix)) := by
      rcases hb with rfl | rfl
      · exact eval_div_mul_cancel_ok hix_E hk_ne hk
      · exact eval_quot_mul_cancel_ok hix_E hk_ne hk
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hevM))
        (right_literal_finish hb_bin hevB))
      (reaches_refl _) (obsRefines_refl _)

/-- Rule 7a: `LessThanInteger (ModInteger x k) c` ⟶ `res` (for `c = 0, res = false` or `c = k, res = true`). -/
theorem mod_lt_const_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} {k c : Int} {res : Bool}
    (hk_pos : 0 < k) (hk_lt : k < ((2 ^ 64 : Nat) : Int))
    (hc_abs : c.natAbs < 2 ^ 64)
    (hx : boundedIntVal 64 Γ x = true) (htot : totalWithFacts 64 Γ x = true)
    (hcmp : ∀ m : Int, 0 ≤ m → m < k → decide (m < c) = res) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanInteger) (intBinApp .ModInteger x (intLit k))) (intLit c))
      (boolLitExpr res) := by
  have hk_abs : k.natAbs < 2 ^ 64 := by omega
  have hc_ok : cIntegerOk sv c = true := cIntegerOk_of_natAbs_lt sv c hc_abs
  intro env t hG hd hfresh hkB hsc hlow
  simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
  have hfx : freshIn env x = true := hfresh.1.2.1.2
  obtain ⟨tm, tc, htm, htc, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc; cases htc
  obtain ⟨tx, tk, htx, htk, rfl⟩ := lowerTotalExpr_binary htm
  rw [lowerTotalExpr_intLit] at htk; cases htk
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ x htot hF hd hfx
    (wellSized_of_wellFormed henv) htx
  obtain ⟨ix, rfl, hix_ok, _⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
  obtain ⟨m, hevM, hm_ge, hm_lt, hm_ok⟩ := eval_mod_pos_bounds_ok hix_ok hk_pos hk_abs
  have hevC : evalBuiltin .LessThanInteger [.VCon (.Integer c), .VCon (.Integer m)] =
      some (.VCon (.Bool res)) := by
    have h := eval_cmp_ok (b := .LessThanInteger) rfl hm_ok hc_ok
    simpa [evalCmpBool, hcmp m hm_ge hm_lt] using h
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanInteger)
        (.Apply (.Apply (.Builtin .ModInteger) tx) (.Constant (.Integer k, .AtomicType .TypeInteger))))
        (.Constant (.Integer c, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Bool res))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .LessThanInteger π ρ _ _))
      (reaches_trans (reaches_of_steps 4 (bin_head .ModInteger _ ρ tx _))
        (reaches_trans (halts_on_stack hv _)
          (reaches_trans (right_literal_finish (b := .ModInteger) rfl hevM)
            (right_literal_finish (b := .LessThanInteger) rfl hevC))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 7b: `LessThanEqualsInteger c (ModInteger x k)` ⟶ `res` (for `c = 0, res = true` or `c = k, res = false`). -/
theorem const_le_mod_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} {k c : Int} {res : Bool}
    (hk_pos : 0 < k) (hk_lt : k < ((2 ^ 64 : Nat) : Int))
    (hc_abs : c.natAbs < 2 ^ 64)
    (hx : boundedIntVal 64 Γ x = true) (htot : totalWithFacts 64 Γ x = true)
    (hcmp : ∀ m : Int, 0 ≤ m → m < k → decide (c ≤ m) = res) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanEqualsInteger) (intLit c)) (intBinApp .ModInteger x (intLit k)))
      (boolLitExpr res) := by
  have hk_abs : k.natAbs < 2 ^ 64 := by omega
  have hc_ok : cIntegerOk sv c = true := cIntegerOk_of_natAbs_lt sv c hc_abs
  intro env t hG hd hfresh hkB hsc hlow
  simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
  have hfx : freshIn env x = true := hfresh.2.1.2
  obtain ⟨tc, tm, htc, htm, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc; cases htc
  obtain ⟨tx, tk, htx, htk, rfl⟩ := lowerTotalExpr_binary htm
  rw [lowerTotalExpr_intLit] at htk; cases htk
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ x htot hF hd hfx
    (wellSized_of_wellFormed henv) htx
  obtain ⟨ix, rfl, hix_ok, _⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
  obtain ⟨m, hevM, hm_ge, hm_lt, hm_ok⟩ := eval_mod_pos_bounds_ok hix_ok hk_pos hk_abs
  have hevC : evalBuiltin .LessThanEqualsInteger [.VCon (.Integer m), .VCon (.Integer c)] =
      some (.VCon (.Bool res)) := by
    have h := eval_cmp_ok (b := .LessThanEqualsInteger) rfl hc_ok hm_ok
    simpa [evalCmpBool, hcmp m hm_ge hm_lt] using h
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanEqualsInteger)
        (.Constant (.Integer c, .AtomicType .TypeInteger)))
        (.Apply (.Apply (.Builtin .ModInteger) tx) (.Constant (.Integer k, .AtomicType .TypeInteger)))))
      (.ret π (.VCon (.Bool res))) :=
    reaches_trans (left_literal_reaches (b := .LessThanEqualsInteger) rfl π ρ c _)
      (reaches_trans (reaches_of_steps 4 (bin_head .ModInteger _ ρ tx _))
        (reaches_trans (halts_on_stack hv _)
          (reaches_trans (right_literal_finish (b := .ModInteger) rfl hevM)
            (reaches_of_steps 1 (bin_final hevC)))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Freshness preservation -/

omit sv in
theorem boolLitExpr_fresh (avoid : List VarId) (b : Bool) :
    freshIn avoid (boolLitExpr b) = true := by
  simp [boolLitExpr, freshIn]

omit sv in
theorem intModDivSignRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (intModDivSignRewrite Γ e) = true := by
  unfold intModDivSignRewrite
  split
  · rename_i builtin left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    have hzero : freshIn avoid zeroIntLit = true := by simp [zeroIntLit, freshIn]
    have horig : freshIn avoid (.App (.App (.Builtin builtin) left) right) = true := by
      simp [freshIn, hfl, hfr]
    cases builtin <;> dsimp only
    all_goals try exact horig
    · -- AddInteger
      cases left with
      | App f1 a1 =>
        cases f1 with
        | App f2 z =>
          cases f2 with
          | Builtin b2 =>
            cases b2 with
            | SubtractInteger =>
              cases a1 with
              | Var x =>
                cases right with
                | Var x' =>
                  dsimp only
                  split
                  · exact hzero
                  · exact horig
                | _ => exact horig
              | _ => exact horig
            | MultiplyInteger =>
              cases hm : matchMulCommonVar Γ (.App (.App (.Builtin .MultiplyInteger) z) a1) right with
              | none => dsimp only; exact horig
              | some p =>
                obtain ⟨a, b, c⟩ := p
                obtain ⟨_, _, _, _, _, hL, ⟨c', _, hR⟩⟩ := matchMulCommonVar_some hm
                have hfa : freshIn avoid a = true := by
                  rcases hL with hL | hL <;> rw [hL] at hfl <;>
                    simp only [intBinApp, freshIn, Bool.and_eq_true] at hfl
                  · exact hfl.1.2
                  · exact hfl.2
                have hfb : freshIn avoid b = true := by
                  rcases hR with hR | hR <;> rw [hR] at hfr <;>
                    simp only [intBinApp, freshIn, Bool.and_eq_true] at hfr
                  · exact hfr.1.2
                  · exact hfr.2
                have hfc : freshIn avoid (.Var c) = true := by simp [freshIn]
                dsimp only
                simp [intBinApp, freshIn, hfa, hfb, hfc]
            | _ => exact horig
          | _ => exact horig
        | _ => exact horig
      | Var x' =>
        cases right with
        | App f1 a1 =>
          cases f1 with
          | App f2 z =>
            cases f2 with
            | Builtin b2 =>
              cases b2 with
              | SubtractInteger =>
                cases a1 with
                | Var x =>
                  dsimp only
                  split
                  · exact hzero
                  · exact horig
                | _ => exact horig
              | _ => exact horig
            | _ => exact horig
          | _ => exact horig
        | _ => exact horig
      | _ => exact horig
    · -- SubtractInteger
      cases left with
      | App f1 y =>
        cases f1 with
        | App f2 xExpr =>
          cases f2 with
          | Builtin b2 =>
            cases b2 with
            | SubtractInteger =>
              cases xExpr with
              | Var x =>
                cases right with
                | Var x' =>
                  dsimp only
                  split
                  · simp only [freshIn, Bool.and_eq_true] at hfl
                    simp [intBinApp, zeroIntLit, freshIn, hfl.2]
                  · exact horig
                | _ => exact horig
              | _ => exact horig
            | MultiplyInteger =>
              cases hm : matchMulCommonVar Γ (.App (.App (.Builtin .MultiplyInteger) xExpr) y) right with
              | none => dsimp only; exact horig
              | some p =>
                obtain ⟨a, b, c⟩ := p
                obtain ⟨_, _, _, _, _, hL, ⟨c', _, hR⟩⟩ := matchMulCommonVar_some hm
                have hfa : freshIn avoid a = true := by
                  rcases hL with hL | hL <;> rw [hL] at hfl <;>
                    simp only [intBinApp, freshIn, Bool.and_eq_true] at hfl
                  · exact hfl.1.2
                  · exact hfl.2
                have hfb : freshIn avoid b = true := by
                  rcases hR with hR | hR <;> rw [hR] at hfr <;>
                    simp only [intBinApp, freshIn, Bool.and_eq_true] at hfr
                  · exact hfr.1.2
                  · exact hfr.2
                have hfc : freshIn avoid (.Var c) = true := by simp [freshIn]
                dsimp only
                simp [intBinApp, freshIn, hfa, hfb, hfc]
            | _ => exact horig
          | _ => exact horig
        | _ => exact horig
      | _ => exact horig
    · -- DivideInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact horig
      | some k' =>
        dsimp only
        cases hm : matchMulBoundedLit Γ (fun k => k == k') left with
        | none => dsimp only; exact horig
        | some x =>
          dsimp only
          obtain ⟨_, k, _, _, hform⟩ := matchMulBoundedLit_some hm
          rcases hform with rfl | rfl <;>
            simp only [intBinApp, freshIn, Bool.and_eq_true] at hfl
          · exact hfl.1.2
          · exact hfl.2
    · -- QuotientInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact horig
      | some k' =>
        dsimp only
        cases hm : matchMulBoundedLit Γ (fun k => k == k') left with
        | none => dsimp only; exact horig
        | some x =>
          dsimp only
          obtain ⟨_, k, _, _, hform⟩ := matchMulBoundedLit_some hm
          rcases hform with rfl | rfl <;>
            simp only [intBinApp, freshIn, Bool.and_eq_true] at hfl
          · exact hfl.1.2
          · exact hfl.2
    · -- RemainderInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact horig
      | some k2 =>
        dsimp only
        cases hm : matchMulBoundedLit Γ (fun k1 => k1.tmod k2 == 0) left with
        | none => dsimp only; exact horig
        | some x =>
          dsimp only
          split
          · exact hzero
          · exact horig
    · -- ModInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact horig
      | some k2 =>
        dsimp only
        cases hm : matchModShift Γ left k2 with
        | some x =>
          dsimp only
          obtain ⟨_, k1, _, _, hform⟩ := matchModShift_some hm
          have hfx : freshIn avoid x = true := by
            rcases hform with rfl | rfl | rfl <;>
              simp only [intBinApp, freshIn, Bool.and_eq_true] at hfl
            · exact hfl.1.2
            · exact hfl.2
            · exact hfl.1.2
          simp [intBinApp, freshIn, hfx, hfr]
        | none =>
          dsimp only
          cases hm2 : matchMulBoundedLit Γ (fun k1 => k1 % k2 == 0) left with
          | none => dsimp only; exact horig
          | some x =>
            dsimp only
            split
            · exact hzero
            · exact horig
    · -- LessThanInteger
      cases hm : matchPosModTotal Γ left with
      | none => dsimp only; exact horig
      | some p =>
        dsimp only
        split
        · exact boolLitExpr_fresh _ _
        · cases hr : asBoundedIntLit right with
          | none => dsimp only; exact horig
          | some k' =>
            dsimp only
            split
            · exact boolLitExpr_fresh _ _
            · exact horig
    · -- LessThanEqualsInteger
      cases hm : matchPosModTotal Γ right with
      | none => dsimp only; exact horig
      | some p =>
        dsimp only
        split
        · exact boolLitExpr_fresh _ _
        · cases hl : asBoundedIntLit left with
          | none => dsimp only; exact horig
          | some k' =>
            dsimp only
            split
            · exact boolLitExpr_fresh _ _
            · exact horig
  · exact hf

omit sv in
mutual
  theorem intModDivSignWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (intModDivSignWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [intModDivSignWalk]
      exact intModDivSignBindings_fresh body
        (fun Γ' avoid' hf' => intModDivSignWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => intModDivSignWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [intModDivSignWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intModDivSignWalk_fresh b (envCleared x Γ) (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [intModDivSignWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intModDivSignWalk_fresh b (envCleared x Γ) (x :: avoid) hf.2⟩
    | .App f a =>
      rw [intModDivSignWalk]
      apply intModDivSignRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨intModDivSignWalk_fresh f Γ avoid hf.1, intModDivSignWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [intModDivSignWalk]
      simp only [freshIn] at hf ⊢
      exact intModDivSignWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [intModDivSignWalk]
      simp only [freshIn] at hf ⊢
      exact intModDivSignWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [intModDivSignWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intModDivSignWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [intModDivSignWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨intModDivSignWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intModDivSignWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error => rw [intModDivSignWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem intModDivSignBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (intModDivSignWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (intModDivSignWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (intModDivSignBindings Γ bindings).1
            (intModDivSignWalk (intModDivSignBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [intModDivSignBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [intModDivSignBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        intModDivSignBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, intModDivSignWalk Γ r) :: envCleared x Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

/-! ## `FactRel` soundness of `intModDivSignRewrite` and `intModDivSignWalk` -/

theorem intModDivSignRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (intModDivSignRewrite Γ e) := by
  unfold intModDivSignRewrite
  split
  · rename_i builtin left right
    cases builtin
    all_goals try exact FactRel.refl _ _ _ _
    all_goals dsimp only
    · -- AddInteger
      cases left with
      | App f1 a1 =>
        cases f1 with
        | App f2 z =>
          cases f2 with
          | Builtin b2 =>
            cases b2 with
            | SubtractInteger =>
              cases a1 with
              | Var x =>
                cases right with
                | Var x' =>
                  dsimp only
                  split
                  · rename_i hcond
                    simp only [Bool.and_eq_true] at hcond
                    rw [isIntegerLiteral_eq hcond.1.1]
                    exact add_neg_var_zero_factRel true hcond.1.2 hcond.2
                  · exact FactRel.refl _ _ _ _
                | _ => exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ =>
              cases hm : matchMulCommonVar Γ (.App (.App (.Builtin _) z) a1) right with
              | none => exact FactRel.refl _ _ _ _
              | some p =>
                obtain ⟨a, b, c⟩ := p
                obtain ⟨haAtom, hbAtom, hba, hbb, hbc, hL, ⟨c', hcc, hR⟩⟩ :=
                  matchMulCommonVar_some hm
                exact dist_mul_common_var_factRel (.inl rfl) hcc haAtom hbAtom hba hbb hbc hL hR
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | Var x' =>
        cases right with
        | App f1 a1 =>
          cases f1 with
          | App f2 z =>
            cases f2 with
            | Builtin b2 =>
              cases b2 with
              | SubtractInteger =>
                cases a1 with
                | Var x =>
                  dsimp only
                  split
                  · rename_i hcond
                    simp only [Bool.and_eq_true] at hcond
                    rw [isIntegerLiteral_eq hcond.1.1]
                    exact add_neg_var_zero_factRel false hcond.1.2 hcond.2
                  · exact FactRel.refl _ _ _ _
                | _ => exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | _ => exact FactRel.refl _ _ _ _
    · -- SubtractInteger
      cases left with
      | App f1 y =>
        cases f1 with
        | App f2 xExpr =>
          cases f2 with
          | Builtin b2 =>
            cases b2 with
            | SubtractInteger =>
              cases xExpr with
              | Var x =>
                cases right with
                | Var x' =>
                  dsimp only
                  split
                  · rename_i hcond
                    simp only [Bool.and_eq_true] at hcond
                    exact sub_sub_var_cancel_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
                  · exact FactRel.refl _ _ _ _
                | _ => exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ =>
              cases hm : matchMulCommonVar Γ (.App (.App (.Builtin _) xExpr) y) right with
              | none => exact FactRel.refl _ _ _ _
              | some p =>
                obtain ⟨a, b, c⟩ := p
                obtain ⟨haAtom, hbAtom, hba, hbb, hbc, hL, ⟨c', hcc, hR⟩⟩ :=
                  matchMulCommonVar_some hm
                exact dist_mul_common_var_factRel (.inr rfl) hcc haAtom hbAtom hba hbb hbc hL hR
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | _ => exact FactRel.refl _ _ _ _
    · -- DivideInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some k' =>
        dsimp only
        cases hm : matchMulBoundedLit Γ (fun k => k == k') left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some x =>
          dsimp only
          obtain ⟨hr_eq, hk'_ne, hk'_abs⟩ := asNonZeroBoundedIntLit_eq hr
          obtain ⟨hx, k, hk_abs, hkeq, hform⟩ := matchMulBoundedLit_some hm
          have heq : k = k' := by simpa using hkeq
          subst heq
          rw [hr_eq]
          rcases hform with rfl | rfl
          · simpa using div_quot_mul_cancel_factRel (G := G) (.inl rfl) false hx hk'_ne hk'_abs
          · simpa using div_quot_mul_cancel_factRel (G := G) (.inl rfl) true hx hk'_ne hk'_abs
    · -- QuotientInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some k' =>
        dsimp only
        cases hm : matchMulBoundedLit Γ (fun k => k == k') left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some x =>
          dsimp only
          obtain ⟨hr_eq, hk'_ne, hk'_abs⟩ := asNonZeroBoundedIntLit_eq hr
          obtain ⟨hx, k, hk_abs, hkeq, hform⟩ := matchMulBoundedLit_some hm
          have heq : k = k' := by simpa using hkeq
          subst heq
          rw [hr_eq]
          rcases hform with rfl | rfl
          · simpa using div_quot_mul_cancel_factRel (G := G) (.inr rfl) false hx hk'_ne hk'_abs
          · simpa using div_quot_mul_cancel_factRel (G := G) (.inr rfl) true hx hk'_ne hk'_abs
    · -- RemainderInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some k2 =>
        dsimp only
        cases hm : matchMulBoundedLit Γ (fun k1 => k1.tmod k2 == 0) left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some x =>
          dsimp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hr_eq, hk2_ne, hk2_abs⟩ := asNonZeroBoundedIntLit_eq hr
            obtain ⟨hx, k1, hk1_abs, hdvd, hform⟩ := matchMulBoundedLit_some hm
            have hdvd' : k1.tmod k2 = 0 := by simpa using hdvd
            rw [hr_eq]
            rcases hform with rfl | rfl
            · simpa using mod_rem_mul_zero_factRel (G := G) (.inr rfl) false hx hcond.1 hk1_abs hk2_ne hk2_abs
                (fun ix _ hixE => eval_rem_mul_zero_ok hixE hk1_abs hk2_ne hk2_abs hdvd')
            · simpa using mod_rem_mul_zero_factRel (G := G) (.inr rfl) true hx hcond.1 hk1_abs hk2_ne hk2_abs
                (fun ix _ hixE => eval_rem_mul_zero_ok hixE hk1_abs hk2_ne hk2_abs hdvd')
          · exact FactRel.refl _ _ _ _
    · -- ModInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some k2 =>
        dsimp only
        cases hms : matchModShift Γ left k2 with
        | some x =>
          dsimp only
          obtain ⟨hr_eq, hk2_ne, hk2_abs⟩ := asNonZeroBoundedIntLit_eq hr
          obtain ⟨hx, k1, hk1_abs, hdvd, hform⟩ := matchModShift_some hms
          rw [hr_eq]
          rcases hform with rfl | rfl | rfl
          · simpa using mod_add_shift_factRel (G := G) false hx hk1_abs hk2_ne hk2_abs hdvd
          · simpa using mod_add_shift_factRel (G := G) true hx hk1_abs hk2_ne hk2_abs hdvd
          · exact mod_sub_shift_factRel hx hk1_abs hk2_ne hk2_abs hdvd
        | none =>
          dsimp only
          cases hm : matchMulBoundedLit Γ (fun k1 => k1 % k2 == 0) left with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some x =>
            dsimp only
            split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hr_eq, hk2_ne, hk2_abs⟩ := asNonZeroBoundedIntLit_eq hr
              obtain ⟨hx, k1, hk1_abs, hdvd, hform⟩ := matchMulBoundedLit_some hm
              have hdvd' : k1 % k2 = 0 := by simpa using hdvd
              rw [hr_eq]
              rcases hform with rfl | rfl
              · simpa using mod_rem_mul_zero_factRel (G := G) (.inl rfl) false hx hcond.1 hk1_abs hk2_ne hk2_abs
                  (fun ix hix hixE => eval_mod_mul_zero_ok hix hixE hk1_abs hk2_ne hk2_abs hdvd')
              · simpa using mod_rem_mul_zero_factRel (G := G) (.inl rfl) true hx hcond.1 hk1_abs hk2_ne hk2_abs
                  (fun ix hix hixE => eval_mod_mul_zero_ok hix hixE hk1_abs hk2_ne hk2_abs hdvd')
            · exact FactRel.refl _ _ _ _
    · -- LessThanInteger
      cases hm : matchPosModTotal Γ left with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some p =>
        dsimp only
        obtain ⟨x, k⟩ := p
        obtain ⟨hl_eq, hk_pos, hk_lt, hx, htot, _⟩ := matchPosModTotal_some hm
        dsimp only
        split
        · rename_i hr0
          rw [hl_eq, isIntegerLiteral_eq hr0]
          exact mod_lt_const_factRel hk_pos hk_lt (by decide) hx htot
            (fun m hm_ge _ => decide_eq_false (by omega))
        · cases hr : asBoundedIntLit right with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some k' =>
            dsimp only
            split
            · rename_i hkeq
              have heq : k = k' := by simpa using hkeq
              subst heq
              obtain ⟨hr_eq, hk_abs⟩ := asBoundedIntLit_some hr
              rw [hl_eq, hr_eq]
              exact mod_lt_const_factRel hk_pos hk_lt hk_abs hx htot
                (fun m _ hm_lt => decide_eq_true hm_lt)
            · exact FactRel.refl _ _ _ _
    · -- LessThanEqualsInteger
      cases hm : matchPosModTotal Γ right with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some p =>
        dsimp only
        obtain ⟨x, k⟩ := p
        obtain ⟨hr_eq, hk_pos, hk_lt, hx, htot, _⟩ := matchPosModTotal_some hm
        dsimp only
        split
        · rename_i hl0
          rw [hr_eq, isIntegerLiteral_eq hl0]
          exact const_le_mod_factRel hk_pos hk_lt (by decide) hx htot
            (fun m hm_ge _ => decide_eq_true hm_ge)
        · cases hl : asBoundedIntLit left with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some k' =>
            dsimp only
            split
            · rename_i hkeq
              have heq : k = k' := by simpa using hkeq
              subst heq
              obtain ⟨hl_eq, hk_abs⟩ := asBoundedIntLit_some hl
              rw [hl_eq, hr_eq]
              exact const_le_mod_factRel hk_pos hk_lt hk_abs hx htot
                (fun m _ hm_lt => decide_eq_false (by omega))
            · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem intModDivSignBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (intModDivSignWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
      freshIn avoid body = true → freshIn avoid (intModDivSignWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (intModDivSignWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid b.2.1 = true → freshIn avoid (intModDivSignWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (intModDivSignBindings Γ bindings).1
            (intModDivSignWalk (intModDivSignBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [intModDivSignBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [intModDivSignBindings]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := intModDivSignBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, intModDivSignWalk Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (intModDivSignWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem intModDivSignWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) PF Γ e (intModDivSignWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [intModDivSignWalk]
    exact intModDivSignBindings_factRel body
      (fun Γ' => intModDivSignWalk_factRel body Γ')
      (fun Γ' avoid' hf' => intModDivSignWalk_fresh body Γ' avoid' hf')
      bindings
      (fun b _ Γ' => intModDivSignWalk_factRel b.2.1 Γ')
      (fun b _ Γ' avoid' hf' => intModDivSignWalk_fresh b.2.1 Γ' avoid' hf') Γ
  | .Lam x b =>
    intro env t hG hd hfresh hk hsc hlow
    rw [intModDivSignWalk]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    exact (intModDivSignWalk_factRel b Γ).lam trivial env t hG hd hfresh hk hsc hlow
  | .Fix f b =>
    intro env t hG hd hfresh hk hsc hlow
    rw [intModDivSignWalk]
    cases b with
    | Lam x inner =>
      rw [intModDivSignWalk]
      have hfresh' := hfresh
      simp only [freshIn, Bool.and_eq_true] at hfresh'
      have hf_none := find?_none_of_unbound hk hfresh'.1
      have hx_env : (envLookupT env x).isNone = true := by
        have hfx := hfresh'.2.1
        rw [envLookupT_cons] at hfx
        split at hfx
        · cases hfx
        · simpa using hfx
      have hx_none := find?_none_of_unbound hk hx_env
      rw [envCleared_eq_of_find?_none hf_none, envCleared_eq_of_find?_none hx_none]
      exact (intModDivSignWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [intModDivSignWalk]
    refine ((intModDivSignWalk_factRel f Γ).app (intModDivSignWalk_factRel a Γ)).trans
      (intModDivSignRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨intModDivSignWalk_fresh f Γ env hf.1, intModDivSignWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [intModDivSignWalk]
    exact (intModDivSignWalk_factRel b Γ).force
  | .Delay b =>
    rw [intModDivSignWalk]
    exact (intModDivSignWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [intModDivSignWalk]
    exact FactRel.constr
      (listRel_attach_map fields _ fun c _ => intModDivSignWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [intModDivSignWalk]
    exact FactRel.case (intModDivSignWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => intModDivSignWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [intModDivSignWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.IntegerModDivSign

namespace Moist.Verified.IntegerModDivSign

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.IntegerModDivSign

/-- `W2-M28` (`simplifyIntModDivSign`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyIntModDivSign_refines (e : Expr) :
    MIRCtxRefines e (simplifyIntModDivSign e) := by
  unfold simplifyIntModDivSign
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (intModDivSignWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.IntegerModDivSign
