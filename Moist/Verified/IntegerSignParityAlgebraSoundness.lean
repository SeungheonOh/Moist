import Lean
import Moist.MIR.Optimize.Advanced.IntegerSignParityAlgebra
import Moist.Verified.IntegerModDivSignSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Integer Sign, Parity & Reassociation Simplification (`simplifyIntSignParity`)

Proves `Moist.Verified.IntegerSignParityAlgebra.simplifyIntSignParity_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyIntSignParity e)`
across every semantics variant (`C` and `E`):

1. Variant E intermediate integer bounds up to `< 2^130 ≤ 2^262143` and mathematical
   identities for `haskellDiv` / `haskellMod` (`haskellDiv (a * k + b) k = a` for
   `0 < k`, `0 ≤ b < k`; `haskellMod (a * k + b) k' = haskellMod b k'` for `k' ≠ 0`,
   `k % k' = 0`).
2. `FactRel` schemas for all 4 rule groups (left-literal reassociation, negated factor
   absorption, `(c1 - x) cmp c2` normalization, and `ModInteger`/`DivideInteger`
   multiple-elimination across all `AddInteger`/`MultiplyInteger` operand orders).
3. Freshness preservation (`intSignParityWalk_fresh`), `FactRel` for `intSignParityWalk`
   with `envCleared` binder hygiene, and top-level `simplifyIntSignParity_refines`.
-/

namespace Moist.Verified.ShapeFacts.IntegerSignParityAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.IntegerSignParityAlgebra
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal)
open Moist.MIR.Advanced.IntegerDivMod (asPosBoundedIntLit asNonZeroBoundedIntLit)
open Moist.MIR.Advanced.IntegerModDivSign (envCleared)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.IntegerMulDiv (BoundedIntVal boundedIntVal_sound)
open Moist.Verified.ShapeFacts.IntegerDivMod (asPosBoundedIntLit_eq asNonZeroBoundedIntLit_eq)

/-! ## Variant E bounds and mathematical helpers -/

section PrivateMath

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
theorem two_pow_130_le_bound : (2 ^ 130 : Nat) ≤ 2 ^ 262143 :=
  Nat.pow_le_pow_right (by decide) (by decide)

omit sv in
theorem cIntegerOk_of_natAbs_lt_130 (sv : SemVariant) (i : Int) (h : i.natAbs < 2 ^ 130) :
    cIntegerOk sv i = true := by
  cases sv
  · rfl
  · have hb := two_pow_130_le_bound
    simp only [cIntegerOk, SemVariant.ensurable, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq]
    unfold maxBoundInteger minBoundInteger
    generalize (2 ^ 262143 : Nat) = B at hb
    generalize (2 ^ 130 : Nat) = C at hb h
    omega

theorem cIntegerOk_of_bounded64 {i : Int} (hE : sv = .E → i.natAbs < 2 ^ 64) :
    cIntegerOk sv i = true := by
  cases sv
  · rfl
  · exact cIntegerOk_of_natAbs_lt .E i (hE rfl)

theorem cIntegerOk_neg_of_bounded64 {i : Int} (hE : sv = .E → i.natAbs < 2 ^ 64) :
    cIntegerOk sv (-i) = true := by
  cases sv
  · rfl
  · exact cIntegerOk_neg (sv := .E) i (hE rfl)

theorem cIntegerOk_add_of_bounded {x y : Int}
    (hx : sv = .E → x.natAbs < 2 ^ 64) (hy : sv = .E → y.natAbs < 2 ^ 64) :
    cIntegerOk sv (x + y) = true := by
  cases sv
  · rfl
  · exact cIntegerOk_add (sv := .E) (hx rfl) (hy rfl)

theorem cIntegerOk_sub_of_bounded {x y : Int}
    (hx : sv = .E → x.natAbs < 2 ^ 64) (hy : sv = .E → y.natAbs < 2 ^ 64) :
    cIntegerOk sv (x - y) = true := by
  cases sv
  · rfl
  · exact cIntegerOk_sub (sv := .E) (hx rfl) (hy rfl)

theorem cIntegerOk_mul_of_bounded {x y : Int}
    (hx : sv = .E → x.natAbs < 2 ^ 64) (hy : sv = .E → y.natAbs < 2 ^ 64) :
    cIntegerOk sv (x * y) = true := by
  cases sv
  · rfl
  · exact cIntegerOk_mul (sv := .E) (hx rfl) (hy rfl)

theorem cIntegerOk_add_mul_of_bounded {a k b : Int}
    (ha : sv = .E → a.natAbs < 2 ^ 64) (hk : k.natAbs < 2 ^ 64)
    (hb : sv = .E → b.natAbs < 2 ^ 64) :
    cIntegerOk sv (a * k + b) = true := by
  cases sv
  · rfl
  · apply cIntegerOk_of_natAbs_lt_130
    have hmul : (a * k).natAbs < 2 ^ 64 * 2 ^ 64 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_lt_mul_of_lt_of_lt (ha rfl) hk
    have hsum : (a * k + b).natAbs ≤ (a * k).natAbs + b.natAbs := Int.natAbs_add_le _ _
    have hpow : (2 ^ 64 : Nat) * 2 ^ 64 + 2 ^ 64 < 2 ^ 130 := by decide
    have hbE := hb rfl
    omega

theorem cIntegerOk_sub_129_left {x y : Int}
    (hx : x.natAbs < 2 ^ 64) (hy : sv = .E → y.natAbs < 2 ^ 129) :
    cIntegerOk sv (x - y) = true := by
  cases sv
  · rfl
  · apply cIntegerOk_of_natAbs_lt_130
    have hle : (x - y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_sub_le _ _
    have hpow : (2 ^ 64 : Nat) + 2 ^ 129 < 2 ^ 130 := by decide
    have hyE := hy rfl
    omega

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
private theorem hdiv_mul_add_eq (a k b : Int) (hk : 0 < k) (hb0 : 0 ≤ b) (hbk : b < k) :
    (let q := (a * k + b).tdiv k
     let r := (a * k + b).tmod k
     if r == 0 || ((a * k + b) >= 0) == (k >= 0) then q else q - 1) = a := by
  dsimp only
  let q := if (a * k + b).tmod k == 0 || decide ((a * k + b) ≥ 0) == decide (k ≥ 0)
    then (a * k + b).tdiv k else (a * k + b).tdiv k - 1
  change q = a
  have hbounds := hmod_pos_bounds (a * k + b) k hk
  change 0 ≤ (a * k + b) - k * q ∧ (a * k + b) - k * q < k at hbounds
  have hdiff : b - ((a * k + b) - k * q) = k * (q - a) := by
    rw [Int.mul_sub, Int.mul_comm k a]
    omega
  have hdvd : k.natAbs ∣ (k * (q - a)).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.dvd_mul_right _ _
  have hlt : (k * (q - a)).natAbs < k.natAbs := by
    rw [← hdiff]
    omega
  have hzero_nat : (k * (q - a)).natAbs = 0 := by
    rcases Nat.eq_zero_or_pos (k * (q - a)).natAbs with h0 | hpos
    · exact h0
    · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  have hzero : k * (q - a) = 0 := Int.natAbs_eq_zero.mp hzero_nat
  have hqa : q - a = 0 := (Int.mul_eq_zero.mp hzero).resolve_left (by omega)
  omega

theorem eval_mod_mul_add_ok {ia ib k k' : Int}
    (_hia_ok : cIntegerOk sv ia = true) (hia_E : sv = .E → ia.natAbs < 2 ^ 64)
    (hib_ok : cIntegerOk sv ib = true) (hib_E : sv = .E → ib.natAbs < 2 ^ 64)
    (hk : k.natAbs < 2 ^ 64) (hk'_ne : k' ≠ 0) (hk' : k'.natAbs < 2 ^ 64)
    (hdvd : k % k' = 0) :
    ∃ r,
      evalBuiltin .ModInteger [.VCon (.Integer k'), .VCon (.Integer (ia * k + ib))] =
        some (.VCon (.Integer r)) ∧
      evalBuiltin .ModInteger [.VCon (.Integer k'), .VCon (.Integer ib)] =
        some (.VCon (.Integer r)) := by
  have hk'_ok : cIntegerOk sv k' = true := cIntegerOk_of_natAbs_lt sv k' hk'
  have hk'_bne : (k' != 0) = true := bne_iff_ne.mpr hk'_ne
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hdvd
  have hsum_ok : cIntegerOk sv (ia * k + ib) = true :=
    cIntegerOk_add_mul_of_bounded hia_E hk hib_E
  have hc1 : (cIntegerOk sv (ia * k + ib) && cIntegerOk sv k' && (k' != 0)) = true := by
    simp [hsum_ok, hk'_ok, hk'_bne]
  have hc2 : (cIntegerOk sv ib && cIntegerOk sv k' && (k' != 0)) = true := by
    simp [hib_ok, hk'_ok, hk'_bne]
  rw [eval_binary_consts .ModInteger (ia * k + ib) k' rfl,
      eval_binary_consts .ModInteger ib k' rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos hc1, if_pos hc2]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  refine ⟨_, rfl, ?_⟩
  congr 3
  have h_eq : ia * k + ib = ib + k' * (ia * m) := by
    rw [hm, Int.add_comm, Int.mul_left_comm]
  rw [h_eq]
  exact (hmod_add_mul_eq ib k' (ia * m) hk'_ne).symm

theorem eval_div_mul_add_ok {ia k b : Int}
    (hia_E : sv = .E → ia.natAbs < 2 ^ 64)
    (hk_pos : 0 < k) (hk : k.natAbs < 2 ^ 64)
    (hb0 : 0 ≤ b) (hbk : b < k) (hb : b.natAbs < 2 ^ 64) :
    evalBuiltin .DivideInteger [.VCon (.Integer k), .VCon (.Integer (ia * k + b))] =
      some (.VCon (.Integer ia)) := by
  have hk_ne : k ≠ 0 := by omega
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  have hk_bne : (k != 0) = true := bne_iff_ne.mpr hk_ne
  have hsum_ok : cIntegerOk sv (ia * k + b) = true :=
    cIntegerOk_add_mul_of_bounded hia_E hk (fun _ => hb)
  rw [eval_binary_consts .DivideInteger (ia * k + b) k rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hsum_ok, hk_ok, hk_bne])]
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  congr 3
  exact hdiv_mul_add_eq ia k b hk_pos hb0 hbk

end PrivateMath

/-! ## Inversion helpers and small structural lemmas -/

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

omit sv in
theorem matchAddBoundedLit_some {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchAddBoundedLit Γ e = some (x, c1)) :
    (e = intBinApp .AddInteger x (intLit c1) ∨ e = intBinApp .AddInteger (intLit c1) x) ∧
      c1.natAbs < 2 ^ 64 ∧ boundedIntVal 64 Γ x = true := by
  unfold matchAddBoundedLit at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some c =>
      simp only [h2] at h
      split at h
      · cases h
        obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h2
        exact ⟨.inl rfl, hc, by assumption⟩
      · cases h
    | none =>
      simp only [h2] at h
      cases h1 : asBoundedIntLit a1 with
      | none => simp [h1] at h
      | some c =>
        simp only [h1] at h
        split at h
        · cases h
          obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h1
          exact ⟨.inr rfl, hc, by assumption⟩
        · cases h
  · cases h

omit sv in
theorem matchSubLeftBoundedLit_some {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchSubLeftBoundedLit Γ e = some (c1, x)) :
    e = intBinApp .SubtractInteger (intLit c1) x ∧ c1.natAbs < 2 ^ 64 ∧ boundedIntVal 64 Γ x = true := by
  unfold matchSubLeftBoundedLit at h
  split at h
  · rename_i l1 x'
    cases h1 : asBoundedIntLit l1 with
    | none => simp [h1] at h
    | some c =>
      simp only [h1] at h
      split at h
      · cases h
        obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h1
        exact ⟨rfl, hc, by assumption⟩
      · cases h
  · cases h

omit sv in
theorem matchSubRightBoundedLit_some {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchSubRightBoundedLit Γ e = some (x, c1)) :
    e = intBinApp .SubtractInteger x (intLit c1) ∧ c1.natAbs < 2 ^ 64 ∧ boundedIntVal 64 Γ x = true := by
  unfold matchSubRightBoundedLit at h
  split at h
  · rename_i x' l1
    cases h1 : asBoundedIntLit l1 with
    | none => simp [h1] at h
    | some c =>
      simp only [h1] at h
      split at h
      · cases h
        obtain ⟨rfl, hc⟩ := asBoundedIntLit_some h1
        exact ⟨rfl, hc, by assumption⟩
      · cases h
  · cases h

omit sv in
theorem matchMulDivisibleTotal_some {Γ : List (VarId × Expr)} {k' : Int} {e a : Expr}
    (h : matchMulDivisibleTotal Γ k' e = some a) :
    boundedIntVal 64 Γ a = true ∧ totalWithFacts 64 Γ a = true ∧ semanticTraceFree a = true ∧
    ∃ k : Int, k.natAbs < 2 ^ 64 ∧ k % k' = 0 ∧
      (e = intBinApp .MultiplyInteger a (intLit k) ∨
       e = intBinApp .MultiplyInteger (intLit k) a) := by
  unfold matchMulDivisibleTotal at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some k =>
      simp only [h2] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hk⟩ := asBoundedIntLit_some h2
        exact ⟨hcond.1.1.2, hcond.1.2, hcond.2, k, hk, hcond.1.1.1, .inl rfl⟩
      · cases h1 : asBoundedIntLit a1 with
        | none => simp [h1] at h
        | some k2 =>
          simp only [h1] at h
          split at h
          · rename_i hcond2
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
            obtain ⟨rfl, hk2⟩ := asBoundedIntLit_some h1
            exact ⟨hcond2.1.1.2, hcond2.1.2, hcond2.2, k2, hk2, hcond2.1.1.1, .inr rfl⟩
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
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, hk⟩ := asBoundedIntLit_some h1
          exact ⟨hcond.1.1.2, hcond.1.2, hcond.2, k, hk, hcond.1.1.1, .inr rfl⟩
        · cases h
  · cases h

omit sv in
theorem matchModMulAdd_some {Γ : List (VarId × Expr)} {k' : Int} {e b : Expr}
    (h : matchModMulAdd Γ k' e = some b) :
    boundedIntVal 64 Γ b = true ∧
    ∃ (a : Expr) (k : Int),
      boundedIntVal 64 Γ a = true ∧ totalWithFacts 64 Γ a = true ∧ semanticTraceFree a = true ∧
      k.natAbs < 2 ^ 64 ∧ k % k' = 0 ∧
      (e = intBinApp .AddInteger (intBinApp .MultiplyInteger a (intLit k)) b ∨
       e = intBinApp .AddInteger (intBinApp .MultiplyInteger (intLit k) a) b ∨
       e = intBinApp .AddInteger b (intBinApp .MultiplyInteger a (intLit k)) ∨
       e = intBinApp .AddInteger b (intBinApp .MultiplyInteger (intLit k) a)) := by
  unfold matchModMulAdd at h
  split at h
  · rename_i l1 l2
    cases hm1 : matchMulDivisibleTotal Γ k' l1 with
    | some a =>
      simp only [hm1] at h
      split at h
      · rename_i hb
        cases h
        obtain ⟨ha, htot, htf, k, hk, hdvd, hl1⟩ := matchMulDivisibleTotal_some hm1
        rcases hl1 with rfl | rfl
        · exact ⟨hb, a, k, ha, htot, htf, hk, hdvd, .inl rfl⟩
        · exact ⟨hb, a, k, ha, htot, htf, hk, hdvd, .inr (.inl rfl)⟩
      · cases h
    | none =>
      simp only [hm1] at h
      cases hm2 : matchMulDivisibleTotal Γ k' l2 with
      | none => simp [hm2] at h
      | some a =>
        simp only [hm2] at h
        split at h
        · rename_i hb
          cases h
          obtain ⟨ha, htot, htf, k, hk, hdvd, hl2⟩ := matchMulDivisibleTotal_some hm2
          rcases hl2 with rfl | rfl
          · exact ⟨hb, a, k, ha, htot, htf, hk, hdvd, .inr (.inr (.inl rfl))⟩
          · exact ⟨hb, a, k, ha, htot, htf, hk, hdvd, .inr (.inr (.inr rfl))⟩
        · cases h
  · cases h

omit sv in
theorem matchMulExactLit_some {Γ : List (VarId × Expr)} {k' : Int} {e a : Expr}
    (h : matchMulExactLit Γ k' e = some a) :
    boundedIntVal 64 Γ a = true ∧
    (e = intBinApp .MultiplyInteger a (intLit k') ∨
     e = intBinApp .MultiplyInteger (intLit k') a) := by
  unfold matchMulExactLit at h
  split at h
  · rename_i a1 a2
    cases h2 : asBoundedIntLit a2 with
    | some k =>
      simp only [h2] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, _⟩ := asBoundedIntLit_some h2
        obtain ⟨rfl, hbx⟩ := hcond
        exact ⟨hbx, .inl rfl⟩
      · cases h1 : asBoundedIntLit a1 with
        | none => simp [h1] at h
        | some k2 =>
          simp only [h1] at h
          split at h
          · rename_i hcond2
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
            obtain ⟨rfl, _⟩ := asBoundedIntLit_some h1
            obtain ⟨rfl, hbx⟩ := hcond2
            exact ⟨hbx, .inr rfl⟩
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
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, _⟩ := asBoundedIntLit_some h1
          obtain ⟨rfl, hbx⟩ := hcond
          exact ⟨hbx, .inr rfl⟩
        · cases h
  · cases h

omit sv in
theorem isRemainderLit_some {k' : Int} {e : Expr} (h : isRemainderLit k' e = true) :
    ∃ b : Int, e = intLit b ∧ b.natAbs < 2 ^ 64 ∧ 0 ≤ b ∧ b < k' := by
  unfold isRemainderLit at h
  cases hb : asBoundedIntLit e with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hbb⟩ := asBoundedIntLit_some hb
    exact ⟨b, rfl, hbb, h.1, h.2⟩

omit sv in
theorem matchDivMulAdd_some {Γ : List (VarId × Expr)} {k' : Int} {e a : Expr}
    (h : matchDivMulAdd Γ k' e = some a) :
    boundedIntVal 64 Γ a = true ∧
    ∃ b : Int, b.natAbs < 2 ^ 64 ∧ 0 ≤ b ∧ b < k' ∧
      (e = intBinApp .AddInteger (intBinApp .MultiplyInteger a (intLit k')) (intLit b) ∨
       e = intBinApp .AddInteger (intBinApp .MultiplyInteger (intLit k') a) (intLit b) ∨
       e = intBinApp .AddInteger (intLit b) (intBinApp .MultiplyInteger a (intLit k')) ∨
       e = intBinApp .AddInteger (intLit b) (intBinApp .MultiplyInteger (intLit k') a)) := by
  unfold matchDivMulAdd at h
  split at h
  · rename_i l1 l2
    cases hm1 : matchMulExactLit Γ k' l1 with
    | some a0 =>
      simp only [hm1] at h
      split at h
      · rename_i hrem
        cases h
        obtain ⟨ha, hl1⟩ := matchMulExactLit_some hm1
        obtain ⟨b, rfl, hbb, hb0, hbk⟩ := isRemainderLit_some hrem
        rcases hl1 with rfl | rfl
        · exact ⟨ha, b, hbb, hb0, hbk, .inl rfl⟩
        · exact ⟨ha, b, hbb, hb0, hbk, .inr (.inl rfl)⟩
      · cases h
    | none =>
      simp only [hm1] at h
      cases hm2 : matchMulExactLit Γ k' l2 with
      | none => simp [hm2] at h
      | some a0 =>
        simp only [hm2] at h
        split at h
        · rename_i hrem
          cases h
          obtain ⟨ha, hl2⟩ := matchMulExactLit_some hm2
          obtain ⟨b, rfl, hbb, hb0, hbk⟩ := isRemainderLit_some hrem
          rcases hl2 with rfl | rfl
          · exact ⟨ha, b, hbb, hb0, hbk, .inr (.inr (.inl rfl))⟩
          · exact ⟨ha, b, hbb, hb0, hbk, .inr (.inr (.inr rfl))⟩
        · cases h
  · cases h

/-! ## `FactRel` schemas for Rules 1 – 4 -/

/-- Rule 1a..1d: `outerOp c2 (innerOp x c1)` / `outerOp c2 (innerOp c1 x)` ⟶ `rhsOp c' x`. -/
theorem reassoc_left_c2_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {outerOp innerOp rhsOp : BuiltinFun} {x : Expr} {c1 c2 c' : Int} (swapInner : Bool)
    (ho : binaryInteger outerOp) (hi : binaryInteger innerOp) (hr : binaryInteger rhsOp)
    (hx : boundedIntVal 64 Γ x = true)
    (hop : ∀ ix : Int, cIntegerOk sv ix = true → (sv = .E → ix.natAbs < 2 ^ 64) →
      ∃ r1 r,
        (if swapInner then
          evalBuiltin innerOp [.VCon (.Integer ix), .VCon (.Integer c1)]
         else
          evalBuiltin innerOp [.VCon (.Integer c1), .VCon (.Integer ix)]) = some r1 ∧
        evalBuiltin outerOp [r1, .VCon (.Integer c2)] = some r ∧
        evalBuiltin rhsOp [.VCon (.Integer ix), .VCon (.Integer c')] = some r) :
    FactRel G PF Γ
      (intBinApp outerOp (intLit c2)
        (if swapInner then intBinApp innerOp (intLit c1) x
         else intBinApp innerOp x (intLit c1)))
      (intBinApp rhsOp (intLit c') x) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tc2, tr, htc2, htr, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc2; cases htc2
  cases swapInner
  · simp only [Bool.false_eq_true, ↓reduceIte] at htr
    obtain ⟨tx, tc1, htx, htc1, rfl⟩ := lowerTotalExpr_binary htr
    rw [lowerTotalExpr_intLit] at htc1; cases htc1
    refine ⟨.Apply (.Apply (.Builtin rhsOp) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin outerOp)
          (.Constant (.Integer c2, .AtomicType .TypeInteger)))
          (.Apply (.Apply (.Builtin innerOp) tx)
            (.Constant (.Integer c1, .AtomicType .TypeInteger)))))
        (.compute (.funV (.VBuiltin innerOp [] (expectedArgs innerOp)) ::
          .arg (.Constant (.Integer c1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin outerOp [.VCon (.Integer c2)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches ho π ρ c2 _) (reaches_of_steps 4 (bin_head innerOp _ ρ tx _))
    refine obsRefines_of_reaches hreachL (left_literal_reaches hr π ρ c' tx) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix_ok hix_E
    simp only [Bool.false_eq_true, ↓reduceIte] at hr1
    exact obsRefines_of_reaches
      (reaches_trans (right_literal_finish hi hr1) (reaches_of_steps 1 (bin_final hr2)))
      (reaches_of_steps 1 (bin_final hrr))
      (obsRefines_refl _)
  · simp only [↓reduceIte] at htr
    obtain ⟨tc1, tx, htc1, htx, rfl⟩ := lowerTotalExpr_binary htr
    rw [lowerTotalExpr_intLit] at htc1; cases htc1
    refine ⟨.Apply (.Apply (.Builtin rhsOp) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin outerOp)
          (.Constant (.Integer c2, .AtomicType .TypeInteger)))
          (.Apply (.Apply (.Builtin innerOp) (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx)))
        (.compute (.funV (.VBuiltin innerOp [.VCon (.Integer c1)] (.one .argV)) ::
          .funV (.VBuiltin outerOp [.VCon (.Integer c2)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches ho π ρ c2 _) (left_literal_reaches hi _ ρ c1 tx)
    refine obsRefines_of_reaches hreachL (left_literal_reaches hr π ρ c' tx) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix_ok hix_E
    simp only [↓reduceIte] at hr1
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hr1)) (reaches_of_steps 1 (bin_final hr2)))
      (reaches_of_steps 1 (bin_final hrr))
      (obsRefines_refl _)

/-- Rule 1e/1f: `outerOp (SubtractInteger c1 x) c2` ⟶ `SubtractInteger c' x`. -/
theorem reassoc_sub_left_c2_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {outerOp : BuiltinFun} {x : Expr} {c1 c2 c' : Int}
    (ho : binaryInteger outerOp)
    (hx : boundedIntVal 64 Γ x = true)
    (hc1 : c1.natAbs < 2 ^ 64) (hc2 : c2.natAbs < 2 ^ 64) (hc' : c'.natAbs < 2 ^ 64)
    (hop : ∀ ix : Int, cIntegerOk sv ix = true → (sv = .E → ix.natAbs < 2 ^ 64) →
      ∃ r1 r,
        evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer c1)] = some r1 ∧
        evalBuiltin outerOp [.VCon (.Integer c2), r1] = some r ∧
        evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer c')] = some r) :
    FactRel G PF Γ
      (intBinApp outerOp (intBinApp .SubtractInteger (intLit c1) x) (intLit c2))
      (intBinApp .SubtractInteger (intLit c') x) := by
  have _ := hc1; have _ := hc2; have _ := hc'
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tl, tc2, htl, htc2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htc2; cases htc2
  obtain ⟨tc1, tx, htc1, htx, rfl⟩ := lowerTotalExpr_binary htl
  rw [lowerTotalExpr_intLit] at htc1; cases htc1
  refine ⟨.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
    by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
  intro ρ π henv hlen hπ hF
  have hreachL : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin outerOp)
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx))
        (.Constant (.Integer c2, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer c1)] (.one .argV)) ::
        .funV (.VBuiltin outerOp [] (expectedArgs outerOp)) ::
        .arg (.Constant (.Integer c2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 4 (bin_head outerOp π ρ _ _))
      (left_literal_reaches (b := .SubtractInteger) rfl _ ρ c1 tx)
  refine obsRefines_of_reaches hreachL
    (left_literal_reaches (b := .SubtractInteger) rfl π ρ c' tx) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
  obtain ⟨r1, r, hr1, hr2, hrr⟩ := hop ix hix_ok hix_E
  exact obsRefines_of_reaches
    (reaches_trans (reaches_of_steps 1 (bin_final hr1)) (right_literal_finish ho hr2))
    (reaches_of_steps 1 (bin_final hrr))
    (obsRefines_refl _)

/-- Rule 2: `MultiplyInteger (SubtractInteger 0 x) c` and
    `MultiplyInteger c (SubtractInteger 0 x)` ⟶ `MultiplyInteger x (-c)`. -/
theorem mul_neg_absorb_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} {c : Int} (negLeft : Bool)
    (hx : boundedIntVal 64 Γ x = true)
    (hc : c.natAbs < 2 ^ 64) :
    FactRel G PF Γ
      (if negLeft then
        intBinApp .MultiplyInteger (intBinApp .SubtractInteger (intLit 0) x) (intLit c)
       else
        intBinApp .MultiplyInteger (intLit c) (intBinApp .SubtractInteger (intLit 0) x))
      (intBinApp .MultiplyInteger x (intLit (-c))) := by
  have h0_ok : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hc_ok : cIntegerOk sv c = true := cIntegerOk_of_natAbs_lt sv c hc
  have hnc_ok : cIntegerOk sv (-c) = true := cIntegerOk_neg c hc
  intro env t hG hd hfresh hk hsc hlow
  cases negLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlow
    obtain ⟨tc, ts, htc, hts, rfl⟩ := lowerTotalExpr_binary hlow
    rw [lowerTotalExpr_intLit] at htc; cases htc
    obtain ⟨t0, tx, ht0, htx, rfl⟩ := lowerTotalExpr_binary hts
    rw [lowerTotalExpr_intLit] at ht0; cases ht0
    refine ⟨.Apply (.Apply (.Builtin .MultiplyInteger) tx)
        (.Constant (.Integer (-c), .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .MultiplyInteger)
          (.Constant (.Integer c, .AtomicType .TypeInteger)))
          (.Apply (.Apply (.Builtin .SubtractInteger)
            (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx)))
        (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer 0)] (.one .argV)) ::
          .funV (.VBuiltin .MultiplyInteger [.VCon (.Integer c)] (.one .argV)) :: π) ρ tx) :=
      reaches_trans (left_literal_reaches (b := .MultiplyInteger) rfl π ρ c _)
        (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
    refine obsRefines_of_reaches hreachL
      (reaches_of_steps 4 (bin_head .MultiplyInteger π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hneg_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg_of_bounded64 hix_E
    have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
        some (.VCon (.Integer (-ix))) := by
      rw [eval_sub_ok h0_ok hix_ok, Int.zero_sub]
    have hevL : evalBuiltin .MultiplyInteger [.VCon (.Integer (-ix)), .VCon (.Integer c)] =
        some (.VCon (.Integer (ix * -c))) := by
      rw [eval_mul_ok hc_ok hneg_ok, Int.mul_neg, Int.mul_comm c ix, ← Int.mul_neg]
    have hevR : evalBuiltin .MultiplyInteger [.VCon (.Integer (-c)), .VCon (.Integer ix)] =
        some (.VCon (.Integer (ix * -c))) := eval_mul_ok hix_ok hnc_ok
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hev0)) (reaches_of_steps 1 (bin_final hevL)))
      (right_literal_finish (b := .MultiplyInteger) rfl hevR)
      (obsRefines_refl _)
  · simp only [↓reduceIte] at hlow
    obtain ⟨ts, tc, hts, htc, rfl⟩ := lowerTotalExpr_binary hlow
    rw [lowerTotalExpr_intLit] at htc; cases htc
    obtain ⟨t0, tx, ht0, htx, rfl⟩ := lowerTotalExpr_binary hts
    rw [lowerTotalExpr_intLit] at ht0; cases ht0
    refine ⟨.Apply (.Apply (.Builtin .MultiplyInteger) tx)
        (.Constant (.Integer (-c), .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .MultiplyInteger)
          (.Apply (.Apply (.Builtin .SubtractInteger)
            (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer c, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer 0)] (.one .argV)) ::
          .funV (.VBuiltin .MultiplyInteger [] (expectedArgs .MultiplyInteger)) ::
          .arg (.Constant (.Integer c, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
      reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger π ρ _ _))
        (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
    refine obsRefines_of_reaches hreachL
      (reaches_of_steps 4 (bin_head .MultiplyInteger π ρ tx _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
    have hneg_ok : cIntegerOk sv (-ix) = true := cIntegerOk_neg_of_bounded64 hix_E
    have hev0 : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
        some (.VCon (.Integer (-ix))) := by
      rw [eval_sub_ok h0_ok hix_ok, Int.zero_sub]
    have hevL : evalBuiltin .MultiplyInteger [.VCon (.Integer c), .VCon (.Integer (-ix))] =
        some (.VCon (.Integer (ix * -c))) := by
      rw [eval_mul_ok hneg_ok hc_ok, Int.neg_mul, Int.mul_neg]
    have hevR : evalBuiltin .MultiplyInteger [.VCon (.Integer (-c)), .VCon (.Integer ix)] =
        some (.VCon (.Integer (ix * -c))) := eval_mul_ok hix_ok hnc_ok
    exact obsRefines_of_reaches
      (reaches_trans (reaches_of_steps 1 (bin_final hev0))
        (right_literal_finish (b := .MultiplyInteger) rfl hevL))
      (right_literal_finish (b := .MultiplyInteger) rfl hevR)
      (obsRefines_refl _)

omit sv in
private theorem evalCmpBool_sub_left_left {b : BuiltinFun} (hb : isIntComparison b = true)
    (c1 ix c2 : Int) :
    evalCmpBool b (c1 - ix) c2 =
      match b with
      | .EqualsInteger => evalCmpBool .EqualsInteger ix (c1 - c2)
      | .LessThanInteger => evalCmpBool .LessThanInteger (c1 - c2) ix
      | .LessThanEqualsInteger => evalCmpBool .LessThanEqualsInteger (c1 - c2) ix
      | _ => false := by
  cases b <;> simp [isIntComparison] at hb <;> simp only [evalCmpBool] <;>
    rw [Bool.eq_iff_iff] <;> simp only [beq_iff_eq, decide_eq_true_eq] <;> omega

omit sv in
private theorem evalCmpBool_sub_left_right {b : BuiltinFun} (hb : isIntComparison b = true)
    (c1 ix c2 : Int) :
    evalCmpBool b c2 (c1 - ix) = evalCmpBool b ix (c1 - c2) := by
  cases b <;> simp [isIntComparison] at hb <;> simp only [evalCmpBool] <;>
    rw [Bool.eq_iff_iff] <;> simp only [beq_iff_eq, decide_eq_true_eq] <;> omega

/-- Rule 3: `(c1 - x) cmp c2` and `c2 cmp (c1 - x)` comparison normalization. -/
theorem cmp_sub_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun}
    (hb : isIntComparison b = true) (subLeft : Bool) (rhsLeft : Bool)
    {x : Expr} {c1 c2 c' : Int}
    (hx : boundedIntVal 64 Γ x = true)
    (hc1 : c1.natAbs < 2 ^ 64) (hc2 : c2.natAbs < 2 ^ 64) (hc' : c'.natAbs < 2 ^ 64)
    (hc'_eq : c' = c1 - c2)
    (hdir : ∀ ix : Int,
      (if subLeft then evalCmpBool b (c1 - ix) c2 else evalCmpBool b c2 (c1 - ix)) =
      (if rhsLeft then evalCmpBool b c' ix else evalCmpBool b ix c')) :
    FactRel G PF Γ
      (if subLeft then
        intBinApp b (intBinApp .SubtractInteger (intLit c1) x) (intLit c2)
       else
        intBinApp b (intLit c2) (intBinApp .SubtractInteger (intLit c1) x))
      (if rhsLeft then intBinApp b (intLit c') x else intBinApp b x (intLit c')) := by
  have hb_bin : binaryInteger b := isIntComparison_binary hb
  have hc1_ok : cIntegerOk sv c1 = true := cIntegerOk_of_natAbs_lt sv c1 hc1
  have hc2_ok : cIntegerOk sv c2 = true := cIntegerOk_of_natAbs_lt sv c2 hc2
  have hc'_ok : cIntegerOk sv c' = true := cIntegerOk_of_natAbs_lt sv c' hc'
  have _ := hc'_eq
  intro env t hG hd hfresh hk hsc hlow
  cases subLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlow
    obtain ⟨tc2, ts, htc2, hts, rfl⟩ := lowerTotalExpr_binary hlow
    rw [lowerTotalExpr_intLit] at htc2; cases htc2
    obtain ⟨tc1, tx, htc1, htx, rfl⟩ := lowerTotalExpr_binary hts
    rw [lowerTotalExpr_intLit] at htc1; cases htc1
    have hreachL : ∀ π ρ, Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant (.Integer c2, .AtomicType .TypeInteger)))
          (.Apply (.Apply (.Builtin .SubtractInteger)
            (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx)))
        (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer c1)] (.one .argV)) ::
          .funV (.VBuiltin b [.VCon (.Integer c2)] (.one .argV)) :: π) ρ tx) := fun π ρ =>
      reaches_trans (left_literal_reaches hb_bin π ρ c2 _)
        (left_literal_reaches (b := .SubtractInteger) rfl _ ρ c1 tx)
    cases rhsLeft
    · refine ⟨.Apply (.Apply (.Builtin b) tx) (.Constant (.Integer c', .AtomicType .TypeInteger)),
        by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
      intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hreachL π ρ) (reaches_of_steps 4 (bin_head b π ρ tx _)) ?_
      refine obsRefines_of_continuation ?_
      intro v hv
      obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
      have hdiff_ok : cIntegerOk sv (c1 - ix) = true :=
        cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
      have hevS : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer c1)] =
          some (.VCon (.Integer (c1 - ix))) := eval_sub_ok hc1_ok hix_ok
      have hevC1 : evalBuiltin b [.VCon (.Integer (c1 - ix)), .VCon (.Integer c2)] =
          some (.VCon (.Bool (evalCmpBool b c2 (c1 - ix)))) := eval_cmp_ok hb hc2_ok hdiff_ok
      have hevC2 : evalBuiltin b [.VCon (.Integer c'), .VCon (.Integer ix)] =
          some (.VCon (.Bool (evalCmpBool b ix c'))) := eval_cmp_ok hb hix_ok hc'_ok
      have hdir' := hdir ix
      simp only [Bool.false_eq_true, ↓reduceIte] at hdir'
      rw [hdir'] at hevC1
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevS)) (reaches_of_steps 1 (bin_final hevC1)))
        (right_literal_finish hb_bin hevC2)
        (obsRefines_refl _)
    · refine ⟨.Apply (.Apply (.Builtin b) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
        by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
      intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hreachL π ρ) (left_literal_reaches hb_bin π ρ c' tx) ?_
      refine obsRefines_of_continuation ?_
      intro v hv
      obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
      have hdiff_ok : cIntegerOk sv (c1 - ix) = true :=
        cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
      have hevS : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer c1)] =
          some (.VCon (.Integer (c1 - ix))) := eval_sub_ok hc1_ok hix_ok
      have hevC1 : evalBuiltin b [.VCon (.Integer (c1 - ix)), .VCon (.Integer c2)] =
          some (.VCon (.Bool (evalCmpBool b c2 (c1 - ix)))) := eval_cmp_ok hb hc2_ok hdiff_ok
      have hevC2 : evalBuiltin b [.VCon (.Integer ix), .VCon (.Integer c')] =
          some (.VCon (.Bool (evalCmpBool b c' ix))) := eval_cmp_ok hb hc'_ok hix_ok
      have hdir' := hdir ix
      simp only [Bool.false_eq_true, ↓reduceIte] at hdir'
      rw [hdir'] at hevC1
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevS)) (reaches_of_steps 1 (bin_final hevC1)))
        (reaches_of_steps 1 (bin_final hevC2))
        (obsRefines_refl _)
  · simp only [↓reduceIte] at hlow
    obtain ⟨ts, tc2, hts, htc2, rfl⟩ := lowerTotalExpr_binary hlow
    rw [lowerTotalExpr_intLit] at htc2; cases htc2
    obtain ⟨tc1, tx, htc1, htx, rfl⟩ := lowerTotalExpr_binary hts
    rw [lowerTotalExpr_intLit] at htc1; cases htc1
    have hreachL : ∀ π ρ, Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin b)
          (.Apply (.Apply (.Builtin .SubtractInteger)
            (.Constant (.Integer c1, .AtomicType .TypeInteger))) tx))
          (.Constant (.Integer c2, .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer c1)] (.one .argV)) ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer c2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) := fun π ρ =>
      reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
        (left_literal_reaches (b := .SubtractInteger) rfl _ ρ c1 tx)
    cases rhsLeft
    · refine ⟨.Apply (.Apply (.Builtin b) tx) (.Constant (.Integer c', .AtomicType .TypeInteger)),
        by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
      intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hreachL π ρ) (reaches_of_steps 4 (bin_head b π ρ tx _)) ?_
      refine obsRefines_of_continuation ?_
      intro v hv
      obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
      have hdiff_ok : cIntegerOk sv (c1 - ix) = true :=
        cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
      have hevS : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer c1)] =
          some (.VCon (.Integer (c1 - ix))) := eval_sub_ok hc1_ok hix_ok
      have hevC1 : evalBuiltin b [.VCon (.Integer c2), .VCon (.Integer (c1 - ix))] =
          some (.VCon (.Bool (evalCmpBool b (c1 - ix) c2))) := eval_cmp_ok hb hdiff_ok hc2_ok
      have hevC2 : evalBuiltin b [.VCon (.Integer c'), .VCon (.Integer ix)] =
          some (.VCon (.Bool (evalCmpBool b ix c'))) := eval_cmp_ok hb hix_ok hc'_ok
      have hdir' := hdir ix
      simp only [Bool.false_eq_true, ↓reduceIte] at hdir'
      rw [hdir'] at hevC1
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevS)) (right_literal_finish hb_bin hevC1))
        (right_literal_finish hb_bin hevC2)
        (obsRefines_refl _)
    · refine ⟨.Apply (.Apply (.Builtin b) (.Constant (.Integer c', .AtomicType .TypeInteger))) tx,
        by simp [lowerTotalExpr_intBinApp, htx, lowerTotalExpr_intLit], ?_⟩
      intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hreachL π ρ) (left_literal_reaches hb_bin π ρ c' tx) ?_
      refine obsRefines_of_continuation ?_
      intro v hv
      obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound PF_produces 64 Γ x hx hF hd htx hv
      have hdiff_ok : cIntegerOk sv (c1 - ix) = true :=
        cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
      have hevS : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer c1)] =
          some (.VCon (.Integer (c1 - ix))) := eval_sub_ok hc1_ok hix_ok
      have hevC1 : evalBuiltin b [.VCon (.Integer c2), .VCon (.Integer (c1 - ix))] =
          some (.VCon (.Bool (evalCmpBool b (c1 - ix) c2))) := eval_cmp_ok hb hdiff_ok hc2_ok
      have hevC2 : evalBuiltin b [.VCon (.Integer ix), .VCon (.Integer c')] =
          some (.VCon (.Bool (evalCmpBool b c' ix))) := eval_cmp_ok hb hc'_ok hix_ok
      have hdir' := hdir ix
      simp only [↓reduceIte] at hdir'
      rw [hdir'] at hevC1
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevS)) (right_literal_finish hb_bin hevC1))
        (reaches_of_steps 1 (bin_final hevC2))
        (obsRefines_refl _)

/-- Rule 4a: `ModInteger (AddInteger (MultiplyInteger a k) b) k'` (all 4 `Add`/`Mul` orders)
    ⟶ `ModInteger b k'` when `k' ≠ 0`, `k % k' = 0`, `a` is bounded & total, and `b` is bounded. -/
theorem mod_mul_add_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a b : Expr} {k k' : Int} (addSwap mulSwap : Bool)
    (ha : boundedIntVal 64 Γ a = true) (htot : totalWithFacts 64 Γ a = true)
    (hb : boundedIntVal 64 Γ b = true)
    (hk : k.natAbs < 2 ^ 64) (hk'_ne : k' ≠ 0) (hk' : k'.natAbs < 2 ^ 64)
    (hdvd : k % k' = 0) :
    FactRel G PF Γ
      (intBinApp .ModInteger
        (let mulExpr := if mulSwap then intBinApp .MultiplyInteger (intLit k) a
                        else intBinApp .MultiplyInteger a (intLit k)
         if addSwap then intBinApp .AddInteger b mulExpr
         else intBinApp .AddInteger mulExpr b)
        (intLit k'))
      (intBinApp .ModInteger b (intLit k')) := by
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  intro env t hG hd hfresh hkB hsc hlow
  obtain ⟨tadd, tk', htadd, htk', rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk'; cases htk'
  cases addSwap
  · -- (a*k) + b
    simp only [Bool.false_eq_true, ↓reduceIte] at htadd hfresh
    obtain ⟨tmul, tb, htmul, htb, rfl⟩ := lowerTotalExpr_binary htadd
    refine ⟨.Apply (.Apply (.Builtin .ModInteger) tb) (.Constant (.Integer k', .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htb, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    cases mulSwap
    · simp only [Bool.false_eq_true, ↓reduceIte] at htmul hfresh
      simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
      have hfa : freshIn env a = true := hfresh.1.2.1.2.1.2
      obtain ⟨ta, tk, hta, htk, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
        (wellSized_of_wellFormed henv) hta
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer k), .VCon (.Integer ia)] =
          some (.VCon (.Integer (ia * k))) := eval_mul_ok hia_ok hk_ok
      have hreachL : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger)
            (.Apply (.Apply (.Builtin .AddInteger)
              (.Apply (.Apply (.Builtin .MultiplyInteger) ta)
                (.Constant (.Integer k, .AtomicType .TypeInteger)))) tb))
            (.Constant (.Integer k', .AtomicType .TypeInteger))))
          (.compute (.funV (.VBuiltin .AddInteger [.VCon (.Integer (ia * k))] (.one .argV)) ::
            .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
            .arg (.Constant (.Integer k', .AtomicType .TypeInteger)) ρ :: π) ρ tb) :=
        reaches_trans (reaches_of_steps 4 (bin_head .ModInteger π ρ _ _))
          (reaches_trans (reaches_of_steps 4 (bin_head .AddInteger _ ρ _ tb))
            (reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ ta _))
              (reaches_trans (halts_on_stack hva _)
                (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
                  (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl _ ρ tb _))))))
      refine obsRefines_of_reaches hreachL
        (reaches_of_steps 4 (bin_head .ModInteger π ρ tb _)) ?_
      refine obsRefines_of_continuation ?_
      intro vb hvb
      obtain ⟨ib, rfl, hib_ok, hib_E⟩ := boundedIntVal_sound PF_produces 64 Γ b hb hF hd htb hvb
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer ib), .VCon (.Integer (ia * k))] =
          some (.VCon (.Integer (ia * k + ib))) := eval_add_ok hmul_ok hib_ok
      obtain ⟨r, hevM1, hevM2⟩ := eval_mod_mul_add_ok hia_ok hia_E hib_ok hib_E hk hk'_ne hk' hdvd
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevA))
          (right_literal_finish (b := .ModInteger) rfl hevM1))
        (right_literal_finish (b := .ModInteger) rfl hevM2)
        (obsRefines_refl _)
    · simp only [↓reduceIte] at htmul hfresh
      simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
      have hfa : freshIn env a = true := hfresh.1.2.1.2.2
      obtain ⟨tk, ta, htk, hta, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
        (wellSized_of_wellFormed henv) hta
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ia), .VCon (.Integer k)] =
          some (.VCon (.Integer (ia * k))) := by
        rw [eval_mul_ok hk_ok hia_ok, Int.mul_comm]
      have hreachL : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger)
            (.Apply (.Apply (.Builtin .AddInteger)
              (.Apply (.Apply (.Builtin .MultiplyInteger)
                (.Constant (.Integer k, .AtomicType .TypeInteger))) ta)) tb))
            (.Constant (.Integer k', .AtomicType .TypeInteger))))
          (.compute (.funV (.VBuiltin .AddInteger [.VCon (.Integer (ia * k))] (.one .argV)) ::
            .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
            .arg (.Constant (.Integer k', .AtomicType .TypeInteger)) ρ :: π) ρ tb) :=
        reaches_trans (reaches_of_steps 4 (bin_head .ModInteger π ρ _ _))
          (reaches_trans (reaches_of_steps 4 (bin_head .AddInteger _ ρ _ tb))
            (reaches_trans (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k ta)
              (reaches_trans (halts_on_stack hva _)
                (reaches_trans (reaches_of_steps 1 (bin_final hevM))
                  (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl _ ρ tb _))))))
      refine obsRefines_of_reaches hreachL
        (reaches_of_steps 4 (bin_head .ModInteger π ρ tb _)) ?_
      refine obsRefines_of_continuation ?_
      intro vb hvb
      obtain ⟨ib, rfl, hib_ok, hib_E⟩ := boundedIntVal_sound PF_produces 64 Γ b hb hF hd htb hvb
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer ib), .VCon (.Integer (ia * k))] =
          some (.VCon (.Integer (ia * k + ib))) := eval_add_ok hmul_ok hib_ok
      obtain ⟨r, hevM1, hevM2⟩ := eval_mod_mul_add_ok hia_ok hia_E hib_ok hib_E hk hk'_ne hk' hdvd
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevA))
          (right_literal_finish (b := .ModInteger) rfl hevM1))
        (right_literal_finish (b := .ModInteger) rfl hevM2)
        (obsRefines_refl _)
  · -- b + (a*k)
    simp only [↓reduceIte] at htadd hfresh
    obtain ⟨tb, tmul, htb, htmul, rfl⟩ := lowerTotalExpr_binary htadd
    refine ⟨.Apply (.Apply (.Builtin .ModInteger) tb) (.Constant (.Integer k', .AtomicType .TypeInteger)),
      by simp [lowerTotalExpr_intBinApp, htb, lowerTotalExpr_intLit], ?_⟩
    intro ρ π henv hlen hπ hF
    have hreachL : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ModInteger)
          (.Apply (.Apply (.Builtin .AddInteger) tb) tmul))
          (.Constant (.Integer k', .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .AddInteger [] (expectedArgs .AddInteger)) ::
          .arg tmul ρ ::
          .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
          .arg (.Constant (.Integer k', .AtomicType .TypeInteger)) ρ :: π) ρ tb) :=
      reaches_trans (reaches_of_steps 4 (bin_head .ModInteger π ρ _ _))
        (reaches_of_steps 4 (bin_head .AddInteger _ ρ tb tmul))
    refine obsRefines_of_reaches hreachL
      (reaches_of_steps 4 (bin_head .ModInteger π ρ tb _)) ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨ib, rfl, hib_ok, hib_E⟩ := boundedIntVal_sound PF_produces 64 Γ b hb hF hd htb hvb
    cases mulSwap
    · simp only [Bool.false_eq_true, ↓reduceIte] at htmul hfresh
      simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
      have hfa : freshIn env a = true := hfresh.1.2.2.1.2
      obtain ⟨ta, tk, hta, htk, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
        (wellSized_of_wellFormed henv) hta
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer k), .VCon (.Integer ia)] =
          some (.VCon (.Integer (ia * k))) := eval_mul_ok hia_ok hk_ok
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer (ia * k)), .VCon (.Integer ib)] =
          some (.VCon (.Integer (ia * k + ib))) := by
        rw [eval_add_ok hib_ok hmul_ok, Int.add_comm]
      obtain ⟨r, hevM1, hevM2⟩ := eval_mod_mul_add_ok hia_ok hia_E hib_ok hib_E hk hk'_ne hk' hdvd
      have hfinL : Reaches
          (.ret (.funV (.VBuiltin .AddInteger [] (expectedArgs .AddInteger)) ::
            .arg (.Apply (.Apply (.Builtin .MultiplyInteger) ta)
              (.Constant (.Integer k, .AtomicType .TypeInteger))) ρ ::
            .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
            .arg (.Constant (.Integer k', .AtomicType .TypeInteger)) ρ :: π)
            (.VCon (.Integer ib)))
          (.ret π (.VCon (.Integer r))) :=
        reaches_trans (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl _ ρ _ _))
          (reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ ta _))
            (reaches_trans (halts_on_stack hva _)
              (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
                (reaches_trans (reaches_of_steps 1 (bin_final hevA))
                  (right_literal_finish (b := .ModInteger) rfl hevM1)))))
      exact obsRefines_of_reaches hfinL
        (right_literal_finish (b := .ModInteger) rfl hevM2)
        (obsRefines_refl _)
    · simp only [↓reduceIte] at htmul hfresh
      simp only [freshIn, intBinApp, intLit, Bool.and_eq_true] at hfresh
      have hfa : freshIn env a = true := hfresh.1.2.2.2
      obtain ⟨tk, ta, htk, hta, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
        (wellSized_of_wellFormed henv) hta
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ia), .VCon (.Integer k)] =
          some (.VCon (.Integer (ia * k))) := by
        rw [eval_mul_ok hk_ok hia_ok, Int.mul_comm]
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer (ia * k)), .VCon (.Integer ib)] =
          some (.VCon (.Integer (ia * k + ib))) := by
        rw [eval_add_ok hib_ok hmul_ok, Int.add_comm]
      obtain ⟨r, hevM1, hevM2⟩ := eval_mod_mul_add_ok hia_ok hia_E hib_ok hib_E hk hk'_ne hk' hdvd
      have hfinL : Reaches
          (.ret (.funV (.VBuiltin .AddInteger [] (expectedArgs .AddInteger)) ::
            .arg (.Apply (.Apply (.Builtin .MultiplyInteger)
              (.Constant (.Integer k, .AtomicType .TypeInteger))) ta) ρ ::
            .funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
            .arg (.Constant (.Integer k', .AtomicType .TypeInteger)) ρ :: π)
            (.VCon (.Integer ib)))
          (.ret π (.VCon (.Integer r))) :=
        reaches_trans (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl _ ρ _ _))
          (reaches_trans (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k ta)
            (reaches_trans (halts_on_stack hva _)
              (reaches_trans (reaches_of_steps 1 (bin_final hevM))
                (reaches_trans (reaches_of_steps 1 (bin_final hevA))
                  (right_literal_finish (b := .ModInteger) rfl hevM1)))))
      exact obsRefines_of_reaches hfinL
        (right_literal_finish (b := .ModInteger) rfl hevM2)
        (obsRefines_refl _)

/-- Rule 4b: `DivideInteger (AddInteger (MultiplyInteger a k) b) k` (all 4 `Add`/`Mul` orders)
    ⟶ `a` when `0 < k`, `0 ≤ b < k`, and `boundedIntVal 64 Γ a = true`. -/
theorem div_mul_add_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a : Expr} {k b : Int} (addSwap mulSwap : Bool)
    (ha : boundedIntVal 64 Γ a = true)
    (hk_pos : 0 < k) (hk : k.natAbs < 2 ^ 64)
    (hb0 : 0 ≤ b) (hbk : b < k) (hb : b.natAbs < 2 ^ 64) :
    FactRel G PF Γ
      (intBinApp .DivideInteger
        (let mulExpr := if mulSwap then intBinApp .MultiplyInteger (intLit k) a
                        else intBinApp .MultiplyInteger a (intLit k)
         if addSwap then intBinApp .AddInteger (intLit b) mulExpr
         else intBinApp .AddInteger mulExpr (intLit b))
        (intLit k))
      a := by
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  have hb_ok : cIntegerOk sv b = true := cIntegerOk_of_natAbs_lt sv b hb
  intro env t hG hd hfresh hkB hsc hlow
  obtain ⟨tadd, tk', htadd, htk', rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk'; cases htk'
  cases addSwap
  · simp only [Bool.false_eq_true, ↓reduceIte] at htadd
    obtain ⟨tmul, tb, htmul, htb, rfl⟩ := lowerTotalExpr_binary htadd
    rw [lowerTotalExpr_intLit] at htb; cases htb
    cases mulSwap
    · simp only [Bool.false_eq_true, ↓reduceIte] at htmul
      obtain ⟨ta, tk, hta, htk, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      refine ⟨ta, hta, ?_⟩
      intro ρ π henv hlen hπ hF
      have hreachL : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .DivideInteger)
            (.Apply (.Apply (.Builtin .AddInteger)
              (.Apply (.Apply (.Builtin .MultiplyInteger) ta)
                (.Constant (.Integer k, .AtomicType .TypeInteger))))
              (.Constant (.Integer b, .AtomicType .TypeInteger))))
            (.Constant (.Integer k, .AtomicType .TypeInteger))))
          (.compute (.funV (.VBuiltin .MultiplyInteger [] (expectedArgs .MultiplyInteger)) ::
            .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ ::
            .funV (.VBuiltin .AddInteger [] (expectedArgs .AddInteger)) ::
            .arg (.Constant (.Integer b, .AtomicType .TypeInteger)) ρ ::
            .funV (.VBuiltin .DivideInteger [] (expectedArgs .DivideInteger)) ::
            .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ ta) :=
        reaches_trans (reaches_of_steps 4 (bin_head .DivideInteger π ρ _ _))
          (reaches_trans (reaches_of_steps 4 (bin_head .AddInteger _ ρ _ _))
            (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ ta _)))
      refine obsRefines_of_reaches hreachL (reaches_refl _) ?_
      refine obsRefines_of_continuation ?_
      intro va hva
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer k), .VCon (.Integer ia)] =
          some (.VCon (.Integer (ia * k))) := eval_mul_ok hia_ok hk_ok
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer b), .VCon (.Integer (ia * k))] =
          some (.VCon (.Integer (ia * k + b))) := eval_add_ok hmul_ok hb_ok
      have hevD := eval_div_mul_add_ok hia_E hk_pos hk hb0 hbk hb
      exact obsRefines_of_reaches
        (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
          (reaches_trans (right_literal_finish (b := .AddInteger) rfl hevA)
            (right_literal_finish (b := .DivideInteger) rfl hevD)))
        (reaches_refl _)
        (obsRefines_refl _)
    · simp only [↓reduceIte] at htmul
      obtain ⟨tk, ta, htk, hta, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      refine ⟨ta, hta, ?_⟩
      intro ρ π henv hlen hπ hF
      have hreachL : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .DivideInteger)
            (.Apply (.Apply (.Builtin .AddInteger)
              (.Apply (.Apply (.Builtin .MultiplyInteger)
                (.Constant (.Integer k, .AtomicType .TypeInteger))) ta))
              (.Constant (.Integer b, .AtomicType .TypeInteger))))
            (.Constant (.Integer k, .AtomicType .TypeInteger))))
          (.compute (.funV (.VBuiltin .MultiplyInteger [.VCon (.Integer k)] (.one .argV)) ::
            .funV (.VBuiltin .AddInteger [] (expectedArgs .AddInteger)) ::
            .arg (.Constant (.Integer b, .AtomicType .TypeInteger)) ρ ::
            .funV (.VBuiltin .DivideInteger [] (expectedArgs .DivideInteger)) ::
            .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ ta) :=
        reaches_trans (reaches_of_steps 4 (bin_head .DivideInteger π ρ _ _))
          (reaches_trans (reaches_of_steps 4 (bin_head .AddInteger _ ρ _ _))
            (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k ta))
      refine obsRefines_of_reaches hreachL (reaches_refl _) ?_
      refine obsRefines_of_continuation ?_
      intro va hva
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ia), .VCon (.Integer k)] =
          some (.VCon (.Integer (ia * k))) := by
        rw [eval_mul_ok hk_ok hia_ok, Int.mul_comm]
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer b), .VCon (.Integer (ia * k))] =
          some (.VCon (.Integer (ia * k + b))) := eval_add_ok hmul_ok hb_ok
      have hevD := eval_div_mul_add_ok hia_E hk_pos hk hb0 hbk hb
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevM))
          (reaches_trans (right_literal_finish (b := .AddInteger) rfl hevA)
            (right_literal_finish (b := .DivideInteger) rfl hevD)))
        (reaches_refl _)
        (obsRefines_refl _)
  · simp only [↓reduceIte] at htadd
    obtain ⟨tb, tmul, htb, htmul, rfl⟩ := lowerTotalExpr_binary htadd
    rw [lowerTotalExpr_intLit] at htb; cases htb
    cases mulSwap
    · simp only [Bool.false_eq_true, ↓reduceIte] at htmul
      obtain ⟨ta, tk, hta, htk, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      refine ⟨ta, hta, ?_⟩
      intro ρ π henv hlen hπ hF
      have hreachL : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .DivideInteger)
            (.Apply (.Apply (.Builtin .AddInteger)
              (.Constant (.Integer b, .AtomicType .TypeInteger)))
              (.Apply (.Apply (.Builtin .MultiplyInteger) ta)
                (.Constant (.Integer k, .AtomicType .TypeInteger)))))
            (.Constant (.Integer k, .AtomicType .TypeInteger))))
          (.compute (.funV (.VBuiltin .MultiplyInteger [] (expectedArgs .MultiplyInteger)) ::
            .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ ::
            .funV (.VBuiltin .AddInteger [.VCon (.Integer b)] (.one .argV)) ::
            .funV (.VBuiltin .DivideInteger [] (expectedArgs .DivideInteger)) ::
            .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ ta) :=
        reaches_trans (reaches_of_steps 4 (bin_head .DivideInteger π ρ _ _))
          (reaches_trans (left_literal_reaches (b := .AddInteger) rfl _ ρ b _)
            (reaches_of_steps 4 (bin_head .MultiplyInteger _ ρ ta _)))
      refine obsRefines_of_reaches hreachL (reaches_refl _) ?_
      refine obsRefines_of_continuation ?_
      intro va hva
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer k), .VCon (.Integer ia)] =
          some (.VCon (.Integer (ia * k))) := eval_mul_ok hia_ok hk_ok
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer (ia * k)), .VCon (.Integer b)] =
          some (.VCon (.Integer (ia * k + b))) := by
        rw [eval_add_ok hb_ok hmul_ok, Int.add_comm]
      have hevD := eval_div_mul_add_ok hia_E hk_pos hk hb0 hbk hb
      exact obsRefines_of_reaches
        (reaches_trans (right_literal_finish (b := .MultiplyInteger) rfl hevM)
          (reaches_trans (reaches_of_steps 1 (bin_final hevA))
            (right_literal_finish (b := .DivideInteger) rfl hevD)))
        (reaches_refl _)
        (obsRefines_refl _)
    · simp only [↓reduceIte] at htmul
      obtain ⟨tk, ta, htk, hta, rfl⟩ := lowerTotalExpr_binary htmul
      rw [lowerTotalExpr_intLit] at htk; cases htk
      refine ⟨ta, hta, ?_⟩
      intro ρ π henv hlen hπ hF
      have hreachL : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .DivideInteger)
            (.Apply (.Apply (.Builtin .AddInteger)
              (.Constant (.Integer b, .AtomicType .TypeInteger)))
              (.Apply (.Apply (.Builtin .MultiplyInteger)
                (.Constant (.Integer k, .AtomicType .TypeInteger))) ta)))
            (.Constant (.Integer k, .AtomicType .TypeInteger))))
          (.compute (.funV (.VBuiltin .MultiplyInteger [.VCon (.Integer k)] (.one .argV)) ::
            .funV (.VBuiltin .AddInteger [.VCon (.Integer b)] (.one .argV)) ::
            .funV (.VBuiltin .DivideInteger [] (expectedArgs .DivideInteger)) ::
            .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ ta) :=
        reaches_trans (reaches_of_steps 4 (bin_head .DivideInteger π ρ _ _))
          (reaches_trans (left_literal_reaches (b := .AddInteger) rfl _ ρ b _)
            (left_literal_reaches (b := .MultiplyInteger) rfl _ ρ k ta))
      refine obsRefines_of_reaches hreachL (reaches_refl _) ?_
      refine obsRefines_of_continuation ?_
      intro va hva
      obtain ⟨ia, rfl, hia_ok, hia_E⟩ := boundedIntVal_sound PF_produces 64 Γ a ha hF hd hta hva
      have hmul_ok : cIntegerOk sv (ia * k) = true :=
        cIntegerOk_mul_of_bounded hia_E (fun _ => hk)
      have hevM : evalBuiltin .MultiplyInteger [.VCon (.Integer ia), .VCon (.Integer k)] =
          some (.VCon (.Integer (ia * k))) := by
        rw [eval_mul_ok hk_ok hia_ok, Int.mul_comm]
      have hevA : evalBuiltin .AddInteger [.VCon (.Integer (ia * k)), .VCon (.Integer b)] =
          some (.VCon (.Integer (ia * k + b))) := by
        rw [eval_add_ok hb_ok hmul_ok, Int.add_comm]
      have hevD := eval_div_mul_add_ok hia_E hk_pos hk hb0 hbk hb
      exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 (bin_final hevM))
          (reaches_trans (reaches_of_steps 1 (bin_final hevA))
            (right_literal_finish (b := .DivideInteger) rfl hevD)))
        (reaches_refl _)
        (obsRefines_refl _)

/-! ## Freshness preservation -/

omit sv in
theorem matchAddBoundedLit_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchAddBoundedLit Γ e = some (x, c1)) (hf : freshIn avoid e = true) :
    freshIn avoid x = true := by
  obtain ⟨rfl | rfl, _, _⟩ := matchAddBoundedLit_some h <;>
    simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  · exact hf.1.2
  · exact hf.2

omit sv in
theorem matchSubLeftBoundedLit_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchSubLeftBoundedLit Γ e = some (c1, x)) (hf : freshIn avoid e = true) :
    freshIn avoid x = true := by
  obtain ⟨rfl, _, _⟩ := matchSubLeftBoundedLit_some h
  simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  exact hf.2

omit sv in
theorem matchSubRightBoundedLit_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {e x : Expr} {c1 : Int}
    (h : matchSubRightBoundedLit Γ e = some (x, c1)) (hf : freshIn avoid e = true) :
    freshIn avoid x = true := by
  obtain ⟨rfl, _, _⟩ := matchSubRightBoundedLit_some h
  simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  exact hf.1.2

omit sv in
theorem matchModMulAdd_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {k' : Int} {e b : Expr}
    (h : matchModMulAdd Γ k' e = some b) (hf : freshIn avoid e = true) :
    freshIn avoid b = true := by
  obtain ⟨_, a, k, _, _, _, _, _, hform⟩ := matchModMulAdd_some h
  rcases hform with rfl | rfl | rfl | rfl <;>
    simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  · exact hf.2
  · exact hf.2
  · exact hf.1.2
  · exact hf.1.2

omit sv in
theorem matchDivMulAdd_fresh {avoid : List VarId} {Γ : List (VarId × Expr)} {k' : Int} {e a : Expr}
    (h : matchDivMulAdd Γ k' e = some a) (hf : freshIn avoid e = true) :
    freshIn avoid a = true := by
  obtain ⟨_, b, _, _, _, hform⟩ := matchDivMulAdd_some h
  rcases hform with rfl | rfl | rfl | rfl <;>
    simp only [intBinApp, freshIn, Bool.and_eq_true] at hf
  · exact hf.1.2.1.2
  · exact hf.1.2.2
  · exact hf.2.1.2
  · exact hf.2.2

omit sv in
theorem intSignParityRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (intSignParityRewrite Γ e) = true := by
  unfold intSignParityRewrite
  split
  · rename_i builtin left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    have horig : freshIn avoid (.App (.App (.Builtin builtin) left) right) = true := by
      simp [freshIn, hfl, hfr]
    cases builtin <;> dsimp only
    all_goals try exact horig
    · -- AddInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        cases hms : matchSubLeftBoundedLit Γ left with
        | none => dsimp only; exact horig
        | some p =>
          dsimp only
          cases hbc : boundedIntConst (p.1 + c2) with
          | none => dsimp only; exact horig
          | some c' =>
            obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
            exact intBinApp_fresh (by simp [intLit, freshIn]) (matchSubLeftBoundedLit_fresh hms hfl)
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact horig
        | some c2 =>
          dsimp only
          cases hms : matchSubLeftBoundedLit Γ right with
          | none => dsimp only; exact horig
          | some p =>
            dsimp only
            cases hbc : boundedIntConst (p.1 + c2) with
            | none => dsimp only; exact horig
            | some c' =>
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (by simp [intLit, freshIn]) (matchSubLeftBoundedLit_fresh hms hfr)
    · -- SubtractInteger
      cases hbl : asBoundedIntLit left with
      | some c2 =>
        dsimp only
        cases hma : matchAddBoundedLit Γ right with
        | some p =>
          dsimp only
          cases hbc : boundedIntConst (c2 - p.2) with
          | none => dsimp only; exact horig
          | some c' =>
            obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
            exact intBinApp_fresh (by simp [intLit, freshIn]) (matchAddBoundedLit_fresh hma hfr)
        | none =>
          dsimp only
          cases hmsl : matchSubLeftBoundedLit Γ right with
          | some p =>
            dsimp only
            cases hbc : boundedIntConst (c2 - p.1) with
            | none => dsimp only; exact horig
            | some c' =>
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (by simp [intLit, freshIn]) (matchSubLeftBoundedLit_fresh hmsl hfr)
          | none =>
            dsimp only
            cases hmsr : matchSubRightBoundedLit Γ right with
            | none => dsimp only; exact horig
            | some p =>
              dsimp only
              cases hbc : boundedIntConst (c2 + p.2) with
              | none => dsimp only; exact horig
              | some c' =>
                obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                exact intBinApp_fresh (by simp [intLit, freshIn]) (matchSubRightBoundedLit_fresh hmsr hfr)
      | none =>
        dsimp only
        cases hbr : asBoundedIntLit right with
        | none => dsimp only; exact horig
        | some c2 =>
          dsimp only
          cases hms : matchSubLeftBoundedLit Γ left with
          | none => dsimp only; exact horig
          | some p =>
            dsimp only
            cases hbc : boundedIntConst (p.1 - c2) with
            | none => dsimp only; exact horig
            | some c' =>
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (by simp [intLit, freshIn]) (matchSubLeftBoundedLit_fresh hms hfl)
    · -- MultiplyInteger
      cases hbr : asBoundedIntLit right with
      | some c =>
        dsimp only
        cases hm : matchZeroNeg left with
        | none => dsimp only; exact horig
        | some x =>
          dsimp only
          split
          · cases hbc : boundedIntConst (-c) with
            | none => dsimp only; exact horig
            | some nc =>
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (matchZeroNeg_fresh hm hfl) (by simp [intLit, freshIn])
          · exact horig
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact horig
        | some c =>
          dsimp only
          cases hm : matchZeroNeg right with
          | none => dsimp only; exact horig
          | some x =>
            dsimp only
            split
            · cases hbc : boundedIntConst (-c) with
              | none => dsimp only; exact horig
              | some nc =>
                obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                exact intBinApp_fresh (matchZeroNeg_fresh hm hfr) (by simp [intLit, freshIn])
            · exact horig
    · -- DivideInteger
      cases hr : asPosBoundedIntLit right with
      | none => dsimp only; exact horig
      | some k' =>
        dsimp only
        cases hm : matchDivMulAdd Γ k' left with
        | none => dsimp only; exact horig
        | some a => exact matchDivMulAdd_fresh hm hfl
    · -- ModInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact horig
      | some k' =>
        dsimp only
        cases hm : matchModMulAdd Γ k' left with
        | none => dsimp only; exact horig
        | some b => exact intBinApp_fresh (matchModMulAdd_fresh hm hfl) hfr
    · -- EqualsInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        cases hms : matchSubLeftBoundedLit Γ left with
        | none => dsimp only; exact horig
        | some p =>
          dsimp only
          cases hbc : boundedIntConst (p.1 - c2) with
          | none => dsimp only; exact horig
          | some c' =>
            obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
            exact intBinApp_fresh (matchSubLeftBoundedLit_fresh hms hfl) (by simp [intLit, freshIn])
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact horig
        | some c2 =>
          dsimp only
          cases hms : matchSubLeftBoundedLit Γ right with
          | none => dsimp only; exact horig
          | some p =>
            dsimp only
            cases hbc : boundedIntConst (p.1 - c2) with
            | none => dsimp only; exact horig
            | some c' =>
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              exact intBinApp_fresh (matchSubLeftBoundedLit_fresh hms hfr) (by simp [intLit, freshIn])
    all_goals
      -- LessThanInteger, LessThanEqualsInteger
      (cases hbr : asBoundedIntLit right with
       | some c2 =>
         dsimp only
         cases hms : matchSubLeftBoundedLit Γ left with
         | none => dsimp only; exact horig
         | some p =>
           dsimp only
           cases hbc : boundedIntConst (p.1 - c2) with
           | none => dsimp only; exact horig
           | some c' =>
             obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
             exact intBinApp_fresh (by simp [intLit, freshIn]) (matchSubLeftBoundedLit_fresh hms hfl)
       | none =>
         dsimp only
         cases hbl : asBoundedIntLit left with
         | none => dsimp only; exact horig
         | some c2 =>
           dsimp only
           cases hms : matchSubLeftBoundedLit Γ right with
           | none => dsimp only; exact horig
           | some p =>
             dsimp only
             cases hbc : boundedIntConst (p.1 - c2) with
             | none => dsimp only; exact horig
             | some c' =>
               obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
               exact intBinApp_fresh (matchSubLeftBoundedLit_fresh hms hfr) (by simp [intLit, freshIn]))
  · exact hf

omit sv in
mutual
  theorem intSignParityWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (intSignParityWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [intSignParityWalk]
      exact intSignParityBindings_fresh body
        (fun Γ' avoid' hf' => intSignParityWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => intSignParityWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [intSignParityWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intSignParityWalk_fresh b (envCleared x Γ) (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [intSignParityWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intSignParityWalk_fresh b (envCleared x Γ) (x :: avoid) hf.2⟩
    | .App f a =>
      rw [intSignParityWalk]
      apply intSignParityRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨intSignParityWalk_fresh f Γ avoid hf.1, intSignParityWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [intSignParityWalk]
      simp only [freshIn] at hf ⊢
      exact intSignParityWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [intSignParityWalk]
      simp only [freshIn] at hf ⊢
      exact intSignParityWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [intSignParityWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intSignParityWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [intSignParityWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨intSignParityWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intSignParityWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error => rw [intSignParityWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem intSignParityBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (intSignParityWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (intSignParityWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (intSignParityBindings Γ bindings).1
            (intSignParityWalk (intSignParityBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [intSignParityBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [intSignParityBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        intSignParityBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, intSignParityWalk Γ r) :: envCleared x Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

/-! ## `FactRel` soundness of `intSignParityRewrite` and `intSignParityWalk` -/

theorem intSignParityRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (intSignParityRewrite Γ e) := by
  unfold intSignParityRewrite
  split
  · rename_i builtin left right
    cases builtin
    all_goals try exact FactRel.refl _ _ _ _
    all_goals dsimp only
    · -- AddInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
        cases hms : matchSubLeftBoundedLit Γ left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some p =>
          obtain ⟨c1, x⟩ := p
          dsimp only
          cases hbc : boundedIntConst (c1 + c2) with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some c' =>
            dsimp only
            obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
            obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
            refine reassoc_sub_left_c2_factRel (G := G) rfl hx hc1 hc2 hc' fun ix hix_ok hix_E => ?_
            have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
            have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
            have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 + c2) hc'
            have h1_ok := cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
            refine ⟨_, _, eval_sub_ok hc1_ok hix_ok, eval_add_ok h1_ok hc2_ok, ?_⟩
            rw [eval_sub_ok hc'_ok hix_ok, show (c1 + c2) - ix = (c1 - ix) + c2 by omega]
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some c2 =>
          dsimp only
          obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
          cases hms : matchSubLeftBoundedLit Γ right with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some p =>
            obtain ⟨c1, x⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c1 + c2) with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
              simpa using reassoc_left_c2_factRel (G := G) (outerOp := .AddInteger)
                (innerOp := .SubtractInteger) (rhsOp := .SubtractInteger) true rfl rfl rfl hx
                fun ix hix_ok hix_E => by
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 + c2) hc'
                have h1_ok := cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
                refine ⟨_, _, eval_sub_ok hc1_ok hix_ok, eval_add_ok hc2_ok h1_ok, ?_⟩
                rw [eval_sub_ok hc'_ok hix_ok, show (c1 + c2) - ix = c2 + (c1 - ix) by omega]
    · -- SubtractInteger
      cases hbl : asBoundedIntLit left with
      | some c2 =>
        dsimp only
        obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
        cases hma : matchAddBoundedLit Γ right with
        | some p =>
          obtain ⟨x, c1⟩ := p
          dsimp only
          cases hbc : boundedIntConst (c2 - c1) with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some c' =>
            dsimp only
            obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
            obtain ⟨rfl | rfl, hc1, hx⟩ := matchAddBoundedLit_some hma
            · simpa using reassoc_left_c2_factRel (G := G) (outerOp := .SubtractInteger)
                (innerOp := .AddInteger) (rhsOp := .SubtractInteger) false rfl rfl rfl hx
                fun ix hix_ok hix_E => by
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
                have h1_ok := cIntegerOk_add_of_bounded hix_E (fun _ => hc1)
                refine ⟨_, _, eval_add_ok hix_ok hc1_ok, eval_sub_ok hc2_ok h1_ok, ?_⟩
                rw [eval_sub_ok hc'_ok hix_ok, show (c2 - c1) - ix = c2 - (ix + c1) by omega]
            · simpa using reassoc_left_c2_factRel (G := G) (outerOp := .SubtractInteger)
                (innerOp := .AddInteger) (rhsOp := .SubtractInteger) true rfl rfl rfl hx
                fun ix hix_ok hix_E => by
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
                have h1_ok := cIntegerOk_add_of_bounded (fun _ => hc1) hix_E
                refine ⟨_, _, eval_add_ok hc1_ok hix_ok, eval_sub_ok hc2_ok h1_ok, ?_⟩
                rw [eval_sub_ok hc'_ok hix_ok, show (c2 - c1) - ix = c2 - (c1 + ix) by omega]
        | none =>
          dsimp only
          cases hmsl : matchSubLeftBoundedLit Γ right with
          | some p =>
            obtain ⟨c1, x⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c2 - c1) with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hmsl
              simpa using reassoc_left_c2_factRel (G := G) (outerOp := .SubtractInteger)
                (innerOp := .SubtractInteger) (rhsOp := .AddInteger) true rfl rfl rfl hx
                fun ix hix_ok hix_E => by
                have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 - c1) hc'
                have h1_ok := cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
                refine ⟨_, _, eval_sub_ok hc1_ok hix_ok, eval_sub_ok hc2_ok h1_ok, ?_⟩
                rw [eval_add_ok hc'_ok hix_ok, show (c2 - c1) + ix = c2 - (c1 - ix) by omega]
          | none =>
            dsimp only
            cases hmsr : matchSubRightBoundedLit Γ right with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some p =>
              obtain ⟨x, c1⟩ := p
              dsimp only
              cases hbc : boundedIntConst (c2 + c1) with
              | none => dsimp only; exact FactRel.refl _ _ _ _
              | some c' =>
                dsimp only
                obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
                obtain ⟨rfl, hc1, hx⟩ := matchSubRightBoundedLit_some hmsr
                simpa using reassoc_left_c2_factRel (G := G) (outerOp := .SubtractInteger)
                  (innerOp := .SubtractInteger) (rhsOp := .SubtractInteger) false rfl rfl rfl hx
                  fun ix hix_ok hix_E => by
                  have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
                  have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
                  have hc'_ok := cIntegerOk_of_natAbs_lt sv (c2 + c1) hc'
                  have h1_ok := cIntegerOk_sub_of_bounded hix_E (fun _ => hc1)
                  refine ⟨_, _, eval_sub_ok hix_ok hc1_ok, eval_sub_ok hc2_ok h1_ok, ?_⟩
                  rw [eval_sub_ok hc'_ok hix_ok, show (c2 + c1) - ix = c2 - (ix - c1) by omega]
      | none =>
        dsimp only
        cases hbr : asBoundedIntLit right with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some c2 =>
          dsimp only
          obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
          cases hms : matchSubLeftBoundedLit Γ left with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some p =>
            obtain ⟨c1, x⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c1 - c2) with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
              refine reassoc_sub_left_c2_factRel (G := G) rfl hx hc1 hc2 hc' fun ix hix_ok hix_E => ?_
              have hc1_ok := cIntegerOk_of_natAbs_lt sv c1 hc1
              have hc2_ok := cIntegerOk_of_natAbs_lt sv c2 hc2
              have hc'_ok := cIntegerOk_of_natAbs_lt sv (c1 - c2) hc'
              have h1_ok := cIntegerOk_sub_of_bounded (fun _ => hc1) hix_E
              refine ⟨_, _, eval_sub_ok hc1_ok hix_ok, eval_sub_ok h1_ok hc2_ok, ?_⟩
              rw [eval_sub_ok hc'_ok hix_ok, show (c1 - c2) - ix = (c1 - ix) - c2 by omega]
    · -- MultiplyInteger
      cases hbr : asBoundedIntLit right with
      | some c =>
        dsimp only
        obtain ⟨rfl, hc⟩ := asBoundedIntLit_some hbr
        cases hm : matchZeroNeg left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some x =>
          dsimp only
          split
          · rename_i hx
            cases hbc : boundedIntConst (-c) with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some nc =>
              dsimp only
              obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
              rw [matchZeroNeg_some hm]
              simpa using mul_neg_absorb_factRel (G := G) true hx hc
          · exact FactRel.refl _ _ _ _
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some c =>
          dsimp only
          obtain ⟨rfl, hc⟩ := asBoundedIntLit_some hbl
          cases hm : matchZeroNeg right with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some x =>
            dsimp only
            split
            · rename_i hx
              cases hbc : boundedIntConst (-c) with
              | none => dsimp only; exact FactRel.refl _ _ _ _
              | some nc =>
                dsimp only
                obtain ⟨rfl, _⟩ := boundedIntConst_some hbc
                rw [matchZeroNeg_some hm]
                simpa using mul_neg_absorb_factRel (G := G) false hx hc
            · exact FactRel.refl _ _ _ _
    · -- DivideInteger
      cases hr : asPosBoundedIntLit right with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some k' =>
        dsimp only
        cases hm : matchDivMulAdd Γ k' left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some a =>
          dsimp only
          obtain ⟨hr_eq, hk'_pos, hk'_lt⟩ := asPosBoundedIntLit_eq hr
          have hk'_abs : k'.natAbs < 2 ^ 64 := by omega
          obtain ⟨ha, b, hbb, hb0, hbk, hform⟩ := matchDivMulAdd_some hm
          rw [hr_eq]
          rcases hform with rfl | rfl | rfl | rfl
          · simpa using div_mul_add_factRel (G := G) false false ha hk'_pos hk'_abs hb0 hbk hbb
          · simpa using div_mul_add_factRel (G := G) false true ha hk'_pos hk'_abs hb0 hbk hbb
          · simpa using div_mul_add_factRel (G := G) true false ha hk'_pos hk'_abs hb0 hbk hbb
          · simpa using div_mul_add_factRel (G := G) true true ha hk'_pos hk'_abs hb0 hbk hbb
    · -- ModInteger
      cases hr : asNonZeroBoundedIntLit right with
      | none => dsimp only; exact FactRel.refl _ _ _ _
      | some k' =>
        dsimp only
        cases hm : matchModMulAdd Γ k' left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some b =>
          dsimp only
          obtain ⟨hr_eq, hk'_ne, hk'_abs⟩ := asNonZeroBoundedIntLit_eq hr
          obtain ⟨hb, a, k, ha, htot, _, hk, hdvd, hform⟩ := matchModMulAdd_some hm
          rw [hr_eq]
          rcases hform with rfl | rfl | rfl | rfl
          · simpa using mod_mul_add_factRel (G := G) false false ha htot hb hk hk'_ne hk'_abs hdvd
          · simpa using mod_mul_add_factRel (G := G) false true ha htot hb hk hk'_ne hk'_abs hdvd
          · simpa using mod_mul_add_factRel (G := G) true false ha htot hb hk hk'_ne hk'_abs hdvd
          · simpa using mod_mul_add_factRel (G := G) true true ha htot hb hk hk'_ne hk'_abs hdvd
    · -- EqualsInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
        cases hms : matchSubLeftBoundedLit Γ left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some p =>
          obtain ⟨c1, x⟩ := p
          dsimp only
          cases hbc : boundedIntConst (c1 - c2) with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some c' =>
            dsimp only
            obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
            obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
            simpa using cmp_sub_left_factRel (G := G) (b := .EqualsInteger) rfl true false hx hc1 hc2 hc' rfl
              (fun ix => by simpa [evalCmpBool] using evalCmpBool_sub_left_left (b := .EqualsInteger) rfl c1 ix c2)
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some c2 =>
          dsimp only
          obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
          cases hms : matchSubLeftBoundedLit Γ right with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some p =>
            obtain ⟨c1, x⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c1 - c2) with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
              simpa using cmp_sub_left_factRel (G := G) (b := .EqualsInteger) rfl false false hx hc1 hc2 hc' rfl
                (fun ix => by simpa using evalCmpBool_sub_left_right (b := .EqualsInteger) rfl c1 ix c2)
    · -- LessThanInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
        cases hms : matchSubLeftBoundedLit Γ left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some p =>
          obtain ⟨c1, x⟩ := p
          dsimp only
          cases hbc : boundedIntConst (c1 - c2) with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some c' =>
            dsimp only
            obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
            obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
            simpa using cmp_sub_left_factRel (G := G) (b := .LessThanInteger) rfl true true hx hc1 hc2 hc' rfl
              (fun ix => by simpa using evalCmpBool_sub_left_left (b := .LessThanInteger) rfl c1 ix c2)
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some c2 =>
          dsimp only
          obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
          cases hms : matchSubLeftBoundedLit Γ right with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some p =>
            obtain ⟨c1, x⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c1 - c2) with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
              simpa using cmp_sub_left_factRel (G := G) (b := .LessThanInteger) rfl false false hx hc1 hc2 hc' rfl
                (fun ix => by simpa using evalCmpBool_sub_left_right (b := .LessThanInteger) rfl c1 ix c2)
    · -- LessThanEqualsInteger
      cases hbr : asBoundedIntLit right with
      | some c2 =>
        dsimp only
        obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbr
        cases hms : matchSubLeftBoundedLit Γ left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some p =>
          obtain ⟨c1, x⟩ := p
          dsimp only
          cases hbc : boundedIntConst (c1 - c2) with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some c' =>
            dsimp only
            obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
            obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
            simpa using cmp_sub_left_factRel (G := G) (b := .LessThanEqualsInteger) rfl true true hx hc1 hc2 hc' rfl
              (fun ix => by simpa using evalCmpBool_sub_left_left (b := .LessThanEqualsInteger) rfl c1 ix c2)
      | none =>
        dsimp only
        cases hbl : asBoundedIntLit left with
        | none => dsimp only; exact FactRel.refl _ _ _ _
        | some c2 =>
          dsimp only
          obtain ⟨rfl, hc2⟩ := asBoundedIntLit_some hbl
          cases hms : matchSubLeftBoundedLit Γ right with
          | none => dsimp only; exact FactRel.refl _ _ _ _
          | some p =>
            obtain ⟨c1, x⟩ := p
            dsimp only
            cases hbc : boundedIntConst (c1 - c2) with
            | none => dsimp only; exact FactRel.refl _ _ _ _
            | some c' =>
              dsimp only
              obtain ⟨rfl, hc'⟩ := boundedIntConst_some hbc
              obtain ⟨rfl, hc1, hx⟩ := matchSubLeftBoundedLit_some hms
              simpa using cmp_sub_left_factRel (G := G) (b := .LessThanEqualsInteger) rfl false false hx hc1 hc2 hc' rfl
                (fun ix => by simpa using evalCmpBool_sub_left_right (b := .LessThanEqualsInteger) rfl c1 ix c2)
  · exact FactRel.refl _ _ _ _

theorem intSignParityBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (intSignParityWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
      freshIn avoid body = true → freshIn avoid (intSignParityWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (intSignParityWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid b.2.1 = true → freshIn avoid (intSignParityWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (intSignParityBindings Γ bindings).1
            (intSignParityWalk (intSignParityBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [intSignParityBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [intSignParityBindings]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := intSignParityBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, intSignParityWalk Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (intSignParityWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem intSignParityWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) PF Γ e (intSignParityWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [intSignParityWalk]
    exact intSignParityBindings_factRel body
      (fun Γ' => intSignParityWalk_factRel body Γ')
      (fun Γ' avoid' hf' => intSignParityWalk_fresh body Γ' avoid' hf')
      bindings
      (fun b _ Γ' => intSignParityWalk_factRel b.2.1 Γ')
      (fun b _ Γ' avoid' hf' => intSignParityWalk_fresh b.2.1 Γ' avoid' hf') Γ
  | .Lam x b =>
    intro env t hG hd hfresh hk hsc hlow
    rw [intSignParityWalk]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    exact (intSignParityWalk_factRel b Γ).lam trivial env t hG hd hfresh hk hsc hlow
  | .Fix f b =>
    intro env t hG hd hfresh hk hsc hlow
    rw [intSignParityWalk]
    cases b with
    | Lam x inner =>
      rw [intSignParityWalk]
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
      exact (intSignParityWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [intSignParityWalk]
    refine ((intSignParityWalk_factRel f Γ).app (intSignParityWalk_factRel a Γ)).trans
      (intSignParityRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨intSignParityWalk_fresh f Γ env hf.1, intSignParityWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [intSignParityWalk]
    exact (intSignParityWalk_factRel b Γ).force
  | .Delay b =>
    rw [intSignParityWalk]
    exact (intSignParityWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [intSignParityWalk]
    exact FactRel.constr
      (listRel_attach_map fields _ fun c _ => intSignParityWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [intSignParityWalk]
    exact FactRel.case (intSignParityWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => intSignParityWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [intSignParityWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.IntegerSignParityAlgebra

namespace Moist.Verified.IntegerSignParityAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.IntegerSignParityAlgebra

/-- `W2-M39` (`simplifyIntSignParity`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyIntSignParity_refines (e : Expr) :
    MIRCtxRefines e (simplifyIntSignParity e) := by
  unfold simplifyIntSignParity
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (intSignParityWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.IntegerSignParityAlgebra
