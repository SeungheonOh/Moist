import Moist.Verified.FundamentalRefines
import Moist.MIR.LowerTotal
import Moist.Verified.HygieneSoundness
import Moist.Verified.AdvancedTraversal
import Moist.Verified.MIR.Hoist
import Moist.MIR.Optimize.Advanced.StaticArgsThird

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of the third-parameter static argument transformation (`staticArgumentsThird`)

For a 3+ argument fixed point `Fix r (λp0. λp1. λp2. B)` where `p2` is invariant across
every recursive call `r arg0 arg1 p2`, the transformation rewrites it to:

  `λp0. λp1. λp2. (Fix r (λp0. λp1. B')) p0 p1`

where `B'` replaces every `r arg0 arg1 p2` with `r arg0' arg1'`.

At the UPLC level, inside the worker bodies under `d` local binders:
* Source environment: `… d, p2, p1, p0, r, s, ρ₁`
* Target environment: `… d, p1, p0, r, s', p2, p1_outer, p0_outer, ρ₂`

`StaticArgsThird.Rel` relates the two bodies, `StaticArgsThird.rel_eval` proves the
fundamental property under `EnvOK`, `StaticArgsThird.body_rel` and
`StaticArgsThird.openRefines_static_third` tie the step-indexed knot, and
`Moist.Verified.StaticArgsThird.staticArgumentsThird_refines` lifts to `MIRCtxRefines`
via `rewriteBottomUp_refines` and `uniqueOptimizationBinders_refines`.
-/

namespace Moist.Verified.StaticArgsThird

open Moist.CEK
open Moist.Plutus.Term (Term Const BuiltinType BuiltinFun)
open Moist.Verified (closedAt closedAtList)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual.SoundnessRefines
open Moist.Verified.Contextual.Guarded

/-! ## The syntactic relation -/

mutual
  /-- `Rel e d t₁ t₂`: `t₂` is `t₁` with the invariant third argument removed, at
      `d` binders below the recursive worker's environment block. -/
  inductive Rel (e : Nat) : Nat → Term → Term → Prop
    | varLow {d i : Nat} : i ≤ d → Rel e d (.Var i) (.Var i)
    | varParam0 {d : Nat} : Rel e d (.Var (d + 3)) (.Var (d + 2))
    | varParam1 {d : Nat} : Rel e d (.Var (d + 2)) (.Var (d + 1))
    | varParam2 {d : Nat} : Rel e d (.Var (d + 1)) (.Var (d + 5))
    | varHigh {d i : Nat} : d + 5 < i → i ≤ d + 5 + e → Rel e d (.Var i) (.Var (i + 2))
    | call {d : Nat} {a₁ a₂ b₁ b₂ : Term} :
        Rel e d a₁ a₂ →
        Rel e d b₁ b₂ →
        Rel e d (.Apply (.Apply (.Apply (.Var (d + 4)) a₁) b₁) (.Var (d + 1)))
          (.Apply (.Apply (.Var (d + 3)) a₂) b₂)
    | constant {d : Nat} {c : Const × BuiltinType} : Rel e d (.Constant c) (.Constant c)
    | builtin {d : Nat} {b : BuiltinFun} : Rel e d (.Builtin b) (.Builtin b)
    | error {d : Nat} : Rel e d .Error .Error
    | lam {d x : Nat} {b₁ b₂ : Term} : Rel e (d + 1) b₁ b₂ → Rel e d (.Lam x b₁) (.Lam x b₂)
    | apply {d : Nat} {f₁ f₂ a₁ a₂ : Term} :
        Rel e d f₁ f₂ → Rel e d a₁ a₂ → Rel e d (.Apply f₁ a₁) (.Apply f₂ a₂)
    | force {d : Nat} {t₁ t₂ : Term} : Rel e d t₁ t₂ → Rel e d (.Force t₁) (.Force t₂)
    | delay {d : Nat} {t₁ t₂ : Term} : Rel e d t₁ t₂ → Rel e d (.Delay t₁) (.Delay t₂)
    | constr {d tag : Nat} {ts₁ ts₂ : List Term} :
        RelList e d ts₁ ts₂ → Rel e d (.Constr tag ts₁) (.Constr tag ts₂)
    | case {d : Nat} {s₁ s₂ : Term} {as₁ as₂ : List Term} :
        Rel e d s₁ s₂ → RelList e d as₁ as₂ → Rel e d (.Case s₁ as₁) (.Case s₂ as₂)

  inductive RelList (e : Nat) : Nat → List Term → List Term → Prop
    | nil {d : Nat} : RelList e d [] []
    | cons {d : Nat} {t₁ t₂ : Term} {ts₁ ts₂ : List Term} :
        Rel e d t₁ t₂ → RelList e d ts₁ ts₂ → RelList e d (t₁ :: ts₁) (t₂ :: ts₂)
end

/-! ## Closedness -/

omit sv in
mutual
  theorem Rel.closedAt {e d : Nat} {t₁ t₂ : Term} (h : Rel e d t₁ t₂) (k : Nat)
      (hc : closedAt (d + 5 + k) t₁ = true) : closedAt (d + 7 + k) t₂ = true := by
    match h with
    | .varLow hi => simp only [Moist.Verified.closedAt, decide_eq_true_eq] at hc ⊢; omega
    | .varParam0 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varParam1 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varParam2 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varHigh _ _ => simp only [Moist.Verified.closedAt, decide_eq_true_eq] at hc ⊢; omega
    | .call ha hb =>
      simp only [Moist.Verified.closedAt, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
      exact ⟨⟨by omega, ha.closedAt k hc.1.1.2⟩, hb.closedAt k hc.1.2⟩
    | .constant | .builtin | .error => simp only [Moist.Verified.closedAt]
    | .lam hb =>
      simp only [Moist.Verified.closedAt] at hc ⊢
      have := hb.closedAt k (by rw [show d + 1 + 5 + k = d + 5 + k + 1 by omega]; exact hc)
      rwa [show d + 1 + 7 + k = d + 7 + k + 1 by omega] at this
    | .apply hf ha =>
      simp only [Moist.Verified.closedAt, Bool.and_eq_true] at hc ⊢
      exact ⟨hf.closedAt k hc.1, ha.closedAt k hc.2⟩
    | .force ht | .delay ht =>
      simp only [Moist.Verified.closedAt] at hc ⊢
      exact ht.closedAt k hc
    | .constr hts =>
      simp only [Moist.Verified.closedAt] at hc ⊢
      exact hts.closedAt k hc
    | .case hs has =>
      simp only [Moist.Verified.closedAt, Bool.and_eq_true] at hc ⊢
      exact ⟨hs.closedAt k hc.1, has.closedAt k hc.2⟩

  theorem RelList.closedAt {e d : Nat} {ts₁ ts₂ : List Term} (h : RelList e d ts₁ ts₂) (k : Nat)
      (hc : closedAtList (d + 5 + k) ts₁ = true) : closedAtList (d + 7 + k) ts₂ = true := by
    match h with
    | .nil => simp only [Moist.Verified.closedAtList]
    | .cons ht hts =>
      simp only [Moist.Verified.closedAtList, Bool.and_eq_true] at hc ⊢
      exact ⟨ht.closedAt k hc.1, hts.closedAt k hc.2⟩
end

/-! ## Environments -/

private abbrev VR := ValueRel Guard.trivial

omit sv in
theorem lookup_extend_succ (ρ : CekEnv) (v : CekValue) (n : Nat) (hn : 0 < n) :
    (ρ.extend v).lookup (n + 1) = ρ.lookup n := by
  match n, hn with
  | m + 1, _ => rfl

omit sv in
theorem lookup_zero (ρ : CekEnv) : ρ.lookup 0 = none := by
  cases ρ <;> rfl

/-- Environments for `Rel e d`:
    - `low`: `1..d` match directly
    - `param0`: source `d + 3` matches target `d + 2`
    - `param1`: source `d + 2` matches target `d + 1`
    - `param2`: source `d + 1` matches target `d + 5`
    - `call`: applying source `d + 4` (`r`) to `v₁`, `w₁`, then `d + 1` (`p2`) refines
      applying target `d + 3` (`r`) to `v₂`, `w₂`
    - `high`: outer `e` slots `d + 5 + j` on source match `d + 7 + j` on target. -/
structure EnvOK (e k d : Nat) (ρ₁ ρ₂ : CekEnv) : Prop where
  low : ∀ n, 0 < n → n ≤ d →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup n = some v₂ ∧ VR k v₁ v₂
  param0 : ∃ v₁ v₂, ρ₁.lookup (d + 3) = some v₁ ∧ ρ₂.lookup (d + 2) = some v₂ ∧ VR k v₁ v₂
  param1 : ∃ v₁ v₂, ρ₁.lookup (d + 2) = some v₁ ∧ ρ₂.lookup (d + 1) = some v₂ ∧ VR k v₁ v₂
  param2 : ∃ v₁ v₂, ρ₁.lookup (d + 1) = some v₁ ∧ ρ₂.lookup (d + 5) = some v₂ ∧ VR k v₁ v₂
  call : ∃ f a₂ g, ρ₁.lookup (d + 4) = some f ∧ ρ₁.lookup (d + 1) = some a₂ ∧
    ρ₂.lookup (d + 3) = some g ∧
    (∀ i ≤ k, ∀ v₁ v₂, VR i v₁ v₂ →
      ∃ fn₁ gn₂ m₁ m₂,
        (∀ π, steps m₁ (.ret (.funV f :: π) v₁) = .ret π fn₁) ∧
        (∀ π, steps m₂ (.ret (.funV g :: π) v₂) = .ret π gn₂) ∧
        (∀ i' ≤ i, ∀ w₁ w₂, VR i' w₁ w₂ →
          ∃ fn₁' m', (∀ π, steps m' (.ret (.funV fn₁ :: π) w₁) = .ret π fn₁') ∧
            (∀ π₁ π₂, StackRel Guard.trivial i' π₁ π₂ →
              ObsRefinesK i' (.ret (.funV fn₁' :: π₁) a₂) (.ret (.funV gn₂ :: π₂) w₂))))
  high : ∀ n, d + 5 < n → n ≤ d + 5 + e →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup (n + 2) = some v₂ ∧ VR k v₁ v₂

theorem EnvOK.mono {e j k d : Nat} {ρ₁ ρ₂ : CekEnv} (hjk : j ≤ k) (h : EnvOK e k d ρ₁ ρ₂) :
    EnvOK e j d ρ₁ ρ₂ := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, ?_, fun n hn hnd => ?_⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.low n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.param0
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.param1
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.param2
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨f, a₂, g, hf, ha₂, hg, hcall⟩ := h.call
    exact ⟨f, a₂, g, hf, ha₂, hg, fun i hi => hcall i (Nat.le_trans hi hjk)⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.high n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩

theorem EnvOK.extend {e k d : Nat} {ρ₁ ρ₂ : CekEnv} {w₁ w₂ : CekValue}
    (h : EnvOK e k d ρ₁ ρ₂) (hw : VR k w₁ w₂) :
    EnvOK e k (d + 1) (ρ₁.extend w₁) (ρ₂.extend w₂) := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, ?_, fun n hn hnd => ?_⟩
  · by_cases h1 : n = 1
    · subst h1; exact ⟨w₁, w₂, rfl, rfl, hw⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [lookup_extend_succ _ _ _ (by omega), lookup_extend_succ _ _ _ (by omega)]
      exact h.low m (by omega) (by omega)
  · rw [show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]
    exact h.param0
  · rw [show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      lookup_extend_succ _ _ _ (by omega)]
    exact h.param1
  · rw [lookup_extend_succ _ _ _ (by omega), show d + 1 + 5 = d + 5 + 1 by omega,
      lookup_extend_succ _ _ _ (by omega)]
    exact h.param2
  · obtain ⟨f, a₂, g, hf, ha₂, hg, hcall⟩ := h.call
    refine ⟨f, a₂, g, ?_, ?_, ?_, hcall⟩
    · rw [show d + 1 + 4 = d + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact hf
    · rw [lookup_extend_succ _ _ _ (by omega)]; exact ha₂
    · rw [show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact hg
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [lookup_extend_succ _ _ _ (by omega), show m + 1 + 2 = (m + 2) + 1 by omega,
      lookup_extend_succ _ _ _ (by omega)]
    exact h.high m (by omega) (by omega)

/-! ## The fundamental property of `Rel` -/

private theorem var_obs {k n m : Nat} {ρ₁ ρ₂ : CekEnv} {v₁ v₂ : CekValue}
    (h₁ : ρ₁.lookup n = some v₁) (h₂ : ρ₂.lookup m = some v₂) (hv : VR k v₁ v₂) :
    Eval Guard.trivial k ρ₁ ρ₂ (.Var n) (.Var m) := by
  refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
  simp only [step, h₁, h₂]
  exact ret_obs (valueRel_mono (by omega) hv) trivial trivial hπ

mutual
  theorem rel_eval {e d : Nat} {t₁ t₂ : Term} (h : Rel e d t₁ t₂) {k : Nat} {ρ₁ ρ₂ : CekEnv}
      (henv : EnvOK e k d ρ₁ ρ₂) : Eval Guard.trivial k ρ₁ ρ₂ t₁ t₂ := by
    match h with
    | .varLow (i := i) hi =>
      by_cases hi0 : i = 0
      · subst hi0
        refine eval_of_step fun j _ _ _ _ _ _ => ?_
        simp only [step, lookup_zero]
        exact obsRefinesK_error_error j
      · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.low i (by omega) hi
        exact var_obs h₁ h₂ hv
    | .varParam0 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.param0
      exact var_obs h₁ h₂ hv
    | .varParam1 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.param1
      exact var_obs h₁ h₂ hv
    | .varParam2 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.param2
      exact var_obs h₁ h₂ hv
    | .varHigh hlo hhi =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.high _ hlo hhi
      exact var_obs h₁ h₂ hv
    | .call (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) ha hb =>
      obtain ⟨f, a₂', g, hf, ha₂', hg, hcall⟩ := henv.call
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      have h₁ : steps 4 (step (.compute π₁ ρ₁
          (.Apply (.Apply (.Apply (.Var (d + 4)) a₁) b₁) (.Var (d + 1))))) =
          .compute (.funV f :: .arg b₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) ρ₁ a₁ := by
        simp only [steps, step, hf]
      have h₂ : steps 3 (step (.compute π₂ ρ₂ (.Apply (.Apply (.Var (d + 3)) a₂) b₂))) =
          .compute (.funV g :: .arg b₂ ρ₂ :: π₂) ρ₂ a₂ := by
        simp only [steps, step, hg]
      refine obsRefinesK_of_steps_left h₁ (obsRefinesK_of_steps_right h₂ ?_)
      have hstk1 : StackRel Guard.trivial j
          (.funV f :: .arg b₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁)
          (.funV g :: .arg b₂ ρ₂ :: π₂) := by
        refine ⟨trivial, trivial, fun i hi v₁ v₂ hv _ _ => ?_⟩
        obtain ⟨fn₁, gn₂, m₁, m₂, hfn₁, hgn₂, hinner⟩ := hcall i (by omega) v₁ v₂ hv
        have hs1 : steps m₁ (.ret (.funV f :: .arg b₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) v₁) =
            .ret (.arg b₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) fn₁ := hfn₁ _
        have hs1' : steps 1 (.ret (.arg b₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) fn₁) =
            .compute (.funV fn₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) ρ₁ b₁ := rfl
        have hs2 : steps m₂ (.ret (.funV g :: .arg b₂ ρ₂ :: π₂) v₂) =
            .ret (.arg b₂ ρ₂ :: π₂) gn₂ := hgn₂ _
        have hs2' : steps 1 (.ret (.arg b₂ ρ₂ :: π₂) gn₂) =
            .compute (.funV gn₂ :: π₂) ρ₂ b₂ := rfl
        refine obsRefinesK_of_steps_left hs1 (obsRefinesK_of_steps_left hs1'
          (obsRefinesK_of_steps_right hs2 (obsRefinesK_of_steps_right hs2' ?_)))
        have hstk2 : StackRel Guard.trivial i
            (.funV fn₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) (.funV gn₂ :: π₂) := by
          refine ⟨trivial, trivial, fun i' hi' w₁ w₂ hw _ _ => ?_⟩
          obtain ⟨fn₁', m', hfn₁', hobs⟩ := hinner i' hi' w₁ w₂ hw
          have hs3 : steps m' (.ret (.funV fn₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) w₁) =
              .ret (.arg (.Var (d + 1)) ρ₁ :: π₁) fn₁' := hfn₁' _
          have hs4 : steps 2 (.ret (.arg (.Var (d + 1)) ρ₁ :: π₁) fn₁') =
              .ret (.funV fn₁' :: π₁) a₂' := by
            simp only [steps, step, ha₂']
          exact obsRefinesK_of_steps_left hs3 (obsRefinesK_of_steps_left hs4
            (hobs π₁ π₂ (stackRel_mono (Nat.le_trans hi' hi) hπ)))
        exact rel_eval hb (henv.mono (by omega)) i (Nat.le_refl _) _ _ hstk2 trivial trivial
      exact rel_eval ha (henv.mono (by omega)) j (Nat.le_refl _) _ _ hstk1 trivial trivial
    | .constant =>
      exact eval_of_step fun j _ _ _ hπ _ _ => ret_obs (valueRel_vcon j _) trivial trivial hπ
    | .builtin =>
      exact eval_of_step fun j _ _ _ hπ _ _ =>
        ret_obs (valueRel_builtin (k := j) trivial) trivial trivial hπ
    | .error => exact eval_of_step fun j _ _ _ _ _ _ => obsRefinesK_error_error j
    | .lam hb =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      refine ret_obs (valueRel_lam trivial trivial fun j' hj' a₁ a₂ ha _ _ => ?_) trivial trivial hπ
      exact rel_eval hb ((henv.mono (by omega)).extend ha)
    | .apply hf ha =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel_eval hf (henv.mono (by omega)) j (Nat.le_refl _) _ _
        (arg_stackRel (rel_eval ha (henv.mono (by omega))) trivial trivial hπ) trivial trivial
    | .force ht =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel_eval ht (henv.mono (by omega)) j (Nat.le_refl _) _ _ (force_stackRel hπ)
        trivial trivial
    | .delay ht =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact ret_obs (valueRel_delay trivial trivial
        fun j' hj' => rel_eval ht (henv.mono (by omega))) trivial trivial hπ
    | .constr .nil =>
      exact eval_of_step fun j _ _ _ hπ _ _ =>
        ret_obs (valueRel_constr (k := j) trivial) trivial trivial hπ
    | .constr (.cons hm hms) =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel_eval hm (henv.mono (by omega)) j (Nat.le_refl _) _ _
        (constrField_stackRel (relList_eval hms (henv.mono (by omega))) trivial trivial trivial hπ)
        trivial trivial
    | .case hs has =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel_eval hs (henv.mono (by omega)) j (Nat.le_refl _) _ _
        (case_stackRel (altsRel_of_listRel (relList_eval has (henv.mono (by omega))))
          trivial trivial hπ) trivial trivial

  theorem relList_eval {e d : Nat} {ts₁ ts₂ : List Term} (h : RelList e d ts₁ ts₂) {k : Nat}
      {ρ₁ ρ₂ : CekEnv} (henv : EnvOK e k d ρ₁ ρ₂) :
      ListRel (Eval Guard.trivial k ρ₁ ρ₂) ts₁ ts₂ := by
    match h with
    | .nil => exact trivial
    | .cons ht hts => exact ⟨rel_eval ht henv, relList_eval hts henv⟩
end

/-! ## The two fixed points -/

/-- The self-application `λv. s s v` of the fixed-point wrapper. -/
def selfApp : Term := .Apply (.Apply (.Var 2) (.Var 2)) (.Var 1)

section FixedPoints

variable (bodyS bodyT : Term)

/-- Source wrapper value `s` for `fix (λr. λp0. λp1. λp2. bodyS)` in `ρ`. -/
def srcSelf (ρ : CekEnv) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0 bodyS)))) (.Lam 0 selfApp)) ρ

/-- Source recursive value bound to `r`. -/
def srcRec (ρ : CekEnv) : CekValue := .VLam selfApp (ρ.extend (srcSelf bodyS ρ))

/-- Source worker `λp1. λp2. bodyS` after receiving `a₀`. -/
def srcMid (ρ : CekEnv) (a₀ : CekValue) : CekValue :=
  .VLam (.Lam 0 bodyS) (((ρ.extend (srcSelf bodyS ρ)).extend (srcRec bodyS ρ)).extend a₀)

/-- Source worker `λp2. bodyS` after receiving `a₀` and `a₁`. -/
def srcInner (ρ : CekEnv) (a₀ a₁ : CekValue) : CekValue :=
  .VLam bodyS ((((ρ.extend (srcSelf bodyS ρ)).extend (srcRec bodyS ρ)).extend a₀).extend a₁)

/-- Target wrapper value `s` for `fix (λr. λp0. λp1. bodyT)` under `a₀, a₁, a₂`. -/
def tgtSelf (ρ : CekEnv) (a₀ a₁ a₂ : CekValue) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (.Lam 0 bodyT))) (.Lam 0 selfApp)) (((ρ.extend a₀).extend a₁).extend a₂)

/-- Target recursive value bound to `r`. -/
def tgtRec (ρ : CekEnv) (a₀ a₁ a₂ : CekValue) : CekValue :=
  .VLam selfApp ((((ρ.extend a₀).extend a₁).extend a₂).extend (tgtSelf bodyT ρ a₀ a₁ a₂))

/-- Target worker `λp1. bodyT` after receiving `v₂`. -/
def tgtInner (ρ : CekEnv) (a₀ a₁ a₂ v₂ : CekValue) : CekValue :=
  .VLam bodyT ((((((ρ.extend a₀).extend a₁).extend a₂).extend
    (tgtSelf bodyT ρ a₀ a₁ a₂)).extend (tgtRec bodyT ρ a₀ a₁ a₂)).extend v₂)

theorem src_fix_steps (π : Stack) (ρ : CekEnv) :
    steps 16 (.compute π ρ (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyS)))) =
      .ret π (.VLam (.Lam 0 (.Lam 0 bodyS)) ((ρ.extend (srcSelf bodyS ρ)).extend (srcRec bodyS ρ))) := rfl

theorem src_call_steps_1 (π : Stack) (ρ : CekEnv) (a₀ : CekValue) :
    steps 17 (.ret (.funV (srcRec bodyS ρ) :: π) a₀) = .ret π (srcMid bodyS ρ a₀) := rfl

theorem src_call_steps_2 (π : Stack) (ρ : CekEnv) (a₀ a₁ : CekValue) :
    steps 2 (.ret (.funV (srcMid bodyS ρ a₀) :: π) a₁) = .ret π (srcInner bodyS ρ a₀ a₁) := rfl

theorem tgt_init_steps (π : Stack) (ρ : CekEnv) (a₀ a₁ a₂ : CekValue) :
    steps 25 (.compute π (((ρ.extend a₀).extend a₁).extend a₂)
        (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2))) =
      .compute π (((((((ρ.extend a₀).extend a₁).extend a₂).extend
        (tgtSelf bodyT ρ a₀ a₁ a₂)).extend (tgtRec bodyT ρ a₀ a₁ a₂)).extend a₀).extend a₁)
        bodyT := by
  have s1 : steps 2 (.compute π (((ρ.extend a₀).extend a₁).extend a₂)
      (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2))) =
      .compute (.arg (.Var 3) (((ρ.extend a₀).extend a₁).extend a₂) ::
        .arg (.Var 2) (((ρ.extend a₀).extend a₁).extend a₂) :: π)
        (((ρ.extend a₀).extend a₁).extend a₂)
        (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) := rfl
  have s2 : steps 16 (.compute (.arg (.Var 3) (((ρ.extend a₀).extend a₁).extend a₂) ::
      .arg (.Var 2) (((ρ.extend a₀).extend a₁).extend a₂) :: π)
      (((ρ.extend a₀).extend a₁).extend a₂)
      (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT))) =
      .ret (.arg (.Var 3) (((ρ.extend a₀).extend a₁).extend a₂) ::
        .arg (.Var 2) (((ρ.extend a₀).extend a₁).extend a₂) :: π)
        (.VLam (.Lam 0 bodyT)
          (((((ρ.extend a₀).extend a₁).extend a₂).extend
            (tgtSelf bodyT ρ a₀ a₁ a₂)).extend (tgtRec bodyT ρ a₀ a₁ a₂))) := rfl
  have s3 : steps 7 (.ret (.arg (.Var 3) (((ρ.extend a₀).extend a₁).extend a₂) ::
      .arg (.Var 2) (((ρ.extend a₀).extend a₁).extend a₂) :: π)
      (.VLam (.Lam 0 bodyT)
        (((((ρ.extend a₀).extend a₁).extend a₂).extend
          (tgtSelf bodyT ρ a₀ a₁ a₂)).extend (tgtRec bodyT ρ a₀ a₁ a₂)))) =
      .compute π (((((((ρ.extend a₀).extend a₁).extend a₂).extend
        (tgtSelf bodyT ρ a₀ a₁ a₂)).extend (tgtRec bodyT ρ a₀ a₁ a₂)).extend a₀).extend a₁)
        bodyT := rfl
  rw [show (25 : Nat) = 2 + (16 + 7) by omega, steps_trans, s1, steps_trans, s2, s3]

theorem tgt_call_steps_1 (π : Stack) (ρ : CekEnv) (a₀ a₁ a₂ c : CekValue) :
    steps 17 (.ret (.funV (tgtRec bodyT ρ a₀ a₁ a₂) :: π) c) =
      .ret π (tgtInner bodyT ρ a₀ a₁ a₂ c) := rfl

end FixedPoints

/-! ## Tying the knot -/

private theorem envRel_mono {e j k : Nat} {ρ₁ ρ₂ : CekEnv} (hjk : j ≤ k)
    (h : EnvRel Guard.trivial k e ρ₁ ρ₂) : EnvRel Guard.trivial j e ρ₁ ρ₂ := by
  intro n hn hnd
  obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h n hn hnd
  exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩

omit sv in
private theorem lookup_extend5 (ρ : CekEnv) (v₁ v₂ v₃ v₄ v₅ : CekValue) (n : Nat) (hn : 0 < n) :
    (((((ρ.extend v₁).extend v₂).extend v₃).extend v₄).extend v₅).lookup (n + 5) = ρ.lookup n := by
  rw [show n + 5 = n + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 4 = n + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 3 = n + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 2 = n + 1 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    lookup_extend_succ _ _ _ hn]

omit sv in
private theorem lookup_extend7 (ρ : CekEnv) (v₁ v₂ v₃ v₄ v₅ v₆ v₇ : CekValue) (n : Nat) (hn : 0 < n) :
    (((((((ρ.extend v₁).extend v₂).extend v₃).extend v₄).extend v₅).extend v₆).extend v₇).lookup (n + 7) =
      ρ.lookup n := by
  rw [show n + 7 = n + 6 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 6 = n + 5 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]
  exact lookup_extend5 ρ v₁ v₂ v₃ v₄ v₅ n hn

/-- The two worker bodies are related in the environments built by the two
    fixed points, at every step index. Note `a₀₂_outer` and `a₁₂_outer` (the
    initial outer `p0` and `p1` slots captured in `tgtSelf`/`tgtRec`) stay fixed
    across recursive calls and are always shadowed by `a₀₂` and `a₁₂` at slots
    `2` and `1`. -/
theorem body_rel {e : Nat} {bodyS bodyT : Term} (h : Rel e 0 bodyS bodyT) (k : Nat) :
    ∀ {ρ₁ ρ₂ : CekEnv} {a₀₂_outer a₁₂_outer a₀₁ a₀₂ a₁₁ a₁₂ a₂₁ a₂₂ : CekValue},
      EnvRel Guard.trivial k e ρ₁ ρ₂ → VR k a₀₁ a₀₂ → VR k a₁₁ a₁₂ → VR k a₂₁ a₂₂ →
      Eval Guard.trivial k
        (((((ρ₁.extend (srcSelf bodyS ρ₁)).extend (srcRec bodyS ρ₁)).extend a₀₁).extend a₁₁).extend a₂₁)
        (((((((ρ₂.extend a₀₂_outer).extend a₁₂_outer).extend a₂₂).extend
          (tgtSelf bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂)).extend
          (tgtRec bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂)).extend a₀₂).extend a₁₂)
        bodyS bodyT := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro ρ₁ ρ₂ a₀₂_outer a₁₂_outer a₀₁ a₀₂ a₁₁ a₁₂ a₂₁ a₂₂ hρ ha₀ ha₁ ha₂
  apply rel_eval h
  refine ⟨fun n hn hnd => by omega, ⟨a₀₁, a₀₂, rfl, rfl, ha₀⟩,
    ⟨a₁₁, a₁₂, rfl, rfl, ha₁⟩, ⟨a₂₁, a₂₂, rfl, rfl, ha₂⟩,
    ⟨srcRec bodyS ρ₁, a₂₁, tgtRec bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂, rfl, rfl, rfl, ?_⟩,
    fun n hn hnd => ?_⟩
  · intro i hi v₁ v₂ hv
    refine ⟨srcMid bodyS ρ₁ v₁, tgtInner bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂ v₂, 17, 17,
      fun π => src_call_steps_1 bodyS π ρ₁ v₁,
      fun π => tgt_call_steps_1 bodyT π ρ₂ a₀₂_outer a₁₂_outer a₂₂ v₂,
      fun i' hi' w₁ w₂ hw => ?_⟩
    refine ⟨srcInner bodyS ρ₁ v₁ w₁, 2, fun π => src_call_steps_2 bodyS π ρ₁ v₁ w₁,
      fun π₁ π₂ hπ => ?_⟩
    cases i' with
    | zero => exact obsRefinesK_zero_ret
    | succ i'' =>
      refine obsRefinesK_of_step_ret ?_
      exact ih i'' (by omega) (envRel_mono (by omega) hρ) (valueRel_mono (by omega) hv)
        (valueRel_mono (by omega) hw) (valueRel_mono (by omega) ha₂) i'' (Nat.le_refl _) π₁ π₂
        (stackRel_mono (by omega) hπ) trivial trivial
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [lookup_extend5 _ _ _ _ _ _ _ (by omega), show m + 5 + 2 = m + 7 by omega,
      lookup_extend7 _ _ _ _ _ _ _ _ _ (by omega)]
    exact hρ m (by omega) (by omega)

/-- The source fixed point refines the target that lifts the invariant third
    parameter outside the fixed point while preserving the 3-argument interface. -/
theorem openRefines_static_third {e : Nat} {bodyS bodyT : Term} (h : Rel e 0 bodyS bodyT) :
    OpenRefines e (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyS)))
      (.Lam 0 (.Lam 0 (.Lam 0
        (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2))))) := by
  intro k j _ ρ₁ ρ₂ henv i hi π₁ π₂ hπ
  have hρ : EnvRel Guard.trivial i e ρ₁ ρ₂ := fun n hn hnd => by
    obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hi ((valueRel_trivial j v₁ v₂).mpr hv)⟩
  have hinner : ∀ {k : Nat} {σ₁ σ₂ : CekEnv} {a₀₁ a₀₂ a₁₁ a₁₂ : CekValue},
      EnvRel Guard.trivial k e σ₁ σ₂ → VR k a₀₁ a₀₂ → VR k a₁₁ a₁₂ →
      VR k (srcInner bodyS σ₁ a₀₁ a₁₁)
        (.VLam (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2))
          ((σ₂.extend a₀₂).extend a₁₂)) :=
    fun {k} {σ₁} {σ₂} {a₀₁} {a₀₂} {a₁₁} {a₁₂} hσ ha₀ ha₁ =>
      valueRel_lam trivial trivial fun j' hj' a₂₁ a₂₂ ha₂ _ _ => by
      intro i' hi' τ₁ τ₂ hτ _ _
      exact obsRefinesK_of_steps_right (tgt_init_steps bodyT τ₂ _ _ _ _)
        (body_rel h i' (envRel_mono (by omega) hσ) (valueRel_mono (by omega) ha₀)
          (valueRel_mono (by omega) ha₁) (valueRel_mono (by omega) ha₂) i' (Nat.le_refl _)
          τ₁ τ₂ hτ trivial trivial)
  have hmid : ∀ {k : Nat} {σ₁ σ₂ : CekEnv} {a₀₁ a₀₂ : CekValue},
      EnvRel Guard.trivial k e σ₁ σ₂ → VR k a₀₁ a₀₂ →
      VR k (srcMid bodyS σ₁ a₀₁)
        (.VLam (.Lam 0 (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2)))
          (σ₂.extend a₀₂)) :=
    fun {k} {σ₁} {σ₂} {a₀₁} {a₀₂} hσ ha₀ =>
      valueRel_lam trivial trivial fun j' hj' a₁₁ a₁₂ ha₁ _ _ => by
      intro i' hi' τ₁ τ₂ hτ _ _
      have h₁ : steps 1 (.compute τ₁ ((((σ₁.extend (srcSelf bodyS σ₁)).extend
          (srcRec bodyS σ₁)).extend a₀₁).extend a₁₁) (.Lam 0 bodyS)) =
          .ret τ₁ (srcInner bodyS σ₁ a₀₁ a₁₁) := rfl
      have h₂ : steps 1 (.compute τ₂ ((σ₂.extend a₀₂).extend a₁₂)
          (.Lam 0 (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2)))) =
          .ret τ₂ (.VLam (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2))
            ((σ₂.extend a₀₂).extend a₁₂)) := rfl
      exact obsRefinesK_of_steps_left h₁ (obsRefinesK_of_steps_right h₂
        (ret_obs (hinner (envRel_mono (by omega) hσ) (valueRel_mono (by omega) ha₀)
          (valueRel_mono hi' ha₁)) trivial trivial hτ))
  have houter : VR i
      (.VLam (.Lam 0 (.Lam 0 bodyS)) ((ρ₁.extend (srcSelf bodyS ρ₁)).extend (srcRec bodyS ρ₁)))
      (.VLam (.Lam 0 (.Lam 0
        (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2)))) ρ₂) :=
    valueRel_lam trivial trivial fun j' hj' a₀₁ a₀₂ ha₀ _ _ => by
      intro i' hi' σ₁ σ₂ hσ _ _
      have h₁ : steps 1 (.compute σ₁ (((ρ₁.extend (srcSelf bodyS ρ₁)).extend
          (srcRec bodyS ρ₁)).extend a₀₁) (.Lam 0 (.Lam 0 bodyS))) =
          .ret σ₁ (srcMid bodyS ρ₁ a₀₁) := rfl
      have h₂ : steps 1 (.compute σ₂ (ρ₂.extend a₀₂)
          (.Lam 0 (.Lam 0 (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2))))) =
          .ret σ₂ (.VLam (.Lam 0 (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2)))
            (ρ₂.extend a₀₂)) := rfl
      exact obsRefinesK_of_steps_left h₁ (obsRefinesK_of_steps_right h₂
        (ret_obs (hmid (envRel_mono (by omega) hρ) (valueRel_mono hi' ha₀)) trivial trivial hσ))
  have h₂ : steps 1 (.compute π₂ ρ₂
      (.Lam 0 (.Lam 0 (.Lam 0
        (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2)))))) =
      .ret π₂ (.VLam (.Lam 0 (.Lam 0
        (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2)))) ρ₂) := rfl
  exact obsRefinesK_of_steps_left (src_fix_steps bodyS π₁ ρ₁) (obsRefinesK_of_steps_right h₂
    (ret_obs houter trivial trivial (stackRefK_iff_stackRel.mp hπ)))

/-! ## MIR-level lowering & traversal soundness -/

section Lowering

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR

omit sv in
theorem envLookupT_append (bs rest : List VarId) (x : VarId) :
    envLookupT (bs ++ rest) x =
      match envLookupT bs x with
      | some i => some i
      | none => (envLookupT rest x).map (· + bs.length) := by
  induction bs with
  | nil =>
    simp only [List.nil_append, envLookupT, envLookupT.go, List.length_nil]
    cases envLookupT.go x rest 0 <;> rfl
  | cons b bs ih =>
    simp only [envLookupT, List.cons_append, envLookupT.go] at ih ⊢
    split
    · rfl
    · have h₁ := envLookupT.go_shift x (bs ++ rest) 0 1
      have h₂ := envLookupT.go_shift x bs 0 1
      simp only [Nat.zero_add] at h₁ h₂
      rw [h₁, h₂, ih]
      cases envLookupT.go x bs 0 <;> cases envLookupT.go x rest 0 <;>
        simp [List.length_cons] <;> omega

omit sv in
theorem beq_symm {a b : VarId} (h : (a == b) = true) : (b == a) = true := by
  rw [VarId.beq_true_iff] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

omit sv in
theorem beq_symm_false {a b : VarId} (h : (a == b) = false) : (b == a) = false := by
  cases h' : (b == a)
  · rfl
  · rw [beq_symm h'] at h; exact absurd h (by simp)

omit sv in
theorem beq_false_of_uid {a b : VarId} (h : a.uid ≠ b.uid) : (a == b) = false :=
  (VarId.beq_false_iff a b).mpr (.inr h)

omit sv in
theorem not_bne {a b : VarId} (h : (a != b) = true) : (a == b) = false := by
  simpa [bne] using h

omit sv in
theorem beq_false_of_trans {a b c : VarId} (hab : (a == b) = false) (hbc : (b == c) = true) :
    (a == c) = false := by
  cases hac : (a == c)
  · rfl
  · rw [VarId.beq_trans a c b hac (beq_symm hbc)] at hab
    exact absurd hab (by simp)

omit sv in
theorem lookup_none_of_avoid {bs : List VarId} {x z : VarId}
    (hbs : ∀ y ∈ bs, (y == z) = false) (hxz : (x == z) = true) : envLookupT bs x = none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold envLookupT envLookupT.go
    have hb : (b == x) = false := by
      cases h : (b == x)
      · rfl
      · have := VarId.beq_trans b x z h hxz
        rw [hbs b (.head _)] at this
        exact absurd this (by simp)
    simp only [hb]
    have := envLookupT.go_shift x bs 0 1
    simp only [Nat.zero_add] at this
    rw [this]
    have h' := ih (fun y hy => hbs y (.tail _ hy))
    unfold envLookupT at h'
    rw [h']
    rfl

omit sv in
/-- A variable that is not the recursive name lowers to related indices. -/
theorem lower_var (r p0 p1 p2 σ : VarId) (env bs : List VarId) (x : VarId) (idx : Nat)
    (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp2p1 : (p2 == p1) = false)
    (hx : (x == r) = false) (hσx : x.uid < σ.uid)
    (h : envLookupT (bs ++ p2 :: p1 :: p0 :: r :: σ :: env) x = some idx) :
    ∃ idx', envLookupT (bs ++ p1 :: p0 :: r :: σ :: p2 :: p1 :: p0 :: env) x = some idx' ∧
      Rel env.length bs.length (.Var (idx + 1)) (.Var (idx' + 1)) := by
  rw [envLookupT_append] at h ⊢
  cases hb : envLookupT bs x with
  | some i =>
    rw [hb] at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, .varLow (by have := envLookupT_bound bs x _ hb; omega)⟩
  | none =>
    rw [hb] at h
    simp only at h ⊢
    have hσx' : (σ == x) = false := beq_false_of_uid (by omega)
    have hrx : (r == x) = false := by
      cases h' : (r == x)
      · rfl
      · rw [beq_symm h'] at hx; exact absurd hx (by simp)
    by_cases hp2x : (p2 == x) = true
    · have hp1x : (p1 == x) = false := beq_false_of_trans (beq_symm_false hp2p1) hp2x
      have hp0x : (p0 == x) = false := beq_false_of_trans (beq_symm_false hp2p0) hp2x
      simp only [envLookupT, envLookupT.go, hp2x, if_true, Option.map_some] at h
      cases h
      refine ⟨4 + bs.length, ?_, ?_⟩
      · simp only [envLookupT, envLookupT.go, hp1x, hp0x, hrx, hσx', hp2x, Bool.false_eq_true,
          if_false, if_true]
        simp
      · rw [show 0 + bs.length + 1 = bs.length + 1 by omega,
          show 4 + bs.length + 1 = bs.length + 5 by omega]
        exact .varParam2
    · simp only [Bool.not_eq_true] at hp2x
      by_cases hp1x : (p1 == x) = true
      · have hp0x : (p0 == x) = false := beq_false_of_trans (beq_symm_false hp1p0) hp1x
        simp only [envLookupT, envLookupT.go, hp2x, hp1x, Bool.false_eq_true, if_false, if_true,
          Option.map_some] at h
        cases h
        refine ⟨0 + bs.length, ?_, ?_⟩
        · simp only [envLookupT, envLookupT.go, hp1x, if_true]
          simp
        · rw [show 1 + bs.length + 1 = bs.length + 2 by omega,
            show 0 + bs.length + 1 = bs.length + 1 by omega]
          exact .varParam1
      · simp only [Bool.not_eq_true] at hp1x
        by_cases hp0x : (p0 == x) = true
        · simp only [envLookupT, envLookupT.go, hp2x, hp1x, hp0x, Bool.false_eq_true,
            if_false, if_true, Option.map_some] at h
          cases h
          refine ⟨1 + bs.length, ?_, ?_⟩
          · simp only [envLookupT, envLookupT.go, hp1x, hp0x, Bool.false_eq_true,
              if_false, if_true]
            simp
          · rw [show 2 + bs.length + 1 = bs.length + 3 by omega,
              show 1 + bs.length + 1 = bs.length + 2 by omega]
            exact .varParam0
        · simp only [Bool.not_eq_true] at hp0x
          have hgo5 : ∀ (l : List VarId), envLookupT.go x l 5 = (envLookupT l x).map (· + 5) := by
            intro l; have := envLookupT.go_shift x l 0 5; simpa only [Nat.zero_add] using this
          have hgo7 : ∀ (l : List VarId), envLookupT.go x l 7 = (envLookupT l x).map (· + 7) := by
            intro l; have := envLookupT.go_shift x l 0 7; simpa only [Nat.zero_add] using this
          simp only [envLookupT, envLookupT.go, hp2x, hp1x, hp0x, hrx, hσx', Bool.false_eq_true,
            if_false] at h ⊢
          have h5 := hgo5 env
          have h7 := hgo7 env
          unfold envLookupT at h5 h7
          rw [h5] at h
          rw [h7]
          cases he : envLookupT.go x env 0 with
          | none => rw [he] at h; cases h
          | some j =>
            rw [he] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            have hj : j < env.length := envLookupT_bound env x j he
            refine ⟨j + 7 + bs.length, rfl, ?_⟩
            rw [show j + 7 + bs.length + 1 = (j + 5 + bs.length + 1) + 2 by omega]
            exact .varHigh (by omega) (by omega)

omit sv in
/-- A recursive call head `r` and invariant third arg `p2` lower to the indices in `Rel.call`. -/
theorem lower_call_vars (r p0 p1 p2 σ : VarId) (env bs : List VarId) (b a2 : VarId)
    (tsb tsa2 : Term)
    (hbr : (b == r) = true) (ha2p2 : (a2 == p2) = true)
    (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false) (hp2r : (p2 == r) = false)
    (hbs : ∀ y ∈ bs,
      (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧ (y == p2) = false)
    (hb_low : lowerTotalExpr (bs ++ p2 :: p1 :: p0 :: r :: σ :: env) (.Var b) = some tsb)
    (ha2_low : lowerTotalExpr (bs ++ p2 :: p1 :: p0 :: r :: σ :: env) (.Var a2) = some tsa2) :
    lowerTotalExpr (bs ++ p1 :: p0 :: r :: σ :: p2 :: p1 :: p0 :: env) (.Var b) =
        some (.Var (bs.length + 3)) ∧
      tsb = .Var (bs.length + 4) ∧ tsa2 = .Var (bs.length + 1) := by
  have hb := lookup_none_of_avoid (fun y hy => (hbs y hy).1) hbr
  have ha2 := lookup_none_of_avoid (fun y hy => (hbs y hy).2.2.2) ha2p2
  have hp2b : (p2 == b) = false := beq_false_of_trans hp2r (beq_symm hbr)
  have hp1b : (p1 == b) = false := beq_false_of_trans hp1r (beq_symm hbr)
  have hp0b : (p0 == b) = false := beq_false_of_trans hp0r (beq_symm hbr)
  have hrb : (r == b) = true := beq_symm hbr
  have hp2a2 : (p2 == a2) = true := beq_symm ha2p2
  simp only [lowerTotalExpr, expandFix, lowerTotal, envLookupT_append, hb, ha2] at hb_low ha2_low ⊢
  simp only [envLookupT, envLookupT.go, hp2b, hp1b, hp0b, hrb, hp2a2, Bool.false_eq_true, if_false,
    if_true, Option.map_some, Option.some.injEq] at hb_low ha2_low ⊢
  refine ⟨?_, ?_, ?_⟩
  · congr 1; omega
  · rw [← hb_low]; congr 1; omega
  · rw [← ha2_low]; congr 1; omega

omit sv in
theorem invariantThirdUses_app_fallback (r p0 p1 p2 : VarId) {f a : Expr}
    (h : ¬ (∃ b arg0 arg1 arg2, f = .App (.App (.Var b) arg0) arg1 ∧ a = .Var arg2)) :
    invariantThirdUses r p0 p1 p2 (.App f a) =
      (invariantThirdUses r p0 p1 p2 f && invariantThirdUses r p0 p1 p2 a) := by
  cases f with
  | App f' arg1 =>
    cases f' with
    | App f'' arg0 =>
      cases f'' with
      | Var b =>
        cases a with
        | Var arg2 => exact absurd ⟨b, arg0, arg1, arg2, rfl, rfl⟩ h
        | _ => simp [invariantThirdUses]
      | _ => simp [invariantThirdUses]
    | _ => simp [invariantThirdUses]
  | _ => simp [invariantThirdUses]

omit sv in
theorem removeThirdArg_app_fallback (r : VarId) {f a : Expr}
    (h : ¬ (∃ b arg0 arg1 arg2, f = .App (.App (.Var b) arg0) arg1 ∧ a = .Var arg2)) :
    removeThirdArg r (.App f a) = .App (removeThirdArg r f) (removeThirdArg r a) := by
  cases f with
  | App f' arg1 =>
    cases f' with
    | App f'' arg0 =>
      cases f'' with
      | Var b =>
        cases a with
        | Var arg2 => exact absurd ⟨b, arg0, arg1, arg2, rfl, rfl⟩ h
        | _ => simp [removeThirdArg]
      | _ => simp [removeThirdArg]
    | _ => simp [removeThirdArg]
  | _ => simp [removeThirdArg]

omit sv in
/-- The fixed-point wrapper preserves `Rel`. -/
theorem rel_wrap {e d : Nat} {B₁ B₂ : Term} (h : Rel e (d + 3) B₁ B₂) :
    Rel e d (fixLamWrapUplc B₁) (fixLamWrapUplc B₂) :=
  .apply (.lam (.apply (.varLow (by omega)) (.varLow (by omega))))
    (.lam (.apply (.lam (.lam h))
      (.lam (.apply (.apply (.varLow (by omega)) (.varLow (by omega))) (.varLow (by omega))))))

omit sv in
theorem avoid_cons {r p0 p1 p2 x : VarId} {bs : List VarId}
    (hx : (x == r) = false ∧ (x == p0) = false ∧ (x == p1) = false ∧ (x == p2) = false)
    (hbs : ∀ y ∈ bs,
      (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧ (y == p2) = false) :
    ∀ y ∈ x :: bs,
      (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧ (y == p2) = false := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hy => exact hbs y hy

omit sv in
mutual
  /-- The source body lowered under `bs, p2, p1, p0, r, σ, env` and the target body
      lowered under `bs, p1, p0, r, σ, p2, p1, p0, env` are related by `Rel`. -/
  theorem lower_rel (r p0 p1 p2 σ : VarId) (env : List VarId)
      (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false) (hp2r : (p2 == r) = false)
      (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp2p1 : (p2 == p1) = false)
      (e : Expr) (bs : List VarId) (ts : Term)
      (hinv : invariantThirdUses r p0 p1 p2 e = true) (huid : maxUidExpr e < σ.uid)
      (hbs : ∀ y ∈ bs,
        (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧ (y == p2) = false)
      (hlow : lowerTotalExpr (bs ++ p2 :: p1 :: p0 :: r :: σ :: env) e = some ts) :
      ∃ tt, lowerTotalExpr (bs ++ p1 :: p0 :: r :: σ :: p2 :: p1 :: p0 :: env)
          (removeThirdArg r e) = some tt ∧
        Rel env.length bs.length ts tt := by
    match e with
    | .Var x =>
      have hx : (x == r) = false := not_bne (by simpa only [invariantThirdUses] using hinv)
      simp only [maxUidExpr] at huid
      simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
      cases hl : envLookupT (bs ++ p2 :: p1 :: p0 :: r :: σ :: env) x with
      | none => rw [hl] at hlow; cases hlow
      | some idx =>
        rw [hl] at hlow
        cases hlow
        obtain ⟨idx', h', hrel⟩ := lower_var r p0 p1 p2 σ env bs x idx hp1p0 hp2p0 hp2p1 hx huid hl
        refine ⟨_, ?_, hrel⟩
        simp only [removeThirdArg, lowerTotalExpr, expandFix, lowerTotal, h']
    | .Lit ⟨c, ty⟩ =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      subst hlow
      exact ⟨_, by simp only [removeThirdArg, lowerTotalExpr, expandFix, lowerTotal], .constant⟩
    | .Builtin b =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      subst hlow
      exact ⟨_, by simp only [removeThirdArg, lowerTotalExpr, expandFix, lowerTotal], .builtin⟩
    | .Error =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      subst hlow
      exact ⟨_, by simp only [removeThirdArg, lowerTotalExpr, expandFix, lowerTotal], .error⟩
    | .Lam x b =>
      simp only [invariantThirdUses, Bool.and_eq_true] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_lam] at hlow
      obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1 b
        (x :: bs) tb hinv.2 (by omega)
        (avoid_cons ⟨not_bne hinv.1.1.1.1, not_bne hinv.1.1.1.2,
          not_bne hinv.1.1.2, not_bne hinv.1.2⟩ hbs) htb
      refine ⟨.Lam 0 tt, ?_, .lam hrel⟩
      simp only [removeThirdArg, lowerTotalExpr_lam]
      rw [List.cons_append] at htt
      rw [htt]; rfl
    | .Fix f body =>
      by_cases hl : ∃ x b, body = .Lam x b
      · obtain ⟨x, b, rfl⟩ := hl
        simp only [invariantThirdUses, Bool.and_eq_true] at hinv
        simp only [maxUidExpr] at huid
        let s : VarId := ⟨maxUidExpr (expandFix b) + maxUidExpr (expandFix (removeThirdArg r b)) +
          r.uid + p0.uid + p1.uid + p2.uid + 1, .gen, "s"⟩
        have hs₁ : (freeVars (expandFix b)).contains s = false :=
          maxUidExpr_fresh _ s (by simp only [s]; omega)
        have hs₂ : (freeVars (expandFix (removeThirdArg r b))).contains s = false :=
          maxUidExpr_fresh _ s (by simp only [s]; omega)
        have hsr : (s == r) = false := beq_false_of_uid (by simp only [s]; omega)
        have hsp0 : (s == p0) = false := beq_false_of_uid (by simp only [s]; omega)
        have hsp1 : (s == p1) = false := beq_false_of_uid (by simp only [s]; omega)
        have hsp2 : (s == p2) = false := beq_false_of_uid (by simp only [s]; omega)
        rw [lowerTotalExpr_fix_lam_with_fresh _ f x b s hs₁] at hlow
        obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hlow
        obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1 b
          (x :: f :: s :: bs) tb hinv.2.2 (by omega)
          (avoid_cons ⟨not_bne hinv.2.1.1.1.1, not_bne hinv.2.1.1.1.2,
            not_bne hinv.2.1.1.2, not_bne hinv.2.1.2⟩
            (avoid_cons ⟨not_bne hinv.1.1.1.1, not_bne hinv.1.1.1.2,
              not_bne hinv.1.1.2, not_bne hinv.1.2⟩
              (avoid_cons ⟨hsr, hsp0, hsp1, hsp2⟩ hbs))) htb
        refine ⟨fixLamWrapUplc tt, ?_, rel_wrap hrel⟩
        simp only [removeThirdArg]
        rw [lowerTotalExpr_fix_lam_with_fresh _ f x _ s hs₂]
        simp only [List.cons_append] at htt
        simp only [lowerTotalExpr] at htt
        rw [htt]; rfl
      · rw [lowerTotalExpr_fix_nonlam_none _ f body (fun x b h => hl ⟨x, b, h⟩)] at hlow
        cases hlow
    | .App f a =>
      simp only [maxUidExpr] at huid
      by_cases hpat : ∃ b arg0 arg1 arg2, f = .App (.App (.Var b) arg0) arg1 ∧ a = .Var arg2
      · obtain ⟨b, arg0, arg1, arg2, rfl, rfl⟩ := hpat
        simp only [maxUidExpr] at huid
        by_cases hbr : (b == r) = true
        · simp only [invariantThirdUses, hbr, if_true, Bool.and_eq_true] at hinv
          rw [lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app] at hlow
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
          obtain ⟨f0, ⟨f1, ⟨tb, htb, ta0, hta0, rfl⟩, ta1, hta1, rfl⟩, ta2, hta2, rfl⟩ := hlow
          obtain ⟨htb', rfl, rfl⟩ := lower_call_vars r p0 p1 p2 σ env bs b arg2 tb ta2
            hbr hinv.1.1 hp0r hp1r hp2r hbs htb hta2
          obtain ⟨ta0', hta0', hra0⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
            arg0 bs ta0 hinv.1.2 (by omega) hbs hta0
          obtain ⟨ta1', hta1', hra1⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
            arg1 bs ta1 hinv.2 (by omega) hbs hta1
          refine ⟨.Apply (.Apply (.Var (bs.length + 3)) ta0') ta1', ?_, .call hra0 hra1⟩
          simp only [removeThirdArg, hbr, if_true]
          rw [lowerTotalExpr_app, lowerTotalExpr_app, htb', hta0', hta1']; rfl
        · simp only [Bool.not_eq_true] at hbr
          simp only [invariantThirdUses, hbr, Bool.false_eq_true, if_false,
            Bool.and_eq_true] at hinv
          have hinv_f : invariantThirdUses r p0 p1 p2 (.App (.App (.Var b) arg0) arg1) = true := by
            rw [invariantThirdUses_app_fallback r p0 p1 p2 (fun ⟨_, _, _, _, h, _⟩ => by cases h)]
            rw [invariantThirdUses_app_fallback r p0 p1 p2 (fun ⟨_, _, _, _, h, _⟩ => by cases h)]
            simp [invariantThirdUses, bne, hbr, hinv.1.2, hinv.2]
          have hinv_a : invariantThirdUses r p0 p1 p2 (.Var arg2) = true := by
            simpa only [invariantThirdUses] using hinv.1.1
          rw [lowerTotalExpr_app] at hlow
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
          obtain ⟨f₁, hf₁, a₁, ha₁, rfl⟩ := hlow
          obtain ⟨tf, htf, hrf⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
            (.App (.App (.Var b) arg0) arg1) bs f₁
            hinv_f (by simp only [maxUidExpr]; omega) hbs hf₁
          obtain ⟨ta, hta, hra⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
            (.Var arg2) bs a₁
            hinv_a (by simp only [maxUidExpr]; omega) hbs ha₁
          refine ⟨.Apply tf ta, ?_, .apply hrf hra⟩
          have hrem_f : removeThirdArg r (.App (.App (.Var b) arg0) arg1) =
              .App (.App (.Var b) (removeThirdArg r arg0)) (removeThirdArg r arg1) := by
            rw [removeThirdArg_app_fallback r (fun ⟨_, _, _, _, h, _⟩ => by cases h)]
            rw [removeThirdArg_app_fallback r (fun ⟨_, _, _, _, h, _⟩ => by cases h)]
            simp [removeThirdArg]
          simp only [removeThirdArg, hbr, Bool.false_eq_true, if_false]
          rw [hrem_f] at htf
          simp only [removeThirdArg] at hta
          rw [lowerTotalExpr_app, htf, hta]; rfl
      · rw [invariantThirdUses_app_fallback r p0 p1 p2 hpat, Bool.and_eq_true] at hinv
        rw [lowerTotalExpr_app] at hlow
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
        obtain ⟨f₁, hf₁, a₁, ha₁, rfl⟩ := hlow
        obtain ⟨tf, htf, hrf⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
          f bs f₁ hinv.1 (by omega) hbs hf₁
        obtain ⟨ta, hta, hra⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
          a bs a₁ hinv.2 (by omega) hbs ha₁
        refine ⟨.Apply tf ta, ?_, .apply hrf hra⟩
        rw [removeThirdArg_app_fallback r hpat, lowerTotalExpr_app, htf, hta]; rfl
    | .Force t =>
      simp only [invariantThirdUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_force] at hlow
      obtain ⟨t₁, ht₁, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        t bs t₁ hinv huid hbs ht₁
      refine ⟨.Force tt, ?_, .force hrel⟩
      simp only [removeThirdArg, lowerTotalExpr_force, htt]; rfl
    | .Delay t =>
      simp only [invariantThirdUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_delay] at hlow
      obtain ⟨t₁, ht₁, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        t bs t₁ hinv huid hbs ht₁
      refine ⟨.Delay tt, ?_, .delay hrel⟩
      simp only [removeThirdArg, lowerTotalExpr_delay, htt]; rfl
    | .Constr tag args =>
      simp only [invariantThirdUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_constr_of_list] at hlow
      obtain ⟨ts₁, hts₁, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lowerList_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        args bs ts₁ hinv huid hbs hts₁
      refine ⟨.Constr tag tt, ?_, .constr hrel⟩
      simp only [removeThirdArg, lowerTotalExpr_constr_of_list, htt]; rfl
    | .Case scrut alts =>
      simp only [invariantThirdUses, Bool.and_eq_true] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_case_of_list] at hlow
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
      obtain ⟨s₁, hs₁, as₁, has₁, rfl⟩ := hlow
      obtain ⟨st, hst, hrs⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        scrut bs s₁ hinv.1 (by omega) hbs hs₁
      obtain ⟨at', hat, hra⟩ := lowerList_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        alts bs as₁ hinv.2 (by omega) hbs has₁
      refine ⟨.Case st at', ?_, .case hrs hra⟩
      simp only [removeThirdArg]
      rw [lowerTotalExpr_case_of_list, hst, hat]; rfl
    | .Let binds body =>
      simp only [invariantThirdUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_let] at hlow
      obtain ⟨tt, htt, hrel⟩ := lowerLet_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        binds body bs ts hinv (by omega) (by omega) hbs hlow
      refine ⟨tt, ?_, hrel⟩
      simp only [removeThirdArg]
      rw [lowerTotalExpr_let]; exact htt
  termination_by sizeOf e

  theorem lowerList_rel (r p0 p1 p2 σ : VarId) (env : List VarId)
      (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false) (hp2r : (p2 == r) = false)
      (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp2p1 : (p2 == p1) = false)
      (es : List Expr) (bs : List VarId) (ts : List Term)
      (hinv : invariantThirdUsesList r p0 p1 p2 es = true) (huid : maxUidExprList es < σ.uid)
      (hbs : ∀ y ∈ bs,
        (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧ (y == p2) = false)
      (hlow : lowerTotalExprList (bs ++ p2 :: p1 :: p0 :: r :: σ :: env) es = some ts) :
      ∃ tt, lowerTotalExprList (bs ++ p1 :: p0 :: r :: σ :: p2 :: p1 :: p0 :: env)
          (removeThirdArgList r es) = some tt ∧
        RelList env.length bs.length ts tt := by
    match es with
    | [] =>
      rw [lowerTotalExprList_nil] at hlow
      cases hlow
      exact ⟨[], by simp only [removeThirdArgList, lowerTotalExprList_nil], .nil⟩
    | e :: rest =>
      simp only [invariantThirdUsesList, Bool.and_eq_true] at hinv
      simp only [maxUidExprList] at huid
      rw [lowerTotalExprList_cons] at hlow
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
      obtain ⟨t₁, ht₁, ts₁, hts₁, rfl⟩ := hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        e bs t₁ hinv.1 (by omega) hbs ht₁
      obtain ⟨tts, htts, hrels⟩ := lowerList_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        rest bs ts₁ hinv.2 (by omega) hbs hts₁
      refine ⟨tt :: tts, ?_, .cons hrel hrels⟩
      simp only [removeThirdArgList]
      rw [lowerTotalExprList_cons, htt, htts]; rfl
  termination_by sizeOf es

  theorem lowerLet_rel (r p0 p1 p2 σ : VarId) (env : List VarId)
      (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false) (hp2r : (p2 == r) = false)
      (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp2p1 : (p2 == p1) = false)
      (binds : List (VarId × Expr × Bool)) (body : Expr) (bs : List VarId) (ts : Term)
      (hinv : invariantThirdUsesLet r p0 p1 p2 binds body = true)
      (hbinds : maxUidExprBinds binds < σ.uid) (hbody : maxUidExpr body < σ.uid)
      (hbs : ∀ y ∈ bs,
        (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧ (y == p2) = false)
      (hlow : lowerTotalLet (bs ++ p2 :: p1 :: p0 :: r :: σ :: env)
          (expandFixBinds binds) (expandFix body) = some ts) :
      ∃ tt, lowerTotalLet (bs ++ p1 :: p0 :: r :: σ :: p2 :: p1 :: p0 :: env)
          (expandFixBinds (removeThirdArgBinds r binds)) (expandFix (removeThirdArg r body)) = some tt ∧
        Rel env.length bs.length ts tt := by
    match binds with
    | [] =>
      simp only [invariantThirdUsesLet] at hinv
      simp only [expandFixBinds, lowerTotalLet] at hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        body bs ts hinv hbody hbs hlow
      exact ⟨tt, by simpa only [removeThirdArgBinds, expandFixBinds, lowerTotalLet] using htt, hrel⟩
    | (x, rhs, erased) :: rest =>
      simp only [invariantThirdUsesLet, Bool.and_eq_true] at hinv
      simp only [maxUidExprBinds] at hbinds
      simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hlow
      obtain ⟨r₁, hr₁, rest₁, hrest₁, rfl⟩ := hlow
      obtain ⟨tr, htr, hrr⟩ := lower_rel r p0 p1 p2 σ env hp0r hp1r hp2r hp1p0 hp2p0 hp2p1
        rhs bs r₁ hinv.1.2 (by omega) hbs hr₁
      obtain ⟨trest, htrest, hrrest⟩ := lowerLet_rel r p0 p1 p2 σ env
        hp0r hp1r hp2r hp1p0 hp2p0 hp2p1 rest body (x :: bs) rest₁ hinv.2 (by omega) hbody
        (avoid_cons ⟨not_bne hinv.1.1.1.1.1, not_bne hinv.1.1.1.1.2,
          not_bne hinv.1.1.1.2, not_bne hinv.1.1.2⟩ hbs) hrest₁
      refine ⟨.Apply (.Lam 0 trest) tr, ?_, .apply (.lam hrrest) hrr⟩
      simp only [removeThirdArgBinds, expandFixBinds, lowerTotalLet]
      simp only [List.cons_append] at htrest
      simp only [lowerTotalExpr] at htr
      rw [htr, htrest]; rfl
  termination_by sizeOf binds + sizeOf body
end

end Lowering

/-! ## The local rewrite -/

section Traversal

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR

omit sv in
private theorem envLookupT_cons_third (a b c : VarId) (env : List VarId)
    (hac : (a == c) = false) (hbc : (b == c) = false) :
    envLookupT (a :: b :: c :: env) c = some 2 := by
  unfold envLookupT envLookupT.go
  simp only [hac, Bool.false_eq_true, ↓reduceIte]
  show envLookupT.go c (b :: c :: env) (0 + 1) = some 2
  rw [envLookupT.go_shift c (b :: c :: env) 0 1]
  have h1 : envLookupT.go c (b :: c :: env) 0 = some 1 := envLookupT_cons_second b c env hbc
  rw [h1]; rfl

/-- Moving an invariant third parameter out of a recursive worker while
    retaining the outer `Lam p0 (Lam p1 (Lam p2 ...))` calling convention. -/
theorem staticArgumentThird_local (r p0 p1 p2 : VarId) (body : Expr)
    (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false) (hp2r : (p2 == r) = false)
    (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp2p1 : (p2 == p1) = false)
    (hinv : invariantThirdUses r p0 p1 p2 body = true) :
    MIRCtxRefines (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 body))))
      (.Lam p0 (.Lam p1 (.Lam p2
        (.App (.App (.Fix r (.Lam p0 (.Lam p1 (removeThirdArg r body)))) (.Var p0)) (.Var p1))))) := by
  intro env
  let σ : VarId := ⟨maxUidExpr (expandFix body) + maxUidExpr (expandFix (removeThirdArg r body)) +
    maxUidExpr body + p0.uid + p1.uid + p2.uid + 1, .gen, "s"⟩
  have hs₁ : (freeVars (expandFix (.Lam p1 (.Lam p2 body)))).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp only [expandFix, maxUidExpr, σ]; omega)
  have hs₂ : (freeVars (expandFix (.Lam p1 (removeThirdArg r body)))).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp only [expandFix, maxUidExpr, σ]; omega)
  have hsrc : lowerTotalExpr env (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 body)))) =
      ((lowerTotalExpr (p2 :: p1 :: p0 :: r :: σ :: env) body).map
        (fun t => Term.Lam 0 (.Lam 0 t))).map fixLamWrapUplc := by
    rw [lowerTotalExpr_fix_lam_with_fresh env r p0 (.Lam p1 (.Lam p2 body)) σ hs₁]
    change (lowerTotalExpr (p0 :: r :: σ :: env) (.Lam p1 (.Lam p2 body))).map fixLamWrapUplc = _
    rw [lowerTotalExpr_lam, lowerTotalExpr_lam]
    cases lowerTotalExpr (p2 :: p1 :: p0 :: r :: σ :: env) body <;> rfl
  have hp0_lookup : lowerTotalExpr (p2 :: p1 :: p0 :: env) (.Var p0) = some (.Var 3) := by
    simp only [lowerTotalExpr, expandFix, lowerTotal,
      envLookupT_cons_third p2 p1 p0 env hp2p0 hp1p0]
  have hp1_lookup : lowerTotalExpr (p2 :: p1 :: p0 :: env) (.Var p1) = some (.Var 2) := by
    simp only [lowerTotalExpr, expandFix, lowerTotal,
      envLookupT_cons_second p2 p1 (p0 :: env) hp2p1]
  have htgt : lowerTotalExpr env
      (.Lam p0 (.Lam p1 (.Lam p2
        (.App (.App (.Fix r (.Lam p0 (.Lam p1 (removeThirdArg r body)))) (.Var p0)) (.Var p1))))) =
      ((lowerTotalExpr (p1 :: p0 :: r :: σ :: p2 :: p1 :: p0 :: env) (removeThirdArg r body)).map
        (fun bodyT => Term.Apply (.Apply (fixLamWrapUplc (.Lam 0 bodyT)) (.Var 3)) (.Var 2))).map
        (fun t => Term.Lam 0 (.Lam 0 (.Lam 0 t))) := by
    rw [lowerTotalExpr_lam, lowerTotalExpr_lam, lowerTotalExpr_lam,
      lowerTotalExpr_app, lowerTotalExpr_app, hp0_lookup, hp1_lookup,
      lowerTotalExpr_fix_lam_with_fresh (p2 :: p1 :: p0 :: env) r p0
        (.Lam p1 (removeThirdArg r body)) σ hs₂]
    rw [show lowerTotal (p0 :: r :: σ :: p2 :: p1 :: p0 :: env)
        (expandFix (.Lam p1 (removeThirdArg r body))) =
      lowerTotalExpr (p0 :: r :: σ :: p2 :: p1 :: p0 :: env)
        (.Lam p1 (removeThirdArg r body)) from rfl, lowerTotalExpr_lam]
    cases lowerTotalExpr (p1 :: p0 :: r :: σ :: p2 :: p1 :: p0 :: env) (removeThirdArg r body) <;> rfl
  rw [hsrc, htgt]
  cases hB : lowerTotalExpr (p2 :: p1 :: p0 :: r :: σ :: env) body with
  | none => exact ⟨fun h => absurd h (by simp), trivial⟩
  | some bodyS =>
    obtain ⟨bodyT, hbodyT, hrel⟩ := lower_rel r p0 p1 p2 σ env
      hp0r hp1r hp2r hp1p0 hp2p0 hp2p1 body [] bodyS hinv
      (by simp only [σ]; omega) (fun _ h => absurd h List.not_mem_nil) hB
    simp only [List.nil_append] at hbodyT
    rw [hbodyT]
    simp only [Option.map_some, Option.isSome_some]
    refine ⟨fun _ => trivial, ?_⟩
    refine ctxRefines_of_openRefines (fun k hk => ?_) (openRefines_static_third hrel)
    simp only [fixLamWrapUplc, closedAt, Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
    refine ⟨⟨⟨⟨by omega, by omega⟩, ?_, ⟨⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, by omega⟩
    have hidx : ([] : List VarId).length + 5 + k = k + 1 + 1 + 1 + 1 + 1 := by
      simp only [List.length_nil]; omega
    have := hrel.closedAt k (by rw [hidx]; exact hk.2.1)
    rwa [show ([] : List VarId).length + 7 + k = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 by
      simp only [List.length_nil]; omega] at this

/-! ## The traversal -/

theorem staticArgumentsThirdRoot_refines :
    ∀ (fuel : Nat) (expression : Expr),
      MIRCtxRefines expression (staticArgumentsThirdRoot fuel expression)
  | 0, expression => by
    cases expression with
    | Fix r body =>
      cases body with
      | Lam p0 body0 =>
        cases body0 with
        | Lam p1 body1 =>
          cases body1 with
          | Lam p2 body2 => exact mirCtxRefines_refl _
          | _ => exact mirCtxRefines_refl _
        | _ => exact mirCtxRefines_refl _
      | _ => exact mirCtxRefines_refl _
    | _ => exact mirCtxRefines_refl _
  | fuel + 1, expression => by
    unfold staticArgumentsThirdRoot
    split
    · rename_i r p0 p1 p2 body
      dsimp only
      split
      · rename_i guard
        simp only [Bool.and_eq_true] at guard
        have href := staticArgumentThird_local r p0 p1 p2 body
          (not_bne guard.1.1.1.1.1.1.1)
          (not_bne guard.1.1.1.1.1.1.2)
          (not_bne guard.1.1.1.1.1.2)
          (not_bne guard.1.1.1.1.2)
          (not_bne guard.1.1.1.2)
          (not_bne guard.1.1.2)
          guard.2
        have hrec := staticArgumentsThirdRoot_refines fuel
          (.Fix r (.Lam p0 (.Lam p1 (removeThirdArg r body))))
        exact mirCtxRefines_trans href
          (mirCtxRefines_lam (mirCtxRefines_lam (mirCtxRefines_lam
            (mirCtxRefines_app (mirCtxRefines_app hrec (mirCtxRefines_refl _))
              (mirCtxRefines_refl _)))))
      · exact mirCtxRefines_refl _
    · exact mirCtxRefines_refl _

omit sv in
private theorem staticArgumentsThirdRoot_preserves_lam (binder : VarId) (body : Expr) :
    staticArgumentsThirdRoot (exprSize (.Lam binder body)) (.Lam binder body) = .Lam binder body := by
  simp only [staticArgumentsThirdRoot]

theorem staticArgumentsThirdCore_refines (expression : Expr) :
    MIRCtxRefines expression (staticArgumentsThirdCore expression) :=
  rewriteBottomUp_refines
    (fun e => staticArgumentsThirdRoot (exprSize e) e)
    (fun e => staticArgumentsThirdRoot_refines (exprSize e) e)
    staticArgumentsThirdRoot_preserves_lam
    (exprSize expression) expression

/-- Whole-pass certificate for the third-parameter static argument transformation. -/
theorem staticArgumentsThird_refines (expression : Expr) :
    MIRCtxRefines expression (staticArgumentsThird expression) :=
  mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines expression)
    (staticArgumentsThirdCore_refines _)

end Traversal

end Moist.Verified.StaticArgsThird
