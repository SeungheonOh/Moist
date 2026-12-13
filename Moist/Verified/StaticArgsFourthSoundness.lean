import Moist.Verified.FundamentalRefines
import Moist.MIR.LowerTotal
import Moist.Verified.HygieneSoundness
import Moist.Verified.AdvancedTraversal
import Moist.Verified.MIR.Hoist
import Moist.MIR.Optimize.Advanced.StaticArgsFourth

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of the fourth-parameter static argument transformation (`staticArgumentsFourth`)

For a 4+ argument fixed point `Fix r (λp0. λp1. λp2. λp3. B)` where `p3` is invariant across
every recursive call `r arg0 arg1 arg2 p3`, the transformation rewrites it to:

  `λp0. λp1. λp2. λp3. (Fix r (λp0. λp1. λp2. B')) p0 p1 p2`

where `B'` replaces every `r arg0 arg1 arg2 p3` with `r arg0' arg1' arg2'`.

At the UPLC level, inside the worker bodies under `d` local binders:
* Source environment: `… d, p3, p2, p1, p0, r, s, ρ₁`
* Target environment: `… d, p2, p1, p0, r, s', p3, p2_outer, p1_outer, p0_outer, ρ₂`

`StaticArgsFourth.Rel` relates the two bodies, `StaticArgsFourth.rel_eval` proves the
fundamental property under `EnvOK`, `StaticArgsFourth.body_rel` and
`StaticArgsFourth.openRefines_static_fourth` tie the step-indexed knot, and
`Moist.Verified.StaticArgsFourth.staticArgumentsFourth_refines` lifts to `MIRCtxRefines`
via `rewriteBottomUp_refines` and `uniqueOptimizationBinders_refines`.
-/

namespace Moist.Verified.StaticArgsFourth

open Moist.CEK
open Moist.Plutus.Term (Term Const BuiltinType BuiltinFun)
open Moist.Verified (closedAt closedAtList)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual.SoundnessRefines
open Moist.Verified.Contextual.Guarded

/-! ## The syntactic relation -/

mutual
  /-- `Rel e d t₁ t₂`: `t₂` is `t₁` with the invariant fourth argument removed, at
      `d` binders below the recursive worker's environment block. -/
  inductive Rel (e : Nat) : Nat → Term → Term → Prop
    | varLow {d i : Nat} : i ≤ d → Rel e d (.Var i) (.Var i)
    | varParam0 {d : Nat} : Rel e d (.Var (d + 4)) (.Var (d + 3))
    | varParam1 {d : Nat} : Rel e d (.Var (d + 3)) (.Var (d + 2))
    | varParam2 {d : Nat} : Rel e d (.Var (d + 2)) (.Var (d + 1))
    | varParam3 {d : Nat} : Rel e d (.Var (d + 1)) (.Var (d + 6))
    | varHigh {d i : Nat} : d + 6 < i → i ≤ d + 6 + e → Rel e d (.Var i) (.Var (i + 3))
    | call {d : Nat} {a₁ a₂ b₁ b₂ c₁ c₂ : Term} :
        Rel e d a₁ a₂ →
        Rel e d b₁ b₂ →
        Rel e d c₁ c₂ →
        Rel e d (.Apply (.Apply (.Apply (.Apply (.Var (d + 5)) a₁) b₁) c₁) (.Var (d + 1)))
          (.Apply (.Apply (.Apply (.Var (d + 4)) a₂) b₂) c₂)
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
      (hc : closedAt (d + 6 + k) t₁ = true) : closedAt (d + 9 + k) t₂ = true := by
    match h with
    | .varLow hi => simp only [Moist.Verified.closedAt, decide_eq_true_eq] at hc ⊢; omega
    | .varParam0 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varParam1 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varParam2 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varParam3 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varHigh _ _ => simp only [Moist.Verified.closedAt, decide_eq_true_eq] at hc ⊢; omega
    | .call ha hb hcc =>
      simp only [Moist.Verified.closedAt, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
      exact ⟨⟨⟨by omega, ha.closedAt k hc.1.1.1.2⟩, hb.closedAt k hc.1.1.2⟩, hcc.closedAt k hc.1.2⟩
    | .constant | .builtin | .error => simp only [Moist.Verified.closedAt]
    | .lam hb =>
      simp only [Moist.Verified.closedAt] at hc ⊢
      have := hb.closedAt k (by rw [show d + 1 + 6 + k = d + 6 + k + 1 by omega]; exact hc)
      rwa [show d + 1 + 9 + k = d + 9 + k + 1 by omega] at this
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
      (hc : closedAtList (d + 6 + k) ts₁ = true) : closedAtList (d + 9 + k) ts₂ = true := by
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
    - `param0`: source `d + 4` matches target `d + 3`
    - `param1`: source `d + 3` matches target `d + 2`
    - `param2`: source `d + 2` matches target `d + 1`
    - `param3`: source `d + 1` matches target `d + 6`
    - `call`: applying source `d + 5` (`r`) to `u₁, v₁, w₁`, then `d + 1` (`p3`) refines
      applying target `d + 4` (`r`) to `u₂, v₂, w₂`
    - `high`: outer `e` slots `d + 6 + j` on source match `d + 9 + j` on target. -/
structure EnvOK (e k d : Nat) (ρ₁ ρ₂ : CekEnv) : Prop where
  low : ∀ n, 0 < n → n ≤ d →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup n = some v₂ ∧ VR k v₁ v₂
  param0 : ∃ v₁ v₂, ρ₁.lookup (d + 4) = some v₁ ∧ ρ₂.lookup (d + 3) = some v₂ ∧ VR k v₁ v₂
  param1 : ∃ v₁ v₂, ρ₁.lookup (d + 3) = some v₁ ∧ ρ₂.lookup (d + 2) = some v₂ ∧ VR k v₁ v₂
  param2 : ∃ v₁ v₂, ρ₁.lookup (d + 2) = some v₁ ∧ ρ₂.lookup (d + 1) = some v₂ ∧ VR k v₁ v₂
  param3 : ∃ v₁ v₂, ρ₁.lookup (d + 1) = some v₁ ∧ ρ₂.lookup (d + 6) = some v₂ ∧ VR k v₁ v₂
  call : ∃ f a₃ g, ρ₁.lookup (d + 5) = some f ∧ ρ₁.lookup (d + 1) = some a₃ ∧
    ρ₂.lookup (d + 4) = some g ∧
    (∀ i ≤ k, ∀ u₁ u₂, VR i u₁ u₂ →
      ∃ fn₁ gn₂ m₁ m₂,
        (∀ π, steps m₁ (.ret (.funV f :: π) u₁) = .ret π fn₁) ∧
        (∀ π, steps m₂ (.ret (.funV g :: π) u₂) = .ret π gn₂) ∧
        (∀ i' ≤ i, ∀ v₁ v₂, VR i' v₁ v₂ →
          ∃ fn₁' gn₂' m₁' m₂',
            (∀ π, steps m₁' (.ret (.funV fn₁ :: π) v₁) = .ret π fn₁') ∧
            (∀ π, steps m₂' (.ret (.funV gn₂ :: π) v₂) = .ret π gn₂') ∧
            (∀ i'' ≤ i', ∀ w₁ w₂, VR i'' w₁ w₂ →
              ∃ fn₁'' m'', (∀ π, steps m'' (.ret (.funV fn₁' :: π) w₁) = .ret π fn₁'') ∧
                (∀ π₁ π₂, StackRel Guard.trivial i'' π₁ π₂ →
                  ObsRefinesK i'' (.ret (.funV fn₁'' :: π₁) a₃) (.ret (.funV gn₂' :: π₂) w₂)))))
  high : ∀ n, d + 6 < n → n ≤ d + 6 + e →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup (n + 3) = some v₂ ∧ VR k v₁ v₂

theorem EnvOK.mono {e j k d : Nat} {ρ₁ ρ₂ : CekEnv} (hjk : j ≤ k) (h : EnvOK e k d ρ₁ ρ₂) :
    EnvOK e j d ρ₁ ρ₂ := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, ?_, ?_, fun n hn hnd => ?_⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.low n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.param0
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.param1
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.param2
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.param3
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨f, a₃, g, hf, ha₃, hg, hcall⟩ := h.call
    exact ⟨f, a₃, g, hf, ha₃, hg, fun i hi => hcall i (Nat.le_trans hi hjk)⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.high n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩

theorem EnvOK.extend {e k d : Nat} {ρ₁ ρ₂ : CekEnv} {w₁ w₂ : CekValue}
    (h : EnvOK e k d ρ₁ ρ₂) (hw : VR k w₁ w₂) :
    EnvOK e k (d + 1) (ρ₁.extend w₁) (ρ₂.extend w₂) := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, ?_, ?_, fun n hn hnd => ?_⟩
  · by_cases h1 : n = 1
    · subst h1; exact ⟨w₁, w₂, rfl, rfl, hw⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [lookup_extend_succ _ _ _ (by omega), lookup_extend_succ _ _ _ (by omega)]
      exact h.low m (by omega) (by omega)
  · rw [show d + 1 + 4 = d + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]
    exact h.param0
  · rw [show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]
    exact h.param1
  · rw [show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      lookup_extend_succ _ _ _ (by omega)]
    exact h.param2
  · rw [lookup_extend_succ _ _ _ (by omega), show d + 1 + 6 = d + 6 + 1 by omega,
      lookup_extend_succ _ _ _ (by omega)]
    exact h.param3
  · obtain ⟨f, a₃, g, hf, ha₃, hg, hcall⟩ := h.call
    refine ⟨f, a₃, g, ?_, ?_, ?_, hcall⟩
    · rw [show d + 1 + 5 = d + 5 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact hf
    · rw [lookup_extend_succ _ _ _ (by omega)]; exact ha₃
    · rw [show d + 1 + 4 = d + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact hg
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [lookup_extend_succ _ _ _ (by omega), show m + 1 + 3 = (m + 3) + 1 by omega,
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
    | .varParam3 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.param3
      exact var_obs h₁ h₂ hv
    | .varHigh hlo hhi =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.high _ hlo hhi
      exact var_obs h₁ h₂ hv
    | .call (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (c₁ := c₁) (c₂ := c₂) ha hb hc =>
      obtain ⟨f, a₃', g, hf, ha₃', hg, hcall⟩ := henv.call
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      have h₁ : steps 5 (step (.compute π₁ ρ₁
          (.Apply (.Apply (.Apply (.Apply (.Var (d + 5)) a₁) b₁) c₁) (.Var (d + 1))))) =
          .compute (.funV f :: .arg b₁ ρ₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) ρ₁ a₁ := by
        simp only [steps, step, hf]
      have h₂ : steps 4 (step (.compute π₂ ρ₂
          (.Apply (.Apply (.Apply (.Var (d + 4)) a₂) b₂) c₂))) =
          .compute (.funV g :: .arg b₂ ρ₂ :: .arg c₂ ρ₂ :: π₂) ρ₂ a₂ := by
        simp only [steps, step, hg]
      refine obsRefinesK_of_steps_left h₁ (obsRefinesK_of_steps_right h₂ ?_)
      have hstk1 : StackRel Guard.trivial j
          (.funV f :: .arg b₁ ρ₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁)
          (.funV g :: .arg b₂ ρ₂ :: .arg c₂ ρ₂ :: π₂) := by
        refine ⟨trivial, trivial, fun i hi u₁ u₂ hu _ _ => ?_⟩
        obtain ⟨fn₁, gn₂, m₁, m₂, hfn₁, hgn₂, hmid⟩ := hcall i (by omega) u₁ u₂ hu
        have hs1 : steps m₁
            (.ret (.funV f :: .arg b₁ ρ₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) u₁) =
            .ret (.arg b₁ ρ₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) fn₁ := hfn₁ _
        have hs1' : steps 1
            (.ret (.arg b₁ ρ₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) fn₁) =
            .compute (.funV fn₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) ρ₁ b₁ := rfl
        have hs2 : steps m₂ (.ret (.funV g :: .arg b₂ ρ₂ :: .arg c₂ ρ₂ :: π₂) u₂) =
            .ret (.arg b₂ ρ₂ :: .arg c₂ ρ₂ :: π₂) gn₂ := hgn₂ _
        have hs2' : steps 1 (.ret (.arg b₂ ρ₂ :: .arg c₂ ρ₂ :: π₂) gn₂) =
            .compute (.funV gn₂ :: .arg c₂ ρ₂ :: π₂) ρ₂ b₂ := rfl
        refine obsRefinesK_of_steps_left hs1 (obsRefinesK_of_steps_left hs1'
          (obsRefinesK_of_steps_right hs2 (obsRefinesK_of_steps_right hs2' ?_)))
        have hstk2 : StackRel Guard.trivial i
            (.funV fn₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁)
            (.funV gn₂ :: .arg c₂ ρ₂ :: π₂) := by
          refine ⟨trivial, trivial, fun i' hi' v₁ v₂ hv _ _ => ?_⟩
          obtain ⟨fn₁', gn₂', m₁', m₂', hfn₁', hgn₂', hinner⟩ := hmid i' hi' v₁ v₂ hv
          have hs3 : steps m₁'
              (.ret (.funV fn₁ :: .arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) v₁) =
              .ret (.arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) fn₁' := hfn₁' _
          have hs3' : steps 1
              (.ret (.arg c₁ ρ₁ :: .arg (.Var (d + 1)) ρ₁ :: π₁) fn₁') =
              .compute (.funV fn₁' :: .arg (.Var (d + 1)) ρ₁ :: π₁) ρ₁ c₁ := rfl
          have hs4 : steps m₂' (.ret (.funV gn₂ :: .arg c₂ ρ₂ :: π₂) v₂) =
              .ret (.arg c₂ ρ₂ :: π₂) gn₂' := hgn₂' _
          have hs4' : steps 1 (.ret (.arg c₂ ρ₂ :: π₂) gn₂') =
              .compute (.funV gn₂' :: π₂) ρ₂ c₂ := rfl
          refine obsRefinesK_of_steps_left hs3 (obsRefinesK_of_steps_left hs3'
            (obsRefinesK_of_steps_right hs4 (obsRefinesK_of_steps_right hs4' ?_)))
          have hstk3 : StackRel Guard.trivial i'
              (.funV fn₁' :: .arg (.Var (d + 1)) ρ₁ :: π₁) (.funV gn₂' :: π₂) := by
            refine ⟨trivial, trivial, fun i'' hi'' w₁ w₂ hw _ _ => ?_⟩
            obtain ⟨fn₁'', m'', hfn₁'', hobs⟩ := hinner i'' hi'' w₁ w₂ hw
            have hs5 : steps m'' (.ret (.funV fn₁' :: .arg (.Var (d + 1)) ρ₁ :: π₁) w₁) =
                .ret (.arg (.Var (d + 1)) ρ₁ :: π₁) fn₁'' := hfn₁'' _
            have hs6 : steps 2 (.ret (.arg (.Var (d + 1)) ρ₁ :: π₁) fn₁'') =
                .ret (.funV fn₁'' :: π₁) a₃' := by
              simp only [steps, step, ha₃']
            exact obsRefinesK_of_steps_left hs5 (obsRefinesK_of_steps_left hs6
              (hobs π₁ π₂ (stackRel_mono (Nat.le_trans hi'' (Nat.le_trans hi' hi)) hπ)))
          exact rel_eval hc (henv.mono (by omega)) i' (Nat.le_refl _) _ _ hstk3 trivial trivial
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

/-- Source wrapper value `s` for `fix (λr. λp0. λp1. λp2. λp3. bodyS)` in `ρ`. -/
def srcSelf (ρ : CekEnv) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0 bodyS))))) (.Lam 0 selfApp)) ρ

/-- Source recursive value bound to `r`. -/
def srcRec (ρ : CekEnv) : CekValue := .VLam selfApp (ρ.extend (srcSelf bodyS ρ))

/-- Source worker `λp1. λp2. λp3. bodyS` after receiving `a₀`. -/
def srcMid1 (ρ : CekEnv) (a₀ : CekValue) : CekValue :=
  .VLam (.Lam 0 (.Lam 0 bodyS)) (((ρ.extend (srcSelf bodyS ρ)).extend (srcRec bodyS ρ)).extend a₀)

/-- Source worker `λp2. λp3. bodyS` after receiving `a₀` and `a₁`. -/
def srcMid2 (ρ : CekEnv) (a₀ a₁ : CekValue) : CekValue :=
  .VLam (.Lam 0 bodyS) ((((ρ.extend (srcSelf bodyS ρ)).extend (srcRec bodyS ρ)).extend a₀).extend a₁)

/-- Source worker `λp3. bodyS` after receiving `a₀`, `a₁`, and `a₂`. -/
def srcInner (ρ : CekEnv) (a₀ a₁ a₂ : CekValue) : CekValue :=
  .VLam bodyS (((((ρ.extend (srcSelf bodyS ρ)).extend (srcRec bodyS ρ)).extend a₀).extend a₁).extend a₂)

/-- Target wrapper value `s` for `fix (λr. λp0. λp1. λp2. bodyT)` under `a₀, a₁, a₂, a₃`. -/
def tgtSelf (ρ : CekEnv) (a₀ a₁ a₂ a₃ : CekValue) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0 bodyT)))) (.Lam 0 selfApp))
    ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃)

/-- Target recursive value bound to `r`. -/
def tgtRec (ρ : CekEnv) (a₀ a₁ a₂ a₃ : CekValue) : CekValue :=
  .VLam selfApp (((((ρ.extend a₀).extend a₁).extend a₂).extend a₃).extend
    (tgtSelf bodyT ρ a₀ a₁ a₂ a₃))

/-- Target worker `λp1. λp2. bodyT` after receiving `v₀`. -/
def tgtMid (ρ : CekEnv) (a₀ a₁ a₂ a₃ v₀ : CekValue) : CekValue :=
  .VLam (.Lam 0 bodyT) (((((((ρ.extend a₀).extend a₁).extend a₂).extend a₃).extend
    (tgtSelf bodyT ρ a₀ a₁ a₂ a₃)).extend (tgtRec bodyT ρ a₀ a₁ a₂ a₃)).extend v₀)

/-- Target worker `λp2. bodyT` after receiving `v₀` and `v₁`. -/
def tgtInner (ρ : CekEnv) (a₀ a₁ a₂ a₃ v₀ v₁ : CekValue) : CekValue :=
  .VLam bodyT ((((((((ρ.extend a₀).extend a₁).extend a₂).extend a₃).extend
    (tgtSelf bodyT ρ a₀ a₁ a₂ a₃)).extend (tgtRec bodyT ρ a₀ a₁ a₂ a₃)).extend v₀).extend v₁)

theorem src_fix_steps (π : Stack) (ρ : CekEnv) :
    steps 16 (.compute π ρ (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 (.Lam 0 bodyS))))) =
      .ret π (.VLam (.Lam 0 (.Lam 0 (.Lam 0 bodyS)))
        ((ρ.extend (srcSelf bodyS ρ)).extend (srcRec bodyS ρ))) := rfl

theorem src_call_steps_1 (π : Stack) (ρ : CekEnv) (a₀ : CekValue) :
    steps 17 (.ret (.funV (srcRec bodyS ρ) :: π) a₀) = .ret π (srcMid1 bodyS ρ a₀) := rfl

theorem src_call_steps_2 (π : Stack) (ρ : CekEnv) (a₀ a₁ : CekValue) :
    steps 2 (.ret (.funV (srcMid1 bodyS ρ a₀) :: π) a₁) = .ret π (srcMid2 bodyS ρ a₀ a₁) := rfl

theorem src_call_steps_3 (π : Stack) (ρ : CekEnv) (a₀ a₁ a₂ : CekValue) :
    steps 2 (.ret (.funV (srcMid2 bodyS ρ a₀ a₁) :: π) a₂) = .ret π (srcInner bodyS ρ a₀ a₁ a₂) := rfl

theorem tgt_init_steps (π : Stack) (ρ : CekEnv) (a₀ a₁ a₂ a₃ : CekValue) :
    steps 30 (.compute π ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃)
        (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
          (.Var 4)) (.Var 3)) (.Var 2))) =
      .compute π (((((((((ρ.extend a₀).extend a₁).extend a₂).extend a₃).extend
        (tgtSelf bodyT ρ a₀ a₁ a₂ a₃)).extend (tgtRec bodyT ρ a₀ a₁ a₂ a₃)).extend a₀).extend a₁).extend a₂)
        bodyT := by
  have s1 : steps 3 (.compute π ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃)
      (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
        (.Var 4)) (.Var 3)) (.Var 2))) =
      .compute (.arg (.Var 4) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 3) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 2) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) :: π)
        ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃)
        (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) := rfl
  have s2 : steps 16 (.compute
      (.arg (.Var 4) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 3) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 2) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) :: π)
      ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃)
      (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))) =
      .ret (.arg (.Var 4) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 3) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 2) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) :: π)
        (.VLam (.Lam 0 (.Lam 0 bodyT))
          ((((((ρ.extend a₀).extend a₁).extend a₂).extend a₃).extend
            (tgtSelf bodyT ρ a₀ a₁ a₂ a₃)).extend (tgtRec bodyT ρ a₀ a₁ a₂ a₃))) := rfl
  have s3 : steps 11 (.ret
      (.arg (.Var 4) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 3) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) ::
        .arg (.Var 2) ((((ρ.extend a₀).extend a₁).extend a₂).extend a₃) :: π)
      (.VLam (.Lam 0 (.Lam 0 bodyT))
        ((((((ρ.extend a₀).extend a₁).extend a₂).extend a₃).extend
          (tgtSelf bodyT ρ a₀ a₁ a₂ a₃)).extend (tgtRec bodyT ρ a₀ a₁ a₂ a₃)))) =
      .compute π (((((((((ρ.extend a₀).extend a₁).extend a₂).extend a₃).extend
        (tgtSelf bodyT ρ a₀ a₁ a₂ a₃)).extend (tgtRec bodyT ρ a₀ a₁ a₂ a₃)).extend a₀).extend a₁).extend a₂)
        bodyT := rfl
  rw [show (30 : Nat) = 3 + (16 + 11) by omega, steps_trans, s1, steps_trans, s2, s3]

theorem tgt_call_steps_1 (π : Stack) (ρ : CekEnv) (a₀ a₁ a₂ a₃ v₀ : CekValue) :
    steps 17 (.ret (.funV (tgtRec bodyT ρ a₀ a₁ a₂ a₃) :: π) v₀) =
      .ret π (tgtMid bodyT ρ a₀ a₁ a₂ a₃ v₀) := rfl

theorem tgt_call_steps_2 (π : Stack) (ρ : CekEnv) (a₀ a₁ a₂ a₃ v₀ v₁ : CekValue) :
    steps 2 (.ret (.funV (tgtMid bodyT ρ a₀ a₁ a₂ a₃ v₀) :: π) v₁) =
      .ret π (tgtInner bodyT ρ a₀ a₁ a₂ a₃ v₀ v₁) := rfl

end FixedPoints

/-! ## Tying the knot -/

private theorem envRel_mono {e j k : Nat} {ρ₁ ρ₂ : CekEnv} (hjk : j ≤ k)
    (h : EnvRel Guard.trivial k e ρ₁ ρ₂) : EnvRel Guard.trivial j e ρ₁ ρ₂ := by
  intro n hn hnd
  obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h n hn hnd
  exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩

omit sv in
private theorem lookup_extend6 (ρ : CekEnv) (v₁ v₂ v₃ v₄ v₅ v₆ : CekValue) (n : Nat) (hn : 0 < n) :
    ((((((ρ.extend v₁).extend v₂).extend v₃).extend v₄).extend v₅).extend v₆).lookup (n + 6) =
      ρ.lookup n := by
  rw [show n + 6 = n + 5 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 5 = n + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 4 = n + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 3 = n + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 2 = n + 1 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    lookup_extend_succ _ _ _ hn]

omit sv in
private theorem lookup_extend9 (ρ : CekEnv) (v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : CekValue) (n : Nat) (hn : 0 < n) :
    (((((((((ρ.extend v₁).extend v₂).extend v₃).extend v₄).extend v₅).extend v₆).extend v₇).extend v₈).extend v₉).lookup (n + 9) =
      ρ.lookup n := by
  rw [show n + 9 = n + 8 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 8 = n + 7 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 7 = n + 6 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]
  exact lookup_extend6 ρ v₁ v₂ v₃ v₄ v₅ v₆ n hn

/-- The two worker bodies are related in the environments built by the two
    fixed points, at every step index. Note `a₀₂_outer`, `a₁₂_outer`, `a₂₂_outer`
    (the initial outer `p0`, `p1`, and `p2` slots captured in `tgtSelf`/`tgtRec`)
    stay fixed across recursive calls and are always shadowed by `a₀₂`, `a₁₂`,
    and `a₂₂` at slots `3`, `2`, and `1`. -/
theorem body_rel {e : Nat} {bodyS bodyT : Term} (h : Rel e 0 bodyS bodyT) (k : Nat) :
    ∀ {ρ₁ ρ₂ : CekEnv}
      {a₀₂_outer a₁₂_outer a₂₂_outer a₀₁ a₀₂ a₁₁ a₁₂ a₂₁ a₂₂ a₃₁ a₃₂ : CekValue},
      EnvRel Guard.trivial k e ρ₁ ρ₂ →
      VR k a₀₁ a₀₂ → VR k a₁₁ a₁₂ → VR k a₂₁ a₂₂ → VR k a₃₁ a₃₂ →
      Eval Guard.trivial k
        ((((((ρ₁.extend (srcSelf bodyS ρ₁)).extend (srcRec bodyS ρ₁)).extend a₀₁).extend a₁₁).extend a₂₁).extend a₃₁)
        (((((((((ρ₂.extend a₀₂_outer).extend a₁₂_outer).extend a₂₂_outer).extend a₃₂).extend
          (tgtSelf bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₃₂)).extend
          (tgtRec bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₃₂)).extend a₀₂).extend a₁₂).extend a₂₂)
        bodyS bodyT := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro ρ₁ ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₀₁ a₀₂ a₁₁ a₁₂ a₂₁ a₂₂ a₃₁ a₃₂ hρ ha₀ ha₁ ha₂ ha₃
  apply rel_eval h
  refine ⟨fun n hn hnd => by omega, ⟨a₀₁, a₀₂, rfl, rfl, ha₀⟩,
    ⟨a₁₁, a₁₂, rfl, rfl, ha₁⟩, ⟨a₂₁, a₂₂, rfl, rfl, ha₂⟩, ⟨a₃₁, a₃₂, rfl, rfl, ha₃⟩,
    ⟨srcRec bodyS ρ₁, a₃₁, tgtRec bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₃₂, rfl, rfl, rfl, ?_⟩,
    fun n hn hnd => ?_⟩
  · intro i hi u₁ u₂ hu
    refine ⟨srcMid1 bodyS ρ₁ u₁, tgtMid bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₃₂ u₂, 17, 17,
      fun π => src_call_steps_1 bodyS π ρ₁ u₁,
      fun π => tgt_call_steps_1 bodyT π ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₃₂ u₂,
      fun i' hi' v₁ v₂ hv => ?_⟩
    refine ⟨srcMid2 bodyS ρ₁ u₁ v₁, tgtInner bodyT ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₃₂ u₂ v₂, 2, 2,
      fun π => src_call_steps_2 bodyS π ρ₁ u₁ v₁,
      fun π => tgt_call_steps_2 bodyT π ρ₂ a₀₂_outer a₁₂_outer a₂₂_outer a₃₂ u₂ v₂,
      fun i'' hi'' w₁ w₂ hw => ?_⟩
    refine ⟨srcInner bodyS ρ₁ u₁ v₁ w₁, 2, fun π => src_call_steps_3 bodyS π ρ₁ u₁ v₁ w₁,
      fun π₁ π₂ hπ => ?_⟩
    cases i'' with
    | zero => exact obsRefinesK_zero_ret
    | succ i''' =>
      refine obsRefinesK_of_step_ret ?_
      exact ih i''' (by omega) (envRel_mono (by omega) hρ) (valueRel_mono (by omega) hu)
        (valueRel_mono (by omega) hv) (valueRel_mono (by omega) hw)
        (valueRel_mono (by omega) ha₃) i''' (Nat.le_refl _) π₁ π₂
        (stackRel_mono (by omega) hπ) trivial trivial
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [lookup_extend6 _ _ _ _ _ _ _ _ (by omega), show m + 6 + 3 = m + 9 by omega,
      lookup_extend9 _ _ _ _ _ _ _ _ _ _ _ (by omega)]
    exact hρ m (by omega) (by omega)

/-- The source fixed point refines the target that lifts the invariant fourth
    parameter outside the fixed point while preserving the 4-argument interface. -/
theorem openRefines_static_fourth {e : Nat} {bodyS bodyT : Term} (h : Rel e 0 bodyS bodyT) :
    OpenRefines e (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 (.Lam 0 bodyS))))
      (.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0
        (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
          (.Var 4)) (.Var 3)) (.Var 2)))))) := by
  intro k j _ ρ₁ ρ₂ henv i hi π₁ π₂ hπ
  have hρ : EnvRel Guard.trivial i e ρ₁ ρ₂ := fun n hn hnd => by
    obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hi ((valueRel_trivial j v₁ v₂).mpr hv)⟩
  have hinner : ∀ {k : Nat} {σ₁ σ₂ : CekEnv} {a₀₁ a₀₂ a₁₁ a₁₂ a₂₁ a₂₂ : CekValue},
      EnvRel Guard.trivial k e σ₁ σ₂ → VR k a₀₁ a₀₂ → VR k a₁₁ a₁₂ → VR k a₂₁ a₂₂ →
      VR k (srcInner bodyS σ₁ a₀₁ a₁₁ a₂₁)
        (.VLam (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
          (.Var 4)) (.Var 3)) (.Var 2))
          (((σ₂.extend a₀₂).extend a₁₂).extend a₂₂)) :=
    fun {k} {σ₁} {σ₂} {a₀₁} {a₀₂} {a₁₁} {a₁₂} {a₂₁} {a₂₂} hσ ha₀ ha₁ ha₂ =>
      valueRel_lam trivial trivial fun j' hj' a₃₁ a₃₂ ha₃ _ _ => by
      intro i' hi' τ₁ τ₂ hτ _ _
      exact obsRefinesK_of_steps_right (tgt_init_steps bodyT τ₂ _ _ _ _ _)
        (body_rel h i' (envRel_mono (by omega) hσ) (valueRel_mono (by omega) ha₀)
          (valueRel_mono (by omega) ha₁) (valueRel_mono (by omega) ha₂)
          (valueRel_mono (by omega) ha₃) i' (Nat.le_refl _) τ₁ τ₂ hτ trivial trivial)
  have hmid2 : ∀ {k : Nat} {σ₁ σ₂ : CekEnv} {a₀₁ a₀₂ a₁₁ a₁₂ : CekValue},
      EnvRel Guard.trivial k e σ₁ σ₂ → VR k a₀₁ a₀₂ → VR k a₁₁ a₁₂ →
      VR k (srcMid2 bodyS σ₁ a₀₁ a₁₁)
        (.VLam (.Lam 0 (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
          (.Var 4)) (.Var 3)) (.Var 2)))
          ((σ₂.extend a₀₂).extend a₁₂)) :=
    fun {k} {σ₁} {σ₂} {a₀₁} {a₀₂} {a₁₁} {a₁₂} hσ ha₀ ha₁ =>
      valueRel_lam trivial trivial fun j' hj' a₂₁ a₂₂ ha₂ _ _ => by
      intro i' hi' τ₁ τ₂ hτ _ _
      have h₁ : steps 1 (.compute τ₁ (((((σ₁.extend (srcSelf bodyS σ₁)).extend
          (srcRec bodyS σ₁)).extend a₀₁).extend a₁₁).extend a₂₁) (.Lam 0 bodyS)) =
          .ret τ₁ (srcInner bodyS σ₁ a₀₁ a₁₁ a₂₁) := rfl
      have h₂ : steps 1 (.compute τ₂ (((σ₂.extend a₀₂).extend a₁₂).extend a₂₂)
          (.Lam 0 (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
            (.Var 4)) (.Var 3)) (.Var 2)))) =
          .ret τ₂ (.VLam (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
            (.Var 4)) (.Var 3)) (.Var 2))
            (((σ₂.extend a₀₂).extend a₁₂).extend a₂₂)) := rfl
      exact obsRefinesK_of_steps_left h₁ (obsRefinesK_of_steps_right h₂
        (ret_obs (hinner (envRel_mono (by omega) hσ) (valueRel_mono (by omega) ha₀)
          (valueRel_mono (by omega) ha₁) (valueRel_mono hi' ha₂)) trivial trivial hτ))
  have hmid1 : ∀ {k : Nat} {σ₁ σ₂ : CekEnv} {a₀₁ a₀₂ : CekValue},
      EnvRel Guard.trivial k e σ₁ σ₂ → VR k a₀₁ a₀₂ →
      VR k (srcMid1 bodyS σ₁ a₀₁)
        (.VLam (.Lam 0 (.Lam 0 (.Apply (.Apply (.Apply
          (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2))))
          (σ₂.extend a₀₂)) :=
    fun {k} {σ₁} {σ₂} {a₀₁} {a₀₂} hσ ha₀ =>
      valueRel_lam trivial trivial fun j' hj' a₁₁ a₁₂ ha₁ _ _ => by
      intro i' hi' τ₁ τ₂ hτ _ _
      have h₁ : steps 1 (.compute τ₁ ((((σ₁.extend (srcSelf bodyS σ₁)).extend
          (srcRec bodyS σ₁)).extend a₀₁).extend a₁₁) (.Lam 0 (.Lam 0 bodyS))) =
          .ret τ₁ (srcMid2 bodyS σ₁ a₀₁ a₁₁) := rfl
      have h₂ : steps 1 (.compute τ₂ ((σ₂.extend a₀₂).extend a₁₂)
          (.Lam 0 (.Lam 0 (.Apply (.Apply (.Apply
            (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2))))) =
          .ret τ₂ (.VLam (.Lam 0 (.Apply (.Apply (.Apply
            (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2)))
            ((σ₂.extend a₀₂).extend a₁₂)) := rfl
      exact obsRefinesK_of_steps_left h₁ (obsRefinesK_of_steps_right h₂
        (ret_obs (hmid2 (envRel_mono (by omega) hσ) (valueRel_mono (by omega) ha₀)
          (valueRel_mono hi' ha₁)) trivial trivial hτ))
  have houter : VR i
      (.VLam (.Lam 0 (.Lam 0 (.Lam 0 bodyS)))
        ((ρ₁.extend (srcSelf bodyS ρ₁)).extend (srcRec bodyS ρ₁)))
      (.VLam (.Lam 0 (.Lam 0 (.Lam 0 (.Apply (.Apply (.Apply
        (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2))))) ρ₂) :=
    valueRel_lam trivial trivial fun j' hj' a₀₁ a₀₂ ha₀ _ _ => by
      intro i' hi' σ₁ σ₂ hσ _ _
      have h₁ : steps 1 (.compute σ₁ (((ρ₁.extend (srcSelf bodyS ρ₁)).extend
          (srcRec bodyS ρ₁)).extend a₀₁) (.Lam 0 (.Lam 0 (.Lam 0 bodyS)))) =
          .ret σ₁ (srcMid1 bodyS ρ₁ a₀₁) := rfl
      have h₂ : steps 1 (.compute σ₂ (ρ₂.extend a₀₂)
          (.Lam 0 (.Lam 0 (.Lam 0 (.Apply (.Apply (.Apply
            (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2)))))) =
          .ret σ₂ (.VLam (.Lam 0 (.Lam 0 (.Apply (.Apply (.Apply
            (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2))))
            (ρ₂.extend a₀₂)) := rfl
      exact obsRefinesK_of_steps_left h₁ (obsRefinesK_of_steps_right h₂
        (ret_obs (hmid1 (envRel_mono (by omega) hρ) (valueRel_mono hi' ha₀)) trivial trivial hσ))
  have h₂ : steps 1 (.compute π₂ ρ₂
      (.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0 (.Apply (.Apply (.Apply
        (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2))))))) =
      .ret π₂ (.VLam (.Lam 0 (.Lam 0 (.Lam 0 (.Apply (.Apply (.Apply
        (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) (.Var 4)) (.Var 3)) (.Var 2))))) ρ₂) := rfl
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
theorem lower_var (r p0 p1 p2 p3 σ : VarId) (env bs : List VarId) (x : VarId) (idx : Nat)
    (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp3p0 : (p3 == p0) = false)
    (hp2p1 : (p2 == p1) = false) (hp3p1 : (p3 == p1) = false) (hp3p2 : (p3 == p2) = false)
    (hx : (x == r) = false) (hσx : x.uid < σ.uid)
    (h : envLookupT (bs ++ p3 :: p2 :: p1 :: p0 :: r :: σ :: env) x = some idx) :
    ∃ idx', envLookupT (bs ++ p2 :: p1 :: p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env) x = some idx' ∧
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
    by_cases hp3x : (p3 == x) = true
    · have hp2x : (p2 == x) = false := beq_false_of_trans (beq_symm_false hp3p2) hp3x
      have hp1x : (p1 == x) = false := beq_false_of_trans (beq_symm_false hp3p1) hp3x
      have hp0x : (p0 == x) = false := beq_false_of_trans (beq_symm_false hp3p0) hp3x
      simp only [envLookupT, envLookupT.go, hp3x, if_true, Option.map_some] at h
      cases h
      refine ⟨5 + bs.length, ?_, ?_⟩
      · simp only [envLookupT, envLookupT.go, hp2x, hp1x, hp0x, hrx, hσx', hp3x, Bool.false_eq_true,
          if_false, if_true]
        simp
      · rw [show 0 + bs.length + 1 = bs.length + 1 by omega,
          show 5 + bs.length + 1 = bs.length + 6 by omega]
        exact .varParam3
    · simp only [Bool.not_eq_true] at hp3x
      by_cases hp2x : (p2 == x) = true
      · have hp1x : (p1 == x) = false := beq_false_of_trans (beq_symm_false hp2p1) hp2x
        have hp0x : (p0 == x) = false := beq_false_of_trans (beq_symm_false hp2p0) hp2x
        simp only [envLookupT, envLookupT.go, hp3x, hp2x, Bool.false_eq_true, if_false, if_true,
          Option.map_some] at h
        cases h
        refine ⟨0 + bs.length, ?_, ?_⟩
        · simp only [envLookupT, envLookupT.go, hp2x, if_true]
          simp
        · rw [show 1 + bs.length + 1 = bs.length + 2 by omega,
            show 0 + bs.length + 1 = bs.length + 1 by omega]
          exact .varParam2
      · simp only [Bool.not_eq_true] at hp2x
        by_cases hp1x : (p1 == x) = true
        · have hp0x : (p0 == x) = false := beq_false_of_trans (beq_symm_false hp1p0) hp1x
          simp only [envLookupT, envLookupT.go, hp3x, hp2x, hp1x, Bool.false_eq_true, if_false,
            if_true, Option.map_some] at h
          cases h
          refine ⟨1 + bs.length, ?_, ?_⟩
          · simp only [envLookupT, envLookupT.go, hp2x, hp1x, Bool.false_eq_true, if_false, if_true]
            simp
          · rw [show 2 + bs.length + 1 = bs.length + 3 by omega,
              show 1 + bs.length + 1 = bs.length + 2 by omega]
            exact .varParam1
        · simp only [Bool.not_eq_true] at hp1x
          by_cases hp0x : (p0 == x) = true
          · simp only [envLookupT, envLookupT.go, hp3x, hp2x, hp1x, hp0x, Bool.false_eq_true,
              if_false, if_true, Option.map_some] at h
            cases h
            refine ⟨2 + bs.length, ?_, ?_⟩
            · simp only [envLookupT, envLookupT.go, hp2x, hp1x, hp0x, Bool.false_eq_true,
                if_false, if_true]
              simp
            · rw [show 3 + bs.length + 1 = bs.length + 4 by omega,
                show 2 + bs.length + 1 = bs.length + 3 by omega]
              exact .varParam0
          · simp only [Bool.not_eq_true] at hp0x
            have hgo6 : ∀ (l : List VarId), envLookupT.go x l 6 = (envLookupT l x).map (· + 6) := by
              intro l; have := envLookupT.go_shift x l 0 6; simpa only [Nat.zero_add] using this
            have hgo9 : ∀ (l : List VarId), envLookupT.go x l 9 = (envLookupT l x).map (· + 9) := by
              intro l; have := envLookupT.go_shift x l 0 9; simpa only [Nat.zero_add] using this
            simp only [envLookupT, envLookupT.go, hp3x, hp2x, hp1x, hp0x, hrx, hσx',
              Bool.false_eq_true, if_false] at h ⊢
            have h6 := hgo6 env
            have h9 := hgo9 env
            unfold envLookupT at h6 h9
            rw [h6] at h
            rw [h9] at ⊢
            cases he : envLookupT.go x env 0 with
            | none => rw [he] at h; cases h
            | some j =>
              rw [he] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              have hj : j < env.length := envLookupT_bound env x j he
              refine ⟨j + 9 + bs.length, rfl, ?_⟩
              rw [show j + 9 + bs.length + 1 = (j + 6 + bs.length + 1) + 3 by omega]
              exact .varHigh (by omega) (by omega)

omit sv in
/-- A recursive call head `r` and invariant fourth arg `p3` lower to the indices in `Rel.call`. -/
theorem lower_call_vars (r p0 p1 p2 p3 σ : VarId) (env bs : List VarId) (b a3 : VarId)
    (tsb tsa3 : Term)
    (hbr : (b == r) = true) (ha3p3 : (a3 == p3) = true)
    (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false)
    (hp2r : (p2 == r) = false) (hp3r : (p3 == r) = false)
    (hbs : ∀ y ∈ bs,
      (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧
      (y == p2) = false ∧ (y == p3) = false)
    (hb_low : lowerTotalExpr (bs ++ p3 :: p2 :: p1 :: p0 :: r :: σ :: env) (.Var b) = some tsb)
    (ha3_low : lowerTotalExpr (bs ++ p3 :: p2 :: p1 :: p0 :: r :: σ :: env) (.Var a3) = some tsa3) :
    lowerTotalExpr (bs ++ p2 :: p1 :: p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env) (.Var b) =
        some (.Var (bs.length + 4)) ∧
      tsb = .Var (bs.length + 5) ∧ tsa3 = .Var (bs.length + 1) := by
  have hb := lookup_none_of_avoid (fun y hy => (hbs y hy).1) hbr
  have ha3 := lookup_none_of_avoid (fun y hy => (hbs y hy).2.2.2.2) ha3p3
  have hp3b : (p3 == b) = false := beq_false_of_trans hp3r (beq_symm hbr)
  have hp2b : (p2 == b) = false := beq_false_of_trans hp2r (beq_symm hbr)
  have hp1b : (p1 == b) = false := beq_false_of_trans hp1r (beq_symm hbr)
  have hp0b : (p0 == b) = false := beq_false_of_trans hp0r (beq_symm hbr)
  have hrb : (r == b) = true := beq_symm hbr
  have hp3a3 : (p3 == a3) = true := beq_symm ha3p3
  simp only [lowerTotalExpr, expandFix, lowerTotal, envLookupT_append, hb, ha3] at hb_low ha3_low ⊢
  simp only [envLookupT, envLookupT.go, hp3b, hp2b, hp1b, hp0b, hrb, hp3a3,
    Bool.false_eq_true, if_false, if_true, Option.map_some, Option.some.injEq] at hb_low ha3_low ⊢
  refine ⟨?_, ?_, ?_⟩
  · congr 1; omega
  · rw [← hb_low]; congr 1; omega
  · rw [← ha3_low]; congr 1; omega

omit sv in
theorem invariantFourthUses_app_fallback (r p0 p1 p2 p3 : VarId) {f a : Expr}
    (h : ¬ (∃ b arg0 arg1 arg2 arg3,
      f = .App (.App (.App (.Var b) arg0) arg1) arg2 ∧ a = .Var arg3)) :
    invariantFourthUses r p0 p1 p2 p3 (.App f a) =
      (invariantFourthUses r p0 p1 p2 p3 f && invariantFourthUses r p0 p1 p2 p3 a) := by
  cases f with
  | App f' arg2 =>
    cases f' with
    | App f'' arg1 =>
      cases f'' with
      | App f''' arg0 =>
        cases f''' with
        | Var b =>
          cases a with
          | Var arg3 => exact absurd ⟨b, arg0, arg1, arg2, arg3, rfl, rfl⟩ h
          | _ => simp [invariantFourthUses]
        | _ => simp [invariantFourthUses]
      | _ => simp [invariantFourthUses]
    | _ => simp [invariantFourthUses]
  | _ => simp [invariantFourthUses]

omit sv in
theorem removeFourthArg_app_fallback (r : VarId) {f a : Expr}
    (h : ¬ (∃ b arg0 arg1 arg2 arg3,
      f = .App (.App (.App (.Var b) arg0) arg1) arg2 ∧ a = .Var arg3)) :
    removeFourthArg r (.App f a) = .App (removeFourthArg r f) (removeFourthArg r a) := by
  cases f with
  | App f' arg2 =>
    cases f' with
    | App f'' arg1 =>
      cases f'' with
      | App f''' arg0 =>
        cases f''' with
        | Var b =>
          cases a with
          | Var arg3 => exact absurd ⟨b, arg0, arg1, arg2, arg3, rfl, rfl⟩ h
          | _ => simp [removeFourthArg]
        | _ => simp [removeFourthArg]
      | _ => simp [removeFourthArg]
    | _ => simp [removeFourthArg]
  | _ => simp [removeFourthArg]

omit sv in
/-- The fixed-point wrapper preserves `Rel`. -/
theorem rel_wrap {e d : Nat} {B₁ B₂ : Term} (h : Rel e (d + 3) B₁ B₂) :
    Rel e d (fixLamWrapUplc B₁) (fixLamWrapUplc B₂) :=
  .apply (.lam (.apply (.varLow (by omega)) (.varLow (by omega))))
    (.lam (.apply (.lam (.lam h))
      (.lam (.apply (.apply (.varLow (by omega)) (.varLow (by omega))) (.varLow (by omega))))))

omit sv in
theorem avoid_cons {r p0 p1 p2 p3 x : VarId} {bs : List VarId}
    (hx : (x == r) = false ∧ (x == p0) = false ∧ (x == p1) = false ∧
      (x == p2) = false ∧ (x == p3) = false)
    (hbs : ∀ y ∈ bs,
      (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧
      (y == p2) = false ∧ (y == p3) = false) :
    ∀ y ∈ x :: bs,
      (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧
      (y == p2) = false ∧ (y == p3) = false := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hy => exact hbs y hy

omit sv in
mutual
  /-- The source body lowered under `bs, p3, p2, p1, p0, r, σ, env` and the target body
      lowered under `bs, p2, p1, p0, r, σ, p3, p2, p1, p0, env` are related by `Rel`. -/
  theorem lower_rel (r p0 p1 p2 p3 σ : VarId) (env : List VarId)
      (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false)
      (hp2r : (p2 == r) = false) (hp3r : (p3 == r) = false)
      (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp3p0 : (p3 == p0) = false)
      (hp2p1 : (p2 == p1) = false) (hp3p1 : (p3 == p1) = false) (hp3p2 : (p3 == p2) = false)
      (e : Expr) (bs : List VarId) (ts : Term)
      (hinv : invariantFourthUses r p0 p1 p2 p3 e = true) (huid : maxUidExpr e < σ.uid)
      (hbs : ∀ y ∈ bs,
        (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧
        (y == p2) = false ∧ (y == p3) = false)
      (hlow : lowerTotalExpr (bs ++ p3 :: p2 :: p1 :: p0 :: r :: σ :: env) e = some ts) :
      ∃ tt, lowerTotalExpr (bs ++ p2 :: p1 :: p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env)
          (removeFourthArg r e) = some tt ∧
        Rel env.length bs.length ts tt := by
    match e with
    | .Var x =>
      have hx : (x == r) = false := not_bne (by simpa only [invariantFourthUses] using hinv)
      simp only [maxUidExpr] at huid
      simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
      cases hl : envLookupT (bs ++ p3 :: p2 :: p1 :: p0 :: r :: σ :: env) x with
      | none => rw [hl] at hlow; cases hlow
      | some idx =>
        rw [hl] at hlow
        cases hlow
        obtain ⟨idx', h', hrel⟩ := lower_var r p0 p1 p2 p3 σ env bs x idx
          hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2 hx huid hl
        refine ⟨_, ?_, hrel⟩
        simp only [removeFourthArg, lowerTotalExpr, expandFix, lowerTotal, h']
    | .Lit ⟨c, ty⟩ =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      subst hlow
      exact ⟨_, by simp only [removeFourthArg, lowerTotalExpr, expandFix, lowerTotal], .constant⟩
    | .Builtin b =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      subst hlow
      exact ⟨_, by simp only [removeFourthArg, lowerTotalExpr, expandFix, lowerTotal], .builtin⟩
    | .Error =>
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow
      subst hlow
      exact ⟨_, by simp only [removeFourthArg, lowerTotalExpr, expandFix, lowerTotal], .error⟩
    | .Lam x b =>
      simp only [invariantFourthUses, Bool.and_eq_true] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_lam] at hlow
      obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2 b
        (x :: bs) tb hinv.2 (by omega)
        (avoid_cons ⟨not_bne hinv.1.1.1.1.1, not_bne hinv.1.1.1.1.2,
          not_bne hinv.1.1.1.2, not_bne hinv.1.1.2, not_bne hinv.1.2⟩ hbs) htb
      refine ⟨.Lam 0 tt, ?_, .lam hrel⟩
      simp only [removeFourthArg, lowerTotalExpr_lam]
      rw [List.cons_append] at htt
      rw [htt]; rfl
    | .Fix f body =>
      by_cases hl : ∃ x b, body = .Lam x b
      · obtain ⟨x, b, rfl⟩ := hl
        simp only [invariantFourthUses, Bool.and_eq_true] at hinv
        simp only [maxUidExpr] at huid
        let s : VarId := ⟨maxUidExpr (expandFix b) + maxUidExpr (expandFix (removeFourthArg r b)) +
          r.uid + p0.uid + p1.uid + p2.uid + p3.uid + 1, .gen, "s"⟩
        have hs₁ : (freeVars (expandFix b)).contains s = false :=
          maxUidExpr_fresh _ s (by simp only [s]; omega)
        have hs₂ : (freeVars (expandFix (removeFourthArg r b))).contains s = false :=
          maxUidExpr_fresh _ s (by simp only [s]; omega)
        have hsr : (s == r) = false := beq_false_of_uid (by simp only [s]; omega)
        have hsp0 : (s == p0) = false := beq_false_of_uid (by simp only [s]; omega)
        have hsp1 : (s == p1) = false := beq_false_of_uid (by simp only [s]; omega)
        have hsp2 : (s == p2) = false := beq_false_of_uid (by simp only [s]; omega)
        have hsp3 : (s == p3) = false := beq_false_of_uid (by simp only [s]; omega)
        rw [lowerTotalExpr_fix_lam_with_fresh _ f x b s hs₁] at hlow
        obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hlow
        obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 p3 σ env
          hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2 b
          (x :: f :: s :: bs) tb hinv.2.2 (by omega)
          (avoid_cons ⟨not_bne hinv.2.1.1.1.1.1, not_bne hinv.2.1.1.1.1.2,
            not_bne hinv.2.1.1.1.2, not_bne hinv.2.1.1.2, not_bne hinv.2.1.2⟩
            (avoid_cons ⟨not_bne hinv.1.1.1.1.1, not_bne hinv.1.1.1.1.2,
              not_bne hinv.1.1.1.2, not_bne hinv.1.1.2, not_bne hinv.1.2⟩
              (avoid_cons ⟨hsr, hsp0, hsp1, hsp2, hsp3⟩ hbs))) htb
        refine ⟨fixLamWrapUplc tt, ?_, rel_wrap hrel⟩
        simp only [removeFourthArg]
        rw [lowerTotalExpr_fix_lam_with_fresh _ f x _ s hs₂]
        simp only [List.cons_append] at htt
        simp only [lowerTotalExpr] at htt
        rw [htt]; rfl
      · rw [lowerTotalExpr_fix_nonlam_none _ f body (fun x b h => hl ⟨x, b, h⟩)] at hlow
        cases hlow
    | .App f a =>
      simp only [maxUidExpr] at huid
      by_cases hpat : ∃ b arg0 arg1 arg2 arg3,
          f = .App (.App (.App (.Var b) arg0) arg1) arg2 ∧ a = .Var arg3
      · obtain ⟨b, arg0, arg1, arg2, arg3, rfl, rfl⟩ := hpat
        simp only [maxUidExpr] at huid
        by_cases hbr : (b == r) = true
        · simp only [invariantFourthUses, hbr, if_true, Bool.and_eq_true] at hinv
          rw [lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app] at hlow
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
          obtain ⟨f0, ⟨f1, ⟨f2, ⟨tb, htb, ta0, hta0, rfl⟩, ta1, hta1, rfl⟩, ta2, hta2, rfl⟩,
            ta3, hta3, rfl⟩ := hlow
          obtain ⟨htb', rfl, rfl⟩ := lower_call_vars r p0 p1 p2 p3 σ env bs b arg3 tb ta3
            hbr hinv.1.1.1 hp0r hp1r hp2r hp3r hbs htb hta3
          obtain ⟨ta0', hta0', hra0⟩ := lower_rel r p0 p1 p2 p3 σ env
            hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
            arg0 bs ta0 hinv.1.1.2 (by omega) hbs hta0
          obtain ⟨ta1', hta1', hra1⟩ := lower_rel r p0 p1 p2 p3 σ env
            hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
            arg1 bs ta1 hinv.1.2 (by omega) hbs hta1
          obtain ⟨ta2', hta2', hra2⟩ := lower_rel r p0 p1 p2 p3 σ env
            hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
            arg2 bs ta2 hinv.2 (by omega) hbs hta2
          refine ⟨.Apply (.Apply (.Apply (.Var (bs.length + 4)) ta0') ta1') ta2', ?_,
            .call hra0 hra1 hra2⟩
          simp only [removeFourthArg, hbr, if_true]
          rw [lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app,
            htb', hta0', hta1', hta2']; rfl
        · simp only [Bool.not_eq_true] at hbr
          simp only [invariantFourthUses, hbr, Bool.false_eq_true, if_false,
            Bool.and_eq_true] at hinv
          have hinv_f : invariantFourthUses r p0 p1 p2 p3
              (.App (.App (.App (.Var b) arg0) arg1) arg2) = true := by
            rw [invariantFourthUses_app_fallback r p0 p1 p2 p3 (fun ⟨_, _, _, _, _, h, _⟩ => by cases h)]
            rw [invariantFourthUses_app_fallback r p0 p1 p2 p3 (fun ⟨_, _, _, _, _, h, _⟩ => by cases h)]
            rw [invariantFourthUses_app_fallback r p0 p1 p2 p3 (fun ⟨_, _, _, _, _, h, _⟩ => by cases h)]
            simp [invariantFourthUses, bne, hbr, hinv.1.1.2, hinv.1.2, hinv.2]
          have hinv_a : invariantFourthUses r p0 p1 p2 p3 (.Var arg3) = true := by
            simpa only [invariantFourthUses] using hinv.1.1.1
          rw [lowerTotalExpr_app] at hlow
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
          obtain ⟨f₁, hf₁, a₁, ha₁, rfl⟩ := hlow
          obtain ⟨tf, htf, hrf⟩ := lower_rel r p0 p1 p2 p3 σ env
            hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
            (.App (.App (.App (.Var b) arg0) arg1) arg2) bs f₁
            hinv_f (by simp only [maxUidExpr]; omega) hbs hf₁
          obtain ⟨ta, hta, hra⟩ := lower_rel r p0 p1 p2 p3 σ env
            hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
            (.Var arg3) bs a₁
            hinv_a (by simp only [maxUidExpr]; omega) hbs ha₁
          refine ⟨.Apply tf ta, ?_, .apply hrf hra⟩
          have hrem_f : removeFourthArg r (.App (.App (.App (.Var b) arg0) arg1) arg2) =
              .App (.App (.App (.Var b) (removeFourthArg r arg0))
                (removeFourthArg r arg1)) (removeFourthArg r arg2) := by
            rw [removeFourthArg_app_fallback r (fun ⟨_, _, _, _, _, h, _⟩ => by cases h)]
            rw [removeFourthArg_app_fallback r (fun ⟨_, _, _, _, _, h, _⟩ => by cases h)]
            rw [removeFourthArg_app_fallback r (fun ⟨_, _, _, _, _, h, _⟩ => by cases h)]
            simp [removeFourthArg]
          simp only [removeFourthArg, hbr, Bool.false_eq_true, if_false]
          rw [hrem_f] at htf
          simp only [removeFourthArg] at hta
          rw [lowerTotalExpr_app, htf, hta]; rfl
      · rw [invariantFourthUses_app_fallback r p0 p1 p2 p3 hpat, Bool.and_eq_true] at hinv
        rw [lowerTotalExpr_app] at hlow
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
        obtain ⟨f₁, hf₁, a₁, ha₁, rfl⟩ := hlow
        obtain ⟨tf, htf, hrf⟩ := lower_rel r p0 p1 p2 p3 σ env
          hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
          f bs f₁ hinv.1 (by omega) hbs hf₁
        obtain ⟨ta, hta, hra⟩ := lower_rel r p0 p1 p2 p3 σ env
          hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
          a bs a₁ hinv.2 (by omega) hbs ha₁
        refine ⟨.Apply tf ta, ?_, .apply hrf hra⟩
        rw [removeFourthArg_app_fallback r hpat, lowerTotalExpr_app, htf, hta]; rfl
    | .Force t =>
      simp only [invariantFourthUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_force] at hlow
      obtain ⟨t₁, ht₁, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        t bs t₁ hinv huid hbs ht₁
      refine ⟨.Force tt, ?_, .force hrel⟩
      simp only [removeFourthArg, lowerTotalExpr_force, htt]; rfl
    | .Delay t =>
      simp only [invariantFourthUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_delay] at hlow
      obtain ⟨t₁, ht₁, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        t bs t₁ hinv huid hbs ht₁
      refine ⟨.Delay tt, ?_, .delay hrel⟩
      simp only [removeFourthArg, lowerTotalExpr_delay, htt]; rfl
    | .Constr tag args =>
      simp only [invariantFourthUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_constr_of_list] at hlow
      obtain ⟨ts₁, hts₁, rfl⟩ := Option.map_eq_some_iff.mp hlow
      obtain ⟨tt, htt, hrel⟩ := lowerList_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        args bs ts₁ hinv huid hbs hts₁
      refine ⟨.Constr tag tt, ?_, .constr hrel⟩
      simp only [removeFourthArg, lowerTotalExpr_constr_of_list, htt]; rfl
    | .Case scrut alts =>
      simp only [invariantFourthUses, Bool.and_eq_true] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_case_of_list] at hlow
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
      obtain ⟨s₁, hs₁, as₁, has₁, rfl⟩ := hlow
      obtain ⟨st, hst, hrs⟩ := lower_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        scrut bs s₁ hinv.1 (by omega) hbs hs₁
      obtain ⟨at', hat, hra⟩ := lowerList_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        alts bs as₁ hinv.2 (by omega) hbs has₁
      refine ⟨.Case st at', ?_, .case hrs hra⟩
      simp only [removeFourthArg]
      rw [lowerTotalExpr_case_of_list, hst, hat]; rfl
    | .Let binds body =>
      simp only [invariantFourthUses] at hinv
      simp only [maxUidExpr] at huid
      rw [lowerTotalExpr_let] at hlow
      obtain ⟨tt, htt, hrel⟩ := lowerLet_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        binds body bs ts hinv (by omega) (by omega) hbs hlow
      refine ⟨tt, ?_, hrel⟩
      simp only [removeFourthArg]
      rw [lowerTotalExpr_let]; exact htt
  termination_by sizeOf e

  theorem lowerList_rel (r p0 p1 p2 p3 σ : VarId) (env : List VarId)
      (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false)
      (hp2r : (p2 == r) = false) (hp3r : (p3 == r) = false)
      (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp3p0 : (p3 == p0) = false)
      (hp2p1 : (p2 == p1) = false) (hp3p1 : (p3 == p1) = false) (hp3p2 : (p3 == p2) = false)
      (es : List Expr) (bs : List VarId) (ts : List Term)
      (hinv : invariantFourthUsesList r p0 p1 p2 p3 es = true) (huid : maxUidExprList es < σ.uid)
      (hbs : ∀ y ∈ bs,
        (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧
        (y == p2) = false ∧ (y == p3) = false)
      (hlow : lowerTotalExprList (bs ++ p3 :: p2 :: p1 :: p0 :: r :: σ :: env) es = some ts) :
      ∃ tt, lowerTotalExprList (bs ++ p2 :: p1 :: p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env)
          (removeFourthArgList r es) = some tt ∧
        RelList env.length bs.length ts tt := by
    match es with
    | [] =>
      rw [lowerTotalExprList_nil] at hlow
      cases hlow
      exact ⟨[], by simp only [removeFourthArgList, lowerTotalExprList_nil], .nil⟩
    | e :: rest =>
      simp only [invariantFourthUsesList, Bool.and_eq_true] at hinv
      simp only [maxUidExprList] at huid
      rw [lowerTotalExprList_cons] at hlow
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
      obtain ⟨t₁, ht₁, ts₁, hts₁, rfl⟩ := hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        e bs t₁ hinv.1 (by omega) hbs ht₁
      obtain ⟨tts, htts, hrels⟩ := lowerList_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        rest bs ts₁ hinv.2 (by omega) hbs hts₁
      refine ⟨tt :: tts, ?_, .cons hrel hrels⟩
      simp only [removeFourthArgList]
      rw [lowerTotalExprList_cons, htt, htts]; rfl
  termination_by sizeOf es

  theorem lowerLet_rel (r p0 p1 p2 p3 σ : VarId) (env : List VarId)
      (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false)
      (hp2r : (p2 == r) = false) (hp3r : (p3 == r) = false)
      (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp3p0 : (p3 == p0) = false)
      (hp2p1 : (p2 == p1) = false) (hp3p1 : (p3 == p1) = false) (hp3p2 : (p3 == p2) = false)
      (binds : List (VarId × Expr × Bool)) (body : Expr) (bs : List VarId) (ts : Term)
      (hinv : invariantFourthUsesLet r p0 p1 p2 p3 binds body = true)
      (hbinds : maxUidExprBinds binds < σ.uid) (hbody : maxUidExpr body < σ.uid)
      (hbs : ∀ y ∈ bs,
        (y == r) = false ∧ (y == p0) = false ∧ (y == p1) = false ∧
        (y == p2) = false ∧ (y == p3) = false)
      (hlow : lowerTotalLet (bs ++ p3 :: p2 :: p1 :: p0 :: r :: σ :: env)
          (expandFixBinds binds) (expandFix body) = some ts) :
      ∃ tt, lowerTotalLet (bs ++ p2 :: p1 :: p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env)
          (expandFixBinds (removeFourthArgBinds r binds)) (expandFix (removeFourthArg r body)) = some tt ∧
        Rel env.length bs.length ts tt := by
    match binds with
    | [] =>
      simp only [invariantFourthUsesLet] at hinv
      simp only [expandFixBinds, lowerTotalLet] at hlow
      obtain ⟨tt, htt, hrel⟩ := lower_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        body bs ts hinv hbody hbs hlow
      exact ⟨tt, by simpa only [removeFourthArgBinds, expandFixBinds, lowerTotalLet] using htt, hrel⟩
    | (x, rhs, erased) :: rest =>
      simp only [invariantFourthUsesLet, Bool.and_eq_true] at hinv
      simp only [maxUidExprBinds] at hbinds
      simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hlow
      obtain ⟨r₁, hr₁, rest₁, hrest₁, rfl⟩ := hlow
      obtain ⟨tr, htr, hrr⟩ := lower_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        rhs bs r₁ hinv.1.2 (by omega) hbs hr₁
      obtain ⟨trest, htrest, hrrest⟩ := lowerLet_rel r p0 p1 p2 p3 σ env
        hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2
        rest body (x :: bs) rest₁ hinv.2 (by omega) hbody
        (avoid_cons ⟨not_bne hinv.1.1.1.1.1.1, not_bne hinv.1.1.1.1.1.2,
          not_bne hinv.1.1.1.1.2, not_bne hinv.1.1.1.2, not_bne hinv.1.1.2⟩ hbs) hrest₁
      refine ⟨.Apply (.Lam 0 trest) tr, ?_, .apply (.lam hrrest) hrr⟩
      simp only [removeFourthArgBinds, expandFixBinds, lowerTotalLet]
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

omit sv in
private theorem envLookupT_cons_fourth (a b c d : VarId) (env : List VarId)
    (had : (a == d) = false) (hbd : (b == d) = false) (hcd : (c == d) = false) :
    envLookupT (a :: b :: c :: d :: env) d = some 3 := by
  unfold envLookupT envLookupT.go
  simp only [had, Bool.false_eq_true, ↓reduceIte]
  show envLookupT.go d (b :: c :: d :: env) (0 + 1) = some 3
  rw [envLookupT.go_shift d (b :: c :: d :: env) 0 1]
  have h2 : envLookupT.go d (b :: c :: d :: env) 0 = some 2 := envLookupT_cons_third b c d env hbd hcd
  rw [h2]; rfl

/-- Moving an invariant fourth parameter out of a recursive worker while
    retaining the outer `Lam p0 (Lam p1 (Lam p2 (Lam p3 ...)))` calling convention. -/
theorem staticArgumentFourth_local (r p0 p1 p2 p3 : VarId) (body : Expr)
    (hp0r : (p0 == r) = false) (hp1r : (p1 == r) = false)
    (hp2r : (p2 == r) = false) (hp3r : (p3 == r) = false)
    (hp1p0 : (p1 == p0) = false) (hp2p0 : (p2 == p0) = false) (hp3p0 : (p3 == p0) = false)
    (hp2p1 : (p2 == p1) = false) (hp3p1 : (p3 == p1) = false) (hp3p2 : (p3 == p2) = false)
    (hinv : invariantFourthUses r p0 p1 p2 p3 body = true) :
    MIRCtxRefines (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 (.Lam p3 body)))))
      (.Lam p0 (.Lam p1 (.Lam p2 (.Lam p3
        (.App (.App (.App (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 (removeFourthArg r body)))))
          (.Var p0)) (.Var p1)) (.Var p2)))))) := by
  intro env
  let σ : VarId := ⟨maxUidExpr (expandFix body) + maxUidExpr (expandFix (removeFourthArg r body)) +
    maxUidExpr body + p0.uid + p1.uid + p2.uid + p3.uid + 1, .gen, "s"⟩
  have hs₁ : (freeVars (expandFix (.Lam p1 (.Lam p2 (.Lam p3 body))))).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp only [expandFix, maxUidExpr, σ]; omega)
  have hs₂ : (freeVars (expandFix (.Lam p1 (.Lam p2 (removeFourthArg r body))))).contains σ = false :=
    maxUidExpr_fresh _ σ (by simp only [expandFix, maxUidExpr, σ]; omega)
  have hsrc : lowerTotalExpr env (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 (.Lam p3 body))))) =
      ((lowerTotalExpr (p3 :: p2 :: p1 :: p0 :: r :: σ :: env) body).map
        (fun t => Term.Lam 0 (.Lam 0 (.Lam 0 t)))).map fixLamWrapUplc := by
    rw [lowerTotalExpr_fix_lam_with_fresh env r p0 (.Lam p1 (.Lam p2 (.Lam p3 body))) σ hs₁]
    change (lowerTotalExpr (p0 :: r :: σ :: env) (.Lam p1 (.Lam p2 (.Lam p3 body)))).map fixLamWrapUplc = _
    rw [lowerTotalExpr_lam, lowerTotalExpr_lam, lowerTotalExpr_lam]
    cases lowerTotalExpr (p3 :: p2 :: p1 :: p0 :: r :: σ :: env) body <;> rfl
  have hp0_lookup : lowerTotalExpr (p3 :: p2 :: p1 :: p0 :: env) (.Var p0) = some (.Var 4) := by
    simp only [lowerTotalExpr, expandFix, lowerTotal,
      envLookupT_cons_fourth p3 p2 p1 p0 env hp3p0 hp2p0 hp1p0]
  have hp1_lookup : lowerTotalExpr (p3 :: p2 :: p1 :: p0 :: env) (.Var p1) = some (.Var 3) := by
    simp only [lowerTotalExpr, expandFix, lowerTotal,
      envLookupT_cons_third p3 p2 p1 (p0 :: env) hp3p1 hp2p1]
  have hp2_lookup : lowerTotalExpr (p3 :: p2 :: p1 :: p0 :: env) (.Var p2) = some (.Var 2) := by
    simp only [lowerTotalExpr, expandFix, lowerTotal,
      envLookupT_cons_second p3 p2 (p1 :: p0 :: env) hp3p2]
  have htgt : lowerTotalExpr env
      (.Lam p0 (.Lam p1 (.Lam p2 (.Lam p3
        (.App (.App (.App (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 (removeFourthArg r body)))))
          (.Var p0)) (.Var p1)) (.Var p2)))))) =
      ((lowerTotalExpr (p2 :: p1 :: p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env)
        (removeFourthArg r body)).map
        (fun bodyT => Term.Apply (.Apply (.Apply (fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT)))
          (.Var 4)) (.Var 3)) (.Var 2))).map
        (fun t => Term.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0 t)))) := by
    rw [lowerTotalExpr_lam, lowerTotalExpr_lam, lowerTotalExpr_lam, lowerTotalExpr_lam,
      lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app,
      hp0_lookup, hp1_lookup, hp2_lookup,
      lowerTotalExpr_fix_lam_with_fresh (p3 :: p2 :: p1 :: p0 :: env) r p0
        (.Lam p1 (.Lam p2 (removeFourthArg r body))) σ hs₂]
    rw [show lowerTotal (p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env)
        (expandFix (.Lam p1 (.Lam p2 (removeFourthArg r body)))) =
      lowerTotalExpr (p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env)
        (.Lam p1 (.Lam p2 (removeFourthArg r body))) from rfl,
      lowerTotalExpr_lam, lowerTotalExpr_lam]
    cases lowerTotalExpr (p2 :: p1 :: p0 :: r :: σ :: p3 :: p2 :: p1 :: p0 :: env)
      (removeFourthArg r body) <;> rfl
  rw [hsrc, htgt]
  cases hB : lowerTotalExpr (p3 :: p2 :: p1 :: p0 :: r :: σ :: env) body with
  | none => exact ⟨fun h => absurd h (by simp), trivial⟩
  | some bodyS =>
    obtain ⟨bodyT, hbodyT, hrel⟩ := lower_rel r p0 p1 p2 p3 σ env
      hp0r hp1r hp2r hp3r hp1p0 hp2p0 hp3p0 hp2p1 hp3p1 hp3p2 body [] bodyS hinv
      (by simp only [σ]; omega) (fun _ h => absurd h List.not_mem_nil) hB
    simp only [List.nil_append] at hbodyT
    rw [hbodyT]
    simp only [Option.map_some, Option.isSome_some]
    refine ⟨fun _ => trivial, ?_⟩
    refine ctxRefines_of_openRefines (fun k hk => ?_) (openRefines_static_fourth hrel)
    simp only [fixLamWrapUplc, closedAt, Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ?_, ⟨⟨by omega, by omega⟩, by omega⟩⟩, by omega⟩, by omega⟩, by omega⟩
    have hidx : ([] : List VarId).length + 6 + k = k + 1 + 1 + 1 + 1 + 1 + 1 := by
      simp only [List.length_nil]; omega
    have := hrel.closedAt k (by rw [hidx]; exact hk.2.1)
    rwa [show ([] : List VarId).length + 9 + k = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by
      simp only [List.length_nil]; omega] at this

/-! ## The traversal -/

theorem staticArgumentsFourthRoot_refines :
    ∀ (fuel : Nat) (expression : Expr),
      MIRCtxRefines expression (staticArgumentsFourthRoot fuel expression)
  | 0, expression => by
    cases expression with
    | Fix r body =>
      cases body with
      | Lam p0 body0 =>
        cases body0 with
        | Lam p1 body1 =>
          cases body1 with
          | Lam p2 body2 =>
            cases body2 with
            | Lam p3 body3 => exact mirCtxRefines_refl _
            | _ => exact mirCtxRefines_refl _
          | _ => exact mirCtxRefines_refl _
        | _ => exact mirCtxRefines_refl _
      | _ => exact mirCtxRefines_refl _
    | _ => exact mirCtxRefines_refl _
  | fuel + 1, expression => by
    unfold staticArgumentsFourthRoot
    split
    · rename_i r p0 p1 p2 p3 body
      dsimp only
      split
      · rename_i guard
        simp only [Bool.and_eq_true] at guard
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0r, hp1r⟩, hp2r⟩, hp3r⟩, hp1p0⟩, hp2p0⟩, hp3p0⟩, hp2p1⟩, hp3p1⟩, hp3p2⟩,
          _hfree⟩, hinv⟩ := guard
        have href := staticArgumentFourth_local r p0 p1 p2 p3 body
          (not_bne hp0r) (not_bne hp1r) (not_bne hp2r) (not_bne hp3r)
          (not_bne hp1p0) (not_bne hp2p0) (not_bne hp3p0)
          (not_bne hp2p1) (not_bne hp3p1) (not_bne hp3p2) hinv
        have hrec := staticArgumentsFourthRoot_refines fuel
          (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 (removeFourthArg r body)))))
        exact mirCtxRefines_trans href
          (mirCtxRefines_lam (mirCtxRefines_lam (mirCtxRefines_lam (mirCtxRefines_lam
            (mirCtxRefines_app (mirCtxRefines_app (mirCtxRefines_app hrec
              (mirCtxRefines_refl _)) (mirCtxRefines_refl _)) (mirCtxRefines_refl _))))))
      · exact mirCtxRefines_refl _
    · exact mirCtxRefines_refl _

omit sv in
private theorem staticArgumentsFourthRoot_preserves_lam (binder : VarId) (body : Expr) :
    staticArgumentsFourthRoot (exprSize (.Lam binder body)) (.Lam binder body) = .Lam binder body := by
  simp only [staticArgumentsFourthRoot]

theorem staticArgumentsFourthCore_refines (expression : Expr) :
    MIRCtxRefines expression (staticArgumentsFourthCore expression) :=
  rewriteBottomUp_refines
    (fun e => staticArgumentsFourthRoot (exprSize e) e)
    (fun e => staticArgumentsFourthRoot_refines (exprSize e) e)
    staticArgumentsFourthRoot_preserves_lam
    (exprSize expression) expression

/-- Whole-pass certificate for the fourth-parameter static argument transformation. -/
theorem staticArgumentsFourth_refines (expression : Expr) :
    MIRCtxRefines expression (staticArgumentsFourth expression) :=
  mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines expression)
    (staticArgumentsFourthCore_refines _)

end Traversal

end Moist.Verified.StaticArgsFourth
