import Moist.Verified.FundamentalRefines
import Moist.MIR.LowerTotal
import Moist.Verified.StaticArguments.Semantics

variable [sv : Moist.CEK.SemVariant]

/-! # Recursive Tuple-Unboxing at the UPLC Level

Provides `openRefines_unbox2` (for both continuation and direct 2-argument
tuple-unboxing) and `openRefines_unbox3` (for 3-argument nested-pair unboxing),
proved for every `SemVariant` via step-indexed logical relations.
-/

namespace Moist.Verified.UnboxFixTuple

open Moist.CEK
open Moist.Plutus.Term
open Moist.Verified (closedAt closedAtList)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual.SoundnessRefines
open Moist.Verified.Contextual.Guarded
open Moist.Verified.StaticArguments (selfApp)

private abbrev VR := ValueRel Guard.trivial

omit sv in
private theorem lookup_extend_succ (ρ : CekEnv) (v : CekValue) (n : Nat) (hn : 0 < n) :
    (ρ.extend v).lookup (n + 1) = ρ.lookup n := by
  match n, hn with
  | m + 1, _ => rfl

omit sv in
private theorem lookup_zero (ρ : CekEnv) : ρ.lookup 0 = none := by
  cases ρ <;> rfl

private theorem envRel_mono {e j k : Nat} {ρ₁ ρ₂ : CekEnv} (hjk : j ≤ k)
    (h : EnvRel Guard.trivial k e ρ₁ ρ₂) : EnvRel Guard.trivial j e ρ₁ ρ₂ := by
  intro n hn hnd
  obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h n hn hnd
  exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩

private theorem stackRel_mono {j k : Nat} {π₁ π₂ : Stack} (hjk : j ≤ k)
    (h : StackRel Guard.trivial k π₁ π₂) : StackRel Guard.trivial j π₁ π₂ :=
  ⟨trivial, trivial, fun i hi v₁ v₂ hv _ _ => h.2.2 i (Nat.le_trans hi hjk) v₁ v₂ hv trivial trivial⟩

private theorem closed_self_eval {j i e : Nat} {ρ₁ ρ₂ : CekEnv} {t : Term}
    (ht : closedAt e t = true) (henv : EnvRefinesK j e ρ₁ ρ₂) (hi : i ≤ j)
    {σ₁ σ₂ : Stack} (hσ : StackRel Guard.trivial i σ₁ σ₂) :
    ObsRefinesK i (.compute σ₁ ρ₁ t) (.compute σ₂ ρ₂ t) :=
  Moist.Verified.FundamentalRefines.ftlr e t ht j j (Nat.le_refl _) ρ₁ ρ₂ henv i hi σ₁ σ₂
    (stackRefK_iff_stackRel.mpr hσ)

private theorem steps_succ_step (m : Nat) (st : State) : steps (m + 1) st = step (steps m st) := by
  induction m generalizing st with
  | zero => rfl
  | succ n ih => exact ih (step st)

private theorem steps_add (a b : Nat) (st : State) : steps (a + b) st = steps b (steps a st) := by
  induction b generalizing st with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, steps_succ_step, steps_succ_step, ih]

private theorem obsRefinesK_step_left_nonterminal {k : Nat} {s₁ s₂ : State}
    (hh : ∀ v, s₁ ≠ .halt v) (he : s₁ ≠ .error)
    (h : ObsRefinesK k (step s₁) s₂) : ObsRefinesK (k + 1) s₁ s₂ := by
  refine ⟨fun v ⟨n, hn, hhalt⟩ => ?_, fun n hn herr => ?_⟩
  · cases n with
    | zero => exact absurd hhalt (hh v)
    | succ m =>
      have hm : steps m (step s₁) = .halt v := by simpa [steps] using hhalt
      exact h.1 v ⟨m, by omega, hm⟩
  · cases n with
    | zero => exact absurd herr he
    | succ m =>
      have hm : steps m (step s₁) = .error := by simpa [steps] using herr
      exact h.2 m (by omega) hm

private theorem obsRefinesK_ret_zero (f : Frame) (π₁ : Stack) (v₁ : CekValue) (s₂ : State) :
    ObsRefinesK 0 (.ret (f :: π₁) v₁) s₂ := by
  refine ⟨fun v ⟨n, hn, hhalt⟩ => ?_, fun n hn herr => ?_⟩
  · have : n = 0 := by omega
    subst this; simp [steps] at hhalt
  · have : n = 0 := by omega
    subst this; simp [steps] at herr

private theorem obsRefinesK_of_ret_cons_steps {j n₁ n₂ : Nat}
    {f : Frame} {π₁ : Stack} {v₁ : CekValue} {s₂ s₁' s₂' : State}
    (h1 : steps (n₁ + 1) (.ret (f :: π₁) v₁) = s₁')
    (h2 : steps n₂ s₂ = s₂')
    (hbody : ∀ j' < j, ObsRefinesK j' s₁' s₂') :
    ObsRefinesK j (.ret (f :: π₁) v₁) s₂ := by
  cases j with
  | zero => exact obsRefinesK_ret_zero f π₁ v₁ s₂
  | succ j' =>
    have hstep1 : steps n₁ (step (.ret (f :: π₁) v₁)) = s₁' := by
      simpa [steps] using h1
    exact obsRefinesK_step_left_nonterminal (by simp) (by simp)
      (obsRefinesK_of_steps_left hstep1
        (obsRefinesK_of_steps_right h2 (hbody j' (Nat.lt_succ_self j'))))

private theorem var_obs {k n m : Nat} {ρ₁ ρ₂ : CekEnv} {v₁ v₂ : CekValue}
    (h₁ : ρ₁.lookup n = some v₁) (h₂ : ρ₂.lookup m = some v₂) (hv : VR k v₁ v₂) :
    Eval Guard.trivial k ρ₁ ρ₂ (.Var n) (.Var m) := by
  refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
  simp only [step, h₁, h₂]
  exact ret_obs (valueRel_mono (by omega) hv) trivial trivial hπ

private theorem steps_ret_constr2_arg1 (π : Stack) (ρ : CekEnv) (rS : CekValue)
    (v1 : CekValue) (e2 : Term) :
    steps 1 (.ret (.constrField 0 [] [e2] ρ :: .funV rS :: π) v1) =
      .compute (.constrField 0 [v1] [] ρ :: .funV rS :: π) ρ e2 := by
  simp [steps, step]

private theorem steps_ret_constr2_arg2 (π : Stack) (ρ : CekEnv) (rS : CekValue)
    (v1 v2 : CekValue) :
    steps 1 (.ret (.constrField 0 [v1] [] ρ :: .funV rS :: π) v2) =
      .ret (.funV rS :: π) (.VConstr 0 [v1, v2]) := by
  simp [steps, step]

/-! ## 2-Argument Pair Unboxing (`Rel2`, continuation and direct forms) -/

section TwoArg

def src2Offset (cont : Bool) : Nat := if cont then 6 else 5
def src2CallIdx (cont : Bool) (d : Nat) : Nat := if cont then d + 1 else d + 4
def src2X2Idx (cont : Bool) (d : Nat) : Nat := if cont then d + 2 else d + 1
def src2X1Idx (cont : Bool) (d : Nat) : Nat := if cont then d + 3 else d + 2
def src2Shift (cont : Bool) : Nat := if cont then 2 else 1

mutual
  /-- `Rel2 cont e d t₁ t₂`: source body `t₁` vs unboxed 2-arg body `t₂`. -/
  inductive Rel2 (cont : Bool) (e : Nat) : Nat → Term → Term → Prop
    | varLow {d i : Nat} : i ≤ d → Rel2 cont e d (.Var i) (.Var i)
    | varX2 {d : Nat} : Rel2 cont e d (.Var (src2X2Idx cont d)) (.Var (d + 1))
    | varX1 {d : Nat} : Rel2 cont e d (.Var (src2X1Idx cont d)) (.Var (d + 2))
    | varHigh {d i : Nat} : d + src2Offset cont < i → i ≤ d + src2Offset cont + e →
        Rel2 cont e d (.Var i) (.Var (i - src2Shift cont))
    | call {d : Nat} {e1 e2 e1' e2' : Term} :
        Rel2 cont e d e1 e1' → Rel2 cont e d e2 e2' →
        Rel2 cont e d (.Apply (.Var (src2CallIdx cont d)) (.Constr 0 [e1, e2]))
          (.Apply (.Apply (.Var (d + 3)) e1') e2')
    | constant {d : Nat} {c : Const × BuiltinType} : Rel2 cont e d (.Constant c) (.Constant c)
    | builtin {d : Nat} {b : BuiltinFun} : Rel2 cont e d (.Builtin b) (.Builtin b)
    | error {d : Nat} : Rel2 cont e d .Error .Error
    | lam {d x : Nat} {b₁ b₂ : Term} :
        Rel2 cont e (d + 1) b₁ b₂ → Rel2 cont e d (.Lam x b₁) (.Lam x b₂)
    | apply {d : Nat} {f₁ f₂ a₁ a₂ : Term} :
        Rel2 cont e d f₁ f₂ → Rel2 cont e d a₁ a₂ → Rel2 cont e d (.Apply f₁ a₁) (.Apply f₂ a₂)
    | force {d : Nat} {t₁ t₂ : Term} :
        Rel2 cont e d t₁ t₂ → Rel2 cont e d (.Force t₁) (.Force t₂)
    | delay {d : Nat} {t₁ t₂ : Term} :
        Rel2 cont e d t₁ t₂ → Rel2 cont e d (.Delay t₁) (.Delay t₂)
    | constr {d tag : Nat} {ts₁ ts₂ : List Term} :
        Rel2List cont e d ts₁ ts₂ → Rel2 cont e d (.Constr tag ts₁) (.Constr tag ts₂)
    | case {d : Nat} {s₁ s₂ : Term} {as₁ as₂ : List Term} :
        Rel2 cont e d s₁ s₂ → Rel2List cont e d as₁ as₂ → Rel2 cont e d (.Case s₁ as₁) (.Case s₂ as₂)

  inductive Rel2List (cont : Bool) (e : Nat) : Nat → List Term → List Term → Prop
    | nil {d : Nat} : Rel2List cont e d [] []
    | cons {d : Nat} {t₁ t₂ : Term} {ts₁ ts₂ : List Term} :
        Rel2 cont e d t₁ t₂ → Rel2List cont e d ts₁ ts₂ → Rel2List cont e d (t₁ :: ts₁) (t₂ :: ts₂)
end

omit sv in
mutual
  theorem Rel2.closedAt {cont : Bool} {e d : Nat} {t₁ t₂ : Term} (h : Rel2 cont e d t₁ t₂) (k : Nat)
      (hc : closedAt (d + src2Offset cont + k) t₁ = true) : closedAt (d + 4 + k) t₂ = true := by
    match h with
    | .varLow hi => simp only [Moist.Verified.closedAt, decide_eq_true_eq] at hc ⊢; omega
    | .varX2 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varX1 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varHigh hlo hhi =>
      cases cont <;> simp only [src2Offset, src2Shift, Bool.false_eq_true, ite_false, ite_true,
        Moist.Verified.closedAt, decide_eq_true_eq] at hlo hhi hc ⊢ <;> omega
    | .call he1 he2 =>
      simp only [Moist.Verified.closedAt, Moist.Verified.closedAtList, Bool.and_eq_true, Bool.and_true] at hc
      have h1 := he1.closedAt k hc.2.1
      have h2 := he2.closedAt k hc.2.2
      simp only [Moist.Verified.closedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, h1⟩, h2⟩
    | .constant | .builtin | .error => simp only [Moist.Verified.closedAt]
    | .lam hb =>
      simp only [Moist.Verified.closedAt] at hc ⊢
      have := hb.closedAt k (by rw [show d + 1 + src2Offset cont + k = d + src2Offset cont + k + 1 by omega]; exact hc)
      rwa [show d + 1 + 4 + k = d + 4 + k + 1 by omega] at this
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

  theorem Rel2List.closedAt {cont : Bool} {e d : Nat} {ts₁ ts₂ : List Term}
      (h : Rel2List cont e d ts₁ ts₂) (k : Nat)
      (hc : closedAtList (d + src2Offset cont + k) ts₁ = true) :
      closedAtList (d + 4 + k) ts₂ = true := by
    match h with
    | .nil => simp only [Moist.Verified.closedAtList]
    | .cons ht hts =>
      simp only [Moist.Verified.closedAtList, Bool.and_eq_true] at hc ⊢
      exact ⟨ht.closedAt k hc.1, hts.closedAt k hc.2⟩
end

structure EnvOK2 (cont : Bool) (e k d : Nat) (ρ₁ ρ₂ : CekEnv) : Prop where
  low : ∀ n, 0 < n → n ≤ d →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup n = some v₂ ∧ VR k v₁ v₂
  x2 : ∃ v₁ v₂, ρ₁.lookup (src2X2Idx cont d) = some v₁ ∧ ρ₂.lookup (d + 1) = some v₂ ∧ VR k v₁ v₂
  x1 : ∃ v₁ v₂, ρ₁.lookup (src2X1Idx cont d) = some v₁ ∧ ρ₂.lookup (d + 2) = some v₂ ∧ VR k v₁ v₂
  call : ∃ (rS rT : CekValue) (tgtP : CekValue → CekValue),
    ρ₁.lookup (src2CallIdx cont d) = some rS ∧ ρ₂.lookup (d + 3) = some rT ∧
    (∀ π v1', ∃ m, steps m (.ret (.funV rT :: π) v1') = .ret π (tgtP v1')) ∧
    (∀ j ≤ k, ∀ v1 v1' v2 v2', VR j v1 v1' → VR j v2 v2' →
      ∀ π₁ π₂, StackRel Guard.trivial j π₁ π₂ →
        ObsRefinesK j (.ret (.funV rS :: π₁) (.VConstr 0 [v1, v2]))
          (.ret (.funV (tgtP v1') :: π₂) v2'))
  high : ∀ n, d + src2Offset cont < n → n ≤ d + src2Offset cont + e →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup (n - src2Shift cont) = some v₂ ∧ VR k v₁ v₂

theorem EnvOK2.mono {cont : Bool} {e j k d : Nat} {ρ₁ ρ₂ : CekEnv}
    (hjk : j ≤ k) (h : EnvOK2 cont e k d ρ₁ ρ₂) : EnvOK2 cont e j d ρ₁ ρ₂ := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, fun n hlo hhi => ?_⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.low n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x2
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x1
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨rS, rT, tgtP, hrS, hrT, hpart, href⟩ := h.call
    exact ⟨rS, rT, tgtP, hrS, hrT, hpart, fun j' hj' => href j' (Nat.le_trans hj' hjk)⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.high n hlo hhi
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩

theorem EnvOK2.extend {cont : Bool} {e k d : Nat} {ρ₁ ρ₂ : CekEnv} {w₁ w₂ : CekValue}
    (h : EnvOK2 cont e k d ρ₁ ρ₂) (hw : VR k w₁ w₂) :
    EnvOK2 cont e k (d + 1) (ρ₁.extend w₁) (ρ₂.extend w₂) := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, fun n hlo hhi => ?_⟩
  · by_cases h1 : n = 1
    · subst h1; exact ⟨w₁, w₂, rfl, rfl, hw⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [lookup_extend_succ _ _ _ (by omega), lookup_extend_succ _ _ _ (by omega)]
      exact h.low m (by omega) (by omega)
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x2
    refine ⟨v₁, v₂, ?_, ?_, hv⟩
    · cases cont <;> simp only [src2X2Idx, Bool.false_eq_true, ite_false, ite_true] at h₁ ⊢
      · rw [lookup_extend_succ _ _ (d + 1) (by omega)]; exact h₁
      · rw [show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact h₁
    · rw [lookup_extend_succ _ _ (d + 1) (by omega)]; exact h₂
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x1
    refine ⟨v₁, v₂, ?_, ?_, hv⟩
    · cases cont <;> simp only [src2X1Idx, Bool.false_eq_true, ite_false, ite_true] at h₁ ⊢
      · rw [show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact h₁
      · rw [show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact h₁
    · rw [show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact h₂
  · obtain ⟨rS, rT, tgtP, hrS, hrT, hpart, href⟩ := h.call
    refine ⟨rS, rT, tgtP, ?_, ?_, hpart, href⟩
    · cases cont <;> simp only [src2CallIdx, Bool.false_eq_true, ite_false, ite_true] at hrS ⊢
      · rw [show d + 1 + 4 = d + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact hrS
      · rw [lookup_extend_succ _ _ (d + 1) (by omega)]; exact hrS
    · rw [show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact hrT
  · cases cont <;> simp only [src2Offset, src2Shift, Bool.false_eq_true, ite_false, ite_true] at hlo hhi ⊢
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hhi' : m ≤ d + 5 + e := by omega
      have hlo' : d + 5 < m := by omega
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [lookup_extend_succ _ _ _ (by omega), hsub, lookup_extend_succ _ _ _ (by omega)]
      exact h.high m hlo' hhi'
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hhi' : m ≤ d + 6 + e := by omega
      have hlo' : d + 6 < m := by omega
      have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [lookup_extend_succ _ _ _ (by omega), hsub, lookup_extend_succ _ _ _ (by omega)]
      exact h.high m hlo' hhi'

private theorem steps_call2_lhs (π : Stack) (ρ : CekEnv) (idx : Nat) (rS : CekValue)
    (e1 e2 : Term) (hr : ρ.lookup idx = some rS) :
    steps 3 (step (.compute π ρ (.Apply (.Var idx) (.Constr 0 [e1, e2])))) =
      .compute (.constrField 0 [] [e2] ρ :: .funV rS :: π) ρ e1 := by
  simp [steps, step, hr]

private theorem steps_call2_rhs (π : Stack) (ρ : CekEnv) (idx : Nat) (rT : CekValue)
    (e1' e2' : Term) (hr : ρ.lookup idx = some rT) :
    steps 3 (step (.compute π ρ (.Apply (.Apply (.Var idx) e1') e2'))) =
      .compute (.funV rT :: .arg e2' ρ :: π) ρ e1' := by
  simp [steps, step, hr]

mutual
  theorem rel2_eval {cont : Bool} {e d : Nat} {t₁ t₂ : Term} (h : Rel2 cont e d t₁ t₂)
      {k : Nat} {ρ₁ ρ₂ : CekEnv} (henv : EnvOK2 cont e k d ρ₁ ρ₂) :
      Eval Guard.trivial k ρ₁ ρ₂ t₁ t₂ := by
    match h with
    | .varLow (i := i) hi =>
      by_cases hi0 : i = 0
      · subst hi0
        refine eval_of_step fun j _ _ _ _ _ _ => ?_
        simp only [step, lookup_zero]
        exact obsRefinesK_error_error j
      · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.low i (by omega) hi
        exact var_obs h₁ h₂ hv
    | .varX2 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.x2
      exact var_obs h₁ h₂ hv
    | .varX1 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.x1
      exact var_obs h₁ h₂ hv
    | .varHigh hlo hhi =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.high _ hlo hhi
      exact var_obs h₁ h₂ hv
    | .call (e2' := e2') he1 he2 =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      obtain ⟨rS, rT, tgtP, hrS, hrT, hpart, href⟩ := henv.call
      have ih1 := rel2_eval he1 (henv.mono (j := j) (by omega))
      have ih2 := rel2_eval he2 (henv.mono (j := j) (by omega))
      refine obsRefinesK_of_steps_left (steps_call2_lhs π₁ ρ₁ _ rS _ _ hrS)
        (obsRefinesK_of_steps_right (steps_call2_rhs π₂ ρ₂ _ rT _ _ hrT) ?_)
      refine ih1 j (Nat.le_refl _) _ _ ⟨trivial, trivial, fun j1 hj1 v1 v1' hv1 _ _ => ?_⟩
        trivial trivial
      obtain ⟨m, hm⟩ := hpart (.arg e2' ρ₂ :: π₂) v1'
      have hm' : steps (m + 1) (.ret (.funV rT :: .arg e2' ρ₂ :: π₂) v1') =
          .compute (.funV (tgtP v1') :: π₂) ρ₂ e2' := by
        rw [steps_succ_step, hm]; rfl
      refine obsRefinesK_of_steps_left (steps_ret_constr2_arg1 π₁ ρ₁ rS v1 _)
        (obsRefinesK_of_steps_right hm' ?_)
      refine ih2 j1 hj1 _ _ ⟨trivial, trivial, fun j2 hj2 v2 v2' hv2 _ _ => ?_⟩
        trivial trivial
      refine obsRefinesK_of_steps_left (steps_ret_constr2_arg2 π₁ ρ₁ rS v1 v2) ?_
      exact href j2 (by omega) v1 v1' v2 v2' (valueRel_mono hj2 hv1) hv2 π₁ π₂
        (stackRel_mono (by omega) hπ)
    | .constant =>
      exact eval_of_step fun j _ _ _ hπ _ _ => ret_obs (valueRel_vcon j _) trivial trivial hπ
    | .builtin =>
      exact eval_of_step fun j _ _ _ hπ _ _ =>
        ret_obs (valueRel_builtin (k := j) trivial) trivial trivial hπ
    | .error => exact eval_of_step fun j _ _ _ _ _ _ => obsRefinesK_error_error j
    | .lam hb =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      refine ret_obs (valueRel_lam trivial trivial fun j' hj' a₁ a₂ ha _ _ => ?_) trivial trivial hπ
      exact rel2_eval hb ((henv.mono (j := j') (by omega)).extend ha)
    | .apply hf ha =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel2_eval hf (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _
        (arg_stackRel (rel2_eval ha (henv.mono (j := j) (by omega))) trivial trivial hπ) trivial trivial
    | .force ht =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel2_eval ht (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _ (force_stackRel hπ)
        trivial trivial
    | .delay ht =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact ret_obs (valueRel_delay trivial trivial
        fun j' hj' => rel2_eval ht (henv.mono (j := j') (by omega))) trivial trivial hπ
    | .constr .nil =>
      exact eval_of_step fun j _ _ _ hπ _ _ =>
        ret_obs (valueRel_constr (k := j) trivial) trivial trivial hπ
    | .constr (.cons hm hms) =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel2_eval hm (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _
        (constrField_stackRel (rel2List_eval hms (henv.mono (j := j) (by omega))) trivial trivial trivial hπ)
        trivial trivial
    | .case hs has =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel2_eval hs (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _
        (case_stackRel (altsRel_of_listRel (rel2List_eval has (henv.mono (j := j) (by omega))))
          trivial trivial hπ) trivial trivial

  theorem rel2List_eval {cont : Bool} {e d : Nat} {ts₁ ts₂ : List Term}
      (h : Rel2List cont e d ts₁ ts₂) {k : Nat} {ρ₁ ρ₂ : CekEnv} (henv : EnvOK2 cont e k d ρ₁ ρ₂) :
      ListRel (Eval Guard.trivial k ρ₁ ρ₂) ts₁ ts₂ := by
    match h with
    | .nil => exact trivial
    | .cons ht hts => exact ⟨rel2_eval ht henv, rel2List_eval hts henv⟩
end

section FixedPoints2

def src2Body (cont : Bool) (bodyS : Term) : Term :=
  if cont then .Apply (.Case (.Var 1) [.Lam 0 (.Lam 0 (.Lam 0 bodyS))]) (.Var 2)
  else .Case (.Var 1) [.Lam 0 (.Lam 0 bodyS)]

def src2Self (cont : Bool) (bodyS : Term) (ρ : CekEnv) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (src2Body cont bodyS))) (.Lam 0 selfApp)) ρ

def src2Rec (cont : Bool) (bodyS : Term) (ρ : CekEnv) : CekValue :=
  .VLam selfApp (ρ.extend (src2Self cont bodyS ρ))

def src2Outer (cont : Bool) (bodyS : Term) (ρ : CekEnv) : CekValue :=
  .VLam (src2Body cont bodyS) ((ρ.extend (src2Self cont bodyS ρ)).extend (src2Rec cont bodyS ρ))

def src2RunEnv (cont : Bool) (bodyS : Term) (ρ : CekEnv) (v1 v2 : CekValue) : CekEnv :=
  if cont then
    ((((((ρ.extend (src2Self true bodyS ρ)).extend (src2Rec true bodyS ρ)).extend
      (.VConstr 0 [v1, v2])).extend v1).extend v2).extend (src2Rec true bodyS ρ))
  else
    ((((ρ.extend (src2Self false bodyS ρ)).extend (src2Rec false bodyS ρ)).extend
      (.VConstr 0 [v1, v2])).extend v1).extend v2

def tgt2Self (bodyT : Term) (ρ : CekEnv) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (.Lam 0 bodyT))) (.Lam 0 selfApp)) ρ

def tgt2Rec (bodyT : Term) (ρ : CekEnv) : CekValue :=
  .VLam selfApp (ρ.extend (tgt2Self bodyT ρ))

def tgt2Outer (bodyT : Term) (ρ : CekEnv) : CekValue :=
  .VLam (.Lam 0 bodyT) ((ρ.extend (tgt2Self bodyT ρ)).extend (tgt2Rec bodyT ρ))

def tgt2Partial (bodyT : Term) (ρ : CekEnv) (v1 : CekValue) : CekValue :=
  .VLam bodyT (((ρ.extend (tgt2Self bodyT ρ)).extend (tgt2Rec bodyT ρ)).extend v1)

theorem src2_rec_steps (cont : Bool) (bodyS : Term) (π : Stack) (ρ : CekEnv) (v1 v2 : CekValue) :
    steps (if cont then 28 else 23)
        (.ret (.funV (src2Rec cont bodyS ρ) :: π) (.VConstr 0 [v1, v2])) =
      .compute π (src2RunEnv cont bodyS ρ v1 v2) bodyS := by
  cases cont <;> rfl

theorem src2_outer_steps (cont : Bool) (bodyS : Term) (π : Stack) (ρ : CekEnv) (v1 v2 : CekValue) :
    steps (if cont then 13 else 8)
        (.ret (.funV (src2Outer cont bodyS ρ) :: π) (.VConstr 0 [v1, v2])) =
      .compute π (src2RunEnv cont bodyS ρ v1 v2) bodyS := by
  cases cont <;> rfl

theorem tgt2_rec_steps (bodyT : Term) (π : Stack) (ρ : CekEnv) (v1 : CekValue) :
    steps 17 (.ret (.funV (tgt2Rec bodyT ρ) :: π) v1) =
      .ret π (tgt2Partial bodyT ρ v1) := rfl

theorem tgt2_partial_steps (bodyT : Term) (π : Stack) (ρ : CekEnv) (v1 v2 : CekValue) :
    steps 1 (.ret (.funV (tgt2Partial bodyT ρ v1) :: π) v2) =
      .compute π ((((ρ.extend (tgt2Self bodyT ρ)).extend (tgt2Rec bodyT ρ)).extend v1).extend v2) bodyT := rfl

end FixedPoints2

omit sv in
private theorem lookup_extend5 (ρ : CekEnv) (v1 v2 v3 v4 v5 : CekValue) (n : Nat) (hn : 0 < n) :
    (((((ρ.extend v1).extend v2).extend v3).extend v4).extend v5).lookup (n + 5) = ρ.lookup n := by
  rw [show n + 5 = n + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 4 = n + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 3 = n + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 2 = n + 1 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    lookup_extend_succ _ _ _ hn]

omit sv in
private theorem lookup_extend6 (ρ : CekEnv) (v1 v2 v3 v4 v5 v6 : CekValue) (n : Nat) (hn : 0 < n) :
    ((((((ρ.extend v1).extend v2).extend v3).extend v4).extend v5).extend v6).lookup (n + 6) =
      ρ.lookup n := by
  rw [show n + 6 = n + 5 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    lookup_extend5 _ _ _ _ _ _ _ hn]

omit sv in
private theorem lookup_extend4_loc (ρ : CekEnv) (v1 v2 v3 v4 : CekValue) (n : Nat) (hn : 0 < n) :
    ((((ρ.extend v1).extend v2).extend v3).extend v4).lookup (n + 4) = ρ.lookup n := by
  rw [show n + 4 = n + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 3 = n + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    show n + 2 = n + 1 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
    lookup_extend_succ _ _ _ hn]

theorem body2_rel {cont : Bool} {e : Nat} {bodyS bodyT : Term}
    (h : Rel2 cont e 0 bodyS bodyT) (k : Nat) :
    ∀ {ρ₁ ρ₂ : CekEnv} {v1 v1' v2 v2' : CekValue},
      EnvRel Guard.trivial k e ρ₁ ρ₂ → VR k v1 v1' → VR k v2 v2' →
      Eval Guard.trivial k (src2RunEnv cont bodyS ρ₁ v1 v2)
        ((((ρ₂.extend (tgt2Self bodyT ρ₂)).extend (tgt2Rec bodyT ρ₂)).extend v1').extend v2')
        bodyS bodyT := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro ρ₁ ρ₂ v1 v1' v2 v2' hρ hv1 hv2
  apply rel2_eval h
  refine ⟨fun n hn hnd => by omega, ?_, ?_, ?_, fun n hlo hhi => ?_⟩
  · cases cont <;> simp only [src2X2Idx, src2RunEnv]
    · exact ⟨v2, v2', rfl, rfl, hv2⟩
    · exact ⟨v2, v2', rfl, rfl, hv2⟩
  · cases cont <;> simp only [src2X1Idx, src2RunEnv]
    · exact ⟨v1, v1', rfl, rfl, hv1⟩
    · exact ⟨v1, v1', rfl, rfl, hv1⟩
  · refine ⟨src2Rec cont bodyS ρ₁, tgt2Rec bodyT ρ₂, tgt2Partial bodyT ρ₂, ?_, rfl,
      fun π w => ⟨17, tgt2_rec_steps bodyT π ρ₂ w⟩, fun j hj w1 w1' w2 w2' hw1 hw2 π₁ π₂ hπ => ?_⟩
    · cases cont <;> rfl
    · cases cont
      · refine obsRefinesK_of_ret_cons_steps (n₁ := 22)
          (s₁' := .compute π₁ (src2RunEnv false bodyS ρ₁ w1 w2) bodyS)
          (src2_rec_steps false bodyS π₁ ρ₁ w1 w2)
          (tgt2_partial_steps bodyT π₂ ρ₂ w1' w2')
          fun j' hj' => ?_
        have hev := ih j' (Nat.lt_of_lt_of_le hj' hj) (envRel_mono (by omega) hρ)
          (valueRel_mono (by omega) hw1) (valueRel_mono (by omega) hw2)
        exact hev j' (Nat.le_refl _) π₁ π₂ (stackRel_mono (by omega) hπ) trivial trivial
      · refine obsRefinesK_of_ret_cons_steps (n₁ := 27)
          (s₁' := .compute π₁ (src2RunEnv true bodyS ρ₁ w1 w2) bodyS)
          (src2_rec_steps true bodyS π₁ ρ₁ w1 w2)
          (tgt2_partial_steps bodyT π₂ ρ₂ w1' w2')
          fun j' hj' => ?_
        have hev := ih j' (Nat.lt_of_lt_of_le hj' hj) (envRel_mono (by omega) hρ)
          (valueRel_mono (by omega) hw1) (valueRel_mono (by omega) hw2)
        exact hev j' (Nat.le_refl _) π₁ π₂ (stackRel_mono (by omega) hπ) trivial trivial
  · cases cont <;> simp only [src2Offset, src2Shift, Bool.false_eq_true, ite_false, ite_true] at hlo hhi ⊢
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have hsub : m + 5 - 1 = m + 4 := by omega
      rw [hsub, show src2RunEnv false bodyS ρ₁ v1 v2 =
          ((((ρ₁.extend (src2Self false bodyS ρ₁)).extend (src2Rec false bodyS ρ₁)).extend
            (.VConstr 0 [v1, v2])).extend v1).extend v2 from rfl,
        lookup_extend5 _ _ _ _ _ _ _ (by omega), lookup_extend4_loc _ _ _ _ _ _ (by omega)]
      exact hρ m (by omega) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have hsub : m + 6 - 2 = m + 4 := by omega
      rw [hsub, show src2RunEnv true bodyS ρ₁ v1 v2 =
          (((((ρ₁.extend (src2Self true bodyS ρ₁)).extend (src2Rec true bodyS ρ₁)).extend
            (.VConstr 0 [v1, v2])).extend v1).extend v2).extend (src2Rec true bodyS ρ₁) from rfl,
        lookup_extend6 _ _ _ _ _ _ _ m (by omega), lookup_extend4_loc _ _ _ _ _ m (by omega)]
      exact hρ m (by omega) (by omega)

theorem openRefines_unbox2 {cont : Bool} {e : Nat} {bodyS bodyT a0 b0 : Term}
    (h : Rel2 cont e 0 bodyS bodyT)
    (ha0 : closedAt e a0 = true) (hb0 : closedAt e b0 = true) :
    OpenRefines e
      (.Apply (Moist.MIR.fixLamWrapUplc (src2Body cont bodyS)) (.Constr 0 [a0, b0]))
      (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) a0) b0) := by
  intro k j _ ρ₁ ρ₂ henv i hi π₁ π₂ hπ
  have hρ : EnvRel Guard.trivial i e ρ₁ ρ₂ := fun n hn hnd => by
    obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hi ((valueRel_trivial j v₁ v₂).mpr hv)⟩
  have h1 : steps 19 (.compute π₁ ρ₁ (.Apply (Moist.MIR.fixLamWrapUplc (src2Body cont bodyS))
      (.Constr 0 [a0, b0]))) =
      .compute (.constrField 0 [] [b0] ρ₁ :: .funV (src2Outer cont bodyS ρ₁) :: π₁) ρ₁ a0 := by
    cases cont <;> rfl
  have h2 : steps 19 (.compute π₂ ρ₂ (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 bodyT)) a0) b0)) =
      .compute (.funV (tgt2Outer bodyT ρ₂) :: .arg b0 ρ₂ :: π₂) ρ₂ a0 := rfl
  refine obsRefinesK_of_steps_left h1 (obsRefinesK_of_steps_right h2 ?_)
  refine closed_self_eval ha0 henv hi ⟨trivial, trivial, fun j1 hj1 v1 v1' hv1 _ _ => ?_⟩
  have htgt : steps 3 (.ret (.funV (tgt2Outer bodyT ρ₂) :: .arg b0 ρ₂ :: π₂) v1') =
      .compute (.funV (tgt2Partial bodyT ρ₂ v1') :: π₂) ρ₂ b0 := rfl
  refine obsRefinesK_of_steps_left (steps_ret_constr2_arg1 π₁ ρ₁ (src2Outer cont bodyS ρ₁) v1 b0)
    (obsRefinesK_of_steps_right htgt ?_)
  refine closed_self_eval hb0 henv (Nat.le_trans hj1 hi)
    ⟨trivial, trivial, fun j2 hj2 v2 v2' hv2 _ _ => ?_⟩
  refine obsRefinesK_of_steps_left
    (steps_ret_constr2_arg2 π₁ ρ₁ (src2Outer cont bodyS ρ₁) v1 v2) ?_
  cases cont
  · refine obsRefinesK_of_ret_cons_steps (n₁ := 7)
      (s₁' := .compute π₁ (src2RunEnv false bodyS ρ₁ v1 v2) bodyS)
      (src2_outer_steps false bodyS π₁ ρ₁ v1 v2)
      (tgt2_partial_steps bodyT π₂ ρ₂ v1' v2') fun j' hj' => ?_
    have hbody := body2_rel h j' (envRel_mono (by omega) hρ)
      (valueRel_mono (by omega) hv1) (valueRel_mono (by omega) hv2)
    exact hbody j' (Nat.le_refl _) π₁ π₂
      (stackRel_mono (by omega) (stackRefK_iff_stackRel.mp hπ)) trivial trivial
  · refine obsRefinesK_of_ret_cons_steps (n₁ := 12)
      (s₁' := .compute π₁ (src2RunEnv true bodyS ρ₁ v1 v2) bodyS)
      (src2_outer_steps true bodyS π₁ ρ₁ v1 v2)
      (tgt2_partial_steps bodyT π₂ ρ₂ v1' v2') fun j' hj' => ?_
    have hbody := body2_rel h j' (envRel_mono (by omega) hρ)
      (valueRel_mono (by omega) hv1) (valueRel_mono (by omega) hv2)
    exact hbody j' (Nat.le_refl _) π₁ π₂
      (stackRel_mono (by omega) (stackRefK_iff_stackRel.mp hπ)) trivial trivial

end TwoArg

/-! ## 3-Argument Nested-Pair Unboxing (`Rel3`) -/

section ThreeArg

mutual
  /-- `Rel3 e d t₁ t₂`: 3-arg nested-pair source body `t₁` vs unboxed body `t₂`. -/
  inductive Rel3 (e : Nat) : Nat → Term → Term → Prop
    | varLow {d i : Nat} : i ≤ d → Rel3 e d (.Var i) (.Var i)
    | varX3 {d : Nat} : Rel3 e d (.Var (d + 2)) (.Var (d + 1))
    | varX2 {d : Nat} : Rel3 e d (.Var (d + 3)) (.Var (d + 2))
    | varX1 {d : Nat} : Rel3 e d (.Var (d + 6)) (.Var (d + 3))
    | varHigh {d i : Nat} : d + 9 < i → i ≤ d + 9 + e → Rel3 e d (.Var i) (.Var (i - 4))
    | call {d : Nat} {e1 e2 e3 e1' e2' e3' : Term} :
        Rel3 e d e1 e1' → Rel3 e d e2 e2' → Rel3 e d e3 e3' →
        Rel3 e d (.Apply (.Var (d + 1)) (.Constr 0 [e1, .Constr 0 [e2, e3]]))
          (.Apply (.Apply (.Apply (.Var (d + 4)) e1') e2') e3')
    | constant {d : Nat} {c : Const × BuiltinType} : Rel3 e d (.Constant c) (.Constant c)
    | builtin {d : Nat} {b : BuiltinFun} : Rel3 e d (.Builtin b) (.Builtin b)
    | error {d : Nat} : Rel3 e d .Error .Error
    | lam {d x : Nat} {b₁ b₂ : Term} : Rel3 e (d + 1) b₁ b₂ → Rel3 e d (.Lam x b₁) (.Lam x b₂)
    | apply {d : Nat} {f₁ f₂ a₁ a₂ : Term} :
        Rel3 e d f₁ f₂ → Rel3 e d a₁ a₂ → Rel3 e d (.Apply f₁ a₁) (.Apply f₂ a₂)
    | force {d : Nat} {t₁ t₂ : Term} : Rel3 e d t₁ t₂ → Rel3 e d (.Force t₁) (.Force t₂)
    | delay {d : Nat} {t₁ t₂ : Term} : Rel3 e d t₁ t₂ → Rel3 e d (.Delay t₁) (.Delay t₂)
    | constr {d tag : Nat} {ts₁ ts₂ : List Term} :
        Rel3List e d ts₁ ts₂ → Rel3 e d (.Constr tag ts₁) (.Constr tag ts₂)
    | case {d : Nat} {s₁ s₂ : Term} {as₁ as₂ : List Term} :
        Rel3 e d s₁ s₂ → Rel3List e d as₁ as₂ → Rel3 e d (.Case s₁ as₁) (.Case s₂ as₂)

  inductive Rel3List (e : Nat) : Nat → List Term → List Term → Prop
    | nil {d : Nat} : Rel3List e d [] []
    | cons {d : Nat} {t₁ t₂ : Term} {ts₁ ts₂ : List Term} :
        Rel3 e d t₁ t₂ → Rel3List e d ts₁ ts₂ → Rel3List e d (t₁ :: ts₁) (t₂ :: ts₂)
end

omit sv in
mutual
  theorem Rel3.closedAt {e d : Nat} {t₁ t₂ : Term} (h : Rel3 e d t₁ t₂) (k : Nat)
      (hc : closedAt (d + 9 + k) t₁ = true) : closedAt (d + 5 + k) t₂ = true := by
    match h with
    | .varLow hi => simp only [Moist.Verified.closedAt, decide_eq_true_eq] at hc ⊢; omega
    | .varX3 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varX2 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varX1 => simp only [Moist.Verified.closedAt, decide_eq_true_eq]; omega
    | .varHigh hlo hhi =>
      simp only [Moist.Verified.closedAt, decide_eq_true_eq] at hc ⊢; omega
    | .call he1 he2 he3 =>
      simp only [Moist.Verified.closedAt, Moist.Verified.closedAtList, Bool.and_eq_true, Bool.and_true] at hc
      have h1 := he1.closedAt k hc.2.1
      have h2 := he2.closedAt k hc.2.2.1
      have h3 := he3.closedAt k hc.2.2.2
      simp only [Moist.Verified.closedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by omega, h1⟩, h2⟩, h3⟩
    | .constant | .builtin | .error => simp only [Moist.Verified.closedAt]
    | .lam hb =>
      simp only [Moist.Verified.closedAt] at hc ⊢
      have := hb.closedAt k (by rw [show d + 1 + 9 + k = d + 9 + k + 1 by omega]; exact hc)
      rwa [show d + 1 + 5 + k = d + 5 + k + 1 by omega] at this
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

  theorem Rel3List.closedAt {e d : Nat} {ts₁ ts₂ : List Term}
      (h : Rel3List e d ts₁ ts₂) (k : Nat)
      (hc : closedAtList (d + 9 + k) ts₁ = true) :
      closedAtList (d + 5 + k) ts₂ = true := by
    match h with
    | .nil => simp only [Moist.Verified.closedAtList]
    | .cons ht hts =>
      simp only [Moist.Verified.closedAtList, Bool.and_eq_true] at hc ⊢
      exact ⟨ht.closedAt k hc.1, hts.closedAt k hc.2⟩
end

structure EnvOK3 (e k d : Nat) (ρ₁ ρ₂ : CekEnv) : Prop where
  low : ∀ n, 0 < n → n ≤ d →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup n = some v₂ ∧ VR k v₁ v₂
  x3 : ∃ v₁ v₂, ρ₁.lookup (d + 2) = some v₁ ∧ ρ₂.lookup (d + 1) = some v₂ ∧ VR k v₁ v₂
  x2 : ∃ v₁ v₂, ρ₁.lookup (d + 3) = some v₁ ∧ ρ₂.lookup (d + 2) = some v₂ ∧ VR k v₁ v₂
  x1 : ∃ v₁ v₂, ρ₁.lookup (d + 6) = some v₁ ∧ ρ₂.lookup (d + 3) = some v₂ ∧ VR k v₁ v₂
  call : ∃ (rS rT : CekValue) (tgtP1 : CekValue → CekValue) (tgtP2 : CekValue → CekValue → CekValue),
    ρ₁.lookup (d + 1) = some rS ∧ ρ₂.lookup (d + 4) = some rT ∧
    (∀ π v1', ∃ m1, steps m1 (.ret (.funV rT :: π) v1') = .ret π (tgtP1 v1')) ∧
    (∀ π v1' v2', ∃ m2, steps m2 (.ret (.funV (tgtP1 v1') :: π) v2') = .ret π (tgtP2 v1' v2')) ∧
    (∀ j ≤ k, ∀ v1 v1' v2 v2' v3 v3',
      VR j v1 v1' → VR j v2 v2' → VR j v3 v3' →
      ∀ π₁ π₂, StackRel Guard.trivial j π₁ π₂ →
        ObsRefinesK j (.ret (.funV rS :: π₁) (.VConstr 0 [v1, .VConstr 0 [v2, v3]]))
          (.ret (.funV (tgtP2 v1' v2') :: π₂) v3'))
  high : ∀ n, d + 9 < n → n ≤ d + 9 + e →
    ∃ v₁ v₂, ρ₁.lookup n = some v₁ ∧ ρ₂.lookup (n - 4) = some v₂ ∧ VR k v₁ v₂

theorem EnvOK3.mono {e j k d : Nat} {ρ₁ ρ₂ : CekEnv}
    (hjk : j ≤ k) (h : EnvOK3 e k d ρ₁ ρ₂) : EnvOK3 e j d ρ₁ ρ₂ := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, ?_, fun n hlo hhi => ?_⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.low n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x3
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x2
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x1
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩
  · obtain ⟨rS, rT, tgtP1, tgtP2, hrS, hrT, hp1, hp2, href⟩ := h.call
    exact ⟨rS, rT, tgtP1, tgtP2, hrS, hrT, hp1, hp2, fun j' hj' => href j' (Nat.le_trans hj' hjk)⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.high n hlo hhi
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hjk hv⟩

theorem EnvOK3.extend {e k d : Nat} {ρ₁ ρ₂ : CekEnv} {w₁ w₂ : CekValue}
    (h : EnvOK3 e k d ρ₁ ρ₂) (hw : VR k w₁ w₂) :
    EnvOK3 e k (d + 1) (ρ₁.extend w₁) (ρ₂.extend w₂) := by
  refine ⟨fun n hn hnd => ?_, ?_, ?_, ?_, ?_, fun n hlo hhi => ?_⟩
  · by_cases h1 : n = 1
    · subst h1; exact ⟨w₁, w₂, rfl, rfl, hw⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [lookup_extend_succ _ _ _ (by omega), lookup_extend_succ _ _ _ (by omega)]
      exact h.low m (by omega) (by omega)
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x3
    rw [show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      lookup_extend_succ _ _ _ (by omega)]
    exact ⟨v₁, v₂, h₁, h₂, hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x2
    rw [show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      show d + 1 + 2 = d + 2 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]
    exact ⟨v₁, v₂, h₁, h₂, hv⟩
  · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := h.x1
    rw [show d + 1 + 6 = d + 6 + 1 by omega, lookup_extend_succ _ _ _ (by omega),
      show d + 1 + 3 = d + 3 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]
    exact ⟨v₁, v₂, h₁, h₂, hv⟩
  · obtain ⟨rS, rT, tgtP1, tgtP2, hrS, hrT, hp1, hp2, href⟩ := h.call
    refine ⟨rS, rT, tgtP1, tgtP2, ?_, ?_, hp1, hp2, href⟩
    · rw [lookup_extend_succ _ _ _ (by omega)]; exact hrS
    · rw [show d + 1 + 4 = d + 4 + 1 by omega, lookup_extend_succ _ _ _ (by omega)]; exact hrT
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hhi' : m ≤ d + 9 + e := by omega
    have hlo' : d + 9 < m := by omega
    have hsub : m + 1 - 4 = (m - 4) + 1 := by omega
    rw [lookup_extend_succ _ _ _ (by omega), hsub, lookup_extend_succ _ _ _ (by omega)]
    exact h.high m hlo' hhi'

private theorem steps_call3_lhs (π : Stack) (ρ : CekEnv) (idx : Nat) (rS : CekValue)
    (e1 e2 e3 : Term) (hr : ρ.lookup idx = some rS) :
    steps 3 (step (.compute π ρ (.Apply (.Var idx) (.Constr 0 [e1, .Constr 0 [e2, e3]])))) =
      .compute (.constrField 0 [] [.Constr 0 [e2, e3]] ρ :: .funV rS :: π) ρ e1 := by
  simp [steps, step, hr]

private theorem steps_call3_rhs (π : Stack) (ρ : CekEnv) (idx : Nat) (rT : CekValue)
    (e1' e2' e3' : Term) (hr : ρ.lookup idx = some rT) :
    steps 4 (step (.compute π ρ (.Apply (.Apply (.Apply (.Var idx) e1') e2') e3'))) =
      .compute (.funV rT :: .arg e2' ρ :: .arg e3' ρ :: π) ρ e1' := by
  simp [steps, step, hr]

private theorem steps_ret_constr3_arg1 (π : Stack) (ρ : CekEnv) (rS : CekValue)
    (v1 : CekValue) (e2 e3 : Term) :
    steps 2 (.ret (.constrField 0 [] [.Constr 0 [e2, e3]] ρ :: .funV rS :: π) v1) =
      .compute (.constrField 0 [] [e3] ρ :: .constrField 0 [v1] [] ρ :: .funV rS :: π) ρ e2 := by
  simp [steps, step]

private theorem steps_ret_constr3_arg2 (π : Stack) (ρ : CekEnv) (rS : CekValue)
    (v1 v2 : CekValue) (e3 : Term) :
    steps 1 (.ret (.constrField 0 [] [e3] ρ :: .constrField 0 [v1] [] ρ :: .funV rS :: π) v2) =
      .compute (.constrField 0 [v2] [] ρ :: .constrField 0 [v1] [] ρ :: .funV rS :: π) ρ e3 := by
  simp [steps, step]

private theorem steps_ret_constr3_arg3 (π : Stack) (ρ : CekEnv) (rS : CekValue)
    (v1 v2 v3 : CekValue) :
    steps 2 (.ret (.constrField 0 [v2] [] ρ :: .constrField 0 [v1] [] ρ :: .funV rS :: π) v3) =
      .ret (.funV rS :: π) (.VConstr 0 [v1, .VConstr 0 [v2, v3]]) := by
  simp [steps, step]

mutual
  theorem rel3_eval {e d : Nat} {t₁ t₂ : Term} (h : Rel3 e d t₁ t₂)
      {k : Nat} {ρ₁ ρ₂ : CekEnv} (henv : EnvOK3 e k d ρ₁ ρ₂) :
      Eval Guard.trivial k ρ₁ ρ₂ t₁ t₂ := by
    match h with
    | .varLow (i := i) hi =>
      by_cases hi0 : i = 0
      · subst hi0
        refine eval_of_step fun j _ _ _ _ _ _ => ?_
        simp only [step, lookup_zero]
        exact obsRefinesK_error_error j
      · obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.low i (by omega) hi
        exact var_obs h₁ h₂ hv
    | .varX3 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.x3
      exact var_obs h₁ h₂ hv
    | .varX2 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.x2
      exact var_obs h₁ h₂ hv
    | .varX1 =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.x1
      exact var_obs h₁ h₂ hv
    | .varHigh hlo hhi =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.high _ hlo hhi
      exact var_obs h₁ h₂ hv
    | .call (e2' := e2') (e3' := e3') he1 he2 he3 =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      obtain ⟨rS, rT, tgtP1, tgtP2, hrS, hrT, hp1, hp2, href⟩ := henv.call
      have ih1 := rel3_eval he1 (henv.mono (j := j) (by omega))
      have ih2 := rel3_eval he2 (henv.mono (j := j) (by omega))
      have ih3 := rel3_eval he3 (henv.mono (j := j) (by omega))
      refine obsRefinesK_of_steps_left (steps_call3_lhs π₁ ρ₁ _ rS _ _ _ hrS)
        (obsRefinesK_of_steps_right (steps_call3_rhs π₂ ρ₂ _ rT _ _ _ hrT) ?_)
      refine ih1 j (Nat.le_refl _) _ _ ⟨trivial, trivial, fun j1 hj1 v1 v1' hv1 _ _ => ?_⟩
        trivial trivial
      obtain ⟨m1, hm1⟩ := hp1 (.arg e2' ρ₂ :: .arg e3' ρ₂ :: π₂) v1'
      have hm1' : steps (m1 + 1) (.ret (.funV rT :: .arg e2' ρ₂ :: .arg e3' ρ₂ :: π₂) v1') =
          .compute (.funV (tgtP1 v1') :: .arg e3' ρ₂ :: π₂) ρ₂ e2' := by
        rw [steps_succ_step, hm1]; rfl
      refine obsRefinesK_of_steps_left (steps_ret_constr3_arg1 π₁ ρ₁ rS v1 _ _)
        (obsRefinesK_of_steps_right hm1' ?_)
      refine ih2 j1 hj1 _ _ ⟨trivial, trivial, fun j2 hj2 v2 v2' hv2 _ _ => ?_⟩
        trivial trivial
      obtain ⟨m2, hm2⟩ := hp2 (.arg e3' ρ₂ :: π₂) v1' v2'
      have hm2' : steps (m2 + 1) (.ret (.funV (tgtP1 v1') :: .arg e3' ρ₂ :: π₂) v2') =
          .compute (.funV (tgtP2 v1' v2') :: π₂) ρ₂ e3' := by
        rw [steps_succ_step, hm2]; rfl
      refine obsRefinesK_of_steps_left (steps_ret_constr3_arg2 π₁ ρ₁ rS v1 v2 _)
        (obsRefinesK_of_steps_right hm2' ?_)
      refine ih3 j2 (Nat.le_trans hj2 hj1) _ _ ⟨trivial, trivial, fun j3 hj3 v3 v3' hv3 _ _ => ?_⟩
        trivial trivial
      refine obsRefinesK_of_steps_left (steps_ret_constr3_arg3 π₁ ρ₁ rS v1 v2 v3) ?_
      exact href j3 (by omega) v1 v1' v2 v2' v3 v3'
        (valueRel_mono (by omega) hv1) (valueRel_mono (by omega) hv2) hv3 π₁ π₂
        (stackRel_mono (by omega) hπ)
    | .constant =>
      exact eval_of_step fun j _ _ _ hπ _ _ => ret_obs (valueRel_vcon j _) trivial trivial hπ
    | .builtin =>
      exact eval_of_step fun j _ _ _ hπ _ _ =>
        ret_obs (valueRel_builtin (k := j) trivial) trivial trivial hπ
    | .error => exact eval_of_step fun j _ _ _ _ _ _ => obsRefinesK_error_error j
    | .lam hb =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      refine ret_obs (valueRel_lam trivial trivial fun j' hj' a₁ a₂ ha _ _ => ?_) trivial trivial hπ
      exact rel3_eval hb ((henv.mono (j := j') (by omega)).extend ha)
    | .apply hf ha =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel3_eval hf (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _
        (arg_stackRel (rel3_eval ha (henv.mono (j := j) (by omega))) trivial trivial hπ) trivial trivial
    | .force ht =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel3_eval ht (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _ (force_stackRel hπ)
        trivial trivial
    | .delay ht =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact ret_obs (valueRel_delay trivial trivial
        fun j' hj' => rel3_eval ht (henv.mono (j := j') (by omega))) trivial trivial hπ
    | .constr .nil =>
      exact eval_of_step fun j _ _ _ hπ _ _ =>
        ret_obs (valueRel_constr (k := j) trivial) trivial trivial hπ
    | .constr (.cons hm hms) =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel3_eval hm (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _
        (constrField_stackRel (rel3List_eval hms (henv.mono (j := j) (by omega))) trivial trivial trivial hπ)
        trivial trivial
    | .case hs has =>
      refine eval_of_step fun j hj π₁ π₂ hπ _ _ => ?_
      exact rel3_eval hs (henv.mono (j := j) (by omega)) j (Nat.le_refl _) _ _
        (case_stackRel (altsRel_of_listRel (rel3List_eval has (henv.mono (j := j) (by omega))))
          trivial trivial hπ) trivial trivial

  theorem rel3List_eval {e d : Nat} {ts₁ ts₂ : List Term}
      (h : Rel3List e d ts₁ ts₂) {k : Nat} {ρ₁ ρ₂ : CekEnv} (henv : EnvOK3 e k d ρ₁ ρ₂) :
      ListRel (Eval Guard.trivial k ρ₁ ρ₂) ts₁ ts₂ := by
    match h with
    | .nil => exact trivial
    | .cons ht hts => exact ⟨rel3_eval ht henv, rel3List_eval hts henv⟩
end

section FixedPoints3

def src3InnerBody (bodyS : Term) : Term :=
  .Apply (.Case (.Var 2) [.Lam 0 (.Lam 0 (.Lam 0 bodyS))]) (.Var 1)

def src3Body (bodyS : Term) : Term :=
  .Apply (.Case (.Var 1) [.Lam 0 (.Lam 0 (.Lam 0 (src3InnerBody bodyS)))]) (.Var 2)

def src3Self (bodyS : Term) (ρ : CekEnv) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (src3Body bodyS))) (.Lam 0 selfApp)) ρ

def src3Rec (bodyS : Term) (ρ : CekEnv) : CekValue :=
  .VLam selfApp (ρ.extend (src3Self bodyS ρ))

def src3Outer (bodyS : Term) (ρ : CekEnv) : CekValue :=
  .VLam (src3Body bodyS) ((ρ.extend (src3Self bodyS ρ)).extend (src3Rec bodyS ρ))

def src3MidEnv (bodyS : Term) (ρ : CekEnv) (v1 v2 v3 : CekValue) : CekEnv :=
  (((((ρ.extend (src3Self bodyS ρ)).extend (src3Rec bodyS ρ)).extend
    (.VConstr 0 [v1, .VConstr 0 [v2, v3]])).extend v1).extend (.VConstr 0 [v2, v3])).extend
    (src3Rec bodyS ρ)

def src3RunEnv (bodyS : Term) (ρ : CekEnv) (v1 v2 v3 : CekValue) : CekEnv :=
  (((src3MidEnv bodyS ρ v1 v2 v3).extend v2).extend v3).extend (src3Rec bodyS ρ)

def tgt3Self (bodyT : Term) (ρ : CekEnv) : CekValue :=
  .VLam (.Apply (.Lam 0 (.Lam 0 (.Lam 0 (.Lam 0 bodyT)))) (.Lam 0 selfApp)) ρ

def tgt3Rec (bodyT : Term) (ρ : CekEnv) : CekValue :=
  .VLam selfApp (ρ.extend (tgt3Self bodyT ρ))

def tgt3Outer (bodyT : Term) (ρ : CekEnv) : CekValue :=
  .VLam (.Lam 0 (.Lam 0 bodyT)) ((ρ.extend (tgt3Self bodyT ρ)).extend (tgt3Rec bodyT ρ))

def tgt3Partial1 (bodyT : Term) (ρ : CekEnv) (v1 : CekValue) : CekValue :=
  .VLam (.Lam 0 bodyT) (((ρ.extend (tgt3Self bodyT ρ)).extend (tgt3Rec bodyT ρ)).extend v1)

def tgt3Partial2 (bodyT : Term) (ρ : CekEnv) (v1 v2 : CekValue) : CekValue :=
  .VLam bodyT ((((ρ.extend (tgt3Self bodyT ρ)).extend (tgt3Rec bodyT ρ)).extend v1).extend v2)

private theorem src3_rec_to_outer (bodyS : Term) (π : Stack) (ρ : CekEnv) (arg : CekValue) :
    steps 15 (.ret (.funV (src3Rec bodyS ρ) :: π) arg) =
      .ret (.funV (src3Outer bodyS ρ) :: π) arg := rfl

private theorem src3_outer_part1 (bodyS : Term) (π : Stack) (ρ : CekEnv) (v1 v2 v3 : CekValue) :
    steps 13 (.ret (.funV (src3Outer bodyS ρ) :: π) (.VConstr 0 [v1, .VConstr 0 [v2, v3]])) =
      .compute π (src3MidEnv bodyS ρ v1 v2 v3) (src3InnerBody bodyS) := rfl

private theorem src3_outer_part2 (bodyS : Term) (π : Stack) (ρ : CekEnv) (v1 v2 v3 : CekValue) :
    steps 12 (.compute π (src3MidEnv bodyS ρ v1 v2 v3) (src3InnerBody bodyS)) =
      .compute π (src3RunEnv bodyS ρ v1 v2 v3) bodyS := rfl

theorem src3_outer_steps (bodyS : Term) (π : Stack) (ρ : CekEnv) (v1 v2 v3 : CekValue) :
    steps 25 (.ret (.funV (src3Outer bodyS ρ) :: π) (.VConstr 0 [v1, .VConstr 0 [v2, v3]])) =
      .compute π (src3RunEnv bodyS ρ v1 v2 v3) bodyS := by
  rw [show (25 : Nat) = 13 + 12 by rfl, steps_add, src3_outer_part1, src3_outer_part2]

theorem src3_rec_steps (bodyS : Term) (π : Stack) (ρ : CekEnv) (v1 v2 v3 : CekValue) :
    steps 40 (.ret (.funV (src3Rec bodyS ρ) :: π) (.VConstr 0 [v1, .VConstr 0 [v2, v3]])) =
      .compute π (src3RunEnv bodyS ρ v1 v2 v3) bodyS := by
  rw [show (40 : Nat) = 15 + 25 by rfl, steps_add, src3_rec_to_outer, src3_outer_steps]

theorem tgt3_rec_steps (bodyT : Term) (π : Stack) (ρ : CekEnv) (v1 : CekValue) :
    steps 17 (.ret (.funV (tgt3Rec bodyT ρ) :: π) v1) =
      .ret π (tgt3Partial1 bodyT ρ v1) := rfl

theorem tgt3_p1_steps (bodyT : Term) (π : Stack) (ρ : CekEnv) (v1 v2 : CekValue) :
    steps 2 (.ret (.funV (tgt3Partial1 bodyT ρ v1) :: π) v2) =
      .ret π (tgt3Partial2 bodyT ρ v1 v2) := rfl

theorem tgt3_p2_steps (bodyT : Term) (π : Stack) (ρ : CekEnv) (v1 v2 v3 : CekValue) :
    steps 1 (.ret (.funV (tgt3Partial2 bodyT ρ v1 v2) :: π) v3) =
      .compute π (((((ρ.extend (tgt3Self bodyT ρ)).extend (tgt3Rec bodyT ρ)).extend v1).extend v2).extend v3) bodyT := rfl

end FixedPoints3

omit sv in
private theorem lookup_extend9 (ρ : CekEnv) (v1 v2 v3 v4 v5 v6 v7 v8 v9 : CekValue)
    (n : Nat) (hn : 0 < n) :
    (((((((((ρ.extend v1).extend v2).extend v3).extend v4).extend v5).extend v6).extend v7).extend v8).extend v9).lookup (n + 9) =
      ρ.lookup n := by
  have h2 := lookup_extend_succ (((((((ρ.extend v1).extend v2).extend v3).extend v4).extend v5).extend v6).extend v7 |>.extend v8) v9 (n + 8) (by omega)
  have h3 := lookup_extend_succ (((((((ρ.extend v1).extend v2).extend v3).extend v4).extend v5).extend v6).extend v7) v8 (n + 7) (by omega)
  have h4 := lookup_extend_succ ((((((ρ.extend v1).extend v2).extend v3).extend v4).extend v5).extend v6) v7 (n + 6) (by omega)
  rw [show n + 9 = (n + 8) + 1 by omega, h2, show n + 8 = (n + 7) + 1 by omega, h3,
    show n + 7 = (n + 6) + 1 by omega, h4]
  exact lookup_extend6 ρ v1 v2 v3 v4 v5 v6 n hn

theorem body3_rel {e : Nat} {bodyS bodyT : Term}
    (h : Rel3 e 0 bodyS bodyT) (k : Nat) :
    ∀ {ρ₁ ρ₂ : CekEnv} {v1 v1' v2 v2' v3 v3' : CekValue},
      EnvRel Guard.trivial k e ρ₁ ρ₂ → VR k v1 v1' → VR k v2 v2' → VR k v3 v3' →
      Eval Guard.trivial k (src3RunEnv bodyS ρ₁ v1 v2 v3)
        (((((ρ₂.extend (tgt3Self bodyT ρ₂)).extend (tgt3Rec bodyT ρ₂)).extend v1').extend v2').extend v3')
        bodyS bodyT := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro ρ₁ ρ₂ v1 v1' v2 v2' v3 v3' hρ hv1 hv2 hv3
  apply rel3_eval h
  refine ⟨fun n hn hnd => by omega, ⟨v3, v3', rfl, rfl, hv3⟩, ⟨v2, v2', rfl, rfl, hv2⟩,
    ⟨v1, v1', rfl, rfl, hv1⟩, ?_, fun n hlo hhi => ?_⟩
  · refine ⟨src3Rec bodyS ρ₁, tgt3Rec bodyT ρ₂, tgt3Partial1 bodyT ρ₂, tgt3Partial2 bodyT ρ₂,
      rfl, rfl, fun π w1 => ⟨17, tgt3_rec_steps bodyT π ρ₂ w1⟩,
      fun π w1 w2 => ⟨2, tgt3_p1_steps bodyT π ρ₂ w1 w2⟩,
      fun j hj w1 w1' w2 w2' w3 w3' hw1 hw2 hw3 π₁ π₂ hπ => ?_⟩
    refine obsRefinesK_of_ret_cons_steps (n₁ := 39)
      (src3_rec_steps bodyS π₁ ρ₁ w1 w2 w3)
      (tgt3_p2_steps bodyT π₂ ρ₂ w1' w2' w3') fun j' hj' => ?_
    have hev := ih j' (Nat.lt_of_lt_of_le hj' hj) (envRel_mono (by omega) hρ)
      (valueRel_mono (by omega) hw1) (valueRel_mono (by omega) hw2) (valueRel_mono (by omega) hw3)
    exact hev j' (Nat.le_refl _) π₁ π₂ (stackRel_mono (by omega) hπ) trivial trivial
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have hsub : m + 9 - 4 = m + 5 := by omega
    rw [hsub]
    dsimp only [src3RunEnv, src3MidEnv]
    rw [lookup_extend9 _ _ _ _ _ _ _ _ _ _ m (by omega),
      lookup_extend5 _ _ _ _ _ _ _ (by omega)]
    exact hρ m (by omega) (by omega)

theorem openRefines_unbox3 {e : Nat} {bodyS bodyT a0 b0 c0 : Term}
    (h : Rel3 e 0 bodyS bodyT)
    (ha0 : closedAt e a0 = true) (hb0 : closedAt e b0 = true) (hc0 : closedAt e c0 = true) :
    OpenRefines e
      (.Apply (Moist.MIR.fixLamWrapUplc (src3Body bodyS)) (.Constr 0 [a0, .Constr 0 [b0, c0]]))
      (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) a0) b0) c0) := by
  intro k j _ ρ₁ ρ₂ henv i hi π₁ π₂ hπ
  have hρ : EnvRel Guard.trivial i e ρ₁ ρ₂ := fun n hn hnd => by
    obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv n hn hnd
    exact ⟨v₁, v₂, h₁, h₂, valueRel_mono hi ((valueRel_trivial j v₁ v₂).mpr hv)⟩
  have h1 : steps 19 (.compute π₁ ρ₁ (.Apply (Moist.MIR.fixLamWrapUplc (src3Body bodyS))
      (.Constr 0 [a0, .Constr 0 [b0, c0]]))) =
      .compute (.constrField 0 [] [.Constr 0 [b0, c0]] ρ₁ :: .funV (src3Outer bodyS ρ₁) :: π₁)
        ρ₁ a0 := rfl
  have h2 : steps 20 (.compute π₂ ρ₂
      (.Apply (.Apply (.Apply (Moist.MIR.fixLamWrapUplc (.Lam 0 (.Lam 0 bodyT))) a0) b0) c0)) =
      .compute (.funV (tgt3Outer bodyT ρ₂) :: .arg b0 ρ₂ :: .arg c0 ρ₂ :: π₂) ρ₂ a0 := rfl
  refine obsRefinesK_of_steps_left h1 (obsRefinesK_of_steps_right h2 ?_)
  refine closed_self_eval ha0 henv hi ⟨trivial, trivial, fun j1 hj1 v1 v1' hv1 _ _ => ?_⟩
  have ht1 : steps 3 (.ret (.funV (tgt3Outer bodyT ρ₂) :: .arg b0 ρ₂ :: .arg c0 ρ₂ :: π₂) v1') =
      .compute (.funV (tgt3Partial1 bodyT ρ₂ v1') :: .arg c0 ρ₂ :: π₂) ρ₂ b0 := rfl
  refine obsRefinesK_of_steps_left
    (steps_ret_constr3_arg1 π₁ ρ₁ (src3Outer bodyS ρ₁) v1 b0 c0)
    (obsRefinesK_of_steps_right ht1 ?_)
  refine closed_self_eval hb0 henv (Nat.le_trans hj1 hi)
    ⟨trivial, trivial, fun j2 hj2 v2 v2' hv2 _ _ => ?_⟩
  have ht2 : steps 3 (.ret (.funV (tgt3Partial1 bodyT ρ₂ v1') :: .arg c0 ρ₂ :: π₂) v2') =
      .compute (.funV (tgt3Partial2 bodyT ρ₂ v1' v2') :: π₂) ρ₂ c0 := rfl
  refine obsRefinesK_of_steps_left
    (steps_ret_constr3_arg2 π₁ ρ₁ (src3Outer bodyS ρ₁) v1 v2 c0)
    (obsRefinesK_of_steps_right ht2 ?_)
  refine closed_self_eval hc0 henv (Nat.le_trans hj2 (Nat.le_trans hj1 hi))
    ⟨trivial, trivial, fun j3 hj3 v3 v3' hv3 _ _ => ?_⟩
  refine obsRefinesK_of_steps_left
    (steps_ret_constr3_arg3 π₁ ρ₁ (src3Outer bodyS ρ₁) v1 v2 v3) ?_
  refine obsRefinesK_of_ret_cons_steps (n₁ := 24)
    (src3_outer_steps bodyS π₁ ρ₁ v1 v2 v3)
    (tgt3_p2_steps bodyT π₂ ρ₂ v1' v2' v3') fun j' hj' => ?_
  have hbody := body3_rel h j' (envRel_mono (by omega) hρ)
    (valueRel_mono (by omega) hv1) (valueRel_mono (by omega) hv2) (valueRel_mono (by omega) hv3)
  exact hbody j' (Nat.le_refl _) π₁ π₂
    (stackRel_mono (by omega) (stackRefK_iff_stackRel.mp hπ)) trivial trivial

end ThreeArg

end Moist.Verified.UnboxFixTuple
