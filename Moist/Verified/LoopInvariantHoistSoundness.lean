import Moist.MIR.Optimize.Advanced.LoopInvariantHoist
import Moist.Verified.RichTotalDCESoundness
import Moist.Verified.FloatOut.Semantic
import Moist.Verified.FloatOut.Lowering
import Moist.Verified.FloatOut.Steps
import Moist.Verified.HygieneSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Loop-Invariant Code Motion (`hoistLoopInvariants`)

Proves `Moist.Verified.LoopInvariantHoist.hoistLoopInvariants_refines`:
for every `SemVariant` (`.C` and `.E`) and every MIR expression `e`,
`MIRCtxRefines e (Moist.MIR.Advanced.hoistLoopInvariants e)`.

Key components:
1. `factRefines_hoist`, `factRefines_floatLam`, `factRefines_floatFix`:
   UPLC-level `FactRefines` float-out lemmas where totality of the hoisted
   binding is conditional on `Fenv ρ` (realized via `richTotal_halts` under
   `FactsHold PF Γ env ρ`).
2. `floatLam_factRel`, `floatFix_factRel`, `letSwap_factRel`, `bubble_one_factRel`:
   MIR-level `FactRel` steps for reordering and hoisting `richTotal` bindings.
3. `allBinders` / `wellScopedAux` distinctness and `List.Perm` preservation:
   certifies `freshIn` preservation across `hoistLoopInvariantsWalk` and across
   intermediate `letSwap` / `floatLam` / `floatFix` steps.
4. `partitionLoopFrom_lam_factRel`, `partitionLoopFrom_fix_factRel`, and
   `hoistLoopInvariantsWalk_factRel`: full walk soundness.
-/

namespace Moist.Verified.ShapeFacts.LoopInvariantHoist

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.MIR.Advanced.RichTotalDCE (envCleared)
open Moist.MIR.Advanced.LoopInvariantHoist
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.RichTotalDCE (richTotal_halts)
open Moist.Verified.FloatOut
  (swapRename is0preserving_swapRename renameEnvRefR_swap closedAt_swap rotRename
   obsRefinesK_of_prefix_right lowerTotalExpr_swap lowerTotalExpr_app_lam)
open Moist.Verified.InlineSoundness.StrictOcc (halt_on_all_stacks)
open Moist.Verified.InlineSoundness.Rename (lowerTotalExpr_let_nil lowerTotalExpr_let_cons
  lowerTotalExpr_fix_lam beq_comm beq_false_of_uid)
open Moist.Verified.FundamentalRefines
  (renameRefines renameRefinesR envRefinesK_to_renameEnvRef_shift is0preserving_shiftRename)
open Moist.Verified.Contextual.SoundnessRefines
  (EnvRefinesK StackRefK ValueRefinesK valueRefinesK_mono stackRefK_mono)
open Moist.Verified.MIR
  (HoistFrame IsValueTerm openRefines_hoist envRefinesK_mono
   lowerTotalExpr_prepend_unused lowerTotalExpr_wrapLet
   lowerTotalExpr_wrapLet_append lowerTotalExpr_let_single lowerTotalExpr_let_flatten_body
   lowerTotalExpr_lam lowerTotalExpr_app lowerTotalExpr_closedAt)

abbrev Binding := VarId × Expr × Bool

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

omit sv in
private theorem lowerTotalExpr_let_congr {M₁ M₂ : Expr}
    (h : ∀ env, lowerTotalExpr env M₁ = lowerTotalExpr env M₂) :
    ∀ (bs : List Binding) (env : List VarId),
      lowerTotalExpr env (.Let bs M₁) = lowerTotalExpr env (.Let bs M₂)
  | [], env => by rw [lowerTotalExpr_let_nil, lowerTotalExpr_let_nil, h]
  | (x, rhs, er) :: rest, env => by
    rw [lowerTotalExpr_let_cons env (x, rhs, er) rest M₁,
      lowerTotalExpr_let_cons env (x, rhs, er) rest M₂,
      lowerTotalExpr_let_single, lowerTotalExpr_let_single,
      lowerTotalExpr_let_congr h rest]

omit sv in
private theorem lowerTotalExpr_let_wrapLet_cons (env : List VarId) (b : Binding)
    (F : List Binding) (M : Expr) :
    lowerTotalExpr env (.Let [b] (wrapLet F M)) = lowerTotalExpr env (wrapLet (b :: F) M) := by
  rw [lowerTotalExpr_let_congr (fun env => lowerTotalExpr_wrapLet F M env) [b] env,
    lowerTotalExpr_let_flatten_body, lowerTotalExpr_wrapLet]; rfl

omit sv in
private theorem lowerTotalExpr_flattenLets (env : List VarId) :
    ∀ (acc : List Binding) (e : Expr),
      lowerTotalExpr env (.Let (flattenLets acc e).1 (flattenLets acc e).2) =
        lowerTotalExpr env (.Let acc e)
  | acc, .Let binds body => by
    rw [flattenLets, lowerTotalExpr_flattenLets env (acc ++ binds) body,
      lowerTotalExpr_let_flatten_body]
  | _, .Var _ | _, .Lit _ | _, .Builtin _ | _, .Error | _, .Lam _ _ | _, .Fix _ _
  | _, .App _ _ | _, .Force _ | _, .Delay _ | _, .Constr _ _ | _, .Case _ _ => rfl

omit sv in
private theorem varId_beq_false_symm {a b : VarId} (h : (a == b) = false) : (b == a) = false := by
  cases hba : (b == a)
  · rfl
  · rw [beq_comm] at hba; rw [h] at hba; cases hba

omit sv in
private theorem beq_false_of_ne_true {a b : VarId} (h : ¬ (a == b) = true) : (a == b) = false := by
  cases hab : (a == b)
  · rfl
  · exact absurd hab h

/-! ## Semantic `FactRefines` float lemmas -/

theorem factRefines_hoist (F : HoistFrame) {d : Nat} {Fenv : CekEnv → Prop} {tr tb : Term}
    (hF : F.WF d) (hr : closedAt d tr = true) (hb : closedAt (d + 1) tb = true) :
    FactRefines d Fenv (F.fill (.Apply (.Lam 0 tb) tr)) (.Apply (.Lam 0 (F.shift.fill tb)) tr) := by
  intro ρ π henv _ hπ _
  apply obsRefines_of_forall_k
  intro k
  exact openRefines_hoist F hF hr hb k k (Nat.le_refl _) ρ ρ
    (envRefinesK_refl henv) k (Nat.le_refl _) π π (stackRefK_refl k π hπ)

/-- **Conditional lambda float**: `λ. (λ. B) ↑P ⊑ (λ. λ. swap B) P` under `Fenv`
    when `P` halts for every well-formed `ρ` satisfying `Fenv ρ`. -/
theorem factRefines_floatLam {d : Nat} {Fenv : CekEnv → Prop} {P B : Term}
    (hPc : closedAt d P = true) (hB : closedAt (d + 2) B = true)
    (hP : ∀ ρ, Fenv ρ → EnvWellFormed d ρ → d ≤ ρ.length → ∃ w, Halts ρ P w) :
    FactRefines d Fenv
      (.Lam 0 (.Apply (.Lam 0 B) (renameTerm (shiftRename 1) P)))
      (.Apply (.Lam 0 (.Lam 0 (renameTerm swapRename B))) P) := by
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw_halts⟩ := hP ρ hF henv hlen
  have hw := halt_on_all_stacks hw_halts
  apply obsRefines_of_forall_k
  intro k
  have henv_refl : EnvRefinesK k d ρ ρ := envRefinesK_refl henv
  have hπ_refl : StackRefK ValueRefinesK k π π := stackRefK_refl k π hπ
  obtain ⟨m, hm⟩ := hw (.funV (.VLam (.Lam 0 (renameTerm swapRename B)) ρ) :: π)
  have hR : steps (3 + m + 2)
      (.compute π ρ (.Apply (.Lam 0 (.Lam 0 (renameTerm swapRename B))) P)) =
      .ret π (.VLam (renameTerm swapRename B) (ρ.extend w)) := by
    rw [steps_trans, steps_trans]
    show steps 2 (steps m (.compute
      (.funV (.VLam (.Lam 0 (renameTerm swapRename B)) ρ) :: π) ρ P)) = _
    rw [hm]; rfl
  refine obsRefinesK_of_steps_left (n := 1) rfl (obsRefinesK_of_steps_right hR ?_)
  refine hπ_refl k (Nat.le_refl _) _ _ ?_
  cases k with
  | zero => simp only [ValueRefinesK]
  | succ n =>
    simp only [ValueRefinesK]
    intro j' hj' a₁ a₂ ha i' hi' π₁' π₂' hπ'
    obtain ⟨m', hm'⟩ := hw (.funV (.VLam (.Lam 0 (renameTerm swapRename B)) ρ) ::
      .applyArg a₂ :: π₂')
    have hV : steps (m' + 3) (.compute (.funV (.VLam (.Lam 0 (renameTerm swapRename B)) ρ) ::
        .applyArg a₂ :: π₂') ρ P) =
        .compute π₂' ((ρ.extend w).extend a₂) (renameTerm swapRename B) := by
      rw [steps_trans, hm']; rfl
    refine obsRefinesK_of_steps_left (n := 3) rfl (obsRefinesK_of_prefix_right hV ?_)
    have henv' : EnvRefinesK i' d ρ ρ := envRefinesK_mono (by omega) henv_refl
    refine renameRefines (shiftRename 1) (is0preserving_shiftRename (Nat.le_refl 1)) d P hPc
      i' i' (Nat.le_refl _) _ _ (envRefinesK_to_renameEnvRef_shift henv') i' (Nat.le_refl _)
      _ _ ?_
    intro j'' hj'' u₁ u₂ hu
    refine obsRefinesK_of_steps_left (n := 1) rfl (obsRefinesK_of_steps_right (n := 3) rfl ?_)
    exact renameRefinesR swapRename is0preserving_swapRename (d + 2) B hB j'' j''
      (Nat.le_refl _) _ _
      (renameEnvRefR_swap (envRefinesK_mono (by omega) henv_refl)
        (valueRefinesK_mono (by omega) _ _ ha) hu)
      j'' (Nat.le_refl _) _ _ (stackRefK_mono hj'' hπ')

omit sv in
private theorem closedAt_shift {k : Nat} {t : Term} (h : closedAt k t = true) :
    closedAt (k + 1) (renameTerm (shiftRename 1) t) = true :=
  Moist.Verified.closedAt_renameTerm_shiftRename t k 1 (Nat.le_refl 1) (by omega) h

private theorem halts_shift_extend {d : Nat} {ρ : CekEnv} {P : Term} (w : CekValue)
    (henv : EnvWellFormed d ρ) (hPc : closedAt d P = true)
    (hP : ∃ v, Halts ρ P v) :
    ∃ v', Halts (ρ.extend w) (renameTerm (shiftRename 1) P) v' :=
  (obsEq_shift w henv .nil hPc).1.halt hP

private def zComb : Term := .Lam 0 (.Apply (.Var 1) (.Var 1))
private def selfApp : Term := .Lam 0 (.Apply (.Apply (.Var 2) (.Var 2)) (.Var 1))

private theorem factRefines_apply_fun {d : Nat} {Fenv : CekEnv → Prop} {f f' a : Term}
    (hf : FactRefines d Fenv f f') (closedF' : closedAt d f' = true)
    (closedA : closedAt d a = true) :
    FactRefines d Fenv (.Apply f a) (.Apply f' a) :=
  factRefines_apply hf (FactRefines.refl _ _ _) closedF' closedA

private theorem factRefines_apply_arg {d : Nat} {Fenv : CekEnv → Prop} {f a a' : Term}
    (ha : FactRefines d Fenv a a') (closedF : closedAt d f = true)
    (closedA : closedAt d a = true) :
    FactRefines d Fenv (.Apply f a) (.Apply f a') :=
  factRefines_apply (FactRefines.refl _ _ _) ha closedF closedA

/-- **Conditional recursive lambda float**: hoisting `P` out of `fixLamWrapUplc`
    under `Fenv` when `P` halts for every well-formed `ρ` satisfying `Fenv ρ`. -/
theorem factRefines_floatFix {d : Nat} {Fenv : CekEnv → Prop} {P B : Term}
    (hPc : closedAt d P = true) (hB : closedAt (d + 4) B = true)
    (hP : ∀ ρ, Fenv ρ → EnvWellFormed d ρ → d ≤ ρ.length → ∃ w, Halts ρ P w) :
    FactRefines d Fenv
      (fixLamWrapUplc (.Apply (.Lam 0 B) (renameTerm (shiftRename 1)
        (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) P)))))
      (.Apply (.Lam 0 (fixLamWrapUplc (rotRename B))) P) := by
  let Q₂ := renameTerm (shiftRename 1) P
  let Q₁ := renameTerm (shiftRename 1) Q₂
  have hQ₂ : closedAt (d + 1) Q₂ = true := closedAt_shift hPc
  have hQ₁ : closedAt (d + 2) Q₁ = true := closedAt_shift hQ₂
  let M := Term.Lam 0 (renameTerm swapRename B)
  have hM : closedAt (d + 1 + 2) M = true := by
    simp only [M, closedAt]; exact closedAt_swap (k := d + 2) hB
  let N := Term.Lam 0 (renameTerm swapRename M)
  have hN : closedAt (d + 1 + 1) N = true := by
    simp only [N, closedAt]; exact closedAt_swap (k := d + 1) hM
  have hSA : closedAt (d + 1) selfApp = true := by
    simp only [selfApp, closedAt, decide_eq_true_eq, Bool.and_eq_true]; omega
  let K := Term.Apply (.Lam 0 (renameTerm swapRename (.Lam 0 (renameTerm swapRename B))))
    (renameTerm (shiftRename 1) selfApp)
  have hK : closedAt (d + 2) K = true := by
    simp only [K, closedAt, Bool.and_eq_true]
    exact ⟨by simpa [N, M, closedAt] using hN, closedAt_shift hSA⟩
  have hZ : IsValueTerm d zComb := by
    simp only [IsValueTerm, zComb, closedAt, decide_eq_true_eq, Bool.and_eq_true]; omega
  have hZc : closedAt d zComb = true := by
    simp only [zComb, closedAt, decide_eq_true_eq, Bool.and_eq_true]; omega
  let F₀ : CekEnv → Prop := fun ρ => Fenv ρ ∧ EnvWellFormed d ρ ∧ d ≤ ρ.length
  let F₁ : CekEnv → Prop := fun ρ' => ∃ ρ₀ v₁, F₀ ρ₀ ∧ ρ' = ρ₀.extend v₁
  let F₂ : CekEnv → Prop := fun ρ' => ∃ ρ₀ v₁ v₂, F₀ ρ₀ ∧ ρ' = (ρ₀.extend v₁).extend v₂
  have hQ₂_halts : ∀ ρ', F₁ ρ' → EnvWellFormed (d + 1) ρ' → d + 1 ≤ ρ'.length →
      ∃ w, Halts ρ' Q₂ w := by
    rintro ρ' ⟨ρ₀, v₁, ⟨hF₀, henv₀, hlen₀⟩, rfl⟩ _ _
    exact halts_shift_extend v₁ henv₀ hPc (hP ρ₀ hF₀ henv₀ hlen₀)
  have hQ₁_halts : ∀ ρ', F₂ ρ' → EnvWellFormed (d + 2) ρ' → d + 2 ≤ ρ'.length →
      ∃ w, Halts ρ' Q₁ w := by
    rintro ρ' ⟨ρ₀, v₁, v₂, ⟨hF₀, henv₀, hlen₀⟩, rfl⟩ hwf₂ _
    have hv₁ := halts_shift_extend v₁ henv₀ hPc (hP ρ₀ hF₀ henv₀ hlen₀)
    have hwf₁ : EnvWellFormed (d + 1) (ρ₀.extend v₁) := by
      simpa [dropEnv, CekEnv.extend] using envWellFormed_dropEnv hwf₂ 1
    exact halts_shift_extend v₂ hwf₁ hQ₂ hv₁
  -- Step 1: float out of the parameter's lambda
  have h1_inner : FactRefines (d + 2) F₂
      (.Lam 0 (.Apply (.Lam 0 B) (renameTerm (shiftRename 1) Q₁)))
      (.Apply (.Lam 0 M) Q₁) :=
    factRefines_floatLam hQ₁ hB hQ₁_halts
  have hc1_src : closedAt (d + 2) (.Lam 0 (.Apply (.Lam 0 B) (renameTerm (shiftRename 1) Q₁))) = true := by
    simp only [closedAt, Bool.and_eq_true]
    exact ⟨hB, closedAt_shift hQ₁⟩
  have hc1_tgt : closedAt (d + 2) (.Apply (.Lam 0 M) Q₁) = true := by
    simp only [closedAt, Bool.and_eq_true]
    exact ⟨by simpa [M, closedAt] using hM, hQ₁⟩
  have hc1_app_src : closedAt (d + 1) (.Apply (.Lam 0 (.Lam 0 (.Apply (.Lam 0 B) (renameTerm (shiftRename 1) Q₁)))) selfApp) = true := by
    simp only [closedAt, Bool.and_eq_true] at hc1_src ⊢
    exact ⟨hc1_src, hSA⟩
  have hc1_app_tgt : closedAt (d + 1) (.Apply (.Lam 0 (.Apply (.Lam 0 M) Q₁)) selfApp) = true := by
    simp only [closedAt, Bool.and_eq_true] at hc1_tgt ⊢
    exact ⟨hc1_tgt, hSA⟩
  have h1 : FactRefines d F₀
      (fixLamWrapUplc (.Apply (.Lam 0 B) (renameTerm (shiftRename 1) Q₁)))
      (.Apply zComb (.Lam 0 (.Apply (.Lam 0 (.Apply (.Lam 0 M) Q₁)) selfApp))) := by
    unfold fixLamWrapUplc
    refine factRefines_apply_arg (factRefines_lam (G := F₁) 0 0
      hc1_app_src hc1_app_tgt
      (fun ρ v hF => ⟨ρ, v, hF, rfl⟩)
      (factRefines_apply_fun (factRefines_lam (G := F₂) 0 0
        hc1_src hc1_tgt
        (fun ρ v ⟨ρ₀, v₁, hF₀, hρ⟩ => ⟨ρ₀, v₁, v, hF₀, by rw [hρ]⟩)
        h1_inner)
        (by simpa only [closedAt] using hc1_tgt) hSA))
      hZc (by simpa only [closedAt, selfApp] using hc1_app_src)
  -- Step 2: float out of the recursive binder's lambda
  have h2_inner : FactRefines (d + 1) F₁
      (.Lam 0 (.Apply (.Lam 0 M) (renameTerm (shiftRename 1) Q₂)))
      (.Apply (.Lam 0 N) Q₂) :=
    factRefines_floatLam hQ₂ hM hQ₂_halts
  have hc2_tgt : closedAt (d + 1) (.Apply (.Lam 0 N) Q₂) = true := by
    simp only [closedAt, Bool.and_eq_true] at hN ⊢; exact ⟨hN, hQ₂⟩
  have hc2_app_tgt : closedAt (d + 1) (.Apply (.Apply (.Lam 0 N) Q₂) selfApp) = true := by
    simp only [closedAt, Bool.and_eq_true] at hc2_tgt ⊢; exact ⟨hc2_tgt, hSA⟩
  have h2 : FactRefines d F₀
      (.Apply zComb (.Lam 0 (.Apply (.Lam 0 (.Apply (.Lam 0 M) Q₁)) selfApp)))
      (.Apply zComb (.Lam 0 (.Apply (.Apply (.Lam 0 N) Q₂) selfApp))) :=
    factRefines_apply_arg (factRefines_lam (G := F₁) 0 0
      hc1_app_tgt hc2_app_tgt
      (fun ρ v hF => ⟨ρ, v, hF, rfl⟩)
      (factRefines_apply_fun (by simpa [Q₁] using h2_inner)
        (by simpa only [closedAt] using hc2_tgt) hSA))
      hZc (by simpa only [closedAt] using hc1_app_tgt)
  -- Step 3: hoist out of the function position of selfApp
  have h3_inner : FactRefines (d + 1) F₁
      (.Apply (.Apply (.Lam 0 N) Q₂) selfApp)
      (.Apply (.Lam 0 K) Q₂) := by
    have h := factRefines_hoist (.appFun selfApp) (Fenv := F₁) hSA hQ₂ hN
    simpa [N, K, HoistFrame.fill, HoistFrame.shift] using h
  have hc3_tgt : closedAt (d + 1) (.Apply (.Lam 0 K) Q₂) = true := by
    simp only [closedAt, Bool.and_eq_true]; exact ⟨hK, hQ₂⟩
  have h3 : FactRefines d F₀
      (.Apply zComb (.Lam 0 (.Apply (.Apply (.Lam 0 N) Q₂) selfApp)))
      (.Apply zComb (.Lam 0 (.Apply (.Lam 0 K) Q₂))) :=
    factRefines_apply_arg (factRefines_lam (G := F₁) 0 0
      hc2_app_tgt hc3_tgt
      (fun ρ v hF => ⟨ρ, v, hF, rfl⟩)
      h3_inner)
      hZc (by simpa only [closedAt] using hc2_app_tgt)
  -- Step 4: float out of the self-application binder's lambda
  have h4_inner : FactRefines d F₀
      (.Lam 0 (.Apply (.Lam 0 K) Q₂))
      (.Apply (.Lam 0 (.Lam 0 (renameTerm swapRename K))) P) :=
    factRefines_floatLam hPc hK fun ρ ⟨hF, henv, hlen⟩ _ _ => hP ρ hF henv hlen
  have h4 : FactRefines d F₀
      (.Apply zComb (.Lam 0 (.Apply (.Lam 0 K) Q₂)))
      (.Apply zComb (.Apply (.Lam 0 (.Lam 0 (renameTerm swapRename K))) P)) :=
    factRefines_apply_arg h4_inner hZc (by simpa only [closedAt] using hc3_tgt)
  -- Step 5: hoist out of the argument position of the outer self-application
  have hL : closedAt (d + 1) (.Lam 0 (renameTerm swapRename K)) = true := by
    simp only [closedAt]; exact closedAt_swap (k := d) hK
  have h5 : FactRefines d F₀
      (.Apply zComb (.Apply (.Lam 0 (.Lam 0 (renameTerm swapRename K))) P))
      (.Apply (.Lam 0 (fixLamWrapUplc (rotRename B))) P) := by
    have h := factRefines_hoist (.appArg zComb) (Fenv := F₀) hZ hPc hL
    simpa [HoistFrame.fill, HoistFrame.shift, fixLamWrapUplc, zComb, selfApp,
      rotRename, K, N, M, renameTerm] using h
  have hcomp := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  intro ρ π henv hlen hπ hF
  exact hcomp ρ π henv hlen hπ ⟨hF, henv, hlen⟩

/-! ## MIR `FactRel` float and swap steps -/

theorem floatLam_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x v : VarId} {p : Expr} {er : Bool} {rest : List Binding} {B : Expr}
    (hp : richTotal 64 Γ p = true) (hx : (freeVars p).contains x = false)
    (hvx : (v == x) = false) :
    FactRel G PF Γ (.Lam x (.Let ((v, p, er) :: rest) B))
      (.Let [(v, p, er)] (.Lam x (.Let rest B))) := by
  intro env t hG hd hfresh hk hs hlow
  simp only [freshIn, freshInLet, Bool.and_eq_true] at hfresh
  obtain ⟨hxenv, ⟨hfxp, hvxenv⟩, hfrest⟩ := hfresh
  have hfp : freshIn env p = true := freshIn_avoids p hfxp (avoids_drop_head x env _)
  rw [lowerTotalExpr_lam, lowerTotalExpr_let_cons, lowerTotalExpr_let_single,
    lowerTotalExpr_prepend_unused env x p hx] at hlow
  cases htp : lowerTotalExpr env p with
  | none => rw [htp] at hlow; cases hlow
  | some tp =>
    cases htb : lowerTotalExpr (v :: x :: env) (.Let rest B) with
    | none => rw [htp, htb] at hlow; cases hlow
    | some tb =>
      rw [htp, htb] at hlow
      simp only [Bind.bind, Option.bind, Option.map, Option.some.injEq] at hlow
      subst hlow
      have hrhs : lowerTotalExpr env (.Let [(v, p, er)] (.Lam x (.Let rest B))) =
          some (.Apply (.Lam 0 (.Lam 0 (renameTerm swapRename tb))) tp) := by
        rw [lowerTotalExpr_let_single, lowerTotalExpr_lam, lowerTotalExpr_swap hvx env,
          htp, htb]; rfl
      refine ⟨_, hrhs, ?_⟩
      refine factRefines_floatLam (lowerTotalExpr_closedAt htp)
        (by simpa using lowerTotalExpr_closedAt htb) ?_
      intro ρ hF henv _
      exact richTotal_halts 64 (exprSize p) Γ p (Nat.le_refl _) hp hF hd hfp
        (wellSized_of_wellFormed henv) htp

theorem floatFix_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {f x v : VarId} {p : Expr} {er : Bool} {rest : List Binding} {B : Expr}
    (hp : richTotal 64 Γ p = true) (hf : (freeVars p).contains f = false)
    (hx : (freeVars p).contains x = false) (hvf : (v == f) = false) (hvx : (v == x) = false) :
    FactRel G PF Γ (.Fix f (.Lam x (.Let ((v, p, er) :: rest) B)))
      (.Let [(v, p, er)] (.Fix f (.Lam x (.Let rest B)))) := by
  intro env t hG hd hfresh hk hs hlow
  simp only [freshIn, freshInLet, Bool.and_eq_true] at hfresh
  obtain ⟨hfenv, ⟨hxenv, ⟨hfpx, hvfx⟩, hfrest⟩⟩ := hfresh
  have hfp : freshIn env p = true :=
    freshIn_avoids p (freshIn_avoids p hfpx (avoids_drop_head x (f :: env) _))
      (avoids_drop_head f env _)
  let s : VarId :=
    ⟨max (maxUidExpr p) (maxUidExpr (expandFix (.Let ((v, p, er) :: rest) B))) + 1, .gen, "s"⟩
  have hmax : maxUidExpr (expandFix (.Let ((v, p, er) :: rest) B)) =
      max v.uid (max (maxUidExpr (expandFix p)) (maxUidExpr (expandFix (.Let rest B)))) := by
    simp only [expandFix, expandFixBinds, maxUidExpr, maxUidExprBinds]; omega
  have hs₁ : maxUidExpr (expandFix (.Let ((v, p, er) :: rest) B)) < s.uid := by
    simp only [s]; omega
  have hs₂ : maxUidExpr (expandFix (.Let rest B)) < s.uid := by
    simp only [s]; omega
  have hps : (freeVars p).contains s = false := maxUidExpr_fresh p s (by simp only [s]; omega)
  have hvs : (v == s) = false := beq_false_of_uid (by simp only [s]; omega)
  rw [lowerTotalExpr_fix_lam env f x _ s hs₁, lowerTotalExpr_let_cons, lowerTotalExpr_let_single,
    lowerTotalExpr_prepend_unused _ x p hx, lowerTotalExpr_prepend_unused _ f p hf,
    lowerTotalExpr_prepend_unused _ s p hps] at hlow
  cases htp : lowerTotalExpr env p with
  | none => rw [htp] at hlow; cases hlow
  | some tp =>
    cases htb : lowerTotalExpr (v :: x :: f :: s :: env) (.Let rest B) with
    | none => rw [htp, htb] at hlow; cases hlow
    | some tb =>
      rw [htp, htb] at hlow
      simp only [Bind.bind, Option.bind, Option.map, Option.some.injEq] at hlow
      subst hlow
      have h₁ := Moist.Verified.FloatOut.lowerTotalExpr_swap hvx (f :: s :: env) (.Let rest B)
      have h₂ := Moist.Verified.FloatOut.lowerTotalExpr_lookupShift (.Let rest B)
        (Moist.Verified.FloatOut.lookupShift_cons x
          (Moist.Verified.FloatOut.lookupShift_swap hvf (s :: env)))
      have h₃ := Moist.Verified.FloatOut.lowerTotalExpr_lookupShift (.Let rest B)
        (Moist.Verified.FloatOut.lookupShift_cons x
          (Moist.Verified.FloatOut.lookupShift_cons f
            (Moist.Verified.FloatOut.lookupShift_swap hvs env)))
      have hrhs : lowerTotalExpr env (.Let [(v, p, er)] (.Fix f (.Lam x (.Let rest B)))) =
          some (.Apply (.Lam 0 (fixLamWrapUplc (rotRename tb))) tp) := by
        rw [lowerTotalExpr_let_single, lowerTotalExpr_fix_lam (v :: env) f x _ s hs₂,
          h₃, h₂, h₁, htp, htb]
        rfl
      refine ⟨_, hrhs, ?_⟩
      refine factRefines_floatFix (lowerTotalExpr_closedAt htp)
        (by simpa using lowerTotalExpr_closedAt htb) ?_
      intro ρ hF henv _
      exact richTotal_halts 64 (exprSize p) Γ p (Nat.le_refl _) hp hF hd hfp
        (wellSized_of_wellFormed henv) htp

theorem letSwap_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s v : VarId} {e p : Expr} {er₁ er₂ : Bool} {rest : List Binding} {B : Expr}
    (hp : richTotal 64 Γ p = true) (hps : (freeVars p).contains s = false)
    (hev : (freeVars e).contains v = false) (hvs : (v == s) = false) :
    FactRel G PF Γ (.Let ((s, e, er₁) :: (v, p, er₂) :: rest) B)
      (.Let ((v, p, er₂) :: (s, e, er₁) :: rest) B) := by
  intro env t hG hd hfresh hk hs hlow
  have hf_app : freshIn env (.App (.Lam s (.Let ((v, p, er₂) :: rest) B)) e) = true := by
    simp only [freshIn, freshInLet, Bool.and_eq_true] at hfresh ⊢
    exact ⟨⟨hfresh.1.2, hfresh.2⟩, hfresh.1.1⟩
  have hlow_app : lowerTotalExpr env (.App (.Lam s (.Let ((v, p, er₂) :: rest) B)) e) = some t := by
    rw [lowerTotalExpr_app_lam, lowerTotalExpr_let_flatten_body]; exact hlow
  simp only [freshIn, Bool.and_eq_true] at hf_app
  obtain ⟨tlam, te, htlam, hte, rfl⟩ := lowerTotalExpr_app_some hlow_app
  obtain ⟨tlam', htlam', hrf⟩ := floatLam_factRel hp hps hvs env tlam hG hd
    (by simp only [freshIn, Bool.and_eq_true]; exact hf_app.1) hk hs htlam
  obtain ⟨tp, tlam_inner, htp, htlam_inner, rfl⟩ := lowerTotalExpr_let_single_some htlam'
  have hlow_tgt_lam : lowerTotalExpr (v :: env) (.App (.Lam s (.Let rest B)) e) =
      some (.Apply tlam_inner (renameTerm (shiftRename 1) te)) := by
    rw [lowerTotalExpr_app, htlam_inner, lowerTotalExpr_prepend_unused env v e hev, hte]; rfl
  have hlow_tgt : lowerTotalExpr env (.Let ((v, p, er₂) :: (s, e, er₁) :: rest) B) =
      some (.Apply (.Lam 0 (.Apply tlam_inner (renameTerm (shiftRename 1) te))) tp) := by
    rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, htp,
      lowerTotalExpr_let_cons (v :: env) (s, e, er₁) rest B,
      ← lowerTotalExpr_app_lam (v :: env) s (.Let rest B) e er₁, hlow_tgt_lam]
    rfl
  refine ⟨_, hlow_tgt, ?_⟩
  have h1 : FactRefines env.length (FactsHold PF Γ env) (.Apply tlam te)
      (.Apply (.Apply (.Lam 0 tlam_inner) tp) te) :=
    factRefines_apply_fun hrf (MIR.lowerTotalExpr_closedAt htlam') (MIR.lowerTotalExpr_closedAt hte)
  have h2 : FactRefines env.length (FactsHold PF Γ env)
      (.Apply (.Apply (.Lam 0 tlam_inner) tp) te)
      (.Apply (.Lam 0 (.Apply tlam_inner (renameTerm (shiftRename 1) te))) tp) := by
    simpa [HoistFrame.fill, HoistFrame.shift] using
      factRefines_hoist (.appFun te) (Fenv := FactsHold PF Γ env)
        (MIR.lowerTotalExpr_closedAt hte) (MIR.lowerTotalExpr_closedAt htp)
        (by simpa using MIR.lowerTotalExpr_closedAt htlam_inner)
  exact h1.trans h2

/-! ## All-binders distinctness, `List.Perm`, and `freshIn` preservation -/

mutual
  def allBinders : Expr → List VarId
    | .Var _ | .Lit _ | .Builtin _ | .Error => []
    | .Lam x body | .Fix x body => x :: allBinders body
    | .App f a => allBinders f ++ allBinders a
    | .Force e | .Delay e => allBinders e
    | .Constr _ es => allBindersList es
    | .Case s alts => allBinders s ++ allBindersList alts
    | .Let bs body => allBindersBinds bs ++ allBinders body
  termination_by e => sizeOf e

  def allBindersList : List Expr → List VarId
    | [] => []
    | e :: es => allBinders e ++ allBindersList es
  termination_by es => sizeOf es

  def allBindersBinds : List Binding → List VarId
    | [] => []
    | (x, rhs, _) :: rest => allBinders rhs ++ x :: allBindersBinds rest
  termination_by bs => sizeOf bs
end

omit sv in
private theorem allBindersBinds_append (bs₁ bs₂ : List Binding) :
    allBindersBinds (bs₁ ++ bs₂) = allBindersBinds bs₁ ++ allBindersBinds bs₂ := by
  induction bs₁ with
  | nil => simp [allBindersBinds]
  | cons b bs₁ ih =>
    obtain ⟨x, rhs, er⟩ := b
    simp only [List.cons_append, allBindersBinds, ih, List.append_assoc]

omit sv in
private theorem allBinders_wrapLet (bs : List Binding) (body : Expr) :
    allBinders (wrapLet bs body) = allBindersBinds bs ++ allBinders body := by
  cases bs with
  | nil => simp [wrapLet, allBindersBinds]
  | cons _ _ => simp [wrapLet, allBinders]

omit sv in
private theorem pairwise_ne_of_perm {xs ys : List VarId} (hp : List.Perm xs ys)
    (h : xs.Pairwise (fun a b => (a == b) = false)) :
    ys.Pairwise (fun a b => (a == b) = false) :=
  (hp.pairwise_iff (fun hne => varId_beq_false_symm hne)).mp h

omit sv in
mutual
  theorem allBinders_of_freshIn : ∀ (e : Expr) (avoid : List VarId),
      freshIn avoid e = true → ∀ b ∈ allBinders e, (envLookupT avoid b).isNone = true
    | .Var _, _, _, b, hb => by simp [allBinders] at hb
    | .Lit _, _, _, b, hb => by simp [allBinders] at hb
    | .Builtin _, _, _, b, hb => by simp [allBinders] at hb
    | .Error, _, _, b, hb => by simp [allBinders] at hb
    | .Lam x body, avoid, hf, b, hb => by
      simp only [freshIn, Bool.and_eq_true] at hf
      simp only [allBinders, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hf.1
      · have ih := allBinders_of_freshIn body (x :: avoid) hf.2 b hb
        rw [envLookupT_cons] at ih
        split at ih
        · cases ih
        · simpa using ih
    | .Fix x body, avoid, hf, b, hb => by
      simp only [freshIn, Bool.and_eq_true] at hf
      simp only [allBinders, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hf.1
      · have ih := allBinders_of_freshIn body (x :: avoid) hf.2 b hb
        rw [envLookupT_cons] at ih
        split at ih
        · cases ih
        · simpa using ih
    | .App f a, avoid, hf, b, hb => by
      simp only [freshIn, Bool.and_eq_true] at hf
      simp only [allBinders, List.mem_append] at hb
      rcases hb with hb | hb
      · exact allBinders_of_freshIn f avoid hf.1 b hb
      · exact allBinders_of_freshIn a avoid hf.2 b hb
    | .Force e, avoid, hf, b, hb => by
      simp only [freshIn] at hf
      simp only [allBinders] at hb
      exact allBinders_of_freshIn e avoid hf b hb
    | .Delay e, avoid, hf, b, hb => by
      simp only [freshIn] at hf
      simp only [allBinders] at hb
      exact allBinders_of_freshIn e avoid hf b hb
    | .Constr _ es, avoid, hf, b, hb => by
      simp only [freshIn] at hf
      simp only [allBinders] at hb
      exact allBindersList_of_freshIn es avoid hf b hb
    | .Case s alts, avoid, hf, b, hb => by
      simp only [freshIn, Bool.and_eq_true] at hf
      simp only [allBinders, List.mem_append] at hb
      rcases hb with hb | hb
      · exact allBinders_of_freshIn s avoid hf.1 b hb
      · exact allBindersList_of_freshIn alts avoid hf.2 b hb
    | .Let bs body, avoid, hf, b, hb => by
      simp only [freshIn] at hf
      simp only [allBinders] at hb
      exact allBindersBinds_of_freshIn bs body avoid hf b hb
  termination_by e _ _ _ _ => sizeOf e

  theorem allBindersList_of_freshIn : ∀ (es : List Expr) (avoid : List VarId),
      freshInList avoid es = true → ∀ b ∈ allBindersList es, (envLookupT avoid b).isNone = true
    | [], _, _, b, hb => by simp [allBindersList] at hb
    | e :: es, avoid, hf, b, hb => by
      simp only [freshInList, Bool.and_eq_true] at hf
      simp only [allBindersList, List.mem_append] at hb
      rcases hb with hb | hb
      · exact allBinders_of_freshIn e avoid hf.1 b hb
      · exact allBindersList_of_freshIn es avoid hf.2 b hb
  termination_by es _ _ _ _ => sizeOf es

  theorem allBindersBinds_of_freshIn : ∀ (bs : List Binding) (body : Expr) (avoid : List VarId),
      freshInLet avoid bs body = true →
      ∀ b ∈ allBindersBinds bs ++ allBinders body, (envLookupT avoid b).isNone = true
    | [], body, avoid, hf, b, hb => by
      simp only [freshInLet] at hf
      simp only [allBindersBinds, List.nil_append] at hb
      exact allBinders_of_freshIn body avoid hf b hb
    | (x, rhs, _) :: rest, body, avoid, hf, b, hb => by
      simp only [freshInLet, Bool.and_eq_true] at hf
      rw [allBindersBinds, List.append_assoc, List.cons_append, List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact allBinders_of_freshIn rhs avoid hf.1.1 b hb
      · exact hf.1.2
      · have ih := allBindersBinds_of_freshIn rest body (x :: avoid) hf.2 b hb
        rw [envLookupT_cons] at ih
        split at ih
        · cases ih
        · simpa using ih
  termination_by bs body _ _ _ _ => sizeOf bs + sizeOf body
end

omit sv in
private theorem envLookupT_cons_isNone {x b : VarId} {avoid : List VarId}
    (hxb : (x == b) = false) (hb : (envLookupT avoid b).isNone = true) :
    (envLookupT (x :: avoid) b).isNone = true := by
  simp only [envLookupT_cons, hxb, Bool.false_eq_true, ↓reduceIte, Option.isNone_map]
  exact hb

omit sv in
private theorem pairwise_append_left {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Pairwise R) : l₁.Pairwise R := by
  induction l₁ with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.cons_append, List.pairwise_cons] at h ⊢
    exact ⟨fun y hy => h.1 y (List.mem_append_left _ hy), ih h.2⟩

omit sv in
private theorem pairwise_append_right {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Pairwise R) : l₂.Pairwise R := by
  induction l₁ with
  | nil => simpa using h
  | cons _ _ ih =>
    simp only [List.cons_append, List.pairwise_cons] at h
    exact ih h.2

omit sv in
mutual
  theorem freshIn_of_allBinders : ∀ (e : Expr) (avoid : List VarId),
      (allBinders e).Pairwise (fun a b => (a == b) = false) →
      (∀ b ∈ allBinders e, (envLookupT avoid b).isNone = true) →
      freshIn avoid e = true
    | .Var _, _, _, _ | .Lit _, _, _, _ | .Builtin _, _, _, _ | .Error, _, _, _ => by
      simp [freshIn]
    | .Lam x body, avoid, hp, ha => by
      simp only [allBinders, List.pairwise_cons] at hp
      simp only [freshIn, Bool.and_eq_true]
      refine ⟨ha x (by simp [allBinders]),
        freshIn_of_allBinders body (x :: avoid) hp.2 fun b hb => ?_⟩
      exact envLookupT_cons_isNone (hp.1 b hb) (ha b (by simp [allBinders, hb]))
    | .Fix x body, avoid, hp, ha => by
      simp only [allBinders, List.pairwise_cons] at hp
      simp only [freshIn, Bool.and_eq_true]
      refine ⟨ha x (by simp [allBinders]),
        freshIn_of_allBinders body (x :: avoid) hp.2 fun b hb => ?_⟩
      exact envLookupT_cons_isNone (hp.1 b hb) (ha b (by simp [allBinders, hb]))
    | .App f a, avoid, hp, ha => by
      simp only [allBinders] at hp ha
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨freshIn_of_allBinders f avoid (pairwise_append_left hp)
          (fun b hb => ha b (List.mem_append_left _ hb)),
        freshIn_of_allBinders a avoid (pairwise_append_right hp)
          (fun b hb => ha b (List.mem_append_right _ hb))⟩
    | .Force e, avoid, hp, ha => by
      simp only [allBinders] at hp ha
      simp only [freshIn]
      exact freshIn_of_allBinders e avoid hp ha
    | .Delay e, avoid, hp, ha => by
      simp only [allBinders] at hp ha
      simp only [freshIn]
      exact freshIn_of_allBinders e avoid hp ha
    | .Constr _ es, avoid, hp, ha => by
      simp only [allBinders] at hp ha
      simp only [freshIn]
      exact freshInList_of_allBinders es avoid hp ha
    | .Case s alts, avoid, hp, ha => by
      simp only [allBinders] at hp ha
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨freshIn_of_allBinders s avoid (pairwise_append_left hp)
          (fun b hb => ha b (List.mem_append_left _ hb)),
        freshInList_of_allBinders alts avoid (pairwise_append_right hp)
          (fun b hb => ha b (List.mem_append_right _ hb))⟩
    | .Let bs body, avoid, hp, ha => by
      simp only [allBinders] at hp ha
      simp only [freshIn]
      exact freshInLet_of_allBinders bs body avoid hp ha
  termination_by e _ _ _ => sizeOf e

  theorem freshInList_of_allBinders : ∀ (es : List Expr) (avoid : List VarId),
      (allBindersList es).Pairwise (fun a b => (a == b) = false) →
      (∀ b ∈ allBindersList es, (envLookupT avoid b).isNone = true) →
      freshInList avoid es = true
    | [], _, _, _ => by simp [freshInList]
    | e :: es, avoid, hp, ha => by
      simp only [allBindersList] at hp ha
      simp only [freshInList, Bool.and_eq_true]
      exact ⟨freshIn_of_allBinders e avoid (pairwise_append_left hp)
          (fun b hb => ha b (List.mem_append_left _ hb)),
        freshInList_of_allBinders es avoid (pairwise_append_right hp)
          (fun b hb => ha b (List.mem_append_right _ hb))⟩
  termination_by es _ _ _ => sizeOf es

  theorem freshInLet_of_allBinders : ∀ (bs : List Binding) (body : Expr) (avoid : List VarId),
      (allBindersBinds bs ++ allBinders body).Pairwise (fun a b => (a == b) = false) →
      (∀ b ∈ allBindersBinds bs ++ allBinders body, (envLookupT avoid b).isNone = true) →
      freshInLet avoid bs body = true
    | [], body, avoid, hp, ha => by
      simp only [allBindersBinds, List.nil_append] at hp ha
      simp only [freshInLet]
      exact freshIn_of_allBinders body avoid hp ha
    | (x, rhs, _) :: rest, body, avoid, hp, ha => by
      simp only [allBindersBinds, List.append_assoc, List.cons_append] at hp ha
      have hp_rhs : (allBinders rhs).Pairwise (fun a b => (a == b) = false) :=
        pairwise_append_left hp
      have hp_tail : (x :: (allBindersBinds rest ++ allBinders body)).Pairwise
          (fun a b => (a == b) = false) :=
        pairwise_append_right hp
      simp only [List.pairwise_cons] at hp_tail
      simp only [freshInLet, Bool.and_eq_true]
      refine ⟨⟨freshIn_of_allBinders rhs avoid hp_rhs
          (fun b hb => ha b (List.mem_append_left _ hb)),
        ha x (List.mem_append_right _ (.head _))⟩, ?_⟩
      refine freshInLet_of_allBinders rest body (x :: avoid) hp_tail.2 fun b hb => ?_
      exact envLookupT_cons_isNone (hp_tail.1 b hb)
        (ha b (List.mem_append_right _ (.tail _ hb)))
  termination_by bs body _ _ _ => sizeOf bs + sizeOf body
end

omit sv in
private theorem freshIn_of_perm {e e' : Expr} {avoid : List VarId}
    (hperm : List.Perm (allBinders e) (allBinders e'))
    (hdist : (allBinders e).Pairwise (fun a b => (a == b) = false))
    (hf : freshIn avoid e = true) :
    freshIn avoid e' = true :=
  freshIn_of_allBinders e' avoid (pairwise_ne_of_perm hperm hdist) fun b hb =>
    allBinders_of_freshIn e avoid hf b (hperm.symm.subset hb)

omit sv in
private theorem perm_insert_mid {α : Type} (a b c : List α) :
    List.Perm (a ++ (b ++ c)) (b ++ (a ++ c)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right c List.perm_append_comm

omit sv in
private theorem flattenLets_perm (acc : List Binding) (e : Expr) :
    List.Perm (allBinders (.Let (flattenLets acc e).1 (flattenLets acc e).2))
      (allBindersBinds acc ++ allBinders e) := by
  match e with
  | .Let binds body =>
    rw [flattenLets]
    have ih := flattenLets_perm (acc ++ binds) body
    simpa [allBinders, allBindersBinds_append, List.append_assoc] using ih
  | .Var _ | .Lit _ | .Builtin _ | .Error | .Lam _ _ | .Fix _ _
  | .App _ _ | .Force _ | .Delay _ | .Constr _ _ | .Case _ _ =>
    simp only [flattenLets, allBinders]
    exact List.Perm.refl _

omit sv in
private theorem partitionLoopFrom_perm (binders stays : List VarId) (blocked : VarSet)
    (floatΓ : List (VarId × Expr)) :
    ∀ (binds : List Binding),
      List.Perm
        (allBindersBinds (partitionLoopFrom binders stays blocked floatΓ binds).1 ++
         allBindersBinds (partitionLoopFrom binders stays blocked floatΓ binds).2)
        (allBindersBinds binds)
  | [] => by simp [partitionLoopFrom, allBindersBinds]
  | (v, rhs, er) :: rest => by
    dsimp only [partitionLoopFrom]
    split
    · have ih := partitionLoopFrom_perm binders stays blocked ((v, rhs) :: floatΓ) rest
      simp only [allBindersBinds, List.append_assoc, List.cons_append]
      exact List.Perm.append_left _ (List.Perm.cons _ ih)
    · have ih := partitionLoopFrom_perm binders (v :: stays)
        ((blocked.union (freeVars rhs)).insert v) floatΓ rest
      simp only [allBindersBinds]
      have hmid := perm_insert_mid
        (allBindersBinds (partitionLoopFrom binders (v :: stays) ((blocked.union (freeVars rhs)).insert v) floatΓ rest).1)
        (allBinders rhs ++ [v])
        (allBindersBinds (partitionLoopFrom binders (v :: stays) ((blocked.union (freeVars rhs)).insert v) floatΓ rest).2)
      simp only [List.append_assoc, List.cons_append] at hmid
      exact hmid.trans (List.Perm.append_left _ (List.Perm.cons _ ih))

omit sv in
private theorem tryHoistLoopInvariants_lam_perm (x : VarId) (outerΓ : List (VarId × Expr))
    (body : Expr) :
    List.Perm (allBinders (tryHoistLoopInvariants [x] outerΓ (.Lam x) body))
      (x :: allBinders body) := by
  unfold tryHoistLoopInvariants
  split
  · rename_i binds innerBody
    dsimp only
    split
    · simp only [allBinders]; exact List.Perm.refl _
    · simp only [allBinders_wrapLet, allBinders]
      have hp := partitionLoopFrom_perm [x] [] VarSet.empty outerΓ binds
      have hmid := perm_insert_mid
        (allBindersBinds (partitionLoopBindings [x] outerΓ binds).1) [x]
        (allBindersBinds (partitionLoopBindings [x] outerΓ binds).2 ++ allBinders innerBody)
      simp only [List.singleton_append] at hmid
      exact hmid.trans (List.Perm.cons x (by simpa [List.append_assoc] using List.Perm.append_right _ hp))
  · simp only [allBinders]; exact List.Perm.refl _

omit sv in
private theorem tryHoistLoopInvariants_fix_perm (f p : VarId) (outerΓ : List (VarId × Expr))
    (body : Expr) :
    List.Perm (allBinders (tryHoistLoopInvariants [f, p] outerΓ (fun inner => .Fix f (.Lam p inner)) body))
      (f :: p :: allBinders body) := by
  unfold tryHoistLoopInvariants
  split
  · rename_i binds innerBody
    dsimp only
    split
    · simp only [allBinders]; exact List.Perm.refl _
    · simp only [allBinders_wrapLet, allBinders]
      have hp := partitionLoopFrom_perm [f, p] [] VarSet.empty outerΓ binds
      have hmid := perm_insert_mid
        (allBindersBinds (partitionLoopBindings [f, p] outerΓ binds).1) [f, p]
        (allBindersBinds (partitionLoopBindings [f, p] outerΓ binds).2 ++ allBinders innerBody)
      simp only [List.cons_append, List.nil_append] at hmid
      exact hmid.trans (List.Perm.cons f (List.Perm.cons p
        (by simpa [List.append_assoc] using List.Perm.append_right _ hp)))
  · simp only [allBinders]; exact List.Perm.refl _

omit sv in
private theorem allBindersList_eq_flatMap (xs : List Expr) :
    allBindersList xs = xs.flatMap allBinders := by
  induction xs with
  | nil => simp [allBindersList]
  | cons x xs ih => simp [allBindersList, ih]

omit sv in
private theorem allBindersList_attach_map (xs : List Expr) (f : Expr → Expr) :
    allBindersList (xs.attach.map fun p => f p.1) =
      (xs.map f).flatMap allBinders := by
  rw [allBindersList_eq_flatMap]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

omit sv in
private theorem perm_flatMap_of_forall {α β : Type} {f g : α → List β} :
    ∀ (xs : List α), (∀ x ∈ xs, List.Perm (f x) (g x)) →
      List.Perm (xs.flatMap f) (xs.flatMap g)
  | [], _ => .nil
  | x :: xs, h =>
    List.Perm.append (h x (.head _)) (perm_flatMap_of_forall xs fun y hy => h y (.tail _ hy))

omit sv in
mutual
  theorem hoistLoopInvariantsWalk_perm :
      ∀ (e : Expr) (Γ : List (VarId × Expr)),
        List.Perm (allBinders (hoistLoopInvariantsWalk Γ e)) (allBinders e)
    | .Let bindings body, Γ => by
      rw [hoistLoopInvariantsWalk]
      have hflat := flattenLets_perm []
        (hoistLoopInvariantsWalk (hoistLoopInvariantsBindings Γ bindings).2 body)
      simp only [allBinders, allBindersBinds, List.nil_append] at hflat
      simp only [allBinders, allBindersBinds_append, List.append_assoc]
      exact List.Perm.append (hoistLoopInvariantsBindings_perm bindings Γ)
        (hflat.trans (hoistLoopInvariantsWalk_perm body (hoistLoopInvariantsBindings Γ bindings).2))
    | .Lam x body, Γ => by
      rw [hoistLoopInvariantsWalk]
      exact (tryHoistLoopInvariants_lam_perm x Γ _).trans
        (by simp only [allBinders]; exact List.Perm.cons x (hoistLoopInvariantsWalk_perm body (envCleared x Γ)))
    | .Fix f body, Γ => by
      cases body with
      | Lam p inner =>
        rw [hoistLoopInvariantsWalk]
        exact (tryHoistLoopInvariants_fix_perm f p Γ _).trans
          (by
            simp only [allBinders]
            exact List.Perm.cons f (List.Perm.cons p
              (hoistLoopInvariantsWalk_perm inner (envCleared p (envCleared f Γ)))))
      | Var a =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Var a) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Lit l =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Lit l) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Builtin b =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Builtin b) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Error =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm .Error (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Fix f' b' =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Fix f' b') (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | App fn a =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.App fn a) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Force e =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Force e) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Delay e =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Delay e) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Constr tag es =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Constr tag es) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Case s alts =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Case s alts) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
      | Let bs b =>
        (rw [hoistLoopInvariantsWalk]; simp only [allBinders]; exact List.Perm.cons f (by simpa [allBinders] using hoistLoopInvariantsWalk_perm (.Let bs b) (envCleared f Γ))) <;> exact fun _ _ h => nomatch h
    | .App f a, Γ => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders]
      exact List.Perm.append (hoistLoopInvariantsWalk_perm f Γ) (hoistLoopInvariantsWalk_perm a Γ)
    | .Force b, Γ => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders]
      exact hoistLoopInvariantsWalk_perm b Γ
    | .Delay b, Γ => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders]
      exact hoistLoopInvariantsWalk_perm b Γ
    | .Constr tag fields, Γ => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders]
      rw [allBindersList_attach_map, allBindersList_eq_flatMap, List.flatMap_map]
      refine perm_flatMap_of_forall fields fun c hc => ?_
      have := exprSize_lt_of_mem hc
      exact hoistLoopInvariantsWalk_perm c Γ
    | .Case scrut alts, Γ => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders]
      rw [allBindersList_attach_map, allBindersList_eq_flatMap, List.flatMap_map]
      refine List.Perm.append (hoistLoopInvariantsWalk_perm scrut Γ)
        (perm_flatMap_of_forall alts fun a ha => ?_)
      have := exprSize_lt_of_mem ha
      exact hoistLoopInvariantsWalk_perm a Γ
    | .Var _, _ | .Lit _, _ | .Builtin _, _ | .Error, _ => by
      rw [hoistLoopInvariantsWalk]
  termination_by e _ => exprSize e
  decreasing_by
    all_goals first
      | (subst_vars; simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (subst_vars; have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
      | (subst_vars; have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

  theorem hoistLoopInvariantsBindings_perm :
      ∀ (bs : List Binding) (avail : List (VarId × Expr)),
        List.Perm (allBindersBinds (hoistLoopInvariantsBindings avail bs).1) (allBindersBinds bs)
    | [], _ => by rw [hoistLoopInvariantsBindings]
    | (x, rhs, er) :: rest, avail => by
      rw [hoistLoopInvariantsBindings]
      simp only [allBindersBinds]
      exact List.Perm.append (hoistLoopInvariantsWalk_perm rhs avail)
        (List.Perm.cons x (hoistLoopInvariantsBindings_perm rest ((x, hoistLoopInvariantsWalk avail rhs) :: avail)))
  termination_by bs _ => exprSizeBinds bs + 1
  decreasing_by
    all_goals first
      | (subst_vars; simp only [exprSizeBinds]; omega)
      | (subst_vars; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-! ### From `wellScoped` to `Pairwise (· != ·) (allBinders e)` -/

omit sv in
private theorem varSet_contains_of_beq {s : VarSet} {x y : VarId} (h : (x == y) = true) :
    s.contains x = s.contains y :=
  Moist.Verified.ShapeFacts.varSet_contains_congr s h

omit sv in
mutual
  theorem wellScopedAux_spec (seen fv : VarSet) :
      ∀ (e : Expr) (seen' : VarSet), wellScopedAux seen fv e = some seen' →
        (∀ y, seen.contains y = true → seen'.contains y = true) ∧
        (∀ b ∈ allBinders e, seen'.contains b = true) ∧
        (∀ b ∈ allBinders e, seen.contains b = false) ∧
        (allBinders e).Pairwise (fun a b => (a == b) = false)
    | .Var _, seen', h => by
      simp only [wellScopedAux, Option.some.injEq] at h; subst h
      exact ⟨fun _ h => h, fun _ h => by simp [allBinders] at h,
        fun _ h => by simp [allBinders] at h, by simp [allBinders]⟩
    | .Lit _, seen', h => by
      simp only [wellScopedAux, Option.some.injEq] at h; subst h
      exact ⟨fun _ h => h, fun _ h => by simp [allBinders] at h,
        fun _ h => by simp [allBinders] at h, by simp [allBinders]⟩
    | .Builtin _, seen', h => by
      simp only [wellScopedAux, Option.some.injEq] at h; subst h
      exact ⟨fun _ h => h, fun _ h => by simp [allBinders] at h,
        fun _ h => by simp [allBinders] at h, by simp [allBinders]⟩
    | .Error, seen', h => by
      simp only [wellScopedAux, Option.some.injEq] at h; subst h
      exact ⟨fun _ h => h, fun _ h => by simp [allBinders] at h,
        fun _ h => by simp [allBinders] at h, by simp [allBinders]⟩
    | .Force e, seen', h => by
      simp only [wellScopedAux] at h
      simp only [allBinders]
      exact wellScopedAux_spec seen fv e seen' h
    | .Delay e, seen', h => by
      simp only [wellScopedAux] at h
      simp only [allBinders]
      exact wellScopedAux_spec seen fv e seen' h
    | .Lam x body, seen', h => by
      simp only [wellScopedAux] at h
      split at h
      · cases h
      · rename_i hnot
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnot
        obtain ⟨hmono, hmem, hfresh, hpair⟩ := wellScopedAux_spec (seen.insert x) fv body seen' h
        simp only [allBinders, List.mem_cons, List.pairwise_cons]
        refine ⟨fun y hy => hmono y ((VarSet.contains_insert_elim _ _ _).mpr (.inl hy)), ?_, ?_, ?_, hpair⟩
        · intro b hb
          rcases hb with rfl | hb
          · exact hmono _ ((VarSet.contains_insert_elim _ _ _).mpr (.inr (varId_beq_self _)))
          · exact hmem b hb
        · intro b hb
          rcases hb with rfl | hb
          · exact hnot.1
          · have hf := hfresh b hb
            cases hs : seen.contains b
            · rfl
            · rw [VarSet.contains_insert_of_contains _ x _ hs] at hf; cases hf
        · intro b hb
          have hf := hfresh b hb
          exact beq_false_of_ne_true fun hxb => by
            have := (VarSet.contains_insert_elim seen x b).mpr (.inr hxb)
            rw [this] at hf; cases hf
    | .Fix x body, seen', h => by
      simp only [wellScopedAux] at h
      split at h
      · cases h
      · rename_i hnot
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnot
        obtain ⟨hmono, hmem, hfresh, hpair⟩ := wellScopedAux_spec (seen.insert x) fv body seen' h
        simp only [allBinders, List.mem_cons, List.pairwise_cons]
        refine ⟨fun y hy => hmono y ((VarSet.contains_insert_elim _ _ _).mpr (.inl hy)), ?_, ?_, ?_, hpair⟩
        · intro b hb
          rcases hb with rfl | hb
          · exact hmono _ ((VarSet.contains_insert_elim _ _ _).mpr (.inr (varId_beq_self _)))
          · exact hmem b hb
        · intro b hb
          rcases hb with rfl | hb
          · exact hnot.1
          · have hf := hfresh b hb
            cases hs : seen.contains b
            · rfl
            · rw [VarSet.contains_insert_of_contains _ x _ hs] at hf; cases hf
        · intro b hb
          have hf := hfresh b hb
          exact beq_false_of_ne_true fun hxb => by
            have := (VarSet.contains_insert_elim seen x b).mpr (.inr hxb)
            rw [this] at hf; cases hf
    | .App f a, seen', h => by
      simp only [wellScopedAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h1, h2⟩ := h
      obtain ⟨hm1, hmem1, hf1, hp1⟩ := wellScopedAux_spec seen fv f seen₁ h1
      obtain ⟨hm2, hmem2, hf2, hp2⟩ := wellScopedAux_spec seen₁ fv a seen' h2
      simp only [allBinders, List.mem_append, List.pairwise_append]
      refine ⟨fun y hy => hm2 y (hm1 y hy), ?_, ?_, hp1, hp2, fun b₁ hb₁ b₂ hb₂ => ?_⟩
      · intro b hb
        rcases hb with hb | hb
        · exact hm2 b (hmem1 b hb)
        · exact hmem2 b hb
      · intro b hb
        rcases hb with hb | hb
        · exact hf1 b hb
        · have := hf2 b hb
          cases hs : seen.contains b
          · rfl
          · rw [hm1 b hs] at this; cases this
      · exact beq_false_of_ne_true fun heq => by
          have h1' := hmem1 b₁ hb₁
          rw [varSet_contains_of_beq heq] at h1'
          have := hf2 b₂ hb₂
          rw [h1'] at this; cases this
    | .Constr _ es, seen', h => by
      simp only [wellScopedAux] at h
      simp only [allBinders]
      exact wellScopedListAux_spec seen fv es seen' h
    | .Case s alts, seen', h => by
      simp only [wellScopedAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h1, h2⟩ := h
      obtain ⟨hm1, hmem1, hf1, hp1⟩ := wellScopedAux_spec seen fv s seen₁ h1
      obtain ⟨hm2, hmem2, hf2, hp2⟩ := wellScopedListAux_spec seen₁ fv alts seen' h2
      simp only [allBinders, List.mem_append, List.pairwise_append]
      refine ⟨fun y hy => hm2 y (hm1 y hy), ?_, ?_, hp1, hp2, fun b₁ hb₁ b₂ hb₂ => ?_⟩
      · intro b hb
        rcases hb with hb | hb
        · exact hm2 b (hmem1 b hb)
        · exact hmem2 b hb
      · intro b hb
        rcases hb with hb | hb
        · exact hf1 b hb
        · have := hf2 b hb
          cases hs : seen.contains b
          · rfl
          · rw [hm1 b hs] at this; cases this
      · exact beq_false_of_ne_true fun heq => by
          have h1' := hmem1 b₁ hb₁
          rw [varSet_contains_of_beq heq] at h1'
          have := hf2 b₂ hb₂
          rw [h1'] at this; cases this
    | .Let bs body, seen', h => by
      simp only [wellScopedAux] at h
      simp only [allBinders]
      exact wellScopedLetAux_spec seen fv bs body seen' h
  termination_by e _ _ => sizeOf e

  theorem wellScopedListAux_spec (seen fv : VarSet) :
      ∀ (es : List Expr) (seen' : VarSet), wellScopedListAux seen fv es = some seen' →
        (∀ y, seen.contains y = true → seen'.contains y = true) ∧
        (∀ b ∈ allBindersList es, seen'.contains b = true) ∧
        (∀ b ∈ allBindersList es, seen.contains b = false) ∧
        (allBindersList es).Pairwise (fun a b => (a == b) = false)
    | [], seen', h => by
      simp only [wellScopedListAux, Option.some.injEq] at h; subst h
      exact ⟨fun _ h => h, fun _ h => by simp [allBindersList] at h,
        fun _ h => by simp [allBindersList] at h, by simp [allBindersList]⟩
    | e :: es, seen', h => by
      simp only [wellScopedListAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h1, h2⟩ := h
      obtain ⟨hm1, hmem1, hf1, hp1⟩ := wellScopedAux_spec seen fv e seen₁ h1
      obtain ⟨hm2, hmem2, hf2, hp2⟩ := wellScopedListAux_spec seen₁ fv es seen' h2
      simp only [allBindersList, List.mem_append, List.pairwise_append]
      refine ⟨fun y hy => hm2 y (hm1 y hy), ?_, ?_, hp1, hp2, fun b₁ hb₁ b₂ hb₂ => ?_⟩
      · intro b hb
        rcases hb with hb | hb
        · exact hm2 b (hmem1 b hb)
        · exact hmem2 b hb
      · intro b hb
        rcases hb with hb | hb
        · exact hf1 b hb
        · have := hf2 b hb
          cases hs : seen.contains b
          · rfl
          · rw [hm1 b hs] at this; cases this
      · exact beq_false_of_ne_true fun heq => by
          have h1' := hmem1 b₁ hb₁
          rw [varSet_contains_of_beq heq] at h1'
          have := hf2 b₂ hb₂
          rw [h1'] at this; cases this
  termination_by es _ _ => sizeOf es

  theorem wellScopedLetAux_spec (seen fv : VarSet) :
      ∀ (bs : List Binding) (body : Expr) (seen' : VarSet),
        wellScopedLetAux seen fv bs body = some seen' →
        (∀ y, seen.contains y = true → seen'.contains y = true) ∧
        (∀ b ∈ allBindersBinds bs ++ allBinders body, seen'.contains b = true) ∧
        (∀ b ∈ allBindersBinds bs ++ allBinders body, seen.contains b = false) ∧
        (allBindersBinds bs ++ allBinders body).Pairwise (fun a b => (a == b) = false)
    | [], body, seen', h => by
      simp only [wellScopedLetAux] at h
      simpa [allBindersBinds] using wellScopedAux_spec seen fv body seen' h
    | (x, rhs, _) :: rest, body, seen', h => by
      simp only [wellScopedLetAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h1, h2⟩ := h
      split at h2
      · cases h2
      · rename_i hnot
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnot
        obtain ⟨hm1, hmem1, hf1, hp1⟩ := wellScopedAux_spec seen fv rhs seen₁ h1
        obtain ⟨hm2, hmem2, hf2, hp2⟩ := wellScopedLetAux_spec (seen₁.insert x) fv rest body seen' h2
        have hm2' : ∀ y, seen₁.contains y = true → seen'.contains y = true := fun y hy =>
          hm2 y ((VarSet.contains_insert_elim _ _ _).mpr (.inl hy))
        simp only [allBindersBinds, List.append_assoc, List.cons_append, List.mem_append,
          List.mem_cons, List.pairwise_append, List.pairwise_cons]
        refine ⟨fun y hy => hm2' y (hm1 y hy), ?_, ?_, hp1, ⟨fun b hb => ?_, List.pairwise_append.mp hp2⟩, fun b₁ hb₁ b₂ hb₂ => ?_⟩
        · intro b hb
          rcases hb with hb | hb
          · exact hm2' b (hmem1 b hb)
          · rcases hb with rfl | hb
            · exact hm2 _ ((VarSet.contains_insert_elim _ _ _).mpr (.inr (varId_beq_self _)))
            · exact hmem2 b (List.mem_append.mpr hb)
        · intro b hb
          rcases hb with hb | hb
          · exact hf1 b hb
          · rcases hb with rfl | hb
            · cases hs : seen.contains b
              · rfl
              · rw [hm1 b hs] at hnot; cases hnot.1
            · have := hf2 b (List.mem_append.mpr hb)
              cases hs : seen.contains b
              · rfl
              · rw [VarSet.contains_insert_of_contains _ x _ (hm1 b hs)] at this; cases this
        · have := hf2 b (List.mem_append.mpr hb)
          exact beq_false_of_ne_true fun hxb => by
            have hins := (VarSet.contains_insert_elim seen₁ x b).mpr (.inr hxb)
            rw [hins] at this; cases this
        · exact beq_false_of_ne_true fun heq => by
            have h1' := hmem1 b₁ hb₁
            rw [varSet_contains_of_beq heq] at h1'
            rcases hb₂ with rfl | hb₂
            · rw [h1'] at hnot; cases hnot.1
            · have := hf2 b₂ (List.mem_append.mpr hb₂)
              rw [VarSet.contains_insert_of_contains _ x _ h1'] at this; cases this
  termination_by bs body _ _ => sizeOf bs + sizeOf body
end

omit sv in
private theorem allBinders_distinct_of_wellScoped {e : Expr} (h : wellScoped e = true) :
    (allBinders e).Pairwise (fun a b => (a == b) = false) := by
  simp only [wellScoped] at h
  cases hw : wellScopedAux VarSet.empty (freeVars e) e with
  | none => rw [hw] at h; cases h
  | some seen' => exact (wellScopedAux_spec VarSet.empty (freeVars e) e seen' hw).2.2.2

/-! ## Bubbling and partitioning `FactRel` for `Lam` and `Fix` -/

/-- Enter a single `Let` binding without modifying `Γ`. -/
theorem let_single_noFact {G : VarId → Prop} {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {x : VarId} {r b b' : Expr} {er : Bool}
    (hGx : G x) (hb : FactRel G P Γ b b') :
    FactRel G P Γ (.Let [(x, r, er)] b) (.Let [(x, r, er)] b') := by
  intro env t hG hd hfresh hk hs hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hx
  obtain ⟨tb', htb', hrb⟩ := hb (x :: env) tb (allG_cons hGx hG) hd' hfb hk' hs' htb
  refine ⟨.Apply (.Lam 0 tb') tr, by rw [lowerTotalExpr_let_single, htr, htb']; rfl, ?_⟩
  exact factRefines_let 0 0 (MIR.lowerTotalExpr_closedAt htr)
    (fun ρ v hF _ => FactsHold.extend v hF hnone) (by simpa using hrb)

/-- Bubble `(v, p, er)` past `pfx` inside a `Let`, keeping `Γ` unchanged. -/
theorem bubble_one_factRel {Γ : List (VarId × Expr)}
    {v : VarId} {p : Expr} {er : Bool} {rest : List Binding} {B : Expr}
    (hp : richTotal 64 Γ p = true) :
    ∀ (pfx : List Binding),
      (∀ s ∈ pfx, (freeVars p).contains s.1 = false ∧
        (freeVars s.2.1).contains v = false ∧ (v == s.1) = false) →
      (allBinders (.Let (pfx ++ (v, p, er) :: rest) B)).Pairwise (fun a b => (a == b) = false) →
      FactRel (fun _ => True) PF Γ (.Let (pfx ++ (v, p, er) :: rest) B)
        (.Let ((v, p, er) :: pfx ++ rest) B)
  | [], _, _ => FactRel.refl _ _ _ _
  | (s, e, er₁) :: pfx, hs, hdist => by
    obtain ⟨hps, hev, hvs⟩ := hs _ (.head _)
    have hdist_tail : (allBinders (.Let (pfx ++ (v, p, er) :: rest) B)).Pairwise
        (fun a b => (a == b) = false) := by
      simp only [allBinders, allBindersBinds, List.append_assoc, List.cons_append] at hdist ⊢
      exact (pairwise_append_right hdist).tail
    have ih := bubble_one_factRel hp pfx (fun q hq => hs q (.tail _ hq)) hdist_tail
    have h1 : FactRel (fun _ => True) PF Γ (.Let ((s, e, er₁) :: pfx ++ (v, p, er) :: rest) B)
        (.Let ((s, e, er₁) :: (v, p, er) :: pfx ++ rest) B) := by
      refine ((let_single_noFact (G := fun _ => True) (er := er₁) (r := e) trivial ih).congr_left
        (fun env => lowerTotalExpr_let_cons env _ _ _)
        (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
        (fun env => lowerTotalExpr_let_cons env _ _ _)
    have h2 : FactRel (fun _ => True) PF Γ (.Let ((s, e, er₁) :: (v, p, er) :: pfx ++ rest) B)
        (.Let ((v, p, er) :: (s, e, er₁) :: pfx ++ rest) B) :=
      letSwap_factRel hp hps hev hvs
    refine h1.trans h2 fun env _ hf => ?_
    have hperm : List.Perm
        (allBinders (.Let ((s, e, er₁) :: pfx ++ (v, p, er) :: rest) B))
        (allBinders (.Let ((s, e, er₁) :: (v, p, er) :: pfx ++ rest) B)) := by
      simp only [allBinders, allBindersBinds_append, allBindersBinds, List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.cons _ (by
        have hmid := perm_insert_mid (allBindersBinds pfx) (allBinders p ++ [v])
          (allBindersBinds rest ++ allBinders B)
        simpa [List.append_assoc, List.cons_append] using hmid))
    exact freshIn_of_perm hperm hdist hf

/-- Invariant linking `stays`, `blocked`, and the accumulated staying prefix `prefixBinds`. -/
def PrefixInv (stays : List VarId) (blocked : VarSet) (prefixBinds : List Binding) : Prop :=
  ∀ b ∈ prefixBinds, b.1 ∈ stays ∧ blocked.contains b.1 = true ∧
    ∀ y, (freeVars b.2.1).contains y = true → blocked.contains y = true

omit sv in
private theorem prefixInv_nil : PrefixInv [] VarSet.empty [] := by
  intro b hb; cases hb

omit sv in
private theorem prefixInv_snoc {stays : List VarId} {blocked : VarSet} {prefixBinds : List Binding}
    (hinv : PrefixInv stays blocked prefixBinds) (v : VarId) (rhs : Expr) (er : Bool) :
    PrefixInv (v :: stays) ((blocked.union (freeVars rhs)).insert v) (prefixBinds ++ [(v, rhs, er)]) := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨h1, h2, h3⟩ := hinv b hb
    refine ⟨.tail _ h1,
      VarSet.contains_insert_of_contains _ v _ (VarSet.contains_union_left _ _ _ h2),
      fun y hy => VarSet.contains_insert_of_contains _ v _ (VarSet.contains_union_left _ _ _ (h3 y hy))⟩
  · simp only [List.mem_singleton] at hb; subst hb
    refine ⟨.head _, (VarSet.contains_insert_elim _ _ _).mpr (.inr (varId_beq_self v)),
      fun y hy => VarSet.contains_insert_of_contains _ v _ (VarSet.contains_union_right _ _ _ hy)⟩

omit sv in
private theorem floatsLoopInvariant_spec {binders stays : List VarId} {blocked : VarSet}
    {floatΓ : List (VarId × Expr)} {v : VarId} {rhs : Expr}
    (h : floatsLoopInvariant binders stays blocked floatΓ v rhs = true) :
    richTotal 64 floatΓ rhs = true ∧
    (∀ y ∈ binders, (freeVars rhs).contains y = false) ∧
    (∀ y ∈ stays, (freeVars rhs).contains y = false) ∧
    (∀ y ∈ binders, (v == y) = false) ∧
    blocked.contains v = false := by
  simp only [floatsLoopInvariant, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hrich⟩, _⟩, hbind⟩, hstays⟩, hvb⟩, hblk⟩ := h
  exact ⟨hrich, fun y hy => by simpa using hbind y hy,
    fun y hy => by simpa using hstays y hy,
    fun y hy => varId_beq_false_symm (by simpa using hvb y hy), hblk⟩

omit sv in
private theorem perm_let_prefix_cons (pfx : List Binding) (b : Binding) (rest : List Binding) :
    List.Perm (allBindersBinds (pfx ++ b :: rest))
      (allBindersBinds (b :: pfx ++ rest)) := by
  obtain ⟨v, p, er⟩ := b
  simp only [allBindersBinds_append, allBindersBinds]
  have hmid := perm_insert_mid (allBindersBinds pfx) (allBinders p ++ [v]) (allBindersBinds rest)
  simpa [List.append_assoc, List.cons_append] using hmid

omit sv in
private theorem perm_lam_float_head (x : VarId) (b : Binding) (rest : List Binding) (inner : Expr) :
    List.Perm (allBinders (.Lam x (.Let (b :: rest) inner)))
      (allBinders (.Let [b] (.Lam x (.Let rest inner)))) := by
  obtain ⟨v, p, er⟩ := b
  simp only [allBinders, allBindersBinds]
  have hmid := perm_insert_mid [x] (allBinders p ++ [v]) (allBindersBinds rest ++ allBinders inner)
  simpa [List.singleton_append, List.append_assoc, List.cons_append] using hmid

omit sv in
private theorem perm_fix_float_head (f x : VarId) (b : Binding) (rest : List Binding) (inner : Expr) :
    List.Perm (allBinders (.Fix f (.Lam x (.Let (b :: rest) inner))))
      (allBinders (.Let [b] (.Fix f (.Lam x (.Let rest inner))))) := by
  obtain ⟨v, p, er⟩ := b
  simp only [allBinders, allBindersBinds]
  have hmid := perm_insert_mid [f, x] (allBinders p ++ [v]) (allBindersBinds rest ++ allBinders inner)
  simpa [List.cons_append, List.nil_append, List.append_assoc] using hmid

theorem partitionLoopFrom_lam_factRel (x : VarId) (innerBody : Expr) :
    ∀ (binds pfx : List Binding) (stays : List VarId) (blocked : VarSet)
      (floatΓ : List (VarId × Expr)),
      PrefixInv stays blocked pfx →
      (allBinders (.Lam x (.Let (pfx ++ binds) innerBody))).Pairwise
        (fun a b => (a == b) = false) →
      FactRel (fun _ => True) PF floatΓ
        (.Lam x (.Let (pfx ++ binds) innerBody))
        (wrapLet (partitionLoopFrom [x] stays blocked floatΓ binds).1
          (.Lam x (wrapLet (pfx ++ (partitionLoopFrom [x] stays blocked floatΓ binds).2) innerBody)))
  | [], pfx, stays, blocked, floatΓ, _, _ => by
    simp only [partitionLoopFrom, List.append_nil]
    exact FactRel.of_lowerEq fun env => by
      rw [lowerTotalExpr_wrapLet, lowerTotalExpr_let_nil, lowerTotalExpr_lam,
        lowerTotalExpr_lam, lowerTotalExpr_wrapLet]
  | (v, rhs, er) :: rest, pfx, stays, blocked, floatΓ, hinv, hdist => by
    by_cases hf : floatsLoopInvariant [x] stays blocked floatΓ v rhs = true
    · simp only [partitionLoopFrom, hf, ↓reduceIte]
      obtain ⟨hrich, hbind, hstays, hvb, hblk⟩ := floatsLoopInvariant_spec hf
      have hxs : ∀ s ∈ pfx, (freeVars rhs).contains s.1 = false ∧
          (freeVars s.2.1).contains v = false ∧ (v == s.1) = false := by
        intro s hs
        obtain ⟨hs1, hs2, hs3⟩ := hinv s hs
        refine ⟨hstays s.1 hs1, ?_, ?_⟩
        · cases hc : (freeVars s.2.1).contains v
          · rfl
          · rw [hs3 v hc] at hblk; cases hblk
        · exact beq_false_of_ne_true fun hvs => by
            have := varSet_contains_of_beq (s := blocked) hvs
            rw [hblk, hs2] at this; cases this
      have hdist_let : (allBinders (.Let (pfx ++ (v, rhs, er) :: rest) innerBody)).Pairwise
          (fun a b => (a == b) = false) := by
        simp only [allBinders, List.pairwise_cons] at hdist ⊢; exact hdist.2
      have h1 : FactRel (fun _ => True) PF floatΓ
          (.Lam x (.Let (pfx ++ (v, rhs, er) :: rest) innerBody))
          (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody)) :=
        FactRel.lam trivial (bubble_one_factRel hrich pfx hxs hdist_let)
      have hperm1 : List.Perm
          (allBinders (.Lam x (.Let (pfx ++ (v, rhs, er) :: rest) innerBody)))
          (allBinders (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody))) := by
        simp only [allBinders]
        exact List.Perm.cons x (List.Perm.append_right _ (perm_let_prefix_cons pfx (v, rhs, er) rest))
      have h2 : FactRel (fun _ => True) PF floatΓ
          (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody))
          (.Let [(v, rhs, er)] (.Lam x (.Let (pfx ++ rest) innerBody))) :=
        floatLam_factRel hrich (hbind x (.head _)) (hvb x (.head _))
      have hperm2 : List.Perm
          (allBinders (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody)))
          (allBinders (.Let [(v, rhs, er)] (.Lam x (.Let (pfx ++ rest) innerBody)))) :=
        perm_lam_float_head x (v, rhs, er) (pfx ++ rest) innerBody
      have hdist_rest : (allBinders (.Lam x (.Let (pfx ++ rest) innerBody))).Pairwise
          (fun a b => (a == b) = false) := by
        have hdist' := pairwise_ne_of_perm (hperm1.trans hperm2) hdist
        simp only [allBinders, allBindersBinds, List.append_assoc, List.cons_append,
          List.nil_append] at hdist' ⊢
        exact (pairwise_append_right hdist').tail
      have ih := partitionLoopFrom_lam_factRel x innerBody rest pfx stays blocked
        ((v, rhs) :: floatΓ) hinv hdist_rest
      have h3 : FactRel (fun _ => True) PF floatΓ
          (.Let [(v, rhs, er)] (.Lam x (.Let (pfx ++ rest) innerBody)))
          (.Let [(v, rhs, er)]
            (wrapLet (partitionLoopFrom [x] stays blocked ((v, rhs) :: floatΓ) rest).1
              (.Lam x (wrapLet (pfx ++ (partitionLoopFrom [x] stays blocked ((v, rhs) :: floatΓ) rest).2) innerBody)))) :=
        FactRel.let_single rhs trivial (.inl rfl) (FactRel.refl _ _ _ _) ih
          fun _ _ _ _ _ hfr hp => ⟨hp, hfr⟩
      refine ((h1.trans h2 (fun env _ hfr => freshIn_of_perm hperm1 hdist hfr)).trans h3
        (fun env _ hfr => freshIn_of_perm (hperm1.trans hperm2) hdist hfr)).congr_right ?_
      intro env
      exact (lowerTotalExpr_let_wrapLet_cons env (v, rhs, er) _ _).symm
    · simp only [partitionLoopFrom, hf, Bool.false_eq_true, ↓reduceIte]
      have heq : pfx ++ (v, rhs, er) :: rest = (pfx ++ [(v, rhs, er)]) ++ rest := by
        simp [List.append_assoc]
      have ih := partitionLoopFrom_lam_factRel x innerBody rest (pfx ++ [(v, rhs, er)])
        (v :: stays) ((blocked.union (freeVars rhs)).insert v) floatΓ
        (prefixInv_snoc hinv v rhs er) (by rwa [← heq])
      rw [← heq] at ih
      simpa [List.append_assoc] using ih

theorem partitionLoopFrom_fix_factRel (f x : VarId) (innerBody : Expr) :
    ∀ (binds pfx : List Binding) (stays : List VarId) (blocked : VarSet)
      (floatΓ : List (VarId × Expr)),
      PrefixInv stays blocked pfx →
      (allBinders (.Fix f (.Lam x (.Let (pfx ++ binds) innerBody)))).Pairwise
        (fun a b => (a == b) = false) →
      FactRel (fun _ => True) PF floatΓ
        (.Fix f (.Lam x (.Let (pfx ++ binds) innerBody)))
        (wrapLet (partitionLoopFrom [f, x] stays blocked floatΓ binds).1
          (.Fix f (.Lam x (wrapLet (pfx ++ (partitionLoopFrom [f, x] stays blocked floatΓ binds).2) innerBody))))
  | [], pfx, stays, blocked, floatΓ, _, _ => by
    simp only [partitionLoopFrom, List.append_nil]
    exact FactRel.of_lowerEq fun env => by
      rw [lowerTotalExpr_wrapLet, lowerTotalExpr_let_nil]
      exact lowerTotalExpr_fix_lam_congr (fun env' => lowerTotalExpr_wrapLet pfx innerBody env')
  | (v, rhs, er) :: rest, pfx, stays, blocked, floatΓ, hinv, hdist => by
    by_cases hf : floatsLoopInvariant [f, x] stays blocked floatΓ v rhs = true
    · simp only [partitionLoopFrom, hf, ↓reduceIte]
      obtain ⟨hrich, hbind, hstays, hvb, hblk⟩ := floatsLoopInvariant_spec hf
      have hxs : ∀ s ∈ pfx, (freeVars rhs).contains s.1 = false ∧
          (freeVars s.2.1).contains v = false ∧ (v == s.1) = false := by
        intro s hs
        obtain ⟨hs1, hs2, hs3⟩ := hinv s hs
        refine ⟨hstays s.1 hs1, ?_, ?_⟩
        · cases hc : (freeVars s.2.1).contains v
          · rfl
          · rw [hs3 v hc] at hblk; cases hblk
        · exact beq_false_of_ne_true fun hvs => by
            have := varSet_contains_of_beq (s := blocked) hvs
            rw [hblk, hs2] at this; cases this
      have hdist_let : (allBinders (.Let (pfx ++ (v, rhs, er) :: rest) innerBody)).Pairwise
          (fun a b => (a == b) = false) := by
        simp only [allBinders, List.pairwise_cons] at hdist ⊢; exact hdist.2.2
      have h1 : FactRel (fun _ => True) PF floatΓ
          (.Fix f (.Lam x (.Let (pfx ++ (v, rhs, er) :: rest) innerBody)))
          (.Fix f (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody))) :=
        FactRel.fix_lam trivial trivial (fun _ _ => trivial)
          (bubble_one_factRel hrich pfx hxs hdist_let)
      have hperm1 : List.Perm
          (allBinders (.Fix f (.Lam x (.Let (pfx ++ (v, rhs, er) :: rest) innerBody))))
          (allBinders (.Fix f (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody)))) := by
        simp only [allBinders]
        exact List.Perm.cons f (List.Perm.cons x
          (List.Perm.append_right _ (perm_let_prefix_cons pfx (v, rhs, er) rest)))
      have h2 : FactRel (fun _ => True) PF floatΓ
          (.Fix f (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody)))
          (.Let [(v, rhs, er)] (.Fix f (.Lam x (.Let (pfx ++ rest) innerBody)))) :=
        floatFix_factRel hrich (hbind f (.head _)) (hbind x (.tail _ (.head _)))
          (hvb f (.head _)) (hvb x (.tail _ (.head _)))
      have hperm2 : List.Perm
          (allBinders (.Fix f (.Lam x (.Let ((v, rhs, er) :: pfx ++ rest) innerBody))))
          (allBinders (.Let [(v, rhs, er)] (.Fix f (.Lam x (.Let (pfx ++ rest) innerBody))))) :=
        perm_fix_float_head f x (v, rhs, er) (pfx ++ rest) innerBody
      have hdist_rest : (allBinders (.Fix f (.Lam x (.Let (pfx ++ rest) innerBody)))).Pairwise
          (fun a b => (a == b) = false) := by
        have hdist' := pairwise_ne_of_perm (hperm1.trans hperm2) hdist
        simp only [allBinders, allBindersBinds, List.append_assoc, List.cons_append,
          List.nil_append] at hdist' ⊢
        exact (pairwise_append_right hdist').tail
      have ih := partitionLoopFrom_fix_factRel f x innerBody rest pfx stays blocked
        ((v, rhs) :: floatΓ) hinv hdist_rest
      have h3 : FactRel (fun _ => True) PF floatΓ
          (.Let [(v, rhs, er)] (.Fix f (.Lam x (.Let (pfx ++ rest) innerBody))))
          (.Let [(v, rhs, er)]
            (wrapLet (partitionLoopFrom [f, x] stays blocked ((v, rhs) :: floatΓ) rest).1
              (.Fix f (.Lam x (wrapLet (pfx ++ (partitionLoopFrom [f, x] stays blocked ((v, rhs) :: floatΓ) rest).2) innerBody))))) :=
        FactRel.let_single rhs trivial (.inl rfl) (FactRel.refl _ _ _ _) ih
          fun _ _ _ _ _ hfr hp => ⟨hp, hfr⟩
      refine ((h1.trans h2 (fun env _ hfr => freshIn_of_perm hperm1 hdist hfr)).trans h3
        (fun env _ hfr => freshIn_of_perm (hperm1.trans hperm2) hdist hfr)).congr_right ?_
      intro env
      exact (lowerTotalExpr_let_wrapLet_cons env (v, rhs, er) _ _).symm
    · simp only [partitionLoopFrom, hf, Bool.false_eq_true, ↓reduceIte]
      have heq : pfx ++ (v, rhs, er) :: rest = (pfx ++ [(v, rhs, er)]) ++ rest := by
        simp [List.append_assoc]
      have ih := partitionLoopFrom_fix_factRel f x innerBody rest (pfx ++ [(v, rhs, er)])
        (v :: stays) ((blocked.union (freeVars rhs)).insert v) floatΓ
        (prefixInv_snoc hinv v rhs er) (by rwa [← heq])
      rw [← heq] at ih
      simpa [List.append_assoc] using ih
where
  lowerTotalExpr_fix_lam_congr {env : List VarId} {f x : VarId} {M₁ M₂ : Expr}
      (h : ∀ env', lowerTotalExpr env' M₁ = lowerTotalExpr env' M₂) :
      lowerTotalExpr env (.Fix f (.Lam x M₁)) = lowerTotalExpr env (.Fix f (.Lam x M₂)) := by
    let s : VarId := ⟨max (maxUidExpr (expandFix M₁)) (maxUidExpr (expandFix M₂)) + 1, .gen, "s"⟩
    have hs₁ : maxUidExpr (expandFix M₁) < s.uid := by simp only [s]; omega
    have hs₂ : maxUidExpr (expandFix M₂) < s.uid := by simp only [s]; omega
    rw [lowerTotalExpr_fix_lam env f x M₁ s hs₁, lowerTotalExpr_fix_lam env f x M₂ s hs₂]
    change Option.map fixLamWrapUplc (lowerTotalExpr (x :: f :: s :: env) M₁) =
        Option.map fixLamWrapUplc (lowerTotalExpr (x :: f :: s :: env) M₂)
    rw [h (x :: f :: s :: env)]

theorem tryHoistLoopInvariants_lam_factRel (x : VarId) (outerΓ : List (VarId × Expr)) (body : Expr)
    (hdist : (allBinders (.Lam x body)).Pairwise (fun a b => (a == b) = false)) :
    FactRel (fun _ => True) PF outerΓ (.Lam x body)
      (tryHoistLoopInvariants [x] outerΓ (.Lam x) body) := by
  unfold tryHoistLoopInvariants
  split
  · rename_i binds innerBody
    dsimp only
    split
    · exact FactRel.refl _ _ _ _
    · exact partitionLoopFrom_lam_factRel x innerBody binds [] [] VarSet.empty outerΓ
        prefixInv_nil hdist
  · exact FactRel.refl _ _ _ _

theorem tryHoistLoopInvariants_fix_factRel (f p : VarId) (outerΓ : List (VarId × Expr)) (body : Expr)
    (hdist : (allBinders (.Fix f (.Lam p body))).Pairwise (fun a b => (a == b) = false)) :
    FactRel (fun _ => True) PF outerΓ (.Fix f (.Lam p body))
      (tryHoistLoopInvariants [f, p] outerΓ (fun inner => .Fix f (.Lam p inner)) body) := by
  unfold tryHoistLoopInvariants
  split
  · rename_i binds innerBody
    dsimp only
    split
    · exact FactRel.refl _ _ _ _
    · exact partitionLoopFrom_fix_factRel f p innerBody binds [] [] VarSet.empty outerΓ
        prefixInv_nil hdist
  · exact FactRel.refl _ _ _ _

/-! ## Walk soundness -/

omit sv in
private theorem listRel_attach_map {α : Type} {R : α → α → Prop} (xs : List α) (f : α → α)
    (h : ∀ x ∈ xs, R x (f x)) :
    ListRel R xs (xs.attach.map fun ⟨x, _⟩ => f x) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact ⟨h x (.head _), by simpa [Function.comp_def] using ih fun y hy => h y (.tail _ hy)⟩

omit sv in
private theorem allBindersList_mem_pairwise {es : List Expr}
    (hp : (allBindersList es).Pairwise (fun a b => (a == b) = false)) :
    ∀ e ∈ es, (allBinders e).Pairwise (fun a b => (a == b) = false) := by
  induction es with
  | nil => intro e he; cases he
  | cons x xs ih =>
    intro e he
    simp only [allBindersList] at hp
    rcases List.mem_cons.mp he with rfl | he
    · exact pairwise_append_left hp
    · exact ih (pairwise_append_right hp) e he

mutual
  theorem hoistLoopInvariantsBindings_factRel (body : Expr)
      (hb : ∀ Γ : List (VarId × Expr),
        (allBinders body).Pairwise (fun a b => (a == b) = false) →
        FactRel (fun _ => True) PF Γ body (hoistLoopInvariantsWalk Γ body)) :
      ∀ (bindings : List Binding),
        (allBindersBinds bindings ++ allBinders body).Pairwise (fun a b => (a == b) = false) →
        (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
          (allBinders b.2.1).Pairwise (fun a b => (a == b) = false) →
          FactRel (fun _ => True) PF Γ b.2.1 (hoistLoopInvariantsWalk Γ b.2.1)) →
        ∀ Γ : List (VarId × Expr),
          FactRel (fun _ => True) PF Γ (.Let bindings body)
            (.Let (hoistLoopInvariantsBindings Γ bindings).1
              (hoistLoopInvariantsWalk (hoistLoopInvariantsBindings Γ bindings).2 body))
    | [], hdist, _, Γ => by
      rw [hoistLoopInvariantsBindings]
      simp only [allBindersBinds, List.nil_append] at hdist
      exact ((hb Γ hdist).congr_left (fun env => lowerTotalExpr_let_nil env body)
        (fun avoid => freshIn_let_nil avoid body)).congr_right
        (fun env => lowerTotalExpr_let_nil env _)
    | (x, rhs, er) :: rest, hdist, hr, Γ => by
      rw [hoistLoopInvariantsBindings]
      dsimp only
      simp only [allBindersBinds, List.append_assoc, List.cons_append] at hdist
      have hdist_rhs : (allBinders rhs).Pairwise (fun a b => (a == b) = false) :=
        pairwise_append_left hdist
      have hdist_rest : (allBindersBinds rest ++ allBinders body).Pairwise
          (fun a b => (a == b) = false) :=
        (pairwise_append_right hdist).tail
      let rhs' := hoistLoopInvariantsWalk Γ rhs
      have ih := hoistLoopInvariantsBindings_factRel body hb rest hdist_rest
        (fun b hb' => hr b (.tail _ hb')) ((x, rhs') :: Γ)
      refine ((FactRel.let_single (er := er) rhs' trivial (.inr rfl)
        (hr _ (.head _) Γ hdist_rhs) ih
        (fun env ρ v _ _ hfr hp => ⟨hp, ?_⟩)).congr_left
          (fun env => lowerTotalExpr_let_cons env _ _ _)
          (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right ?_
      · exact freshIn_of_perm (hoistLoopInvariantsWalk_perm rhs Γ).symm hdist_rhs hfr
      · intro env
        dsimp only [rhs']
        exact lowerTotalExpr_let_cons env _ _ _

  theorem hoistLoopInvariantsWalk_factRel :
      ∀ (e : Expr) (Γ : List (VarId × Expr)),
        (allBinders e).Pairwise (fun a b => (a == b) = false) →
        FactRel (fun _ => True) PF Γ e (hoistLoopInvariantsWalk Γ e)
    | .Let bindings body, Γ, hdist => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders] at hdist
      have hbinds := hoistLoopInvariantsBindings_factRel body
        (fun Γ' hb => hoistLoopInvariantsWalk_factRel body Γ' hb)
        bindings hdist
        (fun b hb Γ' hr =>
          have := exprSizeBinds_mem_lt hb
          hoistLoopInvariantsWalk_factRel b.2.1 Γ' hr) Γ
      exact hbinds.congr_right fun env => by
        rw [← lowerTotalExpr_let_flatten_body (hoistLoopInvariantsBindings Γ bindings).1
          (flattenLets [] _).1 (flattenLets [] _).2 env,
          lowerTotalExpr_let_congr (fun env' =>
            (lowerTotalExpr_flattenLets env' [] _).trans (lowerTotalExpr_let_nil env' _))]
    | .Lam x body, Γ, hdist => by
      intro env t hG hd hfresh hk hs hlow
      rw [hoistLoopInvariantsWalk]
      have hf' := hfresh
      simp only [freshIn, Bool.and_eq_true] at hf'
      rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hf'.1)]
      have hdist_body : (allBinders body).Pairwise (fun a b => (a == b) = false) := by
        simp only [allBinders, List.pairwise_cons] at hdist; exact hdist.2
      have hstep1 := (hoistLoopInvariantsWalk_factRel body Γ hdist_body).lam (x := x) trivial
      have hperm : List.Perm (allBinders (.Lam x body))
          (allBinders (.Lam x (hoistLoopInvariantsWalk Γ body))) := by
        simp only [allBinders]
        exact List.Perm.cons x (hoistLoopInvariantsWalk_perm body Γ).symm
      have hdist_mid := pairwise_ne_of_perm hperm hdist
      have hstep2 := tryHoistLoopInvariants_lam_factRel x Γ (hoistLoopInvariantsWalk Γ body) hdist_mid
      exact (hstep1.trans hstep2 fun avoid _ hfr => freshIn_of_perm hperm hdist hfr)
        env t hG hd hfresh hk hs hlow
    | .Fix f body, Γ, hdist => by
      intro env t hG hd hfresh hk hs hlow
      cases body with
      | Lam p inner =>
        rw [hoistLoopInvariantsWalk]
        have hf' := hfresh
        simp only [freshIn, Bool.and_eq_true] at hf'
        have hf_none := find?_none_of_unbound hk hf'.1
        have hp_env : (envLookupT env p).isNone = true := by
          have hfp := hf'.2.1
          rw [envLookupT_cons] at hfp
          split at hfp
          · cases hfp
          · simpa using hfp
        have hp_none := find?_none_of_unbound hk hp_env
        rw [envCleared_eq_of_find?_none hf_none, envCleared_eq_of_find?_none hp_none]
        have hdist_inner : (allBinders inner).Pairwise (fun a b => (a == b) = false) := by
          simp only [allBinders, List.pairwise_cons] at hdist; exact hdist.2.2
        have hstep1 := (hoistLoopInvariantsWalk_factRel inner Γ hdist_inner).fix_lam (f := f) (x := p)
          trivial trivial (fun _ _ => trivial)
        have hperm : List.Perm (allBinders (.Fix f (.Lam p inner)))
            (allBinders (.Fix f (.Lam p (hoistLoopInvariantsWalk Γ inner)))) := by
          simp only [allBinders]
          exact List.Perm.cons f (List.Perm.cons p (hoistLoopInvariantsWalk_perm inner Γ).symm)
        have hdist_mid := pairwise_ne_of_perm hperm hdist
        have hstep2 := tryHoistLoopInvariants_fix_factRel f p Γ (hoistLoopInvariantsWalk Γ inner) hdist_mid
        exact (hstep1.trans hstep2 fun avoid _ hfr => freshIn_of_perm hperm hdist hfr)
          env t hG hd hfresh hk hs hlow
      | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ, hdist => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders] at hdist
      exact (hoistLoopInvariantsWalk_factRel f Γ (pairwise_append_left hdist)).app
        (hoistLoopInvariantsWalk_factRel a Γ (pairwise_append_right hdist))
    | .Force b, Γ, hdist => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders] at hdist
      exact (hoistLoopInvariantsWalk_factRel b Γ hdist).force
    | .Delay b, Γ, hdist => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders] at hdist
      exact (hoistLoopInvariantsWalk_factRel b Γ hdist).delay
    | .Constr tag fields, Γ, hdist => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders] at hdist
      exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
        have := exprSize_lt_of_mem hc
        hoistLoopInvariantsWalk_factRel c Γ (allBindersList_mem_pairwise hdist c hc))
    | .Case scrut alts, Γ, hdist => by
      rw [hoistLoopInvariantsWalk]
      simp only [allBinders] at hdist
      exact FactRel.case
        (hoistLoopInvariantsWalk_factRel scrut Γ (pairwise_append_left hdist))
        (listRel_attach_map alts _ fun a ha =>
          have := exprSize_lt_of_mem ha
          hoistLoopInvariantsWalk_factRel a Γ (allBindersList_mem_pairwise (pairwise_append_right hdist) a ha))
    | .Var _, _, _ => by rw [hoistLoopInvariantsWalk]; exact FactRel.refl _ _ _ _
    | .Lit _, _, _ => by rw [hoistLoopInvariantsWalk]; exact FactRel.refl _ _ _ _
    | .Builtin _, _, _ => by rw [hoistLoopInvariantsWalk]; exact FactRel.refl _ _ _ _
    | .Error, _, _ => by rw [hoistLoopInvariantsWalk]; exact FactRel.refl _ _ _ _
  termination_by e _ _ => exprSize e
  decreasing_by
    all_goals first
      | (subst_vars; simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (subst_vars; have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
      | (subst_vars; have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)
end

end Moist.Verified.ShapeFacts.LoopInvariantHoist

namespace Moist.Verified.LoopInvariantHoist

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.LoopInvariantHoist

/-- Pass W2-M19 (`hoistLoopInvariants`) contextually refines its input under
    every `SemVariant` (`.C` and `.E`). -/
theorem hoistLoopInvariants_refines (e : Expr) :
    MIRCtxRefines e (hoistLoopInvariants e) := by
  unfold hoistLoopInvariants
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (hoistLoopInvariantsWalk_factRel (uniqueOptimizationBinders e) []
        (allBinders_distinct_of_wellScoped hws))
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.LoopInvariantHoist
