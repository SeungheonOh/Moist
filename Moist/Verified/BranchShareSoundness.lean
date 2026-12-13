import Moist.MIR.Optimize.Advanced.BranchShare
import Moist.Verified.MIR
import Moist.Verified.MIR.Congruence
import Moist.Verified.MIR.Hoist
import Moist.Verified.MIR.AlphaEqBool
import Moist.Verified.HygieneSoundness
import Moist.Verified.FloatOut.Semantic
import Moist.Verified.FixLowering
import Moist.Verified.StepWellFormed
import Moist.Verified.AdvancedRefinement

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of identical pure-value `Case` alternative sharing

Proves `shareCaseBranches_refines : MIRCtxRefines e (shareCaseBranches e)` for
every `SemVariant`.

At each `.Case scrut alts`, sharing a repeated pure-value alternative `rep`
(`.Lam`, `.Delay`, or `.Fix _ (.Lam _ _)`) replaces alpha-equivalent branches
with `.Var branchVar` and binds `branchVar = rep` in an enclosing `.Let`:

  `case s [..., rep, ...]  ⊑  let v = rep in case s [..., v, ...]`

At the UPLC level, `(λ. case ↑s [..., 1, ...]) t_rep` evaluates `t_rep` cleanly
to a well-formed value `v_rep`, extends the environment with `v_rep`, and then
scrutinizes `↑s` with `stackRefK_case_of_alts`:
- unreplaced branches `↑a` match `a` via `renameRefinesR_shift1`;
- replaced branches `.Var 1` read `v_rep` in 1 step, while the source
  evaluates `t_rep` to `v_rep` in `m` steps (`ValueRefinesK` reflexive on
  well-formed values).
-/

namespace Moist.Verified.BranchShare

open Moist.CEK
open Moist.Plutus.Term (Term)
open Moist.MIR
open Moist.MIR.Advanced
open Moist.Verified
  (closedAt closedAtList renameTerm renameTermList shiftRename liftRename)
open Moist.Verified.Equivalence
  (ListRel ObsRefinesK steps steps_trans obsRefinesK_of_steps_left obsRefinesK_of_steps_right
   obsRefinesK_zero_ret)
open Moist.Verified.Contextual (CtxRefines ObsRefines)
open Moist.Verified.Contextual.SoundnessRefines
  (EnvRefinesK ValueRefinesK StackRefK valueRefinesK_mono stackRefK_mono
   applyArgFrames_stackRefK stackRefK_iff_stackRel)
open Moist.Verified.FundamentalRefines
  (renameRefinesR_shift1 envRefinesK_to_renameEnvRefR_shift)
open Moist.Verified.BetaValueRefines
  (EnvWellFormed ValueWellFormed StackWellFormed valueRefinesK_refl envRefinesK_refl
   stackRefK_refl closedAt_of_mem)
open Moist.Verified.FloatOut (stackRefK_case_of_alts)
open Moist.Verified.MIR

/-! ## Pure-value halting and well-formedness -/

theorem shareable_steps (rep : Expr) (env : List VarId) (t_rep : Term)
    (hval : isShareableBranchValue rep = true)
    (hlow : lowerTotalExpr env rep = some t_rep)
    (ρ : CekEnv) (hρ : EnvWellFormed env.length ρ) (hlen : env.length ≤ ρ.length) :
    ∃ m v_rep, (∀ π, steps m (.compute π ρ t_rep) = .ret π v_rep) ∧ ValueWellFormed v_rep := by
  have hclosed : closedAt env.length t_rep = true := lowerTotalExpr_closedAt hlow
  cases rep with
  | Lam x body =>
    rw [lowerTotalExpr_lam] at hlow
    cases hb : lowerTotalExpr (x :: env) body with
    | none => simp [hb] at hlow
    | some tb =>
      simp only [hb, Option.map_some, Option.some.injEq] at hlow
      subst hlow
      have hcb : closedAt (env.length + 1) tb = true := by
        simpa [closedAt] using hclosed
      exact ⟨1, .VLam tb ρ, fun _ => rfl, .vlam hρ hlen hcb⟩
  | Delay body =>
    rw [lowerTotalExpr_delay] at hlow
    cases hb : lowerTotalExpr env body with
    | none => simp [hb] at hlow
    | some tb =>
      simp only [hb, Option.map_some, Option.some.injEq] at hlow
      subst hlow
      have hcb : closedAt env.length tb = true := by
        simpa [closedAt] using hclosed
      exact ⟨1, .VDelay tb ρ, fun _ => rfl, .vdelay hρ hlen hcb⟩
  | Fix f inner =>
    cases inner with
    | Lam x body =>
      rw [lowerTotalExpr_fix_lam_canonical] at hlow
      cases hb : lowerTotal (x :: f :: ⟨maxUidExpr (expandFix body) + 1, .gen, "s"⟩ :: env)
          (expandFix body) with
      | none => simp [hb] at hlow
      | some tb =>
        simp only [hb, Option.map_some, Option.some.injEq] at hlow
        subst hlow
        refine ⟨16, Moist.Verified.FixLowering.recU ρ tb,
          fun π => Moist.Verified.FixLowering.steps_fixLamWrapUplc π ρ tb, ?_⟩
        have hhalt : steps 17 (.compute [] ρ (fixLamWrapUplc tb)) =
            .halt (Moist.Verified.FixLowering.recU ρ tb) := by
          rw [show (17 : Nat) = 16 + 1 by omega, steps_trans,
            Moist.Verified.FixLowering.steps_fixLamWrapUplc]; rfl
        exact Moist.Verified.StepWellFormed.halt_value_wf
          (Moist.Verified.StepWellFormed.StateWellFormed.compute .nil hρ hlen hclosed) hhalt
    | _ => simp [isShareableBranchValue] at hval
  | _ => simp [isShareableBranchValue] at hval

/-! ## Single-step UPLC refinement -/

omit sv in
private theorem closedAt_shift {k : Nat} {t : Term} (h : closedAt k t = true) :
    closedAt (k + 1) (renameTerm (shiftRename 1) t) = true :=
  Moist.Verified.closedAt_renameTerm_shiftRename t k 1 (Nat.le_refl 1) (by omega) h

omit sv in
private theorem closedAtList_share_one {k : Nat} {t_rep : Term} :
    ∀ {ts ts' : List Term},
      closedAtList k ts = true →
      ListRel (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Var 1)) ts ts' →
      closedAtList (k + 1) ts' = true
  | [], [], _, _ => by simp [closedAtList]
  | [], _ :: _, _, h | _ :: _, [], _, h => absurd h id
  | a :: ts, a' :: ts', hc, ⟨ha, hrest⟩ => by
    simp only [closedAtList, Bool.and_eq_true] at hc ⊢
    refine ⟨?_, closedAtList_share_one hc.2 hrest⟩
    rcases ha with rfl | ⟨_, rfl⟩
    · exact closedAt_shift hc.1
    · simp [closedAt]

private theorem case_share_alts_rel {k : Nat} {t_rep : Term} {v_rep : CekValue}
    {ρ : CekEnv} {π : Stack} (hρ : EnvWellFormed k ρ) (hvwf : ValueWellFormed v_rep)
    (hm : ∀ π', ∃ m, steps m (.compute π' ρ t_rep) = .ret π' v_rep) :
    ∀ {ts ts' : List Term},
      closedAtList k ts = true →
      ListRel (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Var 1)) ts ts' →
      ∀ (i : Nat), StackRefK ValueRefinesK i π π →
      ListRel (fun alt₁ alt₂ => ∀ m < i, ∀ fs₁ fs₂, ListRel (ValueRefinesK m) fs₁ fs₂ →
        ObsRefinesK m (.compute (fs₁.map Frame.applyArg ++ π) ρ alt₁)
          (.compute (fs₂.map Frame.applyArg ++ π) (ρ.extend v_rep) alt₂)) ts ts'
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => absurd h id
  | a :: ts, a' :: ts', hc, ⟨ha, hrest⟩, i, hπi => by
    simp only [closedAtList, Bool.and_eq_true] at hc
    refine ⟨fun m hm_lt fs₁ fs₂ hfs => ?_,
      case_share_alts_rel hρ hvwf hm hc.2 hrest i hπi⟩
    have hstack := applyArgFrames_stackRefK hfs (stackRefK_mono (by omega) hπi)
    rcases ha with rfl | ⟨rfl, rfl⟩
    · have henv' := envRefinesK_to_renameEnvRefR_shift (w := v_rep)
        (envRefinesK_refl hρ : EnvRefinesK m k ρ ρ)
      exact renameRefinesR_shift1 k a hc.1 m m (Nat.le_refl _) ρ (ρ.extend v_rep) henv'
        m (Nat.le_refl _) _ _ hstack
    · obtain ⟨m_rep, hm_rep⟩ := hm (fs₁.map Frame.applyArg ++ π)
      refine obsRefinesK_of_steps_left hm_rep ?_
      have hvar : steps 1 (.compute (fs₂.map Frame.applyArg ++ π) (ρ.extend v_rep) (.Var 1)) =
          .ret (fs₂.map Frame.applyArg ++ π) v_rep := by
        simp [steps, step, CekEnv.extend, CekEnv.lookup]
      refine obsRefinesK_of_steps_right hvar ?_
      exact hstack m (Nat.le_refl _) v_rep v_rep (valueRefinesK_refl m v_rep hvwf)

theorem case_share_one_ctxRefines {d : Nat} {t_s t_rep : Term} {t_alts t_alts' : List Term}
    (hs : closedAt d t_s = true)
    (halts : closedAtList d t_alts = true)
    (hrep_in : t_rep ∈ t_alts)
    (hrel : ListRel (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Var 1))
      t_alts t_alts')
    (hhalt : ∀ ρ, EnvWellFormed d ρ → d ≤ ρ.length →
      ∃ m v_rep, (∀ π, steps m (.compute π ρ t_rep) = .ret π v_rep) ∧ ValueWellFormed v_rep) :
    CtxRefines (.Case t_s t_alts)
      (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) t_s) t_alts')) t_rep) := by
  apply Moist.Verified.AdvancedRefinement.contextual_of_wf_refinement (depth := d)
  · simp [closedAt, hs, halts]
  · intro k hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨⟨closedAt_shift hk.1, closedAtList_share_one hk.2 hrel⟩,
      closedAt_of_mem hk.2 hrep_in⟩
  · intro ρ π hρ hlen hπ
    obtain ⟨m_rep, v_rep, hm_rep, hvwf⟩ := hhalt ρ hρ hlen
    have hobs : ∀ k : Nat, ObsRefinesK k
        (.compute π ρ (.Case t_s t_alts))
        (.compute π ρ (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) t_s) t_alts')) t_rep)) := by
      intro k
      have hleft : steps 1 (.compute π ρ (.Case t_s t_alts)) =
          .compute (.caseScrutinee t_alts ρ :: π) ρ t_s := rfl
      have hright : steps (3 + (m_rep + 2))
          (.compute π ρ (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) t_s) t_alts')) t_rep)) =
          .compute (.caseScrutinee t_alts' (ρ.extend v_rep) :: π) (ρ.extend v_rep)
            (renameTerm (shiftRename 1) t_s) := by
        rw [steps_trans, show steps 3 (.compute π ρ
              (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) t_s) t_alts')) t_rep)) =
            .compute (.funV (.VLam (.Case (renameTerm (shiftRename 1) t_s) t_alts') ρ) :: π)
              ρ t_rep from rfl,
          steps_trans, hm_rep _]
        rfl
      refine obsRefinesK_of_steps_left hleft (obsRefinesK_of_steps_right hright ?_)
      have hπk := stackRefK_refl k π hπ
      have hρk : EnvRefinesK k d ρ ρ := envRefinesK_refl hρ
      have halts_rel := case_share_alts_rel hρ hvwf
        (fun π' => ⟨m_rep, hm_rep π'⟩) halts hrel k hπk
      have hstack : StackRefK ValueRefinesK k
          (.caseScrutinee t_alts ρ :: π) (.caseScrutinee t_alts' (ρ.extend v_rep) :: π) :=
        stackRefK_case_of_alts halts_rel
      exact renameRefinesR_shift1 d t_s hs k k (Nat.le_refl _) ρ (ρ.extend v_rep)
        (envRefinesK_to_renameEnvRefR_shift hρk) k (Nat.le_refl _) _ _ hstack
    constructor
    · rintro ⟨v, N, hN⟩
      obtain ⟨v', N', hN'⟩ := (hobs N).1 v ⟨N, Nat.le_refl _, hN⟩
      exact ⟨v', N', hN'⟩
    · rintro ⟨N, hN⟩
      obtain ⟨N', hN'⟩ := (hobs N).2 N (Nat.le_refl _) hN
      exact ⟨N', hN'⟩

/-! ## Lifting single-branch sharing to MIR -/

omit sv in
private theorem lowerTotalExprList_mem_exists {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term} {e : Expr},
      e ∈ es → lowerTotalExprList env es = some ts →
      ∃ t ∈ ts, lowerTotalExpr env e = some t
  | [], _, _, hmem, _ => by cases hmem
  | e₀ :: rest, ts, e, hmem, hlow => by
    rw [lowerTotalExprList_cons] at hlow
    cases he₀ : lowerTotalExpr env e₀ <;> cases hrest : lowerTotalExprList env rest <;>
      simp [he₀, hrest] at hlow
    subst hlow
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨_, .head _, he₀⟩
    · obtain ⟨t, ht, hlow'⟩ := lowerTotalExprList_mem_exists hmem' hrest
      exact ⟨t, .tail _ ht, hlow'⟩

omit sv in
private theorem lowerTotalExprList_closedAt {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term},
      lowerTotalExprList env es = some ts → closedAtList env.length ts = true
  | [], ts, h => by
    rw [lowerTotalExprList_nil] at h; cases h; simp [closedAtList]
  | e :: rest, ts, h => by
    rw [lowerTotalExprList_cons] at h
    cases he : lowerTotalExpr env e <;> cases hrest : lowerTotalExprList env rest <;>
      simp [he, hrest] at h
    subst h
    simp only [closedAtList, Bool.and_eq_true]
    exact ⟨lowerTotalExpr_closedAt he, lowerTotalExprList_closedAt hrest⟩

private theorem replaceBranch_lower (env : List VarId) (rep : Expr) (branchVar : VarId)
    (t_rep : Term) (hrep : lowerTotalExpr env rep = some t_rep) :
    ∀ (alts : List Expr) (t_alts : List Term),
      (∀ a ∈ alts, (freeVars a).contains branchVar = false) →
      lowerTotalExprList env alts = some t_alts →
      ∃ t_alts', lowerTotalExprList (branchVar :: env) (replaceBranch rep branchVar alts) = some t_alts' ∧
        ListRel (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Var 1))
          t_alts t_alts'
  | [], t_alts, _, hlow => by
    rw [lowerTotalExprList_nil] at hlow
    cases hlow
    exact ⟨[], by simp [replaceBranch, lowerTotalExprList_nil], trivial⟩
  | a :: rest, t_alts, hfresh, hlow => by
    rw [lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a <;> cases hrest : lowerTotalExprList env rest <;>
      simp [ha, hrest] at hlow
    subst hlow
    obtain ⟨t_rest', hrest', hrel_rest⟩ := replaceBranch_lower env rep branchVar t_rep hrep rest _
      (fun x hx => hfresh x (.tail _ hx)) hrest
    have hrest'' : lowerTotalExprList (branchVar :: env)
        (List.map (fun alternative => if alphaEq alternative rep = true then Expr.Var branchVar else alternative) rest) =
        some t_rest' := hrest'
    simp only [replaceBranch, List.map_cons, lowerTotalExprList_cons]
    cases halpha : alphaEq a rep with
    | true =>
      have ha_eq : lowerTotalExpr env a = lowerTotalExpr env rep :=
        alphaEq_lowerTotalExpr_eq halpha env
      rw [ha, hrep] at ha_eq
      injection ha_eq with hta_eq
      subst hta_eq
      have hvar : lowerTotalExpr (branchVar :: env) (.Var branchVar) = some (.Var 1) := by
        simp [lowerTotalExpr, expandFix, lowerTotal, envLookupT_cons_self]
      refine ⟨.Var 1 :: t_rest', by simp [hvar, hrest''], ⟨Or.inr ⟨rfl, rfl⟩, hrel_rest⟩⟩
    | false =>
      have ha' := lowerTotalExpr_prepend_unused env branchVar a (hfresh a (.head _))
      rw [ha] at ha'
      simp only [Option.map_some] at ha'
      refine ⟨renameTerm (shiftRename 1) _ :: t_rest', by simp [ha', hrest''], ⟨Or.inl rfl, hrel_rest⟩⟩

theorem shareOne_refines (scrut : Expr) (alts : List Expr) (rep : Expr) (branchVar : VarId)
    (hval : isShareableBranchValue rep = true)
    (hmem : ∃ a ∈ alts, alphaEq a rep = true)
    (hscrut : (freeVars scrut).contains branchVar = false)
    (halts : ∀ a ∈ alts, (freeVars a).contains branchVar = false) :
    MIRCtxRefines (.Case scrut alts)
      (.Let [(branchVar, rep, false)] (.Case scrut (replaceBranch rep branchVar alts))) := by
  intro env
  rw [lowerTotalExpr_case_of_list, lowerTotalExpr_let_single]
  cases hs : lowerTotalExpr env scrut with
  | none => exact ⟨by simp, trivial⟩
  | some t_s =>
    cases ha : lowerTotalExprList env alts with
    | none => exact ⟨by simp, trivial⟩
    | some t_alts =>
      obtain ⟨a_wit, ha_mem, ha_alpha⟩ := hmem
      obtain ⟨t_rep, htrep_mem, ha_wit_low⟩ := lowerTotalExprList_mem_exists ha_mem ha
      have hrep_low : lowerTotalExpr env rep = some t_rep := by
        rw [← alphaEq_lowerTotalExpr_eq ha_alpha env]; exact ha_wit_low
      have hs' := lowerTotalExpr_prepend_unused env branchVar scrut hscrut
      rw [hs] at hs'
      obtain ⟨t_alts', halts', hrel⟩ := replaceBranch_lower env rep branchVar t_rep hrep_low alts t_alts halts ha
      have hcase' : lowerTotalExpr (branchVar :: env)
          (.Case scrut (replaceBranch rep branchVar alts)) =
          some (.Case (renameTerm (shiftRename 1) t_s) t_alts') := by
        rw [lowerTotalExpr_case_of_list, hs', halts']; rfl
      simp only [hrep_low, hcase', Option.bind_some, Option.map_some]
      refine ⟨fun _ => rfl, ?_⟩
      exact case_share_one_ctxRefines (lowerTotalExpr_closedAt hs)
        (lowerTotalExprList_closedAt ha) htrep_mem hrel
        (fun ρ hρ hlen => shareable_steps rep env t_rep hval hrep_low ρ hρ hlen)

/-! ## Grouping loop and AST walk soundness -/

omit sv in
private theorem exists_of_countP_pos {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, 0 < xs.countP p → ∃ x ∈ xs, p x = true
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.countP_cons] at h
    cases hx : p x with
    | true => exact ⟨x, .head _, hx⟩
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨y, hy, hpy⟩ := exists_of_countP_pos h
      exact ⟨y, .tail _ hy, hpy⟩

omit sv in
private theorem findShareableBranch_some {alts : List Expr} {rep : Expr}
    (h : findShareableBranch alts = some rep) :
    rep ∈ alts ∧ isShareableBranchValue rep = true ∧ ∃ a ∈ alts, alphaEq a rep = true := by
  unfold findShareableBranch at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨a, ha, halpha⟩ := exists_of_countP_pos (by omega : 0 < alts.countP (fun other => alphaEq other rep))
  exact ⟨hmem, hpred.1, a, ha, halpha⟩

omit sv in
private theorem maxUidExpr_mem_le {e : Expr} :
    ∀ {es : List Expr}, e ∈ es → maxUidExpr e ≤ maxUidExprList es
  | [], h => by cases h
  | e₀ :: rest, h => by
    simp only [maxUidExprList]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := maxUidExpr_mem_le h'; omega

omit sv in
private theorem maxUidExprList_replaceBranch (rep : Expr) (branchVar : VarId) {nextUid : Nat}
    (hvar : branchVar.uid = nextUid) :
    ∀ {alts : List Expr}, maxUidExprList alts < nextUid →
      maxUidExprList (replaceBranch rep branchVar alts) < nextUid + 1
  | [], _ => by simp only [replaceBranch, List.map_nil, maxUidExprList]; omega
  | a :: rest, h => by
    simp only [maxUidExprList] at h
    simp only [replaceBranch, List.map_cons, maxUidExprList]
    have hrest := maxUidExprList_replaceBranch rep branchVar hvar (alts := rest) (by omega)
    have hrest' : maxUidExprList
        (List.map (fun alternative => if alphaEq alternative rep = true then Expr.Var branchVar else alternative) rest) <
        nextUid + 1 := hrest
    split
    · simp only [maxUidExpr, hvar]; omega
    · omega

omit sv in
private theorem maxUidExprBinds_append (a b : List (VarId × Expr × Bool)) :
    maxUidExprBinds (a ++ b) = max (maxUidExprBinds a) (maxUidExprBinds b) := by
  induction a with
  | nil => simp [maxUidExprBinds]
  | cons x rest ih =>
    obtain ⟨v, rhs, er⟩ := x
    simp only [List.cons_append, maxUidExprBinds, ih]; omega

omit sv in
private theorem shareAltsGo_fresh :
    ∀ (fuel nextUid : Nat) (scrut : Expr) (alts : List Expr) (acc : List (VarId × Expr × Bool)),
      maxUidExpr scrut < nextUid →
      maxUidExprList alts < nextUid →
      maxUidExprBinds acc < nextUid →
      maxUidExpr (shareAltsGo fuel nextUid scrut alts acc).1 <
          (shareAltsGo fuel nextUid scrut alts acc).2 ∧
        nextUid ≤ (shareAltsGo fuel nextUid scrut alts acc).2
  | 0, nextUid, scrut, alts, acc, hscrut, halts, hacc => by
    simp only [shareAltsGo]
    cases acc with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte, maxUidExpr]; exact ⟨by omega, Nat.le_refl _⟩
    | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, maxUidExpr]; exact ⟨by omega, Nat.le_refl _⟩
  | fuel + 1, nextUid, scrut, alts, acc, hscrut, halts, hacc => by
    simp only [shareAltsGo]
    cases hfind : findShareableBranch alts with
    | none =>
      cases acc with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte, maxUidExpr]; exact ⟨by omega, Nat.le_refl _⟩
      | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, maxUidExpr]; exact ⟨by omega, Nat.le_refl _⟩
    | some rep =>
      obtain ⟨hmem, _, _⟩ := findShareableBranch_some hfind
      have hrep_uid : maxUidExpr rep < nextUid :=
        Nat.lt_of_le_of_lt (maxUidExpr_mem_le hmem) halts
      have halts' : maxUidExprList (replaceBranch rep { uid := nextUid, origin := .gen, hint := "branch" } alts) <
          nextUid + 1 :=
        maxUidExprList_replaceBranch rep _ rfl halts
      have hacc' : maxUidExprBinds (acc ++ [({ uid := nextUid, origin := .gen, hint := "branch" }, rep, false)]) <
          nextUid + 1 := by
        rw [maxUidExprBinds_append]
        simp only [maxUidExprBinds]
        omega
      have ih := shareAltsGo_fresh fuel (nextUid + 1) scrut
        (replaceBranch rep { uid := nextUid, origin := .gen, hint := "branch" } alts)
        (acc ++ [({ uid := nextUid, origin := .gen, hint := "branch" }, rep, false)])
        (by omega) halts' hacc'
      exact ⟨ih.1, Nat.le_trans (Nat.le_succ _) ih.2⟩

omit sv in
private theorem lowerTotalExpr_let_split (env : List VarId)
    (binds₁ binds₂ : List (VarId × Expr × Bool)) (body : Expr) :
    lowerTotalExpr env (.Let (binds₁ ++ binds₂) body) =
      lowerTotalExpr env (.Let binds₁ (.Let binds₂ body)) := by
  induction binds₁ generalizing env with
  | nil =>
    simp only [List.nil_append]
    exact (lowerTotalExpr_let_nil_eq env (.Let binds₂ body)).symm
  | cons b rest ih =>
    obtain ⟨y, rhs, er⟩ := b
    rw [List.cons_append, lowerTotalExpr_let_cons_eq, lowerTotalExpr_let_cons_eq, ih]

theorem shareAltsGo_refines :
    ∀ (fuel nextUid : Nat) (scrut : Expr) (alts : List Expr) (acc : List (VarId × Expr × Bool)),
      maxUidExpr scrut < nextUid →
      maxUidExprList alts < nextUid →
      MIRCtxRefines (.Let acc (.Case scrut alts)) (shareAltsGo fuel nextUid scrut alts acc).1
  | 0, nextUid, scrut, alts, acc, _, _ => by
    simp only [shareAltsGo]
    cases acc with
    | nil => exact mirCtxRefines_let_nil
    | cons _ _ => exact mirCtxRefines_refl _
  | fuel + 1, nextUid, scrut, alts, acc, hscrut, halts => by
    simp only [shareAltsGo]
    cases hfind : findShareableBranch alts with
    | none =>
      cases acc with
      | nil => exact mirCtxRefines_let_nil
      | cons _ _ => exact mirCtxRefines_refl _
    | some rep =>
      obtain ⟨_, hval, hmem⟩ := findShareableBranch_some hfind
      let branchVar : VarId := { uid := nextUid, origin := .gen, hint := "branch" }
      have hscrut_fresh : (freeVars scrut).contains branchVar = false :=
        maxUidExpr_fresh scrut branchVar (by simp [branchVar]; omega)
      have halts_fresh : ∀ a ∈ alts, (freeVars a).contains branchVar = false := fun a ha =>
        maxUidExpr_fresh a branchVar
          (by have := maxUidExpr_mem_le ha; simp [branchVar]; omega)
      have hstep := shareOne_refines scrut alts rep branchVar hval hmem hscrut_fresh halts_fresh
      have hbody := mirCtxRefines_let_body (binds := acc) hstep
      have hunsplit : MIRCtxRefines
          (.Let acc (.Let [(branchVar, rep, false)] (.Case scrut (replaceBranch rep branchVar alts))))
          (.Let (acc ++ [(branchVar, rep, false)]) (.Case scrut (replaceBranch rep branchVar alts))) :=
        mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_let_split env _ _ _).symm
      have halts' : maxUidExprList (replaceBranch rep branchVar alts) < nextUid + 1 :=
        maxUidExprList_replaceBranch rep branchVar rfl halts
      have hrec := shareAltsGo_refines fuel (nextUid + 1) scrut
        (replaceBranch rep branchVar alts) (acc ++ [(branchVar, rep, false)])
        (by omega) halts'
      exact mirCtxRefines_trans hbody (mirCtxRefines_trans hunsplit hrec)

omit sv in
private theorem exprSize_pos (expression : Expr) : 0 < exprSize expression := by
  cases expression <;> simp [exprSize] <;> omega

omit sv in
mutual
  theorem shareCaseBranchesWalk_fresh (nextUid : Nat) (expression : Expr)
      (hbound : maxUidExpr expression < nextUid) :
      maxUidExpr (shareCaseBranchesWalk nextUid expression).1 <
          (shareCaseBranchesWalk nextUid expression).2 ∧
        nextUid ≤ (shareCaseBranchesWalk nextUid expression).2 := by
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      simp only [shareCaseBranchesWalk]; exact ⟨hbound, Nat.le_refl _⟩
    | .Lam binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have h := shareCaseBranchesWalk_fresh nextUid body (by omega)
      simp only [maxUidExpr]; omega
    | .Fix binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have h := shareCaseBranchesWalk_fresh nextUid body (by omega)
      simp only [maxUidExpr]; omega
    | .App function argument =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have hf := shareCaseBranchesWalk_fresh nextUid function (by omega)
      have ha := shareCaseBranchesWalk_fresh (shareCaseBranchesWalk nextUid function).2 argument (by omega)
      simp only [maxUidExpr]; omega
    | .Force body | .Delay body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have h := shareCaseBranchesWalk_fresh nextUid body hbound
      simp only [maxUidExpr]; exact h
    | .Constr tag fields =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have h := shareCaseBranchesWalkList_fresh nextUid fields hbound
      simp only [maxUidExpr]; exact h
    | .Case scrutinee alternatives =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have hs := shareCaseBranchesWalk_fresh nextUid scrutinee (by omega)
      have ha := shareCaseBranchesWalkList_fresh (shareCaseBranchesWalk nextUid scrutinee).2 alternatives (by omega)
      have hg := shareAltsGo_fresh (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).1.length
        (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).2
        (shareCaseBranchesWalk nextUid scrutinee).1
        (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).1
        [] (by omega) ha.1 (by simp [maxUidExprBinds]; omega)
      exact ⟨hg.1, Nat.le_trans hs.2 (Nat.le_trans ha.2 hg.2)⟩
    | .Let bindings body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have hb := shareCaseBranchesWalkBinds_fresh nextUid bindings (by omega)
      have hbo := shareCaseBranchesWalk_fresh (shareCaseBranchesWalkBinds nextUid bindings).2 body (by omega)
      simp only [maxUidExpr]; omega
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals (simp_all only [exprSize]; omega)

  theorem shareCaseBranchesWalkList_fresh (nextUid : Nat) (expressions : List Expr)
      (hbound : maxUidExprList expressions < nextUid) :
      maxUidExprList (shareCaseBranchesWalkList nextUid expressions).1 <
          (shareCaseBranchesWalkList nextUid expressions).2 ∧
        nextUid ≤ (shareCaseBranchesWalkList nextUid expressions).2 := by
    match expressions with
    | [] => simp only [shareCaseBranchesWalkList]; exact ⟨hbound, Nat.le_refl _⟩
    | expression :: rest =>
      simp only [maxUidExprList] at hbound
      simp only [shareCaseBranchesWalkList]
      have he := shareCaseBranchesWalk_fresh nextUid expression (by omega)
      have hrest := shareCaseBranchesWalkList_fresh (shareCaseBranchesWalk nextUid expression).2 rest (by omega)
      simp only [maxUidExprList]; omega
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_pos expression; omega)

  theorem shareCaseBranchesWalkBinds_fresh (nextUid : Nat) (bindings : List (VarId × Expr × Bool))
      (hbound : maxUidExprBinds bindings < nextUid) :
      maxUidExprBinds (shareCaseBranchesWalkBinds nextUid bindings).1 <
          (shareCaseBranchesWalkBinds nextUid bindings).2 ∧
        nextUid ≤ (shareCaseBranchesWalkBinds nextUid bindings).2 := by
    match bindings with
    | [] => simp only [shareCaseBranchesWalkBinds]; exact ⟨hbound, Nat.le_refl _⟩
    | (binder, rhs, erased) :: rest =>
      simp only [maxUidExprBinds] at hbound
      simp only [shareCaseBranchesWalkBinds]
      have hr := shareCaseBranchesWalk_fresh nextUid rhs (by omega)
      have hrest := shareCaseBranchesWalkBinds_fresh (shareCaseBranchesWalk nextUid rhs).2 rest (by omega)
      simp only [maxUidExprBinds]; omega
  termination_by 2 * exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

mutual
  theorem shareCaseBranchesWalk_refines (nextUid : Nat) (expression : Expr)
      (hbound : maxUidExpr expression < nextUid) :
      MIRCtxRefines expression (shareCaseBranchesWalk nextUid expression).1 := by
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      simp only [shareCaseBranchesWalk]; exact mirCtxRefines_refl _
    | .Lam binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      exact mirCtxRefines_lam (shareCaseBranchesWalk_refines nextUid body (by omega))
    | .Fix binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      cases hbody_eq : body with
      | Lam param inner =>
        subst hbody_eq
        simp only [maxUidExpr] at hbound
        simp only [shareCaseBranchesWalk]
        exact mirCtxRefines_fix_lam (shareCaseBranchesWalk_refines nextUid inner (by omega))
      | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        exact mirCtxRefines_fix_nonlam_lhs (by intros; intro h; cases h)
    | .App function argument =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have hf := shareCaseBranchesWalk_fresh nextUid function (by omega)
      exact mirCtxRefines_app (shareCaseBranchesWalk_refines nextUid function (by omega))
        (shareCaseBranchesWalk_refines (shareCaseBranchesWalk nextUid function).2 argument (by omega))
    | .Force body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      exact mirCtxRefines_force (shareCaseBranchesWalk_refines nextUid body hbound)
    | .Delay body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      exact mirCtxRefines_delay (shareCaseBranchesWalk_refines nextUid body hbound)
    | .Constr tag fields =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      cases hfields : fields with
      | nil => simp only [shareCaseBranchesWalkList]; exact mirCtxRefines_refl _
      | cons f rest =>
        subst hfields
        simp only [maxUidExprList] at hbound
        simp only [shareCaseBranchesWalkList]
        have hf := shareCaseBranchesWalk_fresh nextUid f (by omega)
        exact mirCtxRefines_constr (shareCaseBranchesWalk_refines nextUid f (by omega))
          (shareCaseBranchesWalkList_refines (shareCaseBranchesWalk nextUid f).2 rest (by omega))
    | .Case scrutinee alternatives =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have hs := shareCaseBranchesWalk_fresh nextUid scrutinee (by omega)
      have ha := shareCaseBranchesWalkList_fresh (shareCaseBranchesWalk nextUid scrutinee).2 alternatives (by omega)
      have hcong := mirCtxRefines_case
        (shareCaseBranchesWalk_refines nextUid scrutinee (by omega))
        (shareCaseBranchesWalkList_refines (shareCaseBranchesWalk nextUid scrutinee).2 alternatives (by omega))
      have hnil : MIRCtxRefines
          (.Case (shareCaseBranchesWalk nextUid scrutinee).1
            (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).1)
          (.Let [] (.Case (shareCaseBranchesWalk nextUid scrutinee).1
            (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).1)) :=
        mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_let_nil_eq env _).symm
      have hshare := shareAltsGo_refines
        (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).1.length
        (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).2
        (shareCaseBranchesWalk nextUid scrutinee).1
        (shareCaseBranchesWalkList (shareCaseBranchesWalk nextUid scrutinee).2 alternatives).1
        [] (by omega) ha.1
      exact mirCtxRefines_trans hcong (mirCtxRefines_trans hnil hshare)
    | .Let bindings body =>
      simp only [maxUidExpr] at hbound
      simp only [shareCaseBranchesWalk]
      have hb := shareCaseBranchesWalkBinds_fresh nextUid bindings (by omega)
      exact mirCtxRefines_trans
        (mirCtxRefines_let_binds_congr bindings _ body
          (shareCaseBranchesWalkBinds_refines nextUid bindings (by omega)))
        (mirCtxRefines_let_body (shareCaseBranchesWalk_refines (shareCaseBranchesWalkBinds nextUid bindings).2 body (by omega)))
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals (simp_all only [exprSize, exprSizeList]; omega)

  theorem shareCaseBranchesWalkList_refines (nextUid : Nat) (expressions : List Expr)
      (hbound : maxUidExprList expressions < nextUid) :
      ListRel MIRCtxRefines expressions (shareCaseBranchesWalkList nextUid expressions).1 := by
    match expressions with
    | [] => simp only [shareCaseBranchesWalkList]; trivial
    | expression :: rest =>
      simp only [maxUidExprList] at hbound
      simp only [shareCaseBranchesWalkList]
      have he := shareCaseBranchesWalk_fresh nextUid expression (by omega)
      exact ⟨shareCaseBranchesWalk_refines nextUid expression (by omega),
        shareCaseBranchesWalkList_refines (shareCaseBranchesWalk nextUid expression).2 rest (by omega)⟩
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_pos expression; omega)

  theorem shareCaseBranchesWalkBinds_refines (nextUid : Nat) (bindings : List (VarId × Expr × Bool))
      (hbound : maxUidExprBinds bindings < nextUid) :
      ListRel (fun b₁ b₂ => b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 ∧ MIRCtxRefines b₁.2.1 b₂.2.1)
        bindings (shareCaseBranchesWalkBinds nextUid bindings).1 := by
    match bindings with
    | [] => simp only [shareCaseBranchesWalkBinds]; trivial
    | (binder, rhs, erased) :: rest =>
      simp only [maxUidExprBinds] at hbound
      simp only [shareCaseBranchesWalkBinds]
      have hr := shareCaseBranchesWalk_fresh nextUid rhs (by omega)
      exact ⟨⟨rfl, rfl, shareCaseBranchesWalk_refines nextUid rhs (by omega)⟩,
        shareCaseBranchesWalkBinds_refines (shareCaseBranchesWalk nextUid rhs).2 rest (by omega)⟩
  termination_by 2 * exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Identical pure-value `Case` alternative sharing is sound. -/
theorem shareCaseBranches_refines (expression : Expr) :
    MIRCtxRefines expression (shareCaseBranches expression) := by
  refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines expression) ?_
  unfold shareCaseBranches
  dsimp only
  split
  · exact shareCaseBranchesWalk_refines (maxUidExpr (uniqueOptimizationBinders expression) + 1) _
      (Nat.lt_succ_self _)
  · exact mirCtxRefines_refl _

end Moist.Verified.BranchShare
