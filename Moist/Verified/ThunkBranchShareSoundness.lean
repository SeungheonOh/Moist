import Moist.MIR.Optimize.Advanced.ThunkBranchShare
import Moist.Verified.MIR
import Moist.Verified.MIR.Congruence
import Moist.Verified.MIR.Hoist
import Moist.Verified.MIR.AlphaEqBool
import Moist.Verified.HygieneSoundness
import Moist.Verified.FloatOut.Semantic
import Moist.Verified.AdvancedRefinement

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of repeated non-value `Case` alternative thunk sharing

Proves `shareThunkBranches_refines : MIRCtxRefines e (shareThunkBranches minSize e)`
for every `SemVariant`.

At each `.Case scrut alts`, sharing a repeated non-value alternative `rep`
replaces alpha-equivalent branches with `.Force (.Var thunkVar)` and binds
`thunkVar = .Delay rep` in an enclosing `.Let`:

  `case s [..., rep, ...]  ⊑  let v = delay rep in case s [..., force v, ...]`

At the UPLC level, `(λ. case ↑s [..., force 1, ...]) (delay t_rep)` evaluates
`delay t_rep` unconditionally in 2 steps to `.VDelay t_rep ρ`, extends the
environment with `.VDelay t_rep ρ`, and then scrutinizes `↑s` with
`stackRefK_case_of_alts`:
- unreplaced branches `↑a` match `a` via `renameRefinesR_shift1`;
- replaced branches `force (.Var 1)` look up `.VDelay t_rep ρ` and force it in
  3 steps directly back to `.compute ... ρ t_rep`, matching the source via `ftlr`.
-/

namespace Moist.Verified.ThunkBranchShare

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
  (ftlr renameRefinesR_shift1 envRefinesK_to_renameEnvRefR_shift)
open Moist.Verified.BetaValueRefines
  (EnvWellFormed ValueWellFormed StackWellFormed envRefinesK_refl stackRefK_refl closedAt_of_mem)
open Moist.Verified.FloatOut (stackRefK_case_of_alts)
open Moist.Verified.MIR

/-! ## Single-step UPLC refinement -/

omit sv in
private theorem closedAt_shift {k : Nat} {t : Term} (h : closedAt k t = true) :
    closedAt (k + 1) (renameTerm (shiftRename 1) t) = true :=
  Moist.Verified.closedAt_renameTerm_shiftRename t k 1 (Nat.le_refl 1) (by omega) h

omit sv in
private theorem closedAtList_thunk_share_one {k : Nat} {t_rep : Term} :
    ∀ {ts ts' : List Term},
      closedAtList k ts = true →
      ListRel (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Force (.Var 1)))
        ts ts' →
      closedAtList (k + 1) ts' = true
  | [], [], _, _ => by simp [closedAtList]
  | [], _ :: _, _, h | _ :: _, [], _, h => absurd h id
  | a :: ts, a' :: ts', hc, ⟨ha, hrest⟩ => by
    simp only [closedAtList, Bool.and_eq_true] at hc ⊢
    refine ⟨?_, closedAtList_thunk_share_one hc.2 hrest⟩
    rcases ha with rfl | ⟨_, rfl⟩
    · exact closedAt_shift hc.1
    · simp [closedAt]

private theorem case_thunk_share_alts_rel {k : Nat} {t_rep : Term}
    {ρ : CekEnv} {π : Stack} (hρ : EnvWellFormed k ρ) (htrep : closedAt k t_rep = true) :
    ∀ {ts ts' : List Term},
      closedAtList k ts = true →
      ListRel (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Force (.Var 1)))
        ts ts' →
      ∀ (i : Nat), StackRefK ValueRefinesK i π π →
      ListRel (fun alt₁ alt₂ => ∀ m < i, ∀ fs₁ fs₂, ListRel (ValueRefinesK m) fs₁ fs₂ →
        ObsRefinesK m (.compute (fs₁.map Frame.applyArg ++ π) ρ alt₁)
          (.compute (fs₂.map Frame.applyArg ++ π) (ρ.extend (.VDelay t_rep ρ)) alt₂)) ts ts'
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => absurd h id
  | a :: ts, a' :: ts', hc, ⟨ha, hrest⟩, i, hπi => by
    simp only [closedAtList, Bool.and_eq_true] at hc
    refine ⟨fun m hm_lt fs₁ fs₂ hfs => ?_,
      case_thunk_share_alts_rel hρ htrep hc.2 hrest i hπi⟩
    have hstack := applyArgFrames_stackRefK hfs (stackRefK_mono (by omega) hπi)
    rcases ha with rfl | ⟨rfl, rfl⟩
    · have henv' := envRefinesK_to_renameEnvRefR_shift (w := .VDelay t_rep ρ)
        (envRefinesK_refl hρ : EnvRefinesK m k ρ ρ)
      exact renameRefinesR_shift1 k a hc.1 m m (Nat.le_refl _) ρ (ρ.extend (.VDelay t_rep ρ))
        henv' m (Nat.le_refl _) _ _ hstack
    · have hforce : steps 3 (.compute (fs₂.map Frame.applyArg ++ π)
          (ρ.extend (.VDelay a ρ)) (.Force (.Var 1))) =
          .compute (fs₂.map Frame.applyArg ++ π) ρ a := rfl
      refine obsRefinesK_of_steps_right hforce ?_
      exact ftlr k a htrep m m (Nat.le_refl _) ρ ρ (envRefinesK_refl hρ)
        m (Nat.le_refl _) _ _ hstack

theorem case_thunk_share_one_ctxRefines {d : Nat} {t_s t_rep : Term} {t_alts t_alts' : List Term}
    (hs : closedAt d t_s = true)
    (halts : closedAtList d t_alts = true)
    (hrep_in : t_rep ∈ t_alts)
    (hrel : ListRel
      (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Force (.Var 1)))
      t_alts t_alts') :
    CtxRefines (.Case t_s t_alts)
      (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) t_s) t_alts')) (.Delay t_rep)) := by
  apply Moist.Verified.AdvancedRefinement.contextual_of_wf_refinement (depth := d)
  · simp [closedAt, hs, halts]
  · intro k hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨⟨closedAt_shift hk.1, closedAtList_thunk_share_one hk.2 hrel⟩,
      closedAt_of_mem hk.2 hrep_in⟩
  · intro ρ π hρ _ hπ
    have htrep_closed : closedAt d t_rep = true := closedAt_of_mem halts hrep_in
    have hobs : ∀ k : Nat, ObsRefinesK k
        (.compute π ρ (.Case t_s t_alts))
        (.compute π ρ
          (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) t_s) t_alts')) (.Delay t_rep))) := by
      intro k
      have hleft : steps 1 (.compute π ρ (.Case t_s t_alts)) =
          .compute (.caseScrutinee t_alts ρ :: π) ρ t_s := rfl
      have hright : steps 6
          (.compute π ρ
            (.Apply (.Lam 0 (.Case (renameTerm (shiftRename 1) t_s) t_alts')) (.Delay t_rep))) =
          .compute (.caseScrutinee t_alts' (ρ.extend (.VDelay t_rep ρ)) :: π)
            (ρ.extend (.VDelay t_rep ρ)) (renameTerm (shiftRename 1) t_s) := rfl
      refine obsRefinesK_of_steps_left hleft (obsRefinesK_of_steps_right hright ?_)
      have hπk := stackRefK_refl k π hπ
      have hρk : EnvRefinesK k d ρ ρ := envRefinesK_refl hρ
      have halts_rel := case_thunk_share_alts_rel hρ htrep_closed halts hrel k hπk
      have hstack : StackRefK ValueRefinesK k
          (.caseScrutinee t_alts ρ :: π)
          (.caseScrutinee t_alts' (ρ.extend (.VDelay t_rep ρ)) :: π) :=
        stackRefK_case_of_alts halts_rel
      exact renameRefinesR_shift1 d t_s hs k k (Nat.le_refl _) ρ (ρ.extend (.VDelay t_rep ρ))
        (envRefinesK_to_renameEnvRefR_shift hρk) k (Nat.le_refl _) _ _ hstack
    constructor
    · rintro ⟨v, N, hN⟩
      obtain ⟨v', N', hN'⟩ := (hobs N).1 v ⟨N, Nat.le_refl _, hN⟩
      exact ⟨v', N', hN'⟩
    · rintro ⟨N, hN⟩
      obtain ⟨N', hN'⟩ := (hobs N).2 N (Nat.le_refl _) hN
      exact ⟨N', hN'⟩

/-! ## Lifting single-branch thunk sharing to MIR -/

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

private theorem replaceThunkBranch_lower (env : List VarId) (rep : Expr) (thunkVar : VarId)
    (t_rep : Term) (hrep : lowerTotalExpr env rep = some t_rep) :
    ∀ (alts : List Expr) (t_alts : List Term),
      (∀ a ∈ alts, (freeVars a).contains thunkVar = false) →
      lowerTotalExprList env alts = some t_alts →
      ∃ t_alts',
        lowerTotalExprList (thunkVar :: env) (replaceThunkBranch rep thunkVar alts) = some t_alts' ∧
        ListRel
          (fun a a' => a' = renameTerm (shiftRename 1) a ∨ (a = t_rep ∧ a' = .Force (.Var 1)))
          t_alts t_alts'
  | [], t_alts, _, hlow => by
    rw [lowerTotalExprList_nil] at hlow
    cases hlow
    exact ⟨[], by simp [replaceThunkBranch, lowerTotalExprList_nil], trivial⟩
  | a :: rest, t_alts, hfresh, hlow => by
    rw [lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a <;> cases hrest : lowerTotalExprList env rest <;>
      simp [ha, hrest] at hlow
    subst hlow
    obtain ⟨t_rest', hrest', hrel_rest⟩ := replaceThunkBranch_lower env rep thunkVar t_rep hrep rest _
      (fun x hx => hfresh x (.tail _ hx)) hrest
    have hrest'' : lowerTotalExprList (thunkVar :: env)
        (List.map
          (fun alternative => if alphaEq alternative rep = true then Expr.Force (.Var thunkVar) else alternative)
          rest) = some t_rest' := hrest'
    simp only [replaceThunkBranch, List.map_cons, lowerTotalExprList_cons]
    cases halpha : alphaEq a rep with
    | true =>
      have ha_eq : lowerTotalExpr env a = lowerTotalExpr env rep :=
        alphaEq_lowerTotalExpr_eq halpha env
      rw [ha, hrep] at ha_eq
      injection ha_eq with hta_eq
      subst hta_eq
      have hforce : lowerTotalExpr (thunkVar :: env) (.Force (.Var thunkVar)) = some (.Force (.Var 1)) := by
        simp [lowerTotalExpr, expandFix, lowerTotal, envLookupT_cons_self]
      refine ⟨.Force (.Var 1) :: t_rest', by simp [hforce, hrest''], ⟨Or.inr ⟨rfl, rfl⟩, hrel_rest⟩⟩
    | false =>
      have ha' := lowerTotalExpr_prepend_unused env thunkVar a (hfresh a (.head _))
      rw [ha] at ha'
      simp only [Option.map_some] at ha'
      refine ⟨renameTerm (shiftRename 1) _ :: t_rest', by simp [ha', hrest''], ⟨Or.inl rfl, hrel_rest⟩⟩

theorem shareThunkOne_refines (scrut : Expr) (alts : List Expr) (rep : Expr) (thunkVar : VarId)
    (hmem : ∃ a ∈ alts, alphaEq a rep = true)
    (hscrut : (freeVars scrut).contains thunkVar = false)
    (halts : ∀ a ∈ alts, (freeVars a).contains thunkVar = false) :
    MIRCtxRefines (.Case scrut alts)
      (.Let [(thunkVar, .Delay rep, false)] (.Case scrut (replaceThunkBranch rep thunkVar alts))) := by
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
      have hdelay_low : lowerTotalExpr env (.Delay rep) = some (.Delay t_rep) := by
        rw [lowerTotalExpr_delay, hrep_low]; rfl
      have hs' := lowerTotalExpr_prepend_unused env thunkVar scrut hscrut
      rw [hs] at hs'
      obtain ⟨t_alts', halts', hrel⟩ :=
        replaceThunkBranch_lower env rep thunkVar t_rep hrep_low alts t_alts halts ha
      have hcase' : lowerTotalExpr (thunkVar :: env)
          (.Case scrut (replaceThunkBranch rep thunkVar alts)) =
          some (.Case (renameTerm (shiftRename 1) t_s) t_alts') := by
        rw [lowerTotalExpr_case_of_list, hs', halts']; rfl
      simp only [hdelay_low, hcase', Option.bind_some, Option.map_some]
      refine ⟨fun _ => rfl, ?_⟩
      exact case_thunk_share_one_ctxRefines (lowerTotalExpr_closedAt hs)
        (lowerTotalExprList_closedAt ha) htrep_mem hrel

/-! ## Representative collection, application loop, and AST walk soundness -/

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
private theorem mem_foldl_collect (minSize : Nat) (alts : List Expr) :
    ∀ (xs acc : List Expr),
      (∀ y ∈ acc, y ∈ alts) →
      (∀ x ∈ xs, x ∈ alts) →
      ∀ y ∈ xs.foldl (fun acc alternative =>
        if isThunkShareable minSize alternative &&
           alts.countP (fun other => alphaEq other alternative) ≥ 2 &&
           !acc.any (fun rep => alphaEq rep alternative)
        then acc ++ [alternative]
        else acc) acc, y ∈ alts
  | [], acc, hacc, _, y, hy => hacc y hy
  | x :: xs, acc, hacc, hxs, y, hy => by
    simp only [List.foldl_cons] at hy
    have hx_mem : x ∈ alts := hxs x (.head _)
    have hxs_mem : ∀ z ∈ xs, z ∈ alts := fun z hz => hxs z (.tail _ hz)
    split at hy
    · refine mem_foldl_collect minSize alts xs (acc ++ [x]) (fun z hz => ?_) hxs_mem y hy
      rcases List.mem_append.mp hz with hz | hz
      · exact hacc z hz
      · simp only [List.mem_singleton] at hz; subst hz; exact hx_mem
    · exact mem_foldl_collect minSize alts xs acc hacc hxs_mem y hy

omit sv in
private theorem collectShareableThunks_mem (minSize : Nat) (alts : List Expr) :
    ∀ rep ∈ collectShareableThunks minSize alts, rep ∈ alts :=
  fun rep hrep =>
    mem_foldl_collect minSize alts alts [] (fun _ h => nomatch h) (fun _ h => h) rep hrep

omit sv in
private theorem maxUidExprList_of_subset {xs ys : List Expr}
    (hsub : ∀ x ∈ xs, x ∈ ys) : maxUidExprList xs ≤ maxUidExprList ys := by
  induction xs with
  | nil => simp [maxUidExprList]
  | cons x rest ih =>
    simp only [maxUidExprList]
    have hx := maxUidExpr_mem_le (hsub x (.head _))
    have hrest := ih (fun z hz => hsub z (.tail _ hz))
    omega

omit sv in
private theorem maxUidExprList_replaceThunkBranch (rep : Expr) (thunkVar : VarId) {nextUid : Nat}
    (hvar : thunkVar.uid = nextUid) :
    ∀ {alts : List Expr}, maxUidExprList alts < nextUid →
      maxUidExprList (replaceThunkBranch rep thunkVar alts) < nextUid + 1
  | [], _ => by simp only [replaceThunkBranch, List.map_nil, maxUidExprList]; omega
  | a :: rest, h => by
    simp only [maxUidExprList] at h
    simp only [replaceThunkBranch, List.map_cons, maxUidExprList]
    have hrest := maxUidExprList_replaceThunkBranch rep thunkVar hvar (alts := rest) (by omega)
    have hrest' : maxUidExprList
        (List.map
          (fun alternative => if alphaEq alternative rep = true then Expr.Force (.Var thunkVar) else alternative)
          rest) < nextUid + 1 := hrest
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
private theorem applyThunkShares_fresh :
    ∀ (nextUid : Nat) (scrut : Expr) (alts reps : List Expr) (acc : List (VarId × Expr × Bool)),
      maxUidExpr scrut < nextUid →
      maxUidExprList alts < nextUid →
      maxUidExprList reps < nextUid →
      maxUidExprBinds acc < nextUid →
      maxUidExpr (applyThunkShares nextUid scrut alts reps acc).1 <
          (applyThunkShares nextUid scrut alts reps acc).2 ∧
        nextUid ≤ (applyThunkShares nextUid scrut alts reps acc).2
  | nextUid, scrut, alts, [], acc, hscrut, halts, _, hacc => by
    simp only [applyThunkShares]
    cases acc with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte, maxUidExpr]; exact ⟨by omega, Nat.le_refl _⟩
    | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, maxUidExpr]; exact ⟨by omega, Nat.le_refl _⟩
  | nextUid, scrut, alts, rep :: rest, acc, hscrut, halts, hreps, hacc => by
    simp only [maxUidExprList] at hreps
    simp only [applyThunkShares]
    split
    · have halts' : maxUidExprList
          (replaceThunkBranch rep { uid := nextUid, origin := .gen, hint := "thunk" } alts) <
          nextUid + 1 :=
        maxUidExprList_replaceThunkBranch rep _ rfl halts
      have hacc' : maxUidExprBinds
          (acc ++ [({ uid := nextUid, origin := .gen, hint := "thunk" }, .Delay rep, false)]) <
          nextUid + 1 := by
        rw [maxUidExprBinds_append]
        simp only [maxUidExprBinds, maxUidExpr]
        omega
      have ih := applyThunkShares_fresh (nextUid + 1) scrut
        (replaceThunkBranch rep { uid := nextUid, origin := .gen, hint := "thunk" } alts)
        rest
        (acc ++ [({ uid := nextUid, origin := .gen, hint := "thunk" }, .Delay rep, false)])
        (by omega) halts' (by omega) hacc'
      exact ⟨ih.1, Nat.le_trans (Nat.le_succ _) ih.2⟩
    · exact applyThunkShares_fresh nextUid scrut alts rest acc hscrut halts (by omega) hacc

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

theorem applyThunkShares_refines :
    ∀ (nextUid : Nat) (scrut : Expr) (alts reps : List Expr) (acc : List (VarId × Expr × Bool)),
      maxUidExpr scrut < nextUid →
      maxUidExprList alts < nextUid →
      maxUidExprList reps < nextUid →
      MIRCtxRefines (.Let acc (.Case scrut alts))
        (applyThunkShares nextUid scrut alts reps acc).1
  | nextUid, scrut, alts, [], acc, _, _, _ => by
    simp only [applyThunkShares]
    cases acc with
    | nil => exact mirCtxRefines_let_nil
    | cons _ _ => exact mirCtxRefines_refl _
  | nextUid, scrut, alts, rep :: rest, acc, hscrut, halts, hreps => by
    simp only [maxUidExprList] at hreps
    simp only [applyThunkShares]
    cases hany : alts.any (fun alternative => alphaEq alternative rep) with
    | true =>
      simp only [↓reduceIte]
      have hmem : ∃ a ∈ alts, alphaEq a rep = true := List.any_eq_true.mp hany
      let thunkVar : VarId := { uid := nextUid, origin := .gen, hint := "thunk" }
      have hscrut_fresh : (freeVars scrut).contains thunkVar = false :=
        maxUidExpr_fresh scrut thunkVar (by simp [thunkVar]; omega)
      have halts_fresh : ∀ a ∈ alts, (freeVars a).contains thunkVar = false := fun a ha =>
        maxUidExpr_fresh a thunkVar
          (by have := maxUidExpr_mem_le ha; simp [thunkVar]; omega)
      have hstep := shareThunkOne_refines scrut alts rep thunkVar hmem hscrut_fresh halts_fresh
      have hbody := mirCtxRefines_let_body (binds := acc) hstep
      have hunsplit : MIRCtxRefines
          (.Let acc (.Let [(thunkVar, .Delay rep, false)]
            (.Case scrut (replaceThunkBranch rep thunkVar alts))))
          (.Let (acc ++ [(thunkVar, .Delay rep, false)])
            (.Case scrut (replaceThunkBranch rep thunkVar alts))) :=
        mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_let_split env _ _ _).symm
      have halts' : maxUidExprList (replaceThunkBranch rep thunkVar alts) < nextUid + 1 :=
        maxUidExprList_replaceThunkBranch rep thunkVar rfl halts
      have hrec := applyThunkShares_refines (nextUid + 1) scrut
        (replaceThunkBranch rep thunkVar alts) rest
        (acc ++ [(thunkVar, .Delay rep, false)])
        (by omega) halts' (by omega)
      exact mirCtxRefines_trans hbody (mirCtxRefines_trans hunsplit hrec)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact applyThunkShares_refines nextUid scrut alts rest acc hscrut halts (by omega)

omit sv in
private theorem exprSize_pos (expression : Expr) : 0 < exprSize expression := by
  cases expression <;> simp [exprSize] <;> omega

omit sv in
mutual
  theorem shareThunkBranchesWalk_fresh (minSize nextUid : Nat) (expression : Expr)
      (hbound : maxUidExpr expression < nextUid) :
      maxUidExpr (shareThunkBranchesWalk minSize nextUid expression).1 <
          (shareThunkBranchesWalk minSize nextUid expression).2 ∧
        nextUid ≤ (shareThunkBranchesWalk minSize nextUid expression).2 := by
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      simp only [shareThunkBranchesWalk]; exact ⟨hbound, Nat.le_refl _⟩
    | .Lam binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have h := shareThunkBranchesWalk_fresh minSize nextUid body (by omega)
      simp only [maxUidExpr]; omega
    | .Fix binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have h := shareThunkBranchesWalk_fresh minSize nextUid body (by omega)
      simp only [maxUidExpr]; omega
    | .App function argument =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have hf := shareThunkBranchesWalk_fresh minSize nextUid function (by omega)
      have ha := shareThunkBranchesWalk_fresh minSize
        (shareThunkBranchesWalk minSize nextUid function).2 argument (by omega)
      simp only [maxUidExpr]; omega
    | .Force body | .Delay body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have h := shareThunkBranchesWalk_fresh minSize nextUid body hbound
      simp only [maxUidExpr]; exact h
    | .Constr tag fields =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have h := shareThunkBranchesWalkList_fresh minSize nextUid fields hbound
      simp only [maxUidExpr]; exact h
    | .Case scrutinee alternatives =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have hs := shareThunkBranchesWalk_fresh minSize nextUid scrutinee (by omega)
      have ha := shareThunkBranchesWalkList_fresh minSize
        (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives (by omega)
      have hreps : maxUidExprList
          (collectShareableThunks minSize
            (shareThunkBranchesWalkList minSize
              (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1) <
          (shareThunkBranchesWalkList minSize
            (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).2 :=
        Nat.lt_of_le_of_lt
          (maxUidExprList_of_subset (collectShareableThunks_mem minSize _)) ha.1
      have hg := applyThunkShares_fresh
        (shareThunkBranchesWalkList minSize
          (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).2
        (shareThunkBranchesWalk minSize nextUid scrutinee).1
        (shareThunkBranchesWalkList minSize
          (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1
        (collectShareableThunks minSize
          (shareThunkBranchesWalkList minSize
            (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1)
        [] (by omega) ha.1 hreps (by simp [maxUidExprBinds]; omega)
      exact ⟨hg.1, Nat.le_trans hs.2 (Nat.le_trans ha.2 hg.2)⟩
    | .Let bindings body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have hb := shareThunkBranchesWalkBinds_fresh minSize nextUid bindings (by omega)
      have hbo := shareThunkBranchesWalk_fresh minSize
        (shareThunkBranchesWalkBinds minSize nextUid bindings).2 body (by omega)
      simp only [maxUidExpr]; omega
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals (simp_all only [exprSize]; omega)

  theorem shareThunkBranchesWalkList_fresh (minSize nextUid : Nat) (expressions : List Expr)
      (hbound : maxUidExprList expressions < nextUid) :
      maxUidExprList (shareThunkBranchesWalkList minSize nextUid expressions).1 <
          (shareThunkBranchesWalkList minSize nextUid expressions).2 ∧
        nextUid ≤ (shareThunkBranchesWalkList minSize nextUid expressions).2 := by
    match expressions with
    | [] => simp only [shareThunkBranchesWalkList]; exact ⟨hbound, Nat.le_refl _⟩
    | expression :: rest =>
      simp only [maxUidExprList] at hbound
      simp only [shareThunkBranchesWalkList]
      have he := shareThunkBranchesWalk_fresh minSize nextUid expression (by omega)
      have hrest := shareThunkBranchesWalkList_fresh minSize
        (shareThunkBranchesWalk minSize nextUid expression).2 rest (by omega)
      simp only [maxUidExprList]; omega
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_pos expression; omega)

  theorem shareThunkBranchesWalkBinds_fresh (minSize nextUid : Nat)
      (bindings : List (VarId × Expr × Bool))
      (hbound : maxUidExprBinds bindings < nextUid) :
      maxUidExprBinds (shareThunkBranchesWalkBinds minSize nextUid bindings).1 <
          (shareThunkBranchesWalkBinds minSize nextUid bindings).2 ∧
        nextUid ≤ (shareThunkBranchesWalkBinds minSize nextUid bindings).2 := by
    match bindings with
    | [] => simp only [shareThunkBranchesWalkBinds]; exact ⟨hbound, Nat.le_refl _⟩
    | (binder, rhs, erased) :: rest =>
      simp only [maxUidExprBinds] at hbound
      simp only [shareThunkBranchesWalkBinds]
      have hr := shareThunkBranchesWalk_fresh minSize nextUid rhs (by omega)
      have hrest := shareThunkBranchesWalkBinds_fresh minSize
        (shareThunkBranchesWalk minSize nextUid rhs).2 rest (by omega)
      simp only [maxUidExprBinds]; omega
  termination_by 2 * exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

mutual
  theorem shareThunkBranchesWalk_refines (minSize nextUid : Nat) (expression : Expr)
      (hbound : maxUidExpr expression < nextUid) :
      MIRCtxRefines expression (shareThunkBranchesWalk minSize nextUid expression).1 := by
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      simp only [shareThunkBranchesWalk]; exact mirCtxRefines_refl _
    | .Lam binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      exact mirCtxRefines_lam (shareThunkBranchesWalk_refines minSize nextUid body (by omega))
    | .Fix binder body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      cases hbody_eq : body with
      | Lam param inner =>
        subst hbody_eq
        simp only [maxUidExpr] at hbound
        simp only [shareThunkBranchesWalk]
        exact mirCtxRefines_fix_lam (shareThunkBranchesWalk_refines minSize nextUid inner (by omega))
      | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        exact mirCtxRefines_fix_nonlam_lhs (by intros; intro h; cases h)
    | .App function argument =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have hf := shareThunkBranchesWalk_fresh minSize nextUid function (by omega)
      exact mirCtxRefines_app (shareThunkBranchesWalk_refines minSize nextUid function (by omega))
        (shareThunkBranchesWalk_refines minSize
          (shareThunkBranchesWalk minSize nextUid function).2 argument (by omega))
    | .Force body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      exact mirCtxRefines_force (shareThunkBranchesWalk_refines minSize nextUid body hbound)
    | .Delay body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      exact mirCtxRefines_delay (shareThunkBranchesWalk_refines minSize nextUid body hbound)
    | .Constr tag fields =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      cases hfields : fields with
      | nil => simp only [shareThunkBranchesWalkList]; exact mirCtxRefines_refl _
      | cons f rest =>
        subst hfields
        simp only [maxUidExprList] at hbound
        simp only [shareThunkBranchesWalkList]
        have hf := shareThunkBranchesWalk_fresh minSize nextUid f (by omega)
        exact mirCtxRefines_constr (shareThunkBranchesWalk_refines minSize nextUid f (by omega))
          (shareThunkBranchesWalkList_refines minSize
            (shareThunkBranchesWalk minSize nextUid f).2 rest (by omega))
    | .Case scrutinee alternatives =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have hs := shareThunkBranchesWalk_fresh minSize nextUid scrutinee (by omega)
      have ha := shareThunkBranchesWalkList_fresh minSize
        (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives (by omega)
      have hcong := mirCtxRefines_case
        (shareThunkBranchesWalk_refines minSize nextUid scrutinee (by omega))
        (shareThunkBranchesWalkList_refines minSize
          (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives (by omega))
      have hnil : MIRCtxRefines
          (.Case (shareThunkBranchesWalk minSize nextUid scrutinee).1
            (shareThunkBranchesWalkList minSize
              (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1)
          (.Let [] (.Case (shareThunkBranchesWalk minSize nextUid scrutinee).1
            (shareThunkBranchesWalkList minSize
              (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1)) :=
        mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_let_nil_eq env _).symm
      have hreps : maxUidExprList
          (collectShareableThunks minSize
            (shareThunkBranchesWalkList minSize
              (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1) <
          (shareThunkBranchesWalkList minSize
            (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).2 :=
        Nat.lt_of_le_of_lt
          (maxUidExprList_of_subset (collectShareableThunks_mem minSize _)) ha.1
      have hshare := applyThunkShares_refines
        (shareThunkBranchesWalkList minSize
          (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).2
        (shareThunkBranchesWalk minSize nextUid scrutinee).1
        (shareThunkBranchesWalkList minSize
          (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1
        (collectShareableThunks minSize
          (shareThunkBranchesWalkList minSize
            (shareThunkBranchesWalk minSize nextUid scrutinee).2 alternatives).1)
        [] (by omega) ha.1 hreps
      exact mirCtxRefines_trans hcong (mirCtxRefines_trans hnil hshare)
    | .Let bindings body =>
      simp only [maxUidExpr] at hbound
      simp only [shareThunkBranchesWalk]
      have hb := shareThunkBranchesWalkBinds_fresh minSize nextUid bindings (by omega)
      exact mirCtxRefines_trans
        (mirCtxRefines_let_binds_congr bindings _ body
          (shareThunkBranchesWalkBinds_refines minSize nextUid bindings (by omega)))
        (mirCtxRefines_let_body (shareThunkBranchesWalk_refines minSize
          (shareThunkBranchesWalkBinds minSize nextUid bindings).2 body (by omega)))
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals (simp_all only [exprSize, exprSizeList]; omega)

  theorem shareThunkBranchesWalkList_refines (minSize nextUid : Nat) (expressions : List Expr)
      (hbound : maxUidExprList expressions < nextUid) :
      ListRel MIRCtxRefines expressions (shareThunkBranchesWalkList minSize nextUid expressions).1 := by
    match expressions with
    | [] => simp only [shareThunkBranchesWalkList]; trivial
    | expression :: rest =>
      simp only [maxUidExprList] at hbound
      simp only [shareThunkBranchesWalkList]
      have he := shareThunkBranchesWalk_fresh minSize nextUid expression (by omega)
      exact ⟨shareThunkBranchesWalk_refines minSize nextUid expression (by omega),
        shareThunkBranchesWalkList_refines minSize
          (shareThunkBranchesWalk minSize nextUid expression).2 rest (by omega)⟩
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_pos expression; omega)

  theorem shareThunkBranchesWalkBinds_refines (minSize nextUid : Nat)
      (bindings : List (VarId × Expr × Bool))
      (hbound : maxUidExprBinds bindings < nextUid) :
      ListRel (fun b₁ b₂ => b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 ∧ MIRCtxRefines b₁.2.1 b₂.2.1)
        bindings (shareThunkBranchesWalkBinds minSize nextUid bindings).1 := by
    match bindings with
    | [] => simp only [shareThunkBranchesWalkBinds]; trivial
    | (binder, rhs, erased) :: rest =>
      simp only [maxUidExprBinds] at hbound
      simp only [shareThunkBranchesWalkBinds]
      have hr := shareThunkBranchesWalk_fresh minSize nextUid rhs (by omega)
      exact ⟨⟨rfl, rfl, shareThunkBranchesWalk_refines minSize nextUid rhs (by omega)⟩,
        shareThunkBranchesWalkBinds_refines minSize
          (shareThunkBranchesWalk minSize nextUid rhs).2 rest (by omega)⟩
  termination_by 2 * exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Repeated non-value `Case` alternative thunk sharing is sound. -/
theorem shareThunkBranches_refines (minSize : Nat) (e : Expr) :
    MIRCtxRefines e (shareThunkBranches minSize e) := by
  refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
  unfold shareThunkBranches
  dsimp only
  split
  · exact shareThunkBranchesWalk_refines minSize
      (maxUidExpr (uniqueOptimizationBinders e) + 1) _ (Nat.lt_succ_self _)
  · exact mirCtxRefines_refl _

end Moist.Verified.ThunkBranchShare
