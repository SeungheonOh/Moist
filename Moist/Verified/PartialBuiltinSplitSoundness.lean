import Moist.MIR.Optimize.Advanced.PartialBuiltinSplit
import Moist.Verified.MIR
import Moist.Verified.MIR.Congruence
import Moist.Verified.MIR.Hoist
import Moist.Verified.HygieneSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of partial builtin argument splitting

Proves `splitPartialBuiltins_refines : MIRCtxRefines e (splitPartialBuiltins e)`
for every `SemVariant`.

When `let binder = builtin arg in restBody` has `builtin` expecting `.argV`
first and `argVar` is fresh above `maxUidExpr (.Let rest body)`, both

  `let binder = builtin arg in restBody`

and

  `let argVar = arg; binder = builtin argVar in restBody`

evaluate `arg` first in the exact same outer environment, wrap its result `v`
into `.VBuiltin builtin [v] rem`, bind `binder` to that partial builtin value,
and evaluate `restBody` (`argVar` does not occur free in `restBody`).
-/

namespace Moist.Verified.PartialBuiltinSplit

open Moist.CEK
open Moist.Plutus.Term (Term BuiltinFun)
open Moist.MIR
open Moist.MIR.Advanced
open Moist.Verified (closedAt renameTerm shiftRename liftRename liftRename_shiftRename)
open Moist.Verified.Equivalence
  (ListRel ObsRefinesK steps steps_trans obsRefinesK_of_steps_left obsRefinesK_of_steps_right)
open Moist.Verified.Contextual.SoundnessRefines
  (EnvRefinesK ValueRefinesK StackRefK OpenRefines valueRefinesK_mono stackRefK_mono)
open Moist.Verified.FundamentalRefines
  (ftlr renameRefinesR is0preserving_shiftRename is0preserving_lift
   envRefinesK_to_renameEnvRefR_shift renameEnvRefR_extend)
open Moist.Verified.BetaValueRefines (closedAt_rename)
open Moist.Verified.MIR

omit sv in
private theorem exprSize_positive (expression : Expr) : 0 < exprSize expression := by
  cases expression <;> simp [exprSize] <;> omega

omit sv in
private theorem VarSet.erase_contains_false_of_beq (s : VarSet) {y x : VarId}
    (hyx : (y == x) = true) : (s.erase y).contains x = false := by
  simp only [VarSet.erase, VarSet.contains, Array.any_filter]
  rw [Bool.eq_false_iff]; intro h
  rw [Array.any_eq_true] at h
  obtain ⟨i, _, hp⟩ := h
  rw [Bool.and_eq_true, bne, Bool.not_eq_true'] at hp
  have hyx' : (x == y) = true := by
    rw [VarId.beq_true_iff] at hyx ⊢; exact ⟨hyx.1.symm, hyx.2.symm⟩
  have hwy := VarId.beq_trans _ _ _ hp.2 hyx'
  rw [hp.1] at hwy; exact Bool.noConfusion hwy

/-! ## Monotonicity of `nextUid` and `freeVars` preservation -/

omit sv in
mutual
  theorem splitWalk_nextUid_le (nextUid : Nat) (expression : Expr) :
      nextUid ≤ (splitWalk nextUid expression).2 := by
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => simp [splitWalk]
    | .Lam _ body | .Fix _ body | .Force body | .Delay body =>
      simp only [splitWalk]; exact splitWalk_nextUid_le nextUid body
    | .App function argument =>
      simp only [splitWalk]
      exact Nat.le_trans (splitWalk_nextUid_le nextUid function)
        (splitWalk_nextUid_le _ argument)
    | .Constr _ fields =>
      simp only [splitWalk]; exact splitWalkList_nextUid_le nextUid fields
    | .Case scrutinee alternatives =>
      simp only [splitWalk]
      exact Nat.le_trans (splitWalk_nextUid_le nextUid scrutinee)
        (splitWalkList_nextUid_le _ alternatives)
    | .Let [] body =>
      simp only [splitWalk]; exact splitWalk_nextUid_le nextUid body
    | .Let ((binder, rhs, erased) :: rest) body =>
      simp only [splitWalk]
      split
      · next builtin arg hcand =>
        have ⟨hrhs, _⟩ := splitCandidate?_some hcand
        subst hrhs
        split
        · exact Nat.le_trans (Nat.le_succ nextUid)
            (Nat.le_trans (splitWalk_nextUid_le (nextUid + 1) arg)
              (splitWalk_nextUid_le _ (.Let rest body)))
        · exact Nat.le_trans (splitWalk_nextUid_le nextUid (.App (.Builtin builtin) arg))
            (splitWalk_nextUid_le _ (.Let rest body))
      · exact Nat.le_trans (splitWalk_nextUid_le nextUid rhs)
          (splitWalk_nextUid_le _ (.Let rest body))
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals first
      | (simp_all only [exprSize, exprSizeBinds]; omega)
      | (simp_all only [exprSize, exprSizeBinds]; have := exprSize_positive rhs; omega)
      | (simp only [exprSize]; omega)

  theorem splitWalkList_nextUid_le (nextUid : Nat) (expressions : List Expr) :
      nextUid ≤ (splitWalkList nextUid expressions).2 := by
    match expressions with
    | [] => simp [splitWalkList]
    | expression :: rest =>
      simp only [splitWalkList]
      exact Nat.le_trans (splitWalk_nextUid_le nextUid expression)
        (splitWalkList_nextUid_le _ rest)
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_positive expression; omega)
end

omit sv in
private theorem freeVars_let_cons_eq (binder : VarId) (rhs : Expr) (erased : Bool)
    (rest : List (VarId × Expr × Bool)) (body : Expr) :
    freeVars (.Let ((binder, rhs, erased) :: rest) body) =
      (freeVars rhs).union ((freeVars (.Let rest body)).erase binder) := by
  simp only [freeVars, freeVarsLet]

omit sv in
mutual
  theorem splitWalk_freeVars_not_contains (nextUid : Nat) (expression : Expr) (v : VarId)
      (h : (freeVars expression).contains v = false) :
      (freeVars (splitWalk nextUid expression).1).contains v = false := by
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => simpa [splitWalk] using h
    | .Force body | .Delay body =>
      simp only [splitWalk, freeVars] at h ⊢
      exact splitWalk_freeVars_not_contains nextUid body v h
    | .Lam binder body | .Fix binder body =>
      simp only [splitWalk, freeVars] at h ⊢
      cases VarSet.erase_not_contains_imp' (freeVars body) binder v h with
      | inl hf =>
        exact VarSet.erase_not_contains_fwd _ _ _
          (splitWalk_freeVars_not_contains nextUid body v hf)
      | inr heq =>
        exact VarSet.erase_contains_false_of_beq _ heq
    | .App function argument =>
      simp only [splitWalk, freeVars] at h ⊢
      have ⟨hf, ha⟩ := VarSet.union_not_contains' _ _ _ h
      exact VarSet.union_not_contains_fwd _ _ _
        (splitWalk_freeVars_not_contains nextUid function v hf)
        (splitWalk_freeVars_not_contains _ argument v ha)
    | .Constr _ fields =>
      simp only [splitWalk, freeVars] at h ⊢
      exact splitWalkList_freeVars_not_contains nextUid fields v h
    | .Case scrutinee alternatives =>
      simp only [splitWalk, freeVars] at h ⊢
      have ⟨hs, ha⟩ := VarSet.union_not_contains' _ _ _ h
      exact VarSet.union_not_contains_fwd _ _ _
        (splitWalk_freeVars_not_contains nextUid scrutinee v hs)
        (splitWalkList_freeVars_not_contains _ alternatives v ha)
    | .Let [] body =>
      simp only [splitWalk]
      simp only [freeVars, freeVarsLet] at h
      exact splitWalk_freeVars_not_contains nextUid body v h
    | .Let ((binder, rhs, erased) :: rest) body =>
      rw [freeVars_let_cons_eq] at h
      have ⟨hrhs, hrest⟩ := VarSet.union_not_contains' _ _ _ h
      simp only [splitWalk]
      split
      · next builtin arg hcand =>
        have ⟨hrhs_eq, _⟩ := splitCandidate?_some hcand
        subst hrhs_eq
        split
        · let argVar : VarId := { uid := nextUid, origin := .gen, hint := "arg" }
          have harg : (freeVars arg).contains v = false := by
            simp only [freeVars] at hrhs
            exact (VarSet.union_not_contains' _ _ _ hrhs).2
          have harg' := splitWalk_freeVars_not_contains (nextUid + 1) arg v harg
          have hrest' : ((freeVars (splitWalk (splitWalk (nextUid + 1) arg).2 (.Let rest body)).1).erase binder).contains v = false := by
            cases VarSet.erase_not_contains_imp' (freeVars (.Let rest body)) binder v hrest with
            | inl hf =>
              exact VarSet.erase_not_contains_fwd _ _ _
                (splitWalk_freeVars_not_contains _ (.Let rest body) v hf)
            | inr heq => exact VarSet.erase_contains_false_of_beq _ heq
          simp only [freeVars, freeVarsLet]
          refine VarSet.union_not_contains_fwd _ _ _ harg' ?_
          cases hav : (argVar == v)
          · refine VarSet.erase_not_contains_fwd _ _ _ ?_
            refine VarSet.union_not_contains_fwd _ _ _ ?_ hrest'
            have hne : (VarSet.empty.union (VarSet.singleton argVar)).contains v = false := by
              refine VarSet.union_not_contains_fwd _ _ _ (VarSet.empty_not_contains v) ?_
              rw [VarSet.singleton_contains']; exact hav
            simpa [freeVars] using hne
          · exact VarSet.erase_contains_false_of_beq _ hav
        · have hrhs' := splitWalk_freeVars_not_contains nextUid (.App (.Builtin builtin) arg) v hrhs
          have hrest' : ((freeVars (splitWalk (splitWalk nextUid (.App (.Builtin builtin) arg)).2 (.Let rest body)).1).erase binder).contains v = false := by
            cases VarSet.erase_not_contains_imp' (freeVars (.Let rest body)) binder v hrest with
            | inl hf =>
              exact VarSet.erase_not_contains_fwd _ _ _
                (splitWalk_freeVars_not_contains _ (.Let rest body) v hf)
            | inr heq => exact VarSet.erase_contains_false_of_beq _ heq
          simp only [freeVars, freeVarsLet]
          exact VarSet.union_not_contains_fwd _ _ _ hrhs' hrest'
      · have hrhs' := splitWalk_freeVars_not_contains nextUid rhs v hrhs
        have hrest' : ((freeVars (splitWalk (splitWalk nextUid rhs).2 (.Let rest body)).1).erase binder).contains v = false := by
          cases VarSet.erase_not_contains_imp' (freeVars (.Let rest body)) binder v hrest with
          | inl hf =>
            exact VarSet.erase_not_contains_fwd _ _ _
              (splitWalk_freeVars_not_contains _ (.Let rest body) v hf)
          | inr heq => exact VarSet.erase_contains_false_of_beq _ heq
        simp only [freeVars, freeVarsLet]
        exact VarSet.union_not_contains_fwd _ _ _ hrhs' hrest'
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals first
      | (simp_all only [exprSize, exprSizeBinds]; omega)
      | (simp_all only [exprSize, exprSizeBinds]; have := exprSize_positive rhs; omega)
      | (simp only [exprSize]; omega)

  theorem splitWalkList_freeVars_not_contains (nextUid : Nat) (expressions : List Expr) (v : VarId)
      (h : (freeVarsList expressions).contains v = false) :
      (freeVarsList (splitWalkList nextUid expressions).1).contains v = false := by
    match expressions with
    | [] => simpa [splitWalkList] using h
    | expression :: rest =>
      simp only [splitWalkList, freeVarsList] at h ⊢
      have ⟨he, hrest⟩ := VarSet.union_not_contains' _ _ _ h
      exact VarSet.union_not_contains_fwd _ _ _
        (splitWalk_freeVars_not_contains nextUid expression v he)
        (splitWalkList_freeVars_not_contains _ rest v hrest)
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_positive expression; omega)
end

/-! ## Local UPLC and MIR refinement for splitting -/

theorem openRefines_split_partial_builtin {d : Nat} (b : BuiltinFun) {rem : ExpectedArgs}
    (hea : expectedArgs b = .more .argV rem)
    {ta tb : Term} (hta : closedAt d ta = true) (htb : closedAt (d + 1) tb = true) :
    OpenRefines d
      (.Apply (.Lam 0 tb) (.Apply (.Builtin b) ta))
      (.Apply (.Lam 0 (.Apply (.Lam 0 (renameTerm (shiftRename 2) tb))
        (.Apply (.Builtin b) (.Var 1)))) ta) := by
  intro k j hj ρ₁ ρ₂ henv i hi π₁ π₂ hπ
  have hleft : steps 6 (.compute π₁ ρ₁ (.Apply (.Lam 0 tb) (.Apply (.Builtin b) ta))) =
      .compute (.funV (.VBuiltin b [] (.more .argV rem)) :: .funV (.VLam tb ρ₁) :: π₁) ρ₁ ta := by
    simp only [steps, step, hea]
  have hright : steps 3 (.compute π₂ ρ₂
        (.Apply (.Lam 0 (.Apply (.Lam 0 (renameTerm (shiftRename 2) tb))
          (.Apply (.Builtin b) (.Var 1)))) ta)) =
      .compute (.funV (.VLam (.Apply (.Lam 0 (renameTerm (shiftRename 2) tb))
        (.Apply (.Builtin b) (.Var 1))) ρ₂) :: π₂) ρ₂ ta := rfl
  refine obsRefinesK_of_steps_left hleft <| obsRefinesK_of_steps_right hright <|
    ftlr d ta hta j j (Nat.le_refl _) ρ₁ ρ₂ henv i hi _ _ ?_
  intro j' hj' v₁ v₂ hv
  have hretL : steps 2 (.ret
        (.funV (.VBuiltin b [] (.more .argV rem)) :: .funV (.VLam tb ρ₁) :: π₁) v₁) =
      .compute π₁ (ρ₁.extend (.VBuiltin b [v₁] rem)) tb := by
    simp only [steps, step, ExpectedArgs.head, ExpectedArgs.tail]
  have hretR : steps 10 (.ret
        (.funV (.VLam (.Apply (.Lam 0 (renameTerm (shiftRename 2) tb))
          (.Apply (.Builtin b) (.Var 1))) ρ₂) :: π₂) v₂) =
      .compute π₂ ((ρ₂.extend v₂).extend (.VBuiltin b [v₂] rem))
        (renameTerm (shiftRename 2) tb) := by
    simp only [steps, step, hea, ExpectedArgs.head, ExpectedArgs.tail, CekEnv.extend, CekEnv.lookup]
  refine obsRefinesK_of_steps_left hretL <| obsRefinesK_of_steps_right hretR ?_
  have henv' := envRefinesK_mono (Nat.le_trans hj' hi) henv
  have hbv : ValueRefinesK j' (.VBuiltin b [v₁] rem) (.VBuiltin b [v₂] rem) := by
    cases j' with
    | zero => simp only [ValueRefinesK]; exact ⟨trivial, trivial⟩
    | succ m =>
      simp only [ValueRefinesK]
      exact ⟨trivial, trivial, valueRefinesK_mono (Nat.le_succ m) _ _ hv, trivial⟩
  have hren := renameEnvRefR_extend (is0preserving_shiftRename (Nat.le_refl 1))
    (envRefinesK_to_renameEnvRefR_shift (w := v₂) henv') hbv
  rw [← liftRename_shiftRename (Nat.le_refl 1)]
  exact renameRefinesR (liftRename (shiftRename 1)) (is0preserving_lift _) (d + 1) tb htb
    j' j' (Nat.le_refl _) _ _ hren j' (Nat.le_refl _) π₁ π₂ (stackRefK_mono hj' hπ)

omit sv in
private theorem isSplitBuiltin_expectedArgs {b : BuiltinFun} (hb : isSplitBuiltin b = true) :
    ∃ rem, expectedArgs b = .more .argV rem := by
  cases b <;> simp [isSplitBuiltin] at hb
  all_goals exact ⟨.one .argV, rfl⟩

omit sv in
private theorem lowerTotalExpr_let_two (env : List VarId) (v₁ v₂ : VarId)
    (rhs₁ rhs₂ body : Expr) (er₁ er₂ : Bool) :
    lowerTotalExpr env (.Let [(v₁, rhs₁, er₁), (v₂, rhs₂, er₂)] body) =
      (lowerTotalExpr env rhs₁).bind fun r₁ =>
        (lowerTotalExpr (v₁ :: env) rhs₂).bind fun r₂ =>
          (lowerTotalExpr (v₂ :: v₁ :: env) body).map fun b =>
            .Apply (.Lam 0 (.Apply (.Lam 0 b) r₂)) r₁ := by
  simp only [lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet]
  cases lowerTotal env (expandFix rhs₁) <;>
    cases lowerTotal (v₁ :: env) (expandFix rhs₂) <;>
    cases lowerTotal (v₂ :: v₁ :: env) (expandFix body) <;> rfl

omit sv in
private theorem lowerTotalExpr_builtin (env : List VarId) (b : BuiltinFun) :
    lowerTotalExpr env (.Builtin b) = some (.Builtin b) := by
  simp [lowerTotalExpr, expandFix, lowerTotal]

omit sv in
private theorem lowerTotalExpr_var_head (env : List VarId) (v : VarId) :
    lowerTotalExpr (v :: env) (.Var v) = some (.Var 1) := by
  simp [lowerTotalExpr, expandFix, lowerTotal, envLookupT_cons_self]

theorem mirCtxRefines_splitPartialBuiltin
    (b : BuiltinFun) (hb : isSplitBuiltin b = true)
    (argVar binder : VarId) (arg : Expr) (erased : Bool) (restBody : Expr)
    (hfresh : (freeVars restBody).contains argVar = false) :
    MIRCtxRefines
      (.Let [(binder, .App (.Builtin b) arg, erased)] restBody)
      (.Let [(argVar, arg, false), (binder, .App (.Builtin b) (.Var argVar), erased)] restBody) := by
  obtain ⟨rem, hea⟩ := isSplitBuiltin_expectedArgs hb
  have hfresh' : (freeVars (expandFix restBody)).contains argVar = false :=
    expandFix_freeVars_not_contains restBody argVar hfresh
  have hbody_eq : ∀ env : List VarId,
      lowerTotalExpr (binder :: argVar :: env) restBody =
        (lowerTotalExpr (binder :: env) restBody).map (renameTerm (shiftRename 2)) := by
    intro env
    cases h : lowerTotalExpr (binder :: env) restBody with
    | none =>
      exact lowerTotal_prepend_unused_none_gen [binder] env argVar (expandFix restBody)
        (.inl hfresh') h
    | some tb =>
      exact lowerTotal_prepend_unused_gen [binder] env argVar (expandFix restBody)
        (.inl hfresh') tb h
  refine mirCtxRefines_of_shape
    (fun env => (lowerTotalExpr env arg).bind fun ta =>
      (lowerTotalExpr (binder :: env) restBody).map fun tb => (ta, tb))
    (fun _ a => .Apply (.Lam 0 a.2) (.Apply (.Builtin b) a.1))
    (fun _ a => .Apply (.Lam 0 (.Apply (.Lam 0 (renameTerm (shiftRename 2) a.2))
      (.Apply (.Builtin b) (.Var 1)))) a.1)
    (fun env => ?_) (fun env => ?_) (fun _ a k h => ?_) (fun env a h => ?_)
  · rw [lowerTotalExpr_let_single, lowerTotalExpr_app, lowerTotalExpr_builtin]
    dsimp only
    cases lowerTotalExpr env arg <;> cases lowerTotalExpr (binder :: env) restBody <;> rfl
  · rw [lowerTotalExpr_let_two, lowerTotalExpr_app, lowerTotalExpr_builtin,
      lowerTotalExpr_var_head, hbody_eq env]
    dsimp only
    cases lowerTotalExpr env arg <;> cases lowerTotalExpr (binder :: env) restBody <;> rfl
  · simp only [closedAt, Bool.and_eq_true, Bool.true_and, decide_eq_true_eq] at h ⊢
    refine ⟨⟨?_, by omega⟩, h.2⟩
    refine closedAt_rename (shiftRename 2) a.2 (k + 1) (k + 1 + 1) h.1 fun n hn => ?_
    unfold shiftRename
    split <;> omega
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ta, hta, tb, htb, heq⟩ := h
    cases heq
    exact openRefines_split_partial_builtin b hea (lowerTotalExpr_closedAt hta)
      (by simpa using lowerTotalExpr_closedAt htb)

/-! ## Structural soundness of `splitWalk` and `splitPartialBuiltins` -/

omit sv in
private theorem let_cons_lowerEq (binding : VarId × Expr × Bool)
    (rest : List (VarId × Expr × Bool)) (body : Expr) (env : List VarId) :
    lowerTotalExpr env (.Let (binding :: rest) body) =
      lowerTotalExpr env (.Let [binding] (.Let rest body)) := by
  obtain ⟨v, rhs, er⟩ := binding
  simp only [lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet]

mutual
  theorem splitWalk_refines (nextUid : Nat) (expression : Expr)
      (hfresh : maxUidExpr expression < nextUid) :
      MIRCtxRefines expression (splitWalk nextUid expression).1 := by
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      simp only [splitWalk]; exact mirCtxRefines_refl _
    | .Lam binder body =>
      simp only [splitWalk]
      exact mirCtxRefines_lam (splitWalk_refines nextUid body
        (by simp only [maxUidExpr] at hfresh; omega))
    | .Fix binder body =>
      simp only [splitWalk]
      match body with
      | .Lam param inner =>
        simp only [splitWalk]
        exact mirCtxRefines_fix_lam (splitWalk_refines nextUid inner
          (by simp only [maxUidExpr] at hfresh; omega))
      | .Var _ | .Lit _ | .Builtin _ | .Error | .Fix _ _ | .App _ _ | .Force _ | .Delay _
      | .Constr _ _ | .Case _ _ | .Let _ _ =>
        exact mirCtxRefines_fix_nonlam_lhs fun _ _ h => Expr.noConfusion h
    | .App function argument =>
      simp only [splitWalk]
      have hfn : maxUidExpr function < nextUid := by
        simp only [maxUidExpr] at hfresh; omega
      have harg : maxUidExpr argument < (splitWalk nextUid function).2 := by
        have hle := splitWalk_nextUid_le nextUid function
        simp only [maxUidExpr] at hfresh; omega
      exact mirCtxRefines_app (splitWalk_refines nextUid function hfn)
        (splitWalk_refines _ argument harg)
    | .Force body =>
      simp only [splitWalk]
      exact mirCtxRefines_force (splitWalk_refines nextUid body
        (by simp only [maxUidExpr] at hfresh; exact hfresh))
    | .Delay body =>
      simp only [splitWalk]
      exact mirCtxRefines_delay (splitWalk_refines nextUid body
        (by simp only [maxUidExpr] at hfresh; exact hfresh))
    | .Constr tag [] =>
      simp only [splitWalk, splitWalkList]; exact mirCtxRefines_refl _
    | .Constr tag (field :: rest) =>
      simp only [splitWalk]
      have hrel := splitWalkList_refines nextUid (field :: rest)
        (by simp only [maxUidExpr] at hfresh; exact hfresh)
      cases hres : splitWalkList nextUid (field :: rest) with
      | mk fields' uid' =>
        cases fields' with
        | nil =>
          simp only [splitWalkList] at hres
          cases hres
        | cons f' fs' =>
          rw [hres] at hrel
          exact mirCtxRefines_constr hrel.1 hrel.2
    | .Case scrutinee alternatives =>
      simp only [splitWalk]
      have hscr : maxUidExpr scrutinee < nextUid := by
        simp only [maxUidExpr] at hfresh; omega
      have halts : maxUidExprList alternatives < (splitWalk nextUid scrutinee).2 := by
        have hle := splitWalk_nextUid_le nextUid scrutinee
        simp only [maxUidExpr] at hfresh; omega
      exact mirCtxRefines_case (splitWalk_refines nextUid scrutinee hscr)
        (splitWalkList_refines _ alternatives halts)
    | .Let [] body =>
      simp only [splitWalk]
      exact mirCtxRefines_trans mirCtxRefines_let_nil
        (splitWalk_refines nextUid body (by simp only [maxUidExpr] at hfresh; omega))
    | .Let ((binder, rhs, erased) :: rest) body =>
      have hrhs_uid : maxUidExpr rhs < nextUid := by
        simp only [maxUidExpr, maxUidExprBinds] at hfresh; omega
      have hrest_uid : maxUidExpr (.Let rest body) < nextUid := by
        simp only [maxUidExpr, maxUidExprBinds] at hfresh ⊢; omega
      simp only [splitWalk]
      split
      · next builtin arg hcand =>
        have ⟨hrhs_eq, hb, _⟩ := splitCandidate?_some hcand
        subst hrhs_eq
        split
        · have harg_uid : maxUidExpr arg < nextUid + 1 := by
            simp only [maxUidExpr] at hrhs_uid; omega
          have harg_ref := splitWalk_refines (nextUid + 1) arg harg_uid
          have hrhs_ref : MIRCtxRefines (.App (.Builtin builtin) arg)
              (.App (.Builtin builtin) (splitWalk (nextUid + 1) arg).1) :=
            mirCtxRefines_app (mirCtxRefines_refl _) harg_ref
          have hrest_uid' : maxUidExpr (.Let rest body) < (splitWalk (nextUid + 1) arg).2 :=
            Nat.lt_of_lt_of_le hrest_uid
              (Nat.le_trans (Nat.le_succ nextUid) (splitWalk_nextUid_le (nextUid + 1) arg))
          have hrest_ref := splitWalk_refines (splitWalk (nextUid + 1) arg).2 (.Let rest body)
            hrest_uid'
          let argVar : VarId := { uid := nextUid, origin := .gen, hint := "arg" }
          have hunused_orig : (freeVars (.Let rest body)).contains argVar = false :=
            maxUidExpr_fresh (.Let rest body) argVar (by simp only [argVar]; exact hrest_uid)
          have hunused_split : (freeVars (splitWalk (splitWalk (nextUid + 1) arg).2
              (.Let rest body)).1).contains argVar = false :=
            splitWalk_freeVars_not_contains _ (.Let rest body) argVar hunused_orig
          exact mirCtxRefines_trans (mirCtxRefines_let_rhs_head hrhs_ref) <|
            mirCtxRefines_trans (mirCtxRefines_of_lowerEq (let_cons_lowerEq _ rest body)) <|
            mirCtxRefines_trans (mirCtxRefines_let_body hrest_ref) <|
            mirCtxRefines_splitPartialBuiltin builtin hb argVar binder
              (splitWalk (nextUid + 1) arg).1 erased _ hunused_split
        · have hrhs_ref := splitWalk_refines nextUid (.App (.Builtin builtin) arg) hrhs_uid
          have hrest_uid' :
              maxUidExpr (.Let rest body) < (splitWalk nextUid (.App (.Builtin builtin) arg)).2 :=
            Nat.lt_of_lt_of_le hrest_uid
              (splitWalk_nextUid_le nextUid (.App (.Builtin builtin) arg))
          have hrest_ref :=
            splitWalk_refines (splitWalk nextUid (.App (.Builtin builtin) arg)).2 (.Let rest body)
              hrest_uid'
          exact mirCtxRefines_trans (mirCtxRefines_let_rhs_head hrhs_ref) <|
            mirCtxRefines_trans (mirCtxRefines_of_lowerEq (let_cons_lowerEq _ rest body))
            (mirCtxRefines_let_body hrest_ref)
      · have hrhs_ref := splitWalk_refines nextUid rhs hrhs_uid
        have hrest_uid' : maxUidExpr (.Let rest body) < (splitWalk nextUid rhs).2 :=
          Nat.lt_of_lt_of_le hrest_uid (splitWalk_nextUid_le nextUid rhs)
        have hrest_ref := splitWalk_refines (splitWalk nextUid rhs).2 (.Let rest body) hrest_uid'
        exact mirCtxRefines_trans (mirCtxRefines_let_rhs_head hrhs_ref) <|
          mirCtxRefines_trans (mirCtxRefines_of_lowerEq (let_cons_lowerEq _ rest body))
          (mirCtxRefines_let_body hrest_ref)
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals first
      | (simp_all only [exprSize, exprSizeBinds]; omega)
      | (simp_all only [exprSize, exprSizeBinds]; have := exprSize_positive rhs; omega)
      | (simp only [exprSize]; omega)

  theorem splitWalkList_refines (nextUid : Nat) (expressions : List Expr)
      (hfresh : maxUidExprList expressions < nextUid) :
      ListRel MIRCtxRefines expressions (splitWalkList nextUid expressions).1 := by
    match expressions with
    | [] => simp only [splitWalkList]; trivial
    | expression :: rest =>
      simp only [splitWalkList]
      have he_uid : maxUidExpr expression < nextUid := by
        simp only [maxUidExprList] at hfresh; omega
      have hrest_uid : maxUidExprList rest < (splitWalk nextUid expression).2 := by
        have hle := splitWalk_nextUid_le nextUid expression
        simp only [maxUidExprList] at hfresh; omega
      exact ⟨splitWalk_refines nextUid expression he_uid,
        splitWalkList_refines _ rest hrest_uid⟩
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_positive expression; omega)
end

/-- `splitPartialBuiltins` refines its input under every `SemVariant`. -/
theorem splitPartialBuiltins_refines (expression : Expr) :
    MIRCtxRefines expression (splitPartialBuiltins expression) := by
  unfold splitPartialBuiltins
  dsimp only
  refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines expression) ?_
  split
  · exact splitWalk_refines (maxUidExpr (uniqueOptimizationBinders expression) + 1)
      (uniqueOptimizationBinders expression) (Nat.lt_succ_self _)
  · exact mirCtxRefines_refl _

end Moist.Verified.PartialBuiltinSplit
