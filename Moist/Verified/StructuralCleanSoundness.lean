import Moist.MIR.Optimize.Advanced.StructuralClean
import Moist.Verified.PreLowerSoundness
import Moist.Verified.DCESoundness
import Moist.Verified.ForceDelaySoundness
import Moist.Verified.MIR.Primitives.LetFlattenBody
import Moist.Verified.HygieneSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of `structuralClean` (Pass M29)

Proves `Moist.Verified.StructuralClean.structuralClean_refines :
  MIRCtxRefines e (Moist.MIR.Advanced.structuralClean e)`
for every `SemVariant` (`C` and `E`).

Strategy:
1. Define simultaneous atomic substitution `applySubst σ e` on MIR expressions.
   At root (`σ = []`), `applySubst [] e = e`.
2. Show that under `wellScoped`, binders of `e` avoid all free variables of `e`
   and enclosing binders (`CleanInv`), and `cleanWalk` / `cleanBinds` preserve
   this disjointness (`bindersAvoid`) and free-variable containment.
3. Prove `replaceVar x repl e = (subst x repl e s).1` whenever
   `bindersAvoid (freeVars repl) e = true`, lifting `PreLower.subst_redex_refines`
   to `replaceVar` for atomic `.App (.Lam x body) arg` and `.Let` bindings.
4. Prove `replaceVar b repl (applySubst σ e) = applySubst ((b, repl) :: σ) e`
   when `b` does not occur as a key or free variable in `σ`.
5. Prove by mutual induction on `cleanWalk` / `cleanList` / `cleanBinds` that
   `MIRCtxRefines (applySubst σ e) (cleanWalk σ e)`.
6. Compose with `Hygiene.uniqueOptimizationBinders_refines` for the top-level
   pass `structuralClean`.
-/

namespace Moist.Verified.StructuralClean

open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.StructuralClean
open Moist.Verified.MIR
open Moist.Verified.Equivalence (ListRel)

/-! ## Small `VarSet` and `BEq` helpers -/

omit sv in
private theorem varId_beq_refl (v : VarId) : (v == v) = true := by
  simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by cases v.origin <;> rfl, trivial⟩

omit sv in
private theorem varId_beq_symm {a b : VarId} (h : (a == b) = true) : (b == a) = true := by
  rw [VarId.beq_true_iff] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

omit sv in
private theorem varId_beq_symm_false {a b : VarId} (h : (a == b) = false) : (b == a) = false := by
  cases hba : (b == a)
  · rfl
  · rw [varId_beq_symm hba] at h; exact absurd h (by simp)

omit sv in
private theorem varId_beq_trans {a b c : VarId}
    (h1 : (a == b) = true) (h2 : (b == c) = true) : (a == c) = true := by
  rw [VarId.beq_true_iff] at h1 h2 ⊢
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

omit sv in
private theorem varId_beq_ne_left {a b c : VarId}
    (h1 : (a == b) = true) (h2 : (a == c) = false) : (b == c) = false := by
  cases hbc : (b == c)
  · rfl
  · rw [varId_beq_trans h1 hbc] at h2; exact absurd h2 (by simp)

omit sv in
private theorem varSet_contains_congr (s : VarSet) {a b : VarId}
    (hab : (a == b) = true) : s.contains a = s.contains b := by
  simp only [VarSet.contains]
  congr 1; funext x
  rw [VarId.beq_true_iff] at hab
  show (x.origin == a.origin && x.uid == a.uid) = (x.origin == b.origin && x.uid == b.uid)
  rw [hab.1, hab.2]

omit sv in
private theorem varSet_contains_erase_elim {s : VarSet} {x y : VarId}
    (h : (s.erase x).contains y = true) : s.contains y = true ∧ (x == y) = false := by
  constructor
  · cases hs : s.contains y
    · rw [VarSet.erase_not_contains_fwd s x y hs] at h; cases h
    · rfl
  · cases hxy : (x == y)
    · rfl
    · rw [← varSet_contains_congr _ hxy, VarSet.contains_erase_self] at h; cases h

omit sv in
private theorem varSet_contains_union_elim {s₁ s₂ : VarSet} {y : VarId}
    (h : (s₁.union s₂).contains y = true) : s₁.contains y = true ∨ s₂.contains y = true := by
  cases h1 : s₁.contains y
  · cases h2 : s₂.contains y
    · rw [VarSet.union_not_contains_fwd s₁ s₂ y h1 h2] at h; cases h
    · exact .inr rfl
  · exact .inl rfl

omit sv in
private theorem varSet_erase_contains_of_not_contains {s : VarSet} {x y : VarId}
    (h : (x == y) = true ∨ s.contains y = false) : (s.erase x).contains y = false := by
  rcases h with h | h
  · exact VarSet.erase_self_not_contains _ _ _ h
  · exact VarSet.erase_not_contains_fwd _ _ _ h

omit sv in
private theorem varSet_singleton_contains (x y : VarId) :
    (VarSet.singleton x).contains y = (x == y) := by
  simp [VarSet.singleton, VarSet.contains]

/-! ## `bindersAvoid` helpers -/

omit sv in
mutual
  theorem bindersAvoid_mono {s₁ s₂ : VarSet}
      (hsub : ∀ v, s₁.contains v = true → s₂.contains v = true) :
      ∀ (e : Expr), bindersAvoid s₂ e = true → bindersAvoid s₁ e = true
    | .Var _, _ | .Lit _, _ | .Builtin _, _ | .Error, _ => by simp [bindersAvoid]
    | .Lam x body, h => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨?_, bindersAvoid_mono hsub body h.2⟩
      cases hc : s₁.contains x
      · rfl
      · have := hsub x hc; rw [h.1] at this; exact absurd this (by simp)
    | .Fix f body, h => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨?_, bindersAvoid_mono hsub body h.2⟩
      cases hc : s₁.contains f
      · rfl
      · have := hsub f hc; rw [h.1] at this; exact absurd this (by simp)
    | .App fn arg, h => by
      simp only [bindersAvoid, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_mono hsub fn h.1, bindersAvoid_mono hsub arg h.2⟩
    | .Force inner, h => by
      simp only [bindersAvoid] at h ⊢
      exact bindersAvoid_mono hsub inner h
    | .Delay inner, h => by
      simp only [bindersAvoid] at h ⊢
      exact bindersAvoid_mono hsub inner h
    | .Constr _ args, h => by
      simp only [bindersAvoid] at h ⊢
      exact bindersAvoidList_mono hsub args h
    | .Case scrut alts, h => by
      simp only [bindersAvoid, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_mono hsub scrut h.1, bindersAvoidList_mono hsub alts h.2⟩
    | .Let binds body, h => by
      simp only [bindersAvoid] at h ⊢
      exact bindersAvoidLet_mono hsub binds body h
  termination_by e => sizeOf e

  theorem bindersAvoidList_mono {s₁ s₂ : VarSet}
      (hsub : ∀ v, s₁.contains v = true → s₂.contains v = true) :
      ∀ (es : List Expr), bindersAvoidList s₂ es = true → bindersAvoidList s₁ es = true
    | [], _ => by simp [bindersAvoidList]
    | e :: rest, h => by
      simp only [bindersAvoidList, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_mono hsub e h.1, bindersAvoidList_mono hsub rest h.2⟩
  termination_by es => sizeOf es

  theorem bindersAvoidLet_mono {s₁ s₂ : VarSet}
      (hsub : ∀ v, s₁.contains v = true → s₂.contains v = true) :
      ∀ (binds : List (VarId × Expr × Bool)) (body : Expr),
        bindersAvoidLet s₂ binds body = true → bindersAvoidLet s₁ binds body = true
    | [], body, h => by
      simp only [bindersAvoidLet] at h ⊢
      exact bindersAvoid_mono hsub body h
    | (x, rhs, _) :: rest, body, h => by
      simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨⟨?_, bindersAvoid_mono hsub rhs h.1.2⟩, bindersAvoidLet_mono hsub rest body h.2⟩
      cases hc : s₁.contains x
      · rfl
      · have := hsub x hc; rw [h.1.1] at this; exact absurd this (by simp)
  termination_by binds body => sizeOf binds + sizeOf body
end

omit sv in
mutual
  theorem bindersAvoid_replaceVar {avoid : VarSet} {target : VarId} {repl : Expr}
      (hrepl : bindersAvoid avoid repl = true) :
      ∀ (e : Expr), bindersAvoid avoid e = true →
        bindersAvoid avoid (replaceVar target repl e) = true
    | .Var x, _ => by
      rw [replaceVar]; split
      · exact hrepl
      · simp [bindersAvoid]
    | .Lit _, _ | .Builtin _, _ | .Error, _ => by simp [replaceVar, bindersAvoid]
    | .Lam x body, h => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [replaceVar]; split
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true']; exact h
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨h.1, bindersAvoid_replaceVar hrepl body h.2⟩
    | .Fix f body, h => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [replaceVar]; split
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true']; exact h
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨h.1, bindersAvoid_replaceVar hrepl body h.2⟩
    | .App fn arg, h => by
      simp only [bindersAvoid, replaceVar, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_replaceVar hrepl fn h.1, bindersAvoid_replaceVar hrepl arg h.2⟩
    | .Force inner, h => by
      simp only [bindersAvoid, replaceVar] at h ⊢
      exact bindersAvoid_replaceVar hrepl inner h
    | .Delay inner, h => by
      simp only [bindersAvoid, replaceVar] at h ⊢
      exact bindersAvoid_replaceVar hrepl inner h
    | .Constr _ args, h => by
      simp only [bindersAvoid, replaceVar] at h ⊢
      exact bindersAvoidList_replaceVar hrepl args h
    | .Case scrut alts, h => by
      simp only [bindersAvoid, replaceVar, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_replaceVar hrepl scrut h.1, bindersAvoidList_replaceVar hrepl alts h.2⟩
    | .Let binds body, h => by
      rw [replaceVar, bindersAvoid]; rw [bindersAvoid] at h
      exact bindersAvoidLet_replaceVar hrepl binds body h
  termination_by e => sizeOf e

  theorem bindersAvoidList_replaceVar {avoid : VarSet} {target : VarId} {repl : Expr}
      (hrepl : bindersAvoid avoid repl = true) :
      ∀ (es : List Expr), bindersAvoidList avoid es = true →
        bindersAvoidList avoid (replaceVarList target repl es) = true
    | [], _ => by simp [replaceVarList, bindersAvoidList]
    | e :: rest, h => by
      simp only [bindersAvoidList, replaceVarList, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_replaceVar hrepl e h.1, bindersAvoidList_replaceVar hrepl rest h.2⟩
  termination_by es => sizeOf es

  theorem bindersAvoidLet_replaceVar {avoid : VarSet} {target : VarId} {repl : Expr}
      (hrepl : bindersAvoid avoid repl = true) :
      ∀ (binds : List (VarId × Expr × Bool)) (body : Expr),
        bindersAvoidLet avoid binds body = true →
        bindersAvoidLet avoid (replaceVarLet target repl binds body).1
          (replaceVarLet target repl binds body).2 = true
    | [], body, h => by
      simp only [bindersAvoidLet] at h
      rw [replaceVarLet]; simp only [bindersAvoidLet]
      exact bindersAvoid_replaceVar hrepl body h
    | (x, rhs, er) :: rest, body, h => by
      simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [replaceVarLet]; dsimp only
      split
      · simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨h.1.1, bindersAvoid_replaceVar hrepl rhs h.1.2⟩, h.2⟩
      · simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨h.1.1, bindersAvoid_replaceVar hrepl rhs h.1.2⟩,
          bindersAvoidLet_replaceVar hrepl rest body h.2⟩
  termination_by binds body => sizeOf binds + sizeOf body
end

omit sv in
private theorem bindersAvoidLet_append (avoid : VarSet) :
    ∀ (b₁ b₂ : List (VarId × Expr × Bool)) (suffix : Expr),
      bindersAvoidLet avoid b₁ (.Let b₂ suffix) = true →
      bindersAvoid avoid (.Let b₂ suffix) = true →
      bindersAvoidLet avoid (b₁ ++ b₂) suffix = true
  | [], _, _, _, h2 => by simpa [bindersAvoid] using h2
  | (x, rhs, er) :: rest, b₂, suffix, h1, h2 => by
    simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true'] at h1
    simp only [List.cons_append, bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨h1.1, bindersAvoidLet_append avoid rest b₂ suffix h1.2 h2⟩

omit sv in
theorem bindersAvoid_mkLet (avoid : VarSet) (binds : List (VarId × Expr × Bool)) (body : Expr)
    (hb : bindersAvoidLet avoid binds body = true) (hbody : bindersAvoid avoid body = true) :
    bindersAvoid avoid (mkLet binds body) = true := by
  cases binds with
  | nil => simpa [mkLet] using hbody
  | cons hd tl =>
    cases body with
    | Let more suffix =>
      simp only [mkLet, bindersAvoid]
      exact bindersAvoidLet_append avoid (hd :: tl) more suffix hb hbody
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ =>
      simpa [mkLet, bindersAvoid] using hb

/-! ## `replaceVar` agrees with capture-avoiding `subst` when binders avoid `freeVars repl` -/

omit sv in
mutual
  theorem replaceVar_eq_subst (target : VarId) (repl : Expr) :
      ∀ (e : Expr) (s : FreshState),
        bindersAvoid (freeVars repl) e = true →
        (subst target repl e s).1 = replaceVar target repl e
    | .Var x, s, _ => by rw [subst, replaceVar]; rfl
    | .Lit c, s, _ => by rw [subst, replaceVar]; rfl
    | .Builtin b, s, _ => by rw [subst, replaceVar]; rfl
    | .Error, s, _ => by rw [subst, replaceVar]; rfl
    | .Lam x body, s, hav => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at hav
      rw [subst, replaceVar]
      split
      · rfl
      · simp only [hav.1, Bool.false_eq_true, ↓reduceIte, bind, pure, StateT.bind, StateT.pure]
        cases hsub : subst target repl body s with
        | mk b' s' =>
          have ih := replaceVar_eq_subst target repl body s hav.2
          rw [hsub] at ih
          dsimp only at ih
          rw [ih]
    | .Fix f body, s, hav => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at hav
      rw [subst, replaceVar]
      split
      · rfl
      · simp only [hav.1, Bool.false_eq_true, ↓reduceIte, bind, pure, StateT.bind, StateT.pure]
        cases hsub : subst target repl body s with
        | mk b' s' =>
          have ih := replaceVar_eq_subst target repl body s hav.2
          rw [hsub] at ih
          dsimp only at ih
          rw [ih]
    | .App fn arg, s, hav => by
      simp only [bindersAvoid, Bool.and_eq_true] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.subst_app, replaceVar]
      rw [replaceVar_eq_subst target repl fn s hav.1,
        replaceVar_eq_subst target repl arg (subst target repl fn s).2 hav.2]
    | .Force inner, s, hav => by
      rw [bindersAvoid] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.subst_force, replaceVar]
      rw [replaceVar_eq_subst target repl inner s hav]
    | .Delay inner, s, hav => by
      rw [bindersAvoid] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.subst_delay, replaceVar]
      rw [replaceVar_eq_subst target repl inner s hav]
    | .Constr tag args, s, hav => by
      rw [bindersAvoid] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.subst_constr, replaceVar]
      rw [replaceVarList_eq_subst target repl args s hav]
    | .Case scrut alts, s, hav => by
      simp only [bindersAvoid, Bool.and_eq_true] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.subst_case, replaceVar]
      rw [replaceVar_eq_subst target repl scrut s hav.1,
        replaceVarList_eq_subst target repl alts (subst target repl scrut s).2 hav.2]
    | .Let binds body, s, hav => by
      rw [bindersAvoid] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.subst_let, replaceVar]
      have h := replaceVarLet_eq_subst target repl binds body s hav
      rw [h]
  termination_by e => e.nodes
  decreasing_by all_goals (simp_wf; try (first | omega | (simp_all; done)))

  theorem replaceVarList_eq_subst (target : VarId) (repl : Expr) :
      ∀ (es : List Expr) (s : FreshState),
        bindersAvoidList (freeVars repl) es = true →
        (substList target repl es s).1 = replaceVarList target repl es
    | [], s, _ => by rw [substList, replaceVarList]; rfl
    | e :: rest, s, hav => by
      simp only [bindersAvoidList, Bool.and_eq_true] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.substList_cons, replaceVarList]
      rw [replaceVar_eq_subst target repl e s hav.1,
        replaceVarList_eq_subst target repl rest (subst target repl e s).2 hav.2]
  termination_by es => Expr.nodesList es
  decreasing_by all_goals (simp_wf; try (first | omega | (simp_all; done)))

  theorem replaceVarLet_eq_subst (target : VarId) (repl : Expr) :
      ∀ (binds : List (VarId × Expr × Bool)) (body : Expr) (s : FreshState),
        bindersAvoidLet (freeVars repl) binds body = true →
        (substLet target repl (freeVars repl) binds body s).1 = replaceVarLet target repl binds body
    | [], body, s, hav => by
      rw [bindersAvoidLet] at hav
      rw [Moist.Verified.InlineSoundness.SubstCommute.substLet_nil, replaceVarLet]
      rw [replaceVar_eq_subst target repl body s hav]
    | (x, rhs, er) :: rest, body, s, hav => by
      simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true'] at hav
      rw [substLet, replaceVarLet]
      simp only [bind, pure, StateT.bind, StateT.pure]
      cases hsub : subst target repl rhs s with
      | mk rhs' s1 =>
        have ihr := replaceVar_eq_subst target repl rhs s hav.1.2
        rw [hsub] at ihr
        dsimp only at ihr ⊢
        cases hxt : (x == target)
        · simp only [hxt, hav.1.1, Bool.false_eq_true, ↓reduceIte, bind, pure, StateT.bind, StateT.pure]
          cases hsub2 : substLet target repl (freeVars repl) rest body s1 with
          | mk p s2 =>
            have iht := replaceVarLet_eq_subst target repl rest body s1 hav.2
            rw [hsub2] at iht
            dsimp only at iht ⊢
            rw [ihr, iht]
        · simp only [hxt, ↓reduceIte, pure, StateT.pure, ihr]
  termination_by binds body => Expr.nodesBinds binds + body.nodes
  decreasing_by all_goals (simp_wf; try (first | omega | (simp_all; done)))
end

/-! ## Atomic beta and let-substitution refinement rules -/

theorem subst_atom_app_refines {x : VarId} {body arg : Expr}
    (hatom : arg.isAtom = true)
    (hav : bindersAvoid (freeVars arg) body = true) :
    MIRCtxRefines (.App (.Lam x body) arg) (replaceVar x arg body) := by
  let s : FreshState := ⟨max (max (maxUidExpr body) (maxUidExpr arg)) x.uid + 1⟩
  have h := PreLower.subst_redex_refines (s := s) (PreLower.app_lam_shape x body arg)
    (by simp [s]; omega) (by simp [s]; omega) (by simp [s]; omega)
    (.inl (PreLower.isTotal_of_atom hatom))
  rwa [replaceVar_eq_subst x arg body s hav] at h

theorem subst_atom_let_refines {x : VarId} {rhs : Expr} {er : Bool}
    {rest : List (VarId × Expr × Bool)} {body : Expr}
    (hatom : rhs.isAtom = true)
    (hav : bindersAvoid (freeVars rhs) (.Let rest body) = true) :
    MIRCtxRefines (.Let ((x, rhs, er) :: rest) body) (replaceVar x rhs (.Let rest body)) := by
  let s : FreshState := ⟨max (max (maxUidExpr (.Let rest body)) (maxUidExpr rhs)) x.uid + 1⟩
  have h := PreLower.subst_redex_refines (s := s) (PreLower.let_cons_shape x rhs er rest body)
    (by simp [s]; omega) (by simp [s]; omega) (by simp [s]; omega)
    (.inl (PreLower.isTotal_of_atom hatom))
  rwa [replaceVar_eq_subst x rhs (.Let rest body) s hav] at h

/-! ## Simultaneous atomic substitution `applySubst` -/

omit sv in
mutual
  def applySubst (σ : List (VarId × Expr)) : Expr → Expr
    | .Var x => lookupSubst σ x
    | .Lit c => .Lit c
    | .Builtin b => .Builtin b
    | .Error => .Error
    | .Lam x body => .Lam x (applySubst (dropSubst x σ) body)
    | .Fix f body => .Fix f (applySubst (dropSubst f σ) body)
    | .App fn arg => .App (applySubst σ fn) (applySubst σ arg)
    | .Force inner => .Force (applySubst σ inner)
    | .Delay inner => .Delay (applySubst σ inner)
    | .Constr tag args => .Constr tag (applySubstList σ args)
    | .Case scrut alts => .Case (applySubst σ scrut) (applySubstList σ alts)
    | .Let binds body =>
      let (binds', body') := applySubstLet σ binds body
      .Let binds' body'
  termination_by e => sizeOf e

  def applySubstList (σ : List (VarId × Expr)) : List Expr → List Expr
    | [] => []
    | e :: rest => applySubst σ e :: applySubstList σ rest
  termination_by es => sizeOf es

  def applySubstLet (σ : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → Expr → List (VarId × Expr × Bool) × Expr
    | [], body => ([], applySubst σ body)
    | (x, rhs, er) :: rest, body =>
      let rhs' := applySubst σ rhs
      let (rest', body') := applySubstLet (dropSubst x σ) rest body
      ((x, rhs', er) :: rest', body')
  termination_by binds body => sizeOf binds + sizeOf body
end

omit sv in
private theorem dropSubst_nil (x : VarId) : dropSubst x [] = [] := rfl

omit sv in
mutual
  theorem applySubst_nil : ∀ (e : Expr), applySubst [] e = e
    | .Var _ => by simp [applySubst, lookupSubst]
    | .Lit _ => by simp [applySubst]
    | .Builtin _ => by simp [applySubst]
    | .Error => by simp [applySubst]
    | .Lam x body => by simp [applySubst, dropSubst_nil, applySubst_nil body]
    | .Fix f body => by simp [applySubst, dropSubst_nil, applySubst_nil body]
    | .App fn arg => by simp [applySubst, applySubst_nil fn, applySubst_nil arg]
    | .Force inner => by simp [applySubst, applySubst_nil inner]
    | .Delay inner => by simp [applySubst, applySubst_nil inner]
    | .Constr tag args => by simp [applySubst, applySubstList_nil args]
    | .Case scrut alts => by simp [applySubst, applySubst_nil scrut, applySubstList_nil alts]
    | .Let binds body => by
      simp only [applySubst]
      have h := applySubstLet_nil binds body
      rw [h]
  termination_by e => sizeOf e

  theorem applySubstList_nil : ∀ (es : List Expr), applySubstList [] es = es
    | [] => by simp [applySubstList]
    | e :: rest => by simp [applySubstList, applySubst_nil e, applySubstList_nil rest]
  termination_by es => sizeOf es

  theorem applySubstLet_nil :
      ∀ (binds : List (VarId × Expr × Bool)) (body : Expr),
        applySubstLet [] binds body = (binds, body)
    | [], body => by simp [applySubstLet, applySubst_nil body]
    | (x, rhs, er) :: rest, body => by
      simp only [applySubstLet, dropSubst_nil, applySubst_nil rhs, applySubstLet_nil rest body]
  termination_by binds body => sizeOf binds + sizeOf body
end

omit sv in
private theorem dropSubst_cons_eq (x b : VarId) (repl : Expr) (σ : List (VarId × Expr))
    (h : (x == b) = true) : dropSubst x ((b, repl) :: σ) = dropSubst x σ := by
  simp only [dropSubst, List.filter_cons]
  have hbx : (b == x) = true := varId_beq_symm h
  simp [hbx]

omit sv in
private theorem dropSubst_cons_ne (x b : VarId) (repl : Expr) (σ : List (VarId × Expr))
    (h : (x == b) = false) : dropSubst x ((b, repl) :: σ) = (b, repl) :: dropSubst x σ := by
  simp only [dropSubst, List.filter_cons]
  have hbx : (b == x) = false := varId_beq_symm_false h
  simp [hbx]

omit sv in
private theorem dropSubst_mem {x : VarId} {σ : List (VarId × Expr)} {p : VarId × Expr}
    (hp : p ∈ dropSubst x σ) : p ∈ σ :=
  (List.mem_filter.mp hp).1

omit sv in
private theorem dropSubst_noop {x : VarId} :
    ∀ (σ : List (VarId × Expr)), (∀ p ∈ σ, (p.1 == x) = false) → dropSubst x σ = σ
  | [], _ => rfl
  | p :: rest, h => by
    simp only [dropSubst, List.filter_cons, h p (.head _), Bool.not_false, ↓reduceIte]
    congr 1
    exact dropSubst_noop rest (fun q hq => h q (.tail _ hq))

omit sv in
mutual
  theorem replaceVar_not_free (b : VarId) (repl : Expr) :
      ∀ (e : Expr), (freeVars e).contains b = false → replaceVar b repl e = e
    | .Var x, h => by
      simp only [freeVars, varSet_singleton_contains] at h
      simp [replaceVar, h]
    | .Lit _, _ | .Builtin _, _ | .Error, _ => by simp [replaceVar]
    | .Lam x body, h => by
      simp only [freeVars] at h
      rw [replaceVar]
      cases hxb : (x == b)
      · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
        have hbody : (freeVars body).contains b = false := by
          cases hb : (freeVars body).contains b
          · rfl
          · have := VarSet.contains_erase_ne (freeVars body) x b hxb hb
            rw [this] at h; cases h
        rw [replaceVar_not_free b repl body hbody]
      · simp only [hxb, ↓reduceIte]
    | .Fix f body, h => by
      simp only [freeVars] at h
      rw [replaceVar]
      cases hfb : (f == b)
      · simp only [hfb, Bool.false_eq_true, ↓reduceIte]
        have hbody : (freeVars body).contains b = false := by
          cases hb : (freeVars body).contains b
          · rfl
          · have := VarSet.contains_erase_ne (freeVars body) f b hfb hb
            rw [this] at h; cases h
        rw [replaceVar_not_free b repl body hbody]
      · simp only [hfb, ↓reduceIte]
    | .App fn arg, h => by
      simp only [freeVars] at h
      have h1 : (freeVars fn).contains b = false := by
        cases hc : (freeVars fn).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at h; cases h
      have h2 : (freeVars arg).contains b = false := by
        cases hc : (freeVars arg).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at h; cases h
      simp [replaceVar, replaceVar_not_free b repl fn h1, replaceVar_not_free b repl arg h2]
    | .Force inner, h => by
      simp only [freeVars] at h
      simp [replaceVar, replaceVar_not_free b repl inner h]
    | .Delay inner, h => by
      simp only [freeVars] at h
      simp [replaceVar, replaceVar_not_free b repl inner h]
    | .Constr tag args, h => by
      simp only [freeVars] at h
      simp only [replaceVar]
      congr 1
      exact replaceVarList_not_free b repl args h
    | .Case scrut alts, h => by
      simp only [freeVars] at h
      have h1 : (freeVars scrut).contains b = false := by
        cases hc : (freeVars scrut).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at h; cases h
      have h2 : (freeVarsList alts).contains b = false := by
        cases hc : (freeVarsList alts).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at h; cases h
      simp [replaceVar, replaceVar_not_free b repl scrut h1, replaceVarList_not_free b repl alts h2]
    | .Let binds body, h => by
      simp only [freeVars] at h
      simp only [replaceVar]
      have hl := replaceVarLet_not_free b repl binds body h
      rw [hl]
  termination_by e => sizeOf e

  theorem replaceVarList_not_free (b : VarId) (repl : Expr) :
      ∀ (es : List Expr), (freeVarsList es).contains b = false → replaceVarList b repl es = es
    | [], _ => by simp [replaceVarList]
    | e :: rest, h => by
      simp only [freeVarsList] at h
      have h1 : (freeVars e).contains b = false := by
        cases hc : (freeVars e).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at h; cases h
      have h2 : (freeVarsList rest).contains b = false := by
        cases hc : (freeVarsList rest).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at h; cases h
      simp [replaceVarList, replaceVar_not_free b repl e h1, replaceVarList_not_free b repl rest h2]
  termination_by es => sizeOf es

  theorem replaceVarLet_not_free (b : VarId) (repl : Expr) :
      ∀ (binds : List (VarId × Expr × Bool)) (body : Expr),
        (freeVarsLet binds body).contains b = false → replaceVarLet b repl binds body = (binds, body)
    | [], body, h => by
      simp only [freeVarsLet] at h
      simp [replaceVarLet, replaceVar_not_free b repl body h]
    | (x, rhs, er) :: rest, body, h => by
      simp only [freeVarsLet] at h
      have h1 : (freeVars rhs).contains b = false := by
        cases hc : (freeVars rhs).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at h; cases h
      have h2 : ((freeVarsLet rest body).erase x).contains b = false := by
        cases hc : ((freeVarsLet rest body).erase x).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at h; cases h
      rw [replaceVarLet, replaceVar_not_free b repl rhs h1]
      dsimp only
      cases hxb : (x == b)
      · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
        have hrest : (freeVarsLet rest body).contains b = false := by
          cases hc : (freeVarsLet rest body).contains b
          · rfl
          · rw [VarSet.contains_erase_ne _ x b hxb hc] at h2; cases h2
        rw [replaceVarLet_not_free b repl rest body hrest]
      · simp only [hxb, ↓reduceIte]
  termination_by binds body => sizeOf binds + sizeOf body
end

omit sv in
private theorem lookupSubst_none_of_not_mem (σ : List (VarId × Expr)) (x b : VarId)
    (hnb : ∀ p ∈ σ, (p.1 == b) = false) (hxb : (x == b) = true) :
    lookupSubst σ x = .Var x := by
  unfold lookupSubst
  cases hf : σ.find? (fun entry => entry.1 == x) with
  | none => rfl
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpx : (p.1 == x) = true := by simpa using List.find?_some hf
    have hpb : (p.1 == b) = true := varId_beq_trans hpx hxb
    rw [hnb p hmem] at hpb; cases hpb

omit sv in
mutual
  theorem replaceVar_applySubst (b : VarId) (repl : Expr) :
      ∀ (σ : List (VarId × Expr)) (e : Expr),
        (∀ p ∈ σ, (p.1 == b) = false) →
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        replaceVar b repl (applySubst σ e) = applySubst ((b, repl) :: σ) e
    | σ, .Var x, hnb, hfv => by
      simp only [applySubst]
      cases hxb : (x == b)
      · unfold lookupSubst
        simp only [List.find?_cons, varId_beq_symm_false hxb, Bool.false_eq_true, ↓reduceIte]
        cases hf : σ.find? (fun entry => entry.1 == x) with
        | none =>
          simp only [replaceVar, hxb, Bool.false_eq_true, ↓reduceIte]
        | some p =>
          exact replaceVar_not_free b repl p.2 (hfv p (List.mem_of_find?_eq_some hf))
      · rw [lookupSubst_none_of_not_mem σ x b hnb hxb]
        simp only [replaceVar, hxb, ↓reduceIte]
        unfold lookupSubst
        simp [varId_beq_symm hxb]
    | _, .Lit _, _, _ | _, .Builtin _, _, _ | _, .Error, _, _ => by simp [applySubst, replaceVar]
    | σ, .Lam x body, hnb, hfv => by
      simp only [applySubst, replaceVar]
      cases hxb : (x == b)
      · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
        rw [dropSubst_cons_ne x b repl σ hxb]
        congr 1
        exact replaceVar_applySubst b repl (dropSubst x σ) body
          (fun p hp => hnb p (dropSubst_mem hp)) (fun p hp => hfv p (dropSubst_mem hp))
      · simp only [hxb, ↓reduceIte, dropSubst_cons_eq x b repl σ hxb]
    | σ, .Fix f body, hnb, hfv => by
      simp only [applySubst, replaceVar]
      cases hfb : (f == b)
      · simp only [hfb, Bool.false_eq_true, ↓reduceIte]
        rw [dropSubst_cons_ne f b repl σ hfb]
        congr 1
        exact replaceVar_applySubst b repl (dropSubst f σ) body
          (fun p hp => hnb p (dropSubst_mem hp)) (fun p hp => hfv p (dropSubst_mem hp))
      · simp only [hfb, ↓reduceIte, dropSubst_cons_eq f b repl σ hfb]
    | σ, .App fn arg, hnb, hfv => by
      simp only [applySubst, replaceVar]
      rw [replaceVar_applySubst b repl σ fn hnb hfv,
        replaceVar_applySubst b repl σ arg hnb hfv]
    | σ, .Force inner, hnb, hfv => by
      simp only [applySubst, replaceVar]
      rw [replaceVar_applySubst b repl σ inner hnb hfv]
    | σ, .Delay inner, hnb, hfv => by
      simp only [applySubst, replaceVar]
      rw [replaceVar_applySubst b repl σ inner hnb hfv]
    | σ, .Constr tag args, hnb, hfv => by
      simp only [applySubst, replaceVar]
      congr 1
      exact replaceVarList_applySubst b repl σ args hnb hfv
    | σ, .Case scrut alts, hnb, hfv => by
      simp only [applySubst, replaceVar]
      rw [replaceVar_applySubst b repl σ scrut hnb hfv,
        replaceVarList_applySubst b repl σ alts hnb hfv]
    | σ, .Let binds body, hnb, hfv => by
      simp only [applySubst, replaceVar]
      have h := replaceVarLet_applySubst b repl σ binds body hnb hfv
      rw [h]
  termination_by _ e => sizeOf e

  theorem replaceVarList_applySubst (b : VarId) (repl : Expr) :
      ∀ (σ : List (VarId × Expr)) (es : List Expr),
        (∀ p ∈ σ, (p.1 == b) = false) →
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        replaceVarList b repl (applySubstList σ es) = applySubstList ((b, repl) :: σ) es
    | _, [], _, _ => by simp [applySubstList, replaceVarList]
    | σ, e :: rest, hnb, hfv => by
      simp only [applySubstList, replaceVarList]
      rw [replaceVar_applySubst b repl σ e hnb hfv,
        replaceVarList_applySubst b repl σ rest hnb hfv]
  termination_by _ es => sizeOf es

  theorem replaceVarLet_applySubst (b : VarId) (repl : Expr) :
      ∀ (σ : List (VarId × Expr)) (binds : List (VarId × Expr × Bool)) (body : Expr),
        (∀ p ∈ σ, (p.1 == b) = false) →
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        replaceVarLet b repl (applySubstLet σ binds body).1 (applySubstLet σ binds body).2 =
          applySubstLet ((b, repl) :: σ) binds body
    | σ, [], body, hnb, hfv => by
      simp only [applySubstLet, replaceVarLet]
      rw [replaceVar_applySubst b repl σ body hnb hfv]
    | σ, (x, rhs, er) :: rest, body, hnb, hfv => by
      simp only [applySubstLet, replaceVarLet]
      rw [replaceVar_applySubst b repl σ rhs hnb hfv]
      cases hxb : (x == b)
      · simp only [hxb, Bool.false_eq_true, ↓reduceIte, dropSubst_cons_ne x b repl σ hxb]
        rw [replaceVarLet_applySubst b repl (dropSubst x σ) rest body
          (fun p hp => hnb p (dropSubst_mem hp)) (fun p hp => hfv p (dropSubst_mem hp))]
      · simp only [hxb, ↓reduceIte, dropSubst_cons_eq x b repl σ hxb]
  termination_by _ binds body => sizeOf binds + sizeOf body
end

/-! ## Free-variable & binder-hygiene invariants of `applySubst`, `wellScopedAux`, and `cleanWalk` -/

omit sv in
mutual
  theorem freeVars_applySubst_not_contains (b : VarId) :
      ∀ (σ : List (VarId × Expr)) (e : Expr),
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        (freeVars e).contains b = false →
        (freeVars (applySubst σ e)).contains b = false
    | σ, .Var x, hfv, he => by
      simp only [applySubst]
      unfold lookupSubst
      cases hf : σ.find? (fun entry => entry.1 == x) with
      | none => exact he
      | some p => exact hfv p (List.mem_of_find?_eq_some hf)
    | _, .Lit _, _, _ | _, .Builtin _, _, _ | _, .Error, _, _ => by simp [applySubst, freeVars]
    | σ, .Lam x body, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      cases hxb : (x == b)
      · refine varSet_erase_contains_of_not_contains (.inr ?_)
        have hbody : (freeVars body).contains b = false := by
          cases hc : (freeVars body).contains b
          · rfl
          · rw [VarSet.contains_erase_ne _ x b hxb hc] at he; cases he
        exact freeVars_applySubst_not_contains b (dropSubst x σ) body
          (fun p hp => hfv p (dropSubst_mem hp)) hbody
      · exact varSet_erase_contains_of_not_contains (.inl hxb)
    | σ, .Fix f body, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      cases hfb : (f == b)
      · refine varSet_erase_contains_of_not_contains (.inr ?_)
        have hbody : (freeVars body).contains b = false := by
          cases hc : (freeVars body).contains b
          · rfl
          · rw [VarSet.contains_erase_ne _ f b hfb hc] at he; cases he
        exact freeVars_applySubst_not_contains b (dropSubst f σ) body
          (fun p hp => hfv p (dropSubst_mem hp)) hbody
      · exact varSet_erase_contains_of_not_contains (.inl hfb)
    | σ, .App fn arg, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      have h1 : (freeVars fn).contains b = false := by
        cases hc : (freeVars fn).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at he; cases he
      have h2 : (freeVars arg).contains b = false := by
        cases hc : (freeVars arg).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at he; cases he
      exact VarSet.union_not_contains_fwd _ _ _
        (freeVars_applySubst_not_contains b σ fn hfv h1)
        (freeVars_applySubst_not_contains b σ arg hfv h2)
    | σ, .Force inner, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      exact freeVars_applySubst_not_contains b σ inner hfv he
    | σ, .Delay inner, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      exact freeVars_applySubst_not_contains b σ inner hfv he
    | σ, .Constr tag args, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      exact freeVarsList_applySubst_not_contains b σ args hfv he
    | σ, .Case scrut alts, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      have h1 : (freeVars scrut).contains b = false := by
        cases hc : (freeVars scrut).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at he; cases he
      have h2 : (freeVarsList alts).contains b = false := by
        cases hc : (freeVarsList alts).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at he; cases he
      exact VarSet.union_not_contains_fwd _ _ _
        (freeVars_applySubst_not_contains b σ scrut hfv h1)
        (freeVarsList_applySubst_not_contains b σ alts hfv h2)
    | σ, .Let binds body, hfv, he => by
      simp only [applySubst, freeVars] at he ⊢
      exact freeVarsLet_applySubst_not_contains b σ binds body hfv he
  termination_by _ e => sizeOf e

  theorem freeVarsList_applySubst_not_contains (b : VarId) :
      ∀ (σ : List (VarId × Expr)) (es : List Expr),
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        (freeVarsList es).contains b = false →
        (freeVarsList (applySubstList σ es)).contains b = false
    | _, [], _, _ => by simp [applySubstList, freeVarsList]
    | σ, e :: rest, hfv, he => by
      simp only [applySubstList, freeVarsList] at he ⊢
      have h1 : (freeVars e).contains b = false := by
        cases hc : (freeVars e).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at he; cases he
      have h2 : (freeVarsList rest).contains b = false := by
        cases hc : (freeVarsList rest).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at he; cases he
      exact VarSet.union_not_contains_fwd _ _ _
        (freeVars_applySubst_not_contains b σ e hfv h1)
        (freeVarsList_applySubst_not_contains b σ rest hfv h2)
  termination_by _ es => sizeOf es

  theorem freeVarsLet_applySubst_not_contains (b : VarId) :
      ∀ (σ : List (VarId × Expr)) (binds : List (VarId × Expr × Bool)) (body : Expr),
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        (freeVarsLet binds body).contains b = false →
        (freeVarsLet (applySubstLet σ binds body).1 (applySubstLet σ binds body).2).contains b = false
    | σ, [], body, hfv, he => by
      simp only [applySubstLet, freeVarsLet] at he ⊢
      exact freeVars_applySubst_not_contains b σ body hfv he
    | σ, (x, rhs, er) :: rest, body, hfv, he => by
      simp only [applySubstLet, freeVarsLet] at he ⊢
      have h1 : (freeVars rhs).contains b = false := by
        cases hc : (freeVars rhs).contains b
        · rfl
        · rw [VarSet.contains_union_left _ _ _ hc] at he; cases he
      have h2 : ((freeVarsLet rest body).erase x).contains b = false := by
        cases hc : ((freeVarsLet rest body).erase x).contains b
        · rfl
        · rw [VarSet.contains_union_right _ _ _ hc] at he; cases he
      refine VarSet.union_not_contains_fwd _ _ _
        (freeVars_applySubst_not_contains b σ rhs hfv h1) ?_
      cases hxb : (x == b)
      · refine varSet_erase_contains_of_not_contains (.inr ?_)
        have hrest : (freeVarsLet rest body).contains b = false := by
          cases hc : (freeVarsLet rest body).contains b
          · rfl
          · rw [VarSet.contains_erase_ne _ x b hxb hc] at h2; cases h2
        exact freeVarsLet_applySubst_not_contains b (dropSubst x σ) rest body
          (fun p hp => hfv p (dropSubst_mem hp)) hrest
      · exact varSet_erase_contains_of_not_contains (.inl hxb)
  termination_by _ binds body => sizeOf binds + sizeOf body
end

omit sv in
mutual
  theorem bindersAvoid_applySubst (avoid : VarSet) :
      ∀ (σ : List (VarId × Expr)) (e : Expr),
        (∀ p ∈ σ, bindersAvoid avoid p.2 = true) →
        bindersAvoid avoid e = true →
        bindersAvoid avoid (applySubst σ e) = true
    | σ, .Var x, hσ, _ => by
      simp only [applySubst]
      unfold lookupSubst
      cases hf : σ.find? (fun entry => entry.1 == x) with
      | none => simp [bindersAvoid]
      | some p => exact hσ p (List.mem_of_find?_eq_some hf)
    | _, .Lit _, _, _ | _, .Builtin _, _, _ | _, .Error, _, _ => by simp [applySubst, bindersAvoid]
    | σ, .Lam x body, hσ, h => by
      simp only [applySubst, bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1, bindersAvoid_applySubst avoid (dropSubst x σ) body
        (fun p hp => hσ p (dropSubst_mem hp)) h.2⟩
    | σ, .Fix f body, hσ, h => by
      simp only [applySubst, bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨h.1, bindersAvoid_applySubst avoid (dropSubst f σ) body
        (fun p hp => hσ p (dropSubst_mem hp)) h.2⟩
    | σ, .App fn arg, hσ, h => by
      simp only [applySubst, bindersAvoid, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_applySubst avoid σ fn hσ h.1,
        bindersAvoid_applySubst avoid σ arg hσ h.2⟩
    | σ, .Force inner, hσ, h => by
      simp only [applySubst, bindersAvoid] at h ⊢
      exact bindersAvoid_applySubst avoid σ inner hσ h
    | σ, .Delay inner, hσ, h => by
      simp only [applySubst, bindersAvoid] at h ⊢
      exact bindersAvoid_applySubst avoid σ inner hσ h
    | σ, .Constr tag args, hσ, h => by
      simp only [applySubst, bindersAvoid] at h ⊢
      exact bindersAvoidList_applySubst avoid σ args hσ h
    | σ, .Case scrut alts, hσ, h => by
      simp only [applySubst, bindersAvoid, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_applySubst avoid σ scrut hσ h.1,
        bindersAvoidList_applySubst avoid σ alts hσ h.2⟩
    | σ, .Let binds body, hσ, h => by
      simp only [applySubst, bindersAvoid] at h ⊢
      exact bindersAvoidLet_applySubst avoid σ binds body hσ h
  termination_by _ e => sizeOf e

  theorem bindersAvoidList_applySubst (avoid : VarSet) :
      ∀ (σ : List (VarId × Expr)) (es : List Expr),
        (∀ p ∈ σ, bindersAvoid avoid p.2 = true) →
        bindersAvoidList avoid es = true →
        bindersAvoidList avoid (applySubstList σ es) = true
    | _, [], _, _ => by simp [applySubstList, bindersAvoidList]
    | σ, e :: rest, hσ, h => by
      simp only [applySubstList, bindersAvoidList, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_applySubst avoid σ e hσ h.1,
        bindersAvoidList_applySubst avoid σ rest hσ h.2⟩
  termination_by _ es => sizeOf es

  theorem bindersAvoidLet_applySubst (avoid : VarSet) :
      ∀ (σ : List (VarId × Expr)) (binds : List (VarId × Expr × Bool)) (body : Expr),
        (∀ p ∈ σ, bindersAvoid avoid p.2 = true) →
        bindersAvoidLet avoid binds body = true →
        bindersAvoidLet avoid (applySubstLet σ binds body).1 (applySubstLet σ binds body).2 = true
    | σ, [], body, hσ, h => by
      simp only [applySubstLet, bindersAvoidLet] at h ⊢
      exact bindersAvoid_applySubst avoid σ body hσ h
    | σ, (x, rhs, er) :: rest, body, hσ, h => by
      simp only [applySubstLet, bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact ⟨⟨h.1.1, bindersAvoid_applySubst avoid σ rhs hσ h.1.2⟩,
        bindersAvoidLet_applySubst avoid (dropSubst x σ) rest body
          (fun p hp => hσ p (dropSubst_mem hp)) h.2⟩
  termination_by _ binds body => sizeOf binds + sizeOf body
end

/-! ## Lowering equalities for `applySubst` with `flattenBindings` and `mkLet` -/

omit sv in
private theorem lowerTotalExpr_applySubst_let_cons (σ : List (VarId × Expr))
    (b : VarId) (rhs : Expr) (er : Bool) (rest : List (VarId × Expr × Bool)) (body : Expr)
    (env : List VarId) :
    lowerTotalExpr env (applySubst σ (.Let ((b, rhs, er) :: rest) body)) =
      lowerTotalExpr env (.Let [(b, applySubst σ rhs, er)] (applySubst (dropSubst b σ) (.Let rest body))) := by
  simp only [applySubst, applySubstLet, lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet]

omit sv in
private theorem lowerTotalExpr_applySubst_let_append (σ : List (VarId × Expr)) :
    ∀ (b₁ b₂ : List (VarId × Expr × Bool)) (suffix : Expr) (env : List VarId),
      lowerTotalExpr env (applySubst σ (.Let (b₁ ++ b₂) suffix)) =
        lowerTotalExpr env (applySubst σ (.Let b₁ (.Let b₂ suffix)))
  | [], b₂, suffix, env => by
    simp only [List.nil_append, applySubst, applySubstLet]
    rw [lowerTotalExpr_let_nil_eq]
  | (x, rhs, er) :: rest, b₂, suffix, env => by
    rw [List.cons_append]
    rw [lowerTotalExpr_applySubst_let_cons, lowerTotalExpr_applySubst_let_cons]
    simp only [lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet, Option.bind_eq_bind]
    have ih := lowerTotalExpr_applySubst_let_append (dropSubst x σ) rest b₂ suffix (x :: env)
    simp only [lowerTotalExpr] at ih
    rw [ih]

omit sv in
theorem applySubst_flattenBindings_lowerEq (σ : List (VarId × Expr)) :
    ∀ (binds : List (VarId × Expr × Bool)) (body : Expr) (env : List VarId),
      lowerTotalExpr env (applySubst σ (.Let (flattenBindings binds body).1 (flattenBindings binds body).2)) =
        lowerTotalExpr env (applySubst σ (.Let binds body))
  | binds, body, env => by
    cases body with
    | Let more suffix =>
      rw [flattenBindings]
      rw [applySubst_flattenBindings_lowerEq σ (binds ++ more) suffix env]
      exact lowerTotalExpr_applySubst_let_append σ binds more suffix env
    | _ => simp [flattenBindings]
termination_by _ body => exprSize body
decreasing_by simp [exprSize]; omega

omit sv in
theorem mkLet_lowerEq (binds : List (VarId × Expr × Bool)) (body : Expr) (env : List VarId) :
    lowerTotalExpr env (mkLet binds body) = lowerTotalExpr env (.Let binds body) := by
  cases binds with
  | nil => simp [mkLet, lowerTotalExpr_let_nil_eq]
  | cons hd tl =>
    cases body with
    | Let more suffix =>
      simp only [mkLet]
      exact (lowerTotalExpr_let_flatten_body (hd :: tl) more suffix env).symm
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ => rfl

omit sv in
theorem freeVars_flattenBindings (binds : List (VarId × Expr × Bool)) (body : Expr) :
    ∀ v, (freeVars (.Let (flattenBindings binds body).1 (flattenBindings binds body).2)).contains v =
      (freeVars (.Let binds body)).contains v := by
  cases body with
  | Let more suffix =>
    intro v
    rw [flattenBindings]
    rw [freeVars_flattenBindings (binds ++ more) suffix v]
    simp only [freeVars]
    induction binds with
    | nil => simp [freeVars, freeVarsLet]
    | cons hd tl ih =>
      obtain ⟨x, rhs, er⟩ := hd
      simp only [List.cons_append, freeVarsLet]
      cases h1 : (freeVars rhs).contains v
      · cases h2 : ((freeVarsLet (tl ++ more) suffix).erase x).contains v
        · rw [VarSet.union_not_contains_fwd _ _ _ h1 h2]
          have h2' : ((freeVarsLet tl (.Let more suffix)).erase x).contains v = false := by
            cases hc : ((freeVarsLet tl (.Let more suffix)).erase x).contains v
            · rfl
            · obtain ⟨hc1, hc2⟩ := varSet_contains_erase_elim hc
              rw [← ih] at hc1
              rw [VarSet.contains_erase_ne _ x v hc2 hc1] at h2; cases h2
          rw [VarSet.union_not_contains_fwd _ _ _ h1 h2']
        · obtain ⟨hc1, hc2⟩ := varSet_contains_erase_elim h2
          rw [ih] at hc1
          rw [VarSet.contains_union_right _ _ _ h2,
            VarSet.contains_union_right _ _ _ (VarSet.contains_erase_ne _ x v hc2 hc1)]
      · rw [VarSet.contains_union_left _ _ _ h1, VarSet.contains_union_left _ _ _ h1]
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ => intro _; simp [flattenBindings]
termination_by exprSize body
decreasing_by simp [exprSize]; omega

omit sv in
theorem freeVars_mkLet (binds : List (VarId × Expr × Bool)) (body : Expr) (v : VarId) :
    (freeVars (mkLet binds body)).contains v = (freeVars (.Let binds body)).contains v := by
  cases binds with
  | nil => simp [mkLet, freeVars, freeVarsLet]
  | cons hd tl =>
    cases body with
    | Let more suffix =>
      simp only [mkLet, freeVars]
      induction (hd :: tl) with
      | nil => simp [freeVars, freeVarsLet]
      | cons b rest ih =>
        obtain ⟨x, rhs, er⟩ := b
        simp only [List.cons_append, freeVarsLet]
        cases h1 : (freeVars rhs).contains v
        · cases h2 : ((freeVarsLet (rest ++ more) suffix).erase x).contains v
          · rw [VarSet.union_not_contains_fwd _ _ _ h1 h2]
            have h2' : ((freeVarsLet rest (.Let more suffix)).erase x).contains v = false := by
              cases hc : ((freeVarsLet rest (.Let more suffix)).erase x).contains v
              · rfl
              · obtain ⟨hc1, hc2⟩ := varSet_contains_erase_elim hc
                rw [← ih] at hc1
                rw [VarSet.contains_erase_ne _ x v hc2 hc1] at h2; cases h2
            rw [VarSet.union_not_contains_fwd _ _ _ h1 h2']
          · obtain ⟨hc1, hc2⟩ := varSet_contains_erase_elim h2
            rw [ih] at hc1
            rw [VarSet.contains_union_right _ _ _ h2,
              VarSet.contains_union_right _ _ _ (VarSet.contains_erase_ne _ x v hc2 hc1)]
        · rw [VarSet.contains_union_left _ _ _ h1, VarSet.contains_union_left _ _ _ h1]
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ => simp [mkLet]

/-! ## `wellScopedAux` basic consequences -/

omit sv in
private theorem ws_hcheck {seen fv : VarSet} {x : VarId} {body : Expr} {s : VarSet}
    (h : (if (seen.contains x || fv.contains x) = true then none
          else wellScopedAux (seen.insert x) fv body) = some s) :
    seen.contains x = false ∧ fv.contains x = false ∧
      wellScopedAux (seen.insert x) fv body = some s := by
  cases hc : (seen.contains x || fv.contains x)
  · simp [hc] at h
    simp only [Bool.or_eq_false_iff] at hc
    exact ⟨hc.1, hc.2, h⟩
  · simp [hc] at h

omit sv in
mutual
  theorem wellScopedAux_seen_mono {seen fv : VarSet} {e : Expr} {s : VarSet}
      (h : wellScopedAux seen fv e = some s) :
      ∀ v, seen.contains v = true → s.contains v = true := by
    intro v hv
    cases e with
    | Var _ | Lit _ | Builtin _ | Error =>
      unfold wellScopedAux at h; cases h; exact hv
    | Force inner | Delay inner =>
      unfold wellScopedAux at h; exact wellScopedAux_seen_mono h v hv
    | Lam x body | Fix x body =>
      unfold wellScopedAux at h
      obtain ⟨_, _, hb⟩ := ws_hcheck h
      exact wellScopedAux_seen_mono hb v (VarSet.contains_insert_of_contains _ _ _ hv)
    | App fn arg =>
      unfold wellScopedAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        exact wellScopedAux_seen_mono h v (wellScopedAux_seen_mono hmid v hv)
    | Constr _ args =>
      unfold wellScopedAux at h; exact wellScopedListAux_seen_mono h v hv
    | Case scrut alts =>
      unfold wellScopedAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        exact wellScopedListAux_seen_mono h v (wellScopedAux_seen_mono hmid v hv)
    | Let binds body =>
      unfold wellScopedAux at h; exact wellScopedLetAux_seen_mono h v hv
  termination_by sizeOf e

  theorem wellScopedListAux_seen_mono {seen fv : VarSet} {es : List Expr} {s : VarSet}
      (h : wellScopedListAux seen fv es = some s) :
      ∀ v, seen.contains v = true → s.contains v = true := by
    intro v hv
    cases es with
    | nil => unfold wellScopedListAux at h; cases h; exact hv
    | cons e rest =>
      unfold wellScopedListAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        exact wellScopedListAux_seen_mono h v (wellScopedAux_seen_mono hmid v hv)
  termination_by sizeOf es

  theorem wellScopedLetAux_seen_mono {seen fv : VarSet} {binds : List (VarId × Expr × Bool)}
      {body : Expr} {s : VarSet} (h : wellScopedLetAux seen fv binds body = some s) :
      ∀ v, seen.contains v = true → s.contains v = true := by
    intro v hv
    match binds with
    | [] => unfold wellScopedLetAux at h; exact wellScopedAux_seen_mono h v hv
    | (x, rhs, er) :: rest =>
      unfold wellScopedLetAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        cases hc : (mid.contains x || fv.contains x)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          exact wellScopedLetAux_seen_mono h v
            (VarSet.contains_insert_of_contains _ _ _ (wellScopedAux_seen_mono hmid v hv))
        · simp [hc] at h
  termination_by sizeOf binds + sizeOf body
end

omit sv in
mutual
  theorem wellScopedAux_bindersAvoid {seen fv : VarSet} {e : Expr} {s : VarSet}
      (h : wellScopedAux seen fv e = some s) :
      bindersAvoid seen e = true ∧ bindersAvoid fv e = true := by
    cases e with
    | Var _ | Lit _ | Builtin _ | Error => simp [bindersAvoid]
    | Force inner =>
      unfold wellScopedAux at h
      have ⟨h1, h2⟩ := wellScopedAux_bindersAvoid h
      exact ⟨by simp [bindersAvoid, h1], by simp [bindersAvoid, h2]⟩
    | Delay inner =>
      unfold wellScopedAux at h
      have ⟨h1, h2⟩ := wellScopedAux_bindersAvoid h
      exact ⟨by simp [bindersAvoid, h1], by simp [bindersAvoid, h2]⟩
    | Lam x body =>
      unfold wellScopedAux at h
      obtain ⟨hxs, hxf, hb⟩ := ws_hcheck h
      have ⟨ih1, ih2⟩ := wellScopedAux_bindersAvoid hb
      refine ⟨?_, ?_⟩
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true', hxs, true_and]
        exact bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) body ih1
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true', hxf, true_and]; exact ih2
    | Fix f body =>
      unfold wellScopedAux at h
      obtain ⟨hfs, hff, hb⟩ := ws_hcheck h
      have ⟨ih1, ih2⟩ := wellScopedAux_bindersAvoid hb
      refine ⟨?_, ?_⟩
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true', hfs, true_and]
        exact bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) body ih1
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true', hff, true_and]; exact ih2
    | App fn arg =>
      unfold wellScopedAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        have ⟨hf1, hf2⟩ := wellScopedAux_bindersAvoid hmid
        have ⟨ha1, ha2⟩ := wellScopedAux_bindersAvoid h
        refine ⟨?_, ?_⟩
        · simp only [bindersAvoid, Bool.and_eq_true]
          exact ⟨hf1, bindersAvoid_mono (wellScopedAux_seen_mono hmid) arg ha1⟩
        · simp only [bindersAvoid, Bool.and_eq_true]; exact ⟨hf2, ha2⟩
    | Constr _ args =>
      unfold wellScopedAux at h
      have ⟨h1, h2⟩ := wellScopedListAux_bindersAvoid h
      exact ⟨by simp [bindersAvoid, h1], by simp [bindersAvoid, h2]⟩
    | Case scrut alts =>
      unfold wellScopedAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        have ⟨hs1, hs2⟩ := wellScopedAux_bindersAvoid hmid
        have ⟨ha1, ha2⟩ := wellScopedListAux_bindersAvoid h
        refine ⟨?_, ?_⟩
        · simp only [bindersAvoid, Bool.and_eq_true]
          exact ⟨hs1, bindersAvoidList_mono (wellScopedAux_seen_mono hmid) alts ha1⟩
        · simp only [bindersAvoid, Bool.and_eq_true]; exact ⟨hs2, ha2⟩
    | Let binds body =>
      unfold wellScopedAux at h
      have ⟨h1, h2⟩ := wellScopedLetAux_bindersAvoid h
      exact ⟨by simp [bindersAvoid, h1], by simp [bindersAvoid, h2]⟩
  termination_by sizeOf e

  theorem wellScopedListAux_bindersAvoid {seen fv : VarSet} {es : List Expr} {s : VarSet}
      (h : wellScopedListAux seen fv es = some s) :
      bindersAvoidList seen es = true ∧ bindersAvoidList fv es = true := by
    cases es with
    | nil => simp [bindersAvoidList]
    | cons e rest =>
      unfold wellScopedListAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        have ⟨he1, he2⟩ := wellScopedAux_bindersAvoid hmid
        have ⟨hr1, hr2⟩ := wellScopedListAux_bindersAvoid h
        exact ⟨by simp [bindersAvoidList, he1,
            bindersAvoidList_mono (wellScopedAux_seen_mono hmid) rest hr1],
          by simp [bindersAvoidList, he2, hr2]⟩
  termination_by sizeOf es

  theorem wellScopedLetAux_bindersAvoid {seen fv : VarSet}
      {binds : List (VarId × Expr × Bool)} {body : Expr} {s : VarSet}
      (h : wellScopedLetAux seen fv binds body = some s) :
      bindersAvoidLet seen binds body = true ∧ bindersAvoidLet fv binds body = true := by
    match binds with
    | [] =>
      unfold wellScopedLetAux at h
      have ⟨h1, h2⟩ := wellScopedAux_bindersAvoid h
      exact ⟨by simp [bindersAvoidLet, h1], by simp [bindersAvoidLet, h2]⟩
    | (x, rhs, er) :: rest =>
      unfold wellScopedLetAux at h; simp only [bind, Option.bind] at h
      split at h
      · cases h
      · rename_i mid hmid
        cases hc : (mid.contains x || fv.contains x)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff] at hc
          obtain ⟨hxm, hxf⟩ := hc
          have hxs : seen.contains x = false := by
            cases hsc : seen.contains x
            · rfl
            · rw [wellScopedAux_seen_mono hmid x hsc] at hxm; cases hxm
          have ⟨hr1, hr2⟩ := wellScopedAux_bindersAvoid hmid
          have ⟨hb1, hb2⟩ := wellScopedLetAux_bindersAvoid h
          refine ⟨?_, ?_⟩
          · simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true']
            refine ⟨⟨hxs, hr1⟩, bindersAvoidLet_mono (fun v hv => ?_) rest body hb1⟩
            exact VarSet.contains_insert_of_contains mid x v (wellScopedAux_seen_mono hmid v hv)
          · simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨⟨hxf, hr2⟩, hb2⟩
        · simp [hc] at h
  termination_by sizeOf binds + sizeOf body
end

omit sv in
theorem wellScopedLetAux_flattenBindings (seen fv : VarSet) :
    ∀ (binds : List (VarId × Expr × Bool)) (body : Expr) (s : VarSet),
      wellScopedLetAux seen fv binds body = some s →
      wellScopedLetAux seen fv (flattenBindings binds body).1 (flattenBindings binds body).2 = some s
  | binds, body, s, h => by
    cases body with
    | Let more suffix =>
      rw [flattenBindings]
      apply wellScopedLetAux_flattenBindings seen fv (binds ++ more) suffix s
      induction binds generalizing seen with
      | nil => simpa [wellScopedLetAux, wellScopedAux] using h
      | cons b rest ih =>
        obtain ⟨x, rhs, er⟩ := b
        unfold wellScopedLetAux at h ⊢
        simp only [List.cons_append, bind, Option.bind] at h ⊢
        split at h
        · cases h
        · rename_i mid hmid
          rw [hmid]
          dsimp only at h ⊢
          cases hc : (mid.contains x || fv.contains x)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ih (mid.insert x) h
          · simp [hc] at h
    | _ => simp [flattenBindings] at h ⊢; exact h
termination_by _ body => sizeOf body



/-! ## `CleanInv` invariant and preservation by `cleanWalk` -/

/-- Structural invariant relating the current position in a `wellScoped` root expression,
    the allowed free-variable set `allowed`, and the active substitution map `σ`. -/
structure CleanInv (seen fv₀ allowed : VarSet) (σ : List (VarId × Expr)) (e : Expr) : Prop where
  ws : ∃ s, wellScopedAux seen fv₀ e = some s
  allowedSub : ∀ v, allowed.contains v = true → seen.contains v = true ∨ fv₀.contains v = true
  fvAllowed : ∀ v, (freeVars e).contains v = true → allowed.contains v = true
  substKeys : ∀ p ∈ σ, seen.contains p.1 = true
  substAtoms : ∀ p ∈ σ, isAtomicSubst p.2 = true
  substFv : ∀ p ∈ σ, ∀ v, (freeVars p.2).contains v = true → allowed.contains v = true

omit sv in
mutual
  theorem bindersAvoid_union_sub {seen fv₀ allowed : VarSet}
      (hall : ∀ v, allowed.contains v = true → seen.contains v = true ∨ fv₀.contains v = true) :
      ∀ (e : Expr), bindersAvoid seen e = true → bindersAvoid fv₀ e = true →
        bindersAvoid allowed e = true
    | .Var _, _, _ | .Lit _, _, _ | .Builtin _, _, _ | .Error, _, _ => by
      simp [bindersAvoid]
    | .Lam x body, h1, h2 => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
      refine ⟨?_, bindersAvoid_union_sub hall body h1.2 h2.2⟩
      cases hc : allowed.contains x
      · rfl
      · rcases hall x hc with h | h
        · rw [h1.1] at h; cases h
        · rw [h2.1] at h; cases h
    | .Fix f body, h1, h2 => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
      refine ⟨?_, bindersAvoid_union_sub hall body h1.2 h2.2⟩
      cases hc : allowed.contains f
      · rfl
      · rcases hall f hc with h | h
        · rw [h1.1] at h; cases h
        · rw [h2.1] at h; cases h
    | .App fn arg, h1, h2 => by
      simp only [bindersAvoid, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨bindersAvoid_union_sub hall fn h1.1 h2.1, bindersAvoid_union_sub hall arg h1.2 h2.2⟩
    | .Force inner, h1, h2 => by
      simp only [bindersAvoid] at h1 h2 ⊢
      exact bindersAvoid_union_sub hall inner h1 h2
    | .Delay inner, h1, h2 => by
      simp only [bindersAvoid] at h1 h2 ⊢
      exact bindersAvoid_union_sub hall inner h1 h2
    | .Constr _ args, h1, h2 => by
      simp only [bindersAvoid] at h1 h2 ⊢
      exact bindersAvoidList_union_sub hall args h1 h2
    | .Case scrut alts, h1, h2 => by
      simp only [bindersAvoid, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨bindersAvoid_union_sub hall scrut h1.1 h2.1, bindersAvoidList_union_sub hall alts h1.2 h2.2⟩
    | .Let binds body, h1, h2 => by
      simp only [bindersAvoid] at h1 h2 ⊢
      exact bindersAvoidLet_union_sub hall binds body h1 h2
  termination_by e => sizeOf e

  theorem bindersAvoidList_union_sub {seen fv₀ allowed : VarSet}
      (hall : ∀ v, allowed.contains v = true → seen.contains v = true ∨ fv₀.contains v = true) :
      ∀ (es : List Expr), bindersAvoidList seen es = true → bindersAvoidList fv₀ es = true →
        bindersAvoidList allowed es = true
    | [], _, _ => by simp [bindersAvoidList]
    | e :: rest, h1, h2 => by
      simp only [bindersAvoidList, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨bindersAvoid_union_sub hall e h1.1 h2.1,
        bindersAvoidList_union_sub hall rest h1.2 h2.2⟩
  termination_by es => sizeOf es

  theorem bindersAvoidLet_union_sub {seen fv₀ allowed : VarSet}
      (hall : ∀ v, allowed.contains v = true → seen.contains v = true ∨ fv₀.contains v = true) :
      ∀ (binds : List (VarId × Expr × Bool)) (body : Expr),
        bindersAvoidLet seen binds body = true → bindersAvoidLet fv₀ binds body = true →
        bindersAvoidLet allowed binds body = true
    | [], body, h1, h2 => by
      unfold bindersAvoidLet at h1 h2 ⊢
      exact bindersAvoid_union_sub hall body h1 h2
    | (x, rhs, _) :: rest, body, h1, h2 => by
      simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
      refine ⟨⟨?_, bindersAvoid_union_sub hall rhs h1.1.2 h2.1.2⟩,
        bindersAvoidLet_union_sub hall rest body h1.2 h2.2⟩
      cases hc : allowed.contains x
      · rfl
      · rcases hall x hc with h | h
        · rw [h1.1.1] at h; cases h
        · rw [h2.1.1] at h; cases h
  termination_by binds body => sizeOf binds + sizeOf body
end

omit sv in
private theorem CleanInv.bindersAvoidAllowed {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {e : Expr} (h : CleanInv seen fv₀ allowed σ e) : bindersAvoid allowed e = true := by
  obtain ⟨s, hs⟩ := h.ws
  have ⟨hs1, hs2⟩ := wellScopedAux_bindersAvoid hs
  exact bindersAvoid_union_sub h.allowedSub e hs1 hs2

omit sv in
private theorem CleanInv.bindersAvoidSubst {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {e : Expr} (h : CleanInv seen fv₀ allowed σ e) :
    ∀ p ∈ σ, bindersAvoid allowed p.2 = true := by
  intro p hp
  have ha := h.substAtoms p hp
  cases hr : p.2 with
  | Var _ | Lit _ | Builtin _ => simp [bindersAvoid]
  | _ => rw [hr] at ha; cases ha

omit sv in
private theorem CleanInv.lam {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {x : VarId} {body : Expr} (h : CleanInv seen fv₀ allowed σ (.Lam x body)) :
    CleanInv (seen.insert x) fv₀ (allowed.insert x) (dropSubst x σ) body := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux at hs
  obtain ⟨_, _, hb⟩ := ws_hcheck hs
  refine ⟨⟨s, hb⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [VarSet.contains_insert_elim] at hv
    rcases hv with hv | hv
    · rcases h.allowedSub v hv with hs' | hf'
      · exact .inl (VarSet.contains_insert_of_contains _ _ _ hs')
      · exact .inr hf'
    · exact .inl (VarSet.contains_insert_elim .. |>.mpr (.inr hv))
  · intro v hv
    by_cases hxv : (x == v) = true
    · exact VarSet.contains_insert_elim .. |>.mpr (.inr hxv)
    · have hxv' : (x == v) = false := by simpa using hxv
      have hv' : (freeVars (.Lam x body)).contains v = true := by
        simp only [freeVars]
        exact VarSet.contains_erase_ne _ x v hxv' hv
      exact VarSet.contains_insert_of_contains _ _ _ (h.fvAllowed v hv')
  · intro p hp
    exact VarSet.contains_insert_of_contains _ _ _ (h.substKeys p (dropSubst_mem hp))
  · intro p hp
    exact h.substAtoms p (dropSubst_mem hp)
  · intro p hp v hv
    exact VarSet.contains_insert_of_contains _ _ _ (h.substFv p (dropSubst_mem hp) v hv)

omit sv in
private theorem CleanInv.fix {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {f : VarId} {body : Expr} (h : CleanInv seen fv₀ allowed σ (.Fix f body)) :
    CleanInv (seen.insert f) fv₀ (allowed.insert f) (dropSubst f σ) body := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux at hs
  obtain ⟨_, _, hb⟩ := ws_hcheck hs
  refine ⟨⟨s, hb⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [VarSet.contains_insert_elim] at hv
    rcases hv with hv | hv
    · rcases h.allowedSub v hv with hs' | hf'
      · exact .inl (VarSet.contains_insert_of_contains _ _ _ hs')
      · exact .inr hf'
    · exact .inl (VarSet.contains_insert_elim .. |>.mpr (.inr hv))
  · intro v hv
    by_cases hfv : (f == v) = true
    · exact VarSet.contains_insert_elim .. |>.mpr (.inr hfv)
    · have hfv' : (f == v) = false := by simpa using hfv
      have hv' : (freeVars (.Fix f body)).contains v = true := by
        simp only [freeVars]
        exact VarSet.contains_erase_ne _ f v hfv' hv
      exact VarSet.contains_insert_of_contains _ _ _ (h.fvAllowed v hv')
  · intro p hp
    exact VarSet.contains_insert_of_contains _ _ _ (h.substKeys p (dropSubst_mem hp))
  · intro p hp
    exact h.substAtoms p (dropSubst_mem hp)
  · intro p hp v hv
    exact VarSet.contains_insert_of_contains _ _ _ (h.substFv p (dropSubst_mem hp) v hv)

omit sv in
private theorem CleanInv.app {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {fn arg : Expr} (h : CleanInv seen fv₀ allowed σ (.App fn arg)) :
    CleanInv seen fv₀ allowed σ fn ∧
      ∃ mid, CleanInv mid fv₀ allowed σ arg ∧ (∀ v, seen.contains v = true → mid.contains v = true) := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux at hs; simp only [bind, Option.bind] at hs
  split at hs
  · cases hs
  · rename_i mid hmid
    have hmono := wellScopedAux_seen_mono hmid
    have hfn : CleanInv seen fv₀ allowed σ fn :=
      ⟨⟨mid, hmid⟩, h.allowedSub,
        fun v hv => h.fvAllowed v (by simp only [freeVars]; exact VarSet.contains_union_left _ _ _ hv),
        h.substKeys, h.substAtoms, h.substFv⟩
    have harg : CleanInv mid fv₀ allowed σ arg :=
      ⟨⟨s, hs⟩,
        fun v hv => (h.allowedSub v hv).elim (fun h' => .inl (hmono v h')) .inr,
        fun v hv => h.fvAllowed v (by simp only [freeVars]; exact VarSet.contains_union_right _ _ _ hv),
        fun p hp => hmono p.1 (h.substKeys p hp), h.substAtoms, h.substFv⟩
    exact ⟨hfn, mid, harg, hmono⟩

omit sv in
private theorem CleanInv.force {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {inner : Expr} (h : CleanInv seen fv₀ allowed σ (.Force inner)) :
    CleanInv seen fv₀ allowed σ inner := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux at hs
  exact ⟨⟨s, hs⟩, h.allowedSub,
    fun v hv => h.fvAllowed v (by simp only [freeVars]; exact hv),
    h.substKeys, h.substAtoms, h.substFv⟩

omit sv in
private theorem CleanInv.delay {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {inner : Expr} (h : CleanInv seen fv₀ allowed σ (.Delay inner)) :
    CleanInv seen fv₀ allowed σ inner := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux at hs
  exact ⟨⟨s, hs⟩, h.allowedSub,
    fun v hv => h.fvAllowed v (by simp only [freeVars]; exact hv),
    h.substKeys, h.substAtoms, h.substFv⟩

omit sv in
private theorem CleanInv.case {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {scrut : Expr} {alts : List Expr} (h : CleanInv seen fv₀ allowed σ (.Case scrut alts)) :
    CleanInv seen fv₀ allowed σ scrut ∧
      ∃ mid s, wellScopedListAux mid fv₀ alts = some s ∧
        (∀ v, seen.contains v = true → mid.contains v = true) ∧
        (∀ v, (freeVarsList alts).contains v = true → allowed.contains v = true) := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux at hs; simp only [bind, Option.bind] at hs
  split at hs
  · cases hs
  · rename_i mid hmid
    have hmono := wellScopedAux_seen_mono hmid
    refine ⟨⟨⟨mid, hmid⟩, h.allowedSub,
        fun v hv => h.fvAllowed v (by simp only [freeVars]; exact VarSet.contains_union_left _ _ _ hv),
        h.substKeys, h.substAtoms, h.substFv⟩,
      mid, s, hs, hmono,
      fun v hv => h.fvAllowed v (by simp only [freeVars]; exact VarSet.contains_union_right _ _ _ hv)⟩

omit sv in
private theorem CleanInv.letNil {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {body : Expr} (h : CleanInv seen fv₀ allowed σ (.Let [] body)) :
    CleanInv seen fv₀ allowed σ body := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux wellScopedLetAux at hs
  exact ⟨⟨s, hs⟩, h.allowedSub,
    fun v hv => h.fvAllowed v (by simp only [freeVars, freeVarsLet]; exact hv),
    h.substKeys, h.substAtoms, h.substFv⟩

omit sv in
private theorem CleanInv.letFlatten {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {binds : List (VarId × Expr × Bool)} {body : Expr}
    (h : CleanInv seen fv₀ allowed σ (.Let binds body)) :
    CleanInv seen fv₀ allowed σ (.Let (flattenBindings binds body).1 (flattenBindings binds body).2) := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux at hs
  refine ⟨⟨s, ?_⟩, h.allowedSub,
    fun v hv => h.fvAllowed v (by rwa [← freeVars_flattenBindings binds body v]),
    h.substKeys, h.substAtoms, h.substFv⟩
  unfold wellScopedAux
  exact wellScopedLetAux_flattenBindings seen fv₀ binds body s hs

omit sv in
private theorem CleanInv.letHead {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
    {b : VarId} {rhs : Expr} {er : Bool} {rest : List (VarId × Expr × Bool)} {body : Expr}
    (h : CleanInv seen fv₀ allowed σ (.Let ((b, rhs, er) :: rest) body)) :
    CleanInv seen fv₀ allowed σ rhs ∧
    ∃ mid,
      wellScopedAux seen fv₀ rhs = some mid ∧
      (∀ v, seen.contains v = true → mid.contains v = true) ∧
      mid.contains b = false ∧
      fv₀.contains b = false ∧
      allowed.contains b = false ∧
      (∀ p ∈ σ, (p.1 == b) = false) ∧
      (∀ p ∈ σ, (freeVars p.2).contains b = false) ∧
      CleanInv (mid.insert b) fv₀ (allowed.insert b) σ (.Let rest body) := by
  obtain ⟨s, hs⟩ := h.ws
  unfold wellScopedAux wellScopedLetAux at hs
  simp only [bind, Option.bind] at hs
  split at hs
  · cases hs
  · rename_i mid hmid
    dsimp only at hs
    have hbm : mid.contains b = false := by
      cases hc : mid.contains b
      · rfl
      · simp [hc] at hs
    have hbf : fv₀.contains b = false := by
      cases hc : fv₀.contains b
      · rfl
      · simp [hc] at hs
    have hrest : wellScopedAux (mid.insert b) fv₀ (.Let rest body) = some s := by
      unfold wellScopedAux
      simpa [hbm, hbf] using hs
    have hmono := wellScopedAux_seen_mono hmid
    have hba : allowed.contains b = false := by
      cases hc : allowed.contains b
      · rfl
      · rcases h.allowedSub b hc with hs' | hf'
        · rw [hmono b hs'] at hbm; cases hbm
        · rw [hbf] at hf'; cases hf'
    have hnb : ∀ p ∈ σ, (p.1 == b) = false := by
      intro p hp
      cases hpb : (p.1 == b)
      · rfl
      · have hs' := h.substKeys p hp
        have hb' : seen.contains b = true := by
          rw [← varSet_contains_congr seen hpb]
          exact hs'
        rw [hmono b hb'] at hbm; cases hbm
    have hnfv : ∀ p ∈ σ, (freeVars p.2).contains b = false := by
      intro p hp
      cases hc : (freeVars p.2).contains b
      · rfl
      · have := h.substFv p hp b hc
        rw [hba] at this; cases this
    have hrhs : CleanInv seen fv₀ allowed σ rhs :=
      ⟨⟨mid, hmid⟩, h.allowedSub,
        fun v hv => h.fvAllowed v (by simp only [freeVars, freeVarsLet]; exact VarSet.contains_union_left _ _ _ hv),
        h.substKeys, h.substAtoms, h.substFv⟩
    have htail : CleanInv (mid.insert b) fv₀ (allowed.insert b) σ (.Let rest body) := by
      refine ⟨⟨s, hrest⟩, ?_, ?_, ?_, h.substAtoms, ?_⟩
      · intro v hv
        rw [VarSet.contains_insert_elim] at hv
        rcases hv with hv | hv
        · rcases h.allowedSub v hv with hs' | hf'
          · exact .inl (VarSet.contains_insert_of_contains _ _ _ (hmono v hs'))
          · exact .inr hf'
        · exact .inl (VarSet.contains_insert_elim .. |>.mpr (.inr hv))
      · intro v hv
        by_cases hbv : (b == v) = true
        · exact VarSet.contains_insert_elim .. |>.mpr (.inr hbv)
        · have hbv' : (b == v) = false := by simpa using hbv
          have hv' : (freeVars (.Let ((b, rhs, er) :: rest) body)).contains v = true := by
            simp only [freeVars, freeVarsLet] at hv ⊢
            exact VarSet.contains_union_right _ _ _ (VarSet.contains_erase_ne _ b v hbv' hv)
          exact VarSet.contains_insert_of_contains _ _ _ (h.fvAllowed v hv')
      · intro p hp
        exact VarSet.contains_insert_of_contains _ _ _ (hmono p.1 (h.substKeys p hp))
      · intro p hp v hv
        exact VarSet.contains_insert_of_contains _ _ _ (h.substFv p hp v hv)
    exact ⟨hrhs, mid, hmid, hmono, hbm, hbf, hba, hnb, hnfv, htail⟩

omit sv in
mutual
  theorem freeVars_replaceVar_elim (x : VarId) (repl : Expr) :
      ∀ (e : Expr) (v : VarId),
        (freeVars (replaceVar x repl e)).contains v = true →
        ((freeVars e).erase x).contains v = true ∨ (freeVars repl).contains v = true
    | .Var y, v, hv => by
      rw [replaceVar] at hv
      split at hv
      · exact .inr hv
      · rename_i hyx
        simp only [freeVars, varSet_singleton_contains] at hv ⊢
        have hxv : (x == v) = false :=
          varId_beq_symm_false (varId_beq_ne_left hv (by simpa using hyx))
        exact .inl (VarSet.contains_erase_ne _ x v hxv (by simpa [varSet_singleton_contains] using hv))
    | .Lit _, _, hv | .Builtin _, _, hv | .Error, _, hv => by simp [replaceVar, freeVars] at hv
    | .Lam y body, v, hv => by
      rw [replaceVar] at hv
      split at hv
      · rename_i hyx
        simp only [freeVars] at hv ⊢
        obtain ⟨hb, hyv⟩ := varSet_contains_erase_elim hv
        have hxv : (x == v) = false := varId_beq_ne_left (by simpa using hyx) hyv
        exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_erase_ne _ y v hyv hb))
      · simp only [freeVars] at hv ⊢
        obtain ⟨hb, hyv⟩ := varSet_contains_erase_elim hv
        rcases freeVars_replaceVar_elim x repl body v hb with h1 | h2
        · obtain ⟨hb', hxv⟩ := varSet_contains_erase_elim h1
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_erase_ne _ y v hyv hb'))
        · exact .inr h2
    | .Fix f body, v, hv => by
      rw [replaceVar] at hv
      split at hv
      · rename_i hfx
        simp only [freeVars] at hv ⊢
        obtain ⟨hb, hfv⟩ := varSet_contains_erase_elim hv
        have hxv : (x == v) = false := varId_beq_ne_left (by simpa using hfx) hfv
        exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_erase_ne _ f v hfv hb))
      · simp only [freeVars] at hv ⊢
        obtain ⟨hb, hfv⟩ := varSet_contains_erase_elim hv
        rcases freeVars_replaceVar_elim x repl body v hb with h1 | h2
        · obtain ⟨hb', hxv⟩ := varSet_contains_erase_elim h1
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_erase_ne _ f v hfv hb'))
        · exact .inr h2
    | .App fn arg, v, hv => by
      simp only [replaceVar, freeVars] at hv ⊢
      rcases varSet_contains_union_elim hv with h1 | h2
      · rcases freeVars_replaceVar_elim x repl fn v h1 with ha | hb
        · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_left _ _ _ ha'))
        · exact .inr hb
      · rcases freeVars_replaceVar_elim x repl arg v h2 with ha | hb
        · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_right _ _ _ ha'))
        · exact .inr hb
    | .Force inner, v, hv | .Delay inner, v, hv => by
      simp only [replaceVar, freeVars] at hv ⊢
      exact freeVars_replaceVar_elim x repl inner v hv
    | .Constr _ args, v, hv => by
      simp only [replaceVar, freeVars] at hv ⊢
      exact freeVarsList_replaceVar_elim x repl args v hv
    | .Case scrut alts, v, hv => by
      simp only [replaceVar, freeVars] at hv ⊢
      rcases varSet_contains_union_elim hv with h1 | h2
      · rcases freeVars_replaceVar_elim x repl scrut v h1 with ha | hb
        · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_left _ _ _ ha'))
        · exact .inr hb
      · rcases freeVarsList_replaceVar_elim x repl alts v h2 with ha | hb
        · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_right _ _ _ ha'))
        · exact .inr hb
    | .Let binds body, v, hv => by
      simp only [replaceVar, freeVars] at hv ⊢
      exact freeVarsLet_replaceVar_elim x repl binds body v hv
  termination_by e => sizeOf e

  theorem freeVarsList_replaceVar_elim (x : VarId) (repl : Expr) :
      ∀ (es : List Expr) (v : VarId),
        (freeVarsList (replaceVarList x repl es)).contains v = true →
        ((freeVarsList es).erase x).contains v = true ∨ (freeVars repl).contains v = true
    | [], _, hv => by simp [replaceVarList, freeVarsList] at hv
    | e :: rest, v, hv => by
      simp only [replaceVarList, freeVarsList] at hv ⊢
      rcases varSet_contains_union_elim hv with h1 | h2
      · rcases freeVars_replaceVar_elim x repl e v h1 with ha | hb
        · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_left _ _ _ ha'))
        · exact .inr hb
      · rcases freeVarsList_replaceVar_elim x repl rest v h2 with ha | hb
        · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_right _ _ _ ha'))
        · exact .inr hb
  termination_by es => sizeOf es

  theorem freeVarsLet_replaceVar_elim (x : VarId) (repl : Expr) :
      ∀ (binds : List (VarId × Expr × Bool)) (body : Expr) (v : VarId),
        (freeVarsLet (replaceVarLet x repl binds body).1
          (replaceVarLet x repl binds body).2).contains v = true →
        ((freeVarsLet binds body).erase x).contains v = true ∨ (freeVars repl).contains v = true
    | [], body, v, hv => by
      simp only [replaceVarLet, freeVarsLet] at hv ⊢
      exact freeVars_replaceVar_elim x repl body v hv
    | (y, rhs, er) :: rest, body, v, hv => by
      rw [replaceVarLet] at hv
      dsimp only at hv
      split at hv
      · rename_i hyx
        simp only [freeVarsLet] at hv ⊢
        rcases varSet_contains_union_elim hv with h1 | h2
        · rcases freeVars_replaceVar_elim x repl rhs v h1 with ha | hb
          · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
            exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_left _ _ _ ha'))
          · exact .inr hb
        · obtain ⟨h2', hyv⟩ := varSet_contains_erase_elim h2
          have hxv : (x == v) = false := varId_beq_ne_left (by simpa using hyx) hyv
          exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_right _ _ _ h2))
      · simp only [freeVarsLet] at hv ⊢
        rcases varSet_contains_union_elim hv with h1 | h2
        · rcases freeVars_replaceVar_elim x repl rhs v h1 with ha | hb
          · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
            exact .inl (VarSet.contains_erase_ne _ x v hxv (VarSet.contains_union_left _ _ _ ha'))
          · exact .inr hb
        · obtain ⟨h2', hyv⟩ := varSet_contains_erase_elim h2
          rcases freeVarsLet_replaceVar_elim x repl rest body v h2' with ha | hb
          · obtain ⟨ha', hxv⟩ := varSet_contains_erase_elim ha
            exact .inl (VarSet.contains_erase_ne _ x v hxv
              (VarSet.contains_union_right _ _ _ (VarSet.contains_erase_ne _ y v hyv ha')))
          · exact .inr hb
  termination_by binds body => sizeOf binds + sizeOf body
end

omit sv in
private theorem freeVars_replaceVar_not_contains (x b : VarId) (repl e : Expr)
    (hrepl : (freeVars repl).contains b = false) (he : (freeVars e).contains b = false) :
    (freeVars (replaceVar x repl e)).contains b = false := by
  cases hc : (freeVars (replaceVar x repl e)).contains b
  · rfl
  · rcases freeVars_replaceVar_elim x repl e b hc with h1 | h2
    · obtain ⟨h1', _⟩ := varSet_contains_erase_elim h1
      rw [h1'] at he; cases he
    · rw [h2] at hrepl; cases hrepl

omit sv in
private theorem dropSubst_preserves_mapped (y b : VarId) (σ : List (VarId × Expr))
    (hyb : (y == b) = false) (hm : (σ.find? (fun p => p.1 == b)).isSome = true) :
    ((dropSubst y σ).find? (fun p => p.1 == b)).isSome = true := by
  induction σ with
  | nil => simp at hm
  | cons p rest ih =>
    simp only [dropSubst, List.filter_cons]
    cases hp : (p.1 == b)
    · simp only [List.find?_cons, hp] at hm
      split
      · simp only [List.find?_cons, hp]; exact ih hm
      · exact ih hm
    · have hpy : (p.1 == y) = false :=
        varId_beq_ne_left (varId_beq_symm hp) (varId_beq_symm_false hyb)
      simp [hpy, List.find?_cons, hp]

omit sv in
mutual
  theorem cleanWalk_not_free_of_mapped (b : VarId) :
      ∀ (σ : List (VarId × Expr)) (e : Expr),
        (σ.find? (fun p => p.1 == b)).isSome = true →
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        (freeVars (cleanWalk σ e)).contains b = false
    | σ, .Var x, hm, hfv => by
      rw [cleanWalk]; unfold lookupSubst
      cases hx : (x == b)
      · cases hf : σ.find? (fun p => p.1 == x) with
        | none => simp [freeVars, varSet_singleton_contains, hx]
        | some p => exact hfv p (List.mem_of_find?_eq_some hf)
      · have hfind : (σ.find? (fun p => p.1 == x)).isSome = true := by
          have : (fun p : VarId × Expr => p.1 == x) = (fun p : VarId × Expr => p.1 == b) := by
            funext p
            cases hp : (p.1 == b)
            · exact varId_beq_symm_false (varId_beq_ne_left (varId_beq_symm hx) (varId_beq_symm_false hp))
            · exact varId_beq_trans hp (varId_beq_symm hx)
          rwa [this]
        cases hf : σ.find? (fun p => p.1 == x) with
        | none => rw [hf] at hfind; simp at hfind
        | some p => exact hfv p (List.mem_of_find?_eq_some hf)
    | _, .Lit _, _, _ | _, .Builtin _, _, _ | _, .Error, _, _ => by
      rw [cleanWalk]; simp [freeVars]
    | σ, .Lam x body, hm, hfv => by
      rw [cleanWalk]; simp only [freeVars]
      cases hxb : (x == b)
      · refine varSet_erase_contains_of_not_contains (.inr ?_)
        exact cleanWalk_not_free_of_mapped b (dropSubst x σ) body
          (dropSubst_preserves_mapped x b σ hxb hm) (fun p hp => hfv p (dropSubst_mem hp))
      · exact varSet_erase_contains_of_not_contains (.inl hxb)
    | σ, .Fix f body, hm, hfv => by
      rw [cleanWalk]; simp only [freeVars]
      cases hfb : (f == b)
      · refine varSet_erase_contains_of_not_contains (.inr ?_)
        exact cleanWalk_not_free_of_mapped b (dropSubst f σ) body
          (dropSubst_preserves_mapped f b σ hfb hm) (fun p hp => hfv p (dropSubst_mem hp))
      · exact varSet_erase_contains_of_not_contains (.inl hfb)
    | σ, .App fn arg, hm, hfv => by
      rw [cleanWalk]
      have hfn := cleanWalk_not_free_of_mapped b σ fn hm hfv
      have harg := cleanWalk_not_free_of_mapped b σ arg hm hfv
      dsimp only
      split
      · rename_i x body' heq
        rw [heq] at hfn ⊢
        have beta_free : (freeVars (replaceVar x (cleanWalk σ arg) body')).contains b = false := by
          simp only [freeVars] at hfn
          cases hxb : (x == b)
          · have hbody' : (freeVars body').contains b = false := by
              cases hc : (freeVars body').contains b
              · rfl
              · rw [VarSet.contains_erase_ne _ x b hxb hc] at hfn; cases hfn
            exact freeVars_replaceVar_not_contains x b (cleanWalk σ arg) body' harg hbody'
          · cases hc : (freeVars (replaceVar x (cleanWalk σ arg) body')).contains b
            · rfl
            · rcases freeVars_replaceVar_elim x (cleanWalk σ arg) body' b hc with h1 | h2
              · obtain ⟨_, hxb'⟩ := varSet_contains_erase_elim h1
                rw [hxb] at hxb'; cases hxb'
              · rw [h2] at harg; cases harg
        have app_free : (freeVars (Expr.App (.Lam x body') (cleanWalk σ arg))).contains b = false := by
          conv in freeVars (Expr.App _ _) => unfold freeVars
          exact VarSet.union_not_contains_fwd _ _ _ hfn harg
        split
        all_goals first
          | (simp only [↓reduceIte]; exact beta_free)
          | (simp only [Bool.false_eq_true, ↓reduceIte]; exact app_free)
          | (by_cases hc : countOccurrences x body' ≤ 1
             · simp only [decide_eq_true hc, ↓reduceIte]; exact beta_free
             · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]; exact app_free)
      · simp only [freeVars]; exact VarSet.union_not_contains_fwd _ _ _ hfn harg
    | σ, .Force inner, hm, hfv => by
      rw [cleanWalk]
      have hi := cleanWalk_not_free_of_mapped b σ inner hm hfv
      split
      · rename_i body' heq; rw [heq] at hi; simp only [freeVars] at hi; exact hi
      · simp only [freeVars]; exact hi
    | σ, .Delay inner, hm, hfv => by
      rw [cleanWalk]; simp only [freeVars]; exact cleanWalk_not_free_of_mapped b σ inner hm hfv
    | σ, .Constr _ args, hm, hfv => by
      rw [cleanWalk]; simp only [freeVars]
      exact cleanList_not_free_of_mapped b σ args hm hfv
    | σ, .Case scrut alts, hm, hfv => by
      rw [cleanWalk]; simp only [freeVars]
      exact VarSet.union_not_contains_fwd _ _ _
        (cleanWalk_not_free_of_mapped b σ scrut hm hfv)
        (cleanList_not_free_of_mapped b σ alts hm hfv)
    | σ, .Let binds body, hm, hfv => by
      rw [cleanWalk, freeVars_mkLet]
      exact cleanBinds_not_free_of_mapped b σ (flattenBindings binds body).1 (flattenBindings binds body).2 hm hfv
  termination_by _ e => 2 * exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := StructuralClean.exprSize_pos scrut; omega)
      | (have hflat := StructuralClean.exprSize_flattenBindings binds body; simp only [exprSize]; omega)

  theorem cleanList_not_free_of_mapped (b : VarId) :
      ∀ (σ : List (VarId × Expr)) (es : List Expr),
        (σ.find? (fun p => p.1 == b)).isSome = true →
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        (freeVarsList (cleanList σ es)).contains b = false
    | _, [], _, _ => by simp [cleanList, freeVarsList]
    | σ, e :: rest, hm, hfv => by
      rw [cleanList]; simp only [freeVarsList]
      exact VarSet.union_not_contains_fwd _ _ _
        (cleanWalk_not_free_of_mapped b σ e hm hfv)
        (cleanList_not_free_of_mapped b σ rest hm hfv)
  termination_by _ es => 2 * exprSizeList es + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := StructuralClean.exprSize_pos e; omega)

  theorem cleanBinds_not_free_of_mapped (b : VarId) :
      ∀ (σ : List (VarId × Expr)) (binds : List (VarId × Expr × Bool)) (body : Expr),
        (σ.find? (fun p => p.1 == b)).isSome = true →
        (∀ p ∈ σ, (freeVars p.2).contains b = false) →
        (freeVars (.Let (cleanBinds σ binds body).1 (cleanBinds σ binds body).2)).contains b = false
    | σ, [], body, hm, hfv => by
      rw [cleanBinds]; simp only [freeVars, freeVarsLet]
      exact cleanWalk_not_free_of_mapped b σ body hm hfv
    | σ, (binder, rhs, er) :: rest, body, hm, hfv => by
      have hrhs := cleanWalk_not_free_of_mapped b σ rhs hm hfv
      rw [cleanBinds]; dsimp only
      have ext_cons : ∀ (repl : Expr), (freeVars repl).contains b = false →
          (freeVars (.Let (cleanBinds ((binder, repl) :: σ) rest body).1
            (cleanBinds ((binder, repl) :: σ) rest body).2)).contains b = false := by
        intro repl hrepl
        refine cleanBinds_not_free_of_mapped b ((binder, repl) :: σ) rest body ?_ ?_
        · simp only [List.find?_cons]
          split
          · rfl
          · exact hm
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hrepl
          · exact hfv p hp
      have keep_raw :
          (freeVars (.Let ((binder, cleanWalk σ rhs, er) :: (cleanBinds (dropSubst binder σ) rest body).1)
            (cleanBinds (dropSubst binder σ) rest body).2)).contains b = false := by
        simp only [freeVars, freeVarsLet]
        cases hbb : (binder == b)
        · have ih := cleanBinds_not_free_of_mapped b (dropSubst binder σ) rest body
            (dropSubst_preserves_mapped binder b σ hbb hm) (fun p hp => hfv p (dropSubst_mem hp))
          simp only [freeVars] at ih
          exact VarSet.union_not_contains_fwd _ _ _ hrhs
            (varSet_erase_contains_of_not_contains (.inr ih))
        · exact VarSet.union_not_contains_fwd _ _ _ hrhs
            (varSet_erase_contains_of_not_contains (.inl hbb))
      have keep_branch :
          (freeVars (.Let (let res := cleanBinds (dropSubst binder σ) rest body
            if !usedIn binder res.1 res.2 && isPure (cleanWalk σ rhs) then res
            else ((binder, cleanWalk σ rhs, er) :: res.1, res.2)).1
            (let res := cleanBinds (dropSubst binder σ) rest body
            if !usedIn binder res.1 res.2 && isPure (cleanWalk σ rhs) then res
            else ((binder, cleanWalk σ rhs, er) :: res.1, res.2)).2)).contains b = false := by
        dsimp only
        cases hbb : (binder == b)
        · have ih := cleanBinds_not_free_of_mapped b (dropSubst binder σ) rest body
            (dropSubst_preserves_mapped binder b σ hbb hm) (fun p hp => hfv p (dropSubst_mem hp))
          split
          · exact ih
          · simp only [freeVars, freeVarsLet] at ih ⊢
            exact VarSet.union_not_contains_fwd _ _ _ hrhs
              (varSet_erase_contains_of_not_contains (.inr ih))
        · split
          · rename_i hdead
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead
            have hnb : (freeVars (.Let (cleanBinds (dropSubst binder σ) rest body).1
                (cleanBinds (dropSubst binder σ) rest body).2)).contains binder = false := by
              simpa [usedIn] using hdead.1
            rwa [varSet_contains_congr _ hbb] at hnb
          · simp only [freeVars, freeVarsLet]
            exact VarSet.union_not_contains_fwd _ _ _ hrhs
              (varSet_erase_contains_of_not_contains (.inl hbb))
      split
      · rename_i target heq
        rw [heq] at hrhs
        split
        · exact keep_raw
        · exact ext_cons (.Var target) hrhs
      · split
        · exact cleanBinds_not_free_of_mapped b σ rest body hm hfv
        · split
          · exact ext_cons (cleanWalk σ rhs) hrhs
          · exact keep_branch
  termination_by _ binds body => 2 * (exprSizeBinds binds + exprSize body) + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := StructuralClean.exprSize_pos body; omega)
      | (simp only [exprSizeBinds]; have := StructuralClean.exprSize_pos rhs; omega)
end

omit sv in
mutual
  theorem cleanWalk_hygiene :
      ∀ {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)} (e : Expr),
        CleanInv seen fv₀ allowed σ e →
        bindersAvoid allowed (cleanWalk σ e) = true ∧
          ∀ v, (freeVars (cleanWalk σ e)).contains v = true → allowed.contains v = true
    | seen, fv₀, allowed, σ, .Var x, h => by
      rw [cleanWalk]
      unfold lookupSubst
      cases hf : σ.find? (fun entry => entry.1 == x) with
      | none =>
        refine ⟨by simp [bindersAvoid], fun v hv => h.fvAllowed v hv⟩
      | some p =>
        have hp := List.mem_of_find?_eq_some hf
        exact ⟨h.bindersAvoidSubst p hp, fun v hv => h.substFv p hp v hv⟩
    | _, _, _, _, .Lit _, _
    | _, _, _, _, .Builtin _, _
    | _, _, _, _, .Error, _ => by
      rw [cleanWalk]; refine ⟨by simp [bindersAvoid], fun _ hv => by simp [freeVars] at hv⟩
    | seen, fv₀, allowed, σ, .Lam x body, h => by
      rw [cleanWalk]
      have ⟨ih1, ih2⟩ := cleanWalk_hygiene body h.lam
      have hxb : allowed.contains x = false := by
        have := h.bindersAvoidAllowed
        simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      refine ⟨?_, ?_⟩
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true', hxb, true_and]
        exact bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ ih1
      · intro v hv
        simp only [freeVars] at hv
        obtain ⟨hv', hxv⟩ := varSet_contains_erase_elim hv
        have ha := ih2 v hv'
        rw [VarSet.contains_insert_elim] at ha
        rcases ha with ha | ha
        · exact ha
        · rw [ha] at hxv; cases hxv
    | seen, fv₀, allowed, σ, .Fix f body, h => by
      rw [cleanWalk]
      have ⟨ih1, ih2⟩ := cleanWalk_hygiene body h.fix
      have hfb : allowed.contains f = false := by
        have := h.bindersAvoidAllowed
        simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      refine ⟨?_, ?_⟩
      · simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true', hfb, true_and]
        exact bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ ih1
      · intro v hv
        simp only [freeVars] at hv
        obtain ⟨hv', hfv⟩ := varSet_contains_erase_elim hv
        have ha := ih2 v hv'
        rw [VarSet.contains_insert_elim] at ha
        rcases ha with ha | ha
        · exact ha
        · rw [ha] at hfv; cases hfv
    | seen, fv₀, allowed, σ, .App fn arg, h => by
      rw [cleanWalk]
      obtain ⟨hfn, mid, harg, _⟩ := h.app
      have ⟨ihf1, ihf2⟩ := cleanWalk_hygiene fn hfn
      have ⟨iha1, iha2⟩ := cleanWalk_hygiene arg harg
      dsimp only
      split
      · rename_i x body' heq
        rw [heq] at ihf1 ihf2 ⊢
        simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at ihf1
        have beta_hyg :
            bindersAvoid allowed (replaceVar x (cleanWalk σ arg) body') = true ∧
              ∀ v, (freeVars (replaceVar x (cleanWalk σ arg) body')).contains v = true →
                allowed.contains v = true := by
          refine ⟨bindersAvoid_replaceVar iha1 body' ihf1.2, fun v hv => ?_⟩
          rcases freeVars_replaceVar_elim x (cleanWalk σ arg) body' v hv with h1 | h2
          · simp only [freeVars] at ihf2; exact ihf2 v h1
          · exact iha2 v h2
        have app_hyg :
            bindersAvoid allowed (Expr.App (.Lam x body') (cleanWalk σ arg)) = true ∧
              ∀ v, (freeVars (Expr.App (.Lam x body') (cleanWalk σ arg))).contains v = true →
                allowed.contains v = true := by
          exact ⟨by simp [bindersAvoid, ihf1.1, ihf1.2, iha1], fun v hv => by
            conv at hv in freeVars (Expr.App _ _) => unfold freeVars
            rcases varSet_contains_union_elim hv with h1 | h2
            · exact ihf2 v h1
            · exact iha2 v h2⟩
        split
        all_goals first
          | (simp only [↓reduceIte]; exact beta_hyg)
          | (simp only [Bool.false_eq_true, ↓reduceIte]; exact app_hyg)
          | (by_cases hc : countOccurrences x body' ≤ 1
             · simp only [decide_eq_true hc, ↓reduceIte]; exact beta_hyg
             · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]; exact app_hyg)
      · exact ⟨by simp [bindersAvoid, ihf1, iha1], fun v hv => by
          simp only [freeVars] at hv
          rcases varSet_contains_union_elim hv with h1 | h2
          · exact ihf2 v h1
          · exact iha2 v h2⟩
    | seen, fv₀, allowed, σ, .Force inner, h => by
      rw [cleanWalk]
      have ⟨ih1, ih2⟩ := cleanWalk_hygiene inner h.force
      split
      · rename_i body' heq
        rw [heq] at ih1 ih2
        simp only [bindersAvoid] at ih1
        simp only [freeVars] at ih2
        exact ⟨ih1, ih2⟩
      · exact ⟨by simp [bindersAvoid, ih1], fun v hv => by simp only [freeVars] at hv; exact ih2 v hv⟩
    | seen, fv₀, allowed, σ, .Delay inner, h => by
      rw [cleanWalk]
      have ⟨ih1, ih2⟩ := cleanWalk_hygiene inner h.delay
      exact ⟨by simp [bindersAvoid, ih1], fun v hv => by simp only [freeVars] at hv; exact ih2 v hv⟩
    | seen, fv₀, allowed, σ, .Constr tag args, h => by
      rw [cleanWalk]
      obtain ⟨s, hs⟩ := h.ws
      unfold wellScopedAux at hs
      have ⟨ih1, ih2⟩ := cleanList_hygiene args hs h.allowedSub
        (fun v hv => h.fvAllowed v (by simp only [freeVars]; exact hv))
        h.substKeys h.substAtoms h.substFv
      exact ⟨by simp [bindersAvoid, ih1], fun v hv => by simp only [freeVars] at hv; exact ih2 v hv⟩
    | seen, fv₀, allowed, σ, .Case scrut alts, h => by
      rw [cleanWalk]
      obtain ⟨hscrut, mid, s, halts, hmono, hfv_alts⟩ := h.case
      have ⟨ihs1, ihs2⟩ := cleanWalk_hygiene scrut hscrut
      have ⟨iha1, iha2⟩ := cleanList_hygiene alts halts
        (fun v hv => (h.allowedSub v hv).elim (fun h' => .inl (hmono v h')) .inr)
        hfv_alts (fun p hp => hmono p.1 (h.substKeys p hp)) h.substAtoms h.substFv
      refine ⟨by simp [bindersAvoid, ihs1, iha1], fun v hv => ?_⟩
      simp only [freeVars] at hv
      rcases varSet_contains_union_elim hv with h1 | h2
      · exact ihs2 v h1
      · exact iha2 v h2
    | seen, fv₀, allowed, σ, .Let binds body, h => by
      rw [cleanWalk]
      have hflat := h.letFlatten
      have _hflat_sz := StructuralClean.exprSize_flattenBindings binds body
      have ⟨ih1, ih2, ih3⟩ := cleanBinds_hygiene (flattenBindings binds body).1 (flattenBindings binds body).2 hflat
      refine ⟨bindersAvoid_mkLet allowed _ _ ih1 ih2, fun v hv => ?_⟩
      rw [freeVars_mkLet] at hv
      exact ih3 v hv
  termination_by _ _ _ _ e _ => 2 * exprSize e
  decreasing_by
    all_goals (try simp only [exprSize]; omega)

  theorem cleanList_hygiene :
      ∀ {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
        (es : List Expr) {s : VarSet},
        wellScopedListAux seen fv₀ es = some s →
        (∀ v, allowed.contains v = true → seen.contains v = true ∨ fv₀.contains v = true) →
        (∀ v, (freeVarsList es).contains v = true → allowed.contains v = true) →
        (∀ p ∈ σ, seen.contains p.1 = true) →
        (∀ p ∈ σ, isAtomicSubst p.2 = true) →
        (∀ p ∈ σ, ∀ v, (freeVars p.2).contains v = true → allowed.contains v = true) →
        bindersAvoidList allowed (cleanList σ es) = true ∧
          ∀ v, (freeVarsList (cleanList σ es)).contains v = true → allowed.contains v = true
    | _, _, _, _, [], _, _, _, _, _, _, _ => by
      rw [cleanList]; refine ⟨by simp [bindersAvoidList], fun _ hv => by simp [freeVarsList] at hv⟩
    | seen, fv₀, allowed, σ, e :: rest, s, hws, hall, hfv, hkeys, hatoms, hsfv => by
      rw [cleanList]
      unfold wellScopedListAux at hws; simp only [bind, Option.bind] at hws
      split at hws
      · cases hws
      · rename_i mid hmid
        have hmono := wellScopedAux_seen_mono hmid
        have he : CleanInv seen fv₀ allowed σ e :=
          ⟨⟨mid, hmid⟩, hall,
            fun v hv => hfv v (by simp only [freeVarsList]; exact VarSet.contains_union_left _ _ _ hv),
            hkeys, hatoms, hsfv⟩
        have _hpos_e := StructuralClean.exprSize_pos e
        have ⟨ihe1, ihe2⟩ := cleanWalk_hygiene e he
        have ⟨ihr1, ihr2⟩ := cleanList_hygiene rest hws
          (fun v hv => (hall v hv).elim (fun h' => .inl (hmono v h')) .inr)
          (fun v hv => hfv v (by simp only [freeVarsList]; exact VarSet.contains_union_right _ _ _ hv))
          (fun p hp => hmono p.1 (hkeys p hp)) hatoms hsfv
        refine ⟨by simp [bindersAvoidList, ihe1, ihr1], fun v hv => ?_⟩
        simp only [freeVarsList] at hv
        rcases varSet_contains_union_elim hv with h1 | h2
        · exact ihe2 v h1
        · exact ihr2 v h2
  termination_by _ _ _ _ es _ _ _ _ _ _ _ => 2 * exprSizeList es + 1
  decreasing_by
    all_goals (try simp only [exprSizeList]; omega)

  theorem cleanBinds_hygiene :
      ∀ {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
        (binds : List (VarId × Expr × Bool)) (body : Expr),
        CleanInv seen fv₀ allowed σ (.Let binds body) →
        let res := cleanBinds σ binds body
        bindersAvoidLet allowed res.1 res.2 = true ∧
          bindersAvoid allowed res.2 = true ∧
          ∀ v, (freeVars (.Let res.1 res.2)).contains v = true → allowed.contains v = true
    | seen, fv₀, allowed, σ, [], body, h => by
      rw [cleanBinds]; dsimp only
      have ⟨ih1, ih2⟩ := cleanWalk_hygiene body h.letNil
      exact ⟨by simpa [bindersAvoidLet] using ih1, ih1,
        fun v hv => by simp only [freeVars, freeVarsLet] at hv; exact ih2 v hv⟩
    | seen, fv₀, allowed, σ, (binder, rhs, er) :: rest, body, h => by
      have _hpos_rhs := StructuralClean.exprSize_pos rhs
      have _hpos_body := StructuralClean.exprSize_pos body
      obtain ⟨hrhs, mid, hmid, hmono, hbm, hbf, hba, hnb, hnfv, htail⟩ := h.letHead
      have ⟨ihr1, ihr2⟩ := cleanWalk_hygiene rhs hrhs
      rw [cleanBinds]
      dsimp only
      have extend_hyg : ∀ (repl : Expr),
          isAtomicSubst repl = true →
          bindersAvoid allowed repl = true →
          (∀ v, (freeVars repl).contains v = true → allowed.contains v = true) →
          (freeVars repl).contains binder = false →
          bindersAvoidLet allowed (cleanBinds ((binder, repl) :: σ) rest body).1
            (cleanBinds ((binder, repl) :: σ) rest body).2 = true ∧
          bindersAvoid allowed (cleanBinds ((binder, repl) :: σ) rest body).2 = true ∧
          ∀ v, (freeVars (.Let (cleanBinds ((binder, repl) :: σ) rest body).1
            (cleanBinds ((binder, repl) :: σ) rest body).2)).contains v = true →
            allowed.contains v = true := by
        intro repl hatom havRepl hfvRepl hnoB
        have htail' : CleanInv (mid.insert binder) fv₀ (allowed.insert binder) ((binder, repl) :: σ) (.Let rest body) := by
          refine ⟨htail.ws, htail.allowedSub, htail.fvAllowed, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact VarSet.contains_insert_self _ _
            · exact htail.substKeys p hp
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hatom
            · exact htail.substAtoms p hp
          · intro p hp v hv
            rcases List.mem_cons.mp hp with rfl | hp
            · exact VarSet.contains_insert_of_contains _ _ _ (hfvRepl v hv)
            · exact htail.substFv p hp v hv
        have ⟨ih1, ih2, ih3⟩ := cleanBinds_hygiene rest body htail'
        have hnoB_res : (freeVars (.Let (cleanBinds ((binder, repl) :: σ) rest body).1
            (cleanBinds ((binder, repl) :: σ) rest body).2)).contains binder = false := by
          refine cleanBinds_not_free_of_mapped binder ((binder, repl) :: σ) rest body
            (by simp [List.find?_cons, varId_beq_refl]) ?_
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hnoB
          · exact hnfv p hp
        refine ⟨bindersAvoidLet_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ _ ih1,
          bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ ih2,
          fun v hv => ?_⟩
        have ha := ih3 v hv
        rw [VarSet.contains_insert_elim] at ha
        rcases ha with ha | ha
        · exact ha
        · rw [← varSet_contains_congr _ ha] at hv
          rw [hnoB_res] at hv; cases hv
      split
      · rename_i target heq
        rw [heq] at ihr1 ihr2
        split
        · rename_i htb
          have htall := ihr2 target (by simp [freeVars, varSet_singleton_contains, varId_beq_refl])
          rw [varSet_contains_congr allowed (by simpa using htb), hba] at htall; cases htall
        · exact extend_hyg (.Var target) rfl (by simp [bindersAvoid]) ihr2 (by
            rename_i htb
            simp only [freeVars, varSet_singleton_contains]
            simpa using htb)
      · split
        · rename_i hdead
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead
          have hnoB : (freeVars (.Let rest body)).contains binder = false := by
            simpa [usedIn] using hdead.1
          have htail' : CleanInv (mid.insert binder) fv₀ allowed σ (.Let rest body) := by
            refine ⟨htail.ws,
              fun v hv => (h.allowedSub v hv).elim
                (fun h' => .inl (VarSet.contains_insert_of_contains _ _ _ (hmono v h'))) .inr,
              fun v hv => ?_,
              htail.substKeys, htail.substAtoms,
              fun p hp v hv => h.substFv p hp v hv⟩
            have hbv : (binder == v) = false := by
              cases hc : (binder == v)
              · rfl
              · rw [← varSet_contains_congr _ hc, hnoB] at hv; cases hv
            exact h.fvAllowed v (by
              simp only [freeVars, freeVarsLet] at hv ⊢
              exact VarSet.contains_union_right _ _ _ (VarSet.contains_erase_ne _ binder v hbv hv))
          exact cleanBinds_hygiene rest body htail'
        · split
          · rename_i hsingle
            simp only [Bool.and_eq_true] at hsingle
            have hlitB : isLitOrBuiltin (cleanWalk σ rhs) = true := hsingle.2
            have hatom : isAtomicSubst (cleanWalk σ rhs) = true := by
              cases hc : cleanWalk σ rhs <;> simp [isLitOrBuiltin, hc] at hlitB <;> simp [isAtomicSubst]
            have hnoB : (freeVars (cleanWalk σ rhs)).contains binder = false := by
              cases hc : cleanWalk σ rhs <;> simp [isLitOrBuiltin, hc] at hlitB <;> simp [freeVars]
            exact extend_hyg (cleanWalk σ rhs) hatom ihr1 ihr2 hnoB
          · have htail' : CleanInv (mid.insert binder) fv₀ (allowed.insert binder)
                (dropSubst binder σ) (.Let rest body) := by
              rw [dropSubst_noop σ hnb]; exact htail
            have ⟨ih1, ih2, ih3⟩ := cleanBinds_hygiene rest body htail'
            split
            · rename_i hdead'
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead'
              have hnoB' : (freeVars (.Let (cleanBinds (dropSubst binder σ) rest body).1
                  (cleanBinds (dropSubst binder σ) rest body).2)).contains binder = false := by
                simpa [usedIn] using hdead'.1
              refine ⟨bindersAvoidLet_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ _ ih1,
                bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ ih2,
                fun v hv => ?_⟩
              have ha := ih3 v hv
              rw [VarSet.contains_insert_elim] at ha
              rcases ha with ha | ha
              · exact ha
              · rw [← varSet_contains_congr _ ha] at hv
                rw [hnoB'] at hv; cases hv
            · refine ⟨?_, bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ ih2,
                fun v hv => ?_⟩
              · simp only [bindersAvoidLet, Bool.and_eq_true, Bool.not_eq_true']
                exact ⟨⟨hba, ihr1⟩, bindersAvoidLet_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ _ ih1⟩
              · simp only [freeVars, freeVarsLet] at hv
                rcases varSet_contains_union_elim hv with h1 | h2
                · exact ihr2 v h1
                · obtain ⟨h2', hbv⟩ := varSet_contains_erase_elim h2
                  have ha := ih3 v (by simp only [freeVars]; exact h2')
                  rw [VarSet.contains_insert_elim] at ha
                  rcases ha with ha | ha
                  · exact ha
                  · rw [ha] at hbv; cases hbv
  termination_by _ _ _ _ binds body _ => 2 * (exprSizeBinds binds + exprSize body) + 1
  decreasing_by
    all_goals (try simp only [exprSizeBinds]; omega)
end

omit sv in
private theorem isAtom_of_isLitOrBuiltin {e : Expr} (h : isLitOrBuiltin e = true) :
    e.isAtom = true := by
  cases e <;> simp [isLitOrBuiltin, Expr.isAtom] at h ⊢

omit sv in
private theorem applySubst_nonlam_of_nonlam (σ : List (VarId × Expr)) (hσ : ∀ p ∈ σ, isAtomicSubst p.2 = true)
    (e : Expr) (hn : ∀ x b, e ≠ .Lam x b) : ∀ x b, applySubst σ e ≠ .Lam x b := by
  cases e with
  | Var v =>
    intro x b h
    simp only [applySubst] at h
    unfold lookupSubst at h
    cases hf : σ.find? (fun p => p.1 == v) with
    | none => rw [hf] at h; cases h
    | some p =>
      have ha := hσ p (List.mem_of_find?_eq_some hf)
      rw [hf] at h
      obtain ⟨k, repl⟩ := p
      dsimp only at ha h ⊢
      cases hr : repl <;> simp [isAtomicSubst, hr] at ha <;> rw [hr] at h <;> cases h
  | Lam x b => exact absurd rfl (hn x b)
  | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ =>
    intro x b h; simp [applySubst] at h

mutual
  theorem cleanWalk_refines :
      ∀ {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)} (e : Expr),
        CleanInv seen fv₀ allowed σ e →
        MIRCtxRefines (applySubst σ e) (cleanWalk σ e)
    | _, _, _, σ, .Var _, _
    | _, _, _, σ, .Lit _, _
    | _, _, _, σ, .Builtin _, _
    | _, _, _, σ, .Error, _ => by
      rw [cleanWalk, applySubst]; exact mirCtxRefines_refl _
    | seen, fv₀, allowed, σ, .Lam x body, h => by
      rw [cleanWalk, applySubst]
      exact mirCtxRefines_lam (cleanWalk_refines body h.lam)
    | seen, fv₀, allowed, σ, .Fix f (.Lam x inner), h => by
      rw [cleanWalk, applySubst]
      have h' := h.fix
      have hlam := h'.lam
      rw [cleanWalk, applySubst]
      exact mirCtxRefines_fix_lam (cleanWalk_refines inner hlam)
    | seen, fv₀, allowed, σ, .Fix f (.Var _), h
    | seen, fv₀, allowed, σ, .Fix f (.Lit _), h
    | seen, fv₀, allowed, σ, .Fix f (.Builtin _), h
    | seen, fv₀, allowed, σ, .Fix f .Error, h
    | seen, fv₀, allowed, σ, .Fix f (.Fix _ _), h
    | seen, fv₀, allowed, σ, .Fix f (.App _ _), h
    | seen, fv₀, allowed, σ, .Fix f (.Force _), h
    | seen, fv₀, allowed, σ, .Fix f (.Delay _), h
    | seen, fv₀, allowed, σ, .Fix f (.Constr _ _), h
    | seen, fv₀, allowed, σ, .Fix f (.Case _ _), h
    | seen, fv₀, allowed, σ, .Fix f (.Let _ _), h => by
      rw [cleanWalk, applySubst]
      exact mirCtxRefines_fix_nonlam_lhs
        (applySubst_nonlam_of_nonlam (dropSubst f σ) (fun p hp => h.substAtoms p (dropSubst_mem hp))
          _ (by intros; simp))
    | seen, fv₀, allowed, σ, .App fn arg, h => by
      rw [cleanWalk, applySubst]
      obtain ⟨hfn, mid, harg, _⟩ := h.app
      have rfn := cleanWalk_refines fn hfn
      have rarg := cleanWalk_refines arg harg
      have rapp := mirCtxRefines_app rfn rarg
      have ⟨ihf1, _⟩ := cleanWalk_hygiene fn hfn
      have ⟨_, iha2⟩ := cleanWalk_hygiene arg harg
      dsimp only
      split
      · rename_i x body' heq
        rw [heq] at rapp ihf1 ⊢
        simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at ihf1
        have beta_ref : (cleanWalk σ arg).isAtom = true →
            MIRCtxRefines (.App (.Lam x body') (cleanWalk σ arg))
              (replaceVar x (cleanWalk σ arg) body') := fun hatom =>
          subst_atom_app_refines hatom (bindersAvoid_mono iha2 body' ihf1.2)
        split
        all_goals first
          | (rename_i _ heqa; simp only [↓reduceIte]; exact mirCtxRefines_trans rapp (beta_ref (by rw [heqa]; rfl)))
          | (simp only [Bool.false_eq_true, ↓reduceIte]; exact rapp)
          | (rename_i _ heqa
             by_cases hc : countOccurrences x body' ≤ 1
             · simp only [decide_eq_true hc, ↓reduceIte]
               exact mirCtxRefines_trans rapp (beta_ref (by rw [heqa]; rfl))
             · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
               exact rapp)
      · exact rapp
    | seen, fv₀, allowed, σ, .Force inner, h => by
      rw [cleanWalk, applySubst]
      have ri := mirCtxRefines_force (cleanWalk_refines inner h.force)
      split
      · rename_i body' heq
        rw [heq] at ri
        exact mirCtxRefines_trans ri (ForceDelaySoundness.mirCtxRefines_force_delay body')
      · exact ri
    | seen, fv₀, allowed, σ, .Delay inner, h => by
      rw [cleanWalk, applySubst]
      exact mirCtxRefines_delay (cleanWalk_refines inner h.delay)
    | _, _, _, σ, .Constr _ [], _ => by
      rw [cleanWalk, applySubst, cleanList, applySubstList]; exact mirCtxRefines_refl _
    | seen, fv₀, allowed, σ, .Constr tag (hd :: tl), h => by
      rw [cleanWalk, applySubst, cleanList, applySubstList]
      obtain ⟨s, hs⟩ := h.ws
      unfold wellScopedAux wellScopedListAux at hs
      simp only [bind, Option.bind] at hs
      split at hs
      · cases hs
      · rename_i mid hmid
        have hmono := wellScopedAux_seen_mono hmid
        have _hpos_hd := StructuralClean.exprSize_pos hd
        have hhd : CleanInv seen fv₀ allowed σ hd :=
          ⟨⟨mid, hmid⟩, h.allowedSub,
            fun v hv => h.fvAllowed v (by simp only [freeVars, freeVarsList]; exact VarSet.contains_union_left _ _ _ hv),
            h.substKeys, h.substAtoms, h.substFv⟩
        have rhd := cleanWalk_refines hd hhd
        have rtl := cleanList_refines tl hs
          (fun v hv => (h.allowedSub v hv).elim (fun h' => .inl (hmono v h')) .inr)
          (fun v hv => h.fvAllowed v (by simp only [freeVars, freeVarsList]; exact VarSet.contains_union_right _ _ _ hv))
          (fun p hp => hmono p.1 (h.substKeys p hp)) h.substAtoms h.substFv
        exact mirCtxRefines_constr rhd rtl
    | seen, fv₀, allowed, σ, .Case scrut alts, h => by
      rw [cleanWalk, applySubst]
      obtain ⟨hscrut, mid, s, halts, hmono, hfv_alts⟩ := h.case
      have rs := cleanWalk_refines scrut hscrut
      have ra := cleanList_refines alts halts
        (fun v hv => (h.allowedSub v hv).elim (fun h' => .inl (hmono v h')) .inr)
        hfv_alts (fun p hp => hmono p.1 (h.substKeys p hp)) h.substAtoms h.substFv
      exact mirCtxRefines_case rs ra
    | seen, fv₀, allowed, σ, .Let binds body, h => by
      rw [cleanWalk]
      have _hflat_sz := StructuralClean.exprSize_flattenBindings binds body
      refine mirCtxRefines_trans
        (mirCtxRefines_of_lowerEq fun env => (applySubst_flattenBindings_lowerEq σ binds body env).symm) ?_
      exact cleanBinds_refines (flattenBindings binds body).1 (flattenBindings binds body).2 h.letFlatten
  termination_by _ _ _ _ e _ => 2 * exprSize e
  decreasing_by
    all_goals (try simp only [exprSize, exprSizeList]; omega)

  theorem cleanList_refines :
      ∀ {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
        (es : List Expr) {s : VarSet},
        wellScopedListAux seen fv₀ es = some s →
        (∀ v, allowed.contains v = true → seen.contains v = true ∨ fv₀.contains v = true) →
        (∀ v, (freeVarsList es).contains v = true → allowed.contains v = true) →
        (∀ p ∈ σ, seen.contains p.1 = true) →
        (∀ p ∈ σ, isAtomicSubst p.2 = true) →
        (∀ p ∈ σ, ∀ v, (freeVars p.2).contains v = true → allowed.contains v = true) →
        ListRel MIRCtxRefines (applySubstList σ es) (cleanList σ es)
    | _, _, _, _, [], _, _, _, _, _, _, _ => by
      rw [cleanList, applySubstList]; exact trivial
    | seen, fv₀, allowed, σ, e :: rest, s, hws, hall, hfv, hkeys, hatoms, hsfv => by
      rw [cleanList, applySubstList]
      unfold wellScopedListAux at hws; simp only [bind, Option.bind] at hws
      split at hws
      · cases hws
      · rename_i mid hmid
        have hmono := wellScopedAux_seen_mono hmid
        have _hpos_e := StructuralClean.exprSize_pos e
        have he : CleanInv seen fv₀ allowed σ e :=
          ⟨⟨mid, hmid⟩, hall,
            fun v hv => hfv v (by simp only [freeVarsList]; exact VarSet.contains_union_left _ _ _ hv),
            hkeys, hatoms, hsfv⟩
        exact ⟨cleanWalk_refines e he, cleanList_refines rest hws
          (fun v hv => (hall v hv).elim (fun h' => .inl (hmono v h')) .inr)
          (fun v hv => hfv v (by simp only [freeVarsList]; exact VarSet.contains_union_right _ _ _ hv))
          (fun p hp => hmono p.1 (hkeys p hp)) hatoms hsfv⟩
  termination_by _ _ _ _ es _ _ _ _ _ _ _ => 2 * exprSizeList es + 1
  decreasing_by
    all_goals (try simp only [exprSizeList]; omega)

  theorem cleanBinds_refines :
      ∀ {seen fv₀ allowed : VarSet} {σ : List (VarId × Expr)}
        (binds : List (VarId × Expr × Bool)) (body : Expr),
        CleanInv seen fv₀ allowed σ (.Let binds body) →
        MIRCtxRefines (applySubst σ (.Let binds body))
          (mkLet (cleanBinds σ binds body).1 (cleanBinds σ binds body).2)
    | seen, fv₀, allowed, σ, [], body, h => by
      rw [cleanBinds]
      simp only [mkLet, applySubst, applySubstLet]
      exact mirCtxRefines_trans mirCtxRefines_let_nil (cleanWalk_refines body h.letNil)
    | seen, fv₀, allowed, σ, (binder, rhs, er) :: rest, body, h => by
      have _hpos_rhs := StructuralClean.exprSize_pos rhs
      have _hpos_body := StructuralClean.exprSize_pos body
      obtain ⟨hrhs, mid, hmid, hmono, hbm, hbf, hba, hnb, hnfv, htail⟩ := h.letHead
      have rrhs := cleanWalk_refines rhs hrhs
      have ⟨ihr1, ihr2⟩ := cleanWalk_hygiene rhs hrhs
      have step1 : MIRCtxRefines (applySubst σ (.Let ((binder, rhs, er) :: rest) body))
          (.Let [(binder, cleanWalk σ rhs, er)] (applySubst σ (.Let rest body))) := by
        refine mirCtxRefines_trans
          (mirCtxRefines_of_lowerEq (lowerTotalExpr_applySubst_let_cons σ binder rhs er rest body)) ?_
        rw [dropSubst_noop σ hnb]
        exact mirCtxRefines_let_rhs_head rrhs
      rw [cleanBinds]
      dsimp only
      have subst_drop : ∀ (repl : Expr),
          cleanWalk σ rhs = repl →
          repl.isAtom = true →
          isAtomicSubst repl = true →
          bindersAvoid allowed repl = true →
          (∀ v, (freeVars repl).contains v = true → allowed.contains v = true) →
          (freeVars repl).contains binder = false →
          MIRCtxRefines (applySubst σ (.Let ((binder, rhs, er) :: rest) body))
            (mkLet (cleanBinds ((binder, repl) :: σ) rest body).1
              (cleanBinds ((binder, repl) :: σ) rest body).2) := by
        intro repl hrepl_eq hatom hsat havRepl hfvRepl hnoB
        have step1' : MIRCtxRefines (applySubst σ (.Let ((binder, rhs, er) :: rest) body))
            (.Let [(binder, repl, er)] (applySubst σ (.Let rest body))) := by
          rwa [← hrepl_eq]
        have havTail : bindersAvoid (freeVars repl) (applySubst σ (.Let rest body)) = true := by
          have hav0 : bindersAvoid (allowed.insert binder) (.Let rest body) = true := htail.bindersAvoidAllowed
          have hav1 : bindersAvoid allowed (.Let rest body) = true :=
            bindersAvoid_mono (fun v hv => VarSet.contains_insert_of_contains _ _ _ hv) _ hav0
          have hav2 : bindersAvoid allowed (applySubst σ (.Let rest body)) = true :=
            bindersAvoid_applySubst allowed σ (.Let rest body) h.bindersAvoidSubst hav1
          exact bindersAvoid_mono hfvRepl _ hav2
        have havTail' : bindersAvoid (freeVars repl)
            (.Let (applySubstLet σ rest body).1 (applySubstLet σ rest body).2) = true := by
          simpa [applySubst] using havTail
        have hstep2a : MIRCtxRefines (.Let [(binder, repl, er)] (applySubst σ (.Let rest body)))
            (.Let ((binder, repl, er) :: (applySubstLet σ rest body).1) (applySubstLet σ rest body).2) := by
          refine mirCtxRefines_of_lowerEq fun env => ?_
          rw [applySubst]
          exact lowerTotalExpr_let_flatten_body [(binder, repl, er)]
            (applySubstLet σ rest body).1 (applySubstLet σ rest body).2 env
        have hstep2b : MIRCtxRefines
            (.Let ((binder, repl, er) :: (applySubstLet σ rest body).1) (applySubstLet σ rest body).2)
            (replaceVar binder repl (applySubst σ (.Let rest body))) := by
          rw [applySubst]
          exact subst_atom_let_refines (x := binder) (er := er) hatom havTail'
        have step2 := mirCtxRefines_trans hstep2a hstep2b
        have hrepl_apply : replaceVar binder repl (applySubst σ (.Let rest body)) =
            applySubst ((binder, repl) :: σ) (.Let rest body) :=
          replaceVar_applySubst binder repl σ (.Let rest body) hnb hnfv
        have htail' : CleanInv (mid.insert binder) fv₀ (allowed.insert binder) ((binder, repl) :: σ) (.Let rest body) := by
          refine ⟨htail.ws, htail.allowedSub, htail.fvAllowed, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact VarSet.contains_insert_self _ _
            · exact htail.substKeys p hp
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hsat
            · exact htail.substAtoms p hp
          · intro p hp v hv
            rcases List.mem_cons.mp hp with rfl | hp
            · exact VarSet.contains_insert_of_contains _ _ _ (hfvRepl v hv)
            · exact htail.substFv p hp v hv
        have step3 := cleanBinds_refines rest body htail'
        rw [hrepl_apply] at step2
        exact mirCtxRefines_trans step1' (mirCtxRefines_trans step2 step3)
      have keep_raw :
          MIRCtxRefines (applySubst σ (.Let ((binder, rhs, er) :: rest) body))
            (mkLet ((binder, cleanWalk σ rhs, er) :: (cleanBinds (dropSubst binder σ) rest body).1)
              (cleanBinds (dropSubst binder σ) rest body).2) := by
        have htail' : CleanInv (mid.insert binder) fv₀ (allowed.insert binder) (dropSubst binder σ) (.Let rest body) := by
          rw [dropSubst_noop σ hnb]; exact htail
        have step_tail := cleanBinds_refines rest body htail'
        rw [dropSubst_noop σ hnb] at step_tail
        have step2 : MIRCtxRefines (.Let [(binder, cleanWalk σ rhs, er)] (applySubst σ (.Let rest body)))
            (.Let [(binder, cleanWalk σ rhs, er)]
              (mkLet (cleanBinds (dropSubst binder σ) rest body).1
                (cleanBinds (dropSubst binder σ) rest body).2)) := by
          rw [dropSubst_noop σ hnb]
          exact mirCtxRefines_let_body step_tail
        refine mirCtxRefines_trans (mirCtxRefines_trans step1 step2) (mirCtxRefines_of_lowerEq fun env => ?_)
        rw [mkLet_lowerEq]
        simp only [lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet, Option.bind_eq_bind]
        have hmk := mkLet_lowerEq (cleanBinds (dropSubst binder σ) rest body).1
          (cleanBinds (dropSubst binder σ) rest body).2 (binder :: env)
        simp only [lowerTotalExpr] at hmk
        rw [hmk]
        simp only [expandFix, expandFixBinds, lowerTotal, lowerTotalLet, Option.bind_eq_bind]
      have keep_branch :
          MIRCtxRefines (applySubst σ (.Let ((binder, rhs, er) :: rest) body))
            (let res := cleanBinds (dropSubst binder σ) rest body
             mkLet
               (if !usedIn binder res.1 res.2 && isPure (cleanWalk σ rhs) then res
                else ((binder, cleanWalk σ rhs, er) :: res.1, res.2)).1
               (if !usedIn binder res.1 res.2 && isPure (cleanWalk σ rhs) then res
                else ((binder, cleanWalk σ rhs, er) :: res.1, res.2)).2) := by
        have htail' : CleanInv (mid.insert binder) fv₀ (allowed.insert binder) (dropSubst binder σ) (.Let rest body) := by
          rw [dropSubst_noop σ hnb]; exact htail
        have step_tail := cleanBinds_refines rest body htail'
        rw [dropSubst_noop σ hnb] at step_tail
        have step2 : MIRCtxRefines (.Let [(binder, cleanWalk σ rhs, er)] (applySubst σ (.Let rest body)))
            (.Let [(binder, cleanWalk σ rhs, er)]
              (mkLet (cleanBinds (dropSubst binder σ) rest body).1
                (cleanBinds (dropSubst binder σ) rest body).2)) := by
          rw [dropSubst_noop σ hnb]
          exact mirCtxRefines_let_body step_tail
        have base := mirCtxRefines_trans step1 step2
        dsimp only
        split
        · rename_i hdead
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead
          have hnoB : (freeVars (mkLet (cleanBinds (dropSubst binder σ) rest body).1
              (cleanBinds (dropSubst binder σ) rest body).2)).contains binder = false := by
            rw [freeVars_mkLet]
            simpa [usedIn] using hdead.1
          have h_er : MIRCtxRefines
              (.Let [(binder, cleanWalk σ rhs, er)]
                (mkLet (cleanBinds (dropSubst binder σ) rest body).1
                  (cleanBinds (dropSubst binder σ) rest body).2))
              (.Let [(binder, cleanWalk σ rhs, false)]
                (mkLet (cleanBinds (dropSubst binder σ) rest body).1
                  (cleanBinds (dropSubst binder σ) rest body).2)) := by
            refine mirCtxRefines_of_lowerEq fun env => ?_
            simp only [lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet]
          exact mirCtxRefines_trans base (mirCtxRefines_trans h_er (dead_let_mirCtxRefines hnoB hdead.2))
        · refine mirCtxRefines_trans base (mirCtxRefines_of_lowerEq fun env => ?_)
          rw [mkLet_lowerEq]
          simp only [lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet, Option.bind_eq_bind]
          have hmk := mkLet_lowerEq (cleanBinds (dropSubst binder σ) rest body).1
            (cleanBinds (dropSubst binder σ) rest body).2 (binder :: env)
          simp only [lowerTotalExpr] at hmk
          rw [hmk]
          simp only [expandFix, expandFixBinds, lowerTotal, lowerTotalLet, Option.bind_eq_bind]
      split
      · rename_i target heq
        split
        · exact keep_raw
        · rename_i htb
          rw [heq] at ihr2
          exact subst_drop (.Var target) heq rfl rfl (by simp [bindersAvoid]) ihr2 (by
            simp only [freeVars, varSet_singleton_contains]
            simpa using htb)
      · split
        · rename_i hdead
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead
          have hnoB : (freeVars (.Let rest body)).contains binder = false := by
            simpa [usedIn] using hdead.1
          have hnoB_apply : (freeVars (applySubst σ (.Let rest body))).contains binder = false :=
            freeVars_applySubst_not_contains binder σ (.Let rest body) hnfv hnoB
          have h_er : MIRCtxRefines
              (.Let [(binder, cleanWalk σ rhs, er)] (applySubst σ (.Let rest body)))
              (.Let [(binder, cleanWalk σ rhs, false)] (applySubst σ (.Let rest body))) := by
            refine mirCtxRefines_of_lowerEq fun env => ?_
            simp only [lowerTotalExpr, expandFix, expandFixBinds, lowerTotal, lowerTotalLet]
          have step2 : MIRCtxRefines (.Let [(binder, cleanWalk σ rhs, er)] (applySubst σ (.Let rest body)))
              (applySubst σ (.Let rest body)) :=
            mirCtxRefines_trans h_er (dead_let_mirCtxRefines hnoB_apply hdead.2)
          have htail' : CleanInv (mid.insert binder) fv₀ allowed σ (.Let rest body) := by
            refine ⟨htail.ws,
              fun v hv => (h.allowedSub v hv).elim
                (fun h' => .inl (VarSet.contains_insert_of_contains _ _ _ (hmono v h'))) .inr,
              fun v hv => ?_,
              htail.substKeys, htail.substAtoms,
              fun p hp v hv => h.substFv p hp v hv⟩
            have hbv : (binder == v) = false := by
              cases hc : (binder == v)
              · rfl
              · rw [← varSet_contains_congr _ hc, hnoB] at hv; cases hv
            exact h.fvAllowed v (by
              simp only [freeVars, freeVarsLet] at hv ⊢
              exact VarSet.contains_union_right _ _ _ (VarSet.contains_erase_ne _ binder v hbv hv))
          exact mirCtxRefines_trans step1 (mirCtxRefines_trans step2 (cleanBinds_refines rest body htail'))
        · split
          · rename_i hsingle
            simp only [Bool.and_eq_true] at hsingle
            have hlitB : isLitOrBuiltin (cleanWalk σ rhs) = true := hsingle.2
            have hatom : (cleanWalk σ rhs).isAtom = true := isAtom_of_isLitOrBuiltin hlitB
            have hsat : isAtomicSubst (cleanWalk σ rhs) = true := by
              cases hc : cleanWalk σ rhs <;> simp [isLitOrBuiltin, hc] at hlitB <;> simp [isAtomicSubst]
            have hnoB : (freeVars (cleanWalk σ rhs)).contains binder = false := by
              cases hc : cleanWalk σ rhs <;> simp [isLitOrBuiltin, hc] at hlitB <;> simp [freeVars]
            exact subst_drop (cleanWalk σ rhs) rfl hatom hsat ihr1 ihr2 hnoB
          · exact keep_branch
  termination_by _ _ _ _ binds body _ => 2 * (exprSizeBinds binds + exprSize body) + 1
  decreasing_by
    all_goals (try simp only [exprSizeBinds]; omega)
end

/-! ## Top-level theorem -/

private theorem cleanInv_root (e : Expr) (hws : wellScoped e = true) :
    CleanInv VarSet.empty (freeVars e) (freeVars e) [] e := by
  unfold wellScoped at hws
  cases hs : wellScopedAux VarSet.empty (freeVars e) e with
  | none => rw [hs] at hws; simp at hws
  | some s =>
    exact ⟨⟨s, hs⟩, (fun _ hv => .inr hv), (fun _ hv => hv),
      (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Pass M29 (`structuralClean`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem structuralClean_refines (e : Expr) :
    MIRCtxRefines e (Moist.MIR.Advanced.structuralClean e) := by
  change MIRCtxRefines e (Moist.MIR.Advanced.StructuralClean.structuralClean e)
  unfold Moist.MIR.Advanced.StructuralClean.structuralClean
  simp only []
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    have hcr := cleanWalk_refines _ (cleanInv_root _ hws)
    rwa [applySubst_nil] at hcr
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.StructuralClean
