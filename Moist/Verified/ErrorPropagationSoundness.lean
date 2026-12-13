import Moist.MIR.Optimize.Advanced.ErrorPropagation
import Moist.Verified.ContinuationRefinement
import Moist.Verified.AdvancedTraversal
import Moist.Verified.Purity

variable [sv : Moist.CEK.SemVariant]

namespace Moist.Verified.ErrorPropagation

open Moist.CEK Moist.Plutus.Term Moist.MIR Moist.MIR.Advanced
open Moist.Verified.Equivalence Moist.Verified.Contextual Moist.Verified.MIR
open Moist.Verified.AdvancedRefinement Moist.Verified.BetaValueRefines
open Moist.Verified.Purity

/-! # Soundness of `propagateErrors` (`W2-M12`)

Proves `errorPropRoot_refines` and `propagateErrors_refines` for every
`SemVariant` (`C` and `E`), with zero `sorry`, zero `partial def`, and
standard Lean axioms only.
-/

/-! ## Common helpers -/

private theorem obsRefines_refl (s : State) : ObsRefines s s := ⟨id, id⟩

private theorem obsRefines_of_reaches {s₁ s₁' s₂ s₂' : State}
    (h₁ : Reaches s₁ s₁') (h₂ : Reaches s₂ s₂') (h : ObsRefines s₁' s₂') :
    ObsRefines s₁ s₂ := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  constructor
  · rintro ⟨v, hv⟩
    have h1' : Reaches s₁' (.halt v) := by
      rw [← hm]
      exact (reaches_after_prefix m rfl).mp hv
    obtain ⟨w, r, hr⟩ := h.halt ⟨v, h1'⟩
    exact ⟨w, n + r, by rw [Equivalence.steps_trans, hn, hr]⟩
  · intro he
    have h1' : Reaches s₁' .error := by
      rw [← hm]
      exact (reaches_after_prefix m rfl).mp he
    obtain ⟨r, hr⟩ := h.error h1'
    exact ⟨n + r, by rw [Equivalence.steps_trans, hn, hr]⟩

private theorem obsRefines_of_errors {s₁ s₂ : State}
    (h₁ : Reaches s₁ .error) (h₂ : Reaches s₂ .error) : ObsRefines s₁ s₂ :=
  obsRefines_of_reaches h₁ h₂ (obsRefines_refl .error)

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem lowerTotalExpr_error (env : List VarId) :
    lowerTotalExpr env .Error = some .Error := by
  simp only [lowerTotalExpr, expandFix, lowerTotal]

omit sv in
private theorem lowerTotalExpr_force_some {env : List VarId} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.Force e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Force te := by
  rw [lowerTotalExpr_force] at h
  cases he : lowerTotalExpr env e with
  | none => rw [he] at h; cases h
  | some te => rw [he] at h; cases h; exact ⟨te, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_app_some {env : List VarId} {fn arg : Expr} {t : Term}
    (h : lowerTotalExpr env (.App fn arg) = some t) :
    ∃ tfn targ, lowerTotalExpr env fn = some tfn ∧ lowerTotalExpr env arg = some targ ∧
      t = .Apply tfn targ := by
  rw [lowerTotalExpr_app] at h
  cases hf : lowerTotalExpr env fn with
  | none => rw [hf] at h; cases h
  | some tfn =>
    cases ha : lowerTotalExpr env arg with
    | none => rw [hf, ha] at h; cases h
    | some targ => rw [hf, ha] at h; cases h; exact ⟨tfn, targ, rfl, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_constr_some {env : List VarId} {tag : Nat} {fields : List Expr} {t : Term}
    (h : lowerTotalExpr env (.Constr tag fields) = some t) :
    ∃ ts, lowerTotalExprList env fields = some ts ∧ t = .Constr tag ts := by
  rw [lowerTotalExpr_constr_of_list] at h
  cases hts : lowerTotalExprList env fields with
  | none => rw [hts] at h; cases h
  | some ts => rw [hts] at h; cases h; exact ⟨ts, rfl, rfl⟩

omit sv in
private theorem expr_beq_error_eq {e : Expr} (h : (e == .Error) = true) : e = .Error := by
  cases e <;> first | rfl | cases h

omit sv in
private theorem all_isPure_to_isPureBinds (binds : List (VarId × Expr × Bool))
    (h : binds.all (fun b => isPure b.2.1) = true) : isPureBinds binds = true := by
  induction binds with
  | nil => simp [isPureBinds]
  | cons b rest ih =>
    obtain ⟨x, rhs, er⟩ := b
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [isPureBinds, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

/-! ## Rule 1: `.Force .Error ⟶ .Error` -/

theorem force_error_refines : MIRCtxRefines (.Force .Error) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Force .Error) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_force_some hlow
    rw [lowerTotalExpr_error] at hte; cases hte
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      exact ⟨2, 1, rfl⟩

/-! ## Rule 2: `.App .Error _ ⟶ .Error` -/

theorem app_error_left_refines (arg : Expr) : MIRCtxRefines (.App .Error arg) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.App .Error arg) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨tfn, targ, htfn, _, rfl⟩ := lowerTotalExpr_app_some hlow
    rw [lowerTotalExpr_error] at htfn; cases htfn
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      exact ⟨2, 1, rfl⟩

/-! ## Rule 3: `.App fn .Error ⟶ .Error` when `isPure fn` -/

theorem app_pure_error_right_refines (fn : Expr) (hpure : isPure fn = true) :
    MIRCtxRefines (.App fn .Error) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.App fn .Error) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨tfn, targ, htfn, htarg, rfl⟩ := lowerTotalExpr_app_some hlow
    rw [lowerTotalExpr_error] at htarg; cases htarg
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_wf_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π henv _ _
      have hws := wellSized_of_wellFormed henv
      have htfn' : lowerTotal env (expandFix fn) = some tfn := htfn
      obtain ⟨v, hv⟩ := isPure_halts (expandFix fn) tfn env ρ (isPure_expandFix fn hpure) htfn' hws
      obtain ⟨k, hk⟩ := compute_to_ret_from_halt ρ tfn v (.arg .Error ρ :: π) hv
      have hsrc : Reaches (.compute π ρ (.Apply tfn .Error)) .error := by
        refine ⟨1 + k + 2, ?_⟩
        rw [show 1 + k + 2 = 1 + (k + 2) from by omega, Equivalence.steps_trans]
        change steps (k + 2) (.compute (.arg .Error ρ :: π) ρ tfn) = .error
        rw [Equivalence.steps_trans, hk]
        rfl
      exact obsRefines_of_errors hsrc ⟨1, rfl⟩

/-! ## Rule 4: `.Constr tag fields ⟶ .Error` when `hasErrorAfterPurePrefix fields` -/

private theorem constr_fields_error_reaches (tag : Nat) (env : List VarId) (ρ : CekEnv) (π : Stack)
    (hwf : Semantics.WellSizedEnv env.length ρ) :
    ∀ (fields : List Expr) (ts : List Term) (done : List CekValue),
      hasErrorAfterPurePrefix fields = true →
      lowerTotalExprList env fields = some ts →
      match ts with
      | [] => False
      | t :: rest => Reaches (.compute (.constrField tag done rest ρ :: π) ρ t) .error
  | [], _, _, hpref, _ => by simp [hasErrorAfterPurePrefix] at hpref
  | .Error :: rest, ts, done, _, hlow => by
    rw [lowerTotalExprList_cons] at hlow
    simp only [lowerTotalExpr_error, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨ts', _, rfl⟩ := hlow
    exact ⟨1, rfl⟩
  | .Var x :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Var x) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Var x)) tx env ρ
          (isPure_expandFix (.Var x) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Lit l :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Lit l) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Lit l)) tx env ρ
          (isPure_expandFix (.Lit l) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Builtin b :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Builtin b) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Builtin b)) tx env ρ
          (isPure_expandFix (.Builtin b) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Lam x body :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Lam x body) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Lam x body)) tx env ρ
          (isPure_expandFix (.Lam x body) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Delay body :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Delay body) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Delay body)) tx env ρ
          (isPure_expandFix (.Delay body) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Constr ctag cfields :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Constr ctag cfields) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Constr ctag cfields)) tx env ρ
          (isPure_expandFix (.Constr ctag cfields) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Force inner :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Force inner) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Force inner)) tx env ρ
          (isPure_expandFix (.Force inner) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Let binds body :: rest, ts, done, hpref, hlow => by
    simp only [hasErrorAfterPurePrefix, Bool.and_eq_true] at hpref
    obtain ⟨⟨hpure, _⟩, hrest⟩ := hpref
    rw [lowerTotalExprList_cons] at hlow
    cases hfx : lowerTotalExpr env (.Let binds body) with
    | none => rw [hfx] at hlow; cases hlow
    | some tx =>
      cases hts' : lowerTotalExprList env rest with
      | none => rw [hfx, hts'] at hlow; cases hlow
      | some ts' =>
        rw [hfx, hts'] at hlow; cases hlow
        obtain ⟨vx, hvx⟩ := isPure_halts (expandFix (.Let binds body)) tx env ρ
          (isPure_expandFix (.Let binds body) hpure) hfx hwf
        obtain ⟨kx, hkx⟩ := compute_to_ret_from_halt ρ tx vx (.constrField tag done ts' ρ :: π) hvx
        have ih := constr_fields_error_reaches tag env ρ π hwf rest ts' (vx :: done) hrest hts'
        cases ts' with
        | nil => exact absurd ih id
        | cons tnext tremain =>
          obtain ⟨knext, hknext⟩ := ih
          refine ⟨kx + 1 + knext, ?_⟩
          rw [show kx + 1 + knext = kx + (1 + knext) from by omega, Equivalence.steps_trans, hkx,
            Equivalence.steps_trans]
          exact hknext
  | .Fix _ _ :: _, _, _, hpref, _ => by
    simp only [hasErrorAfterPurePrefix, isPure, Bool.false_and] at hpref
    cases hpref
  | .App _ _ :: _, _, _, hpref, _ => by
    simp only [hasErrorAfterPurePrefix, isPure, Bool.false_and] at hpref
    cases hpref
  | .Case _ _ :: _, _, _, hpref, _ => by
    simp only [hasErrorAfterPurePrefix, isPure, Bool.false_and] at hpref
    cases hpref

theorem constr_error_prefix_refines (tag : Nat) (fields : List Expr)
    (hpref : hasErrorAfterPurePrefix fields = true) :
    MIRCtxRefines (.Constr tag fields) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Constr tag fields) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, hts, rfl⟩ := lowerTotalExpr_constr_some hlow
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_wf_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π henv _ _
      have hws := wellSized_of_wellFormed henv
      have hreach := constr_fields_error_reaches tag env ρ π hws fields ts [] hpref hts
      cases ts with
      | nil => exact absurd hreach id
      | cons tfirst trest =>
        obtain ⟨k, hk⟩ := hreach
        have hsrc : Reaches (.compute π ρ (.Constr tag (tfirst :: trest))) .error := by
          refine ⟨1 + k, ?_⟩
          rw [Equivalence.steps_trans]
          exact hk
        exact obsRefines_of_errors hsrc ⟨1, rfl⟩

/-! ## Rule 5: `.Let bindings body ⟶ .Error` -/

private theorem let_pure_prefix_error_reaches :
    ∀ (binds : List (VarId × Expr × Bool)) (body : Expr) (env : List VarId) (ρ : CekEnv) (t : Term),
      hasErrorAfterPureBindPrefix binds = true →
      lowerTotalLet env (expandFixBinds binds) (expandFix body) = some t →
      Semantics.WellSizedEnv env.length ρ →
      Reaches (.compute [] ρ t) .error
  | [], _, _, _, _, hpref, _, _ => by simp [hasErrorAfterPureBindPrefix] at hpref
  | (x, .Error, er) :: rest, body, env, ρ, t, _, hlow, _ => by
    simp only [expandFixBinds, expandFix, lowerTotalLet, lowerTotal, Option.bind_eq_bind,
      Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rest', _, rfl⟩ := hlow
    exact ⟨4, rfl⟩
  | (x, .Var y, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Var y)) rhs' env ρ
      (isPure_expandFix (.Var y) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (x, .Lit l, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Lit l)) rhs' env ρ
      (isPure_expandFix (.Lit l) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (x, .Builtin b, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Builtin b)) rhs' env ρ
      (isPure_expandFix (.Builtin b) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (x, .Lam y lbody, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Lam y lbody)) rhs' env ρ
      (isPure_expandFix (.Lam y lbody) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (x, .Delay dbody, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Delay dbody)) rhs' env ρ
      (isPure_expandFix (.Delay dbody) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (x, .Constr tag fields, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Constr tag fields)) rhs' env ρ
      (isPure_expandFix (.Constr tag fields) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (x, .Force inner, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Force inner)) rhs' env ρ
      (isPure_expandFix (.Force inner) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (x, .Let ibinds ibody, er) :: rest, body, env, ρ, t, hpref, hlow, hwf => by
    simp only [hasErrorAfterPureBindPrefix, Bool.and_eq_true] at hpref
    obtain ⟨hpure, hrest⟩ := hpref
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix (.Let ibinds ibody)) rhs' env ρ
      (isPure_expandFix (.Let ibinds ibody) hpure) hrhs hwf
    have hbodyErr := let_pure_prefix_error_reaches rest body (x :: env) (ρ.extend vrhs) rest'
      hrest hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr
  | (_, .Fix _ _, _) :: _, _, _, _, _, hpref, _, _ => by
    simp only [hasErrorAfterPureBindPrefix, isPure, Bool.false_and] at hpref
    cases hpref
  | (_, .App _ _, _) :: _, _, _, _, _, hpref, _, _ => by
    simp only [hasErrorAfterPureBindPrefix, isPure, Bool.false_and] at hpref
    cases hpref
  | (_, .Case _ _, _) :: _, _, _, _, _, hpref, _, _ => by
    simp only [hasErrorAfterPureBindPrefix, isPure, Bool.false_and] at hpref
    cases hpref

private theorem let_all_pure_body_error_reaches :
    ∀ (binds : List (VarId × Expr × Bool)) (env : List VarId) (ρ : CekEnv) (t : Term),
      isPureBinds binds = true →
      lowerTotalLet env (expandFixBinds binds) (expandFix .Error) = some t →
      Semantics.WellSizedEnv env.length ρ →
      Reaches (.compute [] ρ t) .error
  | [], env, ρ, t, _, hlow, _ => by
    simp only [expandFixBinds, expandFix, lowerTotalLet, lowerTotal, Option.some.injEq] at hlow
    subst hlow
    exact ⟨1, rfl⟩
  | (x, rhs, er) :: rest, env, ρ, t, hpure, hlow, hwf => by
    simp only [isPureBinds, Bool.and_eq_true] at hpure
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rhs', hrhs, rest', hrestLow, rfl⟩ := hlow
    obtain ⟨vrhs, hvrhs⟩ := isPure_halts (expandFix rhs) rhs' env ρ
      (isPure_expandFix rhs hpure.1) hrhs hwf
    have hbodyErr := let_all_pure_body_error_reaches rest (x :: env) (ρ.extend vrhs) rest'
      hpure.2 hrestLow (Semantics.wellSizedEnv_extend hwf vrhs)
    exact StepLift.beta_apply_from_inner ρ rest' rhs' 0 vrhs .error hvrhs hbodyErr

theorem let_pure_prefix_error_refines (binds : List (VarId × Expr × Bool)) (body : Expr)
    (hpref : hasErrorAfterPureBindPrefix binds = true) :
    MIRCtxRefines (.Let binds body) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Let binds body) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    have hcl := lowerTotalExpr_closedAt hlow
    rw [lowerTotalExpr_let] at hlow
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_wf_refinement (depth := env.length) hcl
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π henv _ _
      have hws := wellSized_of_wellFormed henv
      have h0 := let_pure_prefix_error_reaches binds body env ρ t hpref hlow hws
      exact obsRefines_of_errors (InlineSoundness.StrictOcc.error_on_all_stacks h0 π) ⟨1, rfl⟩

theorem let_all_pure_body_error_refines (binds : List (VarId × Expr × Bool)) (body : Expr)
    (hbody : body = .Error) (hpure : isPureBinds binds = true) :
    MIRCtxRefines (.Let binds body) .Error := by
  subst hbody
  intro env
  cases hlow : lowerTotalExpr env (.Let binds .Error) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    have hcl := lowerTotalExpr_closedAt hlow
    rw [lowerTotalExpr_let] at hlow
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_wf_refinement (depth := env.length) hcl
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π henv _ _
      have hws := wellSized_of_wellFormed henv
      have h0 := let_all_pure_body_error_reaches binds env ρ t hpure hlow hws
      exact obsRefines_of_errors (InlineSoundness.StrictOcc.error_on_all_stacks h0 π) ⟨1, rfl⟩

/-! ## Root and bottom-up pass soundness -/

theorem errorPropRoot_refines (e : Expr) : MIRCtxRefines e (errorPropRoot e) := by
  cases e with
  | Force inner =>
    cases inner with
    | Error => exact force_error_refines
    | Var _ | Lit _ | Builtin _ | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ => exact mirCtxRefines_refl _
  | App fn arg =>
    cases fn with
    | Error =>
      cases arg <;> exact app_error_left_refines _
    | Var _ | Lit _ | Builtin _ | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ =>
      cases arg with
      | Error =>
        dsimp only [errorPropRoot]
        split
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          exact app_pure_error_right_refines _ hcond.1
        · exact mirCtxRefines_refl _
      | Var _ | Lit _ | Builtin _ | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ => exact mirCtxRefines_refl _
  | Constr tag fields =>
    dsimp only [errorPropRoot]
    split
    · next hpref => exact constr_error_prefix_refines tag fields hpref
    · exact mirCtxRefines_refl _
  | Let binds body =>
    dsimp only [errorPropRoot]
    split
    · next hcond =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
      rcases hcond with hpref | ⟨hbody, hpure⟩
      · exact let_pure_prefix_error_refines binds body hpref
      · exact let_all_pure_body_error_refines binds body
          (expr_beq_error_eq hbody) (all_isPure_to_isPureBinds binds hpure)
    · exact mirCtxRefines_refl _
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | Delay _ | Case _ _ =>
    exact mirCtxRefines_refl _

theorem propagateErrors_refines (e : Expr) :
    MIRCtxRefines e (propagateErrors e) := by
  unfold propagateErrors
  apply rewriteBottomUp_refines errorPropRoot errorPropRoot_refines
  intro binder body
  rfl

end Moist.Verified.ErrorPropagation
