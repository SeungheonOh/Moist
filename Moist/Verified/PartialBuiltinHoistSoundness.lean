import Lean
import Moist.MIR.Optimize.Advanced.PartialBuiltinHoist
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.MIR.Hoist
import Moist.Verified.HygieneSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Partial Builtin Let Hoisting (`W2-M31`)

Proves `Moist.Verified.PartialBuiltinHoist.hoistPartialBuiltinLets_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (hoistPartialBuiltinLets e)`
for every `SemVariant` (`C` and `E`):

1. `isTotalPartialBuiltin_halts`: under `FactsHold PF Γ env ρ`, every `fn` accepted
   by `isTotalPartialBuiltin fuel Γ fn = some rem` lowers cleanly and halts to a
   `VBuiltin b args rem` closure without errors or divergence.
2. `openRefines_hoist_appArg_halts` & `hoistAppInner_factRefines`: hoists a
   telescope of `.Let` bindings out of `.App fn (.Let bs arg)` when `fn` halts
   and does not mention `bs` free, propagating `Halts` across shifted environments
   via `ShiftBisimState` (`shiftBisimValue_of_shift`).
3. `wellScopedAux_bindersList`, `partialBuiltinWalk_perm`, and
   `partialBuiltinWalk_fresh`: `wellScoped` implies pairwise distinct binders,
   preserved as a permutation by `partialBuiltinWalk`, ensuring `freshIn` holds
   across hoisted `.Let`s.
4. `hoistPartialBuiltinApp_factRel`, `partialBuiltinBindings_factRel`,
   `partialBuiltinWalk_factRel` (with `envCleared` on shadowed binders), and
   top-level `hoistPartialBuiltinLets_refines`.
-/

namespace Moist.Verified.ShapeFacts.PartialBuiltinHoist

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.PartialBuiltinHoist
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts

/-! ## Small environment and lowering helpers -/

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

private theorem shiftBisimValue_of_shift {d : Nat} {ρ : CekEnv} {w : CekValue} {t : Term}
    {val : CekValue}
    (hshift : ShiftBisimEnv (shiftRename 1) d ρ (ρ.extend w))
    (hcl : closedAt d t = true) (h : Halts ρ t val) :
    ∃ val', Halts (ρ.extend w) (renameTerm (shiftRename 1) t) val' ∧ ShiftBisimValue val val' := by
  obtain ⟨n, hn⟩ := h
  have hbis : ShiftBisimState (.compute [] ρ t)
      (.compute [] (ρ.extend w) (renameTerm (shiftRename 1) t)) :=
    .compute (FundamentalRefines.is0preserving_shiftRename (by omega)) hshift hcl .nil
  have hafter := shiftBisimState_steps_preserves n hbis
  rw [hn] at hafter
  generalize hs : steps n (.compute [] (ρ.extend w) (renameTerm (shiftRename 1) t)) = s at hafter
  cases hafter with
  | halt hval => exact ⟨_, ⟨n, hs⟩, hval⟩

omit sv in
private theorem wellSizedEnv_dropEnv {d : Nat} {ρ : CekEnv} (hws : Semantics.WellSizedEnv d ρ)
    (k : Nat) : Semantics.WellSizedEnv (d - k) (dropEnv k ρ) := by
  intro n hn hle
  obtain ⟨v, hv⟩ := hws (n + k) (by omega) (by omega)
  exact ⟨v, by rw [dropEnv_lookup k ρ n hn, hv]⟩

private theorem builtin_force_reaches {b : BuiltinFun} {args : List CekValue} {ea rest : ExpectedArgs}
    (hhead : ea.head = .argQ) (htail : ea.tail = some rest) :
    Reaches (.ret [.force] (.VBuiltin b args ea)) (.halt (.VBuiltin b args rest)) := by
  refine ⟨2, ?_⟩
  show step (step (.ret [.force] (.VBuiltin b args ea))) = _
  simp only [step, hhead, htail]

private theorem halts_force_intro {ρ : CekEnv} {ti : Term} {wi v : CekValue}
    (hi : Halts ρ ti wi) (h : Reaches (.ret [.force] wi) (.halt v)) : Halts ρ (.Force ti) v :=
  reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (halts_on_stack hi _) h)

/-! ## Soundness of `isTotalPartialBuiltin` -/

theorem isTotalPartialBuiltin_halts :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (fn : Expr) {env : List VarId} {ρ : CekEnv}
      {tfn : Term} {rem : ExpectedArgs},
      isTotalPartialBuiltin fuel Γ fn = some rem →
      FactsHold PF Γ env ρ → EnvDistinct env →
      freshIn env fn = true → Semantics.WellSizedEnv env.length ρ →
      lowerTotalExpr env fn = some tfn →
      ∃ b args, Halts ρ tfn (.VBuiltin b args rem)
  | 0, _, _, _, _, _, _, hpb, _, _, _, _, _ => by
    simp [isTotalPartialBuiltin] at hpb
  | fuel + 1, Γ, fn, env, ρ, tfn, rem, hpb, hfacts, hd, hfresh, hws, hlow => by
    cases fn with
    | Builtin b =>
      simp only [isTotalPartialBuiltin, Option.some.injEq] at hpb
      subst hpb
      rw [lowerTotalExpr_builtin] at hlow; cases hlow
      exact ⟨b, [], 2, rfl⟩
    | Var x =>
      simp only [isTotalPartialBuiltin, Option.bind_eq_some_iff] at hpb
      obtain ⟨entry, hf, hentry⟩ := hpb
      obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
      obtain ⟨v, k, _, hk, hv, hp⟩ := hfacts x entry i hf hi
      obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := PF_hP _ _ _ _ hp
      have hws' : Semantics.WellSizedEnv (env.drop k).length (dropEnv k ρ) := by
        rw [List.length_drop]; exact wellSizedEnv_dropEnv hws k
      obtain ⟨b, args, hbv⟩ := isTotalPartialBuiltin_halts fuel Γ entry.2 hentry
        (hfacts.drop hd k) (hd.drop k) hfr' hws' ht'
      have heqv := halts_unique hv' hbv
      subst heqv
      exact ⟨b, args, halts_var_of_lookup hv⟩
    | Force inner =>
      simp only [isTotalPartialBuiltin] at hpb
      split at hpb
      · rename_i rem' hinner
        split at hpb
        · rename_i hhead
          have hq : rem'.head = .argQ := by
            revert hhead; cases rem'.head <;> simp <;> decide
          obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_force_some hlow
          simp only [freshIn] at hfresh
          obtain ⟨b, args, hbi⟩ := isTotalPartialBuiltin_halts fuel Γ inner hinner hfacts hd hfresh hws hti
          exact ⟨b, args, halts_force_intro hbi (builtin_force_reaches hq hpb)⟩
        · cases hpb
      · cases hpb
    | App f a =>
      simp only [isTotalPartialBuiltin] at hpb
      split at hpb
      · rename_i rem' hf
        split at hpb
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
          have hv : rem'.head = .argV := by
            have hc1 := hcond.1
            revert hc1; cases rem'.head <;> simp <;> decide
          obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
          simp only [freshIn, Bool.and_eq_true] at hfresh
          obtain ⟨b, args, hbf⟩ := isTotalPartialBuiltin_halts fuel Γ f hf hfacts hd hfresh.1 hws htf
          obtain ⟨va, hva⟩ : ∃ va, Halts ρ ta va := by
            rcases hcond.2 with hpure | htot
            · exact Purity.isPure_halts (expandFix a) ta env ρ (Purity.isPure_expandFix a hpure) hta hws
            · exact totalWithFacts_sound PF_hP 64 Γ a htot.1 hfacts hd hfresh.2 hws hta
          exact ⟨b, va :: args, halts_apply_intro hbf hva (builtin_partial_reaches hv hpb)⟩
        · cases hpb
      · cases hpb
    | Lit _ | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ =>
      simp [isTotalPartialBuiltin] at hpb

/-! ## Local UPLC hoisting for halting `fn` and `wrapLet` lifting -/

theorem openRefines_hoist_appArg_halts {d : Nat} {tfn tr tb : Term}
    (hfn_cl : closedAt d tfn = true) (htr : closedAt d tr = true) (htb : closedAt (d + 1) tb = true)
    (F : CekEnv → Prop)
    (hhalts : ∀ ρ, EnvWellFormed d ρ → d ≤ ρ.length → F ρ → ∃ vf, Halts ρ tfn vf) :
    FactRefines d F
      (.Apply tfn (.Apply (.Lam 0 tb) tr))
      (.Apply (.Lam 0 (.Apply (renameTerm (shiftRename 1) tfn) tb)) tr) := by
  intro ρ π henv hlen hπ hF
  obtain ⟨vf, hvfn⟩ := hhalts ρ henv hlen hF
  have hL : Reaches (.compute π ρ (.Apply tfn (.Apply (.Lam 0 tb) tr)))
      (.compute (.funV (.VLam tb ρ) :: .funV vf :: π) ρ tr) := by
    refine reaches_trans ⟨1, rfl⟩ ?_
    refine reaches_trans (halts_on_stack hvfn (.arg (.Apply (.Lam 0 tb) tr) ρ :: π)) ?_
    exact ⟨4, rfl⟩
  have hR : Reaches (.compute π ρ (.Apply (.Lam 0 (.Apply (renameTerm (shiftRename 1) tfn) tb)) tr))
      (.compute (.funV (.VLam (.Apply (renameTerm (shiftRename 1) tfn) tb) ρ) :: π) ρ tr) :=
    ⟨3, rfl⟩
  refine obsRefines_of_reaches hL hR ?_
  apply obsRefines_of_continuation
  intro v hv
  have hvwf := halts_wellFormed henv hlen htr hv
  have hshift := shiftBisimEnv_shift (d := d) v henv
  obtain ⟨vf', hvfn', hbv⟩ := shiftBisimValue_of_shift hshift hfn_cl hvfn
  have hL' : Reaches (.ret (.funV (.VLam tb ρ) :: .funV vf :: π) v)
      (.compute (.funV vf :: π) (ρ.extend v) tb) := ⟨1, rfl⟩
  have hR' : Reaches (.ret (.funV (.VLam (.Apply (renameTerm (shiftRename 1) tfn) tb) ρ) :: π) v)
      (.compute (.funV vf' :: π) (ρ.extend v) tb) := by
    refine reaches_trans ⟨2, rfl⟩ ?_
    refine reaches_trans (halts_on_stack hvfn' (.arg tb (ρ.extend v) :: π)) ?_
    exact ⟨1, rfl⟩
  refine obsRefines_of_reaches hL' hR' ?_
  have henv' := envWellFormed_extend d henv hlen hvwf
  have hbis : ShiftBisimState
      (.compute (.funV vf :: π) (ρ.extend v) tb)
      (.compute (.funV vf' :: π) (ρ.extend v) tb) := by
    simpa only [renameTerm_id] using
      ShiftBisimState.compute FundamentalRefines.is0preserving_id
        (shiftBisimEnv_refl_id_aux henv') htb
        (.cons (.funV hbv) (shiftBisimStack_refl hπ))
  exact (obsRefines_of_shiftBisim hbis).1

/-- Extended runtime environment predicate after evaluating and binding one `let` RHS. -/
private def NextEnv (F : CekEnv → Prop) (ρ' : CekEnv) : Prop :=
  ∃ ρ w, F ρ ∧ ρ' = ρ.extend w ∧ ValueWellFormed w

omit sv in
private theorem nextEnv_wf {F : CekEnv → Prop} {d : Nat}
    (hF : ∀ ρ, F ρ → EnvWellFormed d ρ ∧ d ≤ ρ.length) :
    ∀ ρ', NextEnv F ρ' → EnvWellFormed (d + 1) ρ' ∧ (d + 1) ≤ ρ'.length := by
  rintro ρ' ⟨ρ, w, hρ, rfl, hw⟩
  obtain ⟨henv, hlen⟩ := hF ρ hρ
  exact ⟨envWellFormed_extend d henv hlen hw, by simp [CekEnv.extend, CekEnv.length]; omega⟩

private theorem nextEnv_halts {d : Nat} {F : CekEnv → Prop} {tfn : Term}
    (hF : ∀ ρ, F ρ → EnvWellFormed d ρ ∧ d ≤ ρ.length)
    (hfn_cl : closedAt d tfn = true)
    (hhalts : ∀ ρ, F ρ → ∃ vf, Halts ρ tfn vf) :
    ∀ ρ', NextEnv F ρ' → ∃ vf', Halts ρ' (renameTerm (shiftRename 1) tfn) vf' := by
  rintro ρ' ⟨ρ, w, hρ, rfl, _⟩
  obtain ⟨henv, _⟩ := hF ρ hρ
  obtain ⟨vf, hvfn⟩ := hhalts ρ hρ
  obtain ⟨vf', hvfn', _⟩ := shiftBisimValue_of_shift (shiftBisimEnv_shift w henv) hfn_cl hvfn
  exact ⟨vf', hvfn'⟩

theorem hoistAppInner_factRefines :
    ∀ (arg : Expr) (F : CekEnv → Prop) (env : List VarId) (fn : Expr) (tfn targ : Term),
      (∀ ρ, F ρ → EnvWellFormed env.length ρ ∧ env.length ≤ ρ.length) →
      lowerTotalExpr env fn = some tfn →
      lowerTotalExpr env arg = some targ →
      (∀ ρ, F ρ → ∃ vf, Halts ρ tfn vf) →
      ∃ tout, lowerTotalExpr env (hoistAppInner fn arg) = some tout ∧
        FactRefines env.length F (.Apply tfn targ) tout
  | .Let [] arg', F, env, fn, tfn, targ, hFwf, hfn, harg, hhalts => by
    rw [hoistAppInner.eq_1]
    simp only [List.all_nil, ↓reduceIte, wrapLet]
    rw [lowerTotalExpr_let_nil] at harg
    exact hoistAppInner_factRefines arg' F env fn tfn targ hFwf hfn harg hhalts
  | .Let ((v, rhs, er) :: bs') arg', F, env, fn, tfn, targ, hFwf, hfn, harg, hhalts => by
    rw [hoistAppInner.eq_1]
    split
    · rename_i hfresh
      simp only [List.all_eq_true, Bool.not_eq_true'] at hfresh
      rw [lowerTotalExpr_let_cons] at harg
      obtain ⟨trhs, trest, hrhs, hrest, rfl⟩ := lowerTotalExpr_let_single_some harg
      have hfn_cl := lowerTotalExpr_closedAt hfn
      have htrhs_cl := lowerTotalExpr_closedAt hrhs
      have htrest_cl : closedAt (env.length + 1) trest = true := by
        simpa using lowerTotalExpr_closedAt hrest
      have hstep1 : FactRefines env.length F
          (.Apply tfn (.Apply (.Lam 0 trest) trhs))
          (.Apply (.Lam 0 (.Apply (renameTerm (shiftRename 1) tfn) trest)) trhs) :=
        openRefines_hoist_appArg_halts hfn_cl htrhs_cl htrest_cl F
          (fun ρ _ _ hρ => hhalts ρ hρ)
      have hfn_shift : lowerTotalExpr (v :: env) fn = some (renameTerm (shiftRename 1) tfn) := by
        rw [lowerTotalExpr_prepend_unused env v fn (hfresh _ (.head _)), hfn]; rfl
      have hnext_halts := nextEnv_halts hFwf hfn_cl hhalts
      have hnext_wf := nextEnv_wf hFwf
      have hih := hoistAppInner_factRefines (.Let bs' arg') (NextEnv F) (v :: env)
        fn (renameTerm (shiftRename 1) tfn) trest
        (by simpa [List.length_cons] using hnext_wf) hfn_shift hrest hnext_halts
      obtain ⟨tout', htout', hstep2_inner⟩ := hih
      have hbs'_fresh : bs'.all (fun b => !(freeVars fn).contains b.1) = true :=
        List.all_eq_true.mpr fun b hb => by
          simp [hfresh b (.tail _ hb)]
      have hinner_eq : hoistAppInner fn (.Let bs' arg') = wrapLet bs' (hoistAppInner fn arg') := by
        rw [hoistAppInner.eq_1]
        simp [hbs'_fresh]
      rw [hinner_eq] at htout'
      have hwrap_low : lowerTotalExpr env (wrapLet ((v, rhs, er) :: bs') (hoistAppInner fn arg')) =
          some (.Apply (.Lam 0 tout') trhs) := by
        rw [lowerTotalExpr_wrapLet, lowerTotalExpr_let_cons, lowerTotalExpr_let_single, hrhs]
        dsimp only [bind, Option.bind]
        rw [← lowerTotalExpr_wrapLet, htout']
      have hstep2 : FactRefines env.length F
          (.Apply (.Lam 0 (.Apply (renameTerm (shiftRename 1) tfn) trest)) trhs)
          (.Apply (.Lam 0 tout') trhs) := by
        refine factRefines_let 0 0 htrhs_cl (fun ρ w hρ hw => ?_) (by simpa using hstep2_inner)
        obtain ⟨henv, hlen⟩ := hFwf ρ hρ
        exact ⟨ρ, w, hρ, rfl, halts_wellFormed henv hlen htrhs_cl hw⟩
      exact ⟨_, hwrap_low, hstep1.trans hstep2⟩
    · exact ⟨_, by rw [MIR.lowerTotalExpr_app, hfn, harg]; rfl, FactRefines.refl _ _ _⟩
  | .Var _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Lit _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Builtin _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Error, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Lam _ _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Fix _ _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .App _ _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Force _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Delay _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Constr _ _, _, env, fn, tfn, targ, _, hfn, harg, _
  | .Case _ _, _, env, fn, tfn, targ, _, hfn, harg, _ => by
    simp only [hoistAppInner]
    exact ⟨_, by rw [MIR.lowerTotalExpr_app, hfn, harg]; rfl, FactRefines.refl _ _ _⟩
termination_by arg => sizeOf arg
decreasing_by
  all_goals (simp_wf; try omega)

/-! ## Binder lists, `wellScoped`, and `freshIn` preservation -/

section BinderHygiene

omit sv in
mutual
  def bindersList : Expr → List VarId
    | .Var _ | .Lit _ | .Builtin _ | .Error => []
    | .Lam x b | .Fix x b => x :: bindersList b
    | .App f a => bindersList f ++ bindersList a
    | .Force e | .Delay e => bindersList e
    | .Constr _ fs => bindersListList fs
    | .Case s alts => bindersList s ++ bindersListList alts
    | .Let bs b => bindersListBinds bs ++ bindersList b
  termination_by e => sizeOf e

  def bindersListList : List Expr → List VarId
    | [] => []
    | e :: es => bindersList e ++ bindersListList es
  termination_by es => sizeOf es

  def bindersListBinds : List (VarId × Expr × Bool) → List VarId
    | [] => []
    | (x, rhs, _) :: rest => bindersList rhs ++ x :: bindersListBinds rest
  termination_by bs => sizeOf bs
end

omit sv in
theorem bindersList_wrapLet (bs : List (VarId × Expr × Bool)) (body : Expr) :
    bindersList (wrapLet bs body) = bindersListBinds bs ++ bindersList body := by
  cases bs with
  | nil => simp [wrapLet, bindersListBinds]
  | cons b bs' => simp [wrapLet, bindersList]

def AllBindersDistinct (xs : List VarId) : Prop :=
  xs.Pairwise (fun a b => (a == b) = false)

omit sv in
private theorem varId_beq_false_symm {a b : VarId} (h : (a == b) = false) : (b == a) = false := by
  cases hba : (b == a) with
  | false => rfl
  | true =>
    have hab := varId_beq_symm hba
    rw [hab] at h; cases h

omit sv in
theorem allBindersDistinct_perm {xs ys : List VarId} (hp : List.Perm xs ys)
    (hx : AllBindersDistinct xs) : AllBindersDistinct ys :=
  (List.Perm.pairwise_iff (fun h => varId_beq_false_symm h) hp).mp hx

omit sv in
theorem allBindersDistinct_append_left {xs ys : List VarId} (h : AllBindersDistinct (xs ++ ys)) :
    AllBindersDistinct xs :=
  (List.pairwise_append.mp h).1

omit sv in
theorem allBindersDistinct_append_right {xs ys : List VarId} (h : AllBindersDistinct (xs ++ ys)) :
    AllBindersDistinct ys :=
  (List.pairwise_append.mp h).2.1

omit sv in
theorem allBindersDistinct_cons {x : VarId} {xs : List VarId} (h : AllBindersDistinct (x :: xs)) :
    AllBindersDistinct xs :=
  (List.pairwise_cons.mp h).2

omit sv in
private theorem contains_of_beq {s : VarSet} {a b : VarId}
    (ha : s.contains a = true) (hab : (a == b) = true) : s.contains b = true := by
  rw [varSet_contains_congr s hab] at ha; exact ha

omit sv in
private theorem beq_false_of_contains_true_false {s : VarSet} {a b : VarId}
    (ha : s.contains a = true) (hb : s.contains b = false) : (a == b) = false := by
  cases hab : (a == b) with
  | false => rfl
  | true =>
    have := contains_of_beq ha hab
    rw [this] at hb; cases hb

omit sv in
private theorem allBindersDistinct_append_intro {xs ys : List VarId}
    (hx : AllBindersDistinct xs) (hy : AllBindersDistinct ys)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, (a == b) = false) :
    AllBindersDistinct (xs ++ ys) :=
  List.pairwise_append.mpr ⟨hx, hy, hdisj⟩

omit sv in
mutual
  theorem wellScopedAux_bindersList (seen fv : VarSet) (e : Expr) (seen' : VarSet)
      (h : wellScopedAux seen fv e = some seen') :
      (∀ y, seen'.contains y = true ↔ seen.contains y = true ∨ ∃ b ∈ bindersList e, (b == y) = true) ∧
      AllBindersDistinct (bindersList e) ∧
      (∀ b ∈ bindersList e, seen.contains b = false) := by
    match e with
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      simp only [wellScopedAux, Option.some.injEq] at h; subst h
      exact ⟨fun y => by simp [bindersList], by simp [bindersList, AllBindersDistinct],
        fun b hb => by simp [bindersList] at hb⟩
    | .Lam x body | .Fix x body =>
      simp only [wellScopedAux] at h
      split at h
      · cases h
      · rename_i hx
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
        obtain ⟨hseen', hdist, hnot⟩ :=
          wellScopedAux_bindersList (seen.insert x) fv body seen' h
        refine ⟨fun y => ?_, ?_, ?_⟩
        · rw [hseen' y, VarSet.contains_insert_elim]
          constructor
          · rintro ((hs | hxy) | ⟨b, hb, hby⟩)
            · exact .inl hs
            · exact .inr ⟨x, by simp [bindersList], hxy⟩
            · exact .inr ⟨b, by simp [bindersList, hb], hby⟩
          · rintro (hs | ⟨b, hb, hby⟩)
            · exact .inl (.inl hs)
            · simp only [bindersList, List.mem_cons] at hb
              rcases hb with rfl | hb
              · exact .inl (.inr hby)
              · exact .inr ⟨b, hb, hby⟩
        · simp only [bindersList, AllBindersDistinct]
          refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hdist⟩
          have hb_ins := hnot b hb
          cases hxb : (x == b) with
          | false => rfl
          | true =>
            have hc : (seen.insert x).contains b = true :=
              (VarSet.contains_insert_elim seen x b).mpr (.inr hxb)
            rw [hb_ins] at hc; cases hc
        · intro b hb
          simp only [bindersList, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hx.1
          · cases hsb : seen.contains b with
            | false => rfl
            | true =>
              have hc : (seen.insert x).contains b = true :=
                (VarSet.contains_insert_elim seen x b).mpr (.inl hsb)
              rw [hnot b hb] at hc; cases hc
    | .App f a =>
      simp only [wellScopedAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h₁, h₂⟩ := h
      obtain ⟨hs₁, hd₁, hn₁⟩ := wellScopedAux_bindersList seen fv f seen₁ h₁
      obtain ⟨hs₂, hd₂, hn₂⟩ := wellScopedAux_bindersList seen₁ fv a seen' h₂
      refine ⟨fun y => ?_, ?_, ?_⟩
      · rw [hs₂ y, hs₁ y]
        simp only [bindersList, List.mem_append]
        constructor
        · rintro ((hs | ⟨b, hb, hby⟩) | ⟨b, hb, hby⟩)
          · exact .inl hs
          · exact .inr ⟨b, .inl hb, hby⟩
          · exact .inr ⟨b, .inr hb, hby⟩
        · rintro (hs | ⟨b, hb | hb, hby⟩)
          · exact .inl (.inl hs)
          · exact .inl (.inr ⟨b, hb, hby⟩)
          · exact .inr ⟨b, hb, hby⟩
      · simp only [bindersList]
        refine allBindersDistinct_append_intro hd₁ hd₂ fun b₁ hb₁ b₂ hb₂ => ?_
        have hc₁ : seen₁.contains b₁ = true := (hs₁ b₁).mpr (.inr ⟨b₁, hb₁, varId_beq_self b₁⟩)
        exact beq_false_of_contains_true_false hc₁ (hn₂ b₂ hb₂)
      · intro b hb
        simp only [bindersList, List.mem_append] at hb
        rcases hb with hb | hb
        · exact hn₁ b hb
        · cases hsb : seen.contains b with
          | false => rfl
          | true =>
            have hc₁ : seen₁.contains b = true := (hs₁ b).mpr (.inl hsb)
            rw [hn₂ b hb] at hc₁; cases hc₁
    | .Force inner | .Delay inner =>
      simp only [wellScopedAux] at h
      simpa only [bindersList] using wellScopedAux_bindersList seen fv inner seen' h
    | .Constr _ args =>
      simp only [wellScopedAux] at h
      simpa only [bindersList] using wellScopedListAux_bindersList seen fv args seen' h
    | .Case s alts =>
      simp only [wellScopedAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h₁, h₂⟩ := h
      obtain ⟨hs₁, hd₁, hn₁⟩ := wellScopedAux_bindersList seen fv s seen₁ h₁
      obtain ⟨hs₂, hd₂, hn₂⟩ := wellScopedListAux_bindersList seen₁ fv alts seen' h₂
      refine ⟨fun y => ?_, ?_, ?_⟩
      · rw [hs₂ y, hs₁ y]
        simp only [bindersList, List.mem_append]
        constructor
        · rintro ((hs | ⟨b, hb, hby⟩) | ⟨b, hb, hby⟩)
          · exact .inl hs
          · exact .inr ⟨b, .inl hb, hby⟩
          · exact .inr ⟨b, .inr hb, hby⟩
        · rintro (hs | ⟨b, hb | hb, hby⟩)
          · exact .inl (.inl hs)
          · exact .inl (.inr ⟨b, hb, hby⟩)
          · exact .inr ⟨b, hb, hby⟩
      · simp only [bindersList]
        refine allBindersDistinct_append_intro hd₁ hd₂ fun b₁ hb₁ b₂ hb₂ => ?_
        have hc₁ : seen₁.contains b₁ = true := (hs₁ b₁).mpr (.inr ⟨b₁, hb₁, varId_beq_self b₁⟩)
        exact beq_false_of_contains_true_false hc₁ (hn₂ b₂ hb₂)
      · intro b hb
        simp only [bindersList, List.mem_append] at hb
        rcases hb with hb | hb
        · exact hn₁ b hb
        · cases hsb : seen.contains b with
          | false => rfl
          | true =>
            have hc₁ : seen₁.contains b = true := (hs₁ b).mpr (.inl hsb)
            rw [hn₂ b hb] at hc₁; cases hc₁
    | .Let bs body =>
      simp only [wellScopedAux] at h
      simpa only [bindersList] using wellScopedLetAux_bindersList seen fv bs body seen' h
  termination_by sizeOf e

  theorem wellScopedListAux_bindersList (seen fv : VarSet) (es : List Expr) (seen' : VarSet)
      (h : wellScopedListAux seen fv es = some seen') :
      (∀ y, seen'.contains y = true ↔ seen.contains y = true ∨ ∃ b ∈ bindersListList es, (b == y) = true) ∧
      AllBindersDistinct (bindersListList es) ∧
      (∀ b ∈ bindersListList es, seen.contains b = false) := by
    match es with
    | [] =>
      simp only [wellScopedListAux, Option.some.injEq] at h; subst h
      exact ⟨fun y => by simp [bindersListList], by simp [bindersListList, AllBindersDistinct],
        fun b hb => by simp [bindersListList] at hb⟩
    | e :: rest =>
      simp only [wellScopedListAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h₁, h₂⟩ := h
      obtain ⟨hs₁, hd₁, hn₁⟩ := wellScopedAux_bindersList seen fv e seen₁ h₁
      obtain ⟨hs₂, hd₂, hn₂⟩ := wellScopedListAux_bindersList seen₁ fv rest seen' h₂
      refine ⟨fun y => ?_, ?_, ?_⟩
      · rw [hs₂ y, hs₁ y]
        simp only [bindersListList, List.mem_append]
        constructor
        · rintro ((hs | ⟨b, hb, hby⟩) | ⟨b, hb, hby⟩)
          · exact .inl hs
          · exact .inr ⟨b, .inl hb, hby⟩
          · exact .inr ⟨b, .inr hb, hby⟩
        · rintro (hs | ⟨b, hb | hb, hby⟩)
          · exact .inl (.inl hs)
          · exact .inl (.inr ⟨b, hb, hby⟩)
          · exact .inr ⟨b, hb, hby⟩
      · simp only [bindersListList]
        refine allBindersDistinct_append_intro hd₁ hd₂ fun b₁ hb₁ b₂ hb₂ => ?_
        have hc₁ : seen₁.contains b₁ = true := (hs₁ b₁).mpr (.inr ⟨b₁, hb₁, varId_beq_self b₁⟩)
        exact beq_false_of_contains_true_false hc₁ (hn₂ b₂ hb₂)
      · intro b hb
        simp only [bindersListList, List.mem_append] at hb
        rcases hb with hb | hb
        · exact hn₁ b hb
        · cases hsb : seen.contains b with
          | false => rfl
          | true =>
            have hc₁ : seen₁.contains b = true := (hs₁ b).mpr (.inl hsb)
            rw [hn₂ b hb] at hc₁; cases hc₁
  termination_by sizeOf es

  theorem wellScopedLetAux_bindersList (seen fv : VarSet) (bs : List (VarId × Expr × Bool))
      (body : Expr) (seen' : VarSet) (h : wellScopedLetAux seen fv bs body = some seen') :
      (∀ y, seen'.contains y = true ↔
        seen.contains y = true ∨ ∃ b ∈ bindersListBinds bs ++ bindersList body, (b == y) = true) ∧
      AllBindersDistinct (bindersListBinds bs ++ bindersList body) ∧
      (∀ b ∈ bindersListBinds bs ++ bindersList body, seen.contains b = false) := by
    match bs with
    | [] =>
      simp only [wellScopedLetAux] at h
      simpa only [bindersListBinds, List.nil_append] using
        wellScopedAux_bindersList seen fv body seen' h
    | (x, rhs, _) :: rest =>
      simp only [wellScopedLetAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨seen₁, h₁, h₂⟩ := h
      split at h₂
      · cases h₂
      · rename_i hx
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
        obtain ⟨hs₁, hd₁, hn₁⟩ := wellScopedAux_bindersList seen fv rhs seen₁ h₁
        obtain ⟨hs₂, hd₂, hn₂⟩ := wellScopedLetAux_bindersList (seen₁.insert x) fv rest body seen' h₂
        refine ⟨fun y => ?_, ?_, ?_⟩
        · rw [hs₂ y, VarSet.contains_insert_elim, hs₁ y]
          simp only [bindersListBinds, List.cons_append, List.append_assoc, List.mem_append, List.mem_cons]
          constructor
          · rintro (((hs | ⟨b, hb, hby⟩) | hxy) | ⟨b, hb, hby⟩)
            · exact .inl hs
            · exact .inr ⟨b, .inl hb, hby⟩
            · exact .inr ⟨x, .inr (.inl rfl), hxy⟩
            · exact .inr ⟨b, .inr (.inr hb), hby⟩
          · rintro (hs | ⟨b, hb | hb | hb | hb, hby⟩)
            · exact .inl (.inl (.inl hs))
            · exact .inl (.inl (.inr ⟨b, hb, hby⟩))
            · subst hb; exact .inl (.inr hby)
            · exact .inr ⟨b, .inl hb, hby⟩
            · exact .inr ⟨b, .inr hb, hby⟩
        · simp only [bindersListBinds, List.append_assoc]
          refine allBindersDistinct_append_intro hd₁ (List.pairwise_cons.mpr ⟨fun b hb => ?_, hd₂⟩) ?_
          · have hb_ins := hn₂ b hb
            cases hxb : (x == b) with
            | false => rfl
            | true =>
              have hc : (seen₁.insert x).contains b = true :=
                (VarSet.contains_insert_elim seen₁ x b).mpr (.inr hxb)
              rw [hb_ins] at hc; cases hc
          · intro b₁ hb₁ b₂ hb₂
            have hc₁ : seen₁.contains b₁ = true := (hs₁ b₁).mpr (.inr ⟨b₁, hb₁, varId_beq_self b₁⟩)
            rcases List.mem_cons.mp hb₂ with rfl | hb₂
            · exact beq_false_of_contains_true_false hc₁ hx.1
            · have hc₂ : (seen₁.insert x).contains b₂ = false := hn₂ b₂ hb₂
              have hc₂' : seen₁.contains b₂ = false := by
                cases h : seen₁.contains b₂ with
                | false => rfl
                | true =>
                  have := (VarSet.contains_insert_elim seen₁ x b₂).mpr (.inl h)
                  rw [hc₂] at this; cases this
              exact beq_false_of_contains_true_false hc₁ hc₂'
        · intro b hb
          simp only [bindersListBinds, List.cons_append, List.append_assoc, List.mem_append, List.mem_cons] at hb
          rcases hb with hb | hb | hb | hb
          · exact hn₁ b hb
          · subst hb
            cases hsb : seen.contains b with
            | false => rfl
            | true =>
              have hc₁ : seen₁.contains b = true := (hs₁ b).mpr (.inl hsb)
              rw [hx.1] at hc₁; cases hc₁
          · cases hsb : seen.contains b with
            | false => rfl
            | true =>
              have hc₁ : seen₁.contains b = true := (hs₁ b).mpr (.inl hsb)
              have hci : (seen₁.insert x).contains b = true :=
                (VarSet.contains_insert_elim seen₁ x b).mpr (.inl hc₁)
              rw [hn₂ b (List.mem_append_left _ hb)] at hci; cases hci
          · cases hsb : seen.contains b with
            | false => rfl
            | true =>
              have hc₁ : seen₁.contains b = true := (hs₁ b).mpr (.inl hsb)
              have hci : (seen₁.insert x).contains b = true :=
                (VarSet.contains_insert_elim seen₁ x b).mpr (.inl hc₁)
              rw [hn₂ b (List.mem_append_right _ hb)] at hci; cases hci
  termination_by sizeOf bs + sizeOf body
end

omit sv in
theorem wellScoped_allBindersDistinct {e : Expr} (h : wellScoped e = true) :
    AllBindersDistinct (bindersList e) := by
  simp only [wellScoped] at h
  cases hw : wellScopedAux VarSet.empty (freeVars e) e with
  | none => rw [hw] at h; cases h
  | some seen' => exact (wellScopedAux_bindersList _ _ e seen' hw).2.1

omit sv in
theorem hoistAppInner_perm :
    ∀ (arg fn : Expr), List.Perm (bindersList (hoistAppInner fn arg)) (bindersList fn ++ bindersList arg)
  | .Let bs arg', fn => by
    unfold hoistAppInner
    split
    · rw [bindersList_wrapLet]
      have hih := hoistAppInner_perm arg' fn
      exact (List.Perm.append_left (bindersListBinds bs) hih).trans
        (by
          simp only [bindersList]
          exact List.perm_append_comm_assoc (bindersListBinds bs) (bindersList fn) (bindersList arg'))
    · simp only [bindersList]; exact .refl _
  | .Var _, fn | .Lit _, fn | .Builtin _, fn | .Error, fn
  | .Lam _ _, fn | .Fix _ _, fn | .App _ _, fn | .Force _, fn | .Delay _, fn
  | .Constr _ _, fn | .Case _ _, fn => by
    simp only [hoistAppInner, bindersList]; exact .refl _

omit sv in
theorem hoistPartialBuiltinApp_perm (Γ : List (VarId × Expr)) (fn arg : Expr) :
    List.Perm (bindersList (hoistPartialBuiltinApp Γ fn arg)) (bindersList fn ++ bindersList arg) := by
  unfold hoistPartialBuiltinApp
  split
  · exact hoistAppInner_perm arg fn
  · simp [bindersList]

omit sv in
theorem partialBuiltinBindings_perm (body : Expr)
    (hb : ∀ Γ, List.Perm (bindersList (partialBuiltinWalk Γ body)) (bindersList body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ, List.Perm (bindersList (partialBuiltinWalk Γ b.2.1)) (bindersList b.2.1)) →
      ∀ (Γ : List (VarId × Expr)),
      List.Perm
        (bindersListBinds (partialBuiltinBindings Γ bindings).1 ++
          bindersList (partialBuiltinWalk (partialBuiltinBindings Γ bindings).2 body))
        (bindersListBinds bindings ++ bindersList body)
  | [], _, Γ => by
    rw [partialBuiltinBindings.eq_1]
    simpa [bindersListBinds] using hb Γ
  | (x, r, er) :: rest, hbinds, Γ => by
    rw [partialBuiltinBindings.eq_2]
    simp only [bindersListBinds, List.append_assoc]
    have hr := hbinds _ (.head _) Γ
    have hrest := partialBuiltinBindings_perm body hb rest (fun b hb' => hbinds b (.tail _ hb'))
      ((x, partialBuiltinWalk Γ r) :: envCleared x Γ)
    exact List.Perm.append hr (List.Perm.cons x hrest)

omit sv in
private theorem bindersList_attach_map_perm (f : Expr → Expr) :
    ∀ (es : List Expr), (∀ e ∈ es, List.Perm (bindersList (f e)) (bindersList e)) →
      List.Perm (bindersListList (es.attach.map fun ⟨x, _⟩ => f x)) (bindersListList es)
  | [], _ => .refl _
  | e :: rest, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, bindersListList]
    have h1 := h e (.head _)
    have h2 := bindersList_attach_map_perm f rest (fun x hx => h x (.tail _ hx))
    exact List.Perm.append h1 h2

omit sv in
theorem partialBuiltinWalk_perm :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      List.Perm (bindersList (partialBuiltinWalk Γ e)) (bindersList e)
  | .Let bindings body, Γ => by
    rw [partialBuiltinWalk.eq_1]
    have hbinds := partialBuiltinBindings_perm body (fun Γ' => partialBuiltinWalk_perm body Γ')
      bindings (fun b hb Γ' => partialBuiltinWalk_perm b.2.1 Γ') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, bindersListBinds, List.nil_append] at hbinds
      simpa [bindersList] using hbinds
    · simpa [bindersList] using hbinds
  | .Lam x b, Γ => by
    rw [partialBuiltinWalk.eq_2]
    simpa [bindersList] using List.Perm.cons x (partialBuiltinWalk_perm b (envCleared x Γ))
  | .Fix x b, Γ => by
    rw [partialBuiltinWalk.eq_3]
    simpa [bindersList] using List.Perm.cons x (partialBuiltinWalk_perm b (envCleared x Γ))
  | .App f a, Γ => by
    rw [partialBuiltinWalk.eq_4]
    simp only [bindersList]
    exact (hoistPartialBuiltinApp_perm Γ _ _).trans
      (List.Perm.append (partialBuiltinWalk_perm f Γ) (partialBuiltinWalk_perm a Γ))
  | .Force b, Γ => by
    rw [partialBuiltinWalk.eq_5]
    simpa [bindersList] using partialBuiltinWalk_perm b Γ
  | .Delay b, Γ => by
    rw [partialBuiltinWalk.eq_6]
    simpa [bindersList] using partialBuiltinWalk_perm b Γ
  | .Constr tag fields, Γ => by
    rw [partialBuiltinWalk.eq_7]
    simp only [bindersList]
    exact bindersList_attach_map_perm (partialBuiltinWalk Γ) fields
      (fun c hc => partialBuiltinWalk_perm c Γ)
  | .Case scrut alts, Γ => by
    rw [partialBuiltinWalk.eq_8]
    simp only [bindersList]
    exact List.Perm.append (partialBuiltinWalk_perm scrut Γ)
      (bindersList_attach_map_perm (partialBuiltinWalk Γ) alts
        (fun c hc => partialBuiltinWalk_perm c Γ))
  | .Var _, _ => by rw [partialBuiltinWalk.eq_9]
  | .Lit _, _ => by rw [partialBuiltinWalk.eq_10]
  | .Builtin _, _ => by rw [partialBuiltinWalk.eq_11]
  | .Error, _ => by rw [partialBuiltinWalk.eq_12]
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

omit sv in
private theorem lookup_isSome_cons_step {z : VarId} {env env' : List VarId}
    (h : ∀ y, (y == z) = false → (envLookupT env' y).isSome = true → (envLookupT env y).isSome = true)
    {w : VarId} (hw : (envLookupT (z :: env') w).isSome = true) :
    (envLookupT (z :: env) w).isSome = true := by
  rw [envLookupT_cons] at hw ⊢
  split at hw
  · rename_i hzw; simp [hzw]
  · rename_i hzw
    have hzwf : (z == w) = false := by simpa using hzw
    simp only [hzwf, Bool.false_eq_true, if_false, Option.isSome_map] at hw ⊢
    exact h w (varId_beq_false_symm hzwf) hw

omit sv in
mutual
  theorem freshIn_of_binders_avoid : ∀ (e : Expr) (env env' : List VarId),
      (∀ y ∈ bindersList e, (envLookupT env' y).isSome = true → (envLookupT env y).isSome = true) →
      freshIn env e = true → freshIn env' e = true
    | .Var _, _, _, _, _ => by simp [freshIn]
    | .Lit _, _, _, _, _ => by simp [freshIn]
    | .Builtin _, _, _, _, _ => by simp [freshIn]
    | .Error, _, _, _, _ => by simp [freshIn]
    | .Lam z body, env, env', havoid, hf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨?_, freshIn_of_binders_avoid body (z :: env) (z :: env') (fun y hy => ?_) hf.2⟩
      · cases hlook : envLookupT env' z with
        | none => rfl
        | some _ =>
          have := havoid z (by simp [bindersList]) (by simp [hlook])
          simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at this hf
          exact absurd hf.1 this
      · intro hsome
        rw [envLookupT_cons] at hsome ⊢
        split at hsome
        · rename_i hzy; simp [hzy]
        · rename_i hzy
          have hzyf : (z == y) = false := by simpa using hzy
          simp only [hzyf, Bool.false_eq_true, if_false, Option.isSome_map] at hsome ⊢
          exact havoid y (by simp [bindersList, hy]) hsome
    | .Fix z body, env, env', havoid, hf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨?_, freshIn_of_binders_avoid body (z :: env) (z :: env') (fun y hy => ?_) hf.2⟩
      · cases hlook : envLookupT env' z with
        | none => rfl
        | some _ =>
          have := havoid z (by simp [bindersList]) (by simp [hlook])
          simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at this hf
          exact absurd hf.1 this
      · intro hsome
        rw [envLookupT_cons] at hsome ⊢
        split at hsome
        · rename_i hzy; simp [hzy]
        · rename_i hzy
          have hzyf : (z == y) = false := by simpa using hzy
          simp only [hzyf, Bool.false_eq_true, if_false, Option.isSome_map] at hsome ⊢
          exact havoid y (by simp [bindersList, hy]) hsome
    | .App f a, env, env', havoid, hf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨freshIn_of_binders_avoid f env env'
          (fun y hy => havoid y (by simp [bindersList, hy])) hf.1,
        freshIn_of_binders_avoid a env env'
          (fun y hy => havoid y (by simp [bindersList, hy])) hf.2⟩
    | .Force inner, env, env', havoid, hf => by
      simp only [freshIn, bindersList] at havoid hf ⊢
      exact freshIn_of_binders_avoid inner env env' havoid hf
    | .Delay inner, env, env', havoid, hf => by
      simp only [freshIn, bindersList] at havoid hf ⊢
      exact freshIn_of_binders_avoid inner env env' havoid hf
    | .Constr _ fs, env, env', havoid, hf => by
      simp only [freshIn, bindersList] at havoid hf ⊢
      exact freshInList_of_binders_avoid fs env env' havoid hf
    | .Case s alts, env, env', havoid, hf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨freshIn_of_binders_avoid s env env'
          (fun y hy => havoid y (by simp [bindersList, hy])) hf.1,
        freshInList_of_binders_avoid alts env env'
          (fun y hy => havoid y (by simp [bindersList, hy])) hf.2⟩
    | .Let bs body, env, env', havoid, hf => by
      simp only [freshIn, bindersList] at havoid hf ⊢
      exact freshInLet_of_binders_avoid bs body env env' havoid hf
  termination_by e => sizeOf e

  theorem freshInList_of_binders_avoid : ∀ (es : List Expr) (env env' : List VarId),
      (∀ y ∈ bindersListList es, (envLookupT env' y).isSome = true → (envLookupT env y).isSome = true) →
      freshInList env es = true → freshInList env' es = true
    | [], _, _, _, _ => by simp [freshInList]
    | e :: rest, env, env', havoid, hf => by
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨freshIn_of_binders_avoid e env env'
          (fun y hy => havoid y (by simp [bindersListList, hy])) hf.1,
        freshInList_of_binders_avoid rest env env'
          (fun y hy => havoid y (by simp [bindersListList, hy])) hf.2⟩
  termination_by es => sizeOf es

  theorem freshInLet_of_binders_avoid : ∀ (bs : List (VarId × Expr × Bool)) (body : Expr)
      (env env' : List VarId),
      (∀ y ∈ bindersListBinds bs ++ bindersList body,
        (envLookupT env' y).isSome = true → (envLookupT env y).isSome = true) →
      freshInLet env bs body = true → freshInLet env' bs body = true
    | [], body, env, env', havoid, hf => by
      simp only [freshInLet] at hf ⊢
      exact freshIn_of_binders_avoid body env env' (by simpa [bindersListBinds] using havoid) hf
    | (x, rhs, _) :: rest, body, env, env', havoid, hf => by
      simp only [freshInLet, Bool.and_eq_true] at hf ⊢
      refine ⟨⟨freshIn_of_binders_avoid rhs env env'
          (fun y hy => havoid y (by simp [bindersListBinds, hy])) hf.1.1, ?_⟩,
        freshInLet_of_binders_avoid rest body (x :: env) (x :: env') (fun y hy hsome => ?_) hf.2⟩
      · cases hlook : envLookupT env' x with
        | none => rfl
        | some _ =>
          have := havoid x (by simp [bindersListBinds]) (by simp [hlook])
          simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at this hf
          exact absurd hf.1.2 this
      · rw [envLookupT_cons] at hsome ⊢
        split at hsome
        · rename_i hxy; simp [hxy]
        · rename_i hxy
          have hxyf : (x == y) = false := by simpa using hxy
          simp only [hxyf, Bool.false_eq_true, if_false, Option.isSome_map] at hsome ⊢
          exact havoid y (by simp [bindersListBinds, hy]) hsome
  termination_by bs body => sizeOf bs + sizeOf body
end

omit sv in
theorem freshIn_cons_of_not_binder (e : Expr) (x : VarId) (env : List VarId)
    (hf : freshIn env e = true) (hnot : ∀ y ∈ bindersList e, (x == y) = false) :
    freshIn (x :: env) e = true := by
  refine freshIn_of_binders_avoid e env (x :: env) (fun y hy hsome => ?_) hf
  rw [envLookupT_cons, hnot y hy] at hsome
  simpa using hsome

omit sv in
theorem hoistAppInner_fresh :
    ∀ (arg : Expr) (fn : Expr) (env : List VarId),
      AllBindersDistinct (bindersList fn ++ bindersList arg) →
      freshIn env fn = true →
      freshIn env arg = true →
      freshIn env (hoistAppInner fn arg) = true
  | .Let [] arg', fn, env, hdist, hfn, harg => by
    rw [hoistAppInner.eq_1]
    simp only [List.all_nil, ↓reduceIte, wrapLet]
    rw [freshIn_let_nil] at harg
    exact hoistAppInner_fresh arg' fn env (by simpa [bindersList, bindersListBinds] using hdist) hfn harg
  | .Let ((v, rhs, er) :: bs') arg', fn, env, hdist, hfn, harg => by
    rw [hoistAppInner.eq_1]
    split
    · rw [freshIn_let_cons, freshIn_let_single] at harg
      simp only [Bool.and_eq_true] at harg
      obtain ⟨⟨hfrhs, hv⟩, hfrest⟩ := harg
      have hnot : ∀ y ∈ bindersList fn, (v == y) = false := by
        intro y hy
        have hpw := List.pairwise_append.mp hdist
        have hv_mem : v ∈ bindersList (.Let ((v, rhs, er) :: bs') arg') := by
          simp [bindersList, bindersListBinds]
        exact varId_beq_false_symm (hpw.2.2 y hy v hv_mem)
      have hfn' := freshIn_cons_of_not_binder fn v env hfn hnot
      have hdist_sub : AllBindersDistinct (bindersList fn ++ bindersList (.Let bs' arg')) := by
        have hpw := List.pairwise_append.mp hdist
        refine allBindersDistinct_append_intro hpw.1 ?_ (fun a ha b hb => hpw.2.2 a ha b ?_)
        · have hlet := hpw.2.1
          simp only [bindersList, bindersListBinds, List.append_assoc] at hlet ⊢
          exact allBindersDistinct_cons (allBindersDistinct_append_right hlet)
        · simp only [bindersList, bindersListBinds, List.cons_append, List.append_assoc,
            List.mem_append, List.mem_cons] at hb ⊢
          rcases hb with hb | hb
          · exact .inr (.inr (.inl hb))
          · exact .inr (.inr (.inr hb))
      have hih := hoistAppInner_fresh (.Let bs' arg') fn (v :: env) hdist_sub hfn' hfrest
      rename_i hcond
      have hbs'_cond : bs'.all (fun b => !(freeVars fn).contains b.1) = true := by
        simp only [List.all_cons, Bool.and_eq_true] at hcond; exact hcond.2
      have hinner_eq : hoistAppInner fn (.Let bs' arg') = wrapLet bs' (hoistAppInner fn arg') := by
        rw [hoistAppInner.eq_1]
        simp [hbs'_cond]
      rw [hinner_eq] at hih
      cases bs' with
      | nil =>
        simp only [wrapLet] at hih ⊢
        rw [freshIn_let_single]
        simp [hfrhs, hv, hih]
      | cons b2 bs'' =>
        simp only [wrapLet] at hih ⊢
        rw [freshIn_let_cons, freshIn_let_single]
        simp [hfrhs, hv, hih]
    · simp [freshIn, hfn, harg]
  | .Var _, fn, env, _, hfn, harg | .Lit _, fn, env, _, hfn, harg
  | .Builtin _, fn, env, _, hfn, harg | .Error, fn, env, _, hfn, harg
  | .Lam _ _, fn, env, _, hfn, harg | .Fix _ _, fn, env, _, hfn, harg
  | .App _ _, fn, env, _, hfn, harg | .Force _, fn, env, _, hfn, harg
  | .Delay _, fn, env, _, hfn, harg | .Constr _ _, fn, env, _, hfn, harg
  | .Case _ _, fn, env, _, hfn, harg => by
    simp only [hoistAppInner, freshIn, hfn, harg]
    rfl
termination_by arg => sizeOf arg
decreasing_by
  all_goals (simp_wf; try omega)

omit sv in
theorem hoistPartialBuiltinApp_fresh (Γ : List (VarId × Expr)) (fn arg : Expr) (env : List VarId)
    (hdist : AllBindersDistinct (bindersList fn ++ bindersList arg))
    (hfn : freshIn env fn = true) (harg : freshIn env arg = true) :
    freshIn env (hoistPartialBuiltinApp Γ fn arg) = true := by
  unfold hoistPartialBuiltinApp
  split
  · exact hoistAppInner_fresh arg fn env hdist hfn harg
  · simp [freshIn, hfn, harg]

omit sv in
theorem partialBuiltinBindings_fresh (body : Expr)
    (hb : ∀ Γ env, AllBindersDistinct (bindersList body) →
      freshIn env body = true → freshIn env (partialBuiltinWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ env, AllBindersDistinct (bindersList b.2.1) →
        freshIn env b.2.1 = true → freshIn env (partialBuiltinWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      AllBindersDistinct (bindersListBinds bindings ++ bindersList body) →
      freshIn env (.Let bindings body) = true →
      freshIn env (.Let (partialBuiltinBindings Γ bindings).1
        (partialBuiltinWalk (partialBuiltinBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hdist, hf => by
    rw [partialBuiltinBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env (by simpa [bindersListBinds] using hdist) hf
  | (x, r, er) :: rest, hbinds, Γ, env, hdist, hf => by
    rw [partialBuiltinBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    simp only [bindersListBinds, List.append_assoc] at hdist
    have hr_dist := allBindersDistinct_append_left hdist
    have hrest_dist := allBindersDistinct_cons (allBindersDistinct_append_right hdist)
    exact ⟨⟨hbinds _ (.head _) Γ env hr_dist hfr, hxe⟩,
      partialBuiltinBindings_fresh body hb rest (fun b hb' => hbinds b (.tail _ hb'))
        ((x, partialBuiltinWalk Γ r) :: envCleared x Γ) (x :: env) hrest_dist hfrest⟩

omit sv in
theorem partialBuiltinWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      AllBindersDistinct (bindersList e) →
      freshIn env e = true →
      freshIn env (partialBuiltinWalk Γ e) = true
  | .Let bindings body, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_1]
    simp only [bindersList] at hdist
    have hbinds := partialBuiltinBindings_fresh body
      (fun Γ' env' hd' hf' => partialBuiltinWalk_fresh body Γ' env' hd' hf')
      bindings (fun b hb Γ' env' hd' hf' => partialBuiltinWalk_fresh b.2.1 Γ' env' hd' hf')
      Γ env hdist hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_2]
    simp only [bindersList] at hdist
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, partialBuiltinWalk_fresh b (envCleared x Γ) (x :: env)
      (allBindersDistinct_cons hdist) hf.2⟩
  | .Fix x b, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_3]
    simp only [bindersList] at hdist
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, partialBuiltinWalk_fresh b (envCleared x Γ) (x :: env)
      (allBindersDistinct_cons hdist) hf.2⟩
  | .App f a, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_4]
    simp only [bindersList] at hdist
    simp only [freshIn, Bool.and_eq_true] at hf
    have hf' := partialBuiltinWalk_fresh f Γ env (allBindersDistinct_append_left hdist) hf.1
    have ha' := partialBuiltinWalk_fresh a Γ env (allBindersDistinct_append_right hdist) hf.2
    have hperm := List.Perm.append (partialBuiltinWalk_perm f Γ) (partialBuiltinWalk_perm a Γ)
    exact hoistPartialBuiltinApp_fresh Γ _ _ env
      (allBindersDistinct_perm hperm.symm hdist) hf' ha'
  | .Force b, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_5]
    simp only [freshIn, bindersList] at hdist hf ⊢
    exact partialBuiltinWalk_fresh b Γ env hdist hf
  | .Delay b, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_6]
    simp only [freshIn, bindersList] at hdist hf ⊢
    exact partialBuiltinWalk_fresh b Γ env hdist hf
  | .Constr tag fields, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have hc_dist : AllBindersDistinct (bindersList c) := by
      have : ∀ (es : List Expr), AllBindersDistinct (bindersListList es) →
          ∀ x ∈ es, AllBindersDistinct (bindersList x) := by
        intro es hes x hx
        induction es with
        | nil => cases hx
        | cons hd tl ih =>
          simp only [bindersListList] at hes
          rcases List.mem_cons.mp hx with rfl | hx
          · exact allBindersDistinct_append_left hes
          · exact ih (allBindersDistinct_append_right hes) hx
      exact this fields (by simpa [bindersList] using hdist) c hc
    exact partialBuiltinWalk_fresh c Γ env hc_dist (hf c hc)
  | .Case scrut alts, Γ, env, hdist, hf => by
    rw [partialBuiltinWalk.eq_8]
    simp only [bindersList] at hdist
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨partialBuiltinWalk_fresh scrut Γ env (allBindersDistinct_append_left hdist) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have hc_dist : AllBindersDistinct (bindersList c) := by
      have : ∀ (es : List Expr), AllBindersDistinct (bindersListList es) →
          ∀ x ∈ es, AllBindersDistinct (bindersList x) := by
        intro es hes x hx
        induction es with
        | nil => cases hx
        | cons hd tl ih =>
          simp only [bindersListList] at hes
          rcases List.mem_cons.mp hx with rfl | hx
          · exact allBindersDistinct_append_left hes
          · exact ih (allBindersDistinct_append_right hes) hx
      exact this alts (allBindersDistinct_append_right hdist) c hc
    exact partialBuiltinWalk_fresh c Γ env hc_dist (hf2 c hc)
  | .Var _, _, _, _, hf => by rw [partialBuiltinWalk.eq_9]; exact hf
  | .Lit _, _, _, _, hf => by rw [partialBuiltinWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, hf => by rw [partialBuiltinWalk.eq_11]; exact hf
  | .Error, _, _, _, hf => by rw [partialBuiltinWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end BinderHygiene

/-! ## Walk `FactRel` and top-level `hoistPartialBuiltinLets_refines` -/

theorem hoistPartialBuiltinApp_factRel (Γ : List (VarId × Expr)) (fn arg : Expr) :
    FactRel (fun _ => True) PF Γ (.App fn arg) (hoistPartialBuiltinApp Γ fn arg) := by
  unfold hoistPartialBuiltinApp
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    cases hpb : isTotalPartialBuiltin 64 Γ fn with
    | none => rw [hpb] at hcond; simp at hcond
    | some rem =>
      intro env t _ hd hfresh _ _ hlow
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tfn, targ, hfn, harg, rfl⟩ := lowerTotalExpr_app_some hlow
      let F : CekEnv → Prop := fun ρ =>
        EnvWellFormed env.length ρ ∧ env.length ≤ ρ.length ∧ FactsHold PF Γ env ρ
      obtain ⟨tout, htout, href⟩ := hoistAppInner_factRefines arg F env fn tfn targ
        (fun _ h => ⟨h.1, h.2.1⟩) hfn harg (fun ρ h => by
          obtain ⟨b, args, hhalts⟩ := isTotalPartialBuiltin_halts 64 Γ fn hpb h.2.2 hd hfresh.1
            (wellSized_of_wellFormed h.1) hfn
          exact ⟨_, hhalts⟩)
      refine ⟨tout, htout, ?_⟩
      intro ρ π henv hlen hπ hF
      exact href ρ π henv hlen hπ ⟨henv, hlen, hF⟩
  · exact FactRel.refl _ _ _ _

theorem partialBuiltinBindings_factRel (body : Expr)
    (hb : AllBindersDistinct (bindersList body) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ body (partialBuiltinWalk Γ body))
    (hbf : AllBindersDistinct (bindersList body) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env body = true → freshIn env (partialBuiltinWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, AllBindersDistinct (bindersList b.2.1) →
        ∀ Γ : List (VarId × Expr),
          FactRel (fun _ => True) PF Γ b.2.1 (partialBuiltinWalk Γ b.2.1)) →
      (∀ b ∈ bindings, AllBindersDistinct (bindersList b.2.1) →
        ∀ (Γ : List (VarId × Expr)) (env : List VarId),
          freshIn env b.2.1 = true → freshIn env (partialBuiltinWalk Γ b.2.1) = true) →
      AllBindersDistinct (bindersListBinds bindings ++ bindersList body) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (partialBuiltinBindings Γ bindings).1
            (partialBuiltinWalk (partialBuiltinBindings Γ bindings).2 body))
  | [], _, _, hdist, Γ => by
    rw [partialBuiltinBindings.eq_1]
    have hbody := hb (by simpa [bindersListBinds] using hdist) Γ
    exact (hbody.congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, hdist, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [partialBuiltinBindings.eq_2]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    simp only [bindersListBinds, List.append_assoc] at hdist
    have hr_dist := allBindersDistinct_append_left hdist
    have hrest_dist := allBindersDistinct_cons (allBindersDistinct_append_right hdist)
    have ih := partialBuiltinBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      hrest_dist ((x, partialBuiltinWalk Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (partialBuiltinWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) hr_dist Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) hr_dist Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

omit sv in
private theorem bindersListList_mem_distinct :
    ∀ (es : List Expr), AllBindersDistinct (bindersListList es) →
      ∀ e ∈ es, AllBindersDistinct (bindersList e)
  | [], _, _, h => by cases h
  | hd :: tl, hdist, e, he => by
    simp only [bindersListList] at hdist
    rcases List.mem_cons.mp he with rfl | he
    · exact allBindersDistinct_append_left hdist
    · exact bindersListList_mem_distinct tl (allBindersDistinct_append_right hdist) e he

theorem partialBuiltinWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      AllBindersDistinct (bindersList e) →
      FactRel (fun _ => True) PF Γ e (partialBuiltinWalk Γ e)
  | .Let bindings body, Γ, hdist => by
    rw [partialBuiltinWalk.eq_1]
    simp only [bindersList] at hdist
    have hbinds := partialBuiltinBindings_factRel body
      (fun hb_dist Γ' => partialBuiltinWalk_factRel body Γ' hb_dist)
      (fun hb_dist Γ' env' hf' => partialBuiltinWalk_fresh body Γ' env' hb_dist hf')
      bindings
      (fun b _ hb_dist Γ' => partialBuiltinWalk_factRel b.2.1 Γ' hb_dist)
      (fun b _ hb_dist Γ' env' hf' => partialBuiltinWalk_fresh b.2.1 Γ' env' hb_dist hf')
      hdist Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hdist => by
    intro env t hG hd hfresh hk hsc hlow
    rw [partialBuiltinWalk.eq_2]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    simp only [bindersList] at hdist
    exact (partialBuiltinWalk_factRel b Γ (allBindersDistinct_cons hdist)).lam trivial
      env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ, hdist => by
    intro env t hG hd hfresh hk hsc hlow
    rw [partialBuiltinWalk.eq_3]
    simp only [bindersList] at hdist
    cases b with
    | Lam x inner =>
      rw [partialBuiltinWalk.eq_2]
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
      simp only [bindersList] at hdist
      exact (partialBuiltinWalk_factRel inner Γ
        (allBindersDistinct_cons (allBindersDistinct_cons hdist))).fix_lam
        trivial trivial (fun _ _ => trivial) env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hdist => by
    rw [partialBuiltinWalk.eq_4]
    simp only [bindersList] at hdist
    have hf_dist := allBindersDistinct_append_left hdist
    have ha_dist := allBindersDistinct_append_right hdist
    refine ((partialBuiltinWalk_factRel f Γ hf_dist).app
      (partialBuiltinWalk_factRel a Γ ha_dist)).trans (hoistPartialBuiltinApp_factRel Γ _ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨partialBuiltinWalk_fresh f Γ env hf_dist hf.1,
      partialBuiltinWalk_fresh a Γ env ha_dist hf.2⟩
  | .Force b, Γ, hdist => by
    rw [partialBuiltinWalk.eq_5]
    exact (partialBuiltinWalk_factRel b Γ (by simpa [bindersList] using hdist)).force
  | .Delay b, Γ, hdist => by
    rw [partialBuiltinWalk.eq_6]
    exact (partialBuiltinWalk_factRel b Γ (by simpa [bindersList] using hdist)).delay
  | .Constr tag fields, Γ, hdist => by
    rw [partialBuiltinWalk.eq_7]
    simp only [bindersList] at hdist
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      partialBuiltinWalk_factRel c Γ (bindersListList_mem_distinct fields hdist c hc))
  | .Case scrut alts, Γ, hdist => by
    rw [partialBuiltinWalk.eq_8]
    simp only [bindersList] at hdist
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (partialBuiltinWalk Γ c) :=
      fun c hc => partialBuiltinWalk_factRel c Γ
        (bindersListList_mem_distinct alts (allBindersDistinct_append_right hdist) c hc)
    exact FactRel.case (partialBuiltinWalk_factRel scrut Γ (allBindersDistinct_append_left hdist))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [partialBuiltinWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [partialBuiltinWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [partialBuiltinWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [partialBuiltinWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.PartialBuiltinHoist

namespace Moist.Verified.PartialBuiltinHoist

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.PartialBuiltinHoist

/-- Pass `W2-M31` (`hoistPartialBuiltinLets`) refines its input under every
    `SemVariant` (`C` and `E`). -/
theorem hoistPartialBuiltinLets_refines (e : Expr) :
    MIRCtxRefines e (hoistPartialBuiltinLets e) := by
  unfold hoistPartialBuiltinLets
  dsimp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (partialBuiltinWalk_factRel _ [] (wellScoped_allBindersDistinct hws))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.PartialBuiltinHoist
