import Moist.MIR.Optimize.Advanced.StrictLetHoist
import Moist.Verified.MIR.Hoist
import Moist.Verified.HygieneSoundness
import Moist.Verified.AdvancedTraversal
import Moist.Verified.Purity
import Moist.Verified.ShapeFacts.Relation

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Strict-Context Let Hoisting (`W2-M13`)

Proves `Moist.Verified.StrictLetHoist.hoistStrictLets_refines :
  MIRCtxRefines e (Moist.MIR.Advanced.hoistStrictLets e)` for every
`SemVariant` (`C` and `E`).

Strategy:
1. Establish `ctxRefines_hoist_appArg_pure` and `ctxRefines_hoist_constr_pure`
   at the UPLC level via `contextual_of_wf_refinement`:
   - `isPure_halts` guarantees every expression in the evaluated prefix (`fn` in
     `App`, `prefix` in `Constr`) halts on every well-formed environment.
   - `obsRefines_of_continuation` handles all outcomes of the hoisted `rhs`
     (`tr`: divergence, error, or halting with a well-formed value `v`).
   - `ShiftBisimState` (`shiftBisimEnv_shift`, `shiftBisimState_steps_preserves`,
     `obsRefines_of_shiftBisim`) relates evaluating the shifted pure prefix in
     `ρ.extend v` to the values computed before `tr` in `ρ`.
2. Lift single-binding hoisting to `wrapLet bs` on pure `MFrame`s
   (`mirCtxRefines_hoist_wrapLet_pure`), then prove `hoistApp_refines` and
   `hoistConstr_refines` by structural / size induction.
3. Lift `hoistStrictLetsRoot_refines` through `rewriteBottomUp_refines` and
   compose with `Hygiene.uniqueOptimizationBinders_refines`.
-/

namespace Moist.Verified.StrictLetHoist

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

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
private theorem shiftBisimValueList_append : ∀ {xs₁ xs₂ ys₁ ys₂ : List CekValue},
    ShiftBisimValueList xs₁ xs₂ → ShiftBisimValueList ys₁ ys₂ →
    ShiftBisimValueList (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, .nil, hy => hy
  | _ :: _, _ :: _, _, _, .cons h hx, hy => .cons h (shiftBisimValueList_append hx hy)

omit sv in
private theorem shiftBisimValueList_reverse : ∀ {xs₁ xs₂ : List CekValue},
    ShiftBisimValueList xs₁ xs₂ →
    ShiftBisimValueList xs₁.reverse xs₂.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hx => by
    simpa only [List.reverse_cons] using shiftBisimValueList_append (shiftBisimValueList_reverse hx) (.cons h .nil)

/-! ## Evaluating a pure `Constr` prefix -/

private inductive AllHalt (ρ : CekEnv) : List Term → List CekValue → Prop where
  | nil : AllHalt ρ [] []
  | cons : ∀ {t : Term} {v : CekValue} {ts : List Term} {vs : List CekValue},
      Halts ρ t v → AllHalt ρ ts vs → AllHalt ρ (t :: ts) (v :: vs)

private theorem allHalt_of_forall (ρ : CekEnv) :
    ∀ (ts : List Term), (∀ t ∈ ts, ∃ v, Halts ρ t v) → ∃ vs, AllHalt ρ ts vs
  | [], _ => ⟨[], .nil⟩
  | t :: ts, h => by
    obtain ⟨v, hv⟩ := h t (.head _)
    obtain ⟨vs, hvs⟩ := allHalt_of_forall ρ ts (fun t' ht' => h t' (.tail _ ht'))
    exact ⟨v :: vs, .cons hv hvs⟩

private theorem purePrefix_halts (env : List VarId) (ρ : CekEnv)
    (hws : Semantics.WellSizedEnv env.length ρ) :
    ∀ {ps : List Expr} {ts : List Term},
      (∀ p ∈ ps, isPure p = true) →
      lowerTotalExprList env ps = some ts →
      ∃ vs, AllHalt ρ ts vs := by
  intro ps ts hp hlow
  refine allHalt_of_forall ρ ts ?_
  induction ps generalizing ts with
  | nil =>
    rw [lowerTotalExprList_nil] at hlow
    cases hlow
    intro t ht; cases ht
  | cons p ps ih =>
    rw [lowerTotalExprList_cons] at hlow
    cases hp_low : lowerTotalExpr env p with
    | none => rw [hp_low] at hlow; cases hlow
    | some tp =>
      cases hps_low : lowerTotalExprList env ps with
      | none => rw [hp_low, hps_low] at hlow; cases hlow
      | some tps =>
        rw [hp_low, hps_low] at hlow
        cases hlow
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Purity.isPure_halts (expandFix p) t env ρ
            (Purity.isPure_expandFix p (hp p (.head _))) hp_low hws
        · exact ih (fun q hq => hp q (.tail _ hq)) hps_low t ht'

private theorem allHalt_shift {d : Nat} {ρ : CekEnv} {w : CekValue}
    (hshift : ShiftBisimEnv (shiftRename 1) d ρ (ρ.extend w)) :
    ∀ {ts : List Term} {vs : List CekValue},
      closedAtList d ts = true →
      AllHalt ρ ts vs →
      ∃ vs', AllHalt (ρ.extend w) (renameTermList (shiftRename 1) ts) vs' ∧
        ShiftBisimValueList vs vs'
  | [], [], _, .nil => ⟨[], .nil, .nil⟩
  | t :: ts, v :: vs, hcl, .cons hv hvs => by
    simp only [closedAtList, Bool.and_eq_true] at hcl
    obtain ⟨v', hv', hbv⟩ := shiftBisimValue_of_shift hshift hcl.1 hv
    obtain ⟨vs', hvs', hbvs⟩ := allHalt_shift hshift hcl.2 hvs
    exact ⟨v' :: vs', .cons hv' hvs', .cons hbv hbvs⟩

private theorem constrField_reaches_of_allHalt {tag : Nat} {ρ : CekEnv} {π : Stack}
    {mid : Term} {post : List Term} :
    ∀ {pre : List Term} {vs done : List CekValue},
      AllHalt ρ pre vs →
      ∀ u, Reaches (.ret (.constrField tag done (pre ++ mid :: post) ρ :: π) u)
        (.compute (.constrField tag (vs.reverse ++ u :: done) post ρ :: π) ρ mid)
  | [], [], done, .nil, u => ⟨1, rfl⟩
  | p :: ps, vp :: vps, done, .cons hp hps, u => by
    have h1 : steps 1 (.ret (.constrField tag done (p :: (ps ++ mid :: post)) ρ :: π) u) =
        .compute (.constrField tag (u :: done) (ps ++ mid :: post) ρ :: π) ρ p := rfl
    have h2 := halts_on_stack hp (.constrField tag (u :: done) (ps ++ mid :: post) ρ :: π)
    have h3 := constrField_reaches_of_allHalt (tag := tag) (ρ := ρ) (π := π) (mid := mid) (post := post)
      hps vp (done := u :: done)
    refine reaches_trans ⟨1, h1⟩ (reaches_trans h2 ?_)
    simpa [List.reverse_cons, List.append_assoc] using h3

private theorem constr_reaches_of_allHalt {tag : Nat} {ρ : CekEnv} {π : Stack}
    {mid : Term} {post : List Term} :
    ∀ {pre : List Term} {vs : List CekValue},
      AllHalt ρ pre vs →
      Reaches (.compute π ρ (.Constr tag (pre ++ mid :: post)))
        (.compute (.constrField tag vs.reverse post ρ :: π) ρ mid)
  | [], [], .nil => ⟨1, rfl⟩
  | p :: ps, vp :: vps, .cons hp hps => by
    have h1 : steps 1 (.compute π ρ (.Constr tag (p :: (ps ++ mid :: post)))) =
        .compute (.constrField tag [] (ps ++ mid :: post) ρ :: π) ρ p := rfl
    have h2 := halts_on_stack hp (.constrField tag [] (ps ++ mid :: post) ρ :: π)
    have h3 := constrField_reaches_of_allHalt (tag := tag) (ρ := ρ) (π := π) (mid := mid) (post := post)
      hps vp (done := [])
    refine reaches_trans ⟨1, h1⟩ (reaches_trans h2 ?_)
    simpa [List.reverse_cons] using h3

/-! ## UPLC single-binding hoist theorems for pure prefixes -/

theorem ctxRefines_hoist_appArg_pure {env : List VarId} {fn : Expr} {tfn tr tb : Term}
    (hpure : isPure fn = true) (hlow : lowerTotalExpr env fn = some tfn)
    (htr : closedAt env.length tr = true) (htb : closedAt (env.length + 1) tb = true) :
    CtxRefines
      (.Apply tfn (.Apply (.Lam 0 tb) tr))
      (.Apply (.Lam 0 (.Apply (renameTerm (shiftRename 1) tfn) tb)) tr) := by
  have htfn_cl : closedAt env.length tfn = true := lowerTotalExpr_closedAt hlow
  apply AdvancedRefinement.contextual_of_wf_refinement (depth := env.length)
  · simp [closedAt, htfn_cl, htb, htr]
  · intro k hk
    exact HoistFrame.closedAt_hoist (.appArg tfn) hk
  · intro ρ π henv hlen hπ
    have hws := wellSized_of_wellFormed henv
    obtain ⟨vf, hvfn⟩ := Purity.isPure_halts (expandFix fn) tfn env ρ
      (Purity.isPure_expandFix fn hpure) hlow hws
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
    have hshift := shiftBisimEnv_shift (d := env.length) v henv
    obtain ⟨vf', hvfn', hbv⟩ := shiftBisimValue_of_shift hshift htfn_cl hvfn
    have hL' : Reaches (.ret (.funV (.VLam tb ρ) :: .funV vf :: π) v)
        (.compute (.funV vf :: π) (ρ.extend v) tb) := ⟨1, rfl⟩
    have hR' : Reaches (.ret (.funV (.VLam (.Apply (renameTerm (shiftRename 1) tfn) tb) ρ) :: π) v)
        (.compute (.funV vf' :: π) (ρ.extend v) tb) := by
      refine reaches_trans ⟨2, rfl⟩ ?_
      refine reaches_trans (halts_on_stack hvfn' (.arg tb (ρ.extend v) :: π)) ?_
      exact ⟨1, rfl⟩
    refine obsRefines_of_reaches hL' hR' ?_
    have henv' := envWellFormed_extend env.length henv hlen hvwf
    have hbis : ShiftBisimState
        (.compute (.funV vf :: π) (ρ.extend v) tb)
        (.compute (.funV vf' :: π) (ρ.extend v) tb) := by
      simpa only [renameTerm_id] using
        ShiftBisimState.compute FundamentalRefines.is0preserving_id
          (shiftBisimEnv_refl_id_aux henv') htb
          (.cons (.funV hbv) (shiftBisimStack_refl hπ))
    exact (obsRefines_of_shiftBisim hbis).1

theorem ctxRefines_hoist_constr_pure {env : List VarId} (tag : Nat)
    {pre : List Expr} {tpre tpost : List Term} {tr tb : Term}
    (hpure : ∀ p ∈ pre, isPure p = true) (hlow : lowerTotalExprList env pre = some tpre)
    (htpost : closedAtList env.length tpost = true)
    (htr : closedAt env.length tr = true) (htb : closedAt (env.length + 1) tb = true) :
    CtxRefines
      (.Constr tag (tpre ++ (.Apply (.Lam 0 tb) tr) :: tpost))
      (.Apply (.Lam 0 (.Constr tag (renameTermList (shiftRename 1) tpre ++ tb :: renameTermList (shiftRename 1) tpost))) tr) := by
  have htpre_cl : closedAtList env.length tpre = true := lowerTotalList_closedAtList env _ _ hlow
  apply AdvancedRefinement.contextual_of_wf_refinement (depth := env.length)
  · simp [closedAt, Contextual.closedAtList_append, closedAtList, htpre_cl, htb, htr, htpost]
  · intro k hk
    exact HoistFrame.closedAt_hoist (.constr tag tpre tpost) hk
  · intro ρ π henv hlen hπ
    have hws := wellSized_of_wellFormed henv
    obtain ⟨vs, hvs⟩ := purePrefix_halts env ρ hws hpure hlow
    have hL : Reaches (.compute π ρ (.Constr tag (tpre ++ (.Apply (.Lam 0 tb) tr) :: tpost)))
        (.compute (.funV (.VLam tb ρ) :: .constrField tag vs.reverse tpost ρ :: π) ρ tr) := by
      refine reaches_trans (constr_reaches_of_allHalt hvs) ?_
      exact ⟨3, rfl⟩
    have hR : Reaches
        (.compute π ρ (.Apply (.Lam 0 (.Constr tag
          (renameTermList (shiftRename 1) tpre ++ tb :: renameTermList (shiftRename 1) tpost))) tr))
        (.compute (.funV (.VLam (.Constr tag
          (renameTermList (shiftRename 1) tpre ++ tb :: renameTermList (shiftRename 1) tpost)) ρ) :: π) ρ tr) :=
      ⟨3, rfl⟩
    refine obsRefines_of_reaches hL hR ?_
    apply obsRefines_of_continuation
    intro v hv
    have hvwf := halts_wellFormed henv hlen htr hv
    have hshift := shiftBisimEnv_shift (d := env.length) v henv
    obtain ⟨vs', hvs', hbvs⟩ := allHalt_shift hshift htpre_cl hvs
    have hL' : Reaches (.ret (.funV (.VLam tb ρ) :: .constrField tag vs.reverse tpost ρ :: π) v)
        (.compute (.constrField tag vs.reverse tpost ρ :: π) (ρ.extend v) tb) := ⟨1, rfl⟩
    have hR' : Reaches
        (.ret (.funV (.VLam (.Constr tag
          (renameTermList (shiftRename 1) tpre ++ tb :: renameTermList (shiftRename 1) tpost)) ρ) :: π) v)
        (.compute (.constrField tag vs'.reverse (renameTermList (shiftRename 1) tpost) (ρ.extend v) :: π)
          (ρ.extend v) tb) := by
      refine reaches_trans ⟨1, rfl⟩ ?_
      exact constr_reaches_of_allHalt hvs'
    refine obsRefines_of_reaches hL' hR' ?_
    have henv' := envWellFormed_extend env.length henv hlen hvwf
    have hbis : ShiftBisimState
        (.compute (.constrField tag vs.reverse tpost ρ :: π) (ρ.extend v) tb)
        (.compute (.constrField tag vs'.reverse (renameTermList (shiftRename 1) tpost) (ρ.extend v) :: π)
          (ρ.extend v) tb) := by
      simpa only [renameTerm_id] using
        ShiftBisimState.compute FundamentalRefines.is0preserving_id
          (shiftBisimEnv_refl_id_aux henv') htb
          (.cons (.constrField tag (FundamentalRefines.is0preserving_shiftRename (by omega))
            (shiftBisimValueList_reverse hbvs) hshift htpost) (shiftBisimStack_refl hπ))
    exact (obsRefines_of_shiftBisim hbis).1

/-! ## Lifting to MIR `wrapLet` hoisting -/

private def PureFrame : MFrame → Prop
  | .appArg fn => isPure fn = true
  | .constr _ pre _ => ∀ p ∈ pre, isPure p = true
  | _ => False

theorem mirCtxRefines_hoist_pure (F : MFrame) (hP : PureFrame F) {v : VarId} (hv : F.Fresh v)
    (rhs body : Expr) (er : Bool) :
    MIRCtxRefines (F.fill (.Let [(v, rhs, er)] body)) (.Let [(v, rhs, er)] (F.fill body)) := by
  intro env
  rw [F.lowerTotalExpr_fill, lowerTotalExpr_let_single, lowerTotalExpr_let_single,
    F.lowerTotalExpr_fill, F.lower_cons hv]
  cases hr : lowerTotalExpr env rhs with
  | none => exact ⟨by simp, trivial⟩
  | some tr =>
    cases hb : lowerTotalExpr (v :: env) body with
    | none => exact ⟨by simp, trivial⟩
    | some tb =>
      cases hF : F.lower env with
      | none => exact ⟨by simp, trivial⟩
      | some H =>
        simp only [Option.bind_some, Option.map_some]
        refine ⟨fun _ => rfl, ?_⟩
        have htr := lowerTotalExpr_closedAt hr
        have htb : closedAt (env.length + 1) tb = true := by simpa using lowerTotalExpr_closedAt hb
        cases F with
        | appArg fn =>
          simp only [MFrame.lower] at hF
          cases hfn : lowerTotalExpr env fn with
          | none => simp [hfn] at hF
          | some tfn =>
            simp only [hfn, Option.map_some, Option.some.injEq] at hF
            subst hF
            exact ctxRefines_hoist_appArg_pure hP hfn htr htb
        | constr tag pre post =>
          simp only [MFrame.lower] at hF
          cases hpre : lowerTotalExprList env pre with
          | none => simp [hpre] at hF
          | some tpre =>
            cases hpost : lowerTotalExprList env post with
            | none => simp [hpre, hpost] at hF
            | some tpost =>
              simp only [hpre, hpost, Option.bind_some, Option.map_some, Option.some.injEq] at hF
              subst hF
              exact ctxRefines_hoist_constr_pure tag hP hpre
                (lowerTotalList_closedAtList env _ _ hpost) htr htb
        | force | appFun _ | case _ | letRhs _ _ _ _ => exact absurd hP id

theorem mirCtxRefines_hoist_wrapLet_pure (F : MFrame) (hP : PureFrame F) :
    ∀ (bs : List (VarId × Expr × Bool)) (body : Expr), (∀ b ∈ bs, F.Fresh b.1) →
      MIRCtxRefines (F.fill (wrapLet bs body)) (wrapLet bs (F.fill body))
  | [], _, _ => mirCtxRefines_refl _
  | (v, rhs, er) :: bs, body, hfresh =>
    mirCtxRefines_trans (mirCtxRefines_of_lowerEq fun env => by
        rw [F.lowerTotalExpr_fill, F.lowerTotalExpr_fill,
          show (v, rhs, er) :: bs = [(v, rhs, er)] ++ bs from rfl, lowerTotalExpr_wrapLet_append]
        rfl) <|
    mirCtxRefines_trans (mirCtxRefines_hoist_pure F hP (hfresh _ (.head _)) rhs (wrapLet bs body) er) <|
    mirCtxRefines_trans (mirCtxRefines_let_body
      (mirCtxRefines_hoist_wrapLet_pure F hP bs body fun b hb => hfresh b (.tail _ hb))) <|
    mirCtxRefines_of_lowerEq fun env =>
      (lowerTotalExpr_wrapLet_append [(v, rhs, er)] bs (F.fill body) env).symm

/-! ## Local rewrite and full pass soundness -/

theorem hoistApp_refines (fn arg : Expr) :
    MIRCtxRefines (.App fn arg) (hoistApp fn arg) := by
  unfold hoistApp
  split
  · next hcond =>
    simp only [Bool.and_eq_true] at hcond
    have hpure : isPure fn = true := hcond.1.2
    cases arg with
    | Let bs arg' =>
      dsimp only
      split
      · next hfresh =>
        simp only [List.all_eq_true, Bool.not_eq_true'] at hfresh
        have hstep1 : MIRCtxRefines (.App fn (.Let bs arg')) (wrapLet bs (.App fn arg')) :=
          mirCtxRefines_trans
            (mirCtxRefines_fill (.appArg fn)
              (mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_wrapLet bs arg' env).symm))
            (mirCtxRefines_hoist_wrapLet_pure (.appArg fn) hpure bs arg' hfresh)
        have hstep2 : MIRCtxRefines (wrapLet bs (.App fn arg')) (wrapLet bs (hoistApp fn arg')) :=
          mirCtxRefines_wrapLet_body (hoistApp_refines fn arg')
        exact mirCtxRefines_trans hstep1 hstep2
      · exact mirCtxRefines_refl _
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ =>
      exact mirCtxRefines_refl _
  · exact mirCtxRefines_refl _
termination_by sizeOf arg

theorem hoistConstr_refines (tag : Nat) (fields : List Expr) :
    MIRCtxRefines (.Constr tag fields) (hoistConstr tag fields) := by
  rw [hoistConstr]
  split
  · exact mirCtxRefines_refl _
  · next pfx bs e suffix hfind =>
    have hspec := findHoistableConstrField_spec [] fields (by rfl) hfind
    simp only [List.reverse_nil, List.nil_append] at hspec
    obtain ⟨heq, hpfx, hfresh⟩ := hspec
    have hpure : ∀ p ∈ pfx, isPure p = true := by
      simp only [List.all_eq_true, Bool.and_eq_true] at hpfx
      intro p hp
      exact (hpfx p hp).1
    have hfresh' : ∀ b ∈ bs, (MFrame.constr tag pfx suffix).Fresh b.1 := by
      simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfresh
      intro b hb a ha
      rcases List.mem_append.mp ha with hap | has
      · exact (hfresh b hb).1 a hap
      · exact (hfresh b hb).2 a has
    have hstep1 : MIRCtxRefines (.Constr tag fields)
        (wrapLet bs (.Constr tag (pfx ++ e :: suffix))) := by
      rw [heq]
      exact mirCtxRefines_trans
        (mirCtxRefines_fill (.constr tag pfx suffix)
          (mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_wrapLet bs e env).symm))
        (mirCtxRefines_hoist_wrapLet_pure (.constr tag pfx suffix) hpure bs e hfresh')
    have hlt : exprSizeList (pfx ++ e :: suffix) < exprSizeList fields :=
      findHoistableConstrField_size_lt hfind
    have ih := hoistConstr_refines tag (pfx ++ e :: suffix)
    exact mirCtxRefines_trans hstep1 (mirCtxRefines_wrapLet_body ih)
termination_by exprSizeList fields

theorem hoistStrictLetsRoot_refines (e : Expr) :
    MIRCtxRefines e (hoistStrictLetsRoot e) := by
  cases e with
  | App fn arg => exact hoistApp_refines fn arg
  | Constr tag fields => exact hoistConstr_refines tag fields
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | Force _ | Delay _
  | Case _ _ | Let _ _ =>
    exact mirCtxRefines_refl _

theorem hoistStrictLetsCore_refines (e : Expr) :
    MIRCtxRefines e (hoistStrictLetsCore e) :=
  rewriteBottomUp_refines hoistStrictLetsRoot hoistStrictLetsRoot_refines (fun _ _ => rfl)
    (exprSize e) e

/-- Pass `W2-M13` (`hoistStrictLets`) refines its input under every `SemVariant`. -/
theorem hoistStrictLets_refines (e : Expr) :
    MIRCtxRefines e (hoistStrictLets e) := by
  unfold hoistStrictLets
  dsimp only
  split
  · exact mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (hoistStrictLetsCore_refines _)
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.StrictLetHoist
