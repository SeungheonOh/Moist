import Moist.MIR.Optimize.Advanced.ConstCaseReduce
import Moist.Verified.ContinuationRefinement
import Moist.Verified.AdvancedTraversal
import Moist.Verified.CaseMerge.Reduce

variable [sv : Moist.CEK.SemVariant]

namespace Moist.Verified.MIR

open Moist.CEK Moist.Plutus.Term Moist.MIR Moist.MIR.Advanced
open Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.ContinuationRefinement Moist.Verified.AdvancedRefinement
open Moist.Verified.BetaValueRefines

/-! # Soundness of `constCaseReduce`

Proves `constCaseRoot_refines` and `constCaseReduce_refines` for every
`SemVariant` (`C` and `E`).
-/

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
private theorem lowerTotalExpr_lit (env : List VarId) (c : Const) (ty : BuiltinType) :
    lowerTotalExpr env (.Lit (c, ty)) = some (.Constant (c, ty)) := by
  simp only [lowerTotalExpr, expandFix, lowerTotal]

omit sv in
private theorem lowerTotalExpr_builtin (env : List VarId) (b : BuiltinFun) :
    lowerTotalExpr env (.Builtin b) = some (.Builtin b) := by
  simp only [lowerTotalExpr, expandFix, lowerTotal]

omit sv in
private theorem lowerTotalExpr_delay_some {env : List VarId} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.Delay e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Delay te := by
  rw [lowerTotalExpr_delay] at h
  cases he : lowerTotalExpr env e with
  | none => rw [he] at h; cases h
  | some te => rw [he] at h; cases h; exact ⟨te, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_force_some {env : List VarId} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.Force e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Force te := by
  rw [lowerTotalExpr_force] at h
  cases he : lowerTotalExpr env e with
  | none => rw [he] at h; cases h
  | some te => rw [he] at h; cases h; exact ⟨te, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_lam_some {env : List VarId} {x : VarId} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.Lam x e) = some t) :
    ∃ te, lowerTotalExpr (x :: env) e = some te ∧ t = .Lam 0 te := by
  rw [lowerTotalExpr_lam] at h
  cases he : lowerTotalExpr (x :: env) e with
  | none => rw [he] at h; cases h
  | some te => rw [he] at h; cases h; exact ⟨te, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_case_some {env : List VarId} {s : Expr} {alts : List Expr} {t : Term}
    (h : lowerTotalExpr env (.Case s alts) = some t) :
    ∃ ts talts, lowerTotalExpr env s = some ts ∧ lowerTotalExprList env alts = some talts ∧
      t = .Case ts talts := by
  rw [lowerTotalExpr_case_of_list] at h
  cases hs : lowerTotalExpr env s with
  | none => rw [hs] at h; cases h
  | some ts =>
    cases ha : lowerTotalExprList env alts with
    | none => rw [hs, ha] at h; cases h
    | some talts => rw [hs, ha] at h; cases h; exact ⟨ts, talts, rfl, rfl, rfl⟩

omit sv in
private theorem lowerTotalExprList_all_error (env : List VarId) :
    ∀ {alts : List Expr} {alts' : List Term},
      (alts.isEmpty || alts.all (· == .Error)) = true →
      lowerTotalExprList env alts = some alts' →
      ∀ a' ∈ alts', a' = .Error
  | [], _, _, hlow, a', ha' => by
    rw [lowerTotalExprList_nil] at hlow
    cases hlow
    cases ha'
  | a :: rest, _, hall, hlow, a', ha' => by
    simp only [List.isEmpty_cons, Bool.false_or, List.all_cons, Bool.and_eq_true] at hall
    have ha_eq : a = .Error := by cases a <;> first | rfl | cases hall.1
    subst ha_eq
    rw [lowerTotalExprList_cons] at hlow
    simp only [lowerTotalExpr_error, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨rest', hrest, rfl⟩ := hlow
    rcases List.mem_cons.mp ha' with rfl | hmem
    · rfl
    · exact lowerTotalExprList_all_error env (by simp [hall.2]) hrest a' hmem

/-! ## Constructor cases -/

private theorem case_constr_refines (tag : Nat) (fields alts : List Expr) :
    MIRCtxRefines (.Case (.Constr tag fields) alts) (reduceConstructorCase tag fields alts) := by
  intro env
  cases h₁ : lowerTotalExpr env (.Case (.Constr tag fields) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t₁ =>
    obtain ⟨t₂, h₂, hcl, hsame⟩ := Moist.Verified.CaseMerge.reduce_correct tag fields alts env t₁ h₁
    rw [h₂]
    refine ⟨fun _ => rfl, ?_⟩
    exact contextual_of_wf_refinement (lowerTotalExpr_closedAt h₁) hcl hsame

/-! ## Dead `Case` scrutinees -/

private theorem case_error_refines (alts : List Expr) :
    MIRCtxRefines (.Case .Error alts) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Case .Error alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, _, rfl⟩ := lowerTotalExpr_case_some hlow
    rw [lowerTotalExpr_error] at hts; cases hts
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      exact ⟨2, 1, rfl⟩

private theorem case_lam_refines (x : VarId) (body : Expr) (alts : List Expr) :
    MIRCtxRefines (.Case (.Lam x body) alts) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Case (.Lam x body) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, _, rfl⟩ := lowerTotalExpr_case_some hlow
    obtain ⟨tbody, _, rfl⟩ := lowerTotalExpr_lam_some hts
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      exact ⟨3, 1, rfl⟩

private theorem case_delay_refines (body : Expr) (alts : List Expr) :
    MIRCtxRefines (.Case (.Delay body) alts) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Case (.Delay body) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, _, rfl⟩ := lowerTotalExpr_case_some hlow
    obtain ⟨tbody, _, rfl⟩ := lowerTotalExpr_delay_some hts
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      exact ⟨3, 1, rfl⟩

private theorem case_builtin_refines (b : BuiltinFun) (alts : List Expr) :
    MIRCtxRefines (.Case (.Builtin b) alts) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Case (.Builtin b) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, _, rfl⟩ := lowerTotalExpr_case_some hlow
    rw [lowerTotalExpr_builtin] at hts; cases hts
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      exact ⟨3, 1, rfl⟩

private theorem case_lit_none_refines (c : Const) (ty : BuiltinType) (alts : List Expr)
    (hnone : constToTagAndFields c = none) :
    MIRCtxRefines (.Case (.Lit (c, ty)) alts) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Case (.Lit (c, ty)) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, _, rfl⟩ := lowerTotalExpr_case_some hlow
    rw [lowerTotalExpr_lit] at hts; cases hts
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      refine ⟨3, 1, ?_⟩
      simp [AdvancedRedexes.advance, step, hnone]

private theorem case_ret_all_error_reaches_error {alts' : List Term}
    (herr : ∀ a' ∈ alts', a' = .Error) (ρ : CekEnv) (π : Stack) (v : CekValue) :
    Reaches (.ret (.caseScrutinee alts' ρ :: π) v) .error := by
  cases v with
  | VConstr tag fields =>
    cases hget : alts'[tag]? with
    | none => exact ⟨1, by simp [steps, step, hget]⟩
    | some alt' =>
      have halt : alt' = .Error := herr alt' (List.mem_of_getElem? hget)
      subst halt
      exact ⟨2, by simp [steps, step, hget]⟩
  | VCon c =>
    cases hc : constToTagAndFields c with
    | none => exact ⟨1, by simp [steps, step, hc]⟩
    | some val =>
      obtain ⟨tag, numCtors, fields⟩ := val
      by_cases hbound : numCtors > 0 && alts'.length > numCtors
      · exact ⟨1, by simp [steps, step, hc, hbound]⟩
      · cases hget : alts'[tag]? with
        | none => exact ⟨1, by simp [steps, step, hc, hbound, hget]⟩
        | some alt' =>
          have halt : alt' = .Error := herr alt' (List.mem_of_getElem? hget)
          subst halt
          exact ⟨2, by simp [steps, step, hc, hbound, hget]⟩
  | VLam _ _ => exact ⟨1, rfl⟩
  | VDelay _ _ => exact ⟨1, rfl⟩
  | VBuiltin _ _ _ => exact ⟨1, rfl⟩

private theorem case_pure_all_error_refines (scrut : Expr) (alts : List Expr)
    (hpure : isPure scrut = true)
    (herr : (alts.isEmpty || alts.all (· == .Error)) = true) :
    MIRCtxRefines (.Case scrut alts) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Case scrut alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    have hall : ∀ a' ∈ talts, a' = .Error :=
      lowerTotalExprList_all_error env herr htalts
    rw [lowerTotalExpr_error]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_wf_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π henv _ _
      have hws := wellSized_of_wellFormed henv
      have hts' : lowerTotal env (expandFix scrut) = some ts := hts
      obtain ⟨v, hv⟩ := Purity.isPure_halts (expandFix scrut) ts env ρ
        (Purity.isPure_expandFix scrut hpure) hts' hws
      have hret := Purity.compute_to_ret_from_halt ρ ts v (.caseScrutinee talts ρ :: π) hv
      have hsrc : Reaches (.compute π ρ (.Case ts talts)) .error := by
        obtain ⟨k1, hk1⟩ := hret
        obtain ⟨k2, hk2⟩ := case_ret_all_error_reaches_error hall ρ π v
        refine ⟨1 + k1 + k2, ?_⟩
        rw [show 1 + k1 + k2 = 1 + (k1 + k2) from by omega, Equivalence.steps_trans]
        change steps (k1 + k2) (.compute (.caseScrutinee talts ρ :: π) ρ ts) = .error
        rw [Equivalence.steps_trans, hk1, hk2]
      exact obsRefines_of_reaches hsrc ⟨1, rfl⟩ (obsRefines_refl .error)

/-! ## Constant `Case` reduction -/

private theorem case_lit_over_ctors_refines (c : Const) (ty : BuiltinType) (alts : List Expr)
    {tag cc : Nat} {vs : List CekValue}
    (hc : constToTagAndFields c = some (tag, cc, vs))
    (hbound : (decide (cc > 0) && decide (alts.length > cc)) = true) :
    MIRCtxRefines (.Case (.Lit (c, ty)) alts) .Error := by
  intro env
  cases hlow : lowerTotalExpr env (.Case (.Lit (c, ty)) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    rw [lowerTotalExpr_lit] at hts; cases hts
    rw [lowerTotalExpr_error]
    have hlen : talts.length = alts.length := Moist.Verified.CaseMerge.lowerTotalExprList_length htalts
    have hbound' : (decide (cc > 0) && decide (talts.length > cc)) = true := by
      simpa [hlen] using hbound
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intros; simp [Moist.Verified.closedAt]
    · intro ρ π
      refine ⟨3, 1, ?_⟩
      simp only [AdvancedRedexes.advance, step, hc]
      rw [if_pos (by simpa using hbound')]

private theorem case_lit_empty_fields_refines (c : Const) (ty : BuiltinType) (alts : List Expr)
    {tag cc : Nat}
    (hc : constToTagAndFields c = some (tag, cc, []))
    (hbound : (decide (cc > 0) && decide (alts.length > cc)) = false) :
    MIRCtxRefines (.Case (.Lit (c, ty)) alts) (alts[tag]?.getD .Error) := by
  intro env
  cases hlow : lowerTotalExpr env (.Case (.Lit (c, ty)) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    rw [lowerTotalExpr_lit] at hts; cases hts
    have hlen : talts.length = alts.length := Moist.Verified.CaseMerge.lowerTotalExprList_length htalts
    have hbound' : ¬ (cc > 0 ∧ talts.length > cc) := by
      intro h
      have : (decide (cc > 0) && decide (alts.length > cc)) = true := by
        simp [h.1, hlen ▸ h.2]
      rw [this] at hbound
      cases hbound
    rcases Moist.Verified.CaseMerge.lowerTotalExprList_getElem? htalts tag with
      ⟨alt, talt, halt, htalt, hlow_alt⟩ | ⟨halt, htalt⟩
    · simp only [halt, Option.getD_some, hlow_alt]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
      · intro k hk
        simp only [Moist.Verified.closedAt, Bool.and_eq_true] at hk
        exact Contextual.BisimRef.closedAtList_get k talts tag talt hk.2 htalt
      · intro ρ π
        refine ⟨3, 0, ?_⟩
        simp only [AdvancedRedexes.advance, step, hc]
        rw [if_neg (by simpa using hbound')]
        simp [htalt]
    · simp only [halt, Option.getD_none, lowerTotalExpr_error]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
      · intros; simp [Moist.Verified.closedAt]
      · intro ρ π
        refine ⟨3, 1, ?_⟩
        simp only [AdvancedRedexes.advance, step, hc]
        rw [if_neg (by simpa using hbound')]
        simp [htalt]

private theorem case_lit_two_fields_refines (c : Const) (ty : BuiltinType) (alts : List Expr)
    {tag cc : Nat} {f₁ f₂ : Const} (ty₁ ty₂ : BuiltinType)
    (hc : constToTagAndFields c = some (tag, cc, [.VCon f₁, .VCon f₂]))
    (hbound : (decide (cc > 0) && decide (alts.length > cc)) = false) :
    MIRCtxRefines (.Case (.Lit (c, ty)) alts)
      (selectAlternative tag cc [.Lit (f₁, ty₁), .Lit (f₂, ty₂)] alts) := by
  have hsel_eq : selectAlternative tag cc [.Lit (f₁, ty₁), .Lit (f₂, ty₂)] alts =
      match alts[tag]? with
      | some alt => .App (.App alt (.Lit (f₁, ty₁))) (.Lit (f₂, ty₂))
      | none => .Error := by
    unfold selectAlternative
    simp only [hbound, Bool.false_eq_true, if_false]
    cases alts[tag]? <;> rfl
  rw [hsel_eq]
  intro env
  cases hlow : lowerTotalExpr env (.Case (.Lit (c, ty)) alts) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    rw [lowerTotalExpr_lit] at hts; cases hts
    have hlen : talts.length = alts.length := Moist.Verified.CaseMerge.lowerTotalExprList_length htalts
    have hbound' : ¬ (cc > 0 ∧ talts.length > cc) := by
      intro h
      have : (decide (cc > 0) && decide (alts.length > cc)) = true := by
        simp [h.1, hlen ▸ h.2]
      rw [this] at hbound
      cases hbound
    rcases Moist.Verified.CaseMerge.lowerTotalExprList_getElem? htalts tag with
      ⟨alt, talt, halt, htalt, hlow_alt⟩ | ⟨halt, htalt⟩
    · simp only [halt]
      have hlow_tgt : lowerTotalExpr env (.App (.App alt (.Lit (f₁, ty₁))) (.Lit (f₂, ty₂))) =
          some (.Apply (.Apply talt (.Constant (f₁, ty₁))) (.Constant (f₂, ty₂))) := by
        rw [lowerTotalExpr_app, lowerTotalExpr_app, hlow_alt, lowerTotalExpr_lit, lowerTotalExpr_lit]
        rfl
      rw [hlow_tgt]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
      · intro k hk
        simp only [Moist.Verified.closedAt, Bool.and_eq_true] at hk
        have hcl := Contextual.BisimRef.closedAtList_get k talts tag talt hk.2 htalt
        simp [Moist.Verified.closedAt, hcl]
      · intro ρ π
        refine Moist.Verified.CaseMerge.obsRefines_of_steps 3 2 ?_
        have hL : steps 3 (.compute π ρ (.Case (.Constant (c, ty)) talts)) =
            .compute ([.applyArg (.VCon f₁), .applyArg (.VCon f₂)] ++ π) ρ talt := by
          change (match constToTagAndFields c with
            | some (tag, numCtors, fields) =>
              if numCtors > 0 && talts.length > numCtors then State.error
              else match talts[tag]? with
                | some alt => State.compute (fields.map Frame.applyArg ++ π) ρ alt
                | none => State.error
            | none => State.error) = _
          rw [hc]
          simp only []
          rw [if_neg (by simpa using hbound'), htalt]
          rfl
        have hR : steps 2 (.compute π ρ
            (.Apply (.Apply talt (.Constant (f₁, ty₁))) (.Constant (f₂, ty₂)))) =
            .compute ([.arg (.Constant (f₁, ty₁)) ρ, .arg (.Constant (f₂, ty₂)) ρ] ++ π) ρ talt :=
          rfl
        rw [hL, hR]
        let args : List Term := [.Constant (f₁, ty₁), .Constant (f₂, ty₂)]
        have hargs : ∀ a ∈ args, ∀ π', step (.compute π' ρ a) =
            .ret π' (Moist.Verified.MIR.valueOf ρ a) := by
          intro a ha π'
          simp only [args, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> rfl
        exact Moist.Verified.CaseMerge.obs_compute_of_returns
          (Moist.Verified.CaseMerge.obs_applyArg_arg args hargs (fun u => obsRefines_refl _)) ρ talt
    · simp only [halt, lowerTotalExpr_error]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
      · intros; simp [Moist.Verified.closedAt]
      · intro ρ π
        refine ⟨3, 1, ?_⟩
        simp only [AdvancedRedexes.advance, step, hc]
        rw [if_neg (by simpa using hbound')]
        simp [htalt]

private theorem case_lit_root_refines (c : Const) (ty : BuiltinType) (alts : List Expr) :
    MIRCtxRefines (.Case (.Lit (c, ty)) alts) (constCaseRoot (.Case (.Lit (c, ty)) alts)) := by
  dsimp only [constCaseRoot]
  by_cases herr : (alts.isEmpty || alts.all (· == .Error)) = true
  · rw [if_pos herr]
    exact case_pure_all_error_refines (.Lit (c, ty)) alts (by simp [isPure]) herr
  · rw [if_neg herr]
    cases hc : constToTagAndFields c with
    | none =>
      exact case_lit_none_refines c ty alts hc
    | some val =>
      obtain ⟨tag, cc, values⟩ := val
      dsimp only
      split
      · exact mirCtxRefines_refl _
      · split
        · next hbound =>
          exact case_lit_over_ctors_refines c ty alts hc hbound
        · next hbound =>
          have hbound_false : (decide (cc > 0) && decide (alts.length > cc)) = false := by
            cases hb : (decide (cc > 0) && decide (alts.length > cc))
            · rfl
            · exact absurd hb hbound
          split
          · exact case_lit_empty_fields_refines c _ alts hc hbound_false
          · exact case_lit_empty_fields_refines c _ alts hc hbound_false
          · exact case_lit_two_fields_refines c _ alts _ _ hc hbound_false
          · exact case_lit_two_fields_refines c _ alts _ _ hc hbound_false
          · exact mirCtxRefines_refl _

/-! ## `Force (Delay body)` and `Let [] body` -/

private theorem force_delay_refines (body : Expr) :
    MIRCtxRefines (.Force (.Delay body)) body := by
  intro env
  cases hlow : lowerTotalExpr env (.Force (.Delay body)) with
  | none => exact ⟨by simp, trivial⟩
  | some t =>
    obtain ⟨td, htd, rfl⟩ := lowerTotalExpr_force_some hlow
    obtain ⟨tbody, hbody, rfl⟩ := lowerTotalExpr_delay_some htd
    rw [hbody]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intro k hk
      simpa [Moist.Verified.closedAt] using hk
    · intro ρ π
      exact ⟨3, 0, rfl⟩

/-! ## Main theorems -/

theorem constCaseRoot_refines (e : Expr) : MIRCtxRefines e (constCaseRoot e) := by
  cases e with
  | Case scrut alts =>
    cases scrut with
    | Constr tag fields => exact case_constr_refines tag fields alts
    | Lit l =>
      obtain ⟨c, ty⟩ := l
      exact case_lit_root_refines c ty alts
    | Error => exact case_error_refines alts
    | Lam x body => exact case_lam_refines x body alts
    | Delay body => exact case_delay_refines body alts
    | Builtin b => exact case_builtin_refines b alts
    | Var _ | Fix _ _ | App _ _ | Force _ | Case _ _ | Let _ _ =>
      dsimp only [constCaseRoot]
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        exact case_pure_all_error_refines _ alts hcond.1 hcond.2
      · exact mirCtxRefines_refl _
  | Force inner =>
    cases inner with
    | Delay body => exact force_delay_refines body
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _
    | Constr _ _ | Case _ _ | Let _ _ => exact mirCtxRefines_refl _
  | Let binds body =>
    cases binds with
    | nil => exact mirCtxRefines_let_nil
    | cons _ _ => exact mirCtxRefines_refl _
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Delay _ | Constr _ _ =>
    exact mirCtxRefines_refl _

theorem constCaseReduce_refines (e : Expr) : MIRCtxRefines e (constCaseReduce e) := by
  unfold constCaseReduce
  apply rewriteBottomUp_refines constCaseRoot constCaseRoot_refines
  intro binder body
  rfl

end Moist.Verified.MIR
