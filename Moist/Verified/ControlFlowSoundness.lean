import Moist.MIR.Optimize.Advanced.ControlFlow
import Moist.Verified.ContinuationRefinement
import Moist.Verified.AdvancedTraversal

variable [sv : Moist.CEK.SemVariant]

namespace Moist.Verified.MIR

open Moist.CEK Moist.Plutus.Term Moist.MIR Moist.MIR.Advanced
open Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.ContinuationRefinement Moist.Verified.AdvancedRefinement
open Moist.Verified.BetaValueRefines

/-! # Soundness of `simplifyControl`

Proves `controlRoot_refines` and `simplifyControl_refines` for every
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
private theorem lowerTotalExpr_builtin (env : List VarId) (b : BuiltinFun) :
    lowerTotalExpr env (.Builtin b) = some (.Builtin b) := by
  simp only [lowerTotalExpr, expandFix, lowerTotal]

omit sv in
private theorem lowerTotalExpr_lit (env : List VarId) (c : Const) (ty : BuiltinType) :
    lowerTotalExpr env (.Lit (c, ty)) = some (.Constant (c, ty)) := by
  simp only [lowerTotalExpr, expandFix, lowerTotal]

omit sv in
private theorem lowerTotalExpr_app_some {env : List VarId} {f a : Expr} {t : Term}
    (h : lowerTotalExpr env (.App f a) = some t) :
    ∃ tf ta, lowerTotalExpr env f = some tf ∧ lowerTotalExpr env a = some ta ∧ t = .Apply tf ta := by
  rw [lowerTotalExpr_app] at h
  cases hf : lowerTotalExpr env f with
  | none => rw [hf] at h; cases h
  | some tf =>
    cases ha : lowerTotalExpr env a with
    | none => rw [hf, ha] at h; cases h
    | some ta => rw [hf, ha] at h; cases h; exact ⟨tf, ta, rfl, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_force_some {env : List VarId} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.Force e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Force te := by
  rw [lowerTotalExpr_force] at h
  cases he : lowerTotalExpr env e with
  | none => rw [he] at h; cases h
  | some te => rw [he] at h; cases h; exact ⟨te, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_delay_some {env : List VarId} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.Delay e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Delay te := by
  rw [lowerTotalExpr_delay] at h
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
    (hnone : (constToTagAndFields c).isNone = true) :
    MIRCtxRefines (.Case (.Lit (c, ty)) alts) .Error := by
  have hc : constToTagAndFields c = none := by
    cases h : constToTagAndFields c <;> simp_all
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
      simp [AdvancedRedexes.advance, step, hc]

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

/-! ## Literal pass-through builtins -/

private theorem ite_delay_refines (b : Bool) (t f : Expr) :
    MIRCtxRefines
      (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
        (.Lit (.Bool b, .AtomicType .TypeBool))) (.Delay t)) (.Delay f)))
      (if b then t else f) := by
  intro env
  cases hlow : lowerTotalExpr env
      (.Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
        (.Lit (.Bool b, .AtomicType .TypeBool))) (.Delay t)) (.Delay f))) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
    obtain ⟨t2, tdf, ht2, htdf, rfl⟩ := lowerTotalExpr_app_some ht1
    obtain ⟨t3, tdt, ht3, htdt, rfl⟩ := lowerTotalExpr_app_some ht2
    obtain ⟨t4, tb, ht4, htb, rfl⟩ := lowerTotalExpr_app_some ht3
    obtain ⟨t5, ht5, rfl⟩ := lowerTotalExpr_force_some ht4
    rw [lowerTotalExpr_builtin] at ht5; cases ht5
    rw [lowerTotalExpr_lit] at htb; cases htb
    obtain ⟨tt, htt, rfl⟩ := lowerTotalExpr_delay_some htdt
    obtain ⟨tf, htf, rfl⟩ := lowerTotalExpr_delay_some htdf
    have hrhs : lowerTotalExpr env (if b then t else f) = some (if b then tt else tf) := by
      cases b <;> simp [htt, htf]
    rw [hrhs]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intro k hk
      simp only [Moist.Verified.closedAt] at hk
      cases b <;> simp_all
    · intro ρ π
      cases b <;> exact ⟨17, 0, rfl⟩

private theorem ite_pure_refines (b : Bool) (t f : Expr)
    (htp : isPure t = true) (hfp : isPure f = true) :
    MIRCtxRefines
      (.App (.App (.App (.Force (.Builtin .IfThenElse))
        (.Lit (.Bool b, .AtomicType .TypeBool))) t) f)
      (if b then t else f) := by
  intro env
  cases hlow : lowerTotalExpr env
      (.App (.App (.App (.Force (.Builtin .IfThenElse))
        (.Lit (.Bool b, .AtomicType .TypeBool))) t) f) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨t1, tf, ht1, htf, rfl⟩ := lowerTotalExpr_app_some hlow
    obtain ⟨t2, tt, ht2, htt, rfl⟩ := lowerTotalExpr_app_some ht1
    obtain ⟨t3, tb, ht3, htb, rfl⟩ := lowerTotalExpr_app_some ht2
    obtain ⟨t4, ht4, rfl⟩ := lowerTotalExpr_force_some ht3
    rw [lowerTotalExpr_builtin] at ht4; cases ht4
    rw [lowerTotalExpr_lit] at htb; cases htb
    have hrhs : lowerTotalExpr env (if b then t else f) = some (if b then tt else tf) := by
      cases b <;> simp [htt, htf]
    rw [hrhs]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_wf_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intro k hk
      simp only [Moist.Verified.closedAt] at hk
      cases b <;> simp_all
    · intro ρ π henv _ _
      have hws := wellSized_of_wellFormed henv
      obtain ⟨vt, hvt⟩ := Purity.isPure_halts (expandFix t) tt env ρ
        (Purity.isPure_expandFix t htp) htt hws
      obtain ⟨vf, hvf⟩ := Purity.isPure_halts (expandFix f) tf env ρ
        (Purity.isPure_expandFix f hfp) htf hws
      let stkT : Stack :=
        .funV (.VBuiltin .IfThenElse [.VCon (.Bool b)] (.more .argV (.one .argV))) ::
          .arg tf ρ :: π
      let stkF : Stack :=
        .funV (.VBuiltin .IfThenElse [vt, .VCon (.Bool b)] (.one .argV)) :: π
      obtain ⟨kt, hkt⟩ := Purity.compute_to_ret_from_halt ρ tt vt stkT hvt
      obtain ⟨kf, hkf⟩ := Purity.compute_to_ret_from_halt ρ tf vf stkF hvf
      have hsrc : Reaches
          (.compute π ρ (.Apply (.Apply (.Apply (.Force (.Builtin .IfThenElse))
            (.Constant (.Bool b, .AtomicType .TypeBool))) tt) tf))
          (.ret π (if b then vt else vf)) := by
        refine ⟨10 + kt + 2 + kf + 1, ?_⟩
        rw [show 10 + kt + 2 + kf + 1 = 10 + (kt + (2 + (kf + 1))) from by omega,
          Equivalence.steps_trans]
        have h10 : steps 10 (.compute π ρ (.Apply (.Apply (.Apply (.Force (.Builtin .IfThenElse))
            (.Constant (.Bool b, .AtomicType .TypeBool))) tt) tf)) =
            .compute stkT ρ tt := rfl
        rw [h10, Equivalence.steps_trans, hkt, Equivalence.steps_trans]
        have h2 : steps 2 (.ret stkT vt) = .compute stkF ρ tf := rfl
        rw [h2, Equivalence.steps_trans, hkf]
        cases b <;> rfl
      have htgt : Reaches (.compute π ρ (if b then tt else tf))
          (.ret π (if b then vt else vf)) := by
        cases b
        · exact Purity.compute_to_ret_from_halt ρ tf vf π hvf
        · exact Purity.compute_to_ret_from_halt ρ tt vt π hvt
      exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

private theorem chooseUnit_refines (x : Expr) :
    MIRCtxRefines
      (.App (.App (.Force (.Builtin .ChooseUnit)) (.Lit (.Unit, .AtomicType .TypeUnit))) x)
      x := by
  intro env
  cases hlow : lowerTotalExpr env
      (.App (.App (.Force (.Builtin .ChooseUnit)) (.Lit (.Unit, .AtomicType .TypeUnit))) x) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨t1, tx, ht1, htx, rfl⟩ := lowerTotalExpr_app_some hlow
    obtain ⟨t2, tu, ht2, htu, rfl⟩ := lowerTotalExpr_app_some ht1
    obtain ⟨t3, ht3, rfl⟩ := lowerTotalExpr_force_some ht2
    rw [lowerTotalExpr_builtin] at ht3; cases ht3
    rw [lowerTotalExpr_lit] at htu; cases htu
    rw [htx]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intro k hk
      simp only [Moist.Verified.closedAt, Bool.and_eq_true] at hk
      exact hk.2
    · intro ρ π
      apply TerminalRefines.obs
      apply TerminalRefines.prefix 9 0
      apply compute_of_returns
      intro value
      apply TerminalRefines.prefix 1 0
      exact TerminalRefines.refl _

private theorem chooseList_delay_refines (elemTy : BuiltinType) (l : List Const)
    (listTy : BuiltinType) (e ne : Expr) :
    MIRCtxRefines
      (.Force (.App (.App (.App (.Force (.Force (.Builtin .ChooseList)))
        (.Lit (.ConstList elemTy l, .TypeOperator (.TypeList listTy)))) (.Delay e)) (.Delay ne)))
      (if l.isEmpty then e else ne) := by
  intro env
  cases hlow : lowerTotalExpr env
      (.Force (.App (.App (.App (.Force (.Force (.Builtin .ChooseList)))
        (.Lit (.ConstList elemTy l, .TypeOperator (.TypeList listTy)))) (.Delay e)) (.Delay ne))) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
    obtain ⟨t2, tdne, ht2, htdne, rfl⟩ := lowerTotalExpr_app_some ht1
    obtain ⟨t3, tde, ht3, htde, rfl⟩ := lowerTotalExpr_app_some ht2
    obtain ⟨t4, tl, ht4, htl, rfl⟩ := lowerTotalExpr_app_some ht3
    obtain ⟨t5, ht5, rfl⟩ := lowerTotalExpr_force_some ht4
    obtain ⟨t6, ht6, rfl⟩ := lowerTotalExpr_force_some ht5
    rw [lowerTotalExpr_builtin] at ht6; cases ht6
    rw [lowerTotalExpr_lit] at htl; cases htl
    obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_delay_some htde
    obtain ⟨tne, htne, rfl⟩ := lowerTotalExpr_delay_some htdne
    have hrhs : lowerTotalExpr env (if l.isEmpty then e else ne) =
        some (if l.isEmpty then te else tne) := by
      cases l <;> simp [hte, htne]
    rw [hrhs]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_join (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intro k hk
      simp only [Moist.Verified.closedAt] at hk
      cases l <;> simp_all
    · intro ρ π
      cases l <;> exact ⟨19, 0, rfl⟩

private theorem chooseData_delay_refines (d : Moist.Plutus.Data) (c m l i b : Expr) :
    MIRCtxRefines
      (.Force (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData))
        (.Lit (.Data d, .AtomicType .TypeData))) (.Delay c)) (.Delay m))
        (.Delay l)) (.Delay i)) (.Delay b)))
      (match d with
       | .Constr _ _ => c
       | .Map _ => m
       | .List _ => l
       | .I _ => i
       | .B _ => b) := by
  intro env
  cases hlow : lowerTotalExpr env
      (.Force (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData))
        (.Lit (.Data d, .AtomicType .TypeData))) (.Delay c)) (.Delay m))
        (.Delay l)) (.Delay i)) (.Delay b))) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
    obtain ⟨t2, tdb, ht2, htdb, rfl⟩ := lowerTotalExpr_app_some ht1
    obtain ⟨t3, tdi, ht3, htdi, rfl⟩ := lowerTotalExpr_app_some ht2
    obtain ⟨t4, tdl, ht4, htdl, rfl⟩ := lowerTotalExpr_app_some ht3
    obtain ⟨t5, tdm, ht5, htdm, rfl⟩ := lowerTotalExpr_app_some ht4
    obtain ⟨t6, tdc, ht6, htdc, rfl⟩ := lowerTotalExpr_app_some ht5
    obtain ⟨t7, td, ht7, htd, rfl⟩ := lowerTotalExpr_app_some ht6
    obtain ⟨t8, ht8, rfl⟩ := lowerTotalExpr_force_some ht7
    rw [lowerTotalExpr_builtin] at ht8; cases ht8
    rw [lowerTotalExpr_lit] at htd; cases htd
    obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_delay_some htdc
    obtain ⟨tm, htm, rfl⟩ := lowerTotalExpr_delay_some htdm
    obtain ⟨tl, htl, rfl⟩ := lowerTotalExpr_delay_some htdl
    obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_delay_some htdi
    obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some htdb
    have hclosed := lowerTotalExpr_closedAt hlow
    cases d
    · rw [htc]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) hclosed
      · intro k hk; simp only [Moist.Verified.closedAt] at hk; simp_all
      · intro ρ π; exact ⟨29, 0, rfl⟩
    · rw [htm]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) hclosed
      · intro k hk; simp only [Moist.Verified.closedAt] at hk; simp_all
      · intro ρ π; exact ⟨29, 0, rfl⟩
    · rw [htl]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) hclosed
      · intro k hk; simp only [Moist.Verified.closedAt] at hk; simp_all
      · intro ρ π; exact ⟨29, 0, rfl⟩
    · rw [hti]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) hclosed
      · intro k hk; simp only [Moist.Verified.closedAt] at hk; simp_all
      · intro ρ π; exact ⟨29, 0, rfl⟩
    · rw [htb]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_join (depth := env.length) hclosed
      · intro k hk; simp only [Moist.Verified.closedAt] at hk; simp_all
      · intro ρ π; exact ⟨29, 0, rfl⟩

/-! ## Main theorems -/

theorem controlRoot_refines (e : Expr) : MIRCtxRefines e (controlRoot e) := by
  unfold controlRoot
  split
  · exact case_error_refines _
  · exact case_lam_refines _ _ _
  · exact case_delay_refines _ _
  · exact case_builtin_refines _ _
  · next c ty alts =>
    split
    · next hcond =>
      simp only [Bool.or_eq_true] at hcond
      rcases hcond with (hnone | hempty) | hall
      · exact case_lit_none_refines c ty alts hnone
      · exact case_pure_all_error_refines (.Lit (c, ty)) alts (by simp [isPure]) (by simp [hempty])
      · exact case_pure_all_error_refines (.Lit (c, ty)) alts (by simp [isPure]) (by simp [hall])
    · exact mirCtxRefines_refl _
  · next scrut alts _ _ _ _ _ =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      exact case_pure_all_error_refines scrut alts hcond.1 hcond.2
    · exact mirCtxRefines_refl _
  · exact ite_delay_refines _ _ _
  · next b t f =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      exact ite_pure_refines b t f hcond.1.2 hcond.2
    · exact mirCtxRefines_refl _
  · exact chooseUnit_refines _
  · exact chooseList_delay_refines _ _ _ _ _
  · exact chooseData_delay_refines _ _ _ _ _ _
  · exact mirCtxRefines_refl _

theorem simplifyControl_refines (e : Expr) : MIRCtxRefines e (simplifyControl e) := by
  unfold simplifyControl
  apply rewriteBottomUp_refines controlRoot controlRoot_refines
  intro binder body
  rfl

end Moist.Verified.MIR
