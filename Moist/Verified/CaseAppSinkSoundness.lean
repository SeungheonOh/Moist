import Moist.MIR.Optimize.Advanced.CaseAppSink
import Moist.Verified.RecordsSoundness
import Moist.Verified.EqualArmsAlgebraSoundness

/-! # Soundness of Case Application & Force Sinking (`sinkCaseApps`)

Proves `Moist.Verified.CaseAppSink.sinkCaseApps_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.sinkCaseApps e)`
for every `SemVariant` (`.C` and `.E`).
-/

namespace Moist.Verified.ShapeFacts.CaseAppSink

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.CaseAppSink
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra (knownList_sound)
open Moist.Verified.ShapeFacts.EqualArmsAlgebra (UnitValue knownUnit_sound beq_error)

section Soundness

variable [sv : Moist.CEK.SemVariant]

/-! ## Environment clearing and `FactRel` helpers -/

omit sv in
private theorem envCleared_congr (binder : VarId) :
    ∀ x y : VarId, (x == y) = true → (!(x == binder)) = (!(y == binder)) := by
  intro x y hxy
  have h1 := (VarId.beq_true_iff x y).mp hxy
  show (!(x.origin == binder.origin && x.uid == binder.uid)) =
       (!(y.origin == binder.origin && y.uid == binder.uid))
  rw [h1.1, h1.2]

private theorem factRel_filter_env {G : VarId → Prop}
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {binder : VarId} {e e' : Expr}
    (h : FactRel G P (envCleared binder Γ) e e') : FactRel G P Γ e e' := by
  intro env t hG hd hfresh hk hsc hlow
  have hk' : KeysBound (envCleared binder Γ) env := fun entry hmem =>
    hk entry (List.mem_filter.mp hmem).1
  have hsc' : FactsScoped (envCleared binder Γ) env := fun x entry i hf hl =>
    hsc x entry i (find?_filter_key (fun k => !(k == binder)) (envCleared_congr binder) x Γ hf) hl
  obtain ⟨t', ht', hr⟩ := h env t hG hd hfresh hk' hsc' hlow
  refine ⟨t', ht', hr.mono fun ρ hF => ?_⟩
  exact hF.filter (fun k => !(k == binder)) (envCleared_congr binder)

omit sv in
private theorem find?_cons_envCleared (binder : VarId) (rhs : Expr) (Γ : List (VarId × Expr))
    (x : VarId) :
    ((binder, rhs) :: envCleared binder Γ).find? (fun entry => entry.1 == x) =
      ((binder, rhs) :: Γ).find? (fun entry => entry.1 == x) := by
  by_cases hbx : (binder == x) = true
  · simp only [List.find?_cons, hbx]
  · have hbx' : (binder == x) = false := by simpa using hbx
    simp only [List.find?_cons, hbx']
    cases hf : (envCleared binder Γ).find? (fun entry => entry.1 == x) with
    | some entry =>
      exact (find?_filter_key (fun k => !(k == binder)) (envCleared_congr binder) x Γ hf).symm
    | none =>
      cases hg : Γ.find? (fun entry => entry.1 == x) with
      | none => rfl
      | some entry =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hg
        have hkey : (entry.1 == x) = true := by simpa using List.find?_some hg
        have hnot : (!(entry.1 == binder)) = true := by
          cases heb : (entry.1 == binder)
          · rfl
          · have : (binder == x) = true := by
              have h1 := (VarId.beq_true_iff entry.1 binder).mp heb
              have h2 := (VarId.beq_true_iff entry.1 x).mp hkey
              exact (VarId.beq_true_iff binder x).mpr ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
            rw [this] at hbx'; cases hbx'
        have hmem_filt : entry ∈ envCleared binder Γ := List.mem_filter.mpr ⟨hmem, hnot⟩
        have := List.find?_eq_none.mp hf entry hmem_filt
        simp [hkey] at this

private theorem factRel_cons_envCleared {G : VarId → Prop}
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {binder : VarId} {rhs : Expr} {e e' : Expr}
    (h : FactRel G P ((binder, rhs) :: envCleared binder Γ) e e') :
    FactRel G P ((binder, rhs) :: Γ) e e' := by
  intro env t hG hd hfresh hk hsc hlow
  have hk' : KeysBound ((binder, rhs) :: envCleared binder Γ) env := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hk (binder, rhs) (.head _)
    · exact hk entry (.tail _ (List.mem_filter.mp hmem).1)
  have hsc' : FactsScoped ((binder, rhs) :: envCleared binder Γ) env := by
    intro x entry i hf hl
    rw [find?_cons_envCleared] at hf
    exact hsc x entry i hf hl
  obtain ⟨t', ht', hr⟩ := h env t hG hd hfresh hk' hsc' hlow
  refine ⟨t', ht', hr.mono fun ρ hF => ?_⟩
  intro x entry i hf hl
  rw [find?_cons_envCleared] at hf
  exact hF x entry i hf hl

/-! ## Rule 1: `.App (.Case scrut alts) arg` freshness & soundness -/

omit sv in
private theorem lowerTotalExprList_app_alts {env : List VarId} {arg : Expr} {targ : Term}
    (htarg : lowerTotalExpr env arg = some targ) :
    ∀ {alts : List Expr} {talts : List Term},
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts',
        MIR.lowerTotalExprList env (alts.map fun a => if a == .Error then .Error else .App a arg) =
          some talts' ∧
        ListRel (fun ta ta' => (ta = .Error ∧ ta' = .Error) ∨ ta' = .Apply ta targ) talts talts'
  | [], talts, hlow => by
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | a :: rest, talts, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        obtain ⟨trest', htrest', hrel⟩ := lowerTotalExprList_app_alts htarg hrest
        simp only [List.map_cons, MIR.lowerTotalExprList_cons]
        split
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          rw [lowerTotalExpr_error] at ha; cases ha
          refine ⟨.Error :: trest', by rw [lowerTotalExpr_error, htrest']; rfl, ?_⟩
          exact ⟨.inl ⟨rfl, rfl⟩, hrel⟩
        · have happ : lowerTotalExpr env (.App a arg) = some (.Apply ta targ) := by
            rw [MIR.lowerTotalExpr_app, ha, htarg]; rfl
          refine ⟨.Apply ta targ :: trest', by rw [happ, htrest']; rfl, ?_⟩
          exact ⟨.inr rfl, hrel⟩

omit sv in
theorem appCaseRewrite_fresh (Γ : List (VarId × Expr)) {e : Expr} {env : List VarId}
    (he : freshIn env e = true) :
    freshIn env (appCaseRewrite Γ e) = true := by
  unfold appCaseRewrite
  split
  · rename_i scrut alts arg
    dsimp only
    split
    · simp only [freshIn, Bool.and_eq_true] at he ⊢
      obtain ⟨⟨hfs, hfalts⟩, hfarg⟩ := he
      refine ⟨hfs, ?_⟩
      rw [freshInList_iff] at hfalts ⊢
      intro a' ha'
      rw [List.mem_map] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      split
      · simp [freshIn]
      · simp only [freshIn, Bool.and_eq_true]
        exact ⟨hfalts a ha, hfarg⟩
    · exact he
  · exact he

private theorem appCase_zeroField_dispatch {talts talts' : List Term} {targ : Term}
    {ρ : CekEnv} {π : Stack} {c : Const} {tag numCtors : Nat}
    (hrel : ListRel (fun ta ta' => (ta = .Error ∧ ta' = .Error) ∨ ta' = .Apply ta targ) talts talts')
    (hc : constToTagAndFields c = some (tag, numCtors, [])) :
    ObsRefines (.ret (.caseScrutinee talts ρ :: .arg targ ρ :: π) (.VCon c))
      (.ret (.caseScrutinee talts' ρ :: π) (.VCon c)) := by
  have hlen : talts.length = talts'.length := listRel_length hrel
  apply obsRefines_of_step
  simp only [step, hc, hlen]
  split
  · exact obsRefines_refl _
  · rcases listRel_getElem? hrel tag with ⟨h1, h2⟩ | ⟨ta, ta', h1, h2, hta⟩
    · rw [h1, h2]; exact obsRefines_refl _
    · rw [h1, h2]
      simp only [List.map_nil, List.nil_append]
      rcases hta with ⟨rfl, rfl⟩ | rfl
      · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
      · exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem appCaseRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (appCaseRewrite Γ e) := by
  unfold appCaseRewrite
  split
  · rename_i scrut alts arg
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
      obtain ⟨⟨hscrut, _⟩, _⟩ := hcond
      intro env t hG hd hfresh hk hsc hlow
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨⟨hfs, _⟩, _⟩ := hfresh
      obtain ⟨tc, targ, htc, htarg, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htc
      obtain ⟨talts', htalts', hrel⟩ := lowerTotalExprList_app_alts htarg htalts
      refine ⟨.Case ts talts', by rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
      intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro w hw
      rcases hscrut with (⟨hunit, _⟩ | ⟨hbool, _⟩) | hint
      · have hwu : UnitValue w := knownUnit_sound PF_produces 64 Γ scrut hunit hF hd hts hw
        rw [UnitValue] at hwu
        subst hwu
        exact appCase_zeroField_dispatch hrel rfl
      · obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ scrut hbool hF hd hfs hts hw
        cases b
        · exact appCase_zeroField_dispatch hrel rfl
        · exact appCase_zeroField_dispatch hrel rfl
      · obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ scrut hint hF hd hts hw
        by_cases hneg : n ≥ 0
        · exact appCase_zeroField_dispatch (tag := n.toNat) (numCtors := 0) hrel
            (by simp [constToTagAndFields, hneg])
        · apply obsRefines_of_step
          simp only [step, constToTagAndFields, hneg, ↓reduceIte]
          exact obsRefines_refl _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 2: `.Force (.Case scrut alts)` freshness & soundness -/

omit sv in
private theorem freshIn_lambdas_delay_elim {env : List VarId} :
    ∀ (ps : List VarId) {body : Expr},
      freshIn env (lambdas ps (.Delay body)) = true →
      freshIn env (lambdas ps body) = true
  | [], _, h => by simpa [lambdas, freshIn] using h
  | _ :: ps, _, h => by
    simp only [lambdas, freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, freshIn_lambdas_delay_elim ps h.2⟩

omit sv in
private theorem unwrapForcedAlt_fresh {kind : ForceCaseKind} {tag : Nat} {alt alt' : Expr}
    {env : List VarId} (h : unwrapForcedAlt kind tag alt = some alt')
    (halt : freshIn env alt = true) : freshIn env alt' = true := by
  unfold unwrapForcedAlt at h
  split at h
  · cases h; simp [freshIn]
  · split at h
    · split at h
      · rename_i ps body hstrip
        cases h
        obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
        exact freshIn_lambdas_delay_elim ps halt
      · cases h
    · cases h

omit sv in
private theorem unwrapForcedAlts_fresh {kind : ForceCaseKind} {env : List VarId} :
    ∀ {base : Nat} {alts alts' : List Expr},
      unwrapForcedAlts kind base alts = some alts' →
      freshInList env alts = true →
      freshInList env alts' = true
  | _, [], alts', h, _ => by
    simp [unwrapForcedAlts] at h; subst h; simp [freshInList]
  | base, alt :: rest, alts', h, hfresh => by
    simp only [unwrapForcedAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨alt', halt', rest', hrest', hsome⟩ := h
    cases hsome
    simp only [freshInList, Bool.and_eq_true] at hfresh ⊢
    exact ⟨unwrapForcedAlt_fresh halt' hfresh.1, unwrapForcedAlts_fresh hrest' hfresh.2⟩

omit sv in
private theorem forceCaseRewrite_cases (Γ : List (VarId × Expr)) (scrut : Expr) (alts : List Expr)
    (hne : alts.isEmpty = false) (hany : alts.any (· != .Error) = true) :
    forceCaseRewrite Γ (.Force (.Case scrut alts)) = .Force (.Case scrut alts) ∨
      ∃ alts', unwrapForcedAlts (classifyForceScrutinee Γ scrut) 0 alts = some alts' ∧
        forceCaseRewrite Γ (.Force (.Case scrut alts)) = .Case scrut alts' := by
  unfold forceCaseRewrite
  simp only [hne, hany, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hk : classifyForceScrutinee Γ scrut <;> dsimp only
  · split
    · split
      · rename_i alts' hu; exact .inr ⟨alts', hu, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · split
    · split
      · rename_i alts' hu; exact .inr ⟨alts', hu, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · split
    · split
      · rename_i alts' hu; exact .inr ⟨alts', hu, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · simp only [↓reduceIte]
    split
    · rename_i alts' hu; exact .inr ⟨alts', hu, rfl⟩
    · exact .inl rfl

omit sv in
theorem forceCaseRewrite_fresh (Γ : List (VarId × Expr)) {e : Expr} {env : List VarId}
    (he : freshIn env e = true) :
    freshIn env (forceCaseRewrite Γ e) = true := by
  cases e with
  | Force body =>
    cases body with
    | Case scrut alts =>
      by_cases hne : alts.isEmpty = true
      · simp [forceCaseRewrite, hne, he]
      · by_cases hany : alts.any (· != .Error) = true
        · rcases forceCaseRewrite_cases Γ scrut alts (Bool.eq_false_iff.mpr hne) hany with
            heq | ⟨alts', hu, heq⟩
          · rw [heq]; exact he
          · rw [heq]
            simp only [freshIn, Bool.and_eq_true] at he ⊢
            exact ⟨he.1, unwrapForcedAlts_fresh hu he.2⟩
        · simp [forceCaseRewrite, hany, he]
    | _ => exact he
  | _ => exact he

private def TermForceAltRel (kind : ForceCaseKind) (tag : Nat) (ta ta' : Term) : Prop :=
  (ta = .Error ∧ ta' = .Error) ∨
    ∃ k tb, fieldCountOf kind tag = some k ∧ ta = lamsT k (.Delay tb) ∧ ta' = lamsT k tb

omit sv in
private theorem unwrapForcedAlt_lower {kind : ForceCaseKind} {tag : Nat} {alt alt' : Expr}
    {env : List VarId} {ta : Term}
    (hu : unwrapForcedAlt kind tag alt = some alt')
    (hta : lowerTotalExpr env alt = some ta) :
    ∃ ta', lowerTotalExpr env alt' = some ta' ∧ TermForceAltRel kind tag ta ta' := by
  unfold unwrapForcedAlt at hu
  split at hu
  · rename_i herr
    have halt_eq : alt = .Error := beq_error herr
    subst halt_eq
    cases hu
    rw [lowerTotalExpr_error] at hta; cases hta
    exact ⟨.Error, lowerTotalExpr_error env, .inl ⟨rfl, rfl⟩⟩
  · split at hu
    · rename_i k hfc
      split at hu
      · rename_i ps body hstrip
        cases hu
        obtain ⟨rfl, hlen⟩ := stripLams_spec _ _ _ _ hstrip
        obtain ⟨td, htd, rfl⟩ := lower_lambdas hta
        obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some htd
        refine ⟨lamsT ps.length tb, by rw [lowerTotalExpr_lambdas, htb]; rfl, ?_⟩
        exact .inr ⟨k, tb, hfc, by rw [hlen], by rw [hlen]⟩
      · cases hu
    · cases hu

omit sv in
private theorem unwrapForcedAlts_lower {kind : ForceCaseKind} {env : List VarId} :
    ∀ {base : Nat} {alts alts' : List Expr} {talts : List Term},
      unwrapForcedAlts kind base alts = some alts' →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env alts' = some talts' ∧
        talts'.length = talts.length ∧
        ∀ j ta ta', talts[j]? = some ta → talts'[j]? = some ta' →
          TermForceAltRel kind (base + j) ta ta'
  | _, [], alts', talts, hu, hlow => by
    simp [unwrapForcedAlts] at hu; subst hu
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    refine ⟨[], MIR.lowerTotalExprList_nil env, rfl, ?_⟩
    intro j ta ta' h1; simp at h1
  | base, alt :: rest, alts', talts, hu, hlow => by
    simp only [unwrapForcedAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨alt', halt', rest', hrest', hsome⟩ := hu
    cases hsome
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases hta : lowerTotalExpr env alt with
    | none => rw [hta] at hlow; cases hlow
    | some ta =>
      cases htrest : MIR.lowerTotalExprList env rest with
      | none => rw [hta, htrest] at hlow; cases hlow
      | some trest =>
        rw [hta, htrest] at hlow; cases hlow
        obtain ⟨ta', hta', hrel0⟩ := unwrapForcedAlt_lower halt' hta
        obtain ⟨trest', htrest', hlen, hrel⟩ := unwrapForcedAlts_lower hrest' htrest
        refine ⟨ta' :: trest', by rw [MIR.lowerTotalExprList_cons, hta', htrest']; rfl,
          by simp [hlen], ?_⟩
        intro j x y hx hy
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
          subst hx hy; simpa using hrel0
        | succ j =>
          have := hrel j x y (by simpa using hx) (by simpa using hy)
          rwa [show base + 1 + j = base + (j + 1) by omega] at this

omit sv in
private theorem classifyForceScrutinee_unit {Γ : List (VarId × Expr)} {s : Expr}
    (h : classifyForceScrutinee Γ s = .unit) : EqualArmsAlgebra.knownUnit 64 Γ s = true := by
  unfold classifyForceScrutinee at h
  split at h
  · assumption
  · split at h
    · cases h
    · split at h <;> cases h

omit sv in
private theorem classifyForceScrutinee_list {Γ : List (VarId × Expr)} {s : Expr}
    (h : classifyForceScrutinee Γ s = .list) : ByteListAlgebra.knownList 64 Γ s = true := by
  unfold classifyForceScrutinee at h
  split at h
  · cases h
  · split at h
    · assumption
    · split at h <;> cases h

omit sv in
private theorem classifyForceScrutinee_pair {Γ : List (VarId × Expr)} {s : Expr}
    (h : classifyForceScrutinee Γ s = .pair) : constructorPair 64 Γ s = true := by
  unfold classifyForceScrutinee at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · assumption
      · cases h

omit sv in
private theorem classifyForceScrutinee_shape {Γ : List (VarId × Expr)} {s : Expr} {sh : Shape}
    (h : classifyForceScrutinee Γ s = .shape sh) :
    sh = shapeOf recordFuel recordDepth Γ s := by
  unfold classifyForceScrutinee at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

omit sv in
private theorem unwrapForcedAlts_getElem? {kind : ForceCaseKind} :
    ∀ {base : Nat} {alts alts' : List Expr},
      unwrapForcedAlts kind base alts = some alts' →
      ∀ j alt, alts[j]? = some alt → ∃ alt', unwrapForcedAlt kind (base + j) alt = some alt'
  | _, [], _, _, _, _, h => by simp at h
  | base, a :: rest, alts', hu, 0, alt, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [unwrapForcedAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨alt', halt', _, _, _⟩ := hu
    exact ⟨alt', by simpa using halt'⟩
  | base, _ :: rest, alts', hu, j + 1, alt, h => by
    simp only [unwrapForcedAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨_, _, _, hrest, _⟩ := hu
    obtain ⟨alt', halt'⟩ := unwrapForcedAlts_getElem? hrest j alt (by simpa using h)
    exact ⟨alt', by rwa [show base + 1 + j = base + (j + 1) by omega] at halt'⟩

private theorem forceCase_alt_refines {kind : ForceCaseKind} {tag : Nat}
    {ta ta' : Term} {ρ : CekEnv} {π : Stack} {fields : List CekValue}
    (hrel : TermForceAltRel kind tag ta ta')
    (hfields : ∀ k, fieldCountOf kind tag = some k → fields.length = k) :
    ObsRefines (.compute (fields.map Frame.applyArg ++ .force :: π) ρ ta)
      (.compute (fields.map Frame.applyArg ++ π) ρ ta') := by
  rcases hrel with ⟨rfl, rfl⟩ | ⟨k, tb, hfc, rfl, rfl⟩
  · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
  · have hlen : fields.length = k := hfields k hfc
    have hL : Reaches
        (.compute (fields.map Frame.applyArg ++ .force :: π) ρ (lamsT k (.Delay tb)))
        (.compute π (extendAll ρ fields) tb) := by
      refine reaches_trans (s₂ := .compute (.force :: π) (extendAll ρ fields) (.Delay tb))
        ?_ (reaches_of_steps 2 rfl)
      rw [← hlen]
      exact reaches_telescope fields (.force :: π) ρ (.Delay tb)
    have hR : Reaches
        (.compute (fields.map Frame.applyArg ++ π) ρ (lamsT k tb))
        (.compute π (extendAll ρ fields) tb) := by
      rw [← hlen]
      exact reaches_telescope fields π ρ tb
    exact obsRefines_of_reaches hL hR (obsRefines_refl _)

theorem forceCaseRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (forceCaseRewrite Γ e) := by
  cases e with
  | Force body =>
    cases body with
    | Case scrut alts =>
      by_cases hne : alts.isEmpty = true
      · simp only [forceCaseRewrite, hne, Bool.true_or, ↓reduceIte]
        exact FactRel.refl _ _ _ _
      · by_cases hany : alts.any (· != .Error) = true
        · obtain heq | ⟨alts', hu, heq⟩ :=
            forceCaseRewrite_cases Γ scrut alts (Bool.eq_false_iff.mpr hne) hany
          · rw [heq]; exact FactRel.refl _ _ _ _
          rw [heq]
          intro env t hG hd hfresh hk hsc hlow
          simp only [freshIn, Bool.and_eq_true] at hfresh
          obtain ⟨hfs, hfalts⟩ := hfresh
          obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_force_some hlow
          obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htc
          obtain ⟨talts', htalts', htlen, hrel⟩ := unwrapForcedAlts_lower hu htalts
          refine ⟨.Case ts talts', by rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
          intro ρ π henv hlen hπ hF
          refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
          refine obsRefines_of_continuation ?_
          intro w hw
          have dispatch_match : ∀ (tag : Nat) (fields : List CekValue),
              (∀ k, fieldCountOf (classifyForceScrutinee Γ scrut) tag = some k → fields.length = k) →
              ObsRefines
                (match talts[tag]? with
                  | some alt => .compute (fields.map Frame.applyArg ++ .force :: π) ρ alt
                  | none => .error)
                (match talts'[tag]? with
                  | some alt => .compute (fields.map Frame.applyArg ++ π) ρ alt
                  | none => .error) := by
            intro tag fields hflen
            cases h1 : talts[tag]? with
            | none =>
              have h2 : talts'[tag]? = none := by
                rw [List.getElem?_eq_none_iff] at h1 ⊢; omega
              rw [h2]; exact obsRefines_refl _
            | some ta =>
              obtain ⟨ta', h2⟩ : ∃ ta', talts'[tag]? = some ta' := by
                cases h : talts'[tag]? with
                | some x => exact ⟨x, rfl⟩
                | none =>
                  rw [List.getElem?_eq_none_iff] at h
                  have := (List.getElem?_eq_some_iff.mp h1).1; omega
              rw [h2]
              have hta := hrel tag ta ta' h1 h2
              rw [Nat.zero_add] at hta
              exact forceCase_alt_refines hta hflen
          cases hkind : classifyForceScrutinee Γ scrut with
          | unit =>
            have hku := classifyForceScrutinee_unit hkind
            have hwu : UnitValue w := knownUnit_sound PF_produces 64 Γ scrut hku hF hd hts hw
            rw [UnitValue] at hwu; subst hwu
            apply obsRefines_of_step
            simp only [step, constToTagAndFields, htlen]
            split
            · exact obsRefines_refl _
            · refine dispatch_match 0 [] fun k hfc => ?_
              rw [hkind] at hfc; simp [fieldCountOf] at hfc; subst hfc; rfl
          | list =>
            have hkl := classifyForceScrutinee_list hkind
            have hwl := Moist.Verified.ShapeFacts.ByteListAlgebra.knownList_sound
              PF_hP 64 Γ scrut hkl hF hd hfs hts hw
            cases w with
            | VCon c =>
              cases c with
              | ConstList ty xs =>
                cases xs with
                | nil =>
                  apply obsRefines_of_step
                  simp only [step, constToTagAndFields, htlen]
                  split
                  · exact obsRefines_refl _
                  · refine dispatch_match 1 [] fun k hfc => ?_
                    rw [hkind] at hfc; simp [fieldCountOf] at hfc; subst hfc; rfl
                | cons hd_c tl_c =>
                  apply obsRefines_of_step
                  simp only [step, constToTagAndFields, htlen]
                  split
                  · exact obsRefines_refl _
                  · refine dispatch_match 0 [.VCon hd_c, .VCon (.ConstList ty tl_c)] fun k hfc => ?_
                    rw [hkind] at hfc; simp [fieldCountOf] at hfc; subst hfc; rfl
              | _ => simp [ListValue] at hwl
            | VConstr _ _ | VLam _ _ | VDelay _ _ | VBuiltin _ _ _ =>
              simp [ListValue] at hwl
          | pair =>
            have hkp := classifyForceScrutinee_pair hkind
            obtain ⟨i, fs, rfl⟩ := constructorPair_sound PF_produces 64 Γ scrut hkp hF hd hts hw
            apply obsRefines_of_step
            simp only [step, constToTagAndFields, htlen]
            split
            · exact obsRefines_refl _
            · refine dispatch_match 0 [.VCon (.Integer i), .VCon (.dataList fs)] fun k hfc => ?_
              rw [hkind] at hfc; simp [fieldCountOf] at hfc; subst hfc; rfl
          | shape sh =>
            have hsh_eq := classifyForceScrutinee_shape hkind
            have hshape := shapeOf_sound PF_hP PF_push recordFuel recordDepth Γ scrut hF hd hfs hts hw
            rw [← hsh_eq] at hshape
            obtain ⟨alt0, halt0_mem, halt0_ne⟩ := List.any_eq_true.mp hany
            obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.mem_iff_getElem.mp halt0_mem
            have hu' : unwrapForcedAlts (.shape sh) 0 alts = some alts' := by
              rw [hkind] at hu; exact hu
            obtain ⟨alt0', halt0'⟩ := unwrapForcedAlts_getElem? hu' j0 alt0
              (by simp [List.getElem?_eq_getElem hj0_lt, hj0_eq])
            have hj0_fc : ∃ k0, fieldCountOf (.shape sh) j0 = some k0 := by
              unfold unwrapForcedAlt at halt0'
              have hne_err : (alt0 == .Error) = false := by
                cases h : (alt0 == .Error)
                · rfl
                · exfalso; simp [bne, h] at halt0_ne
              simp only [hne_err, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at halt0'
              cases hf : fieldCountOf (.shape sh) j0 with
              | none => rw [hf] at halt0'; cases halt0'
              | some k0 => exact ⟨k0, rfl⟩
            obtain ⟨k0, hk0⟩ := hj0_fc
            cases hw' : w with
            | VConstr tag fields =>
              subst hw'
              apply obsRefines_of_step
              simp only [step]
              refine dispatch_match tag fields fun k hfc => ?_
              rw [hkind] at hfc
              simp only [fieldCountOf] at hfc
              cases hat : sh.atTag tag with
              | unknown => rw [hat] at hfc; cases hfc
              | unreachable => rw [hat] at hfc; cases hfc
              | fields shapes =>
                rw [hat] at hfc; cases hfc
                rcases atTag_constr sh hshape with hu' | ⟨shapes', hs', hfh⟩
                · rw [hu'] at hat; cases hat
                · rw [hs'] at hat; cases hat
                  exact (fieldsHold_length hfh).symm
            | VCon _ | VLam _ _ | VDelay _ _ | VBuiltin _ _ _ =>
              exfalso
              have hnot : ∀ tag vs, w ≠ .VConstr tag vs := by
                intro tag vs hcon; rw [hw'] at hcon; cases hcon
              have hunk := atTag_other sh hshape hnot j0
              simp only [fieldCountOf, hunk] at hk0
              cases hk0
        · simp only [forceCaseRewrite, Bool.eq_false_iff.mpr hany, Bool.not_false, Bool.or_true,
            ↓reduceIte]
          exact FactRel.refl _ _ _ _
    | _ => exact FactRel.refl _ _ _ _
  | _ => exact FactRel.refl _ _ _ _

/-! ## Walk freshness and `FactRel` soundness -/

omit sv in
private theorem caseAppSinkBinds_fresh_aux (body : Expr)
    (hb : ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
      freshIn env' body = true → freshIn env' (caseAppSinkWalk Γ' body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
        freshIn env' b.2.1 = true → freshIn env' (caseAppSinkWalk Γ' b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (caseAppSinkBinds Γ bindings).1
          (caseAppSinkWalk (caseAppSinkBinds Γ bindings).2 body)) = true
  | [], _, Γ, env, h => by
    rw [caseAppSinkBinds.eq_1]
    rw [freshIn_let_nil] at h ⊢
    exact hb Γ env h
  | (binder, rhs, erased) :: rest, hr, Γ, env, h => by
    rw [caseAppSinkBinds.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hfr, hxb⟩, hrest⟩ := h
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxb⟩,
      caseAppSinkBinds_fresh_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, caseAppSinkWalk Γ rhs) :: envCleared binder Γ) (binder :: env) hrest⟩

omit sv in
private theorem freshIn_lambdas_with {binders : List VarId} {body body' : Expr} {env : List VarId}
    (h : freshIn env (lambdas binders body) = true)
    (hb : freshIn (binders.reverse ++ env) body' = true) :
    freshIn env (lambdas binders body') = true :=
  (freshIn_lambdas binders body' env).mpr ⟨((freshIn_lambdas binders body env).mp h).1, hb⟩

set_option linter.unusedVariables false in
omit sv in
mutual
  theorem caseAppSinkWalk_fresh :
      ∀ (expr : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env expr = true → freshIn env (caseAppSinkWalk Γ expr) = true
    | .Var _, _, _, h => by rw [caseAppSinkWalk.eq_1]; exact h
    | .Lit _, _, _, h => by rw [caseAppSinkWalk.eq_2]; exact h
    | .Builtin _, _, _, h => by rw [caseAppSinkWalk.eq_3]; exact h
    | .Error, _, _, h => by rw [caseAppSinkWalk.eq_4]; exact h
    | .Lam binder body, Γ, env, h => by
      rw [caseAppSinkWalk.eq_5]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, caseAppSinkWalk_fresh body (envCleared binder Γ) (binder :: env) h.2⟩
    | .Fix binder body, Γ, env, h => by
      rw [caseAppSinkWalk.eq_6]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, caseAppSinkWalk_fresh body (envCleared binder Γ) (binder :: env) h.2⟩
    | .App f a, Γ, env, h => by
      rw [caseAppSinkWalk.eq_7]
      apply appCaseRewrite_fresh Γ
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨caseAppSinkWalk_fresh f Γ env h.1, caseAppSinkWalk_fresh a Γ env h.2⟩
    | .Force body, Γ, env, h => by
      rw [caseAppSinkWalk.eq_8]
      apply forceCaseRewrite_fresh Γ
      simp only [freshIn] at h ⊢
      exact caseAppSinkWalk_fresh body Γ env h
    | .Delay body, Γ, env, h => by
      rw [caseAppSinkWalk.eq_9]
      simp only [freshIn] at h ⊢
      exact caseAppSinkWalk_fresh body Γ env h
    | .Constr tag fields, Γ, env, h => by
      rw [caseAppSinkWalk.eq_10]
      simp only [freshIn] at h ⊢
      rw [freshInList_iff] at h ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact caseAppSinkWalk_fresh c Γ env (h c hc)
    | .Let bindings body, Γ, env, h => by
      rw [caseAppSinkWalk.eq_11]
      exact caseAppSinkBinds_fresh_aux body
        (fun Γ' env' hf' => caseAppSinkWalk_fresh body Γ' env' hf')
        bindings (fun b hb Γ' env' hf' => caseAppSinkWalk_fresh b.2.1 Γ' env' hf')
        Γ env h
    | .Case scrutinee alternatives, Γ, env, h => by
      rw [caseAppSinkWalk.eq_12]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨caseAppSinkWalk_fresh scrutinee Γ env h.1,
        caseAppSinkAlts_fresh alternatives Γ scrutinee (shapeOf recordFuel recordDepth Γ scrutinee) 0 env h.2⟩
  termination_by expr => (exprSize expr, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.left; have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem caseAppSinkAlts_fresh :
      ∀ (alternatives : List Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape) (tag : Nat) (env : List VarId),
        freshInList env alternatives = true →
        freshInList env (caseAppSinkAlts Γ scrutinee shape tag alternatives) = true
    | [], _, _, _, _, _, _ => by rw [caseAppSinkAlts.eq_1]; simp [freshInList]
    | alt :: rest, Γ, scrutinee, shape, tag, env, h => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [caseAppSinkAlts.eq_2]
      simp only [freshInList, Bool.and_eq_true] at h ⊢
      exact ⟨caseAppSinkAlt_fresh alt Γ scrutinee shape tag env h.1,
        caseAppSinkAlts_fresh rest Γ scrutinee shape (tag + 1) env h.2⟩
  termination_by alternatives => (exprSizeList alternatives, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem caseAppSinkAlt_fresh :
      ∀ (alternative : Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape) (tag : Nat) (env : List VarId),
        freshIn env alternative = true →
        freshIn env (caseAppSinkAlt Γ scrutinee shape tag alternative) = true
    | alternative, Γ, scrutinee, shape, tag, env, h => by
      rw [caseAppSinkAlt.eq_1]
      cases hat : shape.atTag tag with
      | unknown => exact caseAppSinkWalk_fresh alternative Γ env h
      | unreachable => exact caseAppSinkWalk_fresh alternative Γ env h
      | fields shapes =>
        dsimp only
        cases hstrip : stripLams shapes.length alternative with
        | none => exact caseAppSinkWalk_fresh alternative Γ env h
        | some pr =>
          rcases pr with ⟨binders, body⟩
          dsimp only
          split
          · have ⟨heq_alt, _⟩ := stripLams_spec _ _ _ _ hstrip
            have halts : freshIn env (lambdas binders body) = true := heq_alt ▸ h
            exact freshIn_lambdas_with halts
              (caseAppSinkWalk_fresh body _ _ ((freshIn_lambdas binders body env).mp halts).2)
          · exact caseAppSinkWalk_fresh alternative Γ env h
  termination_by alternative => (exprSize alternative, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left
         have := (stripLams_size _ _ _ _ hstrip).2
         omega)
      | exact Prod.Lex.right _ (by omega)
end

private theorem caseAppSinkBinds_factRel_aux (body : Expr)
    (hb : ∀ Γ' : List (VarId × Expr), FactRel (fun _ => True) PF Γ' body (caseAppSinkWalk Γ' body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ' : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ' b.2.1 (caseAppSinkWalk Γ' b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (caseAppSinkBinds Γ bindings).1
            (caseAppSinkWalk (caseAppSinkBinds Γ bindings).2 body))
  | [], _, Γ => by
    rw [caseAppSinkBinds.eq_1]
    exact ((hb Γ).congr_left
      (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (binder, rhs, erased) :: rest, hr, Γ => by
    rw [caseAppSinkBinds.eq_2]
    simp only []
    have ih := factRel_cons_envCleared
      (caseAppSinkBinds_factRel_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, caseAppSinkWalk Γ rhs) :: envCleared binder Γ))
    have hkeep := FactRel.let_single (er := erased) (caseAppSinkWalk Γ rhs) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, caseAppSinkWalk_fresh rhs Γ env hfr⟩)
    exact (hkeep.congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

set_option linter.unusedVariables false in
mutual
  theorem caseAppSinkWalk_factRel :
      ∀ (expr : Expr) (Γ : List (VarId × Expr)),
        FactRel (fun _ => True) PF Γ expr (caseAppSinkWalk Γ expr)
    | .Var _, _ => by rw [caseAppSinkWalk.eq_1]; exact FactRel.refl _ _ _ _
    | .Lit _, _ => by rw [caseAppSinkWalk.eq_2]; exact FactRel.refl _ _ _ _
    | .Builtin _, _ => by rw [caseAppSinkWalk.eq_3]; exact FactRel.refl _ _ _ _
    | .Error, _ => by rw [caseAppSinkWalk.eq_4]; exact FactRel.refl _ _ _ _
    | .Lam binder body, Γ => by
      rw [caseAppSinkWalk.eq_5]
      exact (factRel_filter_env (caseAppSinkWalk_factRel body (envCleared binder Γ))).lam trivial
    | .Fix binder body, Γ => by
      rw [caseAppSinkWalk.eq_6]
      cases body with
      | Lam x inner =>
        rw [caseAppSinkWalk.eq_5]
        have hinner := factRel_filter_env (factRel_filter_env
          (caseAppSinkWalk_factRel inner (envCleared x (envCleared binder Γ))))
        exact hinner.fix_lam trivial trivial (fun _ _ => trivial)
      | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        intro env t _ _ _ _ _ hlow
        rw [MIR.lowerTotalExpr_fix_nonlam_none env binder _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ => by
      rw [caseAppSinkWalk.eq_7]
      refine ((caseAppSinkWalk_factRel f Γ).app (caseAppSinkWalk_factRel a Γ)).trans
        (appCaseRewrite_factRel Γ _) ?_
      intro env _ hf
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨caseAppSinkWalk_fresh f Γ env hf.1, caseAppSinkWalk_fresh a Γ env hf.2⟩
    | .Force body, Γ => by
      rw [caseAppSinkWalk.eq_8]
      refine (caseAppSinkWalk_factRel body Γ).force.trans (forceCaseRewrite_factRel Γ _) ?_
      intro env _ hf
      simp only [freshIn] at hf ⊢
      exact caseAppSinkWalk_fresh body Γ env hf
    | .Delay body, Γ => by
      rw [caseAppSinkWalk.eq_9]
      exact (caseAppSinkWalk_factRel body Γ).delay
    | .Constr tag fields, Γ => by
      rw [caseAppSinkWalk.eq_10]
      exact FactRel.constr (listRel_attach_map fields _ fun c _ => caseAppSinkWalk_factRel c Γ)
    | .Let bindings body, Γ => by
      rw [caseAppSinkWalk.eq_11]
      exact caseAppSinkBinds_factRel_aux body (fun Γ' => caseAppSinkWalk_factRel body Γ')
        bindings (fun b _ Γ' => caseAppSinkWalk_factRel b.2.1 Γ') Γ
    | .Case scrutinee alternatives, Γ => by
      rw [caseAppSinkWalk.eq_12]
      have hs := caseAppSinkWalk_factRel scrutinee Γ
      have halts := caseAppSinkAlts_rel alternatives Γ scrutinee
        (shapeOf recordFuel recordDepth Γ scrutinee) rfl 0
      exact FactRel.case_alternatives PF_hP PF_push hs halts
  termination_by expr => (exprSize expr, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.left; have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem caseAppSinkAlts_rel :
      ∀ (alternatives : List Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape), shape = shapeOf recordFuel recordDepth Γ scrutinee → ∀ (tag : Nat),
        AltsRel (fun _ => True) PF Γ scrutinee tag alternatives
          (caseAppSinkAlts Γ scrutinee shape tag alternatives)
    | [], _, _, _, _, _ => by rw [caseAppSinkAlts.eq_1]; trivial
    | alt :: rest, Γ, scrutinee, shape, hshape, tag => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [caseAppSinkAlts.eq_2]
      exact ⟨caseAppSinkAlt_rel alt Γ scrutinee shape hshape tag,
        caseAppSinkAlts_rel rest Γ scrutinee shape hshape (tag + 1)⟩
  termination_by alternatives => (exprSizeList alternatives, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem caseAppSinkAlt_rel :
      ∀ (alternative : Expr) (Γ : List (VarId × Expr)) (scrutinee : Expr)
        (shape : Shape), shape = shapeOf recordFuel recordDepth Γ scrutinee → ∀ (tag : Nat),
        AltRel (fun _ => True) PF Γ scrutinee tag alternative
          (caseAppSinkAlt Γ scrutinee shape tag alternative)
    | alternative, Γ, scrutinee, shape, hshape, tag => by
      rw [caseAppSinkAlt.eq_1]
      cases hat : shape.atTag tag with
      | unknown => exact .inl (caseAppSinkWalk_factRel alternative Γ)
      | unreachable => exact .inl (caseAppSinkWalk_factRel alternative Γ)
      | fields shapes =>
        dsimp only
        cases hstrip : stripLams shapes.length alternative with
        | none => exact .inl (caseAppSinkWalk_factRel alternative Γ)
        | some pr =>
          rcases pr with ⟨binders, body⟩
          dsimp only
          split
          · right
            have ⟨heq_alt, hblen⟩ := stripLams_spec _ _ _ _ hstrip
            exact ⟨shapes, binders, body, caseAppSinkWalk (alternativeFacts scrutinee tag binders ++ Γ) body,
              hshape ▸ hat, hblen, heq_alt, rfl, fun _ _ => trivial, caseAppSinkWalk_factRel body _⟩
          · exact .inl (caseAppSinkWalk_factRel alternative Γ)
  termination_by alternative => (exprSize alternative, 1)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left
         have := (stripLams_size _ _ _ _ hstrip).2
         omega)
      | exact Prod.Lex.right _ (by omega)
end

end Soundness

end Moist.Verified.ShapeFacts.CaseAppSink

namespace Moist.Verified.CaseAppSink

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts Moist.Verified.ShapeFacts.CaseAppSink
open Moist.Verified.MIR

/-- **Pass W2-M14 (`sinkCaseApps`) refines its input under every `SemVariant`.** -/
theorem sinkCaseApps_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (sinkCaseApps e) := by
  unfold sinkCaseApps
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (caseAppSinkWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.CaseAppSink
