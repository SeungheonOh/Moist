import Lean
import Moist.MIR.Optimize.Advanced.DelayForceDeep
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.BitwiseArrayValueSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Deep Delay / Force & Impure-Safe Unit Elimination (`simplifyDelayForceDeep`)

Proves `Moist.Verified.DelayForceDeep.simplifyDelayForceDeep_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyDelayForceDeep e)`
for every `SemVariant` (`C` and `E`):

1. `FactRel` soundness for all 5 rules:
   - Rule 1 (`delayForce_ite_factRel`): unforced delayed `IfThenElse` ⟶ `Case c [.Delay f, .Delay t]`.
   - Rule 2 (`delayForce_chooseList_factRel`): unforced delayed `ChooseList`
     ⟶ `Case (NullList xs) [.Delay ne, .Delay e]`.
   - Rule 3 (`delayForce_chooseUnit_factRel`): impure-safe `ChooseUnit`
     ⟶ `retainEvalTraceFree base Γ u body`.
   - Rule 4 (`delayForce_forceChooseUnit_factRel`): `Force (ChooseUnit u (.Delay body))`
     ⟶ `retainEvalTraceFree base Γ u body`.
   - Rule 5 (`delayForce_forceCaseUnit_factRel`): `Force (Case u [.Delay body])`
     ⟶ `retainEvalTraceFree base Γ u body`.
2. Freshness preservation (`delayForceDeepWalk_fresh`), `delayForceDeepWalk_factRel`,
   and top-level `simplifyDelayForceDeep_refines`.
-/

namespace Moist.Verified.ShapeFacts.DelayForceDeep

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.DelayForceDeep
open Moist.MIR.Advanced (resolveHead knownBoolean exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (retainEvalTraceFree)
open Moist.MIR.Advanced.BitwiseArrayValue (knownUnit)

local notation "knownList" => Moist.MIR.Advanced.ByteListAlgebra.knownList
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (retainEvalTraceFree_fresh ret_builtin_final ret_builtin_partial_arg)

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem beq_force_ifThenElse {x : Expr}
    (h : (x == Expr.Force (.Builtin .IfThenElse)) = true) :
    x = .Force (.Builtin .IfThenElse) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.IfThenElse) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_force_force_chooseList {x : Expr}
    (h : (x == Expr.Force (.Force (.Builtin .ChooseList))) = true) :
    x = .Force (.Force (.Builtin .ChooseList)) := by
  cases x with
  | Force e1 =>
    cases e1 with
    | Force e2 =>
      cases e2 with
      | Builtin b =>
        have : (b == BuiltinFun.ChooseList) = true := h
        cases b <;> first | rfl | cases this
      | _ => cases h
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_force_chooseUnit {x : Expr}
    (h : (x == Expr.Force (.Builtin .ChooseUnit)) = true) :
    x = .Force (.Builtin .ChooseUnit) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.ChooseUnit) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

/-! ## Rule 1: Unforced delayed `IfThenElse` -/

theorem delayForce_ite_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel c t f : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (hknown : knownBoolean 64 Γ c = true) :
    FactRel G PF Γ
      (.App (.App (.App sel c) (.Delay t)) (.Delay f))
      (.Case c [.Delay f, .Delay t]) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc : freshIn env c = true := hfresh.1.1.2
  obtain ⟨t1, tf_del, ht1, htf_del, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, tt_del, ht2, htt_del, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tc, htsel, htc, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨tt, htt, rfl⟩ := lowerTotalExpr_delay_some htt_del
  obtain ⟨tf, htf, rfl⟩ := lowerTotalExpr_delay_some htf_del
  refine ⟨.Case tc [.Delay tf, .Delay tt], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, htc]
    simp [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, htt_del, htf_del]
  · intro ρ π henv hlen hπ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    refine obsRefines_of_reaches
      (s₁' := .compute (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
        .arg (.Delay tt) ρ :: .arg (.Delay tf) ρ :: π) ρ tc)
      (s₂' := .compute (.caseScrutinee [.Delay tf, .Delay tt] ρ :: π) ρ tc)
      ?_ (reaches_of_steps 1 rfl) ?_
    · refine reaches_trans (reaches_of_steps 3 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      exact reaches_of_steps 1 rfl
    · refine obsRefines_of_continuation ?_
      intro v hv
      obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ c hknown hF hd hfc htc hv
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg (.Delay tt) ρ :: .arg (.Delay tf) ρ :: π) (.VCon (.Bool b)))
          (.ret π (if b then .VDelay tt ρ else .VDelay tf ρ)) := by
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine ⟨1, ?_⟩
        cases b <;> rfl
      have htgt : Reaches
          (.ret (.caseScrutinee [.Delay tf, .Delay tt] ρ :: π) (.VCon (.Bool b)))
          (.ret π (if b then .VDelay tt ρ else .VDelay tf ρ)) := by
        cases b
        · exact ⟨2, rfl⟩
        · exact ⟨2, rfl⟩
      exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-! ## Rule 2: Unforced delayed `ChooseList` -/

theorem delayForce_chooseList_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel xs e ne : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (hlist : knownList 64 Γ xs = true) :
    FactRel G PF Γ
      (.App (.App (.App sel xs) (.Delay e)) (.Delay ne))
      (.Case (.App (.Force (.Builtin .NullList)) xs) [.Delay ne, .Delay e]) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfxs : freshIn env xs = true := hfresh.1.1.2
  obtain ⟨t1, tne_del, ht1, htne_del, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, te_del, ht2, hte_del, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, txs, htsel, htxs, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_delay_some hte_del
  obtain ⟨tne, htne, rfl⟩ := lowerTotalExpr_delay_some htne_del
  refine ⟨.Case (.Apply (.Force (.Builtin .NullList)) txs) [.Delay tne, .Delay te], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force,
      lowerTotalExpr_builtin, htxs]
    simp [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, hte_del, htne_del]
  · intro ρ π henv hlen hπ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    have hnull_halts : Halts ρ (.Force (.Builtin .NullList)) (.VBuiltin .NullList [] (.one .argV)) :=
      ⟨4, rfl⟩
    refine obsRefines_of_reaches
      (s₁' := .compute (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
        .arg (.Delay te) ρ :: .arg (.Delay tne) ρ :: π) ρ txs)
      (s₂' := .compute (.funV (.VBuiltin .NullList [] (.one .argV)) ::
        .caseScrutinee [.Delay tne, .Delay te] ρ :: π) ρ txs)
      ?_ ?_ ?_
    · refine reaches_trans (reaches_of_steps 3 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      exact reaches_of_steps 1 rfl
    · refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hnull_halts _) ?_
      exact reaches_of_steps 1 rfl
    · refine obsRefines_of_continuation ?_
      intro vxs hvxs
      have hkl := ByteListAlgebra.knownList_sound PF_hP 64 Γ xs hlist hF hd hfxs htxs hvxs
      cases vxs with
      | VCon c =>
        cases c with
        | ConstList ty l =>
          cases l with
          | nil =>
            have hsrc : Reaches
                (.ret (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Delay te) ρ :: .arg (.Delay tne) ρ :: π) (.VCon (.ConstList ty [])))
                (.ret π (.VDelay te ρ)) := by
              refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
              refine reaches_trans (reaches_of_steps 1 rfl) ?_
              refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
              refine reaches_trans (reaches_of_steps 1 rfl) ?_
              exact ⟨1, rfl⟩
            have htgt : Reaches
                (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) ::
                  .caseScrutinee [.Delay tne, .Delay te] ρ :: π) (.VCon (.ConstList ty [])))
                (.ret π (.VDelay te ρ)) := ⟨3, rfl⟩
            exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
          | cons hd_c tl_c =>
            have hsrc : Reaches
                (.ret (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Delay te) ρ :: .arg (.Delay tne) ρ :: π)
                  (.VCon (.ConstList ty (hd_c :: tl_c))))
                (.ret π (.VDelay tne ρ)) := by
              refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
              refine reaches_trans (reaches_of_steps 1 rfl) ?_
              refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
              refine reaches_trans (reaches_of_steps 1 rfl) ?_
              exact ⟨1, rfl⟩
            have htgt : Reaches
                (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) ::
                  .caseScrutinee [.Delay tne, .Delay te] ρ :: π)
                  (.VCon (.ConstList ty (hd_c :: tl_c))))
                (.ret π (.VDelay tne ρ)) := ⟨3, rfl⟩
            exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
        | _ => simp [ListValue] at hkl
      | _ => simp [ListValue] at hkl

/-! ## Rule 3: Impure-safe `ChooseUnit` -/

theorem delayForce_chooseUnit_factRel (base : Nat) {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel u body : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseUnit))
    (hunit : knownUnit 64 Γ u = true) :
    FactRel G PF Γ
      (.App (.App sel u) body)
      (retainEvalTraceFree base Γ u body) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfu : freshIn env u = true := hfresh.1.2
  obtain ⟨t1, tbody, ht1, htbody, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tsel, tu, htsel, htu, rfl⟩ := lowerTotalExpr_app_some ht1
  have hpre : ∀ (π : Stack) (ρ : CekEnv),
      FactsHold PF Γ env ρ →
      Reaches
        (.compute π ρ (.Apply (.Apply tsel tu) tbody))
        (.compute (.funV (.VBuiltin .ChooseUnit [] (.more .argV (.one .argV))) ::
          .arg tbody ρ :: π) ρ tu) := by
    intro π ρ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    exact reaches_of_steps 1 rfl
  have hbody_wrap : ∀ (π : Stack) (ρ : CekEnv),
      ObsRefines
        (.compute (.funV (.VBuiltin .ChooseUnit [.VCon .Unit] (.one .argV)) :: π) ρ tbody)
        (.compute π ρ tbody) := by
    intro π ρ
    refine obsRefines_of_continuation ?_
    intro vb _
    exact obsRefines_of_reaches ⟨1, rfl⟩ (reaches_refl _) (obsRefines_refl _)
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tbody, htbody, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF hd hfu hws htu
    have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
      PF_produces 64 Γ u hunit hF hd htu hvu
    subst hu_unit
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply tsel tu) tbody))
        (.compute (.funV (.VBuiltin .ChooseUnit [.VCon .Unit] (.one .argV)) :: π) ρ tbody) := by
      refine reaches_trans (hpre π ρ hF) ?_
      refine reaches_trans (halts_on_stack hvu _) ?_
      exact ret_builtin_partial_arg rfl rfl
    exact obsRefines_of_reaches hsrc (reaches_refl _) (hbody_wrap π ρ)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr u) (maxUidExpr body) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_body : (freeVars body).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htbody' : lowerTotalExpr (unused :: env) body =
        some (renameTerm (shiftRename 1) tbody) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused body hunused_body, htbody]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tbody)) tu, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htu, htbody']; rfl
    · intro ρ π henv hlen hπ hF
      have hclosedBody := MIR.lowerTotalExpr_closedAt htbody
      refine obsRefines_of_reaches (hpre π ρ hF) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vu hvu
      have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
        PF_produces 64 Γ u hunit hF hd htu hvu
      subst hu_unit
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .ChooseUnit [] (.more .argV (.one .argV))) ::
            .arg tbody ρ :: π) (.VCon .Unit))
          (.compute (.funV (.VBuiltin .ChooseUnit [.VCon .Unit] (.one .argV)) :: π) ρ tbody) :=
        ret_builtin_partial_arg rfl rfl
      have htgt : Reaches
          (.ret (.funV (.VLam (renameTerm (shiftRename 1) tbody) ρ) :: π) (.VCon .Unit))
          (.compute π (ρ.extend (.VCon .Unit)) (renameTerm (shiftRename 1) tbody)) :=
        ⟨1, rfl⟩
      refine obsRefines_of_reaches hsrc htgt ?_
      exact obsRefines_trans (hbody_wrap π ρ) (obsEq_shift (.VCon .Unit) henv hπ hclosedBody).1

/-! ## Rule 4: `Force (ChooseUnit u (Delay body))` -/

theorem delayForce_forceChooseUnit_factRel (base : Nat) {G : VarId → Prop}
    {Γ : List (VarId × Expr)} {sel u body : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseUnit))
    (hunit : knownUnit 64 Γ u = true) :
    FactRel G PF Γ
      (.Force (.App (.App sel u) (.Delay body)))
      (retainEvalTraceFree base Γ u body) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfu : freshIn env u = true := hfresh.1.2
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨t1, tb_del, ht1, htb_del, rfl⟩ := lowerTotalExpr_app_some htx
  obtain ⟨tsel, tu, htsel, htu, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_delay_some htb_del
  have hpre : ∀ (π : Stack) (ρ : CekEnv),
      FactsHold PF Γ env ρ →
      Reaches
        (.compute π ρ (.Force (.Apply (.Apply tsel tu) (.Delay tbody))))
        (.compute (.funV (.VBuiltin .ChooseUnit [] (.more .argV (.one .argV))) ::
          .arg (.Delay tbody) ρ :: .force :: π) ρ tu) := by
    intro π ρ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    exact reaches_of_steps 1 rfl
  have hafter : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.ret (.funV (.VBuiltin .ChooseUnit [] (.more .argV (.one .argV))) ::
          .arg (.Delay tbody) ρ :: .force :: π) (.VCon .Unit))
        (.compute π ρ tbody) := fun π ρ => ⟨5, rfl⟩
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tbody, htbody, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF hd hfu hws htu
    have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
      PF_produces 64 Γ u hunit hF hd htu hvu
    subst hu_unit
    have hsrc : Reaches
        (.compute π ρ (.Force (.Apply (.Apply tsel tu) (.Delay tbody))))
        (.compute π ρ tbody) :=
      reaches_trans (hpre π ρ hF) (reaches_trans (halts_on_stack hvu _) (hafter π ρ))
    exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr u) (maxUidExpr body) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_body : (freeVars body).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htbody' : lowerTotalExpr (unused :: env) body =
        some (renameTerm (shiftRename 1) tbody) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused body hunused_body, htbody]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tbody)) tu, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htu, htbody']; rfl
    · intro ρ π henv hlen hπ hF
      have hclosedBody := MIR.lowerTotalExpr_closedAt htbody
      refine obsRefines_of_reaches (hpre π ρ hF) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vu hvu
      have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
        PF_produces 64 Γ u hunit hF hd htu hvu
      subst hu_unit
      have htgt : Reaches
          (.ret (.funV (.VLam (renameTerm (shiftRename 1) tbody) ρ) :: π) (.VCon .Unit))
          (.compute π (ρ.extend (.VCon .Unit)) (renameTerm (shiftRename 1) tbody)) :=
        ⟨1, rfl⟩
      exact obsRefines_of_reaches (hafter π ρ) htgt
        (obsEq_shift (.VCon .Unit) henv hπ hclosedBody).1

/-! ## Rule 5: `Force (Case u [.Delay body])` -/

theorem delayForce_forceCaseUnit_factRel (base : Nat) {G : VarId → Prop}
    {Γ : List (VarId × Expr)} {u body : Expr}
    (hunit : knownUnit 64 Γ u = true) :
    FactRel G PF Γ
      (.Force (.Case u [.Delay body]))
      (retainEvalTraceFree base Γ u body) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfu : freshIn env u = true := hfresh.1
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tu, talts, htu, htalts, rfl⟩ := lowerTotalExpr_case_some htx
  rw [MIR.lowerTotalExprList_cons, MIR.lowerTotalExpr_delay, MIR.lowerTotalExprList_nil] at htalts
  cases hbo : lowerTotalExpr env body with
  | none => rw [hbo] at htalts; cases htalts
  | some tbody =>
    rw [hbo] at htalts
    cases htalts
    have hafter : ∀ (π : Stack) (ρ : CekEnv),
        Reaches
          (.ret (.caseScrutinee [.Delay tbody] ρ :: .force :: π) (.VCon .Unit))
          (.compute π ρ tbody) := fun π ρ =>
      ⟨3, by simp [steps, step, constToTagAndFields]⟩
    unfold retainEvalTraceFree
    split
    · rename_i htotal
      simp only [Bool.and_eq_true] at htotal
      refine ⟨tbody, hbo, ?_⟩
      intro ρ π henv hlen hπ hF
      have hws := wellSized_of_wellFormed henv
      obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF hd hfu hws htu
      have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
        PF_produces 64 Γ u hunit hF hd htu hvu
      subst hu_unit
      have hsrc : Reaches
          (.compute π ρ (.Force (.Case tu [.Delay tbody])))
          (.compute π ρ tbody) :=
        reaches_trans (reaches_of_steps 2 rfl)
          (reaches_trans (halts_on_stack hvu _) (hafter π ρ))
      exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)
    · let unused : VarId := {
        uid := max base (max (maxUidExpr u) (maxUidExpr body) + 1)
        origin := .gen
        hint := "evaluated" }
      have hunused_body : (freeVars body).contains unused = false := by
        apply maxUidExpr_fresh; simp [unused]; omega
      have htbody' : lowerTotalExpr (unused :: env) body =
          some (renameTerm (shiftRename 1) tbody) := by
        rw [MIR.lowerTotalExpr_prepend_unused env unused body hunused_body, hbo]; rfl
      refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tbody)) tu, ?_, ?_⟩
      · rw [lowerTotalExpr_let_single, htu, htbody']; rfl
      · intro ρ π henv hlen hπ hF
        have hclosedBody := MIR.lowerTotalExpr_closedAt hbo
        refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 3 rfl) ?_
        refine obsRefines_of_continuation ?_
        intro vu hvu
        have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
          PF_produces 64 Γ u hunit hF hd htu hvu
        subst hu_unit
        have htgt : Reaches
            (.ret (.funV (.VLam (renameTerm (shiftRename 1) tbody) ρ) :: π) (.VCon .Unit))
            (.compute π (ρ.extend (.VCon .Unit)) (renameTerm (shiftRename 1) tbody)) :=
          ⟨1, rfl⟩
        exact obsRefines_of_reaches (hafter π ρ) htgt
          (obsEq_shift (.VCon .Unit) henv hπ hclosedBody).1

/-! ## Local rewrite `FactRel` & freshness -/

omit sv in
theorem iteDelayRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (iteDelayRewrite Γ x) = true := by
  unfold iteDelayRewrite
  split
  · split
    · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hx ⊢
      exact ⟨hx.1.1.2, hx.2, hx.1.2⟩
    · exact hx
  · exact hx

omit sv in
theorem chooseListDelayRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (chooseListDelayRewrite Γ x) = true := by
  unfold chooseListDelayRewrite
  split
  · split
    · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hx ⊢
      exact ⟨⟨trivial, hx.1.1.2⟩, hx.2, hx.1.2⟩
    · exact hx
  · exact hx

theorem chooseUnitImpureRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (chooseUnitImpureRewrite base Γ x) = true := by
  unfold chooseUnitImpureRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1.2 hx.2
    · exact hx
  · exact hx

theorem delayForceAppRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (delayForceAppRewrite base Γ x) = true :=
  chooseUnitImpureRewrite_fresh hG (chooseListDelayRewrite_fresh (iteDelayRewrite_fresh hx))

theorem delayForceRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (delayForceRewrite base Γ x) = true := by
  unfold delayForceRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1.2 hx.2
    · exact hx
  · split
    · simp only [freshIn, freshInList, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1 hx.2.1
    · exact hx
  · exact hx

theorem iteDelayRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (iteDelayRewrite Γ e) := by
  unfold iteDelayRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact delayForce_ite_factRel (beq_force_ifThenElse hcond.1) hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem chooseListDelayRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (chooseListDelayRewrite Γ e) := by
  unfold chooseListDelayRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact delayForce_chooseList_factRel (beq_force_force_chooseList hcond.1) hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem chooseUnitImpureRewrite_factRel (base : Nat) {G : VarId → Prop}
    (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (chooseUnitImpureRewrite base Γ e) := by
  unfold chooseUnitImpureRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact delayForce_chooseUnit_factRel base (beq_force_chooseUnit hcond.1) hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem delayForceAppRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel (GenSafe base) PF Γ e (delayForceAppRewrite base Γ e) := by
  unfold delayForceAppRewrite
  exact ((iteDelayRewrite_factRel Γ e).trans
    (chooseListDelayRewrite_factRel Γ _) (fun _ _ hf => iteDelayRewrite_fresh hf)).trans
    (chooseUnitImpureRewrite_factRel base Γ _)
    (fun _ _ hf => chooseListDelayRewrite_fresh (iteDelayRewrite_fresh hf))

theorem delayForceRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel (GenSafe base) PF Γ e (delayForceRewrite base Γ e) := by
  unfold delayForceRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact delayForce_forceChooseUnit_factRel base (beq_force_chooseUnit hcond.1) hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hunit
      exact delayForce_forceCaseUnit_factRel base hunit
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Walk freshness preservation -/

omit sv in
theorem delayForceDeepBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (delayForceDeepWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (delayForceDeepWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (delayForceDeepBindings base Γ bindings).1
          (delayForceDeepWalk base (delayForceDeepBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [delayForceDeepBindings]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [delayForceDeepBindings]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      delayForceDeepBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, delayForceDeepWalk base Γ r) :: envCleared x Γ)
        (x :: env) (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩
termination_by bindings => exprSizeBinds bindings + 1
decreasing_by
  all_goals first
    | (simp only [exprSizeBinds]; omega)
    | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)

theorem delayForceDeepWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      (∀ y ∈ env, GenSafe base y) → maxUidExpr e < base →
      freshIn env e = true → freshIn env (delayForceDeepWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    have hbinds := delayForceDeepBindings_fresh base body
      (fun Γ' env' hG' hf' => delayForceDeepWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => delayForceDeepWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, delayForceDeepWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, delayForceDeepWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    apply delayForceAppRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨delayForceDeepWalk_fresh base f Γ env hG (by omega) hf.1,
      delayForceDeepWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    have hmax_b : maxUidExpr b < base := by simp only [maxUidExpr] at hmax; omega
    have hf_b : freshIn env b = true := by simpa [freshIn] using hf
    cases b with
    | App fn bodyExpr =>
      cases fn with
      | App sel u =>
        rw [delayForceDeepWalk]
        simp only [maxUidExpr] at hmax
        simp only [freshIn, Bool.and_eq_true] at hf
        have hsel := delayForceDeepWalk_fresh base sel Γ env hG (by omega) hf.1.1
        have hu := delayForceDeepWalk_fresh base u Γ env hG (by omega) hf.1.2
        have hbody := delayForceDeepWalk_fresh base bodyExpr Γ env hG (by omega) hf.2
        have hfn' : freshIn env (delayForceAppRewrite base Γ
            (.App (delayForceDeepWalk base Γ sel) (delayForceDeepWalk base Γ u))) = true :=
          delayForceAppRewrite_fresh hG (by simp [freshIn, hsel, hu])
        split
        · rename_i sel'' u'' innerBody hfn_eq hbody_eq
          rw [hfn_eq] at hfn'
          rw [hbody_eq] at hbody
          simp only [freshIn, Bool.and_eq_true] at hfn' hbody
          split
          · exact retainEvalTraceFree_fresh hG hfn'.2 hbody
          · apply delayForceRewrite_fresh hG
            simp only [freshIn]
            apply delayForceAppRewrite_fresh hG
            rw [hfn_eq, hbody_eq]
            simp only [freshIn, Bool.and_eq_true]
            exact ⟨hfn', hbody⟩
        · apply delayForceRewrite_fresh hG
          simp only [freshIn]
          apply delayForceAppRewrite_fresh hG
          simp only [freshIn, Bool.and_eq_true]
          exact ⟨hfn', hbody⟩
      | _ =>
        rw [delayForceDeepWalk]
        · apply delayForceRewrite_fresh hG
          simp only [freshIn]
          exact delayForceDeepWalk_fresh base _ Γ env hG hmax_b hf_b
        · intro _ _ _ h; cases h
    | _ =>
      rw [delayForceDeepWalk]
      · apply delayForceRewrite_fresh hG
        simp only [freshIn]
        exact delayForceDeepWalk_fresh base _ Γ env hG hmax_b hf_b
      · intro _ _ _ h; cases h
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact delayForceDeepWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact delayForceDeepWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨delayForceDeepWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact delayForceDeepWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [delayForceDeepWalk]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [delayForceDeepWalk]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [delayForceDeepWalk]; exact hf
  | .Error, _, _, _, _, hf => by rw [delayForceDeepWalk]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `FactRel` soundness -/

theorem delayForceDeepBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (delayForceDeepWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (delayForceDeepWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (delayForceDeepWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (delayForceDeepWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (delayForceDeepBindings base Γ bindings).1
            (delayForceDeepWalk base (delayForceDeepBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [delayForceDeepBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [delayForceDeepBindings]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := delayForceDeepBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, delayForceDeepWalk base Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (delayForceDeepWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem delayForceDeepWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (delayForceDeepWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    have hbinds := delayForceDeepBindings_factRel base body
      (fun Γ' => delayForceDeepWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => delayForceDeepWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => delayForceDeepWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => delayForceDeepWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    intro env t hG hd hfresh hk hsc hlow
    rw [delayForceDeepWalk]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    simp only [maxUidExpr] at hmax
    exact (delayForceDeepWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
      env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ, hmax => by
    intro env t hG hd hfresh hk hsc hlow
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [delayForceDeepWalk]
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
      simp only [maxUidExpr] at hmax
      exact (delayForceDeepWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp)) env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    refine ((delayForceDeepWalk_factRel base f Γ (by omega)).app
      (delayForceDeepWalk_factRel base a Γ (by omega))).trans
      (delayForceAppRewrite_factRel base Γ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨delayForceDeepWalk_fresh base f Γ env hG (by omega) hf.1,
      delayForceDeepWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    have hmax_b : maxUidExpr b < base := by simp only [maxUidExpr] at hmax; omega
    cases b with
    | App fn bodyExpr =>
      cases fn with
      | App sel u =>
        rw [delayForceDeepWalk]
        simp only [maxUidExpr] at hmax
        have ih_sel := delayForceDeepWalk_factRel base sel Γ (by omega)
        have ih_u := delayForceDeepWalk_factRel base u Γ (by omega)
        have ih_body := delayForceDeepWalk_factRel base bodyExpr Γ (by omega)
        have ih_fn : FactRel (GenSafe base) PF Γ (.App sel u)
            (delayForceAppRewrite base Γ
              (.App (delayForceDeepWalk base Γ sel) (delayForceDeepWalk base Γ u))) := by
          refine (ih_sel.app ih_u).trans (delayForceAppRewrite_factRel base Γ _) ?_
          intro env hG hf
          simp only [freshIn, Bool.and_eq_true] at hf ⊢
          exact ⟨delayForceDeepWalk_fresh base sel Γ env hG (by omega) hf.1,
            delayForceDeepWalk_fresh base u Γ env hG (by omega) hf.2⟩
        have hfr_fn : ∀ env, (∀ y ∈ env, GenSafe base y) →
            freshIn env (.App sel u) = true →
            freshIn env (delayForceAppRewrite base Γ
              (.App (delayForceDeepWalk base Γ sel) (delayForceDeepWalk base Γ u))) = true := by
          intro env hG hf
          simp only [freshIn, Bool.and_eq_true] at hf
          exact delayForceAppRewrite_fresh hG (by
            simp only [freshIn, Bool.and_eq_true]
            exact ⟨delayForceDeepWalk_fresh base sel Γ env hG (by omega) hf.1,
              delayForceDeepWalk_fresh base u Γ env hG (by omega) hf.2⟩)
        have hfr_body : ∀ env, (∀ y ∈ env, GenSafe base y) →
            freshIn env bodyExpr = true →
            freshIn env (delayForceDeepWalk base Γ bodyExpr) = true :=
          fun env hG hf => delayForceDeepWalk_fresh base bodyExpr Γ env hG (by omega) hf
        have hwrap_force : FactRel (GenSafe base) PF Γ
            (.Force (.App (.App sel u) bodyExpr))
            (.Force (.App
              (delayForceAppRewrite base Γ
                (.App (delayForceDeepWalk base Γ sel) (delayForceDeepWalk base Γ u)))
              (delayForceDeepWalk base Γ bodyExpr))) :=
          (ih_fn.app ih_body).force
        have hfallback : FactRel (GenSafe base) PF Γ
            (.Force (.App (.App sel u) bodyExpr))
            (delayForceRewrite base Γ (.Force (delayForceAppRewrite base Γ
              (.App (delayForceAppRewrite base Γ
                (.App (delayForceDeepWalk base Γ sel) (delayForceDeepWalk base Γ u)))
                (delayForceDeepWalk base Γ bodyExpr))))) := by
          refine hwrap_force.trans ?_ (fun env hG hf => by
            have hfn_u : freshIn env (sel.App u) = true := by
              simp only [freshIn, Bool.and_eq_true] at hf ⊢; exact hf.1
            have hbe : freshIn env bodyExpr = true := by
              simp only [freshIn, Bool.and_eq_true] at hf; exact hf.2
            simp only [freshIn, Bool.and_eq_true]
            exact ⟨hfr_fn env hG hfn_u, hfr_body env hG hbe⟩)
          refine (delayForceAppRewrite_factRel base Γ _).force.trans
            (delayForceRewrite_factRel base Γ _) (fun env hG hf => by
              have hf' : freshIn env (.App (delayForceAppRewrite base Γ
                  (.App (delayForceDeepWalk base Γ sel) (delayForceDeepWalk base Γ u)))
                  (delayForceDeepWalk base Γ bodyExpr)) = true := by simpa [freshIn] using hf
              simp only [freshIn]
              exact delayForceAppRewrite_fresh hG hf')
        split
        · rename_i sel'' u'' innerBody hfn_eq hbody_eq
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            rw [hfn_eq, hbody_eq] at hwrap_force
            refine hwrap_force.trans
              (delayForce_forceChooseUnit_factRel base (beq_force_chooseUnit hcond.1) hcond.2) ?_
            intro env hG hf
            have hfn_u : freshIn env (sel.App u) = true := by
              simp only [freshIn, Bool.and_eq_true] at hf ⊢; exact hf.1
            have hbe : freshIn env bodyExpr = true := by
              simp only [freshIn, Bool.and_eq_true] at hf; exact hf.2
            have h1 := hfr_fn env hG hfn_u
            have h2 := hfr_body env hG hbe
            rw [hfn_eq] at h1
            rw [hbody_eq] at h2
            simp only [freshIn, Bool.and_eq_true] at h1 h2 ⊢
            exact ⟨h1, h2⟩
          · exact hfallback
        · exact hfallback
      | _ =>
        rw [delayForceDeepWalk]
        · refine (delayForceDeepWalk_factRel base _ Γ hmax_b).force.trans
            (delayForceRewrite_factRel base Γ _) ?_
          intro env hG hf
          simp only [freshIn]
          rw [freshIn] at hf
          exact delayForceDeepWalk_fresh base _ Γ env hG hmax_b hf
        · intro _ _ _ h; cases h
    | _ =>
      rw [delayForceDeepWalk]
      · refine (delayForceDeepWalk_factRel base _ Γ hmax_b).force.trans
          (delayForceRewrite_factRel base Γ _) ?_
        intro env hG hf
        simp only [freshIn]
        rw [freshIn] at hf
        exact delayForceDeepWalk_fresh base _ Γ env hG hmax_b hf
      · intro _ _ _ h; cases h
  | .Delay b, Γ, hmax => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    exact (delayForceDeepWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      delayForceDeepWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [delayForceDeepWalk]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (delayForceDeepWalk base Γ c) :=
      fun c hc => delayForceDeepWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (delayForceDeepWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [delayForceDeepWalk]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [delayForceDeepWalk]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [delayForceDeepWalk]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [delayForceDeepWalk]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.DelayForceDeep

namespace Moist.Verified.DelayForceDeep

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.DelayForceDeep

/-- W2-M33 (`simplifyDelayForceDeep`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyDelayForceDeep_refines (e : Expr) :
    MIRCtxRefines e (simplifyDelayForceDeep e) := by
  unfold simplifyDelayForceDeep
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (delayForceDeepWalk_factRel _ _ [] (by omega))
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.DelayForceDeep
