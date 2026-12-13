import Lean
import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra
import Moist.Verified.ByteListAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Equal-Arms & Length-Comparison Algebraic Simplifications (`simplifyEqualArms`)

Proves `Moist.Verified.EqualArmsAlgebra.simplifyEqualArms_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyEqualArms e)`
for every `SemVariant` (`C` and `E`):

1. Soundness of local scrutinee predicates (`knownUnit`, `resolveNullaryConstr`,
   `resolveNonNegIntLit`).
2. `FactRel` soundness for Rule 1 (`caseEqualArmsRewrite`: all-`.Error` and
   identical 0-field `Case` arms), Rule 2 (`builtinEqualArmsRewrite`: delayed/pure
   `IfThenElse`, delayed `ChooseList`, delayed `ChooseData`), and Rule 3
   (`listCmpAlgebraRewrite`: `DropList` fusion, `DropList _ []`,
   `LengthOfByteString`/`CountSetBits` non-negativity comparisons).
3. Freshness preservation (`equalArmsWalk_fresh`), `FactRel` for `equalArmsWalk`,
   and top-level `simplifyEqualArms_refines`.
-/

namespace Moist.Verified.ShapeFacts.EqualArmsAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.EqualArmsAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt knownBoolean knownInteger totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedByteString knownData)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (BoundedByteStringValue DataValue boundedByteString_sound knownData_sound
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

private theorem obsRefines_of_errors {s₁ s₂ : State}
    (h₁ : Reaches s₁ .error) (h₂ : Reaches s₂ .error) : ObsRefines s₁ s₂ :=
  obsRefines_of_reaches h₁ h₂ (obsRefines_refl .error)

omit sv in
private theorem lowerTotalExpr_forced1_unary {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Builtin b)) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Force (.Builtin b)) te := by
  obtain ⟨tf, te, htf, hte, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
private theorem lowerTotalExpr_forced1_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Force (.Builtin b)) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Force (.Builtin b)) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, ht₁, rfl⟩ := lowerTotalExpr_forced1_unary htf
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem lowerTotalExpr_unary_builtin {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Builtin b) te := by
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
theorem beq_error {x : Expr} (h : (x == Expr.Error) = true) : x = .Error := by
  cases x <;> first | rfl | cases h

omit sv in
theorem beq_ifThenElse {x : Expr} (h : (x == Expr.Force (.Builtin .IfThenElse)) = true) :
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
theorem beq_chooseList {x : Expr} (h : (x == Expr.Force (.Force (.Builtin .ChooseList))) = true) :
    x = .Force (.Force (.Builtin .ChooseList)) := by
  cases x with
  | Force e =>
    cases e with
    | Force e' =>
      cases e' with
      | Builtin b =>
        have : (b == BuiltinFun.ChooseList) = true := h
        cases b <;> first | rfl | cases this
      | _ => cases h
    | _ => cases h
  | _ => cases h

omit sv in
theorem beq_chooseData {x : Expr} (h : (x == Expr.Force (.Builtin .ChooseData)) = true) :
    x = .Force (.Builtin .ChooseData) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.ChooseData) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

/-! ## Soundness of `knownUnit`, `resolveNullaryConstr`, `resolveNonNegIntLit` -/

def UnitValue (v : CekValue) : Prop := v = .VCon .Unit

theorem knownUnit_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownUnit n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → UnitValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownUnit] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownUnit] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [knownUnit] at h
      rfl
    | Case s alts =>
      simp only [knownUnit, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result UnitValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hwu := ih Γ a (hall a ha) hfacts hd hlowa hw
      rw [UnitValue] at hwu
      subst hwu
      exact ⟨.Unit, rfl, rfl⟩
    | _ => simp [knownUnit] at h

theorem halts_constr_nil {ρ : CekEnv} {tag : Nat} {v : CekValue}
    (h : Halts ρ (.Constr tag []) v) : v = .VConstr tag [] := by
  have h1 := reaches_halt_of_step (by simp) h
  change Reaches (.ret [] (.VConstr tag [])) (.halt v) at h1
  have h2 := reaches_halt_of_step (by simp) h1
  obtain ⟨m, hm⟩ := h2
  simp only [step] at hm
  rw [Terminal.steps_fixed (.inr ⟨.VConstr tag [], rfl⟩)] at hm
  cases hm; rfl

theorem resolveNullaryConstr_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {tag : Nat} {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      resolveNullaryConstr n Γ e = some tag → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → v = .VConstr tag [] := by
  intro n
  induction n with
  | zero => intro Γ e tag env ρ t v h; simp [resolveNullaryConstr] at h
  | succ n ih =>
    intro Γ e tag env ρ t v h hfacts hd hlow hv
    cases e with
    | Constr tag' fields =>
      cases fields with
      | nil =>
        simp only [resolveNullaryConstr, Option.some.injEq] at h
        subst h
        rw [MIR.lowerTotalExpr_constr_of_list, MIR.lowerTotalExprList_nil] at hlow
        cases hlow
        exact halts_constr_nil hv
      | cons _ _ => simp [resolveNullaryConstr] at h
    | Var x =>
      simp only [resolveNullaryConstr] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf, Option.bind_none] at h; cases h
      | some entry =>
        rw [hf, Option.bind_some] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 h hfacts' hd' ht' hv'
    | _ => simp [resolveNullaryConstr] at h

theorem resolveNonNegIntLit_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : Int} {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      resolveNonNegIntLit n Γ e = some k → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → v = .VCon (.Integer k) ∧ 0 ≤ k := by
  intro n
  induction n with
  | zero => intro Γ e k env ρ t v h; simp [resolveNonNegIntLit] at h
  | succ n ih =>
    intro Γ e k env ρ t v h hfacts hd hlow hv
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c with
      | Integer k' =>
        simp only [resolveNonNegIntLit] at h
        split at h
        · rename_i hge; cases h; exact ⟨rfl, hge⟩
        · cases h
      | _ => simp [resolveNonNegIntLit] at h
    | Var x =>
      simp only [resolveNonNegIntLit] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf, Option.bind_none] at h; cases h
      | some entry =>
        rw [hf, Option.bind_some] at h
        obtain ⟨m, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 h hfacts' hd' ht' hv'
    | _ => simp [resolveNonNegIntLit] at h

/-! ## Rule 1: `caseEqualArmsRewrite` soundness -/

omit sv in
private theorem lowerTotalExprList_all_error (env : List VarId) :
    ∀ {rest : List Expr} {trest : List Term},
      rest.all (· == .Error) = true →
      MIR.lowerTotalExprList env rest = some trest →
      ∀ a' ∈ trest, a' = .Error
  | [], _, _, hlow, _, ha' => by
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow; cases ha'
  | a :: as, _, hall, hlow, a', ha' => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have ha_eq : a = .Error := beq_error hall.1
    subst ha_eq
    rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_error] at hlow
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.some.injEq] at hlow
    obtain ⟨trest', htrest', rfl⟩ := hlow
    rcases List.mem_cons.mp ha' with rfl | hmem
    · rfl
    · exact lowerTotalExprList_all_error env hall.2 htrest' a' hmem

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

theorem case_all_error_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {scrut : Expr} {rest : List Expr}
    (htotal : totalWithFacts 64 Γ scrut = true)
    (herr : rest.all (· == .Error) = true) :
    FactRel G PF Γ (.Case scrut (.Error :: rest)) .Error := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_error] at htalts
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.some.injEq] at htalts
  obtain ⟨trest, htrest, rfl⟩ := htalts
  have hall : ∀ a' ∈ (Term.Error :: trest), a' = .Error := by
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | hmem
    · rfl
    · exact lowerTotalExprList_all_error env herr htrest a' hmem
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ scrut htotal hF hd hfresh.1
    (wellSized_of_wellFormed henv) hts
  have hsrc : Reaches (.compute π ρ (.Case ts (.Error :: trest))) .error :=
    reaches_trans (reaches_of_steps 1 rfl)
      (reaches_trans (halts_on_stack hv _) (case_ret_all_error_reaches_error hall ρ π v))
  exact obsRefines_of_errors hsrc ⟨1, rfl⟩

private theorem lowerTotalExprList_all_alphaEq {env : List VarId} {first : Expr} {tf : Term}
    (hfirst : lowerTotalExpr env first = some tf) :
    ∀ {rest : List Expr} {trest : List Term},
      rest.all (alphaEq first) = true →
      MIR.lowerTotalExprList env rest = some trest →
      trest.length = rest.length ∧ ∀ a' ∈ trest, a' = tf
  | [], _, _, hlow => by
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨rfl, fun _ h => by cases h⟩
  | a :: as, _, hall, hlow => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases has : MIR.lowerTotalExprList env as with
      | none => rw [ha, has] at hlow; cases hlow
      | some tas =>
        rw [ha, has] at hlow; cases hlow
        have hta : ta = tf := by
          rw [← MIR.alphaEq_lowerTotalExpr_eq hall.1 env, hfirst] at ha
          cases ha; rfl
        subst hta
        have ih := lowerTotalExprList_all_alphaEq hfirst hall.2 has
        refine ⟨by simp [ih.1], fun a' ha' => ?_⟩
        rcases List.mem_cons.mp ha' with rfl | hmem
        · rfl
        · exact ih.2 a' hmem

omit sv in
private theorem getElem?_eq_of_all_eq {α : Type} {x : α} {xs : List α}
    (hall : ∀ y ∈ xs, y = x) {idx : Nat} (hlt : idx < xs.length) : xs[idx]? = some x := by
  have hget : xs[idx]? = some xs[idx] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
  rw [hget, hall xs[idx] (List.getElem_mem hlt)]

theorem case_equal_arms_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {scrut first : Expr} {rest : List Expr}
    (htotal : totalWithFacts 64 Γ scrut = true)
    (halpha : rest.all (alphaEq first) = true)
    (hzero :
      (rest.isEmpty = true ∧ knownUnit 64 Γ scrut = true) ∨
      (rest.length = 1 ∧ knownBoolean 64 Γ scrut = true) ∨
      (∃ tag, resolveNullaryConstr 64 Γ scrut = some tag ∧ tag < rest.length + 1) ∨
      (∃ k, resolveNonNegIntLit 64 Γ scrut = some k ∧ k.toNat < rest.length + 1)) :
    FactRel G PF Γ (.Case scrut (first :: rest)) first := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases hf : lowerTotalExpr env first with
  | none => rw [hf] at htalts; cases htalts
  | some tf =>
    cases hr : MIR.lowerTotalExprList env rest with
    | none => rw [hf, hr] at htalts; cases htalts
    | some trest =>
      rw [hf, hr] at htalts; cases htalts
      obtain ⟨hlen, hallRest⟩ := lowerTotalExprList_all_alphaEq hf halpha hr
      have hall : ∀ y ∈ (tf :: trest), y = tf := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · rfl
        · exact hallRest y hy
      refine ⟨tf, by simp, ?_⟩
      intro ρ π henv _ _ hF
      obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ scrut htotal hF hd hfresh.1
        (wellSized_of_wellFormed henv) hts
      have hdispatch : Reaches (.ret (.caseScrutinee (tf :: trest) ρ :: π) v) (.compute π ρ tf) := by
        rcases hzero with ⟨hempty, hunit⟩ | ⟨hlen1, hbool⟩ | ⟨tag, htag, hlt⟩ | ⟨k, hk, hlt⟩
        · obtain rfl : rest = [] := List.isEmpty_iff.mp hempty
          cases trest with
          | nil =>
            have hvu := knownUnit_sound PF_produces 64 Γ scrut hunit hF hd hts hv
            rw [UnitValue] at hvu; subst hvu
            exact ⟨1, by simp [steps, step, constToTagAndFields]⟩
          | cons _ _ => simp at hlen
        · have htlen1 : trest.length = 1 := by omega
          obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ scrut hbool hF hd hfresh.1 hts hv
          cases trest with
          | nil => simp at htlen1
          | cons t0 trest' =>
            cases trest' with
            | cons _ _ => simp at htlen1
            | nil =>
              have ht0 : t0 = tf := hallRest t0 (.head _)
              subst ht0
              cases b <;> exact ⟨1, by simp [steps, step, constToTagAndFields]⟩
        · obtain rfl := resolveNullaryConstr_sound PF_produces 64 Γ scrut htag hF hd hts hv
          have hget : (tf :: trest)[tag]? = some tf :=
            getElem?_eq_of_all_eq hall (by simp [hlen]; omega)
          exact ⟨1, by simp [steps, step, hget]⟩
        · obtain ⟨rfl, hge⟩ := resolveNonNegIntLit_sound PF_produces 64 Γ scrut hk hF hd hts hv
          have hget : (tf :: trest)[k.toNat]? = some tf :=
            getElem?_eq_of_all_eq hall (by simp [hlen]; omega)
          exact ⟨1, by simp [steps, step, constToTagAndFields, hge, hget]⟩
      have hsrc : Reaches (.compute π ρ (.Case ts (tf :: trest))) (.compute π ρ tf) :=
        reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (halts_on_stack hv _) hdispatch)
      exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)

theorem caseEqualArmsRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (caseEqualArmsRewrite Γ x) := by
  unfold caseEqualArmsRewrite
  split
  · rename_i scrut first rest
    split
    · rename_i htotal
      simp only [Bool.and_eq_true] at htotal
      split
      · rename_i herr
        simp only [Bool.and_eq_true] at herr
        obtain rfl := beq_error herr.1
        exact case_all_error_factRel htotal.1 herr.2
      · split
        · rename_i halpha
          dsimp only
          split
          · rename_i hvalid
            simp only [Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true,
              decide_eq_true_eq] at hvalid
            refine case_equal_arms_factRel htotal.1 halpha ?_
            rcases hvalid with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨tag, htag, hlt⟩) | ⟨k, hk, hlt⟩
            · exact .inl ⟨h1, h2⟩
            · exact .inr (.inl ⟨by simpa using h1, h2⟩)
            · exact .inr (.inr (.inl ⟨tag, htag, hlt⟩))
            · exact .inr (.inr (.inr ⟨k, hk, hlt⟩))
          · exact FactRel.refl _ _ _ _
        · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 2: `builtinEqualArmsRewrite` soundness -/

theorem ite_delay_equal_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel c t f : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (halpha : alphaEq t f = true)
    (hbool : knownBoolean 64 Γ c = true)
    (htotal : totalWithFacts 64 Γ c = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.App sel c) (.Delay t)) (.Delay f))) t := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc : freshIn env c = true := hfresh.1.1.2
  obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨t2, tdf, ht2, htdf, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tdt, ht3, htdt, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨tsel, tc, htsel, htc, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨tt, htt, rfl⟩ := lowerTotalExpr_delay_some htdt
  obtain ⟨tf, htf, rfl⟩ := lowerTotalExpr_delay_some htdf
  have hteq : tf = tt := by
    rw [← MIR.alphaEq_lowerTotalExpr_eq halpha env, htt] at htf; cases htf; rfl
  refine ⟨tt, htt, ?_⟩
  intro ρ π henv _ _ hF
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  obtain ⟨vc, hvc⟩ := totalWithFacts_sound PF_hP 64 Γ c htotal hF hd hfc
    (wellSized_of_wellFormed henv) htc
  obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ c hbool hF hd hfc htc hvc
  have hsrc : Reaches
      (.compute π ρ (.Force (.Apply (.Apply (.Apply tsel tc) (.Delay tt)) (.Delay tf))))
      (.compute π ρ tt) := by
    rw [hteq]
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    cases b <;> exact reaches_of_steps 8 rfl
  exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)

theorem ite_pure_equal_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel c t f : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (hpt : isPure t = true)
    (halpha : alphaEq t f = true)
    (hbool : knownBoolean 64 Γ c = true)
    (htotal : totalWithFacts 64 Γ c = true) :
    FactRel G PF Γ (.App (.App (.App sel c) t) f) t := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc : freshIn env c = true := hfresh.1.1.2
  obtain ⟨t1, tf, ht1, htf, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, tt, ht2, htt, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tc, htsel, htc, rfl⟩ := lowerTotalExpr_app_some ht2
  have hteq : tf = tt := by
    rw [← MIR.alphaEq_lowerTotalExpr_eq halpha env, htt] at htf; cases htf; rfl
  refine ⟨tt, htt, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  obtain ⟨vc, hvc⟩ := totalWithFacts_sound PF_hP 64 Γ c htotal hF hd hfc hws htc
  obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ c hbool hF hd hfc htc hvc
  obtain ⟨vt, hvt⟩ := Purity.isPure_halts (expandFix t) tt env ρ
    (Purity.isPure_expandFix t hpt) htt hws
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply tsel tc) tt) tf)) (.ret π vt) := by
    rw [hteq]
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvt _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvt _) ?_
    refine ⟨1, ?_⟩
    cases b <;> rfl
  exact obsRefines_of_reaches hsrc (halts_on_stack hvt π) (obsRefines_refl _)

theorem chooseList_delay_equal_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel xs e n : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (halpha : alphaEq e n = true)
    (hlist : Moist.MIR.Advanced.ByteListAlgebra.knownList 64 Γ xs = true)
    (htotal : totalWithFacts 64 Γ xs = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.App sel xs) (.Delay e)) (.Delay n))) e := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfxs : freshIn env xs = true := hfresh.1.1.2
  obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨t2, tdn, ht2, htdn, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tde, ht3, htde, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨tsel, txs, htsel, htxs, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_delay_some htde
  obtain ⟨tn, htn, rfl⟩ := lowerTotalExpr_delay_some htdn
  have hteq : tn = te := by
    rw [← MIR.alphaEq_lowerTotalExpr_eq halpha env, hte] at htn; cases htn; rfl
  refine ⟨te, hte, ?_⟩
  intro ρ π henv _ _ hF
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  obtain ⟨vxs, hvxs⟩ := totalWithFacts_sound PF_hP 64 Γ xs htotal hF hd hfxs
    (wellSized_of_wellFormed henv) htxs
  have hkl := ByteListAlgebra.knownList_sound PF_hP 64 Γ xs hlist hF hd hfxs htxs hvxs
  cases vxs with
  | VCon c =>
    cases c with
    | ConstList ty l =>
      have hsrc : Reaches
          (.compute π ρ (.Force (.Apply (.Apply (.Apply tsel txs) (.Delay te)) (.Delay tn))))
          (.compute π ρ te) := by
        rw [hteq]
        refine reaches_trans (reaches_of_steps 4 rfl) ?_
        refine reaches_trans (halts_on_stack hsel_halts _) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (halts_on_stack hvxs _) ?_
        cases l <;> exact reaches_of_steps 8 rfl
      exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)
    | _ => simp [Moist.Verified.ListShape.ListValue] at hkl
  | _ => simp [Moist.Verified.ListShape.ListValue] at hkl

theorem chooseData_delay_equal_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel d c m l i b : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseData))
    (hm : alphaEq c m = true) (hl : alphaEq c l = true)
    (hi : alphaEq c i = true) (hb : alphaEq c b = true)
    (hdata : knownData 64 Γ d = true)
    (htotal : totalWithFacts 64 Γ d = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.App (.App (.App (.App sel d) (.Delay c)) (.Delay m))
        (.Delay l)) (.Delay i)) (.Delay b))) c := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfd : freshIn env d = true := hfresh.1.1.1.1.1.2
  obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨t2, tdb, ht2, htdb, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tdi, ht3, htdi, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tdl, ht4, htdl, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tdm, ht5, htdm, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨t6, tdc, ht6, htdc, rfl⟩ := lowerTotalExpr_app_some ht5
  obtain ⟨tsel, td, htsel, htd, rfl⟩ := lowerTotalExpr_app_some ht6
  obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_delay_some htdc
  obtain ⟨tm', htm, rfl⟩ := lowerTotalExpr_delay_some htdm
  obtain ⟨tl, htl, rfl⟩ := lowerTotalExpr_delay_some htdl
  obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_delay_some htdi
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some htdb
  have hm_eq : tm' = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hm env, htc] at htm; cases htm; rfl
  have hl_eq : tl = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hl env, htc] at htl; cases htl; rfl
  have hi_eq : ti = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hi env, htc] at hti; cases hti; rfl
  have hb_eq : tb = tc := by rw [← MIR.alphaEq_lowerTotalExpr_eq hb env, htc] at htb; cases htb; rfl
  refine ⟨tc, htc, ?_⟩
  intro ρ π henv _ _ hF
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  obtain ⟨vd, hvd⟩ := totalWithFacts_sound PF_hP 64 Γ d htotal hF hd hfd
    (wellSized_of_wellFormed henv) htd
  obtain ⟨dat, rfl⟩ := knownData_sound PF_hP 64 Γ d hdata hF hd hfd htd hvd
  have hsrc : Reaches
      (.compute π ρ (.Force (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel td)
        (.Delay tc)) (.Delay tm')) (.Delay tl)) (.Delay ti)) (.Delay tb))))
      (.compute π ρ tc) := by
    rw [hm_eq, hl_eq, hi_eq, hb_eq]
    refine reaches_trans (reaches_of_steps 7 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack hvd _) ?_
    cases dat <;> exact reaches_of_steps 17 rfl
  exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)

theorem builtinEqualArmsRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (builtinEqualArmsRewrite Γ x) := by
  unfold builtinEqualArmsRewrite
  split
  · rename_i sel d c m l i b
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hcond
      obtain ⟨⟨⟨⟨hsel, hm, hl, hi, hb⟩, hdata⟩, htotal⟩, _⟩ := hcond
      exact chooseData_delay_equal_factRel (beq_chooseData hsel) hm hl hi hb hdata htotal
    · exact FactRel.refl _ _ _ _
  · rename_i sel scrut a b
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨hsel, halpha⟩, hbool⟩, htotal⟩, _⟩ := hcond
      exact ite_delay_equal_factRel (beq_ifThenElse hsel) halpha hbool htotal
    · split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨⟨hsel, halpha⟩, hlist⟩, htotal⟩, _⟩ := hcond
        exact chooseList_delay_equal_factRel (beq_chooseList hsel) halpha hlist htotal
      · exact FactRel.refl _ _ _ _
  · rename_i sel c t f
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hsel⟩, hpt⟩, _⟩, halpha⟩, hbool⟩, htotal⟩, _⟩ := hcond
      exact ite_pure_equal_factRel (beq_ifThenElse hsel) hpt halpha hbool htotal
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 3: `listCmpAlgebraRewrite` soundness -/

section CountSetBitsBound

open Lean Meta Elab Tactic in
/-- Unfold `countSetBitsBS` and prove `countSetBitsBS bs ≤ bs.size * 8` when `countSetBitsBS.go bs 0 0`
    appears in the goal. -/
local elab "prove_countSetBits_le" : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    -- Unfold `countSetBitsBS`
    let tgt1 ← Core.transform tgt fun e => do
      if let .const n _ := e.getAppFn then
        if n.toString.endsWith "countSetBitsBS" then
          if let some e' ← unfoldDefinition? e then
            return .visit e'
      return .continue
    -- Find `countSetBitsBS.go` application `(go bs 0 0)`
    let goAppRef ← IO.mkRef (none : Option Lean.Expr)
    let _ ← Core.transform tgt1 fun sub => do
      if let .const n _ := sub.getAppFn then
        if n.toString.endsWith "countSetBitsBS.go" && sub.getAppNumArgs == 3 then
          goAppRef.set (some sub)
      return .continue
    let some goApp ← goAppRef.get | throwError "countSetBitsBS.go not found in goal"
    let args := goApp.getAppArgs
    let goFn := goApp.getAppFn
    let .const goName goLvls := goFn | throwError "countSetBitsBS.go not const"
    let bsExpr := args[0]!
    let some goEqName ← Meta.getUnfoldEqnFor? goName | throwError "could not get unfold eqn for countSetBitsBS.go"
    let goEqInfo ← getConstInfo goEqName
    -- Find `popcount8` constant from `goEqInfo.type`
    let popFnRef ← IO.mkRef (none : Option Lean.Expr)
    let _ ← Core.transform goEqInfo.type fun sub => do
      if let .const n _ := sub.getAppFn then
        if n.toString.endsWith "popcount8" then
          popFnRef.set (some sub.getAppFn)
      return .continue
    let some popFn ← popFnRef.get | throwError "popcount8 not found"
    let mvarId1 ← mvarId.replaceTargetDefEq tgt1
    -- Assert `∀ b : UInt8, popFn b ≤ 8`
    let popTy ← Meta.withLocalDeclD `b (mkConst ``UInt8) fun b => do
      let appPop := mkApp popFn b
      let le8 ← Meta.mkAppM ``LE.le #[appPop, mkNatLit 8]
      Meta.mkForallFVars #[b] le8
    let popPrf ← Meta.mkFreshExprMVar popTy
    let bsName ← bsExpr.fvarId!.getUserName
    let bsTerm : TSyntax `term := mkIdent bsName
    -- Prove popPrf by unfolding popcount8 and splitting 8 times
    let popMvar := popPrf.mvarId!
    let (_bFVar, popMvar1) ← popMvar.intro1
    let popTgt ← popMvar1.getType
    let popTgt' ← Core.transform popTgt fun e => do
      if let .const n _ := e.getAppFn then
        if n.toString.endsWith "popcount8" then
          if let some e' ← unfoldDefinition? e then
            return .visit e'
      return .continue
    let popMvar2 ← popMvar1.replaceTargetDefEq popTgt'
    let _ ← Tactic.run popMvar2 (Tactic.evalTactic (← `(tactic| (dsimp only; repeat' split) <;> omega)))
    -- Use equational theorem for goFn
    let goStepTy := goEqInfo.type
    let goStepPrf := mkConst goEqName goLvls
    -- Assert goApp ≤ bsExpr.size * 8
    let bsSize := mkApp (mkConst ``ByteArray.size) bsExpr
    let boundExpr ← Meta.mkAppM ``HMul.hMul #[bsSize, mkNatLit 8]
    let goLeTy ← Meta.mkAppM ``LE.le #[goApp, boundExpr]
    let goLePrf ← Meta.mkFreshExprMVar goLeTy
    let goLeMvar := goLePrf.mvarId!
    -- Prove goLe by strong induction on n = bs.size - i
    let mainBoundTy ← Meta.withLocalDeclD `n (mkConst ``Nat) fun n =>
      Meta.withLocalDeclD `i (mkConst ``Nat) fun i =>
        Meta.withLocalDeclD `acc (mkConst ``Nat) fun acc => do
          let diff ← Meta.mkAppM ``HSub.hSub #[bsSize, i]
          let heq ← Meta.mkEq diff n
          let lhs := mkApp3 goFn bsExpr i acc
          let nMul8 ← Meta.mkAppM ``HMul.hMul #[n, mkNatLit 8]
          let rhs ← Meta.mkAppM ``HAdd.hAdd #[acc, nMul8]
          let hle ← Meta.mkAppM ``LE.le #[lhs, rhs]
          let imp ← Lean.mkArrow heq hle
          Meta.mkForallFVars #[n, i, acc] imp
    let mainPrf ← Meta.mkFreshExprMVar mainBoundTy
    let mainMvar1 ← mainPrf.mvarId!.assert `hpop popTy popPrf
    let mainMvar2 ← mainMvar1.assert `hstep goStepTy goStepPrf
    let _ ← Tactic.run mainMvar2 (Tactic.evalTactic (← `(tactic|
      intro hstep hpop n;
      induction n with
      | zero =>
        intro i acc hn
        rw [hstep]
        have hge : i ≥ ByteArray.size $bsTerm := by omega
        simp only [hge, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
      | succ n ih =>
        intro i acc hn
        rw [hstep]
        have hlt : ¬ (i ≥ ByteArray.size $bsTerm) := by omega
        simp only [hlt, ↓reduceIte]
        refine Nat.le_trans (ih (i + 1) _ (by omega)) ?_
        have h2 := hpop (ByteArray.get! $bsTerm i)
        omega)))
    let goLeMvar' ← goLeMvar.assert `hmain mainBoundTy mainPrf
    let _ ← Tactic.run goLeMvar' (Tactic.evalTactic (← `(tactic|
      intro hmain;
      simpa using hmain (ByteArray.size $bsTerm) 0 0 (by simp))))
    let mvarId2 ← mvarId1.assert `hcountBound goLeTy goLePrf
    replaceMainGoal [mvarId2]

omit sv in
private theorem cIntegerOk_of_nat_le_65536_mul_8 (sv' : SemVariant) (k : Nat) (hk : k ≤ 65536 * 8) :
    cIntegerOk sv' (Int.ofNat k) = true := by
  apply cIntegerOk_of_natAbs_lt
  rw [Int.ofNat_eq_coe, Int.natAbs_natCast]
  omega

theorem eval_countSetBits_nonneg_bounded {bs : ByteArray} (hok : cByteStringOk sv bs = true) :
    ∃ k : Nat,
      evalBuiltin .CountSetBits [.VCon (.ByteString bs)] = some (.VCon (.Integer (Int.ofNat k))) ∧
      cIntegerOk sv (Int.ofNat k) = true := by
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos hok]
  cases sv with
  | C => exact ⟨_, rfl, rfl⟩
  | E =>
    refine ⟨_, rfl, ?_⟩
    simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
      decide_eq_true_eq, maxBoundByteString] at hok
    prove_countSetBits_le
    intro hcountBound
    exact cIntegerOk_of_nat_le_65536_mul_8 .E _ (Nat.le_trans hcountBound (by omega))

end CountSetBitsBound

private theorem eval_dropList_nonneg_lt {nv : Int} (hn0 : 0 ≤ nv) (hnlt : nv < ((2 ^ 63 : Nat) : Int))
    (ty : BuiltinType) (l : List Const) :
    evalBuiltin .DropList [.VCon (.ConstList ty l), .VCon (.Integer nv)] =
      some (.VCon (.ConstList ty (l.drop nv.toNat))) := by
  rw [show [CekValue.VCon (.ConstList ty l), CekValue.VCon (.Integer nv)] =
      [Const.ConstList ty l, .Integer nv].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hnotlt : ¬ (nv < 0) := by omega
  have hnlt' : nv < 9223372036854775808 := by omega
  rw [if_neg hnotlt, if_pos hnlt']
  rfl

private theorem eval_dropList_empty {nv : Int} (hok : int64Ok nv = true) (elemTy : BuiltinType) :
    evalBuiltin .DropList [.VCon (.ConstList elemTy []), .VCon (.Integer nv)] =
      some (.VCon (.ConstList elemTy [])) := by
  rw [show [CekValue.VCon (.ConstList elemTy []), CekValue.VCon (.Integer nv)] =
      [Const.ConstList elemTy [], .Integer nv].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  by_cases hneg : nv < 0
  · rw [if_pos hneg]; rfl
  · have hnlt' : nv < 9223372036854775808 := by omega
    rw [if_neg hneg, if_pos hnlt']; simp

theorem dropList_dropList_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {nv mv : Int} {xs : Expr}
    (hn0 : 0 ≤ nv) (hm0 : 0 ≤ mv) (hsum : nv + mv < ((2 ^ 63 : Nat) : Int))
    (hlist : Moist.MIR.Advanced.ByteListAlgebra.knownList 64 Γ xs = true) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer nv, .AtomicType .TypeInteger)))
        (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer mv, .AtomicType .TypeInteger))) xs))
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer (nv + mv), .AtomicType .TypeInteger))) xs) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfxs : freshIn env xs = true := hfresh.2.2
  obtain ⟨tn, tinner, htn, htinner, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at htn; cases htn
  obtain ⟨tm', txs, htm', htxs, rfl⟩ := lowerTotalExpr_forced1_binary htinner
  rw [lowerTotalExpr_lit] at htm'; cases htm'
  refine ⟨.Apply (.Apply (.Force (.Builtin .DropList))
      (.Constant (.Integer (nv + mv), .AtomicType .TypeInteger))) txs, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
      lowerTotalExpr_lit, htxs]
  · intro ρ π henv _ _ hF
    have hLhead : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList))
          (.Constant (.Integer nv, .AtomicType .TypeInteger)))
          (.Apply (.Apply (.Force (.Builtin .DropList))
            (.Constant (.Integer mv, .AtomicType .TypeInteger))) txs)))
        (.compute (.funV (.VBuiltin .DropList [.VCon (.Integer mv)] (.one .argV)) ::
          .funV (.VBuiltin .DropList [.VCon (.Integer nv)] (.one .argV)) :: π) ρ txs) := by
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 8 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 2 rfl
    have hRhead : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList))
          (.Constant (.Integer (nv + mv), .AtomicType .TypeInteger))) txs))
        (.compute (.funV (.VBuiltin .DropList [.VCon (.Integer (nv + mv))] (.one .argV)) :: π) ρ txs) := by
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 2 rfl
    refine obsRefines_of_reaches hLhead hRhead ?_
    refine obsRefines_of_continuation ?_
    intro vxs hvxs
    have hkl := ByteListAlgebra.knownList_sound PF_hP 64 Γ xs hlist hF hd hfxs htxs hvxs
    cases vxs with
    | VCon c =>
      cases c with
      | ConstList ty l =>
        have hm_ev := eval_dropList_nonneg_lt hm0 (by omega) ty l
        have hn_ev := eval_dropList_nonneg_lt hn0 (by omega) ty (l.drop mv.toNat)
        have hsum_ev := eval_dropList_nonneg_lt (by omega : 0 ≤ nv + mv) hsum ty l
        have hdrop : (l.drop mv.toNat).drop nv.toNat = l.drop (nv + mv).toNat := by
          rw [List.drop_drop]
          congr 1
          omega
        have hfinL : Reaches
            (.ret (.funV (.VBuiltin .DropList [.VCon (.Integer mv)] (.one .argV)) ::
              .funV (.VBuiltin .DropList [.VCon (.Integer nv)] (.one .argV)) :: π)
              (.VCon (.ConstList ty l)))
            (.ret π (.VCon (.ConstList ty (l.drop (nv + mv).toNat)))) := by
          rw [← hdrop]
          exact reaches_trans (ret_builtin_final rfl rfl hm_ev) (ret_builtin_final rfl rfl hn_ev)
        have hfinR : Reaches
            (.ret (.funV (.VBuiltin .DropList [.VCon (.Integer (nv + mv))] (.one .argV)) :: π)
              (.VCon (.ConstList ty l)))
            (.ret π (.VCon (.ConstList ty (l.drop (nv + mv).toNat)))) :=
          ret_builtin_final rfl rfl hsum_ev
        exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
      | _ => simp [Moist.Verified.ListShape.ListValue] at hkl
    | _ => simp [Moist.Verified.ListShape.ListValue] at hkl

theorem dropList_empty_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {nv : Int} {elemTy : BuiltinType} {listTy : BuiltinType} (hok : int64Ok nv = true) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer nv, .AtomicType .TypeInteger)))
        (.Lit (.ConstList elemTy [], listTy)))
      (.Lit (.ConstList elemTy [], listTy)) := by
  intro env tm _ _ _ _ _ hlow
  obtain ⟨tn, tl, htn, htl, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at htn htl
  cases htn; cases htl
  refine ⟨.Constant (.ConstList elemTy [], listTy), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ _
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList))
        (.Constant (.Integer nv, .AtomicType .TypeInteger)))
        (.Constant (.ConstList elemTy [], listTy))))
      (.ret π (.VCon (.ConstList elemTy []))) := by
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_dropList_empty hok elemTy)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem eval_lengthOf_bounded {ba : ByteArray} (hok : cByteStringOk sv ba = true) :
    evalBuiltin .LengthOfByteString [.VCon (.ByteString ba)] =
      some (.VCon (.Integer (Int.ofNat ba.size))) ∧
    cIntegerOk sv (Int.ofNat ba.size) = true := by
  refine ⟨?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString ba)] = [Const.ByteString ba].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  · cases sv with
    | C => rfl
    | E =>
      simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, maxBoundByteString] at hok
      apply cIntegerOk_of_natAbs_lt
      rw [Int.ofNat_eq_coe, Int.natAbs_natCast]
      omega

theorem eval_lessThan_nonneg_zero {k : Nat} (hok : cIntegerOk sv (Int.ofNat k) = true) :
    evalBuiltin .LessThanInteger [.VCon (.Integer 0), .VCon (.Integer (Int.ofNat k))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer 0), .VCon (.Integer (Int.ofNat k))] =
      [Const.Integer 0, .Integer (Int.ofNat k)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  rw [Int.ofNat_eq_coe] at hok
  rw [if_pos (by simp [hok, h0])]
  have hnotlt : ¬ ((k : Int) < 0) := by omega
  simp [hnotlt]

theorem eval_lessThanEquals_zero_nonneg {k : Nat} (hok : cIntegerOk sv (Int.ofNat k) = true) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer (Int.ofNat k)), .VCon (.Integer 0)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Integer (Int.ofNat k)), .VCon (.Integer 0)] =
      [Const.Integer (Int.ofNat k), .Integer 0].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  rw [Int.ofNat_eq_coe] at hok
  rw [if_pos (by simp [hok, h0])]
  have hle : (0 : Int) ≤ (k : Int) := by omega
  simp [hle]

theorem lessThan_lengthOf_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {bs : Expr}
    (hbounded : boundedByteString 64 Γ bs = true) (htotal : totalWithFacts 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanInteger) (.App (.Builtin .LengthOfByteString) bs))
        (.Lit (.Integer 0, .AtomicType .TypeInteger)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.1.2.2
  obtain ⟨tlen, t0, htlen, ht0, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary_builtin htlen
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htotal hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
  obtain ⟨hlenEv, hokInt⟩ := eval_lengthOf_bounded hok
  have hltEv := eval_lessThan_nonneg_zero hokInt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanInteger)
        (.Apply (.Builtin .LengthOfByteString) tbs))
        (.Constant (.Integer 0, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 7 rfl) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hlenEv) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl hltEv
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem lessThanEquals_zero_lengthOf_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {bs : Expr}
    (hbounded : boundedByteString 64 Γ bs = true) (htotal : totalWithFacts 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanEqualsInteger) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
        (.App (.Builtin .LengthOfByteString) bs))
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.2.2
  obtain ⟨t0, tlen, ht0, htlen, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary_builtin htlen
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htotal hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
  obtain ⟨hlenEv, hokInt⟩ := eval_lengthOf_bounded hok
  have hleEv := eval_lessThanEquals_zero_nonneg hokInt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanEqualsInteger)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)))
        (.Apply (.Builtin .LengthOfByteString) tbs)))
      (.ret π (.VCon (.Bool true))) := by
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    exact reaches_trans (ret_builtin_final rfl rfl hlenEv) (ret_builtin_final rfl rfl hleEv)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem lessThan_countSetBits_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {bs : Expr}
    (hbounded : boundedByteString 64 Γ bs = true) (htotal : totalWithFacts 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanInteger) (.App (.Builtin .CountSetBits) bs))
        (.Lit (.Integer 0, .AtomicType .TypeInteger)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.1.2.2
  obtain ⟨tcnt, t0, htcnt, ht0, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary_builtin htcnt
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htotal hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
  obtain ⟨k, hcntEv, hokInt⟩ := eval_countSetBits_nonneg_bounded hok
  have hltEv := eval_lessThan_nonneg_zero hokInt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanInteger)
        (.Apply (.Builtin .CountSetBits) tbs))
        (.Constant (.Integer 0, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 7 rfl) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hcntEv) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl hltEv
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem lessThanEquals_zero_countSetBits_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {bs : Expr}
    (hbounded : boundedByteString 64 Γ bs = true) (htotal : totalWithFacts 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanEqualsInteger) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
        (.App (.Builtin .CountSetBits) bs))
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.2.2
  obtain ⟨t0, tcnt, ht0, htcnt, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary_builtin htcnt
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htotal hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
  obtain ⟨k, hcntEv, hokInt⟩ := eval_countSetBits_nonneg_bounded hok
  have hleEv := eval_lessThanEquals_zero_nonneg hokInt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanEqualsInteger)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)))
        (.Apply (.Builtin .CountSetBits) tbs)))
      (.ret π (.VCon (.Bool true))) := by
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    exact reaches_trans (ret_builtin_final rfl rfl hcntEv) (ret_builtin_final rfl rfl hleEv)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem listCmpAlgebraRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (listCmpAlgebraRewrite Γ x) := by
  unfold listCmpAlgebraRewrite
  split
  · rename_i nv mv xs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hn0, hm0⟩, hsum⟩, hlist⟩ := hcond
      exact dropList_dropList_factRel hn0 hm0 hsum hlist
    · exact FactRel.refl _ _ _ _
  · rename_i nv elemTy listTy
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact dropList_empty_factRel hcond.1
    · exact FactRel.refl _ _ _ _
  · rename_i bs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lessThan_lengthOf_zero_factRel hcond.1.1 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · rename_i bs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lessThanEquals_zero_lengthOf_factRel hcond.1.1 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · rename_i bs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lessThan_countSetBits_zero_factRel hcond.1.1 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · rename_i bs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lessThanEquals_zero_countSetBits_factRel hcond.1.1 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Freshness preservation & combined walk `FactRel` -/

omit sv in
theorem caseEqualArmsRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (caseEqualArmsRewrite Γ x) = true := by
  unfold caseEqualArmsRewrite
  split
  · split
    · split
      · simp [freshIn]
      · split
        · dsimp only
          split
          · simp only [freshIn, freshInList, Bool.and_eq_true] at hx; exact hx.2.1
          · exact hx
        · exact hx
    · exact hx
  · exact hx

omit sv in
theorem builtinEqualArmsRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (builtinEqualArmsRewrite Γ x) = true := by
  unfold builtinEqualArmsRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.1.1.1.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
      · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
    · exact hx
  · exact hx

omit sv in
theorem listCmpAlgebraRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (listCmpAlgebraRewrite Γ x) = true := by
  unfold listCmpAlgebraRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨by simp, hx.2.2⟩
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · exact hx

omit sv in
theorem equalArmsRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (equalArmsRewrite Γ x) = true :=
  listCmpAlgebraRewrite_fresh (builtinEqualArmsRewrite_fresh (caseEqualArmsRewrite_fresh hx))

theorem equalArmsRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (equalArmsRewrite Γ x) :=
  ((caseEqualArmsRewrite_factRel Γ x).trans (builtinEqualArmsRewrite_factRel Γ _)
    (fun _ _ hx => caseEqualArmsRewrite_fresh hx)).trans
    (listCmpAlgebraRewrite_factRel Γ _)
    (fun _ _ hx => builtinEqualArmsRewrite_fresh (caseEqualArmsRewrite_fresh hx))

omit sv in
theorem equalArmsBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (equalArmsWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (equalArmsWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (equalArmsBindings Γ bindings).1
          (equalArmsWalk (equalArmsBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [equalArmsBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [equalArmsBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      equalArmsBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, equalArmsWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem equalArmsWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (equalArmsWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [equalArmsWalk.eq_1]
    have hbinds := equalArmsBindings_fresh body
      (fun Γ' env' hf' => equalArmsWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => equalArmsWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [equalArmsWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, equalArmsWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [equalArmsWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, equalArmsWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [equalArmsWalk.eq_4]
    apply equalArmsRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨equalArmsWalk_fresh f Γ env hf.1, equalArmsWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [equalArmsWalk.eq_5]
    apply equalArmsRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact equalArmsWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [equalArmsWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact equalArmsWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [equalArmsWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact equalArmsWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [equalArmsWalk.eq_8]
    apply equalArmsRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨equalArmsWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact equalArmsWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [equalArmsWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [equalArmsWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [equalArmsWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [equalArmsWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem equalArmsBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) PF Γ body (equalArmsWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (equalArmsWalk Γ b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (equalArmsBindings Γ bindings).1
            (equalArmsWalk (equalArmsBindings Γ bindings).2 body))
  | [], _, Γ => by
    rw [equalArmsBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, Γ => by
    rw [equalArmsBindings.eq_2]
    simp only []
    have ih := equalArmsBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((x, equalArmsWalk Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (equalArmsWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, equalArmsWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem equalArmsWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (equalArmsWalk Γ e)
  | .Let bindings body, Γ => by
    rw [equalArmsWalk.eq_1]
    have hbinds := equalArmsBindings_factRel body
      (fun Γ' => equalArmsWalk_factRel body Γ')
      bindings (fun b _ Γ' => equalArmsWalk_factRel b.2.1 Γ') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [equalArmsWalk.eq_2]
    exact (equalArmsWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [equalArmsWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [equalArmsWalk.eq_2]
      exact (equalArmsWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [equalArmsWalk.eq_4]
    refine ((equalArmsWalk_factRel f Γ).app (equalArmsWalk_factRel a Γ)).trans
      (equalArmsRewrite_factRel _ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨equalArmsWalk_fresh f Γ env hf.1, equalArmsWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [equalArmsWalk.eq_5]
    refine (equalArmsWalk_factRel b Γ).force.trans (equalArmsRewrite_factRel _ _) ?_
    intro env _ hf
    simp only [freshIn] at hf ⊢
    exact equalArmsWalk_fresh b Γ env hf
  | .Delay b, Γ => by
    rw [equalArmsWalk.eq_6]
    exact (equalArmsWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [equalArmsWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => equalArmsWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [equalArmsWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (equalArmsWalk Γ c) :=
      fun c _ => equalArmsWalk_factRel c Γ
    refine (FactRel.case (equalArmsWalk_factRel scrut Γ)
      (listRel_attach_map alts _ ihalts)).trans (equalArmsRewrite_factRel _ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨equalArmsWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact equalArmsWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _ => by rw [equalArmsWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [equalArmsWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [equalArmsWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [equalArmsWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.EqualArmsAlgebra

namespace Moist.Verified.EqualArmsAlgebra

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.EqualArmsAlgebra

/-- Pass M30 (`simplifyEqualArms`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyEqualArms_refines (e : Expr) : MIRCtxRefines e (simplifyEqualArms e) := by
  unfold simplifyEqualArms
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (equalArmsWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.EqualArmsAlgebra
