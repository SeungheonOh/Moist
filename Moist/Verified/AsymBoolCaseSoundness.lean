import Moist.MIR.Optimize.Advanced.AsymBoolCase
import Moist.Verified.BranchFactsSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of `simplifyAsymBoolCase` (W2-M37)

Proves `Moist.Verified.AsymBoolCase.simplifyAsymBoolCase_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyAsymBoolCase e)`
for every `SemVariant` (`C` and `E`):

1. `asymBoolRewrite_fresh` & `asymBoolRewrite_factRel` prove freshness preservation
   and `FactRel` soundness for the recursive asymmetric Boolean `Case`-of-`Case`
   rewriter across all 4 rules (reusing `case_asym_*_factRel`).
2. `asymBoolWalk_fresh` & `asymBoolWalk_factRel` prove freshness and `FactRel`
   through `.Lam`, `.Fix`, `.Let` (clearing shadowed `Γ` entries), `.App`, `.Force`,
   `.Delay`, `.Constr`, and `.Case`.
3. `simplifyAsymBoolCase_refines` lifts the walk refinement through
   `uniqueOptimizationBinders` and `mirCtxRefines_of_factRel`.
-/

namespace Moist.Verified.ShapeFacts.AsymBoolCase

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.AsymBoolCase
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.ShapeFacts

/-! ## Small helpers -/

omit sv in
private theorem isBoolLit_eq {b : Bool} {e : Expr} (h : isBoolLit b e = true) :
    e = litBool b := by
  cases e with
  | Lit pair =>
    rcases pair with ⟨c, ty⟩
    cases c with
    | Bool actual =>
      cases ty with
      | AtomicType aty =>
        cases aty <;> simp [isBoolLit] at h
        subst h; rfl
      | _ => simp [isBoolLit] at h
    | _ => simp [isBoolLit] at h
  | _ => simp [isBoolLit] at h

omit sv in
private theorem dropEnvFact_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    dropEnvFact x Γ = Γ := by
  rw [dropEnvFact, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

omit sv in
private theorem asymBoolRewriteCase_other (Γ : List (VarId × Expr)) (scrut altF altT : Expr)
    (h : ∀ c i0 i1, scrut ≠ .Case c [i0, i1]) :
    asymBoolRewriteCase Γ scrut altF altT = .Case scrut [altF, altT] := by
  rw [asymBoolRewriteCase]
  intro c i0 i1 heq
  exact h c i0 i1 heq

omit sv in
theorem asymBoolRewriteCase_fresh (Γ : List (VarId × Expr)) :
    ∀ (scrut altF altT : Expr) {env : List VarId},
      freshIn env scrut = true → freshIn env altF = true → freshIn env altT = true →
      freshIn env (asymBoolRewriteCase Γ scrut altF altT) = true
  | .Case c [i0, i1], altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase]
    simp only [freshIn, freshInList, Bool.and_eq_true] at hfs
    obtain ⟨hfc, hfi0, hfi1, _⟩ := hfs
    split
    · split
      · have hinner := asymBoolRewriteCase_fresh Γ i1 altF altT hfi1 hfaF hfaT
        exact asymBoolRewriteCase_fresh Γ c altF _ hfc hfaF hinner
      · split
        · have hinner := asymBoolRewriteCase_fresh Γ i0 altF altT hfi0 hfaF hfaT
          exact asymBoolRewriteCase_fresh Γ c _ altT hfc hinner hfaT
        · split
          · have hinner := asymBoolRewriteCase_fresh Γ i0 altF altT hfi0 hfaF hfaT
            exact asymBoolRewriteCase_fresh Γ c _ altF hfc hinner hfaF
          · split
            · have hinner := asymBoolRewriteCase_fresh Γ i1 altF altT hfi1 hfaF hfaT
              exact asymBoolRewriteCase_fresh Γ c altT _ hfc hfaT hinner
            · simp [freshIn, freshInList, hfc, hfi0, hfi1, hfaF, hfaT]
    · simp [freshIn, freshInList, hfc, hfi0, hfi1, hfaF, hfaT]
  | .Case c [], altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Case c [_], altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Case c (_ :: _ :: _ :: _), altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Var _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Lit _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Builtin _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Error, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Lam _ _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Fix _ _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .App _ _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Force _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Delay _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Constr _ _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
  | .Let _ _, altF, altT, env, hfs, hfaF, hfaT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    simp [freshIn, freshInList, hfs, hfaF, hfaT]
termination_by scrut => exprSize scrut
decreasing_by
  all_goals (simp only [exprSize, exprSizeList]; omega)

omit sv in
theorem asymBoolRewrite_fresh (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId}
    (hf : freshIn env e = true) : freshIn env (asymBoolRewrite Γ e) = true := by
  unfold asymBoolRewrite
  split
  · simp only [freshIn, freshInList, Bool.and_eq_true] at hf
    exact asymBoolRewriteCase_fresh Γ _ _ _ hf.1 hf.2.1 hf.2.2.1
  · exact hf

theorem asymBoolRewriteCase_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) :
    ∀ (scrut altF altT : Expr),
      FactRel G PF Γ (.Case scrut [altF, altT]) (asymBoolRewriteCase Γ scrut altF altT)
  | .Case c [i0, i1], altF, altT => by
    rw [asymBoolRewriteCase]
    split
    · rename_i hknown
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain rfl := isBoolLit_eq hcond.1
        have h1 : FactRel G PF Γ (.Case (.Case c [litBool false, i1]) [altF, altT])
            (.Case c [altF, .Case i1 [altF, altT]]) :=
          case_asym_false_left_factRel hknown
        have h2 : FactRel G PF Γ (.Case i1 [altF, altT])
            (asymBoolRewriteCase Γ i1 altF altT) :=
          asymBoolRewriteCase_factRel Γ i1 altF altT
        have h2' : FactRel G PF Γ (.Case c [altF, .Case i1 [altF, altT]])
            (.Case c [altF, asymBoolRewriteCase Γ i1 altF altT]) :=
          FactRel.case (FactRel.refl _ _ _ _) (listRel_two (FactRel.refl _ _ _ _) h2)
        have h3 : FactRel G PF Γ (.Case c [altF, asymBoolRewriteCase Γ i1 altF altT])
            (asymBoolRewriteCase Γ c altF (asymBoolRewriteCase Γ i1 altF altT)) :=
          asymBoolRewriteCase_factRel Γ c altF (asymBoolRewriteCase Γ i1 altF altT)
        refine (h1.trans h2' ?_).trans h3 ?_
        · intro env _ hf
          simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
          exact ⟨hf.1.1, hf.2.1, ⟨hf.1.2.2.1, hf.2.1, hf.2.2.1, trivial⟩, trivial⟩
        · intro env _ hf
          simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
          have hinner := asymBoolRewriteCase_fresh Γ i1 altF altT hf.1.2.2.1 hf.2.1 hf.2.2.1
          exact ⟨hf.1.1, hf.2.1, hinner, trivial⟩
      · split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          obtain rfl := isBoolLit_eq hcond.1
          have h1 : FactRel G PF Γ (.Case (.Case c [i0, litBool true]) [altF, altT])
              (.Case c [.Case i0 [altF, altT], altT]) :=
            case_asym_true_right_factRel hknown
          have h2 : FactRel G PF Γ (.Case i0 [altF, altT])
              (asymBoolRewriteCase Γ i0 altF altT) :=
            asymBoolRewriteCase_factRel Γ i0 altF altT
          have h2' : FactRel G PF Γ (.Case c [.Case i0 [altF, altT], altT])
              (.Case c [asymBoolRewriteCase Γ i0 altF altT, altT]) :=
            FactRel.case (FactRel.refl _ _ _ _) (listRel_two h2 (FactRel.refl _ _ _ _))
          have h3 : FactRel G PF Γ (.Case c [asymBoolRewriteCase Γ i0 altF altT, altT])
              (asymBoolRewriteCase Γ c (asymBoolRewriteCase Γ i0 altF altT) altT) :=
            asymBoolRewriteCase_factRel Γ c (asymBoolRewriteCase Γ i0 altF altT) altT
          refine (h1.trans h2' ?_).trans h3 ?_
          · intro env _ hf
            simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
            exact ⟨hf.1.1, ⟨hf.1.2.1, hf.2.1, hf.2.2.1, trivial⟩, hf.2.2.1, trivial⟩
          · intro env _ hf
            simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
            have hinner := asymBoolRewriteCase_fresh Γ i0 altF altT hf.1.2.1 hf.2.1 hf.2.2.1
            exact ⟨hf.1.1, hinner, hf.2.2.1, trivial⟩
        · split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain rfl := isBoolLit_eq hcond.1
            have h1 : FactRel G PF Γ (.Case (.Case c [i0, litBool false]) [altF, altT])
                (.Case c [.Case i0 [altF, altT], altF]) :=
              case_asym_false_right_factRel hknown
            have h2 : FactRel G PF Γ (.Case i0 [altF, altT])
                (asymBoolRewriteCase Γ i0 altF altT) :=
              asymBoolRewriteCase_factRel Γ i0 altF altT
            have h2' : FactRel G PF Γ (.Case c [.Case i0 [altF, altT], altF])
                (.Case c [asymBoolRewriteCase Γ i0 altF altT, altF]) :=
              FactRel.case (FactRel.refl _ _ _ _) (listRel_two h2 (FactRel.refl _ _ _ _))
            have h3 : FactRel G PF Γ (.Case c [asymBoolRewriteCase Γ i0 altF altT, altF])
                (asymBoolRewriteCase Γ c (asymBoolRewriteCase Γ i0 altF altT) altF) :=
              asymBoolRewriteCase_factRel Γ c (asymBoolRewriteCase Γ i0 altF altT) altF
            refine (h1.trans h2' ?_).trans h3 ?_
            · intro env _ hf
              simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
              exact ⟨hf.1.1, ⟨hf.1.2.1, hf.2.1, hf.2.2.1, trivial⟩, hf.2.1, trivial⟩
            · intro env _ hf
              simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
              have hinner := asymBoolRewriteCase_fresh Γ i0 altF altT hf.1.2.1 hf.2.1 hf.2.2.1
              exact ⟨hf.1.1, hinner, hf.2.1, trivial⟩
          · split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              obtain rfl := isBoolLit_eq hcond.1
              have h1 : FactRel G PF Γ (.Case (.Case c [litBool true, i1]) [altF, altT])
                  (.Case c [altT, .Case i1 [altF, altT]]) :=
                case_asym_true_left_factRel hknown
              have h2 : FactRel G PF Γ (.Case i1 [altF, altT])
                  (asymBoolRewriteCase Γ i1 altF altT) :=
                asymBoolRewriteCase_factRel Γ i1 altF altT
              have h2' : FactRel G PF Γ (.Case c [altT, .Case i1 [altF, altT]])
                  (.Case c [altT, asymBoolRewriteCase Γ i1 altF altT]) :=
                FactRel.case (FactRel.refl _ _ _ _) (listRel_two (FactRel.refl _ _ _ _) h2)
              have h3 : FactRel G PF Γ (.Case c [altT, asymBoolRewriteCase Γ i1 altF altT])
                  (asymBoolRewriteCase Γ c altT (asymBoolRewriteCase Γ i1 altF altT)) :=
                asymBoolRewriteCase_factRel Γ c altT (asymBoolRewriteCase Γ i1 altF altT)
              refine (h1.trans h2' ?_).trans h3 ?_
              · intro env _ hf
                simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
                exact ⟨hf.1.1, hf.2.2.1, ⟨hf.1.2.2.1, hf.2.1, hf.2.2.1, trivial⟩, trivial⟩
              · intro env _ hf
                simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
                have hinner := asymBoolRewriteCase_fresh Γ i1 altF altT hf.1.2.2.1 hf.2.1 hf.2.2.1
                exact ⟨hf.1.1, hf.2.2.1, hinner, trivial⟩
            · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  | .Case c [], altF, altT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Case c [_], altF, altT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Case c (_ :: _ :: _ :: _), altF, altT => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Var _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Error, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Lam _ _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Fix _ _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .App _ _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Force _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Delay _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Constr _ _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
  | .Let _ _, _, _ => by
    rw [asymBoolRewriteCase_other _ _ _ _ (by intro _ _ _ h; cases h)]
    exact FactRel.refl _ _ _ _
termination_by scrut => exprSize scrut
decreasing_by
  all_goals (simp only [exprSize, exprSizeList]; omega)

theorem asymBoolRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (asymBoolRewrite Γ e) := by
  unfold asymBoolRewrite
  split
  · exact asymBoolRewriteCase_factRel Γ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Freshness and `FactRel` for `asymBoolWalk` -/

omit sv in
theorem asymBoolList_fresh (Γ : List (VarId × Expr)) (env : List VarId) :
    ∀ (ls : List Expr),
      (∀ a ∈ ls, freshIn env a = true → freshIn env (asymBoolWalk Γ a) = true) →
      freshInList env ls = true → freshInList env (asymBoolList Γ ls) = true
  | [], _, _ => by rw [asymBoolList]; simp [freshInList]
  | a :: as, ha, hf => by
    rw [asymBoolList]
    simp only [freshInList, Bool.and_eq_true] at hf ⊢
    exact ⟨ha a (.head _) hf.1, asymBoolList_fresh Γ env as (fun c hc => ha c (.tail _ hc)) hf.2⟩

omit sv in
theorem asymBoolBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (asymBoolWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (asymBoolWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (asymBoolBindings Γ bindings).1
          (asymBoolWalk (asymBoolBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [asymBoolBindings]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [asymBoolBindings]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    have ih := asymBoolBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((x, asymBoolWalk Γ r) :: dropEnvFact x Γ) (x :: env) hfrest
    rw [freshIn_let_cons, freshIn_let_single]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩, ih⟩

omit sv in
theorem asymBoolWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (asymBoolWalk Γ e) = true
  | .Var _, _, _, hf => by rw [asymBoolWalk]; exact hf
  | .Lit _, _, _, hf => by rw [asymBoolWalk]; exact hf
  | .Builtin _, _, _, hf => by rw [asymBoolWalk]; exact hf
  | .Error, _, _, hf => by rw [asymBoolWalk]; exact hf
  | .Lam x b, Γ, env, hf => by
    rw [asymBoolWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, asymBoolWalk_fresh b (dropEnvFact x Γ) (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [asymBoolWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, asymBoolWalk_fresh b (dropEnvFact x Γ) (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [asymBoolWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨asymBoolWalk_fresh f Γ env hf.1, asymBoolWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [asymBoolWalk]
    simp only [freshIn] at hf ⊢
    exact asymBoolWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [asymBoolWalk]
    simp only [freshIn] at hf ⊢
    exact asymBoolWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [asymBoolWalk]
    simp only [freshIn] at hf ⊢
    exact asymBoolList_fresh Γ env fields (fun c _ hfc => asymBoolWalk_fresh c Γ env hfc) hf
  | .Let bindings body, Γ, env, hf => by
    rw [asymBoolWalk]
    have hbinds := asymBoolBindings_fresh body
      (fun Γ' env' hf' => asymBoolWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => asymBoolWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Case scrut alts, Γ, env, hf => by
    rw [asymBoolWalk]
    apply asymBoolRewrite_fresh Γ
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨asymBoolWalk_fresh scrut Γ env hf.1,
      asymBoolList_fresh Γ env alts (fun c _ hfc => asymBoolWalk_fresh c Γ env hfc) hf.2⟩
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

theorem asymBoolList_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) :
    ∀ (ls : List Expr),
      (∀ c ∈ ls, FactRel G PF Γ c (asymBoolWalk Γ c)) →
      ListRel (FactRel G PF Γ) ls (asymBoolList Γ ls)
  | [], _ => by rw [asymBoolList]; trivial
  | a :: as, h => by
    rw [asymBoolList]
    exact ⟨h a (.head _), asymBoolList_factRel Γ as (fun c hc => h c (.tail _ hc))⟩

theorem asymBoolBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) PF Γ body (asymBoolWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (asymBoolWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (asymBoolWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (asymBoolWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (asymBoolBindings Γ bindings).1
            (asymBoolWalk (asymBoolBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [asymBoolBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [asymBoolBindings]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : dropEnvFact x Γ = Γ :=
      dropEnvFact_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := asymBoolBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, asymBoolWalk Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (asymBoolWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem asymBoolWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (asymBoolWalk Γ e)
  | .Var _, _ => by rw [asymBoolWalk]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [asymBoolWalk]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [asymBoolWalk]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [asymBoolWalk]; exact FactRel.refl _ _ _ _
  | .Lam x b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [asymBoolWalk]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [dropEnvFact_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    exact (asymBoolWalk_factRel b Γ).lam trivial env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [asymBoolWalk]
    cases b with
    | Lam x inner =>
      rw [asymBoolWalk]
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
      rw [dropEnvFact_eq_of_find?_none hf_none, dropEnvFact_eq_of_find?_none hx_none]
      exact (asymBoolWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [asymBoolWalk]
    exact (asymBoolWalk_factRel f Γ).app (asymBoolWalk_factRel a Γ)
  | .Force b, Γ => by
    rw [asymBoolWalk]
    exact (asymBoolWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [asymBoolWalk]
    exact (asymBoolWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [asymBoolWalk]
    exact FactRel.constr (asymBoolList_factRel Γ fields (fun c _ => asymBoolWalk_factRel c Γ))
  | .Let bindings body, Γ => by
    rw [asymBoolWalk]
    have hbinds := asymBoolBindings_factRel body
      (fun Γ' => asymBoolWalk_factRel body Γ')
      (fun Γ' env' hf' => asymBoolWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' => asymBoolWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => asymBoolWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Case scrut alts, Γ => by
    rw [asymBoolWalk]
    have hcase : FactRel (fun _ => True) PF Γ (.Case scrut alts)
        (.Case (asymBoolWalk Γ scrut) (asymBoolList Γ alts)) :=
      FactRel.case (asymBoolWalk_factRel scrut Γ)
        (asymBoolList_factRel Γ alts (fun c _ => asymBoolWalk_factRel c Γ))
    refine hcase.trans (asymBoolRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨asymBoolWalk_fresh scrut Γ env hf.1,
      asymBoolList_fresh Γ env alts (fun c _ hfc => asymBoolWalk_fresh c Γ env hfc) hf.2⟩
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.AsymBoolCase

namespace Moist.Verified.AsymBoolCase

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.AsymBoolCase

/-- Pass W2-M37 (`simplifyAsymBoolCase`) refines its input under every
    semantics variant (`C` and `E`). -/
theorem simplifyAsymBoolCase_refines (e : Expr) :
    MIRCtxRefines e (simplifyAsymBoolCase e) := by
  unfold simplifyAsymBoolCase
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (asymBoolWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.AsymBoolCase
