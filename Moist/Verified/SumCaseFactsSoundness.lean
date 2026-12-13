import Moist.MIR.Optimize.Advanced.SumCaseFacts
import Moist.Verified.RecordsSoundness
import Moist.Verified.ShapesSoundness.Simplify
import Moist.Verified.CaseMerge.Reduce

/-! # Soundness of `simplifySumCaseFacts` (`W2-M18`)

Proves `Moist.Verified.SumCaseFacts.simplifySumCaseFacts_refines`:
`MIRCtxRefines e (simplifySumCaseFacts e)` for every semantics variant (`C` and `E`),
with zero `sorry`, zero `partial def`, and zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts.SumCaseFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR
open Moist.MIR.Advanced (simplifySumCaseFacts walkBinder Shape shapeOf recordFuel recordDepth
  stripLams stripLams_size lambdas exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.SumCaseFacts
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

/-! ## Branch-established sum-type constructor facts -/

abbrev SumFactEntry := VarId × Nat × List VarId

def sumFactVarsBound (env : List VarId) (binders : List VarId) : Prop :=
  ∀ b ∈ binders, (envLookupT env b).isSome = true

def SumFactsBound (S : List SumFactEntry) (env : List VarId) : Prop :=
  ∀ x tag binders, (x, tag, binders) ∈ S →
    (envLookupT env x).isSome = true ∧ sumFactVarsBound env binders

def SumFactHolds (x : VarId) (tag : Nat) (binders : List VarId) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ (ix : Nat) (idxs : List Nat) (vs : List CekValue),
    binders.length = idxs.length ∧ idxs.length = vs.length ∧
    envLookupT env x = some ix ∧
    ρ.lookup (ix + 1) = some (.VConstr tag vs) ∧
    (∀ (j : Nat) b i v, binders[j]? = some b → idxs[j]? = some i → vs[j]? = some v →
      envLookupT env b = some i ∧ ρ.lookup (i + 1) = some v)

def SumFactsHold (S : List SumFactEntry) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ x tag binders, (x, tag, binders) ∈ S → SumFactHolds x tag binders env ρ

variable [sv : Moist.CEK.SemVariant]

def SumCaseFactsHold (Γ : List (VarId × Expr)) (S : List SumFactEntry)
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ SumFactsHold S env ρ

def SumRel (Γ : List (VarId × Expr)) (S : List SumFactEntry) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env → FactsScoped Γ env →
    SumFactsBound S env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (SumCaseFactsHold Γ S env) t t'

/-! ## Environment & fact preservation helpers -/

omit sv in
theorem varId_beq_false_symm {x y : VarId} (h : (x == y) = false) : (y == x) = false := by
  cases hyx : (y == x) with
  | false => rfl
  | true => rw [varId_beq_symm hyx] at h; cases h

omit sv in
theorem SumFactsBound.nil (env : List VarId) : SumFactsBound [] env := by
  intro x tag binders h; cases h

omit sv in
theorem SumFactsHold.nil (env : List VarId) (ρ : CekEnv) : SumFactsHold [] env ρ := by
  intro x tag binders h; cases h

omit sv in
theorem sumFactVarsBound_cons {y : VarId} {env : List VarId} {binders : List VarId}
    (hb : sumFactVarsBound env binders) : sumFactVarsBound (y :: env) binders := by
  intro b hmem
  have hb' := hb b hmem
  rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem SumFactsBound.cons_env {S : List SumFactEntry} {env : List VarId}
    (h : SumFactsBound S env) (y : VarId) : SumFactsBound S (y :: env) := by
  intro x tag binders hmem
  obtain ⟨hx, hf⟩ := h x tag binders hmem
  refine ⟨?_, sumFactVarsBound_cons hf⟩
  rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem SumFactsBound.append_env {S : List SumFactEntry} {env : List VarId}
    (h : SumFactsBound S env) : ∀ more : List VarId, SumFactsBound S (more ++ env)
  | [] => by simpa using h
  | y :: ys => by simpa [List.cons_append] using (SumFactsBound.append_env h ys).cons_env y

omit sv in
theorem SumFactsBound.add {S : List SumFactEntry} {env : List VarId}
    {x : VarId} {tag : Nat} {binders : List VarId}
    (h : SumFactsBound S env) (hx : (envLookupT env x).isSome = true)
    (hf : sumFactVarsBound env binders) : SumFactsBound ((x, tag, binders) :: S) env := by
  intro y t bs hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact ⟨hx, hf⟩
  · exact h y t bs hmem

omit sv in
theorem envLookupT_extend_neq {y x : VarId} {env : List VarId}
    (hx : (envLookupT env x).isSome = true) (hy : (envLookupT env y).isNone = true) :
    (x == y) = false := by
  cases hxy : (x == y) with
  | false => rfl
  | true =>
    rw [envLookupT_congr hxy] at hx
    simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at hx hy
    exact absurd hy hx

omit sv in
theorem dropEnvFact_bound {Γ : List (VarId × Expr)} {env : List VarId} {y : VarId}
    (hk : KeysBound Γ env) (hy : (envLookupT env y).isNone = true) :
    dropEnvFact y Γ = Γ := by
  unfold dropEnvFact
  induction Γ with
  | nil => rfl
  | cons entry rest ih =>
    have hmem : (envLookupT env entry.1).isSome = true := hk entry (.head _)
    have hneq : (entry.1 == y) = false := envLookupT_extend_neq hmem hy
    rw [List.filter_cons_of_pos (by simp [hneq]), ih (fun e he => hk e (.tail _ he))]

omit sv in
theorem dropSumFact_bound {S : List SumFactEntry} {env : List VarId} {y : VarId}
    (hS : SumFactsBound S env) (hy : (envLookupT env y).isNone = true) :
    dropSumFact y S = S := by
  unfold dropSumFact
  induction S with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x, tag, binders⟩ := entry
    obtain ⟨hx, hf⟩ := hS x tag binders (.head _)
    have hxy : (x == y) = false := envLookupT_extend_neq hx hy
    have hm : sumFactMentions y (x, tag, binders) = false := by
      simp only [sumFactMentions, Bool.or_eq_false_iff]
      refine ⟨hxy, ?_⟩
      rw [Bool.eq_false_iff]
      intro hc
      rw [List.contains_iff_exists_mem_beq] at hc
      obtain ⟨b, hb, hby⟩ := hc
      have hfb := envLookupT_extend_neq (hf b hb) hy
      rw [varId_beq_symm hby] at hfb; cases hfb
    rw [List.filter_cons_of_pos (by simp [hm]), ih (fun z t bs hz => hS z t bs (.tail _ hz))]

omit sv in
theorem dropEnvFacts_bound {Γ : List (VarId × Expr)} {env : List VarId}
    (hk : KeysBound Γ env) : ∀ {ys : List VarId},
    (∀ y ∈ ys, (envLookupT env y).isNone = true) → dropEnvFacts ys Γ = Γ := by
  intro ys hy
  unfold dropEnvFacts
  induction Γ with
  | nil => rfl
  | cons entry rest ih =>
    have hmem : (envLookupT env entry.1).isSome = true := hk entry (.head _)
    have hc : ys.contains entry.1 = false := by
      rw [Bool.eq_false_iff]
      intro hcon
      rw [List.contains_iff_exists_mem_beq] at hcon
      obtain ⟨y, hym, hye⟩ := hcon
      have hne := envLookupT_extend_neq hmem (hy y hym)
      rw [hye] at hne; cases hne
    rw [List.filter_cons_of_pos (by simp [hc]), ih (fun e he => hk e (.tail _ he))]

omit sv in
theorem dropSumFacts_bound {S : List SumFactEntry} {env : List VarId}
    (hS : SumFactsBound S env) : ∀ {ys : List VarId},
    (∀ y ∈ ys, (envLookupT env y).isNone = true) → dropSumFacts ys S = S := by
  intro ys hy
  unfold dropSumFacts
  induction S with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x, tag, binders⟩ := entry
    obtain ⟨hx, hf⟩ := hS x tag binders (.head _)
    have hcx : ys.contains x = false := by
      rw [Bool.eq_false_iff]
      intro hcon
      rw [List.contains_iff_exists_mem_beq] at hcon
      obtain ⟨y, hym, hye⟩ := hcon
      have hne := envLookupT_extend_neq hx (hy y hym)
      rw [hye] at hne; cases hne
    have hall : ys.all (fun y => !binders.contains y) = true := by
      rw [List.all_eq_true]
      intro y hym
      rw [Bool.not_eq_true']
      have hyy := hy y hym
      rw [Bool.eq_false_iff]
      intro hc
      rw [List.contains_iff_exists_mem_beq] at hc
      obtain ⟨b, hb, hby⟩ := hc
      have hne := envLookupT_extend_neq (hf b hb) hyy
      rw [varId_beq_symm hby] at hne; cases hne
    rw [List.filter_cons_of_pos (by simp [hcx, hall]), ih (fun z t bs hz => hS z t bs (.tail _ hz))]

omit sv in
theorem SumFactHolds.extend {x : VarId} {tag : Nat} {binders : List VarId} {env : List VarId}
    {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : SumFactHolds x tag binders env ρ) (hb : (envLookupT env x).isSome = true)
    (hfb : sumFactVarsBound env binders) (hy : (envLookupT env y).isNone = true) :
    SumFactHolds x tag binders (y :: env) (ρ.extend w) := by
  have stepVar : ∀ {z : VarId} {iz : Nat}, (envLookupT env z).isSome = true →
      envLookupT env z = some iz → envLookupT (y :: env) z = some (iz + 1) := by
    intro z iz hzs hz
    have hne := envLookupT_extend_neq hzs hy
    rw [envLookupT_cons_neq y z env (varId_beq_false_symm hne), hz]; rfl
  obtain ⟨ix, idxs, vs, hlen1, hlen2, hix, hvx, hget⟩ := h
  refine ⟨ix + 1, idxs.map (· + 1), vs, by simp [hlen1], by simp [hlen2], stepVar hb hix, hvx, ?_⟩
  intro j b i v hbj hij hvj
  rw [List.getElem?_map] at hij
  cases hij' : idxs[j]? with
  | none => rw [hij'] at hij; cases hij
  | some i' =>
    rw [hij'] at hij; simp only [Option.map_some, Option.some.injEq] at hij
    subst hij
    obtain ⟨hlook, hval⟩ := hget j b i' v hbj hij' hvj
    have hmem := List.mem_of_getElem? hbj
    exact ⟨stepVar (hfb b hmem) hlook, hval⟩

omit sv in
theorem SumFactsHold.extend {S : List SumFactEntry} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (w : CekValue) (h : SumFactsHold S env ρ)
    (hS : SumFactsBound S env) (hy : (envLookupT env y).isNone = true) :
    SumFactsHold S (y :: env) (ρ.extend w) := by
  intro x tag binders hmem
  obtain ⟨hx, hf⟩ := hS x tag binders hmem
  exact (h x tag binders hmem).extend w hx hf hy

omit sv in
theorem SumFactsHold.add {S : List SumFactEntry} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {tag : Nat} {binders : List VarId} (h : SumFactsHold S env ρ)
    (hxf : SumFactHolds x tag binders env ρ) : SumFactsHold ((x, tag, binders) :: S) env ρ := by
  intro y t bs hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact hxf
  · exact h y t bs hmem

theorem SumCaseFactsHold.extend {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : SumCaseFactsHold Γ S env ρ) (hS : SumFactsBound S env)
    (hy : (envLookupT env y).isNone = true) (hnone : Γ.find? (fun e => e.1 == y) = none) :
    SumCaseFactsHold Γ S (y :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.extend w hS hy⟩

omit sv in
theorem FactsHold.extendAll_distinct {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} :
    ∀ (names : List VarId) (vals : List CekValue) {env : List VarId} {ρ : CekEnv},
      names.length = vals.length → NamesDistinct names → KeysBound Γ env →
      (∀ z ∈ names, envLookupT env z = none) →
      FactsHold P Γ env ρ →
      FactsHold P Γ (names.reverse ++ env) (extendAll ρ vals)
  | [], [], _, _, _, _, _, _, h => by simpa using h
  | y :: ys, v :: vs, env, ρ, hlen, hdist, hk, hout, h => by
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, extendAll]
    have hy : (envLookupT env y).isNone = true := by rw [hout y (.head _)]; rfl
    have hnone : Γ.find? (fun e => e.1 == y) = none := find?_none_of_unbound hk hy
    have hk' := hk.cons y
    have hout' : ∀ z ∈ ys, envLookupT (y :: env) z = none := by
      intro z hz
      rw [envLookupT_cons]
      have hyz : (y == z) = false := by
        cases h' : (y == z) with
        | false => rfl
        | true =>
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
          have := hdist 0 (j + 1) y ys[j] rfl (by simp [hj]) h'
          omega
      simp only [hyz, Bool.false_eq_true, if_false]
      rw [hout z (.tail _ hz)]; rfl
    exact FactsHold.extendAll_distinct ys vs (by simpa using hlen) hdist.tail hk' hout'
      (h.extend v hnone)
  | [], _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen

omit sv in
theorem SumFactsHold.extendAll_distinct {S : List SumFactEntry} :
    ∀ (names : List VarId) (vals : List CekValue) {env : List VarId} {ρ : CekEnv},
      names.length = vals.length → NamesDistinct names → SumFactsBound S env →
      (∀ z ∈ names, envLookupT env z = none) →
      SumFactsHold S env ρ →
      SumFactsHold S (names.reverse ++ env) (extendAll ρ vals)
  | [], [], _, _, _, _, _, _, h => by simpa using h
  | y :: ys, v :: vs, env, ρ, hlen, hdist, hS, hout, h => by
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, extendAll]
    have hy : (envLookupT env y).isNone = true := by rw [hout y (.head _)]; rfl
    have hS' := hS.cons_env y
    have hout' : ∀ z ∈ ys, envLookupT (y :: env) z = none := by
      intro z hz
      rw [envLookupT_cons]
      have hyz : (y == z) = false := by
        cases h' : (y == z) with
        | false => rfl
        | true =>
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
          have := hdist 0 (j + 1) y ys[j] rfl (by simp [hj]) h'
          omega
      simp only [hyz, Bool.false_eq_true, if_false]
      rw [hout z (.tail _ hz)]; rfl
    exact SumFactsHold.extendAll_distinct ys vs (by simpa using hlen) hdist.tail hS' hout'
      (h.extend v hS hy)
  | [], _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen

omit sv in
theorem SumFactHolds.congr {x x' : VarId} {tag : Nat} {binders : List VarId}
    {env : List VarId} {ρ : CekEnv}
    (hxx : (x == x') = true) (h : SumFactHolds x tag binders env ρ) :
    SumFactHolds x' tag binders env ρ := by
  have hcongr := envLookupT_congr hxx env
  obtain ⟨ix, idxs, vs, h1, h2, hix, hvx, hget⟩ := h
  exact ⟨ix, idxs, vs, h1, h2, by rw [← hcongr]; exact hix, hvx, hget⟩

omit sv in
theorem lookupSumFact_holds {S : List SumFactEntry} {x : VarId}
    {tag : Nat} {binders : List VarId} {env : List VarId} {ρ : CekEnv}
    (hlook : lookupSumFact S x = some (tag, binders)) (hS : SumFactsHold S env ρ) :
    SumFactHolds x tag binders env ρ := by
  unfold lookupSumFact at hlook
  cases hf : S.find? (fun entry => entry.1 == x) with
  | none => rw [hf] at hlook; cases hlook
  | some entry =>
    rw [hf] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
    rcases entry with ⟨y, t, bs⟩
    dsimp only at hlook
    cases hlook
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (y == x) = true := by simpa using List.find?_some hf
    exact (hS y tag binders hmem).congr hbeq

omit sv in
theorem lookupSumFact_bound {S : List SumFactEntry} {x : VarId}
    {tag : Nat} {binders : List VarId} {env : List VarId}
    (hlook : lookupSumFact S x = some (tag, binders)) (hS : SumFactsBound S env) :
    (envLookupT env x).isSome = true ∧ sumFactVarsBound env binders := by
  unfold lookupSumFact at hlook
  cases hf : S.find? (fun entry => entry.1 == x) with
  | none => rw [hf] at hlook; cases hlook
  | some entry =>
    rw [hf] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
    rcases entry with ⟨y, t, bs⟩
    dsimp only at hlook
    cases hlook
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (y == x) = true := by simpa using List.find?_some hf
    obtain ⟨hx, hf'⟩ := hS y tag binders hmem
    exact ⟨by rw [← envLookupT_congr hbeq]; exact hx, hf'⟩

/-! ## Basic SumRel combinators -/

theorem SumRel.refl (Γ : List (VarId × Expr)) (S : List SumFactEntry) (e : Expr) :
    SumRel Γ S e e :=
  fun _ t _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem SumRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr} (h : SumRel Γ [] e e') :
    FactRel (fun _ => True) PF Γ e e' := by
  intro env t _ hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs (SumFactsBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, SumFactsHold.nil env ρ⟩⟩

theorem SumRel.trans {Γ : List (VarId × Expr)} {S : List SumFactEntry} {a b c : Expr}
    (h₁ : SumRel Γ S a b) (h₂ : SumRel Γ S b c)
    (hfr : ∀ env, freshIn env a = true → freshIn env b = true) :
    SumRel Γ S a c := by
  intro env t hd hf hk hs hS hlow
  obtain ⟨t', ht', r₁⟩ := h₁ env t hd hf hk hs hS hlow
  obtain ⟨t'', ht'', r₂⟩ := h₂ env t' hd (hfr env hf) hk hs hS ht'
  exact ⟨t'', ht'', r₁.trans r₂⟩

theorem SumRel.congr_left {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {e₀ e e' : Expr} (h : SumRel Γ S e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : SumRel Γ S e e' := by
  intro env t hd hf hk hs hS ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hs hS ht

theorem SumRel.congr_right {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {e e₀ e' : Expr} (h : SumRel Γ S e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : SumRel Γ S e e' := by
  intro env t hd hf hk hs hS ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs hS ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem SumRel.lam {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {b b' : Expr} (h : SumRel Γ S b b') :
    SumRel Γ S (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hs hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hS' := hS.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb hd' hfresh.2 hk' hs' hS' htb
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => SumCaseFactsHold.extend v hF hS hfresh.1 hnone) (by simpa using hr)

theorem SumRel.delay {Γ : List (VarId × Expr)} {S : List SumFactEntry} {b b' : Expr}
    (h : SumRel Γ S b b') : SumRel Γ S (.Delay b) (.Delay b') := by
  intro env t hd hfresh hk hs hS hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hS htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem SumRel.force {Γ : List (VarId × Expr)} {S : List SumFactEntry} {b b' : Expr}
    (h : SumRel Γ S b b') : SumRel Γ S (.Force b) (.Force b') := by
  intro env t hd hfresh hk hs hS hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hS htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem SumRel.app {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {f f' a a' : Expr} (hf : SumRel Γ S f f') (ha : SumRel Γ S a a') :
    SumRel Γ S (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hs hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hs hS htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hs hS hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem SumRel.list {Γ : List (VarId × Expr)} {S : List SumFactEntry} :
    ∀ {es es' : List Expr}, ListRel (SumRel Γ S) es es' →
      ∀ env ts, EnvDistinct env → freshInList env es = true → KeysBound Γ env →
        FactsScoped Γ env → SumFactsBound S env → MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (SumCaseFactsHold Γ S env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hd, hfresh, hk, hs, hS, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hd hfresh.1 hk hs hS he
        obtain ⟨tes', htes', hrs⟩ := SumRel.list h.2 env tes hd hfresh.2 hk hs hS hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem SumRel.constr {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {tag : Nat} {es es' : List Expr} (h : ListRel (SumRel Γ S) es es') :
    SumRel Γ S (.Constr tag es) (.Constr tag es') := by
  intro env t hd hfresh hk hs hS hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := SumRel.list h env ts hd hfresh hk hs hS hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem SumRel.case {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {s s' : Expr} {alts alts' : List Expr}
    (hs : SumRel Γ S s s') (halts : ListRel (SumRel Γ S) alts alts') :
    SumRel Γ S (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hd hfresh.1 hk hsc hS hts
  obtain ⟨talts', htalts', hra⟩ := SumRel.list halts env talts hd hfresh.2 hk hsc hS htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

theorem SumRel.fix_lam {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {f x : VarId} {b b' : Expr} (h : SumRel Γ S b b') :
    SumRel Γ S (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hf, hx, hb⟩ := hfresh
  let s : VarId := ⟨envMax env + maxUidExpr b + maxUidExpr (expandFix b) +
    maxUidExpr (expandFix b') + f.uid + x.uid + 1, .source, "s"⟩
  have hs_env : envLookupT env s = none := envLookupT_none_of_gt env s (by simp [s]; omega)
  have hs_b : (freeVars (expandFix b)).contains s = false := maxUidExpr_fresh _ _ (by simp [s]; omega)
  have hs_b' : (freeVars (expandFix b')).contains s = false := maxUidExpr_fresh _ _ (by simp [s]; omega)
  rw [lowerTotalExpr_fix_lam_with_fresh env f x b s hs_b] at hlow
  cases htb : lowerTotal (x :: f :: s :: env) (expandFix b) with
  | none => rw [htb] at hlow; cases hlow
  | some tb =>
    rw [htb] at hlow; cases hlow
    have hfs : (f == s) = false := by rw [VarId.beq_false_iff]; right; simp [s]; omega
    have hxs : (x == s) = false := by rw [VarId.beq_false_iff]; right; simp [s]; omega
    have hf' : (envLookupT (s :: env) f).isNone = true := by
      rw [envLookupT_cons]
      have : (s == f) = false := varId_beq_false_symm hfs
      simp only [this, Bool.false_eq_true, if_false]; simpa using hf
    have hx' : (envLookupT (f :: s :: env) x).isNone = true := by
      have hsx : (s == x) = false := varId_beq_false_symm hxs
      have hx2 := hx
      rw [envLookupT_cons] at hx2 ⊢
      split
      · rename_i hfx; simp [hfx] at hx2
      · rename_i hfx
        simp only [hfx, Bool.false_eq_true, if_false, Option.isNone_map] at hx2 ⊢
        rw [envLookupT_cons]
        simp only [hsx, Bool.false_eq_true, if_false, Option.isNone_map]; exact hx2
    obtain ⟨hd₁, hk₁, hs₁, hn₁⟩ := enter_binder (x := s) hd hk hsc (by simp [hs_env])
    obtain ⟨hd₂, hk₂, hs₂, hn₂⟩ := enter_binder hd₁ hk₁ hs₁ hf'
    obtain ⟨hd₃, hk₃, hs₃, hn₃⟩ := enter_binder hd₂ hk₂ hs₂ hx'
    have hS₁ := hS.cons_env s
    have hS₂ := hS₁.cons_env f
    have hS₃ := hS₂.cons_env x
    have hfresh₃ : freshIn (x :: f :: s :: env) b = true := by
      refine freshIn_avoids b hb ?_
      intro y hy
      rw [envLookupT_cons] at hy ⊢
      split
      · simp
      · rename_i hxy
        simp only [hxy, Bool.false_eq_true, if_false, Option.isSome_map] at hy ⊢
        rw [envLookupT_cons] at hy ⊢
        split
        · simp
        · rename_i hfy
          simp only [hfy, Bool.false_eq_true, if_false, Option.isSome_map] at hy ⊢
          rw [envLookupT_cons] at hy
          split at hy
          · rename_i hsy
            right
            have := (VarId.beq_true_iff s y).mp hsy
            simp [s] at this; omega
          · left; simpa using hy
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hd₃ hfresh₃ hk₃ hs₃ hS₃ htb
    refine ⟨fixLamWrapUplc tb', ?_, ?_⟩
    · rw [lowerTotalExpr_fix_lam_with_fresh env f x b' s hs_b']
      change (lowerTotalExpr (x :: f :: s :: env) b').map fixLamWrapUplc = _
      rw [htb']; rfl
    · have cb := MIR.lowerTotalExpr_closedAt htb
      have cb' := MIR.lowerTotalExpr_closedAt htb'
      simp only [List.length_cons] at cb cb'
      apply fixLamWrapUplc_factRefines (by simpa [Nat.add_assoc] using cb)
        (by simpa [Nat.add_assoc] using cb')
      simp only [List.length_cons] at hr
      apply hr.mono
      rintro ρ ⟨ρ₀, v₁, v₂, v₃, hF, rfl⟩
      exact SumCaseFactsHold.extend v₃
        (SumCaseFactsHold.extend v₂
          (SumCaseFactsHold.extend v₁ hF hS (by simp [hs_env]) hn₁)
          hS₁ hf' hn₂)
        hS₂ hx' hn₃

omit sv in
private theorem isNone_of_cons_isNone {y z : VarId} {env : List VarId}
    (h : (envLookupT (y :: env) z).isNone = true) : (envLookupT env z).isNone = true := by
  rw [envLookupT_cons] at h
  split at h
  · cases h
  · simpa [Option.isNone_map] using h

theorem SumRel.lam_drop {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {b b' : Expr} (h : SumRel (dropEnvFact x Γ) (dropSumFact x S) b b') :
    SumRel Γ S (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hs hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hk_eq := dropEnvFact_bound hk hfresh.1
  have hS_eq := dropSumFact_bound hS hfresh.1
  have hS' := hS.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb hd' hfresh.2 (by rw [hk_eq]; exact hk')
    (by rw [hk_eq]; exact hs') (by rw [hS_eq]; exact hS') htb
  rw [hk_eq, hS_eq] at hr
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => SumCaseFactsHold.extend v hF hS hfresh.1 hnone) (by simpa using hr)

theorem SumRel.fix_lam_drop {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {f x : VarId} {b b' : Expr}
    (h : SumRel (dropEnvFact x (dropEnvFact f Γ)) (dropSumFact x (dropSumFact f S)) b b') :
    SumRel Γ S (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx_none : (envLookupT env x).isNone = true := isNone_of_cons_isNone hfresh.2.1
  have hk_eq : dropEnvFact x (dropEnvFact f Γ) = Γ := by
    rw [dropEnvFact_bound hk hfresh.1, dropEnvFact_bound hk hfx_none]
  have hS_eq : dropSumFact x (dropSumFact f S) = S := by
    rw [dropSumFact_bound hS hfresh.1, dropSumFact_bound hS hfx_none]
  rw [hk_eq, hS_eq] at h
  exact SumRel.fix_lam h env t hd (by simp [freshIn, hfresh.1, hfresh.2.1, hfresh.2.2]) hk hsc hS hlow

theorem SumRel.let_single_drop {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {er : Bool} {r r' body body' : Expr}
    (hr : SumRel Γ S r r')
    (hfr' : ∀ env, freshIn env r = true → freshIn env r' = true)
    (hbody : SumRel ((x, r') :: dropEnvFact x Γ) (dropSumFact x S) body body') :
    SumRel Γ S (.Let [(x, r, er)] body) (.Let [(x, r', er)] body') := by
  intro env t hd hfresh hk hsc hS hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc hS htr
  have hk_eq := dropEnvFact_bound hk hx
  have hS_eq := dropSumFact_bound hS hx
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hsc.push (by simp [htr'])
  have hS' := hS.cons_env x
  have hk'' : KeysBound ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hk'
  have hs'' : FactsScoped ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hs'
  have hS'' : SumFactsBound (dropSumFact x S) (x :: env) := by rw [hS_eq]; exact hS'
  obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk'' hs'' hS'' htb
  rw [hk_eq, hS_eq] at hrb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb hrb
  have hrhs : FactRefines env.length (SumCaseFactsHold Γ S env)
      (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have hbd : FactRefines env.length (SumCaseFactsHold Γ S env)
      (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩, hF.2.extend v hS hx⟩
  exact hrhs.trans hbd

/-! ## Freshness preservation -/

section Freshness
omit sv

theorem freshIn_foldl_app_vars (env : List VarId) :
    ∀ (binders : List VarId) (fn : Expr),
      freshIn env fn = true → freshIn env (binders.foldl (fun f b => .App f (.Var b)) fn) = true
  | [], _, h => h
  | b :: bs, fn, h => by
    simp only [List.foldl_cons]
    exact freshIn_foldl_app_vars env bs (.App fn (.Var b)) (by simp [freshIn, h])

mutual
  theorem sumCaseWalk_fresh (base : Nat) :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (S : List SumFactEntry) (env : List VarId),
        freshIn env e = true → freshIn env (sumCaseWalk base Γ S e) = true
    | .Var _, _, _, _, hf => by unfold sumCaseWalk; exact hf
    | .Lit _, _, _, _, hf => by unfold sumCaseWalk; exact hf
    | .Builtin _, _, _, _, hf => by unfold sumCaseWalk; exact hf
    | .Error, _, _, _, hf => by unfold sumCaseWalk; exact hf
    | .Lam x b, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_5]
      split
      · simp only [freshIn, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, sumCaseWalk_fresh base b _ _ (x :: env) hf.2⟩
      · exact hf
    | .Fix x b, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_6]
      split
      · simp only [freshIn, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, sumCaseWalk_fresh base b _ _ (x :: env) hf.2⟩
      · exact hf
    | .App f a, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_7]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨sumCaseWalk_fresh base f Γ S env hf.1,
        sumCaseWalk_fresh base a Γ S env hf.2⟩
    | .Force b, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_8]
      simp only [freshIn] at hf ⊢
      exact sumCaseWalk_fresh base b Γ S env hf
    | .Delay b, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_9]
      simp only [freshIn] at hf ⊢
      exact sumCaseWalk_fresh base b Γ S env hf
    | .Constr tag fields, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_10]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact sumCaseWalk_fresh base c Γ S env (hf c hc)
    | .Let bindings body, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_11]
      have hbf := sumCaseBindings_fresh base body
        (fun Γ' S' env' hfb => sumCaseWalk_fresh base body Γ' S' env' hfb)
        bindings Γ S env hf
      split
      · rename_i hempty
        simp only [List.isEmpty_iff] at hempty
        rw [hempty, freshIn_let_nil] at hbf
        exact hbf
      · exact hbf
    | .Case scrut alts, Γ, S, env, hf => by
      rw [sumCaseWalk.eq_def]
      dsimp only
      simp only [freshIn, Bool.and_eq_true] at hf
      have hsc := sumCaseWalk_fresh base scrut Γ S env hf.1
      split
      · rename_i x _
        split
        · rename_i tag binders _
          split
          · rename_i alt hget
            have hmem : alt ∈ alts := List.mem_of_getElem? hget
            exact freshIn_foldl_app_vars env binders _
              (sumCaseWalk_fresh base alt Γ S env (freshInList_iff.mp hf.2 alt hmem))
          · simp [freshIn]
        · split
          · simp only [freshIn, Bool.and_eq_true]
            exact ⟨hsc, sumCaseAlts_fresh base Γ S x _ 0 env alts hf.2⟩
          · simp only [freshIn, Bool.and_eq_true]
            exact ⟨hsc, sumCaseList_fresh base Γ S env alts hf.2⟩
      · simp only [freshIn, Bool.and_eq_true]
        exact ⟨hsc, sumCaseList_fresh base Γ S env alts hf.2⟩
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  theorem sumCaseList_fresh (base : Nat) (Γ : List (VarId × Expr)) (S : List SumFactEntry)
      (env : List VarId) :
      ∀ (alts : List Expr),
        freshInList env alts = true → freshInList env (sumCaseList base Γ S alts) = true
    | [], hf => by rw [sumCaseList]; exact hf
    | alt :: rest, hf => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [sumCaseList]
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sumCaseWalk_fresh base alt Γ S env hf.1, sumCaseList_fresh base Γ S env rest hf.2⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem sumCaseAlts_fresh (base : Nat) (Γ : List (VarId × Expr)) (S : List SumFactEntry)
      (x : VarId) (sh : Shape) (tag : Nat) (env : List VarId) :
      ∀ (alts : List Expr),
        freshInList env alts = true → freshInList env (sumCaseAlts base Γ S x sh tag alts) = true
    | [], hf => by rw [sumCaseAlts]; exact hf
    | alt :: rest, hf => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [sumCaseAlts]
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sumCaseAlt_fresh base Γ S x sh tag env alt hf.1,
        sumCaseAlts_fresh base Γ S x sh (tag + 1) env rest hf.2⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem sumCaseAlt_fresh (base : Nat) (Γ : List (VarId × Expr)) (S : List SumFactEntry)
      (x : VarId) (sh : Shape) (tag : Nat) (env : List VarId) (alt : Expr)
      (hf : freshIn env alt = true) :
      freshIn env (sumCaseAlt base Γ S x sh tag alt) = true := by
    rw [sumCaseAlt]
    split
    · rename_i shapes _
      split
      · rename_i binders body hstrip
        obtain ⟨hspec, _⟩ := stripLams_spec shapes.length alt binders body hstrip
        split
        · rw [hspec, freshIn_lambdas] at hf
          obtain ⟨hbind, hfb⟩ := hf
          have hle : exprSize body ≤ exprSize alt := by
            have := (stripLams_size _ _ _ _ hstrip).2; omega
          have hfb' := sumCaseWalk_fresh base body (dropEnvFacts binders Γ)
            ((x, tag, binders) :: dropSumFacts binders S) (binders.reverse ++ env) hfb
          exact (freshIn_lambdas binders _ env).mpr ⟨hbind, hfb'⟩
        · exact sumCaseWalk_fresh base alt Γ S env hf
      · exact sumCaseWalk_fresh base alt Γ S env hf
    · exact sumCaseWalk_fresh base alt Γ S env hf
  termination_by (exprSize alt, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.right _ (by omega)
      | (rcases Nat.lt_or_eq_of_le (by assumption) with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem sumCaseBindings_fresh (base : Nat) (body : Expr)
      (hb : ∀ (Γ' : List (VarId × Expr)) (S' : List SumFactEntry) (env' : List VarId),
        freshIn env' body = true → freshIn env' (sumCaseWalk base Γ' S' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (S : List SumFactEntry) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (sumCaseBindings base Γ S bindings).1
          (sumCaseWalk base (sumCaseBindings base Γ S bindings).2.1
            (sumCaseBindings base Γ S bindings).2.2 body)) = true
    | [], Γ, S, env, hf => by
      rw [sumCaseBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ S env hf
    | (x, r, er) :: rest, Γ, S, env, hf => by
      rw [sumCaseBindings]
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hx⟩, hfrest⟩ := hf
      have ih := sumCaseBindings_fresh base body hb rest
        ((x, sumCaseWalk base Γ S r) :: dropEnvFact x Γ) (dropSumFact x S) (x :: env) hfrest
      exact ⟨⟨sumCaseWalk_fresh base r Γ S env hfr, hx⟩, ih⟩
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

end Freshness

/-! ## Inner Case Rewrites -/

omit sv in
theorem lowerTotalExpr_foldl_app_vars (env : List VarId) :
    ∀ (binders : List VarId) (idxs : List Nat) (fn : Expr) (tfn : Term),
      binders.length = idxs.length →
      (∀ (j : Nat) b i, binders[j]? = some b → idxs[j]? = some i → envLookupT env b = some i) →
      lowerTotalExpr env fn = some tfn →
      lowerTotalExpr env (binders.foldl (fun f b => .App f (.Var b)) fn) =
        some ((idxs.map (fun i => Term.Var (i + 1))).foldl Term.Apply tfn)
  | [], [], fn, tfn, _, _, hfn => by simpa using hfn
  | b :: bs, i :: is', fn, tfn, hlen, hlook, hfn => by
    simp only [List.foldl_cons, List.map_cons]
    have hbi := hlook 0 b i rfl rfl
    have hnext : lowerTotalExpr env (.App fn (.Var b)) = some (.Apply tfn (.Var (i + 1))) := by
      rw [MIR.lowerTotalExpr_app, hfn, lowerTotalExpr_var, hbi]; rfl
    exact lowerTotalExpr_foldl_app_vars env bs is' (.App fn (.Var b)) (.Apply tfn (.Var (i + 1)))
      (by simpa using hlen) (fun j b' i' hb hi => hlook (j + 1) b' i' (by simpa using hb) (by simpa using hi))
      hnext
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

theorem obs_applyArg_varArgs {ρ : CekEnv} {π : Stack} {talt talt' : Term}
    {idxs : List Nat} {vs : List CekValue}
    (hlen : idxs.length = vs.length)
    (hlook : ∀ (j : Nat) i v, idxs[j]? = some i → vs[j]? = some v → ρ.lookup (i + 1) = some v)
    (href : ObsRefines (.compute (vs.map Frame.applyArg ++ π) ρ talt)
                       (.compute (vs.map Frame.applyArg ++ π) ρ talt')) :
    ObsRefines (.compute (vs.map Frame.applyArg ++ π) ρ talt)
               (.compute π ρ ((idxs.map (fun i => Term.Var (i + 1))).foldl Term.Apply talt')) := by
  let argTerms := idxs.map (fun i => Term.Var (i + 1))
  have hsteps : ∀ a ∈ argTerms, ∀ π₀, step (.compute π₀ ρ a) = .ret π₀ (MIR.valueOf ρ a) := by
    intro a ha π₀
    rw [List.mem_map] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hlt : j < vs.length := by omega
    have hv := hlook j i vs[j] (by rw [List.getElem?_eq_getElem hj, hji]) (List.getElem?_eq_getElem hlt)
    simp [step, MIR.valueOf, hv]
  have hvals : argTerms.map (MIR.valueOf ρ) = vs := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    simp only [argTerms, List.getElem?_map]
    cases hi : idxs[j]? with
    | none =>
      have hv : vs[j]? = none := by rw [List.getElem?_eq_none_iff] at hi ⊢; omega
      rw [hv]; rfl
    | some i =>
      have hlt : j < vs.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      have hv : vs[j]? = some vs[j] := List.getElem?_eq_getElem hlt
      rw [hv]
      simp only [Option.map_some, MIR.valueOf, hlook j i vs[j] hi hv, Option.getD_some]
  have hcomp := CaseMerge.obs_compute_of_returns
    (CaseMerge.obs_applyArg_arg (ρ := ρ) argTerms hsteps (L := π) (R := π)
      (fun u => CaseMerge.obsRefines_refl (.ret π u))) ρ talt'
  rw [hvals] at hcomp
  have hfold := CaseMerge.steps_foldl_apply (ρ := ρ) argTerms talt' π
  have hright : ObsRefines (.compute (argTerms.map (fun a => Frame.arg a ρ) ++ π) ρ talt')
      (.compute π ρ (argTerms.foldl Term.Apply talt')) :=
    ⟨fun ⟨v, hv⟩ => by
       rw [← hfold] at hv
       exact ⟨v, (AdvancedRefinement.reaches_after_prefix argTerms.length rfl).mpr hv⟩,
     fun h => by
       rw [← hfold] at h
       exact (AdvancedRefinement.reaches_after_prefix argTerms.length rfl).mpr h⟩
  exact CaseMerge.obsRefines_trans href (CaseMerge.obsRefines_trans hcomp hright)

theorem case_var_sumFact_some_sumRel {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {tag : Nat} {binders : List VarId} {alts : List Expr} {alt alt' : Expr}
    (hlook : lookupSumFact S x = some (tag, binders))
    (hget : alts[tag]? = some alt)
    (halt : SumRel Γ S alt alt') :
    SumRel Γ S (.Case (.Var x) alts) (binders.foldl (fun f b => .App f (.Var b)) alt') := by
  intro env tm hd hfresh hk hsc hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hidx := lowerTotalExprList_index htalts
  have hlt : tag < talts.length := by rw [hidx.1]; exact (List.getElem?_eq_some_iff.mp hget).1
  have htget : talts[tag]? = some talts[tag] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
  have halt_low : lowerTotalExpr env alt = some talts[tag] := hidx.2 tag alt talts[tag] hget htget
  have hfa : freshIn env alt = true := freshInList_iff.mp hfresh.2 alt (List.mem_of_getElem? hget)
  obtain ⟨_, hvb⟩ := lookupSumFact_bound hlook hS
  have hidxs : ∃ idxs : List Nat, binders.length = idxs.length ∧
      ∀ (j : Nat) b i, binders[j]? = some b → idxs[j]? = some i → envLookupT env b = some i := by
    clear hlow htalts hidx hlt htget halt_low hfa hfresh halt hlook hget
    induction binders with
    | nil => exact ⟨[], rfl, fun j b i hb _ => by simp at hb⟩
    | cons b bs ih =>
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hvb b (.head _))
      obtain ⟨is', hlen', hlook'⟩ := ih (fun z hz => hvb z (.tail _ hz))
      refine ⟨i :: is', by simp [hlen'], fun j b' i' hb hi' => ?_⟩
      cases j with
      | zero => simp at hb hi'; subst hb hi'; exact hi
      | succ j => exact hlook' j b' i' (by simpa using hb) (by simpa using hi')
  obtain ⟨idxs, hlen_bi, hlook_bi⟩ := hidxs
  obtain ⟨talt', htalt', hralt⟩ := halt env talts[tag] hd hfa hk hsc hS halt_low
  have hlow' := lowerTotalExpr_foldl_app_vars env binders idxs alt' talt' hlen_bi hlook_bi htalt'
  refine ⟨_, hlow', ?_⟩
  intro ρ π henv hlenρ hπ hF
  obtain ⟨ix', idxs', vs, hlen1, hlen2, hix', hvx, hget'⟩ := lookupSumFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hidxs_eq : idxs' = idxs := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < binders.length
    · have hb : binders[j]? = some binders[j] := List.getElem?_eq_getElem hj
      have hi1 : idxs'[j]? = some idxs'[j] := List.getElem?_eq_getElem (by omega)
      have hi2 : idxs[j]? = some idxs[j] := List.getElem?_eq_getElem (by omega)
      have hv : vs[j]? = some vs[j] := List.getElem?_eq_getElem (by omega)
      have h1 := (hget' j binders[j] idxs'[j] vs[j] hb hi1 hv).1
      have h2 := hlook_bi j binders[j] idxs[j] hb hi2
      rw [h1] at h2; injection h2 with h2eq; rw [hi1, hi2, h2eq]
    · have h1 : idxs'[j]? = none := by rw [List.getElem?_eq_none_iff]; omega
      have h2 : idxs[j]? = none := by rw [List.getElem?_eq_none_iff]; omega
      rw [h1, h2]
  subst hidxs_eq
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) =
      .compute (vs.map Frame.applyArg ++ π) ρ talts[tag] := by
    simp [steps, step, hvx, htget]
  refine obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_refl _) ?_
  have hfields : ValueListWellFormed vs := by
    have hvwf := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
      (by have := envLookupT_bound env x ix hix; omega)
    obtain ⟨w, hlk, hwf⟩ := hvwf
    rw [hvx] at hlk; cases hlk
    cases hwf with | vconstr _ hfs => exact hfs
  have href := hralt ρ (vs.map Frame.applyArg ++ π) henv hlenρ
    (stackWellFormed_applyArgs hfields hπ) hF
  exact obs_applyArg_varArgs hlen2 (fun j i v hi hv => by
    have hlt' : j < binders.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
    exact (hget' j binders[j] i v (List.getElem?_eq_getElem hlt') hi hv).2) href

theorem case_var_sumFact_none_sumRel {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {tag : Nat} {binders : List VarId} {alts : List Expr}
    (hlook : lookupSumFact S x = some (tag, binders))
    (hget : alts[tag]? = none) :
    SumRel Γ S (.Case (.Var x) alts) .Error := by
  intro env tm hd _ _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hidx := lowerTotalExprList_index htalts
  have htget : talts[tag]? = none := by
    rw [List.getElem?_eq_none_iff] at hget ⊢; omega
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', _, _, _, _, hix', hvx, _⟩ := lookupSumFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
    simp [steps, step, hvx, htget]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_of_steps 1 rfl) (obsRefines_refl _)

/-! ## Outer Case Sum-Fact Propagation -/

omit sv in
theorem namesDistinctBool_spec : ∀ {names : List VarId},
    namesDistinctBool names = true → NamesDistinct names
  | [], _ => fun i _ a _ ha _ _ => by simp at ha
  | y :: ys, h => by
    simp only [namesDistinctBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hnot, hrest⟩ := h
    have ih := namesDistinctBool_spec hrest
    intro i j a b ha hb hab
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
        exfalso
        have hmem := List.mem_of_getElem? (by simpa using hb : ys[j']? = some b)
        have hcon : ys.contains y = true := by
          rw [List.contains_iff_exists_mem_beq]; exact ⟨b, hmem, hab⟩
        rw [hcon] at hnot; cases hnot
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
        exfalso
        have hmem := List.mem_of_getElem? (by simpa using ha : ys[i']? = some a)
        have hcon : ys.contains y = true := by
          rw [List.contains_iff_exists_mem_beq]; exact ⟨a, hmem, varId_beq_symm hab⟩
        rw [hcon] at hnot; cases hnot
      | succ j' =>
        have := ih i' j' a b (by simpa using ha) (by simpa using hb) hab; omega

omit sv in
theorem freshIn_lambdas_unbound : ∀ (binders : List VarId) (body : Expr) (env : List VarId),
    freshIn env (lambdas binders body) = true → ∀ b ∈ binders, (envLookupT env b).isNone = true
  | [], _, _, _, _, h => by cases h
  | y :: ys, body, env, hf, b, hmem => by
    simp only [lambdas, freshIn, Bool.and_eq_true] at hf
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hf.1
    · exact isNone_of_cons_isNone (freshIn_lambdas_unbound ys body (y :: env) hf.2 b hmem)

omit sv in
theorem KeysBound.cons_env {Γ : List (VarId × Expr)} {env : List VarId} (h : KeysBound Γ env)
    (y : VarId) : KeysBound Γ (y :: env) :=
  fun entry hm => by
    have := h entry hm
    rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem KeysBound.append_env {Γ : List (VarId × Expr)} {env : List VarId} (h : KeysBound Γ env) :
    ∀ names : List VarId, KeysBound Γ (names ++ env)
  | [] => by simpa using h
  | y :: ys => by simpa [List.cons_append] using KeysBound.cons_env (KeysBound.append_env h ys) y

omit sv in
theorem FactsScoped.append_env_unbound {Γ : List (VarId × Expr)}
    (names : List VarId) {env : List VarId}
    (hk : KeysBound Γ env) (hs : FactsScoped Γ env)
    (hu : ∀ z ∈ names, (envLookupT env z).isNone = true) :
    FactsScoped Γ (names.reverse ++ env) := by
  intro z entry i hf hl
  have hmem : (envLookupT env entry.1).isSome = true := hk entry (List.mem_of_find?_eq_some hf)
  have hbeq : (entry.1 == z) = true := by simpa using List.find?_some hf
  have hzb : (envLookupT env z).isSome = true := by rwa [← envLookupT_congr hbeq]
  have hnone : envLookupT names.reverse z = none := by
    rw [envLookupT_none_iff]
    intro y hy
    rw [List.mem_reverse] at hy
    exact varId_beq_false_symm (envLookupT_extend_neq hzb (hu y hy))
  rw [envLookupT_append_of_none hnone] at hl
  cases hl₀ : envLookupT env z with
  | none => rw [hl₀] at hl; cases hl
  | some i₀ =>
    rw [hl₀] at hl; simp only [Option.map_some, Option.some.injEq] at hl; subst hl
    obtain ⟨k, hik, hkd, hlow⟩ := hs z entry i₀ hf hl₀
    refine ⟨k + names.reverse.length, by omega, by simp; omega, ?_⟩
    rw [show k + names.reverse.length = names.reverse.length + k by omega, ← List.drop_drop, List.drop_left]
    exact hlow

omit sv in
theorem lookup_extendAll_ge : ∀ (ρ : CekEnv) (vals : List CekValue) (n : Nat),
    (extendAll ρ vals).lookup (n + 1 + vals.length) = ρ.lookup (n + 1)
  | ρ, [], _ => by simp [extendAll]
  | ρ, v :: vs, n => by
    simp only [extendAll, List.length_cons]
    rw [show n + 1 + (vs.length + 1) = (n + 1) + 1 + vs.length by omega]
    exact lookup_extendAll_ge (ρ.extend v) vs (n + 1)

def SumAltRel (Γ : List (VarId × Expr)) (S : List SumFactEntry)
    (x : VarId) (sh : Shape) (tag : Nat) (alt alt' : Expr) : Prop :=
  SumRel Γ S alt alt' ∨
    ∃ shapes binders body body',
      sh.atTag tag = .fields shapes ∧
      binders.length = shapes.length ∧
      alt = lambdas binders body ∧
      alt' = lambdas binders body' ∧
      NamesDistinct binders ∧
      (∀ y ∈ binders, (y == x) = false) ∧
      SumRel (dropEnvFacts binders Γ) ((x, tag, binders) :: dropSumFacts binders S) body body'

def SumAltsRel (Γ : List (VarId × Expr)) (S : List SumFactEntry)
    (x : VarId) (sh : Shape) : Nat → List Expr → List Expr → Prop
  | _, [], [] => True
  | tag, alt :: alts, alt' :: alts' =>
    SumAltRel Γ S x sh tag alt alt' ∧ SumAltsRel Γ S x sh (tag + 1) alts alts'
  | _, _, _ => False

def TermSumAltRel (Γ : List (VarId × Expr)) (S : List SumFactEntry)
    (env : List VarId) (x : VarId) (sh : Shape) (tag : Nat) (talt talt' : Term) : Prop :=
  FactRefines env.length (SumCaseFactsHold Γ S env) talt talt' ∨
    ∃ shapes binders tb tb',
      sh.atTag tag = .fields shapes ∧
      binders.length = shapes.length ∧
      talt = lamsT binders.length tb ∧
      talt' = lamsT binders.length tb' ∧
      NamesDistinct binders ∧
      (∀ b ∈ binders, envLookupT env b = none) ∧
      (∀ y ∈ binders, (y == x) = false) ∧
      FactRefines (binders.reverse ++ env).length
        (SumCaseFactsHold (dropEnvFacts binders Γ) ((x, tag, binders) :: dropSumFacts binders S)
          (binders.reverse ++ env)) tb tb'

def TermSumAltsRel (Γ : List (VarId × Expr)) (S : List SumFactEntry)
    (env : List VarId) (x : VarId) (sh : Shape) : Nat → List Term → List Term → Prop
  | _, [], [] => True
  | tag, a :: as, b :: bs =>
    TermSumAltRel Γ S env x sh tag a b ∧ TermSumAltsRel Γ S env x sh (tag + 1) as bs
  | _, _, _ => False

theorem termSumAltsRel_length {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {env : List VarId} {x : VarId} {sh : Shape} :
    ∀ {base : Nat} {as bs : List Term}, TermSumAltsRel Γ S env x sh base as bs → as.length = bs.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by simp [termSumAltsRel_length h.2]
  | _, [], _ :: _, h => by simp [TermSumAltsRel] at h
  | _, _ :: _, [], h => by simp [TermSumAltsRel] at h

theorem termSumAltsRel_get {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {env : List VarId} {x : VarId} {sh : Shape} :
    ∀ {base : Nat} {as bs : List Term}, TermSumAltsRel Γ S env x sh base as bs → ∀ j,
      (as[j]? = none ∧ bs[j]? = none) ∨
        ∃ a b, as[j]? = some a ∧ bs[j]? = some b ∧ TermSumAltRel Γ S env x sh (base + j) a b
  | _, [], [], _, _ => .inl ⟨rfl, rfl⟩
  | base, a :: as, b :: bs, h, 0 => .inr ⟨a, b, rfl, rfl, by simpa using h.1⟩
  | base, a :: as, b :: bs, h, j + 1 => by
    rcases termSumAltsRel_get h.2 j with hn | ⟨u, v, hu, hv, hr⟩
    · exact .inl (by simpa using hn)
    · exact .inr ⟨u, v, by simpa using hu, by simpa using hv, by
        rw [show base + (j + 1) = base + 1 + j by omega]; exact hr⟩
  | _, [], _ :: _, h, _ => by simp [TermSumAltsRel] at h
  | _, _ :: _, [], h, _ => by simp [TermSumAltsRel] at h

theorem sumAltsRel_lower {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {sh : Shape} {env : List VarId}
    (hd : EnvDistinct env) (hk : KeysBound Γ env) (hsc : FactsScoped Γ env)
    (hS : SumFactsBound S env) (hx : (envLookupT env x).isSome = true) :
    ∀ {base : Nat} {alts alts' : List Expr} {talts : List Term},
      SumAltsRel Γ S x sh base alts alts' →
      freshInList env alts = true → MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env alts' = some talts' ∧
        TermSumAltsRel Γ S env x sh base talts talts'
  | _, [], [], talts, _, _, htalts => by
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | base, alt :: alts, alt' :: alts', talts, hrel, hfresh, htalts => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases htalt : lowerTotalExpr env alt with
    | none => rw [htalt] at htalts; cases htalts
    | some talt =>
      cases hrest : MIR.lowerTotalExprList env alts with
      | none => rw [htalt, hrest] at htalts; cases htalts
      | some trest =>
        rw [htalt, hrest] at htalts; cases htalts
        obtain ⟨trest', htrest', hrrest⟩ :=
          sumAltsRel_lower hd hk hsc hS hx hrel.2 hfresh.2 hrest
        have hone : ∃ talt', lowerTotalExpr env alt' = some talt' ∧
            TermSumAltRel Γ S env x sh base talt talt' := by
          rcases hrel.1 with hplain | ⟨shapes, binders, body, body', hsh, hblen, rfl, rfl, hnd, hnotx, hbody⟩
          · obtain ⟨talt', htalt', hr⟩ := hplain env talt hd hfresh.1 hk hsc hS htalt
            exact ⟨talt', htalt', .inl hr⟩
          · obtain ⟨tb, htb, rfl⟩ := lower_lambdas htalt
            obtain ⟨hfb, hdb⟩ := fresh_lambdas hfresh.1 hd
            have hu : ∀ b ∈ binders, (envLookupT env b).isNone = true :=
              freshIn_lambdas_unbound binders body env hfresh.1
            have hu_none : ∀ b ∈ binders, envLookupT env b = none :=
              fun b hb => Option.isNone_iff_eq_none.mp (hu b hb)
            have hk_drop : dropEnvFacts binders Γ = Γ := dropEnvFacts_bound hk hu
            have hS_drop : dropSumFacts binders S = S := dropSumFacts_bound hS hu
            have hk' : KeysBound (dropEnvFacts binders Γ) (binders.reverse ++ env) := by
              rw [hk_drop]; exact KeysBound.append_env hk binders.reverse
            have hsc' : FactsScoped (dropEnvFacts binders Γ) (binders.reverse ++ env) := by
              rw [hk_drop]; exact FactsScoped.append_env_unbound binders hk hsc hu
            have hx_not_rev : envLookupT binders.reverse x = none := by
              rw [envLookupT_none_iff]
              intro y hy
              rw [List.mem_reverse] at hy
              exact hnotx y hy
            obtain ⟨ix, hix⟩ := Option.isSome_iff_exists.mp hx
            have hix' : envLookupT (binders.reverse ++ env) x = some (ix + binders.length) := by
              rw [envLookupT_append_of_none hx_not_rev, hix]; simp
            have hnd_rev : NamesDistinct binders.reverse := hnd.reverse
            have hb_lookup : ∀ (j : Nat) b, binders[j]? = some b →
                envLookupT (binders.reverse ++ env) b = some (binders.length - 1 - j) := by
              intro j b hbj
              have hj : j < binders.length := (List.getElem?_eq_some_iff.mp hbj).1
              have hrev_get : binders.reverse[binders.length - 1 - j]? = some b := by
                rw [List.getElem?_reverse (by omega)]
                have heq_idx : binders.length - 1 - (binders.length - 1 - j) = j := by omega
                rw [heq_idx]; exact hbj
              have hlrev := envLookupT_getElem hnd_rev hrev_get
              rw [envLookupT_append_of_some hlrev]
            have hvb : sumFactVarsBound (binders.reverse ++ env) binders := by
              intro b hb
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
              rw [hb_lookup j binders[j] (List.getElem?_eq_getElem hj)]; rfl
            have hS' : SumFactsBound ((x, base, binders) :: dropSumFacts binders S)
                (binders.reverse ++ env) := by
              rw [hS_drop]
              exact (hS.append_env binders.reverse).add (by simp [hix']) hvb
            obtain ⟨tb', htb', hr⟩ := hbody (binders.reverse ++ env) tb hdb hfb hk' hsc' hS' htb
            refine ⟨lamsT binders.length tb', by rw [lowerTotalExpr_lambdas, htb']; rfl,
              .inr ⟨shapes, binders, tb, tb', hsh, hblen, rfl, rfl, hnd, hu_none, hnotx, hr⟩⟩
        obtain ⟨talt', htalt', hr⟩ := hone
        exact ⟨talt' :: trest', by rw [MIR.lowerTotalExprList_cons, htalt', htrest']; rfl, hr, hrrest⟩
  | _, [], _ :: _, _, h, _, _ => by simp [SumAltsRel] at h
  | _, _ :: _, [], _, h, _, _ => by simp [SumAltsRel] at h

theorem dispatch_sum_alternatives {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {sh : Shape} {env : List VarId} {ix : Nat}
    {talts talts' : List Term} {ρ : CekEnv} {π : Stack} {w : CekValue}
    (hrel : TermSumAltsRel Γ S env x sh 0 talts talts')
    (hix : envLookupT env x = some ix) (hw_lookup : ρ.lookup (ix + 1) = some w)
    (henv : EnvWellFormed env.length ρ) (hlen : env.length ≤ ρ.length) (hπ : StackWellFormed π)
    (hk : KeysBound Γ env) (hS : SumFactsBound S env)
    (hF : SumCaseFactsHold Γ S env ρ)
    (hshape : ShapeHolds sh w)
    (tag : Nat) (fields : List CekValue) (hcf : CaseFields w tag fields) (hfields : ValueListWellFormed fields) :
    ObsRefines
      (match talts[tag]? with
        | some alt => State.compute (fields.map Frame.applyArg ++ π) ρ alt | none => .error)
      (match talts'[tag]? with
        | some alt => State.compute (fields.map Frame.applyArg ++ π) ρ alt | none => .error) := by
  rcases termSumAltsRel_get hrel tag with ⟨e₁, e₂⟩ | ⟨a, a', e₁, e₂, ha⟩
  · rw [e₁, e₂]; exact obsRefines_refl _
  · rw [e₁, e₂]
    simp only [Nat.zero_add] at ha
    rcases ha with hplain | ⟨shapes, binders, tb, tb', hshAt, hblen, rfl, rfl, hnd, hout, hnotx, hr⟩
    · exact hplain ρ _ henv hlen (stackWellFormed_applyArgs hfields hπ) hF
    · obtain ⟨rfl, hflen⟩ : w = .VConstr tag fields ∧ fields.length = binders.length := by
        rcases hcf with rfl | ⟨c, numCtors, rfl, _⟩
        · rcases atTag_constr _ hshape with hu | ⟨shapes', hs', hf⟩
          · rw [hu] at hshAt; cases hshAt
          · rw [hs'] at hshAt; cases hshAt
            exact ⟨rfl, by rw [← fieldsHold_length hf, hblen]⟩
        · rw [atTag_other _ hshape (fun _ _ h => by cases h) tag] at hshAt; cases hshAt
      have hlen_vb : fields.length = binders.length := hflen
      have hlen_bv : binders.length = fields.length := hlen_vb.symm
      have hreach : ∀ body, Reaches (.compute (fields.map Frame.applyArg ++ π) ρ (lamsT binders.length body))
          (.compute π (extendAll ρ fields) body) := by
        intro body; rw [← hflen]; exact reaches_telescope fields π ρ body
      refine obsRefines_of_reaches (hreach tb) (hreach tb') ?_
      have hu : ∀ b ∈ binders, (envLookupT env b).isNone = true :=
        fun b hb => by rw [hout b hb]; rfl
      have hk_drop : dropEnvFacts binders Γ = Γ := dropEnvFacts_bound hk hu
      have hS_drop : dropSumFacts binders S = S := dropSumFacts_bound hS hu
      have hx_not_rev : envLookupT binders.reverse x = none := by
        rw [envLookupT_none_iff]
        intro y hy
        rw [List.mem_reverse] at hy
        exact hnotx y hy
      have hix' : envLookupT (binders.reverse ++ env) x = some (ix + binders.length) := by
        rw [envLookupT_append_of_none hx_not_rev, hix]; simp
      have hnd_rev : NamesDistinct binders.reverse := hnd.reverse
      have hb_lookup : ∀ (j : Nat) b, binders[j]? = some b →
          envLookupT (binders.reverse ++ env) b = some (binders.length - 1 - j) := by
        intro j b hbj
        have hj : j < binders.length := (List.getElem?_eq_some_iff.mp hbj).1
        have hrev_get : binders.reverse[binders.length - 1 - j]? = some b := by
          rw [List.getElem?_reverse (by omega)]
          have heq_idx : binders.length - 1 - (binders.length - 1 - j) = j := by omega
          rw [heq_idx]; exact hbj
        have hlrev := envLookupT_getElem hnd_rev hrev_get
        rw [envLookupT_append_of_some hlrev]
      have hF' : SumCaseFactsHold (dropEnvFacts binders Γ) ((x, tag, binders) :: dropSumFacts binders S)
          (binders.reverse ++ env) (extendAll ρ fields) := by
        rw [hk_drop, hS_drop]
        refine ⟨FactsHold.extendAll_distinct binders fields hlen_bv hnd hk hout hF.1, ?_⟩
        refine (SumFactsHold.extendAll_distinct binders fields hlen_bv hnd hS hout hF.2).add ?_
        refine ⟨ix + binders.length, (List.range binders.length).map (fun j => binders.length - 1 - j),
          fields, by simp, by simp [hlen_vb], hix', ?_, ?_⟩
        · rw [show ix + binders.length + 1 = ix + 1 + fields.length by omega, lookup_extendAll_ge]
          exact hw_lookup
        · intro j b i v hbj hij hvj
          have hj : j < binders.length := (List.getElem?_eq_some_iff.mp hbj).1
          simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hij
          subst hij
          have hbl := hb_lookup j b hbj
          refine ⟨hbl, ?_⟩
          have hrev_get : binders.reverse[binders.length - 1 - j]? = some b := by
            rw [List.getElem?_reverse (by omega)]
            have heq_idx : binders.length - 1 - (binders.length - 1 - j) = j := by omega
            rw [heq_idx]; exact hbj
          have hlrev := envLookupT_getElem hnd_rev hrev_get
          have hfield := lookup_field (ρ := ρ) hlen_vb hlrev (by omega : j = binders.length - 1 - (binders.length - 1 - j))
          rw [hfield]; exact hvj
      have henv' : EnvWellFormed (binders.reverse ++ env).length (extendAll ρ fields) := by
        rw [List.length_append, List.length_reverse, ← hlen_vb, Nat.add_comm]
        exact envWellFormed_extendAll env.length fields henv hlen hfields
      have hlenρ' : (binders.reverse ++ env).length ≤ (extendAll ρ fields).length := by
        rw [List.length_append, List.length_reverse, extendAll_length, hlen_vb]; omega
      exact hr (extendAll ρ fields) π henv' hlenρ' hπ hF'

theorem outer_sum_sumRel {Γ : List (VarId × Expr)} {S : List SumFactEntry}
    {x : VarId} {alts alts' : List Expr}
    (hrel : SumAltsRel Γ S x (shapeOf recordFuel recordDepth Γ (.Var x)) 0 alts alts') :
    SumRel Γ S (.Case (.Var x) alts) (.Case (.Var x) alts') := by
  intro env t hd hfresh hk hsc hS hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  obtain ⟨talts', htalts', hrel'⟩ :=
    sumAltsRel_lower hd hk hsc hS (by simp [hix]) hrel hfresh.2 htalts
  refine ⟨.Case (.Var (ix + 1)) talts', ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, htalts']; rfl
  · intro ρ π henv hlenρ hπ hF
    obtain ⟨w, hw, hwwf⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
      (by have := envLookupT_bound env x ix hix; omega)
    have hshape := shapeOf_sound PF_hP PF_push recordFuel recordDepth Γ (.Var x) hF.1 hd
      (by simp [freshIn]) (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
    have hlength := termSumAltsRel_length hrel'
    have dispatch := dispatch_sum_alternatives hrel' hix hw henv hlenρ hπ hk hS hF hshape
    have hstepL : steps 2 (.compute π ρ (.Case (.Var (ix + 1)) talts)) =
        .ret (.caseScrutinee talts ρ :: π) w := by
      simp [steps, step, hw]
    have hstepR : steps 2 (.compute π ρ (.Case (.Var (ix + 1)) talts')) =
        .ret (.caseScrutinee talts' ρ :: π) w := by
      simp [steps, step, hw]
    refine obsRefines_of_reaches (reaches_of_steps 2 hstepL) (reaches_of_steps 2 hstepR) ?_
    apply obsRefines_of_step
    cases w with
    | VConstr tag fields =>
      cases hwwf with
      | vconstr _ hfields => exact dispatch tag fields (.inl rfl) hfields
    | VCon c =>
      simp only [step]
      cases hc : constToTagAndFields c with
      | none => exact obsRefines_refl _
      | some r =>
        obtain ⟨tag, numCtors, fields⟩ := r
        simp only [hlength]
        split
        · exact obsRefines_refl _
        · have hvcon := constToTagAndFields_fields_vcon c
          rw [hc] at hvcon
          exact dispatch tag fields (.inr ⟨c, numCtors, rfl, hc⟩) (valueListWellFormed_map_vcon hvcon)
    | VLam _ _ | VDelay _ _ | VBuiltin _ _ _ => exact obsRefines_refl _

/-! ## Walk Soundness -/

omit sv in
theorem attach_map_eq {α β : Type _} (g : α → β) :
    ∀ (xs : List α) (f : {x // x ∈ xs} → β), (∀ x h, f ⟨x, h⟩ = g x) → xs.attach.map f = xs.map g
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · exact h x (.head _)
    · exact attach_map_eq g xs (fun ⟨y, hy⟩ => f ⟨y, .tail _ hy⟩) (fun y hy => h y (.tail _ hy))

theorem listRel_sum_refl (Γ : List (VarId × Expr)) (S : List SumFactEntry) :
    ∀ (as : List Expr), ListRel (SumRel Γ S) as as
  | [] => trivial
  | a :: as => ⟨SumRel.refl Γ S a, listRel_sum_refl Γ S as⟩

mutual
  theorem sumCaseWalk_sumRel (base : Nat) :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (S : List SumFactEntry),
        SumRel Γ S e (sumCaseWalk base Γ S e)
    | .Var _, _, _ => by unfold sumCaseWalk; exact SumRel.refl _ _ _
    | .Lit _, _, _ => by unfold sumCaseWalk; exact SumRel.refl _ _ _
    | .Builtin _, _, _ => by unfold sumCaseWalk; exact SumRel.refl _ _ _
    | .Error, _, _ => by unfold sumCaseWalk; exact SumRel.refl _ _ _
    | .Lam x b, Γ, S => by
      rw [sumCaseWalk.eq_5]
      split
      · exact SumRel.lam_drop (sumCaseWalk_sumRel base b _ _)
      · exact SumRel.refl _ _ _
    | .Fix f b, Γ, S => by
      rw [sumCaseWalk.eq_6]
      split
      · cases b with
        | Lam x inner =>
          rw [sumCaseWalk.eq_5]
          split
          · exact SumRel.fix_lam_drop (sumCaseWalk_sumRel base inner _ _)
          · exact SumRel.refl _ _ _
        | _ =>
          intro env t _ _ _ _ _ hlow
          rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
          cases hlow
      · exact SumRel.refl _ _ _
    | .App f a, Γ, S => by
      rw [sumCaseWalk.eq_7]
      exact SumRel.app (sumCaseWalk_sumRel base f Γ S) (sumCaseWalk_sumRel base a Γ S)
    | .Force b, Γ, S => by
      rw [sumCaseWalk.eq_8]
      exact (sumCaseWalk_sumRel base b Γ S).force
    | .Delay b, Γ, S => by
      rw [sumCaseWalk.eq_9]
      exact (sumCaseWalk_sumRel base b Γ S).delay
    | .Constr tag fields, Γ, S => by
      rw [sumCaseWalk.eq_10]
      have hmap : (fields.attach.map fun ⟨c, _⟩ => sumCaseWalk base Γ S c) =
          fields.map (sumCaseWalk base Γ S) :=
        attach_map_eq (sumCaseWalk base Γ S) fields _ (fun _ _ => rfl)
      rw [hmap]
      have hrel : ListRel (SumRel Γ S) fields (fields.map (sumCaseWalk base Γ S)) := by
        suffices ∀ (fs : List Expr), (∀ c ∈ fs, exprSize c < exprSize (.Constr tag fields)) →
            ListRel (SumRel Γ S) fs (fs.map (sumCaseWalk base Γ S)) by
          exact this fields (fun c hc => by have := exprSize_lt_of_mem hc; simp only [exprSize]; omega)
        intro fs hsz
        induction fs with
        | nil => trivial
        | cons c cs ih =>
          have _hlt := hsz c (.head _)
          exact ⟨sumCaseWalk_sumRel base c Γ S, ih (fun d hd => hsz d (.tail _ hd))⟩
      exact SumRel.constr hrel
    | .Let bindings body, Γ, S => by
      rw [sumCaseWalk.eq_11]
      exact sumCaseBindings_sumRel base body
        (fun Γ' S' => sumCaseWalk_sumRel base body Γ' S') bindings Γ S
    | .Case scrut alts, Γ, S => by
      rw [sumCaseWalk.eq_def]; dsimp only
      have hs := sumCaseWalk_sumRel base scrut Γ S
      have hcase_scrut : ∀ scrut', sumCaseWalk base Γ S scrut = scrut' →
          (∀ env, freshIn env (.Case scrut alts) = true → freshIn env (.Case scrut' alts) = true) ∧
          SumRel Γ S (.Case scrut alts) (.Case scrut' alts) := by
        intro scrut' heq
        refine ⟨fun env hfr => ?_, SumRel.case (heq ▸ hs) (listRel_sum_refl Γ S alts)⟩
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨heq ▸ sumCaseWalk_fresh base scrut Γ S env hfr.1, hfr.2⟩
      have hlist_rel : ListRel (SumRel Γ S) alts (sumCaseList base Γ S alts) := by
        suffices ∀ (as : List Expr), (∀ a ∈ as, exprSize a < exprSize (.Case scrut alts)) →
            ListRel (SumRel Γ S) as (sumCaseList base Γ S as) by
          exact this alts (fun a ha => by have := exprSize_lt_of_mem ha; simp only [exprSize]; omega)
        intro as hsz
        induction as with
        | nil => rw [sumCaseList]; trivial
        | cons a rest ih =>
          rw [sumCaseList]
          have _hlt := hsz a (.head _)
          exact ⟨sumCaseWalk_sumRel base a Γ S, ih (fun b hb => hsz b (.tail _ hb))⟩
      cases hscr : sumCaseWalk base Γ S scrut with
      | Var x =>
        dsimp only
        have ⟨hfr_sc, hcase_sc⟩ := hcase_scrut (.Var x) hscr
        cases hlook : lookupSumFact S x with
        | some entry =>
          rcases entry with ⟨tag, binders⟩
          dsimp only
          cases hget : alts[tag]? with
          | none => exact hcase_sc.trans (case_var_sumFact_none_sumRel hlook hget) hfr_sc
          | some alt =>
            have hmem_alt : alt ∈ alts := List.mem_of_getElem? hget
            have halt := sumCaseWalk_sumRel base alt Γ S
            exact hcase_sc.trans (case_var_sumFact_some_sumRel hlook hget halt) hfr_sc
        | none =>
          dsimp only
          let sh := shapeOf recordFuel recordDepth Γ (.Var x)
          by_cases hnz : (!sh.tagZeroOnly) = true
          · rw [if_pos hnz]
            have halts_rel : ∀ (t0 : Nat) (as : List Expr),
                (∀ a ∈ as, exprSize a < exprSize (.Case scrut alts)) →
                SumAltsRel Γ S x sh t0 as (sumCaseAlts base Γ S x sh t0 as) := by
              intro t0 as hsz
              induction as generalizing t0 with
              | nil => rw [sumCaseAlts]; trivial
              | cons a rest ih =>
                rw [sumCaseAlts]
                refine ⟨?_, ih (t0 + 1) (fun b hb => hsz b (.tail _ hb))⟩
                have _hsz_a : exprSize a < exprSize (.Case scrut alts) := hsz a (.head _)
                rw [sumCaseAlt]
                cases htag : sh.atTag t0 with
                | unknown => exact .inl (sumCaseWalk_sumRel base a Γ S)
                | unreachable => exact .inl (sumCaseWalk_sumRel base a Γ S)
                | fields shapes =>
                  dsimp only
                  cases hstrip : stripLams shapes.length a with
                  | none => exact .inl (sumCaseWalk_sumRel base a Γ S)
                  | some p =>
                    obtain ⟨binders, body⟩ := p
                    dsimp only
                    by_cases hg : (namesDistinctBool binders && !binders.contains x &&
                        binders.all (walkBinder base)) = true
                    · rw [if_pos hg]
                      have hg' := hg
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg'
                      obtain ⟨⟨hndb, hnotx⟩, _⟩ := hg'
                      have hnd := namesDistinctBool_spec hndb
                      have hx_false : ∀ y ∈ binders, (y == x) = false := by
                        intro y hy
                        cases hyx : (y == x) with
                        | false => rfl
                        | true =>
                          exfalso
                          have hc : binders.contains x = true := by
                            rw [List.contains_iff_exists_mem_beq]
                            exact ⟨y, hy, varId_beq_symm hyx⟩
                          rw [hc] at hnotx; cases hnotx
                      obtain ⟨hspec, hlen⟩ := stripLams_spec shapes.length a binders body hstrip
                      have _hsz_body : exprSize body < exprSize (.Case scrut alts) := by
                        have := (stripLams_size _ _ _ _ hstrip).2
                        omega
                      exact .inr ⟨shapes, binders, body, _, htag, hlen, hspec, rfl, hnd, hx_false,
                        sumCaseWalk_sumRel base body (dropEnvFacts binders Γ)
                          ((x, t0, binders) :: dropSumFacts binders S)⟩
                    · rw [if_neg hg]
                      exact .inl (sumCaseWalk_sumRel base a Γ S)
            exact hcase_sc.trans
              (outer_sum_sumRel (halts_rel 0 alts (fun a ha => by
                have := exprSize_lt_of_mem ha; simp only [exprSize]; omega)))
              hfr_sc
          · rw [if_neg hnz]
            exact SumRel.case (hscr ▸ hs) hlist_rel
      | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        dsimp only
        exact SumRel.case (hscr ▸ hs) hlist_rel
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; assumption)
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  theorem sumCaseBindings_sumRel (base : Nat) (body : Expr)
      (hbody : ∀ (Γ' : List (VarId × Expr)) (S' : List SumFactEntry),
        SumRel Γ' S' body (sumCaseWalk base Γ' S' body)) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (S : List SumFactEntry),
        let res := sumCaseBindings base Γ S bindings
        SumRel Γ S (.Let bindings body)
          (if res.1.isEmpty then sumCaseWalk base res.2.1 res.2.2 body
           else .Let res.1 (sumCaseWalk base res.2.1 res.2.2 body))
    | [], Γ, S => by
      dsimp only
      rw [sumCaseBindings]
      exact SumRel.congr_left (hbody Γ S) (fun env => lowerTotalExpr_let_nil env body)
        (fun avoid => freshIn_let_nil avoid body)
    | (x, r, er) :: rest, Γ, S => by
      dsimp only
      rw [sumCaseBindings]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      let r' := sumCaseWalk base Γ S r
      let Γ' := (x, r') :: dropEnvFact x Γ
      let S' := dropSumFact x S
      let res := sumCaseBindings base Γ' S' rest
      have htail := sumCaseBindings_sumRel base body hbody rest Γ' S'
      dsimp only at htail
      have hsingle := SumRel.let_single_drop (er := er) (sumCaseWalk_sumRel base r Γ S)
        (fun env hf => sumCaseWalk_fresh base r Γ S env hf) htail
      refine (hsingle.congr_left (fun env => lowerTotalExpr_let_cons env (x, r, er) rest body)
        (fun avoid => freshIn_let_cons avoid (x, r, er) rest body)).congr_right fun env => ?_
      cases he : res.1 with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]; rfl
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact lowerTotalExpr_let_cons env (x, r', er) (hd :: tl) _
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

end Moist.Verified.ShapeFacts.SumCaseFacts

namespace Moist.Verified.SumCaseFacts

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.ShapeFacts.SumCaseFacts

theorem simplifySumCaseFacts_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (simplifySumCaseFacts e) := by
  unfold simplifySumCaseFacts
  simp only
  split
  · rename_i hws
    refine Moist.Verified.MIR.mirCtxRefines_trans
      (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e)
      (Moist.Verified.MIR.mirCtxRefines_trans ?_
        (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _))
    exact Moist.Verified.ShapeFacts.mirCtxRefines_of_factRel (G := fun _ => True) hws
      (fun _ _ => trivial) (fun _ _ => trivial)
      (sumCaseWalk_sumRel _ _ [] []).to_factRel
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.SumCaseFacts
