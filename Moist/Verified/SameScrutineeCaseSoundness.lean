import Moist.MIR.Optimize.Advanced.SameScrutineeCase
import Moist.Verified.RecordsSoundness
import Moist.Verified.ShapesSoundness.Simplify
import Moist.Verified.CaseMerge.Reduce

/-! # Soundness of `sameScrutineeCase` (Pass 17)

Proves `sameScrutineeCase_refines [sv : Moist.CEK.SemVariant] (e : Expr) : MIRCtxRefines e (sameScrutineeCase e)`
for every semantics variant (`C` and `E`), with zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines

/-! ## Branch-established scrutinee facts -/

def scrutFactVarsBound (env : List VarId) : ScrutineeFact → Prop
  | .cons h t => (envLookupT env h).isSome = true ∧ (envLookupT env t).isSome = true
  | .nil => True
  | .pair a b => (envLookupT env a).isSome = true ∧ (envLookupT env b).isSome = true
  | .bool _ => True
  | .int _ => True
  | .constr _ binders => ∀ b ∈ binders, (envLookupT env b).isSome = true

def BranchFactsBound (B : List (VarId × ScrutineeFact)) (env : List VarId) : Prop :=
  ∀ x fact, (x, fact) ∈ B → (envLookupT env x).isSome = true ∧ scrutFactVarsBound env fact

def ScrutineeFactHolds (x : VarId) (fact : ScrutineeFact) (env : List VarId) (ρ : CekEnv) : Prop :=
  match fact with
  | .cons h t =>
    ∃ ix ih it c ty xs,
      envLookupT env x = some ix ∧ envLookupT env h = some ih ∧ envLookupT env t = some it ∧
      ρ.lookup (ix + 1) = some (.VCon (.ConstList ty (c :: xs))) ∧
      ρ.lookup (ih + 1) = some (.VCon c) ∧
      ρ.lookup (it + 1) = some (.VCon (.ConstList ty xs))
  | .nil =>
    ∃ ix ty,
      envLookupT env x = some ix ∧
      ρ.lookup (ix + 1) = some (.VCon (.ConstList ty []))
  | .pair a b =>
    ∃ ix ia ib c₁ c₂,
      envLookupT env x = some ix ∧ envLookupT env a = some ia ∧ envLookupT env b = some ib ∧
      ρ.lookup (ix + 1) = some (.VCon (.Pair (c₁, c₂))) ∧
      ρ.lookup (ia + 1) = some (.VCon c₁) ∧
      ρ.lookup (ib + 1) = some (.VCon c₂)
  | .bool b =>
    ∃ ix,
      envLookupT env x = some ix ∧
      ρ.lookup (ix + 1) = some (.VCon (.Bool b))
  | .int k =>
    ∃ ix,
      envLookupT env x = some ix ∧
      ρ.lookup (ix + 1) = some (.VCon (.Integer (Int.ofNat k)))
  | .constr tag binders =>
    ∃ (ix : Nat) (idxs : List Nat) (vs : List CekValue),
      binders.length = idxs.length ∧ idxs.length = vs.length ∧
      envLookupT env x = some ix ∧
      ρ.lookup (ix + 1) = some (.VConstr tag vs) ∧
      (∀ (j : Nat) b i v, binders[j]? = some b → idxs[j]? = some i → vs[j]? = some v →
        envLookupT env b = some i ∧ ρ.lookup (i + 1) = some v)

def BranchFactsHold (B : List (VarId × ScrutineeFact)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ x fact, (x, fact) ∈ B → ScrutineeFactHolds x fact env ρ

variable [sv : Moist.CEK.SemVariant]

def SSCFacts (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ BranchFactsHold B env ρ

def SSCRel (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact)) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env → FactsScoped Γ env →
    BranchFactsBound B env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (SSCFacts Γ B env) t t'

/-! ## Environment & fact preservation helpers -/

omit sv in
theorem varId_beq_false_symm {x y : VarId} (h : (x == y) = false) : (y == x) = false := by
  cases hyx : (y == x) with
  | false => rfl
  | true => rw [varId_beq_symm hyx] at h; cases h

omit sv in
theorem BranchFactsBound.nil (env : List VarId) : BranchFactsBound [] env := by
  intro x fact h; cases h

omit sv in
theorem BranchFactsHold.nil (env : List VarId) (ρ : CekEnv) : BranchFactsHold [] env ρ := by
  intro x fact h; cases h

omit sv in
theorem scrutFactVarsBound_cons {y : VarId} {env : List VarId} :
    ∀ {fact : ScrutineeFact}, scrutFactVarsBound env fact → scrutFactVarsBound (y :: env) fact
  | .cons h t, ⟨hh, ht⟩ => by
    refine ⟨?_, ?_⟩
    · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
    · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  | .nil, _ => trivial
  | .pair a b, ⟨ha, hb⟩ => by
    refine ⟨?_, ?_⟩
    · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
    · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  | .bool _, _ => trivial
  | .int _, _ => trivial
  | .constr _ binders, hb => fun b hmem => by
    have hb' := hb b hmem
    rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem BranchFactsBound.cons_env {B : List (VarId × ScrutineeFact)} {env : List VarId}
    (h : BranchFactsBound B env) (y : VarId) : BranchFactsBound B (y :: env) := by
  intro x fact hmem
  obtain ⟨hx, hf⟩ := h x fact hmem
  refine ⟨?_, scrutFactVarsBound_cons hf⟩
  rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem BranchFactsBound.append_env {B : List (VarId × ScrutineeFact)} {env : List VarId}
    (h : BranchFactsBound B env) : ∀ more : List VarId, BranchFactsBound B (more ++ env)
  | [] => by simpa using h
  | y :: ys => by simpa [List.cons_append] using (BranchFactsBound.append_env h ys).cons_env y

omit sv in
theorem BranchFactsBound.add {B : List (VarId × ScrutineeFact)} {env : List VarId}
    {x : VarId} {fact : ScrutineeFact}
    (h : BranchFactsBound B env) (hx : (envLookupT env x).isSome = true)
    (hf : scrutFactVarsBound env fact) : BranchFactsBound ((x, fact) :: B) env := by
  intro y g hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact ⟨hx, hf⟩
  · exact h y g hmem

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
theorem dropBranchFact_bound {B : List (VarId × ScrutineeFact)} {env : List VarId} {y : VarId}
    (hB : BranchFactsBound B env) (hy : (envLookupT env y).isNone = true) :
    dropBranchFact y B = B := by
  unfold dropBranchFact
  induction B with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x, fact⟩ := entry
    obtain ⟨hx, hf⟩ := hB x fact (.head _)
    have hxy : (x == y) = false := envLookupT_extend_neq hx hy
    have hm : fact.mentions y = false := by
      cases fact with
      | cons h t =>
        simp only [ScrutineeFact.mentions, Bool.or_eq_false_iff]
        exact ⟨envLookupT_extend_neq hf.1 hy, envLookupT_extend_neq hf.2 hy⟩
      | nil => rfl
      | pair a b =>
        simp only [ScrutineeFact.mentions, Bool.or_eq_false_iff]
        exact ⟨envLookupT_extend_neq hf.1 hy, envLookupT_extend_neq hf.2 hy⟩
      | bool _ => rfl
      | int _ => rfl
      | constr _ binders =>
        simp only [ScrutineeFact.mentions]
        rw [Bool.eq_false_iff]
        intro hc
        rw [List.contains_iff_exists_mem_beq] at hc
        obtain ⟨b, hb, hby⟩ := hc
        have hfb := envLookupT_extend_neq (hf b hb) hy
        rw [varId_beq_symm hby] at hfb; cases hfb
    rw [List.filter_cons_of_pos (by simp [hxy, hm]), ih (fun z g hz => hB z g (.tail _ hz))]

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
theorem dropBranchFacts_bound {B : List (VarId × ScrutineeFact)} {env : List VarId}
    (hB : BranchFactsBound B env) : ∀ {ys : List VarId},
    (∀ y ∈ ys, (envLookupT env y).isNone = true) → dropBranchFacts ys B = B := by
  intro ys hy
  unfold dropBranchFacts
  induction B with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x, fact⟩ := entry
    obtain ⟨hx, hf⟩ := hB x fact (.head _)
    have hcx : ys.contains x = false := by
      rw [Bool.eq_false_iff]
      intro hcon
      rw [List.contains_iff_exists_mem_beq] at hcon
      obtain ⟨y, hym, hye⟩ := hcon
      have hne := envLookupT_extend_neq hx (hy y hym)
      rw [hye] at hne; cases hne
    have hall : ys.all (fun y => !fact.mentions y) = true := by
      rw [List.all_eq_true]
      intro y hym
      rw [Bool.not_eq_true']
      have hyy := hy y hym
      cases fact with
      | cons h t =>
        simp only [ScrutineeFact.mentions, Bool.or_eq_false_iff]
        exact ⟨envLookupT_extend_neq hf.1 hyy, envLookupT_extend_neq hf.2 hyy⟩
      | nil => rfl
      | pair a b =>
        simp only [ScrutineeFact.mentions, Bool.or_eq_false_iff]
        exact ⟨envLookupT_extend_neq hf.1 hyy, envLookupT_extend_neq hf.2 hyy⟩
      | bool _ => rfl
      | int _ => rfl
      | constr _ binders =>
        simp only [ScrutineeFact.mentions]
        rw [Bool.eq_false_iff]
        intro hc
        rw [List.contains_iff_exists_mem_beq] at hc
        obtain ⟨b, hb, hby⟩ := hc
        have hne := envLookupT_extend_neq (hf b hb) hyy
        rw [varId_beq_symm hby] at hne; cases hne
    rw [List.filter_cons_of_pos (by simp [hcx, hall]), ih (fun z g hz => hB z g (.tail _ hz))]

omit sv in
theorem ScrutineeFactHolds.extend {x : VarId} {fact : ScrutineeFact} {env : List VarId}
    {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : ScrutineeFactHolds x fact env ρ) (hb : (envLookupT env x).isSome = true)
    (hfb : scrutFactVarsBound env fact) (hy : (envLookupT env y).isNone = true) :
    ScrutineeFactHolds x fact (y :: env) (ρ.extend w) := by
  have stepVar : ∀ {z : VarId} {iz : Nat}, (envLookupT env z).isSome = true →
      envLookupT env z = some iz → envLookupT (y :: env) z = some (iz + 1) := by
    intro z iz hzs hz
    have hne := envLookupT_extend_neq hzs hy
    rw [envLookupT_cons_neq y z env (varId_beq_false_symm hne), hz]; rfl
  cases fact with
  | cons hd tl =>
    obtain ⟨ix, ih, it, c, ty, xs, hix, hih, hit, hvx, hvh, hvt⟩ := h
    exact ⟨ix + 1, ih + 1, it + 1, c, ty, xs,
      stepVar hb hix, stepVar hfb.1 hih, stepVar hfb.2 hit, hvx, hvh, hvt⟩
  | nil =>
    obtain ⟨ix, ty, hix, hvx⟩ := h
    exact ⟨ix + 1, ty, stepVar hb hix, hvx⟩
  | pair a b =>
    obtain ⟨ix, ia, ib, c₁, c₂, hix, hia, hib, hvx, hva, hvb⟩ := h
    exact ⟨ix + 1, ia + 1, ib + 1, c₁, c₂,
      stepVar hb hix, stepVar hfb.1 hia, stepVar hfb.2 hib, hvx, hva, hvb⟩
  | bool b =>
    obtain ⟨ix, hix, hvx⟩ := h
    exact ⟨ix + 1, stepVar hb hix, hvx⟩
  | int k =>
    obtain ⟨ix, hix, hvx⟩ := h
    exact ⟨ix + 1, stepVar hb hix, hvx⟩
  | constr tag binders =>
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
theorem BranchFactsHold.extend {B : List (VarId × ScrutineeFact)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (w : CekValue) (h : BranchFactsHold B env ρ)
    (hB : BranchFactsBound B env) (hy : (envLookupT env y).isNone = true) :
    BranchFactsHold B (y :: env) (ρ.extend w) := by
  intro x fact hmem
  obtain ⟨hx, hf⟩ := hB x fact hmem
  exact (h x fact hmem).extend w hx hf hy

omit sv in
theorem BranchFactsHold.add {B : List (VarId × ScrutineeFact)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {fact : ScrutineeFact} (h : BranchFactsHold B env ρ)
    (hxf : ScrutineeFactHolds x fact env ρ) : BranchFactsHold ((x, fact) :: B) env ρ := by
  intro y g hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact hxf
  · exact h y g hmem

theorem SSCFacts.extend {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : SSCFacts Γ B env ρ) (hB : BranchFactsBound B env)
    (hy : (envLookupT env y).isNone = true) (hnone : Γ.find? (fun e => e.1 == y) = none) :
    SSCFacts Γ B (y :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.extend w hB hy⟩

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
theorem BranchFactsHold.extendAll_distinct {B : List (VarId × ScrutineeFact)} :
    ∀ (names : List VarId) (vals : List CekValue) {env : List VarId} {ρ : CekEnv},
      names.length = vals.length → NamesDistinct names → BranchFactsBound B env →
      (∀ z ∈ names, envLookupT env z = none) →
      BranchFactsHold B env ρ →
      BranchFactsHold B (names.reverse ++ env) (extendAll ρ vals)
  | [], [], _, _, _, _, _, _, h => by simpa using h
  | y :: ys, v :: vs, env, ρ, hlen, hdist, hB, hout, h => by
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, extendAll]
    have hy : (envLookupT env y).isNone = true := by rw [hout y (.head _)]; rfl
    have hB' := hB.cons_env y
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
    exact BranchFactsHold.extendAll_distinct ys vs (by simpa using hlen) hdist.tail hB' hout'
      (h.extend v hB hy)
  | [], _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen

omit sv in
theorem ScrutineeFactHolds.congr {x x' : VarId} {fact : ScrutineeFact} {env : List VarId} {ρ : CekEnv}
    (hxx : (x == x') = true) (h : ScrutineeFactHolds x fact env ρ) :
    ScrutineeFactHolds x' fact env ρ := by
  have hcongr := envLookupT_congr hxx env
  cases fact with
  | cons hd tl =>
    obtain ⟨ix, ih, it, c, ty, xs, hix, hih, hit, hvx, hvh, hvt⟩ := h
    exact ⟨ix, ih, it, c, ty, xs, by rw [← hcongr]; exact hix, hih, hit, hvx, hvh, hvt⟩
  | nil =>
    obtain ⟨ix, ty, hix, hvx⟩ := h
    exact ⟨ix, ty, by rw [← hcongr]; exact hix, hvx⟩
  | pair a b =>
    obtain ⟨ix, ia, ib, c₁, c₂, hix, hia, hib, hvx, hva, hvb⟩ := h
    exact ⟨ix, ia, ib, c₁, c₂, by rw [← hcongr]; exact hix, hia, hib, hvx, hva, hvb⟩
  | bool b =>
    obtain ⟨ix, hix, hvx⟩ := h
    exact ⟨ix, by rw [← hcongr]; exact hix, hvx⟩
  | int k =>
    obtain ⟨ix, hix, hvx⟩ := h
    exact ⟨ix, by rw [← hcongr]; exact hix, hvx⟩
  | constr tag binders =>
    obtain ⟨ix, idxs, vs, h1, h2, hix, hvx, hget⟩ := h
    exact ⟨ix, idxs, vs, h1, h2, by rw [← hcongr]; exact hix, hvx, hget⟩

omit sv in
theorem lookupBranchFact_holds {B : List (VarId × ScrutineeFact)} {x : VarId}
    {fact : ScrutineeFact} {env : List VarId} {ρ : CekEnv}
    (hlook : lookupBranchFact B x = some fact) (hB : BranchFactsHold B env ρ) :
    ScrutineeFactHolds x fact env ρ := by
  unfold lookupBranchFact at hlook
  cases hf : B.find? (fun entry => entry.1 == x) with
  | none => rw [hf] at hlook; cases hlook
  | some entry =>
    rw [hf] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
    subst hlook
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (entry.1 == x) = true := by simpa using List.find?_some hf
    exact (hB entry.1 entry.2 hmem).congr hbeq

omit sv in
theorem lookupBranchFact_bound {B : List (VarId × ScrutineeFact)} {x : VarId}
    {fact : ScrutineeFact} {env : List VarId}
    (hlook : lookupBranchFact B x = some fact) (hB : BranchFactsBound B env) :
    (envLookupT env x).isSome = true ∧ scrutFactVarsBound env fact := by
  unfold lookupBranchFact at hlook
  cases hf : B.find? (fun entry => entry.1 == x) with
  | none => rw [hf] at hlook; cases hlook
  | some entry =>
    rw [hf] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
    subst hlook
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (entry.1 == x) = true := by simpa using List.find?_some hf
    obtain ⟨hx, hf'⟩ := hB entry.1 entry.2 hmem
    exact ⟨by rw [← envLookupT_congr hbeq]; exact hx, hf'⟩

/-! ## Basic SSCRel combinators -/

theorem SSCRel.refl (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact)) (e : Expr) :
    SSCRel Γ B e e :=
  fun _ t _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem SSCRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr} (h : SSCRel Γ [] e e') :
    FactRel (fun _ => True) PF Γ e e' := by
  intro env t _ hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs (BranchFactsBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, BranchFactsHold.nil env ρ⟩⟩

theorem SSCRel.trans {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)} {a b c : Expr}
    (h₁ : SSCRel Γ B a b) (h₂ : SSCRel Γ B b c)
    (hfr : ∀ env, freshIn env a = true → freshIn env b = true) :
    SSCRel Γ B a c := by
  intro env t hd hf hk hs hB hlow
  obtain ⟨t', ht', r₁⟩ := h₁ env t hd hf hk hs hB hlow
  obtain ⟨t'', ht'', r₂⟩ := h₂ env t' hd (hfr env hf) hk hs hB ht'
  exact ⟨t'', ht'', r₁.trans r₂⟩

theorem SSCRel.congr_left {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {e₀ e e' : Expr} (h : SSCRel Γ B e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : SSCRel Γ B e e' := by
  intro env t hd hf hk hs hB ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hs hB ht

theorem SSCRel.congr_right {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {e e₀ e' : Expr} (h : SSCRel Γ B e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : SSCRel Γ B e e' := by
  intro env t hd hf hk hs hB ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs hB ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem SSCRel.lam {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {b b' : Expr} (h : SSCRel Γ B b b') :
    SSCRel Γ B (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hs hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hB' := hB.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb hd' hfresh.2 hk' hs' hB' htb
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => SSCFacts.extend v hF hB hfresh.1 hnone) (by simpa using hr)

theorem SSCRel.delay {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)} {b b' : Expr}
    (h : SSCRel Γ B b b') : SSCRel Γ B (.Delay b) (.Delay b') := by
  intro env t hd hfresh hk hs hB hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hB htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem SSCRel.force {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)} {b b' : Expr}
    (h : SSCRel Γ B b b') : SSCRel Γ B (.Force b) (.Force b') := by
  intro env t hd hfresh hk hs hB hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hB htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem SSCRel.app {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {f f' a a' : Expr} (hf : SSCRel Γ B f f') (ha : SSCRel Γ B a a') :
    SSCRel Γ B (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hs hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hs hB htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hs hB hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem SSCRel.list {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)} :
    ∀ {es es' : List Expr}, ListRel (SSCRel Γ B) es es' →
      ∀ env ts, EnvDistinct env → freshInList env es = true → KeysBound Γ env →
        FactsScoped Γ env → BranchFactsBound B env → MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (SSCFacts Γ B env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hd, hfresh, hk, hs, hB, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hd hfresh.1 hk hs hB he
        obtain ⟨tes', htes', hrs⟩ := SSCRel.list h.2 env tes hd hfresh.2 hk hs hB hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem SSCRel.constr {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {tag : Nat} {es es' : List Expr} (h : ListRel (SSCRel Γ B) es es') :
    SSCRel Γ B (.Constr tag es) (.Constr tag es') := by
  intro env t hd hfresh hk hs hB hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := SSCRel.list h env ts hd hfresh hk hs hB hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem SSCRel.case {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {s s' : Expr} {alts alts' : List Expr}
    (hs : SSCRel Γ B s s') (halts : ListRel (SSCRel Γ B) alts alts') :
    SSCRel Γ B (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hd hfresh.1 hk hsc hB hts
  obtain ⟨talts', htalts', hra⟩ := SSCRel.list halts env talts hd hfresh.2 hk hsc hB htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

theorem SSCRel.fix_lam {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {f x : VarId} {b b' : Expr} (h : SSCRel Γ B b b') :
    SSCRel Γ B (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hB hlow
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
    have hB₁ := hB.cons_env s
    have hB₂ := hB₁.cons_env f
    have hB₃ := hB₂.cons_env x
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
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hd₃ hfresh₃ hk₃ hs₃ hB₃ htb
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
      exact SSCFacts.extend v₃ (SSCFacts.extend v₂ (SSCFacts.extend v₁ hF hB (by simp [hs_env]) hn₁)
        hB₁ hf' hn₂) hB₂ hx' hn₃

theorem SSCRel.let_single {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {er : Bool} {r r' body body' : Expr}
    (hr : SSCRel Γ B r r')
    (hfr' : ∀ env, freshIn env r = true → freshIn env r' = true)
    (hbody : SSCRel ((x, r') :: Γ) B body body') :
    SSCRel Γ B (.Let [(x, r, er)] body) (.Let [(x, r', er)] body') := by
  intro env t hd hfresh hk hsc hB hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc hB htr
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hsc.push (by simp [htr'])
  have hB' := hB.cons_env x
  obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk' hs' hB' htb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb hrb
  have hrhs : FactRefines env.length (SSCFacts Γ B env) (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have hbd : FactRefines env.length (SSCFacts Γ B env) (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩, hF.2.extend v hB hx⟩
  exact hrhs.trans hbd

/-! ## Freshness preservation -/

omit sv in
theorem freshIn_foldl_app_vars (env : List VarId) :
    ∀ (binders : List VarId) (fn : Expr),
      freshIn env fn = true → freshIn env (binders.foldl (fun f b => .App f (.Var b)) fn) = true
  | [], _, h => h
  | b :: bs, fn, h => by
    simp only [List.foldl_cons]
    exact freshIn_foldl_app_vars env bs (.App fn (.Var b)) (by simp [freshIn, h])

omit sv in
theorem sameScrutineeRewriteApp_fresh (Γ : List (VarId × Expr))
    (B : List (VarId × ScrutineeFact)) (env : List VarId) {e : Expr}
    (hf : freshIn env e = true) : freshIn env (sameScrutineeRewriteApp Γ B e) = true := by
  unfold sameScrutineeRewriteApp
  split
  · split
    · split
      · split <;> first | exact hf | simp [freshIn]
      · split <;> first | exact hf | simp [freshIn]
      · split <;> first | exact hf | simp [freshIn]
      · split
        · split <;> first | exact hf | simp [freshIn]
        · exact hf
      · exact hf
    · split
      · split
        · split
          · simp [freshIn]
          · exact hf
        · exact hf
      · exact hf
    · exact hf
  · exact hf

section Freshness
omit sv

mutual
  theorem sameScrutineeWalk_fresh (base : Nat) :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact)) (env : List VarId),
        freshIn env e = true → freshIn env (sameScrutineeWalk base Γ B e) = true
    | .Var _, _, _, _, hf => by unfold sameScrutineeWalk; exact hf
    | .Lit _, _, _, _, hf => by unfold sameScrutineeWalk; exact hf
    | .Builtin _, _, _, _, hf => by unfold sameScrutineeWalk; exact hf
    | .Error, _, _, _, hf => by unfold sameScrutineeWalk; exact hf
    | .Lam x b, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_5]
      split
      · simp only [freshIn, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, sameScrutineeWalk_fresh base b _ _ (x :: env) hf.2⟩
      · exact hf
    | .Fix x b, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_6]
      split
      · simp only [freshIn, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, sameScrutineeWalk_fresh base b _ _ (x :: env) hf.2⟩
      · exact hf
    | .App f a, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_7]
      apply sameScrutineeRewriteApp_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineeWalk_fresh base f Γ B env hf.1,
        sameScrutineeWalk_fresh base a Γ B env hf.2⟩
    | .Force b, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_8]
      simp only [freshIn] at hf ⊢
      exact sameScrutineeWalk_fresh base b Γ B env hf
    | .Delay b, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_9]
      simp only [freshIn] at hf ⊢
      exact sameScrutineeWalk_fresh base b Γ B env hf
    | .Constr tag fields, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_10]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact sameScrutineeWalk_fresh base c Γ B env (hf c hc)
    | .Let bindings body, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_11]
      have hbf := sameScrutineeBindings_fresh base body
        (fun Γ' B' env' hfb => sameScrutineeWalk_fresh base body Γ' B' env' hfb)
        bindings Γ B env hf
      split
      · rename_i hempty
        simp only [List.isEmpty_iff] at hempty
        rw [hempty, freshIn_let_nil] at hbf
        exact hbf
      · exact hbf
    | .Case scrut alts, Γ, B, env, hf => by
      rw [sameScrutineeWalk.eq_def]
      dsimp only
      simp only [freshIn, Bool.and_eq_true] at hf
      have hsc := sameScrutineeWalk_fresh base scrut Γ B env hf.1
      split
      · rename_i x _
        split
        · split
          · split
            · rename_i cons2 _ halts
              simp only [freshIn, Bool.and_eq_true]
              refine ⟨⟨?_, by simp⟩, by simp⟩
              exact sameScrutineeWalk_fresh base cons2 Γ B env
                (freshInList_iff.mp hf.2 cons2 (.head _))
            · simp [freshIn]
          · simp only [freshIn, Bool.and_eq_true]
            exact ⟨hsc, sameScrutineeList_fresh base Γ B env alts hf.2⟩
        · split
          · split
            · simp [freshIn]
            · simp [freshIn]
            · rename_i nil2 _ halts
              exact sameScrutineeWalk_fresh base nil2 Γ B env
                (freshInList_iff.mp hf.2 nil2 (.tail _ (.head _)))
          · simp only [freshIn, Bool.and_eq_true]
            exact ⟨hsc, sameScrutineeList_fresh base Γ B env alts hf.2⟩
        · split
          · split
            · rename_i pair2 halts
              simp only [freshIn, Bool.and_eq_true]
              refine ⟨⟨?_, by simp⟩, by simp⟩
              exact sameScrutineeWalk_fresh base pair2 Γ B env
                (freshInList_iff.mp hf.2 pair2 (.head _))
            · simp [freshIn]
          · simp only [freshIn, Bool.and_eq_true]
            exact ⟨hsc, sameScrutineeList_fresh base Γ B env alts hf.2⟩
        · split
          · split
            · split
              · rename_i alt0 _ halts
                exact sameScrutineeWalk_fresh base alt0 Γ B env
                  (freshInList_iff.mp hf.2 alt0 (.head _))
              · simp [freshIn]
            · split
              · rename_i alt1 _ halts
                exact sameScrutineeWalk_fresh base alt1 Γ B env
                  (freshInList_iff.mp hf.2 alt1 (.tail _ (.head _)))
              · simp [freshIn]
          · simp only [freshIn, Bool.and_eq_true]
            exact ⟨hsc, sameScrutineeList_fresh base Γ B env alts hf.2⟩
        · split
          · rename_i alt hget
            have _hmem : alt ∈ alts := List.mem_of_getElem? hget
            exact sameScrutineeWalk_fresh base alt Γ B env
              (freshInList_iff.mp hf.2 alt _hmem)
          · simp [freshIn]
        · cases alts with
          | nil => simp [freshIn]
          | cons alt0 rest_alts =>
            simp only []
            apply freshIn_foldl_app_vars
            exact sameScrutineeWalk_fresh base alt0 Γ B env
              (freshInList_iff.mp hf.2 alt0 (.head _))
        · simp only [freshIn, Bool.and_eq_true]
          exact ⟨hsc, sameScrutineeList_fresh base Γ B env alts hf.2⟩
        · split
          · simp only [freshIn, Bool.and_eq_true]
            exact ⟨hsc, sameScrutineeListAlts_fresh base Γ B x env alts hf.2⟩
          · split
            · simp only [freshIn, Bool.and_eq_true]
              exact ⟨hsc, sameScrutineePairAlts_fresh base Γ B x env alts hf.2⟩
            · split
              · simp only [freshIn, Bool.and_eq_true]
                exact ⟨hsc, sameScrutineeBoolAlts_fresh base Γ B x env alts hf.2⟩
              · split
                · simp only [freshIn, Bool.and_eq_true]
                  exact ⟨hsc, sameScrutineeIntAlts_fresh base Γ B x env 0 alts hf.2⟩
                · split
                  · rename_i n _
                    simp only [freshIn, Bool.and_eq_true]
                    exact ⟨hsc, sameScrutineeRecordAlts_fresh base Γ B x n env alts hf.2⟩
                  · simp only [freshIn, Bool.and_eq_true]
                    exact ⟨hsc, sameScrutineeList_fresh base Γ B env alts hf.2⟩
      · simp only [freshIn, Bool.and_eq_true]
        exact ⟨hsc, sameScrutineeList_fresh base Γ B env alts hf.2⟩
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)

  theorem sameScrutineeList_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (env : List VarId) :
      ∀ (alts : List Expr), freshInList env alts = true →
        freshInList env (sameScrutineeList base Γ B alts) = true
    | [], _ => by rw [sameScrutineeList]; simp [freshInList]
    | alt :: rest, hf => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [sameScrutineeList]
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineeWalk_fresh base alt Γ B env hf.1,
        sameScrutineeList_fresh base Γ B env rest hf.2⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineeConsAlt_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (x : VarId) (env : List VarId) (consAlt : Expr)
      (hf : freshIn env consAlt = true) :
      freshIn env (sameScrutineeConsAlt base Γ B x consAlt) = true := by
    rw [sameScrutineeConsAlt.eq_def]
    split
    · rename_i h t body
      split
      · simp only [freshIn, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, hf.2.1, sameScrutineeWalk_fresh base body _ _ (t :: h :: env) hf.2.2⟩
      · exact sameScrutineeWalk_fresh base (.Lam h (.Lam t body)) Γ B env hf
    · exact sameScrutineeWalk_fresh base consAlt Γ B env hf
  termination_by (exprSize consAlt, 1)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize]; omega)
      | (try subst_vars; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineeListAlts_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (x : VarId) (env : List VarId) :
      ∀ (alts : List Expr), freshInList env alts = true →
        freshInList env (sameScrutineeListAlts base Γ B x alts) = true
    | [], _ => by rw [sameScrutineeListAlts.eq_1]; simp [freshInList]
    | [consAlt], hf => by
      have hsize1 : exprSize consAlt ≤ exprSizeList [consAlt] := by simp only [exprSizeList]; omega
      rw [sameScrutineeListAlts.eq_def]
      dsimp only
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineeConsAlt_fresh base Γ B x env consAlt hf.1, trivial⟩
    | consAlt :: nilAlt :: rest', hf => by
      have hsize1 : exprSize consAlt ≤ exprSizeList (consAlt :: nilAlt :: rest') := by
        simp only [exprSizeList]; omega
      have hnil_lt : exprSize nilAlt < exprSizeList (consAlt :: nilAlt :: rest') := by
        simp only [exprSizeList]; have := exprSize_pos consAlt; omega
      have hrest : exprSizeList rest' < exprSizeList (consAlt :: nilAlt :: rest') := by
        simp only [exprSizeList]; have := exprSize_pos consAlt; have := exprSize_pos nilAlt; omega
      rw [sameScrutineeListAlts.eq_def]
      dsimp only
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineeConsAlt_fresh base Γ B x env consAlt hf.1,
        sameScrutineeWalk_fresh base nilAlt Γ ((x, .nil) :: B) env hf.2.1,
        sameScrutineeList_fresh base Γ B env rest' hf.2.2⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | exact Prod.Lex.left _ _ hnil_lt
      | (rcases Nat.lt_or_eq_of_le hsize1 with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineePairAlt_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (x : VarId) (env : List VarId) (pairAlt : Expr)
      (hf : freshIn env pairAlt = true) :
      freshIn env (sameScrutineePairAlt base Γ B x pairAlt) = true := by
    rw [sameScrutineePairAlt.eq_def]
    split
    · rename_i a b body
      split
      · simp only [freshIn, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, hf.2.1, sameScrutineeWalk_fresh base body _ _ (b :: a :: env) hf.2.2⟩
      · exact sameScrutineeWalk_fresh base (.Lam a (.Lam b body)) Γ B env hf
    · exact sameScrutineeWalk_fresh base pairAlt Γ B env hf
  termination_by (exprSize pairAlt, 1)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize]; omega)
      | (try subst_vars; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineePairAlts_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (x : VarId) (env : List VarId) :
      ∀ (alts : List Expr), freshInList env alts = true →
        freshInList env (sameScrutineePairAlts base Γ B x alts) = true
    | [], _ => by rw [sameScrutineePairAlts]; simp [freshInList]
    | pairAlt :: rest, hf => by
      have hsize : exprSize pairAlt ≤ exprSizeList (pairAlt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (pairAlt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos pairAlt; omega
      rw [sameScrutineePairAlts]
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineePairAlt_fresh base Γ B x env pairAlt hf.1,
        sameScrutineeList_fresh base Γ B env rest hf.2⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineeBoolAlts_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (x : VarId) (env : List VarId) :
      ∀ (alts : List Expr), freshInList env alts = true →
        freshInList env (sameScrutineeBoolAlts base Γ B x alts) = true
    | [], _ => by rw [sameScrutineeBoolAlts.eq_1]; simp [freshInList]
    | [altF], hf => by
      have hsize1 : exprSize altF ≤ exprSizeList [altF] := by simp only [exprSizeList]; omega
      rw [sameScrutineeBoolAlts.eq_def]
      dsimp only
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineeWalk_fresh base altF Γ ((x, .bool false) :: B) env hf.1, trivial⟩
    | altF :: altT :: rest', hf => by
      have hsize1 : exprSize altF ≤ exprSizeList (altF :: altT :: rest') := by
        simp only [exprSizeList]; omega
      have haltT_lt : exprSize altT < exprSizeList (altF :: altT :: rest') := by
        simp only [exprSizeList]; have := exprSize_pos altF; omega
      have hrest : exprSizeList rest' < exprSizeList (altF :: altT :: rest') := by
        simp only [exprSizeList]; have := exprSize_pos altF; have := exprSize_pos altT; omega
      rw [sameScrutineeBoolAlts.eq_def]
      dsimp only
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineeWalk_fresh base altF Γ ((x, .bool false) :: B) env hf.1,
        sameScrutineeWalk_fresh base altT Γ ((x, .bool true) :: B) env hf.2.1,
        sameScrutineeList_fresh base Γ B env rest' hf.2.2⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | exact Prod.Lex.left _ _ haltT_lt
      | (rcases Nat.lt_or_eq_of_le hsize1 with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineeIntAlts_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (x : VarId) (env : List VarId) (index : Nat) :
      ∀ (alts : List Expr), freshInList env alts = true →
        freshInList env (sameScrutineeIntAlts base Γ B x index alts) = true
    | [], _ => by rw [sameScrutineeIntAlts]; simp [freshInList]
    | alt :: rest, hf => by
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      rw [sameScrutineeIntAlts]
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨sameScrutineeWalk_fresh base alt Γ ((x, .int index) :: B) env hf.1,
        sameScrutineeIntAlts_fresh base Γ B x env (index + 1) rest hf.2⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineeRecordAlts_fresh (base : Nat) (Γ : List (VarId × Expr))
      (B : List (VarId × ScrutineeFact)) (x : VarId) (arity : Nat) (env : List VarId) :
      ∀ (alts : List Expr), freshInList env alts = true →
        freshInList env (sameScrutineeRecordAlts base Γ B x arity alts) = true
    | [], _ => by rw [sameScrutineeRecordAlts.eq_1]; simp [freshInList]
    | alt0 :: rest, hf => by
      have hsize : exprSize alt0 ≤ exprSizeList (alt0 :: rest) := by simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt0 :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt0; omega
      rw [sameScrutineeRecordAlts.eq_2]
      dsimp only
      simp only [freshInList, Bool.and_eq_true] at hf
      have hrest' := sameScrutineeList_fresh base Γ B env rest hf.2
      split
      · rename_i binders body hstrip
        split
        · have hle : exprSize body ≤ exprSizeList (alt0 :: rest) := by
            have := (stripLams_size _ _ _ _ hstrip).2
            simp only [exprSizeList]; omega
          have hspec := (stripLams_spec _ _ _ _ hstrip).1
          have hf0 := hf.1
          rw [hspec, freshIn_lambdas] at hf0
          obtain ⟨hbind, hfb⟩ := hf0
          have hfb' := sameScrutineeWalk_fresh base body (dropEnvFacts binders Γ)
            ((x, .constr 0 binders) :: dropBranchFacts binders B) (binders.reverse ++ env) hfb
          simp only [freshInList, Bool.and_eq_true]
          exact ⟨(freshIn_lambdas binders _ env).mpr ⟨hbind, hfb'⟩, hrest'⟩
        · simp only [freshInList, Bool.and_eq_true]
          exact ⟨sameScrutineeWalk_fresh base alt0 Γ B env hf.1, hrest'⟩
      · simp only [freshInList, Bool.and_eq_true]
        exact ⟨sameScrutineeWalk_fresh base alt0 Γ B env hf.1, hrest'⟩
  termination_by alts => (exprSizeList alts, 2)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))
      | (rcases Nat.lt_or_eq_of_le hle with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by simp))

  theorem sameScrutineeBindings_fresh (base : Nat) (body : Expr)
      (hb : ∀ (Γ' : List (VarId × Expr)) (B' : List (VarId × ScrutineeFact)) (env' : List VarId),
        freshIn env' body = true → freshIn env' (sameScrutineeWalk base Γ' B' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (B : List (VarId × ScrutineeFact)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (sameScrutineeBindings base Γ B bindings).1
          (sameScrutineeWalk base (sameScrutineeBindings base Γ B bindings).2.1
            (sameScrutineeBindings base Γ B bindings).2.2 body)) = true
    | [], Γ, B, env, hf => by
      rw [sameScrutineeBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ B env hf
    | (x, r, er) :: rest, Γ, B, env, hf => by
      rw [sameScrutineeBindings]
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hx⟩, hfrest⟩ := hf
      have ih := sameScrutineeBindings_fresh base body hb rest
        ((x, sameScrutineeWalk base Γ B r) :: dropEnvFact x Γ) (dropBranchFact x B) (x :: env) hfrest
      exact ⟨⟨sameScrutineeWalk_fresh base r Γ B env hfr, hx⟩, ih⟩
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

end Freshness

/-! ## Inner Application Rewrites -/

theorem FactsHold.pf_to_produces {Γ : List (VarId × Expr)} {env : List VarId} {ρ : CekEnv}
    (h : FactsHold PF Γ env ρ) : FactsHold Produces Γ env ρ :=
  fun x entry i hf hl => by
    obtain ⟨v, k, hik, hk, hv, hp⟩ := h x entry i hf hl
    exact ⟨v, k, hik, hk, hv, hp.1⟩

theorem resolveHead_compose_builtin_halts :
    ∀ (n m : Nat) (Γ : List (VarId × Expr)) (e : Expr) {b : BuiltinFun}
      {env : List VarId} {ρ : CekEnv} {t : Term},
      resolveHead m Γ (resolveHead n Γ e) = .Builtin b →
      FactsHold Produces Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t (.VBuiltin b [] (expectedArgs b))
  | 0, m, Γ, e, b, env, ρ, t, hres, hfacts, hd, hlow =>
    resolveHead_forced_halts m Γ e hres (b := b) (rem := expectedArgs b) rfl hfacts hd hlow
  | n + 1, m, Γ, e, b, env, ρ, t, hres, hfacts, hd, hlow => by
    cases e with
    | Var x =>
      rw [resolveHead_var] at hres
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at hres; cases m with | zero => simp [resolveHead] at hres | succ _ => simp [resolveHead, hf] at hres
      | some entry =>
        obtain ⟨y, rhs⟩ := entry
        rw [hf] at hres
        obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
        obtain ⟨v, k, hik, hk, hv, ⟨trhs, htrhs, hhalt⟩⟩ := hfacts x (y, rhs) i hf hi
        have hw := resolveHead_compose_builtin_halts n m Γ rhs hres (hfacts.drop hd k) (hd.drop k) htrhs
        rw [halts_unique hhalt hw] at hv
        exact halts_var_of_lookup hv
    | Builtin b' =>
      have h1 : resolveHead (n + 1) Γ (.Builtin b') = .Builtin b' := rfl
      rw [h1] at hres
      have h2 : resolveHead m Γ (.Builtin b') = .Builtin b' := by cases m <;> rfl
      rw [h2] at hres; cases hres
      rw [lowerTotalExpr_builtin] at hlow; cases hlow
      exact ⟨2, rfl⟩
    | Force _ =>
      rw [resolveHead_force] at hres; cases m <;> simp [resolveHead] at hres
    | App _ _ =>
      rw [resolveHead_app] at hres; cases m <;> simp [resolveHead] at hres
    | Lit _ | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ =>
      simp only [resolveHead] at hres; cases m <;> simp [resolveHead] at hres

theorem resolveHead_app_equalsInt_halts :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {g a : Expr} {wa : CekValue}
      {env : List VarId} {ρ : CekEnv} {t : Term},
      resolveHead n Γ e = .App g a → resolveHead 64 Γ g = .Builtin .EqualsInteger →
      FactsHold Produces Γ env ρ → EnvDistinct env → lowerTotalExpr env e = some t →
      ((∃ c : Int, a = .Lit (.Integer c, .AtomicType .TypeInteger) ∧ wa = .VCon (.Integer c)) ∨
       (∃ x ix, a = .Var x ∧ envLookupT env x = some ix ∧ ρ.lookup (ix + 1) = some wa)) →
      Halts ρ t (.VBuiltin .EqualsInteger [wa] (.one .argV)) := by
  intro n
  induction n with
  | zero =>
    intro Γ e g a wa env ρ t hres hg hfacts hd hlow ha
    rw [resolveHead_zero] at hres; subst hres
    obtain ⟨tg, ta, htg, hta, rfl⟩ := lowerTotalExpr_app_some hlow
    have hwf := resolveHead_forced_halts 64 Γ g hg (b := .EqualsInteger)
      (rem := .more .argV (.one .argV)) rfl hfacts hd htg
    have hwa : Halts ρ ta wa := by
      rcases ha with ⟨c, rfl, rfl⟩ | ⟨x, ix, rfl, hix, hvx⟩
      · rw [lowerTotalExpr_lit] at hta; cases hta
        exact halts_constant_of _ _
      · rw [lowerTotalExpr_var, hix] at hta; cases hta
        exact halts_var_of_lookup hvx
    exact halts_apply_intro hwf hwa (builtin_partial_reaches rfl rfl)
  | succ n ih =>
    intro Γ e g a wa env ρ t hres hg hfacts hd hlow ha
    cases e with
    | Var y =>
      rw [resolveHead_var] at hres
      cases hf : Γ.find? (fun entry => entry.1 == y) with
      | none => rw [hf] at hres; cases hres
      | some entry =>
        obtain ⟨y', rhs⟩ := entry
        rw [hf] at hres
        obtain ⟨iy, hiy, rfl⟩ := lowerTotalExpr_var_some hlow
        obtain ⟨vy, k, hik, hk, hvy, ⟨trhs, htrhs, hhalt⟩⟩ := hfacts y (y', rhs) iy hf hiy
        have ha' : (∃ c : Int, a = .Lit (.Integer c, .AtomicType .TypeInteger) ∧ wa = .VCon (.Integer c)) ∨
            (∃ x ix, a = .Var x ∧ envLookupT (env.drop k) x = some ix ∧
              (dropEnv k ρ).lookup (ix + 1) = some wa) := by
          rcases ha with ⟨c, rfl, rfl⟩ | ⟨x, ix, rfl, hix, hvx⟩
          · exact .inl ⟨c, rfl, rfl⟩
          · have hbound := resolveHead_app_var_bound n Γ rhs (env := env.drop k) hres
              (FactsScoped.ofFactsHold (hfacts.drop hd k)) (hd.drop k) (by simp [htrhs])
            cases hlk : envLookupT (env.drop k) x with
            | none => rw [hlk] at hbound; simp at hbound
            | some j =>
              have hj := hd.drop_lookup k hlk
              rw [hix] at hj; cases hj
              refine .inr ⟨x, j, rfl, hlk, ?_⟩
              rw [dropEnv_lookup k ρ _ (by omega), show j + 1 + k = j + k + 1 by omega]
              exact hvx
        have hres' := ih Γ rhs hres hg (hfacts.drop hd k) (hd.drop k) htrhs ha'
        rw [halts_unique hhalt hres'] at hvy
        exact halts_var_of_lookup hvy
    | App f a' =>
      rw [resolveHead_app] at hres; cases hres
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      have hwf := resolveHead_compose_builtin_halts n 64 Γ f hg hfacts hd htf
      have hwa : Halts ρ ta wa := by
        rcases ha with ⟨c, rfl, rfl⟩ | ⟨x, ix, rfl, hix, hvx⟩
        · rw [lowerTotalExpr_lit] at hta; cases hta
          exact halts_constant_of _ _
        · rw [lowerTotalExpr_var, hix] at hta; cases hta
          exact halts_var_of_lookup hvx
      exact halts_apply_intro hwf hwa (builtin_partial_reaches rfl rfl)
    | Force _ => rw [resolveHead_force] at hres; cases hres
    | Lit _ | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ | Builtin _ =>
      simp only [resolveHead] at hres; cases hres

theorem app_unary_fact_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {fn : Expr} {x : VarId} {b : BuiltinFun} {g : Expr}
    (hres : resolveHead 64 Γ fn = g) (hfb : forcedBuiltin g = some (b, .one .argV))
    (res : Expr)
    (hlow_res : ∀ env, BranchFactsBound B env → (envLookupT env x).isSome = true →
      ∃ tres, lowerTotalExpr env res = some tres)
    (hstep : ∀ env ρ ix tres, EnvDistinct env → FactsHold Produces Γ env ρ → BranchFactsHold B env ρ →
      envLookupT env x = some ix → lowerTotalExpr env res = some tres →
      ∃ vx, ρ.lookup (ix + 1) = some vx ∧
        ((∃ w, evalBuiltin b [vx] = some w ∧ ∀ π, Reaches (.compute π ρ tres) (.ret π w)) ∨
         (evalBuiltin b [vx] = none ∧ ∀ π, Reaches (.compute π ρ tres) .error))) :
    SSCRel Γ B (.App fn (.Var x)) res := by
  intro env t hd _ _ _ hB hlow
  obtain ⟨tfn, tx, htfn, htx, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htx
  obtain ⟨tres, htr⟩ := hlow_res env hB (by simp [hix])
  refine ⟨tres, htr, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨vx, hvl, hcase⟩ := hstep env ρ ix tres hd hF.1.pf_to_produces hF.2 hix htr
  have hwf := resolveHead_forced_halts 64 Γ fn hres hfb hF.1.pf_to_produces hd htfn
  have hmid : Reaches (.compute π ρ (.Apply tfn (.Var (ix + 1))))
      (.ret (.funV (.VBuiltin b [] (.one .argV)) :: π) vx) :=
    reaches_trans (reaches_of_steps 1 rfl)
      (reaches_trans (halts_on_stack hwf _)
        (reaches_trans (reaches_of_steps 1 rfl)
          (reaches_trans (halts_on_stack (halts_var_of_lookup hvl) _) (reaches_refl _))))
  rcases hcase with ⟨w, heval, htres⟩ | ⟨heval, htres⟩
  · have hfin : step (.ret (.funV (.VBuiltin b [] (.one .argV)) :: π) vx) = .ret π w := by
      simp [step, ExpectedArgs.head, ExpectedArgs.tail, heval]
    exact obsRefines_of_reaches (reaches_trans hmid ⟨1, hfin⟩) (htres π) (obsRefines_refl _)
  · have hfin : step (.ret (.funV (.VBuiltin b [] (.one .argV)) :: π) vx) = .error := by
      simp [step, ExpectedArgs.head, ExpectedArgs.tail, heval]
    exact obsRefines_of_reaches (reaches_trans hmid ⟨1, hfin⟩) (htres π) (obsRefines_refl _)

theorem app_equalsInt_left_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {function : Expr} {x : VarId} {c : Int} {k : Nat} {g : Expr}
    (hres : resolveHead 64 Γ function = .App g (.Var x))
    (hfn : resolveHead 64 Γ g = .Builtin .EqualsInteger)
    (hlook : lookupBranchFact B x = some (.int k)) :
    SSCRel Γ B (.App function (.Lit (.Integer c, .AtomicType .TypeInteger)))
      (.Lit (.Bool (Int.ofNat k == c), .AtomicType .TypeBool)) := by
  intro env t hd _ _ _ _ hlow
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  rw [lowerTotalExpr_lit] at hta; cases hta
  refine ⟨.Constant (.Bool (Int.ofNat k == c), .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix, hix, hvx⟩ := lookupBranchFact_holds hlook hF.2
  have hwf := resolveHead_app_equalsInt_halts 64 Γ function hres hfn hF.1.pf_to_produces hd htf
    (.inr ⟨x, ix, rfl, hix, hvx⟩)
  have heval : evalBuiltin .EqualsInteger [.VCon (.Integer c), .VCon (.Integer (Int.ofNat k))] =
      some (.VCon (.Bool (Int.ofNat k == c))) := rfl
  have h2 : steps 2 (.ret (.arg (.Constant (.Integer c, .AtomicType .TypeInteger)) ρ :: π)
      (.VBuiltin .EqualsInteger [.VCon (.Integer (Int.ofNat k))] (.one .argV))) =
      .ret (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer (Int.ofNat k))] (.one .argV)) :: π)
        (.VCon (.Integer c)) := rfl
  have h3 : step (.ret (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer (Int.ofNat k))] (.one .argV)) :: π)
      (.VCon (.Integer c))) = .ret π (.VCon (.Bool (Int.ofNat k == c))) := by
    simp only [step, ExpectedArgs.head, ExpectedArgs.tail]; rw [heval]
  have hsrc : Reaches (.compute π ρ (.Apply tf (.Constant (.Integer c, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Bool (Int.ofNat k == c)))) :=
    reaches_trans (reaches_of_steps 1 rfl)
      (reaches_trans (halts_on_stack hwf _)
        (reaches_trans (reaches_of_steps 2 h2) ⟨1, h3⟩))
  exact obsRefines_of_reaches hsrc ⟨1, rfl⟩ (obsRefines_refl _)

theorem app_equalsInt_right_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {function : Expr} {x : VarId} {c : Int} {k : Nat} {g : Expr}
    (hres : resolveHead 64 Γ function = .App g (.Lit (.Integer c, .AtomicType .TypeInteger)))
    (hfn : resolveHead 64 Γ g = .Builtin .EqualsInteger)
    (hlook : lookupBranchFact B x = some (.int k)) :
    SSCRel Γ B (.App function (.Var x))
      (.Lit (.Bool (Int.ofNat k == c), .AtomicType .TypeBool)) := by
  intro env t hd _ _ _ _ hlow
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hta
  refine ⟨.Constant (.Bool (Int.ofNat k == c), .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hwf := resolveHead_app_equalsInt_halts 64 Γ function hres hfn hF.1.pf_to_produces hd htf
    (.inl ⟨c, rfl, rfl⟩)
  have heval : evalBuiltin .EqualsInteger [.VCon (.Integer (Int.ofNat k)), .VCon (.Integer c)] =
      some (.VCon (.Bool (Int.ofNat k == c))) := by
    have h0 : evalBuiltin .EqualsInteger [.VCon (.Integer (Int.ofNat k)), .VCon (.Integer c)] =
        some (.VCon (.Bool (c == Int.ofNat k))) := rfl
    rw [h0]
    congr 3
    cases h1 : (c == Int.ofNat k) <;> cases h2 : (Int.ofNat k == c) <;> simp_all [BEq.beq] <;> omega
  have h2 : steps 2 (.ret (.arg (.Var (ix + 1)) ρ :: π)
      (.VBuiltin .EqualsInteger [.VCon (.Integer c)] (.one .argV))) =
      .ret (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer c)] (.one .argV)) :: π)
        (.VCon (.Integer (Int.ofNat k))) := by
    simp [steps, step, hvx]
  have h3 : step (.ret (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer c)] (.one .argV)) :: π)
      (.VCon (.Integer (Int.ofNat k)))) = .ret π (.VCon (.Bool (Int.ofNat k == c))) := by
    simp only [step, ExpectedArgs.head, ExpectedArgs.tail]; rw [heval]
  have hsrc : Reaches (.compute π ρ (.Apply tf (.Var (ix + 1))))
      (.ret π (.VCon (.Bool (Int.ofNat k == c)))) :=
    reaches_trans (reaches_of_steps 1 rfl)
      (reaches_trans (halts_on_stack hwf _)
        (reaches_trans (reaches_of_steps 2 h2) ⟨1, h3⟩))
  exact obsRefines_of_reaches hsrc ⟨1, rfl⟩ (obsRefines_refl _)

omit sv in
theorem eq_builtin_of_beq {e : Expr} {b : BuiltinFun} (h : (e == .Builtin b) = true) :
    e = .Builtin b := by
  cases e with
  | Builtin b' => rw [Moist.Verified.MIR.builtinFun_eq_of_beq h]
  | Var _ | Lit _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ => cases h

theorem sameScrutineeRewriteApp_sscRel (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact))
    (e : Expr) : SSCRel Γ B e (sameScrutineeRewriteApp Γ B e) := by
  unfold sameScrutineeRewriteApp
  split
  · rename_i fn arg
    split
    · rename_i x
      cases hlook : lookupBranchFact B x with
      | none => dsimp only; exact SSCRel.refl _ _ _
      | some fact =>
        cases fact with
        | cons h t =>
          dsimp only
          split
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .NullList) rfl _
              (fun _ _ _ => ⟨_, lowerTotalExpr_lit _ _ _⟩) ?_
            intro env ρ ix tres _ _ hB hix htr
            obtain ⟨ix', _, _, c, ty, xs, hix', _, _, hvx, _, _⟩ := lookupBranchFact_holds hlook hB
            rw [hix] at hix'; cases hix'
            rw [lowerTotalExpr_lit] at htr; cases htr
            exact ⟨_, hvx, .inl ⟨_, rfl, fun π => ⟨1, rfl⟩⟩⟩
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .HeadList) rfl (.Var h) ?_ ?_
            · intro env hB _
              obtain ⟨_, hb⟩ := lookupBranchFact_bound hlook hB
              obtain ⟨ih, hih⟩ := Option.isSome_iff_exists.mp hb.1
              exact ⟨.Var (ih + 1), by rw [lowerTotalExpr_var, hih]; rfl⟩
            · intro env ρ ix tres _ _ hB hix htr
              obtain ⟨ix', ih, _, c, ty, xs, hix', hih, _, hvx, hvh, _⟩ :=
                lookupBranchFact_holds hlook hB
              rw [hix] at hix'; cases hix'
              rw [lowerTotalExpr_var, hih] at htr; cases htr
              exact ⟨_, hvx, .inl ⟨.VCon c, rfl, fun π => ⟨1, by simp [steps, step, hvh]⟩⟩⟩
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .TailList) rfl (.Var t) ?_ ?_
            · intro env hB _
              obtain ⟨_, hb⟩ := lookupBranchFact_bound hlook hB
              obtain ⟨it, hit⟩ := Option.isSome_iff_exists.mp hb.2
              exact ⟨.Var (it + 1), by rw [lowerTotalExpr_var, hit]; rfl⟩
            · intro env ρ ix tres _ _ hB hix htr
              obtain ⟨ix', _, it, c, ty, xs, hix', _, hit, hvx, _, hvt⟩ :=
                lookupBranchFact_holds hlook hB
              rw [hix] at hix'; cases hix'
              rw [lowerTotalExpr_var, hit] at htr; cases htr
              exact ⟨_, hvx, .inl ⟨.VCon (.ConstList ty xs), rfl,
                fun π => ⟨1, by simp [steps, step, hvt]⟩⟩⟩
          · exact SSCRel.refl _ _ _
        | nil =>
          dsimp only
          split
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .NullList) rfl _
              (fun _ _ _ => ⟨_, lowerTotalExpr_lit _ _ _⟩) ?_
            intro env ρ ix tres _ _ hB hix htr
            obtain ⟨ix', ty, hix', hvx⟩ := lookupBranchFact_holds hlook hB
            rw [hix] at hix'; cases hix'
            rw [lowerTotalExpr_lit] at htr; cases htr
            exact ⟨_, hvx, .inl ⟨_, rfl, fun π => ⟨1, rfl⟩⟩⟩
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .HeadList) rfl .Error
              (fun _ _ _ => ⟨_, lowerTotalExpr_error _⟩) ?_
            intro env ρ ix tres _ _ hB hix htr
            obtain ⟨ix', ty, hix', hvx⟩ := lookupBranchFact_holds hlook hB
            rw [hix] at hix'; cases hix'
            rw [lowerTotalExpr_error] at htr; cases htr
            exact ⟨_, hvx, .inr ⟨rfl, fun π => ⟨1, rfl⟩⟩⟩
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .TailList) rfl .Error
              (fun _ _ _ => ⟨_, lowerTotalExpr_error _⟩) ?_
            intro env ρ ix tres _ _ hB hix htr
            obtain ⟨ix', ty, hix', hvx⟩ := lookupBranchFact_holds hlook hB
            rw [hix] at hix'; cases hix'
            rw [lowerTotalExpr_error] at htr; cases htr
            exact ⟨_, hvx, .inr ⟨rfl, fun π => ⟨1, rfl⟩⟩⟩
          · exact SSCRel.refl _ _ _
        | pair a b =>
          dsimp only
          split
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .FstPair) rfl (.Var a) ?_ ?_
            · intro env hB _
              obtain ⟨_, hb⟩ := lookupBranchFact_bound hlook hB
              obtain ⟨ia, hia⟩ := Option.isSome_iff_exists.mp hb.1
              exact ⟨.Var (ia + 1), by rw [lowerTotalExpr_var, hia]; rfl⟩
            · intro env ρ ix tres _ _ hB hix htr
              obtain ⟨ix', ia, _, c₁, c₂, hix', hia, _, hvx, hva, _⟩ :=
                lookupBranchFact_holds hlook hB
              rw [hix] at hix'; cases hix'
              rw [lowerTotalExpr_var, hia] at htr; cases htr
              exact ⟨_, hvx, .inl ⟨.VCon c₁, rfl, fun π => ⟨1, by simp [steps, step, hva]⟩⟩⟩
          · rename_i hres
            refine app_unary_fact_sscRel hres (b := .SndPair) rfl (.Var b) ?_ ?_
            · intro env hB _
              obtain ⟨_, hb⟩ := lookupBranchFact_bound hlook hB
              obtain ⟨ib, hib⟩ := Option.isSome_iff_exists.mp hb.2
              exact ⟨.Var (ib + 1), by rw [lowerTotalExpr_var, hib]; rfl⟩
            · intro env ρ ix tres _ _ hB hix htr
              obtain ⟨ix', _, ib, c₁, c₂, hix', _, hib, hvx, _, hvb⟩ :=
                lookupBranchFact_holds hlook hB
              rw [hix] at hix'; cases hix'
              rw [lowerTotalExpr_var, hib] at htr; cases htr
              exact ⟨_, hvx, .inl ⟨.VCon c₂, rfl, fun π => ⟨1, by simp [steps, step, hvb]⟩⟩⟩
          · exact SSCRel.refl _ _ _
        | int k =>
          dsimp only
          split
          · rename_i g c hres
            split
            · rename_i hfn
              have hfn' : resolveHead 64 Γ g = .Builtin .EqualsInteger := eq_builtin_of_beq hfn
              exact app_equalsInt_right_sscRel hres hfn' hlook
            · exact SSCRel.refl _ _ _
          · exact SSCRel.refl _ _ _
        | bool _ => exact SSCRel.refl _ _ _
        | constr _ _ => exact SSCRel.refl _ _ _
    · rename_i c
      split
      · rename_i g x hres
        split
        · rename_i hfn
          cases hlook : lookupBranchFact B x with
          | none => dsimp only; exact SSCRel.refl _ _ _
          | some fact =>
            cases fact with
            | int k =>
              dsimp only
              have hfn' : resolveHead 64 Γ g = .Builtin .EqualsInteger := eq_builtin_of_beq hfn
              exact app_equalsInt_left_sscRel hres hfn' hlook
            | _ => exact SSCRel.refl _ _ _
        · exact SSCRel.refl _ _ _
      · exact SSCRel.refl _ _ _
    · exact SSCRel.refl _ _ _
  · exact SSCRel.refl _ _ _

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

theorem case_var_cons_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x h t : VarId} {cons2 cons2' : Expr} {rest : List Expr}
    (hlook : lookupBranchFact B x = some (.cons h t))
    (hlen : (cons2 :: rest).length ≤ 2)
    (hcons : SSCRel Γ B cons2 cons2') :
    SSCRel Γ B (.Case (.Var x) (cons2 :: rest)) (.App (.App cons2' (.Var h)) (.Var t)) := by
  intro env tm hd hfresh hk hsc hB hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases ht2 : lowerTotalExpr env cons2 with
  | none => rw [ht2] at htalts; cases htalts
  | some tcons2 =>
    cases htr : MIR.lowerTotalExprList env rest with
    | none => rw [ht2, htr] at htalts; cases htalts
    | some trest =>
      rw [ht2, htr] at htalts; cases htalts
      obtain ⟨_, hb⟩ := lookupBranchFact_bound hlook hB
      obtain ⟨ih, hih⟩ := Option.isSome_iff_exists.mp hb.1
      obtain ⟨it, hit⟩ := Option.isSome_iff_exists.mp hb.2
      obtain ⟨tcons2', htcons2', hrcons⟩ := hcons env tcons2 hd hfresh.2.1 hk hsc hB ht2
      have hlow' : lowerTotalExpr env (.App (.App cons2' (.Var h)) (.Var t)) =
          some (.Apply (.Apply tcons2' (.Var (ih + 1))) (.Var (it + 1))) := by
        rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, htcons2', lowerTotalExpr_var, hih,
          lowerTotalExpr_var, hit]; rfl
      refine ⟨_, hlow', ?_⟩
      intro ρ π henv hlenρ hπ hF
      obtain ⟨ix', ih', it', c, ty, xs, hix', hih', hit', hvx, hvh, hvt⟩ :=
        lookupBranchFact_holds hlook hF.2
      rw [hix] at hix'; cases hix'
      rw [hih] at hih'; cases hih'
      rw [hit] at hit'; cases hit'
      have hlen_tr := (lowerTotalExprList_index htr).1
      have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (tcons2 :: trest))) =
          .compute ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty xs))] ++ π) ρ tcons2 := by
        rcases trest with _ | ⟨_, _ | ⟨_, _⟩⟩
        · simp [steps, step, hvx, constToTagAndFields]
        · simp [steps, step, hvx, constToTagAndFields]
        · simp at hlen hlen_tr; omega
      refine obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_refl _) ?_
      have href := hrcons ρ ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty xs))] ++ π)
        henv hlenρ (.cons (.applyArg (.vcon c)) (.cons (.applyArg (.vcon (.ConstList ty xs))) hπ)) hF
      have hargs := obs_applyArg_varArgs (idxs := [ih, it]) (vs := [.VCon c, .VCon (.ConstList ty xs)])
        rfl (fun j i v hi hv => by
          rcases j with _ | _ | _ <;> simp at hi hv
          · obtain ⟨rfl, rfl⟩ := And.intro hi hv; exact hvh
          · obtain ⟨rfl, rfl⟩ := And.intro hi hv; exact hvt) href
      simpa using hargs

theorem case_var_cons_empty_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x h t : VarId}
    (hlook : lookupBranchFact B x = some (.cons h t)) :
    SSCRel Γ B (.Case (.Var x) []) .Error := by
  intro env tm hd _ _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', _, _, c, ty, xs, hix', _, _, hvx, _, _⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [])) = .error := by
    simp [steps, step, hvx, constToTagAndFields]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem case_var_nil_some_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {a0 nil2 nil2' : Expr} {rest : List Expr}
    (hlook : lookupBranchFact B x = some .nil)
    (hlen : (a0 :: nil2 :: rest).length ≤ 2)
    (hnil : SSCRel Γ B nil2 nil2') :
    SSCRel Γ B (.Case (.Var x) (a0 :: nil2 :: rest)) nil2' := by
  intro env tm hd hfresh hk hsc hB hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases ha0 : lowerTotalExpr env a0 with
  | none => rw [ha0] at htalts; cases htalts
  | some ta0 =>
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases hn2 : lowerTotalExpr env nil2 with
    | none => rw [ha0, hn2] at htalts; cases htalts
    | some tnil2 =>
      cases htr : MIR.lowerTotalExprList env rest with
      | none => rw [ha0, hn2, htr] at htalts; cases htalts
      | some trest =>
        rw [ha0, hn2, htr] at htalts; cases htalts
        obtain ⟨tnil2', htnil2', hrnil⟩ := hnil env tnil2 hd hfresh.2.2.1 hk hsc hB hn2
        refine ⟨tnil2', htnil2', ?_⟩
        intro ρ π henv hlenρ hπ hF
        obtain ⟨ix', ty, hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
        rw [hix] at hix'; cases hix'
        have hlen_trest : trest = [] := by
          have hlen_tr := (lowerTotalExprList_index htr).1
          simp only [List.length_cons] at hlen
          have hrest_len : rest.length = 0 := by omega
          cases trest with
          | nil => rfl
          | cons _ _ => simp [hrest_len] at hlen_tr
        subst hlen_trest
        have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [ta0, tnil2])) =
            .compute π ρ tnil2 := by
          simp [steps, step, hvx, constToTagAndFields]
        exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_refl _)
          (hrnil ρ π henv hlenρ hπ hF)

theorem case_var_nil_none_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {alts : List Expr}
    (hlook : lookupBranchFact B x = some .nil)
    (hshort : alts = [] ∨ ∃ a0, alts = [a0]) :
    SSCRel Γ B (.Case (.Var x) alts) .Error := by
  intro env tm hd _ _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', ty, hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
    rcases hshort with rfl | ⟨a0, rfl⟩
    · rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
      simp [steps, step, hvx, constToTagAndFields]
    · rw [MIR.lowerTotalExprList_cons] at htalts
      cases ha0 : lowerTotalExpr env a0 with
      | none => rw [ha0] at htalts; cases htalts
      | some ta0 =>
        rw [ha0, MIR.lowerTotalExprList_nil] at htalts; cases htalts
        simp [steps, step, hvx, constToTagAndFields]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem case_var_pair_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x a b : VarId} {pair2 pair2' : Expr}
    (hlook : lookupBranchFact B x = some (.pair a b))
    (hpair : SSCRel Γ B pair2 pair2') :
    SSCRel Γ B (.Case (.Var x) [pair2]) (.App (.App pair2' (.Var a)) (.Var b)) := by
  intro env tm hd hfresh hk hsc hB hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases hp2 : lowerTotalExpr env pair2 with
  | none => rw [hp2] at htalts; cases htalts
  | some tpair2 =>
    rw [hp2, MIR.lowerTotalExprList_nil] at htalts; cases htalts
    obtain ⟨_, hb⟩ := lookupBranchFact_bound hlook hB
    obtain ⟨ia, hia⟩ := Option.isSome_iff_exists.mp hb.1
    obtain ⟨ib, hib⟩ := Option.isSome_iff_exists.mp hb.2
    obtain ⟨tpair2', htpair2', hrpair⟩ := hpair env tpair2 hd hfresh.2.1 hk hsc hB hp2
    have hlow' : lowerTotalExpr env (.App (.App pair2' (.Var a)) (.Var b)) =
        some (.Apply (.Apply tpair2' (.Var (ia + 1))) (.Var (ib + 1))) := by
      rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, htpair2', lowerTotalExpr_var, hia,
        lowerTotalExpr_var, hib]; rfl
    refine ⟨_, hlow', ?_⟩
    intro ρ π henv hlenρ hπ hF
    obtain ⟨ix', ia', ib', c₁, c₂, hix', hia', hib', hvx, hva, hvb⟩ :=
      lookupBranchFact_holds hlook hF.2
    rw [hix] at hix'; cases hix'
    rw [hia] at hia'; cases hia'
    rw [hib] at hib'; cases hib'
    have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tpair2])) =
        .compute ([.applyArg (.VCon c₁), .applyArg (.VCon c₂)] ++ π) ρ tpair2 := by
      simp [steps, step, hvx, constToTagAndFields]
    refine obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_refl _) ?_
    have href := hrpair ρ ([.applyArg (.VCon c₁), .applyArg (.VCon c₂)] ++ π)
      henv hlenρ (.cons (.applyArg (.vcon c₁)) (.cons (.applyArg (.vcon c₂)) hπ)) hF
    have hargs := obs_applyArg_varArgs (idxs := [ia, ib]) (vs := [.VCon c₁, .VCon c₂])
      rfl (fun j i v hi hv => by
        rcases j with _ | _ | _ <;> simp at hi hv
        · obtain ⟨rfl, rfl⟩ := And.intro hi hv; exact hva
        · obtain ⟨rfl, rfl⟩ := And.intro hi hv; exact hvb) href
    simpa using hargs

theorem case_var_pair_empty_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x a b : VarId} (hlook : lookupBranchFact B x = some (.pair a b)) :
    SSCRel Γ B (.Case (.Var x) []) .Error := by
  intro env tm hd _ _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', ia, ib, c₁, c₂, hix', _, _, hvx, _, _⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [])) = .error := by
    simp [steps, step, hvx, constToTagAndFields]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem case_var_bool_false_some_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {alt0 alt0' : Expr} {rest : List Expr}
    (hlook : lookupBranchFact B x = some (.bool false))
    (hlen : (alt0 :: rest).length ≤ 2)
    (halt : SSCRel Γ B alt0 alt0') :
    SSCRel Γ B (.Case (.Var x) (alt0 :: rest)) alt0' := by
  intro env tm hd hfresh hk hsc hB hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases ha0 : lowerTotalExpr env alt0 with
  | none => rw [ha0] at htalts; cases htalts
  | some talt0 =>
    cases htr : MIR.lowerTotalExprList env rest with
    | none => rw [ha0, htr] at htalts; cases htalts
    | some trest =>
      rw [ha0, htr] at htalts; cases htalts
      obtain ⟨talt0', htalt0', hralt⟩ := halt env talt0 hd hfresh.2.1 hk hsc hB ha0
      refine ⟨talt0', htalt0', ?_⟩
      intro ρ π henv hlenρ hπ hF
      obtain ⟨ix', hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
      rw [hix] at hix'; cases hix'
      have hlen_tr := (lowerTotalExprList_index htr).1
      have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (talt0 :: trest))) =
          .compute π ρ talt0 := by
        rcases trest with _ | ⟨_, _ | ⟨_, _⟩⟩
        · simp [steps, step, hvx, constToTagAndFields]
        · simp [steps, step, hvx, constToTagAndFields]
        · simp at hlen hlen_tr; omega
      exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_refl _)
        (hralt ρ π henv hlenρ hπ hF)

theorem case_var_bool_true_some_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {a0 alt1 alt1' : Expr} {rest : List Expr}
    (hlook : lookupBranchFact B x = some (.bool true))
    (hlen : (a0 :: alt1 :: rest).length ≤ 2)
    (halt : SSCRel Γ B alt1 alt1') :
    SSCRel Γ B (.Case (.Var x) (a0 :: alt1 :: rest)) alt1' := by
  intro env tm hd hfresh hk hsc hB hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases ha0 : lowerTotalExpr env a0 with
  | none => rw [ha0] at htalts; cases htalts
  | some ta0 =>
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases ha1 : lowerTotalExpr env alt1 with
    | none => rw [ha0, ha1] at htalts; cases htalts
    | some talt1 =>
      cases htr : MIR.lowerTotalExprList env rest with
      | none => rw [ha0, ha1, htr] at htalts; cases htalts
      | some trest =>
        rw [ha0, ha1, htr] at htalts; cases htalts
        obtain ⟨talt1', htalt1', hralt⟩ := halt env talt1 hd hfresh.2.2.1 hk hsc hB ha1
        refine ⟨talt1', htalt1', ?_⟩
        intro ρ π henv hlenρ hπ hF
        obtain ⟨ix', hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
        rw [hix] at hix'; cases hix'
        have hlen_trest : trest = [] := by
          have hlen_tr := (lowerTotalExprList_index htr).1
          simp only [List.length_cons] at hlen
          have hrest_len : rest.length = 0 := by omega
          cases trest with
          | nil => rfl
          | cons _ _ => simp [hrest_len] at hlen_tr
        subst hlen_trest
        have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [ta0, talt1])) =
            .compute π ρ talt1 := by
          simp [steps, step, hvx, constToTagAndFields]
        exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_refl _)
          (hralt ρ π henv hlenρ hπ hF)

theorem case_var_bool_none_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {b : Bool} {alts : List Expr}
    (hlook : lookupBranchFact B x = some (.bool b))
    (hshort : if !b then alts = [] else alts = [] ∨ ∃ a0, alts = [a0]) :
    SSCRel Γ B (.Case (.Var x) alts) .Error := by
  intro env tm hd _ _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
    cases b
    · simp only [Bool.not_false, ↓reduceIte] at hshort
      subst hshort
      rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
      simp [steps, step, hvx, constToTagAndFields]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hshort
      rcases hshort with rfl | ⟨a0, rfl⟩
      · rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
        simp [steps, step, hvx, constToTagAndFields]
      · rw [MIR.lowerTotalExprList_cons] at htalts
        cases ha0 : lowerTotalExpr env a0 with
        | none => rw [ha0] at htalts; cases htalts
        | some ta0 =>
          rw [ha0, MIR.lowerTotalExprList_nil] at htalts; cases htalts
          simp [steps, step, hvx, constToTagAndFields]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem case_var_int_some_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {k : Nat} {alts : List Expr} {alt alt' : Expr}
    (hlook : lookupBranchFact B x = some (.int k))
    (hget : alts[k]? = some alt)
    (halt : SSCRel Γ B alt alt') :
    SSCRel Γ B (.Case (.Var x) alts) alt' := by
  intro env tm hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hidx := lowerTotalExprList_index htalts
  have hlt : k < talts.length := by rw [hidx.1]; exact (List.getElem?_eq_some_iff.mp hget).1
  have htget : talts[k]? = some talts[k] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
  have halt_low : lowerTotalExpr env alt = some talts[k] := hidx.2 k alt talts[k] hget htget
  have hfa : freshIn env alt = true := freshInList_iff.mp hfresh.2 alt (List.mem_of_getElem? hget)
  obtain ⟨talt', htalt', hralt⟩ := halt env talts[k] hd hfa hk hsc hB halt_low
  refine ⟨talt', htalt', ?_⟩
  intro ρ π henv hlenρ hπ hF
  obtain ⟨ix', hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hk0 : (Int.ofNat k ≥ 0) := Int.natCast_nonneg k
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .compute π ρ talts[k] := by
    simp [steps, step, hvx, constToTagAndFields, htget]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_refl _)
    (hralt ρ π henv hlenρ hπ hF)

theorem case_var_int_none_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {k : Nat} {alts : List Expr}
    (hlook : lookupBranchFact B x = some (.int k))
    (hget : alts[k]? = none) :
    SSCRel Γ B (.Case (.Var x) alts) .Error := by
  intro env tm hd _ _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hidx := lowerTotalExprList_index htalts
  have htget : talts[k]? = none := by
    rw [List.getElem?_eq_none_iff] at hget ⊢; omega
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', hix', hvx⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hk0 : (Int.ofNat k ≥ 0) := Int.natCast_nonneg k
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
    simp [steps, step, hvx, constToTagAndFields, htget]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem case_var_constr0_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {binders : List VarId} {alt0 alt0' : Expr} {rest : List Expr}
    (hlook : lookupBranchFact B x = some (.constr 0 binders))
    (halt : SSCRel Γ B alt0 alt0') :
    SSCRel Γ B (.Case (.Var x) (alt0 :: rest)) (binders.foldl (fun f b => .App f (.Var b)) alt0') := by
  intro env tm hd hfresh hk hsc hB hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases ha0 : lowerTotalExpr env alt0 with
  | none => rw [ha0] at htalts; cases htalts
  | some talt0 =>
    cases htr : MIR.lowerTotalExprList env rest with
    | none => rw [ha0, htr] at htalts; cases htalts
    | some trest =>
      rw [ha0, htr] at htalts; cases htalts
      obtain ⟨_, hvb⟩ := lookupBranchFact_bound hlook hB
      -- Notice `binders` indices in `env` depend only on `env`, not `ρ`, wait:
      -- `ScrutineeFact.constr` stores `idxs` in `ρ`? Actually let's prove `lowerTotalExpr env (binders.foldl ...)`
      -- directly using `envLookupT` from `scrutFactVarsBound`!
      have hidxs : ∃ idxs : List Nat, binders.length = idxs.length ∧
          ∀ (j : Nat) b i, binders[j]? = some b → idxs[j]? = some i → envLookupT env b = some i := by
        clear hlow ha0 htr hfresh halt hlook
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
      obtain ⟨talt0', htalt0', hralt⟩ := halt env talt0 hd hfresh.2.1 hk hsc hB ha0
      have hlow' := lowerTotalExpr_foldl_app_vars env binders idxs alt0' talt0' hlen_bi hlook_bi htalt0'
      refine ⟨_, hlow', ?_⟩
      intro ρ π henv hlenρ hπ hF
      obtain ⟨ix', idxs', vs, hlen1, hlen2, hix', hvx, hget⟩ := lookupBranchFact_holds hlook hF.2
      rw [hix] at hix'; cases hix'
      have hidxs_eq : idxs' = idxs := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < binders.length
        · have hb : binders[j]? = some binders[j] := List.getElem?_eq_getElem hj
          have hi1 : idxs'[j]? = some idxs'[j] := List.getElem?_eq_getElem (by omega)
          have hi2 : idxs[j]? = some idxs[j] := List.getElem?_eq_getElem (by omega)
          have hv : vs[j]? = some vs[j] := List.getElem?_eq_getElem (by omega)
          have h1 := (hget j binders[j] idxs'[j] vs[j] hb hi1 hv).1
          have h2 := hlook_bi j binders[j] idxs[j] hb hi2
          rw [h1] at h2; injection h2 with h2eq; rw [hi1, hi2, h2eq]
        · have h1 : idxs'[j]? = none := by rw [List.getElem?_eq_none_iff]; omega
          have h2 : idxs[j]? = none := by rw [List.getElem?_eq_none_iff]; omega
          rw [h1, h2]
      subst hidxs_eq
      have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (talt0 :: trest))) =
          .compute (vs.map Frame.applyArg ++ π) ρ talt0 := by
        simp [steps, step, hvx]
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
        have hlt : j < binders.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
        exact (hget j binders[j] i v (List.getElem?_eq_getElem hlt) hi hv).2) href

theorem case_var_constr0_empty_sscRel {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {binders : List VarId}
    (hlook : lookupBranchFact B x = some (.constr 0 binders)) :
    SSCRel Γ B (.Case (.Var x) []) .Error := by
  intro env tm hd _ _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ix', _, _, _, _, hix', hvx, _⟩ := lookupBranchFact_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  have hsrc : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [])) = .error := by
    simp [steps, step, hvx]
  exact obsRefines_of_reaches (reaches_of_steps 3 hsrc) (reaches_of_steps 1 rfl) (obsRefines_refl _)

/-! ## Outer Case Branch-Fact Propagation -/

theorem outer_list_sscRel (base : Nat) {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {alts : List Expr}
    (hknown : knownList 64 Γ (.Var x) = true)
    (hlen : alts.length ≤ 2)
    (hcons : ∀ (consAlt : Expr), consAlt ∈ alts →
      (∀ h t body, consAlt = .Lam h (.Lam t body) →
        walkBinder base h = true → walkBinder base t = true → h ≠ x → t ≠ x → h ≠ t →
        SSCRel (dropEnvFact t (dropEnvFact h Γ)) ((x, .cons h t) :: dropBranchFact t (dropBranchFact h B))
          body (sameScrutineeWalk base (dropEnvFact t (dropEnvFact h Γ))
            ((x, .cons h t) :: dropBranchFact t (dropBranchFact h B)) body)) ∧
      SSCRel Γ B consAlt (sameScrutineeWalk base Γ B consAlt))
    (hnil : ∀ nilAlt ∈ alts, SSCRel Γ ((x, .nil) :: B) nilAlt
      (sameScrutineeWalk base Γ ((x, .nil) :: B) nilAlt))
    (hrest : ∀ alt ∈ alts, SSCRel Γ B alt (sameScrutineeWalk base Γ B alt)) :
    SSCRel Γ B (.Case (.Var x) alts)
      (.Case (.Var x) (sameScrutineeListAlts base Γ B x alts)) := by
  intro env t hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hx_bound : (envLookupT env x).isSome = true := by simp [hix]
  -- Lowering and proving refinement for each case of `alts`:
  cases alts with
  | nil =>
    rw [sameScrutineeListAlts.eq_1]
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    refine ⟨.Case (.Var (ix + 1)) [], ?_, FactRefines.refl _ _ _⟩
    rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, MIR.lowerTotalExprList_nil]; rfl
  | cons consAlt rest =>
    rw [sameScrutineeListAlts.eq_def]
    dsimp only
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases htc : lowerTotalExpr env consAlt with
    | none => rw [htc] at htalts; cases htalts
    | some tcons =>
      rw [htc] at htalts
      -- Helper for consAlt':
      have hconsAlt : ∃ tcons', lowerTotalExpr env (sameScrutineeConsAlt base Γ B x consAlt) = some tcons' ∧
          ∀ (ρ : CekEnv) (π : Stack) (c : Const) (ty : BuiltinType) (xs : List Const),
            EnvWellFormed env.length ρ → env.length ≤ ρ.length → StackWellFormed π →
            SSCFacts Γ B env ρ → ρ.lookup (ix + 1) = some (.VCon (.ConstList ty (c :: xs))) →
            ObsRefines (.compute ([Frame.applyArg (.VCon c), Frame.applyArg (.VCon (.ConstList ty xs))] ++ π) ρ tcons)
              (.compute ([Frame.applyArg (.VCon c), Frame.applyArg (.VCon (.ConstList ty xs))] ++ π) ρ tcons') := by
        rw [sameScrutineeConsAlt.eq_def]
        split
        · rename_i h t body
          split
          · rename_i hguard
            simp only [Bool.and_eq_true] at hguard
            obtain ⟨⟨⟨⟨hwh, hwt⟩, hhx⟩, htx⟩, hht⟩ := hguard
            have hhx_ne : h ≠ x := fun heq => by subst heq; simp [bne, varId_beq_self] at hhx
            have htx_ne : t ≠ x := fun heq => by subst heq; simp [bne, varId_beq_self] at htx
            have hht_ne : h ≠ t := fun heq => by subst heq; simp [bne, varId_beq_self] at hht
            have hfcons := hfresh.2.1
            simp only [freshIn, Bool.and_eq_true] at hfcons
            obtain ⟨hhf, htf, hbf⟩ := hfcons
            have hix' : envLookupT (t :: h :: env) x = some (ix + 2) := by
              have hx_ne_h : (h == x) = false := by simpa [bne] using hhx
              have hx_ne_t : (t == x) = false := by simpa [bne] using htx
              rw [envLookupT_cons_neq t x (h :: env) hx_ne_t,
                envLookupT_cons_neq h x env hx_ne_h, hix]; rfl
            have hh_idx : envLookupT (t :: h :: env) h = some 1 := by
              have hth : (t == h) = false := varId_beq_false_symm (by simpa [bne] using hht)
              rw [envLookupT_cons_neq t h (h :: env) hth,
                MIR.envLookupT_cons_of_beq (varId_beq_self h) env]; rfl
            have ht_idx : envLookupT (t :: h :: env) t = some 0 := by
              rw [MIR.envLookupT_cons_of_beq (varId_beq_self t) (h :: env)]
            obtain ⟨hd₁, hk₁, hs₁, hnone₁⟩ := enter_binder hd hk hsc hhf
            obtain ⟨hd₂, hk₂, hs₂, hnone₂⟩ := enter_binder hd₁ hk₁ hs₁ htf
            have hB₁ := hB.cons_env h
            have hB₂ := hB₁.cons_env t
            have hk_drop : dropEnvFact t (dropEnvFact h Γ) = Γ := by
              rw [dropEnvFact_bound hk hhf, dropEnvFact_bound hk₁ htf]
            have hB_drop : dropBranchFact t (dropBranchFact h B) = B := by
              rw [dropBranchFact_bound hB hhf, dropBranchFact_bound hB₁ htf]
            have hB' : BranchFactsBound ((x, .cons h t) :: dropBranchFact t (dropBranchFact h B))
                (t :: h :: env) := by
              rw [hB_drop]
              exact hB₂.add (by simp [hix']) ⟨by simp [hh_idx], by simp [ht_idx]⟩
            rw [MIR.lowerTotalExpr_lam] at htc
            cases hlam : lowerTotalExpr (h :: env) (.Lam t body) with
            | none => rw [hlam] at htc; cases htc
            | some tlam =>
              rw [hlam] at htc; cases htc
              rw [MIR.lowerTotalExpr_lam] at hlam
              cases htb : lowerTotalExpr (t :: h :: env) body with
              | none => rw [htb] at hlam; cases hlam
              | some tbody =>
                rw [htb] at hlam; cases hlam
                have hih := (hcons (.Lam h (.Lam t body)) (.head _)).1 h t body rfl hwh hwt hhx_ne htx_ne hht_ne
                have hk_drop' : KeysBound (dropEnvFact t (dropEnvFact h Γ)) (t :: h :: env) := by
                  rw [hk_drop]; exact hk₂
                have hs_drop' : FactsScoped (dropEnvFact t (dropEnvFact h Γ)) (t :: h :: env) := by
                  rw [hk_drop]; exact hs₂
                obtain ⟨tbody', htbody', hrbody⟩ := hih (t :: h :: env) tbody hd₂ hbf hk_drop' hs_drop' hB' htb
                have htcons' : lowerTotalExpr env (.Lam h (.Lam t (sameScrutineeWalk base
                    (dropEnvFact t (dropEnvFact h Γ))
                    ((x, .cons h t) :: dropBranchFact t (dropBranchFact h B)) body))) =
                    some (.Lam 0 (.Lam 0 tbody')) := by
                  rw [MIR.lowerTotalExpr_lam, MIR.lowerTotalExpr_lam, htbody']; rfl
                refine ⟨.Lam 0 (.Lam 0 tbody'), htcons', ?_⟩
                intro ρ π c ty xs henv hlenρ hπ hF hvx
                let ρ₂ := (ρ.extend (.VCon c)).extend (.VCon (.ConstList ty xs))
                have henv₂ : EnvWellFormed (t :: h :: env).length ρ₂ :=
                  envWellFormed_extend (h :: env).length
                    (envWellFormed_extend env.length henv hlenρ (.vcon c))
                    (by simp [CekEnv.extend, CekEnv.length]; omega)
                    (.vcon (.ConstList ty xs))
                have hlenρ₂ : (t :: h :: env).length ≤ ρ₂.length := by
                  simp [ρ₂, CekEnv.extend, CekEnv.length]; omega
                have hF₂ : SSCFacts (dropEnvFact t (dropEnvFact h Γ))
                    ((x, .cons h t) :: dropBranchFact t (dropBranchFact h B)) (t :: h :: env) ρ₂ := by
                  rw [hk_drop, hB_drop]
                  refine ⟨(hF.1.extend (.VCon c) hnone₁).extend (.VCon (.ConstList ty xs)) hnone₂, ?_⟩
                  refine ((hF.2.extend (.VCon c) hB hhf).extend (.VCon (.ConstList ty xs)) hB₁ htf).add ?_
                  refine ⟨ix + 2, 1, 0, c, ty, xs, hix', hh_idx, ht_idx, ?_, ?_, ?_⟩
                  · dsimp only [ρ₂, CekEnv.extend]; exact hvx
                  · dsimp only [ρ₂, CekEnv.extend]; rfl
                  · dsimp only [ρ₂, CekEnv.extend]; rfl
                have hbody_ref := hrbody ρ₂ π henv₂ hlenρ₂ hπ hF₂
                have hleft : steps 4 (.compute ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty xs))] ++ π)
                    ρ (.Lam 0 (.Lam 0 tbody))) = .compute π ρ₂ tbody := rfl
                have hright : steps 4 (.compute ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty xs))] ++ π)
                    ρ (.Lam 0 (.Lam 0 tbody'))) = .compute π ρ₂ tbody' := rfl
                exact obsRefines_of_reaches (reaches_of_steps 4 hleft) (reaches_of_steps 4 hright) hbody_ref
          · obtain ⟨tcons', htcons', hrc⟩ := (hcons (.Lam h (.Lam t body)) (.head _)).2
              env tcons hd hfresh.2.1 hk hsc hB htc
            refine ⟨tcons', htcons', fun ρ π c ty xs henv hlenρ hπ hF _ =>
              hrc ρ _ henv hlenρ (.cons (.applyArg (.vcon c)) (.cons (.applyArg (.vcon (.ConstList ty xs))) hπ)) hF⟩
        · obtain ⟨tcons', htcons', hrc⟩ := (hcons consAlt (.head _)).2
            env tcons hd hfresh.2.1 hk hsc hB htc
          refine ⟨tcons', htcons', fun ρ π c ty xs henv hlenρ hπ hF _ =>
            hrc ρ _ henv hlenρ (.cons (.applyArg (.vcon c)) (.cons (.applyArg (.vcon (.ConstList ty xs))) hπ)) hF⟩
      obtain ⟨tcons', htcons', hcons_ref⟩ := hconsAlt
      cases rest with
      | nil =>
        rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
        refine ⟨.Case (.Var (ix + 1)) [tcons'], ?_, ?_⟩
        · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
            MIR.lowerTotalExprList_cons, htcons', MIR.lowerTotalExprList_nil]; rfl
        · intro ρ π henv hlenρ hπ hF
          obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
            (by have := envLookupT_bound env x ix hix; omega)
          have hlv := knownList_sound PF_produces 64 Γ (.Var x) hknown hF.1 hd
            (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
          cases w with
          | VCon c =>
            cases c with
            | ConstList ty xs =>
              cases xs with
              | nil =>
                have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons])) = .error := by
                  simp [steps, step, hw, constToTagAndFields]
                have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons'])) = .error := by
                  simp [steps, step, hw, constToTagAndFields]
                exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2) (obsRefines_refl _)
              | cons c cs =>
                have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons])) =
                    .compute ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty cs))] ++ π) ρ tcons := by
                  simp [steps, step, hw, constToTagAndFields]
                have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons'])) =
                    .compute ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty cs))] ++ π) ρ tcons' := by
                  simp [steps, step, hw, constToTagAndFields]
                exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
                  (hcons_ref ρ π c ty cs henv hlenρ hπ hF hw)
            | _ => cases hlv
          | _ => cases hlv
      | cons nilAlt rest' =>
        have hnil_nil : rest' = [] := by
          cases rest' with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hnil_nil
        simp only [freshInList, Bool.and_eq_true] at hfresh
        rw [MIR.lowerTotalExprList_cons] at htalts
        cases htn : lowerTotalExpr env nilAlt with
        | none => rw [htn] at htalts; cases htalts
        | some tnil =>
          rw [htn, MIR.lowerTotalExprList_nil] at htalts; cases htalts
          obtain ⟨tnil', htnil', hrnil⟩ := hnil nilAlt (.tail _ (.head _))
            env tnil hd hfresh.2.2.1 hk hsc (hB.add hx_bound trivial) htn
          refine ⟨.Case (.Var (ix + 1)) [tcons', tnil'], ?_, ?_⟩
          · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
              MIR.lowerTotalExprList_cons, htcons', MIR.lowerTotalExprList_cons, htnil',
              sameScrutineeList.eq_1, MIR.lowerTotalExprList_nil]; rfl
          · intro ρ π henv hlenρ hπ hF
            obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
              (by have := envLookupT_bound env x ix hix; omega)
            have hlv := knownList_sound PF_produces 64 Γ (.Var x) hknown hF.1 hd
              (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
            cases w with
            | VCon c =>
              cases c with
              | ConstList ty xs =>
                cases xs with
                | nil =>
                  have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons, tnil])) = .compute π ρ tnil := by
                    simp [steps, step, hw, constToTagAndFields]
                  have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons', tnil'])) = .compute π ρ tnil' := by
                    simp [steps, step, hw, constToTagAndFields]
                  have hFnil : SSCFacts Γ ((x, .nil) :: B) env ρ :=
                    ⟨hF.1, hF.2.add ⟨ix, ty, hix, hw⟩⟩
                  exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
                    (hrnil ρ π henv hlenρ hπ hFnil)
                | cons c cs =>
                  have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons, tnil])) =
                      .compute ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty cs))] ++ π) ρ tcons := by
                    simp [steps, step, hw, constToTagAndFields]
                  have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tcons', tnil'])) =
                      .compute ([.applyArg (.VCon c), .applyArg (.VCon (.ConstList ty cs))] ++ π) ρ tcons' := by
                    simp [steps, step, hw, constToTagAndFields]
                  exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
                    (hcons_ref ρ π c ty cs henv hlenρ hπ hF hw)
              | _ => cases hlv
            | _ => cases hlv

theorem outer_pair_sscRel (base : Nat) {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {alts : List Expr}
    (hknown : constructorPair 64 Γ (.Var x) = true)
    (hlen : alts.length ≤ 1)
    (hpair : ∀ (pairAlt : Expr), pairAlt ∈ alts →
      (∀ a b body, pairAlt = .Lam a (.Lam b body) →
        walkBinder base a = true → walkBinder base b = true → a ≠ x → b ≠ x → a ≠ b →
        SSCRel (dropEnvFact b (dropEnvFact a Γ)) ((x, .pair a b) :: dropBranchFact b (dropBranchFact a B))
          body (sameScrutineeWalk base (dropEnvFact b (dropEnvFact a Γ))
            ((x, .pair a b) :: dropBranchFact b (dropBranchFact a B)) body)) ∧
      SSCRel Γ B pairAlt (sameScrutineeWalk base Γ B pairAlt))
    (hrest : ∀ alt ∈ alts, SSCRel Γ B alt (sameScrutineeWalk base Γ B alt)) :
    SSCRel Γ B (.Case (.Var x) alts)
      (.Case (.Var x) (sameScrutineePairAlts base Γ B x alts)) := by
  intro env t hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  cases alts with
  | nil =>
    rw [sameScrutineePairAlts]
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    refine ⟨.Case (.Var (ix + 1)) [], ?_, FactRefines.refl _ _ _⟩
    rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, MIR.lowerTotalExprList_nil]; rfl
  | cons pairAlt rest =>
    have hrest_nil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hrest_nil
    rw [sameScrutineePairAlts]
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases htp : lowerTotalExpr env pairAlt with
    | none => rw [htp] at htalts; cases htalts
    | some tpair =>
      rw [htp, MIR.lowerTotalExprList_nil] at htalts; cases htalts
      have hpairAlt : ∃ tpair', lowerTotalExpr env (sameScrutineePairAlt base Γ B x pairAlt) = some tpair' ∧
          ∀ (ρ : CekEnv) (π : Stack) (c₁ c₂ : Const),
            EnvWellFormed env.length ρ → env.length ≤ ρ.length → StackWellFormed π →
            SSCFacts Γ B env ρ → ρ.lookup (ix + 1) = some (.VCon (.Pair (c₁, c₂))) →
            ObsRefines (.compute ([Frame.applyArg (.VCon c₁), Frame.applyArg (.VCon c₂)] ++ π) ρ tpair)
              (.compute ([Frame.applyArg (.VCon c₁), Frame.applyArg (.VCon c₂)] ++ π) ρ tpair') := by
        rw [sameScrutineePairAlt.eq_def]
        split
        · rename_i a b body
          split
          · rename_i hguard
            simp only [Bool.and_eq_true] at hguard
            obtain ⟨⟨⟨⟨hwa, hwb⟩, hax⟩, hbx⟩, hab⟩ := hguard
            have hax_ne : a ≠ x := fun heq => by subst heq; simp [bne, varId_beq_self] at hax
            have hbx_ne : b ≠ x := fun heq => by subst heq; simp [bne, varId_beq_self] at hbx
            have hab_ne : a ≠ b := fun heq => by subst heq; simp [bne, varId_beq_self] at hab
            have hfpair := hfresh.2.1
            simp only [freshIn, Bool.and_eq_true] at hfpair
            obtain ⟨haf, hbf, hbodyf⟩ := hfpair
            have hix' : envLookupT (b :: a :: env) x = some (ix + 2) := by
              have hx_ne_a : (a == x) = false := by simpa [bne] using hax
              have hx_ne_b : (b == x) = false := by simpa [bne] using hbx
              rw [envLookupT_cons_neq b x (a :: env) hx_ne_b,
                envLookupT_cons_neq a x env hx_ne_a, hix]; rfl
            have ha_idx : envLookupT (b :: a :: env) a = some 1 := by
              have hba : (b == a) = false := varId_beq_false_symm (by simpa [bne] using hab)
              rw [envLookupT_cons_neq b a (a :: env) hba,
                MIR.envLookupT_cons_of_beq (varId_beq_self a) env]; rfl
            have hb_idx : envLookupT (b :: a :: env) b = some 0 := by
              rw [MIR.envLookupT_cons_of_beq (varId_beq_self b) (a :: env)]
            obtain ⟨hd₁, hk₁, hs₁, hnone₁⟩ := enter_binder hd hk hsc haf
            obtain ⟨hd₂, hk₂, hs₂, hnone₂⟩ := enter_binder hd₁ hk₁ hs₁ hbf
            have hB₁ := hB.cons_env a
            have hB₂ := hB₁.cons_env b
            have hk_drop : dropEnvFact b (dropEnvFact a Γ) = Γ := by
              rw [dropEnvFact_bound hk haf, dropEnvFact_bound hk₁ hbf]
            have hB_drop : dropBranchFact b (dropBranchFact a B) = B := by
              rw [dropBranchFact_bound hB haf, dropBranchFact_bound hB₁ hbf]
            have hB' : BranchFactsBound ((x, .pair a b) :: dropBranchFact b (dropBranchFact a B))
                (b :: a :: env) := by
              rw [hB_drop]
              exact hB₂.add (by simp [hix']) ⟨by simp [ha_idx], by simp [hb_idx]⟩
            rw [MIR.lowerTotalExpr_lam] at htp
            cases hlam : lowerTotalExpr (a :: env) (.Lam b body) with
            | none => rw [hlam] at htp; cases htp
            | some tlam =>
              rw [hlam] at htp; cases htp
              rw [MIR.lowerTotalExpr_lam] at hlam
              cases htb : lowerTotalExpr (b :: a :: env) body with
              | none => rw [htb] at hlam; cases hlam
              | some tbody =>
                rw [htb] at hlam; cases hlam
                have hih := (hpair (.Lam a (.Lam b body)) (.head _)).1 a b body rfl hwa hwb hax_ne hbx_ne hab_ne
                have hk_drop' : KeysBound (dropEnvFact b (dropEnvFact a Γ)) (b :: a :: env) := by
                  rw [hk_drop]; exact hk₂
                have hs_drop' : FactsScoped (dropEnvFact b (dropEnvFact a Γ)) (b :: a :: env) := by
                  rw [hk_drop]; exact hs₂
                obtain ⟨tbody', htbody', hrbody⟩ := hih (b :: a :: env) tbody hd₂ hbodyf hk_drop' hs_drop' hB' htb
                have htpair' : lowerTotalExpr env (.Lam a (.Lam b (sameScrutineeWalk base
                    (dropEnvFact b (dropEnvFact a Γ))
                    ((x, .pair a b) :: dropBranchFact b (dropBranchFact a B)) body))) =
                    some (.Lam 0 (.Lam 0 tbody')) := by
                  rw [MIR.lowerTotalExpr_lam, MIR.lowerTotalExpr_lam, htbody']; rfl
                refine ⟨.Lam 0 (.Lam 0 tbody'), htpair', ?_⟩
                intro ρ π c₁ c₂ henv hlenρ hπ hF hvx
                let ρ₂ := (ρ.extend (.VCon c₁)).extend (.VCon c₂)
                have henv₂ : EnvWellFormed (b :: a :: env).length ρ₂ :=
                  envWellFormed_extend (a :: env).length
                    (envWellFormed_extend env.length henv hlenρ (.vcon c₁))
                    (by simp [CekEnv.extend, CekEnv.length]; omega)
                    (.vcon c₂)
                have hlenρ₂ : (b :: a :: env).length ≤ ρ₂.length := by
                  simp [ρ₂, CekEnv.extend, CekEnv.length]; omega
                have hF₂ : SSCFacts (dropEnvFact b (dropEnvFact a Γ))
                    ((x, .pair a b) :: dropBranchFact b (dropBranchFact a B)) (b :: a :: env) ρ₂ := by
                  rw [hk_drop, hB_drop]
                  refine ⟨(hF.1.extend (.VCon c₁) hnone₁).extend (.VCon c₂) hnone₂, ?_⟩
                  refine ((hF.2.extend (.VCon c₁) hB haf).extend (.VCon c₂) hB₁ hbf).add ?_
                  refine ⟨ix + 2, 1, 0, c₁, c₂, hix', ha_idx, hb_idx, ?_, ?_, ?_⟩
                  · dsimp only [ρ₂, CekEnv.extend]; exact hvx
                  · dsimp only [ρ₂, CekEnv.extend]; rfl
                  · dsimp only [ρ₂, CekEnv.extend]; rfl
                have hbody_ref := hrbody ρ₂ π henv₂ hlenρ₂ hπ hF₂
                have hleft : steps 4 (.compute ([.applyArg (.VCon c₁), .applyArg (.VCon c₂)] ++ π)
                    ρ (.Lam 0 (.Lam 0 tbody))) = .compute π ρ₂ tbody := rfl
                have hright : steps 4 (.compute ([.applyArg (.VCon c₁), .applyArg (.VCon c₂)] ++ π)
                    ρ (.Lam 0 (.Lam 0 tbody'))) = .compute π ρ₂ tbody' := rfl
                exact obsRefines_of_reaches (reaches_of_steps 4 hleft) (reaches_of_steps 4 hright) hbody_ref
          · obtain ⟨tpair', htpair', hrp⟩ := (hpair (.Lam a (.Lam b body)) (.head _)).2
              env tpair hd hfresh.2.1 hk hsc hB htp
            refine ⟨tpair', htpair', fun ρ π c₁ c₂ henv hlenρ hπ hF _ =>
              hrp ρ _ henv hlenρ (.cons (.applyArg (.vcon c₁)) (.cons (.applyArg (.vcon c₂)) hπ)) hF⟩
        · obtain ⟨tpair', htpair', hrp⟩ := (hpair pairAlt (.head _)).2
            env tpair hd hfresh.2.1 hk hsc hB htp
          refine ⟨tpair', htpair', fun ρ π c₁ c₂ henv hlenρ hπ hF _ =>
            hrp ρ _ henv hlenρ (.cons (.applyArg (.vcon c₁)) (.cons (.applyArg (.vcon c₂)) hπ)) hF⟩
      obtain ⟨tpair', htpair', hpair_ref⟩ := hpairAlt
      refine ⟨.Case (.Var (ix + 1)) [tpair'], ?_, ?_⟩
      · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
          MIR.lowerTotalExprList_cons, htpair', sameScrutineeList.eq_1,
          MIR.lowerTotalExprList_nil]; rfl
      · intro ρ π henv hlenρ hπ hF
        obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
          (by have := envLookupT_bound env x ix hix; omega)
        obtain ⟨i, fields, rfl⟩ := constructorPair_sound PF_produces 64 Γ (.Var x) hknown hF.1 hd
          (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
        have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tpair])) =
            .compute ([.applyArg (.VCon (.Integer i)), .applyArg (.VCon (.dataList fields))] ++ π) ρ tpair := by
          simp [steps, step, hw, constToTagAndFields]
        have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [tpair'])) =
            .compute ([.applyArg (.VCon (.Integer i)), .applyArg (.VCon (.dataList fields))] ++ π) ρ tpair' := by
          simp [steps, step, hw, constToTagAndFields]
        exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
          (hpair_ref ρ π (.Integer i) (.dataList fields) henv hlenρ hπ hF hw)

theorem outer_bool_sscRel (base : Nat) {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {alts : List Expr}
    (hknown : knownBoolean 64 Γ (.Var x) = true)
    (hlen : alts.length ≤ 2)
    (hfalse : ∀ altF ∈ alts, SSCRel Γ ((x, .bool false) :: B) altF
      (sameScrutineeWalk base Γ ((x, .bool false) :: B) altF))
    (htrue : ∀ altT ∈ alts, SSCRel Γ ((x, .bool true) :: B) altT
      (sameScrutineeWalk base Γ ((x, .bool true) :: B) altT)) :
    SSCRel Γ B (.Case (.Var x) alts)
      (.Case (.Var x) (sameScrutineeBoolAlts base Γ B x alts)) := by
  intro env t hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hx_bound : (envLookupT env x).isSome = true := by simp [hix]
  cases alts with
  | nil =>
    rw [sameScrutineeBoolAlts.eq_1]
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    refine ⟨.Case (.Var (ix + 1)) [], ?_, FactRefines.refl _ _ _⟩
    rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, MIR.lowerTotalExprList_nil]; rfl
  | cons altF rest =>
    rw [sameScrutineeBoolAlts.eq_def]; dsimp only
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases haf : lowerTotalExpr env altF with
    | none => rw [haf] at htalts; cases htalts
    | some taltF =>
      rw [haf] at htalts
      obtain ⟨taltF', htaltF', hrF⟩ := hfalse altF (.head _)
        env taltF hd hfresh.2.1 hk hsc (hB.add hx_bound trivial) haf
      cases rest with
      | nil =>
        rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
        refine ⟨.Case (.Var (ix + 1)) [taltF'], ?_, ?_⟩
        · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
            MIR.lowerTotalExprList_cons, htaltF', MIR.lowerTotalExprList_nil]; rfl
        · intro ρ π henv hlenρ hπ hF
          obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
            (by have := envLookupT_bound env x ix hix; omega)
          obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ (.Var x) hknown hF.1 hd
            (by simp [freshIn]) (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
          cases b with
          | false =>
            have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF])) = .compute π ρ taltF := by
              simp [steps, step, hw, constToTagAndFields]
            have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF'])) = .compute π ρ taltF' := by
              simp [steps, step, hw, constToTagAndFields]
            have hFf : SSCFacts Γ ((x, .bool false) :: B) env ρ := ⟨hF.1, hF.2.add ⟨ix, hix, hw⟩⟩
            exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
              (hrF ρ π henv hlenρ hπ hFf)
          | true =>
            have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF])) = .error := by
              simp [steps, step, hw, constToTagAndFields]
            have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF'])) = .error := by
              simp [steps, step, hw, constToTagAndFields]
            exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2) (obsRefines_refl _)
      | cons altT rest' =>
        have hrest_nil : rest' = [] := by
          cases rest' with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hrest_nil
        simp only [freshInList, Bool.and_eq_true] at hfresh
        rw [MIR.lowerTotalExprList_cons] at htalts
        cases hat : lowerTotalExpr env altT with
        | none => rw [hat] at htalts; cases htalts
        | some taltT =>
          rw [hat, MIR.lowerTotalExprList_nil] at htalts; cases htalts
          obtain ⟨taltT', htaltT', hrT⟩ := htrue altT (.tail _ (.head _))
            env taltT hd hfresh.2.2.1 hk hsc (hB.add hx_bound trivial) hat
          refine ⟨.Case (.Var (ix + 1)) [taltF', taltT'], ?_, ?_⟩
          · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
              MIR.lowerTotalExprList_cons, htaltF', MIR.lowerTotalExprList_cons, htaltT',
              sameScrutineeList.eq_1, MIR.lowerTotalExprList_nil]; rfl
          · intro ρ π henv hlenρ hπ hF
            obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
              (by have := envLookupT_bound env x ix hix; omega)
            obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ (.Var x) hknown hF.1 hd
              (by simp [freshIn]) (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
            cases b with
            | false =>
              have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF, taltT])) = .compute π ρ taltF := by
                simp [steps, step, hw, constToTagAndFields]
              have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF', taltT'])) = .compute π ρ taltF' := by
                simp [steps, step, hw, constToTagAndFields]
              have hFf : SSCFacts Γ ((x, .bool false) :: B) env ρ := ⟨hF.1, hF.2.add ⟨ix, hix, hw⟩⟩
              exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
                (hrF ρ π henv hlenρ hπ hFf)
            | true =>
              have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF, taltT])) = .compute π ρ taltT := by
                simp [steps, step, hw, constToTagAndFields]
              have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) [taltF', taltT'])) = .compute π ρ taltT' := by
                simp [steps, step, hw, constToTagAndFields]
              have hFt : SSCFacts Γ ((x, .bool true) :: B) env ρ := ⟨hF.1, hF.2.add ⟨ix, hix, hw⟩⟩
              exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
                (hrT ρ π henv hlenρ hπ hFt)

def IntAltsSSCRel (base : Nat) (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact))
    (x : VarId) : Nat → List Expr → List Expr → Prop
  | _, [], [] => True
  | index, alt :: rest, alt' :: rest' =>
    SSCRel Γ ((x, .int index) :: B) alt alt' ∧ IntAltsSSCRel base Γ B x (index + 1) rest rest'
  | _, _, _ => False

theorem IntAltsSSCRel.lower {base : Nat} {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} :
    ∀ {index : Nat} {alts alts' : List Expr},
      IntAltsSSCRel base Γ B x index alts alts' →
      ∀ env talts, EnvDistinct env → freshInList env alts = true → KeysBound Γ env →
        FactsScoped Γ env → BranchFactsBound B env → (envLookupT env x).isSome = true →
        MIR.lowerTotalExprList env alts = some talts →
        ∃ talts', MIR.lowerTotalExprList env alts' = some talts' ∧ talts'.length = talts.length ∧
          ∀ (k : Nat) (talt talt' : Term), talts[k]? = some talt → talts'[k]? = some talt' →
            FactRefines env.length (SSCFacts Γ ((x, .int (index + k)) :: B) env) talt talt'
  | _, [], [], _, env, talts, _, _, _, _, _, _, hlow => by
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, rfl, fun k _ _ hk _ => by simp at hk⟩
  | _, [], _ :: _, h, _, _, _, _, _, _, _, _, _ => absurd h id
  | _, _ :: _, [], h, _, _, _, _, _, _, _, _, _ => absurd h id
  | index, alt :: rest, alt' :: rest', ⟨halt, hrest⟩, env, talts, hd, hfresh, hk, hsc, hB, hx, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env alt with
    | none => rw [ha] at hlow; cases hlow
    | some talt =>
      cases hr : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hr] at hlow; cases hlow
      | some trest =>
        rw [ha, hr] at hlow; cases hlow
        obtain ⟨talt', htalt', href⟩ := halt env talt hd hfresh.1 hk hsc (hB.add hx trivial) ha
        obtain ⟨trest', htrest', hlen, hrest_ref⟩ :=
          IntAltsSSCRel.lower hrest env trest hd hfresh.2 hk hsc hB hx hr
        refine ⟨talt' :: trest', by rw [MIR.lowerTotalExprList_cons, htalt', htrest']; rfl,
          by simp [hlen], fun k ta ta' hk0 hk' => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk0 hk'
          subst hk0 hk'; simpa using href
        | succ k =>
          rw [show index + (k + 1) = (index + 1) + k by omega]
          exact hrest_ref k ta ta' (by simpa using hk0) (by simpa using hk')

theorem outer_int_sscRel (base : Nat) {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {alts : List Expr}
    (hknown : knownInteger 64 Γ (.Var x) = true)
    (halts : ∀ (index : Nat) alt, alt ∈ alts → SSCRel Γ ((x, .int index) :: B) alt
      (sameScrutineeWalk base Γ ((x, .int index) :: B) alt)) :
    SSCRel Γ B (.Case (.Var x) alts)
      (.Case (.Var x) (sameScrutineeIntAlts base Γ B x 0 alts)) := by
  have hrel : ∀ (index : Nat) (as : List Expr),
      (∀ (i : Nat) a, a ∈ as → SSCRel Γ ((x, .int i) :: B) a
        (sameScrutineeWalk base Γ ((x, .int i) :: B) a)) →
      IntAltsSSCRel base Γ B x index as (sameScrutineeIntAlts base Γ B x index as) := by
    intro index as
    induction as generalizing index with
    | nil => intro _; rw [sameScrutineeIntAlts]; trivial
    | cons a rest ih =>
      intro ha
      rw [sameScrutineeIntAlts]
      exact ⟨ha index a (.head _), ih (index + 1) (fun i b hb => ha i b (.tail _ hb))⟩
  intro env t hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  obtain ⟨talts', htalts', hlen, href⟩ :=
    IntAltsSSCRel.lower (hrel 0 alts halts) env talts hd hfresh.2 hk hsc hB (by simp [hix]) htalts
  refine ⟨.Case (.Var (ix + 1)) talts', ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, htalts']; rfl
  · intro ρ π henv hlenρ hπ hF
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
      (by have := envLookupT_bound env x ix hix; omega)
    obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ (.Var x) hknown hF.1 hd
      (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
    by_cases hn0 : 0 ≤ n
    · have hof : Int.ofNat n.toNat = n := Int.toNat_of_nonneg hn0
      let k := n.toNat
      have hk_eq : n = Int.ofNat k := hof.symm
      rw [hk_eq] at hw
      cases hget : talts[k]? with
      | none =>
        have hlt : talts.length ≤ k := by rw [List.getElem?_eq_none_iff] at hget; exact hget
        have hget' : talts'[k]? = none := by rw [List.getElem?_eq_none_iff]; omega
        have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
          simp [steps, step, hw, constToTagAndFields, hget]
        have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts')) = .error := by
          simp [steps, step, hw, constToTagAndFields, hget']
        exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2) (obsRefines_refl _)
      | some talt =>
        have hlt : k < talts.length := (List.getElem?_eq_some_iff.mp hget).1
        have hget' : talts'[k]? = some talts'[k] := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
        have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .compute π ρ talt := by
          simp [steps, step, hw, constToTagAndFields, hget]
        have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts')) = .compute π ρ talts'[k] := by
          simp [steps, step, hw, constToTagAndFields, hget']
        have hFk : SSCFacts Γ ((x, .int k) :: B) env ρ := ⟨hF.1, hF.2.add ⟨ix, hix, hw⟩⟩
        exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
          (href k talt talts'[k] hget hget' ρ π henv hlenρ hπ (by simpa using hFk))
    · have hn_neg : ¬ n ≥ 0 := hn0
      have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
        simp [steps, step, hw, constToTagAndFields, hn_neg]
      have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts')) = .error := by
        simp [steps, step, hw, constToTagAndFields, hn_neg]
      exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2) (obsRefines_refl _)

omit sv in
theorem recordArity_isRecord {s : Shape} {arity : Nat}
    (h : recordArity? s = some arity) : s.isRecord arity = true := by
  unfold recordArity? Shape.isRecord at *
  split at h
  · rename_i hzero
    cases hat : s.atTag 0 with
    | unknown => rw [hat] at h; cases h
    | unreachable => rw [hat] at h; cases h
    | fields shapes =>
      rw [hat] at h; simp only [Option.some.injEq] at h; subst h
      simp [hzero]
  · cases h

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
private theorem isNone_of_cons_isNone {y z : VarId} {env : List VarId}
    (h : (envLookupT (y :: env) z).isNone = true) : (envLookupT env z).isNone = true := by
  rw [envLookupT_cons] at h
  split at h
  · cases h
  · simpa [Option.isNone_map] using h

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
  | y :: ys => by simpa [List.cons_append] using (KeysBound.append_env h ys).cons_env y

omit sv in
theorem FactsScoped.cons_unbound {Γ : List (VarId × Expr)} {env : List VarId}
    (hk : KeysBound Γ env) (hs : FactsScoped Γ env) {y : VarId} (hy : (envLookupT env y).isNone = true) :
    FactsScoped Γ (y :: env) := by
  intro z entry i hf hl
  have hmem : (envLookupT env entry.1).isSome = true := hk entry (List.mem_of_find?_eq_some hf)
  have hbeq : (entry.1 == z) = true := by simpa using List.find?_some hf
  have hzb : (envLookupT env z).isSome = true := by rwa [← envLookupT_congr hbeq]
  have hne : (y == z) = false := varId_beq_false_symm (envLookupT_extend_neq hzb hy)
  rw [envLookupT_cons_neq y z env hne] at hl
  cases hl₀ : envLookupT env z with
  | none => rw [hl₀] at hl; cases hl
  | some i₀ =>
    rw [hl₀] at hl; simp only [Option.map_some, Option.some.injEq] at hl; subst hl
    obtain ⟨k, hik, hkd, hlow⟩ := hs z entry i₀ hf hl₀
    refine ⟨k + 1, by omega, by simp; omega, ?_⟩
    simpa [List.drop_succ_cons] using hlow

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

theorem listRel_sameScrutineeList (base : Nat) (Γ : List (VarId × Expr))
    (B : List (VarId × ScrutineeFact)) :
    ∀ (alts : List Expr), (∀ alt ∈ alts, SSCRel Γ B alt (sameScrutineeWalk base Γ B alt)) →
      ListRel (SSCRel Γ B) alts (sameScrutineeList base Γ B alts)
  | [], _ => by rw [sameScrutineeList]; trivial
  | a :: as, h => by
    rw [sameScrutineeList]
    exact ⟨h a (.head _), listRel_sameScrutineeList base Γ B as (fun b hb => h b (.tail _ hb))⟩

theorem outer_record_sscRel (base : Nat) {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {arity : Nat} {alts : List Expr}
    (hrec : recordArity? (shapeOf recordFuel recordDepth Γ (.Var x)) = some arity)
    (halt0 : ∀ alt0 ∈ alts, ∀ binders body, stripLams arity alt0 = some (binders, body) →
      binders.all (walkBinder base) = true → x ∉ binders → NamesDistinct binders →
      SSCRel (dropEnvFacts binders Γ) ((x, .constr 0 binders) :: dropBranchFacts binders B)
        body (sameScrutineeWalk base (dropEnvFacts binders Γ)
          ((x, .constr 0 binders) :: dropBranchFacts binders B) body))
    (hrest : ∀ alt ∈ alts, SSCRel Γ B alt (sameScrutineeWalk base Γ B alt)) :
    SSCRel Γ B (.Case (.Var x) alts)
      (.Case (.Var x) (sameScrutineeRecordAlts base Γ B x arity alts)) := by
  intro env t hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  cases alts with
  | nil =>
    rw [sameScrutineeRecordAlts.eq_1]
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    refine ⟨.Case (.Var (ix + 1)) [], ?_, FactRefines.refl _ _ _⟩
    rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, MIR.lowerTotalExprList_nil]; rfl
  | cons alt0 rest =>
    rw [sameScrutineeRecordAlts.eq_2]; dsimp only
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases ha0 : lowerTotalExpr env alt0 with
    | none => rw [ha0] at htalts; cases htalts
    | some talt0 =>
      cases htr : MIR.lowerTotalExprList env rest with
      | none => rw [ha0, htr] at htalts; cases htalts
      | some trest =>
        rw [ha0, htr] at htalts; cases htalts
        obtain ⟨trest', htrest', _⟩ := SSCRel.list
          (listRel_sameScrutineeList base Γ B rest (fun a ha => hrest a (.tail _ ha)))
          env trest hd hfresh.2.2 hk hsc hB htr
        cases hstrip : stripLams arity alt0 with
        | none =>
          obtain ⟨talt0', htalt0', hr0⟩ := hrest alt0 (.head _) env talt0 hd hfresh.2.1 hk hsc hB ha0
          refine ⟨.Case (.Var (ix + 1)) (talt0' :: trest'), ?_, ?_⟩
          · dsimp only
            rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
              MIR.lowerTotalExprList_cons, htalt0', htrest']; rfl
          · intro ρ π henv hlenρ hπ hF
            obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
              (by have := envLookupT_bound env x ix hix; omega)
            have hshape := shapeOf_sound PF_hP PF_push recordFuel recordDepth Γ (.Var x) hF.1 hd
              (by simp [freshIn]) (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
            obtain ⟨vs, rfl, _⟩ := isRecord_holds (recordArity_isRecord hrec) hshape
            have hwf := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
              (by have := envLookupT_bound env x ix hix; omega)
            obtain ⟨w', hlk, hvwf⟩ := hwf
            rw [hw] at hlk; cases hlk
            have hfs : ValueListWellFormed vs := by cases hvwf with | vconstr _ hfs => exact hfs
            have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (talt0 :: trest))) =
                .compute (vs.map Frame.applyArg ++ π) ρ talt0 := by simp [steps, step, hw]
            have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (talt0' :: trest'))) =
                .compute (vs.map Frame.applyArg ++ π) ρ talt0' := by simp [steps, step, hw]
            exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
              (hr0 ρ (vs.map Frame.applyArg ++ π) henv hlenρ (stackWellFormed_applyArgs hfs hπ) hF)
        | some p =>
          obtain ⟨binders, body⟩ := p
          dsimp only
          by_cases hguard : (binders.all (walkBinder base) && !binders.contains x && namesDistinctBool binders) = true
          · simp only [hguard, ↓reduceIte]
            have hguard' := hguard
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard'
            obtain ⟨⟨hwb, hnotx⟩, hndb⟩ := hguard'
            have hnd : NamesDistinct binders := namesDistinctBool_spec hndb
            have hx_not_mem : x ∉ binders := by
              intro hmem
              have hc : binders.contains x = true := by
                rw [List.contains_iff_exists_mem_beq]; exact ⟨x, hmem, varId_beq_self x⟩
              rw [hc] at hnotx; cases hnotx
            obtain ⟨rfl, hlen_ba⟩ := stripLams_spec arity alt0 binders body hstrip
            obtain ⟨hbf, hd'⟩ := fresh_lambdas hfresh.2.1 hd
            have hu : ∀ b ∈ binders, (envLookupT env b).isNone = true :=
              freshIn_lambdas_unbound binders body env hfresh.2.1
            have hu_none : ∀ b ∈ binders, envLookupT env b = none :=
              fun b hb => Option.isNone_iff_eq_none.mp (hu b hb)
            have hk_drop : dropEnvFacts binders Γ = Γ := dropEnvFacts_bound hk hu
            have hB_drop : dropBranchFacts binders B = B := dropBranchFacts_bound hB hu
            have hk' : KeysBound (dropEnvFacts binders Γ) (binders.reverse ++ env) := by
              rw [hk_drop]; exact hk.append_env binders.reverse
            have hs' : FactsScoped (dropEnvFacts binders Γ) (binders.reverse ++ env) := by
              rw [hk_drop]; exact FactsScoped.append_env_unbound binders hk hsc hu
            have hx_not_rev : envLookupT binders.reverse x = none := by
              rw [envLookupT_none_iff]
              intro y hy
              rw [List.mem_reverse] at hy
              cases hxy : (x == y) with
              | false => exact varId_beq_false_symm hxy
              | true =>
                exfalso
                have hc : binders.contains x = true := by
                  rw [List.contains_iff_exists_mem_beq]; exact ⟨y, hy, hxy⟩
                rw [hc] at hnotx; cases hnotx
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
            have hvb : scrutFactVarsBound (binders.reverse ++ env) (.constr 0 binders) := by
              intro b hb
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
              rw [hb_lookup j binders[j] (List.getElem?_eq_getElem hj)]; rfl
            have hB' : BranchFactsBound ((x, .constr 0 binders) :: dropBranchFacts binders B)
                (binders.reverse ++ env) := by
              rw [hB_drop]
              exact (hB.append_env binders.reverse).add (by simp [hix']) hvb
            obtain ⟨tbody, htbody, rfl⟩ := lower_lambdas ha0
            have hih := halt0 (lambdas binders body) (.head _) binders body hstrip hwb hx_not_mem hnd
            obtain ⟨tbody', htbody', hrbody⟩ :=
              hih (binders.reverse ++ env) tbody hd' hbf hk' hs' hB' htbody
            have hlow_alt0' : lowerTotalExpr env (lambdas binders (sameScrutineeWalk base
                (dropEnvFacts binders Γ) ((x, .constr 0 binders) :: dropBranchFacts binders B) body)) =
                some (lamsT binders.length tbody') := by
              rw [lowerTotalExpr_lambdas, htbody']; rfl
            refine ⟨.Case (.Var (ix + 1)) (lamsT binders.length tbody' :: trest'), ?_, ?_⟩
            · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
                MIR.lowerTotalExprList_cons, hlow_alt0', htrest']; rfl
            · intro ρ π henv hlenρ hπ hF
              obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
                (by have := envLookupT_bound env x ix hix; omega)
              have hshape := shapeOf_sound PF_hP PF_push recordFuel recordDepth Γ (.Var x) hF.1 hd
                (by simp [freshIn]) (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
              obtain ⟨vs, rfl, hlen_vs⟩ := isRecord_holds (recordArity_isRecord hrec) hshape
              have hvwf := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
                (by have := envLookupT_bound env x ix hix; omega)
              obtain ⟨w', hlk, hvwf'⟩ := hvwf
              rw [hw] at hlk; cases hlk
              have hfs : ValueListWellFormed vs := by cases hvwf' with | vconstr _ hfs => exact hfs
              have hlen_vb : vs.length = binders.length := by omega
              have hlen_bv : binders.length = vs.length := hlen_vb.symm
              have henv' : EnvWellFormed (binders.reverse ++ env).length (extendAll ρ vs) := by
                rw [List.length_append, List.length_reverse, ← hlen_vb, Nat.add_comm]
                exact envWellFormed_extendAll env.length vs henv hlenρ hfs
              have hlenρ' : (binders.reverse ++ env).length ≤ (extendAll ρ vs).length := by
                rw [List.length_append, List.length_reverse, extendAll_length, hlen_vb]; omega
              have hF' : SSCFacts (dropEnvFacts binders Γ)
                  ((x, .constr 0 binders) :: dropBranchFacts binders B) (binders.reverse ++ env) (extendAll ρ vs) := by
                rw [hk_drop, hB_drop]
                refine ⟨FactsHold.extendAll_distinct binders vs hlen_bv hnd hk hu_none hF.1, ?_⟩
                refine (BranchFactsHold.extendAll_distinct binders vs hlen_bv hnd hB hu_none hF.2).add ?_
                refine ⟨ix + binders.length, (List.range binders.length).map (fun j => binders.length - 1 - j),
                  vs, by simp, by simp [hlen_vb], hix', ?_, ?_⟩
                · rw [show ix + binders.length + 1 = ix + 1 + vs.length by omega, lookup_extendAll_ge]
                  exact hw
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
              have href := hrbody (extendAll ρ vs) π henv' hlenρ' hπ hF'
              have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (lamsT binders.length tbody :: trest))) =
                  .compute (vs.map Frame.applyArg ++ π) ρ (lamsT binders.length tbody) := by simp [steps, step, hw]
              have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (lamsT binders.length tbody' :: trest'))) =
                  .compute (vs.map Frame.applyArg ++ π) ρ (lamsT binders.length tbody') := by simp [steps, step, hw]
              have hr1 : Reaches (.compute (vs.map Frame.applyArg ++ π) ρ (lamsT binders.length tbody))
                  (.compute π (extendAll ρ vs) tbody) := by
                rw [← hlen_vb]; exact reaches_telescope vs π ρ tbody
              have hr2 : Reaches (.compute (vs.map Frame.applyArg ++ π) ρ (lamsT binders.length tbody'))
                  (.compute π (extendAll ρ vs) tbody') := by
                rw [← hlen_vb]; exact reaches_telescope vs π ρ tbody'
              exact obsRefines_of_reaches (reaches_trans (reaches_of_steps 3 h1) hr1)
                (reaches_trans (reaches_of_steps 3 h2) hr2) href
          · obtain ⟨talt0', htalt0', hr0⟩ := hrest alt0 (.head _) env talt0 hd hfresh.2.1 hk hsc hB ha0
            refine ⟨.Case (.Var (ix + 1)) (talt0' :: trest'), ?_, ?_⟩
            · rw [if_neg hguard]
              rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix,
                MIR.lowerTotalExprList_cons, htalt0', htrest']; rfl
            · intro ρ π henv hlenρ hπ hF
              obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
                (by have := envLookupT_bound env x ix hix; omega)
              have hshape := shapeOf_sound PF_hP PF_push recordFuel recordDepth Γ (.Var x) hF.1 hd
                (by simp [freshIn]) (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
              obtain ⟨vs, rfl, _⟩ := isRecord_holds (recordArity_isRecord hrec) hshape
              have hwf := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
                (by have := envLookupT_bound env x ix hix; omega)
              obtain ⟨w', hlk, hvwf⟩ := hwf
              rw [hw] at hlk; cases hlk
              have hfs : ValueListWellFormed vs := by cases hvwf with | vconstr _ hfs => exact hfs
              have h1 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (talt0 :: trest))) =
                  .compute (vs.map Frame.applyArg ++ π) ρ talt0 := by simp [steps, step, hw]
              have h2 : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) (talt0' :: trest'))) =
                  .compute (vs.map Frame.applyArg ++ π) ρ talt0' := by simp [steps, step, hw]
              exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
                (hr0 ρ (vs.map Frame.applyArg ++ π) henv hlenρ (stackWellFormed_applyArgs hfs hπ) hF)

theorem SSCRel.lam_drop {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {b b' : Expr} (h : SSCRel (dropEnvFact x Γ) (dropBranchFact x B) b b') :
    SSCRel Γ B (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hs hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hk_eq := dropEnvFact_bound hk hfresh.1
  have hB_eq := dropBranchFact_bound hB hfresh.1
  have hB' := hB.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb hd' hfresh.2 (by rw [hk_eq]; exact hk')
    (by rw [hk_eq]; exact hs') (by rw [hB_eq]; exact hB') htb
  rw [hk_eq, hB_eq] at hr
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => SSCFacts.extend v hF hB hfresh.1 hnone) (by simpa using hr)

theorem SSCRel.fix_lam_drop {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {f x : VarId} {b b' : Expr}
    (h : SSCRel (dropEnvFact x (dropEnvFact f Γ)) (dropBranchFact x (dropBranchFact f B)) b b') :
    SSCRel Γ B (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hB hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx_none : (envLookupT env x).isNone = true := isNone_of_cons_isNone hfresh.2.1
  have hk_eq : dropEnvFact x (dropEnvFact f Γ) = Γ := by
    rw [dropEnvFact_bound hk hfresh.1, dropEnvFact_bound hk hfx_none]
  have hB_eq : dropBranchFact x (dropBranchFact f B) = B := by
    rw [dropBranchFact_bound hB hfresh.1, dropBranchFact_bound hB hfx_none]
  rw [hk_eq, hB_eq] at h
  exact SSCRel.fix_lam h env t hd (by simp [freshIn, hfresh.1, hfresh.2.1, hfresh.2.2]) hk hsc hB hlow

theorem SSCRel.let_single_drop {Γ : List (VarId × Expr)} {B : List (VarId × ScrutineeFact)}
    {x : VarId} {er : Bool} {r r' body body' : Expr}
    (hr : SSCRel Γ B r r')
    (hfr' : ∀ env, freshIn env r = true → freshIn env r' = true)
    (hbody : SSCRel ((x, r') :: dropEnvFact x Γ) (dropBranchFact x B) body body') :
    SSCRel Γ B (.Let [(x, r, er)] body) (.Let [(x, r', er)] body') := by
  intro env t hd hfresh hk hsc hB hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc hB htr
  have hk_eq := dropEnvFact_bound hk hx
  have hB_eq := dropBranchFact_bound hB hx
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hsc.push (by simp [htr'])
  have hB' := hB.cons_env x
  have hk'' : KeysBound ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hk'
  have hs'' : FactsScoped ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hs'
  have hB'' : BranchFactsBound (dropBranchFact x B) (x :: env) := by rw [hB_eq]; exact hB'
  obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk'' hs'' hB'' htb
  rw [hk_eq, hB_eq] at hrb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb hrb
  have hrhs : FactRefines env.length (SSCFacts Γ B env) (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have hbd : FactRefines env.length (SSCFacts Γ B env) (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩, hF.2.extend v hB hx⟩
  exact hrhs.trans hbd

omit sv in
theorem attach_map_eq {α β : Type _} (g : α → β) :
    ∀ (xs : List α) (f : {x // x ∈ xs} → β), (∀ x h, f ⟨x, h⟩ = g x) → xs.attach.map f = xs.map g
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · exact h x (.head _)
    · exact attach_map_eq g xs (fun ⟨y, hy⟩ => f ⟨y, .tail _ hy⟩) (fun y hy => h y (.tail _ hy))

theorem listRel_ssc_refl (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact)) :
    ∀ (as : List Expr), ListRel (SSCRel Γ B) as as
  | [] => trivial
  | a :: as => ⟨SSCRel.refl Γ B a, listRel_ssc_refl Γ B as⟩

mutual
  theorem sameScrutineeWalk_sscRel (base : Nat) :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (B : List (VarId × ScrutineeFact)),
        SSCRel Γ B e (sameScrutineeWalk base Γ B e)
    | .Var _, _, _ => by unfold sameScrutineeWalk; exact SSCRel.refl _ _ _
    | .Lit _, _, _ => by unfold sameScrutineeWalk; exact SSCRel.refl _ _ _
    | .Builtin _, _, _ => by unfold sameScrutineeWalk; exact SSCRel.refl _ _ _
    | .Error, _, _ => by unfold sameScrutineeWalk; exact SSCRel.refl _ _ _
    | .Lam x b, Γ, B => by
      rw [sameScrutineeWalk.eq_5]
      split
      · exact SSCRel.lam_drop (sameScrutineeWalk_sscRel base b _ _)
      · exact SSCRel.refl _ _ _
    | .Fix f b, Γ, B => by
      rw [sameScrutineeWalk.eq_6]
      split
      · cases b with
        | Lam x inner =>
          rw [sameScrutineeWalk.eq_5]
          split
          · exact SSCRel.fix_lam_drop (sameScrutineeWalk_sscRel base inner _ _)
          · exact SSCRel.refl _ _ _
        | _ =>
          intro env t _ _ _ _ _ hlow
          rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
          cases hlow
      · exact SSCRel.refl _ _ _
    | .App f a, Γ, B => by
      rw [sameScrutineeWalk.eq_7]
      have hf := sameScrutineeWalk_sscRel base f Γ B
      have ha := sameScrutineeWalk_sscRel base a Γ B
      refine (SSCRel.app hf ha).trans (sameScrutineeRewriteApp_sscRel Γ B _) ?_
      intro env hfr
      simp only [freshIn, Bool.and_eq_true] at hfr ⊢
      exact ⟨sameScrutineeWalk_fresh base f Γ B env hfr.1,
        sameScrutineeWalk_fresh base a Γ B env hfr.2⟩
    | .Force b, Γ, B => by
      rw [sameScrutineeWalk.eq_8]
      exact (sameScrutineeWalk_sscRel base b Γ B).force
    | .Delay b, Γ, B => by
      rw [sameScrutineeWalk.eq_9]
      exact (sameScrutineeWalk_sscRel base b Γ B).delay
    | .Constr tag fields, Γ, B => by
      rw [sameScrutineeWalk.eq_10]
      have hmap : (fields.attach.map fun ⟨c, _⟩ => sameScrutineeWalk base Γ B c) =
          fields.map (sameScrutineeWalk base Γ B) :=
        attach_map_eq (sameScrutineeWalk base Γ B) fields _ (fun _ _ => rfl)
      rw [hmap]
      have hrel : ListRel (SSCRel Γ B) fields (fields.map (sameScrutineeWalk base Γ B)) := by
        suffices ∀ (fs : List Expr), (∀ c ∈ fs, exprSize c < exprSize (.Constr tag fields)) →
            ListRel (SSCRel Γ B) fs (fs.map (sameScrutineeWalk base Γ B)) by
          exact this fields (fun c hc => by have := exprSize_lt_of_mem hc; simp only [exprSize]; omega)
        intro fs hsz
        induction fs with
        | nil => trivial
        | cons c cs ih =>
          have _hlt := hsz c (.head _)
          exact ⟨sameScrutineeWalk_sscRel base c Γ B,
            ih (fun d hd => hsz d (.tail _ hd))⟩
      exact SSCRel.constr hrel
    | .Let bindings body, Γ, B => by
      rw [sameScrutineeWalk.eq_11]
      exact sameScrutineeBindings_sscRel base body
        (fun Γ' B' => sameScrutineeWalk_sscRel base body Γ' B') bindings Γ B
    | .Case scrut alts, Γ, B => by
      rw [sameScrutineeWalk.eq_def]; dsimp only
      have hs := sameScrutineeWalk_sscRel base scrut Γ B
      have hlist_ssc : ∀ alt ∈ alts, SSCRel Γ B alt (sameScrutineeWalk base Γ B alt) :=
        fun alt hmem => sameScrutineeWalk_sscRel base alt Γ B
      have hcase_scrut : ∀ scrut', sameScrutineeWalk base Γ B scrut = scrut' →
          (∀ env, freshIn env (.Case scrut alts) = true → freshIn env (.Case scrut' alts) = true) ∧
          SSCRel Γ B (.Case scrut alts) (.Case scrut' alts) := by
        intro scrut' heq
        refine ⟨fun env hfr => ?_, SSCRel.case (heq ▸ hs) (listRel_ssc_refl Γ B alts)⟩
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨heq ▸ sameScrutineeWalk_fresh base scrut Γ B env hfr.1, hfr.2⟩
      cases hscr : sameScrutineeWalk base Γ B scrut with
      | Var x =>
        dsimp only
        have ⟨hfr_sc, hcase_sc⟩ := hcase_scrut (.Var x) hscr
        cases hlook : lookupBranchFact B x with
        | some fact =>
          cases fact with
          | cons h t =>
            dsimp only
            by_cases hlen : alts.length ≤ 2
            · rw [if_pos hlen]
              cases alts with
              | nil => exact hcase_sc.trans (case_var_cons_empty_sscRel hlook) hfr_sc
              | cons cons2 rest =>
                have hcons2 := sameScrutineeWalk_sscRel base cons2 Γ B
                exact hcase_sc.trans (case_var_cons_sscRel hlook hlen hcons2) hfr_sc
            · rw [if_neg hlen]
              exact SSCRel.case (hscr ▸ hs) (listRel_sameScrutineeList base Γ B alts hlist_ssc)
          | nil =>
            dsimp only
            by_cases hlen : alts.length ≤ 2
            · rw [if_pos hlen]
              cases alts with
              | nil => exact hcase_sc.trans (case_var_nil_none_sscRel hlook (.inl rfl)) hfr_sc
              | cons a0 rest =>
                cases rest with
                | nil => exact hcase_sc.trans (case_var_nil_none_sscRel hlook (.inr ⟨a0, rfl⟩)) hfr_sc
                | cons nil2 rest' =>
                  have hnil2 := sameScrutineeWalk_sscRel base nil2 Γ B
                  exact hcase_sc.trans (case_var_nil_some_sscRel hlook hlen hnil2) hfr_sc
            · rw [if_neg hlen]
              exact SSCRel.case (hscr ▸ hs) (listRel_sameScrutineeList base Γ B alts hlist_ssc)
          | pair a b =>
            dsimp only
            by_cases hlen : alts.length ≤ 1
            · rw [if_pos hlen]
              cases alts with
              | nil => exact hcase_sc.trans (case_var_pair_empty_sscRel hlook) hfr_sc
              | cons pair2 rest =>
                cases rest with
                | nil =>
                  have hpair2 := sameScrutineeWalk_sscRel base pair2 Γ B
                  exact hcase_sc.trans (case_var_pair_sscRel hlook hpair2) hfr_sc
                | cons a1 rest' => simp at hlen
            · rw [if_neg hlen]
              exact SSCRel.case (hscr ▸ hs) (listRel_sameScrutineeList base Γ B alts hlist_ssc)
          | bool b =>
            dsimp only
            by_cases hlen : alts.length ≤ 2
            · rw [if_pos hlen]
              cases b with
              | false =>
                cases alts with
                | nil => exact hcase_sc.trans (case_var_bool_none_sscRel hlook rfl) hfr_sc
                | cons alt0 rest =>
                  have halt0 := sameScrutineeWalk_sscRel base alt0 Γ B
                  exact hcase_sc.trans (case_var_bool_false_some_sscRel hlook hlen halt0) hfr_sc
              | true =>
                cases alts with
                | nil => exact hcase_sc.trans (case_var_bool_none_sscRel hlook (.inl rfl)) hfr_sc
                | cons a0 rest =>
                  cases rest with
                  | nil => exact hcase_sc.trans (case_var_bool_none_sscRel hlook (.inr ⟨a0, rfl⟩)) hfr_sc
                  | cons alt1 rest' =>
                    have halt1 := sameScrutineeWalk_sscRel base alt1 Γ B
                    exact hcase_sc.trans (case_var_bool_true_some_sscRel hlook hlen halt1) hfr_sc
            · rw [if_neg hlen]
              exact SSCRel.case (hscr ▸ hs) (listRel_sameScrutineeList base Γ B alts hlist_ssc)
          | int k =>
            dsimp only
            cases hget : alts[k]? with
            | none => exact hcase_sc.trans (case_var_int_none_sscRel hlook hget) hfr_sc
            | some alt =>
              have hmem_alt : alt ∈ alts := List.mem_of_getElem? hget
              have halt := sameScrutineeWalk_sscRel base alt Γ B
              exact hcase_sc.trans (case_var_int_some_sscRel hlook hget halt) hfr_sc
          | constr tag binders =>
            cases tag with
            | succ _ => exact SSCRel.case (hscr ▸ hs) (listRel_sameScrutineeList base Γ B alts hlist_ssc)
            | zero =>
              cases alts with
              | nil => exact hcase_sc.trans (case_var_constr0_empty_sscRel hlook) hfr_sc
              | cons alt0 rest =>
                have halt0 := sameScrutineeWalk_sscRel base alt0 Γ B
                exact hcase_sc.trans (case_var_constr0_sscRel hlook halt0) hfr_sc
        | none =>
          dsimp only
          by_cases hkl : (knownList 64 Γ (.Var x) && alts.length ≤ 2) = true
          · rw [if_pos hkl]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hkl
            refine hcase_sc.trans (outer_list_sscRel base hkl.1 hkl.2 ?_ ?_ hlist_ssc) hfr_sc
            · intro consAlt hc
              refine ⟨fun h t body hcons _ _ _ _ _ => ?_, sameScrutineeWalk_sscRel base consAlt Γ B⟩
              subst hcons
              exact sameScrutineeWalk_sscRel base body _ _
            · intro nilAlt hn
              exact sameScrutineeWalk_sscRel base nilAlt _ _
          · rw [if_neg hkl]
            by_cases hkp : (constructorPair 64 Γ (.Var x) && alts.length ≤ 1) = true
            · rw [if_pos hkp]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hkp
              refine hcase_sc.trans (outer_pair_sscRel base hkp.1 hkp.2 ?_ hlist_ssc) hfr_sc
              intro pairAlt hp
              refine ⟨fun a b body hpair _ _ _ _ _ => ?_, sameScrutineeWalk_sscRel base pairAlt Γ B⟩
              subst hpair
              exact sameScrutineeWalk_sscRel base body _ _
            · rw [if_neg hkp]
              by_cases hkb : (knownBoolean 64 Γ (.Var x) && alts.length ≤ 2) = true
              · rw [if_pos hkb]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hkb
                refine hcase_sc.trans (outer_bool_sscRel base hkb.1 hkb.2 ?_ ?_) hfr_sc
                · intro altF hf; exact sameScrutineeWalk_sscRel base altF _ _
                · intro altT ht; exact sameScrutineeWalk_sscRel base altT _ _
              · rw [if_neg hkb]
                by_cases hki : knownInteger 64 Γ (.Var x) = true
                · rw [if_pos hki]
                  refine hcase_sc.trans (outer_int_sscRel base hki ?_) hfr_sc
                  intro idx alt ha; exact sameScrutineeWalk_sscRel base alt _ _
                · rw [if_neg hki]
                  cases hrec : recordArity? (shapeOf recordFuel recordDepth Γ (.Var x)) with
                  | some n =>
                    dsimp only
                    refine hcase_sc.trans (outer_record_sscRel base hrec ?_ hlist_ssc) hfr_sc
                    intro alt0 ha0 binders body hstrip _ _ _
                    exact sameScrutineeWalk_sscRel base body _ _
                  | none =>
                    dsimp only
                    exact SSCRel.case (hscr ▸ hs) (listRel_sameScrutineeList base Γ B alts hlist_ssc)
      | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        dsimp only
        exact SSCRel.case (hscr ▸ hs) (listRel_sameScrutineeList base Γ B alts hlist_ssc)
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; assumption)
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left;
         have h1 := exprSize_lt_of_mem (by assumption);
         have h2 := (stripLams_size _ _ _ _ (by assumption)).2;
         simp only [exprSize]; omega)
      | (apply Prod.Lex.left;
         have h1 := exprSize_lt_of_mem (by assumption);
         simp only [exprSize] at h1 ⊢; omega)

  theorem sameScrutineeBindings_sscRel (base : Nat) (body : Expr)
      (hbody : ∀ (Γ' : List (VarId × Expr)) (B' : List (VarId × ScrutineeFact)),
        SSCRel Γ' B' body (sameScrutineeWalk base Γ' B' body)) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (B : List (VarId × ScrutineeFact)),
        let res := sameScrutineeBindings base Γ B bindings
        SSCRel Γ B (.Let bindings body)
          (if res.1.isEmpty then sameScrutineeWalk base res.2.1 res.2.2 body
           else .Let res.1 (sameScrutineeWalk base res.2.1 res.2.2 body))
    | [], Γ, B => by
      dsimp only
      rw [sameScrutineeBindings]
      exact SSCRel.congr_left (hbody Γ B) (fun env => lowerTotalExpr_let_nil env body)
        (fun avoid => freshIn_let_nil avoid body)
    | (x, r, er) :: rest, Γ, B => by
      dsimp only
      rw [sameScrutineeBindings]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      let r' := sameScrutineeWalk base Γ B r
      let Γ' := (x, r') :: dropEnvFact x Γ
      let B' := dropBranchFact x B
      let res := sameScrutineeBindings base Γ' B' rest
      have htail := sameScrutineeBindings_sscRel base body hbody rest Γ' B'
      dsimp only at htail
      have hsingle := SSCRel.let_single_drop (er := er) (sameScrutineeWalk_sscRel base r Γ B)
        (fun env hf => sameScrutineeWalk_fresh base r Γ B env hf) htail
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

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.ShapeFacts

theorem sameScrutineeCase_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (sameScrutineeCase e) := by
  unfold sameScrutineeCase
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel (G := fun _ => True) hws (fun _ _ => trivial) (fun _ _ => trivial)
      (sameScrutineeWalk_sscRel _ _ [] []).to_factRel
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
