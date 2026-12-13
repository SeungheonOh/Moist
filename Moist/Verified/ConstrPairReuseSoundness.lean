import Moist.MIR.Optimize.Advanced.ConstrPairReuse
import Moist.Verified.DataAlgebraSoundness

/-! # Soundness of `reuseConstrPairs` (`M32 ConstrPairReuse`)

Proves `Moist.Verified.ConstrPairReuse.reuseConstrPairs_refines`:
`∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (reuseConstrPairs e)`
for every semantics variant (`C` and `E`), with zero `sorry` and zero custom axioms.
-/

namespace Moist.Verified.ConstrPairReuse

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ConstrPairReuse
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

variable [sv : Moist.CEK.SemVariant]

/-! ## Fact Bounds and Runtime Predicates -/

def ConstrFactVarsBound (env : List VarId)
    (cf : VarId × VarId × VarId × Option VarId) : Prop :=
  (envLookupT env cf.1).isSome = true ∧
  (envLookupT env cf.2.1).isSome = true ∧
  (envLookupT env cf.2.2.1).isSome = true ∧
  (∀ p, cf.2.2.2 = some p → (envLookupT env p).isSome = true)

def ConstrFactsBound (C : List (VarId × VarId × VarId × Option VarId))
    (env : List VarId) : Prop :=
  ∀ cf ∈ C, ConstrFactVarsBound env cf

def DataListFactsBound (D : List (VarId × Bool × Option Bool))
    (env : List VarId) : Prop :=
  ∀ df ∈ D, (envLookupT env df.1).isSome = true

def ConstrFactHolds (cf : VarId × VarId × VarId × Option VarId)
    (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ (id itag ifields : Nat) (tagInt : Int) (fs : List Moist.Plutus.Data),
    envLookupT env cf.1 = some id ∧
    envLookupT env cf.2.1 = some itag ∧
    envLookupT env cf.2.2.1 = some ifields ∧
    ρ.lookup (id + 1) = some (.VCon (.Data (.Constr tagInt fs))) ∧
    ρ.lookup (itag + 1) = some (.VCon (.Integer tagInt)) ∧
    ρ.lookup (ifields + 1) = some (.VCon (.dataList fs)) ∧
    (∀ p, cf.2.2.2 = some p → ∃ ip, envLookupT env p = some ip ∧
      ρ.lookup (ip + 1) = some (.VCon (.Pair (.Integer tagInt, .dataList fs))))

def ConstrFactsHold (C : List (VarId × VarId × VarId × Option VarId))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ cf ∈ C, ConstrFactHolds cf env ρ

def DataListFactHolds (df : VarId × Bool × Option Bool)
    (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ (id : Nat),
    envLookupT env df.1 = some id ∧
    match df.2.1 with
    | false => ∃ ds : List Moist.Plutus.Data,
        ρ.lookup (id + 1) = some (.VCon (.Data (.List ds))) ∧
        (df.2.2 = some true → ds ≠ []) ∧
        (df.2.2 = some false → ds = [])
    | true => ∃ ps : List (Moist.Plutus.Data × Moist.Plutus.Data),
        ρ.lookup (id + 1) = some (.VCon (.Data (.Map ps))) ∧
        (df.2.2 = some true → ps ≠ []) ∧
        (df.2.2 = some false → ps = [])

def DataListFactsHold (D : List (VarId × Bool × Option Bool))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ df ∈ D, DataListFactHolds df env ρ

def CPRFacts (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId × Option VarId))
    (D : List (VarId × Bool × Option Bool))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ ConstrFactsHold C env ρ ∧ DataListFactsHold D env ρ

def CPRRel (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId × Option VarId))
    (D : List (VarId × Bool × Option Bool)) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env → FactsScoped Γ env →
    ConstrFactsBound C env → DataListFactsBound D env →
    lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (CPRFacts Γ C D env) t t'

/-! ## Environment & Fact Preservation Helpers -/

omit sv in
theorem varId_beq_false_symm {x y : VarId} (h : (x == y) = false) : (y == x) = false := by
  cases hyx : (y == x) with
  | false => rfl
  | true => rw [varId_beq_symm hyx] at h; cases h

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
theorem isNone_of_cons_isNone {y z : VarId} {env : List VarId}
    (h : (envLookupT (y :: env) z).isNone = true) : (envLookupT env z).isNone = true := by
  rw [envLookupT_cons] at h
  split at h
  · cases h
  · simpa [Option.isNone_map] using h

omit sv in
theorem KeysBound.cons_env {Γ : List (VarId × Expr)} {env : List VarId} (h : KeysBound Γ env)
    (y : VarId) : KeysBound Γ (y :: env) := by
  intro entry hm
  have := h entry hm
  rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem ConstrFactsBound.nil (env : List VarId) : ConstrFactsBound [] env := by
  intro _ h; cases h

omit sv in
theorem DataListFactsBound.nil (env : List VarId) : DataListFactsBound [] env := by
  intro _ h; cases h

omit sv in
theorem ConstrFactsHold.nil (env : List VarId) (ρ : CekEnv) : ConstrFactsHold [] env ρ := by
  intro _ h; cases h

omit sv in
theorem DataListFactsHold.nil (env : List VarId) (ρ : CekEnv) : DataListFactsHold [] env ρ := by
  intro _ h; cases h

omit sv in
theorem ConstrFactsBound.cons_env {C : List (VarId × VarId × VarId × Option VarId)}
    {env : List VarId} (h : ConstrFactsBound C env) (y : VarId) :
    ConstrFactsBound C (y :: env) := by
  intro cf hmem
  obtain ⟨hd, htag, hfields, hp⟩ := h cf hmem
  refine ⟨?_, ?_, ?_, fun p hpeq => ?_⟩
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  · have hpb := hp p hpeq
    rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem DataListFactsBound.cons_env {D : List (VarId × Bool × Option Bool)}
    {env : List VarId} (h : DataListFactsBound D env) (y : VarId) :
    DataListFactsBound D (y :: env) := by
  intro df hmem
  have hd := h df hmem
  rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem ConstrFactsBound.add {C : List (VarId × VarId × VarId × Option VarId)}
    {env : List VarId} {cf : VarId × VarId × VarId × Option VarId}
    (h : ConstrFactsBound C env) (hcf : ConstrFactVarsBound env cf) :
    ConstrFactsBound (cf :: C) env := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hcf
  · exact h x hmem

omit sv in
theorem DataListFactsBound.add {D : List (VarId × Bool × Option Bool)}
    {env : List VarId} {df : VarId × Bool × Option Bool}
    (h : DataListFactsBound D env) (hdf : (envLookupT env df.1).isSome = true) :
    DataListFactsBound (df :: D) env := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hdf
  · exact h x hmem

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
theorem dropConstrFacts_bound {C : List (VarId × VarId × VarId × Option VarId)}
    {env : List VarId} {y : VarId} (hC : ConstrFactsBound C env)
    (hy : (envLookupT env y).isNone = true) :
    dropConstrFacts y C = C := by
  unfold dropConstrFacts
  induction C with
  | nil => rfl
  | cons cf rest ih =>
    obtain ⟨d, tag, fields, p?⟩ := cf
    obtain ⟨hd, htag, hfields, hp⟩ := hC (d, tag, fields, p?) (.head _)
    have hdy : (d == y) = false := envLookupT_extend_neq hd hy
    have hty : (tag == y) = false := envLookupT_extend_neq htag hy
    have hfy : (fields == y) = false := envLookupT_extend_neq hfields hy
    have hpy : p?.any (· == y) = false := by
      cases p? with
      | none => rfl
      | some p =>
        simp only [Option.any_some]
        exact envLookupT_extend_neq (hp p rfl) hy
    rw [List.filter_cons_of_pos (by simp [hdy, hty, hfy, hpy]),
      ih (fun x hx => hC x (.tail _ hx))]

omit sv in
theorem dropDataListFacts_bound {D : List (VarId × Bool × Option Bool)}
    {env : List VarId} {y : VarId} (hD : DataListFactsBound D env)
    (hy : (envLookupT env y).isNone = true) :
    dropDataListFacts y D = D := by
  unfold dropDataListFacts
  induction D with
  | nil => rfl
  | cons df rest ih =>
    obtain ⟨d, isMap, ne?⟩ := df
    have hd := hD (d, isMap, ne?) (.head _)
    have hdy : (d == y) = false := envLookupT_extend_neq hd hy
    rw [List.filter_cons_of_pos (by simp [hdy]), ih (fun x hx => hD x (.tail _ hx))]

omit sv in
theorem ConstrFactHolds.extend {cf : VarId × VarId × VarId × Option VarId}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : ConstrFactHolds cf env ρ) (hb : ConstrFactVarsBound env cf)
    (hy : (envLookupT env y).isNone = true) :
    ConstrFactHolds cf (y :: env) (ρ.extend w) := by
  have stepVar : ∀ {z : VarId} {iz : Nat}, (envLookupT env z).isSome = true →
      envLookupT env z = some iz → envLookupT (y :: env) z = some (iz + 1) := by
    intro z iz hzs hz
    have hne := envLookupT_extend_neq hzs hy
    rw [envLookupT_cons_neq y z env (varId_beq_false_symm hne), hz]; rfl
  obtain ⟨id, itag, ifields, tagInt, fs, hid, hitag, hifields, hvd, hvtag, hvfields, hp⟩ := h
  refine ⟨id + 1, itag + 1, ifields + 1, tagInt, fs,
    stepVar hb.1 hid, stepVar hb.2.1 hitag, stepVar hb.2.2.1 hifields, hvd, hvtag, hvfields, ?_⟩
  intro p hpeq
  obtain ⟨ip, hip, hvp⟩ := hp p hpeq
  exact ⟨ip + 1, stepVar (hb.2.2.2 p hpeq) hip, hvp⟩

omit sv in
theorem ConstrFactsHold.extend {C : List (VarId × VarId × VarId × Option VarId)}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : ConstrFactsHold C env ρ) (hC : ConstrFactsBound C env)
    (hy : (envLookupT env y).isNone = true) :
    ConstrFactsHold C (y :: env) (ρ.extend w) :=
  fun cf hmem => (h cf hmem).extend w (hC cf hmem) hy

omit sv in
theorem DataListFactHolds.extend {df : VarId × Bool × Option Bool}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : DataListFactHolds df env ρ) (hb : (envLookupT env df.1).isSome = true)
    (hy : (envLookupT env y).isNone = true) :
    DataListFactHolds df (y :: env) (ρ.extend w) := by
  obtain ⟨id, hid, hrest⟩ := h
  have hne := envLookupT_extend_neq hb hy
  refine ⟨id + 1, ?_, hrest⟩
  rw [envLookupT_cons_neq y df.1 env (varId_beq_false_symm hne), hid]; rfl

omit sv in
theorem DataListFactsHold.extend {D : List (VarId × Bool × Option Bool)}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : DataListFactsHold D env ρ) (hD : DataListFactsBound D env)
    (hy : (envLookupT env y).isNone = true) :
    DataListFactsHold D (y :: env) (ρ.extend w) :=
  fun df hmem => (h df hmem).extend w (hD df hmem) hy

omit sv in
theorem ConstrFactsHold.add {C : List (VarId × VarId × VarId × Option VarId)}
    {env : List VarId} {ρ : CekEnv} {cf : VarId × VarId × VarId × Option VarId}
    (h : ConstrFactsHold C env ρ) (hcf : ConstrFactHolds cf env ρ) :
    ConstrFactsHold (cf :: C) env ρ := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hcf
  · exact h x hmem

omit sv in
theorem DataListFactsHold.add {D : List (VarId × Bool × Option Bool)}
    {env : List VarId} {ρ : CekEnv} {df : VarId × Bool × Option Bool}
    (h : DataListFactsHold D env ρ) (hdf : DataListFactHolds df env ρ) :
    DataListFactsHold (df :: D) env ρ := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hdf
  · exact h x hmem

theorem CPRFacts.extend {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : CPRFacts Γ C D env ρ) (hC : ConstrFactsBound C env) (hD : DataListFactsBound D env)
    (hy : (envLookupT env y).isNone = true) (hnone : Γ.find? (fun e => e.1 == y) = none) :
    CPRFacts Γ C D (y :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.1.extend w hC hy, h.2.2.extend w hD hy⟩

omit sv in
theorem findSome?_spec {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {b : β}, xs.findSome? f = some b → ∃ a ∈ xs, f a = some b
  | [], _, h => by simp at h
  | x :: xs, b, h => by
    simp only [List.findSome?] at h
    cases hx : f x with
    | some y =>
      rw [hx] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨x, .head _, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨a, ha, hfa⟩ := findSome?_spec h
      exact ⟨a, .tail _ ha, hfa⟩

omit sv in
theorem lookupConstrByData_spec {C : List (VarId × VarId × VarId × Option VarId)} {d tag fields : VarId}
    {p? : Option VarId} (h : lookupConstrByData C d = some (tag, fields, p?)) :
    ∃ d', (d', tag, fields, p?) ∈ C ∧ (d' == d) = true := by
  obtain ⟨⟨d', t', f', p''⟩, hmem, hfeq⟩ := findSome?_spec h
  dsimp only at hfeq
  split at hfeq
  · rename_i hbeq
    cases hfeq
    exact ⟨d', hmem, hbeq⟩
  · cases hfeq

omit sv in
theorem lookupConstrByPair_spec {C : List (VarId × VarId × VarId × Option VarId)} {p d tag fields : VarId}
    (h : lookupConstrByPair C p = some (d, tag, fields)) :
    ∃ p', (d, tag, fields, some p') ∈ C ∧ (p' == p) = true := by
  obtain ⟨⟨d', t', f', p''⟩, hmem, hfeq⟩ := findSome?_spec h
  dsimp only at hfeq
  cases p'' with
  | none => cases hfeq
  | some p' =>
    dsimp only at hfeq
    split at hfeq
    · rename_i hbeq
      cases hfeq
      exact ⟨p', hmem, hbeq⟩
    · cases hfeq

omit sv in
theorem lookupDataList_spec {D : List (VarId × Bool × Option Bool)} {d : VarId}
    {isMap : Bool} {ne? : Option Bool} (h : lookupDataList D d = some (isMap, ne?)) :
    ∃ d', (d', isMap, ne?) ∈ D ∧ (d' == d) = true := by
  obtain ⟨⟨d', im, ne⟩, hmem, hfeq⟩ := findSome?_spec h
  dsimp only at hfeq
  split at hfeq
  · rename_i hbeq
    cases hfeq
    exact ⟨d', hmem, hbeq⟩
  · cases hfeq

omit sv in
theorem lookupConstrByData_bound {C : List (VarId × VarId × VarId × Option VarId)} {env : List VarId}
    {d tag fields : VarId} {p? : Option VarId}
    (hlook : lookupConstrByData C d = some (tag, fields, p?)) (hC : ConstrFactsBound C env) :
    (envLookupT env d).isSome = true ∧ (envLookupT env tag).isSome = true ∧
      (envLookupT env fields).isSome = true ∧ (∀ p, p? = some p → (envLookupT env p).isSome = true) := by
  obtain ⟨d', hmem, hbeq⟩ := lookupConstrByData_spec hlook
  obtain ⟨hd', htag, hfields, hp⟩ := hC (d', tag, fields, p?) hmem
  exact ⟨by rwa [← envLookupT_congr hbeq], htag, hfields, hp⟩

omit sv in
theorem lookupConstrByData_holds {C : List (VarId × VarId × VarId × Option VarId)}
    {env : List VarId} {ρ : CekEnv} {d tag fields : VarId} {p? : Option VarId}
    (hlook : lookupConstrByData C d = some (tag, fields, p?)) (hC : ConstrFactsHold C env ρ) :
    ∃ (id itag ifields : Nat) (tagInt : Int) (fs : List Moist.Plutus.Data),
      envLookupT env d = some id ∧ envLookupT env tag = some itag ∧ envLookupT env fields = some ifields ∧
      ρ.lookup (id + 1) = some (.VCon (.Data (.Constr tagInt fs))) ∧
      ρ.lookup (itag + 1) = some (.VCon (.Integer tagInt)) ∧
      ρ.lookup (ifields + 1) = some (.VCon (.dataList fs)) ∧
      (∀ p, p? = some p → ∃ ip, envLookupT env p = some ip ∧
        ρ.lookup (ip + 1) = some (.VCon (.Pair (.Integer tagInt, .dataList fs)))) := by
  obtain ⟨d', hmem, hbeq⟩ := lookupConstrByData_spec hlook
  obtain ⟨id, itag, ifields, tagInt, fs, hid, hitag, hifields, hvd, hvtag, hvfields, hp⟩ :=
    hC (d', tag, fields, p?) hmem
  exact ⟨id, itag, ifields, tagInt, fs, by rwa [← envLookupT_congr hbeq],
    hitag, hifields, hvd, hvtag, hvfields, hp⟩

omit sv in
theorem lookupConstrByPair_bound {C : List (VarId × VarId × VarId × Option VarId)} {env : List VarId}
    {p d tag fields : VarId} (hlook : lookupConstrByPair C p = some (d, tag, fields))
    (hC : ConstrFactsBound C env) :
    (envLookupT env d).isSome = true ∧ (envLookupT env tag).isSome = true ∧
      (envLookupT env fields).isSome = true ∧ (envLookupT env p).isSome = true := by
  obtain ⟨p', hmem, hbeq⟩ := lookupConstrByPair_spec hlook
  obtain ⟨hd, htag, hfields, hp⟩ := hC (d, tag, fields, some p') hmem
  exact ⟨hd, htag, hfields, by rw [← envLookupT_congr hbeq]; exact hp p' rfl⟩

omit sv in
theorem lookupConstrByPair_holds {C : List (VarId × VarId × VarId × Option VarId)}
    {env : List VarId} {ρ : CekEnv} {p d tag fields : VarId}
    (hlook : lookupConstrByPair C p = some (d, tag, fields)) (hC : ConstrFactsHold C env ρ) :
    ∃ (id itag ifields ip : Nat) (tagInt : Int) (fs : List Moist.Plutus.Data),
      envLookupT env d = some id ∧ envLookupT env tag = some itag ∧
      envLookupT env fields = some ifields ∧ envLookupT env p = some ip ∧
      ρ.lookup (id + 1) = some (.VCon (.Data (.Constr tagInt fs))) ∧
      ρ.lookup (itag + 1) = some (.VCon (.Integer tagInt)) ∧
      ρ.lookup (ifields + 1) = some (.VCon (.dataList fs)) ∧
      ρ.lookup (ip + 1) = some (.VCon (.Pair (.Integer tagInt, .dataList fs))) := by
  obtain ⟨p', hmem, hbeq⟩ := lookupConstrByPair_spec hlook
  obtain ⟨id, itag, ifields, tagInt, fs, hid, hitag, hifields, hvd, hvtag, hvfields, hp⟩ :=
    hC (d, tag, fields, some p') hmem
  obtain ⟨ip, hip, hvp⟩ := hp p' rfl
  exact ⟨id, itag, ifields, ip, tagInt, fs, hid, hitag, hifields,
    by rwa [← envLookupT_congr hbeq], hvd, hvtag, hvfields, hvp⟩

omit sv in
theorem lookupDataList_bound {D : List (VarId × Bool × Option Bool)} {env : List VarId}
    {d : VarId} {isMap : Bool} {ne? : Option Bool}
    (hlook : lookupDataList D d = some (isMap, ne?)) (hD : DataListFactsBound D env) :
    (envLookupT env d).isSome = true := by
  obtain ⟨d', hmem, hbeq⟩ := lookupDataList_spec hlook
  have hd := hD (d', isMap, ne?) hmem
  rwa [← envLookupT_congr hbeq]

omit sv in
theorem lookupDataList_holds {D : List (VarId × Bool × Option Bool)}
    {env : List VarId} {ρ : CekEnv} {d : VarId} {isMap : Bool} {ne? : Option Bool}
    (hlook : lookupDataList D d = some (isMap, ne?)) (hD : DataListFactsHold D env ρ) :
    DataListFactHolds (d, isMap, ne?) env ρ := by
  obtain ⟨d', hmem, hbeq⟩ := lookupDataList_spec hlook
  obtain ⟨id, hid, hrest⟩ := hD (d', isMap, ne?) hmem
  exact ⟨id, by rwa [← envLookupT_congr hbeq], hrest⟩

/-! ## Basic `CPRRel` Combinators -/

theorem CPRRel.refl (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId × Option VarId))
    (D : List (VarId × Bool × Option Bool)) (e : Expr) :
    CPRRel Γ C D e e :=
  fun _ t _ _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem CPRRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr} (h : CPRRel Γ [] [] e e') :
    FactRel (fun _ => True) PF Γ e e' := by
  intro env t _ hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs (ConstrFactsBound.nil env) (DataListFactsBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, ConstrFactsHold.nil env ρ, DataListFactsHold.nil env ρ⟩⟩

theorem CPRRel.trans {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {a b c : Expr}
    (h₁ : CPRRel Γ C D a b) (h₂ : CPRRel Γ C D b c)
    (hfr : ∀ env, freshIn env a = true → freshIn env b = true) :
    CPRRel Γ C D a c := by
  intro env t hd hf hk hs hC hD hlow
  obtain ⟨t', ht', r₁⟩ := h₁ env t hd hf hk hs hC hD hlow
  obtain ⟨t'', ht'', r₂⟩ := h₂ env t' hd (hfr env hf) hk hs hC hD ht'
  exact ⟨t'', ht'', r₁.trans r₂⟩

theorem CPRRel.congr_left {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {e₀ e e' : Expr}
    (h : CPRRel Γ C D e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : CPRRel Γ C D e e' := by
  intro env t hd hf hk hs hC hD ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hs hC hD ht

theorem CPRRel.congr_right {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {e e₀ e' : Expr}
    (h : CPRRel Γ C D e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : CPRRel Γ C D e e' := by
  intro env t hd hf hk hs hC hD ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs hC hD ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem CPRRel.lam_drop {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {x : VarId} {b b' : Expr}
    (h : CPRRel (dropEnvFact x Γ) (dropConstrFacts x C) (dropDataListFacts x D) b b') :
    CPRRel Γ C D (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hs hC hD hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hk_eq := dropEnvFact_bound hk hfresh.1
  have hC_eq := dropConstrFacts_bound hC hfresh.1
  have hD_eq := dropDataListFacts_bound hD hfresh.1
  have hC' := hC.cons_env x
  have hD' := hD.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb hd' hfresh.2 (by rw [hk_eq]; exact hk')
    (by rw [hk_eq]; exact hs') (by rw [hC_eq]; exact hC') (by rw [hD_eq]; exact hD') htb
  rw [hk_eq, hC_eq, hD_eq] at hr
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => CPRFacts.extend v hF hC hD hfresh.1 hnone) (by simpa using hr)

theorem CPRRel.fix_lam_drop {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {f x : VarId} {b b' : Expr}
    (h : CPRRel (dropEnvFact x (dropEnvFact f Γ))
      (dropConstrFacts x (dropConstrFacts f C))
      (dropDataListFacts x (dropDataListFacts f D)) b b') :
    CPRRel Γ C D (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hC hD hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hf, hx, hb⟩ := hfresh
  have hfx_none : (envLookupT env x).isNone = true := isNone_of_cons_isNone hx
  have hk_eq : dropEnvFact x (dropEnvFact f Γ) = Γ := by
    rw [dropEnvFact_bound hk hf, dropEnvFact_bound hk hfx_none]
  have hC_eq : dropConstrFacts x (dropConstrFacts f C) = C := by
    rw [dropConstrFacts_bound hC hf, dropConstrFacts_bound hC hfx_none]
  have hD_eq : dropDataListFacts x (dropDataListFacts f D) = D := by
    rw [dropDataListFacts_bound hD hf, dropDataListFacts_bound hD hfx_none]
  rw [hk_eq, hC_eq, hD_eq] at h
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
    have hC₁ := hC.cons_env s
    have hC₂ := hC₁.cons_env f
    have hC₃ := hC₂.cons_env x
    have hD₁ := hD.cons_env s
    have hD₂ := hD₁.cons_env f
    have hD₃ := hD₂.cons_env x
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
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hd₃ hfresh₃ hk₃ hs₃ hC₃ hD₃ htb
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
      exact CPRFacts.extend v₃
        (CPRFacts.extend v₂
          (CPRFacts.extend v₁ hF hC hD (by simp [hs_env]) hn₁) hC₁ hD₁ hf' hn₂) hC₂ hD₂ hx' hn₃

theorem CPRRel.delay {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {b b' : Expr}
    (h : CPRRel Γ C D b b') : CPRRel Γ C D (.Delay b) (.Delay b') := by
  intro env t hd hfresh hk hs hC hD hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hC hD htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem CPRRel.force {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {b b' : Expr}
    (h : CPRRel Γ C D b b') : CPRRel Γ C D (.Force b) (.Force b') := by
  intro env t hd hfresh hk hs hC hD hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hC hD htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem CPRRel.app {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {f f' a a' : Expr}
    (hf : CPRRel Γ C D f f') (ha : CPRRel Γ C D a a') :
    CPRRel Γ C D (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hs hC hD hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hs hC hD htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hs hC hD hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem CPRRel.list {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} :
    ∀ {es es' : List Expr}, ListRel (CPRRel Γ C D) es es' →
      ∀ env ts, EnvDistinct env → freshInList env es = true → KeysBound Γ env →
        FactsScoped Γ env → ConstrFactsBound C env → DataListFactsBound D env →
        MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (CPRFacts Γ C D env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hd, hfresh, hk, hs, hC, hD, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hd hfresh.1 hk hs hC hD he
        obtain ⟨tes', htes', hrs⟩ := CPRRel.list h.2 env tes hd hfresh.2 hk hs hC hD hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem CPRRel.constr {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {tag : Nat} {es es' : List Expr}
    (h : ListRel (CPRRel Γ C D) es es') :
    CPRRel Γ C D (.Constr tag es) (.Constr tag es') := by
  intro env t hd hfresh hk hs hC hD hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := CPRRel.list h env ts hd hfresh hk hs hC hD hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem CPRRel.case {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {s s' : Expr} {alts alts' : List Expr}
    (hs : CPRRel Γ C D s s') (halts : ListRel (CPRRel Γ C D) alts alts') :
    CPRRel Γ C D (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hC hD hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hd hfresh.1 hk hsc hC hD hts
  obtain ⟨talts', htalts', hra⟩ := CPRRel.list halts env talts hd hfresh.2 hk hsc hC hD htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

theorem CPRRel.let_single_drop {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {x : VarId} {er : Bool} {r r' body body' : Expr}
    (hr : CPRRel Γ C D r r')
    (hfr' : ∀ env, freshIn env r = true → freshIn env r' = true)
    (hbody : CPRRel ((x, r') :: dropEnvFact x Γ) (dropConstrFacts x C) (dropDataListFacts x D) body body') :
    CPRRel Γ C D (.Let [(x, r, er)] body) (.Let [(x, r', er)] body') := by
  intro env t hd hfresh hk hsc hC hD hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc hC hD htr
  have hk_eq := dropEnvFact_bound hk hx
  have hC_eq := dropConstrFacts_bound hC hx
  have hD_eq := dropDataListFacts_bound hD hx
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hsc.push (by simp [htr'])
  have hC' := hC.cons_env x
  have hD' := hD.cons_env x
  have hk'' : KeysBound ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hk'
  have hs'' : FactsScoped ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hs'
  have hC'' : ConstrFactsBound (dropConstrFacts x C) (x :: env) := by rw [hC_eq]; exact hC'
  have hD'' : DataListFactsBound (dropDataListFacts x D) (x :: env) := by rw [hD_eq]; exact hD'
  obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk'' hs'' hC'' hD'' htb
  rw [hk_eq, hC_eq, hD_eq] at hrb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb hrb
  have hrhs : FactRefines env.length (CPRFacts Γ C D env) (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have hbd : FactRefines env.length (CPRFacts Γ C D env) (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩,
      hF.2.1.extend v hC hx, hF.2.2.extend v hD hx⟩
  exact hrhs.trans hbd

/-! ## `resolveHead` & Builtin Evaluation Helpers -/

omit sv in
theorem eq_builtin_of_beq {e : Expr} {b : BuiltinFun} (h : (e == .Builtin b) = true) :
    e = .Builtin b := by
  cases e with
  | Builtin b' => rw [Moist.Verified.MIR.builtinFun_eq_of_beq h]
  | Var _ | Lit _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ => cases h

omit sv in
theorem eq_force_builtin_of_beq {e : Expr} {b : BuiltinFun}
    (h : (e == .Force (.Builtin b)) = true) : e = .Force (.Builtin b) := by
  cases e with
  | Force body =>
    have hb : (body == .Builtin b) = true := h
    rw [eq_builtin_of_beq hb]
  | Var _ | Lit _ | Error | Lam _ _ | Fix _ _ | App _ _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ | Builtin _ => cases h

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
      | none =>
        rw [hf] at hres
        cases m with | zero => simp [resolveHead] at hres | succ _ => simp [resolveHead, hf] at hres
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

theorem resolveHead_var_app_builtin
    (Γ : List (VarId × Expr)) {p d : VarId} {fnE : Expr} {b : BuiltinFun}
    (hres : resolveHead 64 Γ (.Var p) = .App fnE (.Var d))
    (hfn : resolveHead 64 Γ fnE = .Builtin b)
    (hea : expectedArgs b = .one .argV)
    {env : List VarId} {ρ : CekEnv} {ip : Nat} {vp : CekValue}
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (hip : envLookupT env p = some ip) (hvp : ρ.lookup (ip + 1) = some vp) :
    ∃ id vd, envLookupT env d = some id ∧ ρ.lookup (id + 1) = some vd ∧
      evalBuiltin b [vd] = some vp := by
  have htp : lowerTotalExpr env (.Var p) = some (.Var (ip + 1)) := by
    rw [lowerTotalExpr_var, hip]; rfl
  have hhal : Halts ρ (.Var (ip + 1)) vp := halts_var_of_lookup hvp
  obtain ⟨k, m, e₁, t₁, ta, wf, wa, _, _, hres₁, ht₁, hta, hwf, hwa, happ, _, _, hF', hd'⟩ :=
    resolveHead_app_unfold PF_hP 64 Γ (.Var p) hres hF hd (by simp [freshIn]) htp hhal
  have hwf' := resolveHead_compose_builtin_halts m 64 Γ e₁ (hres₁.symm ▸ hfn)
    (hF'.mono PF_produces) hd' ht₁
  rw [halts_unique hwf hwf', hea] at happ
  have hstate : BuiltinState b (.one .argV) (.VBuiltin b [] (.one .argV)) := ⟨[], rfl, by simp [hea]⟩
  obtain ⟨args, hlen, heval⟩ := saturated_apply hstate happ
  have hva : valueArity (expectedArgs b) = 1 := by rw [hea]; rfl
  rw [hva] at hlen
  have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
  subst hargs
  obtain ⟨jd, hjd, rfl⟩ := lowerTotalExpr_var_some hta
  have hvd' := halts_var hwa
  have hid : envLookupT env d = some (jd + k) := hd.drop_lookup k hjd
  have hvd : ρ.lookup (jd + k + 1) = some wa := by
    rw [show jd + k + 1 = (jd + 1) + k by omega,
      ← dropEnv_lookup k ρ (jd + 1) (by have := envLookupT_bound _ _ _ hjd; omega)]
    exact hvd'
  exact ⟨jd + k, wa, hid, hvd, heval⟩

theorem unConstrData_eval {vd vp : CekValue} (h : evalBuiltin .UnConstrData [vd] = some vp) :
    ∃ tagInt fs, vd = .VCon (.Data (.Constr tagInt fs)) ∧
      vp = .VCon (.Pair (.Integer tagInt, .dataList fs)) := by
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases c <;> (try cases hc)
  rename_i d
  cases d <;> cases hc
  exact ⟨_, _, rfl, rfl⟩

theorem unListData_eval {vd vp : CekValue} (h : evalBuiltin .UnListData [vd] = some vp) :
    ∃ ds, vd = .VCon (.Data (.List ds)) ∧ vp = .VCon (.dataList ds) := by
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases c <;> (try cases hc)
  rename_i d
  cases d <;> cases hc
  exact ⟨_, rfl, rfl⟩

theorem unMapData_eval {vd vp : CekValue} (h : evalBuiltin .UnMapData [vd] = some vp) :
    ∃ ps, vd = .VCon (.Data (.Map ps)) ∧ vp = .VCon (.pairDataList ps) := by
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases c <;> (try cases hc)
  rename_i d
  cases d <;> cases hc
  exact ⟨_, rfl, rfl⟩

/-! ## Freshness Preservation -/

section Freshness
omit sv

theorem attach_map_eq {α β : Type _} (g : α → β) :
    ∀ (xs : List α) (f : {x // x ∈ xs} → β), (∀ x h, f ⟨x, h⟩ = g x) → xs.attach.map f = xs.map g
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · exact h x (.head _)
    · exact attach_map_eq g xs (fun ⟨y, hy⟩ => f ⟨y, .tail _ hy⟩) (fun y hy => h y (.tail _ hy))

theorem freshIn_let_pair {avoid : List VarId} {x₁ x₂ : VarId} {r₁ r₂ b : Expr} {er₁ er₂ : Bool} :
    freshIn avoid (.Let [(x₁, r₁, er₁), (x₂, r₂, er₂)] b) =
      (freshIn avoid r₁ && (envLookupT avoid x₁).isNone &&
       freshIn (x₁ :: avoid) r₂ && (envLookupT (x₁ :: avoid) x₂).isNone &&
       freshIn (x₂ :: x₁ :: avoid) b) := by
  rw [freshIn_let_cons, freshIn_let_single, freshIn_let_single]
  simp [Bool.and_assoc]

theorem chooseDataArm_fresh {cf : List (VarId × VarId × VarId × Option VarId)}
    {dlf : List (VarId × Bool × Option Bool)} {d : VarId} {c m l out : Expr}
    {env : List VarId} (hfc : freshIn env c = true) (hfm : freshIn env m = true)
    (hfl : freshIn env l = true) (h : chooseDataArm cf dlf d c m l = some out) :
    freshIn env out = true := by
  unfold chooseDataArm at h
  split at h
  · cases h; exact hfc
  · split at h
    · cases h; split <;> assumption
    · cases h

theorem rewriteForce_fresh (Γ : List (VarId × Expr))
    (cf : List (VarId × VarId × VarId × Option VarId))
    (dlf : List (VarId × Bool × Option Bool)) (env : List VarId) {e : Expr}
    (hf : freshIn env e = true) : freshIn env (rewriteForce Γ cf dlf e) = true := by
  unfold rewriteForce
  split
  · split
    · rename_i sel d c m l _ _ _
      cases hc : chooseDataArm cf dlf d c m l with
      | none => simp [hf]
      | some out =>
        simp only [Option.getD_some]
        simp only [freshIn, Bool.and_eq_true] at hf
        exact chooseDataArm_fresh hf.1.1.1.1.2 hf.1.1.1.2 hf.1.1.2 hc
    · exact hf
  · exact hf

theorem rewriteApp_fresh (Γ : List (VarId × Expr))
    (cf : List (VarId × VarId × VarId × Option VarId))
    (dlf : List (VarId × Bool × Option Bool)) (env : List VarId) {e : Expr}
    (hf : freshIn env e = true) : freshIn env (rewriteApp Γ cf dlf e) = true := by
  unfold rewriteApp
  split
  · rename_i sel d c m l i b
    split
    · cases hc : chooseDataArm cf dlf d c m l with
      | none => simp [hf]
      | some out =>
        simp only [Option.getD_some]
        simp only [freshIn, Bool.and_eq_true] at hf
        exact chooseDataArm_fresh hf.1.1.1.1.2 hf.1.1.1.2 hf.1.1.2 hc
    · exact hf
  · split
    · split <;> first | exact hf | simp [freshIn]
    · split <;> first | exact hf | simp [freshIn]
    · split
      · split
        · split <;> first | exact hf | simp [freshIn, boolLit]
        · exact hf
      · exact hf
    · split
      · split <;> first | exact hf | simp [freshIn, emptyDataListLit]
      · exact hf
    · split
      · split <;> first | exact hf | simp [freshIn, emptyPairDataListLit]
      · exact hf
    · exact hf
  · exact hf

set_option linter.unusedVariables false in
mutual
  theorem walk_fresh :
      ∀ (e : Expr) (Γ : List (VarId × Expr))
        (cf : List (VarId × VarId × VarId × Option VarId))
        (dlf : List (VarId × Bool × Option Bool)) (env : List VarId),
        freshIn env e = true → freshIn env (walk Γ cf dlf e) = true
    | .Var _, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Lit _, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Builtin _, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Error, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Lam x b, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, walk_fresh b _ _ _ (x :: env) hf.2⟩
    | .Fix x b, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, walk_fresh b _ _ _ (x :: env) hf.2⟩
    | .App f a, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]
      have hf' := hf
      simp only [freshIn, Bool.and_eq_true] at hf'
      have hff := walk_fresh f Γ cf dlf env hf'.1
      have hfa := walk_fresh a Γ cf dlf env hf'.2
      dsimp only
      split
      · rename_i e hnr
        split at hnr
        · split at hnr
          · split at hnr
            · split at hnr
              · cases hnr; simp [boolLit, freshIn]
              · cases hnr
            · cases hnr
          · cases hnr
        · cases hnr
      · exact rewriteApp_fresh _ _ _ env (by simp only [freshIn, Bool.and_eq_true]; exact ⟨hff, hfa⟩)
    | .Force b, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]
      apply rewriteForce_fresh
      simp only [freshIn] at hf ⊢
      exact walk_fresh b Γ cf dlf env hf
    | .Delay b, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]
      simp only [freshIn] at hf ⊢
      exact walk_fresh b Γ cf dlf env hf
    | .Constr tag fields, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact walk_fresh c Γ cf dlf env (hf c hc)
    | .Let bindings body, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]
      dsimp only
      have hbf := walkBindings_fresh body
        (fun Γ' cf' dlf' env' hfb => walk_fresh body Γ' cf' dlf' env' hfb)
        bindings Γ cf dlf env hf
      split
      · rename_i hempty
        have hempty' : (walkBindings Γ cf dlf bindings).1 = [] := by
          simpa [List.isEmpty_iff] using hempty
        rw [hempty', freshIn_let_nil] at hbf
        exact hbf
      · exact hbf
    | .Case scrut alts, Γ, cf, dlf, env, hf => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn, Bool.and_eq_true] at hf
      have hsc := walk_fresh scrut Γ cf dlf env hf.1
      cases alts with
      | nil =>
        simp only [freshIn, Bool.and_eq_true]
        exact ⟨hsc, walkList_fresh Γ cf dlf env [] hf.2⟩
      | cons a0 rest =>
        cases rest with
        | nil =>
          cases a0 with
          | Lam t2 body0 =>
            cases body0 with
            | Lam f2 inner =>
              dsimp only
              split
              · split
                · simp only [freshInList, freshIn, Bool.and_eq_true, Bool.and_true] at hf
                  rw [freshIn_let_pair]
                  simp only [freshIn, Bool.and_eq_true]
                  exact ⟨⟨⟨⟨trivial, hf.2.1⟩, trivial⟩, hf.2.2.1⟩,
                    walk_fresh inner _ _ _ (f2 :: t2 :: env) hf.2.2.2⟩
                · simp only [freshIn, Bool.and_eq_true]
                  exact ⟨hsc, walkList_fresh Γ cf dlf env [.Lam t2 (.Lam f2 inner)] hf.2⟩
              · split
                · split
                  · simp only [freshInList, freshIn, Bool.and_eq_true, Bool.and_true] at hf ⊢
                    exact ⟨hsc, hf.2.1, hf.2.2.1, walk_fresh inner _ _ _ (f2 :: t2 :: env) hf.2.2.2⟩
                  · simp only [freshIn, Bool.and_eq_true]
                    exact ⟨hsc, walkList_fresh Γ cf dlf env [.Lam t2 (.Lam f2 inner)] hf.2⟩
                · split
                  · simp only [freshInList, Bool.and_true] at hf
                    simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
                    exact ⟨hsc, walk_fresh (.Lam t2 (.Lam f2 inner)) _ _ _ env hf.2⟩
                  · simp only [freshIn, Bool.and_eq_true]
                    exact ⟨hsc, walkList_fresh Γ cf dlf env [.Lam t2 (.Lam f2 inner)] hf.2⟩
            | _ =>
              dsimp only
              split
              · simp only [freshInList, Bool.and_true] at hf
                simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
                exact ⟨hsc, walk_fresh _ _ _ _ env hf.2⟩
              · simp only [freshIn, Bool.and_eq_true]
                exact ⟨hsc, walkList_fresh Γ cf dlf env [.Lam t2 _] hf.2⟩
          | _ =>
            dsimp only
            split
            · simp only [freshInList, Bool.and_true] at hf
              simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hsc, walk_fresh _ _ _ _ env hf.2⟩
            · simp only [freshIn, Bool.and_eq_true]
              exact ⟨hsc, walkList_fresh Γ cf dlf env [_] hf.2⟩
        | cons a1 rest2 =>
          cases rest2 with
          | nil =>
            split
            · rename_i hm; cases hm
            · rename_i hm; cases hm
            · rename_i nonEmpty empty heq
              cases heq
              split
              · simp only [freshInList, Bool.and_eq_true, Bool.and_true] at hf
                simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
                exact ⟨hsc, walk_fresh a0 _ _ _ env hf.2.1, walk_fresh a1 _ _ _ env hf.2.2⟩
              · simp only [freshIn, Bool.and_eq_true]
                exact ⟨hsc, walkList_fresh Γ cf dlf env [a0, a1] hf.2⟩
            · rename_i _ _ hn; exact False.elim (hn a0 a1 rfl)
          | cons _ _ =>
            split
            · rename_i hm; cases hm
            · rename_i hm; cases hm
            · rename_i hm; cases hm
            · simp only [freshIn, Bool.and_eq_true]
              exact ⟨hsc, walkList_fresh Γ cf dlf env _ hf.2⟩
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos b; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  theorem walkList_fresh (Γ : List (VarId × Expr))
      (cf : List (VarId × VarId × VarId × Option VarId))
      (dlf : List (VarId × Bool × Option Bool)) (env : List VarId) :
      ∀ (alts : List Expr), freshInList env alts = true →
        freshInList env (walkList Γ cf dlf alts) = true
    | [], hf => by rw [walkList]; exact hf
    | alt :: rest, hf => by
      rw [walkList]
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      exact ⟨walk_fresh alt Γ cf dlf env hf.1, walkList_fresh Γ cf dlf env rest hf.2⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem walkBindings_fresh (body : Expr)
      (hb : ∀ Γ' cf' dlf' env', freshIn env' body = true →
        freshIn env' (walk Γ' cf' dlf' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (cf : List (VarId × VarId × VarId × Option VarId))
        (dlf : List (VarId × Bool × Option Bool)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (walkBindings Γ cf dlf bindings).1
          (walk (walkBindings Γ cf dlf bindings).2.1
            (walkBindings Γ cf dlf bindings).2.2.1
            (walkBindings Γ cf dlf bindings).2.2.2 body)) = true
    | [], Γ, cf, dlf, env, hf => by
      rw [walkBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ cf dlf env hf
    | (x, r, er) :: rest, Γ, cf, dlf, env, hf => by
      rw [walkBindings]
      dsimp only
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      have hfr' := walk_fresh r Γ cf dlf env hfr
      have hrest := walkBindings_fresh body hb rest
        ((x, walk Γ cf dlf r) :: dropEnvFact x Γ)
        (dropConstrFacts x cf) (dropDataListFacts x dlf) (x :: env) hfrest
      exact ⟨⟨hfr', hxe⟩, hrest⟩
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

end Freshness

/-! ## Soundness of Local Rewrites -/

omit sv in
theorem chooseDataArm_spec {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)} {d : VarId} {c m l i b out : Expr}
    (hcho : chooseDataArm C D d c m l = some out) :
    ∃ (k : DataKind), out = selectArm c m l i b k ∧
      (∀ env, ConstrFactsBound C env → DataListFactsBound D env → (envLookupT env d).isSome = true) ∧
      (∀ env ρ, ConstrFactsHold C env ρ → DataListFactsHold D env ρ →
        ∃ id vd, envLookupT env d = some id ∧ ρ.lookup (id + 1) = some vd ∧ DataKindPred k vd) := by
  unfold chooseDataArm at hcho
  split at hcho
  · rename_i res hlook
    obtain ⟨tag, fields, p?⟩ := res
    cases hcho
    refine ⟨.constr, rfl, fun env hC _ => (lookupConstrByData_bound hlook hC).1,
      fun env ρ hC _ => ?_⟩
    obtain ⟨id, _, _, tagInt, fs, hid, _, _, hvd, _, _, _⟩ := lookupConstrByData_holds hlook hC
    exact ⟨id, .VCon (.Data (.Constr tagInt fs)), hid, hvd, tagInt, fs, rfl⟩
  · split at hcho
    · rename_i isMap ne? hlook
      cases hcho
      cases isMap with
      | false =>
        refine ⟨.list, rfl, fun env _ hD => lookupDataList_bound hlook hD,
          fun env ρ _ hD => ?_⟩
        obtain ⟨id, hid, ds, hvd, _⟩ := lookupDataList_holds hlook hD
        exact ⟨id, .VCon (.Data (.List ds)), hid, hvd, ds, rfl⟩
      | true =>
        refine ⟨.map, rfl, fun env _ hD => lookupDataList_bound hlook hD,
          fun env ρ _ hD => ?_⟩
        obtain ⟨id, hid, ps, hvd, _⟩ := lookupDataList_holds hlook hD
        exact ⟨id, .VCon (.Data (.Map ps)), hid, hvd, ps, rfl⟩
    · cases hcho

theorem chooseData_delayed_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {sel : Expr} {d : VarId} {c m l i b out : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseData))
    (hcho : chooseDataArm C D d c m l = some out) :
    CPRRel Γ C D
      (.Force (.App (.App (.App (.App (.App (.App sel (.Var d))
        (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b)))
      out := by
  obtain ⟨k, rfl, hd_bound, hd_holds⟩ := chooseDataArm_spec (i := i) (b := b) hcho
  intro env t hd hfresh _ _ hC hD hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨⟨⟨⟨⟨hfsel, _⟩, hfc⟩, hfm⟩, hfl⟩, hfi⟩, hfb⟩ := hfresh
  obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨t2, tdb, ht2, htdb, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tdi, ht3, htdi, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tdl, ht4, htdl, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tdm, ht5, htdm, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨t6, tdc, ht6, htdc, rfl⟩ := lowerTotalExpr_app_some ht5
  obtain ⟨tsel, td, htsel, htd, rfl⟩ := lowerTotalExpr_app_some ht6
  obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_delay_some htdc
  obtain ⟨tm, htm, rfl⟩ := lowerTotalExpr_delay_some htdm
  obtain ⟨tl, htl, rfl⟩ := lowerTotalExpr_delay_some htdl
  obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_delay_some htdi
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some htdb
  obtain ⟨id₀, hid₀, rfl⟩ := lowerTotalExpr_var_some htd
  have htarm : lowerTotalExpr env (selectArm c m l i b k) = some (selectArm tc tm tl ti tb k) := by
    cases k <;> assumption
  refine ⟨selectArm tc tm tl ti tb k, htarm, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨idd, vd, hid, hvd, hpred⟩ := hd_holds env ρ hF.2.1 hF.2.2
  rw [hid₀] at hid; cases hid
  have hwf := resolveHead_forced_halts 64 Γ sel hsel
    (b := .ChooseData)
    (rem := .more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))
    rfl (hF.1.mono PF_produces) hd htsel
  have h7 : Reaches
      (.compute π ρ (.Force (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel (.Var (id₀ + 1)))
        (.Delay tc)) (.Delay tm)) (.Delay tl)) (.Delay ti)) (.Delay tb))))
      (.compute (.arg (.Var (id₀ + 1)) ρ :: .arg (.Delay tc) ρ :: .arg (.Delay tm) ρ ::
        .arg (.Delay tl) ρ :: .arg (.Delay ti) ρ :: .arg (.Delay tb) ρ :: .force :: π) ρ tsel) :=
    reaches_of_steps 7 rfl
  have h2 : steps 2
      (.ret (.arg (.Var (id₀ + 1)) ρ :: .arg (.Delay tc) ρ :: .arg (.Delay tm) ρ ::
        .arg (.Delay tl) ρ :: .arg (.Delay ti) ρ :: .arg (.Delay tb) ρ :: .force :: π)
        (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
          (.more .argV (.more .argV (.one .argV)))))))) =
      .ret (.funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
        (.more .argV (.more .argV (.one .argV))))))) ::
        .arg (.Delay tc) ρ :: .arg (.Delay tm) ρ :: .arg (.Delay tl) ρ ::
        .arg (.Delay ti) ρ :: .arg (.Delay tb) ρ :: .force :: π) vd := by
    simp [steps, step, hvd]
  have hreach := reaches_trans h7
    (reaches_trans (halts_on_stack hwf _)
      (reaches_trans (reaches_of_steps 2 h2) (chooseData_delayed_cont hpred)))
  exact obsRefines_of_reaches hreach (reaches_refl _) (obsRefines_refl _)

theorem chooseData_pure_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {sel : Expr} {d : VarId} {c m l i b out : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseData))
    (hpc : isPure c = true) (hpm : isPure m = true) (hpl : isPure l = true)
    (hpi : isPure i = true) (hpb : isPure b = true)
    (hcho : chooseDataArm C D d c m l = some out) :
    CPRRel Γ C D (.App (.App (.App (.App (.App (.App sel (.Var d)) c) m) l) i) b) out := by
  obtain ⟨k, rfl, _, hd_holds⟩ := chooseDataArm_spec (i := i) (b := b) hcho
  intro env t hd hfresh _ _ hC hD hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨t2, tb, ht2, htb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t3, ti, ht3, hti, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tl, ht4, htl, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tm, ht5, htm, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨t6, tc, ht6, htc, rfl⟩ := lowerTotalExpr_app_some ht5
  obtain ⟨tsel, td, htsel, htd, rfl⟩ := lowerTotalExpr_app_some ht6
  obtain ⟨id₀, hid₀, rfl⟩ := lowerTotalExpr_var_some htd
  have htarm : lowerTotalExpr env (selectArm c m l i b k) = some (selectArm tc tm tl ti tb k) := by
    cases k <;> assumption
  refine ⟨selectArm tc tm tl ti tb k, htarm, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨idd, vd, hid, hvd, hpred⟩ := hd_holds env ρ hF.2.1 hF.2.2
  rw [hid₀] at hid; cases hid
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
  obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm env ρ (Purity.isPure_expandFix m hpm) htm hws
  obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
  obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
  obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
  have hharm : Halts ρ (selectArm tc tm tl ti tb k) (selectArm vc vm vl vi vb k) := by
    cases k <;> assumption
  have hwf := resolveHead_forced_halts 64 Γ sel hsel
    (b := .ChooseData)
    (rem := .more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))
    rfl (hF.1.mono PF_produces) hd htsel
  have h6 : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel (.Var (id₀ + 1)))
        tc) tm) tl) ti) tb))
      (.compute (.arg (.Var (id₀ + 1)) ρ :: .arg tc ρ :: .arg tm ρ ::
        .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) ρ tsel) :=
    reaches_of_steps 6 rfl
  have h2 : steps 2
      (.ret (.arg (.Var (id₀ + 1)) ρ :: .arg tc ρ :: .arg tm ρ ::
        .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π)
        (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
          (.more .argV (.more .argV (.one .argV)))))))) =
      .ret (.funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
        (.more .argV (.more .argV (.one .argV))))))) ::
        .arg tc ρ :: .arg tm ρ :: .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) vd := by
    simp [steps, step, hvd]
  have hreach := reaches_trans h6
    (reaches_trans (halts_on_stack hwf _)
      (reaches_trans (reaches_of_steps 2 h2) (chooseData_pure_cont hpred hvc hvm hvl hvi hvb)))
  exact obsRefines_of_reaches hreach (halts_on_stack hharm π) (obsRefines_refl _)

theorem resolvePairConstr_eval {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)} {arg : Expr} {tag fields : VarId}
    (hres : resolvePairConstr Γ C arg = some (tag, fields)) :
    (∀ env, ConstrFactsBound C env → (envLookupT env tag).isSome = true ∧ (envLookupT env fields).isSome = true) ∧
    (∀ env ρ targ, EnvDistinct env → EnvWellFormed env.length ρ → env.length ≤ ρ.length →
      FactsHold PF Γ env ρ → ConstrFactsHold C env ρ →
      lowerTotalExpr env arg = some targ →
      ∃ itag ifields tagInt fs,
        envLookupT env tag = some itag ∧ envLookupT env fields = some ifields ∧
        ρ.lookup (itag + 1) = some (.VCon (.Integer tagInt)) ∧
        ρ.lookup (ifields + 1) = some (.VCon (.dataList fs)) ∧
        ∀ π, Reaches (.compute π ρ targ)
          (.ret π (.VCon (.Pair (.Integer tagInt, .dataList fs))))) := by
  unfold resolvePairConstr at hres
  split at hres
  · rename_i unConstr d
    split at hres
    · rename_i hun
      have hun' := eq_builtin_of_beq hun
      cases hlook : lookupConstrByData C d with
      | none => rw [hlook] at hres; simp at hres
      | some res =>
        obtain ⟨t', f', p?⟩ := res
        rw [hlook] at hres; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        refine ⟨fun env hC => ⟨(lookupConstrByData_bound hlook hC).2.1,
          (lookupConstrByData_bound hlook hC).2.2.1⟩, fun env ρ targ hd _ _ hF hC hlow => ?_⟩
        obtain ⟨tun, td, htun, htd, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨id₀, hid₀, rfl⟩ := lowerTotalExpr_var_some htd
        obtain ⟨idd, itag, ifields, tagInt, fs, hid, hitag, hifields, hvd, hvtag, hvfields, _⟩ :=
          lookupConstrByData_holds hlook hC
        rw [hid₀] at hid; cases hid
        have hwun := resolveHead_forced_halts 64 Γ unConstr hun' (b := .UnConstrData)
          (rem := .one .argV) rfl (hF.mono PF_produces) hd htun
        refine ⟨itag, ifields, tagInt, fs, hitag, hifields, hvtag, hvfields, fun π => ?_⟩
        have hev : evalBuiltin .UnConstrData [.VCon (.Data (.Constr tagInt fs))] =
            some (.VCon (.Pair (.Integer tagInt, .dataList fs))) := by
          rw [show [CekValue.VCon (.Data (.Constr tagInt fs))] =
            [Const.Data (.Constr tagInt fs)].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl]
          rfl
        have hstep1 : steps 1 (.compute π ρ (.Apply tun (.Var (id₀ + 1)))) =
            .compute (.arg (.Var (id₀ + 1)) ρ :: π) ρ tun := rfl
        have hstep2 : steps 2 (.ret (.arg (.Var (id₀ + 1)) ρ :: π)
            (.VBuiltin .UnConstrData [] (.one .argV))) =
            .ret (.funV (.VBuiltin .UnConstrData [] (.one .argV)) :: π)
              (.VCon (.Data (.Constr tagInt fs))) := by
          simp [steps, step, hvd]
        have hstep3 : step (.ret (.funV (.VBuiltin .UnConstrData [] (.one .argV)) :: π)
            (.VCon (.Data (.Constr tagInt fs)))) =
            .ret π (.VCon (.Pair (.Integer tagInt, .dataList fs))) := by
          simp [step, ExpectedArgs.head, ExpectedArgs.tail, hev]
        exact reaches_trans (reaches_of_steps 1 hstep1)
          (reaches_trans (halts_on_stack hwun _)
            (reaches_trans (reaches_of_steps 2 hstep2) ⟨1, hstep3⟩))
    · cases hres
  · rename_i p
    split at hres
    · rename_i d t' f' hlook
      cases hres
      refine ⟨fun env hC => ⟨(lookupConstrByPair_bound hlook hC).2.1,
        (lookupConstrByPair_bound hlook hC).2.2.1⟩, fun env ρ targ hd _ _ hF hC hlow => ?_⟩
      obtain ⟨ip₀, hip₀, rfl⟩ := lowerTotalExpr_var_some hlow
      obtain ⟨_, itag, ifields, ip, tagInt, fs, _, hitag, hifields, hip, _, hvtag, hvfields, hvp⟩ :=
        lookupConstrByPair_holds hlook hC
      rw [hip₀] at hip; cases hip
      exact ⟨itag, ifields, tagInt, fs, hitag, hifields, hvtag, hvfields,
        fun π => ⟨1, by simp [steps, step, hvp]⟩⟩
    · split at hres
      · rename_i unConstr d hres_p
        split at hres
        · rename_i hun
          have hun' := eq_builtin_of_beq hun
          cases hlook : lookupConstrByData C d with
          | none => rw [hlook] at hres; simp at hres
          | some res =>
            obtain ⟨t', f', p?⟩ := res
            rw [hlook] at hres; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl⟩ := hres
            refine ⟨fun env hC => ⟨(lookupConstrByData_bound hlook hC).2.1,
              (lookupConstrByData_bound hlook hC).2.2.1⟩, fun env ρ targ hd henv hlen hF hC hlow => ?_⟩
            obtain ⟨ip, hip, rfl⟩ := lowerTotalExpr_var_some hlow
            obtain ⟨id, itag, ifields, tagInt, fs, hid, hitag, hifields, hvd, hvtag, hvfields, _⟩ :=
              lookupConstrByData_holds hlook hC
            obtain ⟨vp, hvp, _⟩ := envWellFormed_lookup env.length henv (n := ip + 1) (by omega)
              (by have := envLookupT_bound env p ip hip; omega)
            obtain ⟨id', vd', hid', hvd', hev⟩ :=
              resolveHead_var_app_builtin Γ hres_p hun' rfl hF hd hip hvp
            rw [hid] at hid'; cases hid'
            rw [hvd] at hvd'; cases hvd'
            obtain ⟨tagInt', fs', hvd_eq, rfl⟩ := unConstrData_eval hev
            cases hvd_eq
            exact ⟨itag, ifields, tagInt, fs, hitag, hifields, hvtag, hvfields,
              fun π => ⟨1, by simp [steps, step, hvp]⟩⟩
        · cases hres
      · cases hres
  · cases hres

theorem pairProj_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {fn arg : Expr} {b : BuiltinFun} {tag fields : VarId}
    (hb : b = .FstPair ∨ b = .SndPair)
    (hfn : resolveHead 64 Γ fn = .Force (.Force (.Builtin b)))
    (hres : resolvePairConstr Γ C arg = some (tag, fields)) :
    CPRRel Γ C D (.App fn arg) (if b == .FstPair then .Var tag else .Var fields) := by
  obtain ⟨hbound, heval⟩ := resolvePairConstr_eval hres
  intro env t hd _ _ _ hC _ hlow
  obtain ⟨tfn, targ, htfn, htarg, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨htag_b, hfields_b⟩ := hbound env hC
  obtain ⟨itag₀, hitag₀⟩ := Option.isSome_iff_exists.mp htag_b
  obtain ⟨ifields₀, hifields₀⟩ := Option.isSome_iff_exists.mp hfields_b
  have hlow_res : lowerTotalExpr env (if b == .FstPair then .Var tag else .Var fields) =
      some (if b == .FstPair then .Var (itag₀ + 1) else .Var (ifields₀ + 1)) := by
    rcases hb with rfl | rfl
    · change lowerTotalExpr env (.Var tag) = some (.Var (itag₀ + 1))
      rw [lowerTotalExpr_var, hitag₀]; rfl
    · change lowerTotalExpr env (.Var fields) = some (.Var (ifields₀ + 1))
      rw [lowerTotalExpr_var, hifields₀]; rfl
  refine ⟨_, hlow_res, ?_⟩
  intro ρ π henv hlen _ hF
  obtain ⟨itag, ifields, tagInt, fs, hitag, hifields, hvtag, hvfields, harg_reach⟩ :=
    heval env ρ targ hd henv hlen hF.1 hF.2.1 htarg
  rw [hitag₀] at hitag; cases hitag
  rw [hifields₀] at hifields; cases hifields
  have hwf := resolveHead_forced_halts 64 Γ fn hfn (b := b) (rem := .one .argV)
    (by rcases hb with rfl | rfl <;> rfl) (hF.1.mono PF_produces) hd htfn
  have hmid : Reaches (.compute π ρ (.Apply tfn targ))
      (.ret (.funV (.VBuiltin b [] (.one .argV)) :: π)
        (.VCon (.Pair (.Integer tagInt, .dataList fs)))) :=
    reaches_trans (reaches_of_steps 1 rfl)
      (reaches_trans (halts_on_stack hwf _)
        (reaches_trans (reaches_of_steps 1 rfl) (harg_reach _)))
  rcases hb with rfl | rfl
  · have hbeq_t : (BuiltinFun.FstPair == BuiltinFun.FstPair) = true := rfl
    have hev : evalBuiltin .FstPair [.VCon (.Pair (.Integer tagInt, .dataList fs))] =
        some (.VCon (.Integer tagInt)) := by
      rw [show [CekValue.VCon (.Pair (.Integer tagInt, .dataList fs))] =
        [Const.Pair (.Integer tagInt, .dataList fs)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hfin : step (.ret (.funV (.VBuiltin .FstPair [] (.one .argV)) :: π)
        (.VCon (.Pair (.Integer tagInt, .dataList fs)))) =
        .ret π (.VCon (.Integer tagInt)) := by
      simp [step, ExpectedArgs.head, ExpectedArgs.tail, hev]
    exact obsRefines_of_reaches (reaches_trans hmid ⟨1, hfin⟩)
      ⟨1, by simp [steps, step, hbeq_t, hvtag]⟩ (obsRefines_refl _)
  · have hbeq_f : (BuiltinFun.SndPair == BuiltinFun.FstPair) = false := rfl
    have hev : evalBuiltin .SndPair [.VCon (.Pair (.Integer tagInt, .dataList fs))] =
        some (.VCon (.dataList fs)) := by
      rw [show [CekValue.VCon (.Pair (.Integer tagInt, .dataList fs))] =
        [Const.Pair (.Integer tagInt, .dataList fs)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hfin : step (.ret (.funV (.VBuiltin .SndPair [] (.one .argV)) :: π)
        (.VCon (.Pair (.Integer tagInt, .dataList fs)))) =
        .ret π (.VCon (.dataList fs)) := by
      simp [step, ExpectedArgs.head, ExpectedArgs.tail, hev]
    exact obsRefines_of_reaches (reaches_trans hmid ⟨1, hfin⟩)
      ⟨1, by simp [steps, step, hbeq_f, hvfields]⟩ (obsRefines_refl _)

omit sv in
theorem unListOrMapBuiltin?_spec {Γ : List (VarId × Expr)} {fn : Expr} {isMap : Bool}
    (h : unListOrMapBuiltin? Γ fn = some isMap) :
    resolveHead 64 Γ fn = .Builtin (if isMap then .UnMapData else .UnListData) := by
  unfold unListOrMapBuiltin? at h
  split at h
  · cases h; assumption
  · cases h; assumption
  · cases h

theorem nullList_unListOrMap_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {fn unFn : Expr} {d : VarId} {isMap ne : Bool}
    (hfn : resolveHead 64 Γ fn = .Force (.Builtin .NullList))
    (hun : unListOrMapBuiltin? Γ unFn = some isMap)
    (hlook : lookupDataList D d = some (isMap, some ne)) :
    CPRRel Γ C D (.App fn (.App unFn (.Var d))) (boolLit (!ne)) := by
  have hun' := unListOrMapBuiltin?_spec hun
  intro env t hd _ _ _ _ hD hlow
  obtain ⟨tfn, targ, htfn, htarg, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tun, td, htun, htd, rfl⟩ := lowerTotalExpr_app_some htarg
  obtain ⟨id₀, hid₀, rfl⟩ := lowerTotalExpr_var_some htd
  refine ⟨.Constant (.Bool (!ne), .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ hF
  have hwf_null := resolveHead_forced_halts 64 Γ fn hfn (b := .NullList) (rem := .one .argV)
    rfl (hF.1.mono PF_produces) hd htfn
  obtain ⟨idd, hid, hrest⟩ := lookupDataList_holds hlook hF.2.2
  rw [hid₀] at hid; cases hid
  cases isMap
  · have hwf_un := resolveHead_forced_halts 64 Γ unFn hun'
      (b := .UnListData) (rem := .one .argV) rfl (hF.1.mono PF_produces) hd htun
    obtain ⟨ds, hvd, hneT, hneF⟩ := hrest
    have hbool : ds.isEmpty = !ne := by
      cases ne <;> simp_all
    have hev1 : evalBuiltin .UnListData [.VCon (.Data (.List ds))] = some (.VCon (.dataList ds)) := by
      rw [show [CekValue.VCon (.Data (.List ds))] = [Const.Data (.List ds)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hev2 : evalBuiltin .NullList [.VCon (.dataList ds)] = some (.VCon (.Bool (!ne))) := by
      rw [show [CekValue.VCon (.dataList ds)] = [Const.dataList ds].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp only [evalBuiltinConst, Const.dataList]
      rw [List.isEmpty_map, hbool]; rfl
    have hsrc : Reaches (.compute π ρ (.Apply tfn (.Apply tun (.Var (id₀ + 1)))))
        (.ret π (.VCon (.Bool (!ne)))) := by
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hwf_null (.arg (.Apply tun (.Var (id₀ + 1))) ρ :: π)) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hwf_un
        (.arg (.Var (id₀ + 1)) ρ :: .funV (.VBuiltin .NullList [] (.one .argV)) :: π)) ?_
      refine reaches_trans (reaches_of_steps 2 (by simp [steps, step, hvd]; rfl)) ?_
      refine ⟨2, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev1, hev2]⟩
    exact obsRefines_of_reaches hsrc ⟨1, rfl⟩ (obsRefines_refl _)
  · have hwf_un := resolveHead_forced_halts 64 Γ unFn hun'
      (b := .UnMapData) (rem := .one .argV) rfl (hF.1.mono PF_produces) hd htun
    obtain ⟨ps, hvd, hneT, hneF⟩ := hrest
    have hbool : ps.isEmpty = !ne := by
      cases ne <;> simp_all
    have hev1 : evalBuiltin .UnMapData [.VCon (.Data (.Map ps))] = some (.VCon (.pairDataList ps)) := by
      rw [show [CekValue.VCon (.Data (.Map ps))] = [Const.Data (.Map ps)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hev2 : evalBuiltin .NullList [.VCon (.pairDataList ps)] = some (.VCon (.Bool (!ne))) := by
      rw [show [CekValue.VCon (.pairDataList ps)] = [Const.pairDataList ps].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp only [evalBuiltinConst, Const.pairDataList]
      rw [List.isEmpty_map, hbool]; rfl
    have hsrc : Reaches (.compute π ρ (.Apply tfn (.Apply tun (.Var (id₀ + 1)))))
        (.ret π (.VCon (.Bool (!ne)))) := by
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hwf_null (.arg (.Apply tun (.Var (id₀ + 1))) ρ :: π)) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hwf_un
        (.arg (.Var (id₀ + 1)) ρ :: .funV (.VBuiltin .NullList [] (.one .argV)) :: π)) ?_
      refine reaches_trans (reaches_of_steps 2 (by simp [steps, step, hvd]; rfl)) ?_
      refine ⟨2, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev1, hev2]⟩
    exact obsRefines_of_reaches hsrc ⟨1, rfl⟩ (obsRefines_refl _)

theorem unListOrMap_empty_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {fn : Expr} {d : VarId} {isMap : Bool}
    (hfn : resolveHead 64 Γ fn = .Builtin (if isMap then .UnMapData else .UnListData))
    (hlook : lookupDataList D d = some (isMap, some false)) :
    CPRRel Γ C D (.App fn (.Var d)) (if isMap then emptyPairDataListLit else emptyDataListLit) := by
  intro env t hd _ _ _ _ hD hlow
  obtain ⟨tfn, td, htfn, htd, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨id₀, hid₀, rfl⟩ := lowerTotalExpr_var_some htd
  have hlow_res : lowerTotalExpr env (if isMap then emptyPairDataListLit else emptyDataListLit) =
      some (if isMap then
        .Constant (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))) [],
          .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))
      else
        .Constant (.ConstList (.AtomicType .TypeData) [],
          .TypeOperator (.TypeList (.AtomicType .TypeData)))) := by
    cases isMap <;> simp [emptyDataListLit, emptyPairDataListLit, lowerTotalExpr_lit]
  refine ⟨_, hlow_res, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨idd, hid, hrest⟩ := lookupDataList_holds hlook hF.2.2
  rw [hid₀] at hid; cases hid
  cases isMap
  · have hwf := resolveHead_forced_halts 64 Γ fn hfn
      (b := .UnListData) (rem := .one .argV) rfl (hF.1.mono PF_produces) hd htfn
    obtain ⟨ds, hvd, _, hnil⟩ := hrest
    obtain rfl := hnil rfl
    have hev : evalBuiltin .UnListData [.VCon (.Data (.List []))] = some (.VCon (.dataList [])) := by
      rw [show [CekValue.VCon (.Data (.List []))] = [Const.Data (.List [])].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hsrc : Reaches (.compute π ρ (.Apply tfn (.Var (id₀ + 1))))
        (.ret π (.VCon (.dataList []))) := by
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hwf (.arg (.Var (id₀ + 1)) ρ :: π)) ?_
      refine reaches_trans (reaches_of_steps 2 (by simp [steps, step, hvd]; rfl)) ?_
      exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
    exact obsRefines_of_reaches hsrc ⟨1, rfl⟩ (obsRefines_refl _)
  · have hwf := resolveHead_forced_halts 64 Γ fn hfn
      (b := .UnMapData) (rem := .one .argV) rfl (hF.1.mono PF_produces) hd htfn
    obtain ⟨ps, hvd, _, hnil⟩ := hrest
    obtain rfl := hnil rfl
    have hev : evalBuiltin .UnMapData [.VCon (.Data (.Map []))] = some (.VCon (.pairDataList [])) := by
      rw [show [CekValue.VCon (.Data (.Map []))] = [Const.Data (.Map [])].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hsrc : Reaches (.compute π ρ (.Apply tfn (.Var (id₀ + 1))))
        (.ret π (.VCon (.pairDataList []))) := by
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hwf (.arg (.Var (id₀ + 1)) ρ :: π)) ?_
      refine reaches_trans (reaches_of_steps 2 (by simp [steps, step, hvd]; rfl)) ?_
      exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
    exact obsRefines_of_reaches hsrc ⟨1, rfl⟩ (obsRefines_refl _)

theorem rewriteForce_cprRel (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId × Option VarId))
    (D : List (VarId × Bool × Option Bool)) (e : Expr) :
    CPRRel Γ C D e (rewriteForce Γ C D e) := by
  unfold rewriteForce
  split
  · split
    · rename_i sel d c m l i b hsel
      have hsel' := eq_force_builtin_of_beq hsel
      cases hcho : chooseDataArm C D d c m l with
      | none => simp; exact CPRRel.refl _ _ _ _
      | some out =>
        simp only [Option.getD_some]
        exact chooseData_delayed_cprRel hsel' hcho
    · exact CPRRel.refl _ _ _ _
  · exact CPRRel.refl _ _ _ _

theorem rewriteApp_cprRel (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId × Option VarId))
    (D : List (VarId × Bool × Option Bool)) (e : Expr) :
    CPRRel Γ C D e (rewriteApp Γ C D e) := by
  unfold rewriteApp
  split
  · rename_i sel d c m l i b
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨hsel, hpc⟩, hpm⟩, hpl⟩, hpi⟩, hpb⟩, _⟩ := hcond
      have hsel' := eq_force_builtin_of_beq hsel
      cases hcho : chooseDataArm C D d c m l with
      | none => simp; exact CPRRel.refl _ _ _ _
      | some out =>
        simp only [Option.getD_some]
        exact chooseData_pure_cprRel hsel' hpc hpm hpl hpi hpb hcho
    · exact CPRRel.refl _ _ _ _
  · rename_i fn arg
    split
    · rename_i hres
      split
      · rename_i tag fields hpair
        exact pairProj_cprRel (.inl rfl) hres hpair
      · exact CPRRel.refl _ _ _ _
    · rename_i hres
      split
      · rename_i tag fields hpair
        exact pairProj_cprRel (.inr rfl) hres hpair
      · exact CPRRel.refl _ _ _ _
    · rename_i hres
      split
      · rename_i unFn d
        split
        · rename_i isMap isMap' ne hun hlook
          split
          · rename_i heq
            simp only [beq_iff_eq] at heq
            subst heq
            exact nullList_unListOrMap_cprRel hres hun hlook
          · exact CPRRel.refl _ _ _ _
        · exact CPRRel.refl _ _ _ _
      · exact CPRRel.refl _ _ _ _
    · rename_i hres
      split
      · rename_i d
        split
        · rename_i hlook
          exact unListOrMap_empty_cprRel (isMap := false) hres hlook
        · exact CPRRel.refl _ _ _ _
      · exact CPRRel.refl _ _ _ _
    · rename_i hres
      split
      · rename_i d
        split
        · rename_i hlook
          exact unListOrMap_empty_cprRel (isMap := true) hres hlook
        · exact CPRRel.refl _ _ _ _
      · exact CPRRel.refl _ _ _ _
    · exact CPRRel.refl _ _ _ _
  · exact CPRRel.refl _ _ _ _

/-! ## Case Elimination & Branch-Fact Propagation -/

theorem case_constr_elim_base_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {scrut : Expr} {t2 f2 tag fields : VarId} {inner : Expr}
    (hres : resolvePairConstr Γ C scrut = some (tag, fields)) :
    CPRRel Γ C D (.Case scrut [.Lam t2 (.Lam f2 inner)])
      (.Let [(t2, .Var tag, false), (f2, .Var fields, false)] inner) := by
  obtain ⟨hbound, heval⟩ := resolvePairConstr_eval hres
  intro env tm hd hfresh _ _ hC _ hlow
  simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨hf_scrut, ht2_none, hf2_none, hf_inner⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases halt : lowerTotalExpr env (.Lam t2 (.Lam f2 inner)) with
  | none => rw [halt] at htalts; cases htalts
  | some talt =>
    rw [halt, MIR.lowerTotalExprList_nil] at htalts; cases htalts
    rw [MIR.lowerTotalExpr_lam] at halt
    cases hlam2 : lowerTotalExpr (t2 :: env) (.Lam f2 inner) with
    | none => rw [hlam2] at halt; cases halt
    | some tlam2 =>
      rw [hlam2] at halt; cases halt
      rw [MIR.lowerTotalExpr_lam] at hlam2
      cases htin : lowerTotalExpr (f2 :: t2 :: env) inner with
      | none => rw [htin] at hlam2; cases hlam2
      | some tinner =>
        rw [htin] at hlam2; cases hlam2
        obtain ⟨htag_b, hfields_b⟩ := hbound env hC
        obtain ⟨itag₀, hitag₀⟩ := Option.isSome_iff_exists.mp htag_b
        obtain ⟨ifields₀, hifields₀⟩ := Option.isSome_iff_exists.mp hfields_b
        have ht2_ne_fields : (t2 == fields) = false :=
          varId_beq_false_symm (envLookupT_extend_neq hfields_b ht2_none)
        have hifields_cons : envLookupT (t2 :: env) fields = some (ifields₀ + 1) := by
          rw [envLookupT_cons_neq t2 fields env ht2_ne_fields, hifields₀]; rfl
        have htgt : lowerTotalExpr env (.Let [(t2, .Var tag, false), (f2, .Var fields, false)] inner) =
            some (.Apply (.Lam 0 (.Apply (.Lam 0 tinner) (.Var (ifields₀ + 2)))) (.Var (itag₀ + 1))) := by
          rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, lowerTotalExpr_var, hitag₀]
          dsimp [Bind.bind, Option.bind]
          rw [lowerTotalExpr_let_single, lowerTotalExpr_var, hifields_cons, htin]
          rfl
        refine ⟨_, htgt, ?_⟩
        intro ρ π henv hlen _ hF
        obtain ⟨itag, ifields, tagInt, fs, hitag, hifields, hvtag, hvfields, hsc_reach⟩ :=
          heval env ρ tscrut hd henv hlen hF.1 hF.2.1 htscrut
        rw [hitag₀] at hitag; cases hitag
        rw [hifields₀] at hifields; cases hifields
        have hsrc1 : Reaches (.compute π ρ (.Case tscrut [.Lam 0 (.Lam 0 tinner)]))
            (.ret (.caseScrutinee [.Lam 0 (.Lam 0 tinner)] ρ :: π)
              (.VCon (.Pair (.Integer tagInt, .dataList fs)))) :=
          reaches_trans (reaches_of_steps 1 rfl) (hsc_reach _)
        have hsrc2 : steps 5 (.ret (.caseScrutinee [.Lam 0 (.Lam 0 tinner)] ρ :: π)
            (.VCon (.Pair (.Integer tagInt, .dataList fs)))) =
            .compute π ((ρ.extend (.VCon (.Integer tagInt))).extend (.VCon (.dataList fs))) tinner := by
          simp [steps, step, constToTagAndFields, CekEnv.extend]
        have htgt_steps : steps 10 (.compute π ρ
            (.Apply (.Lam 0 (.Apply (.Lam 0 tinner) (.Var (ifields₀ + 2)))) (.Var (itag₀ + 1)))) =
            .compute π ((ρ.extend (.VCon (.Integer tagInt))).extend (.VCon (.dataList fs))) tinner := by
          simp [steps, step, hvtag, hvfields, CekEnv.extend, CekEnv.lookup]
        exact obsRefines_of_reaches (reaches_trans hsrc1 (reaches_of_steps 5 hsrc2))
          (reaches_of_steps 10 htgt_steps) (obsRefines_refl _)

theorem case_constr_elim_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {scrut : Expr} {t2 f2 tag fields : VarId} {inner inner' : Expr}
    (hres : resolvePairConstr Γ C scrut = some (tag, fields))
    (hinner : CPRRel ((f2, .Var fields) :: dropEnvFact f2 ((t2, .Var tag) :: dropEnvFact t2 Γ))
      (dropConstrFacts f2 (dropConstrFacts t2 C))
      (dropDataListFacts f2 (dropDataListFacts t2 D)) inner inner') :
    CPRRel Γ C D (.Case scrut [.Lam t2 (.Lam f2 inner)])
      (.Let [(t2, .Var tag, false), (f2, .Var fields, false)] inner') := by
  refine (case_constr_elim_base_cprRel hres).trans ?_ ?_
  · have hlet2 := CPRRel.let_single_drop (er := false) (CPRRel.refl _ _ _ (.Var fields))
      (fun _ h => h) hinner
    have hlet1 := CPRRel.let_single_drop (er := false) (CPRRel.refl Γ C D (.Var tag))
      (fun _ h => h) hlet2
    exact (hlet1.congr_left (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)
  · intro env hf
    simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hf
    rw [freshIn_let_pair]
    simp only [freshIn, Bool.and_eq_true]
    exact ⟨⟨⟨⟨trivial, hf.2.1⟩, trivial⟩, hf.2.2.1⟩, hf.2.2.2⟩

theorem case_constr_outer_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {scrut : Expr} {t2 f2 d : VarId} {p? : Option VarId} {body body' : Expr}
    (hm : matchConstrScrutinee Γ scrut = some (d, p?))
    (hne : t2 != f2 && t2 != d && f2 != d && p?.all (fun p => t2 != p && f2 != p))
    (hbody : CPRRel (dropEnvFact f2 (dropEnvFact t2 Γ))
      ((d, t2, f2, p?) :: dropConstrFacts f2 (dropConstrFacts t2 C))
      (dropDataListFacts f2 (dropDataListFacts t2 D)) body body') :
    CPRRel Γ C D (.Case scrut [.Lam t2 (.Lam f2 body)]) (.Case scrut [.Lam t2 (.Lam f2 body')]) := by
  simp only [Bool.and_eq_true] at hne
  obtain ⟨⟨⟨ht2f2, ht2d⟩, hf2d⟩, hpne⟩ := hne
  intro env t hd hfresh hk hsc hC hD hlow
  simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨hfs, ht2_none, hf2_none, hfb⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases halt : lowerTotalExpr env (.Lam t2 (.Lam f2 body)) with
  | none => rw [halt] at htalts; cases htalts
  | some talt =>
    rw [halt, MIR.lowerTotalExprList_nil] at htalts; cases htalts
    rw [MIR.lowerTotalExpr_lam] at halt
    cases hlam2 : lowerTotalExpr (t2 :: env) (.Lam f2 body) with
    | none => rw [hlam2] at halt; cases halt
    | some tlam2 =>
      rw [hlam2] at halt; cases halt
      rw [MIR.lowerTotalExpr_lam] at hlam2
      cases htb : lowerTotalExpr (f2 :: t2 :: env) body with
      | none => rw [htb] at hlam2; cases hlam2
      | some tbody =>
        rw [htb] at hlam2; cases hlam2
        obtain ⟨hd₁, hk₁, hs₁, hnone₁⟩ := enter_binder hd hk hsc ht2_none
        obtain ⟨hd₂, hk₂, hs₂, hnone₂⟩ := enter_binder hd₁ hk₁ hs₁ hf2_none
        have hC₁ := hC.cons_env t2
        have hC₂ := hC₁.cons_env f2
        have hD₁ := hD.cons_env t2
        have hD₂ := hD₁.cons_env f2
        have hk_drop : dropEnvFact f2 (dropEnvFact t2 Γ) = Γ := by
          rw [dropEnvFact_bound hk ht2_none, dropEnvFact_bound hk₁ hf2_none]
        have hC_drop : dropConstrFacts f2 (dropConstrFacts t2 C) = C := by
          rw [dropConstrFacts_bound hC ht2_none, dropConstrFacts_bound hC₁ hf2_none]
        have hD_drop : dropDataListFacts f2 (dropDataListFacts t2 D) = D := by
          rw [dropDataListFacts_bound hD ht2_none, dropDataListFacts_bound hD₁ hf2_none]
        have ht2_idx : envLookupT (f2 :: t2 :: env) t2 = some 1 := by
          have hf2t2 : (f2 == t2) = false := varId_beq_false_symm (by simpa [bne] using ht2f2)
          rw [envLookupT_cons_neq f2 t2 (t2 :: env) hf2t2,
            MIR.envLookupT_cons_of_beq (varId_beq_self t2) env]; rfl
        have hf2_idx : envLookupT (f2 :: t2 :: env) f2 = some 0 := by
          rw [MIR.envLookupT_cons_of_beq (varId_beq_self f2) (t2 :: env)]
        have step2 : ∀ {z : VarId} {iz : Nat}, envLookupT env z = some iz →
            (t2 == z) = false → (f2 == z) = false → envLookupT (f2 :: t2 :: env) z = some (iz + 2) := by
          intro z iz hiz ht2z hf2z
          rw [envLookupT_cons_neq f2 z (t2 :: env) hf2z, envLookupT_cons_neq t2 z env ht2z, hiz]; rfl
        -- Branch on `matchConstrScrutinee Γ scrut = some (d, p?)`
        unfold matchConstrScrutinee at hm
        split at hm
        · rename_i fn d'
          split at hm
          · rename_i hun
            cases hm
            have hun' := eq_builtin_of_beq hun
            obtain ⟨tfn, td, htfn, htd, rfl⟩ := lowerTotalExpr_app_some htscrut
            obtain ⟨idd, hid, rfl⟩ := lowerTotalExpr_var_some htd
            have hid' := step2 hid (by simpa [bne] using ht2d) (by simpa [bne] using hf2d)
            have hC' : ConstrFactsBound ((d, t2, f2, none) :: dropConstrFacts f2 (dropConstrFacts t2 C))
                (f2 :: t2 :: env) := by
              rw [hC_drop]
              exact hC₂.add ⟨by simp [hid'], by simp [ht2_idx], by simp [hf2_idx], fun p hp => by cases hp⟩
            have hk_drop' : KeysBound (dropEnvFact f2 (dropEnvFact t2 Γ)) (f2 :: t2 :: env) := by
              rw [hk_drop]; exact hk₂
            have hs_drop' : FactsScoped (dropEnvFact f2 (dropEnvFact t2 Γ)) (f2 :: t2 :: env) := by
              rw [hk_drop]; exact hs₂
            have hD_drop' : DataListFactsBound (dropDataListFacts f2 (dropDataListFacts t2 D))
                (f2 :: t2 :: env) := by
              rw [hD_drop]; exact hD₂
            obtain ⟨tbody', htbody', hrbody⟩ :=
              hbody (f2 :: t2 :: env) tbody hd₂ hfb hk_drop' hs_drop' hC' hD_drop' htb
            have hlow' : lowerTotalExpr env (.Case (.App fn (.Var d)) [.Lam t2 (.Lam f2 body')]) =
                some (.Case (.Apply tfn (.Var (idd + 1))) [.Lam 0 (.Lam 0 tbody')]) := by
              rw [MIR.lowerTotalExpr_case_of_list, MIR.lowerTotalExpr_app, htfn, lowerTotalExpr_var, hid,
                MIR.lowerTotalExprList_cons, MIR.lowerTotalExpr_lam, MIR.lowerTotalExpr_lam, htbody',
                MIR.lowerTotalExprList_nil]; rfl
            refine ⟨_, hlow', ?_⟩
            intro ρ π henv hlen hπ hF
            obtain ⟨vd, hvd, _⟩ := envWellFormed_lookup env.length henv (n := idd + 1) (by omega)
              (by have := envLookupT_bound env d idd hid; omega)
            have hwf := resolveHead_forced_halts 64 Γ fn hun' (b := .UnConstrData)
              (rem := .one .argV) rfl (hF.1.mono PF_produces) hd htfn
            have runToEval : ∀ alt,
                Reaches (.compute π ρ (.Case (.Apply tfn (.Var (idd + 1))) [alt]))
                  (.ret (.funV (.VBuiltin .UnConstrData [] (.one .argV)) :: .caseScrutinee [alt] ρ :: π) vd) := by
              intro alt
              refine reaches_trans (reaches_of_steps 2 rfl) ?_
              refine reaches_trans (halts_on_stack hwf _) ?_
              exact reaches_of_steps 2 (by simp [steps, step, hvd])
            cases hev : evalBuiltin .UnConstrData [vd] with
            | none =>
              have h1 : Reaches (.compute π ρ (.Case (.Apply tfn (.Var (idd + 1))) [.Lam 0 (.Lam 0 tbody)])) .error :=
                reaches_trans (runToEval (.Lam 0 (.Lam 0 tbody)))
                  ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
              have h2 : Reaches (.compute π ρ (.Case (.Apply tfn (.Var (idd + 1))) [.Lam 0 (.Lam 0 tbody')])) .error :=
                reaches_trans (runToEval (.Lam 0 (.Lam 0 tbody')))
                  ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
              exact obsRefines_of_reaches h1 h2 (obsRefines_refl _)
            | some vp =>
              obtain ⟨tagInt, fs, rfl, rfl⟩ := unConstrData_eval hev
              let ρ₂ := (ρ.extend (.VCon (.Integer tagInt))).extend (.VCon (.dataList fs))
              have hmid : ∀ alt, Reaches (.compute π ρ (.Case (.Apply tfn (.Var (idd + 1))) [alt]))
                  (.ret (.caseScrutinee [alt] ρ :: π) (.VCon (.Pair (.Integer tagInt, .dataList fs)))) :=
                fun alt => reaches_trans (runToEval alt)
                  ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
              have h1 : Reaches (.compute π ρ (.Case (.Apply tfn (.Var (idd + 1))) [.Lam 0 (.Lam 0 tbody)]))
                  (.compute π ρ₂ tbody) :=
                reaches_trans (hmid (.Lam 0 (.Lam 0 tbody)))
                  (reaches_of_steps 5 (by simp [steps, step, constToTagAndFields, CekEnv.extend, ρ₂]))
              have h2 : Reaches (.compute π ρ (.Case (.Apply tfn (.Var (idd + 1))) [.Lam 0 (.Lam 0 tbody')]))
                  (.compute π ρ₂ tbody') :=
                reaches_trans (hmid (.Lam 0 (.Lam 0 tbody')))
                  (reaches_of_steps 5 (by simp [steps, step, constToTagAndFields, CekEnv.extend, ρ₂]))
              have henv₂ : EnvWellFormed (f2 :: t2 :: env).length ρ₂ :=
                envWellFormed_extend (t2 :: env).length
                  (envWellFormed_extend env.length henv hlen (.vcon (.Integer tagInt)))
                  (by simp [CekEnv.extend, CekEnv.length]; omega) (.vcon (.dataList fs))
              have hlen₂ : (f2 :: t2 :: env).length ≤ ρ₂.length := by
                simp [ρ₂, CekEnv.extend, CekEnv.length]; omega
              have hF₂ : CPRFacts (dropEnvFact f2 (dropEnvFact t2 Γ))
                  ((d, t2, f2, none) :: dropConstrFacts f2 (dropConstrFacts t2 C))
                  (dropDataListFacts f2 (dropDataListFacts t2 D)) (f2 :: t2 :: env) ρ₂ := by
                rw [hk_drop, hC_drop, hD_drop]
                refine ⟨(hF.1.extend (.VCon (.Integer tagInt)) hnone₁).extend (.VCon (.dataList fs)) hnone₂,
                  ?_, (hF.2.2.extend (.VCon (.Integer tagInt)) hD ht2_none).extend (.VCon (.dataList fs)) hD₁ hf2_none⟩
                refine ((hF.2.1.extend (.VCon (.Integer tagInt)) hC ht2_none).extend (.VCon (.dataList fs)) hC₁ hf2_none).add ?_
                exact ⟨idd + 2, 1, 0, tagInt, fs, hid', ht2_idx, hf2_idx, hvd, rfl, rfl, fun p hp => by cases hp⟩
              exact obsRefines_of_reaches h1 h2 (hrbody ρ₂ π henv₂ hlen₂ hπ hF₂)
          · cases hm
        · rename_i p
          split at hm
          · rename_i fn d' hres_p
            split at hm
            · rename_i hun
              cases hm
              have hun' := eq_builtin_of_beq hun
              simp only [Option.all_some, Bool.and_eq_true] at hpne
              obtain ⟨ht2p, hf2p⟩ := hpne
              obtain ⟨ip, hip, rfl⟩ := lowerTotalExpr_var_some htscrut
              have hip' := step2 hip (by simpa [bne] using ht2p) (by simpa [bne] using hf2p)
              -- To show `ConstrFactsBound` we need `(envLookupT env d).isSome = true`!
              -- From `resolveHead_app_var_bound`!
              have hd_bound : (envLookupT env d).isSome = true :=
                resolveHead_app_var_bound 64 Γ (.Var p) hres_p hsc hd (by simp [lowerTotalExpr_var, hip])
              obtain ⟨idd, hid⟩ := Option.isSome_iff_exists.mp hd_bound
              have hid' := step2 hid (by simpa [bne] using ht2d) (by simpa [bne] using hf2d)
              have hC' : ConstrFactsBound ((d, t2, f2, some p) :: dropConstrFacts f2 (dropConstrFacts t2 C))
                  (f2 :: t2 :: env) := by
                rw [hC_drop]
                refine hC₂.add ⟨by simp [hid'], by simp [ht2_idx], by simp [hf2_idx], fun p' hp' => ?_⟩
                cases hp'; simp [hip']
              have hk_drop' : KeysBound (dropEnvFact f2 (dropEnvFact t2 Γ)) (f2 :: t2 :: env) := by
                rw [hk_drop]; exact hk₂
              have hs_drop' : FactsScoped (dropEnvFact f2 (dropEnvFact t2 Γ)) (f2 :: t2 :: env) := by
                rw [hk_drop]; exact hs₂
              have hD_drop' : DataListFactsBound (dropDataListFacts f2 (dropDataListFacts t2 D))
                  (f2 :: t2 :: env) := by
                rw [hD_drop]; exact hD₂
              obtain ⟨tbody', htbody', hrbody⟩ :=
                hbody (f2 :: t2 :: env) tbody hd₂ hfb hk_drop' hs_drop' hC' hD_drop' htb
              have hlow' : lowerTotalExpr env (.Case (.Var p) [.Lam t2 (.Lam f2 body')]) =
                  some (.Case (.Var (ip + 1)) [.Lam 0 (.Lam 0 tbody')]) := by
                rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hip,
                  MIR.lowerTotalExprList_cons, MIR.lowerTotalExpr_lam, MIR.lowerTotalExpr_lam, htbody',
                  MIR.lowerTotalExprList_nil]; rfl
              refine ⟨_, hlow', ?_⟩
              intro ρ π henv hlen hπ hF
              obtain ⟨vp, hvp, _⟩ := envWellFormed_lookup env.length henv (n := ip + 1) (by omega)
                (by have := envLookupT_bound env p ip hip; omega)
              obtain ⟨idd', vd', hid'', hvd', hev⟩ :=
                resolveHead_var_app_builtin Γ hres_p hun' rfl hF.1 hd hip hvp
              rw [hid] at hid''; cases hid''
              obtain ⟨tagInt, fs, rfl, rfl⟩ := unConstrData_eval hev
              have h1 : steps 7 (.compute π ρ (.Case (.Var (ip + 1)) [.Lam 0 (.Lam 0 tbody)])) =
                  .compute π ((ρ.extend (.VCon (.Integer tagInt))).extend (.VCon (.dataList fs))) tbody := by
                simp [steps, step, hvp, constToTagAndFields, CekEnv.extend]
              have h2 : steps 7 (.compute π ρ (.Case (.Var (ip + 1)) [.Lam 0 (.Lam 0 tbody')])) =
                  .compute π ((ρ.extend (.VCon (.Integer tagInt))).extend (.VCon (.dataList fs))) tbody' := by
                simp [steps, step, hvp, constToTagAndFields, CekEnv.extend]
              let ρ₂ := (ρ.extend (.VCon (.Integer tagInt))).extend (.VCon (.dataList fs))
              have henv₂ : EnvWellFormed (f2 :: t2 :: env).length ρ₂ :=
                envWellFormed_extend (t2 :: env).length
                  (envWellFormed_extend env.length henv hlen (.vcon (.Integer tagInt)))
                  (by simp [CekEnv.extend, CekEnv.length]; omega) (.vcon (.dataList fs))
              have hlen₂ : (f2 :: t2 :: env).length ≤ ρ₂.length := by
                simp [ρ₂, CekEnv.extend, CekEnv.length]; omega
              have hF₂ : CPRFacts (dropEnvFact f2 (dropEnvFact t2 Γ))
                  ((d, t2, f2, some p) :: dropConstrFacts f2 (dropConstrFacts t2 C))
                  (dropDataListFacts f2 (dropDataListFacts t2 D)) (f2 :: t2 :: env) ρ₂ := by
                rw [hk_drop, hC_drop, hD_drop]
                refine ⟨(hF.1.extend (.VCon (.Integer tagInt)) hnone₁).extend (.VCon (.dataList fs)) hnone₂,
                  ?_, (hF.2.2.extend (.VCon (.Integer tagInt)) hD ht2_none).extend (.VCon (.dataList fs)) hD₁ hf2_none⟩
                refine ((hF.2.1.extend (.VCon (.Integer tagInt)) hC ht2_none).extend (.VCon (.dataList fs)) hC₁ hf2_none).add ?_
                refine ⟨idd + 2, 1, 0, tagInt, fs, hid', ht2_idx, hf2_idx, hvd', rfl, rfl, fun p' hp' => ?_⟩
                cases hp'; exact ⟨ip + 2, hip', hvp⟩
              exact obsRefines_of_reaches (reaches_of_steps 7 h1) (reaches_of_steps 7 h2)
                (hrbody ρ₂ π henv₂ hlen₂ hπ hF₂)
            · cases hm
          · cases hm
        · cases hm

theorem eval_dataList_scrut {Γ : List (VarId × Expr)} {scrut : Expr} {d : VarId} {isMap : Bool}
    (hm : matchDataListScrutinee Γ scrut = some (d, isMap))
    {env : List VarId} {tscrut : Term}
    (hd : EnvDistinct env) (hsc : FactsScoped Γ env) (hlow : lowerTotalExpr env scrut = some tscrut) :
    (envLookupT env d).isSome = true ∧
    ∀ ρ, EnvWellFormed env.length ρ → env.length ≤ ρ.length → FactsHold PF Γ env ρ →
      ∃ id vd, envLookupT env d = some id ∧ ρ.lookup (id + 1) = some vd ∧
        ((∀ π alts, Reaches (.compute (.caseScrutinee alts ρ :: π) ρ tscrut) .error) ∨
         (isMap = false ∧ ∃ ds, vd = .VCon (.Data (.List ds)) ∧
           ∀ π alts, Reaches (.compute (.caseScrutinee alts ρ :: π) ρ tscrut)
             (.ret (.caseScrutinee alts ρ :: π) (.VCon (.dataList ds)))) ∨
         (isMap = true ∧ ∃ ps, vd = .VCon (.Data (.Map ps)) ∧
           ∀ π alts, Reaches (.compute (.caseScrutinee alts ρ :: π) ρ tscrut)
             (.ret (.caseScrutinee alts ρ :: π) (.VCon (.pairDataList ps))))) := by
  unfold matchDataListScrutinee at hm
  split at hm
  · rename_i fn d'
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨isMap', hun, hd_eq, him_eq⟩ := hm
    subst d'; subst isMap'
    have hun' := unListOrMapBuiltin?_spec hun
    obtain ⟨tfn, td, htfn, htd, rfl⟩ := lowerTotalExpr_app_some hlow
    obtain ⟨idd, hid, rfl⟩ := lowerTotalExpr_var_some htd
    refine ⟨by simp [hid], fun ρ henv hlen hF => ?_⟩
    obtain ⟨vd, hvd, _⟩ := envWellFormed_lookup env.length henv (n := idd + 1) (by omega)
      (by have := envLookupT_bound env d idd hid; omega)
    have hwf : Halts ρ tfn (.VBuiltin (if isMap then .UnMapData else .UnListData) [] (.one .argV)) := by
      cases isMap
      · exact resolveHead_forced_halts 64 Γ fn hun' (b := .UnListData) (rem := .one .argV)
          rfl (hF.mono PF_produces) hd htfn
      · exact resolveHead_forced_halts 64 Γ fn hun' (b := .UnMapData) (rem := .one .argV)
          rfl (hF.mono PF_produces) hd htfn
    refine ⟨idd, vd, hid, hvd, ?_⟩
    have runToEval : ∀ π alts,
        Reaches (.compute (.caseScrutinee alts ρ :: π) ρ (.Apply tfn (.Var (idd + 1))))
          (.ret (.funV (.VBuiltin (if isMap then .UnMapData else .UnListData) [] (.one .argV)) ::
            .caseScrutinee alts ρ :: π) vd) := by
      intro π alts
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hwf _) ?_
      exact reaches_of_steps 2 (by simp [steps, step, hvd])
    cases isMap
    · cases hev : evalBuiltin .UnListData [vd] with
      | none =>
        left
        intro π alts
        exact reaches_trans (runToEval π alts)
          ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
      | some vp =>
        obtain ⟨ds, rfl, rfl⟩ := unListData_eval hev
        right; left
        refine ⟨rfl, ds, rfl, fun π alts => reaches_trans (runToEval π alts) ?_⟩
        exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
    · cases hev : evalBuiltin .UnMapData [vd] with
      | none =>
        left
        intro π alts
        exact reaches_trans (runToEval π alts)
          ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
      | some vp =>
        obtain ⟨ps, rfl, rfl⟩ := unMapData_eval hev
        right; right
        refine ⟨rfl, ps, rfl, fun π alts => reaches_trans (runToEval π alts) ?_⟩
        exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
  · rename_i p
    split at hm
    · rename_i fn d' hres_p
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨isMap', hun, hd_eq, him_eq⟩ := hm
      subst d'; subst isMap'
      have hun' := unListOrMapBuiltin?_spec hun
      obtain ⟨ip, hip, rfl⟩ := lowerTotalExpr_var_some hlow
      have hd_bound : (envLookupT env d).isSome = true :=
        resolveHead_app_var_bound 64 Γ (.Var p) hres_p hsc hd (by simp [lowerTotalExpr_var, hip])
      refine ⟨hd_bound, fun ρ henv hlen hF => ?_⟩
      obtain ⟨vp, hvp, _⟩ := envWellFormed_lookup env.length henv (n := ip + 1) (by omega)
        (by have := envLookupT_bound env p ip hip; omega)
      obtain ⟨idd, vd, hid, hvd, hev⟩ :=
        resolveHead_var_app_builtin Γ hres_p hun' (by cases isMap <;> rfl) hF hd hip hvp
      refine ⟨idd, vd, hid, hvd, ?_⟩
      cases isMap
      · obtain ⟨ds, rfl, rfl⟩ := unListData_eval hev
        right; left
        exact ⟨rfl, ds, rfl, fun π alts => ⟨1, by simp [steps, step, hvp]⟩⟩
      · obtain ⟨ps, rfl, rfl⟩ := unMapData_eval hev
        right; right
        exact ⟨rfl, ps, rfl, fun π alts => ⟨1, by simp [steps, step, hvp]⟩⟩
    · cases hm
  · cases hm

theorem case_dataList_outer1_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {scrut nonEmpty nonEmpty' : Expr} {d : VarId} {isMap : Bool}
    (hm : matchDataListScrutinee Γ scrut = some (d, isMap))
    (hne : CPRRel Γ C ((d, isMap, some true) :: D) nonEmpty nonEmpty') :
    CPRRel Γ C D (.Case scrut [nonEmpty]) (.Case scrut [nonEmpty']) := by
  intro env t hd hfresh hk hsc hC hD hlow
  simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨_, hfne⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases htn : lowerTotalExpr env nonEmpty with
  | none => rw [htn] at htalts; cases htalts
  | some tne =>
    rw [htn, MIR.lowerTotalExprList_nil] at htalts; cases htalts
    obtain ⟨hd_bound, heval⟩ := eval_dataList_scrut hm hd hsc htscrut
    obtain ⟨tne', htne', hrne⟩ := hne env tne hd hfne hk hsc hC (hD.add hd_bound) htn
    refine ⟨.Case tscrut [tne'], ?_, ?_⟩
    · rw [MIR.lowerTotalExpr_case_of_list, htscrut, MIR.lowerTotalExprList_cons, htne',
        MIR.lowerTotalExprList_nil]; rfl
    · intro ρ π henv hlen hπ hF
      obtain ⟨id, vd, hid, hvd, hcase⟩ := heval ρ henv hlen hF.1
      rcases hcase with herr | ⟨rfl, ds, rfl, hreach⟩ | ⟨rfl, ps, rfl, hreach⟩
      · exact obsRefines_of_reaches (reaches_trans (reaches_of_steps 1 rfl) (herr π [tne]))
          (reaches_trans (reaches_of_steps 1 rfl) (herr π [tne'])) (obsRefines_refl _)
      · cases ds with
        | nil =>
          have h1 : steps 1 (.ret (.caseScrutinee [tne] ρ :: π) (.VCon (.dataList []))) = .error := by
            simp [steps, step, Const.dataList, constToTagAndFields]
          have h2 : steps 1 (.ret (.caseScrutinee [tne'] ρ :: π) (.VCon (.dataList []))) = .error := by
            simp [steps, step, Const.dataList, constToTagAndFields]
          exact obsRefines_of_reaches
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne]) ⟨1, h1⟩))
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne']) ⟨1, h2⟩))
            (obsRefines_refl _)
        | cons d0 ds' =>
          have h1 : steps 1 (.ret (.caseScrutinee [tne] ρ :: π) (.VCon (.dataList (d0 :: ds')))) =
              .compute ([.applyArg (.VCon (.Data d0)), .applyArg (.VCon (.dataList ds'))] ++ π) ρ tne := by
            simp [steps, step, Const.dataList, constToTagAndFields]
          have h2 : steps 1 (.ret (.caseScrutinee [tne'] ρ :: π) (.VCon (.dataList (d0 :: ds')))) =
              .compute ([.applyArg (.VCon (.Data d0)), .applyArg (.VCon (.dataList ds'))] ++ π) ρ tne' := by
            simp [steps, step, Const.dataList, constToTagAndFields]
          have hF' : CPRFacts Γ C ((d, false, some true) :: D) env ρ :=
            ⟨hF.1, hF.2.1, hF.2.2.add ⟨id, hid, d0 :: ds', hvd, fun _ => by simp, fun h => by cases h⟩⟩
          exact obsRefines_of_reaches
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne]) ⟨1, h1⟩))
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne']) ⟨1, h2⟩))
            (hrne ρ _ henv hlen (.cons (.applyArg (.vcon _)) (.cons (.applyArg (.vcon _)) hπ)) hF')
      · cases ps with
        | nil =>
          have h1 : steps 1 (.ret (.caseScrutinee [tne] ρ :: π) (.VCon (.pairDataList []))) = .error := by
            simp [steps, step, Const.pairDataList, constToTagAndFields]
          have h2 : steps 1 (.ret (.caseScrutinee [tne'] ρ :: π) (.VCon (.pairDataList []))) = .error := by
            simp [steps, step, Const.pairDataList, constToTagAndFields]
          exact obsRefines_of_reaches
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne]) ⟨1, h1⟩))
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne']) ⟨1, h2⟩))
            (obsRefines_refl _)
        | cons p0 ps' =>
          have h1 : steps 1 (.ret (.caseScrutinee [tne] ρ :: π) (.VCon (.pairDataList (p0 :: ps')))) =
              .compute ([.applyArg (.VCon (Const.pairData p0)), .applyArg (.VCon (.pairDataList ps'))] ++ π) ρ tne := by
            simp [steps, step, Const.pairDataList, constToTagAndFields]
          have h2 : steps 1 (.ret (.caseScrutinee [tne'] ρ :: π) (.VCon (.pairDataList (p0 :: ps')))) =
              .compute ([.applyArg (.VCon (Const.pairData p0)), .applyArg (.VCon (.pairDataList ps'))] ++ π) ρ tne' := by
            simp [steps, step, Const.pairDataList, constToTagAndFields]
          have hF' : CPRFacts Γ C ((d, true, some true) :: D) env ρ :=
            ⟨hF.1, hF.2.1, hF.2.2.add ⟨id, hid, p0 :: ps', hvd, fun _ => by simp, fun h => by cases h⟩⟩
          exact obsRefines_of_reaches
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne]) ⟨1, h1⟩))
            (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne']) ⟨1, h2⟩))
            (hrne ρ _ henv hlen (.cons (.applyArg (.vcon _)) (.cons (.applyArg (.vcon _)) hπ)) hF')

theorem case_dataList_outer2_cprRel {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId × Option VarId)}
    {D : List (VarId × Bool × Option Bool)}
    {scrut nonEmpty nonEmpty' empty empty' : Expr} {d : VarId} {isMap : Bool}
    (hm : matchDataListScrutinee Γ scrut = some (d, isMap))
    (hne : CPRRel Γ C ((d, isMap, some true) :: D) nonEmpty nonEmpty')
    (hem : CPRRel Γ C ((d, isMap, some false) :: D) empty empty') :
    CPRRel Γ C D (.Case scrut [nonEmpty, empty]) (.Case scrut [nonEmpty', empty']) := by
  intro env t hd hfresh hk hsc hC hD hlow
  simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨_, hfne, hfem⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases htn : lowerTotalExpr env nonEmpty with
  | none => rw [htn] at htalts; cases htalts
  | some tne =>
    rw [htn, MIR.lowerTotalExprList_cons] at htalts
    cases htem : lowerTotalExpr env empty with
    | none => rw [htem] at htalts; cases htalts
    | some tem =>
      rw [htem, MIR.lowerTotalExprList_nil] at htalts; cases htalts
      obtain ⟨hd_bound, heval⟩ := eval_dataList_scrut hm hd hsc htscrut
      obtain ⟨tne', htne', hrne⟩ := hne env tne hd hfne hk hsc hC (hD.add hd_bound) htn
      obtain ⟨tem', htem', hrem⟩ := hem env tem hd hfem hk hsc hC (hD.add hd_bound) htem
      refine ⟨.Case tscrut [tne', tem'], ?_, ?_⟩
      · rw [MIR.lowerTotalExpr_case_of_list, htscrut, MIR.lowerTotalExprList_cons, htne',
          MIR.lowerTotalExprList_cons, htem', MIR.lowerTotalExprList_nil]; rfl
      · intro ρ π henv hlen hπ hF
        obtain ⟨id, vd, hid, hvd, hcase⟩ := heval ρ henv hlen hF.1
        rcases hcase with herr | ⟨rfl, ds, rfl, hreach⟩ | ⟨rfl, ps, rfl, hreach⟩
        · exact obsRefines_of_reaches (reaches_trans (reaches_of_steps 1 rfl) (herr π [tne, tem]))
            (reaches_trans (reaches_of_steps 1 rfl) (herr π [tne', tem'])) (obsRefines_refl _)
        · cases ds with
          | nil =>
            have h1 : steps 1 (.ret (.caseScrutinee [tne, tem] ρ :: π) (.VCon (.dataList []))) =
                .compute π ρ tem := by
              simp [steps, step, Const.dataList, constToTagAndFields]
            have h2 : steps 1 (.ret (.caseScrutinee [tne', tem'] ρ :: π) (.VCon (.dataList []))) =
                .compute π ρ tem' := by
              simp [steps, step, Const.dataList, constToTagAndFields]
            have hF' : CPRFacts Γ C ((d, false, some false) :: D) env ρ :=
              ⟨hF.1, hF.2.1, hF.2.2.add ⟨id, hid, [], hvd, fun h => by simp at h, fun _ => rfl⟩⟩
            exact obsRefines_of_reaches
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne, tem]) ⟨1, h1⟩))
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne', tem']) ⟨1, h2⟩))
              (hrem ρ π henv hlen hπ hF')
          | cons d0 ds' =>
            have h1 : steps 1 (.ret (.caseScrutinee [tne, tem] ρ :: π) (.VCon (.dataList (d0 :: ds')))) =
                .compute ([.applyArg (.VCon (.Data d0)), .applyArg (.VCon (.dataList ds'))] ++ π) ρ tne := by
              simp [steps, step, Const.dataList, constToTagAndFields]
            have h2 : steps 1 (.ret (.caseScrutinee [tne', tem'] ρ :: π) (.VCon (.dataList (d0 :: ds')))) =
                .compute ([.applyArg (.VCon (.Data d0)), .applyArg (.VCon (.dataList ds'))] ++ π) ρ tne' := by
              simp [steps, step, Const.dataList, constToTagAndFields]
            have hF' : CPRFacts Γ C ((d, false, some true) :: D) env ρ :=
              ⟨hF.1, hF.2.1, hF.2.2.add ⟨id, hid, d0 :: ds', hvd, fun _ => by simp, fun h => by cases h⟩⟩
            exact obsRefines_of_reaches
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne, tem]) ⟨1, h1⟩))
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne', tem']) ⟨1, h2⟩))
              (hrne ρ _ henv hlen (.cons (.applyArg (.vcon _)) (.cons (.applyArg (.vcon _)) hπ)) hF')
        · cases ps with
          | nil =>
            have h1 : steps 1 (.ret (.caseScrutinee [tne, tem] ρ :: π) (.VCon (.pairDataList []))) =
                .compute π ρ tem := by
              simp [steps, step, Const.pairDataList, constToTagAndFields]
            have h2 : steps 1 (.ret (.caseScrutinee [tne', tem'] ρ :: π) (.VCon (.pairDataList []))) =
                .compute π ρ tem' := by
              simp [steps, step, Const.pairDataList, constToTagAndFields]
            have hF' : CPRFacts Γ C ((d, true, some false) :: D) env ρ :=
              ⟨hF.1, hF.2.1, hF.2.2.add ⟨id, hid, [], hvd, fun h => by simp at h, fun _ => rfl⟩⟩
            exact obsRefines_of_reaches
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne, tem]) ⟨1, h1⟩))
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne', tem']) ⟨1, h2⟩))
              (hrem ρ π henv hlen hπ hF')
          | cons p0 ps' =>
            have h1 : steps 1 (.ret (.caseScrutinee [tne, tem] ρ :: π) (.VCon (.pairDataList (p0 :: ps')))) =
                .compute ([.applyArg (.VCon (Const.pairData p0)), .applyArg (.VCon (.pairDataList ps'))] ++ π) ρ tne := by
              simp [steps, step, Const.pairDataList, constToTagAndFields]
            have h2 : steps 1 (.ret (.caseScrutinee [tne', tem'] ρ :: π) (.VCon (.pairDataList (p0 :: ps')))) =
                .compute ([.applyArg (.VCon (Const.pairData p0)), .applyArg (.VCon (.pairDataList ps'))] ++ π) ρ tne' := by
              simp [steps, step, Const.pairDataList, constToTagAndFields]
            have hF' : CPRFacts Γ C ((d, true, some true) :: D) env ρ :=
              ⟨hF.1, hF.2.1, hF.2.2.add ⟨id, hid, p0 :: ps', hvd, fun _ => by simp, fun h => by cases h⟩⟩
            exact obsRefines_of_reaches
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne, tem]) ⟨1, h1⟩))
              (reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (hreach π [tne', tem']) ⟨1, h2⟩))
              (hrne ρ _ henv hlen (.cons (.applyArg (.vcon _)) (.cons (.applyArg (.vcon _)) hπ)) hF')

/-! ## Walk Soundness and Top-Level `reuseConstrPairs_refines` -/

theorem listRel_cpr_refl (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId × Option VarId))
    (D : List (VarId × Bool × Option Bool)) :
    ∀ (as : List Expr), ListRel (CPRRel Γ C D) as as
  | [] => trivial
  | a :: as => ⟨CPRRel.refl Γ C D a, listRel_cpr_refl Γ C D as⟩

set_option linter.unusedVariables false in
mutual
  theorem walk_cprRel :
      ∀ (e : Expr) (Γ : List (VarId × Expr))
        (cf : List (VarId × VarId × VarId × Option VarId))
        (dlf : List (VarId × Bool × Option Bool)),
        CPRRel Γ cf dlf e (walk Γ cf dlf e)
    | .Var _, _, _, _ => by rw [walk.eq_def]; exact CPRRel.refl _ _ _ _
    | .Lit _, _, _, _ => by rw [walk.eq_def]; exact CPRRel.refl _ _ _ _
    | .Builtin _, _, _, _ => by rw [walk.eq_def]; exact CPRRel.refl _ _ _ _
    | .Error, _, _, _ => by rw [walk.eq_def]; exact CPRRel.refl _ _ _ _
    | .Lam x b, Γ, cf, dlf => by
      rw [walk.eq_def]
      exact CPRRel.lam_drop (walk_cprRel b _ _ _)
    | .Fix f b, Γ, cf, dlf => by
      rw [walk.eq_def]
      cases b with
      | Lam x inner =>
        dsimp only
        rw [walk.eq_def]
        dsimp only
        exact CPRRel.fix_lam_drop (walk_cprRel inner _ _ _)
      | _ =>
        intro env t _ _ _ _ _ _ hlow
        rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ, cf, dlf => by
      rw [walk.eq_def]; dsimp only
      have hf := walk_cprRel f Γ cf dlf
      split
      · rename_i e' heq
        split at heq
        · rename_i hnull
          have hnull' := eq_force_builtin_of_beq hnull
          split at heq
          · rename_i unFn d
            split at heq
            · rename_i isMap isMap' ne hun hlook
              split at heq
              · rename_i hism
                simp only [beq_iff_eq] at hism
                subst hism
                cases heq
                refine (CPRRel.app hf (CPRRel.refl Γ cf dlf (.App unFn (.Var d)))).trans
                  (nullList_unListOrMap_cprRel hnull' hun hlook) ?_
                intro env hfr
                simp only [freshIn, Bool.and_eq_true] at hfr ⊢
                exact ⟨walk_fresh f Γ cf dlf env hfr.1, hfr.2⟩
              · cases heq
            · cases heq
          · cases heq
        · cases heq
      · have ha := walk_cprRel a Γ cf dlf
        refine (CPRRel.app hf ha).trans (rewriteApp_cprRel Γ cf dlf _) ?_
        intro env hfr
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨walk_fresh f Γ cf dlf env hfr.1, walk_fresh a Γ cf dlf env hfr.2⟩
    | .Force b, Γ, cf, dlf => by
      rw [walk.eq_def]
      refine (walk_cprRel b Γ cf dlf).force.trans (rewriteForce_cprRel Γ cf dlf _) ?_
      intro env hfr
      simp only [freshIn] at hfr ⊢
      exact walk_fresh b Γ cf dlf env hfr
    | .Delay b, Γ, cf, dlf => by
      rw [walk.eq_def]
      exact (walk_cprRel b Γ cf dlf).delay
    | .Constr tag fields, Γ, cf, dlf => by
      rw [walk.eq_def]; dsimp only
      have hmap : (fields.attach.map fun ⟨c, _⟩ => walk Γ cf dlf c) =
          fields.map (walk Γ cf dlf) :=
        attach_map_eq (walk Γ cf dlf) fields _ (fun _ _ => rfl)
      rw [hmap]
      have hrel : ListRel (CPRRel Γ cf dlf) fields (fields.map (walk Γ cf dlf)) := by
        suffices ∀ (fs : List Expr), (∀ c ∈ fs, exprSize c < exprSize (.Constr tag fields)) →
            ListRel (CPRRel Γ cf dlf) fs (fs.map (walk Γ cf dlf)) by
          exact this fields (fun c hc => by have := exprSize_lt_of_mem hc; simp only [exprSize]; omega)
        intro fs hsz
        induction fs with
        | nil => trivial
        | cons c cs ih =>
          have _hlt := hsz c (.head _)
          exact ⟨walk_cprRel c Γ cf dlf, ih (fun d hd => hsz d (.tail _ hd))⟩
      exact CPRRel.constr hrel
    | .Let bindings body, Γ, cf, dlf => by
      rw [walk.eq_def]
      exact walkBindings_cprRel body (fun Γ' cf' dlf' => walk_cprRel body Γ' cf' dlf')
        bindings Γ cf dlf
    | .Case scrut alts, Γ, cf, dlf => by
      rw [walk.eq_def]; dsimp only
      have hs := walk_cprRel scrut Γ cf dlf
      have hcase_sc : CPRRel Γ cf dlf (.Case scrut alts) (.Case (walk Γ cf dlf scrut) alts) :=
        CPRRel.case hs (listRel_cpr_refl Γ cf dlf alts)
      have hfr_sc : ∀ env, freshIn env (.Case scrut alts) = true →
          freshIn env (.Case (walk Γ cf dlf scrut) alts) = true := by
        intro env hfr
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨walk_fresh scrut Γ cf dlf env hfr.1, hfr.2⟩
      cases alts with
      | nil =>
        exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _) (walkList_cprRel Γ cf dlf [] (fun _ h => by cases h))) hfr_sc
      | cons a0 rest =>
        cases rest with
        | nil =>
          cases a0 with
          | Lam t2 body0 =>
            cases body0 with
            | Lam f2 inner =>
              dsimp only
              split
              · rename_i tag fields hpair
                split
                · exact hcase_sc.trans (case_constr_elim_cprRel hpair (walk_cprRel inner _ _ _)) hfr_sc
                · exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _)
                    (walkList_cprRel Γ cf dlf [.Lam t2 (.Lam f2 inner)] (fun a ha => by
                      rcases List.mem_cons.mp ha with rfl | ha
                      · exact walk_cprRel (.Lam t2 (.Lam f2 inner)) Γ cf dlf
                      · cases ha))) hfr_sc
              · split
                · rename_i d p? hm
                  split
                  · rename_i hne
                    exact hcase_sc.trans (case_constr_outer_cprRel hm hne (walk_cprRel inner _ _ _)) hfr_sc
                  · exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _)
                      (walkList_cprRel Γ cf dlf [.Lam t2 (.Lam f2 inner)] (fun a ha => by
                        rcases List.mem_cons.mp ha with rfl | ha
                        · exact walk_cprRel (.Lam t2 (.Lam f2 inner)) Γ cf dlf
                        · cases ha))) hfr_sc
                · split
                  · rename_i d isMap hm
                    exact hcase_sc.trans (case_dataList_outer1_cprRel hm
                      (walk_cprRel (.Lam t2 (.Lam f2 inner)) Γ cf ((d, isMap, some true) :: dlf))) hfr_sc
                  · exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _)
                      (walkList_cprRel Γ cf dlf [.Lam t2 (.Lam f2 inner)] (fun a ha => by
                        rcases List.mem_cons.mp ha with rfl | ha
                        · exact walk_cprRel (.Lam t2 (.Lam f2 inner)) Γ cf dlf
                        · cases ha))) hfr_sc
            | _ =>
              dsimp only
              split
              · rename_i d isMap hm
                exact hcase_sc.trans (case_dataList_outer1_cprRel hm
                  (walk_cprRel (.Lam t2 _) Γ cf ((d, isMap, some true) :: dlf))) hfr_sc
              · exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _)
                  (walkList_cprRel Γ cf dlf [.Lam t2 _] (fun a ha => by
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact walk_cprRel (.Lam t2 _) Γ cf dlf
                    · cases ha))) hfr_sc
          | _ =>
            dsimp only
            split
            · rename_i d isMap hm
              exact hcase_sc.trans (case_dataList_outer1_cprRel hm
                (walk_cprRel _ Γ cf ((d, isMap, some true) :: dlf))) hfr_sc
            · exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _)
                (walkList_cprRel Γ cf dlf [_] (fun a ha => by
                  rcases List.mem_cons.mp ha with rfl | ha
                  · exact walk_cprRel _ Γ cf dlf
                  · cases ha))) hfr_sc
        | cons a1 rest2 =>
          cases rest2 with
          | nil =>
            split
            · rename_i hm; cases hm
            · rename_i hm; cases hm
            · rename_i nonEmpty empty heq
              cases heq
              split
              · rename_i d isMap hm
                exact hcase_sc.trans (case_dataList_outer2_cprRel hm
                  (walk_cprRel a0 Γ cf ((d, isMap, some true) :: dlf))
                  (walk_cprRel a1 Γ cf ((d, isMap, some false) :: dlf))) hfr_sc
              · exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _)
                  (walkList_cprRel Γ cf dlf [a0, a1] (fun a ha => by
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact walk_cprRel _ Γ cf dlf
                    · rcases List.mem_cons.mp ha with rfl | ha
                      · exact walk_cprRel _ Γ cf dlf
                      · cases ha))) hfr_sc
            · rename_i _ _ hn; exact False.elim (hn a0 a1 rfl)
          | cons a2 rest3 =>
            split
            · rename_i hm; cases hm
            · rename_i hm; cases hm
            · rename_i hm; cases hm
            · exact hcase_sc.trans (CPRRel.case (CPRRel.refl _ _ _ _)
                (walkList_cprRel Γ cf dlf (a0 :: a1 :: a2 :: rest3) (fun a ha => by
                  have _hlt := exprSize_lt_of_mem ha
                  exact walk_cprRel a Γ cf dlf))) hfr_sc
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos b; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  theorem walkList_cprRel (Γ : List (VarId × Expr))
      (cf : List (VarId × VarId × VarId × Option VarId))
      (dlf : List (VarId × Bool × Option Bool)) :
      ∀ (alts : List Expr), (∀ alt ∈ alts, CPRRel Γ cf dlf alt (walk Γ cf dlf alt)) →
        ListRel (CPRRel Γ cf dlf) alts (walkList Γ cf dlf alts)
    | [], _ => by rw [walkList]; trivial
    | alt :: rest, h => by
      rw [walkList]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      exact ⟨h alt (.head _), walkList_cprRel Γ cf dlf rest (fun a ha => h a (.tail _ ha))⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by exact Prod.Lex.left _ _ hrest

  theorem walkBindings_cprRel (body : Expr)
      (hb : ∀ Γ' cf' dlf', CPRRel Γ' cf' dlf' body (walk Γ' cf' dlf' body)) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (cf : List (VarId × VarId × VarId × Option VarId))
        (dlf : List (VarId × Bool × Option Bool)),
        CPRRel Γ cf dlf (.Let bindings body)
          (if (walkBindings Γ cf dlf bindings).1.isEmpty then
            walk (walkBindings Γ cf dlf bindings).2.1
              (walkBindings Γ cf dlf bindings).2.2.1
              (walkBindings Γ cf dlf bindings).2.2.2 body
           else
            .Let (walkBindings Γ cf dlf bindings).1
              (walk (walkBindings Γ cf dlf bindings).2.1
                (walkBindings Γ cf dlf bindings).2.2.1
                (walkBindings Γ cf dlf bindings).2.2.2 body))
    | [], Γ, cf, dlf => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact (hb Γ cf dlf).congr_left (fun env => lowerTotalExpr_let_nil env body)
        (fun avoid => freshIn_let_nil avoid body)
    | (x, r, er) :: rest, Γ, cf, dlf => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hr := walk_cprRel r Γ cf dlf
      have ih := walkBindings_cprRel body hb rest
        ((x, walk Γ cf dlf r) :: dropEnvFact x Γ)
        (dropConstrFacts x cf) (dropDataListFacts x dlf)
      have hbody : CPRRel ((x, walk Γ cf dlf r) :: dropEnvFact x Γ)
          (dropConstrFacts x cf) (dropDataListFacts x dlf)
          (.Let rest body)
          (.Let (walkBindings ((x, walk Γ cf dlf r) :: dropEnvFact x Γ)
              (dropConstrFacts x cf) (dropDataListFacts x dlf) rest).1
            (walk (walkBindings ((x, walk Γ cf dlf r) :: dropEnvFact x Γ)
                (dropConstrFacts x cf) (dropDataListFacts x dlf) rest).2.1
              (walkBindings ((x, walk Γ cf dlf r) :: dropEnvFact x Γ)
                (dropConstrFacts x cf) (dropDataListFacts x dlf) rest).2.2.1
              (walkBindings ((x, walk Γ cf dlf r) :: dropEnvFact x Γ)
                (dropConstrFacts x cf) (dropDataListFacts x dlf) rest).2.2.2 body)) := by
        split at ih
        · rename_i hempty
          simp only [List.isEmpty_iff] at hempty
          rw [hempty]
          exact ih.congr_right (fun env => lowerTotalExpr_let_nil env _)
        · exact ih
      exact (CPRRel.let_single_drop hr (fun env h => walk_fresh r Γ cf dlf env h) hbody).congr_left
        (fun env => lowerTotalExpr_let_cons env _ _ _)
        (fun avoid => freshIn_let_cons avoid _ _ _) |>.congr_right
        (fun env => lowerTotalExpr_let_cons env _ _ _)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

open Moist.Verified.MIR in
/-- Pass 32 (`reuseConstrPairs`) refines its input under every semantics variant (`C` and `E`). -/
theorem reuseConstrPairs_refines (e : Expr) : MIRCtxRefines e (reuseConstrPairs e) := by
  unfold reuseConstrPairs
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun _ _ => trivial)
      (fun _ _ => trivial)
      (CPRRel.to_factRel (walk_cprRel _ [] [] []))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ConstrPairReuse

