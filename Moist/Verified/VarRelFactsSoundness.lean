import Lean
import Moist.MIR.Optimize.Advanced.VarRelFacts
import Moist.Verified.BranchBoundsSoundness

section
variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Variable-vs-Variable Relational Fact Propagation (`simplifyVarRelFacts`)

Proves `Moist.Verified.VarRelFacts.simplifyVarRelFacts_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyVarRelFacts e)`
for every semantics variant (`C` and `E`), with zero `sorry`, zero `partial def`,
and zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts.VarRelFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.VarRelFacts
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString)
open Moist.MIR.Advanced.BranchBounds (boundedIntVal)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.BranchBounds
  (byteArray_beq_iff_eq data_beq_iff_eq eval_binary_builtin_app
   var_lookup_of_boundedIntVal var_lookup_of_boundedByteString)
open Moist.Verified.ShapeFacts.ByteListAlgebra (cByteStringOk_of_size_le)
open Moist.Verified.ConstrPairReuse
  (varId_beq_false_symm envLookupT_extend_neq isNone_of_cons_isNone
   KeysBound.cons_env dropEnvFact_bound)

/-! ## ByteString Order Properties (`bsLt` / `bsLe`) -/

section BSOrderPrivate

open Lean Meta Elab Tactic in
local elab "delta_suffix " suf:str : tactic => do
  let sufStr := suf.getString
  liftMetaTactic fun mvarId => do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgt' ← Core.transform tgt fun e => do
      if let .const n _ := e.getAppFn then
        if n.toString.endsWith sufStr then
          if let some e' ← unfoldDefinition? e then
            return .visit e'
      return .continue
    let mvarId' ← mvarId.replaceTargetDefEq tgt'
    return [mvarId']

open Lean Meta Elab Tactic in
local elab "rw_private_eq_def " suf:str : tactic => do
  let sufStr := suf.getString ++ ".eq_def"
  let env ← getEnv
  let some eqDefName := env.constants.fold (init := none) fun acc n _ =>
    if acc.isNone && n.toString.endsWith sufStr then some n else acc
    | throwError "eq_def not found for {suf}"
  liftMetaTactic fun mvarId => do
    let tgt ← mvarId.getType
    let r ← mvarId.rewrite tgt (mkConst eqDefName)
    let mvarId' ← mvarId.replaceTargetEq r.eNew r.eqProof
    return [mvarId']

omit sv in
private theorem bsLt_go_self (fLt : Nat → Nat → ByteArray → ByteArray → Bool)
    (hfLt : ∀ i len a b, fLt i len a b =
      if i >= len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fLt (i + 1) len a b)
    (a : ByteArray) (len : Nat) :
    ∀ k i, len - i ≤ k → fLt i len a a = false := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [hfLt]; have hge : i ≥ len := by omega
    simp [hge]
  | succ k ih =>
    intro i hi
    rw [hfLt]
    by_cases hge : i ≥ len
    · simp [hge]
    · have hne : ¬(a.get! i < a.get! i) := UInt8.lt_irrefl _
      simp only [hge, ↓reduceIte, hne]
      exact ih (i + 1) (by omega)

omit sv in
private theorem bsLe_go_self (fLe : Nat → Nat → ByteArray → ByteArray → Bool)
    (hfLe : ∀ i len a b, fLe i len a b =
      if i >= len then decide (a.size ≤ b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fLe (i + 1) len a b)
    (a : ByteArray) (len : Nat) :
    ∀ k i, len - i ≤ k → fLe i len a a = true := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [hfLe]; have hge : i ≥ len := by omega
    simp [hge]
  | succ k ih =>
    intro i hi
    rw [hfLe]
    by_cases hge : i ≥ len
    · simp [hge]
    · have hne : ¬(a.get! i < a.get! i) := UInt8.lt_irrefl _
      simp only [hge, ↓reduceIte, hne]
      exact ih (i + 1) (by omega)

omit sv in
private theorem bsLt_go_implies_bsLe_go
    (fLt fLe : Nat → Nat → ByteArray → ByteArray → Bool)
    (hfLt : ∀ i len a b, fLt i len a b =
      if i >= len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fLt (i + 1) len a b)
    (hfLe : ∀ i len a b, fLe i len a b =
      if i >= len then decide (a.size ≤ b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fLe (i + 1) len a b)
    (a b : ByteArray) (len : Nat) :
    ∀ k i, len - i ≤ k → fLt i len a b = true → fLe i len a b = true := by
  intro k
  induction k with
  | zero =>
    intro i hi hlt
    rw [hfLt] at hlt; rw [hfLe]
    have hge : i ≥ len := by omega
    simp only [hge, ↓reduceIte, decide_eq_true_eq] at hlt ⊢
    omega
  | succ k ih =>
    intro i hi hlt
    rw [hfLt] at hlt; rw [hfLe]
    by_cases hge : i ≥ len
    · simp only [hge, ↓reduceIte, decide_eq_true_eq] at hlt ⊢
      omega
    · simp only [hge, ↓reduceIte] at hlt ⊢
      split at hlt
      · rename_i h1; simp [h1]
      · split at hlt
        · cases hlt
        · rename_i h1 h2; simp [h1, h2]; exact ih (i + 1) (by omega) hlt

omit sv in
private theorem not_bsLt_go_eq_bsLe_go
    (fLt fLe : Nat → Nat → ByteArray → ByteArray → Bool)
    (hfLt : ∀ i len a b, fLt i len a b =
      if i >= len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fLt (i + 1) len a b)
    (hfLe : ∀ i len a b, fLe i len a b =
      if i >= len then decide (a.size ≤ b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fLe (i + 1) len a b)
    (a b : ByteArray) (len : Nat) :
    ∀ k i, len - i ≤ k → !(fLt i len a b) = fLe i len b a := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [hfLt, hfLe]; have hge : i ≥ len := by omega
    simp only [hge, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
    cases hle : decide (b.size ≤ a.size) <;> simp_all
  | succ k ih =>
    intro i hi
    rw [hfLt, hfLe]
    by_cases hge : i ≥ len
    · simp only [hge, ↓reduceIte]
      by_cases hsz : a.size < b.size
      · have hnsz : ¬(b.size ≤ a.size) := by omega
        simp [hsz, hnsz]
      · have hsz' : b.size ≤ a.size := by omega
        simp [hsz, hsz']
    · simp only [hge, ↓reduceIte]
      by_cases h1 : a.get! i < b.get! i
      · have hgt : b.get! i > a.get! i := h1
        have hnotlt : ¬(b.get! i < a.get! i) := UInt8.lt_asymm h1
        rw [if_pos h1, if_neg hnotlt, if_pos hgt]; rfl
      · by_cases h2 : b.get! i < a.get! i
        · have hgt' : a.get! i > b.get! i := h2
          rw [if_neg h1, if_pos hgt', if_pos h2]; rfl
        · have hnotlt' : ¬(b.get! i < a.get! i) := h2
          have hnotgt' : ¬(a.get! i > b.get! i) := h2
          have hnotgt2 : ¬(b.get! i > a.get! i) := h1
          rw [if_neg h1, if_neg hnotgt', if_neg hnotlt', if_neg hnotgt2]
          exact ih (i + 1) (by omega)

theorem evalBuiltinConst_ltBS_self (a : ByteArray) (ha : cByteStringOk sv a = true) :
    evalBuiltinConst .LessThanByteString [.ByteString a, .ByteString a] = some (.Bool false) := by
  dsimp [evalBuiltinConst]
  rw [ha]; simp only [Bool.and_self, ↓reduceIte, Option.some.injEq, Const.Bool.injEq]
  delta_suffix "bsLt"
  exact bsLt_go_self _ (fun i len x y => by rw_private_eq_def "bsLt.go"; rfl) a _ _ 0 (Nat.le_refl _)

theorem evalBuiltinConst_leBS_self (a : ByteArray) (ha : cByteStringOk sv a = true) :
    evalBuiltinConst .LessThanEqualsByteString [.ByteString a, .ByteString a] = some (.Bool true) := by
  dsimp [evalBuiltinConst]
  rw [ha]; simp only [Bool.and_self, ↓reduceIte, Option.some.injEq, Const.Bool.injEq]
  delta_suffix "bsLe"
  exact bsLe_go_self _ (fun i len x y => by rw_private_eq_def "bsLe.go"; rfl) a _ _ 0 (Nat.le_refl _)

theorem evalBuiltinConst_ltBS_implies_leBS {a b : ByteArray}
    (h : evalBuiltinConst .LessThanByteString [.ByteString b, .ByteString a] = some (.Bool true)) :
    evalBuiltinConst .LessThanEqualsByteString [.ByteString b, .ByteString a] = some (.Bool true) := by
  dsimp [evalBuiltinConst] at h ⊢
  split at h
  · rename_i hok
    rw [if_pos hok]
    simp only [Option.some.injEq, Const.Bool.injEq] at h ⊢
    revert h
    delta_suffix "bsLt"
    delta_suffix "bsLe"
    dsimp only
    intro h
    exact bsLt_go_implies_bsLe_go _ _
      (fun i len x y => by rw_private_eq_def "bsLt.go"; rfl)
      (fun i len x y => by rw_private_eq_def "bsLe.go"; rfl)
      _ _ _ _ 0 (Nat.le_refl _) h
  · cases h

theorem evalBuiltinConst_ltBS_eq_not_leBS {a b : ByteArray}
    (ha : cByteStringOk sv a = true) (hb : cByteStringOk sv b = true) {res : Bool} :
    evalBuiltinConst .LessThanByteString [.ByteString b, .ByteString a] = some (.Bool res) ↔
    evalBuiltinConst .LessThanEqualsByteString [.ByteString a, .ByteString b] = some (.Bool (!res)) := by
  dsimp [evalBuiltinConst]
  rw [ha, hb]
  simp only [Bool.and_self, ↓reduceIte, Option.some.injEq, Const.Bool.injEq]
  delta_suffix "bsLt"; delta_suffix "bsLe"; dsimp only
  have hswap : ∀ {x y : Bool}, (!decide (x = y)) = true → (x = res ↔ y = !res) := by
    intro x y h; cases x <;> cases y <;> cases res <;> simp_all
  rw [Nat.min_comm b.size a.size]
  refine hswap ?_
  exact not_bsLt_go_eq_bsLe_go _ _
    (fun i len x y => by rw_private_eq_def "bsLt.go"; rfl)
    (fun i len x y => by rw_private_eq_def "bsLe.go"; rfl)
    a b _ _ 0 (Nat.le_refl _)

end BSOrderPrivate

theorem evalBuiltinConst_ltBS_ne {a b : ByteArray}
    (h : evalBuiltinConst .LessThanByteString [.ByteString b, .ByteString a] = some (.Bool true)) :
    a ≠ b := by
  intro heq; subst heq
  have hok : cByteStringOk sv a = true := by
    dsimp [evalBuiltinConst] at h
    split at h
    · rename_i hcond; simpa using hcond
    · cases h
  rw [evalBuiltinConst_ltBS_self a hok] at h; cases h

theorem evalBuiltinConst_ltBS_flip_false {a b : ByteArray}
    (h : evalBuiltinConst .LessThanByteString [.ByteString b, .ByteString a] = some (.Bool true)) :
    evalBuiltinConst .LessThanByteString [.ByteString a, .ByteString b] = some (.Bool false) := by
  have hok : cByteStringOk sv a = true ∧ cByteStringOk sv b = true := by
    dsimp [evalBuiltinConst] at h
    split at h
    · rename_i hcond
      simpa [Bool.and_eq_true] using hcond
    · cases h
  have hle_false : evalBuiltinConst .LessThanEqualsByteString [.ByteString a, .ByteString b] =
      some (.Bool false) := (evalBuiltinConst_ltBS_eq_not_leBS hok.1 hok.2).mp h
  cases hres : evalBuiltinConst .LessThanByteString [.ByteString a, .ByteString b] with
  | none =>
    dsimp [evalBuiltinConst] at hres; rw [hok.2, hok.1] at hres; simp at hres
  | some c =>
    cases c with
    | Bool bv =>
      cases bv
      · rfl
      · have htrue := evalBuiltinConst_ltBS_implies_leBS hres
        rw [hle_false] at htrue; cases htrue
    | _ => dsimp [evalBuiltinConst] at hres; rw [hok.2, hok.1] at hres; cases hres

/-! ## Relational Fact Environments (`RelFactHolds`, `RelFactsHold`, `VRFFacts`) -/

def RelFactHolds (f : RelFact) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ il ir : Nat,
    envLookupT env f.lhs = some il ∧
    envLookupT env f.rhs = some ir ∧
    match f.kind with
    | .intEq => ∃ nl nr : Int,
        ρ.lookup (il + 1) = some (.VCon (.Integer nl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.Integer nr)) ∧
        nl = nr
    | .intNeq => ∃ nl nr : Int,
        ρ.lookup (il + 1) = some (.VCon (.Integer nl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.Integer nr)) ∧
        nl ≠ nr
    | .intLt => ∃ nl nr : Int,
        ρ.lookup (il + 1) = some (.VCon (.Integer nl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.Integer nr)) ∧
        cIntegerOk sv nl = true ∧ cIntegerOk sv nr = true ∧ nl < nr
    | .intLe => ∃ nl nr : Int,
        ρ.lookup (il + 1) = some (.VCon (.Integer nl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.Integer nr)) ∧
        cIntegerOk sv nl = true ∧ cIntegerOk sv nr = true ∧ nl ≤ nr
    | .bsEq => ∃ bl br : ByteArray,
        ρ.lookup (il + 1) = some (.VCon (.ByteString bl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.ByteString br)) ∧
        cByteStringOk sv bl = true ∧ cByteStringOk sv br = true ∧ bl = br
    | .bsNeq => ∃ bl br : ByteArray,
        ρ.lookup (il + 1) = some (.VCon (.ByteString bl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.ByteString br)) ∧
        cByteStringOk sv bl = true ∧ cByteStringOk sv br = true ∧ bl ≠ br
    | .bsLt => ∃ bl br : ByteArray,
        ρ.lookup (il + 1) = some (.VCon (.ByteString bl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.ByteString br)) ∧
        cByteStringOk sv bl = true ∧ cByteStringOk sv br = true ∧
        evalBuiltinConst .LessThanByteString [.ByteString br, .ByteString bl] = some (.Bool true)
    | .bsLe => ∃ bl br : ByteArray,
        ρ.lookup (il + 1) = some (.VCon (.ByteString bl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.ByteString br)) ∧
        cByteStringOk sv bl = true ∧ cByteStringOk sv br = true ∧
        evalBuiltinConst .LessThanEqualsByteString [.ByteString br, .ByteString bl] = some (.Bool true)
    | .strEq => ∃ sl sr : String,
        ρ.lookup (il + 1) = some (.VCon (.String sl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.String sr)) ∧
        sl = sr
    | .strNeq => ∃ sl sr : String,
        ρ.lookup (il + 1) = some (.VCon (.String sl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.String sr)) ∧
        sl ≠ sr
    | .dataEq => ∃ dl dr : Moist.Plutus.Data,
        ρ.lookup (il + 1) = some (.VCon (.Data dl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.Data dr)) ∧
        dl = dr
    | .dataNeq => ∃ dl dr : Moist.Plutus.Data,
        ρ.lookup (il + 1) = some (.VCon (.Data dl)) ∧
        ρ.lookup (ir + 1) = some (.VCon (.Data dr)) ∧
        dl ≠ dr

def RelFactsHold (rf : List RelFact) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ f ∈ rf, RelFactHolds f env ρ

def RelFactsBound (rf : List RelFact) (env : List VarId) : Prop :=
  ∀ f ∈ rf, (envLookupT env f.lhs).isSome = true ∧ (envLookupT env f.rhs).isSome = true

theorem RelFactsHold.bound {rf : List RelFact} {env : List VarId} {ρ : CekEnv}
    (h : RelFactsHold rf env ρ) : RelFactsBound rf env := by
  intro f hmem
  obtain ⟨il, ir, hil, hir, _⟩ := h f hmem
  simp [hil, hir]

omit sv in
theorem dropRelFacts_bound {rf : List RelFact} {env : List VarId} {y : VarId}
    (hrf : RelFactsBound rf env) (hy : (envLookupT env y).isNone = true) :
    dropRelFacts y rf = rf := by
  unfold dropRelFacts
  induction rf with
  | nil => rfl
  | cons f rest ih =>
    have ⟨hl, hr⟩ := hrf f (.head _)
    have hnl : (f.lhs == y) = false := envLookupT_extend_neq hl hy
    have hnr : (f.rhs == y) = false := envLookupT_extend_neq hr hy
    rw [List.filter_cons_of_pos (by simp [hnl, hnr]), ih (fun g hg => hrf g (.tail _ hg))]

theorem RelFactHolds.extend {f : RelFact} {env : List VarId} {ρ : CekEnv} {y : VarId}
    (h : RelFactHolds f env ρ) (hy : (envLookupT env y).isNone = true) (w : CekValue) :
    RelFactHolds f (y :: env) (ρ.extend w) := by
  obtain ⟨il, ir, hil, hir, hrest⟩ := h
  have hnel := envLookupT_extend_neq (by rw [hil]; rfl) hy
  have hner := envLookupT_extend_neq (by rw [hir]; rfl) hy
  refine ⟨il + 1, ir + 1, ?_, ?_, hrest⟩
  · rw [envLookupT_cons_neq y f.lhs env (varId_beq_false_symm hnel), hil]; rfl
  · rw [envLookupT_cons_neq y f.rhs env (varId_beq_false_symm hner), hir]; rfl

theorem RelFactsHold.extend {rf : List RelFact} {env : List VarId} {ρ : CekEnv} {y : VarId}
    (h : RelFactsHold rf env ρ) (hy : (envLookupT env y).isNone = true) (w : CekValue) :
    RelFactsHold rf (y :: env) (ρ.extend w) :=
  fun f hm => (h f hm).extend hy w

theorem RelFactsHold.add {rf : List RelFact} {env : List VarId} {ρ : CekEnv} {f : RelFact}
    (h : RelFactsHold rf env ρ) (hf : RelFactHolds f env ρ) : RelFactsHold (f :: rf) env ρ := by
  intro g hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hf
  · exact h g hmem

def VRFFacts (Γ : List (VarId × Expr)) (rf : List RelFact) (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold Produces Γ env ρ ∧ RelFactsHold rf env ρ

theorem VRFFacts.extend {Γ : List (VarId × Expr)} {rf : List RelFact}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (h : VRFFacts Γ rf env ρ)
    (hk : KeysBound Γ env) (hy : (envLookupT env y).isNone = true) (w : CekValue) :
    VRFFacts (dropEnvFact y Γ) (dropRelFacts y rf) (y :: env) (ρ.extend w) := by
  rw [dropEnvFact_bound hk hy, dropRelFacts_bound h.2.bound hy]
  exact ⟨FactsHold.extend w h.1 (find?_none_of_unbound hk hy), h.2.extend hy w⟩

/-! ## `VRFRel` and Congruence Combinators -/

def VRFRel (Γ : List (VarId × Expr)) (rf : List RelFact) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env →
    FactsScoped Γ env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (VRFFacts Γ rf env) t t'

theorem VRFRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr}
    (h : VRFRel Γ [] e e') : FactRel (fun _ => True) Produces Γ e e' := by
  intro env t _ hd hfr hk hsc hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hfr hk hsc hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, fun _ hm => by cases hm⟩⟩

theorem VRFRel.refl (Γ : List (VarId × Expr)) (rf : List RelFact) (e : Expr) :
    VRFRel Γ rf e e :=
  fun _ t _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem VRFRel.trans {Γ : List (VarId × Expr)} {rf : List RelFact} {e1 e2 e3 : Expr}
    (h1 : VRFRel Γ rf e1 e2) (h2 : VRFRel Γ rf e2 e3)
    (hfr : ∀ env, freshIn env e1 = true → freshIn env e2 = true) : VRFRel Γ rf e1 e3 := by
  intro env t hd hf hk hs hlow
  obtain ⟨t2, ht2, hr1⟩ := h1 env t hd hf hk hs hlow
  obtain ⟨t3, ht3, hr2⟩ := h2 env t2 hd (hfr env hf) hk hs ht2
  exact ⟨t3, ht3, hr1.trans hr2⟩

theorem VRFRel.lam_drop {Γ : List (VarId × Expr)} {rf : List RelFact} {x : VarId} {b b' : Expr}
    (h : VRFRel (dropEnvFact x Γ) (dropRelFacts x rf) b b') :
    VRFRel Γ rf (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hx, hfb⟩ := hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  have hnone : Γ.find? (fun e => e.1 == x) = none := find?_none_of_unbound hk hx
  have hΓ : dropEnvFact x Γ = Γ := dropEnvFact_bound hk hx
  have hk' : KeysBound (dropEnvFact x Γ) (x :: env) := by
    rw [hΓ]; exact hk.cons x
  have hsc' : FactsScoped (dropEnvFact x Γ) (x :: env) := by
    rw [hΓ]; exact hsc.extend hnone
  obtain ⟨tb', htb', hrb⟩ := h (x :: env) tb (hd.cons hx) hfb hk' hsc' htb
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  have cb := MIR.lowerTotalExpr_closedAt htb
  have cb' := MIR.lowerTotalExpr_closedAt htb'
  simp only [List.length_cons] at cb cb' hrb
  exact factRefines_lam 0 0 cb cb' (fun ρ v hF => hF.extend hk hx v) hrb

theorem VRFRel.fix_lam_drop {Γ : List (VarId × Expr)} {rf : List RelFact} {f x : VarId}
    {b b' : Expr} (h : VRFRel (dropEnvFact x (dropEnvFact f Γ))
      (dropRelFacts x (dropRelFacts f rf)) b b') :
    VRFRel Γ rf (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hlow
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
      have hsf : (s == f) = false := varId_beq_false_symm hfs
      simp only [hsf, Bool.false_eq_true, if_false]; simpa using hf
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
    have hΓ1 : dropEnvFact f Γ = Γ := by
      apply dropEnvFact_bound hk
      cases hf_eq : envLookupT env f <;> simp_all [Option.isNone_iff_eq_none]
    have hΓ2 : dropEnvFact x (dropEnvFact f Γ) = Γ := by
      rw [hΓ1]; apply dropEnvFact_bound hk
      rw [envLookupT_cons] at hx
      split at hx
      · simp at hx
      · simpa using hx
    have hf_env : (envLookupT env f).isNone = true := by simpa using hf
    have hx_env : (envLookupT env x).isNone = true := by
      rw [envLookupT_cons] at hx
      split at hx
      · simp at hx
      · simpa using hx
    have hnone_s := find?_none_of_unbound hk (by rw [hs_env]; rfl)
    have hk₁ : KeysBound Γ (s :: env) := hk.cons s
    have hsc₁ : FactsScoped Γ (s :: env) := hsc.extend hnone_s
    have hnone_f := find?_none_of_unbound hk₁ hf'
    have hk₂ : KeysBound Γ (f :: s :: env) := hk₁.cons f
    have hsc₂ : FactsScoped Γ (f :: s :: env) := hsc₁.extend hnone_f
    have hnone_x := find?_none_of_unbound hk₂ hx'
    have hk₃ : KeysBound (dropEnvFact x (dropEnvFact f Γ)) (x :: f :: s :: env) := by
      rw [hΓ2]; exact hk₂.cons x
    have hsc₃ : FactsScoped (dropEnvFact x (dropEnvFact f Γ)) (x :: f :: s :: env) := by
      rw [hΓ2]; exact hsc₂.extend hnone_x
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
    have hd₃ : EnvDistinct (x :: f :: s :: env) :=
      ((hd.cons (by rw [hs_env]; rfl)).cons hf').cons hx'
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hd₃ hfresh₃ hk₃ hsc₃ htb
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
      have hrf_f : dropRelFacts f rf = rf := dropRelFacts_bound hF.2.bound hf_env
      have hrf_x : dropRelFacts x rf = rf := dropRelFacts_bound hF.2.bound hx_env
      rw [hΓ2, hrf_f, hrf_x]
      exact ⟨FactsHold.extend v₃ (FactsHold.extend v₂ (FactsHold.extend v₁ hF.1 hnone_s) hnone_f) hnone_x,
        ((hF.2.extend (by rw [hs_env]; rfl) v₁).extend hf' v₂).extend hx' v₃⟩

theorem VRFRel.app {Γ : List (VarId × Expr)} {rf : List RelFact} {f f' a a' : Expr}
    (hf : VRFRel Γ rf f f') (ha : VRFRel Γ rf a a') : VRFRel Γ rf (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hsc htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hsc hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl,
    factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)⟩

theorem VRFRel.force {Γ : List (VarId × Expr)} {rf : List RelFact} {e e' : Expr}
    (he : VRFRel Γ rf e e') : VRFRel Γ rf (.Force e) (.Force e') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨te', hte', hr⟩ := he env te hd hfresh hk hsc hte
  exact ⟨.Force te', by rw [MIR.lowerTotalExpr_force, hte']; rfl, factRefines_force hr⟩

theorem VRFRel.delay {Γ : List (VarId × Expr)} {rf : List RelFact} {e e' : Expr}
    (he : VRFRel Γ rf e e') : VRFRel Γ rf (.Delay e) (.Delay e') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨te', hte', hr⟩ := he env te hd hfresh hk hsc hte
  exact ⟨.Delay te', by rw [MIR.lowerTotalExpr_delay, hte']; rfl,
    factRefines_delay (MIR.lowerTotalExpr_closedAt hte) (MIR.lowerTotalExpr_closedAt hte') hr⟩

private theorem stepList_vrfrel {Γ : List (VarId × Expr)} {rf : List RelFact} {env : List VarId}
    (hd : EnvDistinct env) (hk : KeysBound Γ env) (hsc : FactsScoped Γ env) :
    ∀ {as as' : List Expr} {tas : List Term},
      ListRel (VRFRel Γ rf) as as' →
      freshInList env as = true →
      MIR.lowerTotalExprList env as = some tas →
      ∃ tas', MIR.lowerTotalExprList env as' = some tas' ∧
        ListRel (FactRefines env.length (VRFFacts Γ rf env)) tas tas'
  | [], [], _, _, _, hlow_l => by
    rw [MIR.lowerTotalExprList_nil] at hlow_l; cases hlow_l
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, _, h, _, _ => False.elim h
  | _ :: _, [], _, h, _, _ => False.elim h
  | a1 :: rest, a1' :: rest', tas, hrel, hfr_l, hlow_l => by
    simp only [freshInList, Bool.and_eq_true] at hfr_l
    rw [MIR.lowerTotalExprList_cons] at hlow_l
    cases ha1 : lowerTotalExpr env a1 with
    | none => rw [ha1] at hlow_l; cases hlow_l
    | some ta1 =>
      rw [ha1] at hlow_l
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [hrest] at hlow_l; cases hlow_l
      | some trest =>
        rw [hrest] at hlow_l; cases hlow_l
        obtain ⟨ta1', hta1', hr1⟩ := hrel.1 env ta1 hd hfr_l.1 hk hsc ha1
        obtain ⟨trest', htrest', hrr⟩ := stepList_vrfrel hd hk hsc hrel.2 hfr_l.2 hrest
        exact ⟨ta1' :: trest', by rw [MIR.lowerTotalExprList_cons, hta1', htrest']; rfl, ⟨hr1, hrr⟩⟩

theorem VRFRel.constr {Γ : List (VarId × Expr)} {rf : List RelFact} {tag : Nat} {fs fs' : List Expr}
    (hfs : ListRel (VRFRel Γ rf) fs fs') : VRFRel Γ rf (.Constr tag fs) (.Constr tag fs') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hts : MIR.lowerTotalExprList env fs with
  | none => rw [hts] at hlow; cases hlow
  | some tfs =>
    rw [hts] at hlow; cases hlow
    obtain ⟨tfs', htfs', hrfs⟩ := stepList_vrfrel hd hk hsc hfs hfresh hts
    exact ⟨.Constr tag tfs', by rw [MIR.lowerTotalExpr_constr_of_list, htfs']; rfl,
      factRefines_constr hrfs (lowerTotalExprList_closedAtList hts) (lowerTotalExprList_closedAtList htfs')⟩

theorem VRFRel.case {Γ : List (VarId × Expr)} {rf : List RelFact} {s s' : Expr} {alts alts' : List Expr}
    (hs : VRFRel Γ rf s s') (halts : ListRel (VRFRel Γ rf) alts alts') :
    VRFRel Γ rf (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hrs⟩ := hs env ts hd hfresh.1 hk hsc hts
  obtain ⟨talts', htalts', hralts⟩ := stepList_vrfrel hd hk hsc halts hfresh.2 htalts
  exact ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl,
    factRefines_case hrs hralts (MIR.lowerTotalExpr_closedAt hts') (lowerTotalExprList_closedAtList htalts)⟩

theorem VRFRel.let_nil {Γ : List (VarId × Expr)} {rf : List RelFact} {b b' : Expr}
    (h : VRFRel Γ rf b b') : VRFRel Γ rf (.Let [] b) b' := by
  intro env t hd hfresh hk hsc hlow
  rw [freshIn_let_nil] at hfresh
  rw [lowerTotalExpr_let_nil] at hlow
  exact h env t hd hfresh hk hsc hlow

theorem VRFRel.congr_left {Γ : List (VarId × Expr)} {rf : List RelFact} {e₀ e e' : Expr}
    (h : VRFRel Γ rf e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : VRFRel Γ rf e e' := by
  intro env t hd hf hk hsc ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hsc ht

theorem VRFRel.congr_right {Γ : List (VarId × Expr)} {rf : List RelFact} {e e₀ e' : Expr}
    (h : VRFRel Γ rf e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : VRFRel Γ rf e e' := by
  intro env t hd hf hk hsc ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hsc ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem VRFRel.let_single_drop {Γ : List (VarId × Expr)} {rf : List RelFact}
    {x : VarId} {r r' b b' : Expr} {er : Bool}
    (hr : VRFRel Γ rf r r')
    (hb : VRFRel ((x, r') :: dropEnvFact x Γ) (dropRelFacts x rf) b b') :
    VRFRel Γ rf (.Let [(x, r, er)] b) (.Let [(x, r', er)] b') := by
  intro env t hd hfresh hk hsc hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc htr
  have hΓ : dropEnvFact x Γ = Γ := dropEnvFact_bound hk hx
  have hk' : KeysBound ((x, r') :: dropEnvFact x Γ) (x :: env) := by
    rw [hΓ]
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: dropEnvFact x Γ) (x :: env) := by
    rw [hΓ]
    exact hsc.push (by simp [htr'])
  obtain ⟨tb', htb', hrb⟩ := hb (x :: env) tb (hd.cons hx) hfb hk' hs' htb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  have closedTb' := MIR.lowerTotalExpr_closedAt htb'
  simp only [List.length_cons] at closedTb closedTb' hrb
  have body : FactRefines env.length (VRFFacts Γ rf env)
      (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    have hrf1 : dropRelFacts x rf = rf := dropRelFacts_bound hF.2.bound hx
    rw [hΓ, hrf1]
    exact ⟨FactsHold.push hF.1 ⟨tr', htr', hv⟩, hF.2.extend hx v⟩
  have rhs : FactRefines env.length (VRFFacts Γ rf env)
      (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  exact rhs.trans body

/-! ## Rewrite Rule Soundness (`simplifyVarCmp` & `rewriteApp_vrfrel`) -/

omit sv in
private theorem findSome?_spec {α β : Type _} {f : α → Option β} :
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
private theorem bool_beq_comm {α : Type _} [BEq α] (hiff : ∀ x y : α, (x == y) = true ↔ x = y)
    (x y : α) : (x == y) = (y == x) := by
  cases h1 : (x == y) <;> cases h2 : (y == x)
  · rfl
  · have h2' := (hiff y x).mp h2; rw [h2', (hiff x x).mpr rfl] at h1; cases h1
  · have h1' := (hiff x y).mp h1; rw [h1', (hiff y y).mpr rfl] at h2; cases h2
  · rfl

private theorem evalBuiltin_eqInt (a b : Int) :
    evalBuiltin .EqualsInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool (a == b))) := by
  rw [show [CekValue.VCon (.Integer b), .VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  rfl

private theorem evalBuiltin_ltInt (a b : Int)
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) :
    evalBuiltin .LessThanInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool (decide (a < b)))) := by
  rw [show [CekValue.VCon (.Integer b), .VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [ha, hb]; rfl

private theorem evalBuiltin_leInt (a b : Int)
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool (decide (a ≤ b)))) := by
  rw [show [CekValue.VCon (.Integer b), .VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [ha, hb]; rfl

private theorem evalBuiltin_eqBS (a b : ByteArray)
    (ha : cByteStringOk sv a = true) (hb : cByteStringOk sv b = true) :
    evalBuiltin .EqualsByteString [.VCon (.ByteString b), .VCon (.ByteString a)] =
      some (.VCon (.Bool (a == b))) := by
  rw [show [CekValue.VCon (.ByteString b), .VCon (.ByteString a)] =
      [Const.ByteString b, .ByteString a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [ha, hb]; rfl

private theorem evalBuiltin_eqStr (a b : String) :
    evalBuiltin .EqualsString [.VCon (.String b), .VCon (.String a)] =
      some (.VCon (.Bool (a == b))) := by
  rw [show [CekValue.VCon (.String b), .VCon (.String a)] =
      [Const.String b, .String a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  rfl

private theorem evalBuiltin_eqData (a b : Moist.Plutus.Data) :
    evalBuiltin .EqualsData [.VCon (.Data b), .VCon (.Data a)] =
      some (.VCon (.Bool (a == b))) := by
  rw [show [CekValue.VCon (.Data b), .VCon (.Data a)] =
      [Const.Data b, .Data a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  rfl

private theorem relFactImplies_sound {Γ : List (VarId × Expr)} {rf : List RelFact}
    {env : List VarId} {ρ : CekEnv} {bf : BuiltinFun} {a b : VarId}
    {ia ib : Nat} {f : RelFact} {res : Bool}
    (hF : VRFFacts Γ rf env ρ) (hd : EnvDistinct env)
    (henv : EnvWellFormed env.length ρ) (hlen : env.length ≤ ρ.length)
    (hia : envLookupT env a = some ia) (hib : envLookupT env b = some ib)
    (hfmem : f ∈ rf) (himp : relFactImplies Γ bf a b f = some res) :
    expectedArgs bf = .more .argV (.one .argV) ∧
      ∃ va vb, ρ.lookup (ia + 1) = some va ∧ ρ.lookup (ib + 1) = some vb ∧
        evalBuiltin bf [vb, va] = some (.VCon (.Bool res)) := by
  have hf := hF.2 f hfmem
  obtain ⟨il, ir, hil, hir, hbody⟩ := hf
  unfold relFactImplies at himp
  dsimp only at himp
  by_cases hcond : (!(f.lhs == a && f.rhs == b) && !(f.lhs == b && f.rhs == a)) = true
  · rw [if_pos hcond] at himp; cases himp
  · rw [if_neg hcond] at himp
    have hcases : (f.lhs == a && f.rhs == b) = true ∨ (f.lhs == b && f.rhs == a) = true := by
      cases h1 : (f.lhs == a && f.rhs == b) <;> cases h2 : (f.lhs == b && f.rhs == a) <;>
        simp_all
    cases bf with
    | EqualsInteger =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- intEq
        cases himp
        obtain ⟨nl, nr, hll, hlr, rfl⟩ := hbody
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.Integer nl), .VCon (.Integer nl), hll, hlr, by
            rw [evalBuiltin_eqInt, beq_self_eq_true]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          exact ⟨.VCon (.Integer nl), .VCon (.Integer nl), hlr, hll, by
            rw [evalBuiltin_eqInt, beq_self_eq_true]⟩
      · -- intNeq
        cases himp
        obtain ⟨nl, nr, hll, hlr, hne⟩ := hbody
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.Integer nl), .VCon (.Integer nr), hll, hlr, by
            rw [evalBuiltin_eqInt, show (nl == nr) = false from by simpa [beq_iff_eq] using hne]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          exact ⟨.VCon (.Integer nr), .VCon (.Integer nl), hlr, hll, by
            rw [evalBuiltin_eqInt, show (nr == nl) = false from by simpa [beq_iff_eq] using hne.symm]⟩
      · -- intLt
        cases himp
        obtain ⟨nl, nr, hll, hlr, _, _, hlt⟩ := hbody
        have hne : nl ≠ nr := by omega
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.Integer nl), .VCon (.Integer nr), hll, hlr, by
            rw [evalBuiltin_eqInt, show (nl == nr) = false from by simpa [beq_iff_eq] using hne]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          exact ⟨.VCon (.Integer nr), .VCon (.Integer nl), hlr, hll, by
            rw [evalBuiltin_eqInt, show (nr == nl) = false from by simpa [beq_iff_eq] using hne.symm]⟩
    | LessThanInteger =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- intEq
        split at himp
        · rename_i hbv
          cases himp
          simp only [Bool.and_eq_true] at hbv
          obtain ⟨na, hlooka, hoka⟩ := var_lookup_of_boundedIntVal hF.1 hd hbv.1 hia hlen henv
          obtain ⟨nb, hlookb, hokb⟩ := var_lookup_of_boundedIntVal hF.1 hd hbv.2 hib hlen henv
          obtain ⟨nl, nr, hll, hlr, rfl⟩ := hbody
          have heq : na = nb := by
            rcases hcases with hs | hf2
            · simp only [Bool.and_eq_true] at hs
              rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
              rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
              rw [hlooka] at hll; rw [hlookb] at hlr; cases hll; cases hlr; rfl
            · simp only [Bool.and_eq_true] at hf2
              rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
              rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
              rw [hlookb] at hll; rw [hlooka] at hlr; cases hll; cases hlr; rfl
          subst heq
          exact ⟨.VCon (.Integer na), .VCon (.Integer na), hlooka, hlookb, by
            rw [evalBuiltin_ltInt na na hoka hoka, decide_eq_false (by omega)]⟩
        · cases himp
      · -- intLt
        obtain ⟨nl, nr, hll, hlr, hokl, hokr, hlt⟩ := hbody
        by_cases hsame : (f.lhs == a && f.rhs == b) = true
        · have hsame' : (f.lhs == a && f.rhs == b) = true := hsame
          simp only [Bool.and_eq_true] at hsame
          rw [envLookupT_congr hsame.1] at hil; rw [envLookupT_congr hsame.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          rw [hsame'] at himp; cases himp
          exact ⟨.VCon (.Integer nl), .VCon (.Integer nr), hll, hlr, by
            rw [evalBuiltin_ltInt nl nr hokl hokr, decide_eq_true hlt]⟩
        · have hsame_f : (f.lhs == a && f.rhs == b) = false := Bool.eq_false_iff.mpr hsame
          rw [hsame_f] at himp; cases himp
          rcases hcases with hs | hf2
          · exact absurd hs hsame
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            exact ⟨.VCon (.Integer nr), .VCon (.Integer nl), hlr, hll, by
              rw [evalBuiltin_ltInt nr nl hokr hokl, decide_eq_false (by omega)]⟩
      · -- intLe
        split at himp
        · rename_i hflip
          cases himp
          simp only [Bool.and_eq_true] at hflip
          obtain ⟨nl, nr, hll, hlr, hokl, hokr, hle⟩ := hbody
          rw [envLookupT_congr hflip.1] at hil; rw [envLookupT_congr hflip.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          exact ⟨.VCon (.Integer nr), .VCon (.Integer nl), hlr, hll, by
            rw [evalBuiltin_ltInt nr nl hokr hokl, decide_eq_false (by omega)]⟩
        · cases himp
    | LessThanEqualsInteger =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- intEq
        split at himp
        · rename_i hbv
          cases himp
          simp only [Bool.and_eq_true] at hbv
          obtain ⟨na, hlooka, hoka⟩ := var_lookup_of_boundedIntVal hF.1 hd hbv.1 hia hlen henv
          obtain ⟨nb, hlookb, hokb⟩ := var_lookup_of_boundedIntVal hF.1 hd hbv.2 hib hlen henv
          obtain ⟨nl, nr, hll, hlr, rfl⟩ := hbody
          have heq : na = nb := by
            rcases hcases with hs | hf2
            · simp only [Bool.and_eq_true] at hs
              rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
              rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
              rw [hlooka] at hll; rw [hlookb] at hlr; cases hll; cases hlr; rfl
            · simp only [Bool.and_eq_true] at hf2
              rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
              rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
              rw [hlookb] at hll; rw [hlooka] at hlr; cases hll; cases hlr; rfl
          subst heq
          exact ⟨.VCon (.Integer na), .VCon (.Integer na), hlooka, hlookb, by
            rw [evalBuiltin_leInt na na hoka hoka, decide_eq_true (by omega)]⟩
        · cases himp
      · -- intLt
        obtain ⟨nl, nr, hll, hlr, hokl, hokr, hlt⟩ := hbody
        by_cases hsame : (f.lhs == a && f.rhs == b) = true
        · have hsame' : (f.lhs == a && f.rhs == b) = true := hsame
          simp only [Bool.and_eq_true] at hsame
          rw [envLookupT_congr hsame.1] at hil; rw [envLookupT_congr hsame.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          rw [hsame'] at himp; cases himp
          exact ⟨.VCon (.Integer nl), .VCon (.Integer nr), hll, hlr, by
            rw [evalBuiltin_leInt nl nr hokl hokr, decide_eq_true (by omega)]⟩
        · have hsame_f : (f.lhs == a && f.rhs == b) = false := Bool.eq_false_iff.mpr hsame
          rw [hsame_f] at himp; cases himp
          rcases hcases with hs | hf2
          · exact absurd hs hsame
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            exact ⟨.VCon (.Integer nr), .VCon (.Integer nl), hlr, hll, by
              rw [evalBuiltin_leInt nr nl hokr hokl, decide_eq_false (by omega)]⟩
      · -- intLe
        split at himp
        · rename_i hsame
          cases himp
          simp only [Bool.and_eq_true] at hsame
          obtain ⟨nl, nr, hll, hlr, hokl, hokr, hle⟩ := hbody
          rw [envLookupT_congr hsame.1] at hil; rw [envLookupT_congr hsame.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.Integer nl), .VCon (.Integer nr), hll, hlr, by
            rw [evalBuiltin_leInt nl nr hokl hokr, decide_eq_true hle]⟩
        · cases himp
    | EqualsByteString =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- bsEq
        split at himp
        · cases himp
          obtain ⟨bl, br, hll, hlr, hokl, hokr, rfl⟩ := hbody
          rcases hcases with hs | hf2
          · simp only [Bool.and_eq_true] at hs
            rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
            rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
            exact ⟨.VCon (.ByteString bl), .VCon (.ByteString bl), hll, hlr, by
              rw [evalBuiltin_eqBS bl bl hokl hokl, (byteArray_beq_iff_eq bl bl).mpr rfl]⟩
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            exact ⟨.VCon (.ByteString bl), .VCon (.ByteString bl), hlr, hll, by
              rw [evalBuiltin_eqBS bl bl hokl hokl, (byteArray_beq_iff_eq bl bl).mpr rfl]⟩
        · cases himp
      · -- bsNeq
        split at himp
        · cases himp
          obtain ⟨bl, br, hll, hlr, hokl, hokr, hne⟩ := hbody
          rcases hcases with hs | hf2
          · simp only [Bool.and_eq_true] at hs
            rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
            rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
            have hbeq : (bl == br) = false := by
              cases hb1 : (bl == br)
              · rfl
              · exact absurd ((byteArray_beq_iff_eq bl br).mp hb1) hne
            exact ⟨.VCon (.ByteString bl), .VCon (.ByteString br), hll, hlr, by
              rw [evalBuiltin_eqBS bl br hokl hokr, hbeq]⟩
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            have hbeq : (br == bl) = false := by
              cases hb1 : (br == bl)
              · rfl
              · exact absurd ((byteArray_beq_iff_eq br bl).mp hb1).symm hne
            exact ⟨.VCon (.ByteString br), .VCon (.ByteString bl), hlr, hll, by
              rw [evalBuiltin_eqBS br bl hokr hokl, hbeq]⟩
        · cases himp
      · -- bsLt
        cases himp
        obtain ⟨bl, br, hll, hlr, hokl, hokr, hlt⟩ := hbody
        have hne := evalBuiltinConst_ltBS_ne hlt
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          have hbeq : (bl == br) = false := by
            cases hb1 : (bl == br)
            · rfl
            · exact absurd ((byteArray_beq_iff_eq bl br).mp hb1) hne
          exact ⟨.VCon (.ByteString bl), .VCon (.ByteString br), hll, hlr, by
            rw [evalBuiltin_eqBS bl br hokl hokr, hbeq]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          have hbeq : (br == bl) = false := by
            cases hb1 : (br == bl)
            · rfl
            · exact absurd ((byteArray_beq_iff_eq br bl).mp hb1).symm hne
          exact ⟨.VCon (.ByteString br), .VCon (.ByteString bl), hlr, hll, by
            rw [evalBuiltin_eqBS br bl hokr hokl, hbeq]⟩
    | LessThanByteString =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- bsEq
        split at himp
        · cases himp
          obtain ⟨bl, br, hll, hlr, hokl, hokr, rfl⟩ := hbody
          rcases hcases with hs | hf2
          · simp only [Bool.and_eq_true] at hs
            rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
            rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
            exact ⟨.VCon (.ByteString bl), .VCon (.ByteString bl), hll, hlr, by
              rw [show [CekValue.VCon (.ByteString bl), .VCon (.ByteString bl)] =
                [Const.ByteString bl, .ByteString bl].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl, evalBuiltinConst_ltBS_self bl hokl]; rfl⟩
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            exact ⟨.VCon (.ByteString bl), .VCon (.ByteString bl), hlr, hll, by
              rw [show [CekValue.VCon (.ByteString bl), .VCon (.ByteString bl)] =
                [Const.ByteString bl, .ByteString bl].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl, evalBuiltinConst_ltBS_self bl hokl]; rfl⟩
        · cases himp
      · -- bsLt
        obtain ⟨bl, br, hll, hlr, hokl, hokr, hlt⟩ := hbody
        by_cases hsame : (f.lhs == a && f.rhs == b) = true
        · have hsame' : (f.lhs == a && f.rhs == b) = true := hsame
          simp only [Bool.and_eq_true] at hsame
          rw [envLookupT_congr hsame.1] at hil; rw [envLookupT_congr hsame.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          rw [hsame'] at himp; cases himp
          exact ⟨.VCon (.ByteString bl), .VCon (.ByteString br), hll, hlr, by
            rw [show [CekValue.VCon (.ByteString br), .VCon (.ByteString bl)] =
              [Const.ByteString br, .ByteString bl].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl, hlt]; rfl⟩
        · have hsame_f : (f.lhs == a && f.rhs == b) = false := by simpa using hsame
          rw [hsame_f] at himp; cases himp
          rcases hcases with hs | hf2
          · exact absurd hs hsame
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            exact ⟨.VCon (.ByteString br), .VCon (.ByteString bl), hlr, hll, by
              rw [show [CekValue.VCon (.ByteString bl), .VCon (.ByteString br)] =
                [Const.ByteString bl, .ByteString br].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl, evalBuiltinConst_ltBS_flip_false hlt]; rfl⟩
      · -- bsLe
        split at himp
        · rename_i hflip
          cases himp
          simp only [Bool.and_eq_true] at hflip
          obtain ⟨bl, br, hll, hlr, hokl, hokr, hle⟩ := hbody
          rw [envLookupT_congr hflip.1] at hil; rw [envLookupT_congr hflip.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          have hlt_false : evalBuiltinConst .LessThanByteString [.ByteString bl, .ByteString br] =
              some (.Bool false) := (evalBuiltinConst_ltBS_eq_not_leBS hokr hokl).mpr hle
          exact ⟨.VCon (.ByteString br), .VCon (.ByteString bl), hlr, hll, by
            rw [show [CekValue.VCon (.ByteString bl), .VCon (.ByteString br)] =
              [Const.ByteString bl, .ByteString br].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl, hlt_false]; rfl⟩
        · cases himp
    | LessThanEqualsByteString =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- bsEq
        split at himp
        · cases himp
          obtain ⟨bl, br, hll, hlr, hokl, hokr, rfl⟩ := hbody
          rcases hcases with hs | hf2
          · simp only [Bool.and_eq_true] at hs
            rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
            rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
            exact ⟨.VCon (.ByteString bl), .VCon (.ByteString bl), hll, hlr, by
              rw [show [CekValue.VCon (.ByteString bl), .VCon (.ByteString bl)] =
                [Const.ByteString bl, .ByteString bl].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl, evalBuiltinConst_leBS_self bl hokl]; rfl⟩
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            exact ⟨.VCon (.ByteString bl), .VCon (.ByteString bl), hlr, hll, by
              rw [show [CekValue.VCon (.ByteString bl), .VCon (.ByteString bl)] =
                [Const.ByteString bl, .ByteString bl].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl, evalBuiltinConst_leBS_self bl hokl]; rfl⟩
        · cases himp
      · -- bsLt
        obtain ⟨bl, br, hll, hlr, hokl, hokr, hlt⟩ := hbody
        by_cases hsame : (f.lhs == a && f.rhs == b) = true
        · have hsame' : (f.lhs == a && f.rhs == b) = true := hsame
          simp only [Bool.and_eq_true] at hsame
          rw [envLookupT_congr hsame.1] at hil; rw [envLookupT_congr hsame.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          rw [hsame'] at himp; cases himp
          exact ⟨.VCon (.ByteString bl), .VCon (.ByteString br), hll, hlr, by
            rw [show [CekValue.VCon (.ByteString br), .VCon (.ByteString bl)] =
              [Const.ByteString br, .ByteString bl].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl, evalBuiltinConst_ltBS_implies_leBS hlt]; rfl⟩
        · have hsame_f : (f.lhs == a && f.rhs == b) = false := by simpa using hsame
          rw [hsame_f] at himp; cases himp
          rcases hcases with hs | hf2
          · exact absurd hs hsame
          · simp only [Bool.and_eq_true] at hf2
            rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
            rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
            have hle_false : evalBuiltinConst .LessThanEqualsByteString [.ByteString bl, .ByteString br] =
                some (.Bool false) := (evalBuiltinConst_ltBS_eq_not_leBS hokl hokr).mp hlt
            exact ⟨.VCon (.ByteString br), .VCon (.ByteString bl), hlr, hll, by
              rw [show [CekValue.VCon (.ByteString bl), .VCon (.ByteString br)] =
                [Const.ByteString bl, .ByteString br].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl, hle_false]; rfl⟩
      · -- bsLe
        split at himp
        · rename_i hsame
          cases himp
          simp only [Bool.and_eq_true] at hsame
          obtain ⟨bl, br, hll, hlr, hokl, hokr, hle⟩ := hbody
          rw [envLookupT_congr hsame.1] at hil; rw [envLookupT_congr hsame.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.ByteString bl), .VCon (.ByteString br), hll, hlr, by
            rw [show [CekValue.VCon (.ByteString br), .VCon (.ByteString bl)] =
              [Const.ByteString br, .ByteString bl].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl, hle]; rfl⟩
        · cases himp
    | EqualsString =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- strEq
        cases himp
        obtain ⟨sl, sr, hll, hlr, rfl⟩ := hbody
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.String sl), .VCon (.String sl), hll, hlr, by
            rw [evalBuiltin_eqStr, beq_self_eq_true]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          exact ⟨.VCon (.String sl), .VCon (.String sl), hlr, hll, by
            rw [evalBuiltin_eqStr, beq_self_eq_true]⟩
      · -- strNeq
        cases himp
        obtain ⟨sl, sr, hll, hlr, hne⟩ := hbody
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.String sl), .VCon (.String sr), hll, hlr, by
            rw [evalBuiltin_eqStr, show (sl == sr) = false from by simpa [beq_iff_eq] using hne]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          exact ⟨.VCon (.String sr), .VCon (.String sl), hlr, hll, by
            rw [evalBuiltin_eqStr, show (sr == sl) = false from by simpa [beq_iff_eq] using hne.symm]⟩
    | EqualsData =>
      refine ⟨rfl, ?_⟩
      cases hk : f.kind <;> simp only [hk] at himp hbody <;> try (cases himp; done)
      · -- dataEq
        cases himp
        obtain ⟨dl, dr, hll, hlr, rfl⟩ := hbody
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          exact ⟨.VCon (.Data dl), .VCon (.Data dl), hll, hlr, by
            rw [evalBuiltin_eqData, (data_beq_iff_eq dl dl).mpr rfl]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          exact ⟨.VCon (.Data dl), .VCon (.Data dl), hlr, hll, by
            rw [evalBuiltin_eqData, (data_beq_iff_eq dl dl).mpr rfl]⟩
      · -- dataNeq
        cases himp
        obtain ⟨dl, dr, hll, hlr, hne⟩ := hbody
        rcases hcases with hs | hf2
        · simp only [Bool.and_eq_true] at hs
          rw [envLookupT_congr hs.1] at hil; rw [envLookupT_congr hs.2] at hir
          rw [hia] at hil; cases hil; rw [hib] at hir; cases hir
          have hbeq : (dl == dr) = false := by
            cases hb1 : (dl == dr)
            · rfl
            · exact absurd ((data_beq_iff_eq dl dr).mp hb1) hne
          exact ⟨.VCon (.Data dl), .VCon (.Data dr), hll, hlr, by
            rw [evalBuiltin_eqData, hbeq]⟩
        · simp only [Bool.and_eq_true] at hf2
          rw [envLookupT_congr hf2.1] at hil; rw [envLookupT_congr hf2.2] at hir
          rw [hib] at hil; cases hil; rw [hia] at hir; cases hir
          have hbeq : (dr == dl) = false := by
            cases hb1 : (dr == dl)
            · rfl
            · exact absurd ((data_beq_iff_eq dr dl).mp hb1).symm hne
          exact ⟨.VCon (.Data dr), .VCon (.Data dl), hlr, hll, by
            rw [evalBuiltin_eqData, hbeq]⟩
    | _ => simp at himp

omit sv in
private theorem simplifyVarCmp_some_spec {Γ : List (VarId × Expr)} {rf : List RelFact}
    {cmp left right out : Expr}
    (h : simplifyVarCmp Γ rf cmp left right = some out) :
    ∃ a b bf res f,
      left = .Var a ∧ right = .Var b ∧ (a != b) = true ∧
      resolveHead 64 Γ cmp = .Builtin bf ∧
      f ∈ rf ∧ relFactImplies Γ bf a b f = some res ∧ out = boolLit res := by
  unfold simplifyVarCmp at h
  cases left <;> cases right <;> try (dsimp only at h; cases h)
  rename_i a b
  dsimp only at h
  by_cases hne : (a != b) = true
  · rw [if_pos hne] at h
    generalize hres : resolveHead 64 Γ cmp = head at h
    cases head <;> try (dsimp only at h; cases h)
    rename_i bf
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨res, hfind, rfl⟩ := h
    obtain ⟨f, hfmem, himp⟩ := findSome?_spec hfind
    exact ⟨a, b, bf, res, f, rfl, rfl, hne, by first | exact hres | rfl, hfmem, himp, rfl⟩
  · rw [if_neg hne] at h; cases h

theorem simplifyVarCmp_vrfrel {Γ : List (VarId × Expr)} {rf : List RelFact}
    {cmp left right out : Expr}
    (hsimp : simplifyVarCmp Γ rf cmp left right = some out) :
    VRFRel Γ rf (.App (.App cmp left) right) out := by
  obtain ⟨a, b, bf, res, f, rfl, rfl, _, hres, hfmem, himp, rfl⟩ :=
    simplifyVarCmp_some_spec hsimp
  intro env t hd hfr hk hsc hlow
  obtain ⟨tf1, tright, htf1, hright, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tcmp, tleft, hcmp, hleft, rfl⟩ := lowerTotalExpr_app_some htf1
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), by simp [boolLit, lowerTotalExpr_lit], ?_⟩
  intro ρ π henv hlen _ hF
  obtain ⟨ia, hia, rfl⟩ := lowerTotalExpr_var_some hleft
  obtain ⟨ib, hib, rfl⟩ := lowerTotalExpr_var_some hright
  obtain ⟨hea, va, vb, hlooka, hlookb, heval⟩ :=
    relFactImplies_sound hF hd henv hlen hia hib hfmem himp
  have hcmp_halts := resolveHead_forced_halts 64 Γ cmp hres (b := bf) (rem := expectedArgs bf)
    rfl hF.1 hd hcmp
  rw [hea] at hcmp_halts
  have hvl : Halts ρ (.Var (ia + 1)) va := ⟨2, by simp [steps, step, hlooka]⟩
  have hvr : Halts ρ (.Var (ib + 1)) vb := ⟨2, by simp [steps, step, hlookb]⟩
  have r_lhs : Reaches (.compute π ρ (.Apply (.Apply tcmp (.Var (ia + 1))) (.Var (ib + 1))))
      (.ret π (.VCon (.Bool res))) := by
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack hcmp_halts _) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack hvl _) ?_
    have h1 : steps 2 (.ret (.funV (.VBuiltin bf [] (.more .argV (.one .argV))) ::
        .arg (.Var (ib + 1)) ρ :: π) va) =
        .compute (.funV (.VBuiltin bf [va] (.one .argV)) :: π) ρ (.Var (ib + 1)) := by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail]
    refine reaches_trans ⟨2, h1⟩ ?_
    refine reaches_trans (halts_on_stack hvr _) ?_
    exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, heval]⟩
  have r_rhs : Reaches (.compute π ρ (.Constant (.Bool res, .AtomicType .TypeBool)))
      (.ret π (.VCon (.Bool res))) := ⟨1, by simp [steps, step]⟩
  exact obsRefines_of_reaches r_lhs r_rhs (obsRefines_refl _)

theorem rewriteApp_vrfrel (Γ : List (VarId × Expr)) (rf : List RelFact) (e : Expr) :
    VRFRel Γ rf e (rewriteApp Γ rf e) := by
  unfold rewriteApp
  cases e with
  | App f right =>
    cases f with
    | App cmp left =>
      dsimp only
      cases hs : simplifyVarCmp Γ rf cmp left right with
      | none => exact VRFRel.refl _ _ _
      | some out => exact simplifyVarCmp_vrfrel hs
    | _ => exact VRFRel.refl _ _ _
  | _ => exact VRFRel.refl _ _ _

/-! ## Refinement Rule Soundness (`matchCaseScrutinee` & `Case` Branch Refinement) -/

private theorem evalBuiltin_vcon_pair {b : BuiltinFun} {vl vr res : CekValue}
    (hp : ∀ args, evalBuiltinPassThrough b args = none)
    (h : evalBuiltin b [vr, vl] = some res) :
    ∃ cl cr c3, vl = .VCon cl ∧ vr = .VCon cr ∧ res = .VCon c3 ∧
      evalBuiltinConst b [cr, cl] = some c3 := by
  unfold evalBuiltin at h
  rw [hp] at h
  cases vr with
  | VCon cr =>
    cases vl with
    | VCon cl =>
      dsimp [extractConsts] at h
      cases hc : evalBuiltinConst b [cr, cl] <;> rw [hc] at h <;> cases h
      exact ⟨cl, cr, _, rfl, rfl, rfl, hc⟩
    | _ => simp [extractConsts] at h
  | _ => simp [extractConsts] at h

omit sv in
private theorem matchCaseScrutinee_some_spec {Γ : List (VarId × Expr)} {scrut : Expr}
    {falseFact trueFact : RelFact}
    (h : matchCaseScrutinee Γ scrut = some (falseFact, trueFact)) :
    ∃ cmp x y bf,
      scrut = .App (.App cmp (.Var x)) (.Var y) ∧
      (x != y) = true ∧
      resolveHead 64 Γ cmp = .Builtin bf ∧
      booleanBuiltin bf = true ∧
      expectedArgs bf = .more .argV (.one .argV) ∧
      match bf with
      | .EqualsInteger =>
        falseFact = { kind := .intNeq, lhs := x, rhs := y } ∧
        trueFact = { kind := .intEq, lhs := x, rhs := y }
      | .LessThanInteger =>
        falseFact = { kind := .intLe, lhs := y, rhs := x } ∧
        trueFact = { kind := .intLt, lhs := x, rhs := y }
      | .LessThanEqualsInteger =>
        falseFact = { kind := .intLt, lhs := y, rhs := x } ∧
        trueFact = { kind := .intLe, lhs := x, rhs := y }
      | .EqualsByteString =>
        falseFact = { kind := .bsNeq, lhs := x, rhs := y } ∧
        trueFact = { kind := .bsEq, lhs := x, rhs := y }
      | .LessThanByteString =>
        falseFact = { kind := .bsLe, lhs := y, rhs := x } ∧
        trueFact = { kind := .bsLt, lhs := x, rhs := y }
      | .LessThanEqualsByteString =>
        falseFact = { kind := .bsLt, lhs := y, rhs := x } ∧
        trueFact = { kind := .bsLe, lhs := x, rhs := y }
      | .EqualsString =>
        falseFact = { kind := .strNeq, lhs := x, rhs := y } ∧
        trueFact = { kind := .strEq, lhs := x, rhs := y }
      | .EqualsData =>
        falseFact = { kind := .dataNeq, lhs := x, rhs := y } ∧
        trueFact = { kind := .dataEq, lhs := x, rhs := y }
      | _ => False := by
  cases scrut with
  | App f right =>
    cases f with
    | App cmp left =>
      unfold matchCaseScrutinee at h
      cases left <;> cases right <;> try (dsimp only at h; cases h)
      rename_i x y
      dsimp only at h
      by_cases hne : (x != y) = true
      · rw [if_pos hne] at h
        cases hres : resolveHead 64 Γ cmp <;> rw [hres] at h <;> try (dsimp only at h; cases h)
        rename_i bf
        cases bf <;> dsimp only at h <;> (try cases h) <;>
          exact ⟨cmp, x, y, _, rfl, hne, hres, rfl, rfl, rfl, rfl⟩
      · rw [if_neg hne] at h; cases h
    | _ => simp [matchCaseScrutinee] at h
  | _ => simp [matchCaseScrutinee] at h

theorem matchCaseScrutinee_sound {Γ : List (VarId × Expr)} {scrut : Expr}
    {falseFact trueFact : RelFact} (hm : matchCaseScrutinee Γ scrut = some (falseFact, trueFact))
    {env : List VarId} {ρ : CekEnv} {tscrut : Term} {bv : Bool}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env scrut = some tscrut)
    (hv : Halts ρ tscrut (.VCon (.Bool bv))) :
    RelFactHolds (if bv then trueFact else falseFact) env ρ := by
  obtain ⟨cmp, x, y, bf, rfl, _, hres, _, hea, hspec⟩ := matchCaseScrutinee_some_spec hm
  obtain ⟨tf1, tright, htf1, hright, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tcmp, tleft, hcmp, hleft, rfl⟩ := lowerTotalExpr_app_some htf1
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hleft
  obtain ⟨iy, hiy, rfl⟩ := lowerTotalExpr_var_some hright
  have var_eval : ∀ {iz : Nat} {v : CekValue},
      Halts ρ (.Var (iz + 1)) v → ρ.lookup (iz + 1) = some v := by
    intro iz v hvz
    have r := reaches_halt_of_step (by simp) hvz
    simp only [step] at r
    cases hlook : ρ.lookup (iz + 1) with
    | none => rw [hlook] at r; exact absurd r (fun he => halt_not_error he ⟨0, rfl⟩)
    | some w =>
      rw [hlook] at r; dsimp only at r
      have hweq : w = v := by
        obtain ⟨k, hk⟩ := r
        cases k with
        | zero => simp [steps] at hk
        | succ k' =>
          have hk' : steps k' (step (.ret [] w)) = .halt v := hk
          rw [show step (.ret [] w) = .halt w from rfl,
            Terminal.steps_fixed (.inr ⟨_, rfl⟩)] at hk'
          exact State.halt.inj hk'
      subst hweq; rfl
  obtain ⟨vl, vr, hvl, hvr, heval⟩ :=
    eval_binary_builtin_app hres hea hfacts hd hcmp hleft hright hv
  have hlookx := var_eval hvl
  have hlooky := var_eval hvr
  have hnp : ∀ args, evalBuiltinPassThrough bf args = none := by
    cases bf <;> dsimp only at hspec <;> (try exact False.elim hspec) <;> (intro _; rfl)
  obtain ⟨cl, cr, c3, rfl, rfl, hc3, hc⟩ := evalBuiltin_vcon_pair hnp heval
  cases hc3
  cases bf <;> dsimp only at hspec <;> try (exact False.elim hspec)
  · -- EqualsInteger
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try (dsimp [evalBuiltinConst] at hc; cases hc; done)) <;>
      cases cr <;> (try (dsimp [evalBuiltinConst] at hc; cases hc; done))
    rename_i nx ny
    have hbev : bv = (nx == ny) := by dsimp [evalBuiltinConst] at hc; cases hc; rfl
    subst hbev
    cases hbeq : (nx == ny)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ix, iy, hix, hiy, nx, ny, hlookx, hlooky, ?_⟩
      intro heq; subst heq; simp at hbeq
    · simp only [↓reduceIte]
      exact ⟨ix, iy, hix, hiy, nx, ny, hlookx, hlooky, beq_iff_eq.mp hbeq⟩
  · -- LessThanInteger
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try cases hc) <;> cases cr <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc <;> cases hc
    rename_i nx ny hok
    simp only [Bool.and_eq_true] at hok
    by_cases hlt : nx < ny
    · simp only [hlt, decide_true, ↓reduceIte]
      exact ⟨ix, iy, hix, hiy, nx, ny, hlookx, hlooky, hok.1, hok.2, hlt⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨iy, ix, hiy, hix, ny, nx, hlooky, hlookx, hok.2, hok.1, Int.not_lt.mp hlt⟩
  · -- LessThanEqualsInteger
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try cases hc) <;> cases cr <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc <;> cases hc
    rename_i nx ny hok
    simp only [Bool.and_eq_true] at hok
    by_cases hle : nx ≤ ny
    · simp only [hle, decide_true, ↓reduceIte]
      exact ⟨ix, iy, hix, hiy, nx, ny, hlookx, hlooky, hok.1, hok.2, hle⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨iy, ix, hiy, hix, ny, nx, hlooky, hlookx, hok.2, hok.1, Int.not_le.mp hle⟩
  · -- EqualsByteString
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try cases hc) <;> cases cr <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc <;> cases hc
    rename_i bx by_ hok
    simp only [Bool.and_eq_true] at hok
    cases hbeq : (bx == by_)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ix, iy, hix, hiy, bx, by_, hlookx, hlooky, hok.1, hok.2, ?_⟩
      intro heq; subst heq
      rw [(byteArray_beq_iff_eq bx bx).mpr rfl] at hbeq; cases hbeq
    · simp only [↓reduceIte]
      exact ⟨ix, iy, hix, hiy, bx, by_, hlookx, hlooky, hok.1, hok.2,
        (byteArray_beq_iff_eq bx by_).mp hbeq⟩
  · -- LessThanByteString
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try cases hc) <;> cases cr <;> (try cases hc)
    rename_i bx by_
    have hok : cByteStringOk sv bx = true ∧ cByteStringOk sv by_ = true := by
      dsimp [evalBuiltinConst] at hc
      split at hc
      · rename_i hcond; simpa [Bool.and_eq_true] using hcond
      · cases hc
    cases hbv : bv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc_f : evalBuiltinConst .LessThanByteString [.ByteString by_, .ByteString bx] =
          some (.Bool false) := by simpa [hbv] using hc
      have hle : evalBuiltinConst .LessThanEqualsByteString [.ByteString bx, .ByteString by_] =
          some (.Bool true) := by
        rw [show (true : Bool) = !false from rfl]
        exact (evalBuiltinConst_ltBS_eq_not_leBS hok.1 hok.2).mp hc_f
      exact ⟨iy, ix, hiy, hix, by_, bx, hlooky, hlookx, hok.2, hok.1, hle⟩
    · simp only [↓reduceIte]
      exact ⟨ix, iy, hix, hiy, bx, by_, hlookx, hlooky, hok.1, hok.2, by simpa [hbv] using hc⟩
  · -- LessThanEqualsByteString
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try cases hc) <;> cases cr <;> (try cases hc)
    rename_i bx by_
    have hok : cByteStringOk sv bx = true ∧ cByteStringOk sv by_ = true := by
      dsimp [evalBuiltinConst] at hc
      split at hc
      · rename_i hcond; simpa [Bool.and_eq_true] using hcond
      · cases hc
    cases hbv : bv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : evalBuiltinConst .LessThanByteString [.ByteString bx, .ByteString by_] =
          some (.Bool true) := by
        have hc' : evalBuiltinConst .LessThanEqualsByteString [.ByteString by_, .ByteString bx] =
            some (.Bool (!true)) := by simpa [hbv] using hc
        exact (evalBuiltinConst_ltBS_eq_not_leBS hok.2 hok.1).mpr hc'
      exact ⟨iy, ix, hiy, hix, by_, bx, hlooky, hlookx, hok.2, hok.1, hlt⟩
    · simp only [↓reduceIte]
      exact ⟨ix, iy, hix, hiy, bx, by_, hlookx, hlooky, hok.1, hok.2, by simpa [hbv] using hc⟩
  · -- EqualsString
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try (dsimp [evalBuiltinConst] at hc; cases hc; done)) <;>
      cases cr <;> (try (dsimp [evalBuiltinConst] at hc; cases hc; done))
    rename_i sx sy
    have hbev : bv = (sx == sy) := by dsimp [evalBuiltinConst] at hc; cases hc; rfl
    subst hbev
    cases hbeq : (sx == sy)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ix, iy, hix, hiy, sx, sy, hlookx, hlooky, ?_⟩
      intro heq; subst heq; simp at hbeq
    · simp only [↓reduceIte]
      exact ⟨ix, iy, hix, hiy, sx, sy, hlookx, hlooky, beq_iff_eq.mp hbeq⟩
  · -- EqualsData
    obtain ⟨rfl, rfl⟩ := hspec
    cases cl <;> (try (dsimp [evalBuiltinConst] at hc; cases hc; done)) <;>
      cases cr <;> (try (dsimp [evalBuiltinConst] at hc; cases hc; done))
    rename_i dx dy
    have hbev : bv = (dx == dy) := by dsimp [evalBuiltinConst] at hc; cases hc; rfl
    subst hbev
    cases hbeq : (dx == dy)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ix, iy, hix, hiy, dx, dy, hlookx, hlooky, ?_⟩
      intro heq; subst heq
      rw [(data_beq_iff_eq dx dx).mpr rfl] at hbeq; cases hbeq
    · simp only [↓reduceIte]
      exact ⟨ix, iy, hix, hiy, dx, dy, hlookx, hlooky, (data_beq_iff_eq dx dy).mp hbeq⟩

theorem matchCaseScrutinee_returns_bool {Γ : List (VarId × Expr)} {scrut : Expr}
    {falseFact trueFact : RelFact} (hm : matchCaseScrutinee Γ scrut = some (falseFact, trueFact))
    {env : List VarId} {ρ : CekEnv} {tscrut : Term} {v : CekValue}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env scrut = some tscrut) (hv : Halts ρ tscrut v) :
    ∃ bv : Bool, v = .VCon (.Bool bv) := by
  obtain ⟨cmp, x, y, bf, rfl, _, hres, hbin, hea, _⟩ := matchCaseScrutinee_some_spec hm
  obtain ⟨tf1, tright, htf1, hright, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tcmp, tleft, hcmp, hleft, rfl⟩ := lowerTotalExpr_app_some htf1
  obtain ⟨vl, vr, _, _, heval⟩ := eval_binary_builtin_app hres hea hfacts hd hcmp hleft hright hv
  exact booleanBuiltin_result hbin (by simp [hea, valueArity]) heval

theorem case_branch1_vrfrel {Γ : List (VarId × Expr)} {rf : List RelFact}
    {scrut falseAlt falseAlt' : Expr} {falseFact trueFact : RelFact}
    (hm : matchCaseScrutinee Γ scrut = some (falseFact, trueFact))
    (hfalse : VRFRel Γ (falseFact :: rf) falseAlt falseAlt') :
    VRFRel Γ rf (.Case scrut [falseAlt]) (.Case scrut [falseAlt']) := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨_, hff⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases htf : lowerTotalExpr env falseAlt with
  | none => rw [htf] at htalts; cases htalts
  | some tfalse =>
    rw [htf, MIR.lowerTotalExprList_nil] at htalts; cases htalts
    obtain ⟨tfalse', htf', hrfalse⟩ := hfalse env tfalse hd hff hk hsc htf
    refine ⟨.Case tscrut [tfalse'], by
      rw [MIR.lowerTotalExpr_case_of_list, htscrut,
        MIR.lowerTotalExprList_cons, htf', MIR.lowerTotalExprList_nil]; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    apply obsRefines_of_step
    show ObsRefines (.compute (.caseScrutinee [tfalse] ρ :: π) ρ tscrut)
      (.compute (.caseScrutinee [tfalse'] ρ :: π) ρ tscrut)
    refine obsRefines_trans (obsRefines_refl _) ?_
    apply obsRefines_of_continuation
    intro v hv
    obtain ⟨bv, rfl⟩ := matchCaseScrutinee_returns_bool hm hF.1 hd htscrut hv
    cases bv
    · have hsnd := matchCaseScrutinee_sound hm hF.1 hd htscrut hv
      have h1 : steps 1 (.ret (.caseScrutinee [tfalse] ρ :: π) (.VCon (.Bool false))) =
          .compute π ρ tfalse := by simp [steps, step, constToTagAndFields]
      have h2 : steps 1 (.ret (.caseScrutinee [tfalse'] ρ :: π) (.VCon (.Bool false))) =
          .compute π ρ tfalse' := by simp [steps, step, constToTagAndFields]
      refine obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ ?_
      exact hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.add hsnd⟩
    · have h1 : steps 1 (.ret (.caseScrutinee [tfalse] ρ :: π) (.VCon (.Bool true))) = .error := by
        simp [steps, step, constToTagAndFields]
      have h2 : steps 1 (.ret (.caseScrutinee [tfalse'] ρ :: π) (.VCon (.Bool true))) = .error := by
        simp [steps, step, constToTagAndFields]
      exact obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ (obsRefines_refl _)

theorem case_branch2_vrfrel {Γ : List (VarId × Expr)} {rf : List RelFact}
    {scrut falseAlt falseAlt' trueAlt trueAlt' : Expr} {falseFact trueFact : RelFact}
    (hm : matchCaseScrutinee Γ scrut = some (falseFact, trueFact))
    (hfalse : VRFRel Γ (falseFact :: rf) falseAlt falseAlt')
    (htrue : VRFRel Γ (trueFact :: rf) trueAlt trueAlt') :
    VRFRel Γ rf (.Case scrut [falseAlt, trueAlt]) (.Case scrut [falseAlt', trueAlt']) := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨_, hff, hft⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases htf : lowerTotalExpr env falseAlt with
  | none => rw [htf] at htalts; cases htalts
  | some tfalse =>
    rw [htf, MIR.lowerTotalExprList_cons] at htalts
    cases htt : lowerTotalExpr env trueAlt with
    | none => rw [htt] at htalts; cases htalts
    | some ttrue =>
      rw [htt, MIR.lowerTotalExprList_nil] at htalts; cases htalts
      obtain ⟨tfalse', htf', hrfalse⟩ := hfalse env tfalse hd hff hk hsc htf
      obtain ⟨ttrue', htt', hrtrue⟩ := htrue env ttrue hd hft hk hsc htt
      refine ⟨.Case tscrut [tfalse', ttrue'], by
        rw [MIR.lowerTotalExpr_case_of_list, htscrut,
          MIR.lowerTotalExprList_cons, htf', MIR.lowerTotalExprList_cons, htt',
          MIR.lowerTotalExprList_nil]; rfl, ?_⟩
      intro ρ π henv hlen hπ hF
      apply obsRefines_of_step
      show ObsRefines (.compute (.caseScrutinee [tfalse, ttrue] ρ :: π) ρ tscrut)
        (.compute (.caseScrutinee [tfalse', ttrue'] ρ :: π) ρ tscrut)
      refine obsRefines_trans (obsRefines_refl _) ?_
      apply obsRefines_of_continuation
      intro v hv
      obtain ⟨bv, rfl⟩ := matchCaseScrutinee_returns_bool hm hF.1 hd htscrut hv
      have hsnd := matchCaseScrutinee_sound hm hF.1 hd htscrut hv
      cases bv
      · have h1 : steps 1 (.ret (.caseScrutinee [tfalse, ttrue] ρ :: π) (.VCon (.Bool false))) =
            .compute π ρ tfalse := by simp [steps, step, constToTagAndFields]
        have h2 : steps 1 (.ret (.caseScrutinee [tfalse', ttrue'] ρ :: π) (.VCon (.Bool false))) =
            .compute π ρ tfalse' := by simp [steps, step, constToTagAndFields]
        refine obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ ?_
        exact hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.add hsnd⟩
      · have h1 : steps 1 (.ret (.caseScrutinee [tfalse, ttrue] ρ :: π) (.VCon (.Bool true))) =
            .compute π ρ ttrue := by simp [steps, step, constToTagAndFields]
        have h2 : steps 1 (.ret (.caseScrutinee [tfalse', ttrue'] ρ :: π) (.VCon (.Bool true))) =
            .compute π ρ ttrue' := by simp [steps, step, constToTagAndFields]
        refine obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ ?_
        exact hrtrue ρ π henv hlen hπ ⟨hF.1, hF.2.add hsnd⟩

/-! ## Freshness Preservation and Walk Soundness -/

omit sv in
theorem rewriteApp_fresh (Γ : List (VarId × Expr)) (rf : List RelFact)
    (e : Expr) (avoid : List VarId)
    (h : freshIn avoid e = true) : freshIn avoid (rewriteApp Γ rf e) = true := by
  unfold rewriteApp
  cases e with
  | App f right =>
    cases f with
    | App cmp left =>
      dsimp only
      cases hs : simplifyVarCmp Γ rf cmp left right with
      | none => exact h
      | some out =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := simplifyVarCmp_some_spec hs
        simp [freshIn, boolLit]
    | _ => exact h
  | _ => exact h

omit sv in
mutual
  theorem walk_fresh : ∀ (e : Expr) (Γ : List (VarId × Expr)) (rf : List RelFact)
      (avoid : List VarId),
      freshIn avoid e = true → freshIn avoid (walk Γ rf e) = true
    | .Var _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Lit _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Builtin _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Error, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Lam x b, Γ, rf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, walk_fresh b _ _ (x :: avoid) h.2⟩
    | .Fix f b, Γ, rf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, walk_fresh b _ _ (f :: avoid) h.2⟩
    | .App f a, Γ, rf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      apply rewriteApp_fresh
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨walk_fresh f Γ rf avoid h.1, walk_fresh a Γ rf avoid h.2⟩
    | .Force b, Γ, rf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn] at h ⊢
      exact walk_fresh b Γ rf avoid h
    | .Delay b, Γ, rf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn] at h ⊢
      exact walk_fresh b Γ rf avoid h
    | .Constr tag fields, Γ, rf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn] at h ⊢
      exact walkList_fresh fields Γ rf avoid h
    | .Let bindings body, Γ, rf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      exact walkBindings_fresh body (fun Γ' rf' av h' => walk_fresh body Γ' rf' av h')
        bindings Γ rf avoid h
    | .Case scrut alts, Γ, rf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn, Bool.and_eq_true] at h
      have hs := walk_fresh scrut Γ rf avoid h.1
      cases alts with
      | nil =>
        simp only [freshIn, hs, freshInList, walkList]
        rfl
      | cons falseAlt rest =>
        cases rest with
        | nil =>
          simp only [freshInList, Bool.and_true] at h
          dsimp only
          split
          · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
            exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2⟩
          · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
            exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2⟩
        | cons trueAlt rest2 =>
          cases rest2 with
          | nil =>
            simp only [freshInList, Bool.and_eq_true, Bool.and_true] at h
            dsimp only
            split
            · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2.1, walk_fresh trueAlt _ _ avoid h.2.2⟩
            · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2.1, walk_fresh trueAlt _ _ avoid h.2.2⟩
          | cons a2 rest3 =>
            simp only [freshIn, Bool.and_eq_true]
            exact ⟨hs, walkList_fresh (falseAlt :: trueAlt :: a2 :: rest3) Γ rf avoid h.2⟩
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  theorem walkList_fresh : ∀ (alts : List Expr) (Γ : List (VarId × Expr))
      (rf : List RelFact) (avoid : List VarId),
      freshInList avoid alts = true → freshInList avoid (walkList Γ rf alts) = true
    | [], _, _, _, h => by unfold walkList; exact h
    | alt :: rest, Γ, rf, avoid, h => by
      rw [walkList]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      simp only [freshInList, Bool.and_eq_true] at h ⊢
      exact ⟨walk_fresh alt Γ rf avoid h.1, walkList_fresh rest Γ rf avoid h.2⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
         rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem walkBindings_fresh (body : Expr)
      (hb : ∀ Γ' rf' av, freshIn av body = true → freshIn av (walk Γ' rf' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (rf : List RelFact) (avoid : List VarId),
        freshIn avoid (.Let bindings body) = true →
        freshIn avoid (if (walkBindings Γ rf bindings).1.isEmpty then
          walk (walkBindings Γ rf bindings).2.1 (walkBindings Γ rf bindings).2.2 body
        else .Let (walkBindings Γ rf bindings).1
          (walk (walkBindings Γ rf bindings).2.1 (walkBindings Γ rf bindings).2.2 body)) = true
    | [], Γ, rf, avoid, h => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [freshIn_let_nil] at h
      exact hb Γ rf avoid h
    | (x, rhs, er) :: rest, Γ, rf, avoid, h => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [freshIn_let_cons, freshIn_let_single] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨⟨hfr, hx⟩, hrest⟩ := h
      have hr' := walk_fresh rhs Γ rf avoid hfr
      let Γ' := (x, walk Γ rf rhs) :: dropEnvFact x Γ
      let rf' := dropRelFacts x rf
      have ih := walkBindings_fresh body hb rest Γ' rf' (x :: avoid) hrest
      refine ⟨⟨hr', hx⟩, ?_⟩
      change freshIn (x :: avoid) (Expr.Let (walkBindings Γ' rf' rest).1
        (walk (walkBindings Γ' rf' rest).2.1 (walkBindings Γ' rf' rest).2.2 body)) = true
      cases hres : (walkBindings Γ' rf' rest).1 with
      | nil =>
        simp only [hres, List.isEmpty_nil, ↓reduceIte] at ih
        rw [freshIn_let_nil]
        exact ih
      | cons hd tl =>
        simp only [hres, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ih
        exact ih
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

theorem listRel_vrf_refl (Γ : List (VarId × Expr)) (rf : List RelFact) :
    ∀ (as : List Expr), ListRel (VRFRel Γ rf) as as
  | [] => trivial
  | a :: as => ⟨VRFRel.refl Γ rf a, listRel_vrf_refl Γ rf as⟩

set_option linter.unusedVariables false in
mutual
  theorem walk_vrfrel :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (rf : List RelFact),
        VRFRel Γ rf e (walk Γ rf e)
    | .Var _, _, _ => by rw [walk.eq_def]; exact VRFRel.refl _ _ _
    | .Lit _, _, _ => by rw [walk.eq_def]; exact VRFRel.refl _ _ _
    | .Builtin _, _, _ => by rw [walk.eq_def]; exact VRFRel.refl _ _ _
    | .Error, _, _ => by rw [walk.eq_def]; exact VRFRel.refl _ _ _
    | .Lam x b, Γ, rf => by
      rw [walk.eq_def]
      exact VRFRel.lam_drop (walk_vrfrel b _ _)
    | .Fix f b, Γ, rf => by
      rw [walk.eq_def]
      cases b with
      | Lam x inner =>
        dsimp only
        rw [walk.eq_def]
        dsimp only
        exact VRFRel.fix_lam_drop (walk_vrfrel inner _ _)
      | _ =>
        intro env t _ _ _ _ hlow
        rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ, rf => by
      rw [walk.eq_def]; dsimp only
      have hf := walk_vrfrel f Γ rf
      have ha := walk_vrfrel a Γ rf
      refine (VRFRel.app hf ha).trans (rewriteApp_vrfrel Γ rf _) ?_
      intro env hfr
      simp only [freshIn, Bool.and_eq_true] at hfr ⊢
      exact ⟨walk_fresh f Γ rf env hfr.1, walk_fresh a Γ rf env hfr.2⟩
    | .Force b, Γ, rf => by
      rw [walk.eq_def]
      exact (walk_vrfrel b Γ rf).force
    | .Delay b, Γ, rf => by
      rw [walk.eq_def]
      exact (walk_vrfrel b Γ rf).delay
    | .Constr tag fields, Γ, rf => by
      rw [walk.eq_def]; dsimp only
      exact VRFRel.constr (walkList_vrfrel Γ rf fields (fun c hc => by
        have _hlt := exprSize_lt_of_mem hc
        exact walk_vrfrel c Γ rf))
    | .Let bindings body, Γ, rf => by
      rw [walk.eq_def]
      exact walkBindings_vrfrel body (fun Γ' rf' => walk_vrfrel body Γ' rf') bindings Γ rf
    | .Case scrut alts, Γ, rf => by
      rw [walk.eq_def]; dsimp only
      have hs := walk_vrfrel scrut Γ rf
      have hcase_sc : VRFRel Γ rf (.Case scrut alts) (.Case (walk Γ rf scrut) alts) :=
        VRFRel.case hs (listRel_vrf_refl Γ rf alts)
      have hfr_sc : ∀ env, freshIn env (.Case scrut alts) = true →
          freshIn env (.Case (walk Γ rf scrut) alts) = true := by
        intro env hfr
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨walk_fresh scrut Γ rf env hfr.1, hfr.2⟩
      cases alts with
      | nil =>
        exact hcase_sc.trans (VRFRel.case (VRFRel.refl _ _ _)
          (walkList_vrfrel Γ rf [] (fun _ h => by cases h))) hfr_sc
      | cons falseAlt rest =>
        cases rest with
        | nil =>
          dsimp only
          split
          · rename_i ff tf hm
            exact hcase_sc.trans (case_branch1_vrfrel hm
              (walk_vrfrel falseAlt Γ (ff :: rf))) hfr_sc
          · exact hcase_sc.trans (VRFRel.case (VRFRel.refl _ _ _)
              ⟨walk_vrfrel falseAlt Γ rf, trivial⟩) hfr_sc
        | cons trueAlt rest2 =>
          cases rest2 with
          | nil =>
            dsimp only
            split
            · rename_i ff tf hm
              exact hcase_sc.trans (case_branch2_vrfrel hm
                (walk_vrfrel falseAlt Γ (ff :: rf))
                (walk_vrfrel trueAlt Γ (tf :: rf))) hfr_sc
            · exact hcase_sc.trans (VRFRel.case (VRFRel.refl _ _ _)
                ⟨walk_vrfrel falseAlt Γ rf, walk_vrfrel trueAlt Γ rf, trivial⟩) hfr_sc
          | cons a2 rest3 =>
            exact hcase_sc.trans (VRFRel.case (VRFRel.refl _ _ _)
              (walkList_vrfrel Γ rf (falseAlt :: trueAlt :: a2 :: rest3) (fun a ha => by
                have _hlt := exprSize_lt_of_mem ha
                exact walk_vrfrel a Γ rf))) hfr_sc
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

  theorem walkList_vrfrel (Γ : List (VarId × Expr)) (rf : List RelFact) :
      ∀ (alts : List Expr), (∀ alt ∈ alts, VRFRel Γ rf alt (walk Γ rf alt)) →
        ListRel (VRFRel Γ rf) alts (walkList Γ rf alts)
    | [], _ => by rw [walkList]; trivial
    | alt :: rest, h => by
      rw [walkList]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      exact ⟨h alt (.head _), walkList_vrfrel Γ rf rest (fun a ha => h a (.tail _ ha))⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by exact Prod.Lex.left _ _ hrest

  theorem walkBindings_vrfrel (body : Expr)
      (hb : ∀ Γ' rf', VRFRel Γ' rf' body (walk Γ' rf' body)) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (rf : List RelFact),
        VRFRel Γ rf (.Let bindings body)
          (if (walkBindings Γ rf bindings).1.isEmpty then
            walk (walkBindings Γ rf bindings).2.1
              (walkBindings Γ rf bindings).2.2 body
           else
            .Let (walkBindings Γ rf bindings).1
              (walk (walkBindings Γ rf bindings).2.1
                (walkBindings Γ rf bindings).2.2 body))
    | [], Γ, rf => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact VRFRel.let_nil (hb Γ rf)
    | (x, rhs, er) :: rest, Γ, rf => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hr := walk_vrfrel rhs Γ rf
      let Γ' := (x, walk Γ rf rhs) :: dropEnvFact x Γ
      let rf' := dropRelFacts x rf
      have ih := walkBindings_vrfrel body hb rest Γ' rf'
      have hbody : VRFRel Γ' rf' (.Let rest body)
          (.Let (walkBindings Γ' rf' rest).1
            (walk (walkBindings Γ' rf' rest).2.1
              (walkBindings Γ' rf' rest).2.2 body)) := by
        cases hres : (walkBindings Γ' rf' rest).1 with
        | nil =>
          simp only [hres, List.isEmpty_nil, ↓reduceIte] at ih
          exact ih.congr_right (fun env => lowerTotalExpr_let_nil env _)
        | cons hd tl =>
          simp only [hres, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ih
          exact ih
      exact (VRFRel.let_single_drop hr hbody).congr_left
        (fun env => lowerTotalExpr_let_cons env _ _ _)
        (fun avoid => freshIn_let_cons avoid _ _ _) |>.congr_right
        (fun env => lowerTotalExpr_let_cons env _ _ _)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.Verified.ShapeFacts.VarRelFacts
end

namespace Moist.Verified.VarRelFacts

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.VarRelFacts
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.VarRelFacts

theorem simplifyVarRelFacts_refines [sv : Moist.CEK.SemVariant] (e : Moist.MIR.Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyVarRelFacts e) := by
  refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
  unfold Moist.MIR.Advanced.simplifyVarRelFacts
  dsimp only
  split
  · rename_i hws
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (walk_vrfrel _ [] []).to_factRel
  · exact mirCtxRefines_refl _

end Moist.Verified.VarRelFacts
