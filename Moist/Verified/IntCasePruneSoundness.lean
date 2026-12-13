import Lean
import Moist.MIR.Optimize.Advanced.IntCasePrune
import Moist.Verified.BranchBoundsSoundness

section
variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Integer `Case` Arm Pruning & Collapse (`pruneIntCases`)

Proves `Moist.Verified.IntCasePrune.pruneIntCases_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (pruneIntCases e)`
for every semantics variant (`C` and `E`), with zero `sorry` and zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts.IntCasePrune

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.MIR.Advanced.BranchBounds
  (IntBounds boundedIntVal dropIntBounds lookupIntBounds refineIntBounds seedBindingIntBounds)
open Moist.MIR.Advanced.IntCasePrune
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.BranchBounds
open Moist.Verified.ConstrPairReuse
  (varId_beq_false_symm envLookupT_extend_neq isNone_of_cons_isNone
   KeysBound.cons_env dropEnvFact_bound)

/-! ## Local Helpers -/

omit sv in
private theorem lowerTotalExpr_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Builtin b) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Builtin b) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, t₁, htb, ht₁, rfl⟩ := lowerTotalExpr_app_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem match_var_int_lit {α : Type _} {left right : Expr}
    {f1 : VarId → Int → Option α} {f2 : Int → VarId → Option α} {out : α}
    (h : (match left, right with
      | .Var x, .Lit (.Integer k, .AtomicType .TypeInteger) => f1 x k
      | .Lit (.Integer k, .AtomicType .TypeInteger), .Var x => f2 k x
      | _, _ => none) = some out) :
    (∃ x k, left = .Var x ∧ right = .Lit (.Integer k, .AtomicType .TypeInteger) ∧ f1 x k = some out) ∨
    (∃ k x, left = .Lit (.Integer k, .AtomicType .TypeInteger) ∧ right = .Var x ∧ f2 k x = some out) := by
  split at h
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  · cases h

private theorem evalBuiltin_vcon_of_not_passthrough {b : BuiltinFun} {c1 : Const} {v2 res : CekValue}
    (hp : ∀ args, evalBuiltinPassThrough b args = none)
    (h : evalBuiltin b [.VCon c1, v2] = some res) :
    ∃ c2 c3, v2 = .VCon c2 ∧ res = .VCon c3 ∧ evalBuiltinConst b [c1, c2] = some c3 := by
  unfold evalBuiltin at h
  rw [hp] at h
  cases v2 with
  | VCon c2 =>
    dsimp [extractConsts] at h
    cases hc : evalBuiltinConst b [c1, c2] <;> rw [hc] at h <;> cases h
    exact ⟨c2, _, rfl, rfl, hc⟩
  | _ => simp [extractConsts] at h

private theorem evalBuiltin_vcon_of_not_passthrough_left {b : BuiltinFun} {v1 : CekValue} {c2 : Const} {res : CekValue}
    (hp : ∀ args, evalBuiltinPassThrough b args = none)
    (h : evalBuiltin b [v1, .VCon c2] = some res) :
    ∃ c1 c3, v1 = .VCon c1 ∧ res = .VCon c3 ∧ evalBuiltinConst b [c1, c2] = some c3 := by
  unfold evalBuiltin at h
  rw [hp] at h
  cases v1 with
  | VCon c1 =>
    dsimp [extractConsts] at h
    cases hc : evalBuiltinConst b [c1, c2] <;> rw [hc] at h <;> cases h
    exact ⟨c1, _, rfl, rfl, hc⟩
  | _ => simp [extractConsts] at h

private theorem reaches_ret_nil_halt {w v : CekValue} (r : Reaches (.ret [] w) (.halt v)) : w = v := by
  obtain ⟨k, hk⟩ := r
  cases k with
  | zero => simp [steps] at hk
  | succ k' =>
    have hk' : steps k' (step (.ret [] w)) = .halt v := by simp only [steps] at hk; exact hk
    rw [show step (.ret [] w) = .halt w from rfl, Terminal.steps_fixed (.inr ⟨_, rfl⟩)] at hk'
    exact State.halt.inj hk'

/-! ## `IntBounds` Pruning Predicates Soundness -/

omit sv in
private theorem freshIn_case_eq (avoid : List VarId) (s : Expr) (alts : List Expr) :
    freshIn avoid (.Case s alts) = (freshIn avoid s && freshInList avoid alts) := by
  rw [freshIn]

omit sv in
private theorem freshInList_mem {avoid : List VarId} {alts : List Expr} {a : Expr}
    (h : freshInList avoid alts = true) (ha : a ∈ alts) : freshIn avoid a = true := by
  induction alts with
  | nil => cases ha
  | cons x xs ih =>
    simp only [freshInList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

omit sv in
theorem allInRangeNeq_sound : ∀ (neq : List Int) (start count : Nat),
    allInRangeNeq neq start count = true →
    ∀ k : Nat, k < count → Int.ofNat (start + k) ∈ neq
  | _, _, 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | neq, start, count + 1, h, k, hk => by
    unfold allInRangeNeq at h
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      exact List.mem_of_elem_eq_true h.1
    | succ k' =>
      have ih := allInRangeNeq_sound neq (start + 1) count h.2 k' (by omega)
      rwa [show start + 1 + k' = start + (k' + 1) by omega] at ih

omit sv in
theorem boundsImpliesOutOfRange_sound {b : IntBounds} {numAlts : Nat} {n : Int}
    (hb : b.satisfies n) (h : boundsImpliesOutOfRange b numAlts = true) :
    n < 0 ∨ Int.ofNat numAlts ≤ n := by
  obtain ⟨hlo, hhi, hneq⟩ := hb
  unfold boundsImpliesOutOfRange at h
  by_cases hzero : (numAlts == 0) = true
  · simp only [beq_iff_eq] at hzero; subst hzero
    show n < 0 ∨ (0 : Int) ≤ n; omega
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hcond
      simp only [Bool.or_eq_true] at hcond
      rcases hcond with hhi_lt | hlo_ge
      · cases bhi : b.hi with
        | none => simp [bhi] at hhi_lt
        | some hi =>
          simp only [bhi, Option.any_some, decide_eq_true_eq] at hhi_lt
          have := hhi hi bhi
          left; omega
      · cases blo : b.lo with
        | none => simp [blo] at hlo_ge
        | some lo =>
          simp only [blo, Option.any_some, decide_eq_true_eq] at hlo_ge
          have := hlo lo blo
          right; simp only [Int.ofNat_eq_natCast] at hlo_ge ⊢; omega
    · by_cases hempty : (match b.lo, b.hi with | some l, some h => decide (h < l) | _, _ => false) = true
      · exfalso
        cases blo : b.lo with
        | none => simp only [blo] at hempty; cases hempty
        | some l =>
          cases bhi : b.hi with
          | none => simp only [blo, bhi] at hempty; cases hempty
          | some hi =>
            simp only [blo, bhi, decide_eq_true_eq] at hempty
            have := hlo l blo
            have := hhi hi bhi
            omega
      · let lo := match b.lo with | some l => max 0 l | none => 0
        let hi := match b.hi with | some h => min (Int.ofNat numAlts - 1) h | none => Int.ofNat numAlts - 1
        have h' : (¬ hi < lo) →
            ((hi - lo + 1).toNat ≤ b.neq.length ∧
              allInRangeNeq b.neq lo.toNat (hi - lo + 1).toNat = true) := by
          simp only [ite_eq_left_iff, Bool.not_eq_true] at h
          intro hnot
          simpa [lo, hi] using h (Bool.eq_false_iff.mpr hempty) hnot
        by_cases hneg : n < 0
        · exact .inl hneg
        · by_cases hge : Int.ofNat numAlts ≤ n
          · exact .inr hge
          · exfalso
            have hn_ge : 0 ≤ n := Int.not_lt.mp hneg
            have hn_lt : n < Int.ofNat numAlts := Int.not_le.mp hge
            have hle_lo : lo ≤ n := by
              show (match b.lo with | some l => max 0 l | none => 0) ≤ n
              cases blo : b.lo with
              | none => exact hn_ge
              | some l => have := hlo l blo; exact Int.max_le.mpr ⟨hn_ge, this⟩
            have hle_hi : n ≤ hi := by
              show n ≤ match b.hi with | some h => min (Int.ofNat numAlts - 1) h | none => Int.ofNat numAlts - 1
              cases bhi : b.hi with
              | none => simp only [Int.ofNat_eq_natCast] at hn_lt ⊢; omega
              | some h0 =>
                have := hhi h0 bhi
                simp only [Int.ofNat_eq_natCast] at hn_lt ⊢
                exact Int.le_min.mpr ⟨by omega, this⟩
            by_cases hlt : hi < lo
            · omega
            · have ⟨hlen, h_all⟩ := h' hlt
              have hlo_nonneg : 0 ≤ lo := by
                show 0 ≤ match b.lo with | some l => max 0 l | none => 0
                cases b.lo
                · decide
                · exact Int.le_max_left 0 _
              have hk_lt : (n - lo).toNat < (hi - lo + 1).toNat := by omega
              have hmem := allInRangeNeq_sound b.neq _ _ h_all _ hk_lt
              have heq_n : Int.ofNat (lo.toNat + (n - lo).toNat) = n := by
                simp only [Int.ofNat_eq_natCast, Int.natCast_add,
                  Int.toNat_of_nonneg hlo_nonneg, Int.toNat_of_nonneg (by omega : 0 ≤ n - lo)]
                omega
              rw [heq_n] at hmem
              exact hneq n hmem rfl

omit sv in
theorem boundsExactTag?_sound {b : IntBounds} {numAlts k : Nat} {n : Int}
    (hb : b.satisfies n) (h : boundsExactTag? b numAlts = some k) :
    k < numAlts ∧ n = Int.ofNat k := by
  obtain ⟨hlo, hhi, _⟩ := hb
  unfold boundsExactTag? at h
  cases blo : b.lo <;> cases bhi : b.hi <;> simp only [blo, bhi] at h
  · cases h
  · cases h
  · cases h
  · rename_i l hi
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨rfl, hl0⟩, hlt⟩, _⟩ := hcond
      have := hlo l blo
      have := hhi l bhi
      have hnl : n = l := by omega
      subst hnl
      simp only [Int.ofNat_eq_natCast] at hlt
      exact ⟨by omega, (Int.toNat_of_nonneg hl0).symm⟩
    · cases h

omit sv in
theorem boundsImpliesNeq_sound {b : IntBounds} {c n : Int}
    (hb : b.satisfies n) (h : boundsImpliesNeq b c = true) : n ≠ c := by
  obtain ⟨hlo, hhi, hneq⟩ := hb
  unfold boundsImpliesNeq at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · cases blo : b.lo with
    | none => simp [blo] at h1
    | some l => simp [blo] at h1; have := hlo l blo; omega
  · cases bhi : b.hi with
    | none => simp [bhi] at h2
    | some hi => simp [bhi] at h2; have := hhi hi bhi; omega
  · exact hneq c (List.mem_of_elem_eq_true h3)

/-! ## `CPFacts`, `CPRel`, and Structural Combinators -/

def CPFacts (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold Produces Γ env ρ ∧ IntBoundsHold ib env ρ

theorem CPFacts.extend {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {env : List VarId} {ρ : CekEnv} {y : VarId}
    (h : CPFacts Γ ib env ρ) (hk : KeysBound Γ env)
    (hy : (envLookupT env y).isNone = true) (w : CekValue) :
    CPFacts (dropEnvFact y Γ) (dropIntBounds y ib) (y :: env) (ρ.extend w) := by
  rw [dropEnvFact_bound hk hy, dropIntBounds_bound h.2.bound hy]
  exact ⟨FactsHold.extend w h.1 (find?_none_of_unbound hk hy), h.2.extend hy w⟩

def CPRel (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds)) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env →
    FactsScoped Γ env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (CPFacts Γ ib env) t t'

theorem CPRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr}
    (h : CPRel Γ [] e e') : FactRel (fun _ => True) Produces Γ e e' := by
  intro env t _ hd hfr hk hsc hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hfr hk hsc hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, fun _ hm => by cases hm⟩⟩

theorem CPRel.refl (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds)) (e : Expr) :
    CPRel Γ ib e e :=
  fun _ t _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem CPRel.trans {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)} {e1 e2 e3 : Expr}
    (h1 : CPRel Γ ib e1 e2) (h2 : CPRel Γ ib e2 e3)
    (hfr : ∀ env, freshIn env e1 = true → freshIn env e2 = true) : CPRel Γ ib e1 e3 := by
  intro env t hd hf hk hs hlow
  obtain ⟨t2, ht2, hr1⟩ := h1 env t hd hf hk hs hlow
  obtain ⟨t3, ht3, hr2⟩ := h2 env t2 hd (hfr env hf) hk hs ht2
  exact ⟨t3, ht3, hr1.trans hr2⟩

theorem CPRel.lam_drop {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {x : VarId} {b b' : Expr}
    (h : CPRel (dropEnvFact x Γ) (dropIntBounds x ib) b b') :
    CPRel Γ ib (.Lam x b) (.Lam x b') := by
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

theorem CPRel.fix_lam_drop {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {f x : VarId} {b b' : Expr}
    (h : CPRel (dropEnvFact x (dropEnvFact f Γ))
      (dropIntBounds x (dropIntBounds f ib)) b b') :
    CPRel Γ ib (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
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
      have hib_f : dropIntBounds f ib = ib := dropIntBounds_bound hF.2.bound hf_env
      have hib_x : dropIntBounds x ib = ib := dropIntBounds_bound hF.2.bound hx_env
      rw [hΓ2, hib_f, hib_x]
      exact ⟨FactsHold.extend v₃ (FactsHold.extend v₂ (FactsHold.extend v₁ hF.1 hnone_s) hnone_f) hnone_x,
        ((hF.2.extend (by rw [hs_env]; rfl) v₁).extend hf' v₂).extend hx' v₃⟩

theorem CPRel.app {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {f f' a a' : Expr} (hf : CPRel Γ ib f f') (ha : CPRel Γ ib a a') :
    CPRel Γ ib (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hsc htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hsc hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl,
    factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)⟩

theorem CPRel.force {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)} {e e' : Expr}
    (he : CPRel Γ ib e e') : CPRel Γ ib (.Force e) (.Force e') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨te', hte', hr⟩ := he env te hd hfresh hk hsc hte
  exact ⟨.Force te', by rw [MIR.lowerTotalExpr_force, hte']; rfl, factRefines_force hr⟩

theorem CPRel.delay {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)} {e e' : Expr}
    (he : CPRel Γ ib e e') : CPRel Γ ib (.Delay e) (.Delay e') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨te', hte', hr⟩ := he env te hd hfresh hk hsc hte
  exact ⟨.Delay te', by rw [MIR.lowerTotalExpr_delay, hte']; rfl,
    factRefines_delay (MIR.lowerTotalExpr_closedAt hte) (MIR.lowerTotalExpr_closedAt hte') hr⟩

private theorem stepList_cprel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {env : List VarId} (hd : EnvDistinct env) (hk : KeysBound Γ env) (hsc : FactsScoped Γ env) :
    ∀ {as as' : List Expr} {tas : List Term},
      ListRel (CPRel Γ ib) as as' →
      freshInList env as = true →
      MIR.lowerTotalExprList env as = some tas →
      ∃ tas', MIR.lowerTotalExprList env as' = some tas' ∧
        ListRel (FactRefines env.length (CPFacts Γ ib env)) tas tas'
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
        obtain ⟨trest', htrest', hrr⟩ := stepList_cprel hd hk hsc hrel.2 hfr_l.2 hrest
        exact ⟨ta1' :: trest', by rw [MIR.lowerTotalExprList_cons, hta1', htrest']; rfl, ⟨hr1, hrr⟩⟩

theorem CPRel.constr {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {tag : Nat} {fs fs' : List Expr} (hfs : ListRel (CPRel Γ ib) fs fs') :
    CPRel Γ ib (.Constr tag fs) (.Constr tag fs') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hts : MIR.lowerTotalExprList env fs with
  | none => rw [hts] at hlow; cases hlow
  | some tfs =>
    rw [hts] at hlow; cases hlow
    obtain ⟨tfs', htfs', hrfs⟩ := stepList_cprel hd hk hsc hfs hfresh hts
    exact ⟨.Constr tag tfs', by rw [MIR.lowerTotalExpr_constr_of_list, htfs']; rfl,
      factRefines_constr hrfs (lowerTotalExprList_closedAtList hts) (lowerTotalExprList_closedAtList htfs')⟩

theorem CPRel.case {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {s s' : Expr} {alts alts' : List Expr}
    (hs : CPRel Γ ib s s') (halts : ListRel (CPRel Γ ib) alts alts') :
    CPRel Γ ib (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hrs⟩ := hs env ts hd hfresh.1 hk hsc hts
  obtain ⟨talts', htalts', hralts⟩ := stepList_cprel hd hk hsc halts hfresh.2 htalts
  exact ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl,
    factRefines_case hrs hralts (MIR.lowerTotalExpr_closedAt hts') (lowerTotalExprList_closedAtList htalts)⟩

theorem CPRel.let_nil {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {b b' : Expr} (h : CPRel Γ ib b b') :
    CPRel Γ ib (.Let [] b) b' := by
  intro env t hd hfresh hk hsc hlow
  rw [freshIn_let_nil] at hfresh
  rw [lowerTotalExpr_let_nil] at hlow
  exact h env t hd hfresh hk hsc hlow

theorem CPRel.congr_left {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {e₀ e e' : Expr} (h : CPRel Γ ib e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : CPRel Γ ib e e' := by
  intro env t hd hf hk hsc ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hsc ht

theorem CPRel.congr_right {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {e e₀ e' : Expr} (h : CPRel Γ ib e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : CPRel Γ ib e e' := by
  intro env t hd hf hk hsc ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hsc ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem CPRel.let_single_seed {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {x : VarId} {r r' b b' : Expr} {er : Bool}
    (hr : CPRel Γ ib r r')
    (hb : CPRel ((x, r') :: dropEnvFact x Γ)
      (match seedBindingIntBounds (dropEnvFact x Γ) (dropIntBounds x ib) r' with
        | some bd => (x, bd) :: dropIntBounds x ib
        | none => dropIntBounds x ib)
      b b') :
    CPRel Γ ib (.Let [(x, r, er)] b) (.Let [(x, r', er)] b') := by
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
  have body : FactRefines env.length (CPFacts Γ ib env)
      (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    have hib1 : dropIntBounds x ib = ib := dropIntBounds_bound hF.2.bound hx
    rw [hΓ, hib1]
    have hF_base : FactsHold Produces ((x, r') :: Γ) (x :: env) (ρ.extend v) :=
      FactsHold.push hF.1 ⟨tr', htr', hv⟩
    refine ⟨hF_base, ?_⟩
    cases hseed : seedBindingIntBounds Γ ib r' with
    | none => exact hF.2.extend hx v
    | some bd =>
      obtain ⟨n, rfl, hsat⟩ := seedBindingIntBounds_sound hseed hF.1 hF.2 hd htr' hv
      refine (hF.2.extend hx (.VCon (.Integer n))).add ?_
      exact ⟨0, n, by simp [envLookupT_cons, varId_beq_self], rfl, hsat⟩
  have rhs : FactRefines env.length (CPFacts Γ ib env)
      (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  exact rhs.trans body

/-! ## Comparison `Case` Refinement Soundness -/

theorem matchIntCaseScrutinee_sound {Γ : List (VarId × Expr)} {scrut : Expr}
    {ref : IntCaseBranchRefinement} (hm : matchIntCaseScrutinee Γ scrut = some ref)
    {env : List VarId} {ρ : CekEnv} {tscrut : Term} {bv : Bool}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env scrut = some tscrut)
    (hv : Halts ρ tscrut (.VCon (.Bool bv))) :
    match ref with
    | .intCmp x falseDelta trueDelta =>
      ∃ ix : Nat, ∃ n : Int,
        envLookupT env x = some ix ∧ ρ.lookup (ix + 1) = some (.VCon (.Integer n)) ∧
        (if bv then trueDelta else falseDelta).satisfies n := by
  cases scrut with
  | App f right =>
    cases f with
    | App cmp left =>
      unfold matchIntCaseScrutinee at hm
      obtain ⟨tf1, tright, htf1, hright, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨tcmp, tleft, hcmp, hleft, rfl⟩ := lowerTotalExpr_app_some htf1
      have var_eval : ∀ (x : VarId) {t : Term} {v : CekValue},
          lowerTotalExpr env (.Var x) = some t → Halts ρ t v →
          ∃ ix, envLookupT env x = some ix ∧ ρ.lookup (ix + 1) = some v := by
        intro x t v htx hvx
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htx
        have r := reaches_halt_of_step (by simp) hvx
        simp only [step] at r
        cases hlook : ρ.lookup (ix + 1) with
        | none => rw [hlook] at r; exact absurd r (fun he => halt_not_error he ⟨0, rfl⟩)
        | some w =>
          rw [hlook] at r; dsimp only at r
          obtain rfl := reaches_ret_nil_halt r
          exact ⟨ix, hix, hlook⟩
      dsimp only at hm
      cases hres : resolveHead 64 Γ cmp <;> rw [hres] at hm <;> try cases hm
      rename_i bf
      cases bf with
      | EqualsInteger =>
        obtain ⟨vl, vr, hvl, hvr, heval⟩ :=
          eval_binary_builtin_app hres rfl hfacts hd hcmp hleft hright hv
        dsimp only at hm
        rcases match_var_int_lit hm with ⟨x, k, rfl, rfl, hp⟩ | ⟨k, x, rfl, rfl, hp⟩
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hleft hvl
          rw [lowerTotalExpr_lit] at hright; cases hright
          rw [halts_constant hvr] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Integer n =>
            dsimp [evalBuiltinConst] at hc; cases hc
            refine ⟨ix, n, hix, hlook, ?_⟩
            cases hbeq : (n == k)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact IntBounds.satisfies_ne (by intro heq; rw [heq] at hbeq; simp at hbeq)
            · simp only [↓reduceIte]
              exact IntBounds.satisfies_exact (beq_iff_eq.mp hbeq)
          | _ => cases hc
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hright hvr
          rw [lowerTotalExpr_lit] at hleft; cases hleft
          rw [halts_constant hvl] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough_left (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Integer n =>
            dsimp [evalBuiltinConst] at hc; cases hc
            refine ⟨ix, n, hix, hlook, ?_⟩
            cases hbeq : (k == n)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact IntBounds.satisfies_ne (by intro heq; rw [heq] at hbeq; simp at hbeq)
            · simp only [↓reduceIte]
              exact IntBounds.satisfies_exact (beq_iff_eq.mp hbeq).symm
          | _ => cases hc
      | LessThanInteger =>
        obtain ⟨vl, vr, hvl, hvr, heval⟩ :=
          eval_binary_builtin_app hres rfl hfacts hd hcmp hleft hright hv
        dsimp only at hm
        rcases match_var_int_lit hm with ⟨x, k, rfl, rfl, hp⟩ | ⟨k, x, rfl, rfl, hp⟩
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hleft hvl
          rw [lowerTotalExpr_lit] at hright; cases hright
          rw [halts_constant hvr] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Integer n =>
            dsimp [evalBuiltinConst] at hc
            split at hc <;> cases hc
            refine ⟨ix, n, hix, hlook, ?_⟩
            by_cases hlt : (n : Int) < k
            · simp only [hlt, decide_true, ↓reduceIte]
              exact IntBounds.satisfies_le (Int.le_sub_one_of_lt hlt)
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact IntBounds.satisfies_ge (Int.not_lt.mp hlt)
          | _ => cases hc
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hright hvr
          rw [lowerTotalExpr_lit] at hleft; cases hleft
          rw [halts_constant hvl] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough_left (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Integer n =>
            dsimp [evalBuiltinConst] at hc
            split at hc <;> cases hc
            refine ⟨ix, n, hix, hlook, ?_⟩
            by_cases hlt : k < (n : Int)
            · simp only [hlt, decide_true, ↓reduceIte]
              exact IntBounds.satisfies_ge (Int.add_one_le_of_lt hlt)
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact IntBounds.satisfies_le (Int.not_lt.mp hlt)
          | _ => cases hc
      | LessThanEqualsInteger =>
        obtain ⟨vl, vr, hvl, hvr, heval⟩ :=
          eval_binary_builtin_app hres rfl hfacts hd hcmp hleft hright hv
        dsimp only at hm
        rcases match_var_int_lit hm with ⟨x, k, rfl, rfl, hp⟩ | ⟨k, x, rfl, rfl, hp⟩
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hleft hvl
          rw [lowerTotalExpr_lit] at hright; cases hright
          rw [halts_constant hvr] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Integer n =>
            dsimp [evalBuiltinConst] at hc
            split at hc <;> cases hc
            refine ⟨ix, n, hix, hlook, ?_⟩
            by_cases hle : (n : Int) ≤ k
            · simp only [hle, decide_true, ↓reduceIte]; exact IntBounds.satisfies_le hle
            · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact IntBounds.satisfies_ge (Int.add_one_le_of_lt (Int.not_le.mp hle))
          | _ => cases hc
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hright hvr
          rw [lowerTotalExpr_lit] at hleft; cases hleft
          rw [halts_constant hvl] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough_left (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Integer n =>
            dsimp [evalBuiltinConst] at hc
            split at hc <;> cases hc
            refine ⟨ix, n, hix, hlook, ?_⟩
            by_cases hle : k ≤ (n : Int)
            · simp only [hle, decide_true, ↓reduceIte]; exact IntBounds.satisfies_ge hle
            · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact IntBounds.satisfies_le (Int.le_sub_one_of_lt (Int.not_le.mp hle))
          | _ => cases hc
      | _ => simp at hm
    | _ => simp [matchIntCaseScrutinee] at hm
  | _ => simp [matchIntCaseScrutinee] at hm

theorem matchIntCaseScrutinee_returns_bool {Γ : List (VarId × Expr)} {scrut : Expr}
    {ref : IntCaseBranchRefinement} (hm : matchIntCaseScrutinee Γ scrut = some ref)
    {env : List VarId} {ρ : CekEnv} {tscrut : Term} {v : CekValue}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env scrut = some tscrut) (hv : Halts ρ tscrut v) :
    ∃ bv : Bool, v = .VCon (.Bool bv) := by
  cases scrut with
  | App f right =>
    cases f with
    | App cmp left =>
      unfold matchIntCaseScrutinee at hm
      dsimp only at hm
      obtain ⟨tf1, tright, htf1, hright, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨tcmp, tleft, hcmp, hleft, rfl⟩ := lowerTotalExpr_app_some htf1
      cases hres : resolveHead 64 Γ cmp with
      | Builtin bf =>
        rw [hres] at hm
        have hbin : booleanBuiltin bf = true ∧ expectedArgs bf = .more .argV (.one .argV) := by
          cases bf <;> simp at hm ⊢ <;> exact ⟨rfl, rfl⟩
        obtain ⟨vl, vr, _, _, heval⟩ :=
          eval_binary_builtin_app hres hbin.2 hfacts hd hcmp hleft hright hv
        exact booleanBuiltin_result hbin.1 (by simp [hbin.2, valueArity]) heval
      | _ => rw [hres] at hm; cases hm
    | _ => simp [matchIntCaseScrutinee] at hm
  | _ => simp [matchIntCaseScrutinee] at hm

theorem case_branch1_cprel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {scrut falseAlt falseAlt' : Expr} {x : VarId} {falseDelta trueDelta : IntBounds}
    (hm : matchIntCaseScrutinee Γ scrut = some (.intCmp x falseDelta trueDelta))
    (hfalse : CPRel Γ (refineIntBounds x falseDelta ib) falseAlt falseAlt') :
    CPRel Γ ib (.Case scrut [falseAlt]) (.Case scrut [falseAlt']) := by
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
    refine ⟨.Case tscrut [tfalse'], by { rw [MIR.lowerTotalExpr_case_of_list, htscrut,
      MIR.lowerTotalExprList_cons, htf', MIR.lowerTotalExprList_nil]; rfl }, ?_⟩
    intro ρ π henv hlen hπ hF
    apply obsRefines_of_step
    show ObsRefines (.compute (.caseScrutinee [tfalse] ρ :: π) ρ tscrut)
      (.compute (.caseScrutinee [tfalse'] ρ :: π) ρ tscrut)
    refine obsRefines_trans (obsRefines_refl _) ?_
    apply obsRefines_of_continuation
    intro v hv
    obtain ⟨bv, rfl⟩ := matchIntCaseScrutinee_returns_bool hm hF.1 hd htscrut hv
    cases bv
    · have hsnd := matchIntCaseScrutinee_sound hm hF.1 hd htscrut hv
      have h1 : steps 1 (.ret (.caseScrutinee [tfalse] ρ :: π) (.VCon (.Bool false))) =
          .compute π ρ tfalse := by simp [steps, step, constToTagAndFields]
      have h2 : steps 1 (.ret (.caseScrutinee [tfalse'] ρ :: π) (.VCon (.Bool false))) =
          .compute π ρ tfalse' := by simp [steps, step, constToTagAndFields]
      exact obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩
        (hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.refine hsnd⟩)
    · have h1 : steps 1 (.ret (.caseScrutinee [tfalse] ρ :: π) (.VCon (.Bool true))) = .error := by
        simp [steps, step, constToTagAndFields]
      have h2 : steps 1 (.ret (.caseScrutinee [tfalse'] ρ :: π) (.VCon (.Bool true))) = .error := by
        simp [steps, step, constToTagAndFields]
      exact obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ (obsRefines_refl _)

theorem case_branch2_cprel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {scrut falseAlt falseAlt' trueAlt trueAlt' : Expr}
    {x : VarId} {falseDelta trueDelta : IntBounds}
    (hm : matchIntCaseScrutinee Γ scrut = some (.intCmp x falseDelta trueDelta))
    (hfalse : CPRel Γ (refineIntBounds x falseDelta ib) falseAlt falseAlt')
    (htrue : CPRel Γ (refineIntBounds x trueDelta ib) trueAlt trueAlt') :
    CPRel Γ ib (.Case scrut [falseAlt, trueAlt]) (.Case scrut [falseAlt', trueAlt']) := by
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
      obtain ⟨bv, rfl⟩ := matchIntCaseScrutinee_returns_bool hm hF.1 hd htscrut hv
      have hsnd := matchIntCaseScrutinee_sound hm hF.1 hd htscrut hv
      cases bv
      · have h1 : steps 1 (.ret (.caseScrutinee [tfalse, ttrue] ρ :: π) (.VCon (.Bool false))) =
            .compute π ρ tfalse := by simp [steps, step, constToTagAndFields]
        have h2 : steps 1 (.ret (.caseScrutinee [tfalse', ttrue'] ρ :: π) (.VCon (.Bool false))) =
            .compute π ρ tfalse' := by simp [steps, step, constToTagAndFields]
        exact obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩
          (hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.refine hsnd⟩)
      · have h1 : steps 1 (.ret (.caseScrutinee [tfalse, ttrue] ρ :: π) (.VCon (.Bool true))) =
            .compute π ρ ttrue := by simp [steps, step, constToTagAndFields]
        have h2 : steps 1 (.ret (.caseScrutinee [tfalse', ttrue'] ρ :: π) (.VCon (.Bool true))) =
            .compute π ρ ttrue' := by simp [steps, step, constToTagAndFields]
        exact obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩
          (hrtrue ρ π henv hlen hπ ⟨hF.1, hF.2.refine hsnd⟩)

/-! ## Rules 1, 2, 3 & Arm-Tag Propagation Soundness -/

omit sv in
private theorem lookup_or_top_satisfies {ib : List (VarId × IntBounds)}
    {env : List VarId} {ρ : CekEnv} {x : VarId} {ix : Nat} {n : Int}
    (hib : IntBoundsHold ib env ρ)
    (hix : envLookupT env x = some ix)
    (hlook : ρ.lookup (ix + 1) = some (.VCon (.Integer n))) :
    ((lookupIntBounds ib x).getD {}).satisfies n := by
  cases hl : lookupIntBounds ib x with
  | none => exact IntBounds.satisfies_top n
  | some b0 =>
    obtain ⟨iy, ny, hiy, hlooky, hsat⟩ := lookupIntBounds_holds hib hl
    rw [hix] at hiy; cases hiy
    rw [hlook] at hlooky; cases hlooky
    exact hsat

private theorem isKnownInteger_sound {Γ : List (VarId × Expr)} {e : Expr}
    {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue}
    (hk : isKnownInteger Γ e = true)
    (hF : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    ∃ n : Int, v = .VCon (.Integer n) := by
  unfold isKnownInteger at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with hk1 | hk2
  · exact knownInteger_sound (fun _ _ _ _ hp => hp) 64 Γ e hk1 hF hd hlow hv
  · obtain ⟨n, rfl, _⟩ :=
      boundedIntVal_sound (fun _ _ _ _ hp => hp) 64 Γ e hk2 hF hd hlow hv
    exact ⟨n, rfl⟩

/-- Rule 1: `Case (.Var x) alts ⟶ .Error` when `intBounds` implies `x < 0 ∨ x ≥ alts.length`. -/
theorem case_var_int_out_of_range_cprel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {x : VarId} {alts : List Expr}
    (hknown : isKnownInteger Γ (.Var x) = true)
    (hoor : boundsImpliesOutOfRange ((lookupIntBounds ib x).getD {}) alts.length = true) :
    CPRel Γ ib (.Case (.Var x) alts) .Error := by
  intro env t hd _ _ _ hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hlen := (lowerTotalExprList_index htalts).1
  refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
    (by have := envLookupT_bound env x ix hix; omega)
  obtain ⟨n, rfl⟩ := isKnownInteger_sound hknown hF.1 hd
    (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
  have hsat := lookup_or_top_satisfies hF.2 hix hw
  rcases boundsImpliesOutOfRange_sound hsat hoor with hneg | hge
  · have hn : ¬ n ≥ 0 := Int.not_le.mpr hneg
    have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
      simp [steps, step, hw, constToTagAndFields, hn]
    exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 1 rfl) (obsRefines_refl _)
  · by_cases hn : n ≥ 0
    · have hnone : talts[n.toNat]? = none := by
        rw [List.getElem?_eq_none_iff]
        simp only [Int.ofNat_eq_natCast] at hge
        omega
      have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
        simp [steps, step, hw, constToTagAndFields, hn, hnone]
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 1 rfl) (obsRefines_refl _)
    · have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
        simp [steps, step, hw, constToTagAndFields, hn]
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 1 rfl) (obsRefines_refl _)

/-- Rule 2: `Case (.Var x) alts ⟶ alt'` when `intBounds` implies `x == Int.ofNat k`. -/
theorem case_var_int_exact_cprel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {x : VarId} {alts : List Expr} {k : Nat} {alt alt' : Expr}
    (hknown : isKnownInteger Γ (.Var x) = true)
    (hex : boundsExactTag? ((lookupIntBounds ib x).getD {}) alts.length = some k)
    (hget : alts[k]? = some alt)
    (halt : CPRel Γ ib alt alt') :
    CPRel Γ ib (.Case (.Var x) alts) alt' := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  have hidx := lowerTotalExprList_index htalts
  have hk_lt : k < talts.length := by
    rw [hidx.1]; exact (List.getElem?_eq_some_iff.mp hget).1
  have htalt_eq : talts[k]? = some talts[k] := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
  have hlow_alt : lowerTotalExpr env alt = some talts[k] :=
    hidx.2 k alt talts[k] hget htalt_eq
  have hf_alt : freshIn env alt = true :=
    freshInList_mem hfresh.2 (List.mem_of_getElem? hget)
  obtain ⟨talt', htalt', hr_alt⟩ := halt env talts[k] hd hf_alt hk hsc hlow_alt
  refine ⟨talt', htalt', ?_⟩
  intro ρ π henv hlenρ hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
    (by have := envLookupT_bound env x ix hix; omega)
  obtain ⟨n, rfl⟩ := isKnownInteger_sound hknown hF.1 hd
    (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
  have hsat := lookup_or_top_satisfies hF.2 hix hw
  obtain ⟨_, rfl⟩ := boundsExactTag?_sound hsat hex
  have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .compute π ρ talts[k] := by
    simp [steps, step, hw, constToTagAndFields, htalt_eq]
  exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_refl _) (hr_alt ρ π henv hlenρ hπ hF)

/-- Rule 3 + Arm Tag Refinement relation over `Case (.Var x) alts`. -/
def IntCaseAltsRel (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (x : VarId) (b : IntBounds) : Nat → List Expr → List Expr → Prop
  | _, [], [] => True
  | _, [], _ :: _ => False
  | _, _ :: _, [] => False
  | tag, a :: as, a' :: as' =>
    (if boundsImpliesNeq b (Int.ofNat tag) then a' = .Error
     else CPRel Γ (refineIntBounds x (IntBounds.exact (Int.ofNat tag)) ib) a a') ∧
    IntCaseAltsRel Γ ib x b (tag + 1) as as'

theorem IntCaseAltsRel.lowerList {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {x : VarId} {b : IntBounds} :
    ∀ {idx : Nat} {alts alts' : List Expr} {env : List VarId} {talts : List Term},
      IntCaseAltsRel Γ ib x b idx alts alts' →
      EnvDistinct env → freshInList env alts = true →
      KeysBound Γ env → FactsScoped Γ env →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env alts' = some talts' ∧ talts.length = talts'.length ∧
        ∀ (k : Nat) (ta ta' : Term), talts[k]? = some ta → talts'[k]? = some ta' →
          (boundsImpliesNeq b (Int.ofNat (idx + k)) = true → ta' = .Error) ∧
          (boundsImpliesNeq b (Int.ofNat (idx + k)) = false →
            FactRefines env.length
              (CPFacts Γ (refineIntBounds x (IntBounds.exact (Int.ofNat (idx + k))) ib) env) ta ta')
  | _, [], [], env, talts, _, _, _, _, _, hlow => by
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, rfl, fun _ _ _ hta _ => by simp at hta⟩
  | _, [], _ :: _, _, _, h, _, _, _, _, _ => False.elim h
  | _, _ :: _, [], _, _, h, _, _, _, _, _ => False.elim h
  | idx, a :: as, a' :: as', env, talts, hrel, hd, hfresh, hk, hsc, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases has : MIR.lowerTotalExprList env as with
      | none => rw [ha, has] at hlow; cases hlow
      | some tas =>
        rw [ha, has] at hlow; cases hlow
        obtain ⟨tas', htas', hlen, hrest⟩ :=
          IntCaseAltsRel.lowerList hrel.2 hd hfresh.2 hk hsc has
        by_cases hneq : boundsImpliesNeq b (Int.ofNat idx) = true
        · have ha'_eq : a' = .Error := by
            have h1 := hrel.1
            rw [if_pos hneq] at h1
            exact h1
          subst ha'_eq
          refine ⟨.Error :: tas', by rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_error, htas']; rfl,
            by simp [hlen], fun k t₁ t₂ ht₁ ht₂ => ?_⟩
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ht₁ ht₂
            subst ht₁ ht₂
            refine ⟨fun _ => rfl, fun hfalse => ?_⟩
            simp only [Nat.add_zero, Int.ofNat_eq_natCast] at hfalse
            have hneq' : boundsImpliesNeq b ↑idx = true := by
              simpa only [Int.ofNat_eq_natCast] using hneq
            rw [hneq'] at hfalse; cases hfalse
          | succ k =>
            simp only [List.getElem?_cons_succ] at ht₁ ht₂
            have hadd : idx + (k + 1) = (idx + 1) + k := by omega
            rw [hadd]
            exact hrest k t₁ t₂ ht₁ ht₂
        · have hneq_false : boundsImpliesNeq b (Int.ofNat idx) = false := by
            cases hb : boundsImpliesNeq b (Int.ofNat idx) <;> simp_all
          have hrel_a : CPRel Γ (refineIntBounds x (IntBounds.exact (Int.ofNat idx)) ib) a a' := by
            have h1 := hrel.1
            simp only [hneq_false, Bool.false_eq_true, ↓reduceIte] at h1
            exact h1
          obtain ⟨ta', hta', hra⟩ := hrel_a env ta hd hfresh.1 hk hsc ha
          refine ⟨ta' :: tas', by rw [MIR.lowerTotalExprList_cons, hta', htas']; rfl,
            by simp [hlen], fun k t₁ t₂ ht₁ ht₂ => ?_⟩
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ht₁ ht₂
            subst ht₁ ht₂
            refine ⟨fun htrue => ?_, fun _ => by simpa using hra⟩
            simp only [Nat.add_zero, Int.ofNat_eq_natCast] at htrue
            have hneq' : boundsImpliesNeq b ↑idx = false := by
              simpa only [Int.ofNat_eq_natCast] using hneq_false
            rw [hneq'] at htrue; cases htrue
          | succ k =>
            simp only [List.getElem?_cons_succ] at ht₁ ht₂
            have hadd : idx + (k + 1) = (idx + 1) + k := by omega
            rw [hadd]
            exact hrest k t₁ t₂ ht₁ ht₂

/-- Rule 3 + Arm Tag Refinement soundness. -/
theorem case_var_int_alts_cprel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {x : VarId} {alts alts' : List Expr}
    (hknown : isKnownInteger Γ (.Var x) = true)
    (halts : IntCaseAltsRel Γ ib x ((lookupIntBounds ib x).getD {}) 0 alts alts') :
    CPRel Γ ib (.Case (.Var x) alts) (.Case (.Var x) alts') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  obtain ⟨talts', htalts', hlen, hdisp⟩ :=
    IntCaseAltsRel.lowerList halts hd hfresh.2 hk hsc htalts
  refine ⟨.Case (.Var (ix + 1)) talts', by
    rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, htalts']; rfl, ?_⟩
  intro ρ π henv hlenρ hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
    (by have := envLookupT_bound env x ix hix; omega)
  obtain ⟨n, rfl⟩ := isKnownInteger_sound hknown hF.1 hd
    (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
  have hsat := lookup_or_top_satisfies hF.2 hix hw
  by_cases hn : n ≥ 0
  · cases hget : talts[n.toNat]? with
    | none =>
      have hget' : talts'[n.toNat]? = none := by
        rw [List.getElem?_eq_none_iff] at hget ⊢; omega
      have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
        simp [steps, step, hw, constToTagAndFields, hn, hget]
      have ht : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts')) = .error := by
        simp [steps, step, hw, constToTagAndFields, hn, hget']
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 3 ht) (obsRefines_refl _)
    | some ta =>
      have hlt' : n.toNat < talts'.length := by
        rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
      have hget' : talts'[n.toNat]? = some talts'[n.toNat] :=
        List.getElem?_eq_some_iff.mpr ⟨hlt', rfl⟩
      have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .compute π ρ ta := by
        simp [steps, step, hw, constToTagAndFields, hn, hget]
      have ht : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts')) =
          .compute π ρ talts'[n.toNat] := by
        simp [steps, step, hw, constToTagAndFields, hn, hget']
      have heqn : Int.ofNat n.toNat = n := Int.toNat_of_nonneg hn
      have hneq_false : boundsImpliesNeq ((lookupIntBounds ib x).getD {}) (Int.ofNat (0 + n.toNat)) = false := by
        cases hb : boundsImpliesNeq ((lookupIntBounds ib x).getD {}) (Int.ofNat (0 + n.toNat)) with
        | false => rfl
        | true =>
          exfalso
          have hne := boundsImpliesNeq_sound hsat hb
          simp only [Nat.zero_add] at hne
          exact hne heqn.symm
      have href := (hdisp n.toNat ta talts'[n.toNat] hget hget').2 hneq_false
      simp only [Nat.zero_add] at href
      have hw' : ρ.lookup (ix + 1) = some (.VCon (.Integer (Int.ofNat n.toNat))) := by
        rw [heqn]; exact hw
      have hFx : CPFacts Γ (refineIntBounds x (IntBounds.exact (Int.ofNat n.toNat)) ib) env ρ :=
        ⟨hF.1, hF.2.refine ⟨ix, Int.ofNat n.toNat, hix, hw', IntBounds.satisfies_exact rfl⟩⟩
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 3 ht)
        (href ρ π henv hlenρ hπ hFx)
  · have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
      simp [steps, step, hw, constToTagAndFields, hn]
    have ht : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts')) = .error := by
      simp [steps, step, hw, constToTagAndFields, hn]
    exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 3 ht) (obsRefines_refl _)

/-! ## Freshness Preservation & Walk Soundness -/

omit sv in
mutual
  theorem walk_fresh : ∀ (e : Expr) (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (avoid : List VarId),
      freshIn avoid e = true → freshIn avoid (walk Γ ib e) = true
    | .Var _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Lit _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Builtin _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Error, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Lam x b, Γ, ib, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, walk_fresh b _ _ (x :: avoid) h.2⟩
    | .Fix f b, Γ, ib, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, walk_fresh b _ _ (f :: avoid) h.2⟩
    | .App f a, Γ, ib, avoid, h => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨walk_fresh f Γ ib avoid h.1, walk_fresh a Γ ib avoid h.2⟩
    | .Force b, Γ, ib, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn] at h ⊢
      exact walk_fresh b Γ ib avoid h
    | .Delay b, Γ, ib, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn] at h ⊢
      exact walk_fresh b Γ ib avoid h
    | .Constr tag fields, Γ, ib, avoid, h => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn] at h ⊢
      exact walkList_fresh fields Γ ib avoid h
    | .Let bindings body, Γ, ib, avoid, h => by
      rw [walk.eq_def]; dsimp only
      exact walkBindings_fresh body (fun Γ' ib' av h' => walk_fresh body Γ' ib' av h')
        bindings Γ ib avoid h
    | .Case scrut alts, Γ, ib, avoid, h => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn, Bool.and_eq_true] at h
      have hs := walk_fresh scrut Γ ib avoid h.1
      cases hsw : walk Γ ib scrut with
      | Var x =>
        dsimp only
        split
        · split
          · simp [freshIn]
          · split
            · rename_i k hex
              split
              · rename_i alt hget
                have _hmem : alt ∈ alts := List.mem_of_getElem? hget
                exact walk_fresh alt Γ ib avoid (freshInList_mem h.2 _hmem)
              · simp [freshIn]
            · rw [freshIn_case_eq]
              simp only [Bool.and_eq_true]
              rw [hsw] at hs
              exact ⟨hs, walkIntCaseAlts_fresh alts Γ ib x 0 _ avoid h.2⟩
        · rw [freshIn_case_eq]
          simp only [Bool.and_eq_true]
          rw [hsw] at hs
          exact ⟨hs, walkList_fresh alts Γ ib avoid h.2⟩
      | _ =>
        dsimp only
        rw [hsw] at hs
        cases alts with
        | nil =>
          dsimp only
          rw [freshIn_case_eq]
          simp only [Bool.and_eq_true, walkList, freshInList, and_true]
          exact hs
        | cons falseAlt rest =>
          cases rest with
          | nil =>
            simp only [freshInList, Bool.and_true] at h
            dsimp only
            split
            · rw [freshIn_case_eq]
              simp only [freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2⟩
            · rw [freshIn_case_eq]
              simp only [freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2⟩
          | cons trueAlt rest2 =>
            cases rest2 with
            | nil =>
              simp only [freshInList, Bool.and_eq_true, Bool.and_true] at h
              dsimp only
              split
              · rw [freshIn_case_eq]
                simp only [freshInList, Bool.and_eq_true, Bool.and_true]
                exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2.1, walk_fresh trueAlt _ _ avoid h.2.2⟩
              · rw [freshIn_case_eq]
                simp only [freshInList, Bool.and_eq_true, Bool.and_true]
                exact ⟨hs, walk_fresh falseAlt _ _ avoid h.2.1, walk_fresh trueAlt _ _ avoid h.2.2⟩
            | cons a2 rest3 =>
              dsimp only
              rw [freshIn_case_eq]
              simp only [Bool.and_eq_true]
              exact ⟨hs, walkList_fresh (falseAlt :: trueAlt :: a2 :: rest3) Γ ib avoid h.2⟩
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  theorem walkList_fresh : ∀ (alts : List Expr) (Γ : List (VarId × Expr))
      (ib : List (VarId × IntBounds)) (avoid : List VarId),
      freshInList avoid alts = true → freshInList avoid (walkList Γ ib alts) = true
    | [], _, _, _, h => by unfold walkList; exact h
    | alt :: rest, Γ, ib, avoid, h => by
      rw [walkList]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      simp only [freshInList, Bool.and_eq_true] at h ⊢
      exact ⟨walk_fresh alt Γ ib avoid h.1, walkList_fresh rest Γ ib avoid h.2⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
         rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem walkIntCaseAlts_fresh : ∀ (alts : List Expr) (Γ : List (VarId × Expr))
      (ib : List (VarId × IntBounds)) (x : VarId) (tag : Nat) (b : IntBounds)
      (avoid : List VarId),
      freshInList avoid alts = true →
      freshInList avoid (walkIntCaseAlts Γ ib x tag b alts) = true
    | [], _, _, _, _, _, _, h => by unfold walkIntCaseAlts; exact h
    | alt :: rest, Γ, ib, x, tag, b, avoid, h => by
      rw [walkIntCaseAlts]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      simp only [freshInList, Bool.and_eq_true] at h ⊢
      constructor
      · dsimp only
        split
        · simp [freshIn]
        · exact walk_fresh alt _ _ avoid h.1
      · exact walkIntCaseAlts_fresh rest Γ ib x (tag + 1) b avoid h.2
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
         rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem walkBindings_fresh (body : Expr)
      (hb : ∀ Γ' ib' av, freshIn av body = true → freshIn av (walk Γ' ib' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (ib : List (VarId × IntBounds)) (avoid : List VarId),
        freshIn avoid (.Let bindings body) = true →
        freshIn avoid (if (walkBindings Γ ib bindings).1.isEmpty then
          walk (walkBindings Γ ib bindings).2.1 (walkBindings Γ ib bindings).2.2 body
        else .Let (walkBindings Γ ib bindings).1
          (walk (walkBindings Γ ib bindings).2.1 (walkBindings Γ ib bindings).2.2 body)) = true
    | [], Γ, ib, avoid, h => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [freshIn_let_nil] at h
      exact hb Γ ib avoid h
    | (x, rhs, er) :: rest, Γ, ib, avoid, h => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [freshIn_let_cons, freshIn_let_single] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨⟨hfr, hx⟩, hrest⟩ := h
      have hr' := walk_fresh rhs Γ ib avoid hfr
      let Γ1 := dropEnvFact x Γ
      let ib1 := dropIntBounds x ib
      let Γ' := (x, walk Γ ib rhs) :: Γ1
      let ib' := match seedBindingIntBounds Γ1 ib1 (walk Γ ib rhs) with
        | some b => (x, b) :: ib1
        | none => ib1
      have ih := walkBindings_fresh body hb rest Γ' ib' (x :: avoid) hrest
      refine ⟨⟨hr', hx⟩, ?_⟩
      change freshIn (x :: avoid) (Expr.Let (walkBindings Γ' ib' rest).1
        (walk (walkBindings Γ' ib' rest).2.1 (walkBindings Γ' ib' rest).2.2 body)) = true
      cases hres : (walkBindings Γ' ib' rest).1 with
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

theorem listRel_cp_refl (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds)) :
    ∀ (as : List Expr), ListRel (CPRel Γ ib) as as
  | [] => trivial
  | a :: as => ⟨CPRel.refl Γ ib a, listRel_cp_refl Γ ib as⟩

set_option linter.unusedVariables false in
mutual
  theorem walk_cprel :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds)),
        CPRel Γ ib e (walk Γ ib e)
    | .Var _, _, _ => by rw [walk.eq_def]; exact CPRel.refl _ _ _
    | .Lit _, _, _ => by rw [walk.eq_def]; exact CPRel.refl _ _ _
    | .Builtin _, _, _ => by rw [walk.eq_def]; exact CPRel.refl _ _ _
    | .Error, _, _ => by rw [walk.eq_def]; exact CPRel.refl _ _ _
    | .Lam x b, Γ, ib => by
      rw [walk.eq_def]
      exact CPRel.lam_drop (walk_cprel b _ _)
    | .Fix f b, Γ, ib => by
      rw [walk.eq_def]
      cases b with
      | Lam x inner =>
        dsimp only
        rw [walk.eq_def]
        dsimp only
        exact CPRel.fix_lam_drop (walk_cprel inner _ _)
      | _ =>
        intro env t _ _ _ _ hlow
        rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ, ib => by
      rw [walk.eq_def]; dsimp only
      exact CPRel.app (walk_cprel f Γ ib) (walk_cprel a Γ ib)
    | .Force b, Γ, ib => by
      rw [walk.eq_def]
      exact (walk_cprel b Γ ib).force
    | .Delay b, Γ, ib => by
      rw [walk.eq_def]
      exact (walk_cprel b Γ ib).delay
    | .Constr tag fields, Γ, ib => by
      rw [walk.eq_def]; dsimp only
      exact CPRel.constr (walkList_cprel Γ ib fields (fun c hc => by
        have _hlt := exprSize_lt_of_mem hc
        exact walk_cprel c Γ ib))
    | .Let bindings body, Γ, ib => by
      rw [walk.eq_def]
      exact walkBindings_cprel body (fun Γ' ib' => walk_cprel body Γ' ib')
        bindings Γ ib
    | .Case scrut alts, Γ, ib => by
      rw [walk.eq_def]; dsimp only
      have handleNonVar : ∀ (s' : Expr),
          CPRel Γ ib (.Case s' alts) (match halts : alts with
            | [falseAlt] =>
              match matchIntCaseScrutinee Γ s' with
              | some (.intCmp x falseDelta _) =>
                .Case s' [walk Γ (refineIntBounds x falseDelta ib) falseAlt]
              | none => .Case s' [walk Γ ib falseAlt]
            | [falseAlt, trueAlt] =>
              match matchIntCaseScrutinee Γ s' with
              | some (.intCmp x falseDelta trueDelta) =>
                .Case s'
                  [walk Γ (refineIntBounds x falseDelta ib) falseAlt,
                   walk Γ (refineIntBounds x trueDelta ib) trueAlt]
              | none => .Case s' [walk Γ ib falseAlt, walk Γ ib trueAlt]
            | _ => .Case s' (walkList Γ ib alts)) := by
        intro s'
        cases alts with
        | nil =>
          exact CPRel.case (CPRel.refl _ _ _) (walkList_cprel Γ ib [] (fun _ h => by cases h))
        | cons falseAlt rest =>
          cases rest with
          | nil =>
            dsimp only
            split
            · rename_i x fd td hm
              exact case_branch1_cprel hm (walk_cprel falseAlt Γ (refineIntBounds x fd ib))
            · exact CPRel.case (CPRel.refl _ _ _) ⟨walk_cprel falseAlt Γ ib, trivial⟩
          | cons trueAlt rest2 =>
            cases rest2 with
            | nil =>
              dsimp only
              split
              · rename_i x fd td hm
                exact case_branch2_cprel hm
                  (walk_cprel falseAlt Γ (refineIntBounds x fd ib))
                  (walk_cprel trueAlt Γ (refineIntBounds x td ib))
              · exact CPRel.case (CPRel.refl _ _ _)
                  ⟨walk_cprel falseAlt Γ ib, walk_cprel trueAlt Γ ib, trivial⟩
            | cons a2 rest3 =>
              exact CPRel.case (CPRel.refl _ _ _)
                (walkList_cprel Γ ib (falseAlt :: trueAlt :: a2 :: rest3) (fun a ha => by
                  have _hlt := exprSize_lt_of_mem ha
                  exact walk_cprel a Γ ib))
      have hs := walk_cprel scrut Γ ib
      have hcase_sc : CPRel Γ ib (.Case scrut alts) (.Case (walk Γ ib scrut) alts) :=
        CPRel.case hs (listRel_cp_refl Γ ib alts)
      have hfr_sc : ∀ env, freshIn env (.Case scrut alts) = true →
          freshIn env (.Case (walk Γ ib scrut) alts) = true := by
        intro env hfr
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨walk_fresh scrut Γ ib env hfr.1, hfr.2⟩
      cases hsw : walk Γ ib scrut with
      | Var x =>
        dsimp only
        by_cases hknown : isKnownInteger Γ (.Var x) = true
        · simp only [hknown, ↓reduceIte]
          by_cases hoor : boundsImpliesOutOfRange ((lookupIntBounds ib x).getD {}) alts.length = true
          · simp only [hoor, ↓reduceIte]
            refine hcase_sc.trans ?_ hfr_sc
            rw [hsw]
            exact case_var_int_out_of_range_cprel hknown hoor
          · have hoor_f : boundsImpliesOutOfRange ((lookupIntBounds ib x).getD {}) alts.length = false := by
              cases hb : boundsImpliesOutOfRange ((lookupIntBounds ib x).getD {}) alts.length <;> simp_all
            simp only [hoor_f, Bool.false_eq_true, ↓reduceIte]
            cases hex : boundsExactTag? ((lookupIntBounds ib x).getD {}) alts.length with
            | some k =>
              dsimp only
              cases hget : alts[k]? with
              | none =>
                have hk_lt : k < alts.length := by
                  unfold boundsExactTag? at hex
                  cases blo : ((lookupIntBounds ib x).getD {}).lo <;>
                    cases bhi : ((lookupIntBounds ib x).getD {}).hi <;>
                    simp only [blo, bhi] at hex
                  · cases hex
                  · cases hex
                  · cases hex
                  · split at hex
                    · rename_i hcond
                      cases hex
                      simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hcond
                      omega
                    · cases hex
                exact absurd hget (List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩ ▸ by simp)
              | some alt =>
                have _hmem : alt ∈ alts := List.mem_of_getElem? hget
                refine hcase_sc.trans ?_ hfr_sc
                rw [hsw]
                exact case_var_int_exact_cprel hknown hex hget (walk_cprel alt Γ ib)
            | none =>
              dsimp only
              refine hcase_sc.trans ?_ hfr_sc
              rw [hsw]
              exact case_var_int_alts_cprel hknown
                (walkIntCaseAlts_cprel Γ ib x 0 ((lookupIntBounds ib x).getD {}) alts
                  (fun a ha => by
                    have _hlt := exprSize_lt_of_mem ha
                    exact fun b' => walk_cprel a Γ b'))
        · have hknown_f : isKnownInteger Γ (.Var x) = false := by
            cases hk' : isKnownInteger Γ (.Var x) <;> simp_all
          simp only [hknown_f, Bool.false_eq_true, ↓reduceIte]
          refine hcase_sc.trans ?_ hfr_sc
          rw [hsw]
          exact CPRel.case (CPRel.refl _ _ _)
            (walkList_cprel Γ ib alts (fun a ha => by
              have _hlt := exprSize_lt_of_mem ha
              exact walk_cprel a Γ ib))
      | _ =>
        dsimp only
        refine hcase_sc.trans ?_ hfr_sc
        rw [hsw]
        exact handleNonVar _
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

  theorem walkList_cprel (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds)) :
      ∀ (alts : List Expr), (∀ alt ∈ alts, CPRel Γ ib alt (walk Γ ib alt)) →
        ListRel (CPRel Γ ib) alts (walkList Γ ib alts)
    | [], _ => by rw [walkList]; trivial
    | alt :: rest, h => by
      rw [walkList]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      exact ⟨h alt (.head _), walkList_cprel Γ ib rest (fun a ha => h a (.tail _ ha))⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by exact Prod.Lex.left _ _ hrest

  theorem walkIntCaseAlts_cprel (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (x : VarId) (tag : Nat) (b : IntBounds) :
      ∀ (alts : List Expr),
        (∀ alt ∈ alts, ∀ ib', CPRel Γ ib' alt (walk Γ ib' alt)) →
        IntCaseAltsRel Γ ib x b tag alts (walkIntCaseAlts Γ ib x tag b alts)
    | [], _ => by rw [walkIntCaseAlts]; trivial
    | alt :: rest, h => by
      rw [walkIntCaseAlts]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      constructor
      · dsimp only
        split
        · rfl
        · exact h alt (.head _) _
      · exact walkIntCaseAlts_cprel Γ ib x (tag + 1) b rest (fun a ha => h a (.tail _ ha))
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by exact Prod.Lex.left _ _ hrest

  theorem walkBindings_cprel (body : Expr)
      (hb : ∀ Γ' ib', CPRel Γ' ib' body (walk Γ' ib' body)) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (ib : List (VarId × IntBounds)),
        CPRel Γ ib (.Let bindings body)
          (if (walkBindings Γ ib bindings).1.isEmpty then
            walk (walkBindings Γ ib bindings).2.1 (walkBindings Γ ib bindings).2.2 body
           else
            .Let (walkBindings Γ ib bindings).1
              (walk (walkBindings Γ ib bindings).2.1 (walkBindings Γ ib bindings).2.2 body))
    | [], Γ, ib => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact CPRel.let_nil (hb Γ ib)
    | (x, rhs, er) :: rest, Γ, ib => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hr := walk_cprel rhs Γ ib
      let Γ1 := dropEnvFact x Γ
      let ib1 := dropIntBounds x ib
      let Γ' := (x, walk Γ ib rhs) :: Γ1
      let ib' := match seedBindingIntBounds Γ1 ib1 (walk Γ ib rhs) with
        | some b => (x, b) :: ib1
        | none => ib1
      have ih := walkBindings_cprel body hb rest Γ' ib'
      have hbody : CPRel Γ' ib' (.Let rest body)
          (.Let (walkBindings Γ' ib' rest).1
            (walk (walkBindings Γ' ib' rest).2.1 (walkBindings Γ' ib' rest).2.2 body)) := by
        cases hres : (walkBindings Γ' ib' rest).1 with
        | nil =>
          simp only [hres, List.isEmpty_nil, ↓reduceIte] at ih
          exact ih.congr_right (fun env => lowerTotalExpr_let_nil env _)
        | cons hd tl =>
          simp only [hres, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ih
          exact ih
      exact (CPRel.let_single_seed hr hbody).congr_left
        (fun env => lowerTotalExpr_let_cons env _ _ _)
        (fun avoid => freshIn_let_cons avoid _ _ _) |>.congr_right
        (fun env => lowerTotalExpr_let_cons env _ _ _)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.Verified.ShapeFacts.IntCasePrune
end

namespace Moist.Verified.IntCasePrune

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.IntCasePrune
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.IntCasePrune

theorem pruneIntCases_refines [sv : Moist.CEK.SemVariant] (e : Moist.MIR.Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.pruneIntCases e) := by
  refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
  unfold Moist.MIR.Advanced.pruneIntCases
  dsimp only
  split
  · rename_i hws
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (walk_cprel _ [] []).to_factRel
  · exact mirCtxRefines_refl _

end Moist.Verified.IntCasePrune
