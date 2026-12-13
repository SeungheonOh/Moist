import Lean
import Moist.MIR.Optimize.Advanced.ListConstructAlgebra
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.EqualArmsAlgebraSoundness
import Moist.Verified.ConstrPairReuseSoundness
import Moist.Verified.CaseMerge.Reduce

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of List & Pair Constructor Algebra (`simplifyListConstruct`)

Proves `Moist.Verified.ListConstructAlgebra.simplifyListConstruct_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyListConstruct e)`
for every `SemVariant` (`C` and `E`), with zero `sorry` and zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts.ListConstructAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ListConstructAlgebra
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts simplifyListConstruct)
open Moist.MIR.Advanced.ByteListAlgebra
  (semanticTraceFree retainEvalTraceFree mkConsCompatible knownData knownDataList knownPairDataList)
open Moist.MIR.Advanced.EqualArmsAlgebra (knownUnit)
open Moist.MIR.Advanced.ConstrPairReuse (emptyDataListLit emptyPairDataListLit dropEnvFact)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (DataValue DataListValue PairDataListValue
   knownData_sound knownDataList_sound knownPairDataList_sound
   mkCons_compat_sound mkCons_compat_eval
   retainEvalTraceFree_fresh ret_builtin_final ret_builtin_partial ret_builtin_partial_arg
   lowerTotalExpr_forced1_unary lowerTotalExpr_forced1_binary
   eval_mkCons_data eval_mkCons_pairData)
open Moist.Verified.ShapeFacts.EqualArmsAlgebra
  (UnitValue knownUnit_sound)
open Moist.Verified.ConstrPairReuse
  (varId_beq_false_symm envLookupT_extend_neq isNone_of_cons_isNone
   KeysBound.cons_env dropEnvFact_bound findSome?_spec)
open Moist.Verified.CaseMerge (obs_compute_of_returns obs_applyArg_arg)

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem lowerTotalExpr_unary_builtin {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Builtin b) te := by
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

/-! ## Fact Bounds and Runtime Predicates -/

def ConsFactVarsBound (env : List VarId) (cf : VarId × VarId × VarId) : Prop :=
  (envLookupT env cf.1).isSome = true ∧
  (envLookupT env cf.2.1).isSome = true ∧
  (envLookupT env cf.2.2).isSome = true

def ConsFactsBound (C : List (VarId × VarId × VarId)) (env : List VarId) : Prop :=
  ∀ cf ∈ C, ConsFactVarsBound env cf

def ConsFactHolds (cf : VarId × VarId × VarId) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ (ih it ixs : Nat),
    envLookupT env cf.1 = some ih ∧
    envLookupT env cf.2.1 = some it ∧
    envLookupT env cf.2.2 = some ixs ∧
    ((∃ (d : Moist.Plutus.Data) (ds : List Moist.Plutus.Data),
        ρ.lookup (ih + 1) = some (.VCon (.Data d)) ∧
        ρ.lookup (it + 1) = some (.VCon (.dataList ds)) ∧
        ρ.lookup (ixs + 1) = some (.VCon (.dataList (d :: ds)))) ∨
     (∃ (p : Moist.Plutus.Data × Moist.Plutus.Data) (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)),
        ρ.lookup (ih + 1) = some (.VCon (Const.pairData p)) ∧
        ρ.lookup (it + 1) = some (.VCon (.pairDataList ps)) ∧
        ρ.lookup (ixs + 1) = some (.VCon (.pairDataList (p :: ps)))))

def ConsFactsHold (C : List (VarId × VarId × VarId)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ cf ∈ C, ConsFactHolds cf env ρ

def LCAFacts (Γ : List (VarId × Expr)) (C : List (VarId × VarId × VarId))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ ConsFactsHold C env ρ

def LCARel (base : Nat) (Γ : List (VarId × Expr)) (C : List (VarId × VarId × VarId))
    (e e' : Expr) : Prop :=
  ∀ env t, (∀ y ∈ env, GenSafe base y) → EnvDistinct env → freshIn env e = true →
    KeysBound Γ env → FactsScoped Γ env → ConsFactsBound C env →
    lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (LCAFacts Γ C env) t t'

/-! ## Environment & Fact Preservation Helpers -/

omit sv in
theorem ConsFactsBound.nil (env : List VarId) : ConsFactsBound [] env := by
  intro _ h; cases h

omit sv in
theorem ConsFactsHold.nil (env : List VarId) (ρ : CekEnv) : ConsFactsHold [] env ρ := by
  intro _ h; cases h

omit sv in
theorem ConsFactsBound.cons_env {C : List (VarId × VarId × VarId)} {env : List VarId}
    (h : ConsFactsBound C env) (y : VarId) : ConsFactsBound C (y :: env) := by
  intro cf hmem
  obtain ⟨h1, h2, h3⟩ := h cf hmem
  refine ⟨?_, ?_, ?_⟩
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem ConsFactsBound.add {C : List (VarId × VarId × VarId)} {env : List VarId}
    {cf : VarId × VarId × VarId} (h : ConsFactsBound C env) (hcf : ConsFactVarsBound env cf) :
    ConsFactsBound (cf :: C) env := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hcf
  · exact h x hmem

omit sv in
theorem dropConsFacts_bound {C : List (VarId × VarId × VarId)} {env : List VarId} {y : VarId}
    (hC : ConsFactsBound C env) (hy : (envLookupT env y).isNone = true) :
    dropConsFacts y C = C := by
  unfold dropConsFacts
  induction C with
  | nil => rfl
  | cons cf rest ih =>
    obtain ⟨h, t, xs⟩ := cf
    obtain ⟨hh, ht, hxs⟩ := hC (h, t, xs) (.head _)
    have hhy : (h == y) = false := envLookupT_extend_neq hh hy
    have hty : (t == y) = false := envLookupT_extend_neq ht hy
    have hxy : (xs == y) = false := envLookupT_extend_neq hxs hy
    rw [List.filter_cons_of_pos (by simp [hhy, hty, hxy]), ih (fun x hx => hC x (.tail _ hx))]

omit sv in
theorem ConsFactHolds.extend {cf : VarId × VarId × VarId} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (w : CekValue) (h : ConsFactHolds cf env ρ) (hb : ConsFactVarsBound env cf)
    (hy : (envLookupT env y).isNone = true) : ConsFactHolds cf (y :: env) (ρ.extend w) := by
  have stepVar : ∀ {z : VarId} {iz : Nat}, (envLookupT env z).isSome = true →
      envLookupT env z = some iz → envLookupT (y :: env) z = some (iz + 1) := by
    intro z iz hzs hz
    have hne := envLookupT_extend_neq hzs hy
    rw [envLookupT_cons_neq y z env (varId_beq_false_symm hne), hz]; rfl
  obtain ⟨ih, it, ixs, hih, hit, hixs, hdisj⟩ := h
  exact ⟨ih + 1, it + 1, ixs + 1, stepVar hb.1 hih, stepVar hb.2.1 hit, stepVar hb.2.2 hixs, hdisj⟩

omit sv in
theorem ConsFactsHold.extend {C : List (VarId × VarId × VarId)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (w : CekValue) (h : ConsFactsHold C env ρ) (hC : ConsFactsBound C env)
    (hy : (envLookupT env y).isNone = true) : ConsFactsHold C (y :: env) (ρ.extend w) :=
  fun cf hmem => (h cf hmem).extend w (hC cf hmem) hy

omit sv in
theorem ConsFactsHold.add {C : List (VarId × VarId × VarId)} {env : List VarId} {ρ : CekEnv}
    {cf : VarId × VarId × VarId} (h : ConsFactsHold C env ρ) (hcf : ConsFactHolds cf env ρ) :
    ConsFactsHold (cf :: C) env ρ := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hcf
  · exact h x hmem

theorem LCAFacts.extend {Γ : List (VarId × Expr)} {C : List (VarId × VarId × VarId)}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : LCAFacts Γ C env ρ) (hC : ConsFactsBound C env)
    (hy : (envLookupT env y).isNone = true) (hnone : Γ.find? (fun e => e.1 == y) = none) :
    LCAFacts Γ C (y :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.extend w hC hy⟩

omit sv in
theorem lookupConsFact_spec {C : List (VarId × VarId × VarId)} {h t xs : VarId}
    (hlook : lookupConsFact C h t = some xs) :
    ∃ h₀ t₀, (h₀, t₀, xs) ∈ C ∧ (h == h₀) = true ∧ (t == t₀) = true := by
  obtain ⟨⟨h₀, t₀, xs₀⟩, hmem, hfeq⟩ := findSome?_spec hlook
  dsimp only at hfeq
  split at hfeq
  · rename_i hbeq
    simp only [Bool.and_eq_true] at hbeq
    cases hfeq
    exact ⟨h₀, t₀, hmem, hbeq.1, hbeq.2⟩
  · cases hfeq

omit sv in
theorem lookupConsFact_holds {C : List (VarId × VarId × VarId)} {env : List VarId} {ρ : CekEnv}
    {h t xs : VarId} (hlook : lookupConsFact C h t = some xs) (hC : ConsFactsHold C env ρ) :
    ConsFactHolds (h, t, xs) env ρ := by
  obtain ⟨h₀, t₀, hmem, hh, ht⟩ := lookupConsFact_spec hlook
  obtain ⟨ih, it, ixs, hih, hit, hixs, hdisj⟩ := hC (h₀, t₀, xs) hmem
  refine ⟨ih, it, ixs, ?_, ?_, hixs, hdisj⟩
  · rwa [envLookupT_congr hh]
  · rwa [envLookupT_congr ht]

/-! ## Basic `LCARel` Combinators -/

theorem LCARel.refl (base : Nat) (Γ : List (VarId × Expr)) (C : List (VarId × VarId × VarId))
    (e : Expr) : LCARel base Γ C e e :=
  fun _ t _ _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem LCARel.to_factRel {base : Nat} {Γ : List (VarId × Expr)} {e e' : Expr}
    (h : LCARel base Γ [] e e') : FactRel (GenSafe base) PF Γ e e' := by
  intro env t hG hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hG hd hf hk hs (ConsFactsBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, ConsFactsHold.nil env ρ⟩⟩

theorem LCARel.trans {base : Nat} {Γ : List (VarId × Expr)} {C : List (VarId × VarId × VarId)}
    {a b c : Expr} (h₁ : LCARel base Γ C a b) (h₂ : LCARel base Γ C b c)
    (hfr : ∀ env, (∀ y ∈ env, GenSafe base y) → ConsFactsBound C env →
      freshIn env a = true → freshIn env b = true) :
    LCARel base Γ C a c := by
  intro env t hG hd hf hk hs hC hlow
  obtain ⟨t', ht', r₁⟩ := h₁ env t hG hd hf hk hs hC hlow
  obtain ⟨t'', ht'', r₂⟩ := h₂ env t' hG hd (hfr env hG hC hf) hk hs hC ht'
  exact ⟨t'', ht'', r₁.trans r₂⟩

theorem LCARel.congr_left {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {e₀ e e' : Expr} (h : LCARel base Γ C e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : LCARel base Γ C e e' := by
  intro env t hG hd hf hk hs hC ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hG hd hf hk hs hC ht

theorem LCARel.congr_right {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {e e₀ e' : Expr} (h : LCARel base Γ C e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : LCARel base Γ C e e' := by
  intro env t hG hd hf hk hs hC ht
  obtain ⟨t', ht', hr⟩ := h env t hG hd hf hk hs hC ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem LCARel.lam_drop {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {x : VarId} {b b' : Expr}
    (hx : GenSafe base x)
    (h : LCARel base (dropEnvFact x Γ) (dropConsFacts x C) b b') :
    LCARel base Γ C (.Lam x b) (.Lam x b') := by
  intro env t hG hd hfresh hk hs hC hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hk_eq := dropEnvFact_bound hk hfresh.1
  have hC_eq := dropConsFacts_bound hC hfresh.1
  have hC' := hC.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb (allG_cons hx hG) hd' hfresh.2
    (by rw [hk_eq]; exact hk') (by rw [hk_eq]; exact hs') (by rw [hC_eq]; exact hC') htb
  rw [hk_eq, hC_eq] at hr
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => LCAFacts.extend v hF hC hfresh.1 hnone) (by simpa using hr)

theorem LCARel.fix_lam_drop {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {f x : VarId} {b b' : Expr}
    (hf_safe : GenSafe base f) (hx_safe : GenSafe base x)
    (hs_safe : ∀ y : VarId, y.origin = .source → GenSafe base y)
    (h : LCARel base (dropEnvFact x (dropEnvFact f Γ))
      (dropConsFacts x (dropConsFacts f C)) b b') :
    LCARel base Γ C (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hG hd hfresh hk hsc hC hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hf, hx, hb⟩ := hfresh
  have hfx_none : (envLookupT env x).isNone = true := isNone_of_cons_isNone hx
  have hk_eq : dropEnvFact x (dropEnvFact f Γ) = Γ := by
    rw [dropEnvFact_bound hk hf, dropEnvFact_bound hk hfx_none]
  have hC_eq : dropConsFacts x (dropConsFacts f C) = C := by
    rw [dropConsFacts_bound hC hf, dropConsFacts_bound hC hfx_none]
  rw [hk_eq, hC_eq] at h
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
    have hG₃ : ∀ y ∈ (x :: f :: s :: env), GenSafe base y :=
      allG_cons hx_safe (allG_cons hf_safe (allG_cons (hs_safe s rfl) hG))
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
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hG₃ hd₃ hfresh₃ hk₃ hs₃ hC₃ htb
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
      exact LCAFacts.extend v₃
        (LCAFacts.extend v₂
          (LCAFacts.extend v₁ hF hC (by simp [hs_env]) hn₁) hC₁ hf' hn₂) hC₂ hx' hn₃

theorem LCARel.delay {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {b b' : Expr}
    (h : LCARel base Γ C b b') : LCARel base Γ C (.Delay b) (.Delay b') := by
  intro env t hG hd hfresh hk hs hC hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hG hd hfresh hk hs hC htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem LCARel.force {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {b b' : Expr}
    (h : LCARel base Γ C b b') : LCARel base Γ C (.Force b) (.Force b') := by
  intro env t hG hd hfresh hk hs hC hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hG hd hfresh hk hs hC htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem LCARel.app {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {f f' a a' : Expr}
    (hf : LCARel base Γ C f f') (ha : LCARel base Γ C a a') :
    LCARel base Γ C (.App f a) (.App f' a') := by
  intro env t hG hd hfresh hk hs hC hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hG hd hfresh.1 hk hs hC htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hG hd hfresh.2 hk hs hC hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem LCARel.list {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} :
    ∀ {es es' : List Expr}, ListRel (LCARel base Γ C) es es' →
      ∀ env ts, (∀ y ∈ env, GenSafe base y) → EnvDistinct env → freshInList env es = true →
        KeysBound Γ env → FactsScoped Γ env → ConsFactsBound C env →
        MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (LCAFacts Γ C env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hG, hd, hfresh, hk, hs, hC, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hG hd hfresh.1 hk hs hC he
        obtain ⟨tes', htes', hrs⟩ := LCARel.list h.2 env tes hG hd hfresh.2 hk hs hC hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem LCARel.constr {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {tag : Nat} {es es' : List Expr}
    (h : ListRel (LCARel base Γ C) es es') :
    LCARel base Γ C (.Constr tag es) (.Constr tag es') := by
  intro env t hG hd hfresh hk hs hC hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := LCARel.list h env ts hG hd hfresh hk hs hC hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem LCARel.case {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {s s' : Expr} {alts alts' : List Expr}
    (hs : LCARel base Γ C s s') (halts : ListRel (LCARel base Γ C) alts alts') :
    LCARel base Γ C (.Case s alts) (.Case s' alts') := by
  intro env t hG hd hfresh hk hsc hC hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hG hd hfresh.1 hk hsc hC hts
  obtain ⟨talts', htalts', hra⟩ := LCARel.list halts env talts hG hd hfresh.2 hk hsc hC htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

theorem LCARel.let_single_drop {base : Nat} {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {x : VarId} {er : Bool} {r r' body body' : Expr}
    (hx_safe : GenSafe base x)
    (hr : LCARel base Γ C r r')
    (hfr' : ∀ env, (∀ y ∈ env, GenSafe base y) → ConsFactsBound C env →
      freshIn env r = true → freshIn env r' = true)
    (hbody : LCARel base ((x, r') :: dropEnvFact x Γ) (dropConsFacts x C) body body') :
    LCARel base Γ C (.Let [(x, r, er)] body) (.Let [(x, r', er)] body') := by
  intro env t hG hd hfresh hk hsc hC hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hG hd hfr hk hsc hC htr
  have hk_eq := dropEnvFact_bound hk hx
  have hC_eq := dropConsFacts_bound hC hx
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hsc.push (by simp [htr'])
  have hC' := hC.cons_env x
  have hk'' : KeysBound ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hk'
  have hs'' : FactsScoped ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hs'
  have hC'' : ConsFactsBound (dropConsFacts x C) (x :: env) := by rw [hC_eq]; exact hC'
  obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (allG_cons hx_safe hG) (hd.cons hx)
    hfb hk'' hs'' hC'' htb
  rw [hk_eq, hC_eq] at hrb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb hrb
  have hrhs : FactRefines env.length (LCAFacts Γ C env) (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have hbd : FactRefines env.length (LCAFacts Γ C env) (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hG hC hfr⟩, hF.2.extend v hC hx⟩
  exact hrhs.trans hbd

theorem listRel_lca_refl (base : Nat) (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId)) :
    ∀ es : List Expr, ListRel (LCARel base Γ C) es es
  | [] => trivial
  | e :: es => ⟨LCARel.refl base Γ C e, listRel_lca_refl base Γ C es⟩

/-! ## Builtin Evaluation & Stack Helpers -/

theorem eval_dropList_one (ty : BuiltinType) (x : Const) (xs : List Const) :
    evalBuiltin .DropList [.VCon (.ConstList ty (x :: xs)), .VCon (.Integer 1)] =
      some (.VCon (.ConstList ty xs)) := by
  rw [show [CekValue.VCon (.ConstList ty (x :: xs)), .VCon (.Integer 1)] =
      [Const.ConstList ty (x :: xs), .Integer 1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_dropList_succ {k : Int} (hk1 : 1 < k) (hkMax : k < ((2 ^ 63 : Nat) : Int))
    (ty : BuiltinType) (x : Const) (xs : List Const) :
    evalBuiltin .DropList [.VCon (.ConstList ty (x :: xs)), .VCon (.Integer k)] =
      some (.VCon (.ConstList ty (xs.drop (k - 1).toNat))) ∧
    evalBuiltin .DropList [.VCon (.ConstList ty xs), .VCon (.Integer (k - 1))] =
      some (.VCon (.ConstList ty (xs.drop (k - 1).toNat))) := by
  have hk_nonneg : ¬(k < 0) := by omega
  have hk1_nonneg : ¬(k - 1 < 0) := by omega
  have hkMax' : k < 9223372036854775808 := by simpa using hkMax
  have hk1_max' : k - 1 < 9223372036854775808 := by omega
  have htoNat : k.toNat = (k - 1).toNat + 1 := by omega
  constructor
  · rw [show [CekValue.VCon (.ConstList ty (x :: xs)), .VCon (.Integer k)] =
        [Const.ConstList ty (x :: xs), .Integer k].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_neg hk_nonneg, if_pos hkMax', htoNat, List.drop_succ_cons]; rfl
  · rw [show [CekValue.VCon (.ConstList ty xs), .VCon (.Integer (k - 1))] =
        [Const.ConstList ty xs, .Integer (k - 1)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_neg hk1_nonneg, if_pos hk1_max']; rfl

theorem eval_dropList_nil {k : Int} (hok : int64Ok k = true) (ty : BuiltinType) :
    evalBuiltin .DropList [.VCon (.ConstList ty []), .VCon (.Integer k)] =
      some (.VCon (.ConstList ty [])) := by
  rw [show [CekValue.VCon (.ConstList ty []), .VCon (.Integer k)] =
      [Const.ConstList ty [], .Integer k].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hkMax' : k < 9223372036854775808 := by simpa using hok.2
  by_cases hneg : k < 0
  · rw [if_pos hneg]; rfl
  · rw [if_neg hneg, if_pos hkMax', List.drop_nil]; rfl

theorem eval_mkNilData_unit :
    evalBuiltin .MkNilData [.VCon .Unit] = some (.VCon (.dataList [])) := by
  rw [show [CekValue.VCon .Unit] = [Const.Unit].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_mkNilPairData_unit :
    evalBuiltin .MkNilPairData [.VCon .Unit] = some (.VCon (.pairDataList [])) := by
  rw [show [CekValue.VCon .Unit] = [Const.Unit].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_mkPairData (d₁ d₂ : Moist.Plutus.Data) :
    evalBuiltin .MkPairData [.VCon (.Data d₂), .VCon (.Data d₁)] =
      some (.VCon (Const.pairData (d₁, d₂))) := by
  rw [show [CekValue.VCon (.Data d₂), .VCon (.Data d₁)] =
      [Const.Data d₂, .Data d₁].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem obs_applyArg2_let {d : Nat} {ρ : CekEnv} {π : Stack}
    {v₁ v₂ : CekValue} {talt : Term}
    (henv : EnvWellFormed d ρ) (hlen : d ≤ ρ.length) (hπ : StackWellFormed π)
    (hv₁ : ValueWellFormed v₁) (hv₂ : ValueWellFormed v₂)
    (hclosed : closedAt d talt = true) :
    ObsRefines
      (.compute (.applyArg v₁ :: .applyArg v₂ :: π) ρ talt)
      (.compute π ((ρ.extend v₁).extend v₂)
        (.Apply (.Apply (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) talt)) (.Var 2)) (.Var 1))) := by
  let ρ₁ := ρ.extend v₁
  let ρ₂ := ρ₁.extend v₂
  have harg : ∀ a ∈ [Term.Var 2, Term.Var 1], ∀ π',
      step (.compute π' ρ₂ a) = .ret π' (Moist.Verified.MIR.valueOf ρ₂ a) := by
    intro a ha π'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp [step, Moist.Verified.MIR.valueOf, ρ₂, ρ₁, CekEnv.extend, CekEnv.lookup]
    · simp [step, Moist.Verified.MIR.valueOf, ρ₂, CekEnv.extend, CekEnv.lookup]
  have hval : ([Term.Var 2, Term.Var 1].map (Moist.Verified.MIR.valueOf ρ₂)).map Frame.applyArg =
      [.applyArg v₁, .applyArg v₂] := by
    simp [Moist.Verified.MIR.valueOf, ρ₂, ρ₁, CekEnv.extend, CekEnv.lookup]
  have hargFrames : [Term.Var 2, Term.Var 1].map (fun a => Frame.arg a ρ₂) =
      [.arg (.Var 2) ρ₂, .arg (.Var 1) ρ₂] := rfl
  have h1 : ObsRefines (.compute (.applyArg v₁ :: .applyArg v₂ :: π) ρ talt)
      (.compute (.arg (.Var 2) ρ₂ :: .arg (.Var 1) ρ₂ :: π) ρ talt) := by
    refine obs_compute_of_returns ?_ ρ talt
    have hobs := obs_applyArg_arg [Term.Var 2, Term.Var 1] harg (L := π) (R := π)
      (fun u => obsRefines_refl (.ret π u))
    rw [hval, hargFrames] at hobs
    exact hobs
  have henv₁ : EnvWellFormed (d + 1) ρ₁ := envWellFormed_extend d henv hlen hv₁
  have hlen₁ : d + 1 ≤ ρ₁.length := by simp [ρ₁, CekEnv.extend, CekEnv.length]; omega
  have henv₂ : EnvWellFormed (d + 2) ρ₂ := envWellFormed_extend (d + 1) henv₁ hlen₁ hv₂
  have hlen₂ : d + 2 ≤ ρ₂.length := by simp [ρ₂, CekEnv.extend, CekEnv.length]; omega
  have hπ' : StackWellFormed (.arg (.Var 2) ρ₂ :: .arg (.Var 1) ρ₂ :: π) :=
    .cons (.arg henv₂ (by omega) (by simp [closedAt]))
      (.cons (.arg henv₂ (by omega) (by simp [closedAt])) hπ)
  have hc1 : closedAt (d + 1) (renameTerm (shiftRename 1) talt) = true :=
    Moist.Verified.closedAt_renameTerm_shiftRename talt d 1 (Nat.le_refl 1) (by omega) hclosed
  have h2 := (obsEq_shift (π := .arg (.Var 2) ρ₂ :: .arg (.Var 1) ρ₂ :: π) v₁ henv hπ' hclosed).1
  have h3 := (obsEq_shift (π := .arg (.Var 2) ρ₂ :: .arg (.Var 1) ρ₂ :: π) v₂ henv₁ hπ' hc1).1
  have hsteps : Reaches
      (.compute π ρ₂ (.Apply (.Apply (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) talt)) (.Var 2)) (.Var 1)))
      (.compute (.arg (.Var 2) ρ₂ :: .arg (.Var 1) ρ₂ :: π) ρ₂
        (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) talt))) :=
    reaches_of_steps 2 rfl
  exact obsRefines_trans h1 (obsRefines_trans h2 (obsRefines_of_reaches (reaches_refl _) hsteps h3))

/-! ## Freshness Preservation -/

theorem dropListRewriteStep_fresh {base : Nat} {Γ : List (VarId × Expr)} {x next : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true)
    (hstep : dropListRewriteStep base Γ x = some next) : freshIn env next = true := by
  unfold dropListRewriteStep at hstep
  split at hstep
  · rename_i k h_e t
    simp only [freshIn, Bool.and_eq_true] at hx
    split at hstep
    · split at hstep
      · cases hstep
        exact ByteListAlgebra.retainEvalTraceFree_fresh (Γ := Γ) hG hx.2.1.2 hx.2.2
      · cases hstep
    · split at hstep
      · split at hstep
        · cases hstep
          simp only [freshIn, Bool.and_eq_true]
          exact ⟨⟨trivial, trivial⟩, hx.2.2⟩
        · cases hstep
      · cases hstep
  · rename_i k u
    simp only [freshIn, Bool.and_eq_true] at hx
    split at hstep
    · cases hstep
      exact ByteListAlgebra.retainEvalTraceFree_fresh (Γ := Γ) hG hx.2.2 (by simp [freshIn, emptyDataListLit])
    · cases hstep
  · rename_i k u
    simp only [freshIn, Bool.and_eq_true] at hx
    split at hstep
    · cases hstep
      exact ByteListAlgebra.retainEvalTraceFree_fresh (Γ := Γ) hG hx.2.2 (by simp [freshIn, emptyPairDataListLit])
    · cases hstep
  · cases hstep

omit sv in
theorem consFactRewriteStep_fresh {cf : List (VarId × VarId × VarId)}
    {x next : Expr} {env : List VarId}
    (hstep : consFactRewriteStep cf x = some next) :
    freshIn env next = true := by
  unfold consFactRewriteStep at hstep
  split at hstep
  · rename_i h' t'
    cases hlook : lookupConsFact cf h' t' with
    | none => simp [hlook] at hstep
    | some xs =>
      simp [hlook] at hstep; subst hstep; simp [freshIn]
  · cases hstep

theorem appRewriteStep_fresh {base : Nat} {Γ : List (VarId × Expr)}
    {cf : List (VarId × VarId × VarId)} {x next : Expr} {env : List VarId}
    (hG : ∀ y ∈ env, GenSafe base y)
    (hx : freshIn env x = true) (hstep : appRewriteStep base Γ cf x = some next) :
    freshIn env next = true := by
  unfold appRewriteStep at hstep
  cases hd : dropListRewriteStep base Γ x with
  | some r =>
    rw [hd] at hstep; cases hstep
    exact dropListRewriteStep_fresh hG hx hd
  | none =>
    rw [hd] at hstep
    exact consFactRewriteStep_fresh (by simpa [Option.orElse] using hstep)

theorem appRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)}
    {cf : List (VarId × VarId × VarId)} :
    ∀ (x : Expr) {env : List VarId}, (∀ y ∈ env, GenSafe base y) →
      freshIn env x = true → freshIn env (appRewrite base Γ cf x) = true
  | x, env, hG, hx => by
    unfold appRewrite
    split
    · rename_i hsome
      have hmem := Option.get_mem hsome
      have hfr := appRewriteStep_fresh hG hx hmem
      have _dec := appRewriteStep_decreases hmem
      exact appRewrite_fresh ((appRewriteStep base Γ cf x).get hsome) hG hfr
    · exact hx
termination_by x => exprSize x

theorem caseRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (caseRewrite base Γ x) = true := by
  unfold caseRewrite
  split
  · rename_i h_e t consAlt rest
    split
    · dsimp only
      simp only [freshIn, freshInList, Bool.and_eq_true] at hx
      let m := max (base + 1) (maxUidExpr (.Case (.App (.App (.Force (.Builtin .MkCons)) h_e) t) (consAlt :: rest)) + 1)
      let vh : VarId := { uid := m, origin := .gen, hint := "head" }
      let vt : VarId := { uid := m + 1, origin := .gen, hint := "tail" }
      have hvh_env : envLookupT env vh = none :=
        lookup_none_of_not_G hG (not_genSafe (by dsimp [vh, m]; omega) rfl)
      have hvh_ne : (vt == vh) = false := by
        rw [VarId.beq_false_iff]; right; dsimp [vh, vt]; omega
      have hvt_env : envLookupT (vh :: env) vt = none := by
        rw [envLookupT_cons_neq vh vt env (varId_beq_false_symm hvh_ne),
          lookup_none_of_not_G hG (not_genSafe (by dsimp [vt, m]; omega) rfl)]; rfl
      have hmax_all : maxUidExpr t < m ∧ maxUidExpr consAlt < m := by
        have ht : maxUidExpr t ≤ maxUidExpr (.Case (.App (.App (.Force (.Builtin .MkCons)) h_e) t) (consAlt :: rest)) := by
          simp only [maxUidExpr]; omega
        have hc : maxUidExpr consAlt ≤ maxUidExpr (.Case (.App (.App (.Force (.Builtin .MkCons)) h_e) t) (consAlt :: rest)) := by
          simp only [maxUidExpr, maxUidExprList]; omega
        dsimp [m]; omega
      have ht_fr : freshIn (vh :: env) t = true :=
        freshIn_cons_of_big hx.1.2 (by dsimp [vh]; omega)
      have hc_fr : freshIn (vt :: vh :: env) consAlt = true :=
        freshIn_cons_of_big (freshIn_cons_of_big hx.2.1 (by dsimp [vh]; omega)) (by dsimp [vt]; omega)
      have hvh_lk : (envLookupT (vt :: vh :: env) vh).isSome = true := by
        rw [envLookupT_cons_neq vt vh (vh :: env) hvh_ne,
          MIR.envLookupT_cons_of_beq (varId_beq_self vh) env]; rfl
      have hvt_lk : (envLookupT (vt :: vh :: env) vt).isSome = true := by
        rw [MIR.envLookupT_cons_of_beq (varId_beq_self vt) (vh :: env)]; rfl
      rw [freshIn_let_cons, freshIn_let_single, freshIn_let_single]
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨⟨hx.1.1.2, by rw [hvh_env]; rfl⟩, ⟨⟨ht_fr, by rw [hvt_env]; rfl⟩, ⟨⟨hc_fr, trivial⟩, trivial⟩⟩⟩
    · exact hx
  · rename_i a b pairAlt
    split
    · dsimp only
      simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hx
      let m := max (base + 1) (maxUidExpr (.Case (.App (.App (.Builtin .MkPairData) a) b) [pairAlt]) + 1)
      let va : VarId := { uid := m, origin := .gen, hint := "fst" }
      let vb : VarId := { uid := m + 1, origin := .gen, hint := "snd" }
      have hva_env : envLookupT env va = none :=
        lookup_none_of_not_G hG (not_genSafe (by dsimp [va, m]; omega) rfl)
      have hva_ne : (vb == va) = false := by
        rw [VarId.beq_false_iff]; right; dsimp [va, vb]; omega
      have hvb_env : envLookupT (va :: env) vb = none := by
        rw [envLookupT_cons_neq va vb env (varId_beq_false_symm hva_ne),
          lookup_none_of_not_G hG (not_genSafe (by dsimp [vb, m]; omega) rfl)]; rfl
      have hmax_all : maxUidExpr b < m ∧ maxUidExpr pairAlt < m := by
        have hb : maxUidExpr b ≤ maxUidExpr (.Case (.App (.App (.Builtin .MkPairData) a) b) [pairAlt]) := by
          simp only [maxUidExpr]; omega
        have hp : maxUidExpr pairAlt ≤ maxUidExpr (.Case (.App (.App (.Builtin .MkPairData) a) b) [pairAlt]) := by
          simp only [maxUidExpr, maxUidExprList]; omega
        dsimp [m]; omega
      have hb_fr : freshIn (va :: env) b = true :=
        freshIn_cons_of_big hx.1.2 (by dsimp [va]; omega)
      have hp_fr : freshIn (vb :: va :: env) pairAlt = true :=
        freshIn_cons_of_big (freshIn_cons_of_big hx.2 (by dsimp [va]; omega)) (by dsimp [vb]; omega)
      have hva_lk : (envLookupT (vb :: va :: env) va).isSome = true := by
        rw [envLookupT_cons_neq vb va (va :: env) hva_ne,
          MIR.envLookupT_cons_of_beq (varId_beq_self va) env]; rfl
      have hvb_lk : (envLookupT (vb :: va :: env) vb).isSome = true := by
        rw [MIR.envLookupT_cons_of_beq (varId_beq_self vb) (va :: env)]; rfl
      rw [freshIn_let_cons, freshIn_let_single, freshIn_let_single]
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨⟨hx.1.1.2, by rw [hva_env]; rfl⟩, ⟨⟨hb_fr, by rw [hvb_env]; rfl⟩, ⟨⟨hp_fr, trivial⟩, trivial⟩⟩⟩
    · exact hx
  · rename_i u consAlt nilAlt
    split
    · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hx
      exact ByteListAlgebra.retainEvalTraceFree_fresh (Γ := Γ) hG hx.1.2 hx.2.2
    · exact hx
  · rename_i u consAlt nilAlt
    split
    · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hx
      exact ByteListAlgebra.retainEvalTraceFree_fresh (Γ := Γ) hG hx.1.2 hx.2.2
    · exact hx
  · exact hx

mutual
  theorem walk_fresh (base : Nat) :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (cf : List (VarId × VarId × VarId)) (env : List VarId),
        (∀ y ∈ env, GenSafe base y) → maxUidExpr e < base →
        freshIn env e = true → freshIn env (walk base Γ cf e) = true
    | .Var _, _, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Lit _, _, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Builtin _, _, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Error, _, _, _, _, _, hf => by rw [walk.eq_def]; exact hf
    | .Lam x b, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, walk_fresh base b (dropEnvFact x Γ) (dropConsFacts x cf) (x :: env)
        (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
    | .Fix x b, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, walk_fresh base b (dropEnvFact x Γ) (dropConsFacts x cf) (x :: env)
        (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
    | .App f a, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      simp only [freshIn, Bool.and_eq_true] at hf
      exact appRewrite_fresh _ hG (by
        simp only [freshIn, Bool.and_eq_true]
        exact ⟨walk_fresh base f Γ cf env hG (by omega) hf.1,
          walk_fresh base a Γ cf env hG (by omega) hf.2⟩)
    | .Force b, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      simp only [freshIn] at hf ⊢
      exact walk_fresh base b Γ cf env hG (by omega) hf
    | .Delay b, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      simp only [freshIn] at hf ⊢
      exact walk_fresh base b Γ cf env hG (by omega) hf
    | .Constr tag fields, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      simp only [freshIn] at hf ⊢
      exact walkList_fresh base fields Γ cf env hG (by omega) hf
    | .Let bindings body, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      have hbinds := walkBindings_fresh base body
        (fun Γ' cf' env' hG' hf' => walk_fresh base body Γ' cf' env' hG' (by omega) hf')
        bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
        (fun b hb Γ' cf' env' hG' hf' => walk_fresh base b.2.1 Γ' cf' env' hG'
          (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ cf env hG hf
      dsimp only at hbinds ⊢
      split
      · rename_i hempty
        simp only [List.isEmpty_iff] at hempty
        rw [hempty, freshIn_let_nil] at hbinds
        exact hbinds
      · exact hbinds
    | .Case scrut alts, Γ, cf, env, hG, hmax, hf => by
      rw [walk.eq_def]; dsimp only
      simp only [maxUidExpr] at hmax
      simp only [freshIn, Bool.and_eq_true] at hf
      have hsc_fr : freshIn env (walk base Γ cf scrut) = true :=
        walk_fresh base scrut Γ cf env hG (by omega) hf.1
      have hfb : freshIn env (caseRewrite base Γ (.Case (walk base Γ cf scrut) (walkList base Γ cf alts))) = true := by
        refine caseRewrite_fresh hG ?_
        simp only [freshIn, Bool.and_eq_true]
        exact ⟨hsc_fr, walkList_fresh base alts Γ cf env hG (by omega) hf.2⟩
      cases alts with
      | nil =>
        cases hsc_eq : walk base Γ cf scrut <;> dsimp only <;> try rw [hsc_eq] at hfb
        all_goals exact hfb
      | cons a0 rest =>
        cases a0 with
        | Lam h body0 =>
          cases body0 with
          | Lam t body =>
            cases hsc_eq : walk base Γ cf scrut with
            | Var xs =>
              dsimp only
              split
              · simp only [freshInList, freshIn, Bool.and_eq_true] at hf
                obtain ⟨⟨hh_none, ht_none, hbody_fr⟩, hrest_fr⟩ := hf.2
                have hmax_alt : maxUidExpr (.Lam h (.Lam t body)) ≤ maxUidExprList (.Lam h (.Lam t body) :: rest) := by
                  simp only [maxUidExprList]; omega
                have hmax_rest : maxUidExprList rest ≤ maxUidExprList (.Lam h (.Lam t body) :: rest) := by
                  simp only [maxUidExprList]; omega
                simp only [maxUidExpr] at hmax_alt
                have hh_safe : GenSafe base h := .inl (by omega)
                have ht_safe : GenSafe base t := .inl (by omega)
                have hbody' := walk_fresh base body
                  (dropEnvFact t (dropEnvFact h Γ)) ((h, t, xs) :: dropConsFacts t (dropConsFacts h cf))
                  (t :: h :: env) (allG_cons ht_safe (allG_cons hh_safe hG)) (by omega) hbody_fr
                have hrest' := walkList_fresh base rest Γ cf env hG (by omega) hrest_fr
                simp only [freshIn, freshInList, Bool.and_eq_true]
                exact ⟨trivial, ⟨hh_none, ht_none, hbody'⟩, hrest'⟩
              · rw [hsc_eq] at hfb; exact hfb
            | _ =>
              dsimp only; rw [hsc_eq] at hfb; exact hfb
          | _ =>
            cases hsc_eq : walk base Γ cf scrut <;> dsimp only <;> rw [hsc_eq] at hfb <;> exact hfb
        | _ =>
          cases hsc_eq : walk base Γ cf scrut <;> dsimp only <;> rw [hsc_eq] at hfb <;> exact hfb
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos b; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem walkList_fresh (base : Nat) :
      ∀ (alts : List Expr) (Γ : List (VarId × Expr)) (cf : List (VarId × VarId × VarId))
        (env : List VarId),
        (∀ y ∈ env, GenSafe base y) → maxUidExprList alts < base →
        freshInList env alts = true → freshInList env (walkList base Γ cf alts) = true
    | [], _, _, _, _, _, hf => by rw [walkList]; exact hf
    | alt :: rest, Γ, cf, env, hG, hmax, hf => by
      rw [walkList]
      simp only [maxUidExprList] at hmax
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      have hsz : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      exact ⟨walk_fresh base alt Γ cf env hG (by omega) hf.1,
        walkList_fresh base rest Γ cf env hG (by omega) hf.2⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsz with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem walkBindings_fresh (base : Nat) (body : Expr)
      (hb : ∀ Γ' cf' env', (∀ y ∈ env', GenSafe base y) →
        freshIn env' body = true → freshIn env' (walk base Γ' cf' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, b.1.uid < base) →
        (∀ b ∈ bindings, ∀ Γ' cf' env', (∀ y ∈ env', GenSafe base y) →
          freshIn env' b.2.1 = true → freshIn env' (walk base Γ' cf' b.2.1) = true) →
        ∀ Γ cf env, (∀ y ∈ env, GenSafe base y) →
          freshIn env (.Let bindings body) = true →
          freshIn env (.Let (walkBindings base Γ cf bindings).1
            (walk base (walkBindings base Γ cf bindings).2.1 (walkBindings base Γ cf bindings).2.2 body)) = true
    | [], _, _, Γ, cf, env, hG, hf => by
      rw [walkBindings]; simp only []
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ cf env hG hf
    | (x, r, er) :: rest, hx, hr, Γ, cf, env, hG, hf => by
      rw [walkBindings]; simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      exact ⟨⟨hr _ (.head _) Γ cf env hG hfr, hxe⟩,
        walkBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
          (fun b hb' => hr b (.tail _ hb')) ((x, walk base Γ cf r) :: dropEnvFact x Γ)
          (dropConsFacts x cf) (x :: env) (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

/-! ## `LCARel` Soundness for Rules 1–7 -/

/-- Rule 1: `DropList 1 (MkCons h t) ⟶ retainEvalTraceFree base Γ h t`. -/
theorem dropList_one_mkCons_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {h t : Expr} (ty₁ : BuiltinType)
    (hcompat : mkConsCompatible Γ h t = true) :
    LCARel base Γ C
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer 1, ty₁)))
        (.App (.App (.Force (.Builtin .MkCons)) h) t))
      (retainEvalTraceFree base Γ h t) := by
  intro env tm hG hd hfresh _ _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.2.1.2
  have hft : freshIn env t = true := hfresh.2.2
  obtain ⟨t1, tcons, ht1, htcons, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at ht1; cases ht1
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer 1, ty₁)))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
          .arg tt ρ :: .funV (.VBuiltin .DropList [.VCon (.Integer 1)] (.one .argV)) :: π) ρ th) := by
    intro π ρ
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 8 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tt, htt, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h htotal.1 hF.1 hd hfh
      (wellSized_of_wellFormed henv) hth
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer 1, ty₁)))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .DropList [.VCon (.Integer 1)] (.one .argV)) :: π) ρ tt) :=
      reaches_trans (hhead π ρ) (reaches_trans (halts_on_stack hvh _) (reaches_of_steps 2 rfl))
    refine obsRefines_of_reaches hsrc (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vt hvt
    obtain ⟨ty, x, xs, hcons, _, hxs⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF.1 hd hfh hft hth htt hvh hvt)
    have hfin : Reaches
        (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .DropList [.VCon (.Integer 1)] (.one .argV)) :: π) vt)
        (.ret π vt) :=
      reaches_trans (ret_builtin_final rfl rfl hcons)
        (by rw [← hxs]; exact ret_builtin_final rfl rfl (eval_dropList_one ty x xs))
    exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr h) (maxUidExpr t) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_t : (freeVars t).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htt' : lowerTotalExpr (unused :: env) t = some (renameTerm (shiftRename 1) tt) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused t hunused_t, htt]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tt)) th, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, hth, htt']; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vh hvh
      have hclosedT := MIR.lowerTotalExpr_closedAt htt
      refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
      refine obsRefines_trans ?_ (obsEq_shift vh henv hπ hclosedT).1
      refine obsRefines_of_continuation ?_
      intro vt hvt
      obtain ⟨ty, x, xs, hcons, _, hxs⟩ :=
        mkCons_compat_eval (mkCons_compat_sound hcompat hF.1 hd hfh hft hth htt hvh hvt)
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
            .funV (.VBuiltin .DropList [.VCon (.Integer 1)] (.one .argV)) :: π) vt)
          (.ret π vt) :=
        reaches_trans (ret_builtin_final rfl rfl hcons)
          (by rw [← hxs]; exact ret_builtin_final rfl rfl (eval_dropList_one ty x xs))
      exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- Rule 2: `DropList k (MkCons h t) ⟶ DropList (k - 1) t` when `1 < k < 2^63`,
    `mkConsCompatible Γ h t`, `totalWithFacts 64 Γ h`, and `semanticTraceFree h`. -/
theorem dropList_succ_mkCons_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {k : Int} (tyk : BuiltinType) {h t : Expr}
    (hk1 : 1 < k) (hkMax : k < ((2 ^ 63 : Nat) : Int))
    (hcompat : mkConsCompatible Γ h t = true)
    (htot : totalWithFacts 64 Γ h = true) :
    LCARel base Γ C
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer k, tyk)))
        (.App (.App (.Force (.Builtin .MkCons)) h) t))
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))) t) := by
  intro env tm _ hd hfresh _ _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.2.1.2
  have hft : freshIn env t = true := hfresh.2.2
  obtain ⟨tk, tcons, htk, htcons, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at htk; cases htk
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  refine ⟨.Apply (.Apply (.Force (.Builtin .DropList))
      (.Constant (.Integer (k - 1), .AtomicType .TypeInteger))) tt,
    by rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
      lowerTotalExpr_lit, htt]; rfl, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h htot hF.1 hd hfh
    (wellSized_of_wellFormed henv) hth
  have hsrcHead : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer k, tyk)))
        (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
      (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
        .funV (.VBuiltin .DropList [.VCon (.Integer k)] (.one .argV)) :: π) ρ tt) := by
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (reaches_of_steps 8 rfl) ?_
    refine reaches_trans (halts_on_stack hvh _) ?_
    exact reaches_of_steps 2 rfl
  have htgtHead : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList))
        (.Constant (.Integer (k - 1), .AtomicType .TypeInteger))) tt))
      (.compute (.funV (.VBuiltin .DropList [.VCon (.Integer (k - 1))] (.one .argV)) :: π) ρ tt) := by
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 2 rfl
  refine obsRefines_of_reaches hsrcHead htgtHead ?_
  refine obsRefines_of_continuation ?_
  intro vt hvt
  obtain ⟨ty, x, xs, hcons, _, hxs⟩ :=
    mkCons_compat_eval (mkCons_compat_sound hcompat hF.1 hd hfh hft hth htt hvh hvt)
  obtain ⟨hev1, hev2⟩ := eval_dropList_succ hk1 hkMax ty x xs
  have hL : Reaches
      (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
        .funV (.VBuiltin .DropList [.VCon (.Integer k)] (.one .argV)) :: π) vt)
      (.ret π (.VCon (.ConstList ty (xs.drop (k - 1).toNat)))) :=
    reaches_trans (ret_builtin_final rfl rfl hcons) (ret_builtin_final rfl rfl hev1)
  have hR : Reaches
      (.ret (.funV (.VBuiltin .DropList [.VCon (.Integer (k - 1))] (.one .argV)) :: π) vt)
      (.ret π (.VCon (.ConstList ty (xs.drop (k - 1).toNat)))) := by
    rw [← hxs]; exact ret_builtin_final rfl rfl hev2
  exact obsRefines_of_reaches hL hR (obsRefines_refl _)

/-- Rule 3: `DropList k (MkNilData u) ⟶ retainEvalTraceFree base Γ u emptyDataListLit` and
    `DropList k (MkNilPairData u) ⟶ retainEvalTraceFree base Γ u emptyPairDataListLit` when
    `int64Ok k && knownUnit 64 Γ u`. -/
theorem dropList_mkNil_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {k : Int} (tyk : BuiltinType) (isPair : Bool) {u : Expr}
    (hok : int64Ok k = true) (hu : knownUnit 64 Γ u = true) :
    LCARel base Γ C
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer k, tyk)))
        (.App (.Builtin (if isPair then .MkNilPairData else .MkNilData)) u))
      (retainEvalTraceFree base Γ u (if isPair then emptyPairDataListLit else emptyDataListLit)) := by
  intro env tm hG hd hfresh _ _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfu : freshIn env u = true := hfresh.2.2
  obtain ⟨tk, tnil, htk, htnil, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at htk; cases htk
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htnil
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer k, tyk)))
          (.Apply (.Builtin (if isPair then .MkNilPairData else .MkNilData)) tu)))
        (.compute (.funV (.VBuiltin (if isPair then .MkNilPairData else .MkNilData) [] (.one .argV)) ::
          .funV (.VBuiltin .DropList [.VCon (.Integer k)] (.one .argV)) :: π) ρ tu) := by
    intro π ρ
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    cases isPair <;> exact reaches_of_steps 5 rfl
  let emptyLit := if isPair then emptyPairDataListLit else emptyDataListLit
  let emptyConst : Const := if isPair then .pairDataList [] else .dataList []
  let emptyTy : BuiltinType := if isPair then pairDataType else dataType
  have hemptyLow : lowerTotalExpr env emptyLit = some (.Constant (emptyConst, .TypeOperator (.TypeList emptyTy))) := by
    cases isPair <;> simp [emptyLit, emptyConst, emptyTy, emptyDataListLit, emptyPairDataListLit, lowerTotalExpr_lit, dataType, pairDataType] <;> rfl
  have hemptyEval : evalBuiltin (if isPair then .MkNilPairData else .MkNilData) [.VCon .Unit] =
      some (.VCon emptyConst) := by
    cases isPair
    · exact eval_mkNilData_unit
    · exact eval_mkNilPairData_unit
  have hdropEval : evalBuiltin .DropList [.VCon emptyConst, .VCon (.Integer k)] =
      some (.VCon emptyConst) := by
    cases isPair
    · exact eval_dropList_nil hok dataType
    · exact eval_dropList_nil hok pairDataType
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (emptyConst, .TypeOperator (.TypeList emptyTy)), hemptyLow, ?_⟩
    intro ρ π henv _ _ hF
    obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF.1 hd hfu
      (wellSized_of_wellFormed henv) htu
    have hw_unit : vu = .VCon .Unit := EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF.1 hd htu hvu
    subst hw_unit
    have hfin : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer k, tyk)))
          (.Apply (.Builtin (if isPair then .MkNilPairData else .MkNilData)) tu)))
        (.ret π (.VCon emptyConst)) := by
      refine reaches_trans (hhead π ρ) ?_
      refine reaches_trans (halts_on_stack hvu _) ?_
      refine reaches_trans (ret_builtin_final rfl rfl hemptyEval) ?_
      exact ret_builtin_final rfl rfl hdropEval
    exact obsRefines_of_reaches hfin (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr u) (maxUidExpr emptyLit) + 1)
      origin := .gen
      hint := "evaluated" }
    have hemptyLow' : lowerTotalExpr (unused :: env) emptyLit =
        some (.Constant (emptyConst, .TypeOperator (.TypeList emptyTy))) := by
      cases isPair <;> simp [emptyLit, emptyConst, emptyTy, emptyDataListLit, emptyPairDataListLit, lowerTotalExpr_lit, dataType, pairDataType] <;> rfl
    refine ⟨.Apply (.Lam 0 (.Constant (emptyConst, .TypeOperator (.TypeList emptyTy)))) tu, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htu, hemptyLow']; rfl
    · intro ρ π _ _ _ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vu hvu
      have hw_unit : vu = .VCon .Unit := EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF.1 hd htu hvu
      subst hw_unit
      have hL : Reaches
          (.ret (.funV (.VBuiltin (if isPair then .MkNilPairData else .MkNilData) [] (.one .argV)) ::
            .funV (.VBuiltin .DropList [.VCon (.Integer k)] (.one .argV)) :: π) (.VCon .Unit))
          (.ret π (.VCon emptyConst)) :=
        reaches_trans (ret_builtin_final rfl rfl hemptyEval) (ret_builtin_final rfl rfl hdropEval)
      have hR : Reaches (.ret (.funV (.VLam (.Constant (emptyConst, .TypeOperator (.TypeList emptyTy))) ρ) :: π) (.VCon .Unit))
          (.ret π (.VCon emptyConst)) :=
        reaches_of_steps 2 rfl
      exact obsRefines_of_reaches hL hR (obsRefines_refl _)

/-- Rule 4: `Case (MkCons h t) (consAlt :: rest) ⟶ .Let [(vh, h, false), (vt, t, false)] (.App (.App consAlt (.Var vh)) (.Var vt))`
    when `rest.length ≤ 1 && mkConsCompatible Γ h t`, with fresh `vh, vt` strictly above `base` and `maxUidExpr`. -/
theorem case_mkCons_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {h t consAlt : Expr} {rest : List Expr}
    (hlen : rest.length ≤ 1) (hcompat : mkConsCompatible Γ h t = true) :
    let whole := Expr.Case (.App (.App (.Force (.Builtin .MkCons)) h) t) (consAlt :: rest)
    let m := max (base + 1) (maxUidExpr whole + 1)
    let vh : VarId := { uid := m, origin := .gen, hint := "head" }
    let vt : VarId := { uid := m + 1, origin := .gen, hint := "tail" }
    LCARel base Γ C whole (.Let [(vh, h, false), (vt, t, false)] (.App (.App consAlt (.Var vh)) (.Var vt))) := by
  intro whole m vh vt env tm hG hd hfresh _ _ _ hlow
  dsimp [whole] at hfresh
  simp only [freshIn, freshInList] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨⟨_, hfh⟩, hft⟩, hfc, _⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htscrut
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases htc : lowerTotalExpr env consAlt with
  | none => rw [htc] at htalts; cases htalts
  | some tcons =>
    rw [htc] at htalts
    cases htr : MIR.lowerTotalExprList env rest with
    | none => rw [htr] at htalts; cases htalts
    | some trest =>
      rw [htr] at htalts; cases htalts
      have hvh_ne : (vt == vh) = false := by
        rw [VarId.beq_false_iff]; right; dsimp [vh, vt]; omega
      have htt_le : maxUidExpr t ≤ maxUidExpr whole := by
        dsimp [whole]; simp only [maxUidExpr]; omega
      have htc_le : maxUidExpr consAlt ≤ maxUidExpr whole := by
        dsimp [whole]; simp only [maxUidExpr, maxUidExprList]; omega
      have hunused_t : (freeVars t).contains vh = false := by
        apply maxUidExpr_fresh; dsimp [vh, m]; omega
      have hunused_c1 : (freeVars consAlt).contains vh = false := by
        apply maxUidExpr_fresh; dsimp [vh, m]; omega
      have hunused_c2 : (freeVars consAlt).contains vt = false := by
        apply maxUidExpr_fresh; dsimp [vt, m]; omega
      have htt' : lowerTotalExpr (vh :: env) t = some (renameTerm (shiftRename 1) tt) := by
        rw [MIR.lowerTotalExpr_prepend_unused env vh t hunused_t, htt]; rfl
      have htc' : lowerTotalExpr (vt :: vh :: env) consAlt =
          some (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) tcons)) := by
        rw [MIR.lowerTotalExpr_prepend_unused (vh :: env) vt consAlt hunused_c2,
          MIR.lowerTotalExpr_prepend_unused env vh consAlt hunused_c1, htc]; rfl
      have hvh_var : lowerTotalExpr (vt :: vh :: env) (.Var vh) = some (.Var 2) := by
        rw [lowerTotalExpr_var, envLookupT_cons_neq vt vh (vh :: env) hvh_ne,
          MIR.envLookupT_cons_of_beq (varId_beq_self vh) env]; rfl
      have hvt_var : lowerTotalExpr (vt :: vh :: env) (.Var vt) = some (.Var 1) := by
        rw [lowerTotalExpr_var, MIR.envLookupT_cons_of_beq (varId_beq_self vt) (vh :: env)]; rfl
      let tcons2 := renameTerm (shiftRename 1) (renameTerm (shiftRename 1) tcons)
      let tt1 := renameTerm (shiftRename 1) tt
      let tgt := Term.Apply (.Lam 0 (.Apply (.Lam 0 (.Apply (.Apply tcons2 (.Var 2)) (.Var 1))) tt1)) th
      have htgt : lowerTotalExpr env (.Let [(vh, h, false), (vt, t, false)] (.App (.App consAlt (.Var vh)) (.Var vt))) =
          some tgt := by
        rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, hth]
        dsimp [Bind.bind, Option.bind]
        rw [lowerTotalExpr_let_single, htt', MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, htc', hvh_var, hvt_var]
        rfl
      refine ⟨tgt, htgt, ?_⟩
      intro ρ π henv hlen hπ hF
      have hsrcHead : Reaches
          (.compute π ρ (.Case (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt) (tcons :: trest)))
          (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
            .arg tt ρ :: .caseScrutinee (tcons :: trest) ρ :: π) ρ th) :=
        reaches_of_steps 7 rfl
      have htgtHead : Reaches (.compute π ρ tgt)
          (.compute (.funV (.VLam (.Apply (.Lam 0 (.Apply (.Apply tcons2 (.Var 2)) (.Var 1))) tt1) ρ) :: π) ρ th) :=
        reaches_of_steps 3 rfl
      refine obsRefines_of_reaches hsrcHead htgtHead ?_
      refine obsRefines_of_continuation ?_
      intro vh_val hvh_halt
      have hvh_wf : ValueWellFormed vh_val :=
        halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt hth) hvh_halt
      have henv₁ : EnvWellFormed (env.length + 1) (ρ.extend vh_val) :=
        envWellFormed_extend env.length henv hlen hvh_wf
      have hlen₁ : env.length + 1 ≤ (ρ.extend vh_val).length := by
        simp [CekEnv.extend, CekEnv.length]; omega
      have hstk : StackWellFormed (.funV (.VLam (.Apply (.Apply tcons2 (.Var 2)) (.Var 1)) (ρ.extend vh_val)) :: π) := by
        have hclosed2 : closedAt (env.length + 2) tcons2 = true :=
          Moist.Verified.closedAt_renameTerm_shiftRename _ (env.length + 1) 1 (Nat.le_refl 1) (by omega)
            (Moist.Verified.closedAt_renameTerm_shiftRename tcons env.length 1 (Nat.le_refl 1) (by omega)
              (MIR.lowerTotalExpr_closedAt htc))
        exact .cons (.funV (.vlam henv₁ hlen₁ (by
          simp only [closedAt, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hclosed2, by omega⟩, by omega⟩))) hπ
      refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 4 rfl) ?_
      refine obsRefines_trans ?_ (obsEq_shift vh_val henv hstk (MIR.lowerTotalExpr_closedAt htt)).1
      refine obsRefines_of_continuation ?_
      intro vt_val hvt_halt
      have hvt_wf : ValueWellFormed vt_val :=
        halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt htt) hvt_halt
      obtain ⟨ty, x, xs, hcons, hx_eq, hxs_eq⟩ :=
        mkCons_compat_eval (mkCons_compat_sound hcompat hF.1 hd hfh hft hth htt hvh_halt hvt_halt)
      have hlen_trest : trest.length = rest.length := CaseMerge.lowerTotalExprList_length htr
      have hcond_false : (decide ((2 : Nat) > 0) && decide (trest.length + 1 > 2)) = false := by
        simp only [hlen_trest, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      have hcase_step : step (.ret (.caseScrutinee (tcons :: trest) ρ :: π) (.VCon (.ConstList ty (x :: xs)))) =
          .compute (.applyArg (.VCon x) :: .applyArg (.VCon (.ConstList ty xs)) :: π) ρ tcons := by
        dsimp [step, constToTagAndFields]
        rw [hcond_false]; rfl
      have hsrcTail : Reaches
          (.ret (.funV (.VBuiltin .MkCons [vh_val] (.one .argV)) :: .caseScrutinee (tcons :: trest) ρ :: π) vt_val)
          (.compute (.applyArg vh_val :: .applyArg vt_val :: π) ρ tcons) := by
        refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
        rw [← hx_eq, ← hxs_eq]
        exact ⟨1, hcase_step⟩
      have htgtTail : Reaches
          (.ret (.funV (.VLam (.Apply (.Apply tcons2 (.Var 2)) (.Var 1)) (ρ.extend vh_val)) :: π) vt_val)
          (.compute π ((ρ.extend vh_val).extend vt_val) (.Apply (.Apply tcons2 (.Var 2)) (.Var 1))) :=
        ⟨1, rfl⟩
      refine obsRefines_of_reaches hsrcTail htgtTail ?_
      exact obs_applyArg2_let henv hlen hπ hvh_wf hvt_wf (MIR.lowerTotalExpr_closedAt htc)

/-- Rule 5: `Case (MkPairData a b) [pairAlt] ⟶ .Let [(va, a, false), (vb, b, false)] (.App (.App pairAlt (.Var va)) (.Var vb))`
    when `knownData 64 Γ a && knownData 64 Γ b`, with fresh `va, vb` strictly above `base` and `maxUidExpr`. -/
theorem case_mkPairData_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {a b pairAlt : Expr}
    (ha : knownData 64 Γ a = true) (hb : knownData 64 Γ b = true) :
    let whole := Expr.Case (.App (.App (.Builtin .MkPairData) a) b) [pairAlt]
    let m := max (base + 1) (maxUidExpr whole + 1)
    let va : VarId := { uid := m, origin := .gen, hint := "fst" }
    let vb : VarId := { uid := m + 1, origin := .gen, hint := "snd" }
    LCARel base Γ C whole (.Let [(va, a, false), (vb, b, false)] (.App (.App pairAlt (.Var va)) (.Var vb))) := by
  intro whole m va vb env tm hG hd hfresh _ _ _ hlow
  dsimp [whole] at hfresh
  simp only [freshIn, freshInList] at hfresh
  simp only [Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨⟨⟨_, hfa⟩, hfb⟩, hfp⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ta, tb, hta, htb, rfl⟩ := lowerTotalExpr_binary htscrut
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases htp : lowerTotalExpr env pairAlt with
  | none => rw [htp] at htalts; cases htalts
  | some tpair =>
    rw [htp, MIR.lowerTotalExprList_nil] at htalts; cases htalts
    have hva_ne : (vb == va) = false := by
      rw [VarId.beq_false_iff]; right; dsimp [va, vb]; omega
    have htb_le : maxUidExpr b ≤ maxUidExpr whole := by
      dsimp [whole]; simp only [maxUidExpr]; omega
    have htp_le : maxUidExpr pairAlt ≤ maxUidExpr whole := by
      dsimp [whole]; simp only [maxUidExpr, maxUidExprList]; omega
    have hunused_b : (freeVars b).contains va = false := by
      apply maxUidExpr_fresh; dsimp [va, m]; omega
    have hunused_p1 : (freeVars pairAlt).contains va = false := by
      apply maxUidExpr_fresh; dsimp [va, m]; omega
    have hunused_p2 : (freeVars pairAlt).contains vb = false := by
      apply maxUidExpr_fresh; dsimp [vb, m]; omega
    have htb' : lowerTotalExpr (va :: env) b = some (renameTerm (shiftRename 1) tb) := by
      rw [MIR.lowerTotalExpr_prepend_unused env va b hunused_b, htb]; rfl
    have htp' : lowerTotalExpr (vb :: va :: env) pairAlt =
        some (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) tpair)) := by
      rw [MIR.lowerTotalExpr_prepend_unused (va :: env) vb pairAlt hunused_p2,
        MIR.lowerTotalExpr_prepend_unused env va pairAlt hunused_p1, htp]; rfl
    have hva_var : lowerTotalExpr (vb :: va :: env) (.Var va) = some (.Var 2) := by
      rw [lowerTotalExpr_var, envLookupT_cons_neq vb va (va :: env) hva_ne,
        MIR.envLookupT_cons_of_beq (varId_beq_self va) env]; rfl
    have hvb_var : lowerTotalExpr (vb :: va :: env) (.Var vb) = some (.Var 1) := by
      rw [lowerTotalExpr_var, MIR.envLookupT_cons_of_beq (varId_beq_self vb) (va :: env)]; rfl
    let tpair2 := renameTerm (shiftRename 1) (renameTerm (shiftRename 1) tpair)
    let tb1 := renameTerm (shiftRename 1) tb
    let tgt := Term.Apply (.Lam 0 (.Apply (.Lam 0 (.Apply (.Apply tpair2 (.Var 2)) (.Var 1))) tb1)) ta
    have htgt : lowerTotalExpr env (.Let [(va, a, false), (vb, b, false)] (.App (.App pairAlt (.Var va)) (.Var vb))) =
        some tgt := by
      rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, hta]
      dsimp [Bind.bind, Option.bind]
      rw [lowerTotalExpr_let_single, htb', MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, htp', hva_var, hvb_var]
      rfl
    refine ⟨tgt, htgt, ?_⟩
    intro ρ π henv hlen hπ hF
    have hsrcHead : Reaches
        (.compute π ρ (.Case (.Apply (.Apply (.Builtin .MkPairData) ta) tb) [tpair]))
        (.compute (.funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: .caseScrutinee [tpair] ρ :: π) ρ ta) :=
      reaches_of_steps 5 rfl
    have htgtHead : Reaches (.compute π ρ tgt)
        (.compute (.funV (.VLam (.Apply (.Lam 0 (.Apply (.Apply tpair2 (.Var 2)) (.Var 1))) tb1) ρ) :: π) ρ ta) :=
      reaches_of_steps 3 rfl
    refine obsRefines_of_reaches hsrcHead htgtHead ?_
    refine obsRefines_of_continuation ?_
    intro va_val hva_halt
    obtain ⟨da, rfl⟩ := ByteListAlgebra.knownData_sound PF_hP 64 Γ a ha hF.1 hd hfa hta hva_halt
    have henv₁ : EnvWellFormed (env.length + 1) (ρ.extend (.VCon (.Data da))) :=
      envWellFormed_extend env.length henv hlen (.vcon (.Data da))
    have hlen₁ : env.length + 1 ≤ (ρ.extend (.VCon (.Data da))).length := by
      simp [CekEnv.extend, CekEnv.length]; omega
    have hstk : StackWellFormed (.funV (.VLam (.Apply (.Apply tpair2 (.Var 2)) (.Var 1)) (ρ.extend (.VCon (.Data da)))) :: π) := by
      have hclosed2 : closedAt (env.length + 2) tpair2 = true :=
        Moist.Verified.closedAt_renameTerm_shiftRename _ (env.length + 1) 1 (Nat.le_refl 1) (by omega)
          (Moist.Verified.closedAt_renameTerm_shiftRename tpair env.length 1 (Nat.le_refl 1) (by omega)
            (MIR.lowerTotalExpr_closedAt htp))
      exact .cons (.funV (.vlam henv₁ hlen₁ (by
        simp only [closedAt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hclosed2, by omega⟩, by omega⟩))) hπ
    refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 4 rfl) ?_
    refine obsRefines_trans ?_ (obsEq_shift (.VCon (.Data da)) henv hstk (MIR.lowerTotalExpr_closedAt htb)).1
    refine obsRefines_of_continuation ?_
    intro vb_val hvb_halt
    obtain ⟨db, rfl⟩ := ByteListAlgebra.knownData_sound PF_hP 64 Γ b hb hF.1 hd hfb htb hvb_halt
    have hcase_step : step (.ret (.caseScrutinee [tpair] ρ :: π) (.VCon (Const.pairData (da, db)))) =
        .compute (.applyArg (.VCon (.Data da)) :: .applyArg (.VCon (.Data db)) :: π) ρ tpair := by
      simp [step, Const.pairData, constToTagAndFields]
    have hsrcTail : Reaches
        (.ret (.funV (.VBuiltin .MkPairData [.VCon (.Data da)] (.one .argV)) :: .caseScrutinee [tpair] ρ :: π)
          (.VCon (.Data db)))
        (.compute (.applyArg (.VCon (.Data da)) :: .applyArg (.VCon (.Data db)) :: π) ρ tpair) :=
      reaches_trans (ret_builtin_final rfl rfl (eval_mkPairData da db)) ⟨1, hcase_step⟩
    have htgtTail : Reaches
        (.ret (.funV (.VLam (.Apply (.Apply tpair2 (.Var 2)) (.Var 1)) (ρ.extend (.VCon (.Data da)))) :: π)
          (.VCon (.Data db)))
        (.compute π ((ρ.extend (.VCon (.Data da))).extend (.VCon (.Data db))) (.Apply (.Apply tpair2 (.Var 2)) (.Var 1))) :=
      ⟨1, rfl⟩
    refine obsRefines_of_reaches hsrcTail htgtTail ?_
    exact obs_applyArg2_let henv hlen hπ (.vcon _) (.vcon _) (MIR.lowerTotalExpr_closedAt htp)

/-- Rule 6: `Case (MkNilData u) [consAlt, nilAlt] ⟶ retainEvalTraceFree base Γ u nilAlt` and
    `Case (MkNilPairData u) [consAlt, nilAlt] ⟶ retainEvalTraceFree base Γ u nilAlt` when
    `knownUnit 64 Γ u`. -/
theorem case_mkNil_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} (isPair : Bool) {u consAlt nilAlt : Expr}
    (hu : knownUnit 64 Γ u = true) :
    LCARel base Γ C
      (.Case (.App (.Builtin (if isPair then .MkNilPairData else .MkNilData)) u) [consAlt, nilAlt])
      (retainEvalTraceFree base Γ u nilAlt) := by
  intro env tm hG hd hfresh _ _ _ hlow
  simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hfresh
  obtain ⟨⟨_, hfu⟩, _, hfnil⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htscrut
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases htc : lowerTotalExpr env consAlt with
  | none => rw [htc] at htalts; cases htalts
  | some tcons =>
    rw [htc, MIR.lowerTotalExprList_cons] at htalts
    cases htn : lowerTotalExpr env nilAlt with
    | none => rw [htn] at htalts; cases htalts
    | some tnil =>
      rw [htn, MIR.lowerTotalExprList_nil] at htalts; cases htalts
      have hhead : ∀ (π : Stack) (ρ : CekEnv),
          Reaches
            (.compute π ρ (.Case (.Apply (.Builtin (if isPair then .MkNilPairData else .MkNilData)) tu) [tcons, tnil]))
            (.compute (.funV (.VBuiltin (if isPair then .MkNilPairData else .MkNilData) [] (.one .argV)) ::
              .caseScrutinee [tcons, tnil] ρ :: π) ρ tu) :=
        fun π ρ => by cases isPair <;> exact reaches_of_steps 4 rfl
      have hemptyEval : evalBuiltin (if isPair then .MkNilPairData else .MkNilData) [.VCon .Unit] =
          some (.VCon (if isPair then .pairDataList [] else .dataList [])) := by
        cases isPair
        · exact eval_mkNilData_unit
        · exact eval_mkNilPairData_unit
      unfold retainEvalTraceFree
      split
      · rename_i htotal
        simp only [Bool.and_eq_true] at htotal
        refine ⟨tnil, htn, ?_⟩
        intro ρ π henv _ _ hF
        obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF.1 hd hfu
          (wellSized_of_wellFormed henv) htu
        have hw_unit : vu = .VCon .Unit := EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF.1 hd htu hvu
        subst hw_unit
        have hfin : Reaches
            (.compute π ρ (.Case (.Apply (.Builtin (if isPair then .MkNilPairData else .MkNilData)) tu) [tcons, tnil]))
            (.compute π ρ tnil) := by
          refine reaches_trans (hhead π ρ) ?_
          refine reaches_trans (halts_on_stack hvu _) ?_
          refine reaches_trans (ret_builtin_final rfl rfl hemptyEval) ?_
          exact ⟨1, by cases isPair <;> rfl⟩
        exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)
      · let unused : VarId := {
          uid := max base (max (maxUidExpr u) (maxUidExpr nilAlt) + 1)
          origin := .gen
          hint := "evaluated" }
        have hunused_nil : (freeVars nilAlt).contains unused = false := by
          apply maxUidExpr_fresh; simp [unused]; omega
        have htn' : lowerTotalExpr (unused :: env) nilAlt = some (renameTerm (shiftRename 1) tnil) := by
          rw [MIR.lowerTotalExpr_prepend_unused env unused nilAlt hunused_nil, htn]; rfl
        refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tnil)) tu, ?_, ?_⟩
        · rw [lowerTotalExpr_let_single, htu, htn']; rfl
        · intro ρ π henv _ hπ hF
          refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
          refine obsRefines_of_continuation ?_
          intro vu hvu
          have hw_unit : vu = .VCon .Unit := EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF.1 hd htu hvu
          subst hw_unit
          have hL : Reaches
              (.ret (.funV (.VBuiltin (if isPair then .MkNilPairData else .MkNilData) [] (.one .argV)) ::
                .caseScrutinee [tcons, tnil] ρ :: π) (.VCon .Unit))
              (.compute π ρ tnil) :=
            reaches_trans (ret_builtin_final rfl rfl hemptyEval)
              ⟨1, by cases isPair <;> rfl⟩
          exact obsRefines_of_reaches hL (reaches_of_steps 1 rfl)
            (obsEq_shift (.VCon .Unit) henv hπ (MIR.lowerTotalExpr_closedAt htn)).1

/-- Rule 7a: `MkCons (.Var h') (.Var t') ⟶ .Var xs` when `lookupConsFact C h' t' = some xs`. -/
theorem consFact_mkCons_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {h' t' xs : VarId}
    (hlook : lookupConsFact C h' t' = some xs) :
    LCARel base Γ C (.App (.App (.Force (.Builtin .MkCons)) (.Var h')) (.Var t')) (.Var xs) := by
  intro env tm _ _ _ _ _ hC hlow
  obtain ⟨th', tt', hth', htt', rfl⟩ := lowerTotalExpr_forced1_binary hlow
  obtain ⟨ih₀, hih₀, rfl⟩ := lowerTotalExpr_var_some hth'
  obtain ⟨it₀, hit₀, rfl⟩ := lowerTotalExpr_var_some htt'
  obtain ⟨_, _, hmem, _, _⟩ := lookupConsFact_spec hlook
  obtain ⟨ixs₀, hixs₀⟩ := Option.isSome_iff_exists.mp (hC _ hmem).2.2
  refine ⟨.Var (ixs₀ + 1), by rw [lowerTotalExpr_var, hixs₀]; rfl, ?_⟩
  intro ρ π _ _ _ hF
  obtain ⟨ih, it, ixs, hih, hit, hixs, hdisj⟩ := lookupConsFact_holds hlook hF.2
  rw [hih₀] at hih; cases hih
  rw [hit₀] at hit; cases hit
  rw [hixs₀] at hixs; cases hixs
  have hhead : ∀ vh vt,
      Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .MkCons)) (.Var (ih₀ + 1))) (.Var (it₀ + 1))))
        (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) :: π) vt) → True := fun _ _ _ => trivial
  rcases hdisj with ⟨d, ds, hvh, hvt, hvxs⟩ | ⟨p, ps, hvh, hvt, hvxs⟩
  · have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .MkCons)) (.Var (ih₀ + 1))) (.Var (it₀ + 1))))
        (.ret π (.VCon (.dataList (d :: ds)))) := by
      refine reaches_trans (reaches_of_steps 6 rfl :
        Reaches _ (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) :: .arg (.Var (it₀ + 1)) ρ :: π) ρ (.Var (ih₀ + 1)))) ?_
      refine reaches_trans (⟨1, by dsimp [steps, step]; rw [hvh]⟩ :
        Reaches _ (.ret (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) :: .arg (.Var (it₀ + 1)) ρ :: π) (.VCon (.Data d)))) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (⟨1, by dsimp [steps, step]; rw [hvt]⟩ :
        Reaches _ (.ret (.funV (.VBuiltin .MkCons [.VCon (.Data d)] (.one .argV)) :: π) (.VCon (.dataList ds)))) ?_
      exact ret_builtin_final rfl rfl (eval_mkCons_data d ds)
    have htgt : Reaches (.compute π ρ (.Var (ixs₀ + 1))) (.ret π (.VCon (.dataList (d :: ds)))) :=
      ⟨1, by dsimp [steps, step]; rw [hvxs]⟩
    exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
  · have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .MkCons)) (.Var (ih₀ + 1))) (.Var (it₀ + 1))))
        (.ret π (.VCon (.pairDataList (p :: ps)))) := by
      refine reaches_trans (reaches_of_steps 6 rfl :
        Reaches _ (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) :: .arg (.Var (it₀ + 1)) ρ :: π) ρ (.Var (ih₀ + 1)))) ?_
      refine reaches_trans (⟨1, by dsimp [steps, step]; rw [hvh]⟩ :
        Reaches _ (.ret (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) :: .arg (.Var (it₀ + 1)) ρ :: π) (.VCon (Const.pairData p)))) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (⟨1, by dsimp [steps, step]; rw [hvt]⟩ :
        Reaches _ (.ret (.funV (.VBuiltin .MkCons [.VCon (Const.pairData p)] (.one .argV)) :: π) (.VCon (.pairDataList ps)))) ?_
      exact ret_builtin_final rfl rfl (eval_mkCons_pairData p.1 p.2 ps)
    have htgt : Reaches (.compute π ρ (.Var (ixs₀ + 1))) (.ret π (.VCon (.pairDataList (p :: ps)))) :=
      ⟨1, by dsimp [steps, step]; rw [hvxs]⟩
    exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-- Rule 7b: entering `.Lam h (.Lam t body)` of `Case (.Var xs) (.Lam h (.Lam t body) :: rest)`
    records `(h, t, xs)` in `consFacts` while dropping shadowed facts. -/
theorem case_var_consFact_lcaRel (base : Nat) {Γ : List (VarId × Expr)}
    {C : List (VarId × VarId × VarId)} {xs h t : VarId} {body body' : Expr}
    {rest rest' : List Expr}
    (hh_safe : GenSafe base h) (ht_safe : GenSafe base t)
    (hlen : rest.length ≤ 1)
    (hknown : (knownDataList 64 Γ (.Var xs) || knownPairDataList 64 Γ (.Var xs)) = true)
    (hbody : LCARel base (dropEnvFact t (dropEnvFact h Γ))
      ((h, t, xs) :: dropConsFacts t (dropConsFacts h C)) body body')
    (hrest : ListRel (LCARel base Γ C) rest rest') :
    LCARel base Γ C
      (.Case (.Var xs) (.Lam h (.Lam t body) :: rest))
      (.Case (.Var xs) (.Lam h (.Lam t body') :: rest')) := by
  intro env tm hG hd hfresh hk hsc hC hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨_, ⟨hh_none, ht_none, hbody_fr⟩, hrest_fr⟩ := hfresh
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ixs, hixs, rfl⟩ := lowerTotalExpr_var_some htscrut
  have hxs_fr' : (envLookupT env xs).isSome = true := by simp [hixs]
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases halt : lowerTotalExpr env (.Lam h (.Lam t body)) with
  | none => rw [halt] at htalts; cases htalts
  | some talt =>
    rw [halt] at htalts
    cases htrest_eq : MIR.lowerTotalExprList env rest with
    | none => rw [htrest_eq] at htalts; cases htalts
    | some trest =>
      rw [htrest_eq] at htalts; cases htalts
      rw [MIR.lowerTotalExpr_lam] at halt
      cases hlam2 : lowerTotalExpr (h :: env) (.Lam t body) with
      | none => rw [hlam2] at halt; cases halt
      | some tlam2 =>
        rw [hlam2] at halt; cases halt
        rw [MIR.lowerTotalExpr_lam] at hlam2
        cases htb : lowerTotalExpr (t :: h :: env) body with
        | none => rw [htb] at hlam2; cases hlam2
        | some tbody =>
          rw [htb] at hlam2; cases hlam2
          obtain ⟨hd₁, hk₁, hs₁, hnone₁⟩ := enter_binder hd hk hsc hh_none
          obtain ⟨hd₂, hk₂, hs₂, hnone₂⟩ := enter_binder hd₁ hk₁ hs₁ ht_none
          have hk_drop : dropEnvFact t (dropEnvFact h Γ) = Γ := by
            rw [dropEnvFact_bound hk hh_none, dropEnvFact_bound hk₁ ht_none]
          have hC_drop : dropConsFacts t (dropConsFacts h C) = C := by
            rw [dropConsFacts_bound hC hh_none, dropConsFacts_bound (hC.cons_env h) ht_none]
          have hth : (t == h) = false := by
            rw [envLookupT_cons] at ht_none
            split at ht_none
            · cases ht_none
            · rename_i hht; exact varId_beq_false_symm (by simpa using hht)
          have hh_ne_xs : (h == xs) = false :=
            varId_beq_false_symm (envLookupT_extend_neq hxs_fr' hh_none)
          have ht_ne_xs : (t == xs) = false :=
            varId_beq_false_symm (envLookupT_extend_neq hxs_fr' (isNone_of_cons_isNone ht_none))
          have hh_idx : envLookupT (t :: h :: env) h = some 1 := by
            rw [envLookupT_cons_neq t h (h :: env) hth,
              MIR.envLookupT_cons_of_beq (varId_beq_self h) env]; rfl
          have ht_idx : envLookupT (t :: h :: env) t = some 0 := by
            rw [MIR.envLookupT_cons_of_beq (varId_beq_self t) (h :: env)]
          have hxs_idx : envLookupT (t :: h :: env) xs = some (ixs + 2) := by
            rw [envLookupT_cons_neq t xs (h :: env) ht_ne_xs,
              envLookupT_cons_neq h xs env hh_ne_xs, hixs]; rfl
          have hC' : ConsFactsBound ((h, t, xs) :: dropConsFacts t (dropConsFacts h C)) (t :: h :: env) := by
            rw [hC_drop]
            exact ((hC.cons_env h).cons_env t).add ⟨by simp [hh_idx], by simp [ht_idx], by simp [hxs_idx]⟩
          obtain ⟨tbody', htbody', hrbody⟩ :=
            hbody (t :: h :: env) tbody (allG_cons ht_safe (allG_cons hh_safe hG)) hd₂ hbody_fr
              (by rw [hk_drop]; exact hk₂) (by rw [hk_drop]; exact hs₂) hC' htb
          obtain ⟨trest', htrest', hrrest⟩ :=
            LCARel.list hrest env trest hG hd hrest_fr hk hsc hC htrest_eq
          have hlow' : lowerTotalExpr env (.Case (.Var xs) (.Lam h (.Lam t body') :: rest')) =
              some (.Case (.Var (ixs + 1)) (.Lam 0 (.Lam 0 tbody') :: trest')) := by
            rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hixs,
              MIR.lowerTotalExprList_cons, MIR.lowerTotalExpr_lam, MIR.lowerTotalExpr_lam,
              htbody', htrest']; rfl
          refine ⟨_, hlow', ?_⟩
          intro ρ π henv hlen hπ hF
          obtain ⟨vxs, hvxs, _⟩ := envWellFormed_lookup env.length henv (n := ixs + 1) (by omega)
            (by have := envLookupT_bound env xs ixs hixs; omega)
          have hlen_trest : trest.length = rest.length := CaseMerge.lowerTotalExprList_length htrest_eq
          have hlen_trest' : trest'.length = rest'.length := CaseMerge.lowerTotalExprList_length htrest'
          have hnot_gt : ¬(2 < trest.length + 1) := by omega
          have hnot_gt' : ¬(2 < trest'.length + 1) := by
            have : rest.length = rest'.length := by
              cases rest with
              | nil =>
                cases rest' with
                | nil => rfl
                | cons _ _ => exact False.elim hrest
              | cons _ r0 =>
                cases r0 with
                | nil =>
                  cases rest' with
                  | nil => exact False.elim hrest
                  | cons _ r1 =>
                    cases r1 with
                    | nil => rfl
                    | cons _ _ => exact False.elim hrest.2
                | cons _ _ => simp at hlen
            omega
          have hxs_low : lowerTotalExpr env (.Var xs) = some (.Var (ixs + 1)) := by
            rw [lowerTotalExpr_var, hixs]; rfl
          have hxs_halt : Halts ρ (.Var (ixs + 1)) vxs := halts_var_of_lookup hvxs
          have runNil : ∀ (emptyConst : Const) (hcons : constToTagAndFields emptyConst = some (1, 2, [])),
              vxs = .VCon emptyConst →
              ObsRefines
                (.compute π ρ (.Case (.Var (ixs + 1)) (.Lam 0 (.Lam 0 tbody) :: trest)))
                (.compute π ρ (.Case (.Var (ixs + 1)) (.Lam 0 (.Lam 0 tbody') :: trest'))) := by
            intro emptyConst hcons hvxs_eq
            subst hvxs_eq
            cases trest with
            | nil =>
              cases trest' with
              | nil =>
                have h1 : steps 3 (.compute π ρ (.Case (.Var (ixs + 1)) [.Lam 0 (.Lam 0 tbody)])) = .error := by
                  simp [steps, step, hvxs, hcons]
                have h2 : steps 3 (.compute π ρ (.Case (.Var (ixs + 1)) [.Lam 0 (.Lam 0 tbody')])) = .error := by
                  simp [steps, step, hvxs, hcons]
                exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2) (obsRefines_refl _)
              | cons _ _ => exact False.elim hrrest
            | cons tnil trest0 =>
              cases trest0 with
              | nil =>
                cases trest' with
                | nil => exact False.elim hrrest
                | cons tnil' trest0' =>
                  cases trest0' with
                  | nil =>
                    have h1 : steps 3 (.compute π ρ (.Case (.Var (ixs + 1)) [.Lam 0 (.Lam 0 tbody), tnil])) =
                        .compute π ρ tnil := by
                      simp [steps, step, hvxs, hcons]
                    have h2 : steps 3 (.compute π ρ (.Case (.Var (ixs + 1)) [.Lam 0 (.Lam 0 tbody'), tnil'])) =
                        .compute π ρ tnil' := by
                      simp [steps, step, hvxs, hcons]
                    exact obsRefines_of_reaches (reaches_of_steps 3 h1) (reaches_of_steps 3 h2)
                      (hrrest.1 ρ π henv hlen hπ hF)
                  | cons _ _ => exact False.elim hrrest.2
              | cons _ _ => simp at hlen_trest; omega
          have runCons : ∀ (v₁ v₂ consConst : Const),
              vxs = .VCon consConst →
              constToTagAndFields consConst = some (0, 2, [.VCon v₁, .VCon v₂]) →
              ConsFactHolds (h, t, xs) (t :: h :: env) ((ρ.extend (.VCon v₁)).extend (.VCon v₂)) →
              ObsRefines
                (.compute π ρ (.Case (.Var (ixs + 1)) (.Lam 0 (.Lam 0 tbody) :: trest)))
                (.compute π ρ (.Case (.Var (ixs + 1)) (.Lam 0 (.Lam 0 tbody') :: trest'))) := by
            intro v₁ v₂ consConst hvxs_eq hcons hcf
            subst hvxs_eq
            let ρ₂ := (ρ.extend (.VCon v₁)).extend (.VCon v₂)
            have h1 : steps 7 (.compute π ρ (.Case (.Var (ixs + 1)) (.Lam 0 (.Lam 0 tbody) :: trest))) =
                .compute π ρ₂ tbody := by
              simp [steps, step, hvxs, hcons, hnot_gt, CekEnv.extend, ρ₂]
            have h2 : steps 7 (.compute π ρ (.Case (.Var (ixs + 1)) (.Lam 0 (.Lam 0 tbody') :: trest'))) =
                .compute π ρ₂ tbody' := by
              simp [steps, step, hvxs, hcons, hnot_gt', CekEnv.extend, ρ₂]
            have henv₂ : EnvWellFormed (t :: h :: env).length ρ₂ :=
              envWellFormed_extend (h :: env).length
                (envWellFormed_extend env.length henv hlen (.vcon v₁))
                (by simp [CekEnv.extend, CekEnv.length]; omega) (.vcon v₂)
            have hlen₂ : (t :: h :: env).length ≤ ρ₂.length := by
              simp [ρ₂, CekEnv.extend, CekEnv.length]; omega
            have hF₂ : LCAFacts (dropEnvFact t (dropEnvFact h Γ))
                ((h, t, xs) :: dropConsFacts t (dropConsFacts h C)) (t :: h :: env) ρ₂ := by
              rw [hk_drop, hC_drop]
              refine ⟨(hF.1.extend (.VCon v₁) hnone₁).extend (.VCon v₂) hnone₂,
                ((hF.2.extend (.VCon v₁) hC hh_none).extend (.VCon v₂) (hC.cons_env h) ht_none).add hcf⟩
            exact obsRefines_of_reaches (reaches_of_steps 7 h1) (reaches_of_steps 7 h2)
              (hrbody ρ₂ π henv₂ hlen₂ hπ hF₂)
          simp only [Bool.or_eq_true] at hknown
          rcases hknown with hk_dl | hk_pl
          · obtain ⟨ds, hvxs_eq⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ (.Var xs)
              hk_dl hF.1 hd (by simp [freshIn]) hxs_low hxs_halt
            cases ds with
            | nil => exact runNil (.dataList []) (by simp [Const.dataList, constToTagAndFields]) hvxs_eq
            | cons d₀ ds' =>
              refine runCons (.Data d₀) (.dataList ds') (.dataList (d₀ :: ds')) hvxs_eq
                (by simp [Const.dataList, constToTagAndFields]) ?_
              refine ⟨1, 0, ixs + 2, hh_idx, ht_idx, hxs_idx, .inl ⟨d₀, ds', rfl, rfl, ?_⟩⟩
              simpa [CekEnv.extend, CekEnv.lookup, hvxs_eq] using hvxs
          · obtain ⟨ps, hvxs_eq⟩ := ByteListAlgebra.knownPairDataList_sound PF_hP 64 Γ (.Var xs)
              hk_pl hF.1 hd (by simp [freshIn]) hxs_low hxs_halt
            cases ps with
            | nil => exact runNil (.pairDataList []) (by simp [Const.pairDataList, constToTagAndFields]) hvxs_eq
            | cons p₀ ps' =>
              refine runCons (Const.pairData p₀) (.pairDataList ps') (.pairDataList (p₀ :: ps')) hvxs_eq
                (by simp [Const.pairDataList, Const.pairData, constToTagAndFields]) ?_
              refine ⟨1, 0, ixs + 2, hh_idx, ht_idx, hxs_idx, .inr ⟨p₀, ps', rfl, rfl, ?_⟩⟩
              simpa [CekEnv.extend, CekEnv.lookup, hvxs_eq] using hvxs

/-! ## Combined Rewrite `LCARel` Soundness -/

theorem dropListRewriteStep_lcaRel (base : Nat) (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId)) {e next : Expr}
    (hstep : dropListRewriteStep base Γ e = some next) : LCARel base Γ C e next := by
  unfold dropListRewriteStep at hstep
  split at hstep
  · rename_i k tyk h_e t
    split at hstep
    · rename_i hk1
      have hkeq : k = 1 := by simpa using hk1
      subst hkeq
      split at hstep
      · rename_i hcompat; cases hstep
        exact dropList_one_mkCons_lcaRel base tyk hcompat
      · cases hstep
    · split at hstep
      · rename_i hk12
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk12
        split at hstep
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          cases hstep
          exact dropList_succ_mkCons_lcaRel base tyk hk12.1 hk12.2 hcond.1.1 hcond.1.2
        · cases hstep
      · cases hstep
  · rename_i k tyk u
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases hstep
      exact dropList_mkNil_lcaRel base tyk false hcond.1 hcond.2
    · cases hstep
  · rename_i k tyk u
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases hstep
      exact dropList_mkNil_lcaRel base tyk true hcond.1 hcond.2
    · cases hstep
  · cases hstep

theorem consFactRewriteStep_lcaRel (base : Nat) (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId)) {e next : Expr}
    (hstep : consFactRewriteStep C e = some next) : LCARel base Γ C e next := by
  unfold consFactRewriteStep at hstep
  split at hstep
  · rename_i h' t'
    cases hlook : lookupConsFact C h' t' with
    | none => simp [hlook] at hstep
    | some xs =>
      simp [hlook] at hstep; subst hstep
      exact consFact_mkCons_lcaRel base hlook
  · cases hstep

theorem appRewriteStep_lcaRel (base : Nat) (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId)) {e next : Expr}
    (hstep : appRewriteStep base Γ C e = some next) : LCARel base Γ C e next := by
  unfold appRewriteStep at hstep
  cases hd : dropListRewriteStep base Γ e with
  | some r =>
    rw [hd] at hstep; cases hstep
    exact dropListRewriteStep_lcaRel base Γ C hd
  | none =>
    rw [hd] at hstep
    exact consFactRewriteStep_lcaRel base Γ C (by simpa [Option.orElse] using hstep)

theorem appRewrite_lcaRel (base : Nat) (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId)) :
    ∀ e : Expr, LCARel base Γ C e (appRewrite base Γ C e)
  | e => by
    intro env t hG hd hf hk hs hC hlow
    unfold appRewrite
    split
    · rename_i hsome
      have hmem := Option.get_mem hsome
      have h1 := appRewriteStep_lcaRel base Γ C hmem env t hG hd hf hk hs hC hlow
      obtain ⟨t', ht', hr₁⟩ := h1
      have hfr' := appRewriteStep_fresh hG hf hmem
      have _dec := appRewriteStep_decreases hmem
      obtain ⟨t'', ht'', hr₂⟩ :=
        appRewrite_lcaRel base Γ C ((appRewriteStep base Γ C e).get hsome) env t' hG hd hfr' hk hs hC ht'
      exact ⟨t'', ht'', hr₁.trans hr₂⟩
    · exact ⟨t, hlow, FactRefines.refl _ _ _⟩
termination_by e => exprSize e

theorem caseRewrite_lcaRel (base : Nat) (Γ : List (VarId × Expr))
    (C : List (VarId × VarId × VarId)) (e : Expr) :
    LCARel base Γ C e (caseRewrite base Γ e) := by
  unfold caseRewrite
  split
  · rename_i h_e t consAlt rest
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact case_mkCons_lcaRel base hcond.1 hcond.2
    · exact LCARel.refl _ _ _ _
  · rename_i a b pairAlt
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact case_mkPairData_lcaRel base hcond.1 hcond.2
    · exact LCARel.refl _ _ _ _
  · rename_i u consAlt nilAlt
    split
    · rename_i hu
      exact case_mkNil_lcaRel base false hu
    · exact LCARel.refl _ _ _ _
  · rename_i u consAlt nilAlt
    split
    · rename_i hu
      exact case_mkNil_lcaRel base true hu
    · exact LCARel.refl _ _ _ _
  · exact LCARel.refl _ _ _ _

/-! ## Walk Soundness and Top-Level `simplifyListConstruct_refines` -/

mutual
  theorem walk_lcaRel (base : Nat) :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (cf : List (VarId × VarId × VarId)),
        maxUidExpr e < base →
        LCARel base Γ cf e (walk base Γ cf e)
    | .Var _, _, _, _ => by rw [walk.eq_def]; exact LCARel.refl _ _ _ _
    | .Lit _, _, _, _ => by rw [walk.eq_def]; exact LCARel.refl _ _ _ _
    | .Builtin _, _, _, _ => by rw [walk.eq_def]; exact LCARel.refl _ _ _ _
    | .Error, _, _, _ => by rw [walk.eq_def]; exact LCARel.refl _ _ _ _
    | .Lam x b, Γ, cf, hmax => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      exact LCARel.lam_drop (.inl (by omega)) (walk_lcaRel base b _ _ (by omega))
    | .Fix f b, Γ, cf, hmax => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      cases b with
      | Lam x inner =>
        dsimp only
        rw [walk.eq_def]
        dsimp only
        simp only [maxUidExpr] at hmax
        exact LCARel.fix_lam_drop (.inl (by omega)) (.inl (by omega))
          (fun y hy => .inr (by rw [hy]; simp)) (walk_lcaRel base inner _ _ (by omega))
      | _ =>
        intro env t _ _ _ _ _ _ hlow
        rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ, cf, hmax => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      refine ((walk_lcaRel base f Γ cf (by omega)).app
        (walk_lcaRel base a Γ cf (by omega))).trans (appRewrite_lcaRel base Γ cf _) ?_
      intro env hG _ hfr
      simp only [freshIn, Bool.and_eq_true] at hfr ⊢
      exact ⟨walk_fresh base f Γ cf env hG (by omega) hfr.1,
        walk_fresh base a Γ cf env hG (by omega) hfr.2⟩
    | .Force b, Γ, cf, hmax => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      exact (walk_lcaRel base b Γ cf (by omega)).force
    | .Delay b, Γ, cf, hmax => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      exact (walk_lcaRel base b Γ cf (by omega)).delay
    | .Constr tag fields, Γ, cf, hmax => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      exact LCARel.constr (walkList_lcaRel base fields Γ cf (by omega) fun a ha => by
        have := maxUidExpr_le_maxUidExprList_of_mem ha
        exact walk_lcaRel base a Γ cf (by omega))
    | .Let bindings body, Γ, cf, hmax => by
      rw [walk.eq_def]; simp only [maxUidExpr] at hmax
      exact walkBindings_lcaRel base body
        (fun Γ' cf' => walk_lcaRel base body Γ' cf' (by omega))
        (fun Γ' cf' env hG _ hf => walk_fresh base body Γ' cf' env hG (by omega) hf)
        bindings Γ cf (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
        (fun b hb Γ' cf' => walk_lcaRel base b.2.1 Γ' cf'
          (by have := (maxUidExprBinds_mem hb).2; omega))
        (fun b hb Γ' cf' env hG _ hf => walk_fresh base b.2.1 Γ' cf' env hG
          (by have := (maxUidExprBinds_mem hb).2; omega) hf)
    | .Case scrut alts, Γ, cf, hmax => by
      rw [walk.eq_def]; dsimp only
      simp only [maxUidExpr] at hmax
      have hs := walk_lcaRel base scrut Γ cf (by omega)
      have hcase_sc : LCARel base Γ cf (.Case scrut alts) (.Case (walk base Γ cf scrut) alts) :=
        LCARel.case hs (listRel_lca_refl base Γ cf alts)
      have hfr_sc : ∀ env, (∀ y ∈ env, GenSafe base y) → ConsFactsBound cf env →
          freshIn env (.Case scrut alts) = true →
          freshIn env (.Case (walk base Γ cf scrut) alts) = true := by
        intro env hG _ hfr
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨walk_fresh base scrut Γ cf env hG (by omega) hfr.1, hfr.2⟩
      have hfb : LCARel base Γ cf (.Case (walk base Γ cf scrut) alts)
          (caseRewrite base Γ (.Case (walk base Γ cf scrut) (walkList base Γ cf alts))) := by
        have halts_rel : ListRel (LCARel base Γ cf) alts (walkList base Γ cf alts) :=
          walkList_lcaRel base alts Γ cf (by omega) fun a ha => by
            have := maxUidExpr_le_maxUidExprList_of_mem ha
            have := exprSize_lt_of_mem ha
            exact walk_lcaRel base a Γ cf (by omega)
        refine (LCARel.case (LCARel.refl base Γ cf _) halts_rel).trans (caseRewrite_lcaRel base Γ cf _) ?_
        intro env hG _ hfr
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨hfr.1, walkList_fresh base alts Γ cf env hG (by omega) hfr.2⟩
      cases alts with
      | nil =>
        cases hsc_eq : walk base Γ cf scrut <;> dsimp only <;> try rw [hsc_eq] at hcase_sc hfb hfr_sc
        all_goals exact hcase_sc.trans hfb hfr_sc
      | cons a0 rest =>
        cases a0 with
        | Lam h body0 =>
          cases body0 with
          | Lam t body =>
            cases hsc_eq : walk base Γ cf scrut with
            | Var xs =>
              dsimp only
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                obtain ⟨⟨⟨⟨hlen, hknown⟩, _⟩, _⟩, _⟩ := hcond
                have hmax_alt : maxUidExpr (.Lam h (.Lam t body)) ≤ maxUidExprList (.Lam h (.Lam t body) :: rest) := by
                  simp only [maxUidExprList]; omega
                have hmax_rest : maxUidExprList rest ≤ maxUidExprList (.Lam h (.Lam t body) :: rest) := by
                  simp only [maxUidExprList]; omega
                simp only [maxUidExpr] at hmax_alt
                have hbody_rel := walk_lcaRel base body
                  (dropEnvFact t (dropEnvFact h Γ)) ((h, t, xs) :: dropConsFacts t (dropConsFacts h cf))
                  (by omega)
                have hrest_rel := walkList_lcaRel base rest Γ cf (by omega) fun a ha => by
                  have := maxUidExpr_le_maxUidExprList_of_mem ha
                  have := exprSize_lt_of_mem ha
                  exact walk_lcaRel base a Γ cf (by omega)
                have h7 := case_var_consFact_lcaRel base (Γ := Γ) (C := cf) (xs := xs) (h := h) (t := t)
                  (.inl (by omega)) (.inl (by omega)) hlen hknown hbody_rel hrest_rel
                rw [hsc_eq] at hcase_sc hfr_sc
                exact hcase_sc.trans h7 hfr_sc
              · rw [hsc_eq] at hcase_sc hfb hfr_sc
                exact hcase_sc.trans hfb hfr_sc
            | _ =>
              dsimp only; rw [hsc_eq] at hcase_sc hfb hfr_sc
              exact hcase_sc.trans hfb hfr_sc
          | _ =>
            cases hsc_eq : walk base Γ cf scrut <;> dsimp only <;> rw [hsc_eq] at hcase_sc hfb hfr_sc <;>
              exact hcase_sc.trans hfb hfr_sc
        | _ =>
          cases hsc_eq : walk base Γ cf scrut <;> dsimp only <;> rw [hsc_eq] at hcase_sc hfb hfr_sc <;>
            exact hcase_sc.trans hfb hfr_sc
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos b; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (apply Prod.Lex.left; have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)

  theorem walkList_lcaRel (base : Nat) :
      ∀ (alts : List Expr) (Γ : List (VarId × Expr)) (cf : List (VarId × VarId × VarId)),
        maxUidExprList alts < base →
        (∀ alt ∈ alts, LCARel base Γ cf alt (walk base Γ cf alt)) →
        ListRel (LCARel base Γ cf) alts (walkList base Γ cf alts)
    | [], _, _, _, _ => by rw [walkList]; trivial
    | alt :: rest, Γ, cf, hmax, h => by
      rw [walkList]
      simp only [maxUidExprList] at hmax
      have hsz : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      exact ⟨h alt (.head _), walkList_lcaRel base rest Γ cf (by omega) (fun a ha => h a (.tail _ ha))⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsz with h' | h'
         · exact Prod.Lex.left _ _ h'
         · rw [h']; exact Prod.Lex.right _ (by omega))

  theorem walkBindings_lcaRel (base : Nat) (body : Expr)
      (hb : ∀ Γ' cf', LCARel base Γ' cf' body (walk base Γ' cf' body))
      (hbf : ∀ Γ' cf' env, (∀ y ∈ env, GenSafe base y) → ConsFactsBound cf' env →
        freshIn env body = true → freshIn env (walk base Γ' cf' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (cf : List (VarId × VarId × VarId)),
        (∀ b ∈ bindings, b.1.uid < base) →
        (∀ b ∈ bindings, ∀ Γ' cf', LCARel base Γ' cf' b.2.1 (walk base Γ' cf' b.2.1)) →
        (∀ b ∈ bindings, ∀ Γ' cf' env, (∀ y ∈ env, GenSafe base y) → ConsFactsBound cf' env →
          freshIn env b.2.1 = true → freshIn env (walk base Γ' cf' b.2.1) = true) →
        LCARel base Γ cf (.Let bindings body)
          (if (walkBindings base Γ cf bindings).1.isEmpty then
            walk base (walkBindings base Γ cf bindings).2.1
              (walkBindings base Γ cf bindings).2.2 body
           else
            .Let (walkBindings base Γ cf bindings).1
              (walk base (walkBindings base Γ cf bindings).2.1
                (walkBindings base Γ cf bindings).2.2 body))
    | [], Γ, cf, _, _, _ => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact (hb Γ cf).congr_left (fun env => lowerTotalExpr_let_nil env body)
        (fun avoid => freshIn_let_nil avoid body)
    | (x, r, er) :: rest, Γ, cf, hx, hr, hrf => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hr' := hr (x, r, er) (.head _) Γ cf
      have hrf' := hrf (x, r, er) (.head _) Γ cf
      have ih := walkBindings_lcaRel base body hb hbf rest
        ((x, walk base Γ cf r) :: dropEnvFact x Γ) (dropConsFacts x cf)
        (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb'))
        (fun b hb' => hrf b (.tail _ hb'))
      have hbody : LCARel base ((x, walk base Γ cf r) :: dropEnvFact x Γ) (dropConsFacts x cf)
          (.Let rest body)
          (.Let (walkBindings base ((x, walk base Γ cf r) :: dropEnvFact x Γ) (dropConsFacts x cf) rest).1
            (walk base (walkBindings base ((x, walk base Γ cf r) :: dropEnvFact x Γ) (dropConsFacts x cf) rest).2.1
              (walkBindings base ((x, walk base Γ cf r) :: dropEnvFact x Γ) (dropConsFacts x cf) rest).2.2 body)) := by
        split at ih
        · rename_i hempty
          simp only [List.isEmpty_iff] at hempty
          rw [hempty]
          exact ih.congr_right (fun env => lowerTotalExpr_let_nil env _)
        · exact ih
      exact (LCARel.let_single_drop (.inl (hx (x, r, er) (.head _))) hr' hrf' hbody).congr_left
        (fun env => lowerTotalExpr_let_cons env _ _ _)
        (fun avoid => freshIn_let_cons avoid _ _ _) |>.congr_right
        (fun env => lowerTotalExpr_let_cons env _ _ _)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

end Moist.Verified.ShapeFacts.ListConstructAlgebra

namespace Moist.Verified.ListConstructAlgebra

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ListConstructAlgebra

/-- Pass W2-M10 (`simplifyListConstruct`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyListConstruct_refines (e : Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (simplifyListConstruct e) := by
  unfold simplifyListConstruct
  simp only
  split
  · rename_i hws
    refine Moist.Verified.MIR.mirCtxRefines_trans
      (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e)
      (Moist.Verified.MIR.mirCtxRefines_trans ?_
        (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (LCARel.to_factRel (walk_lcaRel _ _ [] [] (by omega)))
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ListConstructAlgebra



