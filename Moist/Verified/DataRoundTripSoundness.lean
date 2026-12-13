import Moist.MIR.Optimize.Advanced.DataRoundTrip
import Moist.Verified.DataAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Data Round-Trip & Unwrap Witness Simplifications (`simplifyDataRoundTrip`)

Proves `Moist.Verified.DataRoundTrip.simplifyDataRoundTrip_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyDataRoundTrip e)`
for every `SemVariant` (`C` and `E`), with zero `sorry`, zero `partial`, and zero custom axioms:

1. `UnwrapPairHolds`, `UnwrapFactHolds`, `UnwrapFactsBound`, `UnwrapFactsHold`, and `DRRel`.
2. Soundness of `unaryRoundTripRewrite` (re-wrap elimination and duplicate unwrap elimination
   for `IData`/`UnIData`, `BData`/`UnBData`, `ListData`/`UnListData`, `MapData`/`UnMapData`,
   including `resolveHead 64 Γ` builtin heads).
3. Soundness of `chooseDataRoundTripRewrite` (delayed and pure-direct `ChooseData` elimination
   on unwrapped `.Var d`, including `resolveHead 64 Γ` heads).
4. Freshness preservation (`dataRoundTripWalk_fresh`), `DRRel.let_single`, `dataRoundTripWalk_drRel`,
   and `simplifyDataRoundTrip_refines`.
-/

namespace Moist.Verified.ShapeFacts.DataRoundTrip

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.DataRoundTrip
open Moist.MIR.Advanced (resolveHead exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

/-! ## Unwrap witness predicates and `DRRel` -/

def UnwrapPairHolds (kind : UnwrapKind) (vd vx : CekValue) : Prop :=
  match kind with
  | .i => ∃ i, vd = .VCon (.Data (.I i)) ∧ vx = .VCon (.Integer i)
  | .b => ∃ bs, vd = .VCon (.Data (.B bs)) ∧ vx = .VCon (.ByteString bs)
  | .list => ∃ ds, vd = .VCon (.Data (.List ds)) ∧ vx = .VCon (.dataList ds)
  | .map => ∃ ps, vd = .VCon (.Data (.Map ps)) ∧ vx = .VCon (.pairDataList ps)

def UnwrapFactHolds (x : VarId) (fact : UnwrapFact) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ ix id vd vx,
    envLookupT env x = some ix ∧
    envLookupT env fact.source = some id ∧
    ρ.lookup (ix + 1) = some vx ∧
    ρ.lookup (id + 1) = some vd ∧
    UnwrapPairHolds fact.kind vd vx

def UnwrapFactsBound (U : List (VarId × UnwrapFact)) (env : List VarId) : Prop :=
  ∀ x fact, (x, fact) ∈ U →
    (envLookupT env x).isSome = true ∧ (envLookupT env fact.source).isSome = true

def UnwrapFactsHold (U : List (VarId × UnwrapFact)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ x fact, (x, fact) ∈ U → UnwrapFactHolds x fact env ρ

def DRFacts (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ UnwrapFactsHold U env ρ

def DRRel (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env → FactsScoped Γ env →
    UnwrapFactsBound U env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (DRFacts Γ U env) t t'

/-! ## Basic `DRRel` and environment helpers -/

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
theorem varId_beq_false_symm {x y : VarId} (h : (x == y) = false) : (y == x) = false := by
  cases hyx : (y == x) with
  | false => rfl
  | true => rw [varId_beq_symm hyx] at h; cases h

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
theorem dropUnwrapFact_bound {U : List (VarId × UnwrapFact)} {env : List VarId} {y : VarId}
    (hU : UnwrapFactsBound U env) (hy : (envLookupT env y).isNone = true) :
    dropUnwrapFact y U = U := by
  unfold dropUnwrapFact
  induction U with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x, fact⟩ := entry
    obtain ⟨hx, hs⟩ := hU x fact (.head _)
    have hnx : (x == y) = false := envLookupT_extend_neq hx hy
    have hns : (fact.source == y) = false := envLookupT_extend_neq hs hy
    rw [List.filter_cons_of_pos (by simp [UnwrapFact.mentions, hnx, hns]),
      ih (fun x' f' hm => hU x' f' (.tail _ hm))]

omit sv in
theorem UnwrapFactsBound.nil (env : List VarId) : UnwrapFactsBound [] env := by
  intro x fact h; cases h

omit sv in
theorem UnwrapFactsHold.nil (env : List VarId) (ρ : CekEnv) : UnwrapFactsHold [] env ρ := by
  intro x fact h; cases h

omit sv in
theorem UnwrapFactsBound.cons_env {U : List (VarId × UnwrapFact)} {env : List VarId}
    (h : UnwrapFactsBound U env) (y : VarId) : UnwrapFactsBound U (y :: env) := by
  intro x fact hmem
  obtain ⟨hx, hs⟩ := h x fact hmem
  refine ⟨?_, ?_⟩
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem UnwrapFactsBound.append_env {U : List (VarId × UnwrapFact)} {env : List VarId}
    (h : UnwrapFactsBound U env) : ∀ more : List VarId, UnwrapFactsBound U (more ++ env)
  | [] => by simpa using h
  | y :: ys => by simpa [List.cons_append] using (UnwrapFactsBound.append_env h ys).cons_env y

omit sv in
theorem UnwrapFactsHold.extend {U : List (VarId × UnwrapFact)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (w : CekValue)
    (h : UnwrapFactsHold U env ρ) (hU : UnwrapFactsBound U env)
    (hy : (envLookupT env y).isNone = true) :
    UnwrapFactsHold U (y :: env) (ρ.extend w) := by
  intro x fact hmem
  obtain ⟨ix, id, vd, vx, hix, hid, hvx, hvd, hpair⟩ := h x fact hmem
  obtain ⟨hx_b, hs_b⟩ := hU x fact hmem
  have hyx : (y == x) = false := varId_beq_false_symm (envLookupT_extend_neq hx_b hy)
  have hys : (y == fact.source) = false := varId_beq_false_symm (envLookupT_extend_neq hs_b hy)
  refine ⟨ix + 1, id + 1, vd, vx, ?_, ?_, ?_, ?_, hpair⟩
  · rw [envLookupT_cons_neq y x env hyx, hix]; rfl
  · rw [envLookupT_cons_neq y fact.source env hys, hid]; rfl
  · exact hvx
  · exact hvd

omit sv in
theorem UnwrapFactsHold.append_fresh {U : List (VarId × UnwrapFact)} {env : List VarId}
    {ρ ρ' : CekEnv} (qs : List VarId)
    (h : UnwrapFactsHold U env ρ)
    (hkeys : ∀ x fact, (x, fact) ∈ U → envLookupT qs x = none ∧ envLookupT qs fact.source = none)
    (hdrop : dropEnv qs.length ρ' = ρ) :
    UnwrapFactsHold U (qs ++ env) ρ' := by
  intro x fact hmem
  obtain ⟨ix, id, vd, vx, hix, hid, hvx, hvd, hpair⟩ := h x fact hmem
  obtain ⟨hqx, hqs⟩ := hkeys x fact hmem
  refine ⟨ix + qs.length, id + qs.length, vd, vx, ?_, ?_, ?_, ?_, hpair⟩
  · rw [envLookupT_append_of_none hqx, hix]; rfl
  · rw [envLookupT_append_of_none hqs, hid]; rfl
  · have := dropEnv_lookup qs.length ρ' (ix + 1) (by omega)
    rw [hdrop] at this
    rw [show ix + qs.length + 1 = ix + 1 + qs.length by omega, ← this, hvx]
  · have := dropEnv_lookup qs.length ρ' (id + 1) (by omega)
    rw [hdrop] at this
    rw [show id + qs.length + 1 = id + 1 + qs.length by omega, ← this, hvd]

theorem DRRel.refl (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)) (e : Expr) :
    DRRel Γ U e e :=
  fun _ t _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem DRRel.trans {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {a b c : Expr}
    (h₁ : DRRel Γ U a b) (h₂ : DRRel Γ U b c)
    (hfr : ∀ env, freshIn env a = true → freshIn env b = true) :
    DRRel Γ U a c := by
  intro env t hd hf hk hs hU hlow
  obtain ⟨t', hl', r₁⟩ := h₁ env t hd hf hk hs hU hlow
  obtain ⟨t'', hl'', r₂⟩ := h₂ env t' hd (hfr env hf) hk hs hU hl'
  exact ⟨t'', hl'', r₁.trans r₂⟩

theorem DRRel.congr_left {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {a₁ a₂ b : Expr}
    (h : DRRel Γ U a₁ b)
    (hl : ∀ env, lowerTotalExpr env a₁ = lowerTotalExpr env a₂)
    (hf : ∀ avoid, freshIn avoid a₁ = freshIn avoid a₂) :
    DRRel Γ U a₂ b := by
  intro env t hd hfr hk hs hU hlow
  rw [← hf] at hfr
  rw [← hl] at hlow
  exact h env t hd hfr hk hs hU hlow

theorem DRRel.congr_right {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {a b₁ b₂ : Expr}
    (h : DRRel Γ U a b₁)
    (hl : ∀ env, lowerTotalExpr env b₁ = lowerTotalExpr env b₂) :
    DRRel Γ U a b₂ := by
  intro env t hd hfr hk hs hU hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hfr hk hs hU hlow
  exact ⟨t', by rw [← hl, ht'], hr⟩

theorem DRRel.delay {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {b b' : Expr}
    (h : DRRel Γ U b b') : DRRel Γ U (.Delay b) (.Delay b') := by
  intro env t hd hfr hk hs hU hlow
  simp only [freshIn] at hfr
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfr hk hs hU htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem DRRel.force {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {b b' : Expr}
    (h : DRRel Γ U b b') : DRRel Γ U (.Force b) (.Force b') := by
  intro env t hd hfr hk hs hU hlow
  simp only [freshIn] at hfr
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfr hk hs hU htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem DRRel.app {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {f f' a a' : Expr}
    (hf : DRRel Γ U f f') (ha : DRRel Γ U a a') : DRRel Γ U (.App f a) (.App f' a') := by
  intro env t hd hfr hk hs hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfr
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfr.1 hk hs hU htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfr.2 hk hs hU hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem DRRel.list {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} :
    ∀ {es es' : List Expr}, ListRel (DRRel Γ U) es es' →
      ∀ env ts, EnvDistinct env → freshInList env es = true → KeysBound Γ env →
        FactsScoped Γ env → UnwrapFactsBound U env →
        MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (DRFacts Γ U env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hd, hfr, hk, hs, hU, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfr
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hd hfr.1 hk hs hU he
        obtain ⟨tes', htes', hrs⟩ := DRRel.list h.2 env tes hd hfr.2 hk hs hU hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem DRRel.constr {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {tag : Nat}
    {es es' : List Expr} (h : ListRel (DRRel Γ U) es es') :
    DRRel Γ U (.Constr tag es) (.Constr tag es') := by
  intro env t hd hfr hk hs hU hlow
  simp only [freshIn] at hfr
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := DRRel.list h env ts hd hfr hk hs hU hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem DRRel.case {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {s s' : Expr}
    {alts alts' : List Expr} (hs : DRRel Γ U s s') (halts : ListRel (DRRel Γ U) alts alts') :
    DRRel Γ U (.Case s alts) (.Case s' alts') := by
  intro env t hd hfr hk hsc hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfr
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hd hfr.1 hk hsc hU hts
  obtain ⟨talts', htalts', hra⟩ := DRRel.list halts env talts hd hfr.2 hk hsc hU htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

theorem DRRel.lam {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {x : VarId}
    {b b' : Expr} (h : DRRel (dropEnvFact x Γ) (dropUnwrapFact x U) b b') :
    DRRel Γ U (.Lam x b) (.Lam x b') := by
  intro env t hd hfr hk hs hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfr
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfr.1
  have hde : dropEnvFact x Γ = Γ := dropEnvFact_bound hk hfr.1
  have hdu : dropUnwrapFact x U = U := dropUnwrapFact_bound hU hfr.1
  have h' : DRRel Γ U b b' := hde ▸ hdu ▸ h
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h' (x :: env) tb hd' hfr.2 hk' hs' (hU.cons_env x) htb
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v (h : DRFacts Γ U env ρ) =>
      show DRFacts Γ U (x :: env) (ρ.extend v) from ⟨FactsHold.extend v h.1 hnone, h.2.extend v hU hfr.1⟩)
    (by simpa using hr)

theorem DRRel.fix_lam {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)} {f x : VarId}
    {b b' : Expr}
    (h : DRRel (dropEnvFact x (dropEnvFact f Γ)) (dropUnwrapFact x (dropUnwrapFact f U)) b b') :
    DRRel Γ U (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfr hk hsc hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfr
  obtain ⟨hf, hx, hb⟩ := hfr
  have hde_f : dropEnvFact f Γ = Γ := dropEnvFact_bound hk hf
  have hdu_f : dropUnwrapFact f U = U := dropUnwrapFact_bound hU hf
  have hx0 : (envLookupT env x).isNone = true := by
    have := hx
    rw [envLookupT_cons] at this
    split at this
    · cases this
    · simpa [Option.isNone_map] using this
  have hde_x : dropEnvFact x Γ = Γ := dropEnvFact_bound hk hx0
  have hdu_x : dropUnwrapFact x U = U := dropUnwrapFact_bound hU hx0
  have h' : DRRel Γ U b b' := by
    rw [hde_f, hde_x, hdu_f, hdu_x] at h
    exact h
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
    have hU₁ : UnwrapFactsBound U (s :: env) := hU.cons_env s
    have hU₂ : UnwrapFactsBound U (f :: s :: env) := hU₁.cons_env f
    have hU₃ : UnwrapFactsBound U (x :: f :: s :: env) := hU₂.cons_env x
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
    obtain ⟨tb', htb', hr⟩ := h' (x :: f :: s :: env) tb hd₃ hfresh₃ hk₃ hs₃ hU₃ htb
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
      rintro ρ ⟨ρ₀, v₁, v₂, v₃, ⟨hF, hUF⟩, rfl⟩
      exact ⟨FactsHold.extend v₃ (FactsHold.extend v₂ (FactsHold.extend v₁ hF hn₁) hn₂) hn₃,
        (hUF.extend v₁ hU (by simp [hs_env])).extend v₂ hU₁ hf' |>.extend v₃ hU₂ hx'⟩

/-! ## Unwrap witness soundness on `extendUnwrapFacts` -/

theorem evalBuiltin_unwrap_sound {bf : BuiltinFun} {kind : UnwrapKind} {vd vx : CekValue}
    (hk : unwrapKindOfBuiltin bf = some kind) (heval : evalBuiltin bf [vd] = some vx) :
    UnwrapPairHolds kind vd vx := by
  have np : bf ≠ .IfThenElse ∧ bf ≠ .ChooseUnit ∧ bf ≠ .Trace ∧ bf ≠ .ChooseData ∧
      bf ≠ .ChooseList ∧ bf ≠ .MkCons := by
    cases bf <;> simp [unwrapKindOfBuiltin] at hk <;> decide
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single np heval
  cases bf <;> simp only [unwrapKindOfBuiltin] at hk <;> (try cases hk)
  all_goals
    cases c with
    | Data d =>
      cases d <;> cases hc
      exact ⟨_, rfl, rfl⟩
    | _ => cases hc

omit sv in
theorem unwrapKind_eq_of_beq {k₁ k₂ : UnwrapKind} (h : (k₁ == k₂) = true) : k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> first | rfl | cases h

omit sv in
theorem unwrapKindOfBuiltin_expectedArgs {bf : BuiltinFun} {kind : UnwrapKind}
    (hk : unwrapKindOfBuiltin bf = some kind) :
    expectedArgs bf = .one .argV := by
  cases bf <;> simp [unwrapKindOfBuiltin] at hk <;> rfl

omit sv in
theorem rewrapKindOfBuiltin_expectedArgs {bf : BuiltinFun} {kind : UnwrapKind}
    (hk : rewrapKindOfBuiltin bf = some kind) :
    expectedArgs bf = .one .argV := by
  cases bf <;> simp [rewrapKindOfBuiltin] at hk <;> rfl

theorem evalBuiltin_rewrap_sound {bf : BuiltinFun} {kind : UnwrapKind} {vd vx : CekValue}
    (hk : rewrapKindOfBuiltin bf = some kind) (hp : UnwrapPairHolds kind vd vx) :
    evalBuiltin bf [vx] = some vd := by
  cases bf with
  | IData => cases hk; obtain ⟨i, rfl, rfl⟩ := hp; rfl
  | BData => cases hk; obtain ⟨bs, rfl, rfl⟩ := hp; rfl
  | ListData => cases hk; obtain ⟨ds, rfl, rfl⟩ := hp; exact evalBuiltin_listData_dataList ds
  | MapData => cases hk; obtain ⟨ps, rfl, rfl⟩ := hp; exact evalBuiltin_mapData_pairDataList ps
  | _ => simp [rewrapKindOfBuiltin] at hk

theorem evalBuiltin_unwrap_inv {b : BuiltinFun} {kind : UnwrapKind} {vd vx : CekValue}
    (hk : unwrapKindOfBuiltin b = some kind) (hp : UnwrapPairHolds kind vd vx) :
    evalBuiltin b [vd] = some vx := by
  cases b with
  | UnIData => cases hk; obtain ⟨i, rfl, rfl⟩ := hp; rfl
  | UnBData => cases hk; obtain ⟨bs, rfl, rfl⟩ := hp; rfl
  | UnListData =>
    cases hk; obtain ⟨ds, rfl, rfl⟩ := hp
    rw [show [CekValue.VCon (.Data (.List ds))] = [Const.Data (.List ds)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]; rfl
  | UnMapData =>
    cases hk; obtain ⟨ps, rfl, rfl⟩ := hp
    rw [show [CekValue.VCon (.Data (.Map ps))] = [Const.Data (.Map ps)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]; rfl
  | _ => simp [unwrapKindOfBuiltin] at hk

omit sv in
theorem extendUnwrapFacts_bound {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)}
    {env : List VarId} {binder : VarId} {rhs' : Expr} {tr' : Term}
    (hU : UnwrapFactsBound U env) (hdu : dropUnwrapFact binder U = U)
    (htr' : lowerTotalExpr env rhs' = some tr') :
    UnwrapFactsBound (extendUnwrapFacts Γ binder rhs' (dropUnwrapFact binder U)) (binder :: env) := by
  rw [hdu]
  unfold extendUnwrapFacts
  rw [hdu]
  dsimp only
  have hbase : UnwrapFactsBound U (binder :: env) := hU.cons_env binder
  split
  · -- .Var y
    rename_i y
    split
    · rename_i fact hlk
      split
      · intro x' f' hmem
        rcases List.mem_cons.mp hmem with heq | hmem
        · cases heq
          simp only [lookupUnwrapByVar, Option.map_eq_some_iff] at hlk
          obtain ⟨entry, hentry, rfl⟩ := hlk
          have hm := List.mem_of_find?_eq_some hentry
          obtain ⟨_, hs⟩ := hU entry.1 entry.2 hm
          refine ⟨by simp [envLookupT_cons, varId_beq_self], ?_⟩
          rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
        · exact hbase x' f' hmem
      · exact hbase
    · exact hbase
  · -- .App fn (.Var d)
    rename_i fn d
    split
    · exact hbase
    · split
      · rename_i b _
        split
        · rename_i kind _
          intro x' f' hmem
          rcases List.mem_cons.mp hmem with heq | hmem
          · cases heq
            obtain ⟨_, td, _, htd, _⟩ := lowerTotalExpr_app_some htr'
            obtain ⟨id, hid, _⟩ := lowerTotalExpr_var_some htd
            refine ⟨by simp [envLookupT_cons, varId_beq_self], ?_⟩
            rw [envLookupT_cons]; split <;> simp_all
          · exact hbase x' f' hmem
        · exact hbase
      · exact hbase
  · exact hbase

theorem extendUnwrapFacts_hold {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)}
    {env : List VarId} {ρ : CekEnv} {binder : VarId} {rhs' : Expr} {tr' : Term} {v : CekValue}
    (hd : EnvDistinct env) (henv : EnvWellFormed env.length ρ)
    (hF : DRFacts Γ U env ρ) (hU : UnwrapFactsBound U env)
    (hy : (envLookupT env binder).isNone = true) (hdu : dropUnwrapFact binder U = U)
    (htr' : lowerTotalExpr env rhs' = some tr') (hv : Halts ρ tr' v) :
    UnwrapFactsHold (extendUnwrapFacts Γ binder rhs' (dropUnwrapFact binder U))
      (binder :: env) (ρ.extend v) := by
  rw [hdu]
  unfold extendUnwrapFacts
  rw [hdu]
  dsimp only
  have hbase : UnwrapFactsHold U (binder :: env) (ρ.extend v) := hF.2.extend v hU hy
  split
  · -- .Var y
    rename_i y
    split
    · rename_i fact hlk
      split
      · rename_i hne
        have hne' : (binder == fact.source) = false := by
          cases h : (binder == fact.source) <;> simp_all
        intro x' f' hmem
        rcases List.mem_cons.mp hmem with heq | hmem
        · cases heq
          simp only [lookupUnwrapByVar, Option.map_eq_some_iff] at hlk
          obtain ⟨entry, hentry, rfl⟩ := hlk
          have hbeq : (entry.1 == y) = true := by simpa using List.find?_some hentry
          have hm := List.mem_of_find?_eq_some hentry
          obtain ⟨iy, id, vd, vy, hiy, hid, hvy, hvd, hpair⟩ := hF.2 entry.1 entry.2 hm
          have hiy' : envLookupT env y = some iy := by rw [← envLookupT_congr hbeq]; exact hiy
          rw [lowerTotalExpr_var, hiy'] at htr'; cases htr'
          have hlook := halts_var hv
          rw [hvy] at hlook; cases hlook
          refine ⟨0, id + 1, vd, v, ?_, ?_, rfl, hvd, hpair⟩
          · simp [envLookupT_cons, varId_beq_self]
          · rw [envLookupT_cons_neq binder entry.snd.source env hne', hid]; rfl
        · exact hbase x' f' hmem
      · exact hbase
    · exact hbase
  · -- .App fn (.Var d)
    rename_i fn d
    split
    · exact hbase
    · rename_i hne
      have hne' : (binder == d) = false := Bool.eq_false_iff.mpr hne
      split
      · rename_i b hres
        split
        · rename_i kind hk
          intro x' f' hmem
          rcases List.mem_cons.mp hmem with heq | hmem
          · cases heq
            obtain ⟨tfn, td, htfn, htd, rfl⟩ := lowerTotalExpr_app_some htr'
            obtain ⟨id, hid, rfl⟩ := lowerTotalExpr_var_some htd
            have hid_lt := envLookupT_bound env d id hid
            obtain ⟨vd, hvd, _⟩ := envWellFormed_lookup env.length henv (n := id + 1)
              (by omega) (by omega)
            have hfb : forcedBuiltin (.Builtin b) = some (b, expectedArgs b) := rfl
            have hfn_halts := resolveHead_forced_halts 64 Γ fn hres hfb
              (hF.1.mono PF_produces) hd htfn
            obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
            rw [halts_unique hwf hfn_halts] at rest
            rw [halts_unique hwa (halts_var_of_lookup hvd)] at rest
            have hea : expectedArgs b = .one .argV := unwrapKindOfBuiltin_expectedArgs hk
            have hst : BuiltinState b (.one .argV) (.VBuiltin b [] (expectedArgs b)) :=
              ⟨[], by rw [hea], by simp [hea]⟩
            obtain ⟨args, hlen_a, heval⟩ := saturated_apply hst rest
            rw [hea] at hlen_a
            have hargs : args = [] := by
              cases args with | nil => rfl | cons _ _ => simp [valueArity] at hlen_a
            subst hargs
            have hpair := evalBuiltin_unwrap_sound hk heval
            refine ⟨0, id + 1, vd, v, ?_, ?_, rfl, hvd, hpair⟩
            · simp [envLookupT_cons, varId_beq_self]
            · rw [envLookupT_cons_neq binder d env hne', hid]; rfl
          · exact hbase x' f' hmem
        · exact hbase
      · exact hbase
  · exact hbase

/-- Single binding combinator for `DRRel` (`let x = r; b` ⟶ `let x = r'; b'`),
    extending both `Γ` and `U` after `r'` halts. -/
theorem DRRel.let_single {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)}
    {x : VarId} {r r' b b' : Expr} {er : Bool}
    (hr : DRRel Γ U r r')
    (hb : DRRel ((x, r') :: dropEnvFact x Γ) (extendUnwrapFacts Γ x r' (dropUnwrapFact x U)) b b')
    (hrf : ∀ env, freshIn env r = true → freshIn env r' = true) :
    DRRel Γ U (.Let [(x, r, er)] b) (.Let [(x, r', er)] b') := by
  intro env t hd hfr hk hs hU hlow
  rw [freshIn_let_single] at hfr
  simp only [Bool.and_eq_true] at hfr
  obtain ⟨⟨hfr_r, hx⟩, hfr_b⟩ := hfr
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr_r hk hs hU htr
  have hde : dropEnvFact x Γ = Γ := dropEnvFact_bound hk hx
  have hdu : dropUnwrapFact x U = U := dropUnwrapFact_bound hU hx
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hs.push (by simp [htr'])
  have hU' : UnwrapFactsBound (extendUnwrapFacts Γ x r' (dropUnwrapFact x U)) (x :: env) :=
    extendUnwrapFacts_bound hU hdu htr'
  have hb' : DRRel ((x, r') :: Γ) (extendUnwrapFacts Γ x r' (dropUnwrapFact x U)) b b' := by
    have h0 := hb
    rw [hde] at h0
    exact h0
  obtain ⟨tb', htb', hrb⟩ := hb' (x :: env) tb (hd.cons hx) hfr_b hk' hs' hU' htb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb hrb
  have stepRhs : FactRefines env.length (DRFacts Γ U env)
      (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have stepBody : FactRefines env.length (DRFacts Γ U env)
      (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    intro ρ π henv hlen hπ hF
    apply obsRefines_of_steps 3 3
    apply obsRefines_of_continuation
    intro v hv
    apply obsRefines_of_step
    have hvwf := halts_wellFormed henv hlen closedTr' hv
    have hF_ext : DRFacts ((x, r') :: Γ) (extendUnwrapFacts Γ x r' (dropUnwrapFact x U))
        (x :: env) (ρ.extend v) :=
      ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hrf env hfr_r⟩,
        extendUnwrapFacts_hold hd henv hF hU hx hdu htr' hv⟩
    exact hrb (ρ.extend v) π (envWellFormed_extend env.length henv hlen hvwf)
      (by simp [CekEnv.extend, CekEnv.length]; omega) hπ hF_ext
  exact stepRhs.trans stepBody

/-! ## Local rewrite soundness -/

theorem unaryRoundTripRewrite_factRefines {Γ : List (VarId × Expr)}
    {U : List (VarId × UnwrapFact)} {x : Expr} :
    DRRel Γ U x (unaryRoundTripRewrite Γ U x) := by
  unfold unaryRoundTripRewrite
  split
  · rename_i fn arg
    split
    · rename_i b hres
      split
      · -- Re-wrap elimination
        rename_i kind hrw
        split
        · rename_i fact hlk
          split
          · rename_i hkind
            have hkind_eq : fact.kind = kind := unwrapKind_eq_of_beq hkind
            subst hkind_eq
            simp only [lookupUnwrapByVar, Option.map_eq_some_iff] at hlk
            obtain ⟨entry, hentry, rfl⟩ := hlk
            have hbeq : (entry.1 == arg) = true := by simpa using List.find?_some hentry
            have hmem := List.mem_of_find?_eq_some hentry
            intro env t hd hfr hk hs hU hlow
            obtain ⟨tfn, targ, htfn, htarg, rfl⟩ := lowerTotalExpr_app_some hlow
            obtain ⟨iarg, hiarg, rfl⟩ := lowerTotalExpr_var_some htarg
            obtain ⟨_, hs_b⟩ := hU entry.1 entry.2 hmem
            obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hs_b
            refine ⟨.Var (id + 1), by rw [lowerTotalExpr_var, hid]; rfl, ?_⟩
            intro ρ π henv hlen hπ hF
            obtain ⟨ix, id', vd, vx, hix, hid', hvx, hvd, hpair⟩ := hF.2 entry.1 entry.2 hmem
            rw [envLookupT_congr hbeq, hiarg] at hix; cases hix
            rw [hid] at hid'; cases hid'
            have hfb : forcedBuiltin (.Builtin b) = some (b, expectedArgs b) := rfl
            have hfn_halts := resolveHead_forced_halts 64 Γ fn hres hfb
              (hF.1.mono PF_produces) hd htfn
            have hea : expectedArgs b = .one .argV := rewrapKindOfBuiltin_expectedArgs hrw
            have heval := evalBuiltin_rewrap_sound hrw hpair
            have hsrc : Reaches (.compute π ρ (.Apply tfn (.Var (iarg + 1)))) (.ret π vd) := by
              refine reaches_trans (reaches_of_steps 1 rfl) ?_
              refine reaches_trans (halts_on_stack hfn_halts (.arg (.Var (iarg + 1)) ρ :: π)) ?_
              refine reaches_trans
                (show Reaches
                  (.ret (.arg (.Var (iarg + 1)) ρ :: π) (.VBuiltin b [] (expectedArgs b)))
                  (.ret (.funV (.VBuiltin b [] (expectedArgs b)) :: π) vx) from
                  ⟨2, by simp [steps, step, hvx]⟩) ?_
              refine ⟨1, ?_⟩
              simp [steps, step, hea, heval, ExpectedArgs.head, ExpectedArgs.tail]
            exact obsRefines_of_reaches hsrc (reaches_of_steps 1 (by simp [steps, step, hvd]))
              (obsRefines_refl _)
          · exact DRRel.refl _ _ _
        · exact DRRel.refl _ _ _
      · split
        · -- Duplicate unwrap elimination
          rename_i kind huw
          split
          · rename_i x' hfind
            simp only [findUnwrapBySource, Option.map_eq_some_iff] at hfind
            obtain ⟨entry, hentry, rfl⟩ := hfind
            have hcond : (entry.2.kind == kind && entry.2.source == arg) = true := by
              simpa using List.find?_some hentry
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hkind, hsrc_beq⟩ := hcond
            have hkind_eq : entry.2.kind = kind := unwrapKind_eq_of_beq hkind
            have hmem := List.mem_of_find?_eq_some hentry
            intro env t hd hfr hk hs hU hlow
            obtain ⟨tfn, targ, htfn, htarg, rfl⟩ := lowerTotalExpr_app_some hlow
            obtain ⟨iarg, hiarg, rfl⟩ := lowerTotalExpr_var_some htarg
            obtain ⟨hx_b, _⟩ := hU entry.1 entry.2 hmem
            obtain ⟨ix, hix⟩ := Option.isSome_iff_exists.mp hx_b
            refine ⟨.Var (ix + 1), by rw [lowerTotalExpr_var, hix]; rfl, ?_⟩
            intro ρ π henv hlen hπ hF
            obtain ⟨ix', id', vd, vx, hix', hid', hvx, hvd, hpair⟩ := hF.2 entry.1 entry.2 hmem
            rw [hix] at hix'; cases hix'
            rw [envLookupT_congr hsrc_beq, hiarg] at hid'; cases hid'
            rw [hkind_eq] at hpair
            have hfb : forcedBuiltin (.Builtin b) = some (b, expectedArgs b) := rfl
            have hfn_halts := resolveHead_forced_halts 64 Γ fn hres hfb
              (hF.1.mono PF_produces) hd htfn
            have hea : expectedArgs b = .one .argV := unwrapKindOfBuiltin_expectedArgs huw
            have heval := evalBuiltin_unwrap_inv huw hpair
            have hsrc : Reaches (.compute π ρ (.Apply tfn (.Var (iarg + 1)))) (.ret π vx) := by
              refine reaches_trans (reaches_of_steps 1 rfl) ?_
              refine reaches_trans (halts_on_stack hfn_halts (.arg (.Var (iarg + 1)) ρ :: π)) ?_
              refine reaches_trans
                (show Reaches
                  (.ret (.arg (.Var (iarg + 1)) ρ :: π) (.VBuiltin b [] (expectedArgs b)))
                  (.ret (.funV (.VBuiltin b [] (expectedArgs b)) :: π) vd) from
                  ⟨2, by simp [steps, step, hvd]⟩) ?_
              refine ⟨1, ?_⟩
              simp [steps, step, hea, heval, ExpectedArgs.head, ExpectedArgs.tail]
            exact obsRefines_of_reaches hsrc (reaches_of_steps 1 (by simp [steps, step, hvx]))
              (obsRefines_refl _)
          · exact DRRel.refl _ _ _
        · exact DRRel.refl _ _ _
    · exact DRRel.refl _ _ _
  · exact DRRel.refl _ _ _

def unwrapKindToDataKind : UnwrapKind → DataKind
  | .i => .int
  | .b => .bytes
  | .list => .list
  | .map => .map

omit sv in
theorem unwrapPairHolds_dataKindPred {kind : UnwrapKind} {vd vx : CekValue}
    (h : UnwrapPairHolds kind vd vx) :
    DataKindPred (unwrapKindToDataKind kind) vd := by
  cases kind
  · obtain ⟨i, rfl, _⟩ := h; exact ⟨i, rfl⟩
  · obtain ⟨bs, rfl, _⟩ := h; exact ⟨bs, rfl⟩
  · obtain ⟨ds, rfl, _⟩ := h; exact ⟨ds, rfl⟩
  · obtain ⟨ps, rfl, _⟩ := h; exact ⟨ps, rfl⟩

omit sv in
theorem selectArm_unwrap {α : Type} (c m l i b : α) (kind : UnwrapKind) :
    selectArm c m l i b (unwrapKindToDataKind kind) = selectUnwrapArm m l i b kind := by
  cases kind <;> rfl

theorem chooseDataRoundTripRewrite_factRefines {Γ : List (VarId × Expr)}
    {U : List (VarId × UnwrapFact)} {x : Expr} :
    DRRel Γ U x (chooseDataRoundTripRewrite Γ U x) := by
  unfold chooseDataRoundTripRewrite
  split
  · -- Delayed ChooseData
    rename_i head d c m l i b
    split
    · rename_i hres
      split
      · rename_i kind hfind
        simp only [findAnyUnwrapBySource, Option.map_eq_some_iff] at hfind
        obtain ⟨entry, hentry, rfl⟩ := hfind
        have hsrc_beq : (entry.2.source == d) = true := by simpa using List.find?_some hentry
        have hmem := List.mem_of_find?_eq_some hentry
        intro env t hd hfr hk hs hU hlow
        obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
        obtain ⟨t2, tdb, ht2, htdb, rfl⟩ := lowerTotalExpr_app_some ht1
        obtain ⟨t3, tdi, ht3, htdi, rfl⟩ := lowerTotalExpr_app_some ht2
        obtain ⟨t4, tdl, ht4, htdl, rfl⟩ := lowerTotalExpr_app_some ht3
        obtain ⟨t5, tdm, ht5, htdm, rfl⟩ := lowerTotalExpr_app_some ht4
        obtain ⟨t6, tdc, ht6, htdc, rfl⟩ := lowerTotalExpr_app_some ht5
        obtain ⟨thead, td, hthead, htd, rfl⟩ := lowerTotalExpr_app_some ht6
        obtain ⟨id, hid, rfl⟩ := lowerTotalExpr_var_some htd
        obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_delay_some htdc
        obtain ⟨tm, htm, rfl⟩ := lowerTotalExpr_delay_some htdm
        obtain ⟨tl, htl, rfl⟩ := lowerTotalExpr_delay_some htdl
        obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_delay_some htdi
        obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some htdb
        have htarm : lowerTotalExpr env (selectUnwrapArm m l i b entry.2.kind) =
            some (selectUnwrapArm tm tl ti tb entry.2.kind) := by
          cases entry.2.kind <;> assumption
        refine ⟨selectUnwrapArm tm tl ti tb entry.2.kind, htarm, ?_⟩
        intro ρ π henv hlen hπ hF
        obtain ⟨ix, id', vd, vx, hix, hid', hvx, hvd, hpair⟩ := hF.2 entry.1 entry.2 hmem
        rw [envLookupT_congr hsrc_beq, hid] at hid'; cases hid'
        have hfb : forcedBuiltin (.Force (.Builtin .ChooseData)) =
            some (.ChooseData, .more .argV (.more .argV (.more .argV (.more .argV
              (.more .argV (.one .argV)))))) := rfl
        have hhead_halts := resolveHead_forced_halts 64 Γ head hres hfb
          (hF.1.mono PF_produces) hd hthead
        have h7 : Reaches
            (.compute π ρ (.Force (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply thead (.Var (id + 1)))
              (.Delay tc)) (.Delay tm)) (.Delay tl)) (.Delay ti)) (.Delay tb))))
            (.compute (.arg (.Var (id + 1)) ρ :: .arg (.Delay tc) ρ :: .arg (.Delay tm) ρ ::
              .arg (.Delay tl) ρ :: .arg (.Delay ti) ρ :: .arg (.Delay tb) ρ :: .force :: π) ρ thead) :=
          reaches_of_steps 7 rfl
        have hvar : Reaches
            (.ret (.arg (.Var (id + 1)) ρ :: .arg (.Delay tc) ρ :: .arg (.Delay tm) ρ ::
              .arg (.Delay tl) ρ :: .arg (.Delay ti) ρ :: .arg (.Delay tb) ρ :: .force :: π)
              (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV (.more .argV
                (.more .argV (.one .argV))))))))
            (.ret (.funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
              (.more .argV (.more .argV (.one .argV))))))) :: .arg (.Delay tc) ρ ::
              .arg (.Delay tm) ρ :: .arg (.Delay tl) ρ :: .arg (.Delay ti) ρ ::
              .arg (.Delay tb) ρ :: .force :: π) vd) := by
          refine ⟨2, ?_⟩
          simp [steps, step, hvd]
        have hcont := chooseData_delayed_cont (ρ := ρ) (π := π) (tc := tc) (tm := tm) (tl := tl)
          (ti := ti) (tb := tb) (unwrapPairHolds_dataKindPred hpair)
        rw [selectArm_unwrap] at hcont
        have hsrc := reaches_trans h7 (reaches_trans (halts_on_stack hhead_halts _) (reaches_trans hvar hcont))
        exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)
      · exact DRRel.refl _ _ _
    · exact DRRel.refl _ _ _
  · -- Unforced pure ChooseData
    rename_i head d c m l i b
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨hpc, hpm⟩, hpl⟩, hpi⟩, hpb⟩, _⟩ := hcond
      split
      · rename_i hres
        split
        · rename_i kind hfind
          simp only [findAnyUnwrapBySource, Option.map_eq_some_iff] at hfind
          obtain ⟨entry, hentry, rfl⟩ := hfind
          have hsrc_beq : (entry.2.source == d) = true := by simpa using List.find?_some hentry
          have hmem := List.mem_of_find?_eq_some hentry
          intro env t hd hfr hk hs hU hlow
          obtain ⟨t2, tb, ht2, htb, rfl⟩ := lowerTotalExpr_app_some hlow
          obtain ⟨t3, ti, ht3, hti, rfl⟩ := lowerTotalExpr_app_some ht2
          obtain ⟨t4, tl, ht4, htl, rfl⟩ := lowerTotalExpr_app_some ht3
          obtain ⟨t5, tm, ht5, htm, rfl⟩ := lowerTotalExpr_app_some ht4
          obtain ⟨t6, tc, ht6, htc, rfl⟩ := lowerTotalExpr_app_some ht5
          obtain ⟨thead, td, hthead, htd, rfl⟩ := lowerTotalExpr_app_some ht6
          obtain ⟨id, hid, rfl⟩ := lowerTotalExpr_var_some htd
          have htarm : lowerTotalExpr env (selectUnwrapArm m l i b entry.2.kind) =
              some (selectUnwrapArm tm tl ti tb entry.2.kind) := by
            cases entry.2.kind <;> assumption
          refine ⟨selectUnwrapArm tm tl ti tb entry.2.kind, htarm, ?_⟩
          intro ρ π henv hlen hπ hF
          have hws := wellSized_of_wellFormed henv
          obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
          obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm env ρ (Purity.isPure_expandFix m hpm) htm hws
          obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
          obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
          obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
          have hharm : Halts ρ (selectUnwrapArm tm tl ti tb entry.2.kind)
              (selectUnwrapArm vm vl vi vb entry.2.kind) := by
            cases entry.2.kind <;> assumption
          obtain ⟨ix, id', vd, vx, hix, hid', hvx, hvd, hpair⟩ := hF.2 entry.1 entry.2 hmem
          rw [envLookupT_congr hsrc_beq, hid] at hid'; cases hid'
          have hfb : forcedBuiltin (.Force (.Builtin .ChooseData)) =
              some (.ChooseData, .more .argV (.more .argV (.more .argV (.more .argV
                (.more .argV (.one .argV)))))) := rfl
          have hhead_halts := resolveHead_forced_halts 64 Γ head hres hfb
            (hF.1.mono PF_produces) hd hthead
          have h6 : Reaches
              (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply thead (.Var (id + 1)))
                tc) tm) tl) ti) tb))
              (.compute (.arg (.Var (id + 1)) ρ :: .arg tc ρ :: .arg tm ρ ::
                .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) ρ thead) :=
            reaches_of_steps 6 rfl
          have hvar : Reaches
              (.ret (.arg (.Var (id + 1)) ρ :: .arg tc ρ :: .arg tm ρ ::
                .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π)
                (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV (.more .argV
                  (.more .argV (.one .argV))))))))
              (.ret (.funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
                (.more .argV (.more .argV (.one .argV))))))) :: .arg tc ρ :: .arg tm ρ ::
                .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) vd) := by
            refine ⟨2, ?_⟩
            simp [steps, step, hvd]
          have hcont := chooseData_pure_cont (ρ := ρ) (π := π)
            (unwrapPairHolds_dataKindPred hpair) hvc hvm hvl hvi hvb
          rw [selectArm_unwrap] at hcont
          have hsrc := reaches_trans h6 (reaches_trans (halts_on_stack hhead_halts _) (reaches_trans hvar hcont))
          exact obsRefines_of_reaches hsrc (halts_on_stack hharm π) (obsRefines_refl _)
        · exact DRRel.refl _ _ _
      · exact DRRel.refl _ _ _
    · exact DRRel.refl _ _ _
  · exact DRRel.refl _ _ _

/-! ## Freshness preservation -/

omit sv in
theorem unaryRoundTripRewrite_fresh {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)}
    {x : Expr} {env : List VarId} (hx : freshIn env x = true) :
    freshIn env (unaryRoundTripRewrite Γ U x) = true := by
  unfold unaryRoundTripRewrite
  split
  · split
    · split
      · split
        · split
          · simp [freshIn]
          · exact hx
        · exact hx
      · split
        · split
          · simp [freshIn]
          · exact hx
        · exact hx
    · exact hx
  · exact hx

omit sv in
theorem chooseDataRoundTripRewrite_fresh {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)}
    {x : Expr} {env : List VarId} (hx : freshIn env x = true) :
    freshIn env (chooseDataRoundTripRewrite Γ U x) = true := by
  unfold chooseDataRoundTripRewrite
  split
  · split
    · split
      · rename_i entry _ _ _ _ _ kind _
        simp only [freshIn, Bool.and_eq_true] at hx
        cases kind <;> simp only [selectUnwrapArm]
        · exact hx.1.2
        · exact hx.2
        · exact hx.1.1.2
        · exact hx.1.1.1.2
      · exact hx
    · exact hx
  · split
    · split
      · split
        · rename_i entry _ _ _ _ _ kind _
          simp only [freshIn, Bool.and_eq_true] at hx
          cases kind <;> simp only [selectUnwrapArm]
          · exact hx.1.2
          · exact hx.2
          · exact hx.1.1.2
          · exact hx.1.1.1.2
        · exact hx
      · exact hx
    · exact hx
  · exact hx

omit sv in
theorem dataRoundTripRewrite_fresh {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)}
    {x : Expr} {env : List VarId} (hx : freshIn env x = true) :
    freshIn env (dataRoundTripRewrite Γ U x) = true :=
  chooseDataRoundTripRewrite_fresh (unaryRoundTripRewrite_fresh hx)

omit sv in
theorem dataRoundTripBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)) (env : List VarId),
      freshIn env body = true → freshIn env (dataRoundTripWalk Γ U body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (dataRoundTripWalk Γ U b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (dataRoundTripBindings Γ U bindings).1
          (dataRoundTripWalk (dataRoundTripBindings Γ U bindings).2.1
            (dataRoundTripBindings Γ U bindings).2.2 body)) = true
  | [], _, Γ, U, env, hf => by
    rw [dataRoundTripBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ U env hf
  | (x, r, er) :: rest, hr, Γ, U, env, hf => by
    rw [dataRoundTripBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ U env hfr, hxe⟩,
      dataRoundTripBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, dataRoundTripWalk Γ U r) :: dropEnvFact x Γ)
        (extendUnwrapFacts Γ x (dataRoundTripWalk Γ U r) (dropUnwrapFact x U))
        (x :: env) hfrest⟩

omit sv in
theorem dataRoundTripWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)) (env : List VarId),
      freshIn env e = true → freshIn env (dataRoundTripWalk Γ U e) = true
  | .Let bindings body, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_1]
    have hbinds := dataRoundTripBindings_fresh body
      (fun Γ' U' env' hf' => dataRoundTripWalk_fresh body Γ' U' env' hf')
      bindings (fun b _ Γ' U' env' hf' => dataRoundTripWalk_fresh b.2.1 Γ' U' env' hf') Γ U env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataRoundTripWalk_fresh b (dropEnvFact x Γ) (dropUnwrapFact x U) (x :: env) hf.2⟩
  | .Fix x b, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataRoundTripWalk_fresh b (dropEnvFact x Γ) (dropUnwrapFact x U) (x :: env) hf.2⟩
  | .App f a, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_4]
    apply dataRoundTripRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataRoundTripWalk_fresh f Γ U env hf.1, dataRoundTripWalk_fresh a Γ U env hf.2⟩
  | .Force b, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_5]
    apply dataRoundTripRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact dataRoundTripWalk_fresh b Γ U env hf
  | .Delay b, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact dataRoundTripWalk_fresh b Γ U env hf
  | .Constr tag fields, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact dataRoundTripWalk_fresh c Γ U env (hf c hc)
  | .Case scrut alts, Γ, U, env, hf => by
    rw [dataRoundTripWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨dataRoundTripWalk_fresh scrut Γ U env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact dataRoundTripWalk_fresh c Γ U env (hf2 c hc)
  | .Var _, _, _, _, hf => by rw [dataRoundTripWalk.eq_9]; exact hf
  | .Lit _, _, _, _, hf => by rw [dataRoundTripWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, hf => by rw [dataRoundTripWalk.eq_11]; exact hf
  | .Error, _, _, _, hf => by rw [dataRoundTripWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `DRRel` and top-level `simplifyDataRoundTrip_refines` -/

theorem dataRoundTripRewrite_drRel (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact))
    (x : Expr) : DRRel Γ U x (dataRoundTripRewrite Γ U x) :=
  unaryRoundTripRewrite_factRefines.trans chooseDataRoundTripRewrite_factRefines
    (fun _ hx => unaryRoundTripRewrite_fresh hx)

theorem drListRel_attach_map {Γ : List (VarId × Expr)} {U : List (VarId × UnwrapFact)}
    (children : List Expr) (f : Expr → Expr)
    (h : ∀ c ∈ children, DRRel Γ U c (f c)) :
    ListRel (DRRel Γ U) children (children.attach.map fun ⟨c, _⟩ => f c) := by
  induction children with
  | nil => trivial
  | cons c cs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    refine ⟨h c (.head _), ?_⟩
    have := ih (fun c' hc' => h c' (.tail _ hc'))
    simpa [Function.comp_def] using this

theorem dataRoundTripBindings_drRel (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)),
      DRRel Γ U body (dataRoundTripWalk Γ U body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)),
        DRRel Γ U b.2.1 (dataRoundTripWalk Γ U b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (dataRoundTripWalk Γ U b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)),
        DRRel Γ U (.Let bindings body)
          (.Let (dataRoundTripBindings Γ U bindings).1
            (dataRoundTripWalk (dataRoundTripBindings Γ U bindings).2.1
              (dataRoundTripBindings Γ U bindings).2.2 body))
  | [], _, _, Γ, U => by
    rw [dataRoundTripBindings.eq_1]
    exact ((hb Γ U).congr_left (fun env => (lowerTotalExpr_let_nil env body).symm)
      (fun avoid => (freshIn_let_nil avoid body).symm)).congr_right
      (fun env => (lowerTotalExpr_let_nil env _).symm)
  | (x, r, er) :: rest, hr, hrf, Γ, U => by
    rw [dataRoundTripBindings.eq_2]
    simp only []
    have ih := dataRoundTripBindings_drRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb'))
      ((x, dataRoundTripWalk Γ U r) :: dropEnvFact x Γ)
      (extendUnwrapFacts Γ x (dataRoundTripWalk Γ U r) (dropUnwrapFact x U))
    exact (DRRel.let_single (er := er) (hr _ (.head _) Γ U) ih
      (fun env hfr => hrf _ (.head _) Γ U env hfr)).congr_left
      (fun env => (lowerTotalExpr_let_cons env _ _ _).symm)
      (fun avoid => (freshIn_let_cons avoid _ _ _).symm)
      |>.congr_right (fun env => (lowerTotalExpr_let_cons env _ _ _).symm)

theorem dataRoundTripWalk_drRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (U : List (VarId × UnwrapFact)),
      DRRel Γ U e (dataRoundTripWalk Γ U e)
  | .Let bindings body, Γ, U => by
    rw [dataRoundTripWalk.eq_1]
    have hbinds := dataRoundTripBindings_drRel body
      (fun Γ' U' => dataRoundTripWalk_drRel body Γ' U')
      bindings (fun b _ Γ' U' => dataRoundTripWalk_drRel b.2.1 Γ' U')
      (fun b _ Γ' U' env' hf' => dataRoundTripWalk_fresh b.2.1 Γ' U' env' hf') Γ U
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => lowerTotalExpr_let_nil env _)
    · exact hbinds
  | .Lam x b, Γ, U => by
    rw [dataRoundTripWalk.eq_2]
    exact (dataRoundTripWalk_drRel b (dropEnvFact x Γ) (dropUnwrapFact x U)).lam
  | .Fix f b, Γ, U => by
    rw [dataRoundTripWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [dataRoundTripWalk.eq_2]
      exact (dataRoundTripWalk_drRel inner (dropEnvFact x (dropEnvFact f Γ))
        (dropUnwrapFact x (dropUnwrapFact f U))).fix_lam
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, U => by
    rw [dataRoundTripWalk.eq_4]
    refine ((dataRoundTripWalk_drRel f Γ U).app (dataRoundTripWalk_drRel a Γ U)).trans
      (dataRoundTripRewrite_drRel Γ U _) ?_
    intro env hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataRoundTripWalk_fresh f Γ U env hf.1, dataRoundTripWalk_fresh a Γ U env hf.2⟩
  | .Force b, Γ, U => by
    rw [dataRoundTripWalk.eq_5]
    refine (dataRoundTripWalk_drRel b Γ U).force.trans (dataRoundTripRewrite_drRel Γ U _) ?_
    intro env hf
    simp only [freshIn] at hf ⊢
    exact dataRoundTripWalk_fresh b Γ U env hf
  | .Delay b, Γ, U => by
    rw [dataRoundTripWalk.eq_6]
    exact (dataRoundTripWalk_drRel b Γ U).delay
  | .Constr tag fields, Γ, U => by
    rw [dataRoundTripWalk.eq_7]
    exact DRRel.constr (drListRel_attach_map fields _ fun c _ => dataRoundTripWalk_drRel c Γ U)
  | .Case scrut alts, Γ, U => by
    rw [dataRoundTripWalk.eq_8]
    have ihalts : ∀ c ∈ alts, DRRel Γ U c (dataRoundTripWalk Γ U c) :=
      fun c _ => dataRoundTripWalk_drRel c Γ U
    exact DRRel.case (dataRoundTripWalk_drRel scrut Γ U) (drListRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [dataRoundTripWalk.eq_9]; exact DRRel.refl _ _ _
  | .Lit _, _, _ => by rw [dataRoundTripWalk.eq_10]; exact DRRel.refl _ _ _
  | .Builtin _, _, _ => by rw [dataRoundTripWalk.eq_11]; exact DRRel.refl _ _ _
  | .Error, _, _ => by rw [dataRoundTripWalk.eq_12]; exact DRRel.refl _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem drRel_nil_factRel {e e' : Expr} (h : DRRel [] [] e e') :
    FactRel (fun _ => True) PF [] e e' := by
  intro env t _ hd hfr hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hfr hk hs (UnwrapFactsBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, UnwrapFactsHold.nil env ρ⟩⟩

end Moist.Verified.ShapeFacts.DataRoundTrip

namespace Moist.Verified.DataRoundTrip

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR
open Moist.Verified.ShapeFacts Moist.Verified.ShapeFacts.DataRoundTrip

/-- Pass M33 (`simplifyDataRoundTrip`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyDataRoundTrip_refines (e : Expr) :
    MIRCtxRefines e (simplifyDataRoundTrip e) := by
  unfold simplifyDataRoundTrip
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (drRel_nil_factRel (dataRoundTripWalk_drRel _ [] []))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.DataRoundTrip
