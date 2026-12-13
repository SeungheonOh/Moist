import Moist.MIR.Optimize.Advanced.BranchFacts
import Moist.Verified.ShapesSoundness.Simplify

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of `branchFacts` (Pass 9)

Proves `branchFacts_refines [sv : Moist.CEK.SemVariant] (e : Expr) : MIRCtxRefines e (branchFacts e)`
for both semantics variants (`C` and `E`):

1. Non-duplicating Boolean case inversion / constant mapping (`case_bool_table_*_factRel`).
2. Asymmetric Boolean case-of-case (`case_asym_*_factRel`).
3. Integer & equality branch fact propagation (`case_var_int_alts_factRel`, `case_eq_int_factRel`)
   and resolved integer arithmetic/comparison folding (`foldIntBinOp_factRel`).
4. General fieldless `Force (Case ...)` and `App (Case ...) (.Var y)`
   (`force_case_fieldless_factRel`, `app_case_var_fieldless_factRel`).
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines

/-! ## Small list/environment helpers -/

omit sv in
theorem listRel_two {α : Type} {R : α → α → Prop} {a a' b b' : α}
    (ha : R a a') (hb : R b b') : ListRel R [a, b] [a', b'] :=
  ⟨ha, hb, trivial⟩

omit sv in
theorem listRel_refl_list {α : Type} {R : α → α → Prop} (hrefl : ∀ a, R a a) :
    ∀ xs : List α, ListRel R xs xs
  | [] => trivial
  | x :: xs => ⟨hrefl x, listRel_refl_list hrefl xs⟩

omit sv in
theorem isNone_of_cons_isNone {x y : VarId} {env : List VarId}
    (h : (envLookupT (x :: env) y).isNone = true) : (envLookupT env y).isNone = true := by
  rw [envLookupT_cons] at h
  split at h
  · simp at h
  · cases hl : envLookupT env y <;> simp [hl] at h ⊢

/-! ## Integer facts and resolved heads -/

theorem PF_intLit (env : List VarId) (ρ : CekEnv) (k : Int) :
    PF env ρ (intLit k) (.VCon (.Integer k)) :=
  ⟨⟨_, lowerTotalExpr_intLit env k, halts_constant_of _ _⟩, by simp [intLit, freshIn]⟩

omit sv in
/-- An Integer fact for a binder whose value is the given Integer. -/
theorem FactsHold.push_int {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {env : List VarId} {ρ : CekEnv} {x : VarId} {k : Int}
    (h : FactsHold P Γ env ρ)
    (hx : ∀ i, envLookupT env x = some i → ρ.lookup (i + 1) = some (.VCon (.Integer k)))
    (hP : ∀ env ρ, P env ρ (intLit k) (.VCon (.Integer k))) :
    FactsHold P ((x, intLit k) :: Γ) env ρ := by
  intro y entry i hf hl
  by_cases hxy : (x == y) = true
  · simp only [List.find?_cons, hxy] at hf
    cases hf
    rw [← envLookupT_congr hxy env] at hl
    have hi := envLookupT_bound env x i hl
    exact ⟨_, i + 1, by omega, by omega, hx i hl, hP _ _⟩
  · have hxy' : (x == y) = false := by simpa using hxy
    simp only [List.find?_cons, hxy'] at hf
    exact h y entry i hf hl

theorem branch_int_facts {Γ : List (VarId × Expr)} {x : VarId} {env : List VarId} {ρ : CekEnv}
    {i : Nat} {k : Int} (hfacts : FactsHold PF Γ env ρ) (hi : envLookupT env x = some i)
    (hx : ρ.lookup (i + 1) = some (.VCon (.Integer k))) :
    FactsHold PF ((x, intLit k) :: Γ) env ρ :=
  FactsHold.push_int hfacts (fun j hj => by rw [hi] at hj; cases hj; exact hx)
    (fun env ρ => PF_intLit env ρ k)

omit sv in
theorem branch_int_keys {Γ : List (VarId × Expr)} {x : VarId} {env : List VarId} {i : Nat} {k : Int}
    (hk : KeysBound Γ env) (hi : envLookupT env x = some i) : KeysBound ((x, intLit k) :: Γ) env := by
  intro entry hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp [hi]
  · exact hk entry hmem

omit sv in
theorem branch_int_scoped {Γ : List (VarId × Expr)} {x : VarId} {env : List VarId} {k : Int}
    (hs : FactsScoped Γ env) : FactsScoped ((x, intLit k) :: Γ) env := by
  intro y entry i hf hl
  by_cases hxy : (x == y) = true
  · simp only [List.find?_cons, hxy] at hf
    cases hf
    refine ⟨i + 1, by omega, by have := envLookupT_bound env y i hl; omega, ?_⟩
    simp [lowerTotalExpr_intLit]
  · simp only [List.find?_cons, Bool.not_eq_true] at hxy hf
    simp only [hxy] at hf
    exact hs y entry i hf hl

omit sv in
theorem filter_keysBound_eq {Γ : List (VarId × Expr)} {env : List VarId} {y : VarId}
    (hk : KeysBound Γ env) (hy : (envLookupT env y).isNone = true) :
    Γ.filter (fun entry => !(entry.1 == y)) = Γ := by
  induction Γ with
  | nil => rfl
  | cons entry rest ih =>
    have hmem : (envLookupT env entry.1).isSome = true := hk entry (.head _)
    have hneq : !(entry.1 == y) = true := by
      cases heq : (entry.1 == y) with
      | false => rfl
      | true =>
        rw [envLookupT_congr heq] at hmem
        simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at hmem hy
        exact absurd hy hmem
    rw [List.filter_cons_of_pos (by simpa using hneq), ih (fun e he => hk e (.tail _ he))]

/-- A head resolved to an Integer literal is that Integer. -/
theorem resolveHead_int {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : Int} {ty : BuiltinType}
      {env : List VarId} {ρ : CekEnv} {t : Term} {w : CekValue},
      resolveHead n Γ e = .Lit (.Integer k, ty) →
      FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t w → w = .VCon (.Integer k) := by
  intro n
  induction n with
  | zero =>
    intro Γ e k ty env ρ t w h _ _ hlow hw
    rw [resolveHead_zero] at h; subst h
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    exact halts_constant hw
  | succ n ih =>
    intro Γ e k ty env ρ t w h hfacts hd hlow hw
    cases e with
    | Var x =>
      rw [resolveHead_var] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        obtain ⟨y, rhs⟩ := entry
        rw [hf] at h
        obtain ⟨j, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hw
        obtain ⟨t', ht', hw'⟩ := hP _ _ _ _ hp
        exact ih Γ rhs h hfacts' hd' ht' hw'
    | Lit l =>
      simp only [resolveHead] at h; cases h
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      exact halts_constant hw
    | App _ _ | Force _ => simp [resolveHead] at h
    | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ | Builtin _ =>
      simp [resolveHead] at h

theorem resolveIntLit_halts {Γ : List (VarId × Expr)} {e : Expr} {k : Int}
    {env : List VarId} {ρ : CekEnv} {t : Term}
    (hres : resolveIntLit Γ e = some k)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (henv : EnvWellFormed env.length ρ)
    (hlow : lowerTotalExpr env e = some t) :
    Halts ρ t (.VCon (.Integer k)) := by
  unfold resolveIntLit at hres
  split at hres
  · cases hres
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    exact halts_constant_of _ _
  · rename_i x
    obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
      (by have := envLookupT_bound env x i hi; omega)
    split at hres
    · rename_i k' hhead
      cases hres
      have heq := resolveHead_int PF_produces 64 Γ (.Var x) hhead hF hd hlow (halts_var_of_lookup hw)
      subst heq
      exact halts_var_of_lookup hw
    · cases hres
  · cases hres

/-! ## Integer binary constant folding -/

omit sv in
theorem isIntFoldBuiltin_binary {b : BuiltinFun} (h : isIntFoldBuiltin b = true) :
    binaryInteger b := by
  cases b <;> simp [isIntFoldBuiltin] at h <;> rfl

theorem foldIntBinOp_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun}
    {a1 a2 res : Expr} (hfold : foldIntBinOp Γ b a1 a2 = some res) :
    FactRel G PF Γ (.App (.App (.Builtin b) a1) a2) res := by
  unfold foldIntBinOp at hfold
  cases hb : isIntFoldBuiltin b with
  | false => simp [hb] at hfold
  | true =>
    simp only [hb, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
    obtain ⟨v1, hv1, v2, hv2, c, hc, hres⟩ := hfold
    by_cases hsm : isSmallFoldConst c = true
    · rw [if_pos hsm] at hres
      cases hres
      have hbin := isIntFoldBuiltin_binary hb
      intro env t hG hd hfresh hk hsc hlow
      obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
      refine ⟨.Constant (c, constType c), lowerTotalExpr_lit env c (constType c), ?_⟩
      intro ρ π henv hlen hπ hF
      have h1 := resolveIntLit_halts hv1 hF hd henv ht1
      have h2 := resolveIntLit_halts hv2 hF hd henv ht2
      have heval : evalBuiltin b [.VCon (.Integer v2), .VCon (.Integer v1)] = some (.VCon c) :=
        evalBuiltinAgreed_spec hc
      have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) t1) t2)) (.ret π (.VCon c)) :=
        reaches_trans (reaches_of_steps 4 (bin_head b π ρ t1 t2))
          (reaches_trans (halts_on_stack h1 _)
            (reaches_trans (reaches_of_steps 2 (bin_mid hbin π ρ t2 _))
              (reaches_trans (halts_on_stack h2 _) (reaches_of_steps 1 (bin_final heval)))))
      exact obsRefines_of_reaches hsrc (reaches_of_steps 1 rfl) (obsRefines_refl _)
    · rw [if_neg hsm] at hres; cases hres

/-! ## Literal and resolved-variable integer cases -/

theorem case_litInt_factRel {G : VarId → Prop} {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} (k : Int) (alts : List Expr) :
    FactRel G P Γ (.Case (intLit k) alts) (if k ≥ 0 then (alts[k.toNat]?).getD .Error else .Error) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [lowerTotalExpr_intLit] at hts; cases hts
  by_cases hneg : k ≥ 0
  · simp only [hneg, ↓reduceIte]
    cases hget : alts[k.toNat]? with
    | none =>
      simp only [Option.getD_none]
      have htget : talts[k.toNat]? = none := by
        have hlen := (lowerTotalExprList_index htalts).1
        rw [List.getElem?_eq_none_iff] at hget ⊢; omega
      refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
      intro ρ π _ _ _ _
      have hs : steps 3 (.compute π ρ (.Case (.Constant (.Integer k, .AtomicType .TypeInteger)) talts)) =
          .error := by
        simp [steps, step, constToTagAndFields, hneg, htget]
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 1 rfl) (obsRefines_refl _)
    | some alt =>
      simp only [Option.getD_some]
      have hidx := lowerTotalExprList_index htalts
      have hlt : k.toNat < talts.length := by
        rw [hidx.1]; exact (List.getElem?_eq_some_iff.mp hget).1
      have htalt : talts[k.toNat]? = some talts[k.toNat] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
      have halt : lowerTotalExpr env alt = some talts[k.toNat] := hidx.2 k.toNat alt talts[k.toNat] hget htalt
      refine ⟨talts[k.toNat], halt, ?_⟩
      intro ρ π _ _ _ _
      have hs : steps 3 (.compute π ρ (.Case (.Constant (.Integer k, .AtomicType .TypeInteger)) talts)) =
          .compute π ρ talts[k.toNat] := by
        simp [steps, step, constToTagAndFields, hneg, htalt]
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_refl _) (obsRefines_refl _)
  · simp only [hneg, ↓reduceIte]
    refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
    intro ρ π _ _ _ _
    have hs : steps 3 (.compute π ρ (.Case (.Constant (.Integer k, .AtomicType .TypeInteger)) talts)) =
        .error := by
      simp [steps, step, constToTagAndFields, hneg]
    exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem case_var_int_literal_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : VarId}
    {alts : List Expr} {k : Int}
    (hres : resolveHead 64 Γ (.Var x) = .Lit (.Integer k, .AtomicType .TypeInteger)) :
    FactRel G PF Γ (.Case (.Var x) alts) (if k ≥ 0 then (alts[k.toNat]?).getD .Error else .Error) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hts
  by_cases hneg : k ≥ 0
  · simp only [hneg, ↓reduceIte]
    cases hget : alts[k.toNat]? with
    | none =>
      simp only [Option.getD_none]
      have htget : talts[k.toNat]? = none := by
        have hlen := (lowerTotalExprList_index htalts).1
        rw [List.getElem?_eq_none_iff] at hget ⊢; omega
      refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
      intro ρ π henv _ _ hF
      obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
        (by have := envLookupT_bound env x i hi; omega)
      have hval := resolveHead_int PF_produces 64 Γ (.Var x) hres hF hd
        (by rw [lowerTotalExpr_var, hi]; rfl) (halts_var_of_lookup hw)
      subst hval
      have hs : steps 3 (.compute π ρ (.Case (.Var (i + 1)) talts)) = .error := by
        simp [steps, step, hw, constToTagAndFields, hneg, htget]
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 1 rfl) (obsRefines_refl _)
    | some alt =>
      simp only [Option.getD_some]
      have hidx := lowerTotalExprList_index htalts
      have hlt : k.toNat < talts.length := by
        rw [hidx.1]; exact (List.getElem?_eq_some_iff.mp hget).1
      have htalt : talts[k.toNat]? = some talts[k.toNat] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
      have halt : lowerTotalExpr env alt = some talts[k.toNat] := hidx.2 k.toNat alt talts[k.toNat] hget htalt
      refine ⟨talts[k.toNat], halt, ?_⟩
      intro ρ π henv _ _ hF
      obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
        (by have := envLookupT_bound env x i hi; omega)
      have hval := resolveHead_int PF_produces 64 Γ (.Var x) hres hF hd
        (by rw [lowerTotalExpr_var, hi]; rfl) (halts_var_of_lookup hw)
      subst hval
      have hs : steps 3 (.compute π ρ (.Case (.Var (i + 1)) talts)) = .compute π ρ talts[k.toNat] := by
        simp [steps, step, hw, constToTagAndFields, hneg, htalt]
      exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_refl _) (obsRefines_refl _)
  · simp only [hneg, ↓reduceIte]
    refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
    intro ρ π henv _ _ hF
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
      (by have := envLookupT_bound env x i hi; omega)
    have hval := resolveHead_int PF_produces 64 Γ (.Var x) hres hF hd
      (by rw [lowerTotalExpr_var, hi]; rfl) (halts_var_of_lookup hw)
    subst hval
    have hs : steps 3 (.compute π ρ (.Case (.Var (i + 1)) talts)) = .error := by
      simp [steps, step, hw, constToTagAndFields, hneg]
    exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 1 rfl) (obsRefines_refl _)

omit sv in
theorem two_alts_int_eq (k : Int) (wf wt : Expr) :
    (if k ≥ 0 then ([wf, wt][k.toNat]?).getD .Error else .Error) =
      (if k == 0 then wf else if k == 1 then wt else .Error) := by
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k = 1
    · subst h1; simp
    · simp only [beq_iff_eq, h0, h1, ↓reduceIte]
      by_cases hn : k ≥ 0
      · rw [if_pos hn]
        have hnone : ([wf, wt][k.toNat]?) = none := by
          rw [List.getElem?_eq_none_iff]; simp; omega
        rw [hnone]; rfl
      · rw [if_neg hn]

/-! ## Family 1: Non-duplicating Boolean Case inversion / constant mapping -/

theorem case_bool_table_id_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b f t : Expr}
    (hknown : knownBoolean 64 Γ b = true) :
    FactRel G PF Γ (.Case (.Case b [litBool false, litBool true]) [f, t]) (.Case b [f, t]) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tc, touter, htc, houter, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨tb, tif, tit, htb, hif, hit, rfl⟩ := lowerTotalExpr_case2_some htc
  rw [lowerTotalExpr_litBool] at hif hit; cases hif; cases hit
  refine ⟨.Case tb touter, by rw [MIR.lowerTotalExpr_case_of_list, htb, houter]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨c, rfl⟩ := knownBoolean_sound PF_hP 64 Γ b hknown hF hd hfresh.1.1 htb hv
  cases c
  · exact obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_refl _) (obsRefines_refl _)
  · exact obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_refl _) (obsRefines_refl _)

theorem case_bool_table_inv_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b f t : Expr}
    (hknown : knownBoolean 64 Γ b = true) :
    FactRel G PF Γ (.Case (.Case b [litBool true, litBool false]) [f, t]) (.Case b [t, f]) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tc, tf, tt, htc, htf, htt, rfl⟩ := lowerTotalExpr_case2_some hlow
  obtain ⟨tb, tif, tit, htb, hif, hit, rfl⟩ := lowerTotalExpr_case2_some htc
  rw [lowerTotalExpr_litBool] at hif hit; cases hif; cases hit
  refine ⟨.Case tb [tt, tf], by
    rw [MIR.lowerTotalExpr_case_of_list, htb, MIR.lowerTotalExprList_cons, htt,
      MIR.lowerTotalExprList_cons, htf, MIR.lowerTotalExprList_nil]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨c, rfl⟩ := knownBoolean_sound PF_hP 64 Γ b hknown hF hd hfresh.1.1 htb hv
  cases c
  · exact obsRefines_of_reaches (reaches_of_steps 3 rfl) (reaches_of_steps 1 rfl) (obsRefines_refl _)
  · exact obsRefines_of_reaches (reaches_of_steps 3 rfl) (reaches_of_steps 1 rfl) (obsRefines_refl _)

theorem case_bool_table_const_total_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b f t : Expr} {c0 : Bool}
    (hknown : knownBoolean 64 Γ b = true) (htotal : totalWithFacts 64 Γ b = true) :
    FactRel G PF Γ (.Case (.Case b [litBool c0, litBool c0]) [f, t]) (if c0 then t else f) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tc, tf, tt, htc, htf, htt, rfl⟩ := lowerTotalExpr_case2_some hlow
  obtain ⟨tb, tif, tit, htb, hif, hit, rfl⟩ := lowerTotalExpr_case2_some htc
  rw [lowerTotalExpr_litBool] at hif hit; cases hif; cases hit
  refine ⟨if c0 then tt else tf, by cases c0 <;> simp [htf, htt], ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ b htotal hF hd hfresh.1.1
    (wellSized_of_wellFormed henv) htb
  obtain ⟨cv, rfl⟩ := knownBoolean_sound PF_hP 64 Γ b hknown hF hd hfresh.1.1 htb hv
  refine obsRefines_of_reaches ?_ (reaches_refl _) (obsRefines_refl _)
  refine reaches_trans (reaches_of_steps 2 rfl) (reaches_trans (halts_on_stack hv _) ?_)
  cases cv <;> cases c0 <;> exact reaches_of_steps 3 rfl

theorem case_bool_table_const_checked_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b f t : Expr} {c0 : Bool} (unused : VarId)
    (hknown : knownBoolean 64 Γ b = true)
    (hbig : maxUidExpr (if c0 then t else f) < unused.uid) :
    FactRel G PF Γ (.Case (.Case b [litBool c0, litBool c0]) [f, t])
      (.Let [(unused, b, false)] (if c0 then t else f)) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tc, tf, tt, htc, htf, htt, rfl⟩ := lowerTotalExpr_case2_some hlow
  obtain ⟨tb, tif, tit, htb, hif, hit, rfl⟩ := lowerTotalExpr_case2_some htc
  rw [lowerTotalExpr_litBool] at hif hit; cases hif; cases hit
  have hunused : (freeVars (if c0 then t else f)).contains unused = false :=
    maxUidExpr_fresh _ _ hbig
  have hres : lowerTotalExpr env (if c0 then t else f) = some (if c0 then tt else tf) := by
    cases c0 <;> simp [htf, htt]
  have hress : lowerTotalExpr (unused :: env) (if c0 then t else f) =
      some (renameTerm (shiftRename 1) (if c0 then tt else tf)) := by
    rw [MIR.lowerTotalExpr_prepend_unused env unused _ hunused, hres]; rfl
  refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) (if c0 then tt else tf))) tb, ?_, ?_⟩
  · rw [lowerTotalExpr_let_single, htb, hress]; rfl
  · intro ρ π henv hlen hπ hF
    have closed := MIR.lowerTotalExpr_closedAt hres
    refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 3 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨cv, rfl⟩ := knownBoolean_sound PF_hP 64 Γ b hknown hF hd hfresh.1.1 htb hv
    have hstep : Reaches (.ret (.caseScrutinee [Term.Constant (.Bool c0, .AtomicType .TypeBool),
          Term.Constant (.Bool c0, .AtomicType .TypeBool)] ρ ::
          .caseScrutinee [tf, tt] ρ :: π) (.VCon (.Bool cv)))
        (.compute π ρ (if c0 then tt else tf)) := by
      cases cv <;> cases c0 <;> exact reaches_of_steps 3 rfl
    exact obsRefines_of_reaches hstep (reaches_of_steps 1 rfl) (obsEq_shift _ henv hπ closed).1

theorem case_bool_table_const_factRel (base : Nat) (Γ : List (VarId × Expr))
    (b f t : Expr) (c0 : Bool) (hknown : knownBoolean 64 Γ b = true) :
    FactRel (GenSafe base) PF Γ (.Case (.Case b [litBool c0, litBool c0]) [f, t])
      (bfRetainEvaluation base Γ b (if c0 then t else f)) := by
  unfold bfRetainEvaluation
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    exact case_bool_table_const_total_factRel hknown hcond.1
  · refine case_bool_table_const_checked_factRel _ hknown ?_
    simp only
    omega

/-! ## Family 2: Asymmetric Boolean Case-of-Case -/

theorem case_asym_false_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {c b altF altT : Expr} (hknown : knownBoolean 64 Γ c = true) :
    FactRel G PF Γ (.Case (.Case c [litBool false, b]) [altF, altT])
      (.Case c [altF, .Case b [altF, altT]]) := by
  refine (case_of_case_factRel hknown).trans ?_ (fun env _ h => by
    simp [freshIn, freshInList] at h ⊢; simp [h])
  exact FactRel.case (FactRel.refl _ _ _ _)
    (listRel_two (case_litBool_factRel false altF altT) (FactRel.refl _ _ _ _))

theorem case_asym_true_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {c b altF altT : Expr} (hknown : knownBoolean 64 Γ c = true) :
    FactRel G PF Γ (.Case (.Case c [b, litBool true]) [altF, altT])
      (.Case c [.Case b [altF, altT], altT]) := by
  refine (case_of_case_factRel hknown).trans ?_ (fun env _ h => by
    simp [freshIn, freshInList] at h ⊢; simp [h])
  exact FactRel.case (FactRel.refl _ _ _ _)
    (listRel_two (FactRel.refl _ _ _ _) (case_litBool_factRel true altF altT))

theorem case_asym_false_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {c b altF altT : Expr} (hknown : knownBoolean 64 Γ c = true) :
    FactRel G PF Γ (.Case (.Case c [b, litBool false]) [altF, altT])
      (.Case c [.Case b [altF, altT], altF]) := by
  refine (case_of_case_factRel hknown).trans ?_ (fun env _ h => by
    simp [freshIn, freshInList] at h ⊢; simp [h])
  exact FactRel.case (FactRel.refl _ _ _ _)
    (listRel_two (FactRel.refl _ _ _ _) (case_litBool_factRel false altF altT))

theorem case_asym_true_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {c b altF altT : Expr} (hknown : knownBoolean 64 Γ c = true) :
    FactRel G PF Γ (.Case (.Case c [litBool true, b]) [altF, altT])
      (.Case c [altT, .Case b [altF, altT]]) := by
  refine (case_of_case_factRel hknown).trans ?_ (fun env _ h => by
    simp [freshIn, freshInList] at h ⊢; simp [h])
  exact FactRel.case (FactRel.refl _ _ _ _)
    (listRel_two (case_litBool_factRel true altF altT) (FactRel.refl _ _ _ _))

/-! ## Family 3: Integer & Equality Branch Fact Propagation -/

def IntAltsFactRel (G : VarId → Prop) (Γ : List (VarId × Expr)) (x : VarId) :
    Nat → List Expr → List Expr → Prop
  | _, [], [] => True
  | _, [], _ :: _ => False
  | _, _ :: _, [] => False
  | idx, a :: as, a' :: as' =>
    FactRel G PF ((x, intLit (Int.ofNat idx)) :: Γ) a a' ∧
      IntAltsFactRel G Γ x (idx + 1) as as'

theorem IntAltsFactRel.length {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : VarId} :
    ∀ {idx : Nat} {xs ys : List Expr}, IntAltsFactRel G Γ x idx xs ys → xs.length = ys.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => absurd h id
  | _, _ :: _, [], h => absurd h id
  | _, _ :: _, _ :: _, h => by simp [IntAltsFactRel.length h.2]

theorem IntAltsFactRel.lowerList {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : VarId} {ix : Nat} :
    ∀ {idx : Nat} {alts alts' : List Expr} {env : List VarId} {talts : List Term},
      IntAltsFactRel G Γ x idx alts alts' →
      (∀ y ∈ env, G y) → EnvDistinct env → freshInList env alts = true →
      KeysBound Γ env → FactsScoped Γ env → envLookupT env x = some ix →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env alts' = some talts' ∧ talts.length = talts'.length ∧
        ∀ (k : Nat) (ta ta' : Term), talts[k]? = some ta → talts'[k]? = some ta' →
          FactRefines env.length (FactsHold PF ((x, intLit (Int.ofNat (idx + k))) :: Γ) env) ta ta'
  | idx, [], [], env, talts, _, _, _, _, _, _, _, hlow => by
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, rfl, fun k ta ta' hta _ => by simp at hta⟩
  | _, [], _ :: _, _, _, h, _, _, _, _, _, _, _ => absurd h id
  | _, _ :: _, [], _, _, h, _, _, _, _, _, _, _ => absurd h id
  | idx, a :: as, a' :: as', env, talts, hrel, hG, hd, hfresh, hk, hsc, hix, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases has : MIR.lowerTotalExprList env as with
      | none => rw [ha, has] at hlow; cases hlow
      | some tas =>
        rw [ha, has] at hlow; cases hlow
        obtain ⟨ta', hta', hra⟩ := hrel.1 env ta hG hd hfresh.1
          (branch_int_keys hk hix) (branch_int_scoped hsc) ha
        obtain ⟨tas', htas', hlen, hrest⟩ :=
          IntAltsFactRel.lowerList hrel.2 hG hd hfresh.2 hk hsc hix has
        refine ⟨ta' :: tas', by rw [MIR.lowerTotalExprList_cons, hta', htas']; rfl,
          by simp [hlen], ?_⟩
        intro k t₁ t₂ ht₁ ht₂
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht₁ ht₂
          subst ht₁ ht₂
          simpa using hra
        | succ k =>
          simp only [List.getElem?_cons_succ] at ht₁ ht₂
          have hadd : idx + (k + 1) = (idx + 1) + k := by omega
          rw [hadd]
          exact hrest k t₁ t₂ ht₁ ht₂

theorem case_var_int_alts_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : VarId}
    {alts alts' : List Expr} (hknown : knownInteger 64 Γ (.Var x) = true)
    (halts : IntAltsFactRel G Γ x 0 alts alts') :
    FactRel G PF Γ (.Case (.Var x) alts) (.Case (.Var x) alts') := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hts
  obtain ⟨talts', htalts', hlen, hdisp⟩ :=
    IntAltsFactRel.lowerList halts hG hd hfresh.2 hk hsc hix htalts
  refine ⟨.Case (.Var (ix + 1)) talts', by
    rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hix, htalts']; rfl, ?_⟩
  intro ρ π henv hlenρ hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
    (by have := envLookupT_bound env x ix hix; omega)
  obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ (.Var x) hknown hF hd
    (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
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
      refine obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 3 ht) ?_
      have heqn : Int.ofNat n.toNat = n := Int.toNat_of_nonneg hn
      have hw' : ρ.lookup (ix + 1) = some (.VCon (.Integer (Int.ofNat n.toNat))) := by
        rw [heqn]; exact hw
      have hFn := branch_int_facts hF hix hw'
      have href := hdisp n.toNat ta talts'[n.toNat] hget hget'
      simp only [Nat.zero_add] at href
      exact href ρ π henv hlenρ hπ hFn
  · have hs : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts)) = .error := by
      simp [steps, step, hw, constToTagAndFields, hn]
    have ht : steps 3 (.compute π ρ (.Case (.Var (ix + 1)) talts')) = .error := by
      simp [steps, step, hw, constToTagAndFields, hn]
    exact obsRefines_of_reaches (reaches_of_steps 3 hs) (reaches_of_steps 3 ht) (obsRefines_refl _)

theorem case_eq_int_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {scrut : Expr}
    {x : VarId} {k : Int} {neqAlt neqAlt' eqAlt eqAlt' : Expr}
    (hmatch : matchEqualsIntVarLit scrut = some (x, k))
    (hknown : knownInteger 64 Γ (.Var x) = true)
    (hneq : FactRel G PF Γ neqAlt neqAlt')
    (heq : FactRel G PF ((x, intLit k) :: Γ) eqAlt eqAlt') :
    FactRel G PF Γ (.Case scrut [neqAlt, eqAlt]) (.Case scrut [neqAlt', eqAlt']) := by
  have hscrut : (scrut = .App (.App (.Builtin .EqualsInteger) (.Var x)) (intLit k)) ∨
      (scrut = .App (.App (.Builtin .EqualsInteger) (intLit k)) (.Var x)) := by
    unfold matchEqualsIntVarLit at hmatch
    split at hmatch
    · cases hmatch; exact .inl rfl
    · cases hmatch; exact .inr rfl
    · cases hmatch
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨_, hfneq, hfeq, _⟩ := hfresh
  obtain ⟨ts, tneq, teq, hts, htneq, hteq, rfl⟩ := lowerTotalExpr_case2_some hlow
  obtain ⟨tneq', htneq', hrneq⟩ := hneq env tneq hG hd hfneq hk hsc htneq
  have hlow_eq : ∃ ix, envLookupT env x = some ix := by
    rcases hscrut with rfl | rfl
    · obtain ⟨t1, _, ht1, _, _⟩ := lowerTotalExpr_binary hts
      obtain ⟨ix, hix, _⟩ := lowerTotalExpr_var_some ht1
      exact ⟨ix, hix⟩
    · obtain ⟨_, t2, _, ht2, _⟩ := lowerTotalExpr_binary hts
      obtain ⟨ix, hix, _⟩ := lowerTotalExpr_var_some ht2
      exact ⟨ix, hix⟩
  obtain ⟨ix, hix⟩ := hlow_eq
  obtain ⟨teq', hteq', hreq⟩ :=
    heq env teq hG hd hfeq (branch_int_keys hk hix) (branch_int_scoped hsc) hteq
  refine ⟨.Case ts [tneq', teq'], by
    rw [MIR.lowerTotalExpr_case_of_list, hts, MIR.lowerTotalExprList_cons, htneq',
      MIR.lowerTotalExprList_cons, hteq', MIR.lowerTotalExprList_nil]; rfl, ?_⟩
  intro ρ π henv hlenρ hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
    (by have := envLookupT_bound env x ix hix; omega)
  obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ (.Var x) hknown hF hd
    (by rw [lowerTotalExpr_var, hix]; rfl) (halts_var_of_lookup hw)
  have hbinEq : binaryInteger .EqualsInteger := rfl
  have heval_scrut : ∃ b : Bool, Halts ρ ts (.VCon (.Bool b)) ∧ (b = true → n = k) := by
    rcases hscrut with rfl | rfl
    · obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hts
      obtain ⟨ix', hix', rfl⟩ := lowerTotalExpr_var_some ht1
      rw [hix] at hix'; cases hix'
      rw [lowerTotalExpr_intLit] at ht2; cases ht2
      have hev : evalBuiltin .EqualsInteger [.VCon (.Integer k), .VCon (.Integer n)] =
          some (.VCon (.Bool (n == k))) := rfl
      refine ⟨n == k, ?_, fun hb => by simpa using hb⟩
      exact reaches_trans (reaches_of_steps 4 (bin_head .EqualsInteger [] ρ _ _))
        (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
          (reaches_trans (reaches_of_steps 2 (bin_mid hbinEq [] ρ _ _))
            (reaches_trans (halts_on_stack (halts_constant_of (.Integer k) (.AtomicType .TypeInteger)) _)
              (reaches_trans (reaches_of_steps 1 (bin_final hev)) (reaches_of_steps 1 rfl)))))
    · obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hts
      rw [lowerTotalExpr_intLit] at ht1; cases ht1
      obtain ⟨ix', hix', rfl⟩ := lowerTotalExpr_var_some ht2
      rw [hix] at hix'; cases hix'
      have hev : evalBuiltin .EqualsInteger [.VCon (.Integer n), .VCon (.Integer k)] =
          some (.VCon (.Bool (k == n))) := rfl
      refine ⟨k == n, ?_, fun hb => by have hkn : k = n := (by simpa using hb); exact hkn.symm⟩
      exact reaches_trans (reaches_of_steps 4 (bin_head .EqualsInteger [] ρ _ _))
        (reaches_trans (halts_on_stack (halts_constant_of (.Integer k) (.AtomicType .TypeInteger)) _)
          (reaches_trans (reaches_of_steps 2 (bin_mid hbinEq [] ρ _ _))
            (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
              (reaches_trans (reaches_of_steps 1 (bin_final hev)) (reaches_of_steps 1 rfl)))))
  obtain ⟨b, hb_halts, hbk⟩ := heval_scrut
  have h1 : Reaches (.compute π ρ (.Case ts [tneq, teq]))
      (.ret (.caseScrutinee [tneq, teq] ρ :: π) (.VCon (.Bool b))) :=
    reaches_trans (reaches_of_steps 1 rfl) (halts_on_stack hb_halts _)
  have h2 : Reaches (.compute π ρ (.Case ts [tneq', teq']))
      (.ret (.caseScrutinee [tneq', teq'] ρ :: π) (.VCon (.Bool b))) :=
    reaches_trans (reaches_of_steps 1 rfl) (halts_on_stack hb_halts _)
  cases b
  · refine obsRefines_of_reaches (reaches_trans h1 (reaches_of_steps 1 rfl))
      (reaches_trans h2 (reaches_of_steps 1 rfl)) ?_
    exact hrneq ρ π henv hlenρ hπ hF
  · refine obsRefines_of_reaches (reaches_trans h1 (reaches_of_steps 1 rfl))
      (reaches_trans h2 (reaches_of_steps 1 rfl)) ?_
    have hnk := hbk rfl
    subst hnk
    exact hreq ρ π henv hlenρ hπ (branch_int_facts hF hix hw)

/-! ## Family 4: General Fieldless `Force (Case ...)` and `App (Case ...) (.Var y)` -/

theorem knownBoolean_or_knownInteger_sound {Γ : List (VarId × Expr)} {s : Expr}
    {env : List VarId} {ρ : CekEnv} {ts : Term} {v : CekValue}
    (hknown : (knownBoolean 64 Γ s || knownInteger 64 Γ s) = true)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (hf : freshIn env s = true)
    (hlow : lowerTotalExpr env s = some ts) (hv : Halts ρ ts v) :
    (∃ c, v = .VCon (.Bool c)) ∨ (∃ n, v = .VCon (.Integer n)) := by
  simp only [Bool.or_eq_true] at hknown
  rcases hknown with hb | hi
  · exact .inl (knownBoolean_sound PF_hP 64 Γ s hb hF hd hf hlow hv)
  · exact .inr (knownInteger_sound PF_produces 64 Γ s hi hF hd hlow hv)

theorem fieldless_case_dispatch (L L' : List Term) (ρ : CekEnv) (π π' : Stack) (v : CekValue)
    (hv : (∃ c, v = .VCon (.Bool c)) ∨ (∃ n, v = .VCon (.Integer n)))
    (hlen : L.length = L'.length) :
    (step (.ret (.caseScrutinee L ρ :: π) v) = .error ∧
      step (.ret (.caseScrutinee L' ρ :: π') v) = .error) ∨
    (∃ (tag : Nat) (alt alt' : Term), L[tag]? = some alt ∧ L'[tag]? = some alt' ∧
      step (.ret (.caseScrutinee L ρ :: π) v) = .compute π ρ alt ∧
      step (.ret (.caseScrutinee L' ρ :: π') v) = .compute π' ρ alt') := by
  rcases hv with ⟨c, rfl⟩ | ⟨n, rfl⟩
  · cases c
    · by_cases hlen2 : 2 < L.length
      · left
        have hlen2' : 2 < L'.length := by omega
        simp [step, constToTagAndFields, hlen2, hlen2']
      · have hlen2' : ¬ 2 < L'.length := by omega
        cases hget : L[0]? with
        | none =>
          left
          have hget' : L'[0]? = none := by rw [List.getElem?_eq_none_iff] at hget ⊢; omega
          simp [step, constToTagAndFields, hlen2, hlen2', hget, hget']
        | some alt =>
          right
          have hlt : 0 < L'.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
          have hget' : L'[0]? = some L'[0] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
          exact ⟨0, alt, L'[0], hget, hget',
            by simp [step, constToTagAndFields, hlen2, hget],
            by simp [step, constToTagAndFields, hlen2', hget']⟩
    · by_cases hlen2 : 2 < L.length
      · left
        have hlen2' : 2 < L'.length := by omega
        simp [step, constToTagAndFields, hlen2, hlen2']
      · have hlen2' : ¬ 2 < L'.length := by omega
        cases hget : L[1]? with
        | none =>
          left
          have hget' : L'[1]? = none := by rw [List.getElem?_eq_none_iff] at hget ⊢; omega
          simp [step, constToTagAndFields, hlen2, hlen2', hget, hget']
        | some alt =>
          right
          have hlt : 1 < L'.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
          have hget' : L'[1]? = some L'[1] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
          exact ⟨1, alt, L'[1], hget, hget',
            by simp [step, constToTagAndFields, hlen2, hget],
            by simp [step, constToTagAndFields, hlen2', hget']⟩
  · by_cases hn : n ≥ 0
    · cases hget : L[n.toNat]? with
      | none =>
        left
        have hget' : L'[n.toNat]? = none := by
          rw [List.getElem?_eq_none_iff] at hget ⊢; omega
        simp [step, constToTagAndFields, hn, hget, hget']
      | some alt =>
        right
        have hlt : n.toNat < L'.length := by
          rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
        have hget' : L'[n.toNat]? = some L'[n.toNat] :=
          List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
        exact ⟨n.toNat, alt, L'[n.toNat], hget, hget',
          by simp [step, constToTagAndFields, hn, hget],
          by simp [step, constToTagAndFields, hn, hget']⟩
    · left
      simp [step, constToTagAndFields, hn]

omit sv in
theorem mapM_delayOrErrorBody : ∀ {alts bodies : List Expr},
    alts.mapM delayOrErrorBody = some bodies →
    alts.length = bodies.length ∧
      ∀ (k : Nat) (a b : Expr), alts[k]? = some a → bodies[k]? = some b →
        (a = .Delay b ∨ (a = .Error ∧ b = .Error))
  | [], bodies, h => by
    simp at h; subst h
    exact ⟨rfl, fun k a _ ha _ => by simp at ha⟩
  | a :: as, bodies, h => by
    rw [List.mapM_cons] at h
    cases ha : delayOrErrorBody a with
    | none => simp [ha] at h
    | some b =>
      cases has : as.mapM delayOrErrorBody with
      | none => simp [ha, has] at h
      | some bs =>
        simp [ha, has] at h; subst h
        have hab : a = .Delay b ∨ (a = .Error ∧ b = .Error) := by
          cases a with
          | Error => simp [delayOrErrorBody] at ha; cases ha; exact .inr ⟨rfl, rfl⟩
          | Delay _ => simp [delayOrErrorBody] at ha; cases ha; exact .inl rfl
          | _ => simp [delayOrErrorBody] at ha
        obtain ⟨hlen, hrest⟩ := mapM_delayOrErrorBody has
        refine ⟨by simp [hlen], ?_⟩
        intro k a₀ b₀ ha₀ hb₀
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha₀ hb₀
          subst ha₀ hb₀; exact hab
        | succ k =>
          simp only [List.getElem?_cons_succ] at ha₀ hb₀
          exact hrest k a₀ b₀ ha₀ hb₀

omit sv in
theorem lowerTotalExprList_delayOrError {env : List VarId} {alts bodies : List Expr}
    (hbodies : alts.mapM delayOrErrorBody = some bodies) :
    ∀ {talts : List Term}, MIR.lowerTotalExprList env alts = some talts →
    ∃ tbodies, MIR.lowerTotalExprList env bodies = some tbodies ∧ talts.length = tbodies.length ∧
      ∀ (k : Nat) (ta tb : Term), talts[k]? = some ta → tbodies[k]? = some tb →
        (ta = .Delay tb ∨ (ta = .Error ∧ tb = .Error)) := by
  induction alts generalizing bodies with
  | nil =>
    intro talts htalts
    simp at hbodies; subst hbodies
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    exact ⟨[], MIR.lowerTotalExprList_nil env, rfl, fun k ta _ h => by simp at h⟩
  | cons a as ih =>
    intro talts htalts
    rw [List.mapM_cons] at hbodies
    cases ha : delayOrErrorBody a with
    | none => simp [ha] at hbodies
    | some b =>
      cases has : as.mapM delayOrErrorBody with
      | none => simp [ha, has] at hbodies
      | some bs =>
        simp [ha, has] at hbodies; subst hbodies
        rw [MIR.lowerTotalExprList_cons] at htalts
        cases hta : lowerTotalExpr env a with
        | none => rw [hta] at htalts; cases htalts
        | some ta =>
          cases htas : MIR.lowerTotalExprList env as with
          | none => rw [hta, htas] at htalts; cases htalts
          | some tas =>
            rw [hta, htas] at htalts; cases htalts
            obtain ⟨tbs, htbs, hlen, hrest⟩ := ih has htas
            have ⟨tb, htb, hpair⟩ : ∃ tb, lowerTotalExpr env b = some tb ∧
                (ta = .Delay tb ∨ (ta = .Error ∧ tb = .Error)) := by
              cases a with
              | Error =>
                simp [delayOrErrorBody] at ha; cases ha
                rw [lowerTotalExpr_error] at hta; cases hta
                exact ⟨.Error, lowerTotalExpr_error env, .inr ⟨rfl, rfl⟩⟩
              | Delay d =>
                simp [delayOrErrorBody] at ha; cases ha
                obtain ⟨tb', htb', rfl⟩ := lowerTotalExpr_delay_some hta
                exact ⟨tb', htb', .inl rfl⟩
              | _ => simp [delayOrErrorBody] at ha
            refine ⟨tb :: tbs, by rw [MIR.lowerTotalExprList_cons, htb, htbs]; rfl,
              by simp [hlen], ?_⟩
            intro k t₁ t₂ ht₁ ht₂
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ht₁ ht₂
              subst ht₁ ht₂; exact hpair
            | succ k =>
              simp only [List.getElem?_cons_succ] at ht₁ ht₂
              exact hrest k t₁ t₂ ht₁ ht₂

theorem force_case_fieldless_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {scrut : Expr}
    {alts bodies : List Expr}
    (hknown : (knownBoolean 64 Γ scrut || knownInteger 64 Γ scrut) = true)
    (hbodies : alts.mapM delayOrErrorBody = some bodies) :
    FactRel G PF Γ (.Force (.Case scrut alts)) (.Case scrut bodies) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htc
  obtain ⟨tbodies, htbodies, hlen, hpair⟩ := lowerTotalExprList_delayOrError hbodies htalts
  refine ⟨.Case ts tbodies, by rw [MIR.lowerTotalExpr_case_of_list, hts, htbodies]; rfl, ?_⟩
  intro ρ π henv hlenρ hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  have hvshape := knownBoolean_or_knownInteger_sound hknown hF hd hfresh.1 hts hv
  rcases fieldless_case_dispatch talts tbodies ρ (.force :: π) π v hvshape hlen with
    ⟨hs, ht⟩ | ⟨tag, ta, tb, hget, hget', hs, ht⟩
  · exact obsRefines_of_reaches (reaches_of_steps 1 hs) (reaches_of_steps 1 ht) (obsRefines_refl _)
  · rcases hpair tag ta tb hget hget' with rfl | ⟨rfl, rfl⟩
    · exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 hs) (reaches_of_steps 2 rfl))
        (reaches_of_steps 1 ht) (obsRefines_refl _)
    · exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 hs) (reaches_of_steps 1 rfl))
        (reaches_trans (reaches_of_steps 1 ht) (reaches_of_steps 1 rfl)) (obsRefines_refl _)

omit sv in
theorem lowerTotalExprList_app_var {env : List VarId} {y : VarId} {iy : Nat}
    (hy : envLookupT env y = some iy) :
    ∀ {alts : List Expr} {talts : List Term},
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts',
        MIR.lowerTotalExprList env
          (alts.map fun a => if a == .Error then .Error else .App a (.Var y)) = some talts' ∧
        talts.length = talts'.length ∧
        ∀ (k : Nat) (ta ta' : Term), talts[k]? = some ta → talts'[k]? = some ta' →
          ((ta = .Error ∧ ta' = .Error) ∨ ta' = .Apply ta (.Var (iy + 1)))
  | [], talts, htalts => by
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    exact ⟨[], by simp [MIR.lowerTotalExprList_nil], rfl, fun k ta _ h => by simp at h⟩
  | a :: as, talts, htalts => by
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases hta : lowerTotalExpr env a with
    | none => rw [hta] at htalts; cases htalts
    | some ta =>
      cases htas : MIR.lowerTotalExprList env as with
      | none => rw [hta, htas] at htalts; cases htalts
      | some tas =>
        rw [hta, htas] at htalts; cases htalts
        obtain ⟨tas', htas', hlen, hrest⟩ := lowerTotalExprList_app_var hy htas
        have hy_low : lowerTotalExpr env (.Var y) = some (.Var (iy + 1)) := by
          rw [lowerTotalExpr_var, hy]; rfl
        by_cases haerr : (a == .Error) = true
        · have ha_eq : a = .Error := by cases a <;> first | rfl | cases haerr
          subst ha_eq
          rw [lowerTotalExpr_error] at hta; cases hta
          refine ⟨.Error :: tas', ?_, by simp [hlen], ?_⟩
          · simp only [List.map_cons, haerr, ↓reduceIte, MIR.lowerTotalExprList_cons,
              lowerTotalExpr_error, htas']; rfl
          · intro k t₁ t₂ ht₁ ht₂
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ht₁ ht₂
              subst ht₁ ht₂; exact .inl ⟨rfl, rfl⟩
            | succ k =>
              simp only [List.getElem?_cons_succ] at ht₁ ht₂
              exact hrest k t₁ t₂ ht₁ ht₂
        · have ha_ne : (a == .Error) = false := by simpa using haerr
          refine ⟨.Apply ta (.Var (iy + 1)) :: tas', ?_, by simp [hlen], ?_⟩
          · simp only [List.map_cons, ha_ne, Bool.false_eq_true, ↓reduceIte,
              MIR.lowerTotalExprList_cons, MIR.lowerTotalExpr_app, hta, hy_low, htas']; rfl
          · intro k t₁ t₂ ht₁ ht₂
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ht₁ ht₂
              subst ht₁ ht₂; exact .inr rfl
            | succ k =>
              simp only [List.getElem?_cons_succ] at ht₁ ht₂
              exact hrest k t₁ t₂ ht₁ ht₂

theorem app_case_var_fieldless_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {scrut : Expr} {alts : List Expr} {y : VarId}
    (hknown : (knownBoolean 64 Γ scrut || knownInteger 64 Γ scrut) = true) :
    FactRel G PF Γ (.App (.Case scrut alts) (.Var y))
      (.Case scrut (alts.map fun a => if a == .Error then .Error else .App a (.Var y))) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tc, ty, htc, hty, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htc
  obtain ⟨iy, hiy, rfl⟩ := lowerTotalExpr_var_some hty
  obtain ⟨talts', htalts', hlen, hpair⟩ := lowerTotalExprList_app_var hiy htalts
  refine ⟨.Case ts talts', by rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
  intro ρ π henv hlenρ hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  have hvshape := knownBoolean_or_knownInteger_sound hknown hF hd hfresh.1.1 hts hv
  rcases fieldless_case_dispatch talts talts' ρ (.arg (.Var (iy + 1)) ρ :: π) π v hvshape hlen with
    ⟨hs, ht⟩ | ⟨tag, ta, ta', hget, hget', hs, ht⟩
  · exact obsRefines_of_reaches (reaches_of_steps 1 hs) (reaches_of_steps 1 ht) (obsRefines_refl _)
  · rcases hpair tag ta ta' hget hget' with ⟨rfl, rfl⟩ | rfl
    · exact obsRefines_of_reaches
        (reaches_trans (reaches_of_steps 1 hs) (reaches_of_steps 1 rfl))
        (reaches_trans (reaches_of_steps 1 ht) (reaches_of_steps 1 rfl)) (obsRefines_refl _)
    · exact obsRefines_of_reaches (reaches_of_steps 1 hs)
        (reaches_trans (reaches_of_steps 1 ht) (reaches_of_steps 1 rfl)) (obsRefines_refl _)

/-! ## Freshness and refinement of `branchFactsRewrite` -/

omit sv in
theorem freshIn_delayOrErrorBody {env : List VarId} :
    ∀ {alts bodies : List Expr}, alts.mapM delayOrErrorBody = some bodies →
      freshInList env alts = true → freshInList env bodies = true
  | [], bodies, h, _ => by simp at h; subst h; simp [freshInList]
  | a :: as, bodies, h, hf => by
    rw [List.mapM_cons] at h
    cases ha : delayOrErrorBody a with
    | none => simp [ha] at h
    | some b =>
      cases has : as.mapM delayOrErrorBody with
      | none => simp [ha, has] at h
      | some bs =>
        simp [ha, has] at h; subst h
        simp only [freshInList, Bool.and_eq_true] at hf ⊢
        refine ⟨?_, freshIn_delayOrErrorBody has hf.2⟩
        cases a with
        | Error => simp [delayOrErrorBody] at ha; cases ha; simp [freshIn]
        | Delay d => simp [delayOrErrorBody] at ha; cases ha; simpa [freshIn] using hf.1
        | _ => simp [delayOrErrorBody] at ha

omit sv in
theorem freshIn_map_app_var {env : List VarId} {y : VarId} :
    ∀ {alts : List Expr}, freshInList env alts = true →
      freshInList env (alts.map fun a => if a == .Error then .Error else .App a (.Var y)) = true
  | [], _ => by simp [freshInList]
  | a :: as, hf => by
    simp only [freshInList, Bool.and_eq_true] at hf
    simp only [List.map_cons, freshInList, Bool.and_eq_true]
    refine ⟨?_, freshIn_map_app_var hf.2⟩
    split
    · simp [freshIn]
    · simp [freshIn, hf.1]

theorem bfRetainEvaluation_fresh (base : Nat) (Γ : List (VarId × Expr)) (scrut res : Expr)
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (hs : freshIn env scrut = true) (hr : freshIn env res = true) :
    freshIn env (bfRetainEvaluation base Γ scrut res) = true := by
  unfold bfRetainEvaluation
  split
  · exact hr
  · rw [freshIn_let_single]
    simp only [Bool.and_eq_true]
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · rw [lookup_none_of_not_G hG (not_genSafe (Nat.le_max_left _ _) rfl)]; rfl
    · exact freshIn_cons_of_big hr
        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

omit sv in
theorem asBoolLit_eq {e : Expr} {c : Bool} (h : asBoolLit e = some c) :
    e = .Lit (.Bool c, .AtomicType .TypeBool) := by
  unfold asBoolLit at h
  split at h <;> simp_all

theorem rewriteCaseOfCaseBool_fresh (base : Nat) (Γ : List (VarId × Expr))
    (inner i0 i1 altF altT out : Expr) {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (hi : freshIn env inner = true) (h0 : freshIn env i0 = true) (h1 : freshIn env i1 = true)
    (hf : freshIn env altF = true) (ht : freshIn env altT = true)
    (heq : rewriteCaseOfCaseBool base Γ inner i0 i1 altF altT = some out) :
    freshIn env out = true := by
  unfold rewriteCaseOfCaseBool at heq
  split at heq
  · split at heq
    · split at heq
      · cases heq; simp [freshIn, freshInList, hi, hf, ht]
      · split at heq
        · cases heq; simp [freshIn, freshInList, hi, ht, hf]
        · cases heq
          refine bfRetainEvaluation_fresh base Γ inner _ hG hi ?_
          split <;> assumption
    · split at heq
      · rename_i hsmall
        cases heq
        simp [freshIn, freshInList, hi, smallAlternative_freshIn hsmall env, h1, ht]
      · cases heq
    · split at heq
      · rename_i hsmall
        cases heq
        simp [freshIn, freshInList, hi, h0, hf, smallAlternative_freshIn hsmall env]
      · cases heq
    · split at heq
      · rename_i hsmall
        cases heq
        simp [freshIn, freshInList, hi, h0, hf, ht]
      · cases heq
    · split at heq
      · rename_i hsmall
        cases heq
        simp [freshIn, freshInList, hi, smallAlternative_freshIn hsmall env, h1, hf]
      · cases heq
    · cases heq
  · cases heq

theorem branchFactsCaseRewrite_fresh (base : Nat) (Γ : List (VarId × Expr)) {e : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hf : freshIn env e = true) :
    freshIn env (branchFactsCaseRewrite base Γ e) = true := by
  unfold branchFactsCaseRewrite
  split
  · rename_i val wf wt
    simp only [freshIn, freshInList, Bool.and_eq_true] at hf
    cases val <;> simp [hf]
  · rename_i val alts
    simp only [freshIn, Bool.and_eq_true] at hf
    split
    · cases hget : alts[val.toNat]? with
      | none => simp [freshIn]
      | some alt =>
        simp only [Option.getD_some]
        exact freshInList_iff.mp hf.2 alt (List.mem_of_getElem? hget)
    · simp [freshIn]
  · rename_i inner i0 i1 altF altT
    cases hrew : rewriteCaseOfCaseBool base Γ inner i0 i1 altF altT with
    | none => simpa [hrew] using hf
    | some out =>
      simp only [Option.getD_some]
      simp only [freshIn, freshInList, Bool.and_eq_true] at hf
      exact rewriteCaseOfCaseBool_fresh base Γ inner i0 i1 altF altT out hG
        hf.1.1 hf.1.2.1 hf.1.2.2.1 hf.2.1 hf.2.2.1 hrew
  · exact hf

theorem branchFactsRewrite_fresh (base : Nat) (Γ : List (VarId × Expr)) {e : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hf : freshIn env e = true) :
    freshIn env (branchFactsRewrite base Γ e) = true := by
  unfold branchFactsRewrite
  simp only []
  have hf1 : freshIn env (branchFactsCaseRewrite base Γ e) = true :=
    branchFactsCaseRewrite_fresh base Γ hG hf
  generalize branchFactsCaseRewrite base Γ e = r at hf1 ⊢
  split
  · rename_i b left right
    cases hfold : foldIntBinOp Γ b left right with
    | none => simpa [hfold] using hf1
    | some res =>
      simp only [Option.getD_some]
      unfold foldIntBinOp at hfold
      split at hfold
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
        obtain ⟨_, _, _, _, _, _, hres⟩ := hfold
        split at hres <;> cases hres <;> simp [freshIn]
      · cases hfold
  · split
    · split
      · rename_i scrut alts _ bodies hb
        simp only [freshIn, Bool.and_eq_true] at hf1 ⊢
        exact ⟨hf1.1, freshIn_delayOrErrorBody hb hf1.2⟩
      · exact hf1
    · exact hf1
  · split
    · simp only [freshIn, Bool.and_eq_true] at hf1 ⊢
      exact ⟨hf1.1.1, freshIn_map_app_var hf1.1.2⟩
    · exact hf1
  · exact hf1

theorem rewriteCaseOfCaseBool_factRel (base : Nat) (Γ : List (VarId × Expr))
    (inner i0 i1 altF altT out : Expr)
    (heq : rewriteCaseOfCaseBool base Γ inner i0 i1 altF altT = some out) :
    FactRel (GenSafe base) PF Γ (.Case (.Case inner [i0, i1]) [altF, altT]) out := by
  unfold rewriteCaseOfCaseBool at heq
  split at heq
  · rename_i hknown
    cases hb0 : asBoolLit i0 with
    | none =>
      cases hb1 : asBoolLit i1 with
      | none => simp [hb0, hb1] at heq
      | some c1 =>
        obtain rfl := asBoolLit_eq hb1
        cases c1
        · simp only [hb0, hb1] at heq
          split at heq
          · cases heq; exact case_asym_false_right_factRel hknown
          · cases heq
        · simp only [hb0, hb1] at heq
          split at heq
          · cases heq; exact case_asym_true_right_factRel hknown
          · cases heq
    | some c0 =>
      obtain rfl := asBoolLit_eq hb0
      cases hb1 : asBoolLit i1 with
      | none =>
        cases c0
        · simp only [hb0, hb1] at heq
          split at heq
          · cases heq; exact case_asym_false_left_factRel hknown
          · cases heq
        · simp only [hb0, hb1] at heq
          split at heq
          · cases heq; exact case_asym_true_left_factRel hknown
          · cases heq
      | some c1 =>
        obtain rfl := asBoolLit_eq hb1
        simp only [hb0, hb1] at heq
        split at heq
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          cases heq; exact case_bool_table_id_factRel hknown
        · split at heq
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            cases heq; exact case_bool_table_inv_factRel hknown
          · rename_i h1 h2
            have hcc : c1 = c0 := by cases c0 <;> cases c1 <;> simp_all
            subst hcc; cases heq
            exact case_bool_table_const_factRel base Γ inner altF altT _ hknown
  · cases heq

theorem branchFactsCaseRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel (GenSafe base) PF Γ e (branchFactsCaseRewrite base Γ e) := by
  unfold branchFactsCaseRewrite
  split
  · exact case_litBool_factRel _ _ _
  · exact case_litInt_factRel _ _
  · rename_i inner i0 i1 altF altT
    cases hrew : rewriteCaseOfCaseBool base Γ inner i0 i1 altF altT with
    | none => simp only [Option.getD_none]; exact FactRel.refl _ _ _ _
    | some out =>
      simp only [Option.getD_some]
      exact rewriteCaseOfCaseBool_factRel base Γ inner i0 i1 altF altT out hrew
  · exact FactRel.refl _ _ _ _

theorem branchFactsRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel (GenSafe base) PF Γ e (branchFactsRewrite base Γ e) := by
  unfold branchFactsRewrite
  simp only []
  refine (branchFactsCaseRewrite_factRel base Γ e).trans ?_
    (fun env hG hf => branchFactsCaseRewrite_fresh base Γ hG hf)
  generalize branchFactsCaseRewrite base Γ e = r
  split
  · rename_i b left right
    cases hfold : foldIntBinOp Γ b left right with
    | none => simp only [Option.getD_none]; exact FactRel.refl _ _ _ _
    | some res => simp only [Option.getD_some]; exact foldIntBinOp_factRel hfold
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      split
      · rename_i bodies hb
        exact force_case_fieldless_factRel hcond.1 hb
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact app_case_var_fieldless_factRel hcond.1.1.1
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Freshness and refinement of `branchFactsWalk` -/

omit sv in
theorem branchFactsBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (branchFactsWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (branchFactsWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (branchFactsBindings base Γ bindings).1
          (branchFactsWalk base (branchFactsBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [branchFactsBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [branchFactsBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    have ih := branchFactsBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb'))
      ((x, branchFactsWalk base Γ r) :: Γ.filter (fun entry => !(entry.1 == x))) (x :: env)
      (allG_cons (.inl (hx _ (.head _))) hG) hfrest
    rw [freshIn_let_cons, freshIn_let_single]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩, ih⟩

omit sv in
theorem branchFactsList_fresh (base : Nat) (Γ : List (VarId × Expr)) (env : List VarId) :
    ∀ (ls : List Expr),
      (∀ a ∈ ls, freshIn env a = true → freshIn env (branchFactsWalk base Γ a) = true) →
      freshInList env ls = true → freshInList env (branchFactsList base Γ ls) = true
  | [], _, _ => by simp [branchFactsList, freshInList]
  | a :: as, ha, hf => by
    rw [branchFactsList.eq_2]
    simp only [freshInList, Bool.and_eq_true] at hf ⊢
    exact ⟨ha a (.head _) hf.1,
      branchFactsList_fresh base Γ env as (fun c hc => ha c (.tail _ hc)) hf.2⟩

omit sv in
theorem branchFactsIntAlts_fresh (base : Nat) (Γ : List (VarId × Expr)) (x : VarId)
    (env : List VarId) :
    ∀ (idx : Nat) (ls : List Expr),
      (∀ a ∈ ls, ∀ Γ' : List (VarId × Expr),
        freshIn env a = true → freshIn env (branchFactsWalk base Γ' a) = true) →
      freshInList env ls = true → freshInList env (branchFactsIntAlts base Γ x idx ls) = true
  | _, [], _, _ => by simp [branchFactsIntAlts, freshInList]
  | idx, a :: as, ha, hf => by
    rw [branchFactsIntAlts.eq_2]
    simp only [freshInList, Bool.and_eq_true] at hf ⊢
    exact ⟨ha a (.head _) _ hf.1,
      branchFactsIntAlts_fresh base Γ x env (idx + 1) as (fun c hc => ha c (.tail _ hc)) hf.2⟩

theorem branchFactsWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (branchFactsWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [branchFactsWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := branchFactsBindings_fresh base body
      (fun Γ' env' hG' hf' => branchFactsWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => branchFactsWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [branchFactsWalk.eq_2]
    simp only [maxUidExpr] at hmax
    have hwb : walkBinder base x = true := by
      cases hx : x.origin <;> simp [walkBinder, hx] <;> omega
    rw [if_pos hwb]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, branchFactsWalk_fresh base b _ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [branchFactsWalk.eq_3]
    simp only [maxUidExpr] at hmax
    have hwb : walkBinder base x = true := by
      cases hx : x.origin <;> simp [walkBinder, hx] <;> omega
    rw [if_pos hwb]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, branchFactsWalk_fresh base b _ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [branchFactsWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply branchFactsRewrite_fresh base Γ hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨branchFactsWalk_fresh base f Γ env hG (by omega) hf.1,
      branchFactsWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [branchFactsWalk.eq_5]
    simp only [maxUidExpr] at hmax
    apply branchFactsRewrite_fresh base Γ hG
    simp only [freshIn] at hf ⊢
    exact branchFactsWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [branchFactsWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact branchFactsWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [branchFactsWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact branchFactsWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    simp only [maxUidExpr] at hmax
    by_cases hv2 : ∃ x wf wt, scrut = .Var x ∧ alts = [wf, wt]
    · obtain ⟨x, wf, wt, rfl, rfl⟩ := hv2
      rw [branchFactsWalk.eq_8]
      simp only [maxUidExprList] at hmax
      simp only [freshIn, freshInList, Bool.and_eq_true] at hf
      obtain ⟨_, hfwf, hfwt, _⟩ := hf
      split
      · split
        · exact branchFactsWalk_fresh base wf Γ env hG (by omega) hfwf
        · split
          · exact branchFactsWalk_fresh base wt Γ env hG (by omega) hfwt
          · simp [freshIn]
      · rename_i val _
        cases val
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact branchFactsWalk_fresh base wf Γ env hG (by omega) hfwf
        · simp only [↓reduceIte]
          exact branchFactsWalk_fresh base wt Γ env hG (by omega) hfwt
      · split
        · apply branchFactsRewrite_fresh base Γ hG
          simp only [freshIn, Bool.and_eq_true]
          refine ⟨by simp, branchFactsIntAlts_fresh base Γ x env 0 [wf, wt] ?_
            (by simp [freshInList, hfwf, hfwt])⟩
          intro a ha Γ' hfa
          rcases List.mem_cons.mp ha with rfl | ha
          · exact branchFactsWalk_fresh base a Γ' env hG (by omega) hfa
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact branchFactsWalk_fresh base a Γ' env hG (by omega) hfa
            · cases ha
        · split
          · apply branchFactsRewrite_fresh base Γ hG
            simp only [freshIn, freshInList, Bool.and_eq_true]
            exact ⟨by simp,
              branchFactsWalk_fresh base wf _ env hG (by omega) hfwf,
              branchFactsWalk_fresh base wt _ env hG (by omega) hfwt, trivial⟩
          · apply branchFactsRewrite_fresh base Γ hG
            simp only [freshIn, Bool.and_eq_true]
            refine ⟨by simp, branchFactsList_fresh base Γ env [wf, wt] ?_
              (by simp [freshInList, hfwf, hfwt])⟩
            intro a ha hfa
            rcases List.mem_cons.mp ha with rfl | ha
            · exact branchFactsWalk_fresh base a Γ env hG (by omega) hfa
            · rcases List.mem_cons.mp ha with rfl | ha
              · exact branchFactsWalk_fresh base a Γ env hG (by omega) hfa
              · cases ha
    · by_cases hv : ∃ x, scrut = .Var x
      · obtain ⟨x, rfl⟩ := hv
        rw [branchFactsWalk.eq_9 _ _ _ _ (fun wf wt h => hv2 ⟨x, wf, wt, rfl, h⟩)]
        simp only [freshIn, Bool.and_eq_true] at hf
        split
        · split
          · split
            · rename_i alt hget
              have hmem := List.mem_of_getElem? hget
              have := maxUidExpr_le_maxUidExprList_of_mem hmem
              exact branchFactsWalk_fresh base alt Γ env hG (by omega)
                (freshInList_iff.mp hf.2 alt hmem)
            · simp [freshIn]
          · simp [freshIn]
        · split
          · apply branchFactsRewrite_fresh base Γ hG
            simp only [freshIn, Bool.and_eq_true]
            refine ⟨hf.1, branchFactsIntAlts_fresh base Γ x env 0 alts ?_ hf.2⟩
            intro a ha Γ' hfa
            have := maxUidExpr_le_maxUidExprList_of_mem ha
            exact branchFactsWalk_fresh base a Γ' env hG (by omega) hfa
          · apply branchFactsRewrite_fresh base Γ hG
            simp only [freshIn, Bool.and_eq_true]
            refine ⟨hf.1, branchFactsList_fresh base Γ env alts ?_ hf.2⟩
            intro a ha hfa
            have := maxUidExpr_le_maxUidExprList_of_mem ha
            exact branchFactsWalk_fresh base a Γ env hG (by omega) hfa
      · by_cases h2 : ∃ neq eq, alts = [neq, eq]
        · obtain ⟨neq, eq, rfl⟩ := h2
          rw [branchFactsWalk.eq_10 _ _ _ _ _ (fun x h => hv ⟨x, h⟩)]
          simp only [maxUidExprList] at hmax
          simp only [freshIn, freshInList, Bool.and_eq_true] at hf
          obtain ⟨hfs, hfneq, hfeq, _⟩ := hf
          split
          · split
            · apply branchFactsRewrite_fresh base Γ hG
              simp only [freshIn, freshInList, Bool.and_eq_true]
              exact ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hfs,
                branchFactsWalk_fresh base neq Γ env hG (by omega) hfneq,
                branchFactsWalk_fresh base eq _ env hG (by omega) hfeq, trivial⟩
            · apply branchFactsRewrite_fresh base Γ hG
              simp only [freshIn, freshInList, Bool.and_eq_true]
              exact ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hfs,
                branchFactsWalk_fresh base neq Γ env hG (by omega) hfneq,
                branchFactsWalk_fresh base eq Γ env hG (by omega) hfeq, trivial⟩
          · apply branchFactsRewrite_fresh base Γ hG
            simp only [freshIn, freshInList, Bool.and_eq_true]
            exact ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hfs,
              branchFactsWalk_fresh base neq Γ env hG (by omega) hfneq,
              branchFactsWalk_fresh base eq Γ env hG (by omega) hfeq, trivial⟩
        · rw [branchFactsWalk.eq_11 _ _ _ _
            (fun binder wf wt h1 _ => hv ⟨binder, h1⟩)
            (fun binder h1 => hv ⟨binder, h1⟩)
            (fun neq eq h1 => h2 ⟨neq, eq, h1⟩)]
          simp only [freshIn, Bool.and_eq_true] at hf
          apply branchFactsRewrite_fresh base Γ hG
          simp only [freshIn, Bool.and_eq_true]
          refine ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hf.1,
            branchFactsList_fresh base Γ env alts ?_ hf.2⟩
          intro a ha hfa
          have := maxUidExpr_le_maxUidExprList_of_mem ha
          exact branchFactsWalk_fresh base a Γ env hG (by omega) hfa
  | .Var _, Γ, env, _, _, hf => by rw [branchFactsWalk.eq_12]; exact hf
  | .Lit _, Γ, env, _, _, hf => by rw [branchFactsWalk.eq_13]; exact hf
  | .Builtin _, Γ, env, _, _, hf => by rw [branchFactsWalk.eq_14]; exact hf
  | .Error, Γ, env, _, _, hf => by rw [branchFactsWalk.eq_15]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize, exprSizeList]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (simp only [exprSize]; have := exprSize_pos scrut; omega)
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem branchFactsBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (GenSafe base) PF Γ body (branchFactsWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (branchFactsWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (branchFactsWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (branchFactsWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (branchFactsBindings base Γ bindings).1
            (branchFactsWalk base (branchFactsBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [branchFactsBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [branchFactsBindings.eq_2]
    simp only []
    intro env t hG hd hfresh hk hsc hlow
    rw [freshIn_let_cons, freshIn_let_single] at hfresh
    simp only [Bool.and_eq_true] at hfresh
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hfresh
    have hfilt : Γ.filter (fun entry => !(entry.1 == x)) = Γ := filter_keysBound_eq hk hxe
    have ih := branchFactsBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, branchFactsWalk base Γ r) :: Γ)
    have hkeep := (FactRel.let_single (er := er) (branchFactsWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
    have hres := hkeep.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    rw [hfilt]
    exact hres env t hG hd (by rw [freshIn_let_cons, freshIn_let_single]; simp [hfr, hxe, hfrest]) hk hsc hlow

theorem branchFactsList_factRel (base : Nat) (Γ : List (VarId × Expr)) :
    ∀ (ls : List Expr),
      (∀ c ∈ ls, FactRel (GenSafe base) PF Γ c (branchFactsWalk base Γ c)) →
      ListRel (FactRel (GenSafe base) PF Γ) ls (branchFactsList base Γ ls)
  | [], _ => by rw [branchFactsList.eq_1]; trivial
  | a :: as, h => by
    rw [branchFactsList.eq_2]
    exact ⟨h a (.head _), branchFactsList_factRel base Γ as (fun c hc => h c (.tail _ hc))⟩

theorem branchFactsIntAlts_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : VarId) :
    ∀ (idx : Nat) (ls : List Expr),
      (∀ c ∈ ls, ∀ Γ' : List (VarId × Expr), FactRel (GenSafe base) PF Γ' c (branchFactsWalk base Γ' c)) →
      IntAltsFactRel (GenSafe base) Γ x idx ls (branchFactsIntAlts base Γ x idx ls)
  | _, [], _ => by rw [branchFactsIntAlts.eq_1]; trivial
  | idx, a :: as, h => by
    rw [branchFactsIntAlts.eq_2]
    exact ⟨h a (.head _) _, branchFactsIntAlts_factRel base Γ x (idx + 1) as (fun c hc => h c (.tail _ hc))⟩

theorem branchFactsWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (branchFactsWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [branchFactsWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := branchFactsBindings_factRel base body
      (fun Γ' => branchFactsWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => branchFactsWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => branchFactsWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => branchFactsWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [branchFactsWalk.eq_2]
    simp only [maxUidExpr] at hmax
    have hwb : walkBinder base x = true := by
      cases hx : x.origin <;> simp [walkBinder, hx] <;> omega
    rw [if_pos hwb]
    intro env t hG hd hfresh hk hsc hlow
    simp only [freshIn, Bool.and_eq_true] at hfresh
    have hfilt : Γ.filter (fun entry => !(entry.1 == x)) = Γ := filter_keysBound_eq hk hfresh.1
    rw [hfilt]
    exact (branchFactsWalk_factRel base b Γ (by omega)).lam (.inl (by omega)) env t hG hd
      (by simp [freshIn, hfresh.1, hfresh.2]) hk hsc hlow
  | .Fix f b, Γ, hmax => by
    rw [branchFactsWalk.eq_3]
    simp only [maxUidExpr] at hmax
    have hwb : walkBinder base f = true := by
      cases hf : f.origin <;> simp [walkBinder, hf] <;> omega
    rw [if_pos hwb]
    cases b with
    | Lam x inner =>
      simp only []
      rw [branchFactsWalk.eq_2]
      simp only [maxUidExpr] at hmax
      have hwbx : walkBinder base x = true := by
        cases hx : x.origin <;> simp [walkBinder, hx] <;> omega
      rw [if_pos hwbx]
      intro env t hG hd hfresh hk hsc hlow
      simp only [freshIn, Bool.and_eq_true] at hfresh
      have hfilt1 : Γ.filter (fun entry => !(entry.1 == f)) = Γ := filter_keysBound_eq hk hfresh.1
      have hfx : (envLookupT env x).isNone = true := isNone_of_cons_isNone hfresh.2.1
      have hfilt2 : (Γ.filter (fun entry => !(entry.1 == f))).filter (fun entry => !(entry.1 == x)) = Γ := by
        rw [hfilt1]
        exact filter_keysBound_eq hk hfx
      rw [hfilt2]
      exact (branchFactsWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp)) env t hG hd
        (by simp [freshIn, hfresh.1, hfresh.2.1, hfresh.2.2]) hk hsc hlow
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [branchFactsWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((branchFactsWalk_factRel base f Γ (by omega)).app
      (branchFactsWalk_factRel base a Γ (by omega))).trans (branchFactsRewrite_factRel base Γ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨branchFactsWalk_fresh base f Γ env hG (by omega) hf.1,
      branchFactsWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [branchFactsWalk.eq_5]
    simp only [maxUidExpr] at hmax
    refine (branchFactsWalk_factRel base b Γ (by omega)).force.trans (branchFactsRewrite_factRel base Γ _) ?_
    intro env hG hf
    simp only [freshIn] at hf ⊢
    exact branchFactsWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, hmax => by
    rw [branchFactsWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (branchFactsWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [branchFactsWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc => branchFactsWalk_factRel base c Γ
      (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    simp only [maxUidExpr] at hmax
    by_cases hv2 : ∃ x wf wt, scrut = .Var x ∧ alts = [wf, wt]
    · obtain ⟨x, wf, wt, rfl, rfl⟩ := hv2
      rw [branchFactsWalk.eq_8]
      simp only [maxUidExprList] at hmax
      have ihwf := fun Γ' => branchFactsWalk_factRel base wf Γ' (by omega)
      have ihwt := fun Γ' => branchFactsWalk_factRel base wt Γ' (by omega)
      have freshwf : ∀ env, (∀ y ∈ env, GenSafe base y) → freshIn env (.Case (.Var x) [wf, wt]) = true →
          freshIn env wf = true := by
        intro env _ hf; simp only [freshIn, freshInList, Bool.and_eq_true] at hf; exact hf.2.1
      have freshwt : ∀ env, (∀ y ∈ env, GenSafe base y) → freshIn env (.Case (.Var x) [wf, wt]) = true →
          freshIn env wt = true := by
        intro env _ hf; simp only [freshIn, freshInList, Bool.and_eq_true] at hf; exact hf.2.2.1
      split
      · rename_i k hres
        have hlit := case_var_int_literal_factRel (G := GenSafe base) (alts := [wf, wt]) hres
        rw [two_alts_int_eq] at hlit
        split
        · rename_i h0
          have hk0 : k = 0 := by simpa using h0
          subst hk0; simp only [beq_self_eq_true, ↓reduceIte] at hlit
          exact hlit.trans (ihwf Γ) freshwf
        · split
          · rename_i h1
            have hk1 : k = 1 := by simpa using h1
            subst hk1
            have h10 : ((1 : Int) == 0) = false := by decide
            simp only [h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hlit
            exact hlit.trans (ihwt Γ) freshwt
          · rename_i h0 h1
            simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hlit
            exact hlit
      · rename_i value hres
        have hl := case_var_literal_factRel (G := GenSafe base) (first := wf) (second := wt) hres
        cases value
        · simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
          exact hl.trans (ihwf Γ) freshwf
        · simp only [↓reduceIte] at hl ⊢
          exact hl.trans (ihwt Γ) freshwt
      · split
        · rename_i hki
          have halts := branchFactsIntAlts_factRel base Γ x 0 [wf, wt]
            (fun c hc Γ' => by
              rcases List.mem_cons.mp hc with rfl | hc
              · exact ihwf Γ'
              · rcases List.mem_cons.mp hc with rfl | hc
                · exact ihwt Γ'
                · cases hc)
          refine (case_var_int_alts_factRel hki halts).trans (branchFactsRewrite_factRel base Γ _) ?_
          intro env hG hf
          simp only [freshIn, freshInList, Bool.and_eq_true] at hf
          simp only [branchFactsIntAlts, freshIn, freshInList, Bool.and_eq_true]
          exact ⟨hf.1,
            branchFactsWalk_fresh base wf _ env hG (by omega) hf.2.1,
            branchFactsWalk_fresh base wt _ env hG (by omega) hf.2.2.1, trivial⟩
        · split
          · rename_i hkb
            refine (case_var_factRel hkb (ihwf _) (ihwt _)).trans (branchFactsRewrite_factRel base Γ _) ?_
            intro env hG hf
            simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
            exact ⟨hf.1,
              branchFactsWalk_fresh base wf _ env hG (by omega) hf.2.1,
              branchFactsWalk_fresh base wt _ env hG (by omega) hf.2.2.1, trivial⟩
          · have halts := branchFactsList_factRel base Γ [wf, wt] (fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc
              · exact ihwf Γ
              · rcases List.mem_cons.mp hc with rfl | hc
                · exact ihwt Γ
                · cases hc)
            refine (FactRel.case (FactRel.refl _ _ _ _) halts).trans (branchFactsRewrite_factRel base Γ _) ?_
            intro env hG hf
            simp only [freshIn, freshInList, Bool.and_eq_true] at hf
            simp only [branchFactsList, freshIn, freshInList, Bool.and_eq_true]
            exact ⟨hf.1,
              branchFactsWalk_fresh base wf _ env hG (by omega) hf.2.1,
              branchFactsWalk_fresh base wt _ env hG (by omega) hf.2.2.1, trivial⟩
    · by_cases hv : ∃ x, scrut = .Var x
      · obtain ⟨x, rfl⟩ := hv
        rw [branchFactsWalk.eq_9 _ _ _ _ (fun wf wt h => hv2 ⟨x, wf, wt, rfl, h⟩)]
        split
        · rename_i k hres
          have hlit := case_var_int_literal_factRel (G := GenSafe base) (alts := alts) hres
          split
          · rename_i hk0
            simp only [hk0, ↓reduceIte] at hlit
            split
            · rename_i alt hget
              simp only [hget, Option.getD_some] at hlit
              have hmem := List.mem_of_getElem? hget
              have := maxUidExpr_le_maxUidExprList_of_mem hmem
              refine hlit.trans (branchFactsWalk_factRel base alt Γ (by omega)) ?_
              intro env _ hf
              simp only [freshIn, Bool.and_eq_true] at hf
              exact freshInList_iff.mp hf.2 alt hmem
            · rename_i hget
              simpa only [hget, Option.getD_none] using hlit
          · rename_i hk0
            simpa only [hk0, ↓reduceIte] using hlit
        · split
          · rename_i hki
            have halts := branchFactsIntAlts_factRel base Γ x 0 alts
              (fun c hc Γ' => branchFactsWalk_factRel base c Γ'
                (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
            refine (case_var_int_alts_factRel hki halts).trans (branchFactsRewrite_factRel base Γ _) ?_
            intro env hG hf
            simp only [freshIn, Bool.and_eq_true] at hf ⊢
            refine ⟨hf.1, branchFactsIntAlts_fresh base Γ x env 0 alts ?_ hf.2⟩
            intro a ha Γ' hfa
            have := maxUidExpr_le_maxUidExprList_of_mem ha
            exact branchFactsWalk_fresh base a Γ' env hG (by omega) hfa
          · have halts := branchFactsList_factRel base Γ alts
              (fun c hc => branchFactsWalk_factRel base c Γ
                (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
            refine (FactRel.case (FactRel.refl _ _ _ _) halts).trans (branchFactsRewrite_factRel base Γ _) ?_
            intro env hG hf
            simp only [freshIn, Bool.and_eq_true] at hf ⊢
            refine ⟨hf.1, branchFactsList_fresh base Γ env alts ?_ hf.2⟩
            intro a ha hfa
            have := maxUidExpr_le_maxUidExprList_of_mem ha
            exact branchFactsWalk_fresh base a Γ env hG (by omega) hfa
      · by_cases h2 : ∃ neq eq, alts = [neq, eq]
        · obtain ⟨neq, eq, rfl⟩ := h2
          rw [branchFactsWalk.eq_10 _ _ _ _ _ (fun x h => hv ⟨x, h⟩)]
          simp only [maxUidExprList] at hmax
          have ihs := branchFactsWalk_factRel base scrut Γ (by omega)
          have ihneq := branchFactsWalk_factRel base neq Γ (by omega)
          have iheq := fun Γ' => branchFactsWalk_factRel base eq Γ' (by omega)
          split
          · rename_i x k hmatch
            split
            · rename_i hki
              have hstep1 := case_eq_int_factRel hmatch hki ihneq (iheq _)
              have hstep2 := FactRel.case ihs
                (listRel_refl_list (FactRel.refl (GenSafe base) PF Γ)
                  [branchFactsWalk base Γ neq, branchFactsWalk base ((x, intLit k) :: Γ) eq])
              have h12 : FactRel (GenSafe base) PF Γ (.Case scrut [neq, eq])
                  (.Case (branchFactsWalk base Γ scrut)
                    [branchFactsWalk base Γ neq, branchFactsWalk base ((x, intLit k) :: Γ) eq]) := by
                refine hstep1.trans hstep2 ?_
                intro env hG hf
                simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
                exact ⟨hf.1,
                  branchFactsWalk_fresh base neq Γ env hG (by omega) hf.2.1,
                  branchFactsWalk_fresh base eq _ env hG (by omega) hf.2.2.1, trivial⟩
              refine h12.trans (branchFactsRewrite_factRel base Γ _) ?_
              intro env hG hf
              simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
              exact ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hf.1,
                branchFactsWalk_fresh base neq Γ env hG (by omega) hf.2.1,
                branchFactsWalk_fresh base eq _ env hG (by omega) hf.2.2.1, trivial⟩
            · refine (FactRel.case ihs (listRel_two ihneq (iheq Γ))).trans
                (branchFactsRewrite_factRel base Γ _) ?_
              intro env hG hf
              simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
              exact ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hf.1,
                branchFactsWalk_fresh base neq Γ env hG (by omega) hf.2.1,
                branchFactsWalk_fresh base eq Γ env hG (by omega) hf.2.2.1, trivial⟩
          · refine (FactRel.case ihs (listRel_two ihneq (iheq Γ))).trans
              (branchFactsRewrite_factRel base Γ _) ?_
            intro env hG hf
            simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
            exact ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hf.1,
              branchFactsWalk_fresh base neq Γ env hG (by omega) hf.2.1,
              branchFactsWalk_fresh base eq Γ env hG (by omega) hf.2.2.1, trivial⟩
        · rw [branchFactsWalk.eq_11 _ _ _ _
            (fun binder wf wt h1 _ => hv ⟨binder, h1⟩)
            (fun binder h1 => hv ⟨binder, h1⟩)
            (fun neq eq h1 => h2 ⟨neq, eq, h1⟩)]
          have halts := branchFactsList_factRel base Γ alts
            (fun c hc => branchFactsWalk_factRel base c Γ
              (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
          refine (FactRel.case (branchFactsWalk_factRel base scrut Γ (by omega)) halts).trans
            (branchFactsRewrite_factRel base Γ _) ?_
          intro env hG hf
          simp only [freshIn, Bool.and_eq_true] at hf ⊢
          refine ⟨branchFactsWalk_fresh base scrut Γ env hG (by omega) hf.1,
            branchFactsList_fresh base Γ env alts ?_ hf.2⟩
          intro a ha hfa
          have := maxUidExpr_le_maxUidExprList_of_mem ha
          exact branchFactsWalk_fresh base a Γ env hG (by omega) hfa
  | .Var _, Γ, _ => by rw [branchFactsWalk.eq_12]; exact FactRel.refl _ _ _ _
  | .Lit _, Γ, _ => by rw [branchFactsWalk.eq_13]; exact FactRel.refl _ _ _ _
  | .Builtin _, Γ, _ => by rw [branchFactsWalk.eq_14]; exact FactRel.refl _ _ _ _
  | .Error, Γ, _ => by rw [branchFactsWalk.eq_15]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize, exprSizeList]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (simp only [exprSize]; have := exprSize_pos scrut; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- Extended Boolean simplification, asymmetric case-of-case, branch fact
    propagation, and fieldless `Force`/`App` distribution over `Case`
    refines its input under every semantics variant. -/
theorem branchFacts_refines (e : Expr) : MIRCtxRefines e (branchFacts e) := by
  unfold branchFacts
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (branchFactsWalk_factRel _ _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
