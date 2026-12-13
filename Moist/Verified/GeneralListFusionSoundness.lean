import Moist.MIR.Optimize.Advanced.GeneralListFusion
import Moist.Verified.ShapesSoundness.Destructors
import Moist.Verified.GuardsSoundness.UnitSwap
import Moist.Verified.GuardsSoundness.Units

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Non-Adjacent & Swapped List Destructor Fusion (`generalListFusion`)

Proves `generalListFusion_refines : MIRCtxRefines e (generalListFusion e)` for
every `SemVariant` (`C` and `E`):

1. `swapped_fusion_factRel`: fuses `let t = tailList l; let h = headList l; B`
   into `case l [λh t. B', error]` via `blockSwap 1 1` (`swapRename`).
2. `commute_b2_middle_aux` & `commute_b2_middle_factRel`: commutes the second
   destructor `b2` backwards across intervening bindings using `unit_swap` on
   `bindUnit`.
3. `general_fusion_factRel` & `generalListWalk_factRel`: combines commutation
   and fusion for arbitrary `head`/`tail` order and intervening bindings.
4. `generalListFusion_refines`: lifts through `uniqueOptimizationBinders_refines`
   and `mirCtxRefines_of_factRel`.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.Guards
open Moist.Verified.FloatOut (swapRename lowerTotalExpr_swap)

/-! ## Helper lemmas for `BEq`, `freshIn`, and `blockSwap` -/

omit sv in
theorem varId_bne_to_beq_false {a b : VarId} (h : (a != b) = true) : (a == b) = false := by
  simp only [bne, Bool.not_eq_true'] at h
  exact h

omit sv in
theorem envDistinct_drop_prefix : ∀ (pre env₀ : List VarId),
    EnvDistinct (pre ++ env₀) → EnvDistinct env₀
  | [], _, h => h
  | _ :: pre, env₀, h => envDistinct_drop_prefix pre env₀ h.2

omit sv in
theorem extendAll_append_single (ρ : CekEnv) (v : CekValue) :
    ∀ (fs : List CekValue), extendAll ρ (fs ++ [v]) = (extendAll ρ fs).extend v
  | [] => rfl
  | f :: fs => extendAll_append_single (ρ.extend f) v fs

omit sv in
theorem valueListWellFormed_append_single {v : CekValue} (hv : ValueWellFormed v) :
    ∀ {fs : List CekValue}, ValueListWellFormed fs → ValueListWellFormed (fs ++ [v])
  | [], .nil => .cons hv .nil
  | _ :: _, .cons hf hfs => .cons hf (valueListWellFormed_append_single hv hfs)

omit sv in
theorem blockSwap_one_one : blockSwap 1 1 = swapRename := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => simp [blockSwap, swapRename]

omit sv in
theorem lowerTotalExpr_prepend_unused_rev : ∀ (pre env : List VarId) (e : Expr) {t : Term},
    (∀ v ∈ pre, (freeVars e).contains v = false) →
    lowerTotalExpr (pre ++ env) e = some t →
    ∃ t₀, lowerTotalExpr env e = some t₀ ∧ t = shiftN pre.length t₀
  | [], env, e, t, _, hlow => ⟨t, by simpa using hlow, rfl⟩
  | v :: pre, env, e, t, hfree, hlow => by
    rw [List.cons_append, MIR.lowerTotalExpr_prepend_unused (pre ++ env) v e (hfree v (.head _))] at hlow
    cases hmid : lowerTotalExpr (pre ++ env) e with
    | none => rw [hmid] at hlow; simp at hlow
    | some tm =>
      rw [hmid] at hlow
      simp only [Option.map_some, Option.some.injEq] at hlow
      obtain ⟨t₀, ht₀, htm⟩ :=
        lowerTotalExpr_prepend_unused_rev pre env e (fun u hu => hfree u (.tail _ hu)) hmid
      refine ⟨t₀, ht₀, ?_⟩
      have hshift : ∀ n (s : Term),
          renameTerm (shiftRename 1) (shiftN n s) = shiftN (n + 1) s := by
        intro n s
        induction n generalizing s with
        | zero => rfl
        | succ n ih =>
          change renameTerm (shiftRename 1) (shiftN n (renameTerm (shiftRename 1) s)) =
            shiftN n (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) s))
          exact ih _
      rw [← hlow, htm, List.length_cons, hshift]

omit sv in
theorem envLookupT_cons_none_of {x y : VarId} {env : List VarId}
    (h : (envLookupT (x :: env) y).isNone = true) :
    (x == y) = false ∧ (envLookupT env y).isNone = true := by
  rw [envLookupT_cons] at h
  split at h
  · simp at h
  · rename_i hne
    refine ⟨by simpa using hne, ?_⟩
    cases hl : envLookupT env y <;> simp_all

omit sv in
theorem envLookupT_append_none_left {pre env : List VarId} {x : VarId}
    (h : (envLookupT (pre ++ env) x).isNone = true) :
    (envLookupT pre x).isNone = true ∧ (envLookupT env x).isNone = true := by
  rw [envLookupT_append] at h
  cases hp : envLookupT pre x with
  | some _ => rw [hp] at h; simp at h
  | none =>
    rw [hp] at h
    refine ⟨rfl, ?_⟩
    cases he : envLookupT env x <;> simp_all

omit sv in
theorem envLookupT_append_swap_none {pre env : List VarId} {x v : VarId}
    (h1 : (envLookupT (pre ++ env) x).isNone = true) (hvx : (v == x) = false) :
    (envLookupT (pre ++ v :: env) x).isNone = true := by
  obtain ⟨hp, he⟩ := envLookupT_append_none_left h1
  rw [envLookupT_append]
  cases hpre : envLookupT pre x with
  | some _ => rw [hpre] at hp; simp at hp
  | none =>
    rw [envLookupT_cons, hvx]
    simp only [Bool.false_eq_true, if_false]
    cases henv : envLookupT env x with
    | some _ => rw [henv] at he; simp at he
    | none => rfl

omit sv in
mutual
  theorem freshIn_insert_of_binderFree (v : VarId) :
      ∀ (e : Expr) (pre avoid : List VarId),
        freshIn (pre ++ avoid) e = true → binderFree v e = true →
        freshIn (pre ++ v :: avoid) e = true
    | .Var _, _, _, _, _ => by simp [freshIn]
    | .Lit _, _, _, _, _ => by simp [freshIn]
    | .Builtin _, _, _, _, _ => by simp [freshIn]
    | .Error, _, _, _, _ => by simp [freshIn]
    | .Lam x body, pre, avoid, hf, hbf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      unfold binderFree at hbf
      simp only [Bool.and_eq_true] at hbf
      have hne : (v == x) = false := by
        cases hvx : (v == x)
        · rfl
        · have h1 := varId_beq_symm hvx
          have h2 : (x != v) = false := by simp [bne, h1]
          rw [h2] at hbf; cases hbf.1
      refine ⟨envLookupT_append_swap_none hf.1 hne, ?_⟩
      exact freshIn_insert_of_binderFree v body (x :: pre) avoid hf.2 hbf.2
    | .Fix x body, pre, avoid, hf, hbf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      unfold binderFree at hbf
      simp only [Bool.and_eq_true] at hbf
      have hne : (v == x) = false := by
        cases hvx : (v == x)
        · rfl
        · have h1 := varId_beq_symm hvx
          have h2 : (x != v) = false := by simp [bne, h1]
          rw [h2] at hbf; cases hbf.1
      refine ⟨envLookupT_append_swap_none hf.1 hne, ?_⟩
      exact freshIn_insert_of_binderFree v body (x :: pre) avoid hf.2 hbf.2
    | .App f a, pre, avoid, hf, hbf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      unfold binderFree at hbf
      simp only [Bool.and_eq_true] at hbf
      exact ⟨freshIn_insert_of_binderFree v f pre avoid hf.1 hbf.1,
        freshIn_insert_of_binderFree v a pre avoid hf.2 hbf.2⟩
    | .Force e, pre, avoid, hf, hbf => by
      simp only [freshIn] at hf ⊢
      unfold binderFree at hbf
      exact freshIn_insert_of_binderFree v e pre avoid hf hbf
    | .Delay e, pre, avoid, hf, hbf => by
      simp only [freshIn] at hf ⊢
      unfold binderFree at hbf
      exact freshIn_insert_of_binderFree v e pre avoid hf hbf
    | .Constr _ es, pre, avoid, hf, hbf => by
      simp only [freshIn] at hf ⊢
      unfold binderFree at hbf
      exact freshInList_insert_of_binderFree v es pre avoid hf hbf
    | .Case s alts, pre, avoid, hf, hbf => by
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      unfold binderFree at hbf
      simp only [Bool.and_eq_true] at hbf
      exact ⟨freshIn_insert_of_binderFree v s pre avoid hf.1 hbf.1,
        freshInList_insert_of_binderFree v alts pre avoid hf.2 hbf.2⟩
    | .Let bs body, pre, avoid, hf, hbf => by
      simp only [freshIn] at hf ⊢
      unfold binderFree at hbf
      simp only [Bool.and_eq_true] at hbf
      exact freshInLet_insert_of_binderFree v bs body pre avoid hf hbf.1 hbf.2
  termination_by e => sizeOf e

  theorem freshInList_insert_of_binderFree (v : VarId) :
      ∀ (es : List Expr) (pre avoid : List VarId),
        freshInList (pre ++ avoid) es = true → binderFreeList v es = true →
        freshInList (pre ++ v :: avoid) es = true
    | [], _, _, _, _ => by simp [freshInList]
    | e :: es, pre, avoid, hf, hbf => by
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      unfold binderFreeList at hbf
      simp only [Bool.and_eq_true] at hbf
      exact ⟨freshIn_insert_of_binderFree v e pre avoid hf.1 hbf.1,
        freshInList_insert_of_binderFree v es pre avoid hf.2 hbf.2⟩
  termination_by es => sizeOf es

  theorem freshInLet_insert_of_binderFree (v : VarId) :
      ∀ (bs : List (VarId × Expr × Bool)) (body : Expr) (pre avoid : List VarId),
        freshInLet (pre ++ avoid) bs body = true → binderFreeBinds v bs = true →
        binderFree v body = true →
        freshInLet (pre ++ v :: avoid) bs body = true
    | [], body, pre, avoid, hf, _, hbb => by
      simp only [freshInLet] at hf ⊢
      exact freshIn_insert_of_binderFree v body pre avoid hf hbb
    | (x, rhs, _) :: rest, body, pre, avoid, hf, hbf, hbb => by
      simp only [freshInLet, Bool.and_eq_true] at hf ⊢
      unfold binderFreeBinds at hbf
      simp only [Bool.and_eq_true] at hbf
      have hne : (v == x) = false := by
        cases hvx : (v == x)
        · rfl
        · have h1 := varId_beq_symm hvx
          have h2 : (x != v) = false := by simp [bne, h1]
          rw [h2] at hbf; cases hbf.1.1
      refine ⟨⟨freshIn_insert_of_binderFree v rhs pre avoid hf.1.1 hbf.1.2,
        envLookupT_append_swap_none hf.1.2 hne⟩, ?_⟩
      exact freshInLet_insert_of_binderFree v rest body (x :: pre) avoid hf.2 hbf.2 hbb
  termination_by bs body => sizeOf bs + sizeOf body
end

theorem freshIn_drop_head (v : VarId) (e : Expr) (avoid : List VarId)
    (h : freshIn (v :: avoid) e = true) : freshIn avoid e = true := by
  refine freshIn_avoids e h ?_
  intro y hy
  left
  rw [envLookupT_cons]
  split
  · simp
  · simpa using hy

theorem freshIn_drop_prefix : ∀ (pre avoid : List VarId) (e : Expr),
    freshIn (pre ++ avoid) e = true → freshIn avoid e = true
  | [], _, _, h => h
  | x :: pre, avoid, e, h =>
    freshIn_drop_prefix pre avoid e (freshIn_drop_head x e (pre ++ avoid) h)

omit sv in
theorem envLookupT_isSome_of_mem_or {xs ys : List VarId} {y : VarId} :
    (envLookupT (xs ++ ys) y).isSome = true ↔
      (envLookupT xs y).isSome = true ∨ (envLookupT ys y).isSome = true := by
  rw [envLookupT_append]
  cases envLookupT xs y <;> cases envLookupT ys y <;> simp

theorem freshIn_reordered_let_aux {b2 : VarId} {r2 : Expr} {er2 : Bool}
    {tailRest : List (VarId × Expr × Bool)} {inner : Expr} :
    ∀ (middle : List (VarId × Expr × Bool)) (acc base : List VarId),
      freshInLet (acc ++ base) (middle ++ (b2, r2, er2) :: tailRest) inner = true →
      (∀ m ∈ middle, (m.1 == b2) = false ∧ binderFree b2 m.2.1 = true) →
      freshIn base r2 = true ∧
      (envLookupT base b2).isNone = true ∧
      freshInLet (acc ++ b2 :: base) (middle ++ tailRest) inner = true
  | [], acc, base, h, _ => by
    simp only [List.nil_append, freshInLet, Bool.and_eq_true] at h ⊢
    refine ⟨freshIn_drop_prefix acc base r2 h.1.1, (envLookupT_append_none_left h.1.2).2, ?_⟩
    refine freshInLet_avoids tailRest inner h.2 ?_
    intro y hy
    left
    rw [envLookupT_cons]
    split
    · simp
    · rename_i hby
      simp only [Option.isSome_map]
      rw [envLookupT_isSome_of_mem_or]
      rw [envLookupT_isSome_of_mem_or] at hy
      rcases hy with ha | hy
      · exact .inl ha
      · rw [envLookupT_cons] at hy
        split at hy
        · rename_i hby'; simp [hby'] at hby
        · exact .inr (by simpa using hy)
  | (xm, rm, erm) :: middle', acc, base, h, hmid => by
    rw [List.cons_append, freshInLet] at h
    simp only [Bool.and_eq_true] at h
    have hxm_b2 : (xm == b2) = false := (hmid _ (.head _)).1
    have hbf_rm : binderFree b2 rm = true := (hmid _ (.head _)).2
    have hrec := freshIn_reordered_let_aux middle' (xm :: acc) base h.2 (fun m hm => hmid m (.tail _ hm))
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    rw [List.cons_append, freshInLet]
    simp only [Bool.and_eq_true]
    refine ⟨⟨freshIn_insert_of_binderFree b2 rm acc base h.1.1 hbf_rm, ?_⟩, hrec.2.2⟩
    have hbe : (b2 == xm) = false := by
      cases hbx : (b2 == xm)
      · rfl
      · exact absurd (varId_beq_symm hbx) (by simp [hxm_b2])
    exact envLookupT_append_swap_none h.1.2 hbe

omit sv in
theorem isListDestructor_spec {Γ : List (VarId × Expr)} {rhs : Expr} {isHead : Bool} {l : VarId}
    (h : isListDestructor Γ rhs = some (isHead, l)) :
    resolveHead 64 Γ rhs = .App (.Force (.Builtin (if isHead then .HeadList else .TailList))) (.Var l) := by
  unfold isListDestructor at h
  split at h
  · cases h; simp [*]
  · cases h; simp [*]
  · cases h

/-! ## Swapped adjacent list destructor fusion (`tail; head`) -/

theorem swapped_fusion_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {h t : VarId}
    {hr tr B B' : Expr} {he te : Bool} {l l' : VarId} (hGh : G h) (hGt : G t)
    (hhead : resolveHead 64 Γ hr = .App (.Force (.Builtin .HeadList)) (.Var l))
    (htail : resolveHead 64 Γ tr = .App (.Force (.Builtin .TailList)) (.Var l'))
    (hl : (l == l') = true) (hknown : knownList 64 Γ (.Var l) = true)
    (hth : (t == h) = false) (hfr : (freeVars hr).contains t = false)
    (hfr_tr : (freeVars tr).contains h = false)
    (hB : FactRel G Produces ((t, tr) :: (h, hr) :: Γ) B B') :
    FactRel G Produces Γ (.Let [(t, tr, te)] (.Let [(h, hr, he)] B))
      (.Case (.Var l) [.Lam h (.Lam t B'), .Error]) := by
  intro env t₀ hG hd hfresh hk hs hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hftr, ht⟩, hfrest⟩ := hfresh
  rw [freshIn_let_single] at hfrest
  simp only [Bool.and_eq_true] at hfrest
  obtain ⟨⟨hfhr_t, hh⟩, hfB⟩ := hfrest
  obtain ⟨ttr, tX, httr, htX, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨thr_t, tB, hthr_t, htB, rfl⟩ := lowerTotalExpr_let_single_some htX
  have hlb := resolveHead_app_var_bound 64 Γ tr htail hs hd (by simp [httr])
  obtain ⟨il', hil'⟩ : ∃ il', envLookupT env l' = some il' := Option.isSome_iff_exists.mp hlb
  have hil : envLookupT env l = some il' := by rw [envLookupT_congr hl]; exact hil'
  have hnt := find?_none_of_unbound hk ht
  have hd₁ := hd.cons ht
  have hk₁ := hk.cons t
  have hnh := find?_none_of_unbound hk₁ hh
  have hh_env : (envLookupT env h).isNone = true := (envLookupT_cons_none_of hh).2
  have hnh_env : Γ.find? (fun entry => entry.1 == h) = none := find?_none_of_unbound hk hh_env
  rw [MIR.lowerTotalExpr_prepend_unused env t hr hfr] at hthr_t
  cases hthr : lowerTotalExpr env hr with
  | none => rw [hthr] at hthr_t; simp at hthr_t
  | some thr =>
    rw [hthr] at hthr_t
    simp only [Option.map_some, Option.some.injEq] at hthr_t
    have hht : (h == t) = false := by
      cases hc : (h == t)
      · rfl
      · exact absurd (varId_beq_symm hc) (by simp [hth])
    have hd₂' : EnvDistinct (t :: h :: env) := by
      refine ⟨?_, hd.cons hh_env⟩
      rw [envLookupT_cons, hht]
      simp only [Bool.false_eq_true, if_false]
      cases hl : envLookupT env t with
      | none => rfl
      | some _ => rw [hl] at ht; simp at ht
    have hk₂ : KeysBound ((t, tr) :: (h, hr) :: Γ) (t :: h :: env) := by
      intro entry hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hmem
      · simp [envLookupT_cons, varId_beq_self]
      · rw [envLookupT_cons]; split
        · rfl
        · simp [envLookupT_cons, varId_beq_self]
      · exact (hk.cons h).cons t entry hmem
    have hs₂ : FactsScoped ((t, tr) :: (h, hr) :: Γ) (t :: h :: env) := by
      have hs_h : FactsScoped ((h, hr) :: Γ) (h :: env) := hs.push (by simp [hthr])
      exact hs_h.push (by
        rw [MIR.lowerTotalExpr_prepend_unused env h tr hfr_tr]
        simp [httr])
    have hfB' : freshIn (t :: h :: env) B = true := by
      refine freshIn_avoids B hfB ?_
      intro y hy
      left
      by_cases hhy : (h == y) = true
      · rw [envLookupT_cons, hhy]; simp
      · have hhy' : (h == y) = false := by simpa using hhy
        by_cases hty : (t == y) = true
        · rw [envLookupT_cons, hhy', envLookupT_cons, hty]; simp
        · have hty' : (t == y) = false := by simpa using hty
          rw [envLookupT_cons, hhy', envLookupT_cons, hty']
          rw [envLookupT_cons, hty', envLookupT_cons, hhy'] at hy
          simpa using hy
    have htB_swap : lowerTotalExpr (t :: h :: env) B = some (renameTerm swapRename tB) := by
      rw [lowerTotalExpr_swap hht env B, htB]; rfl
    obtain ⟨tB', htB', hrB⟩ :=
      hB (t :: h :: env) (renameTerm swapRename tB) (allG_cons hGt (allG_cons hGh hG))
        hd₂' hfB' hk₂ hs₂ htB_swap
    refine ⟨_, lowerTotalExpr_fused hil htB', ?_⟩
    intro ρ π henv hlen hπ hF
    have hil_lt := envLookupT_bound env l il' hil
    obtain ⟨vl, hvl, hvlwf⟩ := envWellFormed_lookup env.length henv (n := il' + 1) (by omega) (by omega)
    have hlist : ListValue vl :=
      knownList_sound produces_hP 64 Γ (.Var l) hknown hF hd
        (by rw [lowerTotalExpr_var, hil]; rfl) (halts_var_of_lookup hvl)
    obtain ⟨hiffT, herrT⟩ := resolveHead_unary 64 Γ tr htail rfl hF hd httr hil' hvl
    obtain ⟨hiffH, _⟩ := resolveHead_unary 64 Γ hr hhead rfl hF hd hthr hil hvl
    have nonempty : ∀ hv tv : CekValue,
        (∃ ty c cs, vl = .VCon (.ConstList ty (c :: cs)) ∧ hv = .VCon c ∧
          tv = .VCon (.ConstList ty cs)) →
        ObsRefines (.compute π ρ (.Apply (.Lam 0 (.Apply (.Lam 0 tB) thr_t)) ttr))
          (.compute π ρ (.Case (.Var (il' + 1)) [.Lam 0 (.Lam 0 tB'), .Error])) := by
      intro hv tv hshape
      have htail_eval : evalBuiltin .TailList [vl] = some tv := by
        obtain ⟨ty, c, cs, rfl, rfl, rfl⟩ := hshape; rfl
      have hhead_eval : evalBuiltin .HeadList [vl] = some hv := by
        obtain ⟨ty, c, cs, rfl, rfl, rfl⟩ := hshape; rfl
      have httr_halts : Halts ρ ttr tv := (hiffT tv).mpr htail_eval
      have hthr_halts : Halts ρ thr hv := (hiffH hv).mpr hhead_eval
      have htvwf := halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt httr) httr_halts
      have hhvwf := halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt hthr) hthr_halts
      have hF₁_t : FactsHold Produces Γ (t :: env) (ρ.extend tv) := FactsHold.extend tv hF hnt
      have hl_t : envLookupT (t :: env) l = some (il' + 1) := by
        rw [envLookupT_cons]
        have htl : (t == l) = false := by
          cases hc : (t == l)
          · rfl
          · rw [envLookupT_congr hc] at ht; simp [hil] at ht
        simp [htl, hil]
      have hthr_t' : lowerTotalExpr (t :: env) hr = some thr_t := by
        rw [MIR.lowerTotalExpr_prepend_unused env t hr hfr, hthr]; simp [hthr_t]
      obtain ⟨hiffH_t, _⟩ := resolveHead_unary 64 Γ hr hhead rfl hF₁_t hd₁ hthr_t' hl_t (by simpa using hvl)
      have hthr_t_halts : Halts (ρ.extend tv) thr_t hv := (hiffH_t hv).mpr hhead_eval
      have hF₁ : FactsHold Produces ((h, hr) :: Γ) (h :: env) (ρ.extend hv) :=
        hF.push ⟨thr, hthr, hthr_halts⟩
      have htr_h : lowerTotalExpr (h :: env) tr = some (renameTerm (shiftRename 1) ttr) := by
        rw [MIR.lowerTotalExpr_prepend_unused env h tr hfr_tr, httr]; rfl
      have hl'_h : envLookupT (h :: env) l' = some (il' + 1) := by
        rw [envLookupT_cons]
        have hhl' : (h == l') = false := by
          cases hc : (h == l')
          · rfl
          · rw [envLookupT_congr hc] at hh_env; simp [hil'] at hh_env
        simp [hhl', hil']
      have hF_h : FactsHold Produces Γ (h :: env) (ρ.extend hv) := FactsHold.extend hv hF hnh_env
      obtain ⟨hiffT_h, _⟩ :=
        resolveHead_unary 64 Γ tr htail rfl hF_h (hd.cons hh_env) htr_h hl'_h (by simpa using hvl)
      have htr_h_halts : Halts (ρ.extend hv) (renameTerm (shiftRename 1) ttr) tv :=
        (hiffT_h tv).mpr htail_eval
      have hF₂ : FactsHold Produces ((t, tr) :: (h, hr) :: Γ) (t :: h :: env) ((ρ.extend hv).extend tv) :=
        hF₁.push ⟨_, htr_h, htr_h_halts⟩
      have hswap : ObsRefines (.compute π ((ρ.extend tv).extend hv) tB)
          (.compute π ((ρ.extend hv).extend tv) (renameTerm swapRename tB)) := by
        rw [← blockSwap_one_one]
        have hbis := shiftBisimEnv_blockSwap henv hlen (.cons htvwf .nil) (.cons hhvwf .nil)
        have hcB : closedAt (env.length + 1 + 1) tB = true := by
          simpa using MIR.lowerTotalExpr_closedAt htB
        exact (obsRefines_of_shiftBisim (.compute (is0preserving_blockSwap 1 1) hbis hcB
          (shiftBisimStack_refl hπ))).1
      have henv_h := envWellFormed_extend env.length henv hlen hhvwf
      have hlen_h : env.length + 1 ≤ (ρ.extend hv).length := by
        simp [CekEnv.extend, CekEnv.length]; omega
      have henv_th := envWellFormed_extend (env.length + 1) henv_h hlen_h htvwf
      have hlen_th : (t :: h :: env).length ≤ ((ρ.extend hv).extend tv).length := by
        simp [CekEnv.extend, CekEnv.length]; omega
      have hbody := hrB ((ρ.extend hv).extend tv) π henv_th hlen_th hπ hF₂
      refine obsRefines_of_reaches (reaches_trans (let_steps httr_halts) (let_steps hthr_t_halts))
        (fused_case_steps hvl hv tv hshape) ?_
      exact obsRefines_trans hswap hbody
    have empty : (∃ ty, vl = .VCon (.ConstList ty [])) →
        ObsRefines (.compute π ρ (.Apply (.Lam 0 (.Apply (.Lam 0 tB) thr_t)) ttr))
          (.compute π ρ (.Case (.Var (il' + 1)) [.Lam 0 (.Lam 0 tB'), .Error])) := by
      intro hshape
      have hnone : evalBuiltin .TailList [vl] = none := by
        obtain ⟨ty, rfl⟩ := hshape; rfl
      exact obsRefines_of_errors (let_errors (herrT hnone)) (fused_case_errors hvl hshape)
    cases vl with
    | VCon c =>
      cases c with
      | ConstList ty xs =>
        cases xs with
        | nil => exact empty ⟨ty, rfl⟩
        | cons c cs => exact nonempty _ _ ⟨ty, c, cs, rfl, rfl, rfl⟩
      | _ => exact absurd hlist id
    | _ => exact absurd hlist id

/-! ## Commuting the second destructor backwards across intervening bindings -/

theorem commute_b2_middle_aux
    {Γ : List (VarId × Expr)} {b2 l' : VarId} {r2 : Expr} {er2 : Bool}
    {b : BuiltinFun} (hb : b = .HeadList ∨ b = .TailList)
    (hr2_res : resolveHead 64 Γ r2 = .App (.Force (.Builtin b)) (.Var l'))
    (hknown : knownList 64 Γ (.Var l') = true) :
    ∀ (middle tailRest : List (VarId × Expr × Bool)) (inner : Expr)
      (pre env₀ : List VarId) (tr2_0 : Term),
      EnvDistinct (pre ++ env₀) →
      KeysBound Γ env₀ →
      FactsScoped Γ env₀ →
      lowerTotalExpr env₀ r2 = some tr2_0 →
      (∀ v ∈ pre, (freeVars r2).contains v = false) →
      (∀ m ∈ middle, (m.1 == b2) = false ∧ (freeVars m.2.1).contains b2 = false ∧
        (freeVars r2).contains m.1 = false) →
      freshIn (pre ++ env₀) (.Let (middle ++ (b2, r2, er2) :: tailRest) inner) = true →
      ∀ t_src, lowerTotalExpr (pre ++ env₀) (.Let (middle ++ (b2, r2, er2) :: tailRest) inner) = some t_src →
      ∃ t_tgt,
        lowerTotalExpr (pre ++ env₀) (.Let [(b2, r2, er2)] (.Let (middle ++ tailRest) inner)) = some t_tgt ∧
        FactRefines (pre ++ env₀).length
          (fun ρ => ∃ ρ₀ fs, FactsHold Produces Γ env₀ ρ₀ ∧
            EnvWellFormed env₀.length ρ₀ ∧ env₀.length ≤ ρ₀.length ∧
            ValueListWellFormed fs ∧ fs.length = pre.length ∧ ρ = extendAll ρ₀ fs)
          t_src t_tgt
  | [], tailRest, inner, pre, env₀, tr2_0, _, _, _, _, _, _, hfresh, t_src, hlow => by
    simp only [List.nil_append] at hlow ⊢
    rw [lowerTotalExpr_let_cons] at hlow
    exact ⟨t_src, hlow, FactRefines.refl _ _ _⟩
  | (xm, rm, erm) :: middle', tailRest, inner, pre, env₀, tr2_0,
      hd, hk, hs, htr2_0, hpre_free, hmid, hfresh, t_src, hlow => by
    rw [List.cons_append, freshIn_let_cons, freshIn_let_single] at hfresh
    simp only [Bool.and_eq_true] at hfresh
    obtain ⟨⟨hfrm, hxm⟩, hfrest⟩ := hfresh
    rw [List.cons_append, lowerTotalExpr_let_cons] at hlow
    obtain ⟨trm, t_rest, htrm, ht_rest, rfl⟩ := lowerTotalExpr_let_single_some hlow
    have hxm_b2 : (xm == b2) = false := (hmid _ (.head _)).1
    have hrm_b2 : (freeVars rm).contains b2 = false := (hmid _ (.head _)).2.1
    have hr2_xm : (freeVars r2).contains xm = false := (hmid _ (.head _)).2.2
    have hpre_free' : ∀ v ∈ (xm :: pre), (freeVars r2).contains v = false := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hr2_xm
      · exact hpre_free v hv
    have hd' : EnvDistinct ((xm :: pre) ++ env₀) := by
      rw [List.cons_append]; exact hd.cons hxm
    obtain ⟨t_mid_tgt, ht_mid_tgt, hr_mid⟩ :=
      commute_b2_middle_aux hb hr2_res hknown middle' tailRest inner (xm :: pre) env₀ tr2_0
        hd' hk hs htr2_0 hpre_free' (fun m hm => hmid m (.tail _ hm)) hfrest t_rest ht_rest
    rw [List.cons_append] at ht_mid_tgt hr_mid
    obtain ⟨tr2_xm, t_inner_xm, htr2_xm, ht_inner_xm, rfl⟩ :=
      lowerTotalExpr_let_single_some ht_mid_tgt
    have htr2_pre : lowerTotalExpr (pre ++ env₀) r2 = some (shiftN pre.length tr2_0) := by
      have := lower_prepend_all pre.reverse env₀ r2 (fun v hv => hpre_free v (List.mem_reverse.mp hv))
      simpa [htr2_0] using this
    have htr2_xm_eq : tr2_xm = shiftN 1 (shiftN pre.length tr2_0) := by
      rw [MIR.lowerTotalExpr_prepend_unused (pre ++ env₀) xm r2 hr2_xm, htr2_pre] at htr2_xm
      cases htr2_xm; rfl
    have htrm_b2 : lowerTotalExpr (b2 :: (pre ++ env₀)) rm = some (shiftN 1 trm) := by
      rw [MIR.lowerTotalExpr_prepend_unused (pre ++ env₀) b2 rm hrm_b2, htrm]; rfl
    have ht_inner_swapped :
        lowerTotalExpr (xm :: b2 :: (pre ++ env₀)) (.Let (middle' ++ tailRest) inner) =
          some (renameTerm (blockSwap 1 1) t_inner_xm) := by
      have hb2_xm : (b2 == xm) = false := by
        cases hc : (b2 == xm)
        · rfl
        · exact absurd (varId_beq_symm hc) (by simp [hxm_b2])
      rw [blockSwap_one_one, lowerTotalExpr_swap hb2_xm (pre ++ env₀), ht_inner_xm]; rfl
    have ht_tgt :
        lowerTotalExpr (pre ++ env₀)
          (.Let [(b2, r2, er2)] (.Let ((xm, rm, erm) :: middle' ++ tailRest) inner)) =
          some (.Apply (.Lam 0 (.Apply (.Lam 0 (renameTerm (blockSwap 1 1) t_inner_xm))
            (shiftN 1 trm))) (shiftN pre.length tr2_0)) := by
      rw [lowerTotalExpr_let_single, htr2_pre, List.cons_append,
        lowerTotalExpr_let_cons (b2 :: (pre ++ env₀)) (xm, rm, erm),
        lowerTotalExpr_let_single, htrm_b2, ht_inner_swapped]
      rfl
    refine ⟨_, ht_tgt, ?_⟩
    let F_pre : CekEnv → Prop := fun ρ =>
      ∃ ρ₀ fs, FactsHold Produces Γ env₀ ρ₀ ∧ EnvWellFormed env₀.length ρ₀ ∧
        env₀.length ≤ ρ₀.length ∧ ValueListWellFormed fs ∧ fs.length = pre.length ∧
        ρ = extendAll ρ₀ fs
    have hstep1 :
        FactRefines (pre ++ env₀).length F_pre
          (.Apply (.Lam 0 t_rest) trm)
          (.Apply (.Lam 0 (.Apply (.Lam 0 t_inner_xm) tr2_xm)) trm) := by
      intro ρ π henv hlen hπ ⟨ρ₀, fs, hF₀, henv₀, hlen₀, hfs, hflen, hρ⟩
      apply obsRefines_of_steps 3 3
      apply obsRefines_of_continuation
      intro v hv
      apply obsRefines_of_step
      have hvwf := halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt htrm) hv
      have henv1 := envWellFormed_extend (pre ++ env₀).length henv hlen hvwf
      have hlen1 : (xm :: pre ++ env₀).length ≤ (ρ.extend v).length := by
        simp [CekEnv.extend, CekEnv.length] at hlen ⊢; omega
      exact hr_mid (ρ.extend v) π henv1 hlen1 hπ
        ⟨ρ₀, fs ++ [v], hF₀, henv₀, hlen₀, valueListWellFormed_append_single hvwf hfs,
          by simp [hflen], by subst hρ; exact (extendAll_append_single ρ₀ v fs).symm⟩
    have hd₀ : EnvDistinct env₀ := envDistinct_drop_prefix pre env₀ hd
    have htr2_0_dec : ∀ ρ₀, FactsHold Produces Γ env₀ ρ₀ →
        EnvWellFormed env₀.length ρ₀ → env₀.length ≤ ρ₀.length →
        Errs ρ₀ tr2_0 ∨ ∃ w, Halts ρ₀ tr2_0 w := by
      intro ρ₀ hF₀ henv₀ hlen₀
      have hl' := resolveHead_app_var_bound 64 Γ r2 hr2_res hs hd₀ (by simp [htr2_0])
      obtain ⟨il, hil⟩ : ∃ il, envLookupT env₀ l' = some il := Option.isSome_iff_exists.mp hl'
      have hil_lt := envLookupT_bound env₀ l' il hil
      obtain ⟨vl, hvl, _⟩ := envWellFormed_lookup env₀.length henv₀ (n := il + 1) (by omega) (by omega)
      have hfb : forcedBuiltin (.Force (.Builtin b)) = some (b, .one .argV) := by
        rcases hb with rfl | rfl <;> rfl
      obtain ⟨hiff, herr⟩ :=
        resolveHead_unary 64 Γ r2 hr2_res hfb hF₀ hd₀ htr2_0 hil hvl
      cases hev : evalBuiltin b [vl] with
      | none => exact .inl (herr hev)
      | some w => exact .inr ⟨w, (hiff w).mpr hev⟩
    have htr2_pre_dec : ∀ ρ, F_pre ρ →
        EnvWellFormed (pre ++ env₀).length ρ → (pre ++ env₀).length ≤ ρ.length →
        Errs ρ (shiftN pre.length tr2_0) ∨ ∃ w, Halts ρ (shiftN pre.length tr2_0) w := by
      intro ρ ⟨ρ₀, fs, hF₀, henv₀, hlen₀, hfs, hflen, hρ⟩ _ _
      subst hρ
      have hshift := obsEq_shiftN fs henv₀ hlen₀ hfs .nil (MIR.lowerTotalExpr_closedAt htr2_0)
      rw [hflen] at hshift
      rcases htr2_0_dec ρ₀ hF₀ henv₀ hlen₀ with herr | ⟨w, hw⟩
      · exact .inl (hshift.1.error herr)
      · obtain ⟨w', hw'⟩ := hshift.1.halt ⟨w, hw⟩
        exact .inr ⟨w', hw'⟩
    have hc_trm : closedAt (pre ++ env₀).length trm = true := MIR.lowerTotalExpr_closedAt htrm
    have hc_tr2 : closedAt (pre ++ env₀).length (shiftN pre.length tr2_0) = true := by
      rw [List.length_append, Nat.add_comm]
      exact closedAt_shiftN pre.length (MIR.lowerTotalExpr_closedAt htr2_0)
    have hc_inner : closedAt ((pre ++ env₀).length + bindUnit.arity + bindUnit.arity) t_inner_xm = true := by
      have hc := MIR.lowerTotalExpr_closedAt ht_inner_xm
      simp only [List.length_cons, List.length_append, bindUnit] at hc ⊢
      exact hc
    have hswap := unit_swap bindUnit bindUnit hc_trm hc_tr2 hc_inner
      (F := F_pre) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) htr2_pre_dec
    simp only [bindUnit] at hswap
    rw [← htr2_xm_eq] at hswap
    exact hstep1.trans hswap

theorem commute_b2_middle_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b1 b2 l' : VarId} {r1 r2 : Expr} {er1 er2 : Bool}
    {middle tailRest : List (VarId × Expr × Bool)} {inner : Expr}
    {b : BuiltinFun} (hb : b = .HeadList ∨ b = .TailList)
    (hr2_res : resolveHead 64 Γ r2 = .App (.Force (.Builtin b)) (.Var l'))
    (hknown : knownList 64 Γ (.Var l') = true)
    (hfr2_b1 : (freeVars r2).contains b1 = false)
    (hmid : ∀ m ∈ middle, (m.1 == b2) = false ∧ (freeVars m.2.1).contains b2 = false ∧
      (freeVars r2).contains m.1 = false) :
    FactRel G Produces Γ
      (.Let ((b1, r1, er1) :: middle ++ (b2, r2, er2) :: tailRest) inner)
      (.Let [(b1, r1, er1)] (.Let [(b2, r2, er2)] (.Let (middle ++ tailRest) inner))) := by
  intro env₀ t hG hd hfresh hk hs hlow
  rw [List.cons_append] at hfresh hlow
  rw [freshIn_let_cons, freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr1, hb1⟩, hfrest⟩ := hfresh
  rw [lowerTotalExpr_let_cons] at hlow
  obtain ⟨tr1, t_rest, htr1, ht_rest, rfl⟩ := lowerTotalExpr_let_single_some hlow
  have htr2_0 : ∃ tr2_0, lowerTotalExpr env₀ r2 = some tr2_0 := by
    have hlow_r2 : ∀ (bs : List (VarId × Expr × Bool)) (pre : List VarId) (t' : Term),
        lowerTotalExpr (pre ++ env₀) (.Let (bs ++ (b2, r2, er2) :: tailRest) inner) = some t' →
        (∀ m ∈ bs, (freeVars r2).contains m.1 = false) →
        (∀ v ∈ pre, (freeVars r2).contains v = false) →
        ∃ tr2_0, lowerTotalExpr env₀ r2 = some tr2_0 := by
      intro bs
      induction bs with
      | nil =>
        intro pre t' ht' _ hpre
        rw [List.nil_append, lowerTotalExpr_let_cons] at ht'
        obtain ⟨tr2_pre, _, htr2_pre, _, _⟩ := lowerTotalExpr_let_single_some ht'
        obtain ⟨tr2_0, ht₀, _⟩ := lowerTotalExpr_prepend_unused_rev pre env₀ r2 hpre htr2_pre
        exact ⟨tr2_0, ht₀⟩
      | cons m ms ih =>
        intro pre t' ht' hm hpre
        rw [List.cons_append, lowerTotalExpr_let_cons] at ht'
        obtain ⟨_, t_next, _, ht_next, _⟩ := lowerTotalExpr_let_single_some ht'
        refine ih (m.1 :: pre) t_next (by simpa [List.cons_append] using ht_next)
          (fun m' hm' => hm m' (.tail _ hm')) ?_
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hm m (.head _)
        · exact hpre v hv
    exact hlow_r2 middle [b1] t_rest (by simpa using ht_rest)
      (fun m hm => (hmid m hm).2.2) (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact hfr2_b1
        · cases hmem)
  obtain ⟨tr2_0, htr2_0⟩ := htr2_0
  obtain ⟨t_tgt_rest, ht_tgt_rest, hr_rest⟩ :=
    commute_b2_middle_aux hb hr2_res hknown middle tailRest inner [b1] env₀ tr2_0
      (hd.cons hb1) hk hs htr2_0
      (fun v hv => by rcases List.mem_cons.mp hv with rfl | h; exact hfr2_b1; cases h)
      hmid hfrest t_rest ht_rest
  simp only [List.singleton_append] at ht_tgt_rest hr_rest
  refine ⟨.Apply (.Lam 0 t_tgt_rest) tr1, by rw [lowerTotalExpr_let_single, htr1, ht_tgt_rest]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  apply obsRefines_of_steps 3 3
  apply obsRefines_of_continuation
  intro v hv
  apply obsRefines_of_step
  have hvwf := halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt htr1) hv
  have henv1 := envWellFormed_extend env₀.length henv hlen hvwf
  have hlen1 : ([b1] ++ env₀).length ≤ (ρ.extend v).length := by
    simp [CekEnv.extend, CekEnv.length]; omega
  exact hr_rest (ρ.extend v) π henv1 hlen1 hπ
    ⟨ρ, [v], hF, henv, hlen, .cons hvwf .nil, rfl, rfl⟩

omit sv in
theorem knownList_var_congr (n : Nat) (Γ : List (VarId × Expr)) {l l' : VarId}
    (h : (l == l') = true) : knownList n Γ (.Var l) = knownList n Γ (.Var l') := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [knownList]
    have hfind : Γ.find? (fun entry => entry.1 == l) = Γ.find? (fun entry => entry.1 == l') := by
      congr 1; funext entry
      have h1 := (VarId.beq_true_iff l l').mp h
      show (entry.1.origin == l.origin && entry.1.uid == l.uid) =
        (entry.1.origin == l'.origin && entry.1.uid == l'.uid)
      rw [h1.1, h1.2]
    rw [hfind]

/-! ## General fusion (`general_fusion_factRel`) -/

theorem general_fusion_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b1 b2 l l' : VarId} {r1 r2 B' : Expr} {er1 er2 : Bool}
    {middle tailRest : List (VarId × Expr × Bool)} {inner : Expr}
    (isHead1 : Bool) (hGb1 : G b1) (hGb2 : G b2)
    (hr1_res : isListDestructor Γ r1 = some (isHead1, l))
    (hr2_res : isListDestructor Γ r2 = some (!isHead1, l'))
    (hl : (l == l') = true) (hknown : knownList 64 Γ (.Var l) = true)
    (hb12 : (b1 == b2) = false)
    (hfr2_b1 : (freeVars r2).contains b1 = false)
    (hfr1_b2 : (freeVars r1).contains b2 = false)
    (hmid : ∀ m ∈ middle,
      (m.1 == b2) = false ∧ (freeVars m.2.1).contains b2 = false ∧
      binderFree b2 m.2.1 = true ∧ (freeVars r2).contains m.1 = false)
    (hBody : FactRel G Produces
      (((if isHead1 then b2 else b1), (if isHead1 then r2 else r1)) ::
        ((if isHead1 then b1 else b2), (if isHead1 then r1 else r2)) :: Γ)
      (.Let (middle ++ tailRest) inner) B') :
    FactRel G Produces Γ
      (.Let ((b1, r1, er1) :: middle ++ (b2, r2, er2) :: tailRest) inner)
      (.Case (.Var l) [.Lam (if isHead1 then b1 else b2) (.Lam (if isHead1 then b2 else b1) B'), .Error]) := by
  have h1 := isListDestructor_spec hr1_res
  have h2 := isListDestructor_spec hr2_res
  have hknown' : knownList 64 Γ (.Var l') = true := by
    rw [← knownList_var_congr 64 Γ hl]; exact hknown
  have hb_op : (if !isHead1 then BuiltinFun.HeadList else BuiltinFun.TailList) = .HeadList ∨
      (if !isHead1 then BuiltinFun.HeadList else BuiltinFun.TailList) = .TailList := by
    cases isHead1 <;> simp
  have hcomm := commute_b2_middle_factRel (G := G) (r1 := r1) (er1 := er1) (er2 := er2)
    (tailRest := tailRest) (inner := inner) hb_op h2 hknown' hfr2_b1
    (fun m hm => ⟨(hmid m hm).1, (hmid m hm).2.1, (hmid m hm).2.2.2⟩)
  have hfuse : FactRel G Produces Γ
      (.Let [(b1, r1, er1)] (.Let [(b2, r2, er2)] (.Let (middle ++ tailRest) inner)))
      (.Case (.Var l) [.Lam (if isHead1 then b1 else b2) (.Lam (if isHead1 then b2 else b1) B'), .Error]) := by
    cases isHead1
    · -- `isHead1 = false`: `b1` is tail, `b2` is head
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 h2 hBody ⊢
      refine (swapped_fusion_factRel hGb2 hGb1 h2 h1 (varId_beq_symm hl) hknown'
        hb12 hfr2_b1 hfr1_b2 hBody).congr_right fun env => ?_
      simp only [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, envLookupT_congr hl]
    · -- `isHead1 = true`: `b1` is head, `b2` is tail
      simp only [↓reduceIte, Bool.not_true] at h1 h2 hBody ⊢
      exact fusion_factRel hGb1 hGb2 h1 h2 hl hknown hBody
  intro env t hG hd hfresh hk hs hlow
  obtain ⟨t_mid, ht_mid, hr₁⟩ := hcomm env t hG hd hfresh hk hs hlow
  have hfresh_mid : freshIn env (.Let [(b1, r1, er1)] (.Let [(b2, r2, er2)] (.Let (middle ++ tailRest) inner))) = true := by
    rw [List.cons_append, freshIn_let_cons, freshIn_let_single] at hfresh
    simp only [Bool.and_eq_true] at hfresh
    obtain ⟨⟨hfr1, hb1⟩, hfrest⟩ := hfresh
    have hre := freshIn_reordered_let_aux middle [] (b1 :: env) (by simpa [freshIn] using hfrest)
      (fun m hm => ⟨(hmid m hm).1, (hmid m hm).2.2.1⟩)
    rw [freshIn_let_single, freshIn_let_single]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hfr1, hb1⟩, ⟨hre.1, hre.2.1⟩, by simpa [freshIn] using hre.2.2⟩
  obtain ⟨t_tgt, ht_tgt, hr₂⟩ := hfuse env t_mid hG hd hfresh_mid hk hs ht_mid
  exact ⟨t_tgt, ht_tgt, hr₁.trans hr₂⟩

omit sv in
theorem flatten_cons2_lt {bs rest : List (VarId × Expr × Bool)} {body inner r1 : Expr}
    {b1 : VarId} {er1 : Bool} {b2 : VarId × Expr × Bool}
    (hf : flattenBindings bs body = ((b1, r1, er1) :: b2 :: rest, inner)) :
    exprSize r1 < exprSize (.Let bs body) ∧
      exprSize (.Let (b2 :: rest) inner) < exprSize (.Let bs body) := by
  have bound := exprSize_flattenBindings bs body
  rw [hf] at bound
  simp only [exprSize, exprSizeBinds] at bound ⊢
  have := exprSize_pos r1
  have := exprSize_pos b2.2.1
  omega

omit sv in
theorem flatten_find_lt {bs rest tailRest middle : List (VarId × Expr × Bool)}
    {body inner r1 r2' : Expr} {b1 listBinder b2' : VarId} {er1 er2' : Bool}
    {b2 : VarId × Expr × Bool} {wantHead : Bool} {envOrig : List (VarId × Expr)}
    (hf : flattenBindings bs body = ((b1, r1, er1) :: b2 :: rest, inner))
    (hfind : findFusionPartner wantHead listBinder b1 r1 envOrig [] (b2 :: rest) =
      some (middle, (b2', r2', er2'), tailRest)) :
    exprSize (.Let (middle ++ tailRest) inner) < exprSize (.Let bs body) := by
  have bound := exprSize_flattenBindings bs body
  rw [hf] at bound
  have hsz := exprSizeBinds_findFusionPartner hfind
  simp only [exprSize, exprSizeBinds] at bound hsz ⊢
  rw [exprSizeBinds_append]
  have := exprSize_pos r1
  have := exprSize_pos b2.2.1
  omega

theorem generalListWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) Produces Γ e (generalListWalk Γ e) := by
  match e with
  | .Let bs body =>
    rw [generalListWalk]
    split
    · rename_i b1 r1 er1 b2 rest inner hflat
      apply FactRel.of_flatten hflat
      have fallback : FactRel (fun _ => True) Produces Γ (.Let ((b1, r1, er1) :: b2 :: rest) inner)
          (.Let [(b1, generalListWalk Γ r1, er1)]
            (generalListWalk ((b1, r1) :: Γ) (.Let (b2 :: rest) inner))) :=
        (FactRel.let_single r1 trivial (.inl rfl) (generalListWalk_factRel r1 Γ)
          (generalListWalk_factRel (.Let (b2 :: rest) inner) ((b1, r1) :: Γ))
          (fun _ _ _ _ _ _ hp => hp)).congr_left
          (fun env => lowerTotalExpr_let_cons env _ _ _)
          (fun avoid => freshIn_let_cons avoid _ _ _)
      split
      · rename_i isHead1 listBinder hdest
        split
        · rename_i hknown_cond
          simp only [Bool.and_eq_true] at hknown_cond
          split
          · rename_i middle b2' r2' er2' tailRest hfind
            obtain ⟨pre, hmid_eq, hrest_eq, hdest2, hb12, hb2l, hfr2, hfr1, hmid_props⟩ :=
              findFusionPartner_spec hfind (fun _ hm => by cases hm)
            simp only [List.reverse_nil, List.nil_append] at hmid_eq
            subst hmid_eq
            obtain ⟨isHead2, other, hdest2_eq, rfl, hl_other⟩ := hdest2
            have ih := generalListWalk_factRel (.Let (middle ++ tailRest) inner)
              (((if isHead1 then b2' else b1), (if isHead1 then r2' else r1)) ::
                ((if isHead1 then b1 else b2'), (if isHead1 then r1 else r2')) :: Γ)
            have hfus := general_fusion_factRel (G := fun _ => True) (er1 := er1) (er2 := er2')
              isHead1 trivial trivial hdest hdest2_eq hl_other hknown_cond.1
              (varId_bne_to_beq_false hb12) (by simpa using hfr2) (by simpa using hfr1)
              (fun m hm => by
                have hp := hmid_props m hm
                exact ⟨varId_bne_to_beq_false hp.2.2.1, by simpa using hp.2.2.2.1,
                  hp.2.2.2.2.1, by simpa using hp.2.2.2.2.2⟩)
              ih
            rw [List.cons_append, ← hrest_eq] at hfus
            cases isHead1 <;> dsimp only <;> exact hfus
          · exact fallback
        · exact fallback
      · exact fallback
    · rename_i x r er inner hflat
      apply FactRel.of_flatten hflat
      exact FactRel.let_single r trivial (.inl rfl) (generalListWalk_factRel r Γ)
        (generalListWalk_factRel inner ((x, r) :: Γ)) (fun _ _ _ _ _ _ hp => hp)
    · rename_i inner hflat
      apply FactRel.of_flatten hflat
      exact (generalListWalk_factRel inner Γ).congr_left
        (fun env => lowerTotalExpr_let_nil env inner)
        (fun avoid => freshIn_let_nil avoid inner)
  | .Lam x b => rw [generalListWalk]; exact (generalListWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [generalListWalk]
    cases b with
    | Lam x inner =>
      have ih := generalListWalk_factRel (.Lam x inner) Γ
      rw [generalListWalk] at ih ⊢
      exact (generalListWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [generalListWalk]; exact (generalListWalk_factRel f Γ).app (generalListWalk_factRel a Γ)
  | .Force b => rw [generalListWalk]; exact (generalListWalk_factRel b Γ).force
  | .Delay b => rw [generalListWalk]; exact (generalListWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [generalListWalk]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => generalListWalk_factRel c Γ)
  | .Case scrutinee alternatives =>
    rw [generalListWalk]
    exact FactRel.case (generalListWalk_factRel scrutinee Γ)
      (listRel_attach_map alternatives _ fun c _ => generalListWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [generalListWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | exact flatten_find_lt (by assumption) (by assumption)
    | exact (flatten_cons2_lt (by assumption)).1
    | exact (flatten_cons2_lt (by assumption)).2
    | (exact (flatten_one_lt (by assumption)).1)
    | (exact (flatten_one_lt (by assumption)).2)
    | (exact flatten_nil_lt (by assumption))

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- Non-adjacent & swapped list destructor fusion refines its input. -/
theorem generalListFusion_refines (e : Expr) : MIRCtxRefines e (generalListFusion e) := by
  unfold generalListFusion
  simp only
  split
  · exact mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_of_factRel (by assumption) (fun _ _ => trivial) (fun _ _ => trivial)
        (generalListWalk_factRel _ []))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR

