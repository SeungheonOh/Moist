import Moist.MIR.Optimize.Advanced.RecursiveShapeCaseOfCase
import Moist.Verified.CaseOfCaseSoundness
import Moist.Verified.KnownListsSoundness.Rewrites
import Moist.Verified.KnownListsSoundness.FixApp

/-! # Soundness of Recursive Shape Case-of-Case (`W2-M38`)

Proves `Moist.Verified.RecursiveShapeCaseOfCase.simplifyRecursiveShapeCase_refines`:
`MIRCtxRefines e (simplifyRecursiveShapeCase e)` for every `SemVariant` (`.C` and `.E`),
with zero `sorry`, zero `partial def`, and zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.RecursiveShapeCaseOfCase
open Moist.MIR.Advanced (knownCtorArities simplifyRecursiveShapeCaseCore
  simplifyRecursiveShapeCase stripLams stripLams_size lambdas resolveHead
  resolveConstOuterAlt AltAction knownBoolean knownInteger knownList knownListValue
  listedParameters constructorPair
  resultParameters applicationSpine exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.Verified.KnownLists (ListFamily anyList mem_listedParameters param_lookup)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

section Soundness

variable [sv : Moist.CEK.SemVariant]

/-! ## Part 1: Pure arity-merging and budget/summary helpers -/

omit sv in
theorem dropEnvFact_mem {y : VarId} {Γ : List (VarId × Expr)} {entry : VarId × Expr}
    (h : entry ∈ dropEnvFact y Γ) : entry ∈ Γ :=
  (List.mem_filter.mp h).1

omit sv in
theorem dropEnvFacts_mem {ys : List VarId} {Γ : List (VarId × Expr)} {entry : VarId × Expr}
    (h : entry ∈ dropEnvFacts ys Γ) : entry ∈ Γ :=
  (List.mem_filter.mp h).1

omit sv in
theorem dropSummaryFacts_mem {ys : List VarId}
    {S : List (VarId × Nat × List Nat × List (Option Nat))}
    {entry : VarId × Nat × List Nat × List (Option Nat)}
    (h : entry ∈ dropSummaryFacts ys S) : entry ∈ S :=
  (List.mem_filter.mp h).1

omit sv in
theorem dropEnvFact_not_contains {y : VarId} {Γ : List (VarId × Expr)}
    {entry : VarId × Expr} (h : entry ∈ dropEnvFact y Γ) :
    (entry.1 == y) = false := by
  simpa using (List.mem_filter.mp h).2

omit sv in
theorem dropEnvFacts_not_contains {ys : List VarId} {Γ : List (VarId × Expr)}
    {entry : VarId × Expr} (h : entry ∈ dropEnvFacts ys Γ) :
    ys.contains entry.1 = false := by
  simpa using (List.mem_filter.mp h).2

omit sv in
theorem dropSummaryFacts_not_contains {ys : List VarId}
    {S : List (VarId × Nat × List Nat × List (Option Nat))}
    {entry : VarId × Nat × List Nat × List (Option Nat)}
    (h : entry ∈ dropSummaryFacts ys S) :
    ys.contains entry.1 = false := by
  simpa using (List.mem_filter.mp h).2

omit sv in
theorem dropListBinders_mem {ys L : List VarId} {b : VarId}
    (h : b ∈ dropListBinders ys L) : b ∈ L :=
  (List.mem_filter.mp h).1

omit sv in
theorem dropListBinders_not_contains {ys L : List VarId} {b : VarId}
    (h : b ∈ dropListBinders ys L) : ys.contains b = false := by
  simpa using (List.mem_filter.mp h).2

def CtorMatches (arities : List (Option Nat)) (v : CekValue) : Prop :=
  ∃ tag fields, v = .VConstr tag fields ∧ arities.getD tag none = some fields.length

omit sv in
theorem list_getD_none_eq_getElem? (l : List (Option Nat)) (i : Nat) (k : Nat) :
    l.getD i none = some k ↔ l[i]? = some (some k) := by
  rw [List.getD_eq_getElem?_getD]
  cases l[i]? with
  | none => simp
  | some opt => simp

omit sv in
theorem mergeArityOpt_left {a b r : Option Nat} {k : Nat}
    (h : mergeArityOpt a b = some r) (ha : a = some k) : r = some k := by
  subst ha
  cases b with
  | none => simp [mergeArityOpt] at h; exact h.symm
  | some k2 =>
    simp only [mergeArityOpt] at h
    split at h
    · cases h; rfl
    · cases h

omit sv in
theorem mergeArityOpt_right {a b r : Option Nat} {k : Nat}
    (h : mergeArityOpt a b = some r) (hb : b = some k) : r = some k := by
  subst hb
  cases a with
  | none => simp [mergeArityOpt] at h; exact h.symm
  | some k1 =>
    simp only [mergeArityOpt, beq_iff_eq] at h
    split at h
    · rename_i heq; cases h; simp [heq]
    · cases h

omit sv in
theorem mergeAritiesGo_left : ∀ (a b m : List (Option Nat)) (tag k : Nat),
    mergeAritiesGo a b = some m → a.getD tag none = some k → m.getD tag none = some k
  | [], _, _, _, _, _, ha => by simp at ha
  | a, [], m, tag, k, hm, ha => by
    cases a with
    | nil => simp at ha
    | cons _ _ => simp [mergeAritiesGo] at hm; subst hm; exact ha
  | x :: xs, y :: ys, m, tag, k, hm, ha => by
    simp only [mergeAritiesGo, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨z, hz, zs, hzs, hmeq⟩ := hm
    simp only [Option.some.injEq] at hmeq
    subst hmeq
    cases tag with
    | zero =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at ha ⊢
      exact mergeArityOpt_left hz ha
    | succ tag' =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at ha ⊢
      exact mergeAritiesGo_left xs ys zs tag' k hzs ha

omit sv in
theorem mergeAritiesGo_right : ∀ (a b m : List (Option Nat)) (tag k : Nat),
    mergeAritiesGo a b = some m → b.getD tag none = some k → m.getD tag none = some k
  | [], b, m, tag, k, hm, hb => by
    simp [mergeAritiesGo] at hm; subst hm; exact hb
  | _ :: _, [], _, _, _, _, hb => by simp at hb
  | x :: xs, y :: ys, m, tag, k, hm, hb => by
    simp only [mergeAritiesGo, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨z, hz, zs, hzs, hmeq⟩ := hm
    simp only [Option.some.injEq] at hmeq
    subst hmeq
    cases tag with
    | zero =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hb ⊢
      exact mergeArityOpt_right hz hb
    | succ tag' =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hb ⊢
      exact mergeAritiesGo_right xs ys zs tag' k hzs hb

omit sv in
theorem mergeArities_left {a b m : List (Option Nat)} {v : CekValue}
    (hm : mergeArities a b = some m) (ha : CtorMatches a v) : CtorMatches m v := by
  simp only [mergeArities, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
  obtain ⟨res, hres, hlen⟩ := hm
  split at hlen
  · cases hlen
    obtain ⟨tag, fields, rfl, htag⟩ := ha
    exact ⟨tag, fields, rfl, mergeAritiesGo_left a b m tag fields.length hres htag⟩
  · cases hlen

omit sv in
theorem mergeArities_right {a b m : List (Option Nat)} {v : CekValue}
    (hm : mergeArities a b = some m) (hb : CtorMatches b v) : CtorMatches m v := by
  simp only [mergeArities, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
  obtain ⟨res, hres, hlen⟩ := hm
  split at hlen
  · cases hlen
    obtain ⟨tag, fields, rfl, htag⟩ := hb
    exact ⟨tag, fields, rfl, mergeAritiesGo_right a b m tag fields.length hres htag⟩
  · cases hlen

omit sv in
theorem mergeArityList_mem : ∀ {ars : List (List (Option Nat))} {m : List (Option Nat)},
    mergeArityList ars = some m → ∀ ar ∈ ars, ∀ {v : CekValue}, CtorMatches ar v → CtorMatches m v
  | [], _, _, _, hmem, _, _ => by cases hmem
  | x :: xs, m, hm, ar, hmem, v, har => by
    simp only [mergeArityList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨rest, hrest, hmerge⟩ := hm
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact mergeArities_left hmerge har
    · exact mergeArities_right hmerge (mergeArityList_mem hrest ar hmem har)

omit sv in
theorem list_mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], ys, h, _, hx => by cases hx
  | x :: xs, ys, h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys', hys', hyeq⟩ := h
    simp only [pure, Option.some.injEq] at hyeq
    subst hyeq
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, .head _, hy⟩
    · obtain ⟨y', hy', hfx⟩ := list_mapM_some_mem hys' a ha
      exact ⟨y', .tail _ hy', hfx⟩

omit sv in
theorem fixAritiesLoop_sound {check : List (Option Nat) → Option (List (Option Nat))} :
    ∀ {steps : Nat} {seed arities : List (Option Nat)},
      fixAritiesLoop check steps seed = some arities → check arities = some arities
  | 0, _, _, h => by simp [fixAritiesLoop] at h
  | steps + 1, candidate, arities, h => by
    simp only [fixAritiesLoop] at h
    cases hc : check candidate with
    | none => rw [hc] at h; cases h
    | some ar =>
      rw [hc] at h
      dsimp only at h
      split at h
      · rename_i heq
        cases h
        simp only [beq_iff_eq] at heq
        subst heq
        exact hc
      · exact fixAritiesLoop_sound h

/-- Applying `w` to `k` arguments whose checked list positions `P` hold
    `ListValue`s and returning within `B` steps yields a constructor matching `arities`. -/
def CtorFn (P : List Nat) (arities : List (Option Nat)) (k B : Nat) (w : CekValue) : Prop :=
  ∀ vals : List CekValue, vals.length = k →
    (∀ p ∈ P, ∀ va, vals[p]? = some va → ListShape.ListValue va) →
    ∀ m v, m ≤ B → steps m (.ret (vals.map Frame.applyArg) w) = .halt v → CtorMatches arities v

theorem CtorFn.mono {P : List Nat} {arities : List (Option Nat)} {k B B' : Nat} {w : CekValue}
    (h : CtorFn P arities k B w) (hB : B' ≤ B) : CtorFn P arities k B' w :=
  fun vals hlen hpos m v hm hs => h vals hlen hpos m v (by omega) hs

abbrev cKeys (S : List (VarId × Nat × List Nat × List (Option Nat))) : List (VarId × Nat) :=
  S.map fun e => (e.1, e.2.1)

omit sv in
theorem cKeys_filter_mem {S : List (VarId × Nat × List Nat × List (Option Nat))}
    {f : VarId × Nat × List Nat × List (Option Nat) → Bool} {e : VarId × Nat}
    (h : e ∈ cKeys (S.filter f)) : e ∈ cKeys S := by
  obtain ⟨⟨x, n, ps, ars⟩, hx, hEq⟩ := List.mem_map.mp h
  have hxS : (x, n, ps, ars) ∈ S := (List.mem_filter.mp hx).1
  rw [← hEq]
  exact List.mem_map.mpr ⟨(x, n, ps, ars), hxS, rfl⟩

omit sv in
theorem cKeys_cons (a : VarId × Nat × List Nat × List (Option Nat))
    (S : List (VarId × Nat × List Nat × List (Option Nat))) :
    cKeys (a :: S) = (a.1, a.2.1) :: cKeys S := rfl

def CtorSummariesHold (S : List (VarId × Nat × List Nat × List (Option Nat))) (env : List VarId)
    (ρ : CekEnv) (β : Budget) : Prop :=
  ∀ entry ∈ S, ∀ i, envLookupT env entry.1 = some i →
    ∀ w, ρ.lookup (i + 1) = some w → CtorFn entry.2.2.1 entry.2.2.2 entry.2.1 (β (varKey entry.1)) w

theorem CtorSummariesHold.sub {S S' : List (VarId × Nat × List Nat × List (Option Nat))}
    {env : List VarId} {ρ : CekEnv} {β : Budget}
    (h : CtorSummariesHold S env ρ β) (hS : ∀ entry ∈ S', entry ∈ S) :
    CtorSummariesHold S' env ρ β :=
  fun entry hmem => h entry (hS entry hmem)

theorem CtorSummariesHold.drop {S : List (VarId × Nat × List Nat × List (Option Nat))}
    {env : List VarId} {ρ : CekEnv} {β : Budget}
    (h : CtorSummariesHold S env ρ β) (hd : EnvDistinct env) (j : Nat) :
    CtorSummariesHold S (env.drop j) (dropEnv j ρ) β := by
  intro entry hmem i hl w hw
  rw [dropEnv_lookup j ρ (i + 1) (by omega)] at hw
  exact h entry hmem (i + j) (hd.drop_lookup j hl) w (by rw [← hw]; congr 1; omega)

theorem CtorSummariesHold.append {S : List (VarId × Nat × List Nat × List (Option Nat))}
    {env : List VarId} {ρ ρ' : CekEnv} {β : Budget} (qs : List VarId)
    (h : CtorSummariesHold S env ρ β)
    (hnames : ∀ entry ∈ S, envLookupT qs entry.1 = none) (hdrop : dropEnv qs.length ρ' = ρ) :
    CtorSummariesHold S (qs ++ env) ρ' β := by
  intro entry hmem i hl w hw
  rw [envLookupT_append_of_none (hnames entry hmem)] at hl
  cases hl₀ : envLookupT env entry.1 with
  | none => rw [hl₀] at hl; cases hl
  | some i₀ =>
    rw [hl₀] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    refine h entry hmem i₀ hl₀ w ?_
    have := dropEnv_lookup qs.length ρ' (i₀ + 1) (by omega)
    rw [hdrop] at this
    rw [this, ← hw]; congr 1; omega

theorem CtorSummariesHold.cons {S : List (VarId × Nat × List Nat × List (Option Nat))}
    {env : List VarId} {ρ : CekEnv} {β : Budget}
    {entry : VarId × Nat × List Nat × List (Option Nat)}
    (hhead : ∀ i, envLookupT env entry.1 = some i → ∀ w, ρ.lookup (i + 1) = some w →
      CtorFn entry.2.2.1 entry.2.2.2 entry.2.1 (β (varKey entry.1)) w)
    (htail : CtorSummariesHold S env ρ β) : CtorSummariesHold (entry :: S) env ρ β := by
  intro e hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hhead
  · exact htail e hmem

theorem CtorSummariesHold.congr {S : List (VarId × Nat × List Nat × List (Option Nat))}
    {env : List VarId} {ρ : CekEnv} {β β' : Budget}
    (h : CtorSummariesHold S env ρ β)
    (hβ : ∀ entry ∈ S, β' (varKey entry.1) = β (varKey entry.1)) :
    CtorSummariesHold S env ρ β' := by
  intro entry hmem i hl w hw
  rw [hβ entry hmem]; exact h entry hmem i hl w hw

theorem ctorFn_fixR {P : List Nat} {arities : List (Option Nat)} {k B : Nat} {tb : Term} {ρ : CekEnv}
    (hk : 0 < k) (h : CtorFn P arities k B (fixF tb ρ)) : CtorFn P arities k B (fixR tb ρ) := by
  intro vals hlen hpos m v hm hs
  cases vals with
  | nil => simp at hlen; omega
  | cons a as =>
    simp only [List.map_cons] at hs
    have h16 : 16 ≤ m := by
      apply Classical.byContradiction
      intro hlt
      have := fixR_steps tb ρ a (as.map Frame.applyArg)
      rw [show 16 = m + (16 - m) by omega, steps_trans, hs, steps_halt] at this
      cases this
    have hrest : steps (m - 16) (.compute (as.map Frame.applyArg) ((fixEnv tb ρ).extend a) tb) = .halt v := by
      rw [← fixR_steps tb ρ a, ← steps_trans, show 16 + (m - 16) = m by omega]; exact hs
    refine h (a :: as) hlen hpos (1 + (m - 16)) v (by omega) ?_
    simp only [List.map_cons]
    rw [steps_trans, fixF_steps]; exact hrest

omit sv in
theorem listsHold_filter {Q : ListFamily} {L env : List VarId} {ρ : CekEnv}
    (keep : VarId → Bool) (h : ListsHold Q L env ρ) :
    ListsHold Q (L.filter keep) env ρ := by
  intro x hx i hi
  obtain ⟨y, hy, hxy⟩ := List.contains_iff_exists_mem_beq.mp hx
  exact h x (List.contains_iff_exists_mem_beq.mpr ⟨y, (List.mem_filter.mp hy).1, hxy⟩) i hi

omit sv in
theorem listsHold_extend_of_not_contains {Q : ListFamily} {L env : List VarId}
    {ρ : CekEnv} {x : VarId} (w : CekValue) (h : ListsHold Q L env ρ)
    (hnone : ∀ y, L.contains y = true → (x == y) = false) :
    ListsHold Q L (x :: env) (ρ.extend w) := by
  intro y hy i hl
  rw [envLookupT_cons_neq x y env (hnone y hy)] at hl
  cases hl' : envLookupT env y with
  | none => rw [hl'] at hl; cases hl
  | some i' =>
    rw [hl'] at hl; simp at hl; subst hl
    exact h y hy i' hl'

omit sv in
theorem listsHold_append_fresh {Q : ListFamily} {L env : List VarId}
    {ρ ρ' : CekEnv} (qs : List VarId) (h : ListsHold Q L env ρ)
    (hnames : ∀ y, L.contains y = true → envLookupT qs y = none)
    (hdrop : dropEnv qs.length ρ' = ρ) :
    ListsHold Q L (qs ++ env) ρ' := by
  intro y hy i hl
  rw [envLookupT_append_of_none (hnames y hy)] at hl
  cases hl₀ : envLookupT env y with
  | none => rw [hl₀] at hl; cases hl
  | some i₀ =>
    rw [hl₀] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    obtain ⟨v, hv, hlv⟩ := h y hy i₀ hl₀
    refine ⟨v, ?_, hlv⟩
    have := dropEnv_lookup qs.length ρ' (i₀ + 1) (by omega)
    rw [hdrop] at this
    rw [show i₀ + qs.length + 1 = i₀ + 1 + qs.length by omega, ← this, hv]

omit sv in
theorem listsHold_secondBinder {withNull env : List VarId} {ρ : CekEnv}
    {ps : List VarId} {fields : List CekValue}
    (hw : ListsHold anyList withNull (ps.reverse ++ env) (extendAll ρ fields))
    (hfields : ∀ p0 p1, ps = [p0, p1] → ∃ f0 f1, fields = [f0, f1] ∧ ListShape.ListValue f1) :
    ListsHold anyList (addSecondBinder ps withNull)
      (ps.reverse ++ env) (extendAll ρ fields) := by
  cases ps with
  | nil => exact hw
  | cons p0 ps_tail =>
    cases ps_tail with
    | nil => exact hw
    | cons p1 ps_tail2 =>
      cases ps_tail2 with
      | cons _ _ => exact hw
      | nil =>
        obtain ⟨f0, f1, rfl, hf1⟩ := hfields p0 p1 rfl
        refine hw.add fun i hi => ?_
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, envLookupT_cons, varId_beq_self, if_true] at hi
        cases hi
        exact ⟨f1, rfl, hf1⟩

theorem nullList_resolveHead_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (fuel : Nat) (Γ : List (VarId × Expr)) (scrut : Expr) {l : VarId} {env : List VarId}
    {ρ : CekEnv} {ts : Term} {w : CekValue}
    (hres : resolveHead fuel Γ scrut = .App (.Force (.Builtin .NullList)) (.Var l))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env scrut = true)
    (hlow : lowerTotalExpr env scrut = some ts) (hs : Halts ρ ts w) :
    ∀ i, envLookupT env l = some i → ∃ vl, ρ.lookup (i + 1) = some vl ∧ ListShape.ListValue vl := by
  obtain ⟨k, m, e₁, t₁, ta, wf, wa, hk, _, hres₁, ht₁, hta, hwf, hwa, happ, _, _, hfacts', hd'⟩ :=
    resolveHead_app_unfold hP fuel Γ scrut hres hfacts hd hfresh hlow hs
  obtain ⟨j, hj, rfl⟩ := lowerTotalExpr_var_some hta
  have hlookup := halts_var hwa
  have hwf_null := resolveHead_forced_halts m Γ e₁ hres₁ rfl
    (hfacts'.mono (fun _ _ _ _ hp => (hP _ _ _ _ hp).1)) hd' ht₁
  have hstate : BuiltinState .NullList (.one .argV) wf :=
    ⟨[], halts_unique hwf hwf_null, rfl⟩
  obtain ⟨args, hlen, heval⟩ := saturated_apply hstate happ
  have h1 : valueArity (expectedArgs .NullList) = 1 := rfl
  rw [h1] at hlen
  have hargs : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ => simp at hlen
  subst hargs
  rw [nullList_eval] at heval
  have hlva : ListShape.ListValue wa := by
    cases wa with
    | VCon c => cases c <;> simp [nullResult] at heval; trivial
    | _ => simp [nullResult] at heval
  have hl_env : envLookupT env l = some (j + k) := hd.drop_lookup k hj
  intro i hi
  rw [hl_env] at hi; cases hi
  refine ⟨wa, ?_, hlva⟩
  have hdl := dropEnv_lookup k ρ (j + 1) (by omega)
  rw [hlookup] at hdl
  rw [show j + k + 1 = j + 1 + k by omega, ← hdl]

theorem case_dispatch_counted_bound {ρ : CekEnv} {s : Term} {talts : List Term} {N : Nat}
    {v : CekValue} (h : HaltsIn ρ (.Case s talts) N v) :
    ∃ Ns w tag alt fields m, Ns ≤ N ∧ HaltsIn ρ s Ns w ∧ CaseView w tag fields ∧
      talts[tag]? = some alt ∧ m ≤ N ∧ steps m (.compute (fields.map Frame.applyArg) ρ alt) = .halt v := by
  obtain ⟨Ns, w, Nr, hs, hr, hsum⟩ := haltsIn_case h
  obtain ⟨m, rfl, r⟩ := steps_succ_of hr (by simp)
  cases w with
  | VConstr tag fields =>
    simp only [step] at r
    cases hget : talts[tag]? with
    | none => rw [hget, steps_error] at r; cases r
    | some alt =>
      rw [hget] at r
      exact ⟨Ns, _, tag, alt, fields, m, by omega, hs, .inl rfl, hget, by omega, by simpa using r⟩
  | VCon c =>
    simp only [step] at r
    cases hc : constToTagAndFields c with
    | none => rw [hc, steps_error] at r; cases r
    | some triple =>
      obtain ⟨tag, numCtors, fields⟩ := triple
      rw [hc] at r
      simp only at r
      split at r
      · rw [steps_error] at r; cases r
      · cases hget : talts[tag]? with
        | none => rw [hget, steps_error] at r; cases r
        | some alt =>
          rw [hget] at r
          exact ⟨Ns, _, tag, alt, fields, m, by omega, hs, .inr ⟨c, numCtors, rfl, hc⟩, hget,
            by omega, by simpa using r⟩
  | VLam _ _ | VDelay _ _ | VBuiltin _ _ _ =>
    simp only [step] at r; rw [steps_error] at r; cases r

/-! ## Part 2: Soundness of `knownCtorAritiesCore` and `knownCtorArities` -/

def CtorResultSound (fuel : Nat) : Prop :=
  ∀ (Γ : List (VarId × Expr)) (S : List (VarId × Nat × List Nat × List (Option Nat)))
    (L : List VarId) (e : Expr) (arities : List (Option Nat)) (β : Budget)
    {env : List VarId} {ρ : CekEnv} {t : Term} {n : Nat} {v : CekValue},
    knownCtorAritiesCore fuel Γ S L e = some arities → EnvDistinct env →
    FactsHold (ProducesB (cKeys S) β) Γ env ρ →
    CtorSummariesHold S env ρ β → WithinBudget (cKeys S) env β n →
    ListsHold anyList L env ρ →
    freshIn env e = true → lowerTotalExpr env e = some t → HaltsIn ρ t n v →
    CtorMatches arities v

omit sv in
theorem beq_congr_left {a b x : VarId} (h : (a == b) = true) : (a == x) = (b == x) := by
  cases hax : (a == x) with
  | true => exact (varId_beq_trans (varId_beq_symm h) hax).symm
  | false =>
    cases hbx : (b == x) with
    | false => rfl
    | true => exact absurd (varId_beq_trans h hbx) (by simp [hax])

theorem let_ctor_case {fuel : Nat} (ih : CtorResultSound fuel)
    (S' : List (VarId × Nat × List Nat × List (Option Nat))) (L' : List VarId) (β : Budget)
    (bound : List VarId) (hS' : ∀ entry ∈ S', bound.contains entry.1 = false)
    (hL' : ∀ b ∈ L', bound.contains b = false) (body : Expr) (arities : List (Option Nat)) :
    ∀ (rest : List (VarId × Expr × Bool)), (∀ b ∈ rest, b.1 ∈ bound) →
    ∀ (Γ₀ : List (VarId × Expr)) {env : List VarId} {ρ : CekEnv} {t : Term} {n : Nat} {v : CekValue},
      knownCtorAritiesCore fuel
        (rest.foldl (fun available (binder, rhs, _) => (binder, rhs) :: dropEnvFact binder available) Γ₀)
        S' L' body = some arities →
      EnvDistinct env → FactsHold (ProducesB (cKeys S') β) Γ₀ env ρ → CtorSummariesHold S' env ρ β →
      WithinBudget (cKeys S') env β n → ListsHold anyList L' env ρ →
      freshIn env (.Let rest body) = true → lowerTotalExpr env (.Let rest body) = some t →
      HaltsIn ρ t n v → CtorMatches arities v
  | [], _, Γ₀, env, ρ, t, n, v, h, hd, hfacts, hsum, hbud, hlists, hfresh, hlow, hv => by
    rw [freshIn_let_nil] at hfresh
    rw [lowerTotalExpr_let_nil] at hlow
    exact ih Γ₀ S' L' body arities β h hd hfacts hsum hbud hlists hfresh hlow hv
  | (x, r, er) :: rest, hbound, Γ₀, env, ρ, t, n, v, h, hd, hfacts, hsum, hbud, hlists,
      hfresh, hlow, hv => by
    rw [freshIn_let_cons] at hfresh
    simp only [freshIn, freshInLet, Bool.and_eq_true] at hfresh
    obtain ⟨⟨hfr, hx⟩, hrest⟩ := hfresh
    rw [lowerTotalExpr_let_cons] at hlow
    obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
    obtain ⟨Nr, w, Nb, hr, hb, hsum'⟩ := haltsIn_let hv
    have hxS : ∀ entry ∈ S', envLookupT [x] entry.1 = none := by
      intro entry hmem
      rw [envLookupT_none_iff]
      intro z hz
      simp only [List.mem_singleton] at hz; subst hz
      exact forall_beq_false_of_contains (hS' entry hmem) _ (hbound _ (.head _))
    have hxS' : ∀ entry ∈ cKeys S', envLookupT [x] entry.1 = none := by
      intro entry hmem
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      exact hxS e he
    have hxL : ∀ y, L'.contains y = true → (x == y) = false := by
      intro y hy
      obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
      have hxb := forall_beq_false_of_contains (hL' y' hy') x (hbound _ (.head _))
      cases hce : (x == y) with
      | false => rfl
      | true => exact absurd (varId_beq_trans hce hyy') (by simp [hxb])
    have hfacts_drop : FactsHold (ProducesB (cKeys S') β) (dropEnvFact x Γ₀) env ρ :=
      hfacts.filter (fun y => !(y == x)) (fun a b hab => by dsimp only; rw [beq_congr_left hab])
    refine let_ctor_case ih S' L' β bound hS' hL' body arities rest
      (fun b hb => hbound b (.tail _ hb)) ((x, r) :: dropEnvFact x Γ₀) (env := x :: env)
      (by simpa [List.foldl] using h) (hd.cons hx)
      (hfacts_drop.push ⟨tr, Nr, htr, hr, hbud.le (by omega), hfr⟩)
      (CtorSummariesHold.append [x] hsum hxS rfl)
      (WithinBudget.append [x] (hbud.le (by omega)) hxS')
      (listsHold_extend_of_not_contains w hlists hxL)
      (by simpa [freshIn] using hrest) htb hb

theorem lam_ctor_case_opaque {fuel : Nat} (ih : CtorResultSound fuel) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List Nat × List (Option Nat))) (L : List VarId)
    (arities : List (Option Nat)) (β : Budget) {env : List VarId} {ρ : CekEnv}
    (binder : VarId) (body₀ : Expr) (ps : List VarId) (res : Expr) (vals : List CekValue)
    {th : Term} {Nh Nc n : Nat} {wh v : CekValue}
    (hps : resultParameters (.Lam binder body₀) = (ps, res)) (hlen : ps.length = vals.length)
    (h : knownCtorAritiesCore fuel (dropEnvFacts ps Γ) (dropSummaryFacts ps S)
      (dropListBinders ps L) res = some arities)
    (hd : EnvDistinct env) (hfacts : FactsHold (ProducesB (cKeys S) β) Γ env ρ)
    (hsum : CtorSummariesHold S env ρ β) (hbud : WithinBudget (cKeys S) env β n)
    (hlists : ListsHold anyList L env ρ)
    (hfresh : freshIn env (.Lam binder body₀) = true)
    (hlow : lowerTotalExpr env (.Lam binder body₀) = some th)
    (hhead : HaltsIn ρ th Nh wh)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) :
    CtorMatches arities v := by
  have hlams : Expr.Lam binder body₀ = lams ps res := by
    rw [← lams_resultParameters (.Lam binder body₀), hps]
  cases ps with
  | nil => simp [resultParameters] at hps
  | cons p ps' =>
    rw [hlams] at hlow hfresh
    obtain ⟨tr, htr, rfl⟩ := lower_lams (p :: ps') res env th hlow
    have hwh : wh = .VLam (lamsT ps'.length tr) ρ := halts_lam hhead.halts
    subst hwh
    cases vals with
    | nil => simp at hlen
    | cons a₀ as =>
      obtain ⟨M, hM, hres⟩ := closure_telescope_halts (by simp at hlen; omega) hchain
      obtain ⟨hfr, hd'⟩ := fresh_lams (p :: ps') res env hfresh hd
      have hdrop : dropEnv (p :: ps').reverse.length (extendAll ρ (a₀ :: as)) = ρ := by
        have := dropEnv_extendAll ρ (a₀ :: as)
        rwa [show (a₀ :: as).length = (p :: ps').reverse.length by simp at hlen ⊢; omega] at this
      have hnames : ∀ entry ∈ dropSummaryFacts (p :: ps') S,
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem =>
        envLookupT_reverse_none (dropSummaryFacts_not_contains hmem)
      have hnames' : ∀ entry ∈ cKeys (dropSummaryFacts (p :: ps') S),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact hnames e he
      have hkeys : ∀ entry ∈ dropEnvFacts (p :: ps') Γ,
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem =>
        envLookupT_reverse_none (dropEnvFacts_not_contains hmem)
      have hLnames : ∀ y, (dropListBinders (p :: ps') L).contains y = true →
          envLookupT (p :: ps').reverse y = none := by
        intro y hy
        obtain ⟨z, hz, hyz⟩ := List.contains_iff_exists_mem_beq.mp hy
        rw [envLookupT_congr hyz]
        exact envLookupT_reverse_none (dropListBinders_not_contains hz)
      have hΓ₀ : FactsHold (ProducesB (cKeys (dropSummaryFacts (p :: ps') S)) β)
          (dropEnvFacts (p :: ps') Γ) env ρ :=
        (hfacts.filter (fun x => !(p :: ps').contains x)
          (fun x y hxy => by simp only [contains_congr hxy])).mono
          (fun _ _ _ _ hp => hp.sub (fun _ h => cKeys_filter_mem h))
      exact ih _ _ _ res arities β h hd' (FactsHold.append_fresh _ hΓ₀ hkeys hdrop)
        (CtorSummariesHold.append (p :: ps').reverse (hsum.sub filter_mem) hnames hdrop)
        (WithinBudget.append (p :: ps').reverse
          ((WithinBudget.sub (S' := cKeys (dropSummaryFacts (p :: ps') S)) hbud
            (fun _ h => cKeys_filter_mem h)).le (by omega))
          hnames')
        (listsHold_append_fresh (p :: ps').reverse (listsHold_filter _ hlists) hLnames hdrop)
        hfr htr hres

theorem fix_ctor_case {fuel : Nat} (ih : CtorResultSound fuel) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List Nat × List (Option Nat))) (L : List VarId)
    (arities : List (Option Nat)) (β : Budget) {env : List VarId} {ρ : CekEnv}
    (rec : VarId) (body₀ : Expr) (ps : List VarId) (res : Expr) (P : List Nat)
    (args : List Expr) (vals : List CekValue) {th : Term} {Nh Nc n : Nat} {wh v : CekValue}
    (hps : resultParameters body₀ = (ps, res)) (hne : ps ≠ []) (hlen : ps.length = args.length)
    (hpos : ∀ p ∈ P, ∀ va, vals[p]? = some va → ListShape.ListValue va)
    (h : knownCtorAritiesCore fuel (dropEnvFacts (rec :: ps) Γ)
      ((rec, ps.length, P, arities) :: dropSummaryFacts (rec :: ps) S)
      (listedParameters ps P ++ dropListBinders (rec :: ps) L) res = some arities)
    (hd : EnvDistinct env) (hfacts : FactsHold (ProducesB (cKeys S) β) Γ env ρ)
    (hsum : CtorSummariesHold S env ρ β) (hbud : WithinBudget (cKeys S) env β n)
    (hlists : ListsHold anyList L env ρ)
    (hfresh : freshIn env (.Fix rec body₀) = true)
    (hlow : lowerTotalExpr env (.Fix rec body₀) = some th)
    (hhead : HaltsIn ρ th Nh wh) (hvlen : vals.length = args.length)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) :
    CtorMatches arities v := by
  have hlams : body₀ = lams ps res := by rw [← lams_resultParameters body₀, hps]
  cases ps with
  | nil => exact absurd rfl hne
  | cons x ps' =>
    subst hlams
    simp only [lams] at hlow hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨hrec, hx, hfB⟩ := hfresh
    let B := lams ps' res
    let s : VarId := ⟨envMax env + envMax (Γ.map Prod.fst) + envMax (S.map Prod.fst) +
      envMax L + maxUidExpr B + maxUidExpr (expandFix B) + rec.uid + x.uid + 1, .source, "s"⟩
    have hs_fv : (freeVars (expandFix B)).contains s = false := maxUidExpr_fresh _ _ (by simp [s]; omega)
    rw [lowerTotalExpr_fix_lam_with_fresh env rec x B s hs_fv] at hlow
    cases htb : lowerTotal (x :: rec :: s :: env) (expandFix B) with
    | none => rw [htb] at hlow; cases hlow
    | some tb =>
      rw [htb] at hlow; cases hlow
      have htbE : lowerTotalExpr (x :: rec :: s :: env) B = some tb := htb
      obtain ⟨tr, htr, htbeq⟩ := lower_lams ps' res (x :: rec :: s :: env) tb htbE
      have hwh : wh = fixF tb ρ := halts_unique hhead.halts (fix_halts tb ρ).halts
      subst hwh
      have hs_env : envLookupT env s = none := envLookupT_none_of_gt env s (by simp [s]; omega)
      have hrec_env : envLookupT env rec = none := by simpa using hrec
      have hrec_s : envLookupT (s :: env) rec = none := by
        rw [envLookupT_cons, if_neg (by rw [beq_false_of_uid_ne (by simp [s]; omega)]; simp), hrec_env]
        rfl
      have hx' : envLookupT (rec :: env) x = none := by simpa using hx
      have hx_rs : envLookupT (rec :: s :: env) x = none := by
        rw [envLookupT_cons] at hx' ⊢
        split at hx'
        · cases hx'
        · rename_i hrx
          rw [if_neg hrx, envLookupT_cons, if_neg (by rw [beq_false_of_uid_ne (by simp [s]; omega)]; simp)]
          cases hxe : envLookupT env x with
          | none => rfl
          | some _ => rw [hxe] at hx'; cases hx'
      have hd₃ : EnvDistinct (x :: rec :: s :: env) := ⟨hx_rs, hrec_s, hs_env, hd⟩
      have hfB₃ : freshIn (x :: rec :: s :: env) B = true :=
        freshIn_avoids B hfB (((avoids_insert env s (maxUidExpr B) (by simp [s]; omega)).cons rec).cons x)
      obtain ⟨hfr, hd'⟩ := fresh_lams ps' res (x :: rec :: s :: env) hfB₃ hd₃
      have henv : ((x :: ps').reverse ++ [rec, s]) ++ env = ps'.reverse ++ x :: rec :: s :: env := by simp
      have hrec_ps : envLookupT (x :: ps').reverse rec = none := by
        have : EnvDistinct ((x :: ps').reverse ++ rec :: s :: env) := by simpa using hd'
        exact EnvDistinct.append_lookup_none this
      let Γf := dropEnvFacts (rec :: x :: ps') Γ
      let Sf := dropSummaryFacts (rec :: x :: ps') S
      let Lf := dropListBinders (rec :: x :: ps') L
      have hkey_ne : ∀ entry ∈ cKeys Sf, varKey entry.1 ≠ varKey rec := by
        intro entry hmem heq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        have hc := dropSummaryFacts_not_contains he
        have := forall_beq_false_of_contains hc rec (.head _)
        rw [beq_of_varKey heq.symm] at this; cases this
      have hfresh_names : ∀ y : VarId, (rec :: x :: ps').contains y = false → s.uid ≠ y.uid →
          envLookupT ((x :: ps').reverse ++ [rec, s]) y = none := by
        intro y hc hsy
        rw [envLookupT_none_iff]
        intro z hz
        simp only [List.mem_append, List.mem_reverse, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with (hz | hz) | hz | hz
        · subst hz; exact forall_beq_false_of_contains hc _ (.tail _ (.head _))
        · exact forall_beq_false_of_contains hc z (.tail _ (.tail _ hz))
        · subst hz; exact forall_beq_false_of_contains hc _ (.head _)
        · subst hz; exact beq_false_of_uid_ne hsy
      have hkeys : ∀ entry ∈ Γf, envLookupT ((x :: ps').reverse ++ [rec, s]) entry.1 = none := by
        intro entry hmem
        have hc := dropEnvFacts_not_contains hmem
        refine hfresh_names entry.1 hc ?_
        have : entry.1.uid ≤ envMax (Γ.map Prod.fst) :=
          le_envMax (List.mem_map.mpr ⟨entry, dropEnvFacts_mem hmem, rfl⟩)
        simp [s]; omega
      have hnames : ∀ entry ∈ Sf, envLookupT ((x :: ps').reverse ++ [rec, s]) entry.1 = none := by
        intro entry hmem
        have hc := dropSummaryFacts_not_contains hmem
        refine hfresh_names entry.1 hc ?_
        have : entry.1.uid ≤ envMax (S.map Prod.fst) :=
          le_envMax (List.mem_map.mpr ⟨entry, dropSummaryFacts_mem hmem, rfl⟩)
        simp [s]; omega
      have hnames' : ∀ entry ∈ cKeys Sf, envLookupT ((x :: ps').reverse ++ [rec, s]) entry.1 = none := by
        intro entry hmem
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact hnames e he
      have hLnames : ∀ y, Lf.contains y = true →
          envLookupT ((x :: ps').reverse ++ [rec, s]) y = none := by
        intro y hy
        obtain ⟨z, hz, hyz⟩ := List.contains_iff_exists_mem_beq.mp hy
        have hc := dropListBinders_not_contains hz
        rw [envLookupT_congr hyz]
        refine hfresh_names z hc ?_
        have : z.uid ≤ envMax L := le_envMax (dropListBinders_mem hz)
        simp [s]; omega
      have hΓf : FactsHold (ProducesB (cKeys S) β) Γf env ρ := by
        show FactsHold (ProducesB (cKeys S) β) (Γ.filter fun entry => !(rec :: x :: ps').contains entry.1) env ρ
        exact hfacts.filter (fun y => !(rec :: x :: ps').contains y)
          (fun a b hab => by simp only [contains_congr hab])
      have key : ∀ B₀, B₀ ≤ n → CtorFn P arities (x :: ps').length B₀ (fixF tb ρ) := by
        intro B₀
        induction B₀ using Nat.strongRecOn with
        | ind B₀ IH =>
          intro hBn vals' hlen' hvals' m v' hm hs
          cases vals' with
          | nil => simp at hlen'
          | cons a₀ as =>
            subst htbeq
            obtain ⟨M, hM, hres⟩ := closure_telescope_halts (n := ps'.length) (by simpa using hlen') hs
            let β' : Budget := fun key => if key = varKey rec then M else β key
            have hβ : ∀ entry ∈ Sf, β' (varKey entry.1) = β (varKey entry.1) := by
              intro entry hmem; simp only [β']
              exact if_neg (hkey_ne (entry.1, entry.2.1) (List.mem_map.mpr ⟨entry, hmem, rfl⟩))
            have hβ' : ∀ entry ∈ cKeys Sf, β' (varKey entry.1) = β (varKey entry.1) := by
              intro entry hmem; simp only [β']; rw [if_neg (hkey_ne entry hmem)]
            have hdropAll : dropEnv ((x :: ps').reverse ++ [rec, s]).length
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) = ρ := by
              rw [show ((x :: ps').reverse ++ [rec, s]).length = (a₀ :: as).length + 2 by
                simp at hlen' ⊢; omega, ← dropEnv_add, dropEnv_extendAll]
              rfl
            have h1 : FactsHold (ProducesB (cKeys ((rec, (x :: ps').length, P, arities) :: Sf)) β') Γf env ρ := by
              refine hΓf.mono_suffix (fun k ρs rhs w _ hp => ?_)
              obtain ⟨t', m', ht', hm', hb, hf⟩ := hp
              refine ⟨t', m', ht', hm', ?_, hf⟩
              intro entry hmem hbs
              rw [cKeys_cons] at hmem
              rcases List.mem_cons.mp hmem with rfl | hmem
              · cases hl : envLookupT (env.drop k) rec with
                | none => rw [hl] at hbs; cases hbs
                | some i => rw [hd.drop_lookup k hl] at hrec_env; cases hrec_env
              · rw [hβ' entry hmem]
                exact hb entry (cKeys_filter_mem hmem) hbs
            have h2 := FactsHold.append_fresh ((x :: ps').reverse ++ [rec, s]) h1 hkeys hdropAll
            have hsums : CtorSummariesHold ((rec, (x :: ps').length, P, arities) :: Sf)
                (((x :: ps').reverse ++ [rec, s]) ++ env)
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) β' := by
              refine CtorSummariesHold.cons ?_
                (CtorSummariesHold.append _ ((hsum.sub filter_mem).congr hβ) hnames hdropAll)
              intro i hl w hw
              rw [envLookupT_append_of_some (show envLookupT ((x :: ps').reverse ++ [rec, s]) rec =
                some (x :: ps').length by
                rw [envLookupT_append_of_none hrec_ps, envLookupT_cons, if_pos (varId_beq_self rec)]
                simp)] at hl
              cases hl
              have hlk := lookup_extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as) 1 (by omega)
              rw [show 1 + (a₀ :: as).length = (x :: ps').length + 1 by simp at hlen' ⊢; omega] at hlk
              rw [hlk] at hw
              change some (fixR (lamsT ps'.length tr) ρ) = some w at hw
              cases hw
              simp only [β', if_pos rfl]
              exact ctorFn_fixR (by simp) (IH M (by omega) (by omega))
            have hbuds : WithinBudget (cKeys ((rec, (x :: ps').length, P, arities) :: Sf))
                (((x :: ps').reverse ++ [rec, s]) ++ env) β' M := by
              intro entry hmem hb
              rw [cKeys_cons] at hmem
              rcases List.mem_cons.mp hmem with rfl | hmem
              · simp [β']
              · have hbud_sf : WithinBudget (cKeys Sf) env β M :=
                  (hbud.sub (fun _ h => cKeys_filter_mem h)).le (by omega)
                exact (WithinBudget.append _ (hbud_sf.congr hβ') hnames') entry hmem hb
            have hL2 := listsHold_append_fresh ((x :: ps').reverse ++ [rec, s])
              (listsHold_filter _ hlists) hLnames hdropAll
            have hL_P : ListsHold anyList (listedParameters (x :: ps') P)
                (((x :: ps').reverse ++ [rec, s]) ++ env)
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) := by
              intro y hy i hi
              obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
              obtain ⟨p, hpP, hp⟩ := mem_listedParameters hy'
              have hd_ext : EnvDistinct ((x :: ps').reverse ++ (rec :: s :: env)) := by
                simpa using hd'
              have hpar := param_lookup hd_ext hp
              rw [envLookupT_congr hyy'] at hi
              rw [show (x :: ps').reverse ++ rec :: s :: env = ((x :: ps').reverse ++ [rec, s]) ++ env by simp] at hpar
              rw [hpar] at hi; cases hi
              obtain ⟨va, hva⟩ : ∃ va, (a₀ :: as)[p]? = some va := by
                cases hv : (a₀ :: as)[p]? with
                | none =>
                  rw [List.getElem?_eq_none_iff] at hv
                  have hp_lt : p < (x :: ps').length := by
                    rcases Nat.lt_or_ge p (x :: ps').length with hlt | hge
                    · exact hlt
                    · rw [List.getElem?_eq_none_iff.mpr hge] at hp; cases hp
                  have h1 : (x :: ps').length = ps'.length + 1 := rfl
                  have h2 : (a₀ :: as).length = as.length + 1 := rfl
                  omega
                | some va => exact ⟨va, rfl⟩
              refine ⟨va, ?_, hvals' p hpP va hva⟩
              have hp_lt : p < (x :: ps').length := by
                rcases Nat.lt_or_ge p (x :: ps').length with hlt | hge
                · exact hlt
                · rw [List.getElem?_eq_none_iff.mpr hge] at hp; cases hp
              have hlen_eq : (a₀ :: as).length = (x :: ps').length := by
                have h1 : (x :: ps').length = ps'.length + 1 := rfl
                have h2 : (a₀ :: as).length = as.length + 1 := rfl
                simp only [List.length_cons] at hlen' ⊢; omega
              have hlt : (x :: ps').length - 1 - p < (a₀ :: as).length := by omega
              have hlk := lookup_extendAll_lt (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)
                ((x :: ps').length - 1 - p) hlt
              rw [List.getElem?_reverse hlt] at hlk
              rw [show (a₀ :: as).length - 1 - ((x :: ps').length - 1 - p) = p by omega, hva] at hlk
              exact hlk
            have hL_all := hL2.append hL_P
            rw [henv] at h2 hsums hbuds hL_all
            exact ih Γf _ (listedParameters (x :: ps') P ++ Lf) res arities β' h hd' h2 hsums hbuds
              hL_all hfr htr hres
      subst htbeq
      exact key n (Nat.le_refl _) vals (by simpa [hlen] using hvlen) hpos Nc v hNc hchain

theorem alternative_ctor_case {fuel : Nat} (ih : CtorResultSound fuel) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List Nat × List (Option Nat))) (L' : List VarId)
    (arities : List (Option Nat)) (β : Budget) {env : List VarId} {ρ : CekEnv}
    (a : Expr) (ps : List VarId) (res : Expr) (fields : List CekValue) {alt : Term}
    {m n : Nat} {v : CekValue}
    (hstrip : stripLams fields.length a = some (ps, res))
    (h : knownCtorAritiesCore fuel (dropEnvFacts ps Γ) (dropSummaryFacts ps S) L' res = some arities)
    (hd : EnvDistinct env) (hfacts : FactsHold (ProducesB (cKeys S) β) Γ env ρ)
    (hsum : CtorSummariesHold S env ρ β) (hbud : WithinBudget (cKeys S) env β n)
    (hlists : ListsHold anyList L' (ps.reverse ++ env) (extendAll ρ fields))
    (hfresh : freshIn env a = true) (hlow : lowerTotalExpr env a = some alt)
    (hrun : steps m (.compute (fields.map Frame.applyArg) ρ alt) = .halt v) (hm : m ≤ n) :
    CtorMatches arities v := by
  obtain ⟨rfl, hblen⟩ := stripLams_spec _ _ _ _ hstrip
  obtain ⟨tr, htr, rfl⟩ := lower_lambdas hlow
  obtain ⟨hfr, hd'⟩ := fresh_lambdas hfresh hd
  obtain ⟨M, hM, hrun'⟩ := telescope_halts ps.length tr ρ fields m v hblen.symm hrun
  have hdrop : dropEnv ps.reverse.length (extendAll ρ fields) = ρ := by
    have := dropEnv_extendAll ρ fields
    rwa [show fields.length = ps.reverse.length by simp; omega] at this
  have hnames : ∀ entry ∈ dropSummaryFacts ps S, envLookupT ps.reverse entry.1 = none :=
    fun entry hmem => envLookupT_reverse_none (dropSummaryFacts_not_contains hmem)
  have hnames' : ∀ entry ∈ cKeys (dropSummaryFacts ps S), envLookupT ps.reverse entry.1 = none :=
    fun entry hmem => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      exact hnames e he
  have hkeys : ∀ entry ∈ dropEnvFacts ps Γ, envLookupT ps.reverse entry.1 = none :=
    fun entry hmem => envLookupT_reverse_none (dropEnvFacts_not_contains hmem)
  have hΓ₀ : FactsHold (ProducesB (cKeys (dropSummaryFacts ps S)) β)
      (dropEnvFacts ps Γ) env ρ :=
    (hfacts.filter (fun x => !ps.contains x)
      (fun x y hxy => by simp only [contains_congr hxy])).mono
      (fun _ _ _ _ hp => hp.sub (fun _ h => cKeys_filter_mem h))
  exact ih _ _ L' res arities β h hd' (FactsHold.append_fresh _ hΓ₀ hkeys hdrop)
    (CtorSummariesHold.append ps.reverse (hsum.sub filter_mem) hnames hdrop)
    (WithinBudget.append ps.reverse
      ((WithinBudget.sub (S' := cKeys (dropSummaryFacts ps S)) hbud
        (fun _ h => cKeys_filter_mem h)).le (by omega))
      hnames')
    hlists hfr htr hrun'

theorem force_ctor_suspension {fuel : Nat} (ih : CtorResultSound fuel) {Γ : List (VarId × Expr)}
    {S : List (VarId × Nat × List Nat × List (Option Nat))} {L : List VarId}
    {arities : List (Option Nat)} {β : Budget}
    {env : List VarId} {ρ : CekEnv} {d : Expr} {w v : CekValue} {n Nr : Nat}
    (h : knownCtorAritiesCore fuel Γ S L d = some arities) (hd : EnvDistinct env)
    (hsum : CtorSummariesHold S env ρ β) (hbud : WithinBudget (cKeys S) env β n)
    (hlists : ListsHold anyList L env ρ)
    (hsusp : SuspensionOf (ProducesB (cKeys S) β) Γ env ρ d w)
    (hr : steps Nr (.ret [.force] w) = .halt v) (hNr : Nr ≤ n) : CtorMatches arities v := by
  obtain ⟨k, dt, _, hdt, rfl, hfd, hfacts', hd'⟩ := hsusp
  obtain ⟨m, rfl, hm⟩ := steps_succ_of hr (by simp)
  exact ih Γ S L d arities β h hd' hfacts' (hsum.drop hd k) ((hbud.drop hd k).le (by omega))
    (hlists.drop hd k) hfd hdt hm

omit sv in
theorem eq_error_of_beq {e : Expr} (h : (e == .Error) = true) : e = .Error := by
  cases e <;> first | rfl | cases h

theorem compute_error_not_halts {π : Stack} {ρ : CekEnv} {m : Nat} {v : CekValue}
    (h : steps m (.compute π ρ .Error) = .halt v) : False := by
  obtain ⟨m', rfl, hm'⟩ := steps_succ_of h (by simp)
  simp only [step] at hm'
  rw [steps_error] at hm'
  cases hm'

theorem knownCtorAritiesCore_sound : ∀ fuel, CtorResultSound fuel := by
  intro fuel
  induction fuel with
  | zero => intro Γ S L e arities β env ρ t n v h; simp [knownCtorAritiesCore] at h
  | succ fuel ih =>
    intro Γ S L e arities β env ρ t n v h hd hfacts hsum hbud hlists hfresh hlow hv
    cases e with
    | Error =>
      rw [lowerTotalExpr_error] at hlow; cases hlow
      exact absurd hv.halts not_halts_error
    | Constr tag fields =>
      simp only [knownCtorAritiesCore] at h
      split at h
      · cases h
        rw [MIR.lowerTotalExpr_constr_of_list] at hlow
        cases hts : MIR.lowerTotalExprList env fields with
        | none => rw [hts] at hlow; cases hlow
        | some ts =>
          rw [hts] at hlow; cases hlow
          obtain ⟨vs, rfl, hvlen, _⟩ := halts_constr hv.halts
          obtain ⟨htlen, _⟩ := lowerTotalExprList_index hts
          refine ⟨tag, vs, rfl, ?_⟩
          rw [list_getD_none_eq_getElem?]
          rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
          simp [hvlen, htlen]
      · cases h
    | Var x =>
      simp only [knownCtorAritiesCore] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
        obtain ⟨w, k, _, _, hw, hp⟩ := hfacts x entry i hf hi
        have := halts_var hv.halts
        rw [hw] at this; cases this
        obtain ⟨t', m, ht', hm, hbud', hfr'⟩ := hp
        exact ih Γ S L entry.2 arities β (by simpa using h) (hd.drop k) (hfacts.drop hd k)
          (hsum.drop hd k) hbud' (hlists.drop hd k) hfr' ht' hm
    | Let bs body =>
      simp only [knownCtorAritiesCore] at h
      let bound := bs.map (·.1)
      have hS' : ∀ entry ∈ dropSummaryFacts bound S, bound.contains entry.1 = false := by
        intro entry hmem; exact dropSummaryFacts_not_contains hmem
      have hL' : ∀ b ∈ dropListBinders bound L, bound.contains b = false := by
        intro b hb; exact dropListBinders_not_contains hb
      have hfacts' : FactsHold (ProducesB (cKeys (dropSummaryFacts bound S)) β)
          (dropEnvFacts bound Γ) env ρ :=
        (hfacts.filter (fun x => !bound.contains x)
          (fun a b hab => by simp only [contains_congr hab])).mono
          (fun _ _ _ _ hp => hp.sub (fun _ h => cKeys_filter_mem h))
      exact let_ctor_case ih _ _ β bound hS' hL' body arities bs
        (fun b hb => List.mem_map.mpr ⟨b, hb, rfl⟩) (dropEnvFacts bound Γ) h hd
        hfacts' (hsum.sub filter_mem) (hbud.sub (fun _ h => cKeys_filter_mem h))
        (listsHold_filter _ hlists) hfresh hlow hv
    | Force body =>
      simp only [knownCtorAritiesCore] at h
      obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
      obtain ⟨Nt, w, Nr, hNt, hr, hsum'⟩ := haltsIn_force hv
      simp only [freshIn] at hfresh
      split at h
      · rename_i delayed heq
        exact force_ctor_suspension ih h hd hsum hbud hlists
          (resolveHead_delay producesB_hP fuel Γ body heq hfacts hd hfresh htb hNt.halts) hr (by omega)
      · rename_i selector _ first second heq
        split at h
        · rename_i hsel
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨a1, ha1, a2, ha2, hmerge⟩ := h
          rcases resolveHead_select producesB_hP fuel Γ body heq (beq_selector hsel) hfacts hd
              hfresh htb hNt.halts with hs | hs
          · exact mergeArities_left hmerge
              (force_ctor_suspension ih ha1 hd hsum hbud hlists hs hr (by omega))
          · exact mergeArities_right hmerge
              (force_ctor_suspension ih ha2 hd hsum hbud hlists hs hr (by omega))
        · cases h
      · cases h
    | Case scrut alts =>
      simp only [knownCtorAritiesCore] at h
      split at h
      · cases h
      · obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨Ns, w, tag, alt, fields, m, hNs, hs, hview, hget, hm, hrun⟩ :=
          case_dispatch_counted_bound hv
        obtain ⟨htlen, hidx⟩ := lowerTotalExprList_index htalts
        obtain ⟨a', ha'⟩ : ∃ a', alts[tag]? = some a' := by
          cases ha : alts[tag]? with
          | some a' => exact ⟨a', rfl⟩
          | none =>
            rw [List.getElem?_eq_none_iff] at ha
            have := (List.getElem?_eq_some_iff.mp hget).1
            omega
        have hlowa := hidx tag a' alt ha' hget
        have hfa' := freshInList_iff.mp hfresh.2 a' (List.mem_of_getElem? ha')
        have hlists_drop : ∀ (ps : List VarId), ps.length = fields.length →
            ListsHold anyList (dropListBinders ps L)
              (ps.reverse ++ env) (extendAll ρ fields) := by
          intro ps hplen
          have hdrop : dropEnv ps.reverse.length (extendAll ρ fields) = ρ := by
            have := dropEnv_extendAll ρ fields
            rwa [show fields.length = ps.reverse.length by simp; omega] at this
          have hLnames : ∀ y, (dropListBinders ps L).contains y = true →
              envLookupT ps.reverse y = none := by
            intro y hy
            obtain ⟨z, hz, hyz⟩ := List.contains_iff_exists_mem_beq.mp hy
            rw [envLookupT_congr hyz]
            exact envLookupT_reverse_none (dropListBinders_not_contains hz)
          exact listsHold_append_fresh ps.reverse (listsHold_filter _ hlists) hLnames hdrop
        have hlists_null :
            ListsHold anyList
              (addNullListBinder
                (match resolveHead fuel Γ scrut with
                  | .App (.Force (.Builtin .NullList)) (.Var listBinder) => some listBinder
                  | _ => none) [] L)
              env ρ := by
          cases hres : resolveHead fuel Γ scrut with
          | App sel arg =>
            cases sel with
            | Force sel' =>
              cases sel' with
              | Builtin b =>
                cases b <;> try exact hlists
                cases arg with
                | Var listBinder =>
                  dsimp only [addNullListBinder]
                  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
                  refine hlists.add (nullList_resolveHead_sound producesB_hP fuel Γ scrut hres
                    hfacts hd hfresh.1 hts hs.halts)
                | _ => exact hlists
              | _ => exact hlists
            | _ => exact hlists
          | _ => exact hlists
        have run_branch : ∀ (ar_b : List (Option Nat)) (k : Nat) (ps : List VarId) (res : Expr)
            (L' : List VarId),
            fields.length = k →
            stripLams k a' = some (ps, res) →
            ListsHold anyList L' (ps.reverse ++ env) (extendAll ρ fields) →
            knownCtorAritiesCore fuel (dropEnvFacts ps Γ) (dropSummaryFacts ps S) L' res = some ar_b →
            CtorMatches ar_b v := by
          intro ar_b k ps res L' hfl hstrip hL' hkca
          subst hfl
          exact alternative_ctor_case ih Γ S L' ar_b β a' ps res fields hstrip hkca hd hfacts
            hsum hbud hL' hfa' hlowa hrun (by omega)
        have err_absurd : (a' == .Error) = true → False := by
          intro herr
          have hae := eq_error_of_beq herr
          subst hae
          rw [lowerTotalExpr_error] at hlowa; cases hlowa
          exact compute_error_not_halts hrun
        split at h
        · rename_i hbool
          split at h
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨branchArs, hmap, hmerge⟩ := h
            obtain ⟨ar_b, har_mem, hfb⟩ := list_mapM_some_mem hmap a' (List.mem_of_getElem? ha')
            split at hfb
            · exact absurd (by assumption) err_absurd
            · have ⟨b, hb⟩ := knownBoolean_sound producesB_hP fuel Γ scrut hbool hfacts hd hfresh.1 hts hs.halts
              have hfl : fields.length = 0 := by
                rcases hview with h0 | ⟨c, _, h0, hc⟩
                · subst hb; cases h0
                · subst hb; cases h0; cases b <;> simp [constToTagAndFields] at hc <;>
                    obtain ⟨_, _, rfl⟩ := hc <;> rfl
              have hnil : fields = [] := List.eq_nil_of_length_eq_zero hfl
              subst hnil
              have hres := run_branch ar_b 0 [] a' _ rfl rfl (by simpa using hlists_null) (by
                rw [show dropEnvFacts [] Γ = Γ from List.filter_eq_self.mpr (fun _ _ => rfl),
                  show dropSummaryFacts [] S = S from List.filter_eq_self.mpr (fun _ _ => rfl)]
                exact hfb)
              exact mergeArityList_mem hmerge ar_b har_mem hres
          · cases h
        · split at h
          · rename_i hint
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨branchArs, hmap, hmerge⟩ := h
            obtain ⟨ar_b, har_mem, hfb⟩ := list_mapM_some_mem hmap a' (List.mem_of_getElem? ha')
            split at hfb
            · exact absurd (by assumption) err_absurd
            · have ⟨ni, hni⟩ := knownInteger_sound (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1)
                fuel Γ scrut hint hfacts hd hts hs.halts
              have hfl : fields.length = 0 := by
                rcases hview with h0 | ⟨c, _, h0, hc⟩
                · subst hni; cases h0
                · subst hni; cases h0; simp [constToTagAndFields] at hc
                  obtain ⟨_, _, _, rfl⟩ := hc; rfl
              have hnil : fields = [] := List.eq_nil_of_length_eq_zero hfl
              subst hnil
              have hres := run_branch ar_b 0 [] a' _ rfl rfl (by simpa using hlists) (by
                rw [show dropEnvFacts [] Γ = Γ from List.filter_eq_self.mpr (fun _ _ => rfl),
                  show dropSummaryFacts [] S = S from List.filter_eq_self.mpr (fun _ _ => rfl)]
                exact hfb)
              exact mergeArityList_mem hmerge ar_b har_mem hres
          · split at h
            · rename_i hlist
              split at h
              · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
                obtain ⟨branchArs, hmap, hmerge⟩ := h
                obtain ⟨ar_b, har_mem, hfb⟩ := list_mapM_some_mem hmap (a', tag)
                  (List.mk_mem_zipIdx_iff_getElem?.mpr ha')
                dsimp only at hfb
                split at hfb
                · exact absurd (by assumption) err_absurd
                · have hlv := knownListValue_sound fuel Γ L scrut hlist
                    (hfacts.mono (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1)) hlists hd hts hs.halts
                  have hfl : fields.length = if tag == 0 then 2 else 0 := by
                    rcases hview with h0 | ⟨c, _, h0, hc⟩
                    · subst h0; simp [ListShape.ListValue] at hlv
                    · subst h0
                      cases c <;> simp [ListShape.ListValue] at hlv <;>
                        simp [constToTagAndFields] at hc
                      all_goals
                        rename_i l
                        cases l <;> simp at hc <;> obtain ⟨rfl, rfl, rfl⟩ := hc <;> rfl
                  cases hst : stripLams (if tag == 0 then 2 else 0) a' with
                  | none => rw [hst] at hfb; cases hfb
                  | some pr =>
                    rw [hst] at hfb
                    obtain ⟨_, hblen⟩ := stripLams_spec _ _ _ _ hst
                    have hbase := hlists_drop pr.1 (by omega)
                    by_cases htag0 : tag = 0
                    · simp only [htag0, beq_self_eq_true, ↓reduceIte] at hfb hfl hst hblen
                      have hL' : ListsHold anyList
                          (addSecondBinder pr.1 (dropListBinders pr.1 L))
                          (pr.1.reverse ++ env) (extendAll ρ fields) := by
                        refine listsHold_secondBinder hbase ?_
                        intro p0 p1 hpeq
                        rw [hpeq] at hblen
                        rcases hview with rfl | ⟨c, _, rfl, hc⟩
                        · simp [ListShape.ListValue] at hlv
                        · cases c <;> simp [ListShape.ListValue] at hlv <;>
                            simp [constToTagAndFields] at hc
                          all_goals
                            rename_i l
                            cases l with
                            | nil => simp [htag0] at hc
                            | cons hd_c tl_c =>
                              simp at hc
                              obtain ⟨_, _, rfl⟩ := hc
                              exact ⟨_, _, rfl, by trivial⟩
                      exact mergeArityList_mem hmerge ar_b har_mem
                        (run_branch ar_b 2 pr.1 pr.2 _ hfl hst hL' hfb)
                    · have htag_f : (tag == 0) = false := beq_false_of_ne htag0
                      simp only [htag_f, Bool.false_eq_true, ↓reduceIte] at hfb hfl hst hblen
                      exact mergeArityList_mem hmerge ar_b har_mem
                        (run_branch ar_b 0 pr.1 pr.2 _ hfl hst hbase hfb)
              · cases h
            · split at h
              · rename_i hpair
                split at h
                · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
                  obtain ⟨branchArs, hmap, hmerge⟩ := h
                  obtain ⟨ar_b, har_mem, hfb⟩ := list_mapM_some_mem hmap a' (List.mem_of_getElem? ha')
                  split at hfb
                  · exact absurd (by assumption) err_absurd
                  · have ⟨a0, b0, hp0⟩ := constructorPair_sound
                      (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1)
                      fuel Γ scrut hpair hfacts hd hts hs.halts
                    have hfl : fields.length = 2 := by
                      rcases hview with h0 | ⟨c, _, h0, hc⟩
                      · subst hp0; cases h0
                      · subst hp0; cases h0; simp [constToTagAndFields] at hc
                        obtain ⟨_, _, rfl⟩ := hc; rfl
                    cases hst : stripLams 2 a' with
                    | none => rw [hst] at hfb; cases hfb
                    | some pr =>
                      rw [hst] at hfb
                      obtain ⟨_, hblen⟩ := stripLams_spec _ _ _ _ hst
                      have hbase := hlists_drop pr.1 (by omega)
                      have hL' : ListsHold anyList
                          (addSecondBinder pr.1 (dropListBinders pr.1 L))
                          (pr.1.reverse ++ env) (extendAll ρ fields) := by
                        refine listsHold_secondBinder hbase ?_
                        intro p0 p1 hpeq
                        rcases hview with h0 | ⟨c, _, h0, hc⟩
                        · subst hp0; cases h0
                        · subst hp0; cases h0; simp [constToTagAndFields] at hc
                          obtain ⟨_, _, rfl⟩ := hc
                          exact ⟨_, _, rfl, by trivial⟩
                      exact mergeArityList_mem hmerge ar_b har_mem
                        (run_branch ar_b 2 pr.1 pr.2 _ hfl hst hL' hfb)
                · cases h
              · cases hscr : knownCtorAritiesCore fuel Γ S L scrut with
                | none => rw [hscr] at h; cases h
                | some scrArs =>
                  rw [hscr] at h
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
                  obtain ⟨branchArs, hmap, hmerge⟩ := h
                  have hcm := ih Γ S L scrut scrArs β hscr hd hfacts hsum (hbud.le (by omega))
                    hlists hfresh.1 hts hs
                  obtain ⟨tag', fields', hw', htag'⟩ := hcm
                  have hfl : scrArs.getD tag none = some fields.length := by
                    rcases hview with rfl | ⟨c, _, h0, _⟩
                    · cases hw'; exact htag'
                    · subst hw'; cases h0
                  obtain ⟨ar_b, har_mem, hfb⟩ := list_mapM_some_mem hmap (a', tag)
                    (List.mk_mem_zipIdx_iff_getElem?.mpr ha')
                  dsimp only at hfb
                  rw [hfl] at hfb
                  dsimp only at hfb
                  split at hfb
                  · exact absurd (by assumption) err_absurd
                  · cases hst : stripLams fields.length a' with
                    | none => rw [hst] at hfb; cases hfb
                    | some pr =>
                      rw [hst] at hfb
                      obtain ⟨_, hblen⟩ := stripLams_spec _ _ _ _ hst
                      exact mergeArityList_mem hmerge ar_b har_mem
                        (run_branch ar_b fields.length pr.1 pr.2 _ rfl hst
                          (hlists_drop pr.1 (by omega)) hfb)
    | App f a =>
      simp only [knownCtorAritiesCore] at h
      have hsp : applicationSpine (f.App a) = applicationSpine.go (f.App a) [] := rfl
      obtain ⟨th, targs, hth, htargs, happ⟩ :=
        spine_lower (env := env) (f.App a) [] t [] hlow (MIR.lowerTotalExprList_nil env)
      obtain ⟨hfh, hfargs⟩ := spine_fresh (env := env) (f.App a) [] hfresh (by simp [freshInList])
      rw [← hsp] at hth htargs hfh hfargs
      generalize applicationSpine (f.App a) = sp at h hth htargs hfh hfargs
      obtain ⟨head, args⟩ := sp
      simp only at h hth htargs hfh hfargs
      change HaltsIn ρ (applySpineT t []) n v at hv
      rw [happ] at hv
      obtain ⟨Nh, wh, vals, Nc, hhead, hvlen, hargs, hchain, hNs⟩ := haltsIn_spine targs th hv
      have hNh : 1 ≤ Nh := by
        cases Nh with
        | zero => cases hhead
        | succ _ => omega
      obtain ⟨htlen, hidx⟩ := lowerTotalExprList_index htargs
      have checkPos : ∀ (body : Expr) (positions : List Nat),
          positions = ((List.range (resultParameters body).1.length).filter fun p =>
            match args[p]? with
            | some arg => knownListValue fuel Γ L arg
            | none => false) →
          ∀ p ∈ positions, ∀ va, vals[p]? = some va → ListShape.ListValue va := by
        intro body positions hpeq p hp va hva
        subst hpeq
        have hp_f := (List.mem_filter.mp hp).2
        cases harg : args[p]? with
        | none => rw [harg] at hp_f; cases hp_f
        | some arg =>
          rw [harg] at hp_f
          obtain ⟨ta, hta⟩ : ∃ ta, targs[p]? = some ta := by
            cases hta : targs[p]? with
            | none =>
              rw [List.getElem?_eq_none_iff] at hta
              have := (List.getElem?_eq_some_iff.mp harg).1
              omega
            | some ta => exact ⟨ta, rfl⟩
          obtain ⟨ma, _, hma⟩ := hargs p ta va hta hva
          exact knownListValue_sound fuel Γ L arg hp_f
            (hfacts.mono (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1))
            hlists hd (hidx p arg ta harg hta) hma.halts
      cases head with
      | Var binder =>
        dsimp only at h
        cases hsfind : S.find? (fun entry => entry.1 == binder) with
        | some entry =>
          rw [hsfind] at h
          dsimp only at h
          split at h
          · rename_i hcond
            cases h
            simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
            obtain ⟨hlen, hpos_all⟩ := hcond
            obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hth
            have hlk := halts_var hhead.halts
            have hmem := List.mem_of_find?_eq_some hsfind
            have hbeq : (entry.1 == binder) = true := by simpa using List.find?_some hsfind
            have hi' : envLookupT env entry.1 = some i := by rw [envLookupT_congr hbeq]; exact hi
            refine hsum entry hmem i hi' wh hlk vals (by omega) ?_ Nc v
              (Nat.le_trans (by omega) (hbud (entry.1, entry.2.1)
                (List.mem_map.mpr ⟨entry, hmem, rfl⟩) (by rw [hi']; rfl))) hchain
            intro p hp va hva
            have hp_f := hpos_all p hp
            cases harg : args[p]? with
            | none => rw [harg] at hp_f; cases hp_f
            | some arg =>
              rw [harg] at hp_f
              obtain ⟨ta, hta⟩ : ∃ ta, targs[p]? = some ta := by
                cases hta : targs[p]? with
                | none =>
                  rw [List.getElem?_eq_none_iff] at hta
                  have := (List.getElem?_eq_some_iff.mp harg).1
                  omega
                | some ta => exact ⟨ta, rfl⟩
              obtain ⟨ma, _, hma⟩ := hargs p ta va hta hva
              exact knownListValue_sound fuel Γ L arg hp_f
                (hfacts.mono (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1))
                hlists hd (hidx p arg ta harg hta) hma.halts
          · cases h
        | none =>
          rw [hsfind] at h
          dsimp only at h
          cases hf : Γ.find? (fun entry => entry.1 == binder) with
          | none => rw [hf] at h; cases h
          | some entry =>
            rw [hf] at h
            obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hth
            obtain ⟨w, k, _, _, hw, hp⟩ := hfacts binder entry i hf hi
            have hlk := halts_var hhead.halts
            rw [hw] at hlk; cases hlk
            obtain ⟨tr, m, htr, hm, _, hfr⟩ := hp
            obtain ⟨y, rhs⟩ := entry
            cases rhs with
            | Lam p b =>
              dsimp only at h
              split at h
              · rename_i hlen
                simp only [beq_iff_eq] at hlen
                exact lam_ctor_case_opaque ih Γ S L arities β (env := env.drop k) p b _ _ vals rfl
                  (by simp only [resultParameters, List.length_cons] at hlen ⊢; omega) h
                  (hd.drop k) (hfacts.drop hd k) (hsum.drop hd k) (hbud.drop hd k)
                  (hlists.drop hd k) hfr htr hm hchain (by omega)
              · cases h
            | Fix recursive body =>
              dsimp only at h
              split at h
              · rename_i hcond
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
                  beq_iff_eq] at hcond
                split at h
                · cases h
                  have hloop := fixAritiesLoop_sound (by assumption)
                  exact fix_ctor_case ih Γ S L arities β (env := env.drop k) recursive body _ _ []
                    args vals rfl hcond.1.1 hcond.2 (fun _ hp => by cases hp)
                    (by simpa using hloop) (hd.drop k) (hfacts.drop hd k) (hsum.drop hd k)
                    (hbud.drop hd k) (hlists.drop hd k) hfr htr hm (by omega) hchain (by omega)
                · split at h
                  · have hloop := fixAritiesLoop_sound h
                    exact fix_ctor_case ih Γ S L arities β (env := env.drop k) recursive body _ _
                      _ args vals rfl hcond.1.1 hcond.2 (checkPos body _ rfl) hloop
                      (hd.drop k) (hfacts.drop hd k) (hsum.drop hd k) (hbud.drop hd k)
                      (hlists.drop hd k) hfr htr hm (by omega) hchain (by omega)
                  · cases h
              · cases h
            | _ => simp at h
      | Fix recursive body =>
        dsimp only at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            beq_iff_eq] at hcond
          split at h
          · cases h
            have hloop := fixAritiesLoop_sound (by assumption)
            exact fix_ctor_case ih Γ S L arities β recursive body _ _ [] args vals rfl hcond.1.1
              hcond.2 (fun _ hp => by cases hp) (by simpa using hloop) hd hfacts hsum hbud hlists
              hfh hth hhead (by omega) hchain (by omega)
          · split at h
            · have hloop := fixAritiesLoop_sound h
              exact fix_ctor_case ih Γ S L arities β recursive body _ _ _ args vals rfl hcond.1.1
                hcond.2 (checkPos body _ rfl) hloop hd hfacts hsum hbud hlists hfh hth hhead (by omega)
                hchain (by omega)
            · cases h
        · cases h
      | Lam binder body =>
        dsimp only at h
        split at h
        · rename_i hlen
          simp only [beq_iff_eq] at hlen
          exact lam_ctor_case_opaque ih Γ S L arities β binder body _ _ vals rfl
            (by simp only [resultParameters, List.length_cons] at hlen ⊢; omega) h hd hfacts hsum hbud
            hlists hfh hth hhead hchain (by omega)
        · cases h
      | _ => simp at h
    | Lam _ _ | Fix _ _ | Delay _ | Lit _ | Builtin _ => simp [knownCtorAritiesCore] at h

theorem knownCtorArities_sound (fuel : Nat) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List (Option Nat))) (e : Expr)
    (arities : List (Option Nat)) (β : Budget) {env : List VarId} {ρ : CekEnv}
    {t : Term} {n : Nat} {v : CekValue}
    (h : knownCtorArities fuel Γ S e = some arities) (hd : EnvDistinct env)
    (hfacts : FactsHold (ProducesB (cKeys (S.map fun (x, n, ars) => (x, n, [], ars))) β) Γ env ρ)
    (hsum : CtorSummariesHold (S.map fun (x, n, ars) => (x, n, [], ars)) env ρ β)
    (hbud : WithinBudget (cKeys (S.map fun (x, n, ars) => (x, n, [], ars))) env β n)
    (hfresh : freshIn env e = true) (hlow : lowerTotalExpr env e = some t) (hv : HaltsIn ρ t n v) :
    CtorMatches arities v := by
  unfold knownCtorArities at h
  exact knownCtorAritiesCore_sound fuel Γ (S.map fun (x, n, ars) => (x, n, [], ars)) [] e arities β
    h hd hfacts hsum hbud (ListsHold.nil env ρ) hfresh hlow hv

theorem knownCtorArities_sound_empty (Γ : List (VarId × Expr)) (e : Expr)
    (arities : List (Option Nat)) {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue}
    (h : knownCtorArities 64 Γ [] e = some arities) (hfacts : FactsHold PF Γ env ρ)
    (hd : EnvDistinct env) (hfresh : freshIn env e = true)
    (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    CtorMatches arities v := by
  obtain ⟨m, hm⟩ := hv
  exact knownCtorAritiesCore_sound 64 Γ [] [] e arities (fun _ => 0) h hd
    (hfacts.mono (producesB_nil PF_hP _)) (fun _ he => by cases he) (fun _ he => by cases he)
    (ListsHold.nil env ρ) hfresh hlow hm

/-! ## Part 3: Planning, freshness, and lowering helpers -/

omit sv in
theorem tryPlanRecCase_some {Γ : List (VarId × Expr)} {s : Expr} {innerAlts outerAlts : List Expr}
    {actions : List AltAction} (h : tryPlanRecCase Γ s innerAlts outerAlts = some actions) :
    ∃ arities, knownCtorArities 64 Γ [] s = some arities ∧
      planRecAlts Γ arities outerAlts 0 innerAlts = some actions := by
  unfold tryPlanRecCase at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨arities, har, actions', hpa, hif⟩ := h
    split at hif
    · cases hif
      exact ⟨arities, har, hpa⟩
    · cases hif

omit sv in
theorem planRecAlts_length : ∀ {Γ : List (VarId × Expr)} {arities : List (Option Nat)}
    {outerAlts : List Expr} {tag : Nat} {alts : List Expr} {actions : List AltAction},
    planRecAlts Γ arities outerAlts tag alts = some actions → actions.length = alts.length
  | _, _, _, _, [], actions, h => by simp [planRecAlts] at h; subst h; rfl
  | Γ, arities, outerAlts, tag, alt :: rest, actions, h => by
    simp only [planRecAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨action, _, restActions, hrest, hsome⟩ := h
    cases hsome
    simp [planRecAlts_length hrest]

omit sv in
theorem planRecAlts_getElem? : ∀ {Γ : List (VarId × Expr)} {arities : List (Option Nat)}
    {outerAlts : List Expr} {base : Nat} {alts : List Expr} {actions : List AltAction},
    planRecAlts Γ arities outerAlts base alts = some actions →
    ∀ j alt action, alts[j]? = some alt → actions[j]? = some action →
      planRecAlt Γ arities outerAlts (base + j) alt = some action
  | _, _, _, _, [], _, _, j, _, _, ha, _ => by simp at ha
  | Γ, arities, outerAlts, base, a :: rest, actions, h, 0, alt, action, ha, hact => by
    simp only [planRecAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨act0, hp0, restAct, _, hsome⟩ := h
    cases hsome
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hact
    subst ha hact
    simpa using hp0
  | Γ, arities, outerAlts, base, a :: rest, actions, h, j + 1, alt, action, ha, hact => by
    simp only [planRecAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, restAct, hrest, hsome⟩ := h
    cases hsome
    have := planRecAlts_getElem? hrest j alt action (by simpa using ha) (by simpa using hact)
    rwa [show base + 1 + j = base + (j + 1) by omega] at this

theorem planRecAlt_fresh {Γ : List (VarId × Expr)} {arities : List (Option Nat)}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction} {env : List VarId}
    (hp : planRecAlt Γ arities outerAlts tag alt = some action)
    (halt : freshIn env alt = true) (houter : freshInList env outerAlts = true) :
    freshIn env (actionExpr outerAlts action) = true := by
  unfold planRecAlt at hp
  split at hp
  · cases hp; simp [actionExpr, freshIn]
  · split at hp
    · cases hp; simpa [actionExpr] using halt
    · cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr =>
        rw [hres] at hp; cases hp
        exact resolveConstOuterAlt_fresh hres houter
      | none =>
        rw [hres] at hp; cases hp
        simpa [actionExpr, lambdas, freshIn, Bool.and_eq_true] using ⟨halt, houter⟩
    · split at hp
      · rename_i binders body hstrip
        split at hp
        · rename_i hcond
          cases hp
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
          refine freshIn_lambdas_with halt ?_
          simp only [freshIn, Bool.and_eq_true]
          refine ⟨((freshIn_lambdas binders body env).mp halt).2, ?_⟩
          have hf1 : freshInList binders.reverse outerAlts = true := by
            simpa [freshInExprList_eq_freshInList] using hcond.2
          exact freshInList_append outerAlts hf1 houter
        · cases hp
      · cases hp

theorem planRecAlts_fresh {Γ : List (VarId × Expr)} {arities : List (Option Nat)}
    {outerAlts : List Expr} {env : List VarId} (houter : freshInList env outerAlts = true) :
    ∀ {base : Nat} {alts : List Expr} {actions : List AltAction},
      planRecAlts Γ arities outerAlts base alts = some actions →
      freshInList env alts = true →
      freshInList env (actions.map (actionExpr outerAlts)) = true
  | _, [], actions, hp, _ => by
    simp [planRecAlts] at hp; subst hp; simp [freshInList]
  | base, alt :: rest, actions, hp, halt => by
    simp only [planRecAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨action, hact, restActions, hrest, hsome⟩ := hp
    cases hsome
    simp only [freshInList, Bool.and_eq_true] at halt
    simp only [List.map_cons, freshInList, Bool.and_eq_true]
    exact ⟨planRecAlt_fresh hact halt.1 houter, planRecAlts_fresh houter hrest halt.2⟩

theorem planRecAlt_lower {Γ : List (VarId × Expr)} {arities : List (Option Nat)}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction}
    {env : List VarId} {talt : Term} {touter : List Term}
    (hp : planRecAlt Γ arities outerAlts tag alt = some action)
    (halt : lowerTotalExpr env alt = some talt)
    (houter : MIR.lowerTotalExprList env outerAlts = some touter) :
    ∃ tnew, lowerTotalExpr env (actionExpr outerAlts action) = some tnew := by
  unfold planRecAlt at hp
  split at hp
  · cases hp; exact ⟨.Error, lowerTotalExpr_error env⟩
  · split at hp
    · cases hp; exact ⟨talt, halt⟩
    · cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr =>
        rw [hres] at hp; cases hp
        obtain ⟨tres, htres, _⟩ := resolveConstOuterAlt_lower hres houter
        exact ⟨tres, htres⟩
      | none =>
        rw [hres] at hp; cases hp
        refine ⟨.Case talt touter, ?_⟩
        simp only [actionExpr, lambdas]
        rw [MIR.lowerTotalExpr_case_of_list, halt, houter]; rfl
    · split at hp
      · rename_i binders body hstrip
        split at hp
        · rename_i hcond
          cases hp
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨rfl, _⟩ := stripLams_spec _ _ _ _ hstrip
          obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
          obtain ⟨touter', htouter'⟩ := lowerTotalExprList_append_unused binders houter hcond.1
          refine ⟨lamsT binders.length (.Case tb touter'), ?_⟩
          simp only [actionExpr]
          rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb, htouter']; rfl
        · cases hp
      · cases hp

theorem planRecAlts_lower {Γ : List (VarId × Expr)} {arities : List (Option Nat)}
    {outerAlts : List Expr} {env : List VarId} {touter : List Term}
    (houter : MIR.lowerTotalExprList env outerAlts = some touter) :
    ∀ {base : Nat} {alts : List Expr} {actions : List AltAction} {talts : List Term},
      planRecAlts Γ arities outerAlts base alts = some actions →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ tnew, MIR.lowerTotalExprList env (actions.map (actionExpr outerAlts)) = some tnew
  | _, [], actions, talts, hp, htalts => by
    simp [planRecAlts] at hp; subst hp
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    exact ⟨[], MIR.lowerTotalExprList_nil env⟩
  | base, alt :: rest, actions, talts, hp, htalts => by
    simp only [planRecAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨action, hact, restActions, hrest, hsome⟩ := hp
    cases hsome
    rw [MIR.lowerTotalExprList_cons] at htalts
    cases ha : lowerTotalExpr env alt with
    | none => rw [ha] at htalts; cases htalts
    | some talt =>
      cases htr : MIR.lowerTotalExprList env rest with
      | none => rw [ha, htr] at htalts; cases htalts
      | some trest =>
        rw [ha, htr] at htalts; cases htalts
        obtain ⟨tnew0, hnew0⟩ := planRecAlt_lower hact ha houter
        obtain ⟨tnewRest, hnewRest⟩ := planRecAlts_lower houter hrest htr
        refine ⟨tnew0 :: tnewRest, ?_⟩
        rw [List.map_cons, MIR.lowerTotalExprList_cons, hnew0, hnewRest]; rfl

def recActionFactsOk (Γ : List (VarId × Expr)) : AltAction → Prop
  | .push binders _ Γ' => Γ' = dropEnvFacts binders Γ
  | _ => True

omit sv in
theorem planRecAlt_facts_spec {Γ : List (VarId × Expr)} {arities : List (Option Nat)}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction}
    (hp : planRecAlt Γ arities outerAlts tag alt = some action) :
    recActionFactsOk Γ action := by
  unfold planRecAlt at hp
  split at hp
  · cases hp; trivial
  · split at hp
    · cases hp; trivial
    · cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr => rw [hres] at hp; cases hp; trivial
      | none =>
        rw [hres] at hp; cases hp
        simp only [recActionFactsOk, dropEnvFacts]
        exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
    · split at hp
      · split at hp
        · cases hp; rfl
        · cases hp
      · cases hp

theorem pushRecOuterCase_fresh :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (expr : Expr) (outerAlts : List Expr)
      (env : List VarId),
      freshIn env (.Case expr outerAlts) = true →
      freshIn env (pushRecOuterCase fuel Γ expr outerAlts) = true
  | 0, _, _, _, _, h => by simpa [pushRecOuterCase] using h
  | fuel + 1, Γ, expr, outerAlts, env, h => by
    cases expr with
    | Case s innerAlts =>
      dsimp only [pushRecOuterCase]
      cases hplan : tryPlanRecCase Γ s innerAlts outerAlts with
      | none => exact h
      | some actions =>
        obtain ⟨arities, _, hpa⟩ := tryPlanRecCase_some hplan
        simp only [freshIn, Bool.and_eq_true] at h
        obtain ⟨⟨hfs, hfinner⟩, hfouter⟩ := h
        have hact_fresh : ∀ {base : Nat} {alts : List Expr} {acts : List AltAction},
            planRecAlts Γ arities outerAlts base alts = some acts →
            freshInList env alts = true →
            ∀ a ∈ acts, freshIn env (match a with
              | .error => .Error
              | .keep alt => alt
              | .resolve _ res => res
              | .push binders body Γ' => lambdas binders (pushRecOuterCase fuel Γ' body outerAlts)) = true := by
          intro base alts acts hpa' hfa a ha
          induction alts generalizing base acts a with
          | nil => simp [planRecAlts] at hpa'; subst hpa'; cases ha
          | cons alt rest ih =>
            simp only [planRecAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hpa'
            obtain ⟨act0, hp0, restActs, hrest, hsome⟩ := hpa'
            cases hsome
            simp only [freshInList, Bool.and_eq_true] at hfa
            rcases List.mem_cons.mp ha with rfl | ha
            · have hstep := planRecAlt_fresh hp0 hfa.1 hfouter
              cases a with
              | error => simpa [actionExpr] using hstep
              | keep k => simpa [actionExpr] using hstep
              | resolve idx res => simpa [actionExpr] using hstep
              | push binders body Γ' =>
                simp only [actionExpr] at hstep
                obtain ⟨hpre, hbody⟩ := (freshIn_lambdas binders (.Case body outerAlts) env).mp hstep
                exact (freshIn_lambdas binders _ env).mpr ⟨hpre, pushRecOuterCase_fresh fuel Γ' body outerAlts _ hbody⟩
            · exact ih hrest hfa.2 a ha
        have hpushed_fresh : freshIn env (.Case s (actions.map fun action =>
            match action with
            | .error => .Error
            | .keep alt => alt
            | .resolve _ res => res
            | .push binders body Γ' => lambdas binders (pushRecOuterCase fuel Γ' body outerAlts))) = true := by
          simp only [freshIn, Bool.and_eq_true]
          refine ⟨hfs, ?_⟩
          rw [freshInList_iff]
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact hact_fresh hpa hfinner a ha
        cases s with
        | Case s0 inner0 =>
          exact pushRecOuterCase_fresh fuel Γ (.Case s0 inner0) _ env hpushed_fresh
        | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
        | Constr _ _ | Let _ _ => exact hpushed_fresh
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Let _ _ => exact h

omit sv in
theorem recCaseBinds_fresh_aux (body : Expr)
    (hb : ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
      freshIn env' body = true → freshIn env' (recCaseWalk Γ' body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
        freshIn env' b.2.1 = true → freshIn env' (recCaseWalk Γ' b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (recCaseBinds Γ bindings).1
          (recCaseWalk (recCaseBinds Γ bindings).2 body)) = true
  | [], _, Γ, env, h => by
    rw [recCaseBinds.eq_1]
    rw [freshIn_let_nil] at h ⊢
    exact hb Γ env h
  | (binder, rhs, erased) :: rest, hr, Γ, env, h => by
    rw [recCaseBinds.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hfr, hxb⟩, hrest⟩ := h
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxb⟩,
      recCaseBinds_fresh_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, recCaseWalk Γ rhs) :: dropEnvFact binder Γ) (binder :: env) hrest⟩

theorem recCaseWalk_fresh :
    ∀ (expr : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env expr = true → freshIn env (recCaseWalk Γ expr) = true
  | .Var _, _, _, h => by rw [recCaseWalk.eq_1]; exact h
  | .Lit _, _, _, h => by rw [recCaseWalk.eq_2]; exact h
  | .Builtin _, _, _, h => by rw [recCaseWalk.eq_3]; exact h
  | .Error, _, _, h => by rw [recCaseWalk.eq_4]; exact h
  | .Lam binder body, Γ, env, h => by
    rw [recCaseWalk.eq_5]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, recCaseWalk_fresh body (dropEnvFact binder Γ) (binder :: env) h.2⟩
  | .Fix binder body, Γ, env, h => by
    rw [recCaseWalk.eq_6]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, recCaseWalk_fresh body (dropEnvFact binder Γ) (binder :: env) h.2⟩
  | .App f a, Γ, env, h => by
    rw [recCaseWalk.eq_7]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨recCaseWalk_fresh f Γ env h.1, recCaseWalk_fresh a Γ env h.2⟩
  | .Force body, Γ, env, h => by
    rw [recCaseWalk.eq_8]
    simp only [freshIn] at h ⊢
    exact recCaseWalk_fresh body Γ env h
  | .Delay body, Γ, env, h => by
    rw [recCaseWalk.eq_9]
    simp only [freshIn] at h ⊢
    exact recCaseWalk_fresh body Γ env h
  | .Constr tag fields, Γ, env, h => by
    rw [recCaseWalk.eq_10]
    simp only [freshIn] at h ⊢
    rw [freshInList_iff] at h ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact recCaseWalk_fresh c Γ env (h c hc)
  | .Let bindings body, Γ, env, h => by
    rw [recCaseWalk.eq_11]
    exact recCaseBinds_fresh_aux body (fun Γ' env' hf' => recCaseWalk_fresh body Γ' env' hf')
      bindings (fun b hb Γ' env' hf' => recCaseWalk_fresh b.2.1 Γ' env' hf') Γ env h
  | .Case scrutinee alternatives, Γ, env, h => by
    rw [recCaseWalk.eq_12]
    simp only [freshIn, Bool.and_eq_true] at h
    refine pushRecOuterCase_fresh 32 Γ _ _ env ?_
    simp only [freshIn, Bool.and_eq_true]
    refine ⟨recCaseWalk_fresh scrutinee Γ env h.1, ?_⟩
    rw [freshInList_iff]
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨alt, halt, rfl⟩ := hy
    exact recCaseWalk_fresh alt Γ env (freshInList_iff.mp h.2 alt halt)
termination_by expr => exprSize expr
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Part 4: Step soundness and walk soundness -/

theorem planRecAlt_dispatch {Γ : List (VarId × Expr)} {s : Expr} {arities : List (Option Nat)}
    {outerAlts : List Expr} {tag : Nat} {alt : Expr} {action : AltAction}
    {env : List VarId} {ρ : CekEnv} {π : Stack} {ts talt tnew : Term} {touter : List Term}
    {w : CekValue} {fields : List CekValue}
    (hs_ar : knownCtorArities 64 Γ [] s = some arities)
    (hp : planRecAlt Γ arities outerAlts tag alt = some action)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (hfs : freshIn env s = true)
    (hts : lowerTotalExpr env s = some ts) (hw : Halts ρ ts w)
    (hcf : CaseFields w tag fields)
    (halt : lowerTotalExpr env alt = some talt)
    (hnew : lowerTotalExpr env (actionExpr outerAlts action) = some tnew)
    (houter : MIR.lowerTotalExprList env outerAlts = some touter)
    (henv : EnvWellFormed env.length ρ) (hlenv : env.length ≤ ρ.length)
    (hfields : ValueListWellFormed fields) (hπ : StackWellFormed π) :
    ObsRefines (.compute (fields.map Frame.applyArg ++ .caseScrutinee touter ρ :: π) ρ talt)
      (.compute (fields.map Frame.applyArg ++ π) ρ tnew) := by
  have hcm := knownCtorArities_sound_empty Γ s arities hs_ar hF hd hfs hts hw
  obtain ⟨tag', fields', hw', htag'⟩ := hcm
  have har_tag : arities.getD tag none = some fields.length := by
    rcases hcf with rfl | ⟨c, _, h0, _⟩
    · cases hw'; exact htag'
    · subst hw'; cases h0
  unfold planRecAlt at hp
  split at hp
  · rename_i herr
    have halterr : alt = .Error := eq_error_of_beq herr
    subst halterr
    cases hp
    rw [lowerTotalExpr_error] at halt
    simp only [actionExpr, lowerTotalExpr_error] at hnew
    cases halt; cases hnew
    exact obsRefines_of_steps 1 1 (obsRefines_refl _)
  · rw [har_tag] at hp
    split at hp
    · contradiction
    · rename_i hfl
      have hnil : fields = [] := List.eq_nil_of_length_eq_zero (by injection hfl)
      subst hnil
      cases hres : resolveConstOuterAlt outerAlts alt with
      | some pr =>
        rw [hres] at hp; cases hp
        exact resolveConstOuterAlt_steps hres halt hnew houter
      | none =>
        rw [hres] at hp; cases hp
        simp only [actionExpr, lambdas] at hnew
        rw [MIR.lowerTotalExpr_case_of_list, halt, houter] at hnew
        cases hnew
        exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl) (obsRefines_refl _)
    · rename_i k _ hk_eq
      have hfl : fields.length = k := by injection hk_eq
      split at hp
      · rename_i binders body hstrip
        split at hp
        · rename_i hcond
          cases hp
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨rfl, hblen⟩ := stripLams_spec _ _ _ _ hstrip
          obtain ⟨tb, htb, rfl⟩ := lower_lambdas halt
          simp only [actionExpr] at hnew
          rw [lowerTotalExpr_lambdas, MIR.lowerTotalExpr_case_of_list, htb] at hnew
          cases htouter' : MIR.lowerTotalExprList (binders.reverse ++ env) outerAlts with
          | none => rw [htouter'] at hnew; cases hnew
          | some touter' =>
            rw [htouter'] at hnew; cases hnew
            exact caseOfCase_telescope_refines (by omega) hcond.1
              ⟨tb, htb, rfl, touter', htouter', rfl⟩ houter henv hlenv hfields hπ
        · cases hp
      · cases hp

theorem recCase_step_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s : Expr} {innerAlts outerAlts : List Expr} {actions : List AltAction}
    (hplan : tryPlanRecCase Γ s innerAlts outerAlts = some actions) :
    FactRel G PF Γ (.Case (.Case s innerAlts) outerAlts)
      (.Case s (actions.map (actionExpr outerAlts))) := by
  obtain ⟨arities, hs_ar, hpa⟩ := tryPlanRecCase_some hplan
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfs, hfinner⟩, hfouter⟩ := hfresh
  obtain ⟨tc, touter, htc, houter, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts, tinner, hts, htinner, rfl⟩ := lowerTotalExpr_case_some htc
  obtain ⟨tnewInner, htnewInner⟩ := planRecAlts_lower houter hpa htinner
  refine ⟨.Case ts tnewInner, by rw [MIR.lowerTotalExpr_case_of_list, hts, htnewInner]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_steps 2 1 ?_
  apply obsRefines_of_continuation
  intro w hw
  have hwwf := halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt hts) hw
  have hlen_tinner : tnewInner.length = tinner.length := by
    obtain ⟨l₁, _⟩ := lowerTotalExprList_index htinner
    obtain ⟨l₂, _⟩ := lowerTotalExprList_index htnewInner
    have l₃ := planRecAlts_length hpa
    rw [l₁, l₂, List.length_map, l₃]
  have dispatch : ∀ (tag : Nat) (fields : List CekValue),
      CaseFields w tag fields → ValueListWellFormed fields →
      ObsRefines
        (match tinner[tag]? with
          | some alt => State.compute (fields.map Frame.applyArg ++ .caseScrutinee touter ρ :: π) ρ alt
          | none => .error)
        (match tnewInner[tag]? with
          | some alt => State.compute (fields.map Frame.applyArg ++ π) ρ alt
          | none => .error) := by
    intro tag fields hcf hfields
    cases hti : tinner[tag]? with
    | none =>
      have hni : tnewInner[tag]? = none := by
        rw [List.getElem?_eq_none_iff] at hti ⊢; omega
      rw [hni]
      exact obsRefines_refl _
    | some talt =>
      obtain ⟨tnewAlt, htni⟩ : ∃ tnewAlt, tnewInner[tag]? = some tnewAlt := by
        cases h : tnewInner[tag]? with
        | some x => exact ⟨x, rfl⟩
        | none =>
          rw [List.getElem?_eq_none_iff] at h
          have := (List.getElem?_eq_some_iff.mp hti).1; omega
      rw [htni]
      obtain ⟨lt₁, hidx₁⟩ := lowerTotalExprList_index htinner
      obtain ⟨lt₂, hidx₂⟩ := lowerTotalExprList_index htnewInner
      obtain ⟨alt, halt_get⟩ : ∃ alt, innerAlts[tag]? = some alt := by
        cases h : innerAlts[tag]? with
        | some x => exact ⟨x, rfl⟩
        | none => rw [List.getElem?_eq_none_iff] at h; have := (List.getElem?_eq_some_iff.mp hti).1; omega
      obtain ⟨action, hact_get⟩ : ∃ action, actions[tag]? = some action := by
        cases h : actions[tag]? with
        | some x => exact ⟨x, rfl⟩
        | none =>
          rw [List.getElem?_eq_none_iff] at h
          have := (List.getElem?_eq_some_iff.mp htni).1
          rw [List.length_map] at lt₂; omega
      have hnew_get : (actions.map (actionExpr outerAlts))[tag]? = some (actionExpr outerAlts action) := by
        rw [List.getElem?_map, hact_get]; rfl
      have hp_tag := planRecAlts_getElem? hpa tag alt action halt_get hact_get
      rw [Nat.zero_add] at hp_tag
      exact planRecAlt_dispatch hs_ar hp_tag hF hd hfs hts hw hcf
        (hidx₁ tag alt talt halt_get hti) (hidx₂ tag _ tnewAlt hnew_get htni)
        houter henv hlen hfields hπ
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
      simp only [hlen_tinner]
      split
      · exact obsRefines_refl _
      · have hvcon := constToTagAndFields_fields_vcon c
        rw [hc] at hvcon
        exact dispatch tag fields (.inr ⟨c, numCtors, rfl, hc⟩) (valueListWellFormed_map_vcon hvcon)
  | VLam _ _ | VDelay _ _ | VBuiltin _ _ _ => exact obsRefines_refl _

theorem FactRel.filter {G : VarId → Prop} {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} (keep : VarId → Bool)
    (congr : ∀ x y, (x == y) = true → keep x = keep y)
    {e e' : Expr} (h : FactRel G P (Γ.filter fun entry => keep entry.1) e e') :
    FactRel G P Γ e e' := by
  intro env t hG hd hfresh hk hs hlow
  have hk' : KeysBound (Γ.filter fun entry => keep entry.1) env := fun entry hmem =>
    hk entry (filter_mem entry hmem)
  have hs' : FactsScoped (Γ.filter fun entry => keep entry.1) env :=
    fun x entry i hf hl => hs x entry i (find?_filter_key keep congr x Γ hf) hl
  obtain ⟨t', ht', hr⟩ := h env t hG hd hfresh hk' hs' hlow
  exact ⟨t', ht', hr.mono fun ρ hF => hF.filter keep congr⟩

theorem pushRecOuterCase_alts_rel {fuel : Nat} {Γ : List (VarId × Expr)}
    {outerAlts : List Expr}
    (ih : ∀ Γ' body, FactRel (fun _ => True) PF Γ' (.Case body outerAlts)
      (pushRecOuterCase fuel Γ' body outerAlts)) :
    ∀ {acts : List AltAction},
      (∀ a ∈ acts, recActionFactsOk Γ a) →
      ListRel (FactRel (fun _ => True) PF Γ)
        (acts.map (actionExpr outerAlts))
        (acts.map fun a => match a with
          | .error => .Error
          | .keep alt => alt
          | .resolve _ res => res
          | .push binders body Γ' => lambdas binders (pushRecOuterCase fuel Γ' body outerAlts))
  | [], _ => trivial
  | a :: rest, h => by
    refine ⟨?_, pushRecOuterCase_alts_rel ih fun b hb => h b (.tail _ hb)⟩
    have h0 := h a (.head _)
    cases a with
    | error => exact FactRel.refl _ _ _ _
    | keep alt => exact FactRel.refl _ _ _ _
    | resolve idx res => exact FactRel.refl _ _ _ _
    | push binders body Γ' =>
      simp only [recActionFactsOk] at h0
      rw [h0]
      refine FactRel.lambdas binders (fun _ _ => trivial) ?_
      refine FactRel.filter (fun y => !binders.contains y)
        (fun x y hxy => by simp only [contains_congr hxy]) ?_
      exact ih (dropEnvFacts binders Γ) body

theorem pushRecOuterCase_factRel :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (expr : Expr) (outerAlts : List Expr),
      FactRel (fun _ => True) PF Γ (.Case expr outerAlts) (pushRecOuterCase fuel Γ expr outerAlts)
  | 0, Γ, expr, outerAlts => by simpa [pushRecOuterCase] using FactRel.refl _ _ _ _
  | fuel + 1, Γ, expr, outerAlts => by
    cases expr with
    | Case s innerAlts =>
      dsimp only [pushRecOuterCase]
      cases hplan : tryPlanRecCase Γ s innerAlts outerAlts with
      | none => exact FactRel.refl _ _ _ _
      | some actions =>
        obtain ⟨arities, _, hpa⟩ := tryPlanRecCase_some hplan
        have hstep := recCase_step_factRel (G := fun _ => True) hplan
        have hfresh : ∀ env, (∀ y ∈ env, True) →
            freshIn env (.Case (.Case s innerAlts) outerAlts) = true →
            freshIn env (.Case s (actions.map (actionExpr outerAlts))) = true := by
          intro env _ hf
          simp only [freshIn, Bool.and_eq_true] at hf ⊢
          exact ⟨hf.1.1, planRecAlts_fresh hf.2 hpa hf.1.2⟩
        have hmid : FactRel (fun _ => True) PF Γ (.Case (.Case s innerAlts) outerAlts)
            (.Case s (actions.map fun action => match action with
              | .error => .Error
              | .keep alt => alt
              | .resolve _ res => res
              | .push binders body Γ' => lambdas binders (pushRecOuterCase fuel Γ' body outerAlts))) := by
          refine hstep.trans ?_ hfresh
          refine FactRel.case (FactRel.refl _ _ _ s) ?_
          refine pushRecOuterCase_alts_rel (fun Γ' body => pushRecOuterCase_factRel fuel Γ' body outerAlts) ?_
          intro a ha
          obtain ⟨j, hj_lt, hj⟩ := List.mem_iff_getElem.mp ha
          obtain ⟨alt, halt⟩ : ∃ alt, innerAlts[j]? = some alt := by
            cases h : innerAlts[j]? with
            | some alt => exact ⟨alt, rfl⟩
            | none =>
              rw [List.getElem?_eq_none_iff] at h
              rw [planRecAlts_length hpa] at hj_lt; omega
          have hp := planRecAlts_getElem? hpa j alt a halt (by rw [List.getElem?_eq_getElem hj_lt, hj])
          rw [Nat.zero_add] at hp
          exact planRecAlt_facts_spec hp
        cases s with
        | Case s0 inner0 =>
          refine hmid.trans (pushRecOuterCase_factRel fuel Γ (.Case s0 inner0) _) ?_
          intro env _ hf
          simp only [freshIn, Bool.and_eq_true] at hf ⊢
          obtain ⟨⟨hfs, hfinner⟩, hfouter⟩ := hf
          refine ⟨hfs, ?_⟩
          rw [freshInList_iff]
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          obtain ⟨j, hj_lt, hj⟩ := List.mem_iff_getElem.mp ha
          obtain ⟨alt, halt⟩ : ∃ alt, innerAlts[j]? = some alt := by
            cases h : innerAlts[j]? with
            | some alt => exact ⟨alt, rfl⟩
            | none =>
              rw [List.getElem?_eq_none_iff] at h
              rw [planRecAlts_length hpa] at hj_lt; omega
          have hp := planRecAlts_getElem? hpa j alt a halt (by rw [List.getElem?_eq_getElem hj_lt, hj])
          rw [Nat.zero_add] at hp
          have hfa_j : freshIn env alt = true :=
            freshInList_iff.mp hfinner alt (List.mem_of_getElem? halt)
          have hstep' := planRecAlt_fresh hp hfa_j hfouter
          cases a with
          | error => simpa [actionExpr] using hstep'
          | keep k => simpa [actionExpr] using hstep'
          | resolve idx res => simpa [actionExpr] using hstep'
          | push binders body Γ' =>
            simp only [actionExpr] at hstep'
            obtain ⟨hpre, hbody⟩ := (freshIn_lambdas binders (.Case body outerAlts) env).mp hstep'
            exact (freshIn_lambdas binders _ env).mpr ⟨hpre, pushRecOuterCase_fresh fuel Γ' body outerAlts _ hbody⟩
        | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
        | Constr _ _ | Let _ _ => exact hmid
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Let _ _ => exact FactRel.refl _ _ _ _

theorem recCaseBinds_factRel_aux (body : Expr)
    (hb : ∀ Γ' : List (VarId × Expr), FactRel (fun _ => True) PF Γ' body (recCaseWalk Γ' body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ' : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ' b.2.1 (recCaseWalk Γ' b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (recCaseBinds Γ bindings).1
            (recCaseWalk (recCaseBinds Γ bindings).2 body))
  | [], _, Γ => by
    rw [recCaseBinds.eq_1]
    exact ((hb Γ).congr_left
      (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (binder, rhs, erased) :: rest, hr, Γ => by
    rw [recCaseBinds.eq_2]
    simp only []
    have ih := recCaseBinds_factRel_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((binder, recCaseWalk Γ rhs) :: dropEnvFact binder Γ)
    have ih' : FactRel (fun _ => True) PF ((binder, recCaseWalk Γ rhs) :: Γ)
        (.Let rest body) (.Let (recCaseBinds ((binder, recCaseWalk Γ rhs) :: dropEnvFact binder Γ) rest).1
          (recCaseWalk (recCaseBinds ((binder, recCaseWalk Γ rhs) :: dropEnvFact binder Γ) rest).2 body)) := by
      intro env t hG hd hf hk hs hlow
      have hsub : ∀ entry ∈ (binder, recCaseWalk Γ rhs) :: dropEnvFact binder Γ,
          entry ∈ (binder, recCaseWalk Γ rhs) :: Γ := by
        intro entry hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact .head _
        · exact .tail _ (dropEnvFact_mem hmem)
      have hk' : KeysBound ((binder, recCaseWalk Γ rhs) :: dropEnvFact binder Γ) env :=
        fun entry hmem => hk entry (hsub entry hmem)
      have hs' : FactsScoped ((binder, recCaseWalk Γ rhs) :: dropEnvFact binder Γ) env := by
        intro x entry i hf_find hl
        by_cases hbx : (binder == x) = true
        · simp only [List.find?_cons, hbx] at hf_find
          cases hf_find
          have hfx : ((binder, recCaseWalk Γ rhs) :: Γ).find? (fun e => e.1 == x) =
              some (binder, recCaseWalk Γ rhs) := by
            simp only [List.find?_cons, hbx]
          exact hs x (binder, recCaseWalk Γ rhs) i hfx hl
        · have hbx' : (binder == x) = false := by simpa using hbx
          simp only [List.find?_cons, hbx'] at hf_find
          have hfg := find?_filter_key (fun y => !(y == binder))
            (fun a b hab => by dsimp only; rw [beq_congr_left hab]) x Γ hf_find
          have hfg' : ((binder, recCaseWalk Γ rhs) :: Γ).find? (fun e => e.1 == x) = some entry := by
            simp only [List.find?_cons, hbx']; exact hfg
          exact hs x entry i hfg' hl
      obtain ⟨t', ht', hrel⟩ := ih env t hG hd hf hk' hs' hlow
      refine ⟨t', ht', hrel.mono fun ρ hF => ?_⟩
      intro y entry i hf_find hl
      rcases List.mem_cons.mp (List.mem_of_find?_eq_some hf_find) with heq | hmem
      · rw [heq] at hf_find ⊢
        have hby : (binder == y) = true := by simpa using List.find?_some hf_find
        have hfx : ((binder, recCaseWalk Γ rhs) :: Γ).find? (fun e => e.1 == y) =
            some (binder, recCaseWalk Γ rhs) := by
          simp only [List.find?_cons, hby]
        exact hF y (binder, recCaseWalk Γ rhs) i hfx hl
      · have hne : (binder == y) = false := by
          cases hby : (binder == y) with
          | false => rfl
          | true =>
            exfalso
            have hc := dropEnvFact_not_contains hmem
            have : (entry.1 == binder) = true := by
              have hy : (entry.1 == y) = true := by simpa using List.find?_some hf_find
              exact varId_beq_trans hy (varId_beq_symm hby)
            rw [this] at hc; cases hc
        simp only [List.find?_cons, hne] at hf_find
        have hfg := find?_filter_key (fun z => !(z == binder))
          (fun a b hab => by dsimp only; rw [beq_congr_left hab]) y Γ hf_find
        have hfg' : ((binder, recCaseWalk Γ rhs) :: Γ).find? (fun e => e.1 == y) = some entry := by
          simp only [List.find?_cons, hne]; exact hfg
        exact hF y entry i hfg' hl
    have hkeep := FactRel.let_single (er := erased) (recCaseWalk Γ rhs) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih'
      (fun env ρ v _ _ hfr hp => ⟨hp, recCaseWalk_fresh rhs Γ env hfr⟩)
    exact (hkeep.congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem recCaseWalk_factRel :
    ∀ (expr : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ expr (recCaseWalk Γ expr)
  | .Var _, _ => by rw [recCaseWalk.eq_1]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [recCaseWalk.eq_2]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [recCaseWalk.eq_3]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [recCaseWalk.eq_4]; exact FactRel.refl _ _ _ _
  | .Lam binder body, Γ => by
    rw [recCaseWalk.eq_5]
    exact (FactRel.filter (fun y => !(y == binder))
      (fun a b hab => by dsimp only; rw [beq_congr_left hab])
      (recCaseWalk_factRel body (dropEnvFact binder Γ))).lam trivial
  | .Fix binder body, Γ => by
    rw [recCaseWalk.eq_6]
    cases body with
    | Lam x inner =>
      rw [recCaseWalk.eq_5]
      have h1 := recCaseWalk_factRel inner (dropEnvFact x (dropEnvFact binder Γ))
      have h2 := FactRel.filter (fun y => !(y == x))
        (fun a b hab => by dsimp only; rw [beq_congr_left hab]) h1
      have h3 := FactRel.filter (fun y => !(y == binder))
        (fun a b hab => by dsimp only; rw [beq_congr_left hab]) h2
      exact h3.fix_lam trivial trivial (fun _ _ => trivial)
    | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env binder _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [recCaseWalk.eq_7]
    exact (recCaseWalk_factRel f Γ).app (recCaseWalk_factRel a Γ)
  | .Force body, Γ => by
    rw [recCaseWalk.eq_8]
    exact (recCaseWalk_factRel body Γ).force
  | .Delay body, Γ => by
    rw [recCaseWalk.eq_9]
    exact (recCaseWalk_factRel body Γ).delay
  | .Constr tag fields, Γ => by
    rw [recCaseWalk.eq_10]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => recCaseWalk_factRel c Γ)
  | .Let bindings body, Γ => by
    rw [recCaseWalk.eq_11]
    exact recCaseBinds_factRel_aux body (fun Γ' => recCaseWalk_factRel body Γ')
      bindings (fun b hb Γ' => recCaseWalk_factRel b.2.1 Γ') Γ
  | .Case scrutinee alternatives, Γ => by
    rw [recCaseWalk.eq_12]
    have hs := recCaseWalk_factRel scrutinee Γ
    have halts := listRel_attach_map alternatives _ fun alt _ => recCaseWalk_factRel alt Γ
    refine (FactRel.case hs halts).trans (pushRecOuterCase_factRel 32 Γ _ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨recCaseWalk_fresh scrutinee Γ env hf.1, ?_⟩
    rw [freshInList_iff]
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨alt, halt, rfl⟩ := hy
    exact recCaseWalk_fresh alt Γ env (freshInList_iff.mp hf.2 alt halt)
termination_by expr => exprSize expr
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Soundness

end Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase

namespace Moist.Verified.RecursiveShapeCaseOfCase

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts.RecursiveShapeCaseOfCase

/-- **Pass `W2-M38` (`simplifyRecursiveShapeCase`) refines its input under every `SemVariant`.** -/
theorem simplifyRecursiveShapeCase_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (simplifyRecursiveShapeCase e) := by
  unfold simplifyRecursiveShapeCase
  simp only
  split
  · rename_i hws
    refine Moist.Verified.MIR.mirCtxRefines_trans
      (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e)
      (Moist.Verified.MIR.mirCtxRefines_trans ?_
        (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _))
    exact Moist.Verified.ShapeFacts.mirCtxRefines_of_factRel hws (fun _ _ => trivial)
      (fun _ _ => trivial) (recCaseWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.RecursiveShapeCaseOfCase
