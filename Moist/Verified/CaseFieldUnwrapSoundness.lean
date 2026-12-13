import Moist.MIR.Optimize.Advanced.CaseFieldUnwrap
import Moist.Verified.ShapeFacts.Results
import Moist.Verified.KnownListsSoundness.Rewrites
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.PureDelayedChoiceSoundness
import Moist.Verified.RecordsSoundness.Steps

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Case-Field Unwrapping (`simplifyCaseFieldUnwrap`)

Proves `Moist.Verified.CaseFieldUnwrap.simplifyCaseFieldUnwrap_refines`:
`MIRCtxRefines e (simplifyCaseFieldUnwrap e)` for every `SemVariant` (`C` and `E`).

1. `matchesFieldKind_sound`: static field kind checks imply runtime `FieldKindPred`.
2. `knownCaseFieldKind_sound`: recursive `Fix`/branch/case summary soundness for
   constructor tag `tag` and field index `fieldIdx` (`CaseFieldValue`).
3. `caseFieldRewrite_rel` & `caseFieldUnwrapWalk_rel`: contextual refinement of
   unwrapping `UnMapData (MapData v)`, `UnListData (ListData v)`,
   `UnIData (IData v)`, `UnBData (BData v)`, and pure/delayed Bool `IfThenElse`
   lowering on `Case`-bound field variables.
-/

namespace Moist.Verified.CaseFieldUnwrap

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.CaseFieldUnwrap
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines Moist.Verified.ShapeFacts

/-! ## Part 1: `FieldKindPred` and `matchesFieldKind_sound` -/

def FieldKindPred : FieldKind → CekValue → Prop
  | .pairDataList, v => PairDataListValue v
  | .dataList, v => DataListValue v
  | .data, v => ByteListAlgebra.DataValue v
  | .integer, v => IntegerValue v
  | .byteString, v => ByteListAlgebra.ByteStringValue v
  | .bool, v => BoolValue v

theorem matchesFieldKind_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (kind : FieldKind) (e : Expr)
    {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue}
    (h : matchesFieldKind n Γ kind e = true) (hfacts : FactsHold P Γ env ρ)
    (hd : EnvDistinct env) (hfresh : freshIn env e = true)
    (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    FieldKindPred kind v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ hp => (hP _ _ _ _ hp).1
  cases kind with
  | pairDataList => exact knownPairDataList_sound hProd n Γ e h hfacts hd hlow hv
  | dataList => exact knownDataList_sound hProd n Γ e h hfacts hd hlow hv
  | data => exact (ByteListAlgebra.dataShapes_sound hP n Γ e hfacts hd hfresh hlow hv).1 h
  | integer => exact knownInteger_sound hProd n Γ e h hfacts hd hlow hv
  | byteString => exact ByteListAlgebra.knownByteString_sound hProd n Γ e h hfacts hd hlow hv
  | bool => exact knownBoolean_sound hP n Γ e h hfacts hd hfresh hlow hv

/-! ## Part 2: Soundness of `knownCaseFieldKind` -/

def CaseFieldValue (tag fieldIdx : Nat) (kind : FieldKind) (w : CekValue) : Prop :=
  (∃ t fields, w = .VConstr t fields ∧
    (t = tag → ∃ fv, fields[fieldIdx]? = some fv ∧ FieldKindPred kind fv)) ∨
  (∃ tb ρ, w = .VLam tb ρ)

def CaseFieldFn (k B tag fieldIdx : Nat) (kind : FieldKind) (w : CekValue) : Prop :=
  ∀ vals : List CekValue, vals.length = k → ∀ m v, m ≤ B →
    steps m (.ret (vals.map Frame.applyArg) w) = .halt v →
    CaseFieldValue tag fieldIdx kind v

theorem CaseFieldFn.mono {k B B' tag fieldIdx : Nat} {kind : FieldKind} {w : CekValue}
    (h : CaseFieldFn k B tag fieldIdx kind w) (hB : B' ≤ B) :
    CaseFieldFn k B' tag fieldIdx kind w :=
  fun vals hlen m v hm hs => h vals hlen m v (by omega) hs

theorem caseFieldFn_fixR {k B tag fieldIdx : Nat} {kind : FieldKind} {tb : Term} {ρ : CekEnv}
    (hk : 0 < k) (h : CaseFieldFn k B tag fieldIdx kind (fixF tb ρ)) :
    CaseFieldFn k B tag fieldIdx kind (fixR tb ρ) := by
  intro vals hlen m v hm hs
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
    refine h (a :: as) hlen (1 + (m - 16)) v (by omega) ?_
    simp only [List.map_cons]
    rw [steps_trans, fixF_steps]; exact hrest

abbrev CFSummary := VarId × Nat × Nat × Nat × FieldKind

def CaseFieldSummariesHold (S : List CFSummary) (env : List VarId) (ρ : CekEnv) (β : Budget) : Prop :=
  ∀ entry ∈ S, ∀ i, envLookupT env entry.1 = some i →
    ∀ w, ρ.lookup (i + 1) = some w →
      CaseFieldFn entry.2.1 (β (varKey entry.1)) entry.2.2.1 entry.2.2.2.1 entry.2.2.2.2 w

def CFWithinBudget (S : List CFSummary) (env : List VarId) (β : Budget) (n : Nat) : Prop :=
  ∀ entry ∈ S, (envLookupT env entry.1).isSome = true → n ≤ β (varKey entry.1)

def CFProducesB (S : List CFSummary) (β : Budget) (env : List VarId) (ρ : CekEnv) (rhs : Expr)
    (v : CekValue) : Prop :=
  ∃ t m, lowerTotalExpr env rhs = some t ∧ HaltsIn ρ t m v ∧ CFWithinBudget S env β m ∧
    freshIn env rhs = true

theorem CFProducesB.produces {S : List CFSummary} {β : Budget} {env : List VarId} {ρ : CekEnv}
    {rhs : Expr} {v : CekValue} (h : CFProducesB S β env ρ rhs v) :
    Produces env ρ rhs v ∧ freshIn env rhs = true := by
  obtain ⟨t, m, ht, hm, _, hf⟩ := h
  exact ⟨⟨t, ht, hm.halts⟩, hf⟩

theorem cfProducesB_hP {S : List CFSummary} {β : Budget} :
    ∀ env ρ rhs v, CFProducesB S β env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true :=
  fun _ _ _ _ h => h.produces

omit sv in
theorem CFWithinBudget.le {S : List CFSummary} {env : List VarId} {β : Budget} {n m : Nat}
    (h : CFWithinBudget S env β n) (hm : m ≤ n) : CFWithinBudget S env β m :=
  fun entry hmem hb => Nat.le_trans hm (h entry hmem hb)

omit sv in
theorem CFWithinBudget.sub {S S' : List CFSummary} {env : List VarId} {β : Budget} {n : Nat}
    (h : CFWithinBudget S env β n) (hS : ∀ entry ∈ S', entry ∈ S) : CFWithinBudget S' env β n :=
  fun entry hmem hb => h entry (hS entry hmem) hb

theorem CaseFieldSummariesHold.sub {S S' : List CFSummary} {env : List VarId} {ρ : CekEnv} {β : Budget}
    (h : CaseFieldSummariesHold S env ρ β) (hS : ∀ entry ∈ S', entry ∈ S) :
    CaseFieldSummariesHold S' env ρ β :=
  fun entry hmem => h entry (hS entry hmem)

theorem CFProducesB.sub {S S' : List CFSummary} {β : Budget} {env : List VarId} {ρ : CekEnv}
    {rhs : Expr} {v : CekValue} (h : CFProducesB S β env ρ rhs v) (hS : ∀ entry ∈ S', entry ∈ S) :
    CFProducesB S' β env ρ rhs v := by
  obtain ⟨t, m, ht, hm, hb, hf⟩ := h
  exact ⟨t, m, ht, hm, hb.sub hS, hf⟩

omit sv in
theorem CFWithinBudget.drop {S : List CFSummary} {env : List VarId} {β : Budget} {n : Nat}
    (h : CFWithinBudget S env β n) (hd : EnvDistinct env) (j : Nat) :
    CFWithinBudget S (env.drop j) β n := by
  intro entry hmem hb
  cases hl : envLookupT (env.drop j) entry.1 with
  | none => rw [hl] at hb; cases hb
  | some i => exact h entry hmem (by rw [hd.drop_lookup j hl]; rfl)

theorem CaseFieldSummariesHold.drop {S : List CFSummary} {env : List VarId} {ρ : CekEnv} {β : Budget}
    (h : CaseFieldSummariesHold S env ρ β) (hd : EnvDistinct env) (j : Nat) :
    CaseFieldSummariesHold S (env.drop j) (dropEnv j ρ) β := by
  intro entry hmem i hl w hw
  rw [dropEnv_lookup j ρ (i + 1) (by omega)] at hw
  exact h entry hmem (i + j) (hd.drop_lookup j hl) w (by rw [← hw]; congr 1; omega)

theorem CaseFieldSummariesHold.append {S : List CFSummary} {env : List VarId} {ρ ρ' : CekEnv}
    {β : Budget} (qs : List VarId) (h : CaseFieldSummariesHold S env ρ β)
    (hnames : ∀ entry ∈ S, envLookupT qs entry.1 = none) (hdrop : dropEnv qs.length ρ' = ρ) :
    CaseFieldSummariesHold S (qs ++ env) ρ' β := by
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

omit sv in
theorem CFWithinBudget.append {S : List CFSummary} {env : List VarId} {β : Budget} {n : Nat}
    (qs : List VarId) (h : CFWithinBudget S env β n)
    (hnames : ∀ entry ∈ S, envLookupT qs entry.1 = none) :
    CFWithinBudget S (qs ++ env) β n := by
  intro entry hmem hb
  rw [envLookupT_append_of_none (hnames entry hmem)] at hb
  apply h entry hmem
  cases hl₀ : envLookupT env entry.1 with
  | none => rw [hl₀] at hb; cases hb
  | some _ => rfl

theorem CaseFieldSummariesHold.cons {S : List CFSummary} {env : List VarId} {ρ : CekEnv} {β : Budget}
    {entry : CFSummary}
    (hhead : ∀ i, envLookupT env entry.1 = some i → ∀ w, ρ.lookup (i + 1) = some w →
      CaseFieldFn entry.2.1 (β (varKey entry.1)) entry.2.2.1 entry.2.2.2.1 entry.2.2.2.2 w)
    (htail : CaseFieldSummariesHold S env ρ β) : CaseFieldSummariesHold (entry :: S) env ρ β := by
  intro e hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hhead
  · exact htail e hmem

theorem CaseFieldSummariesHold.congr {S : List CFSummary} {env : List VarId} {ρ : CekEnv}
    {β β' : Budget} (h : CaseFieldSummariesHold S env ρ β)
    (hβ : ∀ entry ∈ S, β' (varKey entry.1) = β (varKey entry.1)) :
    CaseFieldSummariesHold S env ρ β' := by
  intro entry hmem i hl w hw
  rw [hβ entry hmem]; exact h entry hmem i hl w hw

omit sv in
theorem CFWithinBudget.congr {S : List CFSummary} {env : List VarId} {β β' : Budget} {n : Nat}
    (h : CFWithinBudget S env β n) (hβ : ∀ entry ∈ S, β' (varKey entry.1) = β (varKey entry.1)) :
    CFWithinBudget S env β' n := by
  intro entry hmem hb
  rw [hβ entry hmem]; exact h entry hmem hb

theorem cfProducesB_nil {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) (β : Budget) :
    ∀ env ρ rhs v, P env ρ rhs v → CFProducesB [] β env ρ rhs v := by
  intro env ρ rhs v hp
  obtain ⟨⟨t, ht, hh⟩, hf⟩ := hP env ρ rhs v hp
  obtain ⟨m, hm⟩ := hh
  refine ⟨t, m, ht, hm, ?_, hf⟩
  intro e he; cases he

def NotCallable (w : CekValue) : Prop :=
  (∀ t ρ, w ≠ .VLam t ρ) ∧ (∀ b args ea, w ≠ .VBuiltin b args ea)

theorem not_halts_applyArg_of_notCallable {w f : CekValue} {fs : List Frame} {j : Nat} {v : CekValue}
    (hnc : NotCallable w) (h : steps j (.ret (.applyArg f :: fs) w) = .halt v) : False := by
  obtain ⟨_, _, hjs⟩ := steps_succ_of h (by simp)
  cases w with
  | VLam t ρ => exact hnc.1 t ρ rfl
  | VBuiltin b args ea => exact hnc.2 b args ea rfl
  | VCon _ | VDelay _ _ | VConstr _ _ =>
    simp only [step] at hjs
    rw [steps_error] at hjs; cases hjs

theorem steps_halt_unique {s : State} {a b : Nat} {v₁ v₂ : CekValue}
    (h₁ : steps a s = .halt v₁) (h₂ : steps b s = .halt v₂) : v₁ = v₂ := by
  rcases Nat.le_total a b with hab | hba
  · have ht := steps_trans a (b - a) s
    rw [show a + (b - a) = b by omega, h₂, h₁, Terminal.steps_fixed (.inr ⟨v₁, rfl⟩)] at ht
    cases ht; rfl
  · have ht := steps_trans b (a - b) s
    rw [show b + (a - b) = a by omega, h₁, h₂, Terminal.steps_fixed (.inr ⟨v₂, rfl⟩)] at ht
    cases ht; rfl

theorem alternative_counted_caseField {ρ : CekEnv} {alt : Term} {fields : List CekValue}
    {v : CekValue} {tag fieldIdx : Nat} {kind : FieldKind} {m : Nat}
    (halt : ∀ M w, M ≤ m → HaltsIn ρ alt M w → CaseFieldValue tag fieldIdx kind w)
    (hnc : fields = [] ∨ ∀ M w, M ≤ m → HaltsIn ρ alt M w → NotCallable w)
    (h : steps m (.compute (fields.map Frame.applyArg ++ []) ρ alt) = .halt v) :
    CaseFieldValue tag fieldIdx kind v := by
  obtain ⟨K, w, hK, hw, rest⟩ := counted_sequence h
  have hcw := halt (K + 1) w (by omega) hw
  cases fields with
  | nil => rw [ret_nil_halts rest]; exact hcw
  | cons f fs =>
    rcases hnc with h0 | hnc
    · cases h0
    · exact absurd rest (not_halts_applyArg_of_notCallable (hnc (K + 1) w (by omega) hw))

theorem evalBuiltin_branch_result {b : BuiltinFun} (hb : b = .IfThenElse ∨ b = .ChooseList)
    {vf vt vc v : CekValue} (h : evalBuiltin b [vf, vt, vc] = some v) :
    v = vt ∨ v = vf := by
  rcases hb with rfl | rfl
  · unfold evalBuiltin at h
    cases hp : evalBuiltinPassThrough .IfThenElse [vf, vt, vc] with
    | none =>
      rw [hp] at h
      cases hx : extractConsts [vf, vt, vc] with
      | none => rw [hx] at h; cases h
      | some cs => rw [hx] at h; rcases cs with _ | ⟨_, _⟩ <;> cases h
    | some r =>
      rw [hp] at h; cases h
      cases vc with
      | VCon c => cases c <;> simp [evalBuiltinPassThrough] at hp; split at hp <;> cases hp <;> simp
      | _ => simp [evalBuiltinPassThrough] at hp
  · rw [chooseList_eval_any] at h
    cases vc with
    | VCon c => cases c <;> simp [chooseResult] at h; split at h <;> cases h <;> simp
    | _ => simp [chooseResult] at h

theorem branch_apply3_eval {ρ : CekEnv} {b : BuiltinFun} {ts tc tt tf : Term} {n : Nat} {w : CekValue}
    (hb : b = .IfThenElse ∨ b = .ChooseList)
    (hsel : Halts ρ ts (.VBuiltin b [] (.more .argV (.more .argV (.one .argV)))))
    (hrun : HaltsIn ρ (.Apply (.Apply (.Apply ts tc) tt) tf) n w) :
    ∃ vt vf, Halts ρ tt vt ∧ Halts ρ tf vf ∧ (w = vt ∨ w = vf) := by
  obtain ⟨N12, w12, Nf, vf, Nr3, h12, hvf, happ3, _⟩ := haltsIn_apply hrun
  obtain ⟨N1, w1, Nt, vt, Nr2, h1, hvt, happ2, _⟩ := haltsIn_apply h12
  obtain ⟨Ns, ws, Nc, vc, Nr1, hsel_h, _, happ1, _⟩ := haltsIn_apply h1
  rw [halts_unique hsel_h.halts hsel] at happ1
  have hw1 : w1 = .VBuiltin b [vc] (.more .argV (.one .argV)) :=
    apply_partial (b := b) (args := []) (ea := .more .argV (.more .argV (.one .argV)))
      rfl ⟨Nr1, happ1⟩
  subst hw1
  have hw12 : w12 = .VBuiltin b [vt, vc] (.one .argV) :=
    apply_partial (b := b) (args := [vc]) (ea := .more .argV (.one .argV))
      rfl ⟨Nr2, happ2⟩
  subst hw12
  have heval := apply_final (b := b) (args := [vt, vc]) (ea := .one .argV)
    rfl ⟨Nr3, happ3⟩
  exact ⟨vt, vf, hvt.halts, hvf.halts, evalBuiltin_branch_result hb heval⟩

theorem noLamResult_sound (e : Expr) {env : List VarId} {ρ : CekEnv} {t : Term} {n : Nat} {v : CekValue}
    (h : noLamResult e = true) (hfresh : freshIn env e = true)
    (hlow : lowerTotalExpr env e = some t) (hv : HaltsIn ρ t n v) :
    NotCallable v := by
  match e with
  | .Error =>
    rw [lowerTotalExpr_error] at hlow; cases hlow
    exact absurd hv.halts not_halts_error
  | .Constr _ _ =>
    rw [MIR.lowerTotalExpr_constr_of_list] at hlow
    cases hta : MIR.lowerTotalExprList env _ with
    | none => rw [hta] at hlow; cases hlow
    | some _ =>
      rw [hta] at hlow; cases hlow
      obtain ⟨vs, rfl, _, _⟩ := halts_constr hv.halts
      exact ⟨(by intro _ _ h; cases h), (by intro _ _ _ h; cases h)⟩
  | .Lit ⟨_, _⟩ =>
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    rw [halts_constant hv.halts]
    exact ⟨(by intro _ _ h; cases h), (by intro _ _ _ h; cases h)⟩
  | .Let [] body =>
    rw [freshIn_let_nil] at hfresh
    rw [lowerTotalExpr_let_nil] at hlow
    exact noLamResult_sound body (by simpa [noLamResult] using h) hfresh hlow hv
  | .Let ((x, r, er) :: rest) body =>
    rw [freshIn_let_cons, freshIn_let_single] at hfresh
    simp only [Bool.and_eq_true] at hfresh
    rw [lowerTotalExpr_let_cons] at hlow
    obtain ⟨_, _, _, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
    obtain ⟨_, w, _, _, hb, _⟩ := haltsIn_let hv
    exact noLamResult_sound (.Let rest body) (by simpa [noLamResult] using h) hfresh.2 htb hb
  | .Case scrut alts =>
    simp only [noLamResult, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨_, hall⟩ := h
    obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨_, w, ctag, alt, fields, m, _, _, hget, _, hrun⟩ := case_dispatch_counted hv
    obtain ⟨_, hidx⟩ := lowerTotalExprList_index htalts
    obtain ⟨a', ha'⟩ : ∃ a', alts[ctag]? = some a' := by
      cases ha : alts[ctag]? with
      | some a' => exact ⟨a', rfl⟩
      | none =>
        rw [List.getElem?_eq_none_iff] at ha
        have := (List.getElem?_eq_some_iff.mp hget).1
        omega
    have hlowa := hidx ctag a' alt ha' hget
    have ha_mem : a' ∈ alts := List.mem_of_getElem? ha'
    have hno : noLamResult a' = true := hall ⟨a', ha_mem⟩ (List.mem_attach _ ⟨a', ha_mem⟩)
    obtain ⟨K, u, _, hu, rest⟩ := counted_sequence (by simpa using hrun)
    have hnc := noLamResult_sound a' hno (freshInList_iff.mp hfresh.2 a' ha_mem) hlowa hu
    cases fields with
    | nil =>
      simp only [List.map_nil] at rest
      rw [ret_nil_halts rest]; exact hnc
    | cons f fs =>
      exact absurd rest (not_halts_applyArg_of_notCallable hnc)
  | .Force (.Delay d) =>
    simp only [noLamResult] at h
    simp only [freshIn] at hfresh
    obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
    obtain ⟨td, htd, rfl⟩ := lowerTotalExpr_delay_some htb
    obtain ⟨_, w, _, hNt, hr, _⟩ := haltsIn_force hv
    have hw : w = .VDelay td ρ := halts_delay hNt.halts
    subst hw
    obtain ⟨m, rfl, hm⟩ := steps_succ_of hr (by simp)
    exact noLamResult_sound d h hfresh htd hm
  | .Force (.App (.App (.App sel c) (.Delay tBody)) (.Delay fBody)) =>
    simp only [noLamResult, Bool.and_eq_true] at h
    obtain ⟨⟨hsel, ht_no⟩, hf_no⟩ := h
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨⟨⟨_, _⟩, ht_fr⟩, hf_fr⟩ := hfresh
    obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
    obtain ⟨t12, tf, ht12, htf, rfl⟩ := lowerTotalExpr_app_some htb
    obtain ⟨t1, tt, ht1, htt, rfl⟩ := lowerTotalExpr_app_some ht12
    obtain ⟨tsel, tc, htsel, _, rfl⟩ := lowerTotalExpr_app_some ht1
    obtain ⟨tdt, htdt, rfl⟩ := lowerTotalExpr_delay_some htt
    obtain ⟨tdf, htdf, rfl⟩ := lowerTotalExpr_delay_some htf
    obtain ⟨Nt, w, Nr, hNt, hr, _⟩ := haltsIn_force hv
    have hsel_cases : ∃ (b : BuiltinFun), (b = .IfThenElse ∨ b = .ChooseList) ∧
        Halts ρ tsel (.VBuiltin b [] (.more .argV (.more .argV (.one .argV)))) := by
      rcases beq_selector hsel with rfl | rfl
      · obtain ⟨tsel', htsel', rfl⟩ := lowerTotalExpr_force_some htsel
        simp only [lowerTotalExpr, expandFix, lowerTotal] at htsel'; cases htsel'
        exact ⟨.IfThenElse, .inl rfl, ⟨4, rfl⟩⟩
      · obtain ⟨tsel', htsel', rfl⟩ := lowerTotalExpr_force_some htsel
        obtain ⟨tsel'', htsel'', rfl⟩ := lowerTotalExpr_force_some htsel'
        simp only [lowerTotalExpr, expandFix, lowerTotal] at htsel''; cases htsel''
        exact ⟨.ChooseList, .inr rfl, ⟨6, rfl⟩⟩
    obtain ⟨b, hb_or, hsel_h⟩ := hsel_cases
    obtain ⟨vt, vf, hvt, hvf, hw_or⟩ := branch_apply3_eval hb_or hsel_h hNt
    have hvt' : vt = .VDelay tdt ρ := halts_delay hvt
    have hvf' : vf = .VDelay tdf ρ := halts_delay hvf
    rcases hw_or with rfl | rfl
    · rw [hvt'] at hr
      obtain ⟨m, rfl, hm⟩ := steps_succ_of hr (by simp)
      exact noLamResult_sound tBody ht_no ht_fr htdt hm
    · rw [hvf'] at hr
      obtain ⟨m, rfl, hm⟩ := steps_succ_of hr (by simp)
      exact noLamResult_sound fBody hf_no hf_fr htdf hm
  | .Force (.Var _) | .Force (.Lit _) | .Force (.Builtin _) | .Force (.Error)
  | .Force (.Lam _ _) | .Force (.Fix _ _) | .Force (.Force _) | .Force (.Constr _ _)
  | .Force (.Case _ _) | .Force (.Let _ _)
  | .Force (.App (.Var _) _) | .Force (.App (.Lit _) _) | .Force (.App (.Builtin _) _)
  | .Force (.App (.Error) _) | .Force (.App (.Lam _ _) _) | .Force (.App (.Fix _ _) _)
  | .Force (.App (.Force _) _) | .Force (.App (.Delay _) _) | .Force (.App (.Constr _ _) _)
  | .Force (.App (.Case _ _) _) | .Force (.App (.Let _ _) _)
  | .Force (.App (.App (.Var _) _) _) | .Force (.App (.App (.Lit _) _) _)
  | .Force (.App (.App (.Builtin _) _) _) | .Force (.App (.App (.Error) _) _)
  | .Force (.App (.App (.Lam _ _) _) _) | .Force (.App (.App (.Fix _ _) _) _)
  | .Force (.App (.App (.Force _) _) _) | .Force (.App (.App (.Delay _) _) _)
  | .Force (.App (.App (.Constr _ _) _) _) | .Force (.App (.App (.Case _ _) _) _)
  | .Force (.App (.App (.Let _ _) _) _)
  | .Force (.App (.App (.App _ _) (.Var _)) _) | .Force (.App (.App (.App _ _) (.Lit _)) _)
  | .Force (.App (.App (.App _ _) (.Builtin _)) _) | .Force (.App (.App (.App _ _) (.Error)) _)
  | .Force (.App (.App (.App _ _) (.Lam _ _)) _) | .Force (.App (.App (.App _ _) (.Fix _ _)) _)
  | .Force (.App (.App (.App _ _) (.App _ _)) _) | .Force (.App (.App (.App _ _) (.Force _)) _)
  | .Force (.App (.App (.App _ _) (.Constr _ _)) _) | .Force (.App (.App (.App _ _) (.Case _ _)) _)
  | .Force (.App (.App (.App _ _) (.Let _ _)) _)
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Var _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Lit _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Builtin _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Error))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Lam _ _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Fix _ _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.App _ _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Force _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Constr _ _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Case _ _))
  | .Force (.App (.App (.App _ _) (.Delay _)) (.Let _ _)) =>
    simp [noLamResult] at h
  | .App (.App (.App sel c) tBody) fBody =>
    simp only [noLamResult, Bool.and_eq_true] at h
    obtain ⟨⟨hsel, ht_no⟩, hf_no⟩ := h
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨⟨⟨_, _⟩, ht_fr⟩, hf_fr⟩ := hfresh
    obtain ⟨t12, tf, ht12, htf, rfl⟩ := lowerTotalExpr_app_some hlow
    obtain ⟨t1, tt, ht1, htt, rfl⟩ := lowerTotalExpr_app_some ht12
    obtain ⟨tsel, tc, htsel, _, rfl⟩ := lowerTotalExpr_app_some ht1
    have hsel_cases : ∃ (b : BuiltinFun), (b = .IfThenElse ∨ b = .ChooseList) ∧
        Halts ρ tsel (.VBuiltin b [] (.more .argV (.more .argV (.one .argV)))) := by
      rcases beq_selector hsel with rfl | rfl
      · obtain ⟨tsel', htsel', rfl⟩ := lowerTotalExpr_force_some htsel
        simp only [lowerTotalExpr, expandFix, lowerTotal] at htsel'; cases htsel'
        exact ⟨.IfThenElse, .inl rfl, ⟨4, rfl⟩⟩
      · obtain ⟨tsel', htsel', rfl⟩ := lowerTotalExpr_force_some htsel
        obtain ⟨tsel'', htsel'', rfl⟩ := lowerTotalExpr_force_some htsel'
        simp only [lowerTotalExpr, expandFix, lowerTotal] at htsel''; cases htsel''
        exact ⟨.ChooseList, .inr rfl, ⟨6, rfl⟩⟩
    obtain ⟨b, hb_or, hsel_h⟩ := hsel_cases
    obtain ⟨vt, vf, ⟨mt, hmt⟩, ⟨mf, hmf⟩, hw_or⟩ := branch_apply3_eval hb_or hsel_h hv
    rcases hw_or with rfl | rfl
    · exact noLamResult_sound tBody ht_no ht_fr htt hmt
    · exact noLamResult_sound fBody hf_no hf_fr htf hmf
  | .App (.Var _) _ | .App (.Lit _) _ | .App (.Builtin _) _ | .App (.Error) _
  | .App (.Lam _ _) _ | .App (.Fix _ _) _ | .App (.Force _) _ | .App (.Delay _) _
  | .App (.Constr _ _) _ | .App (.Case _ _) _ | .App (.Let _ _) _
  | .App (.App (.Var _) _) _ | .App (.App (.Lit _) _) _ | .App (.App (.Builtin _) _) _
  | .App (.App (.Error) _) _ | .App (.App (.Lam _ _) _) _ | .App (.App (.Fix _ _) _) _
  | .App (.App (.Force _) _) _ | .App (.App (.Delay _) _) _ | .App (.App (.Constr _ _) _) _
  | .App (.App (.Case _ _) _) _ | .App (.App (.Let _ _) _) _
  | .Var _ | .Builtin _ | .Lam _ _ | .Fix _ _ | .Delay _ =>
    simp [noLamResult] at h
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | (have := exprSize_lt_of_mem ha_mem; simp only [exprSize]; omega)

omit sv in
theorem beq_cfSummary_tuple {a b c : Nat} {k : FieldKind} {a' b' c' : Nat} {k' : FieldKind}
    (h : ((a, b, c, k) == (a', b', c', k')) = true) :
    a = a' ∧ b = b' ∧ c = c' ∧ k = k' := by
  have h1 : a = a' := by
    by_cases ha : a = a'
    · exact ha
    · exfalso; simp [BEq.beq, ha] at h
  subst h1
  have h2 : b = b' := by
    by_cases hb : b = b'
    · exact hb
    · exfalso; simp [BEq.beq, hb] at h
  subst h2
  have h3 : c = c' := by
    by_cases hc : c = c'
    · exact hc
    · exfalso; simp [BEq.beq, hc] at h
  subst h3
  have hk : (k == k') = true := by simpa [BEq.beq] using h
  cases k <;> cases k' <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | cases hk

def CaseFieldResultSound (fuel : Nat) : Prop :=
  ∀ (Γ : List (VarId × Expr)) (S : List CFSummary) (tag fieldIdx : Nat) (kind : FieldKind)
    (e : Expr) (β : Budget) {env : List VarId} {ρ : CekEnv} {t : Term} {n : Nat} {v : CekValue},
    knownCaseFieldKind fuel Γ S tag fieldIdx kind e = true → EnvDistinct env →
    FactsHold (CFProducesB S β) Γ env ρ → CaseFieldSummariesHold S env ρ β →
    CFWithinBudget S env β n → freshIn env e = true →
    lowerTotalExpr env e = some t → HaltsIn ρ t n v →
    CaseFieldValue tag fieldIdx kind v

theorem lam_caseField_case {fuel : Nat} (ih : CaseFieldResultSound fuel) (Γ : List (VarId × Expr))
    (S : List CFSummary) (tag fieldIdx : Nat) (kind : FieldKind) (β : Budget)
    {env : List VarId} {ρ : CekEnv} (binder : VarId) (body₀ : Expr) (ps : List VarId)
    (res : Expr) (args : List Expr) (targs : List Term) (vals : List CekValue)
    {th : Term} {Nh Nc n : Nat} {wh v : CekValue}
    (hps : resultParameters (.Lam binder body₀) = (ps, res)) (hlen : ps.length = args.length)
    (h : knownCaseFieldKind fuel
      ((ps.zip args).reverse ++ Γ.filter (fun entry => !ps.contains entry.1))
      (S.filter (fun entry => !ps.contains entry.1)) tag fieldIdx kind res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (CFProducesB S β) Γ env ρ)
    (hsum : CaseFieldSummariesHold S env ρ β) (hbud : CFWithinBudget S env β n)
    (hfresh : freshIn env (.Lam binder body₀) = true) (hfargs : freshInList env args = true)
    (hlow : lowerTotalExpr env (.Lam binder body₀) = some th)
    (htargs : MIR.lowerTotalExprList env args = some targs)
    (hhead : HaltsIn ρ th Nh wh) (hvlen : vals.length = targs.length)
    (hargs : ∀ (i : Nat) (ta : Term) (va : CekValue), targs[i]? = some ta → vals[i]? = some va →
      ∃ m, m ≤ n ∧ HaltsIn ρ ta m va)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) :
    CaseFieldValue tag fieldIdx kind v := by
  have hlams : Expr.Lam binder body₀ = ShapeFacts.lams ps res := by
    rw [← lams_resultParameters (.Lam binder body₀), hps]
  obtain ⟨htlen, hidx⟩ := lowerTotalExprList_index htargs
  cases ps with
  | nil => simp [resultParameters] at hps
  | cons p ps' =>
    rw [hlams] at hlow hfresh
    obtain ⟨tr, htr, rfl⟩ := lower_lams (p :: ps') res env th hlow
    have hwh : wh = .VLam (lamsT ps'.length tr) ρ := halts_lam hhead.halts
    subst hwh
    cases vals with
    | nil => simp at hvlen hlen; omega
    | cons a₀ as =>
      obtain ⟨M, hM, hres⟩ := closure_telescope_halts (by simp at hvlen hlen; omega) hchain
      obtain ⟨hfr, hd'⟩ := fresh_lams (p :: ps') res env hfresh hd
      have hdrop : dropEnv (p :: ps').reverse.length (extendAll ρ (a₀ :: as)) = ρ := by
        have := dropEnv_extendAll ρ (a₀ :: as)
        rwa [show (a₀ :: as).length = (p :: ps').reverse.length by simp at hvlen hlen ⊢; omega] at this
      have hnames : ∀ entry ∈ S.filter (fun entry => !(p :: ps').contains entry.1),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem =>
        envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
      have hΓ₀ : FactsHold (CFProducesB (S.filter (fun entry => !(p :: ps').contains entry.1)) β)
          (Γ.filter (fun entry => !(p :: ps').contains entry.1)) env ρ :=
        (hfacts.filter (fun x => !(p :: ps').contains x)
          (fun x y hxy => by simp only [contains_congr hxy])).mono
          (fun _ _ _ _ hp => hp.sub filter_mem)
      have hbind := FactsHold.bind (p :: ps').reverse args.reverse (a₀ :: as).reverse hΓ₀
        (by simp only [List.length_reverse]; exact hlen) (by simp at hvlen hlen ⊢; omega)
        (fun j hj => lookup_extendAll_lt ρ (a₀ :: as) j (by simp at hj hvlen hlen ⊢; omega)) hdrop
        (by
          intro j a u ha hu
          have hj : j < args.length := by
            have := (List.getElem?_eq_some_iff.mp ha).1; simpa using this
          rw [List.getElem?_reverse (by simpa using hj)] at ha
          rw [List.getElem?_reverse (by simp at hvlen hlen ⊢; omega)] at hu
          have hvl : (a₀ :: as).length = args.length := by simp at hvlen hlen ⊢; omega
          rw [hvl] at hu
          obtain ⟨ta, hta⟩ : ∃ ta, targs[args.length - 1 - j]? = some ta := by
            cases hta : targs[args.length - 1 - j]? with
            | none => rw [List.getElem?_eq_none_iff] at hta; omega
            | some ta => exact ⟨ta, rfl⟩
          obtain ⟨m, hm, hhalt⟩ := hargs _ ta u hta hu
          exact ⟨ta, m, hidx _ a ta ha hta, hhalt, (hbud.sub filter_mem).le hm,
            freshInList_iff.mp hfargs a (List.mem_of_getElem? ha)⟩)
      rw [← zip_reverse hlen] at hbind
      exact ih _ _ tag fieldIdx kind res β h hd' hbind
        (CaseFieldSummariesHold.append (p :: ps').reverse (hsum.sub filter_mem) hnames hdrop)
        (CFWithinBudget.append (p :: ps').reverse ((hbud.sub filter_mem).le (by omega)) hnames)
        hfr htr hres

theorem lam_caseField_opaque {fuel : Nat} (ih : CaseFieldResultSound fuel) (Γ : List (VarId × Expr))
    (S : List CFSummary) (tag fieldIdx : Nat) (kind : FieldKind) (β : Budget)
    {env : List VarId} {ρ : CekEnv} (binder : VarId) (body₀ : Expr) (ps : List VarId)
    (res : Expr) (vals : List CekValue) {th : Term} {Nh Nc n : Nat} {wh v : CekValue}
    (hps : resultParameters (.Lam binder body₀) = (ps, res)) (hlen : ps.length = vals.length)
    (h : knownCaseFieldKind fuel (Γ.filter (fun entry => !ps.contains entry.1))
      (S.filter (fun entry => !ps.contains entry.1)) tag fieldIdx kind res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (CFProducesB S β) Γ env ρ)
    (hsum : CaseFieldSummariesHold S env ρ β) (hbud : CFWithinBudget S env β n)
    (hfresh : freshIn env (.Lam binder body₀) = true)
    (hlow : lowerTotalExpr env (.Lam binder body₀) = some th)
    (hhead : HaltsIn ρ th Nh wh)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) :
    CaseFieldValue tag fieldIdx kind v := by
  have hlams : Expr.Lam binder body₀ = ShapeFacts.lams ps res := by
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
      have hnames : ∀ entry ∈ S.filter (fun entry => !(p :: ps').contains entry.1),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem =>
        envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
      have hkeys : ∀ entry ∈ Γ.filter (fun entry => !(p :: ps').contains entry.1),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem =>
        envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
      have hΓ₀ : FactsHold (CFProducesB (S.filter (fun entry => !(p :: ps').contains entry.1)) β)
          (Γ.filter (fun entry => !(p :: ps').contains entry.1)) env ρ :=
        (hfacts.filter (fun x => !(p :: ps').contains x)
          (fun x y hxy => by simp only [contains_congr hxy])).mono
          (fun _ _ _ _ hp => hp.sub filter_mem)
      exact ih _ _ tag fieldIdx kind res β h hd' (FactsHold.append_fresh _ hΓ₀ hkeys hdrop)
        (CaseFieldSummariesHold.append (p :: ps').reverse (hsum.sub filter_mem) hnames hdrop)
        (CFWithinBudget.append (p :: ps').reverse ((hbud.sub filter_mem).le (by omega)) hnames)
        hfr htr hres

theorem fix_caseField_case {fuel : Nat} (ih : CaseFieldResultSound fuel) (Γ : List (VarId × Expr))
    (S : List CFSummary) (tag fieldIdx : Nat) (kind : FieldKind) (β : Budget)
    {env : List VarId} {ρ : CekEnv} (rec : VarId) (body₀ : Expr) (ps : List VarId)
    (res : Expr) (args : List Expr) (vals : List CekValue) {th : Term} {Nh Nc n : Nat}
    {wh v : CekValue}
    (hps : resultParameters body₀ = (ps, res)) (hne : ps ≠ []) (hlen : ps.length = args.length)
    (h : knownCaseFieldKind fuel (Γ.filter (fun entry => !(rec :: ps).contains entry.1))
      ((rec, ps.length, tag, fieldIdx, kind) :: S.filter (fun entry => !(rec :: ps).contains entry.1))
      tag fieldIdx kind res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (CFProducesB S β) Γ env ρ)
    (hsum : CaseFieldSummariesHold S env ρ β) (hbud : CFWithinBudget S env β n)
    (hfresh : freshIn env (.Fix rec body₀) = true)
    (hlow : lowerTotalExpr env (.Fix rec body₀) = some th)
    (hhead : HaltsIn ρ th Nh wh) (hvlen : vals.length = args.length)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) :
    CaseFieldValue tag fieldIdx kind v := by
  have hlams : body₀ = ShapeFacts.lams ps res := by rw [← lams_resultParameters body₀, hps]
  cases ps with
  | nil => exact absurd rfl hne
  | cons x ps' =>
    subst hlams
    simp only [ShapeFacts.lams] at hlow hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨hrec, hx, hfB⟩ := hfresh
    let B := ShapeFacts.lams ps' res
    let s : VarId := ⟨envMax env + envMax (Γ.map Prod.fst) + envMax (S.map Prod.fst) +
      maxUidExpr B + maxUidExpr (expandFix B) + rec.uid + x.uid + 1, .source, "s"⟩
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
      let Γf := Γ.filter (fun entry => !(rec :: x :: ps').contains entry.1)
      let Sf := S.filter (fun entry => !(rec :: x :: ps').contains entry.1)
      have hkey_ne : ∀ entry ∈ Sf, varKey entry.1 ≠ varKey rec := by
        intro entry hmem heq
        have hc := not_contains_of_filter hmem
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hc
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
        have hc := not_contains_of_filter hmem
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        refine hfresh_names entry.1 hc ?_
        have : entry.1.uid ≤ envMax (Γ.map Prod.fst) :=
          le_envMax (List.mem_map.mpr ⟨entry, filter_mem entry hmem, rfl⟩)
        simp [s]; omega
      have hnames : ∀ entry ∈ Sf, envLookupT ((x :: ps').reverse ++ [rec, s]) entry.1 = none := by
        intro entry hmem
        have hc := not_contains_of_filter hmem
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        refine hfresh_names entry.1 hc ?_
        have : entry.1.uid ≤ envMax (S.map Prod.fst) :=
          le_envMax (List.mem_map.mpr ⟨entry, filter_mem entry hmem, rfl⟩)
        simp [s]; omega
      have hΓf : FactsHold (CFProducesB S β) Γf env ρ :=
        hfacts.filter (fun y => !(rec :: x :: ps').contains y)
          (fun a b hab => by simp only [contains_congr hab])
      have key : ∀ B₀, B₀ ≤ n → CaseFieldFn (x :: ps').length B₀ tag fieldIdx kind (fixF tb ρ) := by
        intro B₀
        induction B₀ using Nat.strongRecOn with
        | ind B₀ IH =>
          intro hBn vals' hlen' m v' hm hs
          cases vals' with
          | nil => simp at hlen'
          | cons a₀ as =>
            subst htbeq
            obtain ⟨M, hM, hres⟩ := closure_telescope_halts (n := ps'.length) (by simpa using hlen') hs
            let β' : Budget := fun key => if key = varKey rec then M else β key
            have hβ : ∀ entry ∈ Sf, β' (varKey entry.1) = β (varKey entry.1) := by
              intro entry hmem; simp only [β']; rw [if_neg (hkey_ne entry hmem)]
            have hdropAll : dropEnv ((x :: ps').reverse ++ [rec, s]).length
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) = ρ := by
              rw [show ((x :: ps').reverse ++ [rec, s]).length = (a₀ :: as).length + 2 by
                simp at hlen' ⊢; omega, ← dropEnv_add, dropEnv_extendAll]
              rfl
            have h1 : FactsHold (CFProducesB ((rec, (x :: ps').length, tag, fieldIdx, kind) :: Sf) β')
                Γf env ρ := by
              refine hΓf.mono_suffix (fun k ρs rhs w _ hp => ?_)
              obtain ⟨t', m', ht', hm', hb, hf⟩ := hp
              refine ⟨t', m', ht', hm', ?_, hf⟩
              intro entry hmem hbs
              rcases List.mem_cons.mp hmem with rfl | hmem
              · cases hl : envLookupT (env.drop k) rec with
                | none => rw [hl] at hbs; cases hbs
                | some i => rw [hd.drop_lookup k hl] at hrec_env; cases hrec_env
              · rw [hβ entry hmem]; exact hb entry (filter_mem entry hmem) hbs
            have h2 := FactsHold.append_fresh ((x :: ps').reverse ++ [rec, s]) h1 hkeys hdropAll
            have hsums : CaseFieldSummariesHold
                ((rec, (x :: ps').length, tag, fieldIdx, kind) :: Sf)
                (((x :: ps').reverse ++ [rec, s]) ++ env)
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) β' := by
              refine CaseFieldSummariesHold.cons ?_
                (CaseFieldSummariesHold.append _ ((hsum.sub filter_mem).congr hβ) hnames hdropAll)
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
              exact caseFieldFn_fixR (by simp) (IH M (by omega) (by omega))
            have hbuds : CFWithinBudget ((rec, (x :: ps').length, tag, fieldIdx, kind) :: Sf)
                (((x :: ps').reverse ++ [rec, s]) ++ env) β' M := by
              intro entry hmem hb
              rcases List.mem_cons.mp hmem with rfl | hmem
              · simp [β']
              · exact (CFWithinBudget.append _ (((hbud.sub filter_mem).le (by omega)).congr hβ) hnames)
                  entry hmem hb
            rw [henv] at h2 hsums hbuds
            exact ih Γf _ tag fieldIdx kind res β' h hd' h2 hsums hbuds hfr htr hres
      subst htbeq
      exact key n (Nat.le_refl _) vals (by simpa [hlen] using hvlen) Nc v hNc hchain

theorem force_suspension_caseField {fuel : Nat} (ih : CaseFieldResultSound fuel)
    {Γ : List (VarId × Expr)} {S : List CFSummary} {tag fieldIdx : Nat} {kind : FieldKind}
    {β : Budget} {env : List VarId} {ρ : CekEnv} {d : Expr} {w v : CekValue} {n Nr : Nat}
    (h : knownCaseFieldKind fuel Γ S tag fieldIdx kind d = true) (hd : EnvDistinct env)
    (hsum : CaseFieldSummariesHold S env ρ β) (hbud : CFWithinBudget S env β n)
    (hsusp : SuspensionOf (CFProducesB S β) Γ env ρ d w)
    (hr : steps Nr (.ret [.force] w) = .halt v) (hNr : Nr ≤ n) :
    CaseFieldValue tag fieldIdx kind v := by
  obtain ⟨k, dt, _, hdt, rfl, hfd, hfacts', hd'⟩ := hsusp
  obtain ⟨m, rfl, hm⟩ := steps_succ_of hr (by simp)
  exact ih Γ S tag fieldIdx kind d β h hd' hfacts' (hsum.drop hd k)
    ((hbud.drop hd k).le (by omega)) hfd hdt hm

omit sv in
theorem lamsT_add (m n : Nat) (t : Term) : lamsT (m + n) t = lamsT m (lamsT n t) := by
  induction m with
  | zero => simp [lamsT]
  | succ m ih => simp [lamsT, ih, Nat.succ_add]

theorem steps_telescope_applyArgs : ∀ (vals rest : List CekValue) (π : Stack) (ρ : CekEnv) (tb : Term),
    steps (2 * vals.length) (.compute ((vals ++ rest).map Frame.applyArg ++ π) ρ (lamsT vals.length tb)) =
      .compute (rest.map Frame.applyArg ++ π) (extendAll ρ vals) tb
  | [], rest, π, ρ, tb => by simp [extendAll, lamsT, steps]
  | a :: as, rest, π, ρ, tb => by
    simp only [List.length_cons, List.cons_append, List.map_cons, lamsT, extendAll]
    rw [show 2 * (as.length + 1) = 2 + 2 * as.length by omega, steps_trans]
    have h2 : steps 2 (.compute (.applyArg a :: (List.map Frame.applyArg (as ++ rest) ++ π)) ρ
        (.Lam 0 (lamsT as.length tb))) =
        .compute (List.map Frame.applyArg (as ++ rest) ++ π) (ρ.extend a) (lamsT as.length tb) := rfl
    rw [h2]
    exact steps_telescope_applyArgs as rest π (ρ.extend a) tb

theorem scrutineeFieldCounts_exact {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) (fuel : Nat)
    (Γ : List (VarId × Expr)) (s : Expr) {env : List VarId} {ρ : CekEnv} {ts : Term} {w : CekValue}
    {tag : Nat} {fields : List CekValue} {c : Nat}
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env s = some ts) (hs : Halts ρ ts w) (hview : CaseView w tag fields)
    (hc : (scrutineeFieldCounts fuel Γ s)[tag]? = some c) :
    fields.length = c := by
  unfold scrutineeFieldCounts at hc
  split at hc
  · rename_i hl
    have hlist := knownList_sound hP fuel Γ s hl hfacts hd hlow hs
    rcases hview with rfl | ⟨c', k, rfl, hcf⟩
    · simp [ListValue] at hlist
    · cases c' <;> simp [ListValue] at hlist
      all_goals
        rename_i l
        cases l <;> simp [constToTagAndFields] at hcf <;>
          obtain ⟨rfl, rfl, rfl⟩ := hcf <;> simp at hc <;> subst hc <;> simp
  · split at hc
    · rename_i _ hpair
      obtain ⟨i, fs, rfl⟩ := constructorPair_sound hP fuel Γ s hpair hfacts hd hlow hs
      rcases hview with h | ⟨c', k, h, hcf⟩
      · cases h
      · cases h
        simp [constToTagAndFields] at hcf
        obtain ⟨rfl, rfl, rfl⟩ := hcf
        simp at hc; subst hc; simp
    · simp at hc

theorem alternative_caseField_case {fuel : Nat} (ih : CaseFieldResultSound fuel)
    (Γ : List (VarId × Expr)) (S : List CFSummary) (tag fieldIdx : Nat) (kind : FieldKind)
    (β : Budget) {env : List VarId} {ρ : CekEnv} (a : Expr) (ps : List VarId) (res : Expr)
    (fields : List CekValue) {alt : Term} {m n : Nat} {v : CekValue}
    (hps : resultParameters a = (ps, res))
    (hk : noLamResult res = true ∨ ps.length = fields.length)
    (h : knownCaseFieldKind fuel (Γ.filter (fun entry => !ps.contains entry.1))
      (S.filter (fun entry => !ps.contains entry.1)) tag fieldIdx kind res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (CFProducesB S β) Γ env ρ)
    (hsum : CaseFieldSummariesHold S env ρ β) (hbud : CFWithinBudget S env β n)
    (hfresh : freshIn env a = true) (hlow : lowerTotalExpr env a = some alt)
    (hrun : steps m (.compute (fields.map Frame.applyArg) ρ alt) = .halt v) (hm : m ≤ n) :
    CaseFieldValue tag fieldIdx kind v := by
  have hlams : a = ShapeFacts.lams ps res := by rw [← lams_resultParameters a, hps]
  subst hlams
  obtain ⟨tr, htr, rfl⟩ := lower_lams ps res env alt hlow
  obtain ⟨hfr, hd'⟩ := fresh_lams ps res env hfresh hd
  by_cases hle : ps.length ≤ fields.length
  · have hsplit : fields = fields.take ps.length ++ fields.drop ps.length := (List.take_append_drop _ _).symm
    rw [hsplit] at hrun
    obtain ⟨M, hM, hrun'⟩ := telescope_prefix_halts ps.length tr ρ (fields.take ps.length)
      (fields.drop ps.length) m v (by simp; omega) hrun
    have hdrop : dropEnv ps.reverse.length (extendAll ρ (fields.take ps.length)) = ρ := by
      have := dropEnv_extendAll ρ (fields.take ps.length)
      rwa [show (fields.take ps.length).length = ps.reverse.length by simp; omega] at this
    have hnames : ∀ entry ∈ S.filter (fun entry => !ps.contains entry.1),
        envLookupT ps.reverse entry.1 = none := fun entry hmem =>
      envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
    have hkeys : ∀ entry ∈ Γ.filter (fun entry => !ps.contains entry.1),
        envLookupT ps.reverse entry.1 = none := fun entry hmem =>
      envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
    have hΓ₀ : FactsHold (CFProducesB (S.filter (fun entry => !ps.contains entry.1)) β)
        (Γ.filter (fun entry => !ps.contains entry.1)) env ρ :=
      (hfacts.filter (fun x => !ps.contains x)
        (fun x y hxy => by simp only [contains_congr hxy])).mono
        (fun _ _ _ _ hp => hp.sub filter_mem)
    have hnc : fields.drop ps.length = [] ∨
        ∀ M' w, M' ≤ M → HaltsIn (extendAll ρ (fields.take ps.length)) tr M' w → NotCallable w := by
      rcases hk with hno | hlen_eq
      · exact .inr (fun _ _ _ hw => noLamResult_sound res hno hfr htr hw)
      · exact .inl (by simp [hlen_eq])
    refine alternative_counted_caseField (ρ := extendAll ρ (fields.take ps.length)) (alt := tr)
      (fields := fields.drop ps.length) (m := M) ?_ hnc (by rw [List.append_nil]; exact hrun')
    intro M' w hM' hw
    exact ih _ _ tag fieldIdx kind res β h hd' (FactsHold.append_fresh _ hΓ₀ hkeys hdrop)
      (CaseFieldSummariesHold.append ps.reverse (hsum.sub filter_mem) hnames hdrop)
      (CFWithinBudget.append ps.reverse ((hbud.sub filter_mem).le (by omega)) hnames)
      hfr htr hw
  · let k := ps.length - fields.length
    have hadd : ps.length = fields.length + k := by omega
    have hsteps := steps_telescope_applyArgs fields [] [] ρ (lamsT k tr)
    rw [List.append_nil, List.append_nil, ← lamsT_add, ← hadd] at hsteps
    have hk_pos : 0 < k := by omega
    have hk_lam : lamsT k tr = .Lam 0 (lamsT (k - 1) tr) := by
      rw [show k = (k - 1) + 1 by omega]; rfl
    have hlam_halt : steps (2 * fields.length + 2)
        (.compute (fields.map Frame.applyArg) ρ (lamsT ps.length tr)) =
        .halt (.VLam (lamsT (k - 1) tr) (extendAll ρ fields)) := by
      rw [steps_trans, hsteps, hk_lam]; rfl
    exact .inr ⟨lamsT (k - 1) tr, extendAll ρ fields, steps_halt_unique hrun hlam_halt⟩

theorem knownCaseFieldKind_sound : ∀ fuel, CaseFieldResultSound fuel := by
  intro fuel
  induction fuel with
  | zero => intro Γ S tag fieldIdx kind e β env ρ t n v h; simp [knownCaseFieldKind] at h
  | succ fuel ih =>
    intro Γ S tag fieldIdx kind e β env ρ t n v h hd hfacts hsum hbud hfresh hlow hv
    cases e with
    | Error =>
      rw [lowerTotalExpr_error] at hlow; cases hlow
      exact absurd hv.halts not_halts_error
    | Constr t' args =>
      simp only [knownCaseFieldKind] at h
      rw [MIR.lowerTotalExpr_constr_of_list] at hlow
      cases hta : MIR.lowerTotalExprList env args with
      | none => rw [hta] at hlow; cases hlow
      | some targs =>
        rw [hta] at hlow; cases hlow
        obtain ⟨vs, rfl, hvlen, hvs⟩ := halts_constr hv.halts
        obtain ⟨htlen, hidx⟩ := lowerTotalExprList_index hta
        refine .inl ⟨t', vs, rfl, ?_⟩
        intro heq
        subst heq
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : args[fieldIdx]? with
        | none => rw [ha] at h; cases h
        | some arg =>
          rw [ha] at h
          have hfi_lt : fieldIdx < vs.length := by
            have := (List.getElem?_eq_some_iff.mp ha).1; omega
          obtain ⟨targ, htarg⟩ : ∃ targ, targs[fieldIdx]? = some targ := by
            cases hta_i : targs[fieldIdx]? with
            | none => rw [List.getElem?_eq_none_iff] at hta_i; omega
            | some targ => exact ⟨targ, rfl⟩
          obtain ⟨fv, hfv⟩ : ∃ fv, vs[fieldIdx]? = some fv := by
            cases hvs_i : vs[fieldIdx]? with
            | none => rw [List.getElem?_eq_none_iff] at hvs_i; omega
            | some fv => exact ⟨fv, rfl⟩
          have hlowa := hidx fieldIdx arg targ ha htarg
          have hfa : freshIn env arg = true := by
            simp only [freshIn] at hfresh
            exact freshInList_iff.mp hfresh arg (List.mem_of_getElem? ha)
          have hhalt := hvs fieldIdx targ fv htarg hfv
          exact ⟨fv, hfv, matchesFieldKind_sound cfProducesB_hP fuel Γ kind arg h hfacts hd hfa hlowa hhalt⟩
    | Var x =>
      simp only [knownCaseFieldKind] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
        obtain ⟨w, k, _, _, hw, hp⟩ := hfacts x entry i hf hi
        have := halts_var hv.halts
        rw [hw] at this; cases this
        obtain ⟨t', m, ht', hm, hbud', hfr'⟩ := hp
        exact ih Γ S tag fieldIdx kind entry.2 β (by simpa using h) (hd.drop k)
          (hfacts.drop hd k) (hsum.drop hd k) hbud' hfr' ht' hm
    | Let bs body =>
      cases bs with
      | nil =>
        simp only [knownCaseFieldKind] at h
        rw [freshIn_let_nil] at hfresh
        rw [lowerTotalExpr_let_nil] at hlow
        exact ih Γ S tag fieldIdx kind body β h hd hfacts hsum hbud hfresh hlow hv
      | cons binding rest =>
        obtain ⟨x, r, er⟩ := binding
        simp only [knownCaseFieldKind] at h
        rw [freshIn_let_cons] at hfresh
        simp only [freshIn, freshInLet, Bool.and_eq_true] at hfresh
        obtain ⟨⟨hfr, hx⟩, hrest⟩ := hfresh
        rw [lowerTotalExpr_let_cons] at hlow
        obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
        obtain ⟨Nr, w, Nb, hr, hb, hsum'⟩ := haltsIn_let hv
        have hxS : ∀ entry ∈ S.filter (fun entry => !(entry.1 == x)),
            envLookupT [x] entry.1 = none := by
          intro entry hmem
          rw [envLookupT_none_iff]
          intro z hz
          simp only [List.mem_singleton] at hz
          rw [hz]
          have hf := not_contains_of_filter hmem
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hf
          cases hce : (x == entry.1) with
          | false => rfl
          | true => exact absurd (varId_beq_symm hce) (by simp [hf])
        have hfacts' : FactsHold (CFProducesB (S.filter (fun entry => !(entry.1 == x))) β)
            ((x, r) :: Γ) (x :: env) (ρ.extend w) :=
          (hfacts.mono (fun _ _ _ _ hp => hp.sub filter_mem)).push
            ⟨tr, Nr, htr, hr, (hbud.sub filter_mem).le (by omega), hfr⟩
        exact ih ((x, r) :: Γ) (S.filter (fun entry => !(entry.1 == x)))
          tag fieldIdx kind (.Let rest body) β h (hd.cons hx) hfacts'
          (CaseFieldSummariesHold.append [x] (hsum.sub filter_mem) hxS rfl)
          (CFWithinBudget.append [x] ((hbud.sub filter_mem).le (by omega)) hxS)
          (by simpa [freshIn] using hrest) htb hb
    | Case scrut alts =>
      simp only [knownCaseFieldKind, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨Ns, w, ctag, alt, fields, m, hs, hview, hget, hm, hrun⟩ := case_dispatch_counted hv
      obtain ⟨htlen, hidx⟩ := lowerTotalExprList_index htalts
      obtain ⟨a', ha'⟩ : ∃ a', alts[ctag]? = some a' := by
        cases ha : alts[ctag]? with
        | some a' => exact ⟨a', rfl⟩
        | none =>
          rw [List.getElem?_eq_none_iff] at ha
          have := (List.getElem?_eq_some_iff.mp hget).1
          omega
      have hlowa := hidx ctag a' alt ha' hget
      have hP := hall (a', ctag) (List.mk_mem_zipIdx_iff_getElem?.mpr ha')
      generalize hpr : resultParameters a' = pr at hP
      obtain ⟨ps, res⟩ := pr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
      obtain ⟨hk_or, hres⟩ := hP
      have hk_cond : noLamResult res = true ∨ ps.length = fields.length := by
        rcases hk_or with hno | ⟨hsome, heq⟩
        · exact .inl hno
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
          have hfl := scrutineeFieldCounts_exact (fun _ _ _ _ hp => (cfProducesB_hP _ _ _ _ hp).1)
            fuel Γ scrut hfacts hd hts hs.halts hview hc
          have hgetd : (scrutineeFieldCounts fuel Γ scrut).getD ctag 0 = c := by
            rw [List.getD_eq_getElem?_getD, hc]; rfl
          exact .inr (by omega)
      exact alternative_caseField_case ih Γ S tag fieldIdx kind β a' ps res fields hpr
        hk_cond hres hd hfacts hsum hbud (freshInList_iff.mp hfresh.2 a' (List.mem_of_getElem? ha'))
        hlowa hrun hm
    | Force body =>
      simp only [knownCaseFieldKind] at h
      obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
      obtain ⟨Nt, w, Nr, hNt, hr, hsum'⟩ := haltsIn_force hv
      simp only [freshIn] at hfresh
      split at h
      · rename_i delayed heq
        exact force_suspension_caseField ih h hd hsum hbud
          (resolveHead_delay cfProducesB_hP fuel Γ body heq hfacts hd hfresh htb hNt.halts)
          hr (by omega)
      · rename_i selector _ first second heq
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hsel, hfirst⟩, hsecond⟩ := h
        rcases resolveHead_select cfProducesB_hP fuel Γ body heq (beq_selector hsel) hfacts hd hfresh
          htb hNt.halts with hs | hs
        · exact force_suspension_caseField ih hfirst hd hsum hbud hs hr (by omega)
        · exact force_suspension_caseField ih hsecond hd hsum hbud hs hr (by omega)
      · cases h
    | App f a =>
      have branchCheck : ∀ selector cond first second,
          f = .App (.App selector cond) first → a = second →
          (resolveHead fuel Γ selector == Expr.Force (.Builtin .IfThenElse) ||
            resolveHead fuel Γ selector == Expr.Force (.Force (.Builtin .ChooseList))) = true →
          knownCaseFieldKind fuel Γ S tag fieldIdx kind first = true →
          knownCaseFieldKind fuel Γ S tag fieldIdx kind second = true →
          CaseFieldValue tag fieldIdx kind v := by
        intro selector cond first second hf_eq ha_eq hsel hf1 hf2
        subst hf_eq; subst ha_eq
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨⟨⟨hf_sel, hf_cond⟩, hf_1⟩, hf_2⟩ := hfresh
        obtain ⟨t12, tf, ht12, htf, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨t1, tt, ht1, htt, rfl⟩ := lowerTotalExpr_app_some ht12
        obtain ⟨tsel, tc, htsel, htc, rfl⟩ := lowerTotalExpr_app_some ht1
        obtain ⟨N12, w12, Nf, vf, Nr3, h12, hvf, happ3, hsum3⟩ := haltsIn_apply hv
        obtain ⟨N1, w1, Nt, vt, Nr2, h1, hvt, happ2, hsum2⟩ := haltsIn_apply h12
        obtain ⟨Ns, ws, Nc, vc, Nr1, hsel_h, hvc, happ1, hsum1⟩ := haltsIn_apply h1
        have hfb_cases : (∃ b, (b = .IfThenElse ∨ b = .ChooseList) ∧
            forcedBuiltin (resolveHead fuel Γ selector) =
              some (b, .more .argV (.more .argV (.one .argV)))) := by
          rcases beq_selector hsel with heq | heq
          · exact ⟨.IfThenElse, .inl rfl, by rw [heq]; rfl⟩
          · exact ⟨.ChooseList, .inr rfl, by rw [heq]; rfl⟩
        obtain ⟨b, hb_or, hfb⟩ := hfb_cases
        have hws := resolveHead_forced_halts fuel Γ selector rfl hfb
          (hfacts.mono fun _ _ _ _ hp => (cfProducesB_hP _ _ _ _ hp).1) hd htsel
        rw [halts_unique hsel_h.halts hws] at happ1
        have hw1 : w1 = .VBuiltin b [vc] (.more .argV (.one .argV)) :=
          apply_partial (b := b) (args := []) (ea := .more .argV (.more .argV (.one .argV)))
            rfl ⟨Nr1, happ1⟩
        subst hw1
        have hw12 : w12 = .VBuiltin b [vt, vc] (.one .argV) :=
          apply_partial (b := b) (args := [vc]) (ea := .more .argV (.one .argV))
            rfl ⟨Nr2, happ2⟩
        subst hw12
        have heval := apply_final (b := b) (args := [vt, vc]) (ea := .one .argV)
          rfl ⟨Nr3, happ3⟩
        rcases evalBuiltin_branch_result hb_or heval with rfl | rfl
        · exact ih Γ S tag fieldIdx kind first β hf1 hd hfacts hsum
            (hbud.le (by omega)) hf_1 htt hvt
        · exact ih Γ S tag fieldIdx kind a β hf2 hd hfacts hsum
            (hbud.le (by omega)) hf_2 htf hvf
      simp only [knownCaseFieldKind] at h
      have appSplit : ∀ (b1 b2 : Bool), (if b1 = true then true else b2) = true →
          b1 = true ∨ b2 = true := by
        intro b1 b2 hb; cases b1 <;> simp_all
      rcases appSplit _ _ h with hbr | h
      · cases f with
        | App f1 f2 =>
          cases f1 with
          | App selector cond =>
            simp only [Bool.and_eq_true] at hbr
            obtain ⟨⟨hsel, hf1⟩, hf2⟩ := hbr
            exact branchCheck selector cond f2 a rfl rfl hsel hf1 hf2
          | _ => simp at hbr
        | _ => simp at hbr
      · have hsp : applicationSpine (f.App a) = applicationSpine.go (f.App a) [] := rfl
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
        obtain ⟨htlen, _⟩ := lowerTotalExprList_index htargs
        cases head with
        | Var binder =>
          dsimp only at h
          cases hopt : (S.find? (fun entry => entry.1 == binder)).any
              (fun entry => entry.2 == (args.length, tag, fieldIdx, kind)) with
          | true =>
            cases hf : S.find? (fun entry => entry.1 == binder) with
            | none => rw [hf] at hopt; cases hopt
            | some entry =>
              rw [hf] at hopt
              simp only [Option.any_some] at hopt
              obtain ⟨hlen_eq, htag_eq, hfi_eq, hkind_eq⟩ := beq_cfSummary_tuple hopt
              obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hth
              have hlk := halts_var hhead.halts
              have hmem := List.mem_of_find?_eq_some hf
              have hbeq : (entry.1 == binder) = true := by simpa using List.find?_some hf
              have hi' : envLookupT env entry.1 = some i := by rw [envLookupT_congr hbeq]; exact hi
              have hres := hsum entry hmem i hi' wh hlk vals (by rw [hlen_eq]; omega) Nc v
                (Nat.le_trans (by omega) (hbud entry hmem (by rw [hi']; rfl))) hchain
              rw [htag_eq, hfi_eq, hkind_eq] at hres
              exact hres
          | false =>
            rw [hopt] at h
            simp only [Bool.false_or] at h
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
                simp only [Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨hlen, hres⟩ := h
                exact lam_caseField_opaque ih Γ S tag fieldIdx kind β (env := env.drop k) p b _ _ vals rfl
                  (by simp only [resultParameters, List.length_cons] at hlen ⊢; omega) hres
                  (hd.drop k) (hfacts.drop hd k) (hsum.drop hd k) (hbud.drop hd k) hfr htr hm hchain
                  (by omega)
              | Fix recursive body =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
                  beq_iff_eq] at h
                obtain ⟨⟨hne, hlen⟩, hres⟩ := h
                exact fix_caseField_case ih Γ S tag fieldIdx kind β (env := env.drop k)
                  recursive body _ _ args vals rfl hne hlen hres (hd.drop k) (hfacts.drop hd k)
                  (hsum.drop hd k) (hbud.drop hd k) hfr htr hm (by omega) hchain (by omega)
              | _ => simp at h
        | Fix recursive body =>
          dsimp only at h
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h
          obtain ⟨⟨hne, hlen⟩, hres⟩ := h
          exact fix_caseField_case ih Γ S tag fieldIdx kind β recursive body _ _ args vals rfl
            hne hlen hres hd hfacts hsum hbud hfh hth hhead (by omega) hchain (by omega)
        | Lam binder body =>
          dsimp only at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hlen, hres⟩ := h
          exact lam_caseField_case ih Γ S tag fieldIdx kind β binder body _ _ args targs vals rfl
            hlen hres hd hfacts hsum hbud hfh hfargs hth htargs hhead hvlen hargs hchain (by omega)
        | _ => simp at h
    | _ => simp [knownCaseFieldKind] at h

theorem knownCaseFieldKind_of_facts (Γ : List (VarId × Expr)) (tag fieldIdx : Nat)
    (kind : FieldKind) (e : Expr) {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue}
    (h : knownCaseFieldKind 32 Γ [] tag fieldIdx kind e = true)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env e = true)
    (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    CaseFieldValue tag fieldIdx kind v := by
  obtain ⟨m, hm⟩ := hv
  exact knownCaseFieldKind_sound 32 Γ [] tag fieldIdx kind e (fun _ => 0) h hd
    (hF.mono (cfProducesB_nil PF_hP _)) (fun _ he => by cases he) (fun _ he => by cases he)
    hfresh hlow hm

/-! ## Part 3: `FieldFactsHold`, `FieldNamesBound`, and `FieldGenRel` -/

def FieldFactsHold (F : List (VarId × FieldKind)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ entry ∈ F, ∀ i, envLookupT env entry.1 = some i →
    ∃ v, ρ.lookup (i + 1) = some v ∧ FieldKindPred entry.2 v

def FieldNamesBound (F : List (VarId × FieldKind)) (env : List VarId) : Prop :=
  ∀ entry ∈ F, (envLookupT env entry.1).isSome = true

def FieldGenFacts (Γ : List (VarId × Expr)) (F : List (VarId × FieldKind))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ FieldFactsHold F env ρ

def FieldGenRel (Γ : List (VarId × Expr)) (F : List (VarId × FieldKind))
    (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env →
    FactsScoped Γ env → FieldNamesBound F env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (FieldGenFacts Γ F env) t t'

omit sv in
theorem FieldFactsHold.nil (env : List VarId) (ρ : CekEnv) : FieldFactsHold [] env ρ :=
  fun _ h => by cases h

omit sv in
theorem FieldNamesBound.nil (env : List VarId) : FieldNamesBound [] env :=
  fun _ h => by cases h

omit sv in
theorem FieldFactsHold.filter {F : List (VarId × FieldKind)} {env : List VarId} {ρ : CekEnv}
    (keep : (VarId × FieldKind) → Bool) (h : FieldFactsHold F env ρ) :
    FieldFactsHold (F.filter keep) env ρ :=
  fun entry hmem => h entry (filter_mem entry hmem)

omit sv in
theorem FieldNamesBound.filter {F : List (VarId × FieldKind)} {env : List VarId}
    (keep : (VarId × FieldKind) → Bool) (h : FieldNamesBound F env) :
    FieldNamesBound (F.filter keep) env :=
  fun entry hmem => h entry (filter_mem entry hmem)

omit sv in
theorem FieldNamesBound.cons {F : List (VarId × FieldKind)} {env : List VarId}
    (h : FieldNamesBound F env) (x : VarId) : FieldNamesBound F (x :: env) := by
  intro entry hmem
  rw [envLookupT_cons]
  split
  · rfl
  · simp [h entry hmem]

omit sv in
theorem FieldFactsHold.extend {F : List (VarId × FieldKind)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} (w : CekValue) (h : FieldFactsHold F env ρ)
    (hx : ∀ entry ∈ F, (x == entry.1) = false) :
    FieldFactsHold F (x :: env) (ρ.extend w) := by
  intro entry hmem i hl
  rw [envLookupT_cons_neq x entry.1 env (hx entry hmem)] at hl
  cases hl' : envLookupT env entry.1 with
  | none => rw [hl'] at hl; cases hl
  | some i' =>
    rw [hl'] at hl; simp at hl; subst hl
    exact h entry hmem i' hl'

omit sv in
theorem FieldFactsHold.append_fresh {F : List (VarId × FieldKind)} {env : List VarId}
    {ρ ρ' : CekEnv} (qs : List VarId) (h : FieldFactsHold F env ρ)
    (hnames : ∀ entry ∈ F, envLookupT qs entry.1 = none)
    (hdrop : dropEnv qs.length ρ' = ρ) :
    FieldFactsHold F (qs ++ env) ρ' := by
  intro entry hmem i hl
  rw [envLookupT_append_of_none (hnames entry hmem)] at hl
  cases hl₀ : envLookupT env entry.1 with
  | none => rw [hl₀] at hl; cases hl
  | some i₀ =>
    rw [hl₀] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    obtain ⟨v, hv, hp⟩ := h entry hmem i₀ hl₀
    refine ⟨v, ?_, hp⟩
    have := dropEnv_lookup qs.length ρ' (i₀ + 1) (by omega)
    rw [hdrop] at this
    rw [show i₀ + qs.length + 1 = i₀ + 1 + qs.length by omega, ← this, hv]

omit sv in
theorem KeysBound.filter {Γ : List (VarId × Expr)} {env : List VarId}
    (keep : (VarId × Expr) → Bool) (h : KeysBound Γ env) : KeysBound (Γ.filter keep) env :=
  fun entry hmem => h entry (filter_mem entry hmem)

omit sv in
theorem FactsScoped.filter {Γ : List (VarId × Expr)} {env : List VarId}
    (h : FactsScoped Γ env) (keep : VarId → Bool)
    (congr : ∀ x y, (x == y) = true → keep x = keep y) :
    FactsScoped (Γ.filter fun e => keep e.1) env := by
  intro y entry i hf hl
  exact h y entry i (find?_filter_key keep congr y Γ hf) hl

omit sv in
theorem FactsScoped.cons_fresh {Γ : List (VarId × Expr)} {env : List VarId} {x : VarId}
    (h : FactsScoped Γ env) (hnone : Γ.find? (fun e => e.1 == x) = none) :
    FactsScoped Γ (x :: env) := by
  intro y entry i hf hl
  rw [envLookupT_cons] at hl
  split at hl
  · rename_i hxy
    have hbeq : (entry.1 == y) = true := by simpa using List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    have hnone' := List.find?_eq_none.mp hnone entry hmem
    exfalso
    have := varId_beq_trans hbeq (varId_beq_symm hxy)
    exact hnone' this
  · cases hl₀ : envLookupT env y with
    | none => rw [hl₀] at hl; cases hl
    | some i₀ =>
      rw [hl₀] at hl; simp at hl; subst hl
      obtain ⟨k, hik, hk, hs⟩ := h y entry i₀ hf hl₀
      exact ⟨k + 1, by omega, by simp; omega, hs⟩

omit sv in
theorem find?_filter_neq (Γ : List (VarId × Expr)) (x : VarId) :
    (Γ.filter fun entry => !(entry.1 == x)).find? (fun e => e.1 == x) = none := by
  cases h : (Γ.filter fun entry => !(entry.1 == x)).find? (fun e => e.1 == x) with
  | none => rfl
  | some entry =>
    have hmem := List.mem_of_find?_eq_some h
    have h1 := (List.mem_filter.mp hmem).2
    have h2 : (entry.1 == x) = true := by simpa using List.find?_some h
    rw [h2] at h1; cases h1

omit sv in
theorem filter_neq_congr (x : VarId) :
    ∀ a b : VarId, (a == b) = true → (!(a == x)) = (!(b == x)) := by
  intro a b hab
  congr 1
  cases hax : (a == x) with
  | true => exact (varId_beq_trans (varId_beq_symm hab) hax).symm
  | false =>
    cases hbx : (b == x) with
    | false => rfl
    | true => exact absurd (varId_beq_trans hab hbx) (by simp [hax])

omit sv in
theorem filter_not_contains_congr (ps : List VarId) :
    ∀ a b : VarId, (a == b) = true → (!ps.contains a) = (!ps.contains b) := by
  intro a b hab; simp only [contains_congr hab]

omit sv in
theorem not_beq_of_filter_neq {F : List (VarId × FieldKind)} {x : VarId} :
    ∀ entry ∈ F.filter (fun entry => !(entry.1 == x)), (x == entry.1) = false := by
  intro entry hmem
  have hf := (List.mem_filter.mp hmem).2
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hf
  cases hce : (x == entry.1) with
  | false => rfl
  | true => exact absurd (varId_beq_symm hce) (by simp [hf])

omit sv in
theorem envLookupT_reverse_filter_none {α : Type} {l : List (VarId × α)} {ps : List VarId}
    {entry : VarId × α} (hmem : entry ∈ l.filter (fun e => !ps.contains e.1)) :
    envLookupT ps.reverse entry.1 = none :=
  envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)

theorem FieldGenFacts.extend {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {env : List VarId} {ρ : CekEnv} {x : VarId} (w : CekValue)
    (h : FieldGenFacts Γ F env ρ)
    (hnone : Γ.find? (fun e => e.1 == x) = none)
    (hFnone : ∀ entry ∈ F, (x == entry.1) = false) :
    FieldGenFacts Γ F (x :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.extend w hFnone⟩

theorem FieldGenRel.refl (Γ : List (VarId × Expr)) (F : List (VarId × FieldKind))
    (e : Expr) : FieldGenRel Γ F e e :=
  fun _ t _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem FieldGenRel.trans {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {a b c : Expr} (h₁ : FieldGenRel Γ F a b) (h₂ : FieldGenRel Γ F b c)
    (hfr : ∀ env, freshIn env a = true → freshIn env b = true) :
    FieldGenRel Γ F a c := by
  intro env t hd hf hk hsc hfn hlow
  obtain ⟨t', hl', r₁⟩ := h₁ env t hd hf hk hsc hfn hlow
  obtain ⟨t'', hl'', r₂⟩ := h₂ env t' hd (hfr env hf) hk hsc hfn hl'
  exact ⟨t'', hl'', r₁.trans r₂⟩

theorem FieldGenRel.congr_left {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {e₀ e e' : Expr} (h : FieldGenRel Γ F e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) :
    FieldGenRel Γ F e e' := by
  intro env t hd hf hk hs hfn ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hs hfn ht

theorem FieldGenRel.congr_right {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {e e' e₀ : Expr} (h : FieldGenRel Γ F e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) :
    FieldGenRel Γ F e e' := by
  intro env t hd hf hk hs hfn ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs hfn ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem FieldGenRel.to_factRel_nil {e e' : Expr} (h : FieldGenRel [] [] e e') :
    FactRel (fun _ => True) PF [] e e' := by
  intro env t _ hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs (FieldNamesBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, FieldFactsHold.nil env ρ⟩⟩

theorem FieldGenRel.lam {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {x : VarId} {b b' : Expr}
    (h : FieldGenRel (Γ.filter fun entry => !(entry.1 == x))
      (F.filter fun entry => !(entry.1 == x)) b b') :
    FieldGenRel Γ F (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hsc hfn hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb (hd.cons hfresh.1) hfresh.2
    ((KeysBound.filter _ hk).cons x)
    (FactsScoped.cons_fresh (FactsScoped.filter hsc _ (filter_neq_congr x)) (find?_filter_neq Γ x))
    ((hfn.filter _).cons x) htb
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (G := FieldGenFacts (Γ.filter fun entry => !(entry.1 == x))
      (F.filter fun entry => !(entry.1 == x)) (x :: env))
    (fun ρ v hF => ⟨(hF.1.filter _ (filter_neq_congr x)).extend v (find?_filter_neq Γ x),
      (hF.2.filter _).extend v not_beq_of_filter_neq⟩)
    (by simpa using hr)

theorem FieldGenRel.delay {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {b b' : Expr} (h : FieldGenRel Γ F b b') : FieldGenRel Γ F (.Delay b) (.Delay b') := by
  intro env t hd hfresh hk hs hfn hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hfn htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem FieldGenRel.force {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {b b' : Expr} (h : FieldGenRel Γ F b b') : FieldGenRel Γ F (.Force b) (.Force b') := by
  intro env t hd hfresh hk hs hfn hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hfn htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem FieldGenRel.app {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {f f' a a' : Expr} (hf : FieldGenRel Γ F f f') (ha : FieldGenRel Γ F a a') :
    FieldGenRel Γ F (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hs hfn hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hs hfn htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hs hfn hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem FieldGenRel.list {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)} :
    ∀ {es es' : List Expr}, ListRel (FieldGenRel Γ F) es es' →
      ∀ env ts, EnvDistinct env → freshInList env es = true →
        KeysBound Γ env → FactsScoped Γ env → FieldNamesBound F env →
        MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (FieldGenFacts Γ F env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hd, hfresh, hk, hs, hfn, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hd hfresh.1 hk hs hfn he
        obtain ⟨tes', htes', hrs⟩ := FieldGenRel.list h.2 env tes hd hfresh.2 hk hs hfn hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem listRel_fieldGen_attach_map {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    (children : List Expr) (f : Expr → Expr) (h : ∀ c ∈ children, FieldGenRel Γ F c (f c)) :
    ListRel (FieldGenRel Γ F) children (children.attach.map fun ⟨c, _⟩ => f c) := by
  induction children with
  | nil => trivial
  | cons c cs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    refine ⟨h c (.head _), ?_⟩
    have := ih (fun c' hc' => h c' (.tail _ hc'))
    simpa [Function.comp_def] using this

theorem FieldGenRel.constr {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {tag : Nat} {es es' : List Expr} (h : ListRel (FieldGenRel Γ F) es es') :
    FieldGenRel Γ F (.Constr tag es) (.Constr tag es') := by
  intro env t hd hfresh hk hs hfn hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := FieldGenRel.list h env ts hd hfresh hk hs hfn hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem FieldGenRel.fix_lam {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {f x : VarId} {b b' : Expr}
    (h : FieldGenRel ((Γ.filter fun e => !(e.1 == f)).filter fun e => !(e.1 == x))
      ((F.filter fun e => !(e.1 == f)).filter fun e => !(e.1 == x)) b b') :
    FieldGenRel Γ F (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hfn hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hf, hx, hb⟩ := hfresh
  let Γ' := (Γ.filter fun e => !(e.1 == f)).filter fun e => !(e.1 == x)
  let F' := (F.filter fun e => !(e.1 == f)).filter fun e => !(e.1 == x)
  let s : VarId := ⟨envMax env + envMax (Γ.map Prod.fst) + envMax (F.map Prod.fst) +
    maxUidExpr b + maxUidExpr (expandFix b) + maxUidExpr (expandFix b') + f.uid + x.uid + 1, .source, "s"⟩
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
      have : (s == f) = false := by
        cases hc : (s == f)
        · rfl
        · exact absurd (varId_beq_symm hc) (by simp [hfs])
      simp only [this, Bool.false_eq_true, if_false]; simpa using hf
    have hx' : (envLookupT (f :: s :: env) x).isNone = true := by
      have hsx : (s == x) = false := by
        cases hc : (s == x)
        · rfl
        · exact absurd (varId_beq_symm hc) (by simp [hxs])
      have hx2 := hx
      rw [envLookupT_cons] at hx2 ⊢
      split
      · rename_i hfx; simp [hfx] at hx2
      · rename_i hfx
        simp only [hfx, Bool.false_eq_true, if_false, Option.isNone_map] at hx2 ⊢
        rw [envLookupT_cons]
        simp only [hsx, Bool.false_eq_true, if_false, Option.isNone_map]; exact hx2
    have hd₁ : EnvDistinct (s :: env) := hd.cons (by simp [hs_env])
    have hd₂ : EnvDistinct (f :: s :: env) := hd₁.cons hf'
    have hd₃ : EnvDistinct (x :: f :: s :: env) := hd₂.cons hx'
    have hk' : KeysBound Γ' env := KeysBound.filter _ (KeysBound.filter _ hk)
    have hs' : FactsScoped Γ' env :=
      FactsScoped.filter (FactsScoped.filter hsc _ (filter_neq_congr f)) _ (filter_neq_congr x)
    have hfn' : FieldNamesBound F' env := (hfn.filter _).filter _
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
    have hΓ_s : Γ'.find? (fun e => e.1 == s) = none := by
      cases hfg : Γ'.find? (fun e => e.1 == s) with
      | none => rfl
      | some entry =>
        have hmem : entry ∈ Γ := filter_mem _ (filter_mem _ (List.mem_of_find?_eq_some hfg))
        have hleq : entry.1.uid ≤ envMax (Γ.map Prod.fst) :=
          le_envMax (List.mem_map.mpr ⟨entry, hmem, rfl⟩)
        have hbeq : (entry.1 == s) = true := by simpa using List.find?_some hfg
        rw [VarId.beq_true_iff] at hbeq
        simp [s] at hbeq; omega
    have hΓ_f : Γ'.find? (fun e => e.1 == f) = none := by
      cases hfg : Γ'.find? (fun e => e.1 == f) with
      | none => rfl
      | some entry =>
        have hm1 : entry ∈ Γ.filter (fun e => !(e.1 == f)) :=
          filter_mem _ (List.mem_of_find?_eq_some hfg)
        have h1 := (List.mem_filter.mp hm1).2
        have h2 : (entry.1 == f) = true := by simpa using List.find?_some hfg
        rw [h2] at h1; cases h1
    have hΓ_x : Γ'.find? (fun e => e.1 == x) = none := find?_filter_neq _ x
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hd₃ hfresh₃
      (((hk'.cons s).cons f).cons x)
      (FactsScoped.cons_fresh (FactsScoped.cons_fresh (FactsScoped.cons_fresh hs' hΓ_s) hΓ_f) hΓ_x)
      (((hfn'.cons s).cons f).cons x) htb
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
      have hF_s : ∀ entry ∈ F', (s == entry.1) = false := by
        intro entry hmem
        have hmem₀ : entry ∈ F := filter_mem _ (filter_mem _ hmem)
        have hleq : entry.1.uid ≤ envMax (F.map Prod.fst) :=
          le_envMax (List.mem_map.mpr ⟨entry, hmem₀, rfl⟩)
        exact beq_false_of_uid_ne (by simp [s]; omega)
      have hF_f : ∀ entry ∈ F', (f == entry.1) = false :=
        fun entry hmem => not_beq_of_filter_neq entry (filter_mem entry hmem)
      have hF_x : ∀ entry ∈ F', (x == entry.1) = false :=
        fun entry hmem => not_beq_of_filter_neq entry hmem
      have hF0 : FieldGenFacts Γ' F' env ρ₀ :=
        ⟨(hF.1.filter _ (filter_neq_congr f)).filter _ (filter_neq_congr x),
          (hF.2.filter _).filter _⟩
      exact ((hF0.extend v₁ hΓ_s hF_s).extend v₂ hΓ_f hF_f).extend v₃ hΓ_x hF_x

theorem FieldGenRel.let_single {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {x : VarId} {r r' b b' : Expr} {er : Bool}
    (hrf_fresh : ∀ env, freshIn env r = true → freshIn env r' = true)
    (hr : FieldGenRel Γ F r r')
    (hb : FieldGenRel ((x, r') :: Γ.filter fun entry => !(entry.1 == x))
      (F.filter fun entry => !(entry.1 == x)) b b') :
    FieldGenRel Γ F (.Let [(x, r, er)] b) (.Let [(x, r', er)] b') := by
  intro env t hd hfresh hk hsc hfn hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc hfn htr
  have hk' : KeysBound ((x, r') :: Γ.filter fun entry => !(entry.1 == x)) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact (KeysBound.filter _ hk).cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ.filter fun entry => !(entry.1 == x)) (x :: env) :=
    (FactsScoped.filter hsc _ (filter_neq_congr x)).push (by simp [htr'])
  have hfn' : FieldNamesBound (F.filter fun entry => !(entry.1 == x)) (x :: env) :=
    (hfn.filter _).cons x
  obtain ⟨tb', htb', hrb⟩ := hb (x :: env) tb (hd.cons hx) hfb hk' hs' hfn' htb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  have closedTb' := MIR.lowerTotalExpr_closedAt htb'
  simp only [List.length_cons] at closedTb closedTb' hrb
  have rhs : FactRefines env.length (FieldGenFacts Γ F env)
      (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have body : FactRefines env.length (FieldGenFacts Γ F env)
      (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    exact ⟨(hF.1.filter _ (filter_neq_congr x)).push ⟨⟨tr', htr', hv⟩, hrf_fresh env hfr⟩,
      (hF.2.filter _).extend v not_beq_of_filter_neq⟩
  exact rhs.trans body

/-! ## Case with `addedFieldFacts` propagation -/

omit sv in
theorem mem_addedFieldFacts {env : List (VarId × Expr)} {scrut : Expr} {tag : Nat}
    {ps : List VarId} {entry : VarId × FieldKind}
    (h : entry ∈ addedFieldFacts env scrut tag ps) :
    ∃ idx, ps[idx]? = some entry.1 ∧ knownCaseFieldKind 32 env [] tag idx entry.2 scrut = true := by
  unfold addedFieldFacts at h
  rw [List.mem_flatMap] at h
  obtain ⟨⟨v, idx⟩, hmem_zip, hmem_fm⟩ := h
  obtain ⟨_, hlt, hveq⟩ := List.mem_zipIdx hmem_zip
  rw [List.mem_filterMap] at hmem_fm
  obtain ⟨kind, _, hk⟩ := hmem_fm
  split at hk
  · cases hk
    exact ⟨idx, by simp [hveq], by assumption⟩
  · cases hk

omit sv in
theorem envLookupT_getElem?_of_distinct : ∀ (l env : List VarId) {j : Nat} {v : VarId},
    EnvDistinct (l ++ env) → l[j]? = some v → envLookupT (l ++ env) v = some j
  | [], _, _, _, _, hj => by simp at hj
  | x :: xs, env, 0, v, _, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    rw [List.cons_append, envLookupT_cons, if_pos (varId_beq_self x)]
  | x :: xs, env, j + 1, v, hd, hj => by
    simp only [List.getElem?_cons_succ] at hj
    rw [List.cons_append, envLookupT_cons]
    have hx_ne : (x == v) = false := by
      cases hxv : (x == v)
      · rfl
      · exfalso
        have hmem : v ∈ xs := List.mem_of_getElem? hj
        have hnone : envLookupT (xs ++ env) x = none := hd.1
        rw [envLookupT_congr hxv] at hnone
        have hnot := (envLookupT_none_iff.mp hnone) v (List.mem_append_left env hmem)
        rw [varId_beq_self] at hnot; cases hnot
    simp only [hx_ne, Bool.false_eq_true, ↓reduceIte]
    simp only [envLookupT_getElem?_of_distinct xs env hd.2 hj, Option.map_some]

omit sv in
theorem envLookupT_reverse_getElem? {ps env : List VarId} (hd : EnvDistinct (ps.reverse ++ env))
    {idx : Nat} {v : VarId} (hv : ps[idx]? = some v) :
    envLookupT (ps.reverse ++ env) v = some (ps.length - 1 - idx) := by
  have hlt : idx < ps.length := (List.getElem?_eq_some_iff.mp hv).1
  have hrev : ps.reverse[ps.length - 1 - idx]? = some v := by
    rw [List.getElem?_reverse (by omega)]
    rw [show ps.length - 1 - (ps.length - 1 - idx) = idx by omega]
    exact hv
  exact envLookupT_getElem?_of_distinct ps.reverse env hd hrev

omit sv in
theorem closedAt_lamsT : ∀ (k d : Nat) (t : Term),
    closedAt (d + k) t = true → closedAt d (lamsT k t) = true
  | 0, d, t, h => by simpa [lamsT] using h
  | k + 1, d, t, h => by
    simp only [lamsT, closedAt]
    exact closedAt_lamsT k (d + 1) t (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)

theorem factRefines_lams {d : Nat} {F₀ G : CekEnv → Prop} :
    ∀ (k : Nat) {tb tb' : Term},
      closedAt (d + k) tb = true → closedAt (d + k) tb' = true →
      (∀ ρ (ws : List CekValue), ws.length = k → F₀ ρ → G (extendAll ρ ws)) →
      FactRefines (d + k) G tb tb' →
      FactRefines d F₀ (lamsT k tb) (lamsT k tb')
  | 0, tb, tb', _, _, hG, hb => by
    simpa [lamsT] using hb.mono fun ρ hF => hG ρ [] rfl hF
  | k + 1, tb, tb', hc, hc', hG, hb => by
    simp only [lamsT]
    refine factRefines_lam 0 0
      (closedAt_lamsT k (d + 1) tb (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc))
      (closedAt_lamsT k (d + 1) tb' (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc'))
      (G := fun ρ => ∃ ρ₀ v₀, F₀ ρ₀ ∧ ρ = ρ₀.extend v₀)
      (fun ρ v hF => ⟨ρ, v, hF, rfl⟩) ?_
    exact factRefines_lams k (d := d + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc)
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc')
      (fun ρ ws hlen hF => by
        obtain ⟨ρ₀, v₀, hF₀, rfl⟩ := hF
        simpa [extendAll] using hG ρ₀ (v₀ :: ws) (by simp [hlen]) hF₀)
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hb)

omit sv in
theorem wrapLams_eq_shapeLams (ps : List VarId) (body : Expr) :
    CaseFieldUnwrap.wrapLams ps body = ShapeFacts.lams ps body := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [CaseFieldUnwrap.wrapLams, ShapeFacts.lams, ih]

omit sv in
theorem lowerTotalExpr_lams_of_body : ∀ (ps : List VarId) (env : List VarId) (body : Expr) (tb : Term),
    EnvDistinct (ps.reverse ++ env) →
    lowerTotalExpr (ps.reverse ++ env) body = some tb →
    lowerTotalExpr env (ShapeFacts.lams ps body) = some (lamsT ps.length tb)
  | [], env, body, tb, _, h => by simpa [ShapeFacts.lams, lamsT] using h
  | p :: ps, env, body, tb, hd, h => by
    simp only [ShapeFacts.lams, MIR.lowerTotalExpr_lam]
    have h' : lowerTotalExpr (ps.reverse ++ p :: env) body = some tb := by
      simpa [List.reverse_cons, List.append_assoc] using h
    have hd' : EnvDistinct (ps.reverse ++ p :: env) := by
      simpa [List.reverse_cons, List.append_assoc] using hd
    rw [lowerTotalExpr_lams_of_body ps (p :: env) body tb hd' h']
    simp [lamsT]

omit sv in
theorem cf_valueListWellFormed_take : ∀ (n : Nat) {vs : List CekValue},
    ValueListWellFormed vs → ValueListWellFormed (vs.take n)
  | 0, _, _ => .nil
  | _ + 1, [], _ => .nil
  | n + 1, _ :: _, .cons hw hrest => .cons hw (cf_valueListWellFormed_take n hrest)

omit sv in
theorem cf_valueListWellFormed_drop : ∀ (n : Nat) {vs : List CekValue},
    ValueListWellFormed vs → ValueListWellFormed (vs.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => .nil
  | n + 1, _ :: _, .cons _ hrest => cf_valueListWellFormed_drop n hrest

omit sv in
theorem cf_extendAll_length : ∀ (ρ : CekEnv) (ws : List CekValue),
    (extendAll ρ ws).length = ρ.length + ws.length
  | ρ, [] => by simp [extendAll]
  | ρ, w :: ws => by
    simp only [extendAll, List.length_cons, cf_extendAll_length (ρ.extend w) ws]
    have hl : (ρ.extend w).length = ρ.length + 1 := rfl
    omega

omit sv in
theorem cf_extendAll_append : ∀ (ρ : CekEnv) (xs ys : List CekValue),
    extendAll ρ (xs ++ ys) = extendAll (extendAll ρ xs) ys
  | _, [], _ => rfl
  | ρ, x :: xs, ys => cf_extendAll_append (ρ.extend x) xs ys

theorem caseAlt_obsRefines {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {s alt body' : Expr} {ps : List VarId} {body : Expr} {tag : Nat}
    {env : List VarId} {ρ : CekEnv} {π : Stack} {ts talt tbody' : Term}
    {w : CekValue} {fields : List CekValue}
    (hw : Halts ρ ts w) (hview : CaseView w tag fields)
    (hts : lowerTotalExpr env s = some ts) (hfs : freshIn env s = true)
    (hF : FieldGenFacts Γ F env ρ) (hd : EnvDistinct env)
    (henv : EnvWellFormed env.length ρ) (hlen : env.length ≤ ρ.length)
    (hπ : StackWellFormed π) (hfields_wf : ValueListWellFormed fields)
    (hps : resultParameters alt = (ps, body))
    (hfalt : freshIn env alt = true) (halt : lowerTotalExpr env alt = some talt)
    (htbody' : lowerTotalExpr (ps.reverse ++ env) body' = some tbody')
    (hrbody : ∀ tbody, lowerTotalExpr (ps.reverse ++ env) body = some tbody →
      FactRefines (ps.reverse ++ env).length
        (FieldGenFacts (Γ.filter fun e => !ps.contains e.1)
          (addedFieldFacts Γ s tag ps ++ F.filter fun e => !ps.contains e.1)
          (ps.reverse ++ env))
        tbody tbody') :
    ∃ talt', lowerTotalExpr env (CaseFieldUnwrap.wrapLams ps body') = some talt' ∧
      ObsRefines (.compute (fields.map Frame.applyArg ++ π) ρ talt)
        (.compute (fields.map Frame.applyArg ++ π) ρ talt') := by
  have hlams : alt = ShapeFacts.lams ps body := by rw [← lams_resultParameters alt, hps]
  rw [hlams] at halt hfalt
  obtain ⟨tbody, htbody, rfl⟩ := lower_lams ps body env talt halt
  obtain ⟨_, hd'⟩ := fresh_lams ps body env hfalt hd
  have htalt' : lowerTotalExpr env (CaseFieldUnwrap.wrapLams ps body') = some (lamsT ps.length tbody') := by
    rw [wrapLams_eq_shapeLams]
    exact lowerTotalExpr_lams_of_body ps env body' tbody' hd' htbody'
  refine ⟨lamsT ps.length tbody', htalt', ?_⟩
  have hdrop : ∀ (ws : List CekValue), ws.length = ps.length →
      dropEnv ps.reverse.length (extendAll ρ ws) = ρ := by
    intro ws hws
    have := dropEnv_extendAll ρ ws
    rwa [show ws.length = ps.reverse.length by simp [hws]] at this
  have hΓkeys : ∀ entry ∈ Γ.filter (fun e => !ps.contains e.1),
      envLookupT ps.reverse entry.1 = none := fun entry hmem =>
    envLookupT_reverse_filter_none hmem
  have hFkeys : ∀ entry ∈ F.filter (fun e => !ps.contains e.1),
      envLookupT ps.reverse entry.1 = none := fun entry hmem =>
    envLookupT_reverse_filter_none hmem
  have hadded_sound : ∀ entry ∈ addedFieldFacts Γ s tag ps,
      ∃ (idx : Nat) (fv : CekValue),
        ps[idx]? = some entry.1 ∧ fields[idx]? = some fv ∧ FieldKindPred entry.2 fv := by
    intro entry hmem
    obtain ⟨idx, hps_idx, hkcf⟩ := mem_addedFieldFacts hmem
    have hcfv := knownCaseFieldKind_of_facts Γ tag idx entry.2 s hkcf hF.1 hd hfs hts hw
    rcases hcfv with ⟨t', fs', rfl, hf_eq⟩ | ⟨tb, ρ', rfl⟩
    · rcases hview with h0 | ⟨c, _, h0, _⟩
      · cases h0
        obtain ⟨fv, hfv, hpred⟩ := hf_eq rfl
        exact ⟨idx, fv, hps_idx, hfv, hpred⟩
      · cases h0
    · rcases hview with h0 | ⟨c, _, h0, _⟩ <;> cases h0
  have hfacts_ext : ∀ (ws : List CekValue), ws.length = ps.length →
      (∀ idx fv, idx < ps.length → fields[idx]? = some fv → ws[idx]? = some fv) →
      FieldGenFacts (Γ.filter fun e => !ps.contains e.1)
        (addedFieldFacts Γ s tag ps ++ F.filter fun e => !ps.contains e.1)
        (ps.reverse ++ env) (extendAll ρ ws) := by
    intro ws hws hagree
    refine ⟨FactsHold.append_fresh ps.reverse (hF.1.filter _ (filter_not_contains_congr ps))
      hΓkeys (hdrop ws hws), ?_⟩
    intro entry hmem i hi
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨idx, fv, hps_idx, hfields_idx, hpred⟩ := hadded_sound entry hmem
      have hidx_lt : idx < ps.length := (List.getElem?_eq_some_iff.mp hps_idx).1
      have hi' := envLookupT_reverse_getElem? hd' hps_idx
      rw [hi'] at hi; cases hi
      refine ⟨fv, ?_, hpred⟩
      rw [lookup_extendAll_lt ρ ws (ps.length - 1 - idx) (by omega)]
      rw [List.getElem?_reverse (by omega)]
      rw [show ws.length - 1 - (ps.length - 1 - idx) = idx by omega]
      exact hagree idx fv hidx_lt hfields_idx
    · exact FieldFactsHold.append_fresh ps.reverse (hF.2.filter _) hFkeys (hdrop ws hws)
        entry hmem i hi
  by_cases hle : ps.length ≤ fields.length
  · have hsplit : fields = fields.take ps.length ++ fields.drop ps.length :=
      (List.take_append_drop _ _).symm
    have htlen : (fields.take ps.length).length = ps.length := by simp; omega
    have hr := hrbody tbody htbody
    have hstepsL : Reaches (.compute (fields.map Frame.applyArg ++ π) ρ (lamsT ps.length tbody))
        (.compute ((fields.drop ps.length).map Frame.applyArg ++ π)
          (extendAll ρ (fields.take ps.length)) tbody) := by
      refine ⟨2 * ps.length, ?_⟩
      have hstp := steps_telescope_applyArgs (fields.take ps.length) (fields.drop ps.length) π ρ tbody
      rw [← hsplit, htlen] at hstp
      exact hstp
    have hstepsR : Reaches (.compute (fields.map Frame.applyArg ++ π) ρ (lamsT ps.length tbody'))
        (.compute ((fields.drop ps.length).map Frame.applyArg ++ π)
          (extendAll ρ (fields.take ps.length)) tbody') := by
      refine ⟨2 * ps.length, ?_⟩
      have hstp := steps_telescope_applyArgs (fields.take ps.length) (fields.drop ps.length) π ρ tbody'
      rw [← hsplit, htlen] at hstp
      exact hstp
    refine obsRefines_of_reaches hstepsL hstepsR ?_
    have hwf_ext := envWellFormed_extendAll env.length (fields.take ps.length)
      henv hlen (cf_valueListWellFormed_take ps.length hfields_wf)
    have hlen_ext : env.length + (fields.take ps.length).length ≤
        (extendAll ρ (fields.take ps.length)).length := by
      rw [cf_extendAll_length]; omega
    have hstk := stackWellFormed_applyArgs (cf_valueListWellFormed_drop ps.length hfields_wf) hπ
    have hfg := hfacts_ext (fields.take ps.length) htlen (fun idx fv hlt hget => by
      rw [List.getElem?_take_of_lt hlt]; exact hget)
    simp only [List.length_append, List.length_reverse] at hr
    rw [htlen] at hwf_ext hlen_ext
    rw [Nat.add_comm env.length ps.length] at hwf_ext hlen_ext
    exact hr (extendAll ρ (fields.take ps.length)) ((fields.drop ps.length).map Frame.applyArg ++ π)
      hwf_ext hlen_ext hstk hfg
  · have hlt : fields.length < ps.length := by omega
    let k := ps.length - fields.length
    have hadd : ps.length = fields.length + k := by omega
    have hstepsL : Reaches (.compute (fields.map Frame.applyArg ++ π) ρ (lamsT ps.length tbody))
        (.compute π (extendAll ρ fields) (lamsT k tbody)) := by
      refine ⟨2 * fields.length, ?_⟩
      rw [hadd, lamsT_add]
      simpa using steps_telescope_applyArgs fields [] π ρ (lamsT k tbody)
    have hstepsR : Reaches (.compute (fields.map Frame.applyArg ++ π) ρ (lamsT ps.length tbody'))
        (.compute π (extendAll ρ fields) (lamsT k tbody')) := by
      refine ⟨2 * fields.length, ?_⟩
      rw [hadd, lamsT_add]
      simpa using steps_telescope_applyArgs fields [] π ρ (lamsT k tbody')
    refine obsRefines_of_reaches hstepsL hstepsR ?_
    have hwf_ext := envWellFormed_extendAll env.length fields henv hlen hfields_wf
    have hlen_ext : env.length + fields.length ≤ (extendAll ρ fields).length := by
      rw [cf_extendAll_length]; omega
    have hc := MIR.lowerTotalExpr_closedAt htbody
    have hc' := MIR.lowerTotalExpr_closedAt htbody'
    simp only [List.length_append, List.length_reverse, hadd, Nat.add_comm (fields.length + k) env.length,
      ← Nat.add_assoc] at hc hc'
    have hr := hrbody tbody htbody
    simp only [List.length_append, List.length_reverse, hadd, Nat.add_comm (fields.length + k) env.length,
      ← Nat.add_assoc] at hr
    refine factRefines_lams k hc hc' (fun ρ' ws hws hρ' => ?_) hr (extendAll ρ fields) π
      hwf_ext hlen_ext hπ rfl
    subst hρ'
    rw [← cf_extendAll_append]
    exact hfacts_ext (fields ++ ws) (by simp [hws, hadd]) (fun idx fv _ hget => by
      have hidx_lt : idx < fields.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [List.getElem?_append_left hidx_lt]; exact hget)

theorem FieldGenRel.case_unwrap {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {s s' : Expr} {alts alts' : List Expr}
    (hs : FieldGenRel Γ F s s')
    (hlen_alts : alts'.length = alts.length)
    (halts : ∀ (tag : Nat) (alt alt' : Expr), alts[tag]? = some alt → alts'[tag]? = some alt' →
      ∃ ps body body', resultParameters alt = (ps, body) ∧ alt' = CaseFieldUnwrap.wrapLams ps body' ∧
        FieldGenRel (Γ.filter fun e => !ps.contains e.1)
          (addedFieldFacts Γ s tag ps ++ F.filter fun e => !ps.contains e.1) body body') :
    FieldGenRel Γ F (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hfn hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hfs, hfalts⟩ := hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hrs⟩ := hs env ts hd hfs hk hsc hfn hts
  obtain ⟨htlen, hidx⟩ := lowerTotalExprList_index htalts
  have lower_alt : ∀ (tag : Nat) (alt alt' : Expr) (talt : Term),
      alts[tag]? = some alt → alts'[tag]? = some alt' → lowerTotalExpr env alt = some talt →
      ∃ talt', lowerTotalExpr env alt' = some talt' := by
    intro tag alt alt' talt ha ha' htalt
    obtain ⟨ps, body, body', hps, rfl, hbody⟩ := halts tag alt alt' ha ha'
    have hfalt : freshIn env alt = true := freshInList_iff.mp hfalts alt (List.mem_of_getElem? ha)
    have hlams : alt = ShapeFacts.lams ps body := by rw [← lams_resultParameters alt, hps]
    rw [hlams] at htalt hfalt
    obtain ⟨tbody, htbody, _⟩ := lower_lams ps body env talt htalt
    obtain ⟨hfbody, hd'⟩ := fresh_lams ps body env hfalt hd
    have hk' : KeysBound (Γ.filter fun e => !ps.contains e.1) (ps.reverse ++ env) := by
      intro entry hmem
      have hmem0 := filter_mem entry hmem
      have hnone := envLookupT_reverse_filter_none hmem
      rw [envLookupT_append_of_none hnone]
      cases hlo : envLookupT env entry.1 with
      | none =>
        have := hk entry hmem0
        rw [hlo] at this; cases this
      | some _ => simp
    have hs' : FactsScoped (Γ.filter fun e => !ps.contains e.1) (ps.reverse ++ env) := by
      have hs0 := FactsScoped.filter hsc _ (filter_not_contains_congr ps)
      intro y entry i hf_y hl_y
      have hmem := List.mem_of_find?_eq_some hf_y
      have hnone := envLookupT_reverse_filter_none hmem
      have hbeq : (entry.1 == y) = true := by simpa using List.find?_some hf_y
      have hnone_y : envLookupT ps.reverse y = none := by
        rw [← envLookupT_congr hbeq]; exact hnone
      rw [envLookupT_append_of_none hnone_y] at hl_y
      cases hl₀ : envLookupT env y with
      | none => rw [hl₀] at hl_y; cases hl_y
      | some i₀ =>
        rw [hl₀] at hl_y; simp at hl_y; subst hl_y
        obtain ⟨k, hik, hk₀, hs₀⟩ := hs0 y entry i₀ hf_y hl₀
        refine ⟨ps.reverse.length + k, by simp only [List.length_reverse]; omega,
          by simp only [List.length_append, List.length_reverse]; omega, ?_⟩
        rw [← List.drop_drop, List.drop_left]; exact hs₀
    have hfn' : FieldNamesBound (addedFieldFacts Γ s tag ps ++ F.filter fun e => !ps.contains e.1)
        (ps.reverse ++ env) := by
      intro entry hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · obtain ⟨idx, hps_idx, _⟩ := mem_addedFieldFacts hmem
        rw [envLookupT_reverse_getElem? hd' hps_idx]; rfl
      · have hnone := envLookupT_reverse_filter_none hmem
        rw [envLookupT_append_of_none hnone]
        cases hlo : envLookupT env entry.1 with
        | none =>
          have := hfn entry (filter_mem entry hmem)
          rw [hlo] at this; cases this
        | some _ => simp
    obtain ⟨tbody', htbody', _⟩ := hbody (ps.reverse ++ env) tbody hd' hfbody hk' hs' hfn' htbody
    rw [wrapLams_eq_shapeLams]
    exact ⟨lamsT ps.length tbody', lowerTotalExpr_lams_of_body ps env body' tbody' hd' htbody'⟩
  have htalts'_ex : ∃ talts', MIR.lowerTotalExprList env alts' = some talts' := by
    have : ∀ (k : Nat) (as' : List Expr), as'.length ≤ alts'.length →
        (∀ j a', as'[j]? = some a' → alts'[k + j]? = some a') →
        ∃ tas', MIR.lowerTotalExprList env as' = some tas' := by
      intro k as'
      induction as' generalizing k with
      | nil => intro _ _; exact ⟨[], MIR.lowerTotalExprList_nil env⟩
      | cons a' rest ih =>
        intro hlen_le hget_all
        have ha' : alts'[k]? = some a' := by simpa using hget_all 0 a' rfl
        have hk_lt : k < alts'.length := (List.getElem?_eq_some_iff.mp ha').1
        have ha : ∃ alt, alts[k]? = some alt := by
          cases ha0 : alts[k]? with
          | some alt => exact ⟨alt, rfl⟩
          | none => rw [List.getElem?_eq_none_iff] at ha0; omega
        obtain ⟨alt, ha⟩ := ha
        have hta : ∃ talt, talts[k]? = some talt := by
          cases ht0 : talts[k]? with
          | some talt => exact ⟨talt, rfl⟩
          | none => rw [List.getElem?_eq_none_iff] at ht0; omega
        obtain ⟨talt, hta⟩ := hta
        obtain ⟨talt', htalt'⟩ := lower_alt k alt a' talt ha ha' (hidx k alt talt ha hta)
        obtain ⟨trest, htrest⟩ := ih (k + 1) (by simp at hlen_le; omega)
          (fun j b hb => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hget_all (j + 1) b hb)
        exact ⟨talt' :: trest, by rw [MIR.lowerTotalExprList_cons, htalt', htrest]; rfl⟩
    exact this 0 alts' (Nat.le_refl _) (fun j a' h => by simpa using h)
  obtain ⟨talts', htalts'⟩ := htalts'_ex
  obtain ⟨htlen', hidx'⟩ := lowerTotalExprList_index htalts'
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  have hclosedAlts' : closedAtList env.length talts' = true := lowerTotalExprList_closedAtList htalts'
  refine obsRefines_trans (s₂ := .compute π ρ (.Case ts talts')) ?_ ?_
  · apply obsRefines_of_step
    simp only [step]
    apply obsRefines_of_continuation
    intro w hw
    have hw_wf := halts_wellFormed henv hlen (MIR.lowerTotalExpr_closedAt hts) hw
    have dispatch : ∀ (tag : Nat) (fields : List CekValue),
        CaseView w tag fields → ValueListWellFormed fields →
        ObsRefines
          (match talts[tag]? with
            | some alt => State.compute (fields.map Frame.applyArg ++ π) ρ alt | none => .error)
          (match talts'[tag]? with
            | some alt => State.compute (fields.map Frame.applyArg ++ π) ρ alt | none => .error) := by
      intro tag fields hview hfields_wf
      cases hget : talts[tag]? with
      | none =>
        have hlt : talts.length ≤ tag := List.getElem?_eq_none_iff.mp hget
        have hget' : talts'[tag]? = none := List.getElem?_eq_none_iff.mpr (by omega)
        rw [hget']; exact obsRefines_refl _
      | some talt =>
        have hlt : tag < talts.length := (List.getElem?_eq_some_iff.mp hget).1
        obtain ⟨alt, ha⟩ : ∃ alt, alts[tag]? = some alt :=
          ⟨alts[tag]'(by omega), List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
        obtain ⟨alt', ha'⟩ : ∃ alt', alts'[tag]? = some alt' :=
          ⟨alts'[tag]'(by omega), List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
        obtain ⟨talt', hget'⟩ : ∃ talt', talts'[tag]? = some talt' :=
          ⟨talts'[tag]'(by omega), List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
        rw [hget']
        have htalt := hidx tag alt talt ha hget
        have htalt' := hidx' tag alt' talt' ha' hget'
        obtain ⟨ps, body, body', hps, rfl, hbody⟩ := halts tag alt alt' ha ha'
        have hfalt : freshIn env alt = true := freshInList_iff.mp hfalts alt (List.mem_of_getElem? ha)
        have hlams : alt = ShapeFacts.lams ps body := by rw [← lams_resultParameters alt, hps]
        have hfalt_lams := hfalt
        rw [hlams] at hfalt_lams
        obtain ⟨hfbody, hd'⟩ := fresh_lams ps body env hfalt_lams hd
        have hk' : KeysBound (Γ.filter fun e => !ps.contains e.1) (ps.reverse ++ env) := by
          intro entry hmem
          have hmem0 := filter_mem entry hmem
          have hnone := envLookupT_reverse_filter_none hmem
          rw [envLookupT_append_of_none hnone]
          cases hlo : envLookupT env entry.1 with
          | none => have := hk entry hmem0; rw [hlo] at this; cases this
          | some _ => simp
        have hs' : FactsScoped (Γ.filter fun e => !ps.contains e.1) (ps.reverse ++ env) := by
          have hs0 := FactsScoped.filter hsc _ (filter_not_contains_congr ps)
          intro y entry i hf_y hl_y
          have hmem := List.mem_of_find?_eq_some hf_y
          have hnone := envLookupT_reverse_filter_none hmem
          have hbeq : (entry.1 == y) = true := by simpa using List.find?_some hf_y
          have hnone_y : envLookupT ps.reverse y = none := by
            rw [← envLookupT_congr hbeq]; exact hnone
          rw [envLookupT_append_of_none hnone_y] at hl_y
          cases hl₀ : envLookupT env y with
          | none => rw [hl₀] at hl_y; cases hl_y
          | some i₀ =>
            rw [hl₀] at hl_y; simp at hl_y; subst hl_y
            obtain ⟨k, hik, hk₀, hs₀⟩ := hs0 y entry i₀ hf_y hl₀
            refine ⟨ps.reverse.length + k, by simp only [List.length_reverse]; omega,
              by simp only [List.length_append, List.length_reverse]; omega, ?_⟩
            rw [← List.drop_drop, List.drop_left]; exact hs₀
        have hfn' : FieldNamesBound (addedFieldFacts Γ s tag ps ++ F.filter fun e => !ps.contains e.1)
            (ps.reverse ++ env) := by
          intro entry hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · obtain ⟨idx, hps_idx, _⟩ := mem_addedFieldFacts hmem
            rw [envLookupT_reverse_getElem? hd' hps_idx]; rfl
          · have hnone := envLookupT_reverse_filter_none hmem
            rw [envLookupT_append_of_none hnone]
            cases hlo : envLookupT env entry.1 with
            | none => have := hfn entry (filter_mem entry hmem); rw [hlo] at this; cases this
            | some _ => simp
        have htbody'_ex : ∃ tbody', lowerTotalExpr (ps.reverse ++ env) body' = some tbody' := by
          have htalt_lams := htalt
          rw [hlams] at htalt_lams
          obtain ⟨tbody, htbody, _⟩ := lower_lams ps body env talt htalt_lams
          obtain ⟨tbody', htbody', _⟩ := hbody (ps.reverse ++ env) tbody hd' hfbody hk' hs' hfn' htbody
          exact ⟨tbody', htbody'⟩
        obtain ⟨tbody', htbody'⟩ := htbody'_ex
        obtain ⟨talt'', htalt'', hobs⟩ := caseAlt_obsRefines hw hview hts hfs hF hd henv hlen hπ
          hfields_wf hps hfalt htalt htbody'
          (fun tbody htb => by
            obtain ⟨t'', ht'', hr''⟩ := hbody (ps.reverse ++ env) tbody hd' hfbody hk' hs' hfn' htb
            rw [htbody'] at ht''; cases ht''; exact hr'')
        rw [htalt'] at htalt''; cases htalt''
        exact hobs
    apply obsRefines_of_step
    cases hw_wf with
    | vconstr tag hfields => exact dispatch tag _ (.inl rfl) hfields
    | vcon c =>
      simp only [step]
      cases hc : constToTagAndFields c with
      | none => exact obsRefines_refl _
      | some triple =>
        obtain ⟨tag, numCtors, fields⟩ := triple
        simp only [htlen, htlen', hlen_alts]
        split
        · exact obsRefines_refl _
        · have hvcon := constToTagAndFields_fields_vcon c
          rw [hc] at hvcon
          exact dispatch tag fields (.inr ⟨c, numCtors, rfl, hc⟩) (valueListWellFormed_map_vcon hvcon)
    | vlam _ _ _ | vdelay _ _ _ | vbuiltin _ _ _ => exact obsRefines_refl _
  · apply obsRefines_of_step
    simp only [step]
    exact hrs ρ _ henv hlen (.cons (.caseScrutinee henv hlen hclosedAlts') hπ) hF

/-! ## Part 4: Rewrites, freshness, walk, and `simplifyCaseFieldUnwrap_refines` -/

omit sv in
theorem hasFieldKind_exists {F : List (VarId × FieldKind)} {v : VarId} {kind : FieldKind}
    (h : hasFieldKind F v kind = true) :
    ∃ entry ∈ F, (entry.1 == v) = true ∧ entry.2 = kind := by
  unfold hasFieldKind at h
  rw [List.any_eq_true] at h
  obtain ⟨entry, hmem, hb⟩ := h
  simp only [Bool.and_eq_true] at hb
  refine ⟨entry, hmem, hb.1, ?_⟩
  cases ek : entry.2 <;> cases kind <;> first | rfl | (rw [ek] at hb; cases hb.2)

theorem roundTrip_field_rel {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {outer inner : Expr} {v : VarId} {outerB innerB : BuiltinFun} {kind : FieldKind}
    (houter : resolveHead 64 Γ outer = .Builtin outerB)
    (hinner : resolveHead 64 Γ inner = .Builtin innerB)
    (houter_args : expectedArgs outerB = .one .argV)
    (hinner_args : expectedArgs innerB = .one .argV)
    (hhas : hasFieldKind F v kind = true)
    (hrt : ∀ vl, FieldKindPred kind vl →
      ∃ vm, evalBuiltin innerB [vl] = some vm ∧ evalBuiltin outerB [vm] = some vl) :
    FieldGenRel Γ F (.App outer (.App inner (.Var v))) (.Var v) := by
  intro env t hd hfresh hk hsc hfn hlow
  obtain ⟨to_, tia, hto, htia, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨ti_, tv, hti, htv, rfl⟩ := lowerTotalExpr_app_some htia
  obtain ⟨iv, hiv, rfl⟩ := lowerTotalExpr_var_some htv
  refine ⟨.Var (iv + 1), by rw [lowerTotalExpr_var, hiv]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨entry, hmem, hbeq, rfl⟩ := hasFieldKind_exists hhas
  have hiv' : envLookupT env entry.1 = some iv := by rw [envLookupT_congr hbeq]; exact hiv
  obtain ⟨vl, hvl, hpred⟩ := hF.2 entry hmem iv hiv'
  obtain ⟨vm, hev_in, hev_out⟩ := hrt vl hpred
  have ht_outer := resolveHead_forced_halts 64 Γ outer houter (b := outerB)
    (rem := expectedArgs outerB) rfl (hF.1.mono PF_produces) hd hto
  have ht_inner := resolveHead_forced_halts 64 Γ inner hinner (b := innerB)
    (rem := expectedArgs innerB) rfl (hF.1.mono PF_produces) hd hti
  rw [houter_args] at ht_outer
  rw [hinner_args] at ht_inner
  have hsrc : Reaches (.compute π ρ (.Apply to_ (.Apply ti_ (.Var (iv + 1))))) (.ret π vl) := by
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack ht_outer _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack ht_inner _) ?_
    refine reaches_trans
      (s₂ := .ret (.funV (.VBuiltin innerB [] (.one .argV)) ::
        .funV (.VBuiltin outerB [] (.one .argV)) :: π) vl)
      (reaches_of_steps 2 (by simp [steps, step, hvl])) ?_
    exact ⟨2, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_in, hev_out]⟩
  exact obsRefines_of_reaches hsrc (reaches_of_steps 1 (by simp [steps, step, hvl]))
    (obsRefines_refl _)

theorem ite_boolField_rel {Γ : List (VarId × Expr)} {F : List (VarId × FieldKind)}
    {sel arg1 arg2 : Expr} {v : VarId}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (hhas : hasFieldKind F v .bool = true)
    (hpt : isPure arg1 = true) (hpf : isPure arg2 = true) :
    FieldGenRel Γ F (.Force (.App (.App (.App sel (.Var v)) arg1) arg2))
      (.Case (.Var v) [unwrapForce arg2, unwrapForce arg1]) := by
  intro env t hd hfresh hk hsc hfn hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ta, tf, hta, htf, rfl⟩ := lowerTotalExpr_app_some htx
  obtain ⟨tb, tt, htb, htt, rfl⟩ := lowerTotalExpr_app_some hta
  obtain ⟨ts, tv, hts, htv, rfl⟩ := lowerTotalExpr_app_some htb
  obtain ⟨iv, hiv, rfl⟩ := lowerTotalExpr_var_some htv
  obtain ⟨tt', htt', hobs_t⟩ := unwrapForce_lower_val htt
  obtain ⟨tf', htf', hobs_f⟩ := unwrapForce_lower_val htf
  refine ⟨.Case (.Var (iv + 1)) [tf', tt'], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hiv]
    simp [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, htf', htt']
  · intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.1.mono PF_produces) hd hts
    obtain ⟨vt, hvt⟩ := Purity.isPure_halts (expandFix arg1) tt env ρ
      (Purity.isPure_expandFix arg1 hpt) htt hws
    obtain ⟨vf, hvf⟩ := Purity.isPure_halts (expandFix arg2) tf env ρ
      (Purity.isPure_expandFix arg2 hpf) htf hws
    obtain ⟨entry, hmem, hbeq, heq_k⟩ := hasFieldKind_exists hhas
    have hiv' : envLookupT env entry.1 = some iv := by rw [envLookupT_congr hbeq]; exact hiv
    obtain ⟨vl, hvl, hpred⟩ := hF.2 entry hmem iv hiv'
    rw [heq_k] at hpred
    obtain ⟨c, rfl⟩ := hpred
    have hvar : Halts ρ (.Var (iv + 1)) (.VCon (.Bool c)) := halts_var_of_lookup hvl
    have hsrc : Reaches
        (.compute π ρ (.Force (.Apply (.Apply (.Apply ts (.Var (iv + 1))) tt) tf)))
        (.ret (.force :: π) (if c then vt else vf)) := by
      refine reaches_trans (reaches_of_steps 4 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hvar _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hvt _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hvf _) ?_
      refine ⟨1, ?_⟩
      cases c <;> rfl
    have htgt : Reaches (.compute π ρ (.Case (.Var (iv + 1)) [tf', tt']))
        (.ret (.caseScrutinee [tf', tt'] ρ :: π) (.VCon (.Bool c))) :=
      reaches_trans (reaches_of_steps 1 rfl) (halts_on_stack hvar _)
    cases c with
    | true =>
      exact obsRefines_of_reaches hsrc (reaches_trans htgt (reaches_of_steps 1 rfl))
        (hobs_t ρ π vt hvt)
    | false =>
      exact obsRefines_of_reaches hsrc (reaches_trans htgt (reaches_of_steps 1 rfl))
        (hobs_f ρ π vf hvf)

theorem caseFieldRewrite_rel (Γ : List (VarId × Expr)) (F : List (VarId × FieldKind)) (e : Expr) :
    FieldGenRel Γ F e (caseFieldRewrite Γ F e) := by
  unfold caseFieldRewrite
  split
  · rename_i outer inner v
    split
    · rename_i ho hi
      split
      · rename_i hhas
        exact roundTrip_field_rel ho hi rfl rfl hhas fun vl ⟨ps, hp⟩ => by
          subst hp
          refine ⟨.VCon (.Data (.Map ps)), evalBuiltin_mapData_pairDataList ps, ?_⟩
          rw [show [CekValue.VCon (.Data (.Map ps))] = [Const.Data (.Map ps)].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl]; rfl
      · exact FieldGenRel.refl _ _ _
    · rename_i ho hi
      split
      · rename_i hhas
        exact roundTrip_field_rel ho hi rfl rfl hhas fun vl ⟨ds, hp⟩ => by
          subst hp
          refine ⟨.VCon (.Data (.List ds)), evalBuiltin_listData_dataList ds, ?_⟩
          rw [show [CekValue.VCon (.Data (.List ds))] = [Const.Data (.List ds)].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl]; rfl
      · exact FieldGenRel.refl _ _ _
    · rename_i ho hi
      split
      · rename_i hhas
        exact roundTrip_field_rel ho hi rfl rfl hhas fun vl ⟨i, hp⟩ => by
          subst hp
          exact ⟨.VCon (.Data (.I i)), rfl, rfl⟩
      · exact FieldGenRel.refl _ _ _
    · rename_i ho hi
      split
      · rename_i hhas
        exact roundTrip_field_rel ho hi rfl rfl hhas fun vl ⟨bs, hp⟩ => by
          subst hp
          exact ⟨.VCon (.Data (.B bs)), rfl, rfl⟩
      · exact FieldGenRel.refl _ _ _
    · exact FieldGenRel.refl _ _ _
  · rename_i sel v arg1 arg2
    have if_fieldGenRel : ∀ (b : Bool) (x y : Expr),
        (b = true → FieldGenRel Γ F (.Force (.App (.App (.App sel (.Var v)) arg1) arg2)) x) →
        (b = false → FieldGenRel Γ F (.Force (.App (.App (.App sel (.Var v)) arg1) arg2)) y) →
        FieldGenRel Γ F (.Force (.App (.App (.App sel (.Var v)) arg1) arg2)) (if b = true then x else y) := by
      intro b x y ht hf; cases b <;> first | exact hf rfl | exact ht rfl
    apply if_fieldGenRel
    · intro hcond
      simp only [Bool.and_eq_true] at hcond
      exact ite_boolField_rel (beq_ifThenElse hcond.1.1.1.1) hcond.1.1.1.2 hcond.1.1.2 hcond.1.2
    · intro _; exact FieldGenRel.refl _ _ _
  · exact FieldGenRel.refl _ _ _

omit sv in
theorem caseFieldRewrite_fresh (Γ : List (VarId × Expr)) (F : List (VarId × FieldKind))
    (e : Expr) (env : List VarId) (hf : freshIn env e = true) :
    freshIn env (caseFieldRewrite Γ F e) = true := by
  have ite_fresh : ∀ (b : Bool) (x y : Expr),
      freshIn env x = true → freshIn env y = true →
      freshIn env (if b = true then x else y) = true :=
    fun b x y hx hy => by cases b <;> simp [hx, hy]
  unfold caseFieldRewrite
  split
  · split <;> first | exact ite_fresh _ _ _ (by simp [freshIn]) hf | exact hf
  · rename_i sel v arg1 arg2
    apply ite_fresh
    · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true, Bool.true_and] at hf ⊢
      rw [unwrapForce_fresh, unwrapForce_fresh]
      exact ⟨hf.2, hf.1.2⟩
    · exact hf
  · exact hf

omit sv in
theorem freshIn_wrapLams_of_lams : ∀ (ps : List VarId) (body body' : Expr) (env : List VarId),
    (∀ env', freshIn env' body = true → freshIn env' body' = true) →
    freshIn env (ShapeFacts.lams ps body) = true →
    freshIn env (CaseFieldUnwrap.wrapLams ps body') = true
  | [], body, body', env, hf, h => by
    simpa [ShapeFacts.lams, CaseFieldUnwrap.wrapLams] using hf env h
  | p :: ps, body, body', env, hf, h => by
    simp only [ShapeFacts.lams, CaseFieldUnwrap.wrapLams, freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, freshIn_wrapLams_of_lams ps body body' (p :: env) hf h.2⟩

omit sv in
theorem caseFieldUnwrapWalk_fresh (e : Expr) (Γ : List (VarId × Expr))
    (F : List (VarId × FieldKind)) (env : List VarId) (hf : freshIn env e = true) :
    freshIn env (caseFieldUnwrapWalk Γ F e) = true := by
  match e with
  | .Let [] body =>
    rw [caseFieldUnwrapWalk]
    rw [freshIn_let_nil] at hf
    exact caseFieldUnwrapWalk_fresh body Γ F env hf
  | .Let ((x, r, er) :: rest) body =>
    rw [caseFieldUnwrapWalk]
    rw [freshIn_let_cons, freshIn_let_single] at hf
    simp only [Bool.and_eq_true] at hf
    rw [freshIn_let_single]
    simp only [Bool.and_eq_true]
    exact ⟨⟨caseFieldUnwrapWalk_fresh r Γ F env hf.1.1, hf.1.2⟩,
      caseFieldUnwrapWalk_fresh (.Let rest body) _ _ (x :: env) hf.2⟩
  | .Lam x b =>
    rw [caseFieldUnwrapWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, caseFieldUnwrapWalk_fresh b _ _ (x :: env) hf.2⟩
  | .Fix x b =>
    rw [caseFieldUnwrapWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, caseFieldUnwrapWalk_fresh b _ _ (x :: env) hf.2⟩
  | .App f a =>
    rw [caseFieldUnwrapWalk]
    apply caseFieldRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨caseFieldUnwrapWalk_fresh f Γ F env hf.1, caseFieldUnwrapWalk_fresh a Γ F env hf.2⟩
  | .Force b =>
    rw [caseFieldUnwrapWalk]
    apply caseFieldRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact caseFieldUnwrapWalk_fresh b Γ F env hf
  | .Delay b =>
    rw [caseFieldUnwrapWalk]
    simp only [freshIn] at hf ⊢
    exact caseFieldUnwrapWalk_fresh b Γ F env hf
  | .Constr tag fields =>
    rw [caseFieldUnwrapWalk]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact caseFieldUnwrapWalk_fresh c Γ F env (hf c hc)
  | .Case scrut alts =>
    rw [caseFieldUnwrapWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨caseFieldUnwrapWalk_fresh scrut Γ F env hf.1, ?_⟩
    have hfalts := hf.2
    rw [freshInList_iff] at hfalts ⊢
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨⟨⟨alt, halt_mem⟩, tag⟩, _, rfl⟩ := hx
    dsimp only
    cases hpr : resultParameters alt with
    | mk ps body =>
      dsimp only
      have hlams : alt = ShapeFacts.lams ps body := by rw [← lams_resultParameters alt, hpr]
      have hfalt : freshIn env (ShapeFacts.lams ps body) = true := by
        rw [← hlams]; exact hfalts alt halt_mem
      refine freshIn_wrapLams_of_lams ps body _ env (fun env' hfb => ?_) hfalt
      have := exprSize_lt_of_mem halt_mem
      have hrp := CaseFieldUnwrap.exprSize_resultParameters alt
      rw [hpr] at hrp; dsimp only at hrp
      exact caseFieldUnwrapWalk_fresh body _ _ env' hfb
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [caseFieldUnwrapWalk]; exact hf
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have hlt := exprSize_lt_of_mem halt_mem
       have hrp := CaseFieldUnwrap.exprSize_resultParameters alt
       rw [hpr] at hrp; dsimp only at hrp
       simp only [exprSize] at hlt ⊢; omega)

theorem caseFieldUnwrapWalk_rel (e : Expr) (Γ : List (VarId × Expr))
    (F : List (VarId × FieldKind)) :
    FieldGenRel Γ F e (caseFieldUnwrapWalk Γ F e) := by
  match e with
  | .Let [] body =>
    rw [caseFieldUnwrapWalk]
    exact (caseFieldUnwrapWalk_rel body Γ F).congr_left
      (fun env => lowerTotalExpr_let_nil env body) (fun avoid => freshIn_let_nil avoid body)
  | .Let ((x, r, er) :: rest) body =>
    rw [caseFieldUnwrapWalk]
    exact (FieldGenRel.let_single
      (fun env hf => caseFieldUnwrapWalk_fresh r Γ F env hf)
      (caseFieldUnwrapWalk_rel r Γ F)
      (caseFieldUnwrapWalk_rel (.Let rest body) _ _)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)
  | .Lam x b =>
    rw [caseFieldUnwrapWalk]
    exact (caseFieldUnwrapWalk_rel b _ _).lam
  | .Fix f b =>
    rw [caseFieldUnwrapWalk]
    cases b with
    | Lam x inner =>
      rw [caseFieldUnwrapWalk]
      exact (caseFieldUnwrapWalk_rel inner _ _).fix_lam
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [caseFieldUnwrapWalk]
    refine ((caseFieldUnwrapWalk_rel f Γ F).app (caseFieldUnwrapWalk_rel a Γ F)).trans
      (caseFieldRewrite_rel Γ F _) ?_
    intro env hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨caseFieldUnwrapWalk_fresh f Γ F env hf.1, caseFieldUnwrapWalk_fresh a Γ F env hf.2⟩
  | .Force b =>
    rw [caseFieldUnwrapWalk]
    refine (caseFieldUnwrapWalk_rel b Γ F).force.trans (caseFieldRewrite_rel Γ F _) ?_
    intro env hf
    simp only [freshIn] at hf ⊢
    exact caseFieldUnwrapWalk_fresh b Γ F env hf
  | .Delay b =>
    rw [caseFieldUnwrapWalk]
    exact (caseFieldUnwrapWalk_rel b Γ F).delay
  | .Constr tag fields =>
    rw [caseFieldUnwrapWalk]
    exact FieldGenRel.constr (listRel_fieldGen_attach_map fields _ fun c hc => by
      have := exprSize_lt_of_mem hc
      exact caseFieldUnwrapWalk_rel c Γ F)
  | .Case scrut alts =>
    rw [caseFieldUnwrapWalk]
    have hlen : (alts.attach.zipIdx.map fun (⟨alt, _⟩, tag) =>
        match resultParameters alt with
        | (ps, body) =>
          CaseFieldUnwrap.wrapLams ps (caseFieldUnwrapWalk (Γ.filter fun (e : VarId × Expr) => !ps.contains e.1)
            (addedFieldFacts Γ scrut tag ps ++ F.filter fun (e : VarId × FieldKind) => !ps.contains e.1) body)).length =
        alts.length := by simp
    refine FieldGenRel.case_unwrap (caseFieldUnwrapWalk_rel scrut Γ F) hlen ?_
    intro tag alt alt' ha ha'
    have hlt : tag < alts.length := (List.getElem?_eq_some_iff.mp ha).1
    have ha'_get : (alts.attach.zipIdx.map fun (⟨alt, _⟩, tag) =>
        match resultParameters alt with
        | (ps, body) =>
          CaseFieldUnwrap.wrapLams ps (caseFieldUnwrapWalk (Γ.filter fun (e : VarId × Expr) => !ps.contains e.1)
            (addedFieldFacts Γ scrut tag ps ++ F.filter fun (e : VarId × FieldKind) => !ps.contains e.1) body))[tag]? =
        some (match resultParameters alts[tag] with
        | (ps, body) =>
          CaseFieldUnwrap.wrapLams ps (caseFieldUnwrapWalk (Γ.filter fun (e : VarId × Expr) => !ps.contains e.1)
            (addedFieldFacts Γ scrut tag ps ++ F.filter fun (e : VarId × FieldKind) => !ps.contains e.1) body)) := by
      rw [List.getElem?_map, List.getElem?_zipIdx]
      simp [hlt]
    rw [ha'_get] at ha'; cases ha'
    have halt_eq : alts[tag] = alt := by
      have := List.getElem?_eq_some_iff.mp ha
      exact this.2
    rw [halt_eq]
    cases hpr : resultParameters alt with
    | mk ps body =>
      refine ⟨ps, body, caseFieldUnwrapWalk (Γ.filter fun (e : VarId × Expr) => !ps.contains e.1)
        (addedFieldFacts Γ scrut tag ps ++ F.filter fun (e : VarId × FieldKind) => !ps.contains e.1) body,
        rfl, rfl, ?_⟩
      have halt_mem : alt ∈ alts := List.mem_of_getElem? ha
      have := exprSize_lt_of_mem halt_mem
      have hrp := CaseFieldUnwrap.exprSize_resultParameters alt
      rw [hpr] at hrp; dsimp only at hrp
      exact caseFieldUnwrapWalk_rel body _ _
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [caseFieldUnwrapWalk]; exact FieldGenRel.refl _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have hlt := exprSize_lt_of_mem halt_mem
       have hrp := CaseFieldUnwrap.exprSize_resultParameters alt
       rw [hpr] at hrp; dsimp only at hrp
       simp only [exprSize] at hlt ⊢; omega)

/-- Pass M34 (`simplifyCaseFieldUnwrap`) refines its input under every semantics
    variant (`C` and `E`). -/
theorem simplifyCaseFieldUnwrap_refines (e : Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (simplifyCaseFieldUnwrap e) := by
  unfold simplifyCaseFieldUnwrap
  simp only
  split
  · rename_i hws
    refine Moist.Verified.MIR.mirCtxRefines_trans
      (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e)
      (Moist.Verified.MIR.mirCtxRefines_trans ?_
        (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _))
    exact Moist.Verified.ShapeFacts.mirCtxRefines_of_factRel hws
      (fun _ _ => trivial)
      (fun _ _ => trivial)
      (caseFieldUnwrapWalk_rel _ [] []).to_factRel_nil
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.CaseFieldUnwrap
