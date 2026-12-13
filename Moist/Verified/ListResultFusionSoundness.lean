import Moist.MIR.Optimize.Advanced.ListResultFusion
import Moist.Verified.ShapeFacts.Results
import Moist.Verified.ShapesSoundness.Choices
import Moist.Verified.KnownListsSoundness.Walk
import Moist.Verified.GuardsSoundness.BlockSwap

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of recursive list-return analysis & list choice fusion

1. `knownListResult_sound`: any expression accepted by `knownListResult`
   returns, whenever it halts, a `ListValue` (`.VCon (.ConstList _ _)`).
2. `fuseListResultCases_refines`: `MIRCtxRefines e (fuseListResultCases e)`.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.TermObsRefinesWF
open Moist.Verified.Contextual.Guarded
open Moist.Verified.KnownLists (ListFamily anyList listCase_dispatch listValue_vcon)

/-! ## Part 1: Soundness of `knownListResult` -/

/-- Applying `w` to `k` arguments whose checked list positions `P` hold
    `ListValue`s and returning within `B` steps yields a builtin list constant. -/
def ListFnOn (P : List Nat) (k B : Nat) (w : CekValue) : Prop :=
  ∀ vals : List CekValue, vals.length = k →
    (∀ p ∈ P, ∀ va, vals[p]? = some va → ListValue va) →
    ∀ m v, m ≤ B → steps m (.ret (vals.map Frame.applyArg) w) = .halt v → ListValue v

theorem ListFnOn.mono {P : List Nat} {k B B' : Nat} {w : CekValue}
    (h : ListFnOn P k B w) (hB : B' ≤ B) : ListFnOn P k B' w :=
  fun vals hlen hpos m v hm hs => h vals hlen hpos m v (by omega) hs

abbrev sKeys (S : List (VarId × Nat × List Nat)) : List (VarId × Nat) :=
  S.map fun e => (e.1, e.2.1)

omit sv in
theorem sKeys_filter (S : List (VarId × Nat × List Nat)) (p : VarId → Bool) :
    sKeys (S.filter fun e => p e.1) = (sKeys S).filter fun e => p e.1 := by
  induction S with
  | nil => rfl
  | cons a as ih =>
    simp only [sKeys, List.filter_cons]
    cases hp : p a.1 <;> simp [sKeys, hp] at ih ⊢ <;> exact ih

omit sv in
theorem sKeys_filter_mem {S : List (VarId × Nat × List Nat)} {f : VarId × Nat × List Nat → Bool}
    {e : VarId × Nat} (h : e ∈ sKeys (S.filter f)) : e ∈ sKeys S := by
  obtain ⟨⟨x, n, ps⟩, hx, hEq⟩ := List.mem_map.mp h
  have hxS : (x, n, ps) ∈ S := (List.mem_filter.mp hx).1
  rw [← hEq]
  exact List.mem_map.mpr ⟨(x, n, ps), hxS, rfl⟩

omit sv in
theorem sKeys_cons (a : VarId × Nat × List Nat) (S : List (VarId × Nat × List Nat)) :
    sKeys (a :: S) = (a.1, a.2.1) :: sKeys S := rfl

omit sv in
theorem sKeys_map_nil (S : List (VarId × Nat)) :
    sKeys (S.map fun (x, n) => (x, n, [])) = S := by
  induction S with
  | nil => rfl
  | cons a as ih => simp [sKeys] at ih ⊢; exact ih

/-- Every summarised name bound in the environment holds a function whose
    calls of the summarised arity with lists at `P` return lists within its budget. -/
def ListSummariesHold (S : List (VarId × Nat × List Nat)) (env : List VarId) (ρ : CekEnv)
    (β : Budget) : Prop :=
  ∀ entry ∈ S, ∀ i, envLookupT env entry.1 = some i →
    ∀ w, ρ.lookup (i + 1) = some w → ListFnOn entry.2.2 entry.2.1 (β (varKey entry.1)) w

theorem ListSummariesHold.sub {S S' : List (VarId × Nat × List Nat)} {env : List VarId} {ρ : CekEnv}
    {β : Budget} (h : ListSummariesHold S env ρ β) (hS : ∀ entry ∈ S', entry ∈ S) :
    ListSummariesHold S' env ρ β :=
  fun entry hmem => h entry (hS entry hmem)

theorem ListSummariesHold.drop {S : List (VarId × Nat × List Nat)} {env : List VarId} {ρ : CekEnv}
    {β : Budget} (h : ListSummariesHold S env ρ β) (hd : EnvDistinct env) (j : Nat) :
    ListSummariesHold S (env.drop j) (dropEnv j ρ) β := by
  intro entry hmem i hl w hw
  rw [dropEnv_lookup j ρ (i + 1) (by omega)] at hw
  exact h entry hmem (i + j) (hd.drop_lookup j hl) w (by rw [← hw]; congr 1; omega)

theorem ListSummariesHold.append {S : List (VarId × Nat × List Nat)} {env : List VarId} {ρ ρ' : CekEnv}
    {β : Budget} (qs : List VarId) (h : ListSummariesHold S env ρ β)
    (hnames : ∀ entry ∈ S, envLookupT qs entry.1 = none) (hdrop : dropEnv qs.length ρ' = ρ) :
    ListSummariesHold S (qs ++ env) ρ' β := by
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

theorem ListSummariesHold.cons {S : List (VarId × Nat × List Nat)} {env : List VarId} {ρ : CekEnv}
    {β : Budget} {entry : VarId × Nat × List Nat}
    (hhead : ∀ i, envLookupT env entry.1 = some i → ∀ w, ρ.lookup (i + 1) = some w →
      ListFnOn entry.2.2 entry.2.1 (β (varKey entry.1)) w)
    (htail : ListSummariesHold S env ρ β) : ListSummariesHold (entry :: S) env ρ β := by
  intro e hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hhead
  · exact htail e hmem

theorem ListSummariesHold.congr {S : List (VarId × Nat × List Nat)} {env : List VarId} {ρ : CekEnv}
    {β β' : Budget} (h : ListSummariesHold S env ρ β)
    (hβ : ∀ entry ∈ S, β' (varKey entry.1) = β (varKey entry.1)) :
    ListSummariesHold S env ρ β' := by
  intro entry hmem i hl w hw
  rw [hβ entry hmem]; exact h entry hmem i hl w hw

theorem listFnOn_fixR {P : List Nat} {k B : Nat} {tb : Term} {ρ : CekEnv} (hk : 0 < k)
    (h : ListFnOn P k B (fixF tb ρ)) : ListFnOn P k B (fixR tb ρ) := by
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

/-! ## List-binder environments -/

omit sv in
theorem ListsHold.filter {Q : ListFamily} {L env : List VarId} {ρ : CekEnv} (keep : VarId → Bool)
    (h : ListsHold Q L env ρ) : ListsHold Q (L.filter keep) env ρ := by
  intro x hx i hi
  obtain ⟨y, hy, hxy⟩ := List.contains_iff_exists_mem_beq.mp hx
  exact h x (List.contains_iff_exists_mem_beq.mpr ⟨y, (List.mem_filter.mp hy).1, hxy⟩) i hi

omit sv in
theorem ListsHold.extend_of_not_contains {Q : ListFamily} {L env : List VarId} {ρ : CekEnv}
    {x : VarId} (w : CekValue) (h : ListsHold Q L env ρ)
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
theorem ListsHold.append_fresh {Q : ListFamily} {L env : List VarId} {ρ ρ' : CekEnv}
    (qs : List VarId) (h : ListsHold Q L env ρ)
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

/-! ## Builtin list producers -/

omit sv in
theorem evalBuiltinPassThrough_mkCons (vs : List CekValue) :
    evalBuiltinPassThrough .MkCons vs = none := rfl

omit sv in
theorem evalBuiltinPassThrough_dropList (vs : List CekValue) :
    evalBuiltinPassThrough .DropList vs = none := rfl

theorem listBuiltin_result {b : BuiltinFun} (hb : listBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : ListValue v := by
  match b with
  | .UnListData => exact unListData_result hlen h
  | .UnMapData => exact unMapData_result hlen h
  | .TailList => exact tailList_result hlen h
  | .MkCons =>
    have hlen2 : vs.length = 2 := hlen
    unfold evalBuiltin at h
    rw [evalBuiltinPassThrough_mkCons] at h
    cases hc : extractConsts vs with
    | none => rw [hc] at h; cases h
    | some cs =>
      rw [hc] at h
      have hcs := extractConsts_length hc
      rw [← hcs] at hlen2
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at hlen2
      cases he : evalBuiltinConst .MkCons [c1, c2] with
      | none => dsimp only at h; rw [he] at h; cases h
      | some c =>
        dsimp only at h; rw [he] at h; cases h
        cases c1 with
        | ConstList ty tail =>
          change (if constType c2 = ty then some (Const.ConstList ty (c2 :: tail)) else none) = some c at he
          split at he <;> cases he; trivial
        | _ => cases he
  | .MkNilData =>
    have hlen1 : vs.length = 1 := hlen
    obtain ⟨w, rfl⟩ := single_of_length hlen1
    obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
    cases c with
    | Unit => cases hc; trivial
    | _ => cases hc
  | .MkNilPairData =>
    have hlen1 : vs.length = 1 := hlen
    obtain ⟨w, rfl⟩ := single_of_length hlen1
    obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
    cases c with
    | Unit => cases hc; trivial
    | _ => cases hc
  | .DropList =>
    have hlen2 : vs.length = 2 := hlen
    unfold evalBuiltin at h
    rw [evalBuiltinPassThrough_dropList] at h
    cases hc : extractConsts vs with
    | none => rw [hc] at h; cases h
    | some cs =>
      rw [hc] at h
      have hcs := extractConsts_length hc
      rw [← hcs] at hlen2
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at hlen2
      cases he : evalBuiltinConst .DropList [c1, c2] with
      | none => dsimp only at h; rw [he] at h; cases h
      | some c =>
        dsimp only at h; rw [he] at h; cases h
        cases c1 with
        | ConstList ty l =>
          cases c2 with
          | Integer n =>
            change (if n < 0 then some (Const.ConstList ty l)
              else if n < ((2 ^ 63 : Nat) : Int) then some (Const.ConstList ty (l.drop n.toNat))
              else if l.length ≤ 2 ^ 63 - 1 then some (Const.ConstList ty [])
              else none) = some c at he
            split at he
            · cases he; trivial
            · split at he
              · cases he; trivial
              · split at he <;> cases he <;> trivial
          | _ => cases he
        | _ => cases he
  | .AddInteger | .SubtractInteger | .MultiplyInteger | .DivideInteger | .QuotientInteger
  | .RemainderInteger | .ModInteger | .EqualsInteger | .LessThanInteger | .LessThanEqualsInteger
  | .AppendByteString | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString
  | .SliceByteString | .LengthOfByteString | .IndexByteString | .Sha2_256 | .Sha3_256
  | .Blake2b_256 | .VerifyEd25519Signature | .AppendString | .EqualsString | .EncodeUtf8
  | .DecodeUtf8 | .IfThenElse | .ChooseUnit | .Trace | .EqualsData | .BData | .IData
  | .ConstrData | .MapData | .ListData | .UnConstrData | .UnIData | .UnBData | .FstPair
  | .SndPair | .ChooseList | .HeadList | .NullList | .ChooseData | .MkPairData | .SerializeData
  | .VerifyEcdsaSecp256k1Signature | .VerifySchnorrSecp256k1Signature | .ConsByteString
  | .Bls12_381_G1_add | .Bls12_381_G1_neg | .Bls12_381_G1_scalarMul | .Bls12_381_G1_equal
  | .Bls12_381_G1_hashToGroup | .Bls12_381_G1_compress | .Bls12_381_G1_uncompress
  | .Bls12_381_G2_add | .Bls12_381_G2_neg | .Bls12_381_G2_scalarMul | .Bls12_381_G2_equal
  | .Bls12_381_G2_hashToGroup | .Bls12_381_G2_compress | .Bls12_381_G2_uncompress
  | .Bls12_381_millerLoop | .Bls12_381_mulMlResult | .Bls12_381_finalVerify | .Keccak_256
  | .Blake2b_224 | .IntegerToByteString | .ByteStringToInteger | .AndByteString | .OrByteString
  | .XorByteString | .ComplementByteString | .ReadBit | .WriteBits | .ReplicateByte
  | .ShiftByteString | .RotateByteString | .CountSetBits | .FindFirstSetBit | .ExpModInteger
  | .IndexArray | .LengthOfArray | .ListToArray | .InsertCoin | .LookupCoin | .UnionValue
  | .ValueContains | .ValueData | .UnValueData | .ScaleValue | .Bls12_381_G1_multiScalarMul
  | .Bls12_381_G2_multiScalarMul => simp [listBuiltin] at hb

/-! ## Case dispatch with step bounds and `nullList` scrutinees -/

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

theorem alternative_counted_list {ρ : CekEnv} {alt : Term} {fields : List CekValue} {v : CekValue}
    {m : Nat} (halt : ∀ M w, M ≤ m → HaltsIn ρ alt M w → ListValue w)
    (h : steps m (.compute (fields.map Frame.applyArg ++ []) ρ alt) = .halt v) : ListValue v := by
  obtain ⟨K, w, hK, hw, rest⟩ := counted_sequence h
  have hlw := halt (K + 1) w (by omega) hw
  obtain ⟨c, rfl⟩ := listValue_vcon hlw
  cases fields with
  | nil => rw [ret_nil_halts rest]; exact hlw
  | cons f fs =>
    obtain ⟨j, hj, hjs⟩ := steps_succ_of rest (by simp)
    simp only [List.map_cons, List.cons_append, step] at hjs
    rw [steps_error] at hjs; cases hjs

theorem nullList_resolveHead_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (fuel : Nat) (Γ : List (VarId × Expr)) (scrut : Expr) {l : VarId} {env : List VarId}
    {ρ : CekEnv} {ts : Term} {w : CekValue}
    (hres : resolveHead fuel Γ scrut = .App (.Force (.Builtin .NullList)) (.Var l))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env scrut = true)
    (hlow : lowerTotalExpr env scrut = some ts) (hs : Halts ρ ts w) :
    ∀ i, envLookupT env l = some i → ∃ vl, ρ.lookup (i + 1) = some vl ∧ ListValue vl := by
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
  have hlva : ListValue wa := by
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

/-! ## Soundness of `knownListResultCore` -/

def ListResultSound (fuel : Nat) : Prop :=
  ∀ (Γ : List (VarId × Expr)) (S : List (VarId × Nat × List Nat)) (L : List VarId) (e : Expr) (β : Budget)
    {env : List VarId} {ρ : CekEnv} {t : Term} {n : Nat} {v : CekValue},
    knownListResultCore fuel Γ S L e = true → EnvDistinct env → FactsHold (ProducesB (sKeys S) β) Γ env ρ →
    ListSummariesHold S env ρ β → WithinBudget (sKeys S) env β n → ListsHold anyList L env ρ →
    freshIn env e = true → lowerTotalExpr env e = some t → HaltsIn ρ t n v → ListValue v

theorem let_list_case {fuel : Nat} (ih : ListResultSound fuel) (S' : List (VarId × Nat × List Nat))
    (L' : List VarId) (β : Budget) (bound : List VarId)
    (hS' : ∀ entry ∈ S', bound.contains entry.1 = false)
    (hL' : ∀ b ∈ L', bound.contains b = false) (body : Expr) :
    ∀ (rest : List (VarId × Expr × Bool)), (∀ b ∈ rest, b.1 ∈ bound) →
    ∀ (Γ₀ : List (VarId × Expr)) {env : List VarId} {ρ : CekEnv} {t : Term} {n : Nat} {v : CekValue},
      knownListResultCore fuel
        (rest.foldl (fun available (binder, rhs, _) => (binder, rhs) :: available) Γ₀)
        S' L' body = true →
      EnvDistinct env → FactsHold (ProducesB (sKeys S') β) Γ₀ env ρ → ListSummariesHold S' env ρ β →
      WithinBudget (sKeys S') env β n → ListsHold anyList L' env ρ →
      freshIn env (.Let rest body) = true → lowerTotalExpr env (.Let rest body) = some t →
      HaltsIn ρ t n v → ListValue v
  | [], _, Γ₀, env, ρ, t, n, v, h, hd, hfacts, hsum, hbud, hlists, hfresh, hlow, hv => by
    rw [freshIn_let_nil] at hfresh
    rw [lowerTotalExpr_let_nil] at hlow
    exact ih Γ₀ S' L' body β h hd hfacts hsum hbud hlists hfresh hlow hv
  | (x, r, er) :: rest, hbound, Γ₀, env, ρ, t, n, v, h, hd, hfacts, hsum, hbud, hlists, hfresh,
      hlow, hv => by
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
    have hxS' : ∀ entry ∈ sKeys S', envLookupT [x] entry.1 = none := by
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
    refine let_list_case ih S' L' β bound hS' hL' body rest (fun b hb => hbound b (.tail _ hb))
      ((x, r) :: Γ₀) (env := x :: env) (by simpa [List.foldl] using h) (hd.cons hx)
      (hfacts.push ⟨tr, Nr, htr, hr, hbud.le (by omega), hfr⟩)
      (ListSummariesHold.append [x] hsum hxS rfl) (WithinBudget.append [x] (hbud.le (by omega)) hxS')
      (hlists.extend_of_not_contains w hxL) (by simpa [freshIn] using hrest) htb hb

theorem lam_list_case {fuel : Nat} (ih : ListResultSound fuel) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List Nat)) (L : List VarId) (β : Budget) {env : List VarId} {ρ : CekEnv}
    (binder : VarId) (body₀ : Expr) (ps : List VarId) (res : Expr) (args : List Expr)
    (targs : List Term) (vals : List CekValue) {th : Term} {Nh Nc n : Nat} {wh v : CekValue}
    (hps : resultParameters (.Lam binder body₀) = (ps, res)) (hlen : ps.length = args.length)
    (h : knownListResultCore fuel ((ps.zip args).reverse ++ Γ.filter (fun entry => !ps.contains entry.1))
      (S.filter (fun entry => !ps.contains entry.1)) (L.filter (fun b => !ps.contains b)) res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (ProducesB (sKeys S) β) Γ env ρ)
    (hsum : ListSummariesHold S env ρ β) (hbud : WithinBudget (sKeys S) env β n)
    (hlists : ListsHold anyList L env ρ)
    (hfresh : freshIn env (.Lam binder body₀) = true) (hfargs : freshInList env args = true)
    (hlow : lowerTotalExpr env (.Lam binder body₀) = some th)
    (htargs : MIR.lowerTotalExprList env args = some targs)
    (hhead : HaltsIn ρ th Nh wh) (hvlen : vals.length = targs.length)
    (hargs : ∀ (i : Nat) (ta : Term) (va : CekValue), targs[i]? = some ta → vals[i]? = some va →
      ∃ m, m ≤ n ∧ HaltsIn ρ ta m va)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) : ListValue v := by
  have hlams : Expr.Lam binder body₀ = lams ps res := by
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
      have hnames' : ∀ entry ∈ sKeys (S.filter (fun entry => !(p :: ps').contains entry.1)),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact hnames e he
      have hLnames : ∀ y, (L.filter (fun b => !(p :: ps').contains b)).contains y = true →
          envLookupT (p :: ps').reverse y = none := by
        intro y hy
        obtain ⟨z, hz, hyz⟩ := List.contains_iff_exists_mem_beq.mp hy
        have hnc := not_contains_of_filter hz
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hnc
        rw [envLookupT_congr hyz]
        exact envLookupT_reverse_none hnc
      have hΓ₀ : FactsHold (ProducesB (sKeys (S.filter (fun entry => !(p :: ps').contains entry.1))) β)
          (Γ.filter (fun entry => !(p :: ps').contains entry.1)) env ρ :=
        (hfacts.filter (fun x => !(p :: ps').contains x)
          (fun x y hxy => by simp only [contains_congr hxy])).mono
          (fun _ _ _ _ hp => hp.sub (fun _ h => sKeys_filter_mem h))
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
          refine ⟨ta, m, hidx _ a ta ha hta, hhalt, ?_,
            freshInList_iff.mp hfargs a (List.mem_of_getElem? ha)⟩
          have hb := WithinBudget.sub
            (S' := sKeys (S.filter fun entry => !(p :: ps').contains entry.1))
            hbud (fun _ h => sKeys_filter_mem h)
          exact hb.le hm)
      rw [← zip_reverse hlen] at hbind
      exact ih _ _ _ res β h hd' hbind
        (ListSummariesHold.append (p :: ps').reverse (hsum.sub filter_mem) hnames hdrop)
        (WithinBudget.append (p :: ps').reverse
          ((WithinBudget.sub (S' := sKeys (S.filter fun entry => !(p :: ps').contains entry.1)) hbud
            (fun _ h => sKeys_filter_mem h)).le (by omega))
          hnames')
        (ListsHold.append_fresh (p :: ps').reverse (hlists.filter _) hLnames hdrop)
        hfr htr hres

theorem lam_list_case_opaque {fuel : Nat} (ih : ListResultSound fuel) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List Nat)) (L : List VarId) (β : Budget) {env : List VarId} {ρ : CekEnv}
    (binder : VarId) (body₀ : Expr) (ps : List VarId) (res : Expr) (vals : List CekValue)
    {th : Term} {Nh Nc n : Nat} {wh v : CekValue}
    (hps : resultParameters (.Lam binder body₀) = (ps, res)) (hlen : ps.length = vals.length)
    (h : knownListResultCore fuel (Γ.filter (fun entry => !ps.contains entry.1))
      (S.filter (fun entry => !ps.contains entry.1)) (L.filter (fun b => !ps.contains b)) res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (ProducesB (sKeys S) β) Γ env ρ)
    (hsum : ListSummariesHold S env ρ β) (hbud : WithinBudget (sKeys S) env β n)
    (hlists : ListsHold anyList L env ρ) (hfresh : freshIn env (.Lam binder body₀) = true)
    (hlow : lowerTotalExpr env (.Lam binder body₀) = some th)
    (hhead : HaltsIn ρ th Nh wh)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) : ListValue v := by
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
      have hnames : ∀ entry ∈ S.filter (fun entry => !(p :: ps').contains entry.1),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem =>
        envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
      have hnames' : ∀ entry ∈ sKeys (S.filter (fun entry => !(p :: ps').contains entry.1)),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact hnames e he
      have hkeys : ∀ entry ∈ Γ.filter (fun entry => !(p :: ps').contains entry.1),
          envLookupT (p :: ps').reverse entry.1 = none := fun entry hmem =>
        envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
      have hLnames : ∀ y, (L.filter (fun b => !(p :: ps').contains b)).contains y = true →
          envLookupT (p :: ps').reverse y = none := by
        intro y hy
        obtain ⟨z, hz, hyz⟩ := List.contains_iff_exists_mem_beq.mp hy
        have hnc := not_contains_of_filter hz
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hnc
        rw [envLookupT_congr hyz]
        exact envLookupT_reverse_none hnc
      have hΓ₀ : FactsHold (ProducesB (sKeys (S.filter (fun entry => !(p :: ps').contains entry.1))) β)
          (Γ.filter (fun entry => !(p :: ps').contains entry.1)) env ρ :=
        (hfacts.filter (fun x => !(p :: ps').contains x)
          (fun x y hxy => by simp only [contains_congr hxy])).mono
          (fun _ _ _ _ hp => hp.sub (fun _ h => sKeys_filter_mem h))
      exact ih _ _ _ res β h hd' (FactsHold.append_fresh _ hΓ₀ hkeys hdrop)
        (ListSummariesHold.append (p :: ps').reverse (hsum.sub filter_mem) hnames hdrop)
        (WithinBudget.append (p :: ps').reverse
          ((WithinBudget.sub (S' := sKeys (S.filter fun entry => !(p :: ps').contains entry.1)) hbud
            (fun _ h => sKeys_filter_mem h)).le (by omega))
          hnames')
        (ListsHold.append_fresh (p :: ps').reverse (hlists.filter _) hLnames hdrop)
        hfr htr hres

theorem fix_list_case {fuel : Nat} (ih : ListResultSound fuel) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List Nat)) (L : List VarId) (β : Budget) {env : List VarId} {ρ : CekEnv}
    (rec : VarId) (body₀ : Expr) (ps : List VarId) (res : Expr) (P : List Nat) (args : List Expr)
    (vals : List CekValue) {th : Term} {Nh Nc n : Nat} {wh v : CekValue}
    (hps : resultParameters body₀ = (ps, res)) (hne : ps ≠ []) (hlen : ps.length = args.length)
    (hpos : ∀ p ∈ P, ∀ va, vals[p]? = some va → ListValue va)
    (h : knownListResultCore fuel (Γ.filter (fun entry => !(rec :: ps).contains entry.1))
      ((rec, ps.length, P) :: S.filter (fun entry => !(rec :: ps).contains entry.1))
      (listedParameters ps P ++ L.filter (fun b => !(rec :: ps).contains b)) res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (ProducesB (sKeys S) β) Γ env ρ)
    (hsum : ListSummariesHold S env ρ β) (hbud : WithinBudget (sKeys S) env β n)
    (hlists : ListsHold anyList L env ρ) (hfresh : freshIn env (.Fix rec body₀) = true)
    (hlow : lowerTotalExpr env (.Fix rec body₀) = some th)
    (hhead : HaltsIn ρ th Nh wh) (hvlen : vals.length = args.length)
    (hchain : steps Nc (.ret (vals.map Frame.applyArg) wh) = .halt v) (hNc : Nc ≤ n) :
    ListValue v := by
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
      let Γf := Γ.filter (fun entry => !(rec :: x :: ps').contains entry.1)
      let Sf := S.filter (fun entry => !(rec :: x :: ps').contains entry.1)
      let Lf := L.filter (fun b => !(rec :: x :: ps').contains b)
      have hkey_ne : ∀ entry ∈ sKeys Sf, varKey entry.1 ≠ varKey rec := by
        intro entry hmem heq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        have hc := not_contains_of_filter he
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
      have hnames' : ∀ entry ∈ sKeys Sf, envLookupT ((x :: ps').reverse ++ [rec, s]) entry.1 = none := by
        intro entry hmem
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
        exact hnames e he
      have hLnames : ∀ y, Lf.contains y = true → envLookupT ((x :: ps').reverse ++ [rec, s]) y = none := by
        intro y hy
        obtain ⟨z, hz, hyz⟩ := List.contains_iff_exists_mem_beq.mp hy
        have hc := not_contains_of_filter hz
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        rw [envLookupT_congr hyz]
        refine hfresh_names z hc ?_
        have : z.uid ≤ envMax L := le_envMax (filter_mem z hz)
        simp [s]; omega
      have hΓf : FactsHold (ProducesB (sKeys S) β) Γf env ρ :=
        hfacts.filter (fun y => !(rec :: x :: ps').contains y)
          (fun a b hab => by simp only [contains_congr hab])
      have key : ∀ B₀, B₀ ≤ n → ListFnOn P (x :: ps').length B₀ (fixF tb ρ) := by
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
            have hβ' : ∀ entry ∈ sKeys Sf, β' (varKey entry.1) = β (varKey entry.1) := by
              intro entry hmem; simp only [β']; rw [if_neg (hkey_ne entry hmem)]
            have hdropAll : dropEnv ((x :: ps').reverse ++ [rec, s]).length
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) = ρ := by
              rw [show ((x :: ps').reverse ++ [rec, s]).length = (a₀ :: as).length + 2 by
                simp at hlen' ⊢; omega, ← dropEnv_add, dropEnv_extendAll]
              rfl
            have h1 : FactsHold (ProducesB (sKeys ((rec, (x :: ps').length, P) :: Sf)) β') Γf env ρ := by
              refine hΓf.mono_suffix (fun k ρs rhs w _ hp => ?_)
              obtain ⟨t', m', ht', hm', hb, hf⟩ := hp
              refine ⟨t', m', ht', hm', ?_, hf⟩
              intro entry hmem hbs
              rw [sKeys_cons] at hmem
              rcases List.mem_cons.mp hmem with rfl | hmem
              · cases hl : envLookupT (env.drop k) rec with
                | none => rw [hl] at hbs; cases hbs
                | some i => rw [hd.drop_lookup k hl] at hrec_env; cases hrec_env
              · rw [hβ' entry hmem]
                exact hb entry (sKeys_filter_mem hmem) hbs
            have h2 := FactsHold.append_fresh ((x :: ps').reverse ++ [rec, s]) h1 hkeys hdropAll
            have hsums : ListSummariesHold ((rec, (x :: ps').length, P) :: Sf)
                (((x :: ps').reverse ++ [rec, s]) ++ env)
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) β' := by
              refine ListSummariesHold.cons ?_
                (ListSummariesHold.append _ ((hsum.sub filter_mem).congr hβ) hnames hdropAll)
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
              exact listFnOn_fixR (by simp) (IH M (by omega) (by omega))
            have hbuds : WithinBudget (sKeys ((rec, (x :: ps').length, P) :: Sf))
                (((x :: ps').reverse ++ [rec, s]) ++ env) β' M := by
              intro entry hmem hb
              rw [sKeys_cons] at hmem
              rcases List.mem_cons.mp hmem with rfl | hmem
              · simp [β']
              · have hbud_sf : WithinBudget (sKeys Sf) env β M :=
                  (hbud.sub (fun _ h => sKeys_filter_mem h)).le (by omega)
                exact (WithinBudget.append _ (hbud_sf.congr hβ') hnames') entry hmem hb
            have hL2 := ListsHold.append_fresh ((x :: ps').reverse ++ [rec, s])
              (hlists.filter _) hLnames hdropAll
            have hL_P : ListsHold anyList (listedParameters (x :: ps') P)
                (((x :: ps').reverse ++ [rec, s]) ++ env)
                (extendAll (fixEnv (lamsT ps'.length tr) ρ) (a₀ :: as)) := by
              intro y hy i hi
              obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
              obtain ⟨p, hpP, hp⟩ := KnownLists.mem_listedParameters hy'
              have hd_ext : EnvDistinct ((x :: ps').reverse ++ (rec :: s :: env)) := by
                simpa using hd'
              have hpar := KnownLists.param_lookup hd_ext hp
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
            exact ih Γf _ (listedParameters (x :: ps') P ++ Lf) res β' h hd' h2 hsums hbuds hL_all hfr htr hres
      subst htbeq
      exact key n (Nat.le_refl _) vals (by simpa [hlen] using hvlen) hpos Nc v hNc hchain

theorem force_suspension_list {fuel : Nat} (ih : ListResultSound fuel) {Γ : List (VarId × Expr)}
    {S : List (VarId × Nat × List Nat)} {L : List VarId} {β : Budget} {env : List VarId} {ρ : CekEnv}
    {d : Expr} {w v : CekValue} {n Nr : Nat} (h : knownListResultCore fuel Γ S L d = true)
    (hd : EnvDistinct env) (hsum : ListSummariesHold S env ρ β) (hbud : WithinBudget (sKeys S) env β n)
    (hlists : ListsHold anyList L env ρ)
    (hsusp : SuspensionOf (ProducesB (sKeys S) β) Γ env ρ d w)
    (hr : steps Nr (.ret [.force] w) = .halt v) (hNr : Nr ≤ n) : ListValue v := by
  obtain ⟨k, dt, _, hdt, rfl, hfd, hfacts', hd'⟩ := hsusp
  obtain ⟨m, rfl, hm⟩ := steps_succ_of hr (by simp)
  exact ih Γ S L d β h hd' hfacts' (hsum.drop hd k) ((hbud.drop hd k).le (by omega))
    (hlists.drop hd k) hfd hdt hm

theorem alternative_list_case {fuel : Nat} (ih : ListResultSound fuel) (Γ : List (VarId × Expr))
    (S : List (VarId × Nat × List Nat)) (L' : List VarId) (β : Budget) {env : List VarId} {ρ : CekEnv}
    (a : Expr) (ps : List VarId) (res : Expr) (fields : List CekValue) {alt : Term}
    {m n : Nat} {v : CekValue}
    (hps : resultParameters a = (ps, res)) (hk : ps.length ≤ fields.length)
    (h : knownListResultCore fuel (Γ.filter (fun entry => !ps.contains entry.1))
      (S.filter (fun entry => !ps.contains entry.1)) L' res = true)
    (hd : EnvDistinct env) (hfacts : FactsHold (ProducesB (sKeys S) β) Γ env ρ)
    (hsum : ListSummariesHold S env ρ β) (hbud : WithinBudget (sKeys S) env β n)
    (hlists : ListsHold anyList L' (ps.reverse ++ env) (extendAll ρ (fields.take ps.length)))
    (hfresh : freshIn env a = true) (hlow : lowerTotalExpr env a = some alt)
    (hrun : steps m (.compute (fields.map Frame.applyArg) ρ alt) = .halt v) (hm : m ≤ n) :
    ListValue v := by
  have hlams : a = lams ps res := by rw [← lams_resultParameters a, hps]
  subst hlams
  obtain ⟨tr, htr, rfl⟩ := lower_lams ps res env alt hlow
  obtain ⟨hfr, hd'⟩ := fresh_lams ps res env hfresh hd
  have hsplit : fields = fields.take ps.length ++ fields.drop ps.length := (List.take_append_drop _ _).symm
  rw [hsplit] at hrun
  obtain ⟨M, hM, hrun'⟩ := telescope_prefix_halts ps.length tr ρ (fields.take ps.length)
    (fields.drop ps.length) m v (by simp; omega) hrun
  have hdrop : dropEnv ps.reverse.length (extendAll ρ (fields.take ps.length)) = ρ := by
    have := dropEnv_extendAll ρ (fields.take ps.length)
    rwa [show (fields.take ps.length).length = ps.reverse.length by simp; omega] at this
  have hnames : ∀ entry ∈ S.filter (fun entry => !ps.contains entry.1),
      envLookupT ps.reverse entry.1 = none := fun entry hmem =>
    envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
  have hnames' : ∀ entry ∈ sKeys (S.filter (fun entry => !ps.contains entry.1)),
      envLookupT ps.reverse entry.1 = none := fun entry hmem => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact hnames e he
  have hkeys : ∀ entry ∈ Γ.filter (fun entry => !ps.contains entry.1),
      envLookupT ps.reverse entry.1 = none := fun entry hmem =>
    envLookupT_reverse_none (by simpa using not_contains_of_filter hmem)
  have hΓ₀ : FactsHold (ProducesB (sKeys (S.filter (fun entry => !ps.contains entry.1))) β)
      (Γ.filter (fun entry => !ps.contains entry.1)) env ρ :=
    (hfacts.filter (fun x => !ps.contains x)
      (fun x y hxy => by simp only [contains_congr hxy])).mono
      (fun _ _ _ _ hp => hp.sub (fun _ h => sKeys_filter_mem h))
  refine alternative_counted_list (ρ := extendAll ρ (fields.take ps.length)) (alt := tr)
    (fields := fields.drop ps.length) (m := M) ?_ (by rw [List.append_nil]; exact hrun')
  intro M' w hM' hw
  exact ih _ _ L' res β h hd' (FactsHold.append_fresh _ hΓ₀ hkeys hdrop)
    (ListSummariesHold.append ps.reverse (hsum.sub filter_mem) hnames hdrop)
    (WithinBudget.append ps.reverse ((hbud.sub (fun _ h => sKeys_filter_mem h)).le (by omega))
      hnames')
    hlists hfr htr hw

private def addSecondBinder (ps : List VarId) (L : List VarId) : List VarId :=
  match ps with
  | [_, secondBinder] => secondBinder :: L
  | _ => L

omit sv in
private theorem listsHold_secondBinder {withNull env : List VarId} {ρ : CekEnv}
    {ps : List VarId} {fields : List CekValue}
    (hw : ListsHold anyList withNull (ps.reverse ++ env) (extendAll ρ (fields.take ps.length)))
    (hfields : ∀ p0 p1, ps = [p0, p1] → ∃ f0 f1, fields = [f0, f1] ∧ ListValue f1) :
    ListsHold anyList (addSecondBinder ps withNull)
      (ps.reverse ++ env) (extendAll ρ (fields.take ps.length)) := by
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

omit sv in
private theorem listsHold_case_branch {withNull env : List VarId} {ρ : CekEnv}
    {ps : List VarId} {fields : List CekValue} (cond : Bool)
    (hw : ListsHold anyList withNull (ps.reverse ++ env) (extendAll ρ (fields.take ps.length)))
    (hfields : cond = true → ∀ p0 p1, ps = [p0, p1] → ∃ f0 f1, fields = [f0, f1] ∧ ListValue f1) :
    ListsHold anyList (if cond = true then addSecondBinder ps withNull else withNull)
      (ps.reverse ++ env) (extendAll ρ (fields.take ps.length)) := by
  by_cases hc : cond = true
  · rw [if_pos hc]
    exact listsHold_secondBinder hw (hfields hc)
  · rw [if_neg hc]; exact hw

theorem knownListResultCore_sound : ∀ fuel, ListResultSound fuel := by
  intro fuel
  induction fuel with
  | zero => intro Γ S L e β env ρ t n v h; simp [knownListResultCore] at h
  | succ fuel ih =>
    intro Γ S L e β env ρ t n v h hd hfacts hsum hbud hlists hfresh hlow hv
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv.halts]
      cases c <;> try trivial
      all_goals cases ty <;> simp_all [knownListResultCore]
    | Error =>
      rw [lowerTotalExpr_error] at hlow; cases hlow
      exact absurd hv.halts not_halts_error
    | Var x =>
      simp only [knownListResultCore, Bool.or_eq_true] at h
      rcases h with hx | h
      · obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
        obtain ⟨w, hw, hlw⟩ := hlists x hx i hi
        have := halts_var hv.halts
        rw [hw] at this; cases this
        exact hlw
      · cases hf : Γ.find? (fun entry => entry.1 == x) with
        | none => rw [hf] at h; cases h
        | some entry =>
          rw [hf] at h
          obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
          obtain ⟨w, k, _, _, hw, hp⟩ := hfacts x entry i hf hi
          have := halts_var hv.halts
          rw [hw] at this; cases this
          obtain ⟨t', m, ht', hm, hbud', hfr'⟩ := hp
          exact ih Γ S L entry.2 β (by simpa using h) (hd.drop k) (hfacts.drop hd k)
            (hsum.drop hd k) hbud' (hlists.drop hd k) hfr' ht' hm
    | Let bs body =>
      simp only [knownListResultCore] at h
      let bound := bs.map (·.1)
      have hS' : ∀ entry ∈ S.filter (fun entry => !bound.contains entry.1),
          bound.contains entry.1 = false := fun entry hmem => by
        simpa using not_contains_of_filter hmem
      have hL' : ∀ b ∈ L.filter (fun b => !bound.contains b),
          bound.contains b = false := fun b hmem => by
        simpa using not_contains_of_filter hmem
      exact let_list_case ih _ _ β bound hS' hL' body bs (fun b hb => List.mem_map.mpr ⟨b, hb, rfl⟩)
        Γ h hd (hfacts.mono (fun _ _ _ _ hp => hp.sub (fun _ h => sKeys_filter_mem h)))
        (hsum.sub filter_mem)
        (hbud.sub (fun _ h => sKeys_filter_mem h))
        (hlists.filter _) hfresh hlow hv
    | Case scrut alts =>
      simp only [knownListResultCore, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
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
      have hP := hall (a', tag) (List.mk_mem_zipIdx_iff_getElem?.mpr ha')
      generalize hpr : resultParameters a' = pr at hP
      obtain ⟨ps, res⟩ := pr
      simp only [decide_eq_true_eq] at hP
      obtain ⟨hk, hres⟩ := hP
      have hfa' : freshIn env a' = true := freshInList_iff.mp hfresh.2 a' (List.mem_of_getElem? ha')
      -- Field count bound and second-field list value when applicable
      have hcounts : (if knownListResultCore fuel Γ S L scrut = true then [2, 0]
          else if (!knownListResultCore fuel Γ S L scrut && constructorPair fuel Γ scrut) = true then [2]
          else ([] : List Nat)).getD tag 0 ≤ fields.length ∧
          (tag = 0 →
            (knownListResultCore fuel Γ S L scrut = true ∨
              (!knownListResultCore fuel Γ S L scrut && constructorPair fuel Γ scrut) = true) →
            ∃ f0 f1, fields = [f0, f1] ∧ ListValue f1) := by
        split
        · rename_i hl
          have hlist := ih Γ S L scrut β hl hd hfacts hsum (hbud.le hNs) hlists hfresh.1 hts hs
          rcases hview with rfl | ⟨c, k, rfl, hc⟩
          · simp [ListValue] at hlist
          · cases c <;> simp [ListValue] at hlist
            all_goals
              rename_i items
              cases items <;> simp [constToTagAndFields] at hc <;>
                obtain ⟨rfl, rfl, rfl⟩ := hc <;> simp [ListValue]
              exact fun _ => ⟨_, _, ⟨rfl, rfl⟩, trivial⟩
        · split
          · rename_i _ hp
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
            obtain ⟨i, fs, rfl⟩ := constructorPair_sound (fun _ _ _ _ h => (producesB_hP _ _ _ _ h).1)
              fuel Γ scrut hp.2 hfacts hd hts hs.halts
            rcases hview with h0 | ⟨c, k, h0, hc⟩
            · cases h0
            · cases h0
              simp [constToTagAndFields] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              simp [ListValue]
              exact fun _ => ⟨_, _, ⟨rfl, rfl⟩, trivial⟩
          · exact ⟨by simp, fun _ hc => by rcases hc with hc | hc <;> contradiction⟩
      -- ListsHold for baseLists (filtered L)
      have hk' : ps.length ≤ (if knownListResultCore fuel Γ S L scrut = true then [2, 0]
          else if (!knownListResultCore fuel Γ S L scrut && constructorPair fuel Γ scrut) = true then [2]
          else []).getD tag 0 := by
        simpa [Bool.and_eq_true] using hk
      have hdrop_ps : dropEnv ps.reverse.length (extendAll ρ (fields.take ps.length)) = ρ := by
        have := dropEnv_extendAll ρ (fields.take ps.length)
        rwa [show (fields.take ps.length).length = ps.reverse.length by simp; omega] at this
      have hLnames : ∀ y, (L.filter (fun b => !ps.contains b)).contains y = true →
          envLookupT ps.reverse y = none := by
        intro y hy
        obtain ⟨z, hz, hyz⟩ := List.contains_iff_exists_mem_beq.mp hy
        have hnc := not_contains_of_filter hz
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hnc
        rw [envLookupT_congr hyz]
        exact envLookupT_reverse_none hnc
      have hbaseLists : ListsHold anyList (L.filter (fun b => !ps.contains b))
          (ps.reverse ++ env) (extendAll ρ (fields.take ps.length)) :=
        ListsHold.append_fresh ps.reverse (hlists.filter _) hLnames hdrop_ps
      -- ListsHold after nullList scrutinee check
      have hwithNull : ListsHold anyList
          (match match resolveHead fuel Γ scrut with
            | .App (.Force (.Builtin .NullList)) (.Var listBinder) => some listBinder
            | _ => none with
          | some listBinder =>
            if ps.contains listBinder then L.filter (fun b => !ps.contains b)
            else listBinder :: L.filter (fun b => !ps.contains b)
          | none => L.filter (fun b => !ps.contains b))
          (ps.reverse ++ env) (extendAll ρ (fields.take ps.length)) := by
        cases hnull : resolveHead fuel Γ scrut with
        | App f' a' =>
          cases f' with
          | Force g' =>
            cases g' with
            | Builtin b' =>
              cases b'
              all_goals first
                | exact hbaseLists
                | (cases a' with
                  | Var l =>
                    dsimp only
                    split
                    · exact hbaseLists
                    · rename_i hnl
                      have hnl_rev : envLookupT ps.reverse l = none :=
                        envLookupT_reverse_none (by simpa using hnl)
                      have hnull_sound := nullList_resolveHead_sound producesB_hP fuel Γ scrut hnull
                        hfacts hd hfresh.1 hts hs.halts
                      refine hbaseLists.add fun i hi => ?_
                      rw [envLookupT_append_of_none hnl_rev] at hi
                      cases hi₀ : envLookupT env l with
                      | none => rw [hi₀] at hi; cases hi
                      | some j =>
                        rw [hi₀] at hi
                        simp only [Option.map_some, Option.some.injEq] at hi
                        subst hi
                        obtain ⟨vl, hvl, hlvl⟩ := hnull_sound j hi₀
                        refine ⟨vl, ?_, hlvl⟩
                        have hdl := dropEnv_lookup ps.reverse.length
                          (extendAll ρ (fields.take ps.length)) (j + 1) (by omega)
                        rw [hdrop_ps] at hdl
                        rw [show j + ps.reverse.length + 1 = j + 1 + ps.reverse.length by omega, ← hdl, hvl]
                  | _ => exact hbaseLists)
            | _ => exact hbaseLists
          | _ => exact hbaseLists
        | _ => exact hbaseLists
      -- ListsHold after second field binder (when index == 0 and isList/isPair)
      have hlists_final := listsHold_case_branch
        (tag == 0 && (knownListResultCore fuel Γ S L scrut ||
          (!knownListResultCore fuel Γ S L scrut && constructorPair fuel Γ scrut)))
        hwithNull (fun hcond _ _ _ => by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
          exact hcounts.2 hcond.1 (by simpa [Bool.and_eq_true] using hcond.2))
      refine alternative_list_case ih Γ S _ β a' ps res fields hpr
        (Nat.le_trans hk' hcounts.1) ?_ hd hfacts hsum hbud hlists_final hfa' hlowa hrun hm
      simpa only [addSecondBinder, Bool.and_eq_true] using hres
    | Force body =>
      simp only [knownListResultCore] at h
      obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
      obtain ⟨Nt, w, Nr, hNt, hr, hsum'⟩ := haltsIn_force hv
      simp only [freshIn] at hfresh
      split at h
      · rename_i delayed heq
        exact force_suspension_list ih h hd hsum hbud hlists
          (resolveHead_delay producesB_hP fuel Γ body heq hfacts hd hfresh htb hNt.halts) hr (by omega)
      · rename_i selector _ first second heq
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hsel, hfirst⟩, hsecond⟩ := h
        rcases resolveHead_select producesB_hP fuel Γ body heq (beq_selector hsel) hfacts hd hfresh htb
          hNt.halts with hs | hs
        · exact force_suspension_list ih hfirst hd hsum hbud hlists hs hr (by omega)
        · exact force_suspension_list ih hsecond hd hsum hbud hlists hs hr (by omega)
      · cases h
    | App f a =>
      simp only [knownListResultCore] at h
      split at h
      · rename_i hbr
        obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv.halts
        simp only [Bool.or_eq_true] at hbr
        rcases hbr with hbr | hbr
        · simp only [Bool.and_eq_true] at hbr
          obtain ⟨hhead, hpair⟩ := hbr
          have hsnd : resolveHead fuel Γ f = .Force (.Force (.Builtin .SndPair)) := by
            cases hr : resolveHead fuel Γ f with
            | Force e₁ =>
              cases e₁ with
              | Force e₂ =>
                cases e₂ with
                | Builtin b' =>
                  rw [hr] at hhead
                  have hb' : (b' == BuiltinFun.SndPair) = true := hhead
                  cases b' <;> first | rfl | cases hb'
                | _ => rw [hr] at hhead; cases hhead
              | _ => rw [hr] at hhead; cases hhead
            | _ => rw [hr] at hhead; cases hhead
          have hstate := resolveHead_protocol (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1)
            fuel Γ f (b := .SndPair) (by rw [hsnd]; rfl) hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hpair_val := constructorPair_sound (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1)
            fuel Γ a hpair hfacts hd hta hwa
          have h1 : valueArity (expectedArgs .SndPair) = 1 := rfl
          rw [h1] at hlen
          have hargs : args = [] := by
            cases args with
            | nil => rfl
            | cons _ _ => simp at hlen
          subst hargs
          exact sndPair_result hlen (by simpa using hpair_val) heval
        · cases hp : builtinProtocolAfterSuccess (resolveHead fuel Γ f) with
          | none => rw [hp] at hbr; cases hbr
          | some pr =>
            obtain ⟨b, rem⟩ := pr
            rw [hp] at hbr
            simp only [Option.any_some, Bool.and_eq_true] at hbr
            obtain ⟨⟨hhead, hfinal⟩, hb⟩ := hbr
            have hrem : rem = .one .argV := by
              cases rem with
              | one k =>
                simp only [ExpectedArgs.head] at hhead
                cases k
                · rfl
                · exact absurd hhead (by decide)
              | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
            subst hrem
            have hstate := resolveHead_protocol (fun _ _ _ _ hp => (producesB_hP _ _ _ _ hp).1)
              fuel Γ f hp hfacts hd htf hwf
            obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
            exact listBuiltin_result hb hlen heval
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
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · cases hf : S.find? (fun entry => entry.1 == binder) with
            | none => rw [hf] at h; cases h
            | some entry =>
              rw [hf] at h
              simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
              obtain ⟨hlen, hall⟩ := h
              obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hth
              have hlk := halts_var hhead.halts
              have hmem := List.mem_of_find?_eq_some hf
              have hbeq : (entry.1 == binder) = true := by simpa using List.find?_some hf
              have hi' : envLookupT env entry.1 = some i := by rw [envLookupT_congr hbeq]; exact hi
              have hpos : ∀ p ∈ entry.2.2, ∀ va, vals[p]? = some va → ListValue va := by
                intro p hp va hva
                have hp_res := hall p hp
                cases ha_p : args[p]? with
                | none => rw [ha_p] at hp_res; cases hp_res
                | some arg =>
                  rw [ha_p] at hp_res
                  obtain ⟨ta, hta, hlow_a⟩ := KnownLists.lowerList_get htargs ha_p
                  obtain ⟨m, hm, hhalt_a⟩ := hargs p ta va hta hva
                  exact ih Γ S L arg β hp_res hd hfacts hsum (hbud.le hm) hlists
                    (freshInList_iff.mp hfargs arg (List.mem_of_getElem? ha_p)) hlow_a hhalt_a
              exact hsum entry hmem i hi' wh hlk vals (by omega) hpos Nc v
                (Nat.le_trans (by omega) (hbud (entry.1, entry.2.1)
                  (List.mem_map.mpr ⟨entry, hmem, rfl⟩) (by rw [hi']; rfl)))
                hchain
          · cases hf : Γ.find? (fun entry => entry.1 == binder) with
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
                exact lam_list_case_opaque ih Γ S L β (env := env.drop k) p b _ _ vals rfl
                  (by simp only [resultParameters, List.length_cons] at hlen ⊢; omega) hres
                  (hd.drop k) (hfacts.drop hd k) (hsum.drop hd k) (hbud.drop hd k)
                  (hlists.drop hd k) hfr htr hm hchain (by omega)
              | Fix recursive body =>
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
                  beq_iff_eq] at h
                obtain ⟨⟨hne, hlen⟩, hres⟩ := h
                cases h₀ : knownListResultCore fuel (Γ.filter (fun entry => !(recursive :: (resultParameters body).1).contains entry.1))
                    ((recursive, (resultParameters body).1.length, []) :: S.filter (fun entry => !(recursive :: (resultParameters body).1).contains entry.1))
                    (L.filter (fun b => !(recursive :: (resultParameters body).1).contains b)) (resultParameters body).2 with
                | true =>
                  exact fix_list_case ih Γ S L β (env := env.drop k) recursive body _ _ [] args vals rfl
                    hne hlen (fun p hp => by cases hp) (by simpa [listedParameters] using h₀)
                    (hd.drop k) (hfacts.drop hd k) (hsum.drop hd k) (hbud.drop hd k)
                    (hlists.drop hd k) hfr htr hm (by omega) hchain (by omega)
                | false =>
                  rw [h₀] at hres
                  simp only [Bool.false_or, Bool.and_eq_true] at hres
                  have hres' := hres.2
                  have hpos : ∀ p ∈ ((List.range (resultParameters body).1.length).filter fun p =>
                      match args[p]? with | some arg => knownListResultCore fuel Γ S L arg | none => false),
                      ∀ va, vals[p]? = some va → ListValue va := by
                    intro p hp va hva
                    have hp' := (List.mem_filter.mp hp).2
                    cases ha_p : args[p]? with
                    | none => rw [ha_p] at hp'; cases hp'
                    | some arg =>
                      rw [ha_p] at hp'
                      obtain ⟨ta, hta, hlow_a⟩ := KnownLists.lowerList_get htargs ha_p
                      obtain ⟨m_a, hm_a, hhalt_a⟩ := hargs p ta va hta hva
                      exact ih Γ S L arg β hp' hd hfacts hsum (hbud.le hm_a) hlists
                        (freshInList_iff.mp hfargs arg (List.mem_of_getElem? ha_p)) hlow_a hhalt_a
                  exact fix_list_case ih Γ S L β (env := env.drop k) recursive body _ _ _ args vals rfl
                    hne hlen hpos hres' (hd.drop k) (hfacts.drop hd k) (hsum.drop hd k) (hbud.drop hd k)
                    (hlists.drop hd k) hfr htr hm (by omega) hchain (by omega)
              | _ => simp at h
        | Fix recursive body =>
          simp only at h
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h
          obtain ⟨⟨hne, hlen⟩, hres⟩ := h
          cases h₀ : knownListResultCore fuel (Γ.filter (fun entry => !(recursive :: (resultParameters body).1).contains entry.1))
              ((recursive, (resultParameters body).1.length, []) :: S.filter (fun entry => !(recursive :: (resultParameters body).1).contains entry.1))
              (L.filter (fun b => !(recursive :: (resultParameters body).1).contains b)) (resultParameters body).2 with
          | true =>
            exact fix_list_case ih Γ S L β recursive body _ _ [] args vals rfl hne hlen
              (fun p hp => by cases hp) (by simpa [listedParameters] using h₀)
              hd hfacts hsum hbud hlists hfh hth hhead (by omega) hchain (by omega)
          | false =>
            rw [h₀] at hres
            simp only [Bool.false_or, Bool.and_eq_true] at hres
            have hres' := hres.2
            have hpos : ∀ p ∈ ((List.range (resultParameters body).1.length).filter fun p =>
                match args[p]? with | some arg => knownListResultCore fuel Γ S L arg | none => false),
                ∀ va, vals[p]? = some va → ListValue va := by
              intro p hp va hva
              have hp' := (List.mem_filter.mp hp).2
              cases ha_p : args[p]? with
              | none => rw [ha_p] at hp'; cases hp'
              | some arg =>
                rw [ha_p] at hp'
                obtain ⟨ta, hta, hlow_a⟩ := KnownLists.lowerList_get htargs ha_p
                obtain ⟨m_a, hm_a, hhalt_a⟩ := hargs p ta va hta hva
                exact ih Γ S L arg β hp' hd hfacts hsum (hbud.le hm_a) hlists
                  (freshInList_iff.mp hfargs arg (List.mem_of_getElem? ha_p)) hlow_a hhalt_a
            exact fix_list_case ih Γ S L β recursive body _ _ _ args vals rfl hne hlen hpos hres'
              hd hfacts hsum hbud hlists hfh hth hhead (by omega) hchain (by omega)
        | Lam binder body =>
          simp only at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hlen, hres⟩ := h
          exact lam_list_case ih Γ S L β binder body _ _ args targs vals rfl hlen hres hd hfacts
            hsum hbud hlists hfh hfargs hth htargs hhead hvlen hargs hchain (by omega)
        | _ => simp at h
    | _ => simp [knownListResultCore] at h

/-- An expression accepted by `knownListResult` returns a builtin list constant
    whenever it halts. -/
theorem knownListResult_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv} {t : Term}
    {v : CekValue} (h : knownListResult n Γ [] e = true) (hfacts : FactsHold P Γ env ρ)
    (hd : EnvDistinct env) (hfresh : freshIn env e = true) (hlow : lowerTotalExpr env e = some t)
    (hv : Halts ρ t v) : ListValue v := by
  obtain ⟨m, hm⟩ := hv
  exact knownListResultCore_sound n Γ [] [] e (fun _ => 0) h hd
    (hfacts.mono (producesB_nil hP _)) (fun _ he => by cases he) (fun _ he => by cases he)
    (ListsHold.nil env ρ) hfresh hlow hm

theorem knownListResultCore_of_knownFacts (Γ : List (VarId × Expr)) (L : List VarId) (e : Expr)
    {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue}
    (h : knownListResultCore 64 Γ [] L e = true)
    (hF : FactsHold (fun env ρ rhs v => Produces env ρ rhs v ∧ freshIn env rhs = true) Γ env ρ)
    (hL : ListsHold anyList L env ρ) (hd : EnvDistinct env) (hfresh : freshIn env e = true)
    (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) : ListValue v := by
  obtain ⟨m, hm⟩ := hv
  exact knownListResultCore_sound 64 Γ [] L e (fun _ => 0) h hd
    (hF.mono (producesB_nil (fun _ _ _ _ hp => hp) _)) (fun _ he => by cases he)
    (fun _ he => by cases he) hL hfresh hlow hm

/-! ## Part 2: Refinement of `fuseListResultCases` -/

def ProducesFresh (env : List VarId) (ρ : CekEnv) (rhs : Expr) (v : CekValue) : Prop :=
  Produces env ρ rhs v ∧ freshIn env rhs = true

def KnownGenFacts (Γ : List (VarId × Expr)) (L : List VarId) (env : List VarId)
    (ρ : CekEnv) : Prop :=
  FactsHold ProducesFresh Γ env ρ ∧ ListsHold anyList L env ρ

def KnownGenRel (G : VarId → Prop) (Γ : List (VarId × Expr)) (L : List VarId)
    (e e' : Expr) : Prop :=
  ∀ env t, (∀ y ∈ env, G y) → EnvDistinct env → freshIn env e = true → KeysBound Γ env →
    FactsScoped Γ env → NamesBound L env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (KnownGenFacts Γ L env) t t'

theorem KnownGenRel.refl (G : VarId → Prop) (Γ : List (VarId × Expr)) (L : List VarId)
    (e : Expr) : KnownGenRel G Γ L e e :=
  fun _ t _ _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem KnownGenRel.to_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e e' : Expr}
    (h : KnownGenRel G Γ [] e e')
    (hΓ : ∀ env ρ, FactsHold Produces Γ env ρ → FactsHold ProducesFresh Γ env ρ) :
    FactRel G Produces Γ e e' := by
  intro env t hG hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hG hd hf hk hs (NamesBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hΓ env ρ hF, ListsHold.nil env ρ⟩⟩

theorem KnownGenRel.to_factRel_nil {G : VarId → Prop} {e e' : Expr}
    (h : KnownGenRel G [] [] e e') : FactRel G Produces [] e e' :=
  h.to_factRel fun _ _ _ x _ _ hf => by simp at hf

theorem KnownGenRel.congr_left {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {e₀ e e' : Expr} (h : KnownGenRel G Γ L e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : KnownGenRel G Γ L e e' := by
  intro env t hG hd hf hk hs hn ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hG hd hf hk hs hn ht

theorem KnownGenFacts.extend {Γ : List (VarId × Expr)} {L env : List VarId} {ρ : CekEnv}
    {x : VarId} (w : CekValue) (h : KnownGenFacts Γ L env ρ) (hb : NamesBound L env)
    (hx : (envLookupT env x).isNone = true) (hnone : Γ.find? (fun e => e.1 == x) = none) :
    KnownGenFacts Γ L (x :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.extend w hb hx⟩

theorem KnownGenRel.lam {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId} {x : VarId}
    {b b' : Expr} (hx : G x) (h : KnownGenRel G Γ L b b') :
    KnownGenRel G Γ L (.Lam x b) (.Lam x b') := by
  intro env t hG hd hfresh hk hs hn hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb (allG_cons hx hG) hd' hfresh.2 hk' hs' (hn.cons x) htb
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => hF.extend v hn hfresh.1 hnone) (by simpa using hr)

theorem KnownGenRel.delay {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {b b' : Expr} (h : KnownGenRel G Γ L b b') : KnownGenRel G Γ L (.Delay b) (.Delay b') := by
  intro env t hG hd hfresh hk hs hn hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hG hd hfresh hk hs hn htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem KnownGenRel.force {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {b b' : Expr} (h : KnownGenRel G Γ L b b') : KnownGenRel G Γ L (.Force b) (.Force b') := by
  intro env t hG hd hfresh hk hs hn hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hG hd hfresh hk hs hn htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem KnownGenRel.app {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {f f' a a' : Expr} (hf : KnownGenRel G Γ L f f') (ha : KnownGenRel G Γ L a a') :
    KnownGenRel G Γ L (.App f a) (.App f' a') := by
  intro env t hG hd hfresh hk hs hn hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hG hd hfresh.1 hk hs hn htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hG hd hfresh.2 hk hs hn hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem KnownGenRel.list {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId} :
    ∀ {es es' : List Expr}, ListRel (KnownGenRel G Γ L) es es' →
      ∀ env ts, (∀ y ∈ env, G y) → EnvDistinct env → freshInList env es = true →
        KeysBound Γ env → FactsScoped Γ env → NamesBound L env →
        MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (KnownGenFacts Γ L env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hG, hd, hfresh, hk, hs, hn, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hG hd hfresh.1 hk hs hn he
        obtain ⟨tes', htes', hrs⟩ := KnownGenRel.list h.2 env tes hG hd hfresh.2 hk hs hn hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem listRel_knownGen_attach_map {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    (children : List Expr) (f : Expr → Expr) (h : ∀ c ∈ children, KnownGenRel G Γ L c (f c)) :
    ListRel (KnownGenRel G Γ L) children (children.attach.map fun ⟨c, _⟩ => f c) := by
  induction children with
  | nil => trivial
  | cons c cs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    refine ⟨h c (.head _), ?_⟩
    have := ih (fun c' hc' => h c' (.tail _ hc'))
    simpa [Function.comp_def] using this

theorem KnownGenRel.constr {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {tag : Nat} {es es' : List Expr} (h : ListRel (KnownGenRel G Γ L) es es') :
    KnownGenRel G Γ L (.Constr tag es) (.Constr tag es') := by
  intro env t hG hd hfresh hk hs hn hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := KnownGenRel.list h env ts hG hd hfresh hk hs hn hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem KnownGenRel.case {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {s s' : Expr} {alts alts' : List Expr} (hs : KnownGenRel G Γ L s s')
    (halts : ListRel (KnownGenRel G Γ L) alts alts') :
    KnownGenRel G Γ L (.Case s alts) (.Case s' alts') := by
  intro env t hG hd hfresh hk hsc hn hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hG hd hfresh.1 hk hsc hn hts
  obtain ⟨talts', htalts', hra⟩ := KnownGenRel.list halts env talts hG hd hfresh.2 hk hsc hn htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

theorem KnownGenRel.fix_lam {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {f x : VarId} {b b' : Expr} (hfG : G f) (hxG : G x)
    (hsG : ∀ y : VarId, y.origin = .source → G y) (h : KnownGenRel G Γ L b b') :
    KnownGenRel G Γ L (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hG hd hfresh hk hsc hn hlow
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
      have : (s == f) = false := by
        cases h : (s == f)
        · rfl
        · exact absurd (varId_beq_symm h) (by simp [hfs])
      simp only [this, Bool.false_eq_true, if_false]; simpa using hf
    have hx' : (envLookupT (f :: s :: env) x).isNone = true := by
      have hsx : (s == x) = false := by
        cases h : (s == x)
        · rfl
        · exact absurd (varId_beq_symm h) (by simp [hxs])
      have hx2 := hx
      rw [envLookupT_cons] at hx2 ⊢
      split
      · rename_i hfx; simp [hfx] at hx2
      · rename_i hfx
        simp only [hfx, Bool.false_eq_true, if_false, Option.isNone_map] at hx2 ⊢
        rw [envLookupT_cons]
        simp only [hsx, Bool.false_eq_true, if_false, Option.isNone_map]; exact hx2
    have hs_none : (envLookupT env s).isNone = true := by simp [hs_env]
    obtain ⟨hd₁, hk₁, hs₁, hn₁⟩ := enter_binder (x := s) hd hk hsc hs_none
    obtain ⟨hd₂, hk₂, hs₂, hn₂⟩ := enter_binder hd₁ hk₁ hs₁ hf'
    obtain ⟨hd₃, hk₃, hs₃, hn₃⟩ := enter_binder hd₂ hk₂ hs₂ hx'
    have hN₁ := hn.cons s
    have hN₂ := hN₁.cons f
    have hN₃ := hN₂.cons x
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
    have hG₃ : ∀ y ∈ x :: f :: s :: env, G y :=
      allG_cons hxG (allG_cons hfG (allG_cons (hsG s rfl) hG))
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hG₃ hd₃ hfresh₃ hk₃ hs₃ hN₃ htb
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
      exact ((hF.extend v₁ hn hs_none hn₁).extend v₂ hN₁ hf' hn₂).extend v₃ hN₂ hx' hn₃

theorem KnownGenRel.let_single {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {x : VarId} {r r' b b' : Expr} {er : Bool} (rf : Expr) (hrf : rf = r ∨ rf = r')
    (hxG : G x) (hrf_fresh : ∀ env, (∀ y ∈ env, G y) → freshIn env r = true → freshIn env rf = true)
    (hr : KnownGenRel G Γ L r r') (hb : KnownGenRel G ((x, rf) :: Γ) L b b') :
    KnownGenRel G Γ L (.Let [(x, r, er)] b) (.Let [(x, r', er)] b') := by
  intro env t hG hd hfresh hk hsc hn hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hG hd hfr hk hsc hn htr
  have hrf_low : ∃ trf, lowerTotalExpr env rf = some trf ∧ (trf = tr ∨ trf = tr') := by
    rcases hrf with rfl | rfl
    · exact ⟨tr, htr, .inl rfl⟩
    · exact ⟨tr', htr', .inr rfl⟩
  obtain ⟨trf, htrf, htrf_eq⟩ := hrf_low
  have hk' : KeysBound ((x, rf) :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, rf) :: Γ) (x :: env) := hsc.push (by simp [htrf])
  obtain ⟨tb', htb', hrb⟩ :=
    hb (x :: env) tb (allG_cons hxG hG) (hd.cons hx) hfb hk' hs' (hn.cons x) htb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  have closedTb' := MIR.lowerTotalExpr_closedAt htb'
  simp only [List.length_cons] at closedTb closedTb' hrb
  have body : ∀ tr₀, lowerTotalExpr env rf = some tr₀ → closedAt env.length tr₀ = true →
      FactRefines env.length (KnownGenFacts Γ L env)
        (.Apply (.Lam 0 tb) tr₀) (.Apply (.Lam 0 tb') tr₀) := by
    intro tr₀ htr₀ closed₀
    apply factRefines_let 0 0 closed₀ _ hrb
    intro ρ v hF hv
    exact ⟨FactsHold.push hF.1 ⟨⟨tr₀, htr₀, hv⟩, hrf_fresh env hG hfr⟩, hF.2.extend v hn hx⟩
  have rhs : ∀ tb₀, closedAt (env.length + 1) tb₀ = true →
      FactRefines env.length (KnownGenFacts Γ L env)
        (.Apply (.Lam 0 tb₀) tr) (.Apply (.Lam 0 tb₀) tr') :=
    fun tb₀ c₀ => factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, c₀]) closedTr
  rcases htrf_eq with rfl | rfl
  · exact (body trf htrf closedTr).trans (rhs tb' closedTb')
  · exact (rhs tb closedTb).trans (body trf htrf closedTr')

/-! ## Case with `tail` / `fields` propagation and `nullList` fusion -/

theorem KnownGenRel.pairOrListCase {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {s s' C C' : Expr} {h t : VarId} {rest rest' : List Expr}
    (hhG : G h) (htG : G t)
    (hs : KnownGenRel G Γ L s s')
    (hknow : knownListResultCore 64 Γ [] L s = true ∨ constructorPair 64 Γ s = true)
    (hC : KnownGenRel G Γ (t :: L) C C') (hrest : ListRel (KnownGenRel G Γ L) rest rest') :
    KnownGenRel G Γ L (.Case s (.Lam h (.Lam t C) :: rest))
      (.Case s' (.Lam h (.Lam t C') :: rest')) := by
  intro env t₀ hG hd hfresh hk hsc hn hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨hfs, ⟨hh, ht, hfC⟩, hfrest⟩ := hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases hA : lowerTotalExpr env (.Lam h (.Lam t C)) with
  | none => rw [hA] at htalts; cases htalts
  | some tA =>
  cases hR : MIR.lowerTotalExprList env rest with
  | none => rw [hA, hR] at htalts; cases htalts
  | some tR =>
  rw [hA, hR] at htalts; cases htalts
  obtain ⟨tC, htC, rfl⟩ := lowerTotalExpr_consAlt hA
  obtain ⟨hd₁, hk₁, hs₁, hnh⟩ := enter_binder hd hk hsc hh
  obtain ⟨hd₂, hk₂, hs₂, hnt⟩ := enter_binder hd₁ hk₁ hs₁ ht
  have hn₂ : NamesBound (t :: L) (t :: h :: env) :=
    ((hn.cons h).cons t).add (by simp [envLookupT_cons, varId_beq_self])
  obtain ⟨tC', htC', hrC⟩ := hC (t :: h :: env) tC (allG_cons htG (allG_cons hhG hG))
    hd₂ hfC hk₂ hs₂ hn₂ htC
  obtain ⟨tR', htR', hrR⟩ := KnownGenRel.list hrest env tR hG hd hfrest hk hsc hn hR
  obtain ⟨ts', hts', hrs⟩ := hs env ts hG hd hfs hk hsc hn hts
  have hlowA' : lowerTotalExpr env (.Lam h (.Lam t C')) = some (.Lam 0 (.Lam 0 tC')) :=
    lowerTotalExpr_consAlt_of htC'
  refine ⟨.Case ts' (.Lam 0 (.Lam 0 tC') :: tR'), ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, hts', MIR.lowerTotalExprList_cons, hlowA', htR']
    rfl
  intro ρ π henv hlen hπ hF
  have hlenR := listRel_length hrR
  have hclosedAlts' : closedAtList env.length (.Lam 0 (.Lam 0 tC') :: tR') = true := by
    have h1 := MIR.lowerTotalExpr_closedAt hlowA'
    have h2 := lowerTotalExprList_closedAtList htR'
    simp [closedAtList, h1, h2]
  refine obsRefines_trans (s₂ := .compute π ρ (.Case ts (.Lam 0 (.Lam 0 tC') :: tR'))) ?_ ?_
  · apply obsRefines_of_step
    simp only [step]
    apply obsRefines_of_continuation
    intro v hv
    rcases hknow with hlist | hpair
    · have hlv := knownListResultCore_of_knownFacts Γ L s hlist hF.1 hF.2 hd hfs hts hv
      rcases listShape hlv with ⟨c, tl, htl, _, hdisp⟩ | ⟨_, hdisp⟩
      · apply obsRefines_of_step
        rw [hdisp, hdisp]
        simp only [List.length_cons, hlenR, List.getElem?_cons_zero]
        split
        · exact obsRefines_refl _
        · refine obsRefines_of_steps 4 4 ?_
          rw [consAlt_steps, consAlt_steps]
          obtain ⟨henv₂, hlen₂⟩ := consAlt_env (c := c) henv hlen htl
          have hF₁ := hF.1.extend (.VCon c) hnh
          have hF₂ : KnownGenFacts Γ (t :: L) (t :: h :: env) ((ρ.extend (.VCon c)).extend tl) :=
            ⟨FactsHold.extend tl hF₁ hnt, ((hF.2.extend (.VCon c) hn hh).extend tl (hn.cons h) ht).add
              (fun i hi => by
                rw [MIR.envLookupT_cons_of_beq (varId_beq_self t)] at hi
                cases hi; exact ⟨tl, rfl, htl⟩)⟩
          exact hrC _ π henv₂ (by simpa using hlen₂) hπ hF₂
      · apply obsRefines_of_step
        rw [hdisp, hdisp]
        simp only [List.length_cons, hlenR, List.getElem?_cons_succ]
        split
        · exact obsRefines_refl _
        · rcases listRel_getElem? hrR 0 with ⟨e₁, e₂⟩ | ⟨x, y, e₁, e₂, hxy⟩
          · rw [e₁, e₂]; exact obsRefines_refl _
          · rw [e₁, e₂]; exact hxy ρ π henv hlen hπ hF
    · have hpv := constructorPair_sound (fun _ _ _ _ hp => hp.1) 64 Γ s hpair hF.1 hd hts hv
      obtain ⟨c, tl, htl, hdisp⟩ := pair_dispatch hpv
      apply obsRefines_of_step
      rw [hdisp, hdisp]
      simp only [List.length_cons, hlenR, List.getElem?_cons_zero]
      split
      · exact obsRefines_refl _
      · refine obsRefines_of_steps 4 4 ?_
        rw [consAlt_steps, consAlt_steps]
        obtain ⟨henv₂, hlen₂⟩ := consAlt_env (c := c) henv hlen htl
        have hF₁ := hF.1.extend (.VCon c) hnh
        have hF₂ : KnownGenFacts Γ (t :: L) (t :: h :: env) ((ρ.extend (.VCon c)).extend tl) :=
          ⟨FactsHold.extend tl hF₁ hnt, ((hF.2.extend (.VCon c) hn hh).extend tl (hn.cons h) ht).add
            (fun i hi => by
              rw [MIR.envLookupT_cons_of_beq (varId_beq_self t)] at hi
              cases hi; exact ⟨tl, rfl, htl⟩)⟩
        exact hrC _ π henv₂ (by simpa using hlen₂) hπ hF₂
  · apply obsRefines_of_step
    simp only [step]
    exact hrs ρ _ henv hlen (.cons (.caseScrutinee henv hlen hclosedAlts') hπ) hF

theorem KnownGenRel.nullFuse_fallback {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {sel ne em ne' em' : Expr} {l h t : VarId}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .NullList))
    (hknown : knownListResultCore 64 Γ [] L (.Var l) = true)
    (hne : KnownGenRel G Γ L ne ne') (hem : KnownGenRel G Γ L em em')
    (hh : ∀ y, (y == h) = true → ¬ G y) (ht : ∀ y, (y == t) = true → ¬ G y)
    (hht : (h == t) = false) (hbig : maxUidExpr ne' < h.uid ∧ maxUidExpr ne' < t.uid)
    (hfresh' : ∀ env, (∀ y ∈ env, G y) → freshIn env ne = true → freshIn env ne' = true) :
    KnownGenRel G Γ L (.Case (.App sel (.Var l)) [ne, em])
      (.Case (.Var l) [.Lam h (.Lam t (replaceListProjections l h t ne')), em']) := by
  intro env t₀ hG hd hfresh hk hsc hn hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨hfs, hfne, hfem, _⟩ := hfresh
  obtain ⟨ts, tne, tem, hts, htne, htem, rfl⟩ := lowerTotalExpr_case2_some hlow
  obtain ⟨tne', htne', hrne⟩ := hne env tne hG hd hfne hk hsc hn htne
  obtain ⟨tem', htem', hrem⟩ := hem env tem hG hd hfem hk hsc hn htem
  obtain ⟨tf', tl, htf', htl, rfl⟩ := lowerTotalExpr_app_some hts
  obtain ⟨il, hil, rfl⟩ := lowerTotalExpr_var_some htl
  have hhenv := lookup_none_of_not_G hG hh
  have htenv : envLookupT (h :: env) t = none := by
    rw [envLookupT_cons_neq h t env hht, lookup_none_of_not_G hG ht]; rfl
  have hfne' := hfresh' env hG hfne
  have hne_h : (freeVars ne').contains h = false := maxUidExpr_fresh _ _ (by omega)
  have hne_t : (freeVars ne').contains t = false := maxUidExpr_fresh _ _ (by omega)
  have hlow_h : lowerTotalExpr (h :: env) ne' = some (renameTerm (shiftRename 1) tne') := by
    rw [MIR.lowerTotalExpr_prepend_unused env h ne' hne_h, htne']; rfl
  have hlow_th : lowerTotalExpr (t :: h :: env) ne' =
      some (renameTerm (shiftRename 1) (renameTerm (shiftRename 1) tne')) := by
    rw [MIR.lowerTotalExpr_prepend_unused (h :: env) t ne' hne_t, hlow_h]; rfl
  let Γ'' : List (VarId × Expr) := (t, tailApp l) :: (h, headApp l) :: Γ
  have hdist : EnvDistinct (t :: h :: env) := (hd.cons (by simp [hhenv])).cons (by simp [htenv])
  have hfresh'' : freshIn (t :: h :: env) ne' = true := by
    refine freshIn_avoids ne' hfne' ?_
    intro y hy
    rw [envLookupT_cons] at hy
    split at hy
    · rename_i hty; right; rw [VarId.beq_true_iff] at hty; omega
    · rw [envLookupT_cons] at hy
      simp only [Option.isSome_map] at hy
      split at hy
      · rename_i hhy; right; rw [VarId.beq_true_iff] at hhy; omega
      · left; simpa using hy
  have hlheadApp : lowerTotalExpr env (headApp l) =
      some (.Apply (.Force (.Builtin .HeadList)) (.Var (il + 1))) := by
    simp only [headApp, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
      lowerTotalExpr_var, hil]; rfl
  have hl_h : envLookupT (h :: env) l = some (il + 1) := by
    rw [envLookupT_cons_neq h l env (by
      cases hc : (h == l)
      · rfl
      · rw [envLookupT_congr hc, hil] at hhenv; cases hhenv)]
    rw [hil]; rfl
  have hltailApp : lowerTotalExpr (h :: env) (tailApp l) =
      some (.Apply (.Force (.Builtin .TailList)) (.Var (il + 1 + 1))) := by
    simp only [tailApp, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
      lowerTotalExpr_var, hl_h]; rfl
  have hk'' : KeysBound Γ'' (t :: h :: env) := by
    intro entry hmem
    simp only [Γ'', List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · rw [envLookupT_cons]; split
      · rfl
      · simp [envLookupT_cons, varId_beq_self]
    · exact (hk.cons h).cons t entry hmem
  have hs'' : FactsScoped Γ'' (t :: h :: env) :=
    (hsc.push (x := h) (by simp [hlheadApp])).push (by simp [hltailApp])
  have hfh : Γ''.find? (fun e => e.1 == h) = some (h, headApp l) := by
    simp [Γ'', varId_beq_self, show (t == h) = false from by
      cases hc : (t == h)
      · rfl
      · exact absurd (varId_beq_symm hc) (by simp [hht])]
  have hft : Γ''.find? (fun e => e.1 == t) = some (t, tailApp l) := by
    simp [Γ'', varId_beq_self]
  obtain ⟨tX, htX, hrX⟩ := replaceListProjections_factRel l h t (h, headApp l) (t, tailApp l) rfl rfl
    ne' Γ'' hbig hfh hft (t :: h :: env) _ (fun _ _ => trivial) hdist hfresh'' hk'' hs'' hlow_th
  refine ⟨_, lowerTotalExpr_choice hil htX htem', ?_⟩
  intro ρ π henv hlen hπ hF
  have hil_lt := envLookupT_bound env l il hil
  obtain ⟨vl, hvl, _⟩ := envWellFormed_lookup env.length henv (n := il + 1) (by omega) (by omega)
  have hlist : ListValue vl :=
    knownListResultCore_of_knownFacts Γ L (.Var l) hknown hF.1 hF.2 hd (by simp [freshIn])
      (by rw [lowerTotalExpr_var, hil]; rfl) (halts_var_of_lookup hvl)
  have hF_prod : FactsHold Produces Γ env ρ := hF.1.mono (fun _ _ _ _ hp => hp.1)
  have hfnull := resolveHead_forced_halts 64 Γ sel hsel rfl hF_prod hd htf'
  have hres_null : resolveHead 65 Γ (.App sel (.Var l)) = .App (.Force (.Builtin .NullList)) (.Var l) := by
    rw [resolveHead_app, hsel]
  obtain ⟨hiff, _⟩ := resolveHead_unary 65 Γ (.App sel (.Var l)) hres_null rfl hF_prod hd hts hil hvl
  have nonempty : ∀ hv tv : CekValue,
      (∃ ty c cs, vl = .VCon (.ConstList ty (c :: cs)) ∧ hv = .VCon c ∧
        tv = .VCon (.ConstList ty cs)) →
      ObsRefines (.compute π ρ (.Case (.Apply tf' (.Var (il + 1))) [tne, tem]))
        (.compute π ρ (.Case (.Var (il + 1)) [.Lam 0 (.Lam 0 tX), tem'])) := by
    intro hv tv hshape
    have hnull_eval : evalBuiltin .NullList [vl] = some (.VCon (.Bool false)) := by
      obtain ⟨ty, c, cs, rfl, rfl, rfl⟩ := hshape; rfl
    have hhead_eval : evalBuiltin .HeadList [vl] = some hv := by
      obtain ⟨ty, c, cs, rfl, rfl, rfl⟩ := hshape; rfl
    have htail_eval : evalBuiltin .TailList [vl] = some tv := by
      obtain ⟨ty, c, cs, rfl, rfl, rfl⟩ := hshape; rfl
    have hvcon : ValueWellFormed hv ∧ ValueWellFormed tv := by
      obtain ⟨ty, c, cs, rfl, rfl, rfl⟩ := hshape
      exact ⟨.vcon _, .vcon _⟩
    have hscrut := builtin_app_halts hfnull hvl hnull_eval
    have hhead_halts : Halts ρ (.Apply (.Force (.Builtin .HeadList)) (.Var (il + 1))) hv :=
      builtin_app_halts (forced_builtin_halts ρ .HeadList rfl) hvl hhead_eval
    have htail_halts : Halts (ρ.extend hv) (.Apply (.Force (.Builtin .TailList)) (.Var (il + 1 + 1))) tv :=
      builtin_app_halts (forced_builtin_halts _ .TailList rfl) (by simpa using hvl) htail_eval
    have henv₁ := envWellFormed_extend env.length henv hlen hvcon.1
    have hlen₁ : env.length + 1 ≤ (ρ.extend hv).length := by
      simp [CekEnv.extend, CekEnv.length]; omega
    have henv₂ := envWellFormed_extend (env.length + 1) henv₁ hlen₁ hvcon.2
    have hlen₂ : env.length + 1 + 1 ≤ ((ρ.extend hv).extend tv).length := by
      simp [CekEnv.extend, CekEnv.length]; omega
    have hF'' : FactsHold Produces Γ'' (t :: h :: env) ((ρ.extend hv).extend tv) :=
      (hF_prod.push ⟨_, hlheadApp, hhead_halts⟩).push ⟨_, hltailApp, htail_halts⟩
    have closedNe := MIR.lowerTotalExpr_closedAt htne'
    have closedNe₁ := MIR.lowerTotalExpr_closedAt hlow_h
    refine obsRefines_of_reaches (case_bool_steps hscrut) (choice_case_cons hvl hv tv hshape) ?_
    simp only [Bool.false_eq_true, if_false]
    refine obsRefines_trans (hrne ρ π henv hlen hπ hF) ?_
    refine obsRefines_trans (obsEq_shift hv henv hπ closedNe).1 ?_
    refine obsRefines_trans (obsEq_shift tv henv₁ hπ (by simpa using closedNe₁)).1 ?_
    exact hrX _ π henv₂ (by simpa using hlen₂) hπ hF''
  cases vl with
  | VCon c =>
    cases c with
    | ConstList ty xs =>
      cases xs with
      | nil =>
        have hscrut := builtin_app_halts hfnull hvl (show evalBuiltin .NullList
          [.VCon (.ConstList ty [])] = some (.VCon (.Bool true)) from rfl)
        refine obsRefines_of_reaches (case_bool_steps hscrut) (choice_case_nil hvl ⟨ty, rfl⟩) ?_
        simp only [if_true]
        exact hrem ρ π henv hlen hπ hF
      | cons c cs => exact nonempty _ _ ⟨ty, c, cs, rfl, rfl, rfl⟩
    | _ => exact absurd hlist id
  | _ => exact absurd hlist id

theorem KnownGenRel.nullFuse_direct {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {sel body2 body2' em em' : Expr} {l inner h2 t2 : VarId} {rest : List Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .NullList))
    (hknown : knownListResultCore 64 Γ [] L (.Var l) = true)
    (hll : (inner == l) = true) (hrest : rest.length ≤ 1)
    (hh2G : G h2) (ht2G : G t2)
    (hbody2 : KnownGenRel G Γ (t2 :: L) body2 body2') (hem : KnownGenRel G Γ L em em') :
    KnownGenRel G Γ L
      (.Case (.App sel (.Var l)) [.Case (.Var inner) (.Lam h2 (.Lam t2 body2) :: rest), em])
      (.Case (.Var l) [.Lam h2 (.Lam t2 body2'), em']) := by
  intro env t₀ hG hd hfresh hk hsc hn hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨_, ⟨_, ⟨hh2, ht2, hfb2⟩, _⟩, hfem, _⟩ := hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨tsel, tl₀, htsel, htl₀, rfl⟩ := lowerTotalExpr_app_some hts
  obtain ⟨il, hil, rfl⟩ := lowerTotalExpr_var_some htl₀
  rw [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil] at htalts
  cases hX : lowerTotalExpr env (.Case (.Var inner) (.Lam h2 (.Lam t2 body2) :: rest)) with
  | none => rw [hX] at htalts; cases htalts
  | some tX =>
  cases hE : lowerTotalExpr env em with
  | none => rw [hX, hE] at htalts; cases htalts
  | some tE =>
  rw [hX, hE] at htalts; cases htalts
  obtain ⟨tsX, taltsX, htsX, htaltsX, rfl⟩ := lowerTotalExpr_case_some hX
  obtain ⟨il', hil', rfl⟩ := lowerTotalExpr_var_some htsX
  have hil'' : il = il' := by
    rw [envLookupT_congr hll, hil] at hil'; cases hil'; rfl
  subst hil''
  rw [MIR.lowerTotalExprList_cons] at htaltsX
  cases hA : lowerTotalExpr env (.Lam h2 (.Lam t2 body2)) with
  | none => rw [hA] at htaltsX; cases htaltsX
  | some tA =>
  cases hI : MIR.lowerTotalExprList env rest with
  | none => rw [hA, hI] at htaltsX; cases htaltsX
  | some tI =>
  rw [hA, hI] at htaltsX; cases htaltsX
  have hlenI : tI.length ≤ 1 := by rw [lowerList_length hI]; exact hrest
  obtain ⟨tB2, htB2, rfl⟩ := lowerTotalExpr_consAlt hA
  obtain ⟨hd₁, hk₁, hs₁, hnh2⟩ := enter_binder hd hk hsc hh2
  obtain ⟨hd₂, hk₂, hs₂, hnt2⟩ := enter_binder hd₁ hk₁ hs₁ ht2
  have hn₂ : NamesBound (t2 :: L) (t2 :: h2 :: env) :=
    ((hn.cons h2).cons t2).add (by simp [envLookupT_cons, varId_beq_self])
  obtain ⟨tB2', htB2', hrB2⟩ := hbody2 (t2 :: h2 :: env) tB2 (allG_cons ht2G (allG_cons hh2G hG))
    hd₂ hfb2 hk₂ hs₂ hn₂ htB2
  obtain ⟨tE', htE', hrE⟩ := hem env tE hG hd hfem hk hsc hn hE
  have hlow_rhs : lowerTotalExpr env (.Case (.Var l) [.Lam h2 (.Lam t2 body2'), em']) =
      some (.Case (.Var (il + 1)) [.Lam 0 (.Lam 0 tB2'), tE']) := by
    rw [MIR.lowerTotalExpr_case_of_list, lowerTotalExpr_var, hil, MIR.lowerTotalExprList_cons,
      lowerTotalExpr_consAlt_of htB2', MIR.lowerTotalExprList_cons, htE',
      MIR.lowerTotalExprList_nil]
    rfl
  refine ⟨_, hlow_rhs, ?_⟩
  intro ρ π henv hlen hπ hF
  have hil_lt := envLookupT_bound env l il hil
  obtain ⟨vl, hvl, _⟩ := envWellFormed_lookup env.length henv (n := il + 1) (by omega) (by omega)
  have hlist : ListValue vl :=
    knownListResultCore_of_knownFacts Γ L (.Var l) hknown hF.1 hF.2 hd (by simp [freshIn])
      (by rw [lowerTotalExpr_var, hil]; rfl) (halts_var_of_lookup hvl)
  have hF_prod : FactsHold Produces Γ env ρ := hF.1.mono (fun _ _ _ _ hp => hp.1)
  have hfnull := resolveHead_forced_halts 64 Γ sel hsel rfl hF_prod hd htsel
  have hres_null : resolveHead 65 Γ (.App sel (.Var l)) = .App (.Force (.Builtin .NullList)) (.Var l) := by
    rw [resolveHead_app, hsel]
  obtain ⟨hiff, _⟩ := resolveHead_unary 65 Γ (.App sel (.Var l)) hres_null rfl hF_prod hd hts hil hvl
  have hnull : ∀ b, nullResult vl = some b →
      Reaches (.compute π ρ (.Case (.Apply tsel (.Var (il + 1)))
        [.Case (.Var (il + 1)) (.Lam 0 (.Lam 0 tB2) :: tI), tE]))
        (.ret (.caseScrutinee [.Case (.Var (il + 1)) (.Lam 0 (.Lam 0 tB2) :: tI), tE] ρ :: π)
          (.VCon (.Bool b))) := by
    intro b hb
    have hh' : Halts ρ (.Apply tsel (.Var (il + 1))) (.VCon (.Bool b)) := by
      apply (hiff _).mpr; rw [nullList_eval, hb]; rfl
    exact reaches_trans ⟨1, rfl⟩ (halts_on_stack hh' _)
  rcases listShape hlist with ⟨c, tl, htl, hb, hdisp⟩ | ⟨hb, hdisp⟩
  · -- non-empty list
    refine obsRefines_of_reaches (hnull false hb) (reaches_refl _) ?_
    have hL4 : steps 4 (.ret (.caseScrutinee [.Case (.Var (il + 1)) (.Lam 0 (.Lam 0 tB2) :: tI), tE] ρ :: π)
        (.VCon (.Bool false))) = step (.ret (.caseScrutinee (.Lam 0 (.Lam 0 tB2) :: tI) ρ :: π) vl) := by
      have h3 : steps 3 (.ret (.caseScrutinee [.Case (.Var (il + 1)) (.Lam 0 (.Lam 0 tB2) :: tI), tE] ρ :: π)
          (.VCon (.Bool false))) = .ret (.caseScrutinee (.Lam 0 (.Lam 0 tB2) :: tI) ρ :: π) vl := by
        simp [steps, step, constToTagAndFields, hvl]
      rw [show 4 = 3 + 1 from rfl, steps_trans, h3]; rfl
    have hR3 : steps 3 (.compute π ρ (.Case (.Var (il + 1)) [.Lam 0 (.Lam 0 tB2'), tE'])) =
        step (.ret (.caseScrutinee [.Lam 0 (.Lam 0 tB2'), tE'] ρ :: π) vl) := by
      rw [show 3 = 2 + 1 from rfl, steps_trans, case_var_steps hvl]; rfl
    refine obsRefines_of_steps 4 3 ?_
    rw [hL4, hR3, hdisp, hdisp]
    simp only [List.length_cons, List.length_nil, List.getElem?_cons_zero]
    rw [if_neg (by omega : ¬ (tI.length + 1 > 2)), if_neg (by decide : ¬ (0 + 1 + 1 > 2))]
    refine obsRefines_of_steps 4 4 ?_
    rw [consAlt_steps π ρ (.VCon c) tl tB2, consAlt_steps π ρ (.VCon c) tl tB2']
    obtain ⟨henv₂, hlen₂⟩ := consAlt_env (c := c) henv hlen htl
    have hF₁ := hF.1.extend (.VCon c) hnh2
    have hF₂ : KnownGenFacts Γ (t2 :: L) (t2 :: h2 :: env) ((ρ.extend (.VCon c)).extend tl) :=
      ⟨FactsHold.extend tl hF₁ hnt2, ((hF.2.extend (.VCon c) hn hh2).extend tl (hn.cons h2) ht2).add
        (fun i hi => by
          rw [MIR.envLookupT_cons_of_beq (varId_beq_self t2)] at hi
          cases hi; exact ⟨tl, rfl, htl⟩)⟩
    exact hrB2 _ π henv₂ (by simpa using hlen₂) hπ hF₂
  · -- empty list
    refine obsRefines_of_reaches (hnull true hb) (reaches_refl _) ?_
    refine obsRefines_of_steps 1 3 ?_
    have hR : steps 3 (.compute π ρ (.Case (.Var (il + 1)) [.Lam 0 (.Lam 0 tB2'), tE'])) =
        step (.ret (.caseScrutinee [.Lam 0 (.Lam 0 tB2'), tE'] ρ :: π) vl) := by
      rw [show 3 = 2 + 1 from rfl, steps_trans, case_var_steps hvl]; rfl
    rw [hR, hdisp]
    simp [steps, step, constToTagAndFields]
    exact hrE ρ π henv hlen hπ hF

/-! ## Propagation of list arguments into `Fix` calls and `let`-bound `Fix`es -/

omit sv in
theorem knownListResultCore_var_bound {Γ : List (VarId × Expr)} {L env : List VarId} {y : VarId}
    (h : knownListResultCore 64 Γ [] L (.Var y) = true) (hk : KeysBound Γ env)
    (hn : NamesBound L env) : (envLookupT env y).isSome = true := by
  unfold knownListResultCore at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hn y h
  · cases hf : Γ.find? (fun entry => entry.1 == y) with
    | none => rw [hf] at h; cases h
    | some entry =>
      have hmem := List.mem_of_find?_eq_some hf
      have hbeq : (entry.1 == y) = true := by simpa using List.find?_some hf
      rw [← envLookupT_congr hbeq]; exact hk entry hmem

theorem knownListResultCore_var_sound {Γ : List (VarId × Expr)} {L : List VarId} {y : VarId}
    {env : List VarId} {ρ : CekEnv} {il : Nat}
    (h : knownListResultCore 64 Γ [] L (.Var y) = true) (hF : KnownGenFacts Γ L env ρ)
    (hd : EnvDistinct env) (hil : envLookupT env y = some il) (henv : EnvWellFormed env.length ρ) :
    ∃ v, ρ.lookup (il + 1) = some v ∧ anyList.mem v := by
  have hil_lt := MIR.envLookupT_bound env y il hil
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup env.length henv (n := il + 1) (by omega) (by omega)
  refine ⟨v, hv, ?_⟩
  exact knownListResultCore_of_knownFacts Γ L (.Var y) h hF.1 hF.2 hd (by simp [freshIn])
    (by rw [lowerTotalExpr_var, hil]; rfl) (halts_var_of_lookup hv)

omit sv in
theorem environmentResultLists_known {Γ : List (VarId × Expr)} {L : List VarId} {y : VarId}
    (hy : (environmentResultLists Γ L ++ L).contains y = true) :
    knownListResultCore 64 Γ [] L (.Var y) = true := by
  simp only [List.contains_append, Bool.or_eq_true] at hy
  rcases hy with hy | hy
  · obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
    simp only [environmentResultLists, List.mem_filterMap] at hy'
    obtain ⟨entry, _, hif⟩ := hy'
    split at hif
    · rename_i hres
      cases hif
      have hres' : knownListResultCore 64 Γ [] L (.Var entry.1) = true := hres
      have hbeq : entry.1 == y := varId_beq_symm hyy'
      unfold knownListResultCore at hres' ⊢
      simp only [Bool.or_eq_true] at hres' ⊢
      rcases hres' with hres' | hres'
      · refine .inl ?_
        have hc : L.contains entry.1 = L.contains y := by
          simp only [List.contains_eq_any_beq]
          congr 1; funext z; exact KnownLists.beq_congr_left hbeq z
        rwa [← hc]
      · refine .inr ?_
        have heq : Γ.find? (fun e => e.1 == y) = Γ.find? (fun e => e.1 == entry.1) := by
          congr 1; funext e
          exact KnownLists.beq_congr_right (varId_beq_symm hbeq) e.1
        rw [heq]; exact hres'
    · cases hif
  · unfold knownListResultCore
    simp only [Bool.or_eq_true]; exact .inl hy

omit sv in
theorem listResultStable_spec (lists : List VarId) (f : VarId)
    (params : List VarId) (body : Expr) :
    ∀ (fuel : Nat) (ps : List Nat),
      listResultPositions.stable lists f params body fuel ps = [] ∨
        ((∀ p ∈ listResultPositions.stable lists f params body fuel ps, p ∈ ps) ∧
          listCallsOK f params.length (listResultPositions.stable lists f params body fuel ps)
            (listedParameters params (listResultPositions.stable lists f params body fuel ps) ++ lists)
            body = true)
  | 0, _ => .inl (by simp [listResultPositions.stable])
  | fuel + 1, ps => by
    simp only [listResultPositions.stable]
    split
    · exact .inl rfl
    · split
      · split
        · rename_i h
          exact .inr ⟨fun p hp => hp, h⟩
        · exact .inl rfl
      · rcases listResultStable_spec lists f params body fuel _ with h | ⟨hsub, hcheck⟩
        · exact .inl h
        · refine .inr ⟨fun p hp => ?_, hcheck⟩
          exact (List.mem_filter.mp (hsub p hp)).1

omit sv in
theorem listResultPositions_spec {env : List (VarId × Expr)} {lists : List VarId} {f : VarId}
    {params : List VarId} {args : List Expr} {body : Expr}
    (hne : listResultPositions env lists f params args body ≠ []) :
    params.length ≤ args.length ∧
      (∀ p ∈ listResultPositions env lists f params args body,
        ∃ a, args[p]? = some a ∧ knownListResultCore 64 env [] lists a = true) ∧
      listCallsOK f params.length (listResultPositions env lists f params args body)
        (listedParameters params (listResultPositions env lists f params args body) ++ lists)
        body = true := by
  unfold listResultPositions at hne ⊢
  split
  · rename_i h; simp [h] at hne
  · rename_i h
    simp only [h, if_false] at hne
    refine ⟨by omega, ?_⟩
    rcases listResultStable_spec lists f params body _ _ with h' | ⟨hsub, hcheck⟩
    · exact absurd h' hne
    · refine ⟨fun p hp => ?_, hcheck⟩
      have := (List.mem_filter.mp (hsub p hp)).2
      revert this
      cases ha : args[p]? with
      | none => simp
      | some a => intro hk; exact ⟨a, rfl, hk⟩

omit sv in
theorem letResultStable_spec (env : List (VarId × Expr)) (lists : List VarId) (g f : VarId)
    (params : List VarId) (inner scope : Expr) :
    ∀ (fuel : Nat) (ps : List Nat),
      letResultFixPositions.stable env lists g f params inner scope fuel ps = [] ∨
        (listCallsOK f params.length
            (letResultFixPositions.stable env lists g f params inner scope fuel ps)
            (listedParameters params
              (letResultFixPositions.stable env lists g f params inner scope fuel ps) ++ lists)
            inner = true ∧
          listCallsOK g params.length
            (letResultFixPositions.stable env lists g f params inner scope fuel ps)
            (environmentResultLists env lists ++ lists) scope = true)
  | 0, _ => .inl (by simp [letResultFixPositions.stable])
  | fuel + 1, ps => by
    simp only [letResultFixPositions.stable]
    split
    · exact .inl rfl
    · split
      · split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          exact .inr h
        · exact .inl rfl
      · exact letResultStable_spec env lists g f params inner scope fuel _

omit sv in
theorem letResultFixPositions_spec {env : List (VarId × Expr)} {lists : List VarId} {g f : VarId}
    {params : List VarId} {inner scope : Expr}
    (hne : letResultFixPositions env lists g f params inner scope ≠ []) :
    listCallsOK f params.length (letResultFixPositions env lists g f params inner scope)
        (listedParameters params (letResultFixPositions env lists g f params inner scope) ++ lists)
        inner = true ∧
      listCallsOK g params.length (letResultFixPositions env lists g f params inner scope)
        (environmentResultLists env lists ++ lists) scope = true := by
  unfold letResultFixPositions at hne ⊢
  rcases letResultStable_spec env lists g f params inner scope _ _ with h | h
  · exact absurd h hne
  · exact h

omit sv in
theorem freshIn_lambdaWrap_of {G : VarId → Prop} :
    ∀ (xs : List VarId) {e e' : Expr} {env : List VarId},
      (∀ x ∈ xs, G x) → (∀ y ∈ env, G y) →
      (∀ env', (∀ y ∈ env', G y) → freshIn env' e = true → freshIn env' e' = true) →
      freshIn env (lambdaWrap xs e) = true →
      freshIn env (lambdaWrap xs e') = true
  | [], _, _, env, _, hG, hfe, hf => by simpa [lambdaWrap] using hfe env hG hf
  | x :: xs, e, e', env, hxs, hG, hfe, hf => by
    simp only [lambdaWrap, freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, freshIn_lambdaWrap_of xs (fun q hq => hxs q (.tail _ hq))
      (allG_cons (hxs x (.head _)) hG) hfe hf.2⟩

omit sv in
theorem maxUidExpr_lambdaChain : ∀ (body : Expr),
    (∀ p ∈ (lambdaChain body).1, p.uid ≤ maxUidExpr body) ∧
      maxUidExpr (lambdaChain body).2 ≤ maxUidExpr body
  | .Lam x b => by
    have ih := maxUidExpr_lambdaChain b
    simp only [lambdaChain, maxUidExpr]
    refine ⟨fun p hp => ?_, by omega⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · have := ih.1 p hp; omega
  | .Var _ | .Lit _ | .Builtin _ | .Error | .Fix _ _ | .App _ _
  | .Force _ | .Delay _ | .Constr _ _ | .Case _ _ | .Let _ _ =>
    ⟨fun _ h => by simp [lambdaChain] at h, Nat.le_refl _⟩

omit sv in
theorem fixApplication_maxUid_aux :
    ∀ (e : Expr) (acc : List Expr) (B : Nat) {rec p : VarId} {body : Expr} {args : List Expr},
      maxUidExpr e ≤ B → (∀ a ∈ acc, maxUidExpr a ≤ B) →
      fixApplication e acc = some (rec, p, body, args) →
      rec.uid ≤ B ∧ p.uid ≤ B ∧ maxUidExpr body ≤ B ∧ ∀ a ∈ args, maxUidExpr a ≤ B
  | .App f a, acc, B, rec, p, body, args, hB, hacc, h => by
    simp only [maxUidExpr] at hB
    rw [fixApplication] at h
    exact fixApplication_maxUid_aux f (a :: acc) B (by omega)
      (fun arg harg => by
        rcases List.mem_cons.mp harg with rfl | harg
        · omega
        · exact hacc arg harg) h
  | .Fix rec' b, acc, B, rec, p, body, args, hB, hacc, h => by
    cases b with
    | Lam p' body' =>
      rw [fixApplication] at h
      split at h
      · cases h
      · cases h
        simp only [maxUidExpr] at hB
        exact ⟨by omega, by omega, by omega, hacc⟩
    | _ => cases h
  | .Var _, _, _, _, _, _, _, _, _, h | .Lit _, _, _, _, _, _, _, _, _, h
  | .Builtin _, _, _, _, _, _, _, _, _, h | .Error, _, _, _, _, _, _, _, _, h
  | .Lam _ _, _, _, _, _, _, _, _, _, h | .Force _, _, _, _, _, _, _, _, _, h
  | .Delay _, _, _, _, _, _, _, _, _, h | .Constr _ _, _, _, _, _, _, _, _, _, h
  | .Case _ _, _, _, _, _, _, _, _, _, h | .Let _ _, _, _, _, _, _, _, _, _, h => by
    cases h

omit sv in
theorem fixApplication_maxUid {e : Expr} {rec p : VarId} {body : Expr} {args : List Expr}
    (h : fixApplication e [] = some (rec, p, body, args)) :
    rec.uid ≤ maxUidExpr e ∧ p.uid ≤ maxUidExpr e ∧ maxUidExpr body ≤ maxUidExpr e ∧
      ∀ a ∈ args, maxUidExpr a ≤ maxUidExpr e :=
  fixApplication_maxUid_aux e [] (maxUidExpr e) (Nat.le_refl _) (fun _ h => by cases h) h

theorem KnownGenRel.applyAll {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId} :
    ∀ {f f' : Expr} {args args' : List Expr}, KnownGenRel G Γ L f f' →
      ListRel (KnownGenRel G Γ L) args args' →
      KnownGenRel G Γ L (Advanced.applyAll f args) (Advanced.applyAll f' args')
  | _, _, [], [], hf, _ => hf
  | _, _, [], _ :: _, _, h => absurd h id
  | _, _, _ :: _, [], _, h => absurd h id
  | f, f', a :: _, a' :: _, hf, h =>
    KnownGenRel.applyAll (f := .App f a) (f' := .App f' a') (hf.app h.1) h.2

theorem KnownGenRel.lambdaWrap {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId} :
    ∀ (xs : List VarId) {e e' : Expr}, (∀ x ∈ xs, G x) → KnownGenRel G Γ L e e' →
      KnownGenRel G Γ L (Advanced.lambdaWrap xs e) (Advanced.lambdaWrap xs e')
  | [], _, _, _, h => h
  | x :: xs, _, _, hxs, h =>
    (KnownGenRel.lambdaWrap xs (fun q hq => hxs q (.tail _ hq)) h).lam (hxs x (.head _))

theorem enter_lambdaWrap_gen {Γ : List (VarId × Expr)} {L : List VarId} {G : VarId → Prop} :
    ∀ (xs : List VarId) {inner : Expr} {env : List VarId},
      (∀ x ∈ xs, G x) → (∀ y ∈ env, G y) →
      freshIn env (Advanced.lambdaWrap xs inner) = true →
      EnvDistinct env → KeysBound Γ env → FactsScoped Γ env → NamesBound L env →
      EnvDistinct (xs.reverse ++ env) ∧ KeysBound Γ (xs.reverse ++ env) ∧
        FactsScoped Γ (xs.reverse ++ env) ∧ NamesBound L (xs.reverse ++ env) ∧
        (∀ y ∈ xs.reverse ++ env, G y) ∧
        freshIn (xs.reverse ++ env) inner = true ∧
        (∀ ρ as, KnownGenFacts Γ L env ρ → as.length = xs.length →
          KnownGenFacts Γ L (xs.reverse ++ env) (extendAll ρ as)) ∧
        (∀ x, x ∈ xs → (envLookupT env x).isNone = true)
  | [], inner, env, _, hG, hfresh, hd, hk, hs, hn =>
    ⟨hd, hk, hs, hn, hG, hfresh,
      (fun ρ as hF has => by cases as with | nil => exact hF | cons _ _ => cases has),
      fun _ h => by cases h⟩
  | x :: xs, inner, env, hxs, hG, hfresh, hd, hk, hs, hn => by
    simp only [Advanced.lambdaWrap, freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨hd₁, hk₁, hs₁, hx⟩ := enter_binder hd hk hs hfresh.1
    have hn₁ := hn.cons x
    have hG₁ := allG_cons (hxs x (.head _)) hG
    obtain ⟨hd', hk', hs', hn', hG', hfr', hfacts', hfreshP⟩ :=
      enter_lambdaWrap_gen xs (fun q hq => hxs q (.tail _ hq)) hG₁ hfresh.2 hd₁ hk₁ hs₁ hn₁
    refine ⟨by simpa using hd', by simpa using hk', by simpa using hs',
      by simpa using hn', by simpa using hG', by simpa using hfr', ?_, ?_⟩
    · intro ρ as hF has
      cases as with
      | nil => cases has
      | cons a as' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at has
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, extendAll]
        exact hfacts' (ρ.extend a) as' (hF.extend a hn hfresh.1 hx) has
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hfresh.1
      · have := hfreshP y hy
        rw [envLookupT_cons] at this
        split at this
        · simp at this
        · simpa using this

theorem fix_setup_gen {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId} {f : VarId}
    {params : List VarId} {inner inner' : Expr} {P : List Nat}
    (hfG : G f) (hpsG : ∀ p ∈ params, G p) (hsG : ∀ y : VarId, y.origin = .source → G y)
    (hne : params ≠ [])
    (hcheck : listCallsOK f params.length P (listedParameters params P ++ L) inner = true)
    (hbody : KnownGenRel G Γ (listedParameters params P ++ L) inner inner')
    {env : List VarId} {tF : Term} (hG : ∀ y ∈ env, G y) (hd : EnvDistinct env)
    (hk : KeysBound Γ env) (hs : FactsScoped Γ env) (hn : NamesBound L env)
    (hfF : freshIn env (.Fix f (Advanced.lambdaWrap params inner)) = true)
    (htF : lowerTotalExpr env (.Fix f (Advanced.lambdaWrap params inner)) = some tF) :
    ∃ tB₁ tB₂ T₁ T₂, tF = fixLamWrapUplc tB₁ ∧
      lowerTotalExpr env (.Fix f (Advanced.lambdaWrap params inner')) =
        some (fixLamWrapUplc tB₂) ∧
      closedAt (env.length + 2 + params.length) T₁ = true ∧
      closedAt (env.length + 2 + params.length) T₂ = true ∧
      tB₁ = KnownLists.lams (params.length - 1) T₁ ∧
      tB₂ = KnownLists.lams (params.length - 1) T₂ ∧
      ∀ ρ, EnvWellFormed env.length ρ → env.length ≤ ρ.length →
        KnownGenFacts Γ L env ρ →
        ∀ k, KnownLists.Knot anyList P params.length tB₁ tB₂ T₁ T₂ ρ k := by
  cases params with
  | nil => exact absurd rfl hne
  | cons x₀ rest =>
    let s : VarId := ⟨envMax env + maxUidExpr (Advanced.lambdaWrap (x₀ :: rest) inner) +
      maxUidExpr (expandFix (Advanced.lambdaWrap rest inner)) +
      maxUidExpr (expandFix (Advanced.lambdaWrap rest inner')) + f.uid + 1, .source, "s"⟩
    have hs_env : envLookupT env s = none := envLookupT_none_of_gt env s (by simp [s]; omega)
    have hs₁ : (freeVars (expandFix (Advanced.lambdaWrap rest inner))).contains s = false :=
      maxUidExpr_fresh _ _ (by simp [s]; omega)
    have hs₂ : (freeVars (expandFix (Advanced.lambdaWrap rest inner'))).contains s = false :=
      maxUidExpr_fresh _ _ (by simp [s]; omega)
    have hwrap_uid : maxUidExpr (Advanced.lambdaWrap (x₀ :: rest) inner) < s.uid := by
      simp only [s]; omega
    have hinner_uid : maxUidExpr inner < s.uid := by
      have : ∀ (xs : List VarId), maxUidExpr inner ≤ maxUidExpr (Advanced.lambdaWrap xs inner) := by
        intro xs
        induction xs with
        | nil => exact Nat.le_refl _
        | cons x xs ih => simp only [Advanced.lambdaWrap, maxUidExpr]; omega
      have := this (x₀ :: rest); omega
    simp only [Advanced.lambdaWrap] at htF
    rw [lowerTotalExpr_fix_lam_with_fresh env f x₀ _ s hs₁] at htF
    obtain ⟨tB₁, htB₁, rfl⟩ := Option.map_eq_some_iff.mp htF
    change lowerTotalExpr (x₀ :: f :: s :: env) (Advanced.lambdaWrap rest inner) = some tB₁ at htB₁
    rw [KnownLists.lowerTotalExpr_lambdaWrap] at htB₁
    obtain ⟨T₁, hT₁, rfl⟩ := Option.map_eq_some_iff.mp htB₁
    simp only [freshIn, Bool.and_eq_true] at hfF
    obtain ⟨hf_none, hfbody⟩ := hfF
    have hfs : (f == s) = false := by rw [VarId.beq_false_iff]; right; simp [s]; omega
    have hs_none : (envLookupT env s).isNone = true := by simp [hs_env]
    have hf_none' : (envLookupT (s :: env) f).isNone = true := by
      rw [envLookupT_cons]
      have : (s == f) = false := by
        cases h : (s == f)
        · rfl
        · exact absurd (varId_beq_symm h) (by simp [hfs])
      simp only [this, Bool.false_eq_true, if_false]; simpa using hf_none
    obtain ⟨hd₁, hk₁, hs₁', _⟩ := enter_binder hd hk hs hs_none
    obtain ⟨hd₂, hk₂, hs₂', _⟩ := enter_binder hd₁ hk₁ hs₁' hf_none'
    have hn₂ : NamesBound L (f :: s :: env) := (hn.cons s).cons f
    have hG₂ : ∀ y ∈ f :: s :: env, G y := allG_cons hfG (allG_cons (hsG s rfl) hG)
    have hfbody' : freshIn (f :: s :: env) (Advanced.lambdaWrap (x₀ :: rest) inner) = true :=
      KnownLists.freshIn_insert (by simpa [Advanced.lambdaWrap, freshIn] using hfbody) hwrap_uid
    obtain ⟨hdN, hkN, hsN, hnN, hGN, hfN, hfactsN, hfreshP⟩ :=
      enter_lambdaWrap_gen (x₀ :: rest) hpsG hG₂ hfbody' hd₂ hk₂ hs₂' hn₂
    have henvN : (x₀ :: rest).reverse ++ f :: s :: env = rest.reverse ++ x₀ :: f :: s :: env := by simp
    have hdN' := hdN
    rw [henvN] at hdN hkN hsN hnN hGN hfN
    have hlook_f : envLookupT (rest.reverse ++ x₀ :: f :: s :: env) f = some (rest.length + 1) := by
      apply KnownLists.envLookupT_of_getElem hdN
      rw [List.getElem?_append_right (by simp)]; simp
    have hlook_s : envLookupT (rest.reverse ++ x₀ :: f :: s :: env) s = some (rest.length + 2) := by
      apply KnownLists.envLookupT_of_getElem hdN
      rw [List.getElem?_append_right (by simp)]; simp
    have hlook_L : ∀ y j, envLookupT env y = some j →
        envLookupT (rest.reverse ++ x₀ :: f :: s :: env) y = some (j + (rest.length + 3)) := by
      intro y j hj
      have heq : rest.reverse ++ x₀ :: f :: s :: env = (s :: f :: x₀ :: rest).reverse ++ env := by simp
      rw [heq, KnownLists.envLookupT_shift_many y env _ ?_, hj]
      · simp
      · intro x hx
        cases h : (x == y)
        · rfl
        · exfalso
          rcases List.mem_cons.mp hx with rfl | hx
          · have := envLookupT_none_of_gt env y (by
              have := (VarId.beq_true_iff _ _).mp h
              simp [s] at this ⊢; omega)
            rw [hj] at this; cases this
          rcases List.mem_cons.mp hx with rfl | hx
          · have := hf_none; rw [envLookupT_congr h, hj] at this; cases this
          · have := hfreshP x (by simpa using hx)
            rw [envLookupT_cons] at this
            split at this
            · simp at this
            · rw [envLookupT_cons] at this
              split at this
              · simp at this
              · simp only [Option.isNone_map] at this
                rw [envLookupT_congr h, hj] at this; cases this
    let names := listedParameters (x₀ :: rest) P ++ L
    have hparam : ∀ p y, (x₀ :: rest)[p]? = some y →
        envLookupT (rest.reverse ++ x₀ :: f :: s :: env) y = some ((x₀ :: rest).length - 1 - p) := by
      intro p y hp
      rw [← henvN]; exact KnownLists.param_lookup hdN' hp
    have hnamesN : NamesBound names (rest.reverse ++ x₀ :: f :: s :: env) := by
      intro y hy
      simp only [names, List.contains_append, Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
        obtain ⟨p, _, hp⟩ := KnownLists.mem_listedParameters hy'
        rw [envLookupT_congr hyy', hparam p y' hp]; rfl
      · exact hnN y hy
    obtain ⟨T₂, hT₂, hrB⟩ := hbody _ T₁ hGN hdN hfN hkN hsN hnamesN hT₁
    have htF' : lowerTotalExpr env (.Fix f (Advanced.lambdaWrap (x₀ :: rest) inner')) =
        some (fixLamWrapUplc (KnownLists.lams rest.length T₂)) := by
      simp only [Advanced.lambdaWrap]
      rw [lowerTotalExpr_fix_lam_with_fresh env f x₀ _ s hs₂]
      change (lowerTotalExpr (x₀ :: f :: s :: env) (Advanced.lambdaWrap rest inner')).map
        fixLamWrapUplc = _
      rw [KnownLists.lowerTotalExpr_lambdaWrap, hT₂]; rfl
    have hlenN : (rest.reverse ++ x₀ :: f :: s :: env).length =
        env.length + 2 + (x₀ :: rest).length := by
      simp; omega
    have hcT₁ : closedAt (env.length + 2 + (x₀ :: rest).length) T₁ = true := by
      rw [← hlenN]; exact MIR.lowerTotalExpr_closedAt hT₁
    have hcT₂ : closedAt (env.length + 2 + (x₀ :: rest).length) T₂ = true := by
      rw [← hlenN]; exact MIR.lowerTotalExpr_closedAt hT₂
    have hB₁ : KnownLists.lams rest.length T₁ = KnownLists.lams ((x₀ :: rest).length - 1) T₁ := by simp
    have hB₂ : KnownLists.lams rest.length T₂ = KnownLists.lams ((x₀ :: rest).length - 1) T₂ := by simp
    let Ls : List Nat := names.filterMap fun y =>
      (envLookupT (rest.reverse ++ x₀ :: f :: s :: env) y).map (· + 1)
    have hctx : KnownLists.CheckCtx f [s] names (rest.reverse ++ x₀ :: f :: s :: env)
        ((x₀ :: rest).length + 1) [(x₀ :: rest).length + 2] Ls := by
      refine ⟨by rw [hlook_f]; simp, by omega, fun x hx => ?_, fun y hy => ?_⟩
      · simp only [List.mem_singleton] at hx; subst hx
        refine ⟨by omega, s, .head _, ?_⟩
        rw [hlook_s]; simp
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hnamesN y hy)
      obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
      refine ⟨i, hi, List.mem_filterMap.mpr ⟨y', hy', ?_⟩⟩
      rw [← envLookupT_congr hyy', hi]; rfl
    have hcalls := KnownLists.lower_calls inner hctx
      (fun σ hσ => by simp at hσ; subst hσ; exact hinner_uid) hfN hcheck hT₁
    refine ⟨KnownLists.lams rest.length T₁, KnownLists.lams rest.length T₂, T₁, T₂, rfl, htF', hcT₁, hcT₂, hB₁, hB₂, ?_⟩
    intro ρ henv hlen hF
    have hLs : ∀ i ∈ Ls, (0 < i ∧ i ≤ (x₀ :: rest).length ∧ (x₀ :: rest).length - i ∈ P) ∨
        ((x₀ :: rest).length + 2 < i ∧ ∃ l, ρ.lookup (i - ((x₀ :: rest).length + 2)) = some l ∧
          anyList.mem l) := by
      intro i hi
      obtain ⟨y, hy, hyi⟩ := List.mem_filterMap.mp hi
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hyi
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨p, hpP, hp⟩ := KnownLists.mem_listedParameters hy
        rw [hparam p y hp] at hj; cases hj
        have hplt : p < (x₀ :: rest).length := by
          rcases Nat.lt_or_ge p (x₀ :: rest).length with h | h
          · exact h
          · rw [List.getElem?_eq_none_iff.mpr h] at hp; cases hp
        exact .inl ⟨by omega, by omega,
          by rw [show (x₀ :: rest).length - ((x₀ :: rest).length - 1 - p + 1) = p by omega]; exact hpP⟩
      · have hyc : L.contains y = true := List.contains_iff_exists_mem_beq.mpr ⟨y, hy, varId_beq_self y⟩
        obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp (hn y hyc)
        rw [hlook_L y j' hj'] at hj; cases hj
        obtain ⟨l, hl, hlv⟩ := hF.2 y hyc j' hj'
        refine .inr ⟨by simp; omega, l, ?_, hlv⟩
        rw [show j' + (rest.length + 3) + 1 - ((x₀ :: rest).length + 2) = j' + 1 by simp; omega]
        exact hl
    have hbody' : ∀ as : List CekValue, as.length = (x₀ :: rest).length →
        (∀ a ∈ as, ValueWellFormed a) →
        (∀ p ∈ P, ∀ a, as[p]? = some a → anyList.mem a) →
        ∀ π, StackWellFormed π →
        ObsRefines (.compute π (KnownLists.extendAll (KnownLists.fixEnv (KnownLists.lams rest.length T₂) ρ) as) T₁)
          (.compute π (KnownLists.extendAll (KnownLists.fixEnv (KnownLists.lams rest.length T₂) ρ) as) T₂) := by
      intro as has hw hlist π' hπ'
      have hExtEq : ∀ σ bs, extendAll σ bs = KnownLists.extendAll σ bs := by
        intro σ bs
        induction bs generalizing σ with
        | nil => rfl
        | cons b bs ih => exact ih (σ.extend b)
      have htB₂ : closedAt (env.length + 3) (KnownLists.lams rest.length T₂) = true := by
        rw [KnownLists.closedAt_lams]
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcT₂
      obtain ⟨henv', hlen'⟩ := KnownLists.prefixEnv_wf henv hlen htB₂ hw
      have hF₁ : KnownGenFacts Γ L (s :: env) (ρ.extend (KnownLists.selfVal (KnownLists.lams rest.length T₂) ρ)) :=
        hF.extend _ hn hs_none (find?_none_of_unbound hk hs_none)
      have hF₂ : KnownGenFacts Γ L (f :: s :: env) (KnownLists.fixEnv (KnownLists.lams rest.length T₂) ρ) :=
        hF₁.extend _ (hn.cons s) hf_none' (find?_none_of_unbound hk₁ hf_none')
      have hF₃ := hfactsN _ as hF₂ has
      rw [henvN, hExtEq] at hF₃
      have hlisted : ListsHold anyList (listedParameters (x₀ :: rest) P)
          (rest.reverse ++ x₀ :: f :: s :: env)
          (KnownLists.extendAll (KnownLists.fixEnv (KnownLists.lams rest.length T₂) ρ) as) := by
        intro y hy i hi
        obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
        obtain ⟨p, hpP, hp⟩ := KnownLists.mem_listedParameters hy'
        rw [envLookupT_congr hyy', hparam p y' hp] at hi; cases hi
        have hplt : p < (x₀ :: rest).length := by
          rcases Nat.lt_or_ge p (x₀ :: rest).length with h | h
          · exact h
          · rw [List.getElem?_eq_none_iff.mpr h] at hp; cases hp
        obtain ⟨a, ha⟩ : ∃ a, as[p]? = some a := by
          cases h : as[p]? with
          | none => rw [List.getElem?_eq_none_iff] at h; omega
          | some a => exact ⟨a, rfl⟩
        refine ⟨a, ?_, hlist p hpP a ha⟩
        rw [KnownLists.extendAll_lookup_low _ as _ (by omega) (by omega), has,
          show (x₀ :: rest).length - ((x₀ :: rest).length - 1 - p + 1) = p by omega]
        exact ha
      have hFN : KnownGenFacts Γ names (rest.reverse ++ x₀ :: f :: s :: env)
          (KnownLists.extendAll (KnownLists.fixEnv (KnownLists.lams rest.length T₂) ρ) as) := ⟨hF₃.1, hF₃.2.append hlisted⟩
      rw [has] at henv' hlen'
      exact hrB _ π' (by rw [hlenN]; exact henv') (by rw [hlenN]; exact hlen') hπ' hFN
    exact KnownLists.knot henv hlen hcT₁ hcT₂ hB₁ hB₂ (by simp) hcalls hLs hbody'

omit sv in
theorem lowerList_len : ∀ {env : List VarId} {es : List Expr} {ts : List Term},
    MIR.lowerTotalExprList env es = some ts → ts.length = es.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by rw [MIR.lowerTotalExprList_nil] at h; cases h
  | env, head :: _, [], h => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases h1 : lowerTotalExpr env head with
    | none => rw [h1] at h; cases h
    | some te =>
      rw [h1] at h
      cases h2 : MIR.lowerTotalExprList env _ with
      | none => rw [h2] at h; cases h
      | some tes => rw [h2] at h; cases h
  | env, e :: es, t :: ts, h => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases h1 : lowerTotalExpr env e with
    | none => rw [h1] at h; cases h
    | some te =>
      cases h2 : MIR.lowerTotalExprList env es with
      | none => rw [h1, h2] at h; cases h
      | some tes =>
        rw [h1, h2] at h; cases h
        simp [lowerList_len h2]

theorem KnownGenRel.fixApp {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId} {f : VarId}
    {params : List VarId} {inner inner' : Expr} {args args' : List Expr} {P : List Nat}
    (hfG : G f) (hpsG : ∀ p ∈ params, G p) (hsG : ∀ y : VarId, y.origin = .source → G y)
    (hne : params ≠ []) (hlenA : params.length ≤ args.length)
    (hargs : ListRel (KnownGenRel G Γ L) args args')
    (hpos : ∀ p ∈ P, ∃ a, args[p]? = some a ∧ knownListResultCore 64 Γ [] L a = true)
    (hcheck : listCallsOK f params.length P (listedParameters params P ++ L) inner = true)
    (hbody : KnownGenRel G Γ (listedParameters params P ++ L) inner inner') :
    KnownGenRel G Γ L (Advanced.applyAll (.Fix f (Advanced.lambdaWrap params inner)) args)
      (Advanced.applyAll (.Fix f (Advanced.lambdaWrap params inner')) args') := by
  intro env t hG hd hfresh hk hs hn hlow
  rw [KnownLists.freshIn_applyAll, Bool.and_eq_true] at hfresh
  obtain ⟨hfF, hfargs⟩ := hfresh
  obtain ⟨tF, targs, htF, htargs, rfl⟩ := KnownLists.lowerTotalExpr_applyAll_some hlow
  obtain ⟨targs', htargs', hrargs⟩ := KnownGenRel.list hargs env targs hG hd hfargs hk hs hn htargs
  obtain ⟨tB₁, tB₂, T₁, T₂, rfl, htF', hcT₁, hcT₂, hB₁, hB₂, hknot⟩ :=
    fix_setup_gen hfG hpsG hsG hne hcheck hbody hG hd hk hs hn hfF htF
  refine ⟨_, KnownLists.lowerTotalExpr_applyAll_of htF' htargs', ?_⟩
  intro ρ π henv hlen hπ hF
  have hm : 0 < params.length := by
    cases params with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hlist : ∀ p ∈ P, ∀ a, targs[p]? = some a → ∀ v, Halts ρ a v → anyList.mem v := by
    intro p hp a ha v hv
    obtain ⟨a₀, ha₀, hl⟩ := hpos p hp
    obtain ⟨ta, hta, hlow_a⟩ := KnownLists.lowerList_get htargs ha₀
    rw [hta] at ha; cases ha
    exact knownListResultCore_of_knownFacts Γ L a₀ hl hF.1 hF.2 hd
      (freshInList_iff.mp hfargs a₀ (List.mem_of_getElem? ha₀)) hlow_a hv
  have hclosedA := lowerTotalExprList_closedAtList htargs
  have hclosedA' := lowerTotalExprList_closedAtList htargs'
  have hnA : params.length ≤ targs.length := by
    have htl := lowerList_len htargs
    omega
  refine obsRefines_trans (KnownLists.fixApply_obs henv hlen hcT₁ hcT₂ hB₁ hB₂ hm
    (hknot ρ henv hlen hF) targs hnA (fun a ha => KnownLists.closedAtList_of_mem hclosedA ha)
    hlist π hπ) ?_
  exact KnownLists.factRefines_applyAllT (FactRefines.refl _ _ _) hrargs
    (MIR.lowerTotalExpr_closedAt htF') hclosedA hclosedA' ρ π henv hlen hπ hF

theorem KnownGenRel.letFix {G : VarId → Prop} {Γ : List (VarId × Expr)} {L : List VarId}
    {g f : VarId} {params : List VarId} {inner inner' b b' : Expr} {er : Bool}
    {P : List Nat} {B : List VarId}
    (hgG : G g) (hfG : G f) (hpsG : ∀ p ∈ params, G p) (hsG : ∀ y : VarId, y.origin = .source → G y)
    (hne : params ≠ [])
    (hcheck : listCallsOK f params.length P (listedParameters params P ++ L) inner = true)
    (hinner : KnownGenRel G Γ (listedParameters params P ++ L) inner inner')
    (hcheckBody : listCallsOK g params.length P B b = true)
    (hB : ∀ y, B.contains y = true → knownListResultCore 64 Γ [] L (.Var y) = true)
    (hfr_inner' : ∀ env', (∀ y ∈ env', G y) → freshIn env' inner = true → freshIn env' inner' = true)
    (hbody : KnownGenRel G ((g, .Fix f (Advanced.lambdaWrap params inner')) :: Γ) L b b') :
    KnownGenRel G Γ L (.Let [(g, .Fix f (Advanced.lambdaWrap params inner), er)] b)
      (.Let [(g, .Fix f (Advanced.lambdaWrap params inner'), er)] b') := by
  intro env t hG hd hfresh hk hs hn hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tB₁, tB₂, T₁, T₂, rfl, htr', hcT₁, hcT₂, hB₁, hB₂, hknot⟩ :=
    fix_setup_gen hfG hpsG hsG hne hcheck hinner hG hd hk hs hn hfr htr
  have hk' : KeysBound ((g, .Fix f (Advanced.lambdaWrap params inner')) :: Γ) (g :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons g entry hmem
  have hs' : FactsScoped ((g, .Fix f (Advanced.lambdaWrap params inner')) :: Γ) (g :: env) :=
    hs.push (by simp [htr'])
  obtain ⟨tb', htb', hrb⟩ := hbody (g :: env) tb (allG_cons hgG hG) (hd.cons hx) hfb hk' hs' (hn.cons g) htb
  refine ⟨.Apply (.Lam 0 tb') (fixLamWrapUplc tB₂),
    by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  let Ls : List Nat := B.filterMap fun y => (envLookupT (g :: env) y).map (· + 1)
  have hctx : KnownLists.CheckCtx g [] B (g :: env) 1 [] Ls := by
    refine ⟨by rw [MIR.envLookupT_cons_of_beq (varId_beq_self g)], by omega,
      fun x hx => (by cases hx), fun y hy => ?_⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (knownListResultCore_var_bound (hB y hy) hk hn)
    obtain ⟨y', hy', hyy'⟩ := List.contains_iff_exists_mem_beq.mp hy
    refine ⟨j + 1, KnownLists.lookup_shift hx hj, List.mem_filterMap.mpr ⟨y', hy', ?_⟩⟩
    rw [← envLookupT_congr hyy', KnownLists.lookup_shift hx hj]; rfl
  have hcalls := KnownLists.lower_calls b hctx (fun σ hσ => by cases hσ) hfb hcheckBody htb
  have hm : 0 < params.length := by
    cases params with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  intro ρ π henv hlen hπ hF
  have hK := hknot ρ henv hlen hF
  have htB₁ : closedAt (env.length + 3) tB₁ = true := KnownLists.tB_closed₁ hcT₁ hB₁ hm
  have htB₂ : closedAt (env.length + 3) tB₂ = true := KnownLists.tB_closed₂ hcT₂ hB₂ hm
  have hw₁ := KnownLists.fixVal_wf henv hlen htB₁
  have hw₂ := KnownLists.fixVal_wf henv hlen htB₂
  have henv₁ := envWellFormed_extend env.length henv hlen hw₁
  have henv₂ := envWellFormed_extend env.length henv hlen hw₂
  have hlen' : ∀ w : CekValue, env.length + 1 ≤ (ρ.extend w).length := by
    intro w; simp [CekEnv.extend, CekEnv.length]; omega
  have hctb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at hctb hrb
  refine obsRefines_of_steps 20 20 ?_
  rw [KnownLists.letFix_steps, KnownLists.letFix_steps]
  apply obsRefines_of_forall_k
  intro k
  have henvOK : KnownLists.EnvOK anyList P params.length k (env.length + 1) 1 [] Ls
      (ρ.extend (KnownLists.fixVal tB₁ ρ)) (ρ.extend (KnownLists.fixVal tB₂ ρ)) := by
    refine ⟨fun n hn hnd h1 _ => ?_, fun i hi => ?_, ?_⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [KnownLists.lookup_extend_succ _ _ _ (by omega),
        KnownLists.lookup_extend_succ _ _ _ (by omega)]
      obtain ⟨v, hv, hwf⟩ := envWellFormed_lookup env.length henv (n := n') (by omega) (by omega)
      exact ⟨v, v, hv, hv, valueRel_refl k v hwf⟩
    · obtain ⟨y, hy, hyi⟩ := List.mem_filterMap.mp hi
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hyi
      have hyc : B.contains y = true := List.contains_iff_exists_mem_beq.mpr ⟨y, hy, varId_beq_self y⟩
      obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp (knownListResultCore_var_bound (hB y hyc) hk hn)
      rw [KnownLists.lookup_shift hx hj'] at hj; cases hj
      obtain ⟨l, hl, hlv⟩ := knownListResultCore_var_sound (hB y hyc) hF hd hj' henv
      refine ⟨l, ?_, ?_, hlv⟩
      · rw [KnownLists.lookup_extend_succ _ _ _ (by omega)]; exact hl
      · rw [KnownLists.lookup_extend_succ _ _ _ (by omega)]; exact hl
    · refine ⟨KnownLists.fixVal tB₁ ρ, KnownLists.fixVal tB₂ ρ, rfl, rfl, ?_, hw₁, hw₂⟩
      exact KnownLists.partial_PR henv hlen hcT₁ hcT₂ hB₁ hB₂ hm k (fun j _ => hK j) params.length hm
        (Nat.le_refl _) k (Nat.le_refl _) [] [] (by simp) trivial (by simp) (by simp) (by simp) _ _
        (KnownLists.fixVal_applies tB₁ T₁ hB₁) (KnownLists.fixVal_applies tB₂ T₂ hB₂)
  have hst₁ : TermObsRefinesWF.wfGuard.St (.compute π (ρ.extend (KnownLists.fixVal tB₁ ρ)) tb) :=
    .compute hπ henv₁ (hlen' _) hctb
  have hst₂ : TermObsRefinesWF.wfGuard.St (.compute π (ρ.extend (KnownLists.fixVal tB₂ ρ)) tb) :=
    .compute hπ henv₂ (hlen' _) hctb
  have hfr' : freshIn env (.Fix f (Advanced.lambdaWrap params inner')) = true := by
    simp only [freshIn, Bool.and_eq_true] at hfr ⊢
    exact ⟨hfr.1, freshIn_lambdaWrap_of params hpsG (allG_cons hfG hG) hfr_inner' hfr.2⟩
  have hFb : KnownGenFacts ((g, .Fix f (Advanced.lambdaWrap params inner')) :: Γ) L (g :: env)
      (ρ.extend (KnownLists.fixVal tB₂ ρ)) :=
    ⟨FactsHold.push hF.1 ⟨⟨_, htr', KnownLists.fix_halts tB₂ ρ⟩, hfr'⟩, hF.2.extend _ hn hx⟩
  exact InlineSoundness.SubstRefinesExt.obsRefinesK_compose_obsRefines_right
    (KnownLists.calls_eval hcalls hctb henvOK k (Nat.le_refl _) π π
      (stackRel_refl k hπ) hst₁ hst₂)
    (hrb _ π henv₂ (hlen' _) hπ hFb)


theorem listResultWalk_fresh (base : Nat) (e : Expr) (Γ : List (VarId × Expr)) (L : List VarId)
    (env : List VarId) (hG : ∀ y ∈ env, GenSafe base y) (hmax : maxUidExpr e < base)
    (hf : freshIn env e = true) : freshIn env (listResultWalk base Γ L e) = true := by
  match e with
  | .Let [] body =>
    rw [listResultWalk]
    simp only [maxUidExpr, maxUidExprBinds] at hmax
    rw [freshIn_let_nil] at hf
    exact listResultWalk_fresh base body Γ L env hG (by omega) hf
  | .Let ((x, r, er) :: rest) body =>
    by_cases hr : ∃ recursive parameter fixBody, r = .Fix recursive (.Lam parameter fixBody)
    · obtain ⟨recursive, parameter, fixBody, rfl⟩ := hr
      rw [listResultWalk]; dsimp only
      simp only [maxUidExpr, maxUidExprBinds] at hmax
      rw [freshIn_let_cons, freshIn_let_single] at hf
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨hfr, hx⟩, hfb⟩ := hf
      have hc := maxUidExpr_lambdaChain fixBody
      have hsz := exprSize_lambdaChain fixBody
      split
      · rw [freshIn_let_single]
        simp only [Bool.and_eq_true]
        refine ⟨⟨listResultWalk_fresh base _ Γ L env hG (by simp only [maxUidExpr]; omega) hfr, hx⟩,
          listResultWalk_fresh base (.Let rest body) _ L (x :: env)
            (allG_cons (.inl (by omega)) hG) (by simp only [maxUidExpr]; omega) hfb⟩
      · have hfr' : freshIn env (.Fix recursive (.Lam parameter fixBody)) = true := hfr
        have hwrap : Expr.Fix recursive (.Lam parameter fixBody) =
            .Fix recursive (lambdaWrap (parameter :: (lambdaChain fixBody).1) (lambdaChain fixBody).2) := by
          rw [lambdaWrap, KnownLists.lambdaChain_wrap]
        rw [hwrap] at hfr'
        simp only [freshIn, Bool.and_eq_true] at hfr'
        let positions := letResultFixPositions Γ L x recursive (parameter :: (lambdaChain fixBody).1)
          (lambdaChain fixBody).2 (.Let rest body)
        have hfw : freshIn env (.Fix recursive (lambdaWrap (parameter :: (lambdaChain fixBody).1)
            (listResultWalk base Γ (listedParameters (parameter :: (lambdaChain fixBody).1) positions ++ L)
              (lambdaChain fixBody).2))) = true := by
          simp only [freshIn, Bool.and_eq_true]
          refine ⟨hfr'.1, freshIn_lambdaWrap_of (parameter :: (lambdaChain fixBody).1) ?_
            (allG_cons (.inl (by omega)) hG) ?_ hfr'.2⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact .inl (by omega)
            · exact .inl (by have := hc.1 p hp; omega)
          · intro env' hG' hf'
            exact listResultWalk_fresh base (lambdaChain fixBody).2 Γ _ env' hG' (by omega) hf'
        rw [freshIn_let_single]
        simp only [Bool.and_eq_true]
        refine ⟨⟨hfw, hx⟩, listResultWalk_fresh base (.Let rest body) _ L (x :: env)
          (allG_cons (.inl (by omega)) hG) (by simp only [maxUidExpr]; omega) hfb⟩
    · rw [listResultWalk]
      all_goals first
        | exact fun a b c h => hr ⟨a, b, c, h⟩
        | (simp only [maxUidExpr, maxUidExprBinds] at hmax
           rw [freshIn_let_cons, freshIn_let_single] at hf
           simp only [Bool.and_eq_true] at hf
           rw [freshIn_let_single]; simp only [Bool.and_eq_true]
           refine ⟨⟨listResultWalk_fresh base _ Γ L env hG (by omega) hf.1.1, hf.1.2⟩,
             listResultWalk_fresh base (.Let rest body) _ L (x :: env)
               (allG_cons (.inl (by omega)) hG) (by simp only [maxUidExpr]; omega) hf.2⟩)
  | .Lam x b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, listResultWalk_fresh base b Γ L (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .Fix x b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, listResultWalk_fresh base b Γ L (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .App f a =>
    rw [listResultWalk]
    split
    · rename_i recursive parameter body arguments hfix
      dsimp only
      have hm := fixApplication_maxUid hfix
      have hc := maxUidExpr_lambdaChain body
      have hsz := fixApplication_size (.App f a) [] hfix
      have hsz_in := fixApplication_inner_size hfix
      have heq : Expr.App f a = applyAll (.Fix recursive
          (lambdaWrap (parameter :: (lambdaChain body).1) (lambdaChain body).2)) arguments := by
        have := KnownLists.fixApplication_eq _ [] hfix
        simp only [applyAll] at this
        rw [this, lambdaWrap, KnownLists.lambdaChain_wrap]
      rw [heq, KnownLists.freshIn_applyAll, Bool.and_eq_true] at hf
      obtain ⟨hfF, hfargs⟩ := hf
      rw [KnownLists.freshIn_applyAll, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [freshIn, Bool.and_eq_true] at hfF ⊢
        refine ⟨hfF.1, freshIn_lambdaWrap_of (parameter :: (lambdaChain body).1) ?_
          (allG_cons (.inl (by omega)) hG) ?_ hfF.2⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact .inl (by omega)
          · exact .inl (by have := hc.1 p hp; omega)
        · intro env' hG' hf'
          exact listResultWalk_fresh base (lambdaChain body).2 Γ _ env' hG' (by omega) hf'
      · rw [freshInList_iff] at hfargs ⊢
        intro x hx
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
        obtain ⟨arg, harg, rfl⟩ := hx
        have hmu := hm.2.2.2 arg harg
        have hsz_arg := hsz.2.2 arg harg
        exact listResultWalk_fresh base arg Γ L env hG (by omega) (hfargs arg harg)
    · simp only [maxUidExpr] at hmax
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨listResultWalk_fresh base f Γ L env hG (by omega) hf.1,
        listResultWalk_fresh base a Γ L env hG (by omega) hf.2⟩
  | .Force b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact listResultWalk_fresh base b Γ L env hG (by omega) hf
  | .Delay b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact listResultWalk_fresh base b Γ L env hG (by omega) hf
  | .Constr tag fields =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    have hsz := exprSize_lt_of_mem hc
    exact listResultWalk_fresh base c Γ L env hG (by omega) (hf c hc)
  | .Case scrutinee alternatives =>
    by_cases hA : ∃ sel l ne em, scrutinee = .App sel (.Var l) ∧ alternatives = [ne, em]
    · obtain ⟨sel, l, ne, em, rfl, rfl⟩ := hA
      rw [listResultWalk]
      simp only [maxUidExpr, maxUidExprList] at hmax
      simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true] at hf
      obtain ⟨hfs, hfne, hfem⟩ := hf
      have hem' := listResultWalk_fresh base em Γ L env hG (by omega) hfem
      split
      · rename_i hcond
        dsimp only
        have fallback_fresh : ∀ ne' : Expr, freshIn env ne' = true →
            freshIn env (.Case (.Var l)
              [.Lam { uid := max base (max (maxUidExpr ne') (max (maxUidExpr (listResultWalk base Γ L em)) l.uid) + 1),
                      origin := .gen, hint := "head" }
                (.Lam { uid := max base (max (maxUidExpr ne') (max (maxUidExpr (listResultWalk base Γ L em)) l.uid) + 1) + 1,
                        origin := .gen, hint := "tail" }
                  (replaceListProjections l
                    { uid := max base (max (maxUidExpr ne') (max (maxUidExpr (listResultWalk base Γ L em)) l.uid) + 1),
                      origin := .gen, hint := "head" }
                    { uid := max base (max (maxUidExpr ne') (max (maxUidExpr (listResultWalk base Γ L em)) l.uid) + 1) + 1,
                      origin := .gen, hint := "tail" } ne')),
               listResultWalk base Γ L em]) = true := by
          intro ne' hfne'
          let nuid := max base (max (maxUidExpr ne') (max (maxUidExpr (listResultWalk base Γ L em)) l.uid) + 1)
          let hb : VarId := { uid := nuid, origin := .gen, hint := "head" }
          let tb : VarId := { uid := nuid + 1, origin := .gen, hint := "tail" }
          have hhenv := lookup_none_of_not_G hG (not_genSafe (x := hb) (Nat.le_max_left _ _) rfl)
          have htenv := lookup_none_of_not_G hG (not_genSafe (x := tb) (by simp only [tb, nuid]; omega) rfl)
          simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
          refine ⟨trivial, ⟨by simpa [hb] using hhenv, by
            change (envLookupT (hb :: env) tb).isNone = true
            rw [envLookupT_cons_neq hb tb env (beq_false_of_uid_lt (by simp [hb, tb]))]
            simpa [tb] using htenv, ?_⟩, hem'⟩
          rw [freshIn_replaceListProjections]
          exact freshIn_cons_of_big (freshIn_cons_of_big hfne' (by dsimp only [hb, nuid]; omega))
            (by dsimp only [tb, nuid]; omega)
        split
        · rename_i inner h2 t2 body2 rest _
          split
          · simp only [maxUidExpr, maxUidExprList, freshIn, freshInList, Bool.and_eq_true] at hmax hfne
            obtain ⟨_, ⟨hh2, ht2, hfb2⟩, _⟩ := hfne
            have hb2' := listResultWalk_fresh base body2 Γ (t2 :: L) (t2 :: h2 :: env)
              (allG_cons (.inl (by omega)) (allG_cons (.inl (by omega)) hG)) (by omega) hfb2
            simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
            exact ⟨trivial, ⟨hh2, ht2, hb2'⟩, hem'⟩
          · exact fallback_fresh _ (listResultWalk_fresh base _ Γ L env hG (by omega) hfne)
        · exact fallback_fresh _ (listResultWalk_fresh base _ Γ L env hG (by omega) hfne)
      · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
        exact ⟨listResultWalk_fresh base (.App sel (.Var l)) Γ L env hG (by simp only [maxUidExpr]; omega)
            (by simp [freshIn, hfs]),
          listResultWalk_fresh base ne Γ L env hG (by omega) hfne, hem'⟩
    · unfold listResultWalk; dsimp only
      split
      · exfalso; exact hA ⟨_, _, _, _, rfl, rfl⟩
      · rename_i hd tl b rest _
        simp only [maxUidExpr, maxUidExprList, freshIn, freshInList, Bool.and_eq_true] at hmax hf
        obtain ⟨hfs, ⟨hhd, htl, hfb⟩, hfrest⟩ := hf
        split
        · simp only [freshIn, freshInList, Bool.and_eq_true]
          refine ⟨listResultWalk_fresh base scrutinee Γ L env hG (by omega) hfs,
            ⟨hhd, htl, listResultWalk_fresh base b Γ (tl :: L) (tl :: hd :: env)
              (allG_cons (.inl (by omega)) (allG_cons (.inl (by omega)) hG)) (by omega) hfb⟩, ?_⟩
          rw [freshInList_iff] at hfrest ⊢
          intro x hx
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
          obtain ⟨c, hc, rfl⟩ := hx
          have := maxUidExpr_le_maxUidExprList_of_mem hc
          have hsz := exprSize_lt_of_mem hc
          exact listResultWalk_fresh base c Γ L env hG (by omega) (hfrest c hc)
        · simp only [freshIn, Bool.and_eq_true]
          refine ⟨listResultWalk_fresh base scrutinee Γ L env hG (by omega) hfs, ?_⟩
          rw [freshInList_iff]
          intro x hx
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at hx
          rcases hx with ⟨c, rfl | hc, rfl⟩
          · rw [listResultWalk, listResultWalk]
            simp only [freshIn, Bool.and_eq_true]
            exact ⟨hhd, htl, listResultWalk_fresh base b Γ L (tl :: hd :: env)
              (allG_cons (.inl (by omega)) (allG_cons (.inl (by omega)) hG)) (by omega) hfb⟩
          · have := maxUidExpr_le_maxUidExprList_of_mem hc
            have hsz := exprSize_lt_of_mem hc
            rw [freshInList_iff] at hfrest
            exact listResultWalk_fresh base c Γ L env hG (by omega) (hfrest c hc)
      · simp only [maxUidExpr] at hmax
        simp only [freshIn, Bool.and_eq_true] at hf ⊢
        refine ⟨listResultWalk_fresh base scrutinee Γ L env hG (by omega) hf.1, ?_⟩
        have hf2 := hf.2
        rw [freshInList_iff] at hf2 ⊢
        intro x hx
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        have := maxUidExpr_le_maxUidExprList_of_mem hc
        have hsz := exprSize_lt_of_mem hc
        exact listResultWalk_fresh base c Γ L env hG (by omega) (hf2 c hc)
  | .Var _ | .Lit _ | .Builtin _ | .Error => rw [listResultWalk]; exact hf
termination_by exprSize e
decreasing_by
  all_goals first
    | (have := fixApplication_inner_size (by assumption); simp only [exprSize] at *; omega)
    | (have bound := fixApplication_size _ _ (by assumption)
       have := bound.2.2 _ (by assumption)
       simp only [exprSize, exprSizeList] at *; omega)
    | (subst_vars; have := exprSize_lambdaChain fixBody; simp only [exprSize, exprSizeBinds] at *; omega)
    | (subst_vars; simp only [exprSize, exprSizeBinds]; omega)
    | (subst_vars; simp only [exprSize, exprSizeList] at *; omega)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | omega

theorem listResultWalk_rel (base : Nat) (e : Expr) (Γ : List (VarId × Expr)) (L : List VarId)
    (hmax : maxUidExpr e < base) :
    KnownGenRel (GenSafe base) Γ L e (listResultWalk base Γ L e) := by
  match e with
  | .Let [] body =>
    rw [listResultWalk]
    simp only [maxUidExpr, maxUidExprBinds] at hmax
    exact (listResultWalk_rel base body Γ L (by omega)).congr_left
      (fun env => lowerTotalExpr_let_nil env body) (fun avoid => freshIn_let_nil avoid body)
  | .Let ((x, r, er) :: rest) body =>
    by_cases hr : ∃ recursive parameter fixBody, r = .Fix recursive (.Lam parameter fixBody)
    · obtain ⟨recursive, parameter, fixBody, rfl⟩ := hr
      rw [listResultWalk]; dsimp only
      simp only [maxUidExpr, maxUidExprBinds] at hmax
      have hc := maxUidExpr_lambdaChain fixBody
      have hsz := exprSize_lambdaChain fixBody
      split
      · exact (KnownGenRel.let_single _ (.inr rfl) (.inl (by omega))
          (fun env hG hf => listResultWalk_fresh base _ Γ L env hG (by simp only [maxUidExpr]; omega) hf)
          (listResultWalk_rel base _ Γ L (by simp only [maxUidExpr]; omega))
          (listResultWalk_rel base (.Let rest body) _ L (by simp only [maxUidExpr]; omega))).congr_left
          (fun env => lowerTotalExpr_let_cons env _ _ _)
          (fun avoid => freshIn_let_cons avoid _ _ _)
      · rename_i hne
        have hP : letResultFixPositions Γ L x recursive (parameter :: (lambdaChain fixBody).1)
            (lambdaChain fixBody).2 (.Let rest body) ≠ [] := by
          intro h; rw [h] at hne; exact hne rfl
        obtain ⟨hcheck, hcheckBody⟩ := letResultFixPositions_spec hP
        have hwrap : Expr.Fix recursive (.Lam parameter fixBody) = .Fix recursive
            (lambdaWrap (parameter :: (lambdaChain fixBody).1) (lambdaChain fixBody).2) := by
          rw [lambdaWrap, KnownLists.lambdaChain_wrap]
        have hrel := (KnownGenRel.letFix (.inl (by omega)) (.inl (by omega))
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact .inl (by omega)
            · exact .inl (by have := hc.1 p hp; omega))
          (fun y hy => .inr (by rw [hy]; simp))
          (by simp) hcheck (listResultWalk_rel base (lambdaChain fixBody).2 Γ _ (by omega))
          hcheckBody (fun y hy => environmentResultLists_known hy)
          (fun env' hG' hf' => listResultWalk_fresh base (lambdaChain fixBody).2 Γ _ env' hG' (by omega) hf')
          (listResultWalk_rel base (.Let rest body) _ L (by simp only [maxUidExpr]; omega))).congr_left
          (fun env => by rw [← hwrap, lowerTotalExpr_let_cons env (x, _, er) rest body])
          (fun avoid => by rw [← hwrap, freshIn_let_cons avoid (x, _, er) rest body])
        exact hrel
    · rw [listResultWalk]
      all_goals first
        | exact fun a b c h => hr ⟨a, b, c, h⟩
        | (simp only [maxUidExpr, maxUidExprBinds] at hmax
           exact (KnownGenRel.let_single (listResultWalk base Γ L _) (.inr rfl) (.inl (by omega))
             (fun env hG hf => listResultWalk_fresh base _ Γ L env hG (by omega) hf)
             (listResultWalk_rel base _ Γ L (by omega))
             (listResultWalk_rel base (.Let rest body) _ L (by simp only [maxUidExpr]; omega))).congr_left
             (fun env => lowerTotalExpr_let_cons env _ _ _)
             (fun avoid => freshIn_let_cons avoid _ _ _))
  | .Lam x b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    exact (listResultWalk_rel base b Γ L (by omega)).lam (.inl (by omega))
  | .Fix f b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [listResultWalk]
      simp only [maxUidExpr] at hmax
      exact (listResultWalk_rel base inner Γ L (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
    | _ =>
      intro env t _ _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [listResultWalk]
    split
    · rename_i recursive parameter body arguments hfix
      dsimp only
      have hm := fixApplication_maxUid hfix
      have hc := maxUidExpr_lambdaChain body
      have hsz := fixApplication_size (.App f a) [] hfix
      have hsz_in := fixApplication_inner_size hfix
      have heq : Expr.App f a = applyAll (.Fix recursive
          (lambdaWrap (parameter :: (lambdaChain body).1) (lambdaChain body).2)) arguments := by
        have := KnownLists.fixApplication_eq _ [] hfix
        simp only [applyAll] at this
        rw [this, lambdaWrap, KnownLists.lambdaChain_wrap]
      rw [heq]
      have hargs : ListRel (KnownGenRel (GenSafe base) Γ L) arguments
          (arguments.attach.map fun ⟨arg, _⟩ => listResultWalk base Γ L arg) :=
        listRel_knownGen_attach_map arguments (listResultWalk base Γ L) fun arg harg => by
          have hmu := hm.2.2.2 arg harg
          have hsz_arg := hsz.2.2 arg harg
          exact listResultWalk_rel base arg Γ L (by omega)
      have hpsG : ∀ p ∈ parameter :: (lambdaChain body).1, GenSafe base p := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl (by omega)
        · exact .inl (by have := hc.1 p hp; omega)
      by_cases hP : listResultPositions Γ L recursive (parameter :: (lambdaChain body).1) arguments
          (lambdaChain body).2 = []
      · rw [hP, KnownLists.listedParameters_nil, List.nil_append]
        refine KnownGenRel.applyAll ?_ hargs
        simp only [lambdaWrap]
        exact (KnownGenRel.lambdaWrap (lambdaChain body).1
          (fun p hp => .inl (by have := hc.1 p hp; omega))
          (listResultWalk_rel base (lambdaChain body).2 Γ L (by omega))).fix_lam
          (.inl (by omega)) (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
      · obtain ⟨hlen, hpos, hcheck⟩ := listResultPositions_spec hP
        exact KnownGenRel.fixApp (.inl (by omega)) hpsG (fun y hy => .inr (by rw [hy]; simp))
          (by simp) hlen hargs hpos hcheck
          (listResultWalk_rel base (lambdaChain body).2 Γ _ (by omega))
    · simp only [maxUidExpr] at hmax
      exact (listResultWalk_rel base f Γ L (by omega)).app (listResultWalk_rel base a Γ L (by omega))
  | .Force b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    exact (listResultWalk_rel base b Γ L (by omega)).force
  | .Delay b =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    exact (listResultWalk_rel base b Γ L (by omega)).delay
  | .Constr tag fields =>
    rw [listResultWalk]
    simp only [maxUidExpr] at hmax
    exact KnownGenRel.constr (listRel_knownGen_attach_map fields _ fun c hc => by
      have := maxUidExpr_le_maxUidExprList_of_mem hc
      have hsz := exprSize_lt_of_mem hc
      exact listResultWalk_rel base c Γ L (by omega))
  | .Case scrutinee alternatives =>
    by_cases hA : ∃ sel l ne em, scrutinee = .App sel (.Var l) ∧ alternatives = [ne, em]
    · obtain ⟨sel, l, ne, em, rfl, rfl⟩ := hA
      rw [listResultWalk]; dsimp only
      simp only [maxUidExpr, maxUidExprList] at hmax
      have hmax_ne : maxUidExpr ne < base := by omega
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have hnull := beq_force_nullList hcond.1
        have hem := listResultWalk_rel base em Γ L (by omega)
        split
        · rename_i inner h2 t2 body2 rest _
          split
          · rename_i hinner
            simp only [Bool.and_eq_true] at hinner
            simp only [maxUidExpr, maxUidExprList] at hmax hmax_ne
            have hb2 := listResultWalk_rel base body2 Γ (t2 :: L) (by omega)
            exact KnownGenRel.nullFuse_direct hnull hcond.2 hinner.1 (by simpa using hinner.2)
              (.inl (by omega)) (.inl (by omega)) hb2 hem
          · have hne := listResultWalk_rel base (.Case (.Var inner) (.Lam h2 (.Lam t2 body2) :: rest)) Γ L hmax_ne
            refine KnownGenRel.nullFuse_fallback hnull hcond.2 hne hem
              (not_genSafe (Nat.le_max_left _ _) rfl)
              (not_genSafe (by simp; omega) rfl)
              (beq_false_of_uid_lt (by simp))
              ⟨by simp; omega, by simp; omega⟩
              (fun env hG hf => listResultWalk_fresh base _ Γ L env hG hmax_ne hf)
        · have hne := listResultWalk_rel base _ Γ L hmax_ne
          refine KnownGenRel.nullFuse_fallback hnull hcond.2 hne hem
            (not_genSafe (Nat.le_max_left _ _) rfl)
            (not_genSafe (by simp; omega) rfl)
            (beq_false_of_uid_lt (by simp))
            ⟨by simp; omega, by simp; omega⟩
            (fun env hG hf => listResultWalk_fresh base _ Γ L env hG hmax_ne hf)
      · have ihs := listResultWalk_rel base (.App sel (.Var l)) Γ L (by simp only [maxUidExpr]; omega)
        have ihne := listResultWalk_rel base ne Γ L (by omega)
        have ihem := listResultWalk_rel base em Γ L (by omega)
        exact KnownGenRel.case ihs ⟨ihne, ihem, trivial⟩
    · unfold listResultWalk; dsimp only
      split
      · exfalso; exact hA ⟨_, _, _, _, rfl, rfl⟩
      · rename_i hd tl b rest _
        simp only [maxUidExpr, maxUidExprList] at hmax
        have ihs := listResultWalk_rel base scrutinee Γ L (by omega)
        split
        · rename_i hknow
          simp only [Bool.or_eq_true] at hknow
          have ihrest : ListRel (KnownGenRel (GenSafe base) Γ L) rest
              (rest.attach.map fun ⟨a, _⟩ => listResultWalk base Γ L a) :=
            listRel_knownGen_attach_map rest _ fun a ha => by
              have := maxUidExpr_le_maxUidExprList_of_mem ha
              have hsz := exprSize_lt_of_mem ha
              exact listResultWalk_rel base a Γ L (by omega)
          exact KnownGenRel.pairOrListCase (.inl (by omega)) (.inl (by omega)) ihs hknow
            (listResultWalk_rel base b Γ (tl :: L) (by omega)) ihrest
        · exact KnownGenRel.case ihs
            (listRel_knownGen_attach_map _ _ fun a ha => by
              have := maxUidExpr_le_maxUidExprList_of_mem (es := .Lam hd (.Lam tl b) :: rest) ha
              have hsz := exprSize_lt_of_mem ha
              simp only [maxUidExprList, maxUidExpr] at this
              exact listResultWalk_rel base a Γ L (by omega))
      · simp only [maxUidExpr] at hmax
        exact KnownGenRel.case (listResultWalk_rel base scrutinee Γ L (by omega))
          (listRel_knownGen_attach_map _ _ fun a ha => by
            have := maxUidExpr_le_maxUidExprList_of_mem ha
            have hsz := exprSize_lt_of_mem ha
            exact listResultWalk_rel base a Γ L (by omega))
  | .Var _ | .Lit _ | .Builtin _ | .Error => rw [listResultWalk]; exact KnownGenRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (have := fixApplication_inner_size (by assumption); simp only [exprSize] at *; omega)
    | (have bound := fixApplication_size _ _ (by assumption)
       have := bound.2.2 _ (by assumption)
       simp only [exprSize, exprSizeList] at *; omega)
    | (subst_vars; have := exprSize_lambdaChain fixBody; simp only [exprSize, exprSizeBinds] at *; omega)
    | (subst_vars; simp only [exprSize, exprSizeBinds]; omega)
    | (subst_vars; simp only [exprSize, exprSizeList] at *; omega)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | omega

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- Fusing `nullList` discriminators of expressions returning builtin lists
    refines its input. -/
theorem fuseListResultCases_refines (e : Expr) :
    MIRCtxRefines e (fuseListResultCases e) := by
  unfold fuseListResultCases
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (listResultWalk_rel _ _ [] [] (by omega)).to_factRel_nil
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
