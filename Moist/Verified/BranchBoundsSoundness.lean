import Lean
import Moist.MIR.Optimize.Advanced.BranchBounds
import Moist.Verified.IntegerMulDivSoundness
import Moist.Verified.ArrayAlgebraSoundness
import Moist.Verified.DataIdentitySoundness
import Moist.Verified.ConstrPairReuseSoundness

section
variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Branch Bounds & Constant Fact Propagation (`simplifyBranchBounds`)

Proves `Moist.Verified.BranchBounds.simplifyBranchBounds_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyBranchBounds e)`
for every semantics variant (`C` and `E`), with zero `sorry` and zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts.BranchBounds

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.BranchBounds
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString boundedString knownData)
open Moist.MIR.Advanced.DataIdentity (knownString)
open Moist.MIR.Advanced.ArrayAlgebra (knownBoundedArray maxArrayBound)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (BoundedByteStringValue BoundedStringValue DataValue
   boundedByteString_sound boundedString_sound knownData_sound
   cByteStringOk_of_size_le ret_builtin_final ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.IntegerMulDiv
  (BoundedIntVal boundedIntVal_of_natAbs_lt boundedIntVal_of_cByteStringOk
   cByteStringOk_E_size_le indexByteString_bounded countSetBits_bounded findFirstSetBit_bounded)
open Moist.Verified.ShapeFacts.ArrayAlgebra
  (BoundedArrayValue knownBoundedArray_sound eval_lengthOfArray)
open Moist.Verified.ShapeFacts.DataIdentity
  (StringValue knownString_sound)
open Moist.Verified.ConstrPairReuse
  (varId_beq_false_symm envLookupT_extend_neq isNone_of_cons_isNone
   KeysBound.cons_env dropEnvFact_bound)

/-! ## Basic Helpers & Equality Lemmas -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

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
theorem byteArray_beq_iff_eq (a b : ByteArray) : (a == b) = true ↔ a = b := by
  change a.data.isEqv b.data (fun x y => decide (x = y)) = true ↔ a = b
  rw [Array.isEqv_iff_rel]
  constructor
  · intro ⟨hlen, hrel⟩
    exact ByteArray.ext (Array.ext hlen (fun i hi₁ _ => by
      simpa [decide_eq_true_eq] using hrel i hi₁))
  · intro heq; subst heq; exact ⟨rfl, fun i _ => by simp⟩

omit sv in
mutual
  theorem eqData_iff_eq : ∀ (a b : Moist.Plutus.Data), Moist.Plutus.eqData a b = true ↔ a = b
    | .Constr i1 l1, .Constr i2 l2 => by
      simp only [Moist.Plutus.eqData, Bool.and_eq_true, beq_iff_eq, eqDataList_iff_eq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩
    | .Map m1, .Map m2 => by
      simp only [Moist.Plutus.eqData, eqDataMap_iff_eq]
      constructor
      · intro h; subst h; rfl
      · intro h; cases h; rfl
    | .List l1, .List l2 => by
      simp only [Moist.Plutus.eqData, eqDataList_iff_eq]
      constructor
      · intro h; subst h; rfl
      · intro h; cases h; rfl
    | .I i1, .I i2 => by
      simp only [Moist.Plutus.eqData, beq_iff_eq]
      constructor
      · intro h; subst h; rfl
      · intro h; cases h; rfl
    | .B b1, .B b2 => by
      simp only [Moist.Plutus.eqData, byteArray_beq_iff_eq]
      constructor
      · intro h; subst h; rfl
      · intro h; cases h; rfl
    | .Constr _ _, .Map _ | .Constr _ _, .List _ | .Constr _ _, .I _ | .Constr _ _, .B _
    | .Map _, .Constr _ _ | .Map _, .List _ | .Map _, .I _ | .Map _, .B _
    | .List _, .Constr _ _ | .List _, .Map _ | .List _, .I _ | .List _, .B _
    | .I _, .Constr _ _ | .I _, .Map _ | .I _, .List _ | .I _, .B _
    | .B _, .Constr _ _ | .B _, .Map _ | .B _, .List _ | .B _, .I _ => by
      simp [Moist.Plutus.eqData]

  theorem eqDataList_iff_eq : ∀ (l1 l2 : List Moist.Plutus.Data),
      Moist.Plutus.eqDataList l1 l2 = true ↔ l1 = l2
    | [], [] => by simp [Moist.Plutus.eqDataList]
    | x :: xs, y :: ys => by
      simp only [Moist.Plutus.eqDataList, Bool.and_eq_true, eqData_iff_eq, eqDataList_iff_eq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩
    | [], _ :: _ | _ :: _, [] => by simp [Moist.Plutus.eqDataList]

  theorem eqDataMap_iff_eq : ∀ (m1 m2 : List (Moist.Plutus.Data × Moist.Plutus.Data)),
      Moist.Plutus.eqDataMap m1 m2 = true ↔ m1 = m2
    | [], [] => by simp [Moist.Plutus.eqDataMap]
    | (x1, y1) :: xs, (x2, y2) :: ys => by
      simp only [Moist.Plutus.eqDataMap, Bool.and_eq_true, eqData_iff_eq, eqDataMap_iff_eq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
      · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl⟩
    | [], _ :: _ | _ :: _, [] => by simp [Moist.Plutus.eqDataMap]
end

omit sv in
theorem data_beq_iff_eq (a b : Moist.Plutus.Data) : (a == b) = true ↔ a = b :=
  eqData_iff_eq a b

/-! ## `IntBounds` Semantics and Implication Lemmas -/

omit sv in
def _root_.Moist.MIR.Advanced.BranchBounds.IntBounds.satisfies (b : IntBounds) (n : Int) : Prop :=
  (∀ l, b.lo = some l → l ≤ n) ∧
  (∀ h, b.hi = some h → n ≤ h) ∧
  (∀ k ∈ b.neq, n ≠ k)

omit sv in
theorem IntBounds.satisfies_top (n : Int) : ({} : IntBounds).satisfies n := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ hk; cases hk

omit sv in
theorem IntBounds.satisfies_exact {k n : Int} (h : n = k) : (IntBounds.exact k).satisfies n := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ hl; cases hl; omega
  · intro _ hh; cases hh; omega
  · intro _ hmem; cases hmem

omit sv in
theorem IntBounds.satisfies_ge {k n : Int} (h : k ≤ n) : (IntBounds.ge k).satisfies n := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ hl; cases hl; exact h
  · intro _ hh; cases hh
  · intro _ hmem; cases hmem

omit sv in
theorem IntBounds.satisfies_le {k n : Int} (h : n ≤ k) : (IntBounds.le k).satisfies n := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ hl; cases hl
  · intro _ hh; cases hh; exact h
  · intro _ hmem; cases hmem

omit sv in
theorem IntBounds.satisfies_ne {k n : Int} (h : n ≠ k) : (IntBounds.ne k).satisfies n := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ hl; cases hl
  · intro _ hh; cases hh
  · intro m hm; simp [IntBounds.ne] at hm; subst hm; exact h

omit sv in
private theorem if_bool_sat {c : Bool} {a b : IntBounds} {n : Int}
    (ha : c = true → a.satisfies n) (hb : c = false → b.satisfies n) :
    (if c = true then a else b).satisfies n := by
  cases c <;> simp [ha, hb]

omit sv in
theorem tightenBounds_satisfies : ∀ (fuel : Nat) (b : IntBounds) (n : Int),
    b.satisfies n → (tightenBounds fuel b).satisfies n
  | 0, _, _, h => h
  | fuel + 1, b, n, h => by
    dsimp only [tightenBounds]
    refine if_bool_sat (fun _ => h) (fun _ => ?_)
    refine tightenBounds_satisfies fuel _ n ?_
    obtain ⟨hlo, hhi, hneq⟩ := h
    unfold IntBounds.satisfies
    refine ⟨?_, ?_, hneq⟩
    · intro l hl
      cases blo : b.lo with
      | none => simp [blo] at hl
      | some l0 =>
        simp only [blo] at hl
        split at hl
        · rename_i hcont
          cases hl
          have h1 := hlo l0 blo
          have hne := hneq l0 (List.mem_of_elem_eq_true hcont)
          omega
        · cases hl; exact hlo _ blo
    · intro hi hhi'
      cases bhi : b.hi with
      | none => simp [bhi] at hhi'
      | some h0 =>
        simp only [bhi] at hhi'
        split at hhi'
        · rename_i hcont
          cases hhi'
          have h1 := hhi h0 bhi
          have hne := hneq h0 (List.mem_of_elem_eq_true hcont)
          omega
        · cases hhi'; exact hhi _ bhi

omit sv in
theorem IntBounds.meet_satisfies {b1 b2 : IntBounds} {n : Int}
    (h1 : b1.satisfies n) (h2 : b2.satisfies n) : (b1.meet b2).satisfies n := by
  unfold IntBounds.meet
  apply tightenBounds_satisfies
  obtain ⟨hlo1, hhi1, hneq1⟩ := h1
  obtain ⟨hlo2, hhi2, hneq2⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    cases b1lo : b1.lo <;> cases b2lo : b2.lo <;> simp [maxLoOpt, b1lo, b2lo] at hl
    · subst hl; exact hlo2 _ b2lo
    · subst hl; exact hlo1 _ b1lo
    · subst hl; have := hlo1 _ b1lo; have := hlo2 _ b2lo; omega
  · intro h hh
    cases b1hi : b1.hi <;> cases b2hi : b2.hi <;> simp [minHiOpt, b1hi, b2hi] at hh
    · subst hh; exact hhi2 _ b2hi
    · subst hh; exact hhi1 _ b1hi
    · subst hh; have := hhi1 _ b1hi; have := hhi2 _ b2hi; omega
  · intro k hk
    simp only [List.mem_append, List.mem_filter] at hk
    rcases hk with hk | ⟨hk, _⟩
    · exact hneq1 k hk
    · exact hneq2 k hk

omit sv in
theorem IntBounds.join_satisfies_left {b1 b2 : IntBounds} {n : Int}
    (h1 : b1.satisfies n) : (b1.join b2).satisfies n := by
  obtain ⟨hlo1, hhi1, hneq1⟩ := h1
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    cases b1lo : b1.lo <;> cases b2lo : b2.lo <;> simp [IntBounds.join, joinLoOpt, b1lo, b2lo] at hl
    subst hl; have := hlo1 _ b1lo; omega
  · intro h hh
    cases b1hi : b1.hi <;> cases b2hi : b2.hi <;> simp [IntBounds.join, joinHiOpt, b1hi, b2hi] at hh
    subst hh; have := hhi1 _ b1hi; omega
  · intro k hk
    simp only [IntBounds.join, List.mem_filter] at hk
    exact hneq1 k hk.1

omit sv in
theorem IntBounds.join_satisfies_right {b1 b2 : IntBounds} {n : Int}
    (h2 : b2.satisfies n) : (b1.join b2).satisfies n := by
  obtain ⟨hlo2, hhi2, hneq2⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    cases b1lo : b1.lo <;> cases b2lo : b2.lo <;> simp [IntBounds.join, joinLoOpt, b1lo, b2lo] at hl
    subst hl; have := hlo2 _ b2lo; omega
  · intro h hh
    cases b1hi : b1.hi <;> cases b2hi : b2.hi <;> simp [IntBounds.join, joinHiOpt, b1hi, b2hi] at hh
    subst hh; have := hhi2 _ b2hi; omega
  · intro k hk
    simp only [IntBounds.join, List.mem_filter] at hk
    exact hneq2 k (List.mem_of_elem_eq_true hk.2)

omit sv in
theorem IntBounds.impliesEq_sound {b : IntBounds} {c n : Int} {res : Bool}
    (hb : b.satisfies n) (h : b.impliesEq c = some res) : (n == c) = res := by
  obtain ⟨hlo, hhi, hneq⟩ := hb
  unfold IntBounds.impliesEq at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    cases h
    have hl := hlo c hcond.1
    have hh := hhi c hcond.2
    have heq : n = c := by omega
    simp [heq]
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.or_eq_true] at hcond
      have hne : n ≠ c := by
        rcases hcond with (h1 | h2) | h3
        · cases blo : b.lo with
          | none => simp [blo] at h1
          | some l => simp [blo] at h1; have := hlo l blo; omega
        · cases bhi : b.hi with
          | none => simp [bhi] at h2
          | some hi => simp [bhi] at h2; have := hhi hi bhi; omega
        · exact hneq c (List.mem_of_elem_eq_true h3)
      simpa using hne
    · cases h

omit sv in
theorem IntBounds.impliesLtVarLit_sound {b : IntBounds} {c n : Int} {res : Bool}
    (hb : b.satisfies n) (h : b.impliesLtVarLit c = some res) : decide (n < c) = res := by
  obtain ⟨hlo, hhi, _⟩ := hb
  unfold IntBounds.impliesLtVarLit at h
  split at h
  · rename_i h1; cases h
    cases bhi : b.hi with
    | none => simp [bhi] at h1
    | some hi => simp [bhi] at h1; have := hhi hi bhi; simp [show n < c by omega]
  · split at h
    · rename_i h2; cases h
      cases blo : b.lo with
      | none => simp [blo] at h2
      | some l => simp [blo] at h2; have := hlo l blo; simp [show ¬(n < c) by omega]
    · cases h

omit sv in
theorem IntBounds.impliesLtLitVar_sound {b : IntBounds} {c n : Int} {res : Bool}
    (hb : b.satisfies n) (h : b.impliesLtLitVar c = some res) : decide (c < n) = res := by
  obtain ⟨hlo, hhi, _⟩ := hb
  unfold IntBounds.impliesLtLitVar at h
  split at h
  · rename_i h1; cases h
    cases blo : b.lo with
    | none => simp [blo] at h1
    | some l => simp [blo] at h1; have := hlo l blo; simp [show c < n by omega]
  · split at h
    · rename_i h2; cases h
      cases bhi : b.hi with
      | none => simp [bhi] at h2
      | some hi => simp [bhi] at h2; have := hhi hi bhi; simp [show ¬(c < n) by omega]
    · cases h

omit sv in
theorem IntBounds.impliesLeVarLit_sound {b : IntBounds} {c n : Int} {res : Bool}
    (hb : b.satisfies n) (h : b.impliesLeVarLit c = some res) : decide (n ≤ c) = res := by
  obtain ⟨hlo, hhi, _⟩ := hb
  unfold IntBounds.impliesLeVarLit at h
  split at h
  · rename_i h1; cases h
    cases bhi : b.hi with
    | none => simp [bhi] at h1
    | some hi => simp [bhi] at h1; have := hhi hi bhi; simp [show n ≤ c by omega]
  · split at h
    · rename_i h2; cases h
      cases blo : b.lo with
      | none => simp [blo] at h2
      | some l => simp [blo] at h2; have := hlo l blo; simp [show ¬(n ≤ c) by omega]
    · cases h

omit sv in
theorem IntBounds.impliesLeLitVar_sound {b : IntBounds} {c n : Int} {res : Bool}
    (hb : b.satisfies n) (h : b.impliesLeLitVar c = some res) : decide (c ≤ n) = res := by
  obtain ⟨hlo, hhi, _⟩ := hb
  unfold IntBounds.impliesLeLitVar at h
  split at h
  · rename_i h1; cases h
    cases blo : b.lo with
    | none => simp [blo] at h1
    | some l => simp [blo] at h1; have := hlo l blo; simp [show c ≤ n by omega]
  · split at h
    · rename_i h2; cases h
      cases bhi : b.hi with
      | none => simp [bhi] at h2
      | some hi => simp [bhi] at h2; have := hhi hi bhi; simp [show ¬(c ≤ n) by omega]
    · cases h

/-! ## Shape & Seeding Soundness -/

theorem sliceByteString_size_le (bs : ByteArray) (start len : Int) (c : Const)
    (h : evalBuiltinConst .SliceByteString [.ByteString bs, .Integer len, .Integer start] = some c) :
    ∃ bs' : ByteArray, c = .ByteString bs' ∧ bs'.size ≤ bs.size := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
    refine ⟨_, rfl, ?_⟩
    simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
      ByteArray.emptyWithCapacity]
    omega
  · cases h

theorem replicateByte_size_le (byte count : Int) (c : Const)
    (h : evalBuiltinConst .ReplicateByte [.Integer byte, .Integer count] = some c) :
    ∃ bs : ByteArray, c = .ByteString bs ∧ bs.size ≤ maxBoundByteString := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
  · cases h
    rename_i hcond
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Int.not_lt] at hcond
    simp only [ByteArray.size, Array.size_replicate, maxBoundByteString]
    omega

def UniversalBoundedBSValue (v : CekValue) : Prop :=
  ∃ bs : ByteArray, v = .VCon (.ByteString bs) ∧ bs.size ≤ maxBoundByteString

theorem universalBoundedByteString_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      universalBoundedByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → UniversalBoundedBSValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [universalBoundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [universalBoundedByteString] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [universalBoundedByteString] at h
      exact ⟨_, rfl, h⟩
    | App f a =>
      simp only [universalBoundedByteString] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i heq
        have hwf' := resolveHead_forced_halts n Γ f heq (b := .EncodeUtf8) (rem := .one .argV) rfl
          (hfacts.mono fun _ _ _ _ hp => hP _ _ _ _ hp) hd htf
        rw [halts_unique hwf hwf'] at rest
        obtain ⟨s, rfl, hs⟩ := boundedString_sound hP n Γ a h hfacts hd hta hwa
        rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq', _, hres'⟩
        · cases imp
        · cases heq'
          rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
          · cases ht
          · rw [show [CekValue.VCon (.String s)] = [Const.String s].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl] at heval
            dsimp [evalBuiltinConst] at heval; cases heval
            refine ⟨s.toUTF8, rfl, ?_⟩
            rw [String.size_toUTF8]; exact hs
      · rename_i a1 a2 heq
        obtain ⟨bs, rfl, hbs⟩ := ih Γ a h hfacts hd hta hwa
        have hp : builtinProtocolAfterSuccess (resolveHead n Γ f) =
            some (.SliceByteString, .one .argV) := by rw [heq]; rfl
        have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        rw [evalBuiltin, evalBuiltinPassThrough_none_of_not_passthrough _ _ (by decide)] at heval
        simp only [extractConsts] at heval
        cases hrest : extractConsts args with
        | none => rw [hrest] at heval; simp at heval
        | some cs =>
          rw [hrest] at heval
          simp only [Bind.bind, Option.bind_some] at heval
          cases hc : evalBuiltinConst .SliceByteString (.ByteString bs :: cs) with
          | none => rw [hc] at heval; cases heval
          | some c =>
            rw [hc] at heval; simp only [Option.some.injEq] at heval; subst heval
            have hcs_len : cs.length = 2 := by
              have := extractConsts_length hrest
              have h3 : valueArity (expectedArgs .SliceByteString) = 3 := rfl
              simp [h3] at hlen; omega
            rcases cs with _ | ⟨y, _ | ⟨z, _ | rest'⟩⟩ <;> simp at hcs_len
            cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs', rfl, hle⟩ := sliceByteString_size_le bs _ _ _ hc
            exact ⟨bs', rfl, Nat.le_trans hle hbs⟩
      · cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
        | none => rw [hp] at h; cases h
        | some pr =>
          obtain ⟨b', rem⟩ := pr
          rw [hp] at h
          simp only [Option.any_some, Bool.and_eq_true] at h
          obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
          have hb' : b' = .ReplicateByte := by cases b' <;> first | rfl | cases hb
          subst hb'
          have hrem : rem = .one .argV := by
            cases rem with
            | one k => cases k <;> first | rfl | exact absurd hhead (by decide)
            | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
          subst hrem
          have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [show valueArity (expectedArgs .ReplicateByte) = 2 from rfl, ← hcs] at hlen
          rcases cs with _ | ⟨x, _ | ⟨y, _ | rest'⟩⟩ <;> simp at hlen
          cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
          obtain ⟨bs, rfl, hbs⟩ := replicateByte_size_le _ _ _ hc
          exact ⟨bs, rfl, hbs⟩
    | Case _ alts =>
      simp only [universalBoundedByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result UniversalBoundedBSValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨bs, rfl, hbs⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨_, rfl, hbs⟩⟩
    | _ => simp [universalBoundedByteString] at h

/-! ## `boundedIntVal` and `seedIntBounds` Soundness -/

section SeedingPrivate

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
private theorem popcount8_le_8 (b : UInt8) :
    (let c0 := if (b &&& 0x01) != 0 then 1 else 0
     let c1 := if (b &&& 0x02) != 0 then 1 else 0
     let c2 := if (b &&& 0x04) != 0 then 1 else 0
     let c3 := if (b &&& 0x08) != 0 then 1 else 0
     let c4 := if (b &&& 0x10) != 0 then 1 else 0
     let c5 := if (b &&& 0x20) != 0 then 1 else 0
     let c6 := if (b &&& 0x40) != 0 then 1 else 0
     let c7 := if (b &&& 0x80) != 0 then 1 else 0
     c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) ≤ 8 := by
  dsimp only
  have h1 : ∀ c : Bool, (if c = true then (1 : Nat) else 0) ≤ 1 := fun c => by cases c <;> simp
  have := h1 (b &&& 0x01 != 0)
  have := h1 (b &&& 0x02 != 0)
  have := h1 (b &&& 0x04 != 0)
  have := h1 (b &&& 0x08 != 0)
  have := h1 (b &&& 0x10 != 0)
  have := h1 (b &&& 0x20 != 0)
  have := h1 (b &&& 0x40 != 0)
  have := h1 (b &&& 0x80 != 0)
  omega

omit sv in
private theorem go_countSetBits_le (f : ByteArray → Nat → Nat → Nat)
    (heq : ∀ bs i acc, f bs i acc =
      if i >= bs.size then acc else f bs (i + 1) (acc +
        (let b := bs.get! i
         let c0 := if (b &&& 0x01) != 0 then 1 else 0
         let c1 := if (b &&& 0x02) != 0 then 1 else 0
         let c2 := if (b &&& 0x04) != 0 then 1 else 0
         let c3 := if (b &&& 0x08) != 0 then 1 else 0
         let c4 := if (b &&& 0x10) != 0 then 1 else 0
         let c5 := if (b &&& 0x20) != 0 then 1 else 0
         let c6 := if (b &&& 0x40) != 0 then 1 else 0
         let c7 := if (b &&& 0x80) != 0 then 1 else 0
         c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)))
    (bs : ByteArray) : ∀ k i acc, bs.size - i ≤ k → f bs i acc ≤ acc + 8 * (bs.size - i) := by
  intro k
  induction k with
  | zero =>
    intro i acc hi
    rw [heq]; have hge : i ≥ bs.size := by omega
    simp [hge]
  | succ k ih =>
    intro i acc hi
    rw [heq]
    by_cases hge : i ≥ bs.size
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have h2 := popcount8_le_8 (bs.get! i)
      dsimp only at h2 ⊢
      refine Nat.le_trans (ih (i + 1) _ (by omega)) ?_
      omega

omit sv in
private theorem go_findFirstSetBit_bound (f : ByteArray → Nat → Nat → Int)
    (heq : ∀ bs bitIdx totalBits, f bs bitIdx totalBits =
      if bitIdx >= totalBits then -1
      else
        let byteIdx := bs.size - 1 - bitIdx / 8
        let bitInByte := bitIdx % 8
        let byte := bs.get! byteIdx
        let mask : UInt8 := 1 <<< bitInByte.toUInt8
        if (byte &&& mask) != 0 then Int.ofNat bitIdx
        else f bs (bitIdx + 1) totalBits)
    (bs : ByteArray) (totalBits : Nat) :
    ∀ k bitIdx, totalBits - bitIdx ≤ k →
      -1 ≤ f bs bitIdx totalBits ∧ f bs bitIdx totalBits ≤ Int.ofNat totalBits - 1 := by
  intro k
  induction k with
  | zero =>
    intro bitIdx hi
    rw [heq]; have hge : bitIdx ≥ totalBits := by omega
    simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast]; omega
  | succ k ih =>
    intro bitIdx hi
    rw [heq]
    by_cases hge : bitIdx ≥ totalBits
    · simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast]; omega
    · simp only [hge, ↓reduceIte]
      split
      · simp only [Int.ofNat_eq_natCast]; omega
      · exact ih (bitIdx + 1) (by omega)

theorem boundedIntVal_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedIntVal n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedIntVal sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedIntVal] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [boundedIntVal] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> (try cases ty) <;> simp [boundedIntVal] at h
      rename_i aty; cases aty <;> simp at h
      exact boundedIntVal_of_natAbs_lt _ h
    | App f a =>
      simp only [boundedIntVal] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        simp only [Option.any_some, Bool.and_eq_true] at h
        obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
        have hrem : rem = .one .argV := by
          cases rem with
          | one k => cases k <;> first | rfl | exact absurd hhead (by decide)
          | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
        subst hrem
        have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        cases b with
        | IndexByteString => exact indexByteString_bounded hlen heval
        | CountSetBits => exact countSetBits_bounded hlen heval
        | FindFirstSetBit => exact findFirstSetBit_bounded hlen heval
        | LengthOfByteString =>
          dsimp only at hb
          obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound hP n Γ a hb hfacts hd hta hwa
          rw [show valueArity (expectedArgs .LengthOfByteString) = 1 from rfl] at hlen
          rcases args with _ | _ <;> simp at hlen
          rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl] at heval
          dsimp [evalBuiltinConst] at heval; cases heval
          exact boundedIntVal_of_cByteStringOk bs (Int.ofNat bs.size) hok fun hE => by
            have hsz := cByteStringOk_E_size_le bs hE
            have hmax : maxBoundByteString = 65536 := rfl
            have : (65536 : Nat) < 2 ^ 64 := by decide
            change bs.size < 2 ^ 64; omega
        | LengthOfArray =>
          dsimp only at hb
          obtain ⟨ty, items, rfl, hlen_arr⟩ := knownBoundedArray_sound hP n (maxArrayBound - 1) Γ a hb hfacts hd hta hwa
          rw [show valueArity (expectedArgs .LengthOfArray) = 1 from rfl] at hlen
          rcases args with _ | _ <;> simp at hlen
          rw [eval_lengthOfArray] at heval; cases heval
          apply boundedIntVal_of_natAbs_lt
          have hmax : maxArrayBound = 2 ^ 64 := by unfold maxArrayBound; rfl
          change items.length < 2 ^ 64; omega
        | _ => simp at hb
    | Case _ alts =>
      simp only [boundedIntVal, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedIntVal sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨k, rfl, hk⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨k, rfl, hk⟩⟩
    | _ => simp [boundedIntVal] at h

theorem seedIntBounds_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)),
      (∀ (e : Expr) {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue} {b : IntBounds},
        seedIntBounds n Γ e = some b → FactsHold P Γ env ρ → EnvDistinct env →
        lowerTotalExpr env e = some t → Halts ρ t v →
        BoundedIntVal sv v ∧ ∃ i : Int, v = .VCon (.Integer i) ∧ b.satisfies i) ∧
      (∀ (alts : List Expr) {env : List VarId} {ρ : CekEnv} {talts : List Term} {b : IntBounds},
        seedIntBoundsList n Γ alts = some b → FactsHold P Γ env ρ → EnvDistinct env →
        (∀ alt ∈ talts, ∃ a ∈ alts, lowerTotalExpr env a = some alt) →
        ∀ alt ∈ talts, ∀ w, Halts ρ alt w →
          BoundedIntVal sv w ∧ ∃ i : Int, w = .VCon (.Integer i) ∧ b.satisfies i) := by
  intro n
  induction n with
  | zero =>
    intro Γ; constructor
    · intro e env ρ t v b h; simp [seedIntBounds] at h
    · intro alts env ρ talts b h
      cases alts with
      | nil => unfold seedIntBoundsList at h; cases h
      | cons alt rest =>
        cases rest with
        | nil => unfold seedIntBoundsList at h; simp [seedIntBounds] at h
        | cons _ _ => unfold seedIntBoundsList at h; simp [seedIntBounds] at h
  | succ n ih =>
    intro Γ
    have ih_e := (ih Γ).1
    have ih_l := (ih Γ).2
    have h_e : ∀ (e : Expr) {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue} {b : IntBounds},
        seedIntBounds (n + 1) Γ e = some b → FactsHold P Γ env ρ → EnvDistinct env →
        lowerTotalExpr env e = some t → Halts ρ t v →
        BoundedIntVal sv v ∧ ∃ i : Int, v = .VCon (.Integer i) ∧ b.satisfies i := by
      intro e env ρ t v b h hfacts hd hlow hv
      cases e with
      | Var x =>
        simp only [seedIntBounds] at h
        cases hf : Γ.find? (fun entry => entry.1 == x) with
        | none => rw [hf] at h; cases h
        | some entry =>
          rw [hf] at h
          obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
          obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
          exact ih_e entry.2 h hfacts' hd' ht' hv'
      | Lit lit =>
        obtain ⟨c, ty⟩ := lit
        rw [lowerTotalExpr_lit] at hlow; cases hlow
        rw [halts_constant hv]
        cases c with
        | Integer k =>
          cases ty with
          | AtomicType aty =>
            cases aty with
            | TypeInteger =>
              simp only [seedIntBounds] at h
              split at h
              · cases h
                rename_i hlt
                exact ⟨boundedIntVal_of_natAbs_lt _ hlt, _, rfl, IntBounds.satisfies_exact rfl⟩
              · cases h
            | _ => simp [seedIntBounds] at h
          | _ => simp [seedIntBounds] at h
        | _ => simp [seedIntBounds] at h
      | App f a =>
        simp only [seedIntBounds] at h
        obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
        cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
        | none => rw [hp] at h; cases h
        | some pr =>
          obtain ⟨bf, rem⟩ := pr
          rw [hp] at h
          cases bf with
          | IndexByteString =>
            dsimp only at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true] at hcond
              have hrem : rem = .one .argV := by
                cases rem with
                | one k => cases k <;> first | rfl | exact absurd hcond.1 (by decide)
                | more _ _ => simp [ExpectedArgs.isFinal] at hcond
              subst hrem
              have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
              obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
              have hbi := indexByteString_bounded hlen heval
              obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
              rw [show valueArity (expectedArgs .IndexByteString) = 2 from rfl] at hlen
              have hlen2 : (wa :: args).length = 2 := hlen
              rw [← hcs] at hlen2
              rcases cs with _ | ⟨x, _ | ⟨y, _ | r'⟩⟩ <;> simp at hlen2
              cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
              rename_i idx bs
              dsimp [evalBuiltinConst] at hc
              split at hc <;> cases hc
              have hlt : (bs.get! idx.toNat).toNat < 256 := UInt8.toNat_lt _
              refine ⟨hbi, _, rfl, ?_⟩
              exact ⟨fun _ hl => by cases hl; omega, fun _ hh => by cases hh; omega, fun _ hm => by cases hm⟩
            · cases h
          | CountSetBits =>
            dsimp only at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true] at hcond
              have hrem : rem = .one .argV := by
                cases rem with
                | one k => cases k <;> first | rfl | exact absurd hcond.1 (by decide)
                | more _ _ => simp [ExpectedArgs.isFinal] at hcond
              subst hrem
              have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
              obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
              have hbi := countSetBits_bounded hlen heval
              rw [show valueArity (expectedArgs .CountSetBits) = 1 from rfl] at hlen
              rcases args with _ | _ <;> simp at hlen
              cases wa with
              | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
              | VCon cw =>
                rw [show [CekValue.VCon cw] = [cw].map CekValue.VCon from rfl,
                  evalBuiltin_consts _ _ rfl] at heval
                cases cw with
                | ByteString bs =>
                  dsimp [evalBuiltinConst] at heval
                  split at heval <;> cases heval
                  refine ⟨hbi, _, rfl, ?_⟩
                  refine ⟨fun _ hl => by cases hl; omega, ?_, fun _ hm => by cases hm⟩
                  intro hi hhi
                  cases hub : universalBoundedByteString n Γ a with
                  | false => simp [hub] at hhi
                  | true =>
                    simp only [hub, ↓reduceIte, Option.some.injEq] at hhi; subst hhi
                    obtain ⟨bs', heq_bs, hbs'⟩ := universalBoundedByteString_sound hP n Γ a hub hfacts hd hta hwa
                    cases heq_bs
                    refine Int.ofNat_le.mpr (Nat.le_trans ?_ (Nat.mul_le_mul_left 8 hbs'))
                    delta_suffix "countSetBitsBS"
                    simpa only [Nat.sub_zero, Nat.zero_add] using
                      go_countSetBits_le _
                        (fun bs i acc => by rw_private_eq_def "countSetBitsBS.go"; delta_suffix "popcount8"; rfl)
                        bs bs.size 0 0 (Nat.le_refl _)
                | _ => cases heval
            · cases h
          | FindFirstSetBit =>
            dsimp only at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true] at hcond
              have hrem : rem = .one .argV := by
                cases rem with
                | one k => cases k <;> first | rfl | exact absurd hcond.1 (by decide)
                | more _ _ => simp [ExpectedArgs.isFinal] at hcond
              subst hrem
              have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
              obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
              have hbi := findFirstSetBit_bounded hlen heval
              rw [show valueArity (expectedArgs .FindFirstSetBit) = 1 from rfl] at hlen
              rcases args with _ | _ <;> simp at hlen
              cases wa with
              | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
              | VCon cw =>
                rw [show [CekValue.VCon cw] = [cw].map CekValue.VCon from rfl,
                  evalBuiltin_consts _ _ rfl] at heval
                cases cw with
                | ByteString bs =>
                  dsimp [evalBuiltinConst] at heval
                  split at heval <;> cases heval
                  refine ⟨hbi, _, rfl, ?_⟩
                  refine ⟨fun _ hl => by
                    cases hl
                    delta_suffix "findFirstSetBitBS"
                    exact (go_findFirstSetBit_bound _
                      (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
                      bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).1, ?_, fun _ hm => by cases hm⟩
                  intro hi hhi
                  cases hub : universalBoundedByteString n Γ a with
                  | false => simp [hub] at hhi
                  | true =>
                    simp only [hub, ↓reduceIte, Option.some.injEq] at hhi; subst hhi
                    obtain ⟨bs', heq_bs, hbs'⟩ := universalBoundedByteString_sound hP n Γ a hub hfacts hd hta hwa
                    cases heq_bs
                    refine Int.le_trans (b := Int.ofNat (bs.size * 8) - 1) ?_
                      (by simp only [Int.ofNat_eq_natCast]; omega)
                    delta_suffix "findFirstSetBitBS"
                    exact (go_findFirstSetBit_bound _
                      (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
                      bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).2
                | _ => cases heval
            · cases h
          | LengthOfByteString =>
            dsimp only at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true] at hcond
              have hrem : rem = .one .argV := by
                cases rem with
                | one k => cases k <;> first | rfl | exact absurd hcond.1.1 (by decide)
                | more _ _ => simp [ExpectedArgs.isFinal] at hcond
              subst hrem
              have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
              obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
              obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound hP n Γ a hcond.2 hfacts hd hta hwa
              rw [show valueArity (expectedArgs .LengthOfByteString) = 1 from rfl] at hlen
              rcases args with _ | _ <;> simp at hlen
              rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              dsimp [evalBuiltinConst] at heval; cases heval
              have hbi : BoundedIntVal sv (.VCon (.Integer (Int.ofNat bs.size))) :=
                boundedIntVal_of_cByteStringOk bs (Int.ofNat bs.size) hok fun hE => by
                  have hsz := cByteStringOk_E_size_le bs hE
                  have hmax : maxBoundByteString = 65536 := rfl
                  have : (65536 : Nat) < 2 ^ 64 := by decide
                  change bs.size < 2 ^ 64; omega
              refine ⟨hbi, _, rfl, ?_⟩
              refine ⟨fun _ hl => by cases hl; omega, ?_, fun _ hm => by cases hm⟩
              intro hi hhi
              cases hub : universalBoundedByteString n Γ a with
              | false => simp [hub] at hhi
              | true =>
                simp only [hub, ↓reduceIte, Option.some.injEq] at hhi; subst hhi
                obtain ⟨bs', heq_bs, hbs'⟩ := universalBoundedByteString_sound hP n Γ a hub hfacts hd hta hwa
                cases heq_bs; simp only [Int.ofNat_eq_natCast]; omega
            · cases h
          | LengthOfArray =>
            dsimp only at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true] at hcond
              have hrem : rem = .one .argV := by
                cases rem with
                | one k => cases k <;> first | rfl | exact absurd hcond.1.1 (by decide)
                | more _ _ => simp [ExpectedArgs.isFinal] at hcond
              subst hrem
              have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
              obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
              obtain ⟨ty, items, rfl, hlen_arr⟩ := knownBoundedArray_sound hP n (maxArrayBound - 1) Γ a hcond.2 hfacts hd hta hwa
              rw [show valueArity (expectedArgs .LengthOfArray) = 1 from rfl] at hlen
              rcases args with _ | _ <;> simp at hlen
              rw [eval_lengthOfArray] at heval; cases heval
              have hmax : maxArrayBound = 2 ^ 64 := by unfold maxArrayBound; rfl
              have hle_len : items.length < 2 ^ 64 - 1 := hmax ▸ hlen_arr
              have hbi : BoundedIntVal sv (.VCon (.Integer (Int.ofNat items.length))) :=
                boundedIntVal_of_natAbs_lt _ (by change items.length < 2 ^ 64; omega)
              refine ⟨hbi, _, rfl, ?_⟩
              exact ⟨fun _ hl => by cases hl; simp only [Int.ofNat_eq_natCast]; omega,
                fun _ hh => by cases hh; simp only [Int.ofNat_eq_natCast]; omega,
                fun _ hm => by cases hm⟩
            · cases h
          | _ => simp at h
      | Case _ alts =>
        simp only [seedIntBounds] at h
        obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
        have h_alts : ∀ alt ∈ talts, ∀ w, Halts ρ alt w →
            BoundedIntVal sv w ∧ ∃ i : Int, w = .VCon (.Integer i) ∧ b.satisfies i :=
          ih_l alts h hfacts hd (fun alt hmem => lowerTotalExprList_mem htalts alt hmem)
        refine ⟨?_, ?_⟩
        · refine case_result (BoundedIntVal sv) hv fun alt hmem w hw => ?_
          obtain ⟨hbi, i, rfl, _⟩ := h_alts alt hmem w hw
          exact ⟨.Integer i, rfl, hbi⟩
        · refine case_result (fun v => ∃ i : Int, v = .VCon (.Integer i) ∧ b.satisfies i) hv
            fun alt hmem w hw => ?_
          obtain ⟨_, i, rfl, hsat⟩ := h_alts alt hmem w hw
          exact ⟨.Integer i, rfl, i, rfl, hsat⟩
      | _ => simp [seedIntBounds] at h
    refine ⟨h_e, ?_⟩
    intro alts env ρ talts b h hfacts hd hmem
    induction alts generalizing b talts with
    | nil => unfold seedIntBoundsList at h; cases h
    | cons a rest ih_rest =>
      cases rest with
      | nil =>
        unfold seedIntBoundsList at h
        intro alt hmem_t w hw
        obtain ⟨a', ha', hlowa'⟩ := hmem alt hmem_t
        rcases List.mem_cons.mp ha' with rfl | hmem'
        · exact h_e a' h hfacts hd hlowa' hw
        · cases hmem'
      | cons a2 rest2 =>
        unfold seedIntBoundsList at h
        cases hb1 : seedIntBounds (n + 1) Γ a with
        | none => simp [hb1] at h
        | some b1 =>
          cases hb2 : seedIntBoundsList (n + 1) Γ (a2 :: rest2) with
          | none => simp [hb1, hb2] at h
          | some b2 =>
            simp only [hb1, hb2, Bind.bind, Option.bind_some, pure, Option.some.injEq] at h
            subst h
            intro alt hmem_t w hw
            obtain ⟨a', ha', hlowa'⟩ := hmem alt hmem_t
            rcases List.mem_cons.mp ha' with rfl | hmem'
            · obtain ⟨hbi, i, rfl, hsat⟩ := h_e a' hb1 hfacts hd hlowa' hw
              exact ⟨hbi, i, rfl, IntBounds.join_satisfies_left hsat⟩
            · obtain ⟨hbi, i, rfl, hsat⟩ := ih_rest hb2 (talts := [alt]) (fun x hx => by
                simp at hx; subst hx; exact ⟨a', hmem', hlowa'⟩) alt (.head _) w hw
              exact ⟨hbi, i, rfl, IntBounds.join_satisfies_right hsat⟩

end SeedingPrivate

/-! ## Fact Environments (`IntBoundsHold`, `ConstFactsHold`, `BBFacts`) -/

def IntBoundHolds (entry : VarId × IntBounds) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ i : Nat, ∃ n : Int,
    envLookupT env entry.1 = some i ∧ ρ.lookup (i + 1) = some (.VCon (.Integer n)) ∧
    entry.2.satisfies n

def IntBoundsHold (ib : List (VarId × IntBounds)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ entry ∈ ib, IntBoundHolds entry env ρ

def IntBoundsBound (ib : List (VarId × IntBounds)) (env : List VarId) : Prop :=
  ∀ entry ∈ ib, (envLookupT env entry.1).isSome = true

omit sv in
theorem IntBoundsHold.bound {ib : List (VarId × IntBounds)} {env : List VarId} {ρ : CekEnv}
    (h : IntBoundsHold ib env ρ) : IntBoundsBound ib env := by
  intro entry hmem
  obtain ⟨i, _, hi, _, _⟩ := h entry hmem
  simp [hi]

omit sv in
theorem dropIntBounds_bound {ib : List (VarId × IntBounds)} {env : List VarId} {y : VarId}
    (hib : IntBoundsBound ib env) (hy : (envLookupT env y).isNone = true) :
    dropIntBounds y ib = ib := by
  unfold dropIntBounds
  induction ib with
  | nil => rfl
  | cons entry rest ih =>
    have hmem : (envLookupT env entry.1).isSome = true := hib entry (.head _)
    have hneq : (entry.1 == y) = false := envLookupT_extend_neq hmem hy
    rw [List.filter_cons_of_pos (by simp [hneq]), ih (fun e he => hib e (.tail _ he))]

omit sv in
theorem IntBoundsHold.extend {ib : List (VarId × IntBounds)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (h : IntBoundsHold ib env ρ) (hy : (envLookupT env y).isNone = true)
    (w : CekValue) : IntBoundsHold ib (y :: env) (ρ.extend w) := by
  intro entry hmem
  obtain ⟨i, n, hi, hlook, hsat⟩ := h entry hmem
  have hne := envLookupT_extend_neq (by rw [hi]; rfl) hy
  refine ⟨i + 1, n, ?_, ?_, hsat⟩
  · rw [envLookupT_cons_neq y entry.1 env (varId_beq_false_symm hne), hi]; rfl
  · exact hlook

omit sv in
theorem IntBoundsHold.add {ib : List (VarId × IntBounds)} {env : List VarId} {ρ : CekEnv}
    {entry : VarId × IntBounds} (h : IntBoundsHold ib env ρ)
    (he : IntBoundHolds entry env ρ) : IntBoundsHold (entry :: ib) env ρ := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact he
  · exact h x hmem

omit sv in
theorem lookupIntBounds_spec {ib : List (VarId × IntBounds)} {x : VarId} {b : IntBounds}
    (h : lookupIntBounds ib x = some b) :
    ∃ y, (y, b) ∈ ib ∧ (y == x) = true := by
  unfold lookupIntBounds at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨y, b'⟩, hf, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hf
  have hbeq : (y == x) = true := by simpa using List.find?_some hf
  exact ⟨y, hmem, hbeq⟩

omit sv in
theorem lookupIntBounds_holds {ib : List (VarId × IntBounds)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {b : IntBounds} (h : IntBoundsHold ib env ρ)
    (hl : lookupIntBounds ib x = some b) :
    ∃ i : Nat, ∃ n : Int,
      envLookupT env x = some i ∧ ρ.lookup (i + 1) = some (.VCon (.Integer n)) ∧ b.satisfies n := by
  obtain ⟨y, hmem, hbeq⟩ := lookupIntBounds_spec hl
  obtain ⟨i, n, hi, hlook, hsat⟩ := h (y, b) hmem
  rw [envLookupT_congr hbeq] at hi
  exact ⟨i, n, hi, hlook, hsat⟩

omit sv in
theorem IntBoundsHold.refine {ib : List (VarId × IntBounds)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {delta : IntBounds} (h : IntBoundsHold ib env ρ)
    (hx : ∃ i : Nat, ∃ n : Int,
      envLookupT env x = some i ∧ ρ.lookup (i + 1) = some (.VCon (.Integer n)) ∧ delta.satisfies n) :
    IntBoundsHold (refineIntBounds x delta ib) env ρ := by
  unfold refineIntBounds
  intro entry hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · obtain ⟨ix, nx, hix, hlookx, hsat_delta⟩ := hx
    refine ⟨ix, nx, hix, hlookx, ?_⟩
    cases hlook : lookupIntBounds ib x with
    | none =>
      simp only [Option.getD_none]
      exact IntBounds.meet_satisfies (IntBounds.satisfies_top nx) hsat_delta
    | some b0 =>
      simp only [Option.getD_some]
      obtain ⟨iy, ny, hiy, hlooky, hsat_b0⟩ := lookupIntBounds_holds h hlook
      rw [hix] at hiy; cases hiy
      rw [hlookx] at hlooky; cases hlooky
      exact IntBounds.meet_satisfies hsat_b0 hsat_delta
  · simp only [dropIntBounds, List.mem_filter] at hmem
    exact h entry hmem.1

def ConstFactHolds (entry : VarId × Bool × Const) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ i : Nat, envLookupT env entry.1 = some i ∧
    match entry.2.2 with
    | .ByteString bs =>
      ∃ bs' : ByteArray, ρ.lookup (i + 1) = some (.VCon (.ByteString bs')) ∧
        (if entry.2.1 then bs' = bs else bs' ≠ bs)
    | .String s =>
      ∃ s' : String, ρ.lookup (i + 1) = some (.VCon (.String s')) ∧
        (if entry.2.1 then s' = s else s' ≠ s)
    | .Data d =>
      ∃ d' : Moist.Plutus.Data, ρ.lookup (i + 1) = some (.VCon (.Data d')) ∧
        (if entry.2.1 then d' = d else d' ≠ d)
    | _ => True

def ConstFactsHold (cf : List (VarId × Bool × Const)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ entry ∈ cf, ConstFactHolds entry env ρ

def ConstFactsBound (cf : List (VarId × Bool × Const)) (env : List VarId) : Prop :=
  ∀ entry ∈ cf, (envLookupT env entry.1).isSome = true

omit sv in
theorem ConstFactsHold.bound {cf : List (VarId × Bool × Const)} {env : List VarId} {ρ : CekEnv}
    (h : ConstFactsHold cf env ρ) : ConstFactsBound cf env := by
  intro entry hmem
  obtain ⟨i, hi, _⟩ := h entry hmem
  simp [hi]

omit sv in
theorem dropConstFacts_bound {cf : List (VarId × Bool × Const)} {env : List VarId} {y : VarId}
    (hcf : ConstFactsBound cf env) (hy : (envLookupT env y).isNone = true) :
    dropConstFacts y cf = cf := by
  unfold dropConstFacts
  induction cf with
  | nil => rfl
  | cons entry rest ih =>
    have hmem : (envLookupT env entry.1).isSome = true := hcf entry (.head _)
    have hneq : (entry.1 == y) = false := envLookupT_extend_neq hmem hy
    rw [List.filter_cons_of_pos (by simp [hneq]), ih (fun e he => hcf e (.tail _ he))]

omit sv in
theorem ConstFactsHold.extend {cf : List (VarId × Bool × Const)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (h : ConstFactsHold cf env ρ) (hy : (envLookupT env y).isNone = true)
    (w : CekValue) : ConstFactsHold cf (y :: env) (ρ.extend w) := by
  intro entry hmem
  obtain ⟨i, hi, hrest⟩ := h entry hmem
  have hne := envLookupT_extend_neq (by rw [hi]; rfl) hy
  refine ⟨i + 1, ?_, hrest⟩
  rw [envLookupT_cons_neq y entry.1 env (varId_beq_false_symm hne), hi]; rfl

omit sv in
theorem ConstFactsHold.add {cf : List (VarId × Bool × Const)} {env : List VarId} {ρ : CekEnv}
    {entry : VarId × Bool × Const} (h : ConstFactsHold cf env ρ)
    (he : ConstFactHolds entry env ρ) : ConstFactsHold (entry :: cf) env ρ := by
  intro x hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact he
  · exact h x hmem

def BBFacts (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold Produces Γ env ρ ∧ IntBoundsHold ib env ρ ∧ ConstFactsHold cf env ρ

theorem BBFacts.extend {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (h : BBFacts Γ ib cf env ρ) (hk : KeysBound Γ env)
    (hy : (envLookupT env y).isNone = true) (w : CekValue) :
    BBFacts (dropEnvFact y Γ) (dropIntBounds y ib) (dropConstFacts y cf) (y :: env) (ρ.extend w) := by
  rw [dropEnvFact_bound hk hy, dropIntBounds_bound h.2.1.bound hy, dropConstFacts_bound h.2.2.bound hy]
  exact ⟨FactsHold.extend w h.1 (find?_none_of_unbound hk hy), h.2.1.extend hy w, h.2.2.extend hy w⟩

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
theorem constFactsImpliesBS_sound {cf : List (VarId × Bool × Const)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {bs : ByteArray} {res : Bool}
    (hcf : ConstFactsHold cf env ρ) (h : constFactsImpliesBS cf x bs = some res) :
    ∃ i : Nat, ∃ bs' : ByteArray,
      envLookupT env x = some i ∧ ρ.lookup (i + 1) = some (.VCon (.ByteString bs')) ∧
      (bs' == bs) = res := by
  unfold constFactsImpliesBS at h
  obtain ⟨⟨y, isEq, c⟩, hmem, hfeq⟩ := findSome?_spec h
  dsimp only at hfeq
  split at hfeq
  · rename_i hbeq
    cases c with
    | ByteString bs0 =>
      dsimp only at hfeq
      obtain ⟨i, hi, bs', hlook, hrel⟩ := hcf (y, isEq, .ByteString bs0) hmem
      rw [envLookupT_congr hbeq] at hi
      refine ⟨i, bs', hi, hlook, ?_⟩
      cases isEq
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel
        cases hbeq2 : (bs0 == bs) with
        | true =>
          simp only [hbeq2, ↓reduceIte] at hfeq; cases hfeq
          rw [byteArray_beq_iff_eq] at hbeq2; subst hbeq2
          cases hres : (bs' == bs0)
          · rfl
          · exact absurd ((byteArray_beq_iff_eq _ _).mp hres) hrel
        | false => simp [hbeq2] at hfeq
      · simp only [↓reduceIte] at hrel; rw [hrel]; exact Option.some.inj hfeq
    | _ => cases hfeq
  · cases hfeq

omit sv in
theorem constFactsImpliesStr_sound {cf : List (VarId × Bool × Const)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {s : String} {res : Bool}
    (hcf : ConstFactsHold cf env ρ) (h : constFactsImpliesStr cf x s = some res) :
    ∃ i : Nat, ∃ s' : String,
      envLookupT env x = some i ∧ ρ.lookup (i + 1) = some (.VCon (.String s')) ∧
      (s' == s) = res := by
  unfold constFactsImpliesStr at h
  obtain ⟨⟨y, isEq, c⟩, hmem, hfeq⟩ := findSome?_spec h
  dsimp only at hfeq
  split at hfeq
  · rename_i hbeq
    cases c with
    | String s0 =>
      dsimp only at hfeq
      obtain ⟨i, hi, s', hlook, hrel⟩ := hcf (y, isEq, .String s0) hmem
      rw [envLookupT_congr hbeq] at hi
      refine ⟨i, s', hi, hlook, ?_⟩
      cases isEq
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel
        cases hbeq2 : (s0 == s) with
        | true =>
          simp only [hbeq2, ↓reduceIte] at hfeq; cases hfeq
          simp only [beq_iff_eq] at hbeq2; subst hbeq2
          cases hres : (s' == s0)
          · rfl
          · exact absurd (beq_iff_eq.mp hres) hrel
        | false => simp [hbeq2] at hfeq
      · simp only [↓reduceIte] at hrel; rw [hrel]; exact Option.some.inj hfeq
    | _ => cases hfeq
  · cases hfeq

omit sv in
theorem constFactsImpliesData_sound {cf : List (VarId × Bool × Const)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {d : Moist.Plutus.Data} {res : Bool}
    (hcf : ConstFactsHold cf env ρ) (h : constFactsImpliesData cf x d = some res) :
    ∃ i : Nat, ∃ d' : Moist.Plutus.Data,
      envLookupT env x = some i ∧ ρ.lookup (i + 1) = some (.VCon (.Data d')) ∧
      (d' == d) = res := by
  unfold constFactsImpliesData at h
  obtain ⟨⟨y, isEq, c⟩, hmem, hfeq⟩ := findSome?_spec h
  dsimp only at hfeq
  split at hfeq
  · rename_i hbeq
    cases c with
    | Data d0 =>
      dsimp only at hfeq
      obtain ⟨i, hi, d', hlook, hrel⟩ := hcf (y, isEq, .Data d0) hmem
      rw [envLookupT_congr hbeq] at hi
      refine ⟨i, d', hi, hlook, ?_⟩
      cases isEq
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel
        cases hbeq2 : (d0 == d) with
        | true =>
          simp only [hbeq2, ↓reduceIte] at hfeq; cases hfeq
          rw [data_beq_iff_eq] at hbeq2; subst hbeq2
          cases hres : (d' == d0)
          · rfl
          · exact absurd ((data_beq_iff_eq _ _).mp hres) hrel
        | false => simp [hbeq2] at hfeq
      · simp only [↓reduceIte] at hrel; rw [hrel]; exact Option.some.inj hfeq
    | _ => cases hfeq
  · cases hfeq

private theorem reaches_ret_nil_halt {w v : CekValue} (r : Reaches (.ret [] w) (.halt v)) : w = v := by
  obtain ⟨k, hk⟩ := r
  cases k with
  | zero => simp [steps] at hk
  | succ k' =>
    have hk' : steps k' (step (.ret [] w)) = .halt v := by simp only [steps] at hk; exact hk
    rw [show step (.ret [] w) = .halt w from rfl, Terminal.steps_fixed (.inr ⟨_, rfl⟩)] at hk'
    exact State.halt.inj hk'

theorem seedBindingIntBounds_sound {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {env : List VarId} {ρ : CekEnv} {rhs : Expr} {tr : Term} {v : CekValue} {b : IntBounds}
    (hseed : seedBindingIntBounds Γ ib rhs = some b)
    (hfacts : FactsHold Produces Γ env ρ) (hib : IntBoundsHold ib env ρ)
    (hd : EnvDistinct env) (htr : lowerTotalExpr env rhs = some tr) (hv : Halts ρ tr v) :
    ∃ n : Int, v = .VCon (.Integer n) ∧ b.satisfies n := by
  cases rhs with
  | Var y =>
    simp only [seedBindingIntBounds] at hseed
    obtain ⟨iy, hiy, rfl⟩ := lowerTotalExpr_var_some htr
    have hρ : ρ.lookup (iy + 1) = some v := by
      have r := reaches_halt_of_step (by simp) hv
      simp only [step] at r
      cases hlook : ρ.lookup (iy + 1) with
      | none => rw [hlook] at r; exact absurd r (fun he => halt_not_error he ⟨0, rfl⟩)
      | some w =>
        rw [hlook] at r; dsimp only at r
        rw [reaches_ret_nil_halt r]
    cases hl : lookupIntBounds ib y with
    | some b1 =>
      rw [hl] at hseed
      obtain ⟨iy', n, hiy', hlook, hsat1⟩ := lookupIntBounds_holds hib hl
      rw [hiy] at hiy'; cases hiy'
      rw [hρ] at hlook; cases hlook
      cases hs2 : seedIntBounds 64 Γ (.Var y) with
      | none =>
        rw [hs2] at hseed; cases hseed; exact ⟨n, rfl, hsat1⟩
      | some b2 =>
        rw [hs2] at hseed; cases hseed
        obtain ⟨_, i2, heq2, hsat2⟩ :=
          (seedIntBounds_sound (fun _ _ _ _ hp => hp) 64 Γ).1 (.Var y) hs2 hfacts hd htr hv
        cases heq2
        exact ⟨n, rfl, IntBounds.meet_satisfies hsat1 hsat2⟩
    | none =>
      rw [hl] at hseed
      obtain ⟨_, n, rfl, hsat⟩ :=
        (seedIntBounds_sound (fun _ _ _ _ hp => hp) 64 Γ).1 (.Var y) hseed hfacts hd htr hv
      exact ⟨n, rfl, hsat⟩
  | _ =>
    all_goals (
      simp only [seedBindingIntBounds] at hseed
      obtain ⟨_, n, rfl, hsat⟩ :=
        (seedIntBounds_sound (fun _ _ _ _ hp => hp) 64 Γ).1 _ hseed hfacts hd htr hv
      exact ⟨n, rfl, hsat⟩)

/-! ## Binary Builtin Comparison Evaluation & Rule 1/2/3 Soundness -/

theorem eval_binary_builtin_app {Γ : List (VarId × Expr)} {cmp left right : Expr}
    {b : BuiltinFun} (hb : resolveHead 64 Γ cmp = .Builtin b)
    (hea : expectedArgs b = .more .argV (.one .argV))
    {env : List VarId} {ρ : CekEnv} {tcmp tleft tright : Term} {w : CekValue}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hcmp : lowerTotalExpr env cmp = some tcmp)
    (hl : lowerTotalExpr env left = some tleft)
    (hr : lowerTotalExpr env right = some tright)
    (hv : Halts ρ (.Apply (.Apply tcmp tleft) tright) w) :
    ∃ vleft vright, Halts ρ tleft vleft ∧ Halts ρ tright vright ∧
      evalBuiltin b [vright, vleft] = some w := by
  obtain ⟨wf1, vright, hwf1, hvright, rest2⟩ := halts_apply hv
  obtain ⟨wcmp, vleft, hwcmp, hvleft, rest1⟩ := halts_apply hwf1
  have hwcmp' := resolveHead_forced_halts 64 Γ cmp hb (b := b) (rem := expectedArgs b) rfl hfacts hd hcmp
  rw [hea] at hwcmp'
  have hwcmp_eq : wcmp = .VBuiltin b [] (.more .argV (.one .argV)) := halts_unique hwcmp hwcmp'
  subst hwcmp_eq
  have hr1 := reaches_halt_of_step (by simp [step, ExpectedArgs.head, ExpectedArgs.tail]) rest1
  simp only [step, ExpectedArgs.head, ExpectedArgs.tail] at hr1
  have hwf1_eq : CekValue.VBuiltin b [vleft] (.one .argV) = wf1 := reaches_ret_nil_halt hr1
  subst hwf1_eq
  rcases apply_reaches rest2 with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
  · cases imp
  · cases heq
    rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
    · cases ht
    · exact ⟨vleft, vright, hvleft, hvright, heval⟩

theorem var_lookup_of_boundedIntVal {Γ : List (VarId × Expr)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {i : Nat}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hbiv : boundedIntVal 64 Γ (.Var x) = true)
    (hix : envLookupT env x = some i) (hlen : env.length ≤ ρ.length)
    (henv : EnvWellFormed env.length ρ) :
    ∃ n : Int, ρ.lookup (i + 1) = some (.VCon (.Integer n)) ∧ cIntegerOk sv n = true := by
  have hlt : i < env.length := envLookupT_bound env x i hix
  obtain ⟨w, hlook, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega) (by omega)
  have hv : Halts ρ (.Var (i + 1)) w := ⟨2, by simp [steps, step, hlook]⟩
  have hlow : lowerTotalExpr env (.Var x) = some (.Var (i + 1)) := by
    simp [lowerTotalExpr_var, hix]
  obtain ⟨n, rfl, hok, _⟩ := boundedIntVal_sound (fun _ _ _ _ hp => hp) 64 Γ (.Var x) hbiv hfacts hd hlow hv
  exact ⟨n, hlook, hok⟩

theorem var_lookup_of_boundedByteString {Γ : List (VarId × Expr)} {env : List VarId} {ρ : CekEnv}
    {x : VarId} {i : Nat}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hbbs : boundedByteString 64 Γ (.Var x) = true)
    (hix : envLookupT env x = some i) (hlen : env.length ≤ ρ.length)
    (henv : EnvWellFormed env.length ρ) :
    ∃ bs : ByteArray, ρ.lookup (i + 1) = some (.VCon (.ByteString bs)) ∧ cByteStringOk sv bs = true := by
  have hlt : i < env.length := envLookupT_bound env x i hix
  obtain ⟨w, hlook, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega) (by omega)
  have hv : Halts ρ (.Var (i + 1)) w := ⟨2, by simp [steps, step, hlook]⟩
  have hlow : lowerTotalExpr env (.Var x) = some (.Var (i + 1)) := by
    simp [lowerTotalExpr_var, hix]
  obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound (fun _ _ _ _ hp => hp) 64 Γ (.Var x) hbbs hfacts hd hlow hv
  exact ⟨bs, hlook, hok⟩

/-! ## `BBRel` and Congruence Combinators -/

def BBRel (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env →
    FactsScoped Γ env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (BBFacts Γ ib cf env) t t'

theorem BBRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr}
    (h : BBRel Γ [] [] e e') : FactRel (fun _ => True) Produces Γ e e' := by
  intro env t _ hd hfr hk hsc hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hfr hk hsc hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, fun _ hm => by { cases hm }, fun _ hm => by { cases hm }⟩⟩

theorem BBRel.refl (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) (e : Expr) : BBRel Γ ib cf e e :=
  fun _ t _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem BBRel.trans {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {e1 e2 e3 : Expr}
    (h1 : BBRel Γ ib cf e1 e2) (h2 : BBRel Γ ib cf e2 e3)
    (hfr : ∀ env, freshIn env e1 = true → freshIn env e2 = true) : BBRel Γ ib cf e1 e3 := by
  intro env t hd hf hk hs hlow
  obtain ⟨t2, ht2, hr1⟩ := h1 env t hd hf hk hs hlow
  obtain ⟨t3, ht3, hr2⟩ := h2 env t2 hd (hfr env hf) hk hs ht2
  exact ⟨t3, ht3, hr1.trans hr2⟩

theorem BBRel.lam_drop {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {x : VarId} {b b' : Expr}
    (h : BBRel (dropEnvFact x Γ) (dropIntBounds x ib) (dropConstFacts x cf) b b') :
    BBRel Γ ib cf (.Lam x b) (.Lam x b') := by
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

theorem BBRel.fix_lam_drop {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {f x : VarId} {b b' : Expr}
    (h : BBRel (dropEnvFact x (dropEnvFact f Γ))
      (dropIntBounds x (dropIntBounds f ib))
      (dropConstFacts x (dropConstFacts f cf)) b b') :
    BBRel Γ ib cf (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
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
      have hib_f : dropIntBounds f ib = ib := dropIntBounds_bound hF.2.1.bound hf_env
      have hib_x : dropIntBounds x ib = ib := dropIntBounds_bound hF.2.1.bound hx_env
      have hcf_f : dropConstFacts f cf = cf := dropConstFacts_bound hF.2.2.bound hf_env
      have hcf_x : dropConstFacts x cf = cf := dropConstFacts_bound hF.2.2.bound hx_env
      rw [hΓ2, hib_f, hib_x, hcf_f, hcf_x]
      exact ⟨FactsHold.extend v₃ (FactsHold.extend v₂ (FactsHold.extend v₁ hF.1 hnone_s) hnone_f) hnone_x,
        ((hF.2.1.extend (by rw [hs_env]; rfl) v₁).extend hf' v₂).extend hx' v₃,
        ((hF.2.2.extend (by rw [hs_env]; rfl) v₁).extend hf' v₂).extend hx' v₃⟩

theorem BBRel.app {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {f f' a a' : Expr}
    (hf : BBRel Γ ib cf f f') (ha : BBRel Γ ib cf a a') :
    BBRel Γ ib cf (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hsc htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hsc hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl,
    factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)⟩

theorem BBRel.force {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {e e' : Expr}
    (he : BBRel Γ ib cf e e') : BBRel Γ ib cf (.Force e) (.Force e') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨te', hte', hr⟩ := he env te hd hfresh hk hsc hte
  exact ⟨.Force te', by rw [MIR.lowerTotalExpr_force, hte']; rfl, factRefines_force hr⟩

theorem BBRel.delay {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {e e' : Expr}
    (he : BBRel Γ ib cf e e') : BBRel Γ ib cf (.Delay e) (.Delay e') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  obtain ⟨te, hte, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨te', hte', hr⟩ := he env te hd hfresh hk hsc hte
  exact ⟨.Delay te', by rw [MIR.lowerTotalExpr_delay, hte']; rfl,
    factRefines_delay (MIR.lowerTotalExpr_closedAt hte) (MIR.lowerTotalExpr_closedAt hte') hr⟩

private theorem stepList_bbrel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {env : List VarId}
    (hd : EnvDistinct env) (hk : KeysBound Γ env) (hsc : FactsScoped Γ env) :
    ∀ {as as' : List Expr} {tas : List Term},
      ListRel (BBRel Γ ib cf) as as' →
      freshInList env as = true →
      MIR.lowerTotalExprList env as = some tas →
      ∃ tas', MIR.lowerTotalExprList env as' = some tas' ∧
        ListRel (FactRefines env.length (BBFacts Γ ib cf env)) tas tas'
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
        obtain ⟨trest', htrest', hrr⟩ := stepList_bbrel hd hk hsc hrel.2 hfr_l.2 hrest
        exact ⟨ta1' :: trest', by rw [MIR.lowerTotalExprList_cons, hta1', htrest']; rfl, ⟨hr1, hrr⟩⟩

theorem BBRel.constr {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {tag : Nat} {fs fs' : List Expr}
    (hfs : ListRel (BBRel Γ ib cf) fs fs') :
    BBRel Γ ib cf (.Constr tag fs) (.Constr tag fs') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hts : MIR.lowerTotalExprList env fs with
  | none => rw [hts] at hlow; cases hlow
  | some tfs =>
    rw [hts] at hlow; cases hlow
    obtain ⟨tfs', htfs', hrfs⟩ := stepList_bbrel hd hk hsc hfs hfresh hts
    exact ⟨.Constr tag tfs', by rw [MIR.lowerTotalExpr_constr_of_list, htfs']; rfl,
      factRefines_constr hrfs (lowerTotalExprList_closedAtList hts) (lowerTotalExprList_closedAtList htfs')⟩

theorem BBRel.case {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {s s' : Expr} {alts alts' : List Expr}
    (hs : BBRel Γ ib cf s s') (halts : ListRel (BBRel Γ ib cf) alts alts') :
    BBRel Γ ib cf (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hrs⟩ := hs env ts hd hfresh.1 hk hsc hts
  obtain ⟨talts', htalts', hralts⟩ := stepList_bbrel hd hk hsc halts hfresh.2 htalts
  exact ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl,
    factRefines_case hrs hralts (MIR.lowerTotalExpr_closedAt hts') (lowerTotalExprList_closedAtList htalts)⟩

theorem BBRel.let_nil {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {b b' : Expr} (h : BBRel Γ ib cf b b') :
    BBRel Γ ib cf (.Let [] b) b' := by
  intro env t hd hfresh hk hsc hlow
  rw [freshIn_let_nil] at hfresh
  rw [lowerTotalExpr_let_nil] at hlow
  exact h env t hd hfresh hk hsc hlow

theorem BBRel.congr_left {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {e₀ e e' : Expr} (h : BBRel Γ ib cf e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : BBRel Γ ib cf e e' := by
  intro env t hd hf hk hsc ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hsc ht

theorem BBRel.congr_right {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {e e₀ e' : Expr} (h : BBRel Γ ib cf e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : BBRel Γ ib cf e e' := by
  intro env t hd hf hk hsc ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hsc ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem BBRel.let_single_seed {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {x : VarId} {r r' b b' : Expr} {er : Bool}
    (hr : BBRel Γ ib cf r r')
    (hb : BBRel ((x, r') :: dropEnvFact x Γ)
      (match seedBindingIntBounds (dropEnvFact x Γ) (dropIntBounds x ib) r' with
        | some bd => (x, bd) :: dropIntBounds x ib
        | none => dropIntBounds x ib)
      (dropConstFacts x cf) b b') :
    BBRel Γ ib cf (.Let [(x, r, er)] b) (.Let [(x, r', er)] b') := by
  intro env t hd hfresh hk hsc hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc htr
  have hΓ : dropEnvFact x Γ = Γ := dropEnvFact_bound hk hx
  have hnone := find?_none_of_unbound hk hx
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
  have body : FactRefines env.length (BBFacts Γ ib cf env)
      (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    apply factRefines_let 0 0 closedTr' _ hrb
    intro ρ v hF hv
    have hib1 : dropIntBounds x ib = ib := dropIntBounds_bound hF.2.1.bound hx
    have hcf1 : dropConstFacts x cf = cf := dropConstFacts_bound hF.2.2.bound hx
    rw [hΓ, hib1, hcf1]
    have hF_base : FactsHold Produces ((x, r') :: Γ) (x :: env) (ρ.extend v) :=
      FactsHold.push hF.1 ⟨tr', htr', hv⟩
    have hcf_ext : ConstFactsHold cf (x :: env) (ρ.extend v) := hF.2.2.extend hx v
    refine ⟨hF_base, ?_, hcf_ext⟩
    cases hseed : seedBindingIntBounds Γ ib r' with
    | none => exact hF.2.1.extend hx v
    | some bd =>
      obtain ⟨n, rfl, hsat⟩ := seedBindingIntBounds_sound hseed hF.1 hF.2.1 hd htr' hv
      refine (hF.2.1.extend hx (.VCon (.Integer n))).add ?_
      exact ⟨0, n, by simp [envLookupT_cons, varId_beq_self], rfl, hsat⟩
  have rhs : FactRefines env.length (BBFacts Γ ib cf env)
      (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  exact rhs.trans body

/-! ## Rule 3 Soundness: `rewriteApp_bbrel` -/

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

omit sv in
private theorem match_var_bs_lit {α : Type _} {left right : Expr}
    {f1 : VarId → ByteArray → Option α} {f2 : ByteArray → VarId → Option α} {out : α}
    (h : (match left, right with
      | .Var x, .Lit (.ByteString bs, .AtomicType .TypeByteString) => f1 x bs
      | .Lit (.ByteString bs, .AtomicType .TypeByteString), .Var x => f2 bs x
      | _, _ => none) = some out) :
    (∃ x bs, left = .Var x ∧ right = .Lit (.ByteString bs, .AtomicType .TypeByteString) ∧ f1 x bs = some out) ∨
    (∃ bs x, left = .Lit (.ByteString bs, .AtomicType .TypeByteString) ∧ right = .Var x ∧ f2 bs x = some out) := by
  split at h
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  · cases h

omit sv in
private theorem match_var_str_lit {α : Type _} {left right : Expr}
    {f1 : VarId → String → Option α} {f2 : String → VarId → Option α} {out : α}
    (h : (match left, right with
      | .Var x, .Lit (.String s, .AtomicType .TypeString) => f1 x s
      | .Lit (.String s, .AtomicType .TypeString), .Var x => f2 s x
      | _, _ => none) = some out) :
    (∃ x s, left = .Var x ∧ right = .Lit (.String s, .AtomicType .TypeString) ∧ f1 x s = some out) ∨
    (∃ s x, left = .Lit (.String s, .AtomicType .TypeString) ∧ right = .Var x ∧ f2 s x = some out) := by
  split at h
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  · cases h

omit sv in
private theorem match_var_data_lit {α : Type _} {left right : Expr}
    {f1 : VarId → Moist.Plutus.Data → Option α} {f2 : Moist.Plutus.Data → VarId → Option α} {out : α}
    (h : (match left, right with
      | .Var x, .Lit (.Data d, .AtomicType .TypeData) => f1 x d
      | .Lit (.Data d, .AtomicType .TypeData), .Var x => f2 d x
      | _, _ => none) = some out) :
    (∃ x d, left = .Var x ∧ right = .Lit (.Data d, .AtomicType .TypeData) ∧ f1 x d = some out) ∨
    (∃ d x, left = .Lit (.Data d, .AtomicType .TypeData) ∧ right = .Var x ∧ f2 d x = some out) := by
  split at h
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  · cases h

private theorem evalBuiltinConst_eqInt (a b : Int) :
    evalBuiltinConst .EqualsInteger [.Integer b, .Integer a] = some (.Bool (a == b)) := rfl

private theorem evalBuiltinConst_eqStr (a b : String) :
    evalBuiltinConst .EqualsString [.String b, .String a] = some (.Bool (a == b)) := rfl

private theorem evalBuiltinConst_eqData (a b : Moist.Plutus.Data) :
    evalBuiltinConst .EqualsData [.Data b, .Data a] = some (.Bool (a == b)) := rfl

private theorem evalBuiltinConst_lt (a b : Int)
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) :
    evalBuiltinConst .LessThanInteger [.Integer b, .Integer a] = some (.Bool (decide (a < b))) := by
  dsimp [evalBuiltinConst]; rw [ha, hb]; rfl

private theorem evalBuiltinConst_le (a b : Int)
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) :
    evalBuiltinConst .LessThanEqualsInteger [.Integer b, .Integer a] = some (.Bool (decide (a ≤ b))) := by
  dsimp [evalBuiltinConst]; rw [ha, hb]; rfl

private theorem evalBuiltinConst_eqBS (a b : ByteArray)
    (ha : cByteStringOk sv a = true) (hb : cByteStringOk sv b = true) :
    evalBuiltinConst .EqualsByteString [.ByteString b, .ByteString a] = some (.Bool (a == b)) := by
  dsimp [evalBuiltinConst]; rw [ha, hb]; rfl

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

theorem simplifyComparison_bbrel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {cmp left right out : Expr}
    (hsimp : simplifyComparison Γ ib cf cmp left right = some out) :
    BBRel Γ ib cf (.App (.App cmp left) right) out := by
  intro env t hd hfr hk hsc hlow
  obtain ⟨tf1, tright, htf1, hright, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tcmp, tleft, hcmp, hleft, rfl⟩ := lowerTotalExpr_app_some htf1
  unfold simplifyComparison at hsimp
  have finish : ∀ (b : BuiltinFun) (res : Bool),
      resolveHead 64 Γ cmp = .Builtin b →
      expectedArgs b = .more .argV (.one .argV) →
      (∀ ρ, EnvWellFormed env.length ρ → env.length ≤ ρ.length → BBFacts Γ ib cf env ρ →
        ∃ vl vr, Halts ρ tleft vl ∧ Halts ρ tright vr ∧
          evalBuiltin b [vr, vl] = some (.VCon (.Bool res))) →
      ∃ t', lowerTotalExpr env (boolLit res) = some t' ∧
        FactRefines env.length (BBFacts Γ ib cf env) (.Apply (.Apply tcmp tleft) tright) t' := by
    intro b res hres hea hargs
    refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), by simp [boolLit, lowerTotalExpr_lit], ?_⟩
    intro ρ π henv hlen _ hF
    obtain ⟨vl, vr, hvl, hvr, heval⟩ := hargs ρ henv hlen hF
    have hcmp_halts := resolveHead_forced_halts 64 Γ cmp hres (b := b) (rem := expectedArgs b)
      rfl (hF.1) hd hcmp
    rw [hea] at hcmp_halts
    have r_lhs : Reaches (.compute π ρ (.Apply (.Apply tcmp tleft) tright))
        (.ret π (.VCon (.Bool res))) := by
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hcmp_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hvl _) ?_
      have h1 : steps 2 (.ret (.funV (.VBuiltin b [] (.more .argV (.one .argV))) ::
          .arg tright ρ :: π) vl) =
          .compute (.funV (.VBuiltin b [vl] (.one .argV)) :: π) ρ tright := by
        simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail]
      refine reaches_trans ⟨2, h1⟩ ?_
      refine reaches_trans (halts_on_stack hvr _) ?_
      exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, heval]⟩
    have r_rhs : Reaches (.compute π ρ (.Constant (.Bool res, .AtomicType .TypeBool)))
        (.ret π (.VCon (.Bool res))) := ⟨1, by simp [steps, step]⟩
    exact obsRefines_of_reaches r_lhs r_rhs (obsRefines_refl _)
  cases hres : resolveHead 64 Γ cmp <;> rw [hres] at hsimp <;> try cases hsimp
  rename_i bf
  cases bf with
  | EqualsInteger =>
    dsimp only at hsimp
    rw [Option.bind_eq_some_iff] at hsimp
    obtain ⟨⟨x, c⟩, hpair, hcond_eq⟩ := hsimp
    split at hcond_eq
    · rename_i hbiv
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcond_eq
      obtain ⟨b, hlook, res, himp, rfl⟩ := hcond_eq
      rcases match_var_int_lit hpair with ⟨x', c', rfl, rfl, hp1⟩ | ⟨c', x', rfl, rfl, hp2⟩
      · cases hp1
        apply finish .EqualsInteger res hres rfl
        intro ρ _ _ hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hleft
        obtain ⟨i_b, n, hi_b, hlook_b, hsat⟩ := lookupIntBounds_holds hF.2.1 hlook
        rw [hix] at hi_b; cases hi_b
        rw [lowerTotalExpr_lit] at hright; cases hright
        refine ⟨.VCon (.Integer n), .VCon (.Integer c),
          ⟨2, by simp [steps, step, hlook_b]⟩, ⟨2, by simp [steps, step]⟩, ?_⟩
        rw [show [CekValue.VCon (.Integer c), .VCon (.Integer n)] =
            [Const.Integer c, .Integer n].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl, evalBuiltinConst_eqInt n c,
          IntBounds.impliesEq_sound hsat himp]
        rfl
      · cases hp2
        apply finish .EqualsInteger res hres rfl
        intro ρ _ _ hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hright
        obtain ⟨i_b, n, hi_b, hlook_b, hsat⟩ := lookupIntBounds_holds hF.2.1 hlook
        rw [hix] at hi_b; cases hi_b
        rw [lowerTotalExpr_lit] at hleft; cases hleft
        refine ⟨.VCon (.Integer c), .VCon (.Integer n),
          ⟨2, by simp [steps, step]⟩, ⟨2, by simp [steps, step, hlook_b]⟩, ?_⟩
        rw [show [CekValue.VCon (.Integer n), .VCon (.Integer c)] =
            [Const.Integer n, .Integer c].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl, evalBuiltinConst_eqInt c n]
        have hcomm : (c == n) = (n == c) := by
          cases h1 : (c == n) <;> cases h2 : (n == c)
          · rfl
          · rw [beq_iff_eq] at h2; rw [h2, beq_self_eq_true] at h1; cases h1
          · rw [beq_iff_eq] at h1; rw [h1, beq_self_eq_true] at h2; cases h2
          · rfl
        rw [hcomm, IntBounds.impliesEq_sound hsat himp]
        rfl
    · cases hcond_eq
  | LessThanInteger =>
    dsimp only at hsimp
    rcases match_var_int_lit hsimp with ⟨x, c, rfl, rfl, hp1⟩ | ⟨c, x, rfl, rfl, hp2⟩
    · split at hp1
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp1
        obtain ⟨b, hlook, res, himp, rfl⟩ := hp1
        apply finish .LessThanInteger res hres rfl
        intro ρ henv hlen hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hleft
        obtain ⟨n, hlook', hok_n⟩ := var_lookup_of_boundedIntVal hF.1 hd hcond.2 hix hlen henv
        obtain ⟨i_b, n', hi_b, hlook_b, hsat⟩ := lookupIntBounds_holds hF.2.1 hlook
        rw [hix] at hi_b; cases hi_b
        rw [hlook'] at hlook_b; cases hlook_b
        rw [lowerTotalExpr_lit] at hright; cases hright
        refine ⟨.VCon (.Integer n), .VCon (.Integer c),
          ⟨2, by simp [steps, step, hlook']⟩, ⟨2, by simp [steps, step]⟩, ?_⟩
        rw [show [CekValue.VCon (.Integer c), .VCon (.Integer n)] =
            [Const.Integer c, .Integer n].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl,
          evalBuiltinConst_lt n c hok_n (cIntegerOk_of_natAbs_lt sv c hcond.1),
          IntBounds.impliesLtVarLit_sound hsat himp]
        rfl
      · cases hp1
    · split at hp2
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp2
        obtain ⟨b, hlook, res, himp, rfl⟩ := hp2
        apply finish .LessThanInteger res hres rfl
        intro ρ henv hlen hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hright
        obtain ⟨n, hlook', hok_n⟩ := var_lookup_of_boundedIntVal hF.1 hd hcond.2 hix hlen henv
        obtain ⟨i_b, n', hi_b, hlook_b, hsat⟩ := lookupIntBounds_holds hF.2.1 hlook
        rw [hix] at hi_b; cases hi_b
        rw [hlook'] at hlook_b; cases hlook_b
        rw [lowerTotalExpr_lit] at hleft; cases hleft
        refine ⟨.VCon (.Integer c), .VCon (.Integer n),
          ⟨2, by simp [steps, step]⟩, ⟨2, by simp [steps, step, hlook']⟩, ?_⟩
        rw [show [CekValue.VCon (.Integer n), .VCon (.Integer c)] =
            [Const.Integer n, .Integer c].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl,
          evalBuiltinConst_lt c n (cIntegerOk_of_natAbs_lt sv c hcond.1) hok_n,
          IntBounds.impliesLtLitVar_sound hsat himp]
        rfl
      · cases hp2
  | LessThanEqualsInteger =>
    dsimp only at hsimp
    rcases match_var_int_lit hsimp with ⟨x, c, rfl, rfl, hp1⟩ | ⟨c, x, rfl, rfl, hp2⟩
    · split at hp1
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp1
        obtain ⟨b, hlook, res, himp, rfl⟩ := hp1
        apply finish .LessThanEqualsInteger res hres rfl
        intro ρ henv hlen hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hleft
        obtain ⟨n, hlook', hok_n⟩ := var_lookup_of_boundedIntVal hF.1 hd hcond.2 hix hlen henv
        obtain ⟨i_b, n', hi_b, hlook_b, hsat⟩ := lookupIntBounds_holds hF.2.1 hlook
        rw [hix] at hi_b; cases hi_b
        rw [hlook'] at hlook_b; cases hlook_b
        rw [lowerTotalExpr_lit] at hright; cases hright
        refine ⟨.VCon (.Integer n), .VCon (.Integer c),
          ⟨2, by simp [steps, step, hlook']⟩, ⟨2, by simp [steps, step]⟩, ?_⟩
        rw [show [CekValue.VCon (.Integer c), .VCon (.Integer n)] =
            [Const.Integer c, .Integer n].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl,
          evalBuiltinConst_le n c hok_n (cIntegerOk_of_natAbs_lt sv c hcond.1),
          IntBounds.impliesLeVarLit_sound hsat himp]
        rfl
      · cases hp1
    · split at hp2
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp2
        obtain ⟨b, hlook, res, himp, rfl⟩ := hp2
        apply finish .LessThanEqualsInteger res hres rfl
        intro ρ henv hlen hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hright
        obtain ⟨n, hlook', hok_n⟩ := var_lookup_of_boundedIntVal hF.1 hd hcond.2 hix hlen henv
        obtain ⟨i_b, n', hi_b, hlook_b, hsat⟩ := lookupIntBounds_holds hF.2.1 hlook
        rw [hix] at hi_b; cases hi_b
        rw [hlook'] at hlook_b; cases hlook_b
        rw [lowerTotalExpr_lit] at hleft; cases hleft
        refine ⟨.VCon (.Integer c), .VCon (.Integer n),
          ⟨2, by simp [steps, step]⟩, ⟨2, by simp [steps, step, hlook']⟩, ?_⟩
        rw [show [CekValue.VCon (.Integer n), .VCon (.Integer c)] =
            [Const.Integer n, .Integer c].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl,
          evalBuiltinConst_le c n (cIntegerOk_of_natAbs_lt sv c hcond.1) hok_n,
          IntBounds.impliesLeLitVar_sound hsat himp]
        rfl
      · cases hp2
  | EqualsByteString =>
    dsimp only at hsimp
    rw [Option.bind_eq_some_iff] at hsimp
    obtain ⟨⟨x, bs⟩, hpair, hcond_eq⟩ := hsimp
    split at hcond_eq
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [Option.map_eq_some_iff] at hcond_eq
      obtain ⟨res, himp, rfl⟩ := hcond_eq
      rcases match_var_bs_lit hpair with ⟨x', bs', rfl, rfl, hp1⟩ | ⟨bs', x', rfl, rfl, hp2⟩
      · cases hp1
        apply finish .EqualsByteString res hres rfl
        intro ρ henv hlen hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hleft
        obtain ⟨bs0, hlook0, hok0⟩ := var_lookup_of_boundedByteString hF.1 hd hcond.2 hix hlen henv
        obtain ⟨i_c, bs1, hi_c, hlook_c, heq_c⟩ := constFactsImpliesBS_sound hF.2.2 himp
        rw [hix] at hi_c; cases hi_c
        rw [hlook0] at hlook_c; cases hlook_c
        rw [lowerTotalExpr_lit] at hright; cases hright
        refine ⟨.VCon (.ByteString bs0), .VCon (.ByteString bs),
          ⟨2, by simp [steps, step, hlook0]⟩, ⟨2, by simp [steps, step]⟩, ?_⟩
        rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs0)] =
            [Const.ByteString bs, .ByteString bs0].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl,
          evalBuiltinConst_eqBS bs0 bs hok0 (cByteStringOk_of_size_le sv bs hcond.1),
          heq_c]
        rfl
      · cases hp2
        apply finish .EqualsByteString res hres rfl
        intro ρ henv hlen hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hright
        obtain ⟨bs0, hlook0, hok0⟩ := var_lookup_of_boundedByteString hF.1 hd hcond.2 hix hlen henv
        obtain ⟨i_c, bs1, hi_c, hlook_c, heq_c⟩ := constFactsImpliesBS_sound hF.2.2 himp
        rw [hix] at hi_c; cases hi_c
        rw [hlook0] at hlook_c; cases hlook_c
        rw [lowerTotalExpr_lit] at hleft; cases hleft
        refine ⟨.VCon (.ByteString bs), .VCon (.ByteString bs0),
          ⟨2, by simp [steps, step]⟩, ⟨2, by simp [steps, step, hlook0]⟩, ?_⟩
        rw [show [CekValue.VCon (.ByteString bs0), .VCon (.ByteString bs)] =
            [Const.ByteString bs0, .ByteString bs].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl,
          evalBuiltinConst_eqBS bs bs0 (cByteStringOk_of_size_le sv bs hcond.1) hok0]
        have hcomm : (bs == bs0) = (bs0 == bs) := by
          cases h1 : (bs == bs0) <;> cases h2 : (bs0 == bs)
          · rfl
          · have h2' := (byteArray_beq_iff_eq bs0 bs).mp h2
            rw [h2', (byteArray_beq_iff_eq bs bs).mpr rfl] at h1; cases h1
          · have h1' := (byteArray_beq_iff_eq bs bs0).mp h1
            rw [h1', (byteArray_beq_iff_eq bs0 bs0).mpr rfl] at h2; cases h2
          · rfl
        rw [hcomm, heq_c]; rfl
    · cases hcond_eq
  | EqualsString =>
    dsimp only at hsimp
    rw [Option.bind_eq_some_iff] at hsimp
    obtain ⟨⟨x, s⟩, hpair, hcond_eq⟩ := hsimp
    split at hcond_eq
    · simp only [Option.map_eq_some_iff] at hcond_eq
      obtain ⟨res, himp, rfl⟩ := hcond_eq
      rcases match_var_str_lit hpair with ⟨x', s', rfl, rfl, hp1⟩ | ⟨s', x', rfl, rfl, hp2⟩
      · cases hp1
        apply finish .EqualsString res hres rfl
        intro ρ _ _ hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hleft
        obtain ⟨i_c, s0, hi_c, hlook_c, heq_c⟩ := constFactsImpliesStr_sound hF.2.2 himp
        rw [hix] at hi_c; cases hi_c
        rw [lowerTotalExpr_lit] at hright; cases hright
        refine ⟨.VCon (.String s0), .VCon (.String s),
          ⟨2, by simp [steps, step, hlook_c]⟩, ⟨2, by simp [steps, step]⟩, ?_⟩
        rw [show [CekValue.VCon (.String s), .VCon (.String s0)] =
            [Const.String s, .String s0].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl, evalBuiltinConst_eqStr s0 s, heq_c]
        rfl
      · cases hp2
        apply finish .EqualsString res hres rfl
        intro ρ _ _ hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hright
        obtain ⟨i_c, s0, hi_c, hlook_c, heq_c⟩ := constFactsImpliesStr_sound hF.2.2 himp
        rw [hix] at hi_c; cases hi_c
        rw [lowerTotalExpr_lit] at hleft; cases hleft
        refine ⟨.VCon (.String s), .VCon (.String s0),
          ⟨2, by simp [steps, step]⟩, ⟨2, by simp [steps, step, hlook_c]⟩, ?_⟩
        rw [show [CekValue.VCon (.String s0), .VCon (.String s)] =
            [Const.String s0, .String s].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl, evalBuiltinConst_eqStr s s0]
        have hcomm : (s == s0) = (s0 == s) := by
          cases h1 : (s == s0) <;> cases h2 : (s0 == s)
          · rfl
          · rw [beq_iff_eq] at h2; rw [h2, beq_self_eq_true] at h1; cases h1
          · rw [beq_iff_eq] at h1; rw [h1, beq_self_eq_true] at h2; cases h2
          · rfl
        rw [hcomm, heq_c]
        rfl
    · cases hcond_eq
  | EqualsData =>
    dsimp only at hsimp
    rw [Option.bind_eq_some_iff] at hsimp
    obtain ⟨⟨x, d⟩, hpair, hcond_eq⟩ := hsimp
    split at hcond_eq
    · simp only [Option.map_eq_some_iff] at hcond_eq
      obtain ⟨res, himp, rfl⟩ := hcond_eq
      rcases match_var_data_lit hpair with ⟨x', d', rfl, rfl, hp1⟩ | ⟨d', x', rfl, rfl, hp2⟩
      · cases hp1
        apply finish .EqualsData res hres rfl
        intro ρ _ _ hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hleft
        obtain ⟨i_c, d0, hi_c, hlook_c, heq_c⟩ := constFactsImpliesData_sound hF.2.2 himp
        rw [hix] at hi_c; cases hi_c
        rw [lowerTotalExpr_lit] at hright; cases hright
        refine ⟨.VCon (.Data d0), .VCon (.Data d),
          ⟨2, by simp [steps, step, hlook_c]⟩, ⟨2, by simp [steps, step]⟩, ?_⟩
        rw [show [CekValue.VCon (.Data d), .VCon (.Data d0)] =
            [Const.Data d, .Data d0].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl, evalBuiltinConst_eqData d0 d, heq_c]
        rfl
      · cases hp2
        apply finish .EqualsData res hres rfl
        intro ρ _ _ hF
        obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some hright
        obtain ⟨i_c, d0, hi_c, hlook_c, heq_c⟩ := constFactsImpliesData_sound hF.2.2 himp
        rw [hix] at hi_c; cases hi_c
        rw [lowerTotalExpr_lit] at hleft; cases hleft
        refine ⟨.VCon (.Data d), .VCon (.Data d0),
          ⟨2, by simp [steps, step]⟩, ⟨2, by simp [steps, step, hlook_c]⟩, ?_⟩
        rw [show [CekValue.VCon (.Data d0), .VCon (.Data d)] =
            [Const.Data d0, .Data d].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl, evalBuiltinConst_eqData d d0]
        have hcomm : (d == d0) = (d0 == d) := by
          cases h1 : (d == d0) <;> cases h2 : (d0 == d)
          · rfl
          · have h2' := (data_beq_iff_eq d0 d).mp h2
            rw [h2', (data_beq_iff_eq d d).mpr rfl] at h1; cases h1
          · have h1' := (data_beq_iff_eq d d0).mp h1
            rw [h1', (data_beq_iff_eq d0 d0).mpr rfl] at h2; cases h2
          · rfl
        rw [hcomm, heq_c]; rfl
    · cases hcond_eq
  | _ => simp at hsimp

theorem rewriteApp_bbrel (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) (e : Expr) :
    BBRel Γ ib cf e (rewriteApp Γ ib cf e) := by
  unfold rewriteApp
  cases e with
  | App f right =>
    cases f with
    | App cmp left =>
      dsimp only
      cases hs : simplifyComparison Γ ib cf cmp left right with
      | none => exact BBRel.refl _ _ _ _
      | some out => exact simplifyComparison_bbrel hs
    | _ => exact BBRel.refl _ _ _ _
  | _ => exact BBRel.refl _ _ _ _

/-! ## Rules 1 & 2 Soundness: `matchCaseScrutinee` & `Case` Branch Refinement -/

theorem matchCaseScrutinee_sound {Γ : List (VarId × Expr)} {scrut : Expr}
    {ref : CaseBranchRefinement} (hm : matchCaseScrutinee Γ scrut = some ref)
    {env : List VarId} {ρ : CekEnv} {tscrut : Term} {bv : Bool}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env scrut = some tscrut)
    (hv : Halts ρ tscrut (.VCon (.Bool bv))) :
    match ref with
    | .intCmp x falseDelta trueDelta =>
      ∃ ix : Nat, ∃ n : Int,
        envLookupT env x = some ix ∧ ρ.lookup (ix + 1) = some (.VCon (.Integer n)) ∧
        (if bv then trueDelta else falseDelta).satisfies n
    | .constEq x c =>
      ConstFactHolds (x, bv, c) env ρ := by
  cases scrut with
  | App f right =>
    cases f with
    | App cmp left =>
      unfold matchCaseScrutinee at hm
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
      | EqualsByteString =>
        obtain ⟨vl, vr, hvl, hvr, heval⟩ :=
          eval_binary_builtin_app hres rfl hfacts hd hcmp hleft hright hv
        dsimp only at hm
        rcases match_var_bs_lit hm with ⟨x, bs, rfl, rfl, hp⟩ | ⟨bs, x, rfl, rfl, hp⟩
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hleft hvl
          rw [lowerTotalExpr_lit] at hright; cases hright
          rw [halts_constant hvr] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | ByteString bs0 =>
            dsimp [evalBuiltinConst] at hc
            split at hc <;> cases hc
            refine ⟨ix, hix, bs0, hlook, ?_⟩
            cases hbeq : (bs0 == bs)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro heq; subst heq
              have ht : (bs0 == bs0) = true := (byteArray_beq_iff_eq bs0 bs0).mpr rfl
              rw [ht] at hbeq; cases hbeq
            · simp only [↓reduceIte]; exact (byteArray_beq_iff_eq _ _).mp hbeq
          | _ => cases hc
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hright hvr
          rw [lowerTotalExpr_lit] at hleft; cases hleft
          rw [halts_constant hvl] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough_left (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | ByteString bs0 =>
            dsimp [evalBuiltinConst] at hc
            split at hc <;> cases hc
            refine ⟨ix, hix, bs0, hlook, ?_⟩
            cases hbeq : (bs == bs0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro heq; subst heq
              have ht : (bs0 == bs0) = true := (byteArray_beq_iff_eq bs0 bs0).mpr rfl
              rw [ht] at hbeq; cases hbeq
            · simp only [↓reduceIte]; exact ((byteArray_beq_iff_eq _ _).mp hbeq).symm
          | _ => cases hc
      | EqualsString =>
        obtain ⟨vl, vr, hvl, hvr, heval⟩ :=
          eval_binary_builtin_app hres rfl hfacts hd hcmp hleft hright hv
        dsimp only at hm
        rcases match_var_str_lit hm with ⟨x, s, rfl, rfl, hp⟩ | ⟨s, x, rfl, rfl, hp⟩
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hleft hvl
          rw [lowerTotalExpr_lit] at hright; cases hright
          rw [halts_constant hvr] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | String s0 =>
            dsimp [evalBuiltinConst] at hc; cases hc
            refine ⟨ix, hix, s0, hlook, ?_⟩
            cases hbeq : (s0 == s)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro heq; subst heq; simp at hbeq
            · simp only [↓reduceIte]; exact beq_iff_eq.mp hbeq
          | _ => cases hc
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hright hvr
          rw [lowerTotalExpr_lit] at hleft; cases hleft
          rw [halts_constant hvl] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough_left (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | String s0 =>
            dsimp [evalBuiltinConst] at hc; cases hc
            refine ⟨ix, hix, s0, hlook, ?_⟩
            cases hbeq : (s == s0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro heq; subst heq; simp at hbeq
            · simp only [↓reduceIte]; exact (beq_iff_eq.mp hbeq).symm
          | _ => cases hc
      | EqualsData =>
        obtain ⟨vl, vr, hvl, hvr, heval⟩ :=
          eval_binary_builtin_app hres rfl hfacts hd hcmp hleft hright hv
        dsimp only at hm
        rcases match_var_data_lit hm with ⟨x, d, rfl, rfl, hp⟩ | ⟨d, x, rfl, rfl, hp⟩
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hleft hvl
          rw [lowerTotalExpr_lit] at hright; cases hright
          rw [halts_constant hvr] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Data d0 =>
            dsimp [evalBuiltinConst] at hc; cases hc
            refine ⟨ix, hix, d0, hlook, ?_⟩
            cases hbeq : (d0 == d)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro heq; subst heq
              have ht : (d0 == d0) = true := (data_beq_iff_eq d0 d0).mpr rfl
              rw [ht] at hbeq; cases hbeq
            · simp only [↓reduceIte]; exact (data_beq_iff_eq _ _).mp hbeq
          | _ => cases hc
        · split at hp <;> cases hp
          obtain ⟨ix, hix, hlook⟩ := var_eval x hright hvr
          rw [lowerTotalExpr_lit] at hleft; cases hleft
          rw [halts_constant hvl] at heval
          obtain ⟨c0, c3, rfl, hc3, hc⟩ :=
            evalBuiltin_vcon_of_not_passthrough_left (fun _ => rfl) heval
          cases hc3
          cases c0 with
          | Data d0 =>
            dsimp [evalBuiltinConst] at hc; cases hc
            refine ⟨ix, hix, d0, hlook, ?_⟩
            cases hbeq : (d == d0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              intro heq; subst heq
              have ht : (d0 == d0) = true := (data_beq_iff_eq d0 d0).mpr rfl
              rw [ht] at hbeq; cases hbeq
            · simp only [↓reduceIte]; exact ((data_beq_iff_eq _ _).mp hbeq).symm
          | _ => cases hc
      | _ => simp at hm
    | _ => simp [matchCaseScrutinee] at hm
  | _ => simp [matchCaseScrutinee] at hm

theorem matchCaseScrutinee_returns_bool {Γ : List (VarId × Expr)} {scrut : Expr}
    {ref : CaseBranchRefinement} (hm : matchCaseScrutinee Γ scrut = some ref)
    {env : List VarId} {ρ : CekEnv} {tscrut : Term} {v : CekValue}
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env scrut = some tscrut) (hv : Halts ρ tscrut v) :
    ∃ bv : Bool, v = .VCon (.Bool bv) := by
  cases scrut with
  | App f right =>
    cases f with
    | App cmp left =>
      unfold matchCaseScrutinee at hm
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
    | _ => simp [matchCaseScrutinee] at hm
  | _ => simp [matchCaseScrutinee] at hm

theorem case_branch1_bbrel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {scrut falseAlt falseAlt' : Expr}
    {ref : CaseBranchRefinement} (hm : matchCaseScrutinee Γ scrut = some ref)
    (hfalse : BBRel Γ
      (match ref with
        | .intCmp x falseDelta _ => refineIntBounds x falseDelta ib
        | .constEq _ _ => ib)
      (match ref with
        | .intCmp _ _ _ => cf
        | .constEq x c => (x, false, c) :: cf)
      falseAlt falseAlt') :
    BBRel Γ ib cf (.Case scrut [falseAlt]) (.Case scrut [falseAlt']) := by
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
    obtain ⟨bv, rfl⟩ := matchCaseScrutinee_returns_bool hm hF.1 hd htscrut hv
    cases bv
    · have hsnd := matchCaseScrutinee_sound hm hF.1 hd htscrut hv
      have h1 : steps 1 (.ret (.caseScrutinee [tfalse] ρ :: π) (.VCon (.Bool false))) =
          .compute π ρ tfalse := by simp [steps, step, constToTagAndFields]
      have h2 : steps 1 (.ret (.caseScrutinee [tfalse'] ρ :: π) (.VCon (.Bool false))) =
          .compute π ρ tfalse' := by simp [steps, step, constToTagAndFields]
      refine obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ ?_
      cases ref with
      | intCmp x fd td =>
        exact hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.1.refine hsnd, hF.2.2⟩
      | constEq x c0 =>
        exact hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.1, hF.2.2.add hsnd⟩
    · have h1 : steps 1 (.ret (.caseScrutinee [tfalse] ρ :: π) (.VCon (.Bool true))) = .error := by
        simp [steps, step, constToTagAndFields]
      have h2 : steps 1 (.ret (.caseScrutinee [tfalse'] ρ :: π) (.VCon (.Bool true))) = .error := by
        simp [steps, step, constToTagAndFields]
      exact obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ (obsRefines_refl _)

theorem case_branch2_bbrel {Γ : List (VarId × Expr)} {ib : List (VarId × IntBounds)}
    {cf : List (VarId × Bool × Const)} {scrut falseAlt falseAlt' trueAlt trueAlt' : Expr}
    {ref : CaseBranchRefinement} (hm : matchCaseScrutinee Γ scrut = some ref)
    (hfalse : BBRel Γ
      (match ref with
        | .intCmp x falseDelta _ => refineIntBounds x falseDelta ib
        | .constEq _ _ => ib)
      (match ref with
        | .intCmp _ _ _ => cf
        | .constEq x c => (x, false, c) :: cf)
      falseAlt falseAlt')
    (htrue : BBRel Γ
      (match ref with
        | .intCmp x _ trueDelta => refineIntBounds x trueDelta ib
        | .constEq _ _ => ib)
      (match ref with
        | .intCmp _ _ _ => cf
        | .constEq x c => (x, true, c) :: cf)
      trueAlt trueAlt') :
    BBRel Γ ib cf (.Case scrut [falseAlt, trueAlt]) (.Case scrut [falseAlt', trueAlt']) := by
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
        cases ref with
        | intCmp x fd td =>
          exact hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.1.refine hsnd, hF.2.2⟩
        | constEq x c0 =>
          exact hrfalse ρ π henv hlen hπ ⟨hF.1, hF.2.1, hF.2.2.add hsnd⟩
      · have h1 : steps 1 (.ret (.caseScrutinee [tfalse, ttrue] ρ :: π) (.VCon (.Bool true))) =
            .compute π ρ ttrue := by simp [steps, step, constToTagAndFields]
        have h2 : steps 1 (.ret (.caseScrutinee [tfalse', ttrue'] ρ :: π) (.VCon (.Bool true))) =
            .compute π ρ ttrue' := by simp [steps, step, constToTagAndFields]
        refine obsRefines_of_reaches ⟨1, h1⟩ ⟨1, h2⟩ ?_
        cases ref with
        | intCmp x fd td =>
          exact hrtrue ρ π henv hlen hπ ⟨hF.1, hF.2.1.refine hsnd, hF.2.2⟩
        | constEq x c0 =>
          exact hrtrue ρ π henv hlen hπ ⟨hF.1, hF.2.1, hF.2.2.add hsnd⟩

/-! ## Freshness Preservation and Walk Soundness -/

omit sv in
private theorem option_map_boolLit_fresh {α : Type _} (x : Option α) (f : α → Option Bool)
    {out : Expr} (h : (x.bind fun a => (f a).map boolLit) = some out) (avoid : List VarId) :
    freshIn avoid out = true := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, bv, _, rfl⟩ := h; simp [freshIn, boolLit]

omit sv in
theorem rewriteApp_fresh (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) (e : Expr) (avoid : List VarId)
    (h : freshIn avoid e = true) : freshIn avoid (rewriteApp Γ ib cf e) = true := by
  unfold rewriteApp
  cases e with
  | App f right =>
    cases f with
    | App cmp left =>
      dsimp only
      cases hs : simplifyComparison Γ ib cf cmp left right with
      | none => exact h
      | some out =>
        unfold simplifyComparison at hs
        cases hres : resolveHead 64 Γ cmp with
        | Builtin bf =>
          rw [hres] at hs
          cases bf with
          | EqualsInteger =>
            dsimp only at hs
            rw [Option.bind_eq_some_iff] at hs
            obtain ⟨⟨x, c⟩, _, hcond_eq⟩ := hs
            split at hcond_eq
            · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcond_eq
              obtain ⟨_, _, _, _, rfl⟩ := hcond_eq; simp [freshIn, boolLit]
            · cases hcond_eq
          | LessThanInteger | LessThanEqualsInteger =>
            dsimp only at hs
            split at hs
            · split at hs
              · exact option_map_boolLit_fresh _ _ hs avoid
              · cases hs
            · split at hs
              · exact option_map_boolLit_fresh _ _ hs avoid
              · cases hs
            · cases hs
          | EqualsByteString =>
            dsimp only at hs
            rw [Option.bind_eq_some_iff] at hs
            obtain ⟨⟨x, bs⟩, _, hcond_eq⟩ := hs
            split at hcond_eq
            · simp only [Option.map_eq_some_iff] at hcond_eq
              obtain ⟨_, _, rfl⟩ := hcond_eq; simp [freshIn, boolLit]
            · cases hcond_eq
          | EqualsString | EqualsData =>
            dsimp only at hs
            rw [Option.bind_eq_some_iff] at hs
            obtain ⟨⟨x, _⟩, _, hcond_eq⟩ := hs
            split at hcond_eq
            · simp only [Option.map_eq_some_iff] at hcond_eq
              obtain ⟨_, _, rfl⟩ := hcond_eq; simp [freshIn, boolLit]
            · cases hcond_eq
          | _ => simp at hs
        | _ => rw [hres] at hs; cases hs
    | _ => exact h
  | _ => exact h

omit sv in
private theorem attach_map_eq {α β : Type _} (f : α → β) (xs : List α)
    (g : {x : α // x ∈ xs} → β) (hg : ∀ a h, g ⟨a, h⟩ = f a) :
    xs.attach.map g = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, hg x (.head _), List.map_map]
    congr 1
    exact ih (fun ⟨a, ha⟩ => g ⟨a, .tail _ ha⟩) (fun a ha => hg a (.tail _ ha))

omit sv in
mutual
  theorem walk_fresh : ∀ (e : Expr) (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (cf : List (VarId × Bool × Const)) (avoid : List VarId),
      freshIn avoid e = true → freshIn avoid (walk Γ ib cf e) = true
    | .Var _, _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Lit _, _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Builtin _, _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Error, _, _, _, _, h => by rw [walk.eq_def]; exact h
    | .Lam x b, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, walk_fresh b _ _ _ (x :: avoid) h.2⟩
    | .Fix f b, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, walk_fresh b _ _ _ (f :: avoid) h.2⟩
    | .App f a, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      apply rewriteApp_fresh
      simp only [freshIn, Bool.and_eq_true] at h ⊢
      exact ⟨walk_fresh f Γ ib cf avoid h.1, walk_fresh a Γ ib cf avoid h.2⟩
    | .Force b, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn] at h ⊢
      exact walk_fresh b Γ ib cf avoid h
    | .Delay b, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]
      simp only [freshIn] at h ⊢
      exact walk_fresh b Γ ib cf avoid h
    | .Constr tag fields, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn] at h ⊢
      exact walkList_fresh fields Γ ib cf avoid h
    | .Let bindings body, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      exact walkBindings_fresh body (fun Γ' ib' cf' av h' => walk_fresh body Γ' ib' cf' av h')
        bindings Γ ib cf avoid h
    | .Case scrut alts, Γ, ib, cf, avoid, h => by
      rw [walk.eq_def]; dsimp only
      simp only [freshIn, Bool.and_eq_true] at h
      have hs := walk_fresh scrut Γ ib cf avoid h.1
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
            exact ⟨hs, walk_fresh falseAlt _ _ _ avoid h.2⟩
          · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
            exact ⟨hs, walk_fresh falseAlt _ _ _ avoid h.2⟩
          · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
            exact ⟨hs, walk_fresh falseAlt _ _ _ avoid h.2⟩
        | cons trueAlt rest2 =>
          cases rest2 with
          | nil =>
            simp only [freshInList, Bool.and_eq_true, Bool.and_true] at h
            dsimp only
            split
            · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hs, walk_fresh falseAlt _ _ _ avoid h.2.1, walk_fresh trueAlt _ _ _ avoid h.2.2⟩
            · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hs, walk_fresh falseAlt _ _ _ avoid h.2.1, walk_fresh trueAlt _ _ _ avoid h.2.2⟩
            · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hs, walk_fresh falseAlt _ _ _ avoid h.2.1, walk_fresh trueAlt _ _ _ avoid h.2.2⟩
          | cons a2 rest3 =>
            simp only [freshIn, Bool.and_eq_true]
            exact ⟨hs, walkList_fresh (falseAlt :: trueAlt :: a2 :: rest3) Γ ib cf avoid h.2⟩
  termination_by e => (exprSize e, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (apply Prod.Lex.left; have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  theorem walkList_fresh : ∀ (alts : List Expr) (Γ : List (VarId × Expr))
      (ib : List (VarId × IntBounds)) (cf : List (VarId × Bool × Const)) (avoid : List VarId),
      freshInList avoid alts = true → freshInList avoid (walkList Γ ib cf alts) = true
    | [], _, _, _, _, h => by unfold walkList; exact h
    | alt :: rest, Γ, ib, cf, avoid, h => by
      rw [walkList]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      simp only [freshInList, Bool.and_eq_true] at h ⊢
      exact ⟨walk_fresh alt Γ ib cf avoid h.1, walkList_fresh rest Γ ib cf avoid h.2⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by simp only [exprSizeList]; omega
         rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  theorem walkBindings_fresh (body : Expr)
      (hb : ∀ Γ' ib' cf' av, freshIn av body = true → freshIn av (walk Γ' ib' cf' body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (ib : List (VarId × IntBounds)) (cf : List (VarId × Bool × Const)) (avoid : List VarId),
        freshIn avoid (.Let bindings body) = true →
        freshIn avoid (if (walkBindings Γ ib cf bindings).1.isEmpty then
          walk (walkBindings Γ ib cf bindings).2.1 (walkBindings Γ ib cf bindings).2.2.1
            (walkBindings Γ ib cf bindings).2.2.2 body
        else .Let (walkBindings Γ ib cf bindings).1
          (walk (walkBindings Γ ib cf bindings).2.1 (walkBindings Γ ib cf bindings).2.2.1
            (walkBindings Γ ib cf bindings).2.2.2 body)) = true
    | [], Γ, ib, cf, avoid, h => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [freshIn_let_nil] at h
      exact hb Γ ib cf avoid h
    | (x, rhs, er) :: rest, Γ, ib, cf, avoid, h => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [freshIn_let_cons, freshIn_let_single] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨⟨hfr, hx⟩, hrest⟩ := h
      have hr' := walk_fresh rhs Γ ib cf avoid hfr
      let Γ1 := dropEnvFact x Γ
      let ib1 := dropIntBounds x ib
      let cf1 := dropConstFacts x cf
      let Γ' := (x, walk Γ ib cf rhs) :: Γ1
      let ib' := match seedBindingIntBounds Γ1 ib1 (walk Γ ib cf rhs) with
        | some b => (x, b) :: ib1
        | none => ib1
      have ih := walkBindings_fresh body hb rest Γ' ib' cf1 (x :: avoid) hrest
      refine ⟨⟨hr', hx⟩, ?_⟩
      change freshIn (x :: avoid) (Expr.Let (walkBindings Γ' ib' cf1 rest).1
        (walk (walkBindings Γ' ib' cf1 rest).2.1
          (walkBindings Γ' ib' cf1 rest).2.2.1
          (walkBindings Γ' ib' cf1 rest).2.2.2 body)) = true
      cases hres : (walkBindings Γ' ib' cf1 rest).1 with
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

theorem listRel_bb_refl (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
    (cf : List (VarId × Bool × Const)) :
    ∀ (as : List Expr), ListRel (BBRel Γ ib cf) as as
  | [] => trivial
  | a :: as => ⟨BBRel.refl Γ ib cf a, listRel_bb_refl Γ ib cf as⟩

set_option linter.unusedVariables false in
mutual
  theorem walk_bbrel :
      ∀ (e : Expr) (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
        (cf : List (VarId × Bool × Const)),
        BBRel Γ ib cf e (walk Γ ib cf e)
    | .Var _, _, _, _ => by rw [walk.eq_def]; exact BBRel.refl _ _ _ _
    | .Lit _, _, _, _ => by rw [walk.eq_def]; exact BBRel.refl _ _ _ _
    | .Builtin _, _, _, _ => by rw [walk.eq_def]; exact BBRel.refl _ _ _ _
    | .Error, _, _, _ => by rw [walk.eq_def]; exact BBRel.refl _ _ _ _
    | .Lam x b, Γ, ib, cf => by
      rw [walk.eq_def]
      exact BBRel.lam_drop (walk_bbrel b _ _ _)
    | .Fix f b, Γ, ib, cf => by
      rw [walk.eq_def]
      cases b with
      | Lam x inner =>
        dsimp only
        rw [walk.eq_def]
        dsimp only
        exact BBRel.fix_lam_drop (walk_bbrel inner _ _ _)
      | _ =>
        intro env t _ _ _ _ hlow
        rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
        cases hlow
    | .App f a, Γ, ib, cf => by
      rw [walk.eq_def]; dsimp only
      have hf := walk_bbrel f Γ ib cf
      have ha := walk_bbrel a Γ ib cf
      refine (BBRel.app hf ha).trans (rewriteApp_bbrel Γ ib cf _) ?_
      intro env hfr
      simp only [freshIn, Bool.and_eq_true] at hfr ⊢
      exact ⟨walk_fresh f Γ ib cf env hfr.1, walk_fresh a Γ ib cf env hfr.2⟩
    | .Force b, Γ, ib, cf => by
      rw [walk.eq_def]
      exact (walk_bbrel b Γ ib cf).force
    | .Delay b, Γ, ib, cf => by
      rw [walk.eq_def]
      exact (walk_bbrel b Γ ib cf).delay
    | .Constr tag fields, Γ, ib, cf => by
      rw [walk.eq_def]; dsimp only
      exact BBRel.constr (walkList_bbrel Γ ib cf fields (fun c hc => by
        have _hlt := exprSize_lt_of_mem hc
        exact walk_bbrel c Γ ib cf))
    | .Let bindings body, Γ, ib, cf => by
      rw [walk.eq_def]
      exact walkBindings_bbrel body (fun Γ' ib' cf' => walk_bbrel body Γ' ib' cf')
        bindings Γ ib cf
    | .Case scrut alts, Γ, ib, cf => by
      rw [walk.eq_def]; dsimp only
      have hs := walk_bbrel scrut Γ ib cf
      have hcase_sc : BBRel Γ ib cf (.Case scrut alts) (.Case (walk Γ ib cf scrut) alts) :=
        BBRel.case hs (listRel_bb_refl Γ ib cf alts)
      have hfr_sc : ∀ env, freshIn env (.Case scrut alts) = true →
          freshIn env (.Case (walk Γ ib cf scrut) alts) = true := by
        intro env hfr
        simp only [freshIn, Bool.and_eq_true] at hfr ⊢
        exact ⟨walk_fresh scrut Γ ib cf env hfr.1, hfr.2⟩
      cases alts with
      | nil =>
        exact hcase_sc.trans (BBRel.case (BBRel.refl _ _ _ _)
          (walkList_bbrel Γ ib cf [] (fun _ h => by cases h))) hfr_sc
      | cons falseAlt rest =>
        cases rest with
        | nil =>
          dsimp only
          split
          · rename_i x fd td hm
            exact hcase_sc.trans (case_branch1_bbrel hm
              (walk_bbrel falseAlt Γ (refineIntBounds x fd ib) cf)) hfr_sc
          · rename_i x c hm
            exact hcase_sc.trans (case_branch1_bbrel hm
              (walk_bbrel falseAlt Γ ib ((x, false, c) :: cf))) hfr_sc
          · exact hcase_sc.trans (BBRel.case (BBRel.refl _ _ _ _)
              ⟨walk_bbrel falseAlt Γ ib cf, trivial⟩) hfr_sc
        | cons trueAlt rest2 =>
          cases rest2 with
          | nil =>
            dsimp only
            split
            · rename_i x fd td hm
              exact hcase_sc.trans (case_branch2_bbrel hm
                (walk_bbrel falseAlt Γ (refineIntBounds x fd ib) cf)
                (walk_bbrel trueAlt Γ (refineIntBounds x td ib) cf)) hfr_sc
            · rename_i x c hm
              exact hcase_sc.trans (case_branch2_bbrel hm
                (walk_bbrel falseAlt Γ ib ((x, false, c) :: cf))
                (walk_bbrel trueAlt Γ ib ((x, true, c) :: cf))) hfr_sc
            · exact hcase_sc.trans (BBRel.case (BBRel.refl _ _ _ _)
                ⟨walk_bbrel falseAlt Γ ib cf, walk_bbrel trueAlt Γ ib cf, trivial⟩) hfr_sc
          | cons a2 rest3 =>
            exact hcase_sc.trans (BBRel.case (BBRel.refl _ _ _ _)
              (walkList_bbrel Γ ib cf (falseAlt :: trueAlt :: a2 :: rest3) (fun a ha => by
                have _hlt := exprSize_lt_of_mem ha
                exact walk_bbrel a Γ ib cf))) hfr_sc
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

  theorem walkList_bbrel (Γ : List (VarId × Expr)) (ib : List (VarId × IntBounds))
      (cf : List (VarId × Bool × Const)) :
      ∀ (alts : List Expr), (∀ alt ∈ alts, BBRel Γ ib cf alt (walk Γ ib cf alt)) →
        ListRel (BBRel Γ ib cf) alts (walkList Γ ib cf alts)
    | [], _ => by rw [walkList]; trivial
    | alt :: rest, h => by
      rw [walkList]
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      exact ⟨h alt (.head _), walkList_bbrel Γ ib cf rest (fun a ha => h a (.tail _ ha))⟩
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by exact Prod.Lex.left _ _ hrest

  theorem walkBindings_bbrel (body : Expr)
      (hb : ∀ Γ' ib' cf', BBRel Γ' ib' cf' body (walk Γ' ib' cf' body)) :
      ∀ (bindings : List (VarId × Expr × Bool)) (Γ : List (VarId × Expr))
        (ib : List (VarId × IntBounds)) (cf : List (VarId × Bool × Const)),
        BBRel Γ ib cf (.Let bindings body)
          (if (walkBindings Γ ib cf bindings).1.isEmpty then
            walk (walkBindings Γ ib cf bindings).2.1
              (walkBindings Γ ib cf bindings).2.2.1
              (walkBindings Γ ib cf bindings).2.2.2 body
           else
            .Let (walkBindings Γ ib cf bindings).1
              (walk (walkBindings Γ ib cf bindings).2.1
                (walkBindings Γ ib cf bindings).2.2.1
                (walkBindings Γ ib cf bindings).2.2.2 body))
    | [], Γ, ib, cf => by
      rw [walkBindings]
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact BBRel.let_nil (hb Γ ib cf)
    | (x, rhs, er) :: rest, Γ, ib, cf => by
      rw [walkBindings]
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hr := walk_bbrel rhs Γ ib cf
      let Γ1 := dropEnvFact x Γ
      let ib1 := dropIntBounds x ib
      let cf1 := dropConstFacts x cf
      let Γ' := (x, walk Γ ib cf rhs) :: Γ1
      let ib' := match seedBindingIntBounds Γ1 ib1 (walk Γ ib cf rhs) with
        | some b => (x, b) :: ib1
        | none => ib1
      have ih := walkBindings_bbrel body hb rest Γ' ib' cf1
      have hbody : BBRel Γ' ib' cf1 (.Let rest body)
          (.Let (walkBindings Γ' ib' cf1 rest).1
            (walk (walkBindings Γ' ib' cf1 rest).2.1
              (walkBindings Γ' ib' cf1 rest).2.2.1
              (walkBindings Γ' ib' cf1 rest).2.2.2 body)) := by
        cases hres : (walkBindings Γ' ib' cf1 rest).1 with
        | nil =>
          simp only [hres, List.isEmpty_nil, ↓reduceIte] at ih
          exact ih.congr_right (fun env => lowerTotalExpr_let_nil env _)
        | cons hd tl =>
          simp only [hres, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ih
          exact ih
      exact (BBRel.let_single_seed hr hbody).congr_left
        (fun env => lowerTotalExpr_let_cons env _ _ _)
        (fun avoid => freshIn_let_cons avoid _ _ _) |>.congr_right
        (fun env => lowerTotalExpr_let_cons env _ _ _)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.Verified.ShapeFacts.BranchBounds
end

namespace Moist.Verified.BranchBounds

open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.BranchBounds
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.BranchBounds

theorem simplifyBranchBounds_refines [sv : Moist.CEK.SemVariant] (e : Moist.MIR.Expr) :
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.simplifyBranchBounds e) := by
  refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
  unfold Moist.MIR.Advanced.simplifyBranchBounds
  dsimp only
  split
  · rename_i hws
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (walk_bbrel _ [] [] []).to_factRel
  · exact mirCtxRefines_refl _

end Moist.Verified.BranchBounds
