import Lean
import Moist.MIR.Optimize.Advanced.ExpModAlgebra
import Moist.Verified.IntegerMulDivSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Modular Exponentiation Algebraic Simplification (`simplifyExpMod`)

Proves `Moist.Verified.ExpModAlgebra.simplifyExpMod_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyExpMod e)`
across every semantics variant (`C` and `E`):

1. `boundedByteString_univ_sound`, `universalBoundedInt64_sound`,
   `isBoundedBSLength_sound`, and `knownPosBoundedInt_sound`.
2. Builtin evaluation identities for `ExpModInteger` and `ModInteger`
   (including `modPow` and `modInverse`/`extGcd` algebraic lemmas).
3. `FactRel` soundness for Rules 1–6 (`expModRule6Rewrite_factRel`,
   `expModBasicRewrite_factRel`, `expModRewrite_factRel`), freshness preservation
   (`expModWalk_fresh`), and top-level `simplifyExpMod_refines`.
-/

namespace Moist.Verified.ShapeFacts.ExpModAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ExpModAlgebra
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedByteString)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (BoundedStringValue boundedString_sound ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)

/-! ## `expModBound` and variant-universal integer bounds -/

section Threshold
set_option exponentiation.threshold 300000

omit sv in
theorem one_le_expModBound : (1 : Int) ≤ expModBound := by
  unfold expModBound
  have hpow : (2 : Nat) ^ 1 < (2 : Nat) ^ 8191 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 1 < 8191)
  omega

omit sv in
theorem two_pow_66_le_expModBound : ((2 ^ 66 : Nat) : Int) ≤ expModBound := by
  unfold expModBound
  have hpow : (2 : Nat) ^ 66 < (2 : Nat) ^ 8191 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 66 < 8191)
  omega

omit sv in
theorem expModBound_ok_of_natAbs_lt {i : Int} (hi : i.natAbs < 2 ^ 66) :
    ¬ (i > expModBound) ∧ ¬ (i < -expModBound - 1) := by
  have hB := two_pow_66_le_expModBound
  omega

omit sv in
theorem cIntegerOk_of_expModBound (sv' : SemVariant) {m : Int} (hm0 : 0 ≤ m)
    (hmB : m ≤ expModBound) : cIntegerOk sv' m = true := by
  cases sv'
  · rfl
  · simp only [cIntegerOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq]
    unfold maxBoundInteger minBoundInteger
    unfold expModBound at hmB
    have hpow : (2 : Nat) ^ 8191 < (2 : Nat) ^ 262143 :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 8191 < 262143)
    omega

end Threshold

/-- Variant-universal ByteString predicate: `bs.size < 2 ^ 63` in every variant,
    and `bs.size ≤ maxBoundByteString` under `.E`. -/
def BoundedBSUniv (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ bs : ByteArray, v = .VCon (.ByteString bs) ∧ cByteStringOk sv bs = true ∧
    bs.size < 2 ^ 63 ∧ (sv = .E → bs.size ≤ maxBoundByteString)

/-- Variant-universal bounded integer: `i.natAbs < 2 ^ 66` in every variant
    (hence within `[-expModBound - 1, expModBound]` and `cIntegerOk sv i = true`),
    and `i.natAbs < 2 ^ 64` under `.E`. -/
def UniversalBoundedInt64Val (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ cIntegerOk sv i = true ∧
    i.natAbs < 2 ^ 66 ∧ (sv = .E → i.natAbs < 2 ^ 64)

/-- Non-negative `LengthOfByteString` value strictly below `2 ^ 63`. -/
def BoundedBSLengthVal (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ 0 ≤ i ∧ i < 2 ^ 63 ∧ cIntegerOk sv i = true

/-- Positive integer strictly below `2 ^ 64` in every variant. -/
def KnownPosBoundedIntVal (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ 0 < i ∧ i < 2 ^ 64

omit sv in
private theorem byteArray_extract_size_le (bs : ByteArray) (s e : Nat) :
    (bs.extract s e).size ≤ e - s := by
  simp only [ByteArray.extract, ByteArray.size, ByteArray.copySlice,
    ByteArray.empty, ByteArray.emptyWithCapacity, Array.size_append,
    Array.size_extract, Array.size_empty]
  omega

private theorem sliceByteString_univ_bounded {inner : ByteArray} {len start : Int} {c : Const}
    (h : evalBuiltinConst .SliceByteString [.ByteString inner, .Integer len, .Integer start] = some c) :
    ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true ∧
      bs.size < 2 ^ 63 ∧ (sv = .E → bs.size ≤ maxBoundByteString) := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
    rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨_, hl⟩, hok⟩ := hcond
    have hlen_lt : (if len < 0 then 0 else len.toNat) < 2 ^ 63 := by
      simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hl
      split <;> omega
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq, maxBoundByteString] at hok ⊢
        have hex : ∀ s e, (inner.extract s e).size ≤ inner.size := fun s e => by
          simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
            ByteArray.emptyWithCapacity]
          omega
        exact Nat.le_trans (hex _ _) hok
    · have hex := byteArray_extract_size_le inner
        (min (if start < 0 then 0 else start.toNat) inner.size)
        (min ((if start < 0 then 0 else start.toNat) + (if len < 0 then 0 else len.toNat)) inner.size)
      omega
    · intro hE
      subst hE
      simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hok
      have hex : ∀ s e, (inner.extract s e).size ≤ inner.size := fun s e => by
        simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
          ByteArray.emptyWithCapacity]
        omega
      exact Nat.le_trans (hex _ _) hok
  · cases h

private theorem replicateByte_univ_bounded {byte count : Int} {c : Const}
    (h : evalBuiltinConst .ReplicateByte [.Integer byte, .Integer count] = some c) :
    ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true ∧
      bs.size < 2 ^ 63 ∧ (sv = .E → bs.size ≤ maxBoundByteString) := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
  · cases h
    rename_i hcond
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Int.not_lt] at hcond
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · apply Moist.Verified.ShapeFacts.ByteListAlgebra.cByteStringOk_of_size_le sv
      simp only [ByteArray.size, Array.size_replicate, maxBoundByteString]
      omega
    · simp only [ByteArray.size, Array.size_replicate]
      have : (8192 : Nat) < 2 ^ 63 := by decide
      omega
    · intro _
      simp only [ByteArray.size, Array.size_replicate, maxBoundByteString]
      omega

theorem boundedByteString_univ_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedBSUniv sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [boundedByteString] at h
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
      cases c <;> simp [boundedByteString] at h
      rename_i bs
      have hmax : maxBoundByteString = 65536 := rfl
      have hpow : (65536 : Nat) < 2 ^ 63 := by decide
      exact ⟨bs, rfl, Moist.Verified.ShapeFacts.ByteListAlgebra.cByteStringOk_of_size_le sv bs h,
        by omega, fun _ => h⟩
    | App f a =>
      simp only [boundedByteString, Bool.or_eq_true] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      rcases h with h1 | h2
      · cases hres : resolveHead n Γ f <;> simp [hres] at h1
        rename_i b'
        cases b' <;> simp at h1
        have hwf' := resolveHead_forced_halts n Γ f hres (b := .EncodeUtf8) (rem := .one .argV) rfl
          (hfacts.mono fun _ _ _ _ h => hP _ _ _ _ h) hd htf
        rw [halts_unique hwf hwf'] at rest
        obtain ⟨s, rfl, hs⟩ := boundedString_sound hP n Γ a h1 hfacts hd hta hwa
        rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
        · cases imp
        · cases heq
          rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
          · cases ht
          · rw [show [CekValue.VCon (.String s)] = [Const.String s].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl] at heval
            dsimp [evalBuiltinConst] at heval
            cases heval
            have hsz : s.toUTF8.size ≤ maxBoundByteString := by
              rw [String.size_toUTF8]; exact hs
            have hmax : maxBoundByteString = 65536 := rfl
            have hpow : (65536 : Nat) < 2 ^ 63 := by decide
            exact ⟨s.toUTF8, rfl,
              Moist.Verified.ShapeFacts.ByteListAlgebra.cByteStringOk_of_size_le sv _ hsz,
              by omega, fun _ => hsz⟩
      · cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
        | none => rw [hp] at h2; cases h2
        | some pr =>
          obtain ⟨b, rem⟩ := pr
          rw [hp] at h2
          simp only [Option.any_some, Bool.and_eq_true, Bool.or_eq_true] at h2
          obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h2
          have hrem : rem = .one .argV := by
            cases rem with
            | one k =>
              simp only [ExpectedArgs.head] at hhead
              cases k
              · rfl
              · exact absurd hhead (by decide)
            | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
          subst hrem
          have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hb' : b = .ReplicateByte ∨ b = .SliceByteString := by
            rcases hb with hb | hb
            · exact .inl (by cases b <;> first | rfl | cases hb)
            · exact .inr (by cases b <;> first | rfl | cases hb)
          have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
              b ≠ .ChooseList ∧ b ≠ .MkCons := by
            rcases hb' with rfl | rfl <;> decide
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np heval
          rw [← hcs] at hlen
          rcases hb' with rfl | rfl
          · rw [show valueArity (expectedArgs .ReplicateByte) = 2 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
            obtain ⟨bs, rfl, hok, hlt, hE⟩ := replicateByte_univ_bounded hc
            exact ⟨bs, rfl, hok, hlt, hE⟩
          · rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs, rfl, hok, hlt, hE⟩ := sliceByteString_univ_bounded hc
            exact ⟨bs, rfl, hok, hlt, hE⟩
    | Case s alts =>
      simp only [boundedByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedBSUniv sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨bs, rfl, hok, hlt, hE⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨bs, rfl, hok, hlt, hE⟩⟩
    | _ => simp [boundedByteString] at h

/-! ## Soundness of `universalBoundedInt64`, `isBoundedBSLength`, `knownPosBoundedInt` -/

section PrivateUnfold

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
private theorem popcount8_val_le_8 (b : UInt8) :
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
    rw [heq]
    have hge : i ≥ bs.size := by omega
    simp [hge]
  | succ k ih =>
    intro i acc hi
    rw [heq]
    by_cases hge : i ≥ bs.size
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have h2 := popcount8_val_le_8 (bs.get! i)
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
      -1 ≤ f bs bitIdx totalBits ∧ f bs bitIdx totalBits ≤ Int.ofNat totalBits := by
  intro k
  induction k with
  | zero =>
    intro bitIdx hi
    rw [heq]
    have hge : bitIdx ≥ totalBits := by omega
    simp [hge]
  | succ k ih =>
    intro bitIdx hi
    rw [heq]
    by_cases hge : bitIdx ≥ totalBits
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      split
      · simp only [Int.ofNat_eq_natCast]; omega
      · exact ih (bitIdx + 1) (by omega)

theorem indexByteString_universal {vs : List CekValue} {v : CekValue}
    (hlen : vs.length = valueArity (expectedArgs .IndexByteString))
    (h : evalBuiltin .IndexByteString vs = some v) :
    UniversalBoundedInt64Val sv v := by
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) h
  have hlen2 : vs.length = 2 := by simpa [expectedArgs, valueArity] using hlen
  rw [← hcs] at hlen2
  rcases cs with _ | ⟨x, _ | ⟨y, _ | rest⟩⟩ <;> simp at hlen2
  cases x <;> (try cases hc)
  cases y <;> (try cases hc)
  rename_i idx bs
  dsimp [evalBuiltinConst] at hc
  split at hc
  · cases hc
    have hlt : (bs.get! idx.toNat).toNat < 256 := UInt8.toNat_lt _
    have h64 : (Int.ofNat (bs.get! idx.toNat).toNat).natAbs < 2 ^ 64 := by
      change (bs.get! idx.toNat).toNat < 2 ^ 64
      have : (256 : Nat) < 2 ^ 64 := by decide
      omega
    have h66 : (Int.ofNat (bs.get! idx.toNat).toNat).natAbs < 2 ^ 66 := by
      have : (2 ^ 64 : Nat) < 2 ^ 66 := by decide
      omega
    exact ⟨_, rfl, cIntegerOk_of_natAbs_lt sv _ h64, h66, fun _ => h64⟩
  · cases hc

omit sv in
private theorem countSetBits_aux_le {x n : Nat} (h1 : x ≤ 8 * n) (h2 : 8 * n < B) :
    (Int.ofNat x).natAbs < B := by
  change x < B; omega

theorem countSetBits_universal {vs : List CekValue} {v : CekValue} {bs : ByteArray}
    (harg : vs = [.VCon (.ByteString bs)])
    (hsz : bs.size < 2 ^ 63) (hE : sv = .E → bs.size ≤ maxBoundByteString)
    (h : evalBuiltin .CountSetBits vs = some v) :
    UniversalBoundedInt64Val sv v := by
  subst harg
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at h
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
    delta_suffix "countSetBitsBS"
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · cases sv
      · rfl
      · apply cIntegerOk_of_natAbs_lt
        have hmax : maxBoundByteString = 65536 := rfl
        have hleE := hE rfl
        have hpow : 8 * bs.size < 2 ^ 64 := by
          have : 8 * (65536 : Nat) < 2 ^ 64 := by decide
          omega
        refine countSetBits_aux_le ?_ hpow
        simpa only [Nat.sub_zero, Nat.zero_add] using
          go_countSetBits_le _
            (fun bs i acc => by rw_private_eq_def "countSetBitsBS.go"; delta_suffix "popcount8"; rfl)
            bs bs.size 0 0 (Nat.le_refl _)
    · have hpow : 8 * bs.size < 2 ^ 66 := by
        have : 8 * (2 ^ 63 : Nat) = 2 ^ 66 := by decide
        omega
      refine countSetBits_aux_le ?_ hpow
      simpa only [Nat.sub_zero, Nat.zero_add] using
        go_countSetBits_le _
          (fun bs i acc => by rw_private_eq_def "countSetBitsBS.go"; delta_suffix "popcount8"; rfl)
          bs bs.size 0 0 (Nat.le_refl _)
    · intro hEv
      have hmax : maxBoundByteString = 65536 := rfl
      have hleE := hE hEv
      have hpow : 8 * bs.size < 2 ^ 64 := by
        have : 8 * (65536 : Nat) < 2 ^ 64 := by decide
        omega
      refine countSetBits_aux_le ?_ hpow
      simpa only [Nat.sub_zero, Nat.zero_add] using
        go_countSetBits_le _
          (fun bs i acc => by rw_private_eq_def "countSetBitsBS.go"; delta_suffix "popcount8"; rfl)
          bs bs.size 0 0 (Nat.le_refl _)
  · cases h

omit sv in
private theorem findFirstSetBit_aux_lt {x : Int} {n B : Nat} (h1 : -1 ≤ x) (h2 : x ≤ Int.ofNat n)
    (hn : max 1 n < B) : x.natAbs < B := by
  simp only [Int.ofNat_eq_natCast] at h2
  omega

theorem findFirstSetBit_universal {vs : List CekValue} {v : CekValue} {bs : ByteArray}
    (harg : vs = [.VCon (.ByteString bs)])
    (hsz : bs.size < 2 ^ 63) (hE : sv = .E → bs.size ≤ maxBoundByteString)
    (h : evalBuiltin .FindFirstSetBit vs = some v) :
    UniversalBoundedInt64Val sv v := by
  subst harg
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at h
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
    delta_suffix "findFirstSetBitBS"
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · cases sv
      · rfl
      · apply cIntegerOk_of_natAbs_lt
        have hmax : maxBoundByteString = 65536 := rfl
        have hleE := hE rfl
        have hpow : max 1 (bs.size * 8) < 2 ^ 64 := by
          have : (65536 : Nat) * 8 < 2 ^ 64 := by decide
          omega
        refine findFirstSetBit_aux_lt (n := bs.size * 8) ?_ ?_ hpow
        · exact (go_findFirstSetBit_bound _
            (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
            bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).1
        · exact (go_findFirstSetBit_bound _
            (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
            bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).2
    · have hpow : max 1 (bs.size * 8) < 2 ^ 66 := by
        have : (2 ^ 63 : Nat) * 8 = 2 ^ 66 := by decide
        omega
      refine findFirstSetBit_aux_lt (n := bs.size * 8) ?_ ?_ hpow
      · exact (go_findFirstSetBit_bound _
          (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
          bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).1
      · exact (go_findFirstSetBit_bound _
          (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
          bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).2
    · intro hEv
      have hmax : maxBoundByteString = 65536 := rfl
      have hleE := hE hEv
      have hpow : max 1 (bs.size * 8) < 2 ^ 64 := by
        have : (65536 : Nat) * 8 < 2 ^ 64 := by decide
        omega
      refine findFirstSetBit_aux_lt (n := bs.size * 8) ?_ ?_ hpow
      · exact (go_findFirstSetBit_bound _
          (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
          bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).1
      · exact (go_findFirstSetBit_bound _
          (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
          bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).2
  · cases h

end PrivateUnfold

theorem lengthOfByteString_univ {env : List VarId} {ρ : CekEnv} {ta : Term}
    {wf wa v : CekValue} {n : Nat} {Γ : List (VarId × Expr)} {a : Expr}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v)
    (hb : boundedByteString n Γ a = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hta : lowerTotalExpr env a = some ta) (hwa : Halts ρ ta wa)
    (hstate : BuiltinState .LengthOfByteString (.one .argV) wf)
    (rest : Reaches (.ret [.funV wf] wa) (.halt v)) :
    BoundedBSLengthVal sv v := by
  obtain ⟨args, rfl, hlen⟩ := hstate
  have hnil : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ => change _ + 1 + 1 = 1 at hlen; omega
  subst hnil
  have heval : evalBuiltin .LengthOfByteString [wa] = some v := by
    rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
      · cases ht
      · exact heval
  obtain ⟨bs, rfl, _, hlt, _⟩ := boundedByteString_univ_sound hP n Γ a hb hfacts hd hta hwa
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at heval
  dsimp [evalBuiltinConst] at heval
  cases heval
  have h64 : (Int.ofNat bs.size).natAbs < 2 ^ 64 := by
    change bs.size < 2 ^ 64
    have : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
    omega
  exact ⟨Int.ofNat bs.size, rfl, Int.natCast_nonneg bs.size,
    by simpa only [Int.ofNat_eq_natCast] using Int.ofNat_lt.mpr hlt,
    cIntegerOk_of_natAbs_lt sv _ h64⟩

theorem universalBoundedInt64_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      universalBoundedInt64 n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → UniversalBoundedInt64Val sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [universalBoundedInt64] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [universalBoundedInt64] at h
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
      cases c <;> (try cases ty) <;> simp [universalBoundedInt64] at h
      rename_i val aty
      cases aty <;> simp at h
      have h66 : val.natAbs < 2 ^ 66 := by
        have : (2 ^ 64 : Nat) < 2 ^ 66 := by decide
        omega
      exact ⟨val, rfl, cIntegerOk_of_natAbs_lt sv val h, h66, fun _ => h⟩
    | App f a =>
      simp only [universalBoundedInt64] at h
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
          | one k =>
            simp only [ExpectedArgs.head] at hhead
            cases k
            · rfl
            · exact absurd hhead (by decide)
          | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
        subst hrem
        have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
        match b with
        | .IndexByteString =>
          exact indexByteString_universal (saturated_apply hstate rest).choose_spec.1
            (saturated_apply hstate rest).choose_spec.2
        | .LengthOfByteString =>
          obtain ⟨i, rfl, hi0, hilt, hok⟩ := lengthOfByteString_univ hP hb hfacts hd hta hwa hstate rest
          have h64 : i.natAbs < 2 ^ 64 := by
            have h2 : ((2 ^ 63 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := by decide
            omega
          have h66 : i.natAbs < 2 ^ 66 := by
            have : (2 ^ 64 : Nat) < 2 ^ 66 := by decide
            omega
          exact ⟨i, rfl, hok, h66, fun _ => h64⟩
        | .CountSetBits =>
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have h1 : valueArity (expectedArgs .CountSetBits) = 1 := rfl
          rw [h1] at hlen
          have hnil : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hnil
          obtain ⟨bs, rfl, _, hsz, hE⟩ := boundedByteString_univ_sound hP n Γ a hb hfacts hd hta hwa
          exact countSetBits_universal rfl hsz hE heval
        | .FindFirstSetBit =>
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have h1 : valueArity (expectedArgs .FindFirstSetBit) = 1 := rfl
          rw [h1] at hlen
          have hnil : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hnil
          obtain ⟨bs, rfl, _, hsz, hE⟩ := boundedByteString_univ_sound hP n Γ a hb hfacts hd hta hwa
          exact findFirstSetBit_universal rfl hsz hE heval
        | .AddInteger | .SubtractInteger | .MultiplyInteger | .DivideInteger
        | .QuotientInteger | .RemainderInteger | .ModInteger | .EqualsInteger
        | .LessThanInteger | .LessThanEqualsInteger | .AppendByteString
        | .ConsByteString | .SliceByteString | .EqualsByteString
        | .LessThanByteString | .LessThanEqualsByteString | .Sha2_256 | .Sha3_256
        | .Blake2b_256 | .VerifyEd25519Signature | .AppendString | .EqualsString
        | .EncodeUtf8 | .DecodeUtf8 | .IfThenElse | .ChooseUnit | .Trace
        | .FstPair | .SndPair | .ChooseList | .MkCons | .HeadList | .TailList
        | .NullList | .ChooseData | .ConstrData | .MapData | .ListData | .IData
        | .BData | .UnConstrData | .UnMapData | .UnListData | .UnIData | .UnBData
        | .EqualsData | .MkPairData | .MkNilData | .MkNilPairData | .SerializeData
        | .VerifyEcdsaSecp256k1Signature | .VerifySchnorrSecp256k1Signature
        | .Bls12_381_G1_add | .Bls12_381_G1_neg | .Bls12_381_G1_scalarMul
        | .Bls12_381_G1_equal | .Bls12_381_G1_hashToGroup | .Bls12_381_G1_compress
        | .Bls12_381_G1_uncompress | .Bls12_381_G2_add | .Bls12_381_G2_neg
        | .Bls12_381_G2_scalarMul | .Bls12_381_G2_equal | .Bls12_381_G2_hashToGroup
        | .Bls12_381_G2_compress | .Bls12_381_G2_uncompress
        | .Bls12_381_millerLoop | .Bls12_381_mulMlResult | .Bls12_381_finalVerify
        | .Keccak_256 | .Blake2b_224 | .IntegerToByteString | .ByteStringToInteger
        | .AndByteString | .OrByteString | .XorByteString | .ComplementByteString
        | .ReadBit | .WriteBits | .ReplicateByte | .ShiftByteString
        | .RotateByteString | .Ripemd_160 | .ExpModInteger | .DropList
        | .IndexArray | .LengthOfArray | .ListToArray | .InsertCoin | .LookupCoin
        | .ScaleValue | .UnionValue | .ValueContains | .ValueData | .UnValueData
        | .Bls12_381_G1_multiScalarMul | .Bls12_381_G2_multiScalarMul =>
          simp at hb
    | Case _ alts =>
      simp only [universalBoundedInt64, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (UniversalBoundedInt64Val sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hok, h66, h64⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hok, h66, h64⟩⟩
    | _ => simp [universalBoundedInt64] at h

omit sv in
private theorem beq_lengthOfByteString {e : Expr}
    (h : (e == Expr.Builtin .LengthOfByteString) = true) :
    e = .Builtin .LengthOfByteString := by
  cases e with
  | Builtin b =>
    have h' : (b == BuiltinFun.LengthOfByteString) = true := h
    cases b <;> first | rfl | cases h'
  | _ => cases h

omit sv in
private theorem beq_addInteger {e : Expr}
    (h : (e == Expr.Builtin .AddInteger) = true) :
    e = .Builtin .AddInteger := by
  cases e with
  | Builtin b =>
    have h' : (b == BuiltinFun.AddInteger) = true := h
    cases b <;> first | rfl | cases h'
  | _ => cases h

theorem isBoundedBSLength_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      isBoundedBSLength n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedBSLengthVal sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [isBoundedBSLength] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [isBoundedBSLength] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | App f a =>
      simp only [isBoundedBSLength, Bool.and_eq_true] at h
      obtain ⟨hres, hb⟩ := h
      have hres' := beq_lengthOfByteString hres
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      have hwf' := resolveHead_forced_halts n Γ f hres' (b := .LengthOfByteString)
        (rem := .one .argV) rfl (hfacts.mono fun _ _ _ _ h => hP _ _ _ _ h) hd htf
      rw [halts_unique hwf hwf'] at rest
      exact lengthOfByteString_univ hP hb hfacts hd hta hwa ⟨[], rfl, rfl⟩ rest
    | _ => simp [isBoundedBSLength] at h

theorem knownPosBoundedInt_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownPosBoundedInt n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → KnownPosBoundedIntVal v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownPosBoundedInt] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownPosBoundedInt] at h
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
      cases c <;> (try cases ty) <;> simp [knownPosBoundedInt] at h
      rename_i val aty
      cases aty <;> simp at h
      exact ⟨val, rfl, h.1, h.2⟩
    | App f a =>
      cases f with
      | App addOp left =>
        simp only [knownPosBoundedInt, Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hadd, hsym⟩ := h
        have hadd' := beq_addInteger hadd
        obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨tadd, tl, htadd, htl, rfl⟩ := lowerTotalExpr_app_some htf
        obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
        obtain ⟨wadd, wl, hwadd, hwl, restf⟩ := halts_apply hwf
        have hwadd' := resolveHead_forced_halts n Γ addOp hadd' (b := .AddInteger)
          (rem := .more .argV (.one .argV)) rfl (hfacts.mono fun _ _ _ _ h => hP _ _ _ _ h) hd htadd
        rw [halts_unique hwadd hwadd'] at restf
        have hwf_eq : wf = .VBuiltin .AddInteger [wl] (.one .argV) := apply_partial rfl restf
        subst hwf_eq
        have heval : evalBuiltin .AddInteger [wa, wl] = some v := by
          rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
          · cases imp
          · cases heq
            rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
            · cases ht
            · exact heval
        have hpow64 : ((2 : Int) ^ 64) = ((2 ^ 64 : Nat) : Int) := by decide
        have hlt64 : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
        rcases hsym with ⟨hbs, hk⟩ | ⟨hbs, hk⟩
        · cases a with
          | Lit lit =>
            obtain ⟨c, ty⟩ := lit
            cases c <;> (try cases ty) <;> try (simp at hk; done)
            rename_i k_raw aty
            cases aty <;> try (simp at hk; done)
            let k : Int := k_raw
            simp only [decide_eq_true_eq] at hk
            have hk0 : 0 < k := hk.1
            have hkB : k < ((2 ^ 63 : Nat) : Int) := lt_of_lt_of_eq hk.2 (by decide)
            rw [lowerTotalExpr_lit] at hta; cases hta
            rw [halts_constant hwa] at heval
            obtain ⟨l, rfl, hl0, hlB, hlok⟩ := isBoundedBSLength_sound hP n Γ left hbs hfacts hd htl hwl
            rw [eval_binary_consts .AddInteger l k_raw rfl] at heval
            dsimp [evalBuiltinConst] at heval
            have hk_abs : k.natAbs < 2 ^ 64 := by omega
            have hkok : cIntegerOk sv k_raw = true := cIntegerOk_of_natAbs_lt sv k hk_abs
            rw [if_pos (by simp [hlok, hkok])] at heval
            cases heval
            exact ⟨l + k, rfl, by omega, by rw [hpow64]; omega⟩
          | _ => simp at hk
        · cases left with
          | Lit lit =>
            obtain ⟨c, ty⟩ := lit
            cases c <;> (try cases ty) <;> try (simp at hk; done)
            rename_i k_raw aty
            cases aty <;> try (simp at hk; done)
            let k : Int := k_raw
            simp only [decide_eq_true_eq] at hk
            have hk0 : 0 < k := hk.1
            have hkB : k < ((2 ^ 63 : Nat) : Int) := lt_of_lt_of_eq hk.2 (by decide)
            rw [lowerTotalExpr_lit] at htl; cases htl
            rw [halts_constant hwl] at heval
            obtain ⟨r, rfl, hr0, hrB, hrok⟩ := isBoundedBSLength_sound hP n Γ a hbs hfacts hd hta hwa
            rw [eval_binary_consts .AddInteger k_raw r rfl] at heval
            dsimp [evalBuiltinConst] at heval
            have hk_abs : k.natAbs < 2 ^ 64 := by omega
            have hkok : cIntegerOk sv k_raw = true := cIntegerOk_of_natAbs_lt sv k hk_abs
            rw [if_pos (by simp [hkok, hrok])] at heval
            cases heval
            exact ⟨k + r, rfl, by omega, by rw [hpow64]; omega⟩
          | _ => simp at hk
      | _ => simp [knownPosBoundedInt] at h
    | Case _ alts =>
      simp only [knownPosBoundedInt, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result KnownPosBoundedIntVal hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hi0, hiB⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hi0, hiB⟩⟩
    | _ => simp [knownPosBoundedInt] at h

/-! ## `ExpModInteger` and `ModInteger` evaluation identities -/

omit sv in
private theorem int_eq_zero_of_mul_lt {m d r : Int} (hm : 0 < m) (heq : m * d = r)
    (hlo : -m < r) (hhi : r < m) : d = 0 := by
  by_cases h1 : 1 ≤ d
  · have := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ m)
    omega
  · by_cases h2 : d ≤ -1
    · have := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ m)
      omega
    · omega

omit sv in
private theorem haskellDiv_pos_eq_ediv (a m : Int) (hm : 0 < m) :
    a - m * (let q := a.tdiv m; let r := a.tmod m; if r == 0 || (a >= 0) == (m >= 0) then q else q - 1) =
      a % m := by
  have hm0 : m ≠ 0 := by omega
  have hdiv : m * a.tdiv m + a.tmod m = a := Int.mul_tdiv_add_tmod a m
  have hmod_spec : m * (a / m) + a % m = a := Int.mul_ediv_add_emod a m
  have hmod_nn : 0 ≤ a % m := Int.emod_nonneg a hm0
  have hmod_lt : a % m < m := Int.emod_lt_of_pos a hm
  by_cases hr0 : a.tmod m = 0
  · simp only [hr0, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    have hmul : m * (a.tdiv m - a / m) = a % m := by
      rw [Int.mul_sub]
      omega
    have hd : a.tdiv m - a / m = 0 := int_eq_zero_of_mul_lt hm hmul (by omega) hmod_lt
    have hq : a.tdiv m = a / m := by omega
    rw [hq]; omega
  · have hrtmod : (a.tmod m == 0) = false := by simp [hr0]
    by_cases ha0 : 0 ≤ a
    · have ha_ge : (decide (a ≥ 0) == decide (m ≥ 0)) = true := by
        simp [show 0 ≤ a from ha0, show 0 ≤ m from by omega]
      rw [if_pos (by simp [ha_ge])]
      have htmod_nn : 0 ≤ a.tmod m := Int.tmod_nonneg m ha0
      have htmod_lt : a.tmod m < m := by
        have := Int.natAbs_tmod a m
        have hlt := Nat.mod_lt a.natAbs (Int.natAbs_pos.mpr hm0)
        omega
      have hmul : m * (a.tdiv m - a / m) = a % m - a.tmod m := by
        rw [Int.mul_sub]; omega
      have hd : a.tdiv m - a / m = 0 :=
        int_eq_zero_of_mul_lt hm hmul (by omega) (by omega)
      have hq : a.tdiv m = a / m := by omega
      rw [hq]; omega
    · have ha_ne : (decide (a ≥ 0) == decide (m ≥ 0)) = false := by
        have h1 : ¬ (a ≥ 0) := by omega
        have h2 : m ≥ 0 := by omega
        simp [h1, h2]
      rw [if_neg (by simp [hrtmod, ha_ne])]
      have htmod_np : a.tmod m ≤ 0 := by
        have h1 : 0 ≤ (-a).tmod m := Int.tmod_nonneg m (by omega)
        rw [Int.neg_tmod] at h1
        omega
      have htmod_neg_lt : -m < a.tmod m := by
        have := Int.natAbs_tmod a m
        have hlt := Nat.mod_lt a.natAbs (Int.natAbs_pos.mpr hm0)
        omega
      have hmul : m * ((a.tdiv m - 1) - a / m) = a % m - (a.tmod m + m) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
      have hd : (a.tdiv m - 1) - a / m = 0 :=
        int_eq_zero_of_mul_lt hm hmul (by omega) (by omega)
      have hq : a.tdiv m - 1 = a / m := by omega
      rw [hq]; omega

omit sv in
private theorem mod_norm_eq (b m : Int) (hm : 0 < m) : ((b % m + m) % m) = b % m := by
  have hm0 : m ≠ 0 := by omega
  have h1 : 0 ≤ b % m := Int.emod_nonneg b hm0
  have h2 : b % m < m := Int.emod_lt_of_pos b hm
  rw [Int.add_emod_right, Int.emod_eq_of_lt h1 h2]

section ModPowUnfold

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
private theorem go_modPow_one (f : Int → Int → Int → Int → Int)
    (heq : ∀ m base exp acc, f m base exp acc =
      if exp <= 0 then acc % m
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        f m ((base * base) % m) (exp / 2) acc')
    (m : Int) (hm : 1 < m) :
    ∀ k exp acc, exp.toNat ≤ k → f m 1 exp acc = acc % m := by
  intro k
  induction k with
  | zero =>
    intro exp acc hexp
    rw [heq]
    have hle : exp ≤ 0 := by omega
    simp [hle]
  | succ k ih =>
    intro exp acc hexp
    rw [heq]
    by_cases hle : exp ≤ 0
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have h1m : (1 * 1 : Int) % m = 1 := Int.emod_eq_of_lt (by omega) hm
      rw [h1m]
      have ih' := ih (exp / 2) (if exp % 2 == 1 then (acc * 1) % m else acc) (by omega)
      rw [ih']
      split
      · simp [Int.mul_one]
      · rfl

omit sv in
private theorem go_modPow_zero (f : Int → Int → Int → Int → Int)
    (heq : ∀ m base exp acc, f m base exp acc =
      if exp <= 0 then acc % m
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        f m ((base * base) % m) (exp / 2) acc')
    (m : Int) :
    ∀ k exp acc, exp.toNat ≤ k → (0 < exp ∨ acc % m = 0) → f m 0 exp acc = 0 := by
  intro k
  induction k with
  | zero =>
    intro exp acc hexp hcond
    rw [heq]
    have hle : exp ≤ 0 := by omega
    simp only [hle, ↓reduceIte]
    rcases hcond with hgt | hz
    · omega
    · exact hz
  | succ k ih =>
    intro exp acc hexp hcond
    rw [heq]
    by_cases hle : exp ≤ 0
    · simp only [hle, ↓reduceIte]
      rcases hcond with hgt | hz
      · omega
      · exact hz
    · simp only [hle, ↓reduceIte]
      have h0m : (0 * 0 : Int) % m = 0 := by simp
      rw [h0m]
      refine ih (exp / 2) _ (by omega) ?_
      by_cases hexp1 : exp = 1
      · subst hexp1
        right
        simp
      · left
        omega

theorem eval_expMod_modOne (b e : Int) :
    evalBuiltin .ExpModInteger [.VCon (.Integer 1), .VCon (.Integer e), .VCon (.Integer b)] =
      some (.VCon (.Integer 0)) := by
  rw [show [CekValue.VCon (.Integer 1), .VCon (.Integer e), .VCon (.Integer b)] =
      [Const.Integer 1, .Integer e, .Integer b].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have h1B : (1 : Int) ≤ expModBound := one_le_expModBound
  rw [if_neg (by simp; omega)]
  rfl

theorem eval_expMod_baseOne {e m : Int} (hm1 : 1 < m) (hmB : m ≤ expModBound)
    (he : e.natAbs < 2 ^ 66) :
    evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer 1)] =
      some (.VCon (.Integer 1)) := by
  rw [show [CekValue.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer 1)] =
      [Const.Integer m, .Integer e, .Integer 1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hbounds := expModBound_ok_of_natAbs_lt he
  have h1B : (1 : Int) ≤ expModBound := one_le_expModBound
  have hc1 : (decide (m ≤ 0) || decide (m > expModBound)) = false := by
    simp [show ¬ (m ≤ 0) by omega, show ¬ (m > expModBound) by omega]
  have hm_ne1 : (m == 1) = false := by simp [show m ≠ 1 by omega]
  have hc4 : (decide ((1 : Int) > expModBound) || decide ((1 : Int) < -expModBound - 1) ||
      decide (e > expModBound) || decide (e < -expModBound - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨by omega, by omega⟩, hbounds.1⟩, hbounds.2⟩
  simp only [hc1, hm_ne1, hc4, Bool.false_eq_true, ↓reduceIte]
  by_cases he0 : e = 0
  · simp [he0]
  · have he0' : (e == 0) = false := by simp [he0]
    simp only [he0', Bool.false_eq_true, ↓reduceIte]
    have h1m : (((1 % m) + m) % m) = 1 := by
      rw [mod_norm_eq 1 m (by omega)]
      exact Int.emod_eq_of_lt (by omega) hm1
    by_cases hegt : 0 < e
    · simp only [hegt, ↓reduceIte]
      delta_suffix "modPow"
      simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte, h1m,
        Option.map_some, Option.some.injEq, CekValue.VCon.injEq, Const.Integer.injEq]
      exact Eq.trans
        (go_modPow_one _ (fun m base exp acc => by rw_private_eq_def "modPow.go"; rfl)
          m hm1 e.toNat e 1 (Nat.le_refl _))
        (Int.emod_eq_of_lt (by omega) hm1)
    · have hngt : ¬ (0 < e) := hegt
      simp only [hngt, ↓reduceIte]
      delta_suffix "modInverse"
      rw [h1m]
      rw_private_eq_def "extGcd"
      simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Int.tmod_one]
      rw_private_eq_def "extGcd"
      simp only [beq_self_eq_true, ↓reduceIte, Int.mul_zero, Int.sub_zero, bne_self_eq_false, Bool.false_eq_true]
      rw [h1m]
      delta_suffix "modPow"
      simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte, h1m,
        Option.map_some, Option.some.injEq, CekValue.VCon.injEq, Const.Integer.injEq]
      exact Eq.trans
        (go_modPow_one _ (fun m base exp acc => by rw_private_eq_def "modPow.go"; rfl)
          m hm1 (-e).toNat (-e) 1 (Nat.le_refl _))
        (Int.emod_eq_of_lt (by omega) hm1)

theorem eval_expMod_expZero {b m : Int} (hm1 : 1 < m) (hmB : m ≤ expModBound)
    (hb : b.natAbs < 2 ^ 66) :
    evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer 0), .VCon (.Integer b)] =
      some (.VCon (.Integer 1)) := by
  rw [show [CekValue.VCon (.Integer m), .VCon (.Integer 0), .VCon (.Integer b)] =
      [Const.Integer m, .Integer 0, .Integer b].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hbounds := expModBound_ok_of_natAbs_lt hb
  have h1B : (1 : Int) ≤ expModBound := one_le_expModBound
  have hc1 : (decide (m ≤ 0) || decide (m > expModBound)) = false := by
    simp [show ¬ (m ≤ 0) by omega, show ¬ (m > expModBound) by omega]
  have hm_ne1 : (m == 1) = false := by simp [show m ≠ 1 by omega]
  have hc3 : ((b == 0) && decide ((0 : Int) < 0)) = false := by simp
  have hc4 : (decide (b > expModBound) || decide (b < -expModBound - 1) ||
      decide ((0 : Int) > expModBound) || decide ((0 : Int) < -expModBound - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨hbounds.1, hbounds.2⟩, by omega⟩, by omega⟩
  simp only [hc1, hm_ne1, hc3, hc4, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem eval_expMod_baseZero {e m : Int} (hm1 : 1 < m) (hmB : m ≤ expModBound)
    (he0 : 0 < e) (heB : e < 2 ^ 64) :
    evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer 0)] =
      some (.VCon (.Integer 0)) := by
  rw [show [CekValue.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer 0)] =
      [Const.Integer m, .Integer e, .Integer 0].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have he_abs : e.natAbs < 2 ^ 66 := by
    have h2 : ((2 : Int) ^ 64) = ((2 ^ 64 : Nat) : Int) := by decide
    have h66 : (2 ^ 64 : Nat) < 2 ^ 66 := by decide
    omega
  have hbounds := expModBound_ok_of_natAbs_lt he_abs
  have h1B : (1 : Int) ≤ expModBound := one_le_expModBound
  have hc1 : (decide (m ≤ 0) || decide (m > expModBound)) = false := by
    simp [show ¬ (m ≤ 0) by omega, show ¬ (m > expModBound) by omega]
  have hm_ne1 : (m == 1) = false := by simp [show m ≠ 1 by omega]
  have hc4 : (decide ((0 : Int) > expModBound) || decide ((0 : Int) < -expModBound - 1) ||
      decide (e > expModBound) || decide (e < -expModBound - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨by omega, by omega⟩, hbounds.1⟩, hbounds.2⟩
  have he_ne0 : (e == 0) = false := by simp [show e ≠ 0 by omega]
  simp only [hc1, hm_ne1, Bool.true_and, show ¬ (e < 0) by omega,
    decide_false, hc4, he_ne0, Bool.false_eq_true, ↓reduceIte, he0]
  delta_suffix "modPow"
  have h0m : (((0 % m) + m) % m) = 0 := by rw [mod_norm_eq 0 m (by omega)]; simp
  simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte, h0m,
    Option.map_some, Option.some.injEq, CekValue.VCon.injEq, Const.Integer.injEq]
  exact go_modPow_zero _ (fun m base exp acc => by rw_private_eq_def "modPow.go"; rfl)
    m e.toNat e 1 (Nat.le_refl _) (.inl he0)

theorem eval_expMod_expOne {b m : Int} (hm1 : 1 < m) (hmB : m ≤ expModBound)
    (hb : b.natAbs < 2 ^ 66) (hbok : cIntegerOk sv b = true) (hmok : cIntegerOk sv m = true) :
    evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer 1), .VCon (.Integer b)] =
      some (.VCon (.Integer (b % m))) ∧
    evalBuiltin .ModInteger [.VCon (.Integer m), .VCon (.Integer b)] =
      some (.VCon (.Integer (b % m))) := by
  constructor
  · rw [show [CekValue.VCon (.Integer m), .VCon (.Integer 1), .VCon (.Integer b)] =
        [Const.Integer m, .Integer 1, .Integer b].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hbounds := expModBound_ok_of_natAbs_lt hb
    have h1B : (1 : Int) ≤ expModBound := one_le_expModBound
    have hc1 : (decide (m ≤ 0) || decide (m > expModBound)) = false := by
      simp [show ¬ (m ≤ 0) by omega, show ¬ (m > expModBound) by omega]
    have hm_ne1 : (m == 1) = false := by simp [show m ≠ 1 by omega]
    have hc3 : ((b == 0) && decide ((1 : Int) < 0)) = false := by simp
    have hc4 : (decide (b > expModBound) || decide (b < -expModBound - 1) ||
        decide ((1 : Int) > expModBound) || decide ((1 : Int) < -expModBound - 1)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨⟨hbounds.1, hbounds.2⟩, by omega⟩, by omega⟩
    simp only [hc1, hm_ne1, hc3, hc4, Bool.false_eq_true, ↓reduceIte]
    congr 1; congr 1; congr 1
    delta_suffix "modPow"
    simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte, mod_norm_eq b m (by omega)]
    rw_private_eq_def "modPow.go"
    simp only [show ¬ ((1 : Int) ≤ 0) by decide, ↓reduceIte,
      show ((1 : Int) % 2 == 1) = true by decide, Int.one_mul,
      show (1 : Int) / 2 = 0 by decide]
    rw_private_eq_def "modPow.go"
    simp only [show (0 : Int) ≤ 0 by decide, ↓reduceIte]
    rw [Int.emod_emod_of_dvd _ (Int.dvd_refl m), Int.emod_emod_of_dvd _ (Int.dvd_refl m)]
    rfl
  · rw [show [CekValue.VCon (.Integer m), .VCon (.Integer b)] =
        [Const.Integer m, .Integer b].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hm_ne0 : (m != 0) = true := by simp [show m ≠ 0 by omega]
    rw [if_pos (by simp [hbok, hmok, hm_ne0])]
    delta_suffix "haskellMod"
    delta_suffix "haskellDiv"
    rw [haskellDiv_pos_eq_ediv b m (by omega)]
    rfl

theorem eval_expMod_mod_base {b e m : Int} (hm1 : 1 < m) (hmB : m < 2 ^ 64)
    (hb : b.natAbs < 2 ^ 66) (he : e.natAbs < 2 ^ 66)
    (hbok : cIntegerOk sv b = true) (hmok : cIntegerOk sv m = true) :
    evalBuiltin .ModInteger [.VCon (.Integer m), .VCon (.Integer b)] =
      some (.VCon (.Integer (b % m))) ∧
    evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer (b % m))] =
      evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer b)] := by
  have hm_pos : 0 < m := by omega
  have hm_ne0 : (m != 0) = true := by simp [show m ≠ 0 by omega]
  have hmod : evalBuiltin .ModInteger [.VCon (.Integer m), .VCon (.Integer b)] =
      some (.VCon (.Integer (b % m))) := by
    rw [show [CekValue.VCon (.Integer m), .VCon (.Integer b)] =
        [Const.Integer m, .Integer b].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hbok, hmok, hm_ne0])]
    delta_suffix "haskellMod"
    delta_suffix "haskellDiv"
    rw [haskellDiv_pos_eq_ediv b m hm_pos]
    rfl
  refine ⟨hmod, ?_⟩
  rw [show [CekValue.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer (b % m))] =
        [Const.Integer m, .Integer e, .Integer (b % m)].map CekValue.VCon from rfl,
      show [CekValue.VCon (.Integer m), .VCon (.Integer e), .VCon (.Integer b)] =
        [Const.Integer m, .Integer e, .Integer b].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl, evalBuiltin_consts _ _ rfl]
  congr 1
  dsimp [evalBuiltinConst]
  have hm_expB : m ≤ expModBound := by
    have h66 := two_pow_66_le_expModBound
    have hpow : ((2 : Int) ^ 64) = ((2 ^ 64 : Nat) : Int) := by decide
    have hlt : (2 ^ 64 : Nat) < 2 ^ 66 := by decide
    omega
  have hr_nn : 0 ≤ b % m := Int.emod_nonneg b (by omega)
  have hr_lt : b % m < m := Int.emod_lt_of_pos b hm_pos
  have hr_abs : (b % m).natAbs < 2 ^ 66 := by
    have hpow : ((2 : Int) ^ 64) = ((2 ^ 64 : Nat) : Int) := by decide
    have hlt : (2 ^ 64 : Nat) < 2 ^ 66 := by decide
    omega
  have hr_bounds := expModBound_ok_of_natAbs_lt hr_abs
  have hb_bounds := expModBound_ok_of_natAbs_lt hb
  have he_bounds := expModBound_ok_of_natAbs_lt he
  have hc1 : (decide (m ≤ 0) || decide (m > expModBound)) = false := by
    simp [show ¬ (m ≤ 0) by omega, show ¬ (m > expModBound) by omega]
  have hm_ne1 : (m == 1) = false := by simp [show m ≠ 1 by omega]
  have hcr4 : (decide (b % m > expModBound) || decide (b % m < -expModBound - 1) ||
      decide (e > expModBound) || decide (e < -expModBound - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨hr_bounds.1, hr_bounds.2⟩, he_bounds.1⟩, he_bounds.2⟩
  have hcb4 : (decide (b > expModBound) || decide (b < -expModBound - 1) ||
      decide (e > expModBound) || decide (e < -expModBound - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨hb_bounds.1, hb_bounds.2⟩, he_bounds.1⟩, he_bounds.2⟩
  simp only [hc1, hm_ne1, Bool.false_eq_true, ↓reduceIte]
  have hnorm : (((b % m % m) + m) % m) = (((b % m) + m) % m) := by
    rw [Int.emod_emod_of_dvd b (Int.dvd_refl m)]
  by_cases he_neg : e < 0
  · by_cases hr0 : b % m = 0
    · simp only [hr0, beq_self_eq_true, he_neg, decide_true, Bool.and_self, ↓reduceIte]
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hb_ne0 : (b == 0) = false := by simp [hb0]
        have he_ne0 : (e == 0) = false := by simp [show e ≠ 0 by omega]
        simp only [hb_ne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hcb4, he_ne0,
          show ¬ (0 < e) by omega]
        delta_suffix "modInverse"
        rw [mod_norm_eq b m hm_pos, hr0]
        rw_private_eq_def "extGcd"
        have hm_bne1 : (m != 1) = true := by simp [show m ≠ 1 by omega]
        simp [hm_bne1]
    · have hb0 : b ≠ 0 := fun h => by subst h; simp at hr0
      have hr_ne0 : (b % m == 0) = false := by simp [hr0]
      have hb_ne0 : (b == 0) = false := by simp [hb0]
      have he_ne0 : (e == 0) = false := by simp [show e ≠ 0 by omega]
      simp only [hr_ne0, hb_ne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hcr4, hcb4, he_ne0, show ¬ (0 < e) by omega]
      delta_suffix "modInverse"
      rw [hnorm]
  · have hne_neg : ¬ (e < 0) := he_neg
    simp only [hne_neg, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcr4, hcb4]
    by_cases he0 : e = 0
    · simp [he0]
    · have he_ne0 : (e == 0) = false := by simp [he0]
      have he_pos : 0 < e := by omega
      simp only [he_ne0, Bool.false_eq_true, ↓reduceIte, he_pos]
      delta_suffix "modPow"
      simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte, hnorm]

end ModPowUnfold

/-! ## Ternary lowering and `FactRel` proofs for Rules 1–6 -/

omit sv in
private theorem lowerTotalExpr_ternary_expMod {env : List VarId} {e₁ e₂ e₃ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.App (.Builtin .ExpModInteger) e₁) e₂) e₃) = some t) :
    ∃ t₁ t₂ t₃, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      lowerTotalExpr env e₃ = some t₃ ∧
      t = .Apply (.Apply (.Apply (.Builtin .ExpModInteger) t₁) t₂) t₃ := by
  obtain ⟨tf, t₃, htf, ht₃, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := Moist.Verified.ShapeFacts.lowerTotalExpr_binary htf
  exact ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, rfl⟩

omit sv in
private theorem intLitExpr_eq {k : Int} :
    intLitExpr k = .Lit (.Integer k, .AtomicType .TypeInteger) := rfl

omit sv in
private theorem lowerTotalExpr_intLitExpr (env : List VarId) (k : Int) :
    lowerTotalExpr env (intLitExpr k) = some (.Constant (.Integer k, .AtomicType .TypeInteger)) :=
  lowerTotalExpr_lit env _ _

private theorem expMod_head_reaches (π : Stack) (ρ : CekEnv) (t₁ t₂ t₃ : Term) :
    Reaches (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .ExpModInteger) t₁) t₂) t₃))
      (.compute (.funV (.VBuiltin .ExpModInteger [] (expectedArgs .ExpModInteger)) ::
        .arg t₂ ρ :: .arg t₃ ρ :: π) ρ t₁) :=
  reaches_of_steps 5 rfl

/-- Rule 1: `ExpModInteger b e 1 ⟶ 0` when `b, e` are `knownInteger`, total, and trace-free. -/
theorem expMod_modOne_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b e : Expr}
    (hkb : knownInteger 64 Γ b = true) (htb : totalWithFacts 64 Γ b = true)
    (hke : knownInteger 64 Γ e = true) (hte : totalWithFacts 64 Γ e = true) :
    FactRel G PF Γ (.App (.App (.App (.Builtin .ExpModInteger) b) e) (intLitExpr 1))
      (intLitExpr 0) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfb : freshIn env b = true := hfresh.1.1.2
  have hfe : freshIn env e = true := hfresh.1.2
  obtain ⟨tb, te, t1, htb_low, hte_low, ht1_low, rfl⟩ := lowerTotalExpr_ternary_expMod hlow
  rw [lowerTotalExpr_intLitExpr] at ht1_low; cases ht1_low
  refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_intLitExpr env 0, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htb hF hd hfb
    (wellSized_of_wellFormed henv) htb_low
  obtain ⟨bi, rfl⟩ := knownInteger_sound PF_produces 64 Γ b hkb hF hd htb_low hvb
  obtain ⟨ve, hve⟩ := totalWithFacts_sound PF_hP 64 Γ e hte hF hd hfe
    (wellSized_of_wellFormed henv) hte_low
  obtain ⟨ei, rfl⟩ := knownInteger_sound PF_produces 64 Γ e hke hF hd hte_low hve
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .ExpModInteger) tb) te)
        (.Constant (.Integer 1, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Integer 0))) := by
    refine reaches_trans (expMod_head_reaches π ρ tb te _) ?_
    refine reaches_trans (halts_on_stack hvb _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hve _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_expMod_modOne bi ei)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 2: `ExpModInteger 1 e m ⟶ 1` when `1 < m ≤ expModBound` and `e` is
    `universalBoundedInt64`, total, and trace-free. -/
theorem expMod_baseOne_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e : Expr} {m : Int}
    (hm1 : 1 < m) (hmB : m ≤ expModBound)
    (hue : universalBoundedInt64 64 Γ e = true) (hte : totalWithFacts 64 Γ e = true) :
    FactRel G PF Γ (.App (.App (.App (.Builtin .ExpModInteger) (intLitExpr 1)) e) (intLitExpr m))
      (intLitExpr 1) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfe : freshIn env e = true := hfresh.1.2
  obtain ⟨t1, te, tm, ht1_low, hte_low, htm_low, rfl⟩ := lowerTotalExpr_ternary_expMod hlow
  rw [lowerTotalExpr_intLitExpr] at ht1_low; cases ht1_low
  rw [lowerTotalExpr_intLitExpr] at htm_low; cases htm_low
  refine ⟨.Constant (.Integer 1, .AtomicType .TypeInteger), lowerTotalExpr_intLitExpr env 1, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ve, hve⟩ := totalWithFacts_sound PF_hP 64 Γ e hte hF hd hfe
    (wellSized_of_wellFormed henv) hte_low
  obtain ⟨ei, rfl, _, he66, _⟩ := universalBoundedInt64_sound PF_produces 64 Γ e hue hF hd hte_low hve
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .ExpModInteger)
        (.Constant (.Integer 1, .AtomicType .TypeInteger))) te)
        (.Constant (.Integer m, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Integer 1))) := by
    refine reaches_trans (expMod_head_reaches π ρ _ te _) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hve _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_expMod_baseOne hm1 hmB he66)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3: `ExpModInteger b 0 m ⟶ 1` when `1 < m ≤ expModBound` and `b` is
    `universalBoundedInt64`, total, and trace-free. -/
theorem expMod_expZero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : Expr} {m : Int}
    (hm1 : 1 < m) (hmB : m ≤ expModBound)
    (hub : universalBoundedInt64 64 Γ b = true) (htb : totalWithFacts 64 Γ b = true) :
    FactRel G PF Γ (.App (.App (.App (.Builtin .ExpModInteger) b) (intLitExpr 0)) (intLitExpr m))
      (intLitExpr 1) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfb : freshIn env b = true := hfresh.1.1.2
  obtain ⟨tb, t0, tm, htb_low, ht0_low, htm_low, rfl⟩ := lowerTotalExpr_ternary_expMod hlow
  rw [lowerTotalExpr_intLitExpr] at ht0_low; cases ht0_low
  rw [lowerTotalExpr_intLitExpr] at htm_low; cases htm_low
  refine ⟨.Constant (.Integer 1, .AtomicType .TypeInteger), lowerTotalExpr_intLitExpr env 1, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htb hF hd hfb
    (wellSized_of_wellFormed henv) htb_low
  obtain ⟨bi, rfl, _, hb66, _⟩ := universalBoundedInt64_sound PF_produces 64 Γ b hub hF hd htb_low hvb
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .ExpModInteger) tb)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)))
        (.Constant (.Integer m, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Integer 1))) := by
    refine reaches_trans (expMod_head_reaches π ρ tb _ _) ?_
    refine reaches_trans (halts_on_stack hvb _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_expMod_expZero hm1 hmB hb66)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4: `ExpModInteger 0 e m ⟶ 0` when `1 < m ≤ expModBound` and `e` is
    `knownPosBoundedInt`, total, and trace-free. -/
theorem expMod_baseZero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e : Expr} {m : Int}
    (hm1 : 1 < m) (hmB : m ≤ expModBound)
    (hpe : knownPosBoundedInt 64 Γ e = true) (hte : totalWithFacts 64 Γ e = true) :
    FactRel G PF Γ (.App (.App (.App (.Builtin .ExpModInteger) (intLitExpr 0)) e) (intLitExpr m))
      (intLitExpr 0) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfe : freshIn env e = true := hfresh.1.2
  obtain ⟨t0, te, tm, ht0_low, hte_low, htm_low, rfl⟩ := lowerTotalExpr_ternary_expMod hlow
  rw [lowerTotalExpr_intLitExpr] at ht0_low; cases ht0_low
  rw [lowerTotalExpr_intLitExpr] at htm_low; cases htm_low
  refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_intLitExpr env 0, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ve, hve⟩ := totalWithFacts_sound PF_hP 64 Γ e hte hF hd hfe
    (wellSized_of_wellFormed henv) hte_low
  obtain ⟨ei, rfl, he0, he64⟩ := knownPosBoundedInt_sound PF_produces 64 Γ e hpe hF hd hte_low hve
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .ExpModInteger)
        (.Constant (.Integer 0, .AtomicType .TypeInteger))) te)
        (.Constant (.Integer m, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Integer 0))) := by
    refine reaches_trans (expMod_head_reaches π ρ _ te _) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hve _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_expMod_baseZero hm1 hmB he0 he64)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 5: `ExpModInteger b 1 m ⟶ ModInteger b m` when `1 < m ≤ expModBound` and `b`
    is `universalBoundedInt64`. Preserves evaluation order, errors, divergence, and traces of `b`. -/
theorem expMod_expOne_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : Expr} {m : Int}
    (hm1 : 1 < m) (hmB : m ≤ expModBound) (hub : universalBoundedInt64 64 Γ b = true) :
    FactRel G PF Γ (.App (.App (.App (.Builtin .ExpModInteger) b) (intLitExpr 1)) (intLitExpr m))
      (.App (.App (.Builtin .ModInteger) b) (intLitExpr m)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨tb, t1, tm, htb_low, ht1_low, htm_low, rfl⟩ := lowerTotalExpr_ternary_expMod hlow
  rw [lowerTotalExpr_intLitExpr] at ht1_low; cases ht1_low
  rw [lowerTotalExpr_intLitExpr] at htm_low; cases htm_low
  refine ⟨.Apply (.Apply (.Builtin .ModInteger) tb) (.Constant (.Integer m, .AtomicType .TypeInteger)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htb_low, intLitExpr], ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (expMod_head_reaches π ρ tb _ _) (reaches_of_steps 4 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro vb hvb
  obtain ⟨bi, rfl, hbok, hb66, _⟩ := universalBoundedInt64_sound PF_produces 64 Γ b hub hF hd htb_low hvb
  have hmok : cIntegerOk sv m = true := cIntegerOk_of_expModBound sv (by omega) hmB
  obtain ⟨hexp, hmod⟩ := eval_expMod_expOne hm1 hmB hb66 hbok hmok
  have hfinL : Reaches
      (.ret (.funV (.VBuiltin .ExpModInteger [] (expectedArgs .ExpModInteger)) ::
        .arg (.Constant (.Integer 1, .AtomicType .TypeInteger)) ρ ::
        .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π) (.VCon (.Integer bi)))
      (.ret π (.VCon (.Integer (bi % m)))) := by
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl hexp
  have hfinR : Reaches
      (.ret (.funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
        .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π) (.VCon (.Integer bi)))
      (.ret π (.VCon (.Integer (bi % m)))) := by
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl hmod
  exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 6: `ExpModInteger (ModInteger b m) e m ⟶ ExpModInteger b e m` when `1 < m < 2 ^ 64`
    and `b, e` are `universalBoundedInt64`. -/
theorem expMod_modBase_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b e : Expr} {m : Int}
    (hm1 : 1 < m) (hmB : m < 2 ^ 64)
    (hub : universalBoundedInt64 64 Γ b = true) (hue : universalBoundedInt64 64 Γ e = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .ExpModInteger)
        (.App (.App (.Builtin .ModInteger) b) (intLitExpr m))) e) (intLitExpr m))
      (.App (.App (.App (.Builtin .ExpModInteger) b) e) (intLitExpr m)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨tmod, te, tm, htmod_low, hte_low, htm_low, rfl⟩ := lowerTotalExpr_ternary_expMod hlow
  obtain ⟨tb, tm', htb_low, htm'_low, rfl⟩ := Moist.Verified.ShapeFacts.lowerTotalExpr_binary htmod_low
  rw [lowerTotalExpr_intLitExpr] at htm_low; cases htm_low
  rw [lowerTotalExpr_intLitExpr] at htm'_low; cases htm'_low
  refine ⟨.Apply (.Apply (.Apply (.Builtin .ExpModInteger) tb) te)
      (.Constant (.Integer m, .AtomicType .TypeInteger)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit,
      htb_low, hte_low, intLitExpr], ?_⟩
  intro ρ π henv hlen hπ hF
  have hlhs0 : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .ExpModInteger)
        (.Apply (.Apply (.Builtin .ModInteger) tb) (.Constant (.Integer m, .AtomicType .TypeInteger)))) te)
        (.Constant (.Integer m, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
        .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ ::
        .funV (.VBuiltin .ExpModInteger [] (expectedArgs .ExpModInteger)) ::
        .arg te ρ :: .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π) ρ tb) :=
    reaches_trans (expMod_head_reaches π ρ _ te _) (reaches_of_steps 4 rfl)
  refine obsRefines_of_reaches hlhs0 (expMod_head_reaches π ρ tb te _) ?_
  refine obsRefines_of_continuation ?_
  intro vb hvb
  obtain ⟨bi, rfl, hbok, hb66, _⟩ := universalBoundedInt64_sound PF_produces 64 Γ b hub hF hd htb_low hvb
  have hmok : cIntegerOk sv m = true := cIntegerOk_of_natAbs_lt sv m (by
    have hpow : ((2 : Int) ^ 64) = ((2 ^ 64 : Nat) : Int) := by decide
    omega)
  have hm_mod : evalBuiltin .ModInteger [.VCon (.Integer m), .VCon (.Integer bi)] =
      some (.VCon (.Integer (bi % m))) :=
    (eval_expMod_mod_base hm1 hmB hb66 (by decide : (0 : Int).natAbs < 2 ^ 66) hbok hmok).1
  have hlhs1 : Reaches
      (.ret (.funV (.VBuiltin .ModInteger [] (expectedArgs .ModInteger)) ::
        .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ ::
        .funV (.VBuiltin .ExpModInteger [] (expectedArgs .ExpModInteger)) ::
        .arg te ρ :: .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π)
        (.VCon (.Integer bi)))
      (.compute (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer (bi % m))]
        (.more .argV (.one .argV))) :: .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π)
        ρ te) := by
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hm_mod) ?_
    exact ret_builtin_partial_arg rfl rfl
  have hrhs1 : Reaches
      (.ret (.funV (.VBuiltin .ExpModInteger [] (expectedArgs .ExpModInteger)) ::
        .arg te ρ :: .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π)
        (.VCon (.Integer bi)))
      (.compute (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer bi)]
        (.more .argV (.one .argV))) :: .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π)
        ρ te) :=
    ret_builtin_partial_arg rfl rfl
  refine obsRefines_of_reaches hlhs1 hrhs1 ?_
  refine obsRefines_of_continuation ?_
  intro ve hve
  obtain ⟨ei, rfl, _, he66, _⟩ := universalBoundedInt64_sound PF_produces 64 Γ e hue hF hd hte_low hve
  have heval_eq := (eval_expMod_mod_base hm1 hmB hb66 he66 hbok hmok).2
  have hlhs2 : Reaches
      (.ret (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer (bi % m))]
        (.more .argV (.one .argV))) :: .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π)
        (.VCon (.Integer ei)))
      (.ret (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer ei), .VCon (.Integer (bi % m))]
        (.one .argV)) :: π) (.VCon (.Integer m))) := by
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    exact halts_on_stack (halts_constant_of _ _) _
  have hrhs2 : Reaches
      (.ret (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer bi)]
        (.more .argV (.one .argV))) :: .arg (.Constant (.Integer m, .AtomicType .TypeInteger)) ρ :: π)
        (.VCon (.Integer ei)))
      (.ret (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer ei), .VCon (.Integer bi)]
        (.one .argV)) :: π) (.VCon (.Integer m))) := by
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    exact halts_on_stack (halts_constant_of _ _) _
  refine obsRefines_of_reaches hlhs2 hrhs2 ?_
  cases hres : evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer ei), .VCon (.Integer bi)] with
  | some r =>
    have hresL : evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer ei), .VCon (.Integer (bi % m))] =
        some r := by rw [heval_eq, hres]
    exact obsRefines_of_reaches (ret_builtin_final rfl rfl hresL) (ret_builtin_final rfl rfl hres)
      (obsRefines_refl _)
  | none =>
    have hresL : evalBuiltin .ExpModInteger [.VCon (.Integer m), .VCon (.Integer ei), .VCon (.Integer (bi % m))] =
        none := by rw [heval_eq, hres]
    have herrL : Reaches
        (.ret (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer ei), .VCon (.Integer (bi % m))]
          (.one .argV)) :: π) (.VCon (.Integer m))) .error :=
      ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hresL]⟩
    have herrR : Reaches
        (.ret (.funV (.VBuiltin .ExpModInteger [.VCon (.Integer ei), .VCon (.Integer bi)]
          (.one .argV)) :: π) (.VCon (.Integer m))) .error :=
      ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hres]⟩
    exact obsRefines_of_reaches herrL herrR (obsRefines_refl .error)

/-! ## Freshness preservation -/

omit sv in
theorem expModRule6Rewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (expModRule6Rewrite Γ e) = true := by
  unfold expModRule6Rewrite
  split
  · rename_i b m e' m'
    split
    · simp only [freshIn, Bool.and_eq_true] at hf
      simp [freshIn, intLitExpr, hf.1.1.2.1.2, hf.1.2]
    · exact hf
  · exact hf

omit sv in
theorem expModBasicRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (expModBasicRewrite Γ e) = true := by
  unfold expModBasicRewrite
  split
  · rename_i b e' m
    simp only [freshIn, Bool.and_eq_true] at hf
    have hlit : ∀ k, freshIn avoid (intLitExpr k) = true := fun k => by simp [intLitExpr, freshIn]
    split
    · split
      · exact hlit 0
      · simp [freshIn, hf.1.1.2, hf.1.2]
    · split
      · split
        · exact hlit 1
        · split
          · exact hlit 1
          · split
            · exact hlit 0
            · split
              · simp [freshIn, intLitExpr, hf.1.1.2]
              · simp [freshIn, hf.1.1.2, hf.1.2]
      · simp [freshIn, hf.1.1.2, hf.1.2]
  · exact hf

omit sv in
theorem expModRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (expModRewrite Γ e) = true :=
  expModBasicRewrite_fresh (expModRule6Rewrite_fresh hf)

omit sv in
mutual
  theorem expModWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (expModWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [expModWalk]
      exact expModBindings_fresh body
        (fun Γ' avoid' hf' => expModWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => expModWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [expModWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, expModWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [expModWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, expModWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .App f a =>
      rw [expModWalk]
      apply expModRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨expModWalk_fresh f Γ avoid hf.1, expModWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [expModWalk]
      simp only [freshIn] at hf ⊢
      exact expModWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [expModWalk]
      simp only [freshIn] at hf ⊢
      exact expModWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [expModWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact expModWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [expModWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨expModWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact expModWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error => rw [expModWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem expModBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (expModWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (expModWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (expModBindings Γ bindings).1
            (expModWalk (expModBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [expModBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [expModBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      rw [freshIn_let_cons, freshIn_let_single]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        expModBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, expModWalk Γ r) :: Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

/-! ## `FactRel` soundness of `expModRewrite` and `expModWalk` -/

theorem expModRule6Rewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (expModRule6Rewrite Γ e) := by
  unfold expModRule6Rewrite
  split
  · rename_i b m e' m'
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨⟨⟨rfl, hm1, hmB⟩, hub⟩, hue⟩ := hcond
      exact expMod_modBase_factRel hm1 hmB hub hue
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem expModBasicRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (expModBasicRewrite Γ e) := by
  unfold expModBasicRewrite
  split
  · rename_i b e' m
    split
    · rename_i hm1
      obtain rfl : m = 1 := beq_iff_eq.mp hm1
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact expMod_modOne_factRel hcond.1.1.1.1.1 hcond.1.1.1.1.2 hcond.1.1.2 hcond.1.2
      · exact FactRel.refl _ _ _ _
    · split
      · rename_i _ hrange
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
        obtain ⟨hm1, hmB⟩ := hrange
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1.1.1]
          exact expMod_baseOne_factRel hm1 hmB hcond.1.1.2 hcond.1.2
        · split
          · rename_i _ hcond
            simp only [Bool.and_eq_true] at hcond
            rw [isIntegerLiteral_eq hcond.1.1.1]
            exact expMod_expZero_factRel hm1 hmB hcond.1.1.2 hcond.1.2
          · split
            · rename_i _ _ hcond
              simp only [Bool.and_eq_true] at hcond
              rw [isIntegerLiteral_eq hcond.1.1.1]
              exact expMod_baseZero_factRel hm1 hmB hcond.1.1.2 hcond.1.2
            · split
              · rename_i _ _ _ hcond
                simp only [Bool.and_eq_true] at hcond
                rw [isIntegerLiteral_eq hcond.1]
                exact expMod_expOne_factRel hm1 hmB hcond.2
              · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem expModRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (expModRewrite Γ e) :=
  (expModRule6Rewrite_factRel Γ e).trans (expModBasicRewrite_factRel Γ _)
    (fun _ _ hf => expModRule6Rewrite_fresh hf)

theorem expModBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) PF Γ body (expModWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
      freshIn avoid body = true → freshIn avoid (expModWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (expModWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid b.2.1 = true → freshIn avoid (expModWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (expModBindings Γ bindings).1
            (expModWalk (expModBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [expModBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [expModBindings]
    simp only []
    have ih := expModBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, expModWalk Γ r) :: Γ)
    exact ((FactRel.let_single (er := er) (expModWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih (fun env _ _ _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem expModWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) PF Γ e (expModWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [expModWalk]
    exact expModBindings_factRel body
      (fun Γ' => expModWalk_factRel body Γ')
      (fun Γ' avoid' hf' => expModWalk_fresh body Γ' avoid' hf')
      bindings
      (fun b hb Γ' => expModWalk_factRel b.2.1 Γ')
      (fun b hb Γ' avoid' hf' => expModWalk_fresh b.2.1 Γ' avoid' hf') Γ
  | .Lam x b =>
    rw [expModWalk]
    exact (expModWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [expModWalk]
    cases b with
    | Lam x inner =>
      rw [expModWalk]
      exact (expModWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [expModWalk]
    refine ((expModWalk_factRel f Γ).app (expModWalk_factRel a Γ)).trans
      (expModRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨expModWalk_fresh f Γ env hf.1, expModWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [expModWalk]
    exact (expModWalk_factRel b Γ).force
  | .Delay b =>
    rw [expModWalk]
    exact (expModWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [expModWalk]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => expModWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [expModWalk]
    exact FactRel.case (expModWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => expModWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [expModWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ExpModAlgebra

namespace Moist.Verified.ExpModAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.ExpModAlgebra

/-- W2-M4 (`simplifyExpMod`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyExpMod_refines (e : Expr) : MIRCtxRefines e (simplifyExpMod e) := by
  unfold simplifyExpMod
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (expModWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ExpModAlgebra
