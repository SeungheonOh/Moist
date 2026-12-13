import Lean
import Moist.MIR.Optimize.Advanced.IntegerMulDiv
import Moist.Verified.ByteListAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Integer Multiplicative & Divisive Simplification (`simplifyIntMulDiv`)

Proves `simplifyIntMulDiv_refines : ∀ [sv : SemVariant] (e : Expr), MIRCtxRefines e (simplifyIntMulDiv e)`
across every semantics variant (`C` and `E`):

1. `boundedIntVal_sound`: any halting evaluation of a `boundedIntVal` expression yields
   `.VCon (.Integer i)` with `cIntegerOk sv i = true` (and `i.natAbs < 2 ^ 64` under Variant E).
2. Builtin evaluation identities for `0`, `1`, `-1`, and `x - x`.
3. `FactRel` soundness of `intMulDivRewrite` and `intMulDivWalk`, freshness preservation
   (`intMulDivWalk_fresh`), and top-level `simplifyIntMulDiv_refines`.
-/

namespace Moist.Verified.ShapeFacts.IntegerMulDiv

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.IntegerMulDiv
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra (BoundedByteStringValue boundedByteString_sound)

/-! ## Value predicate and `SemVariant` bounds -/

/-- An integer constant guaranteed to satisfy `cIntegerOk sv i = true`, and
    specifically `i.natAbs < 2 ^ 64` under Variant E. -/
def BoundedIntVal (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ cIntegerOk sv i = true ∧ (sv = .E → i.natAbs < 2 ^ 64)

omit sv in
theorem cByteStringOk_E_size_le (bs : ByteArray) (h : cByteStringOk .E bs = true) :
    bs.size ≤ maxBoundByteString := by
  simpa [cByteStringOk, SemVariant.ensurable] using h

theorem boundedIntVal_of_natAbs_lt (i : Int) (h : i.natAbs < 2 ^ 64) :
    BoundedIntVal sv (.VCon (.Integer i)) :=
  ⟨i, rfl, cIntegerOk_of_natAbs_lt sv i h, fun _ => h⟩

theorem boundedIntVal_of_cByteStringOk (bs : ByteArray) (i : Int)
    (hok : cByteStringOk sv bs = true) (hE : cByteStringOk .E bs = true → i.natAbs < 2 ^ 64) :
    BoundedIntVal sv (.VCon (.Integer i)) := by
  cases sv
  · exact ⟨i, rfl, rfl, fun h => by cases h⟩
  · have hi := hE hok
    exact ⟨i, rfl, cIntegerOk_of_natAbs_lt .E i hi, fun _ => hi⟩

/-! ## Builtin bound helpers (including `private` helpers in `Builtins.lean`) -/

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

omit sv in
private theorem natAbs_lt_of_bound {x : Int} {n : Nat} (h1 : -1 ≤ x) (h2 : x ≤ Int.ofNat n)
    (hn : max 1 n < 2 ^ 64) : x.natAbs < 2 ^ 64 := by
  simp only [Int.ofNat_eq_natCast] at h2
  omega

omit sv in
private theorem countSetBits_lt_of_bound {x n : Nat} (h1 : x ≤ 8 * n) (hn : 8 * n < 2 ^ 64) :
    (Int.ofNat x).natAbs < 2 ^ 64 := by
  change x < 2 ^ 64
  omega

theorem indexByteString_bounded {vs : List CekValue} {v : CekValue}
    (hlen : vs.length = valueArity (expectedArgs .IndexByteString))
    (h : evalBuiltin .IndexByteString vs = some v) :
    BoundedIntVal sv v := by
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
    apply boundedIntVal_of_natAbs_lt
    have hlt : (bs.get! idx.toNat).toNat < 256 := UInt8.toNat_lt _
    change (bs.get! idx.toNat).toNat < 2 ^ 64
    have : (256 : Nat) < 2 ^ 64 := by decide
    omega
  · cases hc

theorem countSetBits_bounded {vs : List CekValue} {v : CekValue}
    (hlen : vs.length = valueArity (expectedArgs .CountSetBits))
    (h : evalBuiltin .CountSetBits vs = some v) :
    BoundedIntVal sv v := by
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) h
  have hlen1 : vs.length = 1 := by simpa [expectedArgs, valueArity] using hlen
  rw [← hcs] at hlen1
  rcases cs with _ | ⟨x, _ | rest⟩ <;> simp at hlen1
  cases x <;> (try cases hc)
  rename_i bs
  dsimp [evalBuiltinConst] at hc
  split at hc
  · cases hc
    rename_i hok
    delta_suffix "countSetBitsBS"
    apply boundedIntVal_of_cByteStringOk bs _ hok
    intro hE
    have hsz : bs.size ≤ maxBoundByteString := cByteStringOk_E_size_le bs hE
    have hmax : maxBoundByteString = 65536 := rfl
    have hpow : 8 * bs.size < 2 ^ 64 := by
      have : 8 * (65536 : Nat) < 2 ^ 64 := by decide
      omega
    refine countSetBits_lt_of_bound ?_ hpow
    simpa only [Nat.sub_zero, Nat.zero_add] using
      go_countSetBits_le _
        (fun bs i acc => by rw_private_eq_def "countSetBitsBS.go"; delta_suffix "popcount8"; rfl)
        bs bs.size 0 0 (Nat.le_refl _)
  · cases hc

theorem findFirstSetBit_bounded {vs : List CekValue} {v : CekValue}
    (hlen : vs.length = valueArity (expectedArgs .FindFirstSetBit))
    (h : evalBuiltin .FindFirstSetBit vs = some v) :
    BoundedIntVal sv v := by
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) h
  have hlen1 : vs.length = 1 := by simpa [expectedArgs, valueArity] using hlen
  rw [← hcs] at hlen1
  rcases cs with _ | ⟨x, _ | rest⟩ <;> simp at hlen1
  cases x <;> (try cases hc)
  rename_i bs
  dsimp [evalBuiltinConst] at hc
  split at hc
  · cases hc
    rename_i hok
    delta_suffix "findFirstSetBitBS"
    apply boundedIntVal_of_cByteStringOk bs _ hok
    intro hE
    have hsz : bs.size ≤ maxBoundByteString := cByteStringOk_E_size_le bs hE
    have hmax : maxBoundByteString = 65536 := rfl
    have hpow : max 1 (bs.size * 8) < 2 ^ 64 := by
      have : (65536 : Nat) * 8 < 2 ^ 64 := by decide
      omega
    refine natAbs_lt_of_bound (n := bs.size * 8) ?_ ?_ hpow
    · exact (go_findFirstSetBit_bound _
        (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
        bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).1
    · exact (go_findFirstSetBit_bound _
        (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
        bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)).2
  · cases hc

theorem eval_div_neg_one (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .DivideInteger [.VCon (.Integer (-1)), .VCon (.Integer x)] =
      some (.VCon (.Integer (-x))) := by
  rw [eval_binary_consts .DivideInteger x (-1) rfl]
  have hneg1 : cIntegerOk sv (-1) = true := cIntegerOk_of_natAbs_lt sv (-1) (by decide)
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hx, hneg1])]
  delta_suffix "haskellDiv"
  simp [Int.tdiv_neg, Int.tdiv_one, Int.tmod_neg, Int.tmod_one]

theorem eval_mod_neg_one (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .ModInteger [.VCon (.Integer (-1)), .VCon (.Integer x)] =
      some (.VCon (.Integer 0)) := by
  rw [eval_binary_consts .ModInteger x (-1) rfl]
  have hneg1 : cIntegerOk sv (-1) = true := cIntegerOk_of_natAbs_lt sv (-1) (by decide)
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hx, hneg1])]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  simp [Int.tdiv_neg, Int.tdiv_one, Int.tmod_neg, Int.tmod_one]

end PrivateUnfold

/-! ## Soundness of `boundedIntVal` -/

theorem lengthOfByteString_bounded {env : List VarId} {ρ : CekEnv} {ta : Term}
    {wf wa v : CekValue} {n : Nat} {Γ : List (VarId × Expr)} {a : Expr}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v)
    (hb : boundedByteString n Γ a = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hta : lowerTotalExpr env a = some ta) (hwa : Halts ρ ta wa)
    (hstate : BuiltinState .LengthOfByteString (.one .argV) wf)
    (rest : Reaches (.ret [.funV wf] wa) (.halt v)) :
    BoundedIntVal sv v := by
  obtain ⟨args, rfl, hlen⟩ := hstate
  have hnil : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ =>
      change _ + 1 + 1 = 1 at hlen
      omega
  subst hnil
  have heval : evalBuiltin .LengthOfByteString [wa] = some v := by
    rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
      · cases ht
      · exact heval
  obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound hP n Γ a hb hfacts hd hta hwa
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at heval
  dsimp [evalBuiltinConst] at heval
  cases heval
  apply boundedIntVal_of_cByteStringOk bs _ hok
  intro hE
  have hsz := cByteStringOk_E_size_le bs hE
  have hmax : maxBoundByteString = 65536 := rfl
  have hpow : (65536 : Nat) < 2 ^ 64 := by decide
  change bs.size < 2 ^ 64
  omega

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
      rename_i val aty
      cases aty <;> simp at h
      exact boundedIntVal_of_natAbs_lt val h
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
          exact indexByteString_bounded (saturated_apply hstate rest).choose_spec.1
            (saturated_apply hstate rest).choose_spec.2
        | .LengthOfByteString =>
          exact lengthOfByteString_bounded hP hb hfacts hd hta hwa hstate rest
        | .CountSetBits =>
          exact countSetBits_bounded (saturated_apply hstate rest).choose_spec.1
            (saturated_apply hstate rest).choose_spec.2
        | .FindFirstSetBit =>
          exact findFirstSetBit_bounded (saturated_apply hstate rest).choose_spec.1
            (saturated_apply hstate rest).choose_spec.2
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
      simp only [boundedIntVal, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedIntVal sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hok, hE⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hok, hE⟩⟩
    | _ => simp [boundedIntVal] at h

/-! ## Builtin evaluation lemmas for `cIntegerOk sv x = true` -/

macro "int_arm_ok" hx:term:max hy:term:max : tactic => `(tactic| (
  rw [eval_binary_consts _ _ _ rfl]
  show Option.map _ (@ite _ _ _ _ _) = _
  have hx_ok := $hx
  have hy_ok := $hy
  rw [if_pos (by simp [hx_ok, hy_ok])]
  try simp [haskellDiv_one, haskellMod_one, Int.tdiv_neg, Int.tdiv_one, Int.tmod_neg, Int.tmod_one]))

theorem eval_add_zero_left_ok (y : Int) (hy : cIntegerOk sv y = true) :
    evalBuiltin .AddInteger [.VCon (.Integer y), .VCon (.Integer 0)] = some (.VCon (.Integer y)) := by
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  int_arm_ok h0 hy

theorem eval_add_zero_right_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .AddInteger [.VCon (.Integer 0), .VCon (.Integer x)] = some (.VCon (.Integer x)) := by
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  int_arm_ok hx h0

theorem eval_sub_zero_right_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .SubtractInteger [.VCon (.Integer 0), .VCon (.Integer x)] = some (.VCon (.Integer x)) := by
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  int_arm_ok hx h0

theorem eval_sub_zero_left_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .SubtractInteger [.VCon (.Integer x), .VCon (.Integer 0)] = some (.VCon (.Integer (-x))) := by
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  int_arm_ok h0 hx

theorem eval_sub_self_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .SubtractInteger [.VCon (.Integer x), .VCon (.Integer x)] = some (.VCon (.Integer 0)) := by
  int_arm_ok hx hx

theorem eval_mul_one_left_ok (y : Int) (hy : cIntegerOk sv y = true) :
    evalBuiltin .MultiplyInteger [.VCon (.Integer y), .VCon (.Integer 1)] = some (.VCon (.Integer y)) := by
  have h1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
  int_arm_ok h1 hy

theorem eval_mul_one_right_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .MultiplyInteger [.VCon (.Integer 1), .VCon (.Integer x)] = some (.VCon (.Integer x)) := by
  have h1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
  int_arm_ok hx h1

theorem eval_mul_neg_one_left_ok (y : Int) (hy : cIntegerOk sv y = true) :
    evalBuiltin .MultiplyInteger [.VCon (.Integer y), .VCon (.Integer (-1))] = some (.VCon (.Integer (-y))) := by
  have hn1 : cIntegerOk sv (-1) = true := cIntegerOk_of_natAbs_lt sv (-1) (by decide)
  int_arm_ok hn1 hy

theorem eval_mul_neg_one_right_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .MultiplyInteger [.VCon (.Integer (-1)), .VCon (.Integer x)] = some (.VCon (.Integer (-x))) := by
  have hn1 : cIntegerOk sv (-1) = true := cIntegerOk_of_natAbs_lt sv (-1) (by decide)
  int_arm_ok hx hn1

theorem eval_mul_zero_left_ok (y : Int) (hy : cIntegerOk sv y = true) :
    evalBuiltin .MultiplyInteger [.VCon (.Integer y), .VCon (.Integer 0)] = some (.VCon (.Integer 0)) := by
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  int_arm_ok h0 hy

theorem eval_mul_zero_right_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .MultiplyInteger [.VCon (.Integer 0), .VCon (.Integer x)] = some (.VCon (.Integer 0)) := by
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  int_arm_ok hx h0

theorem eval_div_one_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .DivideInteger [.VCon (.Integer 1), .VCon (.Integer x)] = some (.VCon (.Integer x)) := by
  have h1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
  int_arm_ok hx h1

theorem eval_quot_one_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .QuotientInteger [.VCon (.Integer 1), .VCon (.Integer x)] = some (.VCon (.Integer x)) := by
  have h1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
  int_arm_ok hx h1

theorem eval_quot_neg_one_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .QuotientInteger [.VCon (.Integer (-1)), .VCon (.Integer x)] = some (.VCon (.Integer (-x))) := by
  have hn1 : cIntegerOk sv (-1) = true := cIntegerOk_of_natAbs_lt sv (-1) (by decide)
  int_arm_ok hx hn1

theorem eval_mod_one_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .ModInteger [.VCon (.Integer 1), .VCon (.Integer x)] = some (.VCon (.Integer 0)) := by
  have h1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
  int_arm_ok hx h1

theorem eval_rem_one_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .RemainderInteger [.VCon (.Integer 1), .VCon (.Integer x)] = some (.VCon (.Integer 0)) := by
  have h1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
  int_arm_ok hx h1

theorem eval_rem_neg_one_ok (x : Int) (hx : cIntegerOk sv x = true) :
    evalBuiltin .RemainderInteger [.VCon (.Integer (-1)), .VCon (.Integer x)] = some (.VCon (.Integer 0)) := by
  have hn1 : cIntegerOk sv (-1) = true := cIntegerOk_of_natAbs_lt sv (-1) (by decide)
  int_arm_ok hx hn1

/-! ## Generic `FactRel` schemas for `intMulDivRewrite` -/

omit sv in
theorem lowerTotalExpr_negIntExpr (env : List VarId) (e : Expr) :
    lowerTotalExpr env (negIntExpr e) =
      (do let t ← lowerTotalExpr env e
          some (.Apply (.Apply (.Builtin .SubtractInteger)
            (.Constant (.Integer 0, .AtomicType .TypeInteger))) t)) := by
  simp only [negIntExpr, zeroIntLit, MIR.lowerTotalExpr_app, lowerTotalExpr_builtin,
    lowerTotalExpr_lit]
  rfl

omit sv in
theorem lowerTotalExpr_zeroIntLit (env : List VarId) :
    lowerTotalExpr env zeroIntLit = some (.Constant (.Integer 0, .AtomicType .TypeInteger)) :=
  lowerTotalExpr_lit env _ _

theorem left_neutral_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun} {k : Int}
    {e₂ : Expr} (hb : binaryInteger b) (hbounded : boundedIntVal 64 Γ e₂ = true)
    (hop : ∀ y, cIntegerOk sv y = true →
      evalBuiltin b [.VCon (.Integer y), .VCon (.Integer k)] = some (.VCon (.Integer y))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) (intLit k)) e₂) e₂ := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht₁; cases ht₁
  refine ⟨t₂, ht₂, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (left_literal_reaches hb π ρ k t₂) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨y, rfl, hy, _⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ e₂ hbounded hF hd ht₂ hv
  exact obsRefines_of_reaches (reaches_of_steps 1 (bin_final (hop y hy))) (reaches_refl _)
    (obsRefines_refl _)

theorem right_neutral_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun} {k : Int}
    {e₁ : Expr} (hb : binaryInteger b) (hbounded : boundedIntVal 64 Γ e₁ = true)
    (hop : ∀ x, cIntegerOk sv x = true →
      evalBuiltin b [.VCon (.Integer k), .VCon (.Integer x)] = some (.VCon (.Integer x))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) e₁) (intLit k)) e₁ := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht₂; cases ht₂
  refine ⟨t₁, ht₁, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 4 (bin_head b π ρ t₁ _)) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨x, rfl, hx, _⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ e₁ hbounded hF hd ht₁ hv
  exact obsRefines_of_reaches (right_literal_finish hb (hop x hx)) (reaches_refl _)
    (obsRefines_refl _)

theorem sub_self_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {l r : VarId}
    (hlr : (l == r) = true) (hbounded : boundedIntVal 64 Γ (.Var l) = true) :
    FactRel G Produces Γ (.App (.App (.Builtin .SubtractInteger) (.Var l)) (.Var r)) zeroIntLit := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some ht₁
  rw [lowerTotalExpr_var, ← envLookupT_congr hlr, hi] at ht₂; cases ht₂
  refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_zeroIntLit env, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env l i hi; omega)
  obtain ⟨x, rfl, hx, _⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ (.Var l) hbounded hF hd ht₁
    (halts_var_of_lookup hw)
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Integer 0))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ _ _))
      (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ _ _))
          (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
            (reaches_of_steps 1 (bin_final (eval_sub_self_ok x hx))))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem left_neg_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun} {k : Int}
    {e₂ : Expr} (hb : binaryInteger b) (hbounded : boundedIntVal 64 Γ e₂ = true)
    (hop : ∀ y, cIntegerOk sv y = true →
      evalBuiltin b [.VCon (.Integer y), .VCon (.Integer k)] = some (.VCon (.Integer (-y)))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) (intLit k)) e₂) (negIntExpr e₂) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht₁; cases ht₁
  refine ⟨.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) t₂,
    by rw [lowerTotalExpr_negIntExpr, ht₂]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (left_literal_reaches hb π ρ k t₂)
    (left_literal_reaches (b := .SubtractInteger) rfl π ρ 0 t₂) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨y, rfl, hy, _⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ e₂ hbounded hF hd ht₂ hv
  exact obsRefines_of_reaches (reaches_of_steps 1 (bin_final (hop y hy)))
    (reaches_of_steps 1 (bin_final (eval_sub_zero_left_ok y hy))) (obsRefines_refl _)

theorem right_neg_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun} {k : Int}
    {e₁ : Expr} (hb : binaryInteger b) (hbounded : boundedIntVal 64 Γ e₁ = true)
    (hop : ∀ x, cIntegerOk sv x = true →
      evalBuiltin b [.VCon (.Integer k), .VCon (.Integer x)] = some (.VCon (.Integer (-x)))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) e₁) (intLit k)) (negIntExpr e₁) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht₂; cases ht₂
  refine ⟨.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) t₁,
    by rw [lowerTotalExpr_negIntExpr, ht₁]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 4 (bin_head b π ρ t₁ _))
    (left_literal_reaches (b := .SubtractInteger) rfl π ρ 0 t₁) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨x, rfl, hx, _⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ e₁ hbounded hF hd ht₁ hv
  exact obsRefines_of_reaches (right_literal_finish hb (hop x hx))
    (reaches_of_steps 1 (bin_final (eval_sub_zero_left_ok x hx))) (obsRefines_refl _)

theorem left_zero_pure_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun} {k : Int}
    {e₂ : Expr} (hb : binaryInteger b) (hpure : isPure e₂ = true)
    (hbounded : boundedIntVal 64 Γ e₂ = true)
    (hop : ∀ y, cIntegerOk sv y = true →
      evalBuiltin b [.VCon (.Integer y), .VCon (.Integer k)] = some (.VCon (.Integer 0))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) (intLit k)) e₂) zeroIntLit := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht₁; cases ht₁
  refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_zeroIntLit env, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨v, hv⟩ := Purity.isPure_halts (expandFix e₂) t₂ env ρ (Purity.isPure_expandFix e₂ hpure)
    ht₂ (wellSized_of_wellFormed henv)
  obtain ⟨y, rfl, hy, _⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ e₂ hbounded hF hd ht₂ hv
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant (.Integer k, .AtomicType .TypeInteger))) t₂))
      (.ret π (.VCon (.Integer 0))) :=
    reaches_trans (left_literal_reaches hb π ρ k t₂)
      (reaches_trans (halts_on_stack hv _) (reaches_of_steps 1 (bin_final (hop y hy))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem right_zero_pure_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun} {k : Int}
    {e₁ : Expr} (hb : binaryInteger b) (hpure : isPure e₁ = true)
    (hbounded : boundedIntVal 64 Γ e₁ = true)
    (hop : ∀ x, cIntegerOk sv x = true →
      evalBuiltin b [.VCon (.Integer k), .VCon (.Integer x)] = some (.VCon (.Integer 0))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) e₁) (intLit k)) zeroIntLit := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht₂; cases ht₂
  refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_zeroIntLit env, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨v, hv⟩ := Purity.isPure_halts (expandFix e₁) t₁ env ρ (Purity.isPure_expandFix e₁ hpure)
    ht₁ (wellSized_of_wellFormed henv)
  obtain ⟨x, rfl, hx, _⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ e₁ hbounded hF hd ht₁ hv
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) t₁) (.Constant (.Integer k, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Integer 0))) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ t₁ _))
      (reaches_trans (halts_on_stack hv _) (right_literal_finish hb (hop x hx)))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Freshness of `intMulDivRewrite` and `intMulDivWalk` -/

omit sv in
theorem negIntExpr_fresh {avoid : List VarId} {x : Expr} (hf : freshIn avoid x = true) :
    freshIn avoid (negIntExpr x) = true := by
  simp [negIntExpr, zeroIntLit, freshIn, hf]

omit sv in
theorem intMulDivRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (intMulDivRewrite Γ e) = true := by
  unfold intMulDivRewrite
  split
  · rename_i b left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    have hzero : freshIn avoid zeroIntLit = true := by simp [zeroIntLit, freshIn]
    have horig : freshIn avoid (.App (.App (.Builtin b) left) right) = true := by
      simp [freshIn, hfl, hfr]
    cases b <;> dsimp only
    all_goals try exact horig
    · -- AddInteger
      split
      · exact hfl
      · split
        · exact hfr
        · exact horig
    · -- SubtractInteger
      split
      · exact hfl
      · split
        · split
          · exact hzero
          · exact horig
        · exact horig
    · -- MultiplyInteger
      split
      · exact hfl
      · split
        · exact hfr
        · split
          · exact hzero
          · split
            · exact hzero
            · split
              · exact negIntExpr_fresh hfl
              · split
                · exact negIntExpr_fresh hfr
                · exact horig
    · -- DivideInteger
      split
      · exact hfl
      · split
        · exact negIntExpr_fresh hfl
        · exact horig
    · -- QuotientInteger
      split
      · exact hfl
      · split
        · exact negIntExpr_fresh hfl
        · exact horig
    · -- RemainderInteger
      split
      · exact hzero
      · exact horig
    · -- ModInteger
      split
      · exact hzero
      · exact horig
  · exact hf

omit sv in
mutual
  theorem intMulDivWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (intMulDivWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [intMulDivWalk]
      exact intMulDivBindings_fresh body
        (fun Γ' avoid' hf' => intMulDivWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => intMulDivWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [intMulDivWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intMulDivWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [intMulDivWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intMulDivWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .App f a =>
      rw [intMulDivWalk]
      apply intMulDivRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨intMulDivWalk_fresh f Γ avoid hf.1, intMulDivWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [intMulDivWalk]
      simp only [freshIn] at hf ⊢
      exact intMulDivWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [intMulDivWalk]
      simp only [freshIn] at hf ⊢
      exact intMulDivWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [intMulDivWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intMulDivWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [intMulDivWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨intMulDivWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intMulDivWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error => rw [intMulDivWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem intMulDivBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (intMulDivWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (intMulDivWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (intMulDivBindings Γ bindings).1
            (intMulDivWalk (intMulDivBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [intMulDivBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [intMulDivBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      rw [freshIn_let_cons, freshIn_let_single]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        intMulDivBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, intMulDivWalk Γ r) :: Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

/-! ## `FactRel` soundness of `intMulDivRewrite` and `intMulDivWalk` -/

theorem intMulDivRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G Produces Γ e (intMulDivRewrite Γ e) := by
  unfold intMulDivRewrite
  split
  · rename_i b left right
    cases b
    all_goals try exact FactRel.refl _ _ _ _
    all_goals dsimp only
    · -- AddInteger
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isIntegerLiteral_eq hcond.1]
        exact right_neutral_factRel rfl hcond.2 eval_add_zero_right_ok
      · split
        · rename_i _ hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1]
          exact left_neutral_factRel rfl hcond.2 eval_add_zero_left_ok
        · exact FactRel.refl _ _ _ _
    · -- SubtractInteger
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isIntegerLiteral_eq hcond.1]
        exact right_neutral_factRel rfl hcond.2 eval_sub_zero_right_ok
      · split
        · rename_i x y
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            exact sub_self_factRel hcond.1 hcond.2
          · exact FactRel.refl _ _ _ _
        · exact FactRel.refl _ _ _ _
    · -- MultiplyInteger
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isIntegerLiteral_eq hcond.1]
        exact right_neutral_factRel rfl hcond.2 eval_mul_one_right_ok
      · split
        · rename_i _ hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1]
          exact left_neutral_factRel rfl hcond.2 eval_mul_one_left_ok
        · split
          · rename_i _ _ hcond
            simp only [Bool.and_eq_true] at hcond
            rw [isIntegerLiteral_eq hcond.1.1]
            exact right_zero_pure_factRel rfl hcond.1.2 hcond.2 eval_mul_zero_right_ok
          · split
            · rename_i _ _ _ hcond
              simp only [Bool.and_eq_true] at hcond
              rw [isIntegerLiteral_eq hcond.1.1]
              exact left_zero_pure_factRel rfl hcond.1.2 hcond.2 eval_mul_zero_left_ok
            · split
              · rename_i _ _ _ _ hcond
                simp only [Bool.and_eq_true] at hcond
                rw [isIntegerLiteral_eq hcond.1]
                exact right_neg_factRel rfl hcond.2 eval_mul_neg_one_right_ok
              · split
                · rename_i _ _ _ _ _ hcond
                  simp only [Bool.and_eq_true] at hcond
                  rw [isIntegerLiteral_eq hcond.1]
                  exact left_neg_factRel rfl hcond.2 eval_mul_neg_one_left_ok
                · exact FactRel.refl _ _ _ _
    · -- DivideInteger
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isIntegerLiteral_eq hcond.1]
        exact right_neutral_factRel rfl hcond.2 eval_div_one_ok
      · split
        · rename_i _ hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1]
          exact right_neg_factRel rfl hcond.2 eval_div_neg_one
        · exact FactRel.refl _ _ _ _
    · -- QuotientInteger
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isIntegerLiteral_eq hcond.1]
        exact right_neutral_factRel rfl hcond.2 eval_quot_one_ok
      · split
        · rename_i _ hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1]
          exact right_neg_factRel rfl hcond.2 eval_quot_neg_one_ok
        · exact FactRel.refl _ _ _ _
    · -- RemainderInteger
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
        rcases hcond.1.1 with hr | hr
        · rw [isIntegerLiteral_eq hr]
          exact right_zero_pure_factRel rfl hcond.1.2 hcond.2 eval_rem_one_ok
        · rw [isIntegerLiteral_eq hr]
          exact right_zero_pure_factRel rfl hcond.1.2 hcond.2 eval_rem_neg_one_ok
      · exact FactRel.refl _ _ _ _
    · -- ModInteger
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
        rcases hcond.1.1 with hr | hr
        · rw [isIntegerLiteral_eq hr]
          exact right_zero_pure_factRel rfl hcond.1.2 hcond.2 eval_mod_one_ok
        · rw [isIntegerLiteral_eq hr]
          exact right_zero_pure_factRel rfl hcond.1.2 hcond.2 eval_mod_neg_one
      · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem intMulDivBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) Produces Γ body (intMulDivWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
      freshIn avoid body = true → freshIn avoid (intMulDivWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) Produces Γ b.2.1 (intMulDivWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid b.2.1 = true → freshIn avoid (intMulDivWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) Produces Γ (.Let bindings body)
          (.Let (intMulDivBindings Γ bindings).1
            (intMulDivWalk (intMulDivBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [intMulDivBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [intMulDivBindings]
    simp only []
    have ih := intMulDivBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, intMulDivWalk Γ r) :: Γ)
    exact ((FactRel.let_single (er := er) (intMulDivWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih (fun _ _ _ _ _ _ hp => hp)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem intMulDivWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) Produces Γ e (intMulDivWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [intMulDivWalk]
    exact intMulDivBindings_factRel body
      (fun Γ' => intMulDivWalk_factRel body Γ')
      (fun Γ' avoid' hf' => intMulDivWalk_fresh body Γ' avoid' hf')
      bindings
      (fun b hb Γ' => intMulDivWalk_factRel b.2.1 Γ')
      (fun b hb Γ' avoid' hf' => intMulDivWalk_fresh b.2.1 Γ' avoid' hf') Γ
  | .Lam x b =>
    rw [intMulDivWalk]
    exact (intMulDivWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [intMulDivWalk]
    cases b with
    | Lam x inner =>
      rw [intMulDivWalk]
      exact (intMulDivWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [intMulDivWalk]
    refine ((intMulDivWalk_factRel f Γ).app (intMulDivWalk_factRel a Γ)).trans
      (intMulDivRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨intMulDivWalk_fresh f Γ env hf.1, intMulDivWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [intMulDivWalk]
    exact (intMulDivWalk_factRel b Γ).force
  | .Delay b =>
    rw [intMulDivWalk]
    exact (intMulDivWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [intMulDivWalk]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => intMulDivWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [intMulDivWalk]
    exact FactRel.case (intMulDivWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => intMulDivWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [intMulDivWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.IntegerMulDiv

namespace Moist.Verified.IntegerMulDiv

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.IntegerMulDiv

/-- M27 (`simplifyIntMulDiv`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyIntMulDiv_refines (e : Expr) : MIRCtxRefines e (simplifyIntMulDiv e) := by
  unfold simplifyIntMulDiv
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (intMulDivWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.IntegerMulDiv
