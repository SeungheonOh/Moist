import Lean
import Moist.MIR.Optimize.Advanced.IntegerDivMod
import Moist.Verified.IntegerMulDivSoundness
import Moist.Verified.IntegerAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Integer Division, Modulo & Cancellation Simplification (`simplifyIntDivMod`)

Proves `simplifyIntDivMod_refines : ∀ [sv : SemVariant] (e : Expr), MIRCtxRefines e (simplifyIntDivMod e)`
across every semantics variant (`C` and `E`):

1. `knownNonZeroBoundedInt_sound`: any halting evaluation of a `knownNonZeroBoundedInt`
   expression yields `.VCon (.Integer i)` with `i ≠ 0` and `cIntegerOk sv i = true`.
2. Mathematical and CEK evaluation lemmas for `haskellDiv`, `haskellMod`, `Int.tmod`,
   self-division/modulo, zero numerator, nested `ModInteger`/`RemainderInteger`,
   additive/subtractive cancellation, and negated-factor multiplication.
3. `FactRel` soundness of `intDivModRewrite` and `intDivModWalk`, freshness preservation
   (`intDivModWalk_fresh`), and top-level `simplifyIntDivMod_refines`.
-/

namespace Moist.Verified.ShapeFacts.IntegerDivMod

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.IntegerDivMod
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal zeroIntLit)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra (BoundedByteStringValue boundedByteString_sound)
open Moist.Verified.ShapeFacts.IntegerMulDiv (BoundedIntVal boundedIntVal_sound
  indexByteString_bounded countSetBits_bounded lengthOfByteString_bounded
  cByteStringOk_E_size_le lowerTotalExpr_zeroIntLit)

/-! ## Value predicates -/

/-- A nonzero integer constant satisfying `cIntegerOk sv i = true`. -/
def NonZeroBoundedIntVal (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ i ≠ 0 ∧ cIntegerOk sv i = true

/-- A non-negative integer constant satisfying `cIntegerOk sv i = true` and `i.natAbs < 2^64` under `.E`. -/
def NonNegBoundedInt64Val (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ 0 ≤ i ∧ cIntegerOk sv i = true ∧ (sv = .E → i.natAbs < 2 ^ 64)

/-! ## Builtin bound helpers and Haskell div/mod lemmas -/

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

theorem indexByteString_nonNegBounded {vs : List CekValue} {v : CekValue}
    (hlen : vs.length = valueArity (expectedArgs .IndexByteString))
    (h : evalBuiltin .IndexByteString vs = some v) :
    NonNegBoundedInt64Val sv v := by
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
    have hpow : (256 : Nat) < 2 ^ 64 := by decide
    have hnat : (Int.ofNat (bs.get! idx.toNat).toNat).natAbs < 2 ^ 64 := by
      change (bs.get! idx.toNat).toNat < 2 ^ 64; omega
    exact ⟨_, rfl, Int.natCast_nonneg _, cIntegerOk_of_natAbs_lt sv _ hnat, fun _ => hnat⟩
  · cases hc

theorem countSetBits_nonNegBounded {vs : List CekValue} {v : CekValue}
    (hlen : vs.length = valueArity (expectedArgs .CountSetBits))
    (h : evalBuiltin .CountSetBits vs = some v) :
    NonNegBoundedInt64Val sv v := by
  have ⟨i, hi, hok, hE⟩ := countSetBits_bounded (sv := sv) hlen h
  obtain ⟨cs, c, hcs, hc, heq⟩ := evalBuiltin_const (by decide) h
  have hlen1 : vs.length = 1 := by simpa [expectedArgs, valueArity] using hlen
  rw [← hcs] at hlen1
  rcases cs with _ | ⟨x, _ | rest⟩ <;> simp at hlen1
  cases x <;> (try cases hc)
  rename_i bs
  dsimp [evalBuiltinConst] at hc
  cases hbcond : cByteStringOk sv bs
  · simp [hbcond] at hc
  · simp [hbcond] at hc
    cases hc
    rw [hi] at heq
    cases heq
    exact ⟨_, hi, Int.natCast_nonneg _, hok, hE⟩

theorem lengthOfByteString_nonNegBounded {env : List VarId} {ρ : CekEnv} {ta : Term}
    {wf wa v : CekValue} {n : Nat} {Γ : List (VarId × Expr)} {a : Expr}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v)
    (hb : boundedByteString n Γ a = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hta : lowerTotalExpr env a = some ta) (hwa : Halts ρ ta wa)
    (hstate : BuiltinState .LengthOfByteString (.one .argV) wf)
    (rest : Reaches (.ret [.funV wf] wa) (.halt v)) :
    NonNegBoundedInt64Val sv v := by
  obtain ⟨i, rfl, hok, hE⟩ := lengthOfByteString_bounded hP hb hfacts hd hta hwa hstate rest
  obtain ⟨args, rfl, hlen⟩ := hstate
  have hnil : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ => change _ + 1 + 1 = 1 at hlen; omega
  subst hnil
  have heval : evalBuiltin .LengthOfByteString [wa] = some (.VCon (.Integer i)) := by
    rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
      · cases ht
      · exact heval
  obtain ⟨bs, rfl, _⟩ := boundedByteString_sound hP n Γ a hb hfacts hd hta hwa
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at heval
  dsimp [evalBuiltinConst] at heval
  cases heval
  exact ⟨Int.ofNat bs.size, rfl, Int.natCast_nonneg _, hok, hE⟩

private theorem haskellDiv_self (x : Int) (hx : x ≠ 0) :
    evalBuiltin (sv := sv) .DivideInteger [.VCon (.Integer x), .VCon (.Integer x)] =
      if cIntegerOk sv x then some (.VCon (.Integer 1)) else none := by
  rw [eval_binary_consts .DivideInteger x x rfl]
  dsimp [evalBuiltinConst]
  have hne : (x != 0) = true := bne_iff_ne.mpr hx
  simp only [hne, Bool.and_true, Bool.and_self]
  cases hc : cIntegerOk sv x
  · rfl
  · simp only [↓reduceIte, Option.map_some]
    congr 2
    delta_suffix "haskellDiv"
    simp [Int.tdiv_self hx, Int.tmod_self]

private theorem haskellMod_self (x : Int) (hx : x ≠ 0) :
    evalBuiltin (sv := sv) .ModInteger [.VCon (.Integer x), .VCon (.Integer x)] =
      if cIntegerOk sv x then some (.VCon (.Integer 0)) else none := by
  rw [eval_binary_consts .ModInteger x x rfl]
  dsimp [evalBuiltinConst]
  have hne : (x != 0) = true := bne_iff_ne.mpr hx
  simp only [hne, Bool.and_true, Bool.and_self]
  cases hc : cIntegerOk sv x
  · rfl
  · simp only [↓reduceIte, Option.map_some]
    congr 2
    delta_suffix "haskellMod"
    delta_suffix "haskellDiv"
    simp [Int.tdiv_self hx, Int.tmod_self]

theorem eval_div_self_ok {x : Int} (hx : x ≠ 0) (hok : cIntegerOk sv x = true) :
    evalBuiltin .DivideInteger [.VCon (.Integer x), .VCon (.Integer x)] =
      some (.VCon (.Integer 1)) := by
  rw [haskellDiv_self x hx, if_pos hok]

theorem eval_quot_self_ok {x : Int} (hx : x ≠ 0) (hok : cIntegerOk sv x = true) :
    evalBuiltin .QuotientInteger [.VCon (.Integer x), .VCon (.Integer x)] =
      some (.VCon (.Integer 1)) := by
  rw [eval_binary_consts .QuotientInteger x x rfl]
  dsimp [evalBuiltinConst]
  have hne : (x != 0) = true := bne_iff_ne.mpr hx
  rw [if_pos (by simp [hok, hne])]
  simp [Int.tdiv_self hx]

theorem eval_mod_self_ok {x : Int} (hx : x ≠ 0) (hok : cIntegerOk sv x = true) :
    evalBuiltin .ModInteger [.VCon (.Integer x), .VCon (.Integer x)] =
      some (.VCon (.Integer 0)) := by
  rw [haskellMod_self x hx, if_pos hok]

theorem eval_rem_self_ok {x : Int} (hx : x ≠ 0) (hok : cIntegerOk sv x = true) :
    evalBuiltin .RemainderInteger [.VCon (.Integer x), .VCon (.Integer x)] =
      some (.VCon (.Integer 0)) := by
  rw [eval_binary_consts .RemainderInteger x x rfl]
  dsimp [evalBuiltinConst]
  have hne : (x != 0) = true := bne_iff_ne.mpr hx
  rw [if_pos (by simp [hok, hne])]
  simp [Int.tmod_self]

theorem eval_div_zero_left_ok {y : Int} (hy : y ≠ 0) (hok : cIntegerOk sv y = true) :
    evalBuiltin .DivideInteger [.VCon (.Integer y), .VCon (.Integer 0)] =
      some (.VCon (.Integer 0)) := by
  rw [eval_binary_consts .DivideInteger 0 y rfl]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hne : (y != 0) = true := bne_iff_ne.mpr hy
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [h0, hok, hne])]
  delta_suffix "haskellDiv"
  simp [Int.zero_tdiv, Int.zero_tmod]

theorem eval_quot_zero_left_ok {y : Int} (hy : y ≠ 0) (hok : cIntegerOk sv y = true) :
    evalBuiltin .QuotientInteger [.VCon (.Integer y), .VCon (.Integer 0)] =
      some (.VCon (.Integer 0)) := by
  rw [eval_binary_consts .QuotientInteger 0 y rfl]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hne : (y != 0) = true := bne_iff_ne.mpr hy
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [h0, hok, hne])]
  simp [Int.zero_tdiv]

theorem eval_mod_zero_left_ok {y : Int} (hy : y ≠ 0) (hok : cIntegerOk sv y = true) :
    evalBuiltin .ModInteger [.VCon (.Integer y), .VCon (.Integer 0)] =
      some (.VCon (.Integer 0)) := by
  rw [eval_binary_consts .ModInteger 0 y rfl]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hne : (y != 0) = true := bne_iff_ne.mpr hy
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [h0, hok, hne])]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  simp [Int.zero_tdiv, Int.zero_tmod]

theorem eval_rem_zero_left_ok {y : Int} (hy : y ≠ 0) (hok : cIntegerOk sv y = true) :
    evalBuiltin .RemainderInteger [.VCon (.Integer y), .VCon (.Integer 0)] =
      some (.VCon (.Integer 0)) := by
  rw [eval_binary_consts .RemainderInteger 0 y rfl]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hne : (y != 0) = true := bne_iff_ne.mpr hy
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [h0, hok, hne])]
  simp [Int.zero_tmod]

omit sv in
private theorem int_tmod_nonpos_of_nonpos (a k : Int) (ha : a ≤ 0) : a.tmod k ≤ 0 := by
  have h := Int.tmod_nonneg k (show 0 ≤ -a by omega)
  rw [Int.neg_tmod] at h
  omega

omit sv in
private theorem haskellMod_pos_eq_emod (a k : Int) (hk : 0 < k) :
    (let q := a.tdiv k
     let r := a.tmod k
     a - k * (if r == 0 || (a >= 0) == (k >= 0) then q else q - 1)) = a % k := by
  dsimp only
  have hk_ne : k ≠ 0 := by omega
  have hsum : k * a.tdiv k + a.tmod k = a := Int.mul_tdiv_add_tmod a k
  have h_abs : (a.tmod k).natAbs < k.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hk_ne)
  have h_abs' : ((a.tmod k).natAbs : Int) < (k.natAbs : Int) := Int.ofNat_lt.mpr h_abs
  have hk_nat : (k.natAbs : Int) = k := Int.natAbs_of_nonneg (by omega)
  rw [hk_nat] at h_abs'
  have h_ge : decide (k ≥ 0) = true := decide_eq_true (by omega)
  by_cases ha : a ≥ 0
  · have htmod_nn : 0 ≤ a.tmod k := Int.tmod_nonneg _ ha
    have ha_ge : decide (a ≥ 0) = true := decide_eq_true ha
    have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = true := by
      simp [ha_ge, h_ge]
    rw [if_pos (by simpa using hcond)]
    have h_eq : a - k * a.tdiv k = a.tmod k := by omega
    rw [h_eq]
    rw [Int.natAbs_of_nonneg htmod_nn] at h_abs'
    have hmod_eq : (a.tmod k + k * a.tdiv k) % k = a.tmod k := by
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt htmod_nn h_abs'
    have ha_eq : a.tmod k + k * a.tdiv k = a := by omega
    rw [ha_eq] at hmod_eq
    exact hmod_eq.symm
  · have ha_lt : a < 0 := by omega
    have htmod_np : a.tmod k ≤ 0 := int_tmod_nonpos_of_nonpos a k (by omega)
    by_cases hr0 : a.tmod k = 0
    · have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = true := by simp [hr0]
      rw [if_pos (by simpa using hcond)]
      have h_eq : a - k * a.tdiv k = 0 := by omega
      rw [h_eq]
      symm
      exact Int.emod_eq_zero_of_dvd ⟨a.tdiv k, by omega⟩
    · have ha_ge_f : decide (a ≥ 0) = false := decide_eq_false ha
      have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = false := by
        simp [hr0, ha_ge_f, h_ge]
      rw [if_neg (by simp [hcond])]
      have h_eq : a - k * (a.tdiv k - 1) = a.tmod k + k := by
        rw [Int.mul_sub, Int.mul_one]; omega
      rw [h_eq]
      rw [Int.ofNat_natAbs_of_nonpos htmod_np] at h_abs'
      have hpos : 0 ≤ a.tmod k + k := by omega
      have hlt : a.tmod k + k < k := by omega
      have hmod_eq : ((a.tmod k + k) + k * (a.tdiv k - 1)) % k = a.tmod k + k := by
        rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hpos hlt
      have ha_eq : (a.tmod k + k) + k * (a.tdiv k - 1) = a := by
        rw [Int.mul_sub, Int.mul_one]; omega
      rw [ha_eq] at hmod_eq
      exact hmod_eq.symm

omit sv in
private theorem haskellMod_idem_raw (a k : Int) (hk : k ≠ 0) :
    (let q1 := a.tdiv k
     let r1 := a.tmod k
     let m1 := a - k * (if r1 == 0 || (a >= 0) == (k >= 0) then q1 else q1 - 1)
     let q2 := m1.tdiv k
     let r2 := m1.tmod k
     m1 - k * (if r2 == 0 || (m1 >= 0) == (k >= 0) then q2 else q2 - 1)) =
    (let q1 := a.tdiv k
     let r1 := a.tmod k
     a - k * (if r1 == 0 || (a >= 0) == (k >= 0) then q1 else q1 - 1)) := by
  dsimp only
  by_cases hk_pos : 0 < k
  · rw [haskellMod_pos_eq_emod a k hk_pos, haskellMod_pos_eq_emod (a % k) k hk_pos, Int.emod_emod]
  · have hk_neg : k < 0 := by omega
    have hsum : k * a.tdiv k + a.tmod k = a := Int.mul_tdiv_add_tmod a k
    have h_abs : (a.tmod k).natAbs < k.natAbs := by
      rw [Int.natAbs_tmod]
      exact Nat.mod_lt _ (Int.natAbs_pos.mpr hk)
    have h_abs' : ((a.tmod k).natAbs : Int) < (k.natAbs : Int) := Int.ofNat_lt.mpr h_abs
    have hk_abs : (k.natAbs : Int) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [hk_abs] at h_abs'
    have hk_ge_f : decide (k ≥ 0) = false := decide_eq_false (by omega)
    by_cases hr0 : a.tmod k = 0
    · have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = true := by simp [hr0]
      rw [if_pos (by simpa using hcond)]
      have hm1 : a - k * a.tdiv k = 0 := by omega
      rw [hm1]
      simp [Int.zero_tdiv, Int.zero_tmod]
    · by_cases ha : a ≥ 0
      · have ha_ge_t : decide (a ≥ 0) = true := decide_eq_true ha
        have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = false := by
          simp [hr0, ha_ge_t, hk_ge_f]
        rw [if_neg (by simp [hcond])]
        have hm1 : a - k * (a.tdiv k - 1) = a.tmod k + k := by
          rw [Int.mul_sub, Int.mul_one]; omega
        rw [hm1]
        have htmod_nn : 0 ≤ a.tmod k := Int.tmod_nonneg _ ha
        have hta : ((a.tmod k).natAbs : Int) = a.tmod k := Int.natAbs_of_nonneg htmod_nn
        rw [hta] at h_abs'
        have htdiv0 : (a.tmod k + k).tdiv k = 0 := by
          have h := Int.tdiv_eq_zero_of_lt (by omega : 0 ≤ -(a.tmod k + k)) (by omega : -(a.tmod k + k) < -k)
          rw [Int.neg_tdiv, Int.tdiv_neg] at h
          omega
        have hm1_ge_f : decide ((a.tmod k + k) ≥ 0) = false := decide_eq_false (by omega)
        have hcond2 : ((a.tmod k + k).tmod k == 0 || decide ((a.tmod k + k) ≥ 0) == decide (k ≥ 0)) = true := by
          simp [hk_ge_f, hm1_ge_f]
        rw [if_pos (by simpa using hcond2), htdiv0]
        simp
      · have ha_ge_f : decide (a ≥ 0) = false := decide_eq_false ha
        have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = true := by
          simp [ha_ge_f, hk_ge_f]
        rw [if_pos (by simpa using hcond)]
        have hm1 : a - k * a.tdiv k = a.tmod k := by omega
        rw [hm1]
        have htmod_np : a.tmod k ≤ 0 := int_tmod_nonpos_of_nonpos a k (by omega)
        have hta : ((a.tmod k).natAbs : Int) = -(a.tmod k) := Int.ofNat_natAbs_of_nonpos htmod_np
        rw [hta] at h_abs'
        have htdiv0 : (a.tmod k).tdiv k = 0 := by
          have h := Int.tdiv_eq_zero_of_lt (by omega : 0 ≤ -(a.tmod k)) (by omega : -(a.tmod k) < -k)
          rw [Int.neg_tdiv, Int.tdiv_neg] at h
          omega
        have hm1_ge_f : decide (a.tmod k ≥ 0) = false := decide_eq_false (by omega)
        have hcond2 : ((a.tmod k).tmod k == 0 || decide (a.tmod k ≥ 0) == decide (k ≥ 0)) = true := by
          simp [hk_ge_f, hm1_ge_f]
        rw [if_pos (by simpa using hcond2), htdiv0]
        simp

omit sv in
private theorem haskellMod_natAbs_lt_raw (a k : Int) (hk : k ≠ 0) :
    (let q1 := a.tdiv k
     let r1 := a.tmod k
     a - k * (if r1 == 0 || (a >= 0) == (k >= 0) then q1 else q1 - 1)).natAbs < k.natAbs := by
  dsimp only
  by_cases hk_pos : 0 < k
  · rw [haskellMod_pos_eq_emod a k hk_pos]
    have h1 : 0 ≤ a % k := Int.emod_nonneg a (by omega)
    have h2 : a % k < k := Int.emod_lt_of_pos a hk_pos
    omega
  · have hk_neg : k < 0 := by omega
    have hsum : k * a.tdiv k + a.tmod k = a := Int.mul_tdiv_add_tmod a k
    have h_abs : (a.tmod k).natAbs < k.natAbs := by
      rw [Int.natAbs_tmod]
      exact Nat.mod_lt _ (Int.natAbs_pos.mpr hk)
    have h_abs' : ((a.tmod k).natAbs : Int) < (k.natAbs : Int) := Int.ofNat_lt.mpr h_abs
    have hk_abs : (k.natAbs : Int) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [hk_abs] at h_abs'
    by_cases hr0 : a.tmod k = 0
    · have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = true := by simp [hr0]
      rw [if_pos (by simpa using hcond)]
      have hm1 : a - k * a.tdiv k = 0 := by omega
      rw [hm1]
      exact Int.natAbs_pos.mpr hk
    · by_cases ha : a ≥ 0
      · have ha_ge_t : decide (a ≥ 0) = true := decide_eq_true ha
        have hk_ge_f : decide (k ≥ 0) = false := decide_eq_false (by omega)
        have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = false := by
          simp [hr0, ha_ge_t, hk_ge_f]
        rw [if_neg (by simp [hcond])]
        have hm1 : a - k * (a.tdiv k - 1) = a.tmod k + k := by
          rw [Int.mul_sub, Int.mul_one]; omega
        rw [hm1]
        have htmod_nn : 0 ≤ a.tmod k := Int.tmod_nonneg _ ha
        have hta : ((a.tmod k).natAbs : Int) = a.tmod k := Int.natAbs_of_nonneg htmod_nn
        rw [hta] at h_abs'
        omega
      · have ha_ge_f : decide (a ≥ 0) = false := decide_eq_false ha
        have hk_ge_f : decide (k ≥ 0) = false := decide_eq_false (by omega)
        have hcond : (a.tmod k == 0 || decide (a ≥ 0) == decide (k ≥ 0)) = true := by
          simp [ha_ge_f, hk_ge_f]
        rw [if_pos (by simpa using hcond)]
        have hm1 : a - k * a.tdiv k = a.tmod k := by omega
        rw [hm1]
        exact h_abs

theorem eval_mod_mod_eq {ix k1 k2 : Int}
    (hx : cIntegerOk sv ix = true)
    (hk1_ne : k1 ≠ 0) (hk2_ne : k2 ≠ 0)
    (hk1_abs : k1.natAbs < 2 ^ 64) (hk2_abs : k2.natAbs < 2 ^ 64)
    (hcond : k1 = k2 ∨ (0 < k1 ∧ 0 < k2 ∧ k1 % k2 = 0)) :
    ∃ r1 r2,
      evalBuiltin .ModInteger [.VCon (.Integer k1), .VCon (.Integer ix)] =
        some (.VCon (.Integer r1)) ∧
      evalBuiltin .ModInteger [.VCon (.Integer k2), .VCon (.Integer r1)] =
        some (.VCon (.Integer r2)) ∧
      evalBuiltin .ModInteger [.VCon (.Integer k2), .VCon (.Integer ix)] =
        some (.VCon (.Integer r2)) := by
  have hk1_ok : cIntegerOk sv k1 = true := cIntegerOk_of_natAbs_lt sv k1 hk1_abs
  have hk2_ok : cIntegerOk sv k2 = true := cIntegerOk_of_natAbs_lt sv k2 hk2_abs
  have hk1_bne : (k1 != 0) = true := bne_iff_ne.mpr hk1_ne
  have hk2_bne : (k2 != 0) = true := bne_iff_ne.mpr hk2_ne
  rw [eval_binary_consts .ModInteger ix k1 rfl,
      eval_binary_consts .ModInteger ix k2 rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hx, hk1_ok, hk1_bne]),
      if_pos (by simp [hx, hk2_ok, hk2_bne])]
  delta_suffix "haskellMod"
  delta_suffix "haskellDiv"
  dsimp only
  simp only [Option.map_some]
  refine ⟨_, _, rfl, ?_, rfl⟩
  · rw [eval_binary_consts .ModInteger _ k2 rfl]
    dsimp [evalBuiltinConst]
    delta_suffix "haskellMod"
    delta_suffix "haskellDiv"
    dsimp only
    have hr1_abs : (ix - k1 * (if ix.tmod k1 == 0 || (ix >= 0) == (k1 >= 0) then ix.tdiv k1 else ix.tdiv k1 - 1)).natAbs < 2 ^ 64 :=
      Nat.lt_trans (haskellMod_natAbs_lt_raw ix k1 hk1_ne) hk1_abs
    have hr1_ok : cIntegerOk sv _ = true := cIntegerOk_of_natAbs_lt sv _ hr1_abs
    rw [if_pos (by rw [hr1_ok, hk2_ok, hk2_bne]; rfl)]
    simp only [Option.map_some]
    congr 3
    rcases hcond with rfl | ⟨hk1_pos, hk2_pos, hdvd⟩
    · exact haskellMod_idem_raw ix k1 hk1_ne
    · simp only [haskellMod_pos_eq_emod ix k1 hk1_pos,
                 haskellMod_pos_eq_emod (ix % k1) k2 hk2_pos,
                 haskellMod_pos_eq_emod ix k2 hk2_pos]
      have hd : k2 ∣ k1 := Int.dvd_of_emod_eq_zero hdvd
      exact Int.emod_emod_of_dvd ix hd

omit sv in
private theorem tmod_tmod_of_tmod_zero_raw {x k1 k2 : Int}
    (_hk1 : k1 ≠ 0) (_hk2 : k2 ≠ 0) (hdvd : k1.tmod k2 = 0) :
    (x.tmod k1).tmod k2 = x.tmod k2 := by
  have hdvd_nat : k2.natAbs ∣ k1.natAbs := by
    have hnat : (k1.tmod k2).natAbs = 0 := by rw [hdvd]; rfl
    rw [Int.natAbs_tmod] at hnat
    exact Nat.dvd_of_mod_eq_zero hnat
  have h1 : x = k1 * x.tdiv k1 + x.tmod k1 := (Int.mul_tdiv_add_tmod x k1).symm
  have hk1_eq : k1 = k2 * k1.tdiv k2 := by
    have h := Int.mul_tdiv_add_tmod k1 k2
    rw [hdvd, Int.add_zero] at h
    exact h.symm
  have hdiff : k2 ∣ x - x.tmod k1 := ⟨k1.tdiv k2 * x.tdiv k1, by
    calc x - x.tmod k1 = k1 * x.tdiv k1 := by omega
      _ = (k2 * k1.tdiv k2) * x.tdiv k1 := by rw [← hk1_eq]
      _ = k2 * (k1.tdiv k2 * x.tdiv k1) := Int.mul_assoc _ _ _⟩
  have hnat_eq : ((x.tmod k1).tmod k2).natAbs = (x.tmod k2).natAbs := by
    rw [Int.natAbs_tmod, Int.natAbs_tmod, Int.natAbs_tmod]
    exact Nat.mod_mod_of_dvd x.natAbs hdvd_nat
  have hsign1 : ∀ hx : 0 ≤ x, 0 ≤ (x.tmod k1).tmod k2 ∧ 0 ≤ x.tmod k2 := fun hx =>
    ⟨Int.tmod_nonneg _ (Int.tmod_nonneg _ hx), Int.tmod_nonneg _ hx⟩
  have hsign2 : ∀ hx : x ≤ 0, (x.tmod k1).tmod k2 ≤ 0 ∧ x.tmod k2 ≤ 0 := fun hx =>
    ⟨int_tmod_nonpos_of_nonpos _ _ (int_tmod_nonpos_of_nonpos _ _ hx),
     int_tmod_nonpos_of_nonpos _ _ hx⟩
  by_cases hx : 0 ≤ x
  · obtain ⟨ha, hb⟩ := hsign1 hx
    omega
  · obtain ⟨ha, hb⟩ := hsign2 (by omega)
    omega

theorem eval_rem_rem_eq {ix k1 k2 : Int}
    (hx : cIntegerOk sv ix = true)
    (hk1_ne : k1 ≠ 0) (hk2_ne : k2 ≠ 0)
    (hk1_abs : k1.natAbs < 2 ^ 64) (hk2_abs : k2.natAbs < 2 ^ 64)
    (hcond : k1.tmod k2 = 0) :
    ∃ r1 r2,
      evalBuiltin .RemainderInteger [.VCon (.Integer k1), .VCon (.Integer ix)] =
        some (.VCon (.Integer r1)) ∧
      evalBuiltin .RemainderInteger [.VCon (.Integer k2), .VCon (.Integer r1)] =
        some (.VCon (.Integer r2)) ∧
      evalBuiltin .RemainderInteger [.VCon (.Integer k2), .VCon (.Integer ix)] =
        some (.VCon (.Integer r2)) := by
  have hk1_ok : cIntegerOk sv k1 = true := cIntegerOk_of_natAbs_lt sv k1 hk1_abs
  have hk2_ok : cIntegerOk sv k2 = true := cIntegerOk_of_natAbs_lt sv k2 hk2_abs
  have hk1_bne : (k1 != 0) = true := bne_iff_ne.mpr hk1_ne
  have hk2_bne : (k2 != 0) = true := bne_iff_ne.mpr hk2_ne
  rw [eval_binary_consts .RemainderInteger ix k1 rfl,
      eval_binary_consts .RemainderInteger ix k2 rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hx, hk1_ok, hk1_bne]),
      if_pos (by simp [hx, hk2_ok, hk2_bne])]
  refine ⟨ix.tmod k1, (ix.tmod k1).tmod k2, rfl, ?_, ?_⟩
  · rw [eval_binary_consts .RemainderInteger (ix.tmod k1) k2 rfl]
    dsimp [evalBuiltinConst]
    have hr1_abs : (ix.tmod k1).natAbs < 2 ^ 64 := by
      rw [Int.natAbs_tmod]
      exact Nat.lt_trans (Nat.mod_lt _ (Int.natAbs_pos.mpr hk1_ne)) hk1_abs
    have hr1_ok : cIntegerOk sv (ix.tmod k1) = true := cIntegerOk_of_natAbs_lt sv _ hr1_abs
    rw [if_pos (by simp [hr1_ok, hk2_ok, hk2_bne])]
    rfl
  · simp [tmod_tmod_of_tmod_zero_raw hk1_ne hk2_ne hcond]

end PrivateUnfold

/-! ## Soundness of `knownNonZeroBoundedInt` -/

theorem isNonNegBoundedOp_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue} :
    isNonNegBoundedOp n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
    lowerTotalExpr env e = some t → Halts ρ t v → NonNegBoundedInt64Val sv v := by
  intro h hfacts hd hlow hv
  cases e with
  | App f a =>
    simp only [isNonNegBoundedOp] at h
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
        exact indexByteString_nonNegBounded (saturated_apply hstate rest).choose_spec.1
          (saturated_apply hstate rest).choose_spec.2
      | .LengthOfByteString =>
        exact lengthOfByteString_nonNegBounded hP hb hfacts hd hta hwa hstate rest
      | .CountSetBits =>
        exact countSetBits_nonNegBounded (saturated_apply hstate rest).choose_spec.1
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
  | _ => simp [isNonNegBoundedOp] at h

omit sv in
theorem asPosBoundedIntLit_eq {e : Expr} {k : Int} (h : asPosBoundedIntLit e = some k) :
    e = intLit k ∧ 0 < k ∧ k < ((2 ^ 64 : Nat) : Int) := by
  unfold asPosBoundedIntLit at h
  split at h
  · rename_i v
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, hcond.1, hcond.2⟩
    · cases h
  · cases h

omit sv in
theorem asNonZeroBoundedIntLit_eq {e : Expr} {k : Int} (h : asNonZeroBoundedIntLit e = some k) :
    e = intLit k ∧ k ≠ 0 ∧ k.natAbs < 2 ^ 64 := by
  unfold asNonZeroBoundedIntLit at h
  split at h
  · rename_i v
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
      exact ⟨rfl, hcond.1, hcond.2⟩
    · cases h
  · cases h

private theorem add_op_pos_lit_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v)
    {n : Nat} {Γ : List (VarId × Expr)} {op lit : Expr} {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (hop : isNonNegBoundedOp n Γ op = true)
    (hlit : (asPosBoundedIntLit lit).isSome = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env (.App (.App (.Builtin .AddInteger) op) lit) = some t)
    (hv : Halts ρ t v) :
    NonZeroBoundedIntVal sv v := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hlit
  obtain ⟨rfl, hk_pos, hk_lt⟩ := asPosBoundedIntLit_eq hk
  obtain ⟨top, tlit, htop, htlit, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htlit; cases htlit
  have h1 := reaches_of_steps 4 (bin_head .AddInteger [] ρ top (.Constant (.Integer k, .AtomicType .TypeInteger)))
  obtain ⟨wa, hwa, hrest⟩ := sequence (.inr ⟨v, rfl⟩) (reaches_terminal_after (.inr ⟨v, rfl⟩) h1 hv) |>.resolve_left
    (fun ⟨_, imp⟩ => by cases imp)
  obtain ⟨ia, rfl, hia_nn, hia_ok, hia_E⟩ := isNonNegBoundedOp_sound hP n Γ op hop hfacts hd htop hwa
  have h2 := right_literal_finish (b := .AddInteger) (π := []) (ρ := ρ) (k := k)
    (vf := .VCon (.Integer ia)) (r := .VCon (.Integer (ia + k))) rfl
  have hk_abs : k.natAbs < 2 ^ 64 := by omega
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk_abs
  have hev := eval_add_ok hia_ok hk_ok
  have hfin := reaches_terminal_after (.inr ⟨v, rfl⟩)
    (reaches_trans (h2 hev) (reaches_of_steps 1 (show steps 1 (.ret [] (.VCon (.Integer (ia + k)))) =
      .halt (.VCon (.Integer (ia + k))) from rfl))) hrest
  obtain ⟨m, hm⟩ := hfin
  rw [steps_halt] at hm
  cases hm
  refine ⟨ia + k, rfl, by omega, ?_⟩
  cases sv
  · rfl
  · exact cIntegerOk_add (sv := .E) (hia_E rfl) hk_abs

private theorem add_pos_lit_op_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v)
    {n : Nat} {Γ : List (VarId × Expr)} {lit op : Expr} {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (hop : isNonNegBoundedOp n Γ op = true)
    (hlit : (asPosBoundedIntLit lit).isSome = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env (.App (.App (.Builtin .AddInteger) lit) op) = some t)
    (hv : Halts ρ t v) :
    NonZeroBoundedIntVal sv v := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hlit
  obtain ⟨rfl, hk_pos, hk_lt⟩ := asPosBoundedIntLit_eq hk
  obtain ⟨tlit, top, htlit, htop, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htlit; cases htlit
  have h1 := left_literal_reaches (b := .AddInteger) rfl [] ρ k top
  obtain ⟨wa, hwa, hrest⟩ := sequence (.inr ⟨v, rfl⟩) (reaches_terminal_after (.inr ⟨v, rfl⟩) h1 hv) |>.resolve_left
    (fun ⟨_, imp⟩ => by cases imp)
  obtain ⟨ia, rfl, hia_nn, hia_ok, hia_E⟩ := isNonNegBoundedOp_sound hP n Γ op hop hfacts hd htop hwa
  have hk_abs : k.natAbs < 2 ^ 64 := by omega
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk_abs
  have hev := eval_add_ok hk_ok hia_ok
  have hfin := reaches_terminal_after (.inr ⟨v, rfl⟩)
    (reaches_trans (reaches_of_steps 1 (bin_final hev))
      (reaches_of_steps 1 (show steps 1 (.ret [] (.VCon (.Integer (k + ia)))) =
        .halt (.VCon (.Integer (k + ia))) from rfl))) hrest
  obtain ⟨m, hm⟩ := hfin
  rw [steps_halt] at hm
  cases hm
  refine ⟨k + ia, rfl, by omega, ?_⟩
  cases sv
  · rfl
  · exact cIntegerOk_add (sv := .E) hk_abs (hia_E rfl)

theorem knownNonZeroBoundedInt_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownNonZeroBoundedInt n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → NonZeroBoundedIntVal sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownNonZeroBoundedInt] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownNonZeroBoundedInt] at h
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
      cases c <;> (try cases ty) <;> simp [knownNonZeroBoundedInt] at h
      rename_i val aty
      cases aty <;> simp at h
      exact ⟨val, rfl, h.1, cIntegerOk_of_natAbs_lt sv val h.2⟩
    | App f right =>
      cases f with
      | App g left =>
        cases g with
        | Builtin b =>
          cases b <;> try (simp [knownNonZeroBoundedInt] at h; done)
          simp only [knownNonZeroBoundedInt, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with ⟨hop, hlit⟩ | ⟨hop, hlit⟩
          · exact add_op_pos_lit_sound hP hop hlit hfacts hd hlow hv
          · exact add_pos_lit_op_sound hP hop hlit hfacts hd hlow hv
        | _ => simp [knownNonZeroBoundedInt] at h
      | _ => simp [knownNonZeroBoundedInt] at h
    | Case _ alts =>
      simp only [knownNonZeroBoundedInt, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (NonZeroBoundedIntVal sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hne, hok⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hne, hok⟩⟩
    | _ => simp [knownNonZeroBoundedInt] at h

/-! ## Helper lemmas for `.Var` / bounded `.Lit` operands -/

omit sv in
theorem lowerTotalExpr_oneIntLit (env : List VarId) :
    lowerTotalExpr env oneIntLit = some (.Constant (.Integer 1, .AtomicType .TypeInteger)) :=
  lowerTotalExpr_lit env _ _

theorem isVarOrBoundedIntLit_bounded_halts {Γ : List (VarId × Expr)} {e : Expr}
    {env : List VarId} {ρ : CekEnv} {t : Term}
    (hatom : isVarOrBoundedIntLit e = true) (hbounded : boundedIntVal 64 Γ e = true)
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (henv : EnvWellFormed env.length ρ) (_hlen : env.length ≤ ρ.length)
    (hlow : lowerTotalExpr env e = some t) :
    ∃ i, Halts ρ t (.VCon (.Integer i)) ∧ cIntegerOk sv i = true ∧ (sv = .E → i.natAbs < 2 ^ 64) := by
  cases e with
  | Var x =>
    obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some hlow
    have hidx_lt := envLookupT_bound env x idx hidx
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega) (by omega)
    have hhalts := halts_var_of_lookup hw
    obtain ⟨i, rfl, hok, hE⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ (.Var x)
      hbounded hfacts hd hlow hhalts
    exact ⟨i, hhalts, hok, hE⟩
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c <;> (try cases ty) <;> simp [isVarOrBoundedIntLit] at hatom
    rename_i k aty
    cases aty <;> simp at hatom
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    have hhalts : Halts ρ (.Constant (.Integer k, .AtomicType .TypeInteger)) (.VCon (.Integer k)) :=
      halts_constant_of _ _
    exact ⟨k, hhalts, cIntegerOk_of_natAbs_lt sv k hatom, fun _ => hatom⟩
  | _ => simp [isVarOrBoundedIntLit] at hatom

theorem sameVarOrBoundedIntLit_halts {Γ : List (VarId × Expr)} {a b : Expr}
    {env : List VarId} {ρ : CekEnv} {ta tb : Term}
    (hsame : sameVarOrBoundedIntLit a b = true) (hbounded : boundedIntVal 64 Γ a = true)
    (hfacts : FactsHold Produces Γ env ρ) (hd : EnvDistinct env)
    (henv : EnvWellFormed env.length ρ) (_hlen : env.length ≤ ρ.length)
    (hta : lowerTotalExpr env a = some ta) (htb : lowerTotalExpr env b = some tb) :
    ∃ i, Halts ρ ta (.VCon (.Integer i)) ∧ Halts ρ tb (.VCon (.Integer i)) ∧
      cIntegerOk sv i = true ∧ (sv = .E → i.natAbs < 2 ^ 64) := by
  cases a with
  | Var x =>
    cases b with
    | Var y =>
      simp only [sameVarOrBoundedIntLit] at hsame
      obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some hta
      rw [lowerTotalExpr_var, ← envLookupT_congr hsame, hidx] at htb; cases htb
      have hidx_lt := envLookupT_bound env x idx hidx
      obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega) (by omega)
      have hhalts := halts_var_of_lookup hw
      obtain ⟨i, rfl, hok, hE⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ (.Var x)
        hbounded hfacts hd hta hhalts
      exact ⟨i, hhalts, hhalts, hok, hE⟩
    | _ => simp [sameVarOrBoundedIntLit] at hsame
  | Lit lit1 =>
    cases b with
    | Lit lit2 =>
      obtain ⟨c1, ty1⟩ := lit1
      obtain ⟨c2, ty2⟩ := lit2
      cases c1 <;> (try cases ty1) <;> (try (simp [sameVarOrBoundedIntLit] at hsame; done))
      cases c2 <;> (try cases ty2) <;> (try (simp [sameVarOrBoundedIntLit] at hsame; done))
      rename_i k1 aty1 k2 aty2
      cases aty1 <;> cases aty2 <;> (try (simp [sameVarOrBoundedIntLit] at hsame; done))
      simp only [sameVarOrBoundedIntLit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsame
      obtain ⟨rfl, hkabs⟩ := hsame
      rw [lowerTotalExpr_lit] at hta htb
      cases hta; cases htb
      have hhalts : Halts ρ (.Constant (.Integer k1, .AtomicType .TypeInteger)) (.VCon (.Integer k1)) :=
        halts_constant_of (.Integer k1) (.AtomicType .TypeInteger)
      exact ⟨k1, hhalts, hhalts, cIntegerOk_of_natAbs_lt sv k1 hkabs, fun _ => hkabs⟩
    | _ => simp [sameVarOrBoundedIntLit] at hsame
  | _ => simp [sameVarOrBoundedIntLit] at hsame

/-! ## `FactRel` schemas for `intDivModRewrite` -/

/-- Rule 1: `b (.Var x) (.Var y)` ⟶ `lit` when `x == y` and `knownNonZeroBoundedInt 64 Γ (.Var x)`. -/
theorem self_nonzero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {b : BuiltinFun}
    {l r : VarId} {k : Int} (hb : binaryInteger b) (hlr : (l == r) = true)
    (hnz : knownNonZeroBoundedInt 64 Γ (.Var l) = true)
    (hop : ∀ x : Int, x ≠ 0 → cIntegerOk sv x = true →
      evalBuiltin b [.VCon (.Integer x), .VCon (.Integer x)] = some (.VCon (.Integer k))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) (.Var l)) (.Var r)) (intLit k) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some ht₁
  rw [lowerTotalExpr_var, ← envLookupT_congr hlr, hi] at ht₂; cases ht₂
  refine ⟨.Constant (.Integer k, .AtomicType .TypeInteger), lowerTotalExpr_intLit env k, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env l i hi; omega)
  obtain ⟨x, rfl, hx_ne, hx_ok⟩ := knownNonZeroBoundedInt_sound (fun _ _ _ _ h => h)
    64 Γ (.Var l) hnz hF hd ht₁ (halts_var_of_lookup hw)
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Integer k))) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
      (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
        (reaches_trans (reaches_of_steps 2 (bin_mid hb π ρ _ _))
          (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
            (reaches_of_steps 1 (bin_final (hop x hx_ne hx_ok))))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 2: `b 0 y` ⟶ `0` when `isPure y` and `knownNonZeroBoundedInt 64 Γ y`. -/
theorem zero_left_nonzero_pure_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {y : Expr} (hb : binaryInteger b) (hpure : isPure y = true)
    (hnz : knownNonZeroBoundedInt 64 Γ y = true)
    (hop : ∀ iy : Int, iy ≠ 0 → cIntegerOk sv iy = true →
      evalBuiltin b [.VCon (.Integer iy), .VCon (.Integer 0)] = some (.VCon (.Integer 0))) :
    FactRel G Produces Γ (.App (.App (.Builtin b) (intLit 0)) y) zeroIntLit := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at ht₁; cases ht₁
  refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_zeroIntLit env, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨v, hv⟩ := Purity.isPure_halts (expandFix y) t₂ env ρ (Purity.isPure_expandFix y hpure)
    ht₂ (wellSized_of_wellFormed henv)
  obtain ⟨iy, rfl, hiy_ne, hiy_ok⟩ := knownNonZeroBoundedInt_sound (fun _ _ _ _ h => h)
    64 Γ y hnz hF hd ht₂ hv
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant (.Integer 0, .AtomicType .TypeInteger))) t₂))
      (.ret π (.VCon (.Integer 0))) :=
    reaches_trans (left_literal_reaches hb π ρ 0 t₂)
      (reaches_trans (halts_on_stack hv _) (reaches_of_steps 1 (bin_final (hop iy hiy_ne hiy_ok))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

private theorem step_bin_error {b : BuiltinFun} {π : Stack} {va vf : CekValue}
    (h : evalBuiltin b [va, vf] = none) :
    steps 1 (.ret (.funV (.VBuiltin b [vf] (.one .argV)) :: π) va) = .error := by
  simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, h]

private theorem eval_mod_or_rem_fail_iff {b : BuiltinFun}
    (hb : b = .ModInteger ∨ b = .RemainderInteger)
    {k : Int} (hk_ne : k ≠ 0) (hk_ok : cIntegerOk sv k = true) (v : CekValue) :
    evalBuiltin b [.VCon (.Integer k), v] = none ↔
      ¬(∃ ix : Int, v = .VCon (.Integer ix) ∧ cIntegerOk sv ix = true) := by
  have hk_bne : (k != 0) = true := bne_iff_ne.mpr hk_ne
  cases v with
  | VCon c =>
    cases c with
    | Integer ix =>
      rw [show [CekValue.VCon (.Integer k), CekValue.VCon (.Integer ix)] =
        [Const.Integer k, Const.Integer ix].map CekValue.VCon from rfl]
      rw [evalBuiltin_consts _ _ (by rcases hb with rfl | rfl <;> rfl)]
      rcases hb with rfl | rfl
      · dsimp [evalBuiltinConst]
        by_cases hix : cIntegerOk sv ix = true
        · simp [hix, hk_ok, hk_bne]
        · simp [hix]
      · dsimp [evalBuiltinConst]
        by_cases hix : cIntegerOk sv ix = true
        · simp [hix, hk_ok, hk_bne]
        · simp [hix]
    | _ =>
      rcases hb with rfl | rfl <;>
        exact ⟨fun _ ⟨ix, h, _⟩ => (by cases h), fun _ => rfl⟩
  | _ =>
    rcases hb with rfl | rfl <;>
      simp [evalBuiltin, evalBuiltinPassThrough, extractConsts]

/-- Rule 3 & Rule 4: `b (b x k1) k2` ⟶ `b x k2` for `ModInteger` / `RemainderInteger`
    for arbitrary `x`. -/
theorem nested_mod_rem_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} (hb : b = .ModInteger ∨ b = .RemainderInteger)
    {x : Expr} {k1 k2 : Int}
    (hk1_ne : k1 ≠ 0) (hk2_ne : k2 ≠ 0)
    (hk1_abs : k1.natAbs < 2 ^ 64) (hk2_abs : k2.natAbs < 2 ^ 64)
    (heval_eq : ∀ ix : Int, cIntegerOk sv ix = true →
      ∃ r1 r2,
        evalBuiltin b [.VCon (.Integer k1), .VCon (.Integer ix)] = some (.VCon (.Integer r1)) ∧
        evalBuiltin b [.VCon (.Integer k2), .VCon (.Integer r1)] = some (.VCon (.Integer r2)) ∧
        evalBuiltin b [.VCon (.Integer k2), .VCon (.Integer ix)] = some (.VCon (.Integer r2))) :
    FactRel G Produces Γ
      (.App (.App (.Builtin b) (.App (.App (.Builtin b) x) (intLit k1))) (intLit k2))
      (.App (.App (.Builtin b) x) (intLit k2)) := by
  have hbin : binaryInteger b := by rcases hb with rfl | rfl <;> rfl
  have hk1_ok : cIntegerOk sv k1 = true := cIntegerOk_of_natAbs_lt sv k1 hk1_abs
  have hk2_ok : cIntegerOk sv k2 = true := cIntegerOk_of_natAbs_lt sv k2 hk2_abs
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, tk2, htinner, htk2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_intLit] at htk2; cases htk2
  obtain ⟨tx, tk1, htx, htk1, rfl⟩ := lowerTotalExpr_binary htinner
  rw [lowerTotalExpr_intLit] at htk1; cases htk1
  refine ⟨.Apply (.Apply (.Builtin b) tx) (.Constant (.Integer k2, .AtomicType .TypeInteger)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_intLit, htx], ?_⟩
  intro ρ π henv hlen hπ hF
  have hl_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin b)
        (.Apply (.Apply (.Builtin b) tx) (.Constant (.Integer k1, .AtomicType .TypeInteger))))
        (.Constant (.Integer k2, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
      (reaches_of_steps 4 (bin_head b _ ρ tx _))
  have hr_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin b) tx) (.Constant (.Integer k2, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) ρ tx) :=
    reaches_of_steps 4 (bin_head b π ρ tx _)
  refine obsRefines_of_reaches hl_head hr_head ?_
  refine obsRefines_of_continuation ?_
  intro v _hv
  by_cases hv_ok : ∃ ix : Int, v = .VCon (.Integer ix) ∧ cIntegerOk sv ix = true
  · obtain ⟨ix, rfl, hix⟩ := hv_ok
    obtain ⟨r1, r2, h1, h2, h3⟩ := heval_eq ix hix
    have hl_fin : Reaches
        (.ret (.funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) (.VCon (.Integer ix)))
        (.ret π (.VCon (.Integer r2))) :=
      reaches_trans (right_literal_finish hbin h1) (right_literal_finish hbin h2)
    have hr_fin : Reaches
        (.ret (.funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) (.VCon (.Integer ix)))
        (.ret π (.VCon (.Integer r2))) :=
      right_literal_finish hbin h3
    exact obsRefines_of_reaches hl_fin hr_fin (obsRefines_refl _)
  · have hfail1 : evalBuiltin b [.VCon (.Integer k1), v] = none :=
      (eval_mod_or_rem_fail_iff hb hk1_ne hk1_ok v).mpr hv_ok
    have hfail2 : evalBuiltin b [.VCon (.Integer k2), v] = none :=
      (eval_mod_or_rem_fail_iff hb hk2_ne hk2_ok v).mpr hv_ok
    have hl_err : Reaches
        (.ret (.funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k1, .AtomicType .TypeInteger)) ρ ::
          .funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) v)
        .error :=
      reaches_trans (reaches_of_steps 2 (bin_mid hbin _ ρ _ v))
        (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
          (reaches_of_steps 1 (step_bin_error hfail1)))
    have hr_err : Reaches
        (.ret (.funV (.VBuiltin b [] (expectedArgs b)) ::
          .arg (.Constant (.Integer k2, .AtomicType .TypeInteger)) ρ :: π) v)
        .error :=
      reaches_trans (reaches_of_steps 2 (bin_mid hbin π ρ _ v))
        (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
          (reaches_of_steps 1 (step_bin_error hfail2)))
    exact obsRefines_of_reaches hl_err hr_err (obsRefines_refl .error)

/-- Rule 5 (left-evaluated `x`): `(x ⊕ y1) ⊗ y2` ⟶ `x`. -/
theorem cancel_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {bOuter bInner : BuiltinFun} (hbO : binaryInteger bOuter) (hbI : binaryInteger bInner)
    {x y1 y2 : Expr}
    (hsame : sameVarOrBoundedIntLit y1 y2 = true)
    (hx : boundedIntVal 64 Γ x = true) (hy : boundedIntVal 64 Γ y1 = true)
    (hop : ∀ ix iy : Int, cIntegerOk sv ix = true → cIntegerOk sv iy = true →
      (sv = .E → ix.natAbs < 2 ^ 64) → (sv = .E → iy.natAbs < 2 ^ 64) →
      ∃ mid,
        evalBuiltin bInner [.VCon (.Integer iy), .VCon (.Integer ix)] = some (.VCon (.Integer mid)) ∧
        evalBuiltin bOuter [.VCon (.Integer iy), .VCon (.Integer mid)] = some (.VCon (.Integer ix))) :
    FactRel G Produces Γ (.App (.App (.Builtin bOuter) (.App (.App (.Builtin bInner) x) y1)) y2) x := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, ty2, htinner, hty2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tx, ty1, htx, hty1, rfl⟩ := lowerTotalExpr_binary htinner
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨iy, hvy1, hvy2, hiy_ok, hiy_E⟩ := sameVarOrBoundedIntLit_halts hsame hy hF hd henv hlen hty1 hty2
  have hl_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin bOuter) (.Apply (.Apply (.Builtin bInner) tx) ty1)) ty2))
      (.compute (.funV (.VBuiltin bInner [] (expectedArgs bInner)) :: .arg ty1 ρ ::
        .funV (.VBuiltin bOuter [] (expectedArgs bOuter)) :: .arg ty2 ρ :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 4 (bin_head bOuter π ρ _ _))
      (reaches_of_steps 4 (bin_head bInner _ ρ tx ty1))
  refine obsRefines_of_reaches hl_head (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
  obtain ⟨mid, hevI, hevO⟩ := hop ix iy hix_ok hiy_ok hix_E hiy_E
  have hl_fin : Reaches
      (.ret (.funV (.VBuiltin bInner [] (expectedArgs bInner)) :: .arg ty1 ρ ::
        .funV (.VBuiltin bOuter [] (expectedArgs bOuter)) :: .arg ty2 ρ :: π) (.VCon (.Integer ix)))
      (.ret π (.VCon (.Integer ix))) :=
    reaches_trans (reaches_of_steps 2 (bin_mid hbI _ ρ ty1 _))
      (reaches_trans (halts_on_stack hvy1 _)
        (reaches_trans (reaches_of_steps 1 (bin_final hevI))
          (reaches_trans (reaches_of_steps 2 (bin_mid hbO π ρ ty2 _))
            (reaches_trans (halts_on_stack hvy2 _)
              (reaches_of_steps 1 (bin_final hevO))))))
  exact obsRefines_of_reaches hl_fin (reaches_refl _) (obsRefines_refl _)

/-- Rule 5 (`SubtractInteger (AddInteger y1 x) y2` ⟶ `x`). -/
theorem sub_add_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x y1 y2 : Expr} (hsame : sameVarOrBoundedIntLit y1 y2 = true)
    (hx : boundedIntVal 64 Γ x = true) (hy : boundedIntVal 64 Γ y1 = true) :
    FactRel G Produces Γ
      (.App (.App (.Builtin .SubtractInteger) (.App (.App (.Builtin .AddInteger) y1) x)) y2) x := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, ty2, htinner, hty2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ty1, tx, hty1, htx, rfl⟩ := lowerTotalExpr_binary htinner
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨iy, hvy1, hvy2, hiy_ok, hiy_E⟩ := sameVarOrBoundedIntLit_halts hsame hy hF hd henv hlen hty1 hty2
  have hl_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger)
        (.Apply (.Apply (.Builtin .AddInteger) ty1) tx)) ty2))
      (.compute (.funV (.VBuiltin .AddInteger [.VCon (.Integer iy)] (.one .argV)) ::
        .funV (.VBuiltin .SubtractInteger [] (expectedArgs .SubtractInteger)) ::
        .arg ty2 ρ :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ _ _))
      (reaches_trans (reaches_of_steps 4 (bin_head .AddInteger _ ρ ty1 tx))
        (reaches_trans (halts_on_stack hvy1 _)
          (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl _ ρ tx _))))
  refine obsRefines_of_reaches hl_head (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
  have hmid_ok : cIntegerOk sv (iy + ix) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_add (sv := .E) (hiy_E rfl) (hix_E rfl)
  have hevI : evalBuiltin .AddInteger [.VCon (.Integer ix), .VCon (.Integer iy)] =
      some (.VCon (.Integer (iy + ix))) := eval_add_ok hiy_ok hix_ok
  have hevO : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer (iy + ix))] =
      some (.VCon (.Integer ix)) := by
    rw [eval_sub_ok hmid_ok hiy_ok, Int.add_comm iy ix, Int.add_sub_cancel]
  have hl_fin : Reaches
      (.ret (.funV (.VBuiltin .AddInteger [.VCon (.Integer iy)] (.one .argV)) ::
        .funV (.VBuiltin .SubtractInteger [] (expectedArgs .SubtractInteger)) ::
        .arg ty2 ρ :: π) (.VCon (.Integer ix)))
      (.ret π (.VCon (.Integer ix))) :=
    reaches_trans (reaches_of_steps 1 (bin_final hevI))
      (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ ty2 _))
        (reaches_trans (halts_on_stack hvy2 _)
          (reaches_of_steps 1 (bin_final hevO))))
  exact obsRefines_of_reaches hl_fin (reaches_refl _) (obsRefines_refl _)

/-- Rule 5 (`AddInteger y2 (SubtractInteger x y1)` ⟶ `x`). -/
theorem add_sub_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x y1 y2 : Expr} (hsame : sameVarOrBoundedIntLit y1 y2 = true)
    (hx : boundedIntVal 64 Γ x = true) (hy : boundedIntVal 64 Γ y1 = true) :
    FactRel G Produces Γ
      (.App (.App (.Builtin .AddInteger) y2) (.App (.App (.Builtin .SubtractInteger) x) y1)) x := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ty2, tinner, hty2, htinner, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tx, ty1, htx, hty1, rfl⟩ := lowerTotalExpr_binary htinner
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨iy, hvy1, hvy2, hiy_ok, hiy_E⟩ := sameVarOrBoundedIntLit_halts hsame hy hF hd henv hlen hty1 hty2
  have hl_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .AddInteger) ty2)
        (.Apply (.Apply (.Builtin .SubtractInteger) tx) ty1)))
      (.compute (.funV (.VBuiltin .SubtractInteger [] (expectedArgs .SubtractInteger)) ::
        .arg ty1 ρ :: .funV (.VBuiltin .AddInteger [.VCon (.Integer iy)] (.one .argV)) :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 4 (bin_head .AddInteger π ρ ty2 _))
      (reaches_trans (halts_on_stack hvy2 _)
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .AddInteger) rfl π ρ _ _))
          (reaches_of_steps 4 (bin_head .SubtractInteger _ ρ tx ty1))))
  refine obsRefines_of_reaches hl_head (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ x hx hF hd htx hv
  have hmid_ok : cIntegerOk sv (ix - iy) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_sub (sv := .E) (hix_E rfl) (hiy_E rfl)
  have hevI : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Integer (ix - iy))) := eval_sub_ok hix_ok hiy_ok
  have hevO : evalBuiltin .AddInteger [.VCon (.Integer (ix - iy)), .VCon (.Integer iy)] =
      some (.VCon (.Integer ix)) := by
    rw [eval_add_ok hiy_ok hmid_ok, Int.add_comm, Int.sub_add_cancel]
  have hl_fin : Reaches
      (.ret (.funV (.VBuiltin .SubtractInteger [] (expectedArgs .SubtractInteger)) ::
        .arg ty1 ρ :: .funV (.VBuiltin .AddInteger [.VCon (.Integer iy)] (.one .argV)) :: π)
        (.VCon (.Integer ix)))
      (.ret π (.VCon (.Integer ix))) :=
    reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl _ ρ ty1 _))
      (reaches_trans (halts_on_stack hvy1 _)
        (reaches_trans (reaches_of_steps 1 (bin_final hevI))
          (reaches_of_steps 1 (bin_final hevO))))
  exact obsRefines_of_reaches hl_fin (reaches_refl _) (obsRefines_refl _)

/-- Rule 5 (`SubtractInteger (.Var x) (SubtractInteger (.Var x') y)` ⟶ `y`). -/
theorem sub_sub_var_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x x' : VarId} {y : Expr} (hxx : (x == x') = true)
    (hx : boundedIntVal 64 Γ (.Var x) = true) (hy : boundedIntVal 64 Γ y = true) :
    FactRel G Produces Γ
      (.App (.App (.Builtin .SubtractInteger) (.Var x))
        (.App (.App (.Builtin .SubtractInteger) (.Var x')) y)) y := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tx, tinner, htx, htinner, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tx', ty, htx', hty, rfl⟩ := lowerTotalExpr_binary htinner
  obtain ⟨idx, hidx, rfl⟩ := lowerTotalExpr_var_some htx
  rw [lowerTotalExpr_var, ← envLookupT_congr hxx, hidx] at htx'; cases htx'
  refine ⟨ty, hty, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := idx + 1) (by omega)
    (by have := envLookupT_bound env x idx hidx; omega)
  obtain ⟨ix, rfl, hix_ok, hix_E⟩ := boundedIntVal_sound (fun _ _ _ _ h => h)
    64 Γ (.Var x) hx hF hd htx (halts_var_of_lookup hw)
  have hl_head : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .SubtractInteger) (.Var (idx + 1)))
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Var (idx + 1))) ty)))
      (.compute (.funV (.VBuiltin .SubtractInteger [.VCon (.Integer ix)] (.one .argV)) ::
        .funV (.VBuiltin .SubtractInteger [.VCon (.Integer ix)] (.one .argV)) :: π) ρ ty) :=
    reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger π ρ _ _))
      (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl π ρ _ _))
          (reaches_trans (reaches_of_steps 4 (bin_head .SubtractInteger _ ρ _ ty))
            (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
              (reaches_of_steps 2 (bin_mid (b := .SubtractInteger) rfl _ ρ ty _))))))
  refine obsRefines_of_reaches hl_head (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨iy, rfl, hiy_ok, hiy_E⟩ := boundedIntVal_sound (fun _ _ _ _ h => h) 64 Γ y hy hF hd hty hv
  have hmid_ok : cIntegerOk sv (ix - iy) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_sub (sv := .E) (hix_E rfl) (hiy_E rfl)
  have hevI : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Integer (ix - iy))) := eval_sub_ok hix_ok hiy_ok
  have hevO : evalBuiltin .SubtractInteger [.VCon (.Integer (ix - iy)), .VCon (.Integer ix)] =
      some (.VCon (.Integer iy)) := by
    rw [eval_sub_ok hix_ok hmid_ok, show ix - (ix - iy) = iy by omega]
  exact obsRefines_of_reaches
    (reaches_trans (reaches_of_steps 1 (bin_final hevI)) (reaches_of_steps 1 (bin_final hevO)))
    (reaches_refl _) (obsRefines_refl _)

/-- Rule 6: `MultiplyInteger (SubtractInteger 0 x) (SubtractInteger 0 y)` ⟶ `MultiplyInteger x y`. -/
theorem mul_neg_neg_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (hxAtom : isVarOrBoundedIntLit x = true) (hyAtom : isVarOrBoundedIntLit y = true)
    (hx : boundedIntVal 64 Γ x = true) (hy : boundedIntVal 64 Γ y = true) :
    FactRel G Produces Γ
      (.App (.App (.Builtin .MultiplyInteger) (.App (.App (.Builtin .SubtractInteger) (intLit 0)) x))
        (.App (.App (.Builtin .SubtractInteger) (intLit 0)) y))
      (.App (.App (.Builtin .MultiplyInteger) x) y) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tl, tr, htl, htr, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨t0a, tx, ht0a, htx, rfl⟩ := lowerTotalExpr_binary htl
  rw [lowerTotalExpr_intLit] at ht0a; cases ht0a
  obtain ⟨t0b, ty, ht0b, hty, rfl⟩ := lowerTotalExpr_binary htr
  rw [lowerTotalExpr_intLit] at ht0b; cases ht0b
  refine ⟨.Apply (.Apply (.Builtin .MultiplyInteger) tx) ty,
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htx, hty], ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ix, hvx, hix_ok, hix_E⟩ := isVarOrBoundedIntLit_bounded_halts hxAtom hx hF hd henv hlen htx
  obtain ⟨iy, hvy, hiy_ok, hiy_E⟩ := isVarOrBoundedIntLit_bounded_halts hyAtom hy hF hd henv hlen hty
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hnegx_ok : cIntegerOk sv (-ix) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_neg (sv := .E) ix (hix_E rfl)
  have hnegy_ok : cIntegerOk sv (-iy) = true := by
    cases sv
    · rfl
    · exact cIntegerOk_neg (sv := .E) iy (hiy_E rfl)
  have hevx : evalBuiltin .SubtractInteger [.VCon (.Integer ix), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-ix))) := by
    rw [eval_sub_ok h0 hix_ok]; simp
  have hevy : evalBuiltin .SubtractInteger [.VCon (.Integer iy), .VCon (.Integer 0)] =
      some (.VCon (.Integer (-iy))) := by
    rw [eval_sub_ok h0 hiy_ok]; simp
  have hev_neg_mul : evalBuiltin .MultiplyInteger [.VCon (.Integer (-iy)), .VCon (.Integer (-ix))] =
      some (.VCon (.Integer (ix * iy))) := by
    rw [eval_mul_ok hnegx_ok hnegy_ok]
    simp [Int.neg_mul, Int.mul_neg]
  have hev_mul : evalBuiltin .MultiplyInteger [.VCon (.Integer iy), .VCon (.Integer ix)] =
      some (.VCon (.Integer (ix * iy))) := eval_mul_ok hix_ok hiy_ok
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .MultiplyInteger)
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) tx))
        (.Apply (.Apply (.Builtin .SubtractInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) ty)))
      (.ret π (.VCon (.Integer (ix * iy)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger π ρ _ _))
      (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 tx)
        (reaches_trans (halts_on_stack hvx _)
          (reaches_trans (reaches_of_steps 1 (bin_final hevx))
            (reaches_trans (reaches_of_steps 2 (bin_mid (b := .MultiplyInteger) rfl π ρ _ _))
              (reaches_trans (left_literal_reaches (b := .SubtractInteger) rfl _ ρ 0 ty)
                (reaches_trans (halts_on_stack hvy _)
                  (reaches_trans (reaches_of_steps 1 (bin_final hevy))
                    (reaches_of_steps 1 (bin_final hev_neg_mul)))))))))
  have htgt : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .MultiplyInteger) tx) ty))
      (.ret π (.VCon (.Integer (ix * iy)))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .MultiplyInteger π ρ tx ty))
      (reaches_trans (halts_on_stack hvx _)
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .MultiplyInteger) rfl π ρ ty _))
          (reaches_trans (halts_on_stack hvy _)
            (reaches_of_steps 1 (bin_final hev_mul)))))
  exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-! ## Freshness of `intDivModRewrite` and `intDivModWalk` -/

omit sv in
theorem matchSub_eq {e x y : Expr} (h : matchSub e = some (x, y)) :
    e = .App (.App (.Builtin .SubtractInteger) x) y := by
  unfold matchSub at h
  split at h <;> cases h; rfl

omit sv in
theorem matchAdd_eq {e x y : Expr} (h : matchAdd e = some (x, y)) :
    e = .App (.App (.Builtin .AddInteger) x) y := by
  unfold matchAdd at h
  split at h <;> cases h; rfl

omit sv in
theorem matchZeroSub_eq {e y : Expr} (h : matchZeroSub e = some y) :
    e = .App (.App (.Builtin .SubtractInteger) (intLit 0)) y := by
  unfold matchZeroSub at h
  split at h
  · split at h
    · rename_i z _ hlit
      cases h
      rw [isIntegerLiteral_eq hlit]
    · cases h
  · cases h

omit sv in
theorem matchModNonZeroLit_eq {e x : Expr} {k : Int} (h : matchModNonZeroLit e = some (x, k)) :
    e = .App (.App (.Builtin .ModInteger) x) (intLit k) ∧ k ≠ 0 ∧ k.natAbs < 2 ^ 64 := by
  unfold matchModNonZeroLit at h
  split at h
  · split at h
    · rename_i k' hk'
      cases h
      obtain ⟨rfl, hne, habs⟩ := asNonZeroBoundedIntLit_eq hk'
      exact ⟨rfl, hne, habs⟩
    · cases h
  · cases h

omit sv in
theorem matchRemNonZeroLit_eq {e x : Expr} {k : Int} (h : matchRemNonZeroLit e = some (x, k)) :
    e = .App (.App (.Builtin .RemainderInteger) x) (intLit k) ∧ k ≠ 0 ∧ k.natAbs < 2 ^ 64 := by
  unfold matchRemNonZeroLit at h
  split at h
  · split at h
    · rename_i k' hk'
      cases h
      obtain ⟨rfl, hne, habs⟩ := asNonZeroBoundedIntLit_eq hk'
      exact ⟨rfl, hne, habs⟩
    · cases h
  · cases h

omit sv in
theorem matchVarPair_eq {left right : Expr} {x y : VarId} (h : matchVarPair left right = some (x, y)) :
    left = .Var x ∧ right = .Var y := by
  unfold matchVarPair at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

omit sv in
theorem sameVarOrBoundedIntLit_symm {a b : Expr} (h : sameVarOrBoundedIntLit a b = true) :
    sameVarOrBoundedIntLit b a = true := by
  cases a with
  | Var x =>
    cases b with
    | Var y =>
      simp only [sameVarOrBoundedIntLit] at h ⊢
      exact varId_beq_symm h
    | _ => simp [sameVarOrBoundedIntLit] at h
  | Lit lit1 =>
    cases b with
    | Lit lit2 =>
      obtain ⟨c1, ty1⟩ := lit1
      obtain ⟨c2, ty2⟩ := lit2
      cases c1 <;> (try cases ty1) <;> (try (simp [sameVarOrBoundedIntLit] at h; done))
      cases c2 <;> (try cases ty2) <;> (try (simp [sameVarOrBoundedIntLit] at h; done))
      rename_i k1 aty1 k2 aty2
      cases aty1 <;> cases aty2 <;> (try (simp [sameVarOrBoundedIntLit] at h; done))
      simp only [sameVarOrBoundedIntLit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
      exact ⟨h.1.symm, h.1 ▸ h.2⟩
    | _ => simp [sameVarOrBoundedIntLit] at h
  | _ => simp [sameVarOrBoundedIntLit] at h

omit sv in
theorem intDivModRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (intDivModRewrite Γ e) = true := by
  unfold intDivModRewrite
  split
  · rename_i b left right
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨_, hfl⟩, hfr⟩ := hf
    have hzero : freshIn avoid zeroIntLit = true := by simp [zeroIntLit, freshIn]
    have hone : freshIn avoid oneIntLit = true := by simp [oneIntLit, freshIn]
    have horig : freshIn avoid (.App (.App (.Builtin b) left) right) = true := by
      simp [freshIn, hfl, hfr]
    cases b <;> dsimp only
    all_goals try exact horig
    · -- AddInteger
      cases hm1 : matchSub left with
      | some p =>
        obtain ⟨x, y1⟩ := p
        rw [matchSub_eq hm1] at hfl
        simp only [freshIn, Bool.and_eq_true] at hfl
        dsimp only
        split
        · exact hfl.1.2
        · exact horig
      | none =>
        cases hm2 : matchSub right with
        | some p =>
          obtain ⟨x, y1⟩ := p
          rw [matchSub_eq hm2] at hfr
          simp only [freshIn, Bool.and_eq_true] at hfr
          dsimp only
          split
          · exact hfr.1.2
          · exact horig
        | none => exact horig
    · -- SubtractInteger
      cases hm1 : matchAdd left with
      | some p =>
        obtain ⟨a1, a2⟩ := p
        rw [matchAdd_eq hm1] at hfl
        simp only [freshIn, Bool.and_eq_true] at hfl
        dsimp only
        split
        · exact hfl.1.2
        · split
          · exact hfl.2
          · exact horig
      | none =>
        cases left with
        | Var x =>
          dsimp only
          cases hm2 : matchSub right with
          | some p =>
            obtain ⟨xExpr, y⟩ := p
            rw [matchSub_eq hm2] at hfr
            simp only [freshIn, Bool.and_eq_true] at hfr
            cases xExpr with
            | Var x' =>
              dsimp only
              split
              · exact hfr.2
              · exact horig
            | _ => exact horig
          | none => exact horig
        | _ => exact horig
    · -- MultiplyInteger
      cases hm1 : matchZeroSub left with
      | some x =>
        cases hm2 : matchZeroSub right with
        | some y =>
          rw [matchZeroSub_eq hm1] at hfl
          rw [matchZeroSub_eq hm2] at hfr
          simp only [freshIn, Bool.and_eq_true] at hfl hfr
          dsimp only
          split
          · simp [freshIn, hfl.2, hfr.2]
          · exact horig
        | none => exact horig
      | none => exact horig
    · -- DivideInteger
      cases hvp : matchVarPair left right with
      | some p =>
        dsimp only
        split
        · exact hone
        · exact horig
      | none =>
        dsimp only
        split
        · exact hzero
        · exact horig
    · -- QuotientInteger
      cases hvp : matchVarPair left right with
      | some p =>
        dsimp only
        split
        · exact hone
        · exact horig
      | none =>
        dsimp only
        split
        · exact hzero
        · exact horig
    · -- RemainderInteger
      cases hvp : matchVarPair left right with
      | some p =>
        dsimp only
        split
        · exact hzero
        · exact horig
      | none =>
        dsimp only
        split
        · exact hzero
        · cases hm : matchRemNonZeroLit left with
          | some p =>
            cases hr : asNonZeroBoundedIntLit right with
            | some k2 =>
              obtain ⟨x, k1⟩ := p
              rw [(matchRemNonZeroLit_eq hm).1] at hfl
              simp only [freshIn, Bool.and_eq_true] at hfl
              dsimp only
              split
              · simp [freshIn, hfl.1.2, hfr]
              · exact horig
            | none => exact horig
          | none => exact horig
    · -- ModInteger
      cases hvp : matchVarPair left right with
      | some p =>
        dsimp only
        split
        · exact hzero
        · exact horig
      | none =>
        dsimp only
        split
        · exact hzero
        · cases hm : matchModNonZeroLit left with
          | some p =>
            cases hr : asNonZeroBoundedIntLit right with
            | some k2 =>
              obtain ⟨x, k1⟩ := p
              rw [(matchModNonZeroLit_eq hm).1] at hfl
              simp only [freshIn, Bool.and_eq_true] at hfl
              dsimp only
              split
              · simp [freshIn, hfl.1.2, hfr]
              · exact horig
            | none => exact horig
          | none => exact horig
  · exact hf

omit sv in
mutual
  theorem intDivModWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (intDivModWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [intDivModWalk]
      exact intDivModBindings_fresh body
        (fun Γ' avoid' hf' => intDivModWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => intDivModWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [intDivModWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intDivModWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [intDivModWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, intDivModWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .App f a =>
      rw [intDivModWalk]
      apply intDivModRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨intDivModWalk_fresh f Γ avoid hf.1, intDivModWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [intDivModWalk]
      simp only [freshIn] at hf ⊢
      exact intDivModWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [intDivModWalk]
      simp only [freshIn] at hf ⊢
      exact intDivModWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [intDivModWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intDivModWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [intDivModWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨intDivModWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact intDivModWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error => rw [intDivModWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem intDivModBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (intDivModWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (intDivModWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (intDivModBindings Γ bindings).1
            (intDivModWalk (intDivModBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [intDivModBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [intDivModBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      rw [freshIn_let_cons, freshIn_let_single]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        intDivModBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, intDivModWalk Γ r) :: Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

/-! ## `FactRel` soundness of `intDivModRewrite` and `intDivModWalk` -/

theorem intDivModRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G Produces Γ e (intDivModRewrite Γ e) := by
  unfold intDivModRewrite
  split
  · rename_i b left right
    cases b
    all_goals try exact FactRel.refl _ _ _ _
    all_goals dsimp only
    · -- AddInteger
      cases hm1 : matchSub left with
      | some p =>
        obtain ⟨x, y1⟩ := p
        rw [matchSub_eq hm1]
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact cancel_left_factRel (bOuter := .AddInteger) (bInner := .SubtractInteger)
            rfl rfl hcond.1.1 hcond.1.2 hcond.2
            (fun ix iy hix hiy hixE hiyE => by
              have hmid : cIntegerOk sv (ix - iy) = true := by
                cases sv
                · rfl
                · exact cIntegerOk_sub (sv := .E) (hixE rfl) (hiyE rfl)
              refine ⟨ix - iy, eval_sub_ok hix hiy, ?_⟩
              rw [eval_add_ok hmid hiy, show ix - iy + iy = ix by omega])
        · exact FactRel.refl _ _ _ _
      | none =>
        cases hm2 : matchSub right with
        | some p =>
          obtain ⟨x, y1⟩ := p
          rw [matchSub_eq hm2]
          dsimp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            exact add_sub_right_factRel (sameVarOrBoundedIntLit_symm hcond.1.1) hcond.1.2 hcond.2
          · exact FactRel.refl _ _ _ _
        | none => exact FactRel.refl _ _ _ _
    · -- SubtractInteger
      cases hm1 : matchAdd left with
      | some p =>
        obtain ⟨a1, a2⟩ := p
        rw [matchAdd_eq hm1]
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact cancel_left_factRel (bOuter := .SubtractInteger) (bInner := .AddInteger)
            rfl rfl hcond.1.1 hcond.1.2 hcond.2
            (fun ix iy hix hiy hixE hiyE => by
              have hmid : cIntegerOk sv (ix + iy) = true := by
                cases sv
                · rfl
                · exact cIntegerOk_add (sv := .E) (hixE rfl) (hiyE rfl)
              refine ⟨ix + iy, eval_add_ok hix hiy, ?_⟩
              rw [eval_sub_ok hmid hiy, show ix + iy - iy = ix by omega])
        · split
          · rename_i _ hcond
            simp only [Bool.and_eq_true] at hcond
            exact sub_add_left_factRel hcond.1.1 hcond.1.2 hcond.2
          · exact FactRel.refl _ _ _ _
      | none =>
        cases left with
        | Var x =>
          cases hm2 : matchSub right with
          | some p =>
            obtain ⟨xExpr, y⟩ := p
            rw [matchSub_eq hm2]
            cases xExpr with
            | Var x' =>
              dsimp only
              split
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                exact sub_sub_var_factRel hcond.1.1 hcond.1.2 hcond.2
              · exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | none => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
    · -- MultiplyInteger
      cases hm1 : matchZeroSub left with
      | some x =>
        cases hm2 : matchZeroSub right with
        | some y =>
          rw [matchZeroSub_eq hm1, matchZeroSub_eq hm2]
          dsimp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            exact mul_neg_neg_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
          · exact FactRel.refl _ _ _ _
        | none => exact FactRel.refl _ _ _ _
      | none => exact FactRel.refl _ _ _ _
    · -- DivideInteger
      cases hvp : matchVarPair left right with
      | some p =>
        obtain ⟨x, y⟩ := p
        obtain ⟨rfl, rfl⟩ := matchVarPair_eq hvp
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact self_nonzero_factRel rfl hcond.1 hcond.2 (fun _ hx hok => eval_div_self_ok hx hok)
        · exact FactRel.refl _ _ _ _
      | none =>
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1.1]
          exact zero_left_nonzero_pure_factRel rfl hcond.1.2 hcond.2
            (fun _ hy hok => eval_div_zero_left_ok hy hok)
        · exact FactRel.refl _ _ _ _
    · -- QuotientInteger
      cases hvp : matchVarPair left right with
      | some p =>
        obtain ⟨x, y⟩ := p
        obtain ⟨rfl, rfl⟩ := matchVarPair_eq hvp
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact self_nonzero_factRel rfl hcond.1 hcond.2 (fun _ hx hok => eval_quot_self_ok hx hok)
        · exact FactRel.refl _ _ _ _
      | none =>
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1.1]
          exact zero_left_nonzero_pure_factRel rfl hcond.1.2 hcond.2
            (fun _ hy hok => eval_quot_zero_left_ok hy hok)
        · exact FactRel.refl _ _ _ _
    · -- RemainderInteger
      cases hvp : matchVarPair left right with
      | some p =>
        obtain ⟨x, y⟩ := p
        obtain ⟨rfl, rfl⟩ := matchVarPair_eq hvp
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact self_nonzero_factRel rfl hcond.1 hcond.2 (fun _ hx hok => eval_rem_self_ok hx hok)
        · exact FactRel.refl _ _ _ _
      | none =>
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1.1]
          exact zero_left_nonzero_pure_factRel rfl hcond.1.2 hcond.2
            (fun _ hy hok => eval_rem_zero_left_ok hy hok)
        · cases hm : matchRemNonZeroLit left with
          | some p =>
            cases hr : asNonZeroBoundedIntLit right with
            | some k2 =>
              obtain ⟨x, k1⟩ := p
              obtain ⟨hl_eq, hk1_ne, hk1_abs⟩ := matchRemNonZeroLit_eq hm
              obtain ⟨hr_eq, hk2_ne, hk2_abs⟩ := asNonZeroBoundedIntLit_eq hr
              rw [hl_eq, hr_eq]
              dsimp only
              split
              · rename_i hdiv
                simp only [beq_iff_eq] at hdiv
                exact nested_mod_rem_factRel (.inr rfl) hk1_ne hk2_ne hk1_abs hk2_abs
                  (fun ix hix => eval_rem_rem_eq hix hk1_ne hk2_ne hk1_abs hk2_abs hdiv)
              · exact FactRel.refl _ _ _ _
            | none => exact FactRel.refl _ _ _ _
          | none => exact FactRel.refl _ _ _ _
    · -- ModInteger
      cases hvp : matchVarPair left right with
      | some p =>
        obtain ⟨x, y⟩ := p
        obtain ⟨rfl, rfl⟩ := matchVarPair_eq hvp
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact self_nonzero_factRel rfl hcond.1 hcond.2 (fun _ hx hok => eval_mod_self_ok hx hok)
        · exact FactRel.refl _ _ _ _
      | none =>
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntegerLiteral_eq hcond.1.1]
          exact zero_left_nonzero_pure_factRel rfl hcond.1.2 hcond.2
            (fun _ hy hok => eval_mod_zero_left_ok hy hok)
        · cases hm : matchModNonZeroLit left with
          | some p =>
            cases hr : asNonZeroBoundedIntLit right with
            | some k2 =>
              obtain ⟨x, k1⟩ := p
              obtain ⟨hl_eq, hk1_ne, hk1_abs⟩ := matchModNonZeroLit_eq hm
              obtain ⟨hr_eq, hk2_ne, hk2_abs⟩ := asNonZeroBoundedIntLit_eq hr
              rw [hl_eq, hr_eq]
              dsimp only
              split
              · rename_i hcond
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                exact nested_mod_rem_factRel (.inl rfl) hk1_ne hk2_ne hk1_abs hk2_abs
                  (fun ix hix => eval_mod_mod_eq hix hk1_ne hk2_ne hk1_abs hk2_abs
                    (hcond.imp id fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩))
              · exact FactRel.refl _ _ _ _
            | none => exact FactRel.refl _ _ _ _
          | none => exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem intDivModBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) Produces Γ body (intDivModWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
      freshIn avoid body = true → freshIn avoid (intDivModWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) Produces Γ b.2.1 (intDivModWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid b.2.1 = true → freshIn avoid (intDivModWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) Produces Γ (.Let bindings body)
          (.Let (intDivModBindings Γ bindings).1
            (intDivModWalk (intDivModBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [intDivModBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [intDivModBindings]
    simp only []
    have ih := intDivModBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, intDivModWalk Γ r) :: Γ)
    exact ((FactRel.let_single (er := er) (intDivModWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih (fun _ _ _ _ _ _ hp => hp)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem intDivModWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) Produces Γ e (intDivModWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [intDivModWalk]
    exact intDivModBindings_factRel body
      (fun Γ' => intDivModWalk_factRel body Γ')
      (fun Γ' avoid' hf' => intDivModWalk_fresh body Γ' avoid' hf')
      bindings
      (fun b hb Γ' => intDivModWalk_factRel b.2.1 Γ')
      (fun b hb Γ' avoid' hf' => intDivModWalk_fresh b.2.1 Γ' avoid' hf') Γ
  | .Lam x b =>
    rw [intDivModWalk]
    exact (intDivModWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [intDivModWalk]
    cases b with
    | Lam x inner =>
      rw [intDivModWalk]
      exact (intDivModWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [intDivModWalk]
    refine ((intDivModWalk_factRel f Γ).app (intDivModWalk_factRel a Γ)).trans
      (intDivModRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨intDivModWalk_fresh f Γ env hf.1, intDivModWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [intDivModWalk]
    exact (intDivModWalk_factRel b Γ).force
  | .Delay b =>
    rw [intDivModWalk]
    exact (intDivModWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [intDivModWalk]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => intDivModWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [intDivModWalk]
    exact FactRel.case (intDivModWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => intDivModWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [intDivModWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.IntegerDivMod

namespace Moist.Verified.IntegerDivMod

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.IntegerDivMod

/-- `W2-M3` (`simplifyIntDivMod`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyIntDivMod_refines (e : Expr) :
    MIRCtxRefines e (simplifyIntDivMod e) := by
  unfold simplifyIntDivMod
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (intDivModWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.IntegerDivMod
