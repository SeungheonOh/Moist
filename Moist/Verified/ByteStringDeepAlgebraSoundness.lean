import Lean
import Moist.MIR.Optimize.Advanced.ByteStringDeepAlgebra
import Moist.Verified.ByteStringCmpAlgebraSoundness
import Moist.Verified.BitwiseByteAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Deep ByteString Algebraic Simplifications (`simplifyByteDeep`)

Proves `Moist.Verified.ByteStringDeepAlgebra.simplifyByteDeep_refines :
  MIRCtxRefines e (simplifyByteDeep e)` for every `SemVariant` (`C` and `E`):

1. `ByteArray`, `UInt8`, `bsLt`/`bsLe`, `readBitBS`, `shiftBS`, and `bitwiseOp`
   evaluation lemmas for all 6 rewrite rules.
2. `FactRel` soundness for every rewrite step (`andPadStep`, `eqAppendCancelStep`,
   `eqAppendLitStep`, `consConsCmpStep`, `consLitMatchStep`, `readBitComplementStep`,
   `shiftReplicateStep`), the decreasing fixpoint loop `byteDeepLoop`, and
   `byteDeepRewrite`.
3. Freshness preservation (`byteDeepWalk_fresh`), `byteDeepWalk_factRel` (with
   `envCleared` on shadowed binders), and top-level `simplifyByteDeep_refines`.
-/

namespace Moist.Verified.ShapeFacts.ByteStringDeepAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ByteStringDeepAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt knownInteger totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.ByteStringCmpAlgebra (isEmptyByteStringLiteral)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (BoundedByteStringValue cByteStringOk_of_size_le
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.ByteStringCmpAlgebra
  (MaxSizeByteStringValue StrictlyBoundedByteStringValue
   maxByteStringSize_le_maxBound maxByteStringSize_sound
   strictlyBoundedByteString_sound eval_consByteString)
open Moist.Verified.ShapeFacts.BitwiseByteAlgebra (eval_complementBS_step)

/-! ## Small MIR lowering & environment helpers -/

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
private theorem lowerTotalExpr_unary {env : List VarId} {b : BuiltinFun} {e₁ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e₁) = some t) :
    ∃ t₁, lowerTotalExpr env e₁ = some t₁ ∧ t = .Apply (.Builtin b) t₁ := by
  obtain ⟨tb, t₁, htb, ht₁, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, ht₁, rfl⟩

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

private theorem bin_head (b : BuiltinFun) (π : Stack) (ρ : CekEnv) (t₁ t₂ : Term) :
    steps 4 (.compute π ρ (.Apply (.Apply (.Builtin b) t₁) t₂)) =
      .compute (.funV (.VBuiltin b [] (expectedArgs b)) :: .arg t₂ ρ :: π) ρ t₁ := rfl

private theorem bin_mid {b : BuiltinFun} {k₀ : ArgKind} {rem : ExpectedArgs}
    (hk : k₀ = .argV) (π : Stack) (ρ : CekEnv) (t₂ : Term) (w₁ : CekValue) :
    steps 2 (.ret (.funV (.VBuiltin b [] (.more k₀ rem)) :: .arg t₂ ρ :: π) w₁) =
      .compute (.funV (.VBuiltin b [w₁] rem) :: π) ρ t₂ := by
  subst hk; rfl

private theorem bin_left_lit_reaches {b : BuiltinFun} {rem : ExpectedArgs}
    (hb : expectedArgs b = .more .argV rem) (π : Stack) (ρ : CekEnv)
    (c : Const) (ty : BuiltinType) (t₂ : Term) :
    Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant (c, ty))) t₂))
      (.compute (.funV (.VBuiltin b [.VCon c] rem) :: π) ρ t₂) := by
  refine reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _)) ?_
  refine reaches_trans (halts_on_stack (halts_constant_of c ty) _) ?_
  exact reaches_of_steps 2 (by simp [steps, step, hb, ExpectedArgs.head, ExpectedArgs.tail])

private theorem bin_right_lit_finish {b : BuiltinFun}
    {v₁ r : CekValue}
    (hb : expectedArgs b = .more .argV (.one .argV))
    {c₂ : Const} {ty₂ : BuiltinType}
    (heval : evalBuiltin b [.VCon c₂, v₁] = some r) :
    Reaches
      (.ret (.funV (.VBuiltin b [] (expectedArgs b)) :: .arg (.Constant (c₂, ty₂)) ρ :: π) v₁)
      (.ret π r) := by
  refine reaches_trans (reaches_of_steps 2 (by rw [hb])) ?_
  refine reaches_trans (halts_on_stack (halts_constant_of c₂ ty₂) _) ?_
  exact ret_builtin_final rfl rfl heval

omit sv in
private theorem isEmptyByteStringLiteral_eq {e : Expr} (h : isEmptyByteStringLiteral e = true) :
    e = .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString) := by
  unfold isEmptyByteStringLiteral at h
  split at h
  · rename_i bs
    have hbs : bs = ByteArray.empty := by
      apply ByteArray.ext
      simp only [ByteArray.isEmpty, ByteArray.size, beq_iff_eq] at h
      have hdata : bs.data = #[] := Array.eq_empty_of_size_eq_zero h
      simp [ByteArray.empty, ByteArray.emptyWithCapacity, hdata]
    subst hbs; rfl
  · cases h

private theorem cByteStringOk_empty : cByteStringOk sv ByteArray.empty = true := by
  apply cByteStringOk_of_size_le
  simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, maxBoundByteString]

omit sv in
private theorem empty_byteArray_size : ByteArray.empty.size = 0 := by
  simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]

/-! ## `ByteArray` & `UInt8` algebraic lemmas -/

omit sv in
private theorem byteArray_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp [ByteArray.append, ByteArray.copySlice, ByteArray.size]

omit sv in
private theorem byteArray_data_append (a b : ByteArray) : (a ++ b).data = a.data ++ b.data := by
  simp only [HAppend.hAppend, Append.append, ByteArray.append, ByteArray.copySlice, ByteArray.size,
    Nat.sub_zero, Nat.min_self, Nat.zero_add, Array.extract_size]
  rw [Array.extract_empty_of_stop_le_start (by omega)]
  simp

omit sv in
private theorem byteArray_data_extract (bs : ByteArray) (s e : Nat) :
    (bs.extract s e).data = bs.data.extract s e := by
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, ByteArray.emptyWithCapacity]
  have h1 : (#[] : Array UInt8).extract 0 0 = #[] := Array.extract_empty_of_stop_le_start (by simp)
  have h2 : (#[] : Array UInt8).extract (0 + min (e - s) (bs.data.size - s)) (#[] : Array UInt8).size = #[] :=
    Array.extract_empty_of_stop_le_start (by simp)
  rw [h1, h2]
  simp only [Array.empty_append, Array.append_empty]
  by_cases hse : s ≤ e
  · rw [show s + (e - s) = e by omega]
  · rw [show e - s = 0 by omega, Nat.add_zero,
      Array.extract_empty_of_stop_le_start (by omega),
      Array.extract_empty_of_stop_le_start (by omega)]

omit sv in
private theorem byteArray_extract_size_le (bs : ByteArray) (s e : Nat) :
    (bs.extract s e).size ≤ bs.size := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

omit sv in
private theorem byteArray_beq_eq_true_iff {a b : ByteArray} : (a == b) = true ↔ a = b := by
  constructor
  · intro h; exact ByteArray.ext (Array.eq_of_isEqv a.data b.data h)
  · intro h; subst h; exact Array.isEqv_self a.data

omit sv in
private theorem byteArray_beq_iff {a b : ByteArray} : (a == b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [byteArray_beq_eq_true_iff.mpr rfl]
  · simp [h]
    cases hb : (a == b)
    · rfl
    · exact absurd (byteArray_beq_eq_true_iff.mp hb) h

omit sv in
private theorem byteArray_append_cancel_left (p a b : ByteArray) :
    (p ++ a == p ++ b) = (a == b) := by
  rw [byteArray_beq_iff, byteArray_beq_iff]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have hd : (p ++ a).data = (p ++ b).data := congrArg ByteArray.data h
    rw [byteArray_data_append, byteArray_data_append] at hd
    have hl : p.data.toList ++ a.data.toList = p.data.toList ++ b.data.toList := by
      simpa [Array.toList_append] using congrArg Array.toList hd
    exact ByteArray.ext (Array.toList_inj.mp (List.append_cancel_left hl))
  · intro h; subst h; rfl

omit sv in
private theorem byteArray_append_cancel_right (a b s : ByteArray) :
    (a ++ s == b ++ s) = (a == b) := by
  rw [byteArray_beq_iff, byteArray_beq_iff]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have hd : (a ++ s).data = (b ++ s).data := congrArg ByteArray.data h
    rw [byteArray_data_append, byteArray_data_append] at hd
    have hl : a.data.toList ++ s.data.toList = b.data.toList ++ s.data.toList := by
      simpa [Array.toList_append] using congrArg Array.toList hd
    exact ByteArray.ext (Array.toList_inj.mp (List.append_cancel_right hl))
  · intro h; subst h; rfl

omit sv in
private theorem byteArray_extract_split (bs : ByteArray) {k : Nat} (hk : k ≤ bs.size) :
    bs.extract 0 k ++ bs.extract k bs.size = bs := by
  apply ByteArray.ext
  rw [byteArray_data_append, byteArray_data_extract, byteArray_data_extract]
  have hk' : k ≤ bs.data.size := hk
  apply Array.toList_inj.mp
  rw [Array.toList_append, Array.toList_extract, Array.toList_extract]
  simp only [List.extract_eq_drop_take, Nat.sub_zero, List.drop_zero]
  have hdrop : List.take (bs.size - k) (List.drop k bs.data.toList) = List.drop k bs.data.toList :=
    List.take_of_length_le (by simp [ByteArray.size])
  rw [hdrop]
  exact List.take_append_drop k bs.data.toList

omit sv in
private theorem byteArray_append_extract_prefix (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ByteArray.ext
  rw [byteArray_data_extract, byteArray_data_append]
  apply Array.toList_inj.mp
  rw [Array.toList_extract, Array.toList_append]
  have hlen : a.data.toList.length = a.size := by simp [ByteArray.size]
  simp [hlen, List.take_left']

omit sv in
private theorem byteArray_append_extract_suffix (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext
  rw [byteArray_data_extract, byteArray_data_append]
  apply Array.toList_inj.mp
  rw [Array.toList_extract, Array.toList_append]
  have hlenA : a.data.toList.length = a.size := by simp [ByteArray.size]
  have hlenB : b.data.toList.length = b.size := by simp [ByteArray.size]
  simp [hlenA, List.take_of_length_le (Nat.le_of_eq hlenB)]

omit sv in
private theorem byteArray_extract_one_singleton {bs : ByteArray} (hbs : 0 < bs.size) :
    bs.extract 0 1 = ByteArray.mk #[bs.get! 0] := by
  apply ByteArray.ext
  rw [byteArray_data_extract]
  apply Array.toList_inj.mp
  rw [Array.toList_extract]
  have h0 : 0 < bs.data.size := by simpa [ByteArray.size] using hbs
  have hget : bs.get! 0 = bs.data[0] := by
    change bs.data[0]! = bs.data[0]
    exact getElem!_pos bs.data 0 h0
  rw [hget]
  cases hlist : bs.data.toList with
  | nil =>
    have hnil : bs.data = #[] := Array.toList_inj.mp (by simpa using hlist)
    rw [ByteArray.size, hnil] at hbs
    contradiction
  | cons hd tl =>
    have hhd : bs.data[0] = hd := by
      have : bs.data.toList[0] = hd := by simp [hlist]
      simpa using this
    simp [hhd]

omit sv in
private theorem word8_toUInt8_toNat {w : Int} (hw : word8Ok w = true) :
    w.toNat.toUInt8.toNat = w.toNat := by
  simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w.toNat < 256)]

omit sv in
private theorem byteArray_append_singleton_get!_zero (w : UInt8) (bs : ByteArray) :
    (ByteArray.mk #[w] ++ bs).get! 0 = w := by
  have hsz : 0 < (ByteArray.mk #[w] ++ bs).size := by
    rw [byteArray_size_append]; change 0 < 1 + bs.size; omega
  change (ByteArray.mk #[w] ++ bs).data[0]! = w
  rw [getElem!_pos (ByteArray.mk #[w] ++ bs).data 0 hsz]
  calc (ByteArray.mk #[w] ++ bs).data[0]
      = (#[w] ++ bs.data)[0] := by simp only [byteArray_data_append]
    _ = w := by simp

omit sv in
private theorem byteArray_append_singleton_get!_succ (w : UInt8) (bs : ByteArray) (k : Nat)
    (hk : k < bs.size) :
    (ByteArray.mk #[w] ++ bs).get! (k + 1) = bs.get! k := by
  have hsz : k + 1 < (ByteArray.mk #[w] ++ bs).size := by
    rw [byteArray_size_append]; change k + 1 < 1 + bs.size; omega
  change (ByteArray.mk #[w] ++ bs).data[k + 1]! = bs.data[k]!
  have hk' : k < bs.data.size := hk
  rw [getElem!_pos _ (k + 1) hsz, getElem!_pos bs.data k hk']
  have h1 : (#[w] : Array UInt8).size = 1 := rfl
  have hlen : k + 1 < (#[w] ++ bs.data).size := by
    rw [Array.size_append]; omega
  calc (ByteArray.mk #[w] ++ bs).data[k + 1]
      = (#[w] ++ bs.data)[k + 1] := by simp only [byteArray_data_append]
    _ = bs.data[k] := by
      rw [Array.getElem_append_right (by omega)]
      simp [h1]

omit sv in
private theorem uint8_and_ff (x : UInt8) : x &&& 0xFF = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.and_allOnes

omit sv in
private theorem uint8_ff_and (x : UInt8) : (0xFF : UInt8) &&& x = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.allOnes_and

omit sv in
private theorem uint8_and_mask_eq_getLsbD (x : UInt8) {k : Nat} (hk : k < 8) :
    ((x &&& ((1 : UInt8) <<< k.toUInt8)) != 0) = x.toBitVec.getLsbD k := by
  have hshift : (k.toUInt8).toBitVec = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 256)]
  have hne : ∀ a : UInt8, (a != 0) = decide (a.toBitVec ≠ 0#8) := fun a => by
    by_cases ha : a = 0
    · subst ha; decide
    · have h1 : (a != 0) = true := by simp [bne, ha]
      have h2 : decide (a.toBitVec ≠ 0#8) = true :=
        decide_eq_true (fun h => ha (UInt8.toBitVec_inj.mp h))
      rw [h1, h2]
  rw [hne, UInt8.toBitVec_and, UInt8.toBitVec_shiftLeft,
    show (1 : UInt8).toBitVec = 1#8 from rfl, hshift]
  by_cases hx : x.toBitVec.getLsbD k = true
  · simp only [hx, decide_eq_true_eq]
    intro hzero
    have hbit := congrArg (fun bv : BitVec 8 => bv.getLsbD k) hzero
    simp [Nat.mod_eq_of_lt hk, hk] at hbit
    simp [hk] at hx
    rw [hbit] at hx
    cases hx
  · have hxf : x.toBitVec.getLsbD k = false := by cases h : x.toBitVec.getLsbD k <;> simp_all
    rw [hxf]
    apply decide_eq_false
    intro hne'
    apply hne'
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hj : j = k
    · subst hj; simp [hxf]
    · by_cases hjk : k ≤ j
      · have hne0 : j - k ≠ 0 := by omega
        simp [Nat.mod_eq_of_lt hk, hne0]
      · simp [Nat.mod_eq_of_lt hk, hjk]

omit sv in
private theorem uint8_complement_bit_mask (b : UInt8) {k : Nat} (hk : k < 8) :
    ((b ^^^ 0xFF) &&& ((1 : UInt8) <<< k.toUInt8) != 0) =
      !((b &&& ((1 : UInt8) <<< k.toUInt8)) != 0) := by
  rw [uint8_and_mask_eq_getLsbD (b ^^^ 0xFF) hk, uint8_and_mask_eq_getLsbD b hk]
  have hbv : (b ^^^ 0xFF).toBitVec = b.toBitVec ^^^ 0xFF#8 := rfl
  rw [hbv, BitVec.getLsbD_xor]
  have hff : (0xFF#8 : BitVec 8).getLsbD k = true := by
    have : (0xFF#8 : BitVec 8) = BitVec.allOnes 8 := rfl
    rw [this, BitVec.getLsbD_allOnes]; exact decide_eq_true hk
  rw [hff]; simp

/-! ## Builtin evaluation lemmas for Rules 1–6 -/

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
    let tgt ← instantiateMVars (← mvarId.getType)
    let r ← mvarId.rewrite tgt (mkConst eqDefName)
    let mvarId' ← mvarId.replaceTargetEq r.eNew r.eqProof
    return [mvarId']

omit sv in
private theorem forIn_list_push_data (f : Nat → UInt8) (l : List Nat) (init : ByteArray) :
    (Id.run (forIn (m := Id) l init (fun i acc => pure (.yield (acc.push (f i)))))).data =
      init.data ++ (l.map f).toArray := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    have hstep : Id.run (forIn (m := Id) (a :: as) init (fun i acc => pure (.yield (acc.push (f i))))) =
        Id.run (forIn (m := Id) as (init.push (f a)) (fun i acc => pure (.yield (acc.push (f i))))) := by
      simp
    rw [hstep, ih (init.push (f a))]
    simp [ByteArray.push]

omit sv in
private theorem forIn_range_push_data (f : Nat → UInt8) (n : Nat) :
    (Id.run (forIn (m := Id) [:n] (ByteArray.emptyWithCapacity n)
      (fun i acc => pure (.yield (acc.push (f i)))))).data =
      ((List.range n).map f).toArray := by
  rw [Std.Range.forIn_eq_forIn_range', forIn_list_push_data]
  simp [ByteArray.emptyWithCapacity, List.range_eq_range']

omit sv in
private theorem byteArray_ext_range_get (bs : ByteArray) :
    ((List.range bs.size).map (fun i => bs.get! i)).toArray = bs.data := by
  have hlist : List.map (fun i => bs.get! i) (List.range bs.size) = bs.data.toList := by
    apply List.ext_getElem
    · simp [ByteArray.size]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      change bs.data[i]! = bs.data[i]
      rw [getElem!_pos bs.data i h2]
  rw [hlist, Array.toArray_toList]

/-- Rule 1a: `AndByteString true #"" bs = bs`. -/
theorem eval_andByteString_true_empty_left (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .AndByteString
        [.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool true)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool true)] =
      [Const.ByteString bs, .ByteString ByteArray.empty, .Bool true].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [cByteStringOk_empty, hok])]
  delta_suffix "bitwiseOp"
  change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max ByteArray.empty.size bs.size]
      (ByteArray.emptyWithCapacity (max ByteArray.empty.size bs.size))
      (fun i acc => pure (.yield (acc.push
        ((if i < ByteArray.empty.size then ByteArray.empty.get! i else 0xFF) &&&
         (if i < bs.size then bs.get! i else 0xFF))))))))) = _
  have hres : Id.run (forIn (m := Id) [:max ByteArray.empty.size bs.size]
      (ByteArray.emptyWithCapacity (max ByteArray.empty.size bs.size))
      (fun i acc => pure (.yield (acc.push
        ((if i < ByteArray.empty.size then ByteArray.empty.get! i else 0xFF) &&&
         (if i < bs.size then bs.get! i else 0xFF)))))) = bs := by
    apply ByteArray.ext
    rw [forIn_range_push_data, empty_byteArray_size, Nat.zero_max]
    have hm : List.map (fun i =>
        (if i < 0 then ByteArray.empty.get! i else 0xFF) &&& (if i < bs.size then bs.get! i else 0xFF))
        (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
      apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_ff_and]
    rw [hm, byteArray_ext_range_get]
  rw [hres]; rfl

/-- Rule 1b: `AndByteString true bs #"" = bs`. -/
theorem eval_andByteString_true_empty_right (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .AndByteString
        [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool true)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool true)] =
      [Const.ByteString ByteArray.empty, .ByteString bs, .Bool true].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [cByteStringOk_empty, hok])]
  delta_suffix "bitwiseOp"
  change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max bs.size ByteArray.empty.size]
      (ByteArray.emptyWithCapacity (max bs.size ByteArray.empty.size))
      (fun i acc => pure (.yield (acc.push
        ((if i < bs.size then bs.get! i else 0xFF) &&&
         (if i < ByteArray.empty.size then ByteArray.empty.get! i else 0xFF))))))))) = _
  have hres : Id.run (forIn (m := Id) [:max bs.size ByteArray.empty.size]
      (ByteArray.emptyWithCapacity (max bs.size ByteArray.empty.size))
      (fun i acc => pure (.yield (acc.push
        ((if i < bs.size then bs.get! i else 0xFF) &&&
         (if i < ByteArray.empty.size then ByteArray.empty.get! i else 0xFF)))))) = bs := by
    apply ByteArray.ext
    rw [forIn_range_push_data, empty_byteArray_size, Nat.max_zero]
    have hm : List.map (fun i =>
        (if i < bs.size then bs.get! i else 0xFF) &&& (if i < 0 then ByteArray.empty.get! i else 0xFF))
        (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
      apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_and_ff]
    rw [hm, byteArray_ext_range_get]
  rw [hres]; rfl

theorem eval_appendByteString (a b : ByteArray)
    (ha : cByteStringOk sv a = true) (hb : cByteStringOk sv b = true) :
    evalBuiltin .AppendByteString [.VCon (.ByteString b), .VCon (.ByteString a)] =
      some (.VCon (.ByteString (a ++ b))) := by
  rw [show [CekValue.VCon (.ByteString b), .VCon (.ByteString a)] =
      [Const.ByteString b, .ByteString a].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [ha, hb])]
  rfl

theorem eval_equalsByteString (a b : ByteArray)
    (ha : cByteStringOk sv a = true) (hb : cByteStringOk sv b = true) :
    evalBuiltin .EqualsByteString [.VCon (.ByteString b), .VCon (.ByteString a)] =
      some (.VCon (.Bool (a == b))) := by
  rw [show [CekValue.VCon (.ByteString b), .VCon (.ByteString a)] =
      [Const.ByteString b, .ByteString a].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [ha, hb])]
  rfl

omit sv in
private theorem go_lt_cons
    (flt : Nat → Nat → ByteArray → ByteArray → Bool)
    (hlt : ∀ i len a b, flt i len a b =
      if i ≥ len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else flt (i + 1) len a b)
    (w : UInt8) (ba bb : ByteArray) :
    ∀ k j, j + k = min ba.size bb.size →
      flt (j + 1) (1 + min ba.size bb.size) (ByteArray.mk #[w] ++ ba) (ByteArray.mk #[w] ++ bb) =
        flt j (min ba.size bb.size) ba bb
  | 0, j, hkj => by
    rw [hlt (j + 1) _ _ _, hlt j _ _ _]
    have hge1 : j + 1 ≥ 1 + min ba.size bb.size := by omega
    have hge2 : j ≥ min ba.size bb.size := by omega
    rw [if_pos hge1, if_pos hge2, byteArray_size_append, byteArray_size_append]
    have h1 : (ByteArray.mk #[w]).size = 1 := rfl
    rw [h1]
    simp only [decide_eq_decide]
    omega
  | k + 1, j, hkj => by
    rw [hlt (j + 1) _ _ _, hlt j _ _ _]
    have hlt1 : ¬ (j + 1 ≥ 1 + min ba.size bb.size) := by omega
    have hlt2 : ¬ (j ≥ min ba.size bb.size) := by omega
    rw [if_neg hlt1, if_neg hlt2]
    have hjba : j < ba.size := by omega
    have hjbb : j < bb.size := by omega
    rw [byteArray_append_singleton_get!_succ w ba j hjba,
      byteArray_append_singleton_get!_succ w bb j hjbb]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact go_lt_cons flt hlt w ba bb k (j + 1) (by omega)

omit sv in
private theorem go_le_cons
    (fle : Nat → Nat → ByteArray → ByteArray → Bool)
    (hle : ∀ i len a b, fle i len a b =
      if i ≥ len then decide (a.size ≤ b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fle (i + 1) len a b)
    (w : UInt8) (ba bb : ByteArray) :
    ∀ k j, j + k = min ba.size bb.size →
      fle (j + 1) (1 + min ba.size bb.size) (ByteArray.mk #[w] ++ ba) (ByteArray.mk #[w] ++ bb) =
        fle j (min ba.size bb.size) ba bb
  | 0, j, hkj => by
    rw [hle (j + 1) _ _ _, hle j _ _ _]
    have hge1 : j + 1 ≥ 1 + min ba.size bb.size := by omega
    have hge2 : j ≥ min ba.size bb.size := by omega
    rw [if_pos hge1, if_pos hge2, byteArray_size_append, byteArray_size_append]
    have h1 : (ByteArray.mk #[w]).size = 1 := rfl
    rw [h1]
    simp only [decide_eq_decide]
    omega
  | k + 1, j, hkj => by
    rw [hle (j + 1) _ _ _, hle j _ _ _]
    have hlt1 : ¬ (j + 1 ≥ 1 + min ba.size bb.size) := by omega
    have hlt2 : ¬ (j ≥ min ba.size bb.size) := by omega
    rw [if_neg hlt1, if_neg hlt2]
    have hjba : j < ba.size := by omega
    have hjbb : j < bb.size := by omega
    rw [byteArray_append_singleton_get!_succ w ba j hjba,
      byteArray_append_singleton_get!_succ w bb j hjbb]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact go_le_cons fle hle w ba bb k (j + 1) (by omega)

theorem eval_cmpByteString_cons_eq (cmp : BuiltinFun) (hcmp : isByteCmpBuiltin cmp = true)
    (w : Int) (hw : word8Ok w = true) (ba bb : ByteArray)
    (ha : ba.size ≤ 65535) (hb : bb.size ≤ 65535) :
    let wb := w.toNat.toUInt8
    let c1 := ByteArray.mk #[wb] ++ ba
    let c2 := ByteArray.mk #[wb] ++ bb
    evalBuiltin cmp [.VCon (.ByteString c2), .VCon (.ByteString c1)] =
      evalBuiltin cmp [.VCon (.ByteString bb), .VCon (.ByteString ba)] := by
  have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by simp [maxBoundByteString]; omega)
  have hokb : cByteStringOk sv bb = true := cByteStringOk_of_size_le sv bb (by simp [maxBoundByteString]; omega)
  obtain ⟨_, _, _, hokc1, _⟩ := eval_consByteString (sv := sv) w hw ba ha
  obtain ⟨_, _, _, hokc2, _⟩ := eval_consByteString (sv := sv) w hw bb hb
  intro wb c1 c2
  have hokc1' : cByteStringOk sv c1 = true := hokc1
  have hokc2' : cByteStringOk sv c2 = true := hokc2
  have hsz1 : c1.size = 1 + ba.size := by rw [byteArray_size_append]; rfl
  have hsz2 : c2.size = 1 + bb.size := by rw [byteArray_size_append]; rfl
  have hcmp' : cmp = .EqualsByteString ∨ cmp = .LessThanByteString ∨ cmp = .LessThanEqualsByteString := by
    cases cmp <;> simp [isByteCmpBuiltin] at hcmp <;> simp
  rcases hcmp' with rfl | rfl | rfl
  · rw [eval_equalsByteString c1 c2 hokc1' hokc2', eval_equalsByteString ba bb hoka hokb]
    rw [byteArray_append_cancel_left]
  · rw [show [CekValue.VCon (.ByteString c2), .VCon (.ByteString c1)] =
        [Const.ByteString c2, .ByteString c1].map CekValue.VCon from rfl,
      show [CekValue.VCon (.ByteString bb), .VCon (.ByteString ba)] =
        [Const.ByteString bb, .ByteString ba].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hokc1', hokc2']), if_pos (by simp [hoka, hokb])]
    delta_suffix "bsLt"
    rw_private_eq_def "bsLt.go"
    have hmin : min c1.size c2.size = 1 + min ba.size bb.size := by omega
    rw [hmin]
    have hnotge : ¬ (0 ≥ 1 + min ba.size bb.size) := by omega
    simp only [hnotge, ↓reduceIte]
    rw [byteArray_append_singleton_get!_zero wb ba, byteArray_append_singleton_get!_zero wb bb]
    have hnotlt : ¬ (wb < wb) := Nat.lt_irrefl _
    simp only [hnotlt, ↓reduceIte, Nat.zero_add]
    congr 3
    exact go_lt_cons _ (fun i len x y => by rw_private_eq_def "bsLt.go"; rfl)
      wb ba bb (min ba.size bb.size) 0 (by omega)
  · rw [show [CekValue.VCon (.ByteString c2), .VCon (.ByteString c1)] =
        [Const.ByteString c2, .ByteString c1].map CekValue.VCon from rfl,
      show [CekValue.VCon (.ByteString bb), .VCon (.ByteString ba)] =
        [Const.ByteString bb, .ByteString ba].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hokc1', hokc2']), if_pos (by simp [hoka, hokb])]
    delta_suffix "bsLe"
    rw_private_eq_def "bsLe.go"
    have hmin : min c1.size c2.size = 1 + min ba.size bb.size := by omega
    rw [hmin]
    have hnotge : ¬ (0 ≥ 1 + min ba.size bb.size) := by omega
    simp only [hnotge, ↓reduceIte]
    rw [byteArray_append_singleton_get!_zero wb ba, byteArray_append_singleton_get!_zero wb bb]
    have hnotlt : ¬ (wb < wb) := Nat.lt_irrefl _
    simp only [hnotlt, ↓reduceIte, Nat.zero_add]
    congr 3
    exact go_le_cons _ (fun i len x y => by rw_private_eq_def "bsLe.go"; rfl)
      wb ba bb (min ba.size bb.size) 0 (by omega)

theorem eval_cmpByteString_cons_ne (cmp : BuiltinFun)
    (hcmp : cmp = .LessThanByteString ∨ cmp = .LessThanEqualsByteString)
    {w1 w2 : Int} (hw1 : word8Ok w1 = true) (hw2 : word8Ok w2 = true) (hne : w1 ≠ w2)
    (ba bb : ByteArray) (ha : ba.size ≤ 65535) (hb : bb.size ≤ 65535) :
    let c1 := ByteArray.mk #[w1.toNat.toUInt8] ++ ba
    let c2 := ByteArray.mk #[w2.toNat.toUInt8] ++ bb
    evalBuiltin cmp [.VCon (.ByteString c2), .VCon (.ByteString c1)] =
      some (.VCon (.Bool (decide (w1 < w2)))) := by
  obtain ⟨_, _, _, hokc1, hg1⟩ := eval_consByteString (sv := sv) w1 hw1 ba ha
  obtain ⟨_, _, _, hokc2, hg2⟩ := eval_consByteString (sv := sv) w2 hw2 bb hb
  intro c1 c2
  have hokc1' : cByteStringOk sv c1 = true := hokc1
  have hokc2' : cByteStringOk sv c2 = true := hokc2
  have hsz1 : c1.size = 1 + ba.size := by rw [byteArray_size_append]; rfl
  have hsz2 : c2.size = 1 + bb.size := by rw [byteArray_size_append]; rfl
  have hmin : ¬ (0 ≥ min c1.size c2.size) := by omega
  have h1n : (c1.get! 0).toNat = w1.toNat := by rw [hg1, word8_toUInt8_toNat hw1]
  have h2n : (c2.get! 0).toNat = w2.toNat := by rw [hg2, word8_toUInt8_toNat hw2]
  simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hw1 hw2
  rcases hcmp with rfl | rfl
  · rw [show [CekValue.VCon (.ByteString c2), .VCon (.ByteString c1)] =
        [Const.ByteString c2, .ByteString c1].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hokc1', hokc2'])]
    delta_suffix "bsLt"
    rw_private_eq_def "bsLt.go"
    simp only [hmin, ↓reduceIte]
    by_cases hlt : w1 < w2
    · have hult : c1.get! 0 < c2.get! 0 := by
        change (c1.get! 0).toNat < (c2.get! 0).toNat; omega
      simp [hlt, hult]
    · have hugt : c1.get! 0 > c2.get! 0 := by
        change (c2.get! 0).toNat < (c1.get! 0).toNat; omega
      have hnult : ¬ (c1.get! 0 < c2.get! 0) := by
        change ¬ ((c1.get! 0).toNat < (c2.get! 0).toNat); omega
      simp [hlt, hnult, hugt]
  · rw [show [CekValue.VCon (.ByteString c2), .VCon (.ByteString c1)] =
        [Const.ByteString c2, .ByteString c1].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hokc1', hokc2'])]
    delta_suffix "bsLe"
    rw_private_eq_def "bsLe.go"
    simp only [hmin, ↓reduceIte]
    by_cases hlt : w1 < w2
    · have hult : c1.get! 0 < c2.get! 0 := by
        change (c1.get! 0).toNat < (c2.get! 0).toNat; omega
      simp [hlt, hult]
    · have hugt : c1.get! 0 > c2.get! 0 := by
        change (c2.get! 0).toNat < (c1.get! 0).toNat; omega
      have hnult : ¬ (c1.get! 0 < c2.get! 0) := by
        change ¬ ((c1.get! 0).toNat < (c2.get! 0).toNat); omega
      simp [hlt, hnult, hugt]

theorem eval_readBit_complement (bs : ByteArray) (hok : cByteStringOk sv bs = true) (idx : Int) :
    let comp := Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
      (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))
    evalBuiltin .ComplementByteString [.VCon (.ByteString bs)] = some (.VCon (.ByteString comp)) ∧
      ((∃ b : Bool,
          evalBuiltin .ReadBit [.VCon (.Integer idx), .VCon (.ByteString bs)] = some (.VCon (.Bool b)) ∧
          evalBuiltin .ReadBit [.VCon (.Integer idx), .VCon (.ByteString comp)] = some (.VCon (.Bool (!b)))) ∨
       (evalBuiltin .ReadBit [.VCon (.Integer idx), .VCon (.ByteString bs)] = none ∧
        evalBuiltin .ReadBit [.VCon (.Integer idx), .VCon (.ByteString comp)] = none)) := by
  obtain ⟨hcomp, hsz, hokc⟩ := eval_complementBS_step bs hok
  intro comp
  have hokc' : cByteStringOk sv comp = true := hokc
  refine ⟨hcomp, ?_⟩
  have hcompData : comp.data = ((List.range bs.size).map (fun i => bs.get! i ^^^ 0xFF)).toArray :=
    forIn_range_push_data _ _
  by_cases hidx : int64Ok idx = true ∧ 0 ≤ idx ∧ idx.toNat / 8 < bs.size
  · left
    obtain ⟨hi64, hi0, hlt⟩ := hidx
    have hnotge : ¬ (idx.toNat / 8 ≥ bs.size) := by omega
    have hnotgeC : ¬ (idx.toNat / 8 ≥ comp.size) := by rw [hsz]; exact hnotge
    have hbyteIdx : bs.size - 1 - idx.toNat / 8 < bs.size := by omega
    have hcget : comp.get! (comp.size - 1 - idx.toNat / 8) =
        bs.get! (bs.size - 1 - idx.toNat / 8) ^^^ 0xFF := by
      rw [hsz]
      change comp.data[bs.size - 1 - idx.toNat / 8]! = _
      have hl : bs.size - 1 - idx.toNat / 8 < comp.data.size := by
        rw [hcompData, List.size_toArray, List.length_map, List.length_range]; exact hbyteIdx
      rw [getElem!_pos comp.data _ hl]
      simp [hcompData]
    rw [show [CekValue.VCon (.Integer idx), .VCon (.ByteString bs)] =
        [Const.Integer idx, .ByteString bs].map CekValue.VCon from rfl,
      show [CekValue.VCon (.Integer idx), .VCon (.ByteString comp)] =
        [Const.Integer idx, .ByteString comp].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hok, hi64, hi0]), if_pos (by simp [hokc', hi64, hi0])]
    delta_suffix "readBitBS"
    dsimp only
    rw [if_neg hnotge, if_neg hnotgeC, hcget]
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map_some, Option.some.injEq, CekValue.VCon.injEq, Const.Bool.injEq]
    exact uint8_complement_bit_mask _ (Nat.mod_lt _ (by decide))
  · right
    rw [show [CekValue.VCon (.Integer idx), .VCon (.ByteString bs)] =
        [Const.Integer idx, .ByteString bs].map CekValue.VCon from rfl,
      show [CekValue.VCon (.Integer idx), .VCon (.ByteString comp)] =
        [Const.Integer idx, .ByteString comp].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    by_cases hi : int64Ok idx = true ∧ 0 ≤ idx
    · obtain ⟨hi64, hi0⟩ := hi
      have hge : idx.toNat / 8 ≥ bs.size := by
        by_cases hlt' : idx.toNat / 8 < bs.size
        · exact absurd ⟨hi64, hi0, hlt'⟩ hidx
        · omega
      have hgeC : idx.toNat / 8 ≥ comp.size := by rw [hsz]; exact hge
      rw [if_pos (by simp [hok, hi64, hi0]), if_pos (by simp [hokc', hi64, hi0])]
      delta_suffix "readBitBS"
      dsimp only
      rw [if_pos hge, if_pos hgeC]
      exact ⟨rfl, rfl⟩
    · rw [if_neg (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hi ⟨h.1.2, h.2⟩),
          if_neg (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hi ⟨h.1.2, h.2⟩)]
      exact ⟨rfl, rfl⟩

theorem eval_shiftByteString_replicate_zero {n b shift : Int}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hb : word8Ok b = true)
    (hs64 : int64Ok shift = true) (hge : n.toNat * 8 ≤ shift.natAbs) :
    let repB := ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)
    let rep0 := ByteArray.mk (Array.replicate n.toNat 0)
    evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] = some (.VCon (.ByteString repB)) ∧
    evalBuiltin .ShiftByteString [.VCon (.Integer shift), .VCon (.ByteString repB)] = some (.VCon (.ByteString rep0)) ∧
    evalBuiltin .ReplicateByte [.VCon (.Integer 0), .VCon (.Integer n)] = some (.VCon (.ByteString rep0)) := by
  let repB := ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)
  let rep0 := ByteArray.mk (Array.replicate n.toNat 0)
  have hrepB : evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] =
      some (.VCon (.ByteString repB)) := by
    rw [show [CekValue.VCon (.Integer b), .VCon (.Integer n)] =
        [Const.Integer b, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok b) = false := by simp [hb]; omega
    rw [if_neg (by simp [hcond])]; rfl
  have hrep0 : evalBuiltin .ReplicateByte [.VCon (.Integer 0), .VCon (.Integer n)] =
      some (.VCon (.ByteString rep0)) := by
    rw [show [CekValue.VCon (.Integer 0), .VCon (.Integer n)] =
        [Const.Integer 0, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have h0ok : word8Ok 0 = true := by decide
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok 0) = false := by simp [h0ok]; omega
    rw [if_neg (by simp [hcond])]; rfl
  refine ⟨hrepB, ?_, hrep0⟩
  rw [show [CekValue.VCon (.Integer shift), .VCon (.ByteString repB)] =
      [Const.Integer shift, .ByteString repB].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hs64])]
  delta_suffix "shiftBS"
  have hszB : repB.size = n.toNat := by simp [repB, ByteArray.size]
  dsimp only
  by_cases hz : repB.size == 0 || shift == 0
  · rw [if_pos hz]
    have hn0' : n.toNat = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with hsz | hsh
      · omega
      · rw [hsh] at hge; simp at hge; omega
    have heq : repB = rep0 := by simp [repB, rep0, hn0']
    rw [heq]; rfl
  · rw [if_neg hz]
    rw [if_pos (by rw [hszB]; exact hge), hszB]
    rfl

end PrivateUnfold

/-! ## `FactRel` proofs for Rules 1–6 -/

/-- Rule 1: `AndByteString true #"" x ⟶ x` and `AndByteString true x #"" ⟶ x`
    when `boundedByteString 64 Γ x`. -/
theorem andPadStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : andPadStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold andPadStep at h
  split at h
  · rename_i tyb first second
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases h
      rw [isEmptyByteStringLiteral_eq hcond.1]
      intro env t _ hd hfresh _ _ hlow
      simp only [freshIn, Bool.and_eq_true] at hfresh
      have hfs : freshIn env y = true := hfresh.2
      obtain ⟨tf1, t2, htf1, ht2, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨ttrue, t1, httrue, ht1, rfl⟩ := lowerTotalExpr_binary htf1
      rw [lowerTotalExpr_lit] at httrue ht1; cases httrue; cases ht1
      refine ⟨t2, ht2, ?_⟩
      intro ρ π _ _ _ hF
      have hhead : Reaches
          (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .AndByteString)
            (.Constant (.Bool true, tyb)))
            (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) t2))
          (.compute (.funV (.VBuiltin .AndByteString
            [.VCon (.ByteString ByteArray.empty), .VCon (.Bool true)] (.one .argV)) :: π) ρ t2) := by
        refine reaches_trans (reaches_of_steps 5 rfl) ?_
        refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
        exact reaches_of_steps 2 rfl
      refine obsRefines_of_reaches hhead (reaches_refl _) ?_
      refine obsRefines_of_continuation ?_
      intro v2 hv2
      obtain ⟨bs, rfl, hok⟩ := ByteStringCmpAlgebra.boundedByteString_sound PF_hP 64 Γ y
        hcond.2 hF hd hfs ht2 hv2
      exact obsRefines_of_reaches
        (ret_builtin_final rfl rfl (eval_andByteString_true_empty_left bs hok))
        (reaches_refl _) (obsRefines_refl _)
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        cases h
        rw [isEmptyByteStringLiteral_eq hcond.1]
        intro env t _ hd hfresh _ _ hlow
        simp only [freshIn, Bool.and_eq_true] at hfresh
        have hff : freshIn env y = true := hfresh.1.2
        obtain ⟨tf1, t2, htf1, ht2, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨ttrue, t1, httrue, ht1, rfl⟩ := lowerTotalExpr_binary htf1
        rw [lowerTotalExpr_lit] at httrue ht2; cases httrue; cases ht2
        refine ⟨t1, ht1, ?_⟩
        intro ρ π _ _ _ hF
        have hhead : Reaches
            (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .AndByteString)
              (.Constant (.Bool true, tyb))) t1)
              (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
            (.compute (.funV (.VBuiltin .AndByteString [.VCon (.Bool true)]
              (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π)
              ρ t1) := by
          refine reaches_trans (reaches_of_steps 5 rfl) ?_
          refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
          exact reaches_of_steps 2 rfl
        refine obsRefines_of_reaches hhead (reaches_refl _) ?_
        refine obsRefines_of_continuation ?_
        intro v1 hv1
        obtain ⟨bs, rfl, hok⟩ := ByteStringCmpAlgebra.boundedByteString_sound PF_hP 64 Γ y
          hcond.2 hF hd hff ht1 hv1
        have hfin : Reaches
            (.ret (.funV (.VBuiltin .AndByteString [.VCon (.Bool true)] (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π)
              (.VCon (.ByteString bs)))
            (.ret π (.VCon (.ByteString bs))) := by
          refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
          refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
          exact ret_builtin_final rfl rfl (eval_andByteString_true_empty_right bs hok)
        exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)
      · cases h
  · cases h

private theorem sameVarOrByteStringLit_maxSize_halts {Γ : List (VarId × Expr)} {e₁ e₂ : Expr}
    {m : Nat} (hsame : sameVarOrByteStringLit e₁ e₂ = true)
    (hm : maxByteStringSize 64 Γ e₁ = some m)
    {env : List VarId} {ρ : CekEnv} {t₁ t₂ : Term}
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (hf₁ : freshIn env e₁ = true)
    (henv : EnvWellFormed env.length ρ) (_ : env.length ≤ ρ.length)
    (ht₁ : lowerTotalExpr env e₁ = some t₁) (ht₂ : lowerTotalExpr env e₂ = some t₂) :
    ∃ bs, bs.size ≤ m ∧ m ≤ maxBoundByteString ∧
      Halts ρ t₁ (.VCon (.ByteString bs)) ∧ Halts ρ t₂ (.VCon (.ByteString bs)) := by
  have hmBound : m ≤ maxBoundByteString := maxByteStringSize_le_maxBound 64 Γ e₁ hm
  cases e₁ with
  | Var x =>
    cases e₂ with
    | Var y =>
      have hxy : (x == y) = true := hsame
      obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some ht₁
      rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hi] at ht₂; cases ht₂
      obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
        (by have := envLookupT_bound env x i hi; omega)
      have hhalt : Halts ρ (.Var (i + 1)) w := halts_var_of_lookup hw
      obtain ⟨bs, rfl, hsz⟩ := maxByteStringSize_sound PF_hP 64 Γ (.Var x) hm hF hd hf₁ ht₁ hhalt
      exact ⟨bs, hsz, hmBound, hhalt, hhalt⟩
    | _ => simp [sameVarOrByteStringLit] at hsame
  | Lit lit1 =>
    obtain ⟨c1, ty1⟩ := lit1
    cases c1 with
    | ByteString bs1 =>
      cases e₂ with
      | Lit lit2 =>
        obtain ⟨c2, ty2⟩ := lit2
        cases c2 with
        | ByteString bs2 =>
          have heq : bs1 = bs2 :=
            byteArray_beq_eq_true_iff.mp (by simpa [sameVarOrByteStringLit] using hsame)
          subst heq
          rw [lowerTotalExpr_lit] at ht₁; cases ht₁
          rw [lowerTotalExpr_lit] at ht₂; cases ht₂
          have hmEq : bs1.size ≤ m := by
            dsimp only [maxByteStringSize] at hm
            rw [Moist.MIR.Advanced.ByteStringCmpAlgebra.maxByteStringSize.eq_def] at hm
            dsimp only at hm
            split at hm
            · cases hm; exact Nat.le_refl _
            · cases hm
          exact ⟨bs1, hmEq, hmBound, halts_constant_of _ _, halts_constant_of _ _⟩
        | _ => simp [sameVarOrByteStringLit] at hsame
      | _ => simp [sameVarOrByteStringLit] at hsame
    | _ => simp [sameVarOrByteStringLit] at hsame
  | _ => simp [sameVarOrByteStringLit] at hsame

/-- Rule 2a: `EqualsByteString (AppendByteString p a) (AppendByteString p' b) ⟶ EqualsByteString a b`. -/
theorem eqAppendPrefixCancel_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {p p' a b : Expr} {mp ma mb : Nat}
    (hsame : sameVarOrByteStringLit p p' = true)
    (hmp : maxByteStringSize 64 Γ p = some mp)
    (hma : maxByteStringSize 64 Γ a = some ma)
    (hmb : maxByteStringSize 64 Γ b = some mb)
    (hpa : mp + ma ≤ maxBoundByteString) (hpb : mp + mb ≤ maxBoundByteString) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString) (.App (.App (.Builtin .AppendByteString) p) a))
        (.App (.App (.Builtin .AppendByteString) p') b))
      (.App (.App (.Builtin .EqualsByteString) a) b) := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfp : freshIn env p = true := hfresh.1.2.1.2
  have hfa : freshIn env a = true := hfresh.1.2.2
  have hfb : freshIn env b = true := hfresh.2.2
  obtain ⟨tap1, tap2, htap1, htap2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tp, ta, htp, hta, rfl⟩ := lowerTotalExpr_binary htap1
  obtain ⟨tp', tb, htp', htb, rfl⟩ := lowerTotalExpr_binary htap2
  refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta) tb,
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb], ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨bp, hbpSz, _, htpH, htp'H⟩ :=
    sameVarOrByteStringLit_maxSize_halts hsame hmp hF hd hfp henv hlen htp htp'
  have hokp : cByteStringOk sv bp = true :=
    cByteStringOk_of_size_le sv bp (by omega)
  have hL1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Apply (.Apply (.Builtin .AppendByteString) tp) ta))
        (.Apply (.Apply (.Builtin .AppendByteString) tp') tb)))
      (.compute (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString bp)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Apply (.Builtin .AppendByteString) tp') tb) ρ :: π) ρ ta) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
    refine reaches_trans (reaches_of_steps 4 (bin_head .AppendByteString _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack htpH _) ?_
    exact reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)
  have hR1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) ta) tb))
      (.compute (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg tb ρ :: π) ρ ta) :=
    reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)
  refine obsRefines_of_reaches hL1 hR1 ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
  have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
  have hokpa : cByteStringOk sv (bp ++ ba) = true := by
    apply cByteStringOk_of_size_le; rw [byteArray_size_append]; omega
  have happA := eval_appendByteString bp ba hokp hoka
  have hL2 : Reaches
      (.ret (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString bp)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Apply (.Builtin .AppendByteString) tp') tb) ρ :: π)
        (.VCon (.ByteString ba)))
      (.compute (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString bp)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString (bp ++ ba))] (.one .argV)) :: π)
        ρ tb) := by
    refine reaches_trans (ret_builtin_final rfl rfl happA) ?_
    refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsByteString) rfl π ρ _ _)) ?_
    refine reaches_trans (reaches_of_steps 4 (bin_head .AppendByteString _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack htp'H _) ?_
    exact reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)
  have hR2 : Reaches
      (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg tb ρ :: π) (.VCon (.ByteString ba)))
      (.compute (.funV (.VBuiltin .EqualsByteString [.VCon (.ByteString ba)] (.one .argV)) :: π)
        ρ tb) :=
    reaches_of_steps 2 (bin_mid (b := .EqualsByteString) rfl π ρ _ _)
  refine obsRefines_of_reaches hL2 hR2 ?_
  refine obsRefines_of_continuation ?_
  intro vb hvb
  obtain ⟨bb, rfl, hbbSz⟩ := maxByteStringSize_sound PF_hP 64 Γ b hmb hF hd hfb htb hvb
  have hokb : cByteStringOk sv bb = true := cByteStringOk_of_size_le sv bb (by omega)
  have hokpb : cByteStringOk sv (bp ++ bb) = true := by
    apply cByteStringOk_of_size_le; rw [byteArray_size_append]; omega
  have happB := eval_appendByteString bp bb hokp hokb
  have hL3 : Reaches
      (.ret (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString bp)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString (bp ++ ba))] (.one .argV)) :: π)
        (.VCon (.ByteString bb)))
      (.ret π (.VCon (.Bool (ba == bb)))) := by
    refine reaches_trans (ret_builtin_final rfl rfl happB) ?_
    rw [← byteArray_append_cancel_left bp ba bb]
    exact ret_builtin_final rfl rfl (eval_equalsByteString (bp ++ ba) (bp ++ bb) hokpa hokpb)
  have hR3 : Reaches
      (.ret (.funV (.VBuiltin .EqualsByteString [.VCon (.ByteString ba)] (.one .argV)) :: π)
        (.VCon (.ByteString bb)))
      (.ret π (.VCon (.Bool (ba == bb)))) :=
    ret_builtin_final rfl rfl (eval_equalsByteString ba bb hoka hokb)
  exact obsRefines_of_reaches hL3 hR3 (obsRefines_refl _)

/-- Rule 2b: `EqualsByteString (AppendByteString a s) (AppendByteString b s') ⟶ EqualsByteString a b`. -/
theorem eqAppendSuffixCancel_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a b s s' : Expr} {ms ma mb : Nat}
    (hsame : sameVarOrByteStringLit s s' = true)
    (hms : maxByteStringSize 64 Γ s = some ms)
    (hma : maxByteStringSize 64 Γ a = some ma)
    (hmb : maxByteStringSize 64 Γ b = some mb)
    (has : ma + ms ≤ maxBoundByteString) (hbs : mb + ms ≤ maxBoundByteString) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString) (.App (.App (.Builtin .AppendByteString) a) s))
        (.App (.App (.Builtin .AppendByteString) b) s'))
      (.App (.App (.Builtin .EqualsByteString) a) b) := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.1.2.1.2
  have hfs : freshIn env s = true := hfresh.1.2.2
  have hfb : freshIn env b = true := hfresh.2.1.2
  obtain ⟨tap1, tap2, htap1, htap2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, ts, hta, hts, rfl⟩ := lowerTotalExpr_binary htap1
  obtain ⟨tb, ts', htb, hts', rfl⟩ := lowerTotalExpr_binary htap2
  refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta) tb,
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb], ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨bs, hbsSz, _, htsH, hts'H⟩ :=
    sameVarOrByteStringLit_maxSize_halts hsame hms hF hd hfs henv hlen hts hts'
  have hoks : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs (by omega)
  have hL1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Apply (.Apply (.Builtin .AppendByteString) ta) ts))
        (.Apply (.Apply (.Builtin .AppendByteString) tb) ts')))
      (.compute (.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))) ::
        .arg ts ρ ::
        .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Apply (.Builtin .AppendByteString) tb) ts') ρ :: π) ρ ta) :=
    reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _))
      (reaches_of_steps 4 (bin_head .AppendByteString _ ρ _ _))
  have hR1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) ta) tb))
      (.compute (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg tb ρ :: π) ρ ta) :=
    reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)
  refine obsRefines_of_reaches hL1 hR1 ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
  have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
  have hokas : cByteStringOk sv (ba ++ bs) = true := by
    apply cByteStringOk_of_size_le; rw [byteArray_size_append]; omega
  have happA := eval_appendByteString ba bs hoka hoks
  have hL2 : Reaches
      (.ret (.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))) ::
        .arg ts ρ ::
        .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Apply (.Builtin .AppendByteString) tb) ts') ρ :: π)
        (.VCon (.ByteString ba)))
      (.compute (.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))) ::
        .arg ts' ρ ::
        .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString (ba ++ bs))] (.one .argV)) :: π)
        ρ tb) := by
    refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack htsH _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl happA) ?_
    refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsByteString) rfl π ρ _ _)) ?_
    exact reaches_of_steps 4 (bin_head .AppendByteString _ ρ _ _)
  have hR2 : Reaches
      (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg tb ρ :: π) (.VCon (.ByteString ba)))
      (.compute (.funV (.VBuiltin .EqualsByteString [.VCon (.ByteString ba)] (.one .argV)) :: π)
        ρ tb) :=
    reaches_of_steps 2 (bin_mid (b := .EqualsByteString) rfl π ρ _ _)
  refine obsRefines_of_reaches hL2 hR2 ?_
  refine obsRefines_of_continuation ?_
  intro vb hvb
  obtain ⟨bb, rfl, hbbSz⟩ := maxByteStringSize_sound PF_hP 64 Γ b hmb hF hd hfb htb hvb
  have hokb : cByteStringOk sv bb = true := cByteStringOk_of_size_le sv bb (by omega)
  have hokbs : cByteStringOk sv (bb ++ bs) = true := by
    apply cByteStringOk_of_size_le; rw [byteArray_size_append]; omega
  have happB := eval_appendByteString bb bs hokb hoks
  have hL3 : Reaches
      (.ret (.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))) ::
        .arg ts' ρ ::
        .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString (ba ++ bs))] (.one .argV)) :: π)
        (.VCon (.ByteString bb)))
      (.ret π (.VCon (.Bool (ba == bb)))) := by
    refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack hts'H _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl happB) ?_
    rw [← byteArray_append_cancel_right ba bb bs]
    exact ret_builtin_final rfl rfl (eval_equalsByteString (ba ++ bs) (bb ++ bs) hokas hokbs)
  have hR3 : Reaches
      (.ret (.funV (.VBuiltin .EqualsByteString [.VCon (.ByteString ba)] (.one .argV)) :: π)
        (.VCon (.ByteString bb)))
      (.ret π (.VCon (.Bool (ba == bb)))) :=
    ret_builtin_final rfl rfl (eval_equalsByteString ba bb hoka hokb)
  exact obsRefines_of_reaches hL3 hR3 (obsRefines_refl _)

theorem eqAppendCancelStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : eqAppendCancelStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold eqAppendCancelStep at h
  split at h
  · rename_i l1 r1 l2 r2
    by_cases hp : sameVarOrByteStringLit l1 l2 = true
    · rw [if_pos hp] at h
      cases hmp : maxByteStringSize 64 Γ l1 with
      | none => rw [hmp] at h; cases h
      | some mp =>
        cases hma : maxByteStringSize 64 Γ r1 with
        | none => rw [hmp, hma] at h; cases h
        | some ma =>
          cases hmb : maxByteStringSize 64 Γ r2 with
          | none => rw [hmp, hma, hmb] at h; cases h
          | some mb =>
            rw [hmp, hma, hmb] at h; dsimp only at h
            by_cases hcond : (decide (mp + ma ≤ maxBoundByteString) &&
                decide (mp + mb ≤ maxBoundByteString)) = true
            · rw [if_pos hcond] at h; cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact eqAppendPrefixCancel_factRel hp hmp hma hmb hcond.1 hcond.2
            · rw [if_neg hcond] at h; cases h
    · have hpf : sameVarOrByteStringLit l1 l2 = false := by
        cases hb : sameVarOrByteStringLit l1 l2 <;> simp_all
      rw [if_neg (by simp [hpf])] at h
      by_cases hs : sameVarOrByteStringLit r1 r2 = true
      · rw [if_pos hs] at h
        cases hms : maxByteStringSize 64 Γ r1 with
        | none => rw [hms] at h; cases h
        | some ms =>
          cases hma : maxByteStringSize 64 Γ l1 with
          | none => rw [hms, hma] at h; cases h
          | some ma =>
            cases hmb : maxByteStringSize 64 Γ l2 with
            | none => rw [hms, hma, hmb] at h; cases h
            | some mb =>
              rw [hms, hma, hmb] at h; dsimp only at h
              by_cases hcond : (decide (ma + ms ≤ maxBoundByteString) &&
                  decide (mb + ms ≤ maxBoundByteString)) = true
              · rw [if_pos hcond] at h; cases h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                exact eqAppendSuffixCancel_factRel hs hms hma hmb hcond.1 hcond.2
              · rw [if_neg hcond] at h; cases h
      · rw [if_neg hs] at h; cases h
  · cases h

/-- Helper for Rule 3: `AppendByteString` literal prefix/suffix evaluation on a halted `ba`. -/
private theorem eval_appendLit_cmp (isPrefix : Bool) (b1 b2 ba : ByteArray)
    (hb1a : b1.size + ba.size ≤ maxBoundByteString) (hb2 : b2.size ≤ maxBoundByteString) :
    let appVal := if isPrefix then b1 ++ ba else ba ++ b1
    cByteStringOk sv appVal = true ∧ cByteStringOk sv b2 = true ∧
    (b1.size ≤ b2.size →
      (if isPrefix then b2.extract 0 b1.size == b1
       else b2.extract (b2.size - b1.size) b2.size == b1) = true →
      let rem := if isPrefix then b2.extract b1.size b2.size else b2.extract 0 (b2.size - b1.size)
      cByteStringOk sv ba = true ∧ cByteStringOk sv rem = true ∧
      (appVal == b2) = (ba == rem) ∧ (b2 == appVal) = (ba == rem)) ∧
    ((!(b1.size ≤ b2.size) = true ∨
      (if isPrefix then b2.extract 0 b1.size == b1
       else b2.extract (b2.size - b1.size) b2.size == b1) = false) →
      (appVal == b2) = false ∧ (b2 == appVal) = false) := by
  intro appVal
  have hokApp : cByteStringOk sv appVal = true := by
    apply cByteStringOk_of_size_le
    cases isPrefix
    · simp only [Bool.false_eq_true, ↓reduceIte, appVal, byteArray_size_append]; omega
    · simp only [↓reduceIte, appVal, byteArray_size_append]; omega
  have hokb2 : cByteStringOk sv b2 = true := cByteStringOk_of_size_le sv b2 hb2
  refine ⟨hokApp, hokb2, ?_, ?_⟩
  · intro hle hmatch
    have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
    let rem := if isPrefix then b2.extract b1.size b2.size else b2.extract 0 (b2.size - b1.size)
    have hokrem : cByteStringOk sv rem = true := by
      apply cByteStringOk_of_size_le
      cases isPrefix
      · simp only [Bool.false_eq_true, ↓reduceIte, rem]
        have := byteArray_extract_size_le b2 0 (b2.size - b1.size); omega
      · simp only [↓reduceIte, rem]
        have := byteArray_extract_size_le b2 b1.size b2.size; omega
    have hsplit : b2 = if isPrefix then b1 ++ rem else rem ++ b1 := by
      cases isPrefix
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmatch ⊢
        have heq := byteArray_beq_eq_true_iff.mp hmatch
        have hs := byteArray_extract_split b2 (k := b2.size - b1.size) (by omega)
        dsimp only [rem]; rw [heq] at hs; exact hs.symm
      · simp only [↓reduceIte] at hmatch ⊢
        have heq := byteArray_beq_eq_true_iff.mp hmatch
        have hs := byteArray_extract_split b2 (k := b1.size) hle
        dsimp only [rem]; rw [heq] at hs; exact hs.symm
    have hcmp1 : (appVal == b2) = (ba == rem) := by
      cases isPrefix
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
        exact (congrArg (fun z => (appVal == z)) hsplit).trans
          (by dsimp only [appVal, rem]; exact byteArray_append_cancel_right ba _ b1)
      · simp only [↓reduceIte] at hsplit ⊢
        exact (congrArg (fun z => (appVal == z)) hsplit).trans
          (by dsimp only [appVal, rem]; exact byteArray_append_cancel_left b1 ba _)
    have hcmp2 : (b2 == appVal) = (ba == rem) := by
      rw [← hcmp1, byteArray_beq_iff, byteArray_beq_iff]
      simp [eq_comm]
    exact ⟨hoka, hokrem, hcmp1, hcmp2⟩
  · intro hmismatch
    have hne : appVal ≠ b2 := by
      intro heq
      have hsz : appVal.size = b2.size := congrArg ByteArray.size heq
      have hszApp : appVal.size = b1.size + ba.size := by
        cases isPrefix
        · simp only [Bool.false_eq_true, ↓reduceIte, appVal, byteArray_size_append]; omega
        · simp only [↓reduceIte, appVal, byteArray_size_append]
      have hle : b1.size ≤ b2.size := by omega
      rcases hmismatch with hnotle | hfalse
      · simp [hle] at hnotle
      · cases isPrefix
        · simp only [Bool.false_eq_true, ↓reduceIte] at hfalse
          dsimp only [appVal] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
          have hex := byteArray_append_extract_suffix ba b1
          rw [heq] at hex
          have hsub : ba.size = b2.size - b1.size := by omega
          have hlen : ba.size + b1.size = b2.size := by omega
          rw [hlen] at hex
          rw [hsub] at hex
          have htrue : (b2.extract (b2.size - b1.size) b2.size == b1) = true :=
            byteArray_beq_eq_true_iff.mpr hex
          rw [htrue] at hfalse; cases hfalse
        · simp only [↓reduceIte] at hfalse
          dsimp only [appVal] at heq; simp only [↓reduceIte] at heq
          have hex := byteArray_append_extract_prefix b1 ba
          rw [heq] at hex
          have htrue : (b2.extract 0 b1.size == b1) = true := byteArray_beq_eq_true_iff.mpr hex
          rw [htrue] at hfalse; cases hfalse
    have hf1 : (appVal == b2) = false := by
      cases hb : (appVal == b2)
      · rfl
      · exact absurd (byteArray_beq_eq_true_iff.mp hb) hne
    have hf2 : (b2 == appVal) = false := by
      cases hb : (b2 == appVal)
      · rfl
      · exact absurd (byteArray_beq_eq_true_iff.mp hb).symm hne
    exact ⟨hf1, hf2⟩

theorem matchAppendLit_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {isPrefix : Bool} {b1 b2 : ByteArray} {ty1 ty2 : BuiltinType} {a y : Expr}
    (hm : matchAppendLit Γ isPrefix b1 b2 a = some y) :
    let appExpr :=
      if isPrefix then
        Expr.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b1, ty1))) a
      else
        Expr.App (.App (.Builtin .AppendByteString) a) (.Lit (.ByteString b1, ty1))
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString) appExpr) (.Lit (.ByteString b2, ty2))) y := by
  intro appExpr env t _ hd hfresh _ _ hlow
  have hfa : freshIn env a = true := by
    cases isPrefix
    · simp only [appExpr, Bool.false_eq_true, ↓reduceIte, freshIn, Bool.and_eq_true] at hfresh
      exact hfresh.1.2.1.2
    · simp only [appExpr, ↓reduceIte, freshIn, Bool.and_eq_true] at hfresh
      exact hfresh.1.2.2
  obtain ⟨tapp, tb2, htapp, htb2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htb2; cases htb2
  have htapp_eq : ∃ ta, lowerTotalExpr env a = some ta ∧
      tapp = (if isPrefix then
          Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
        else
          Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1))) := by
    cases isPrefix
    · simp only [appExpr, Bool.false_eq_true, ↓reduceIte] at htapp
      obtain ⟨ta, tb1, hta, htb1, rfl⟩ := lowerTotalExpr_binary htapp
      rw [lowerTotalExpr_lit] at htb1; cases htb1
      exact ⟨ta, hta, rfl⟩
    · simp only [appExpr, ↓reduceIte] at htapp
      obtain ⟨tb1, ta, htb1, hta, rfl⟩ := lowerTotalExpr_binary htapp
      rw [lowerTotalExpr_lit] at htb1; cases htb1
      exact ⟨ta, hta, rfl⟩
  obtain ⟨ta, hta, rfl⟩ := htapp_eq
  unfold matchAppendLit at hm
  split at hm
  · rename_i hb2
    cases hma : maxByteStringSize 64 Γ a with
    | none => rw [hma] at hm; cases hm
    | some ma =>
      rw [hma] at hm; dsimp only at hm
      split at hm
      · rename_i hb1ma
        have hokb1 : cByteStringOk sv b1 = true := cByteStringOk_of_size_le sv b1 (by omega)
        have hprefixL : ∀ (π : Stack) (ρ : CekEnv),
            Reaches
              (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
                (if isPrefix = true then
                  Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
                else
                  Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1))))
                (.Constant (.ByteString b2, ty2))))
              (.compute (
                (if isPrefix = true then
                  [.funV (.VBuiltin .AppendByteString [.VCon (.ByteString b1)] (.one .argV))]
                else
                  [.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))),
                   .arg (.Constant (.ByteString b1, ty1)) ρ]) ++
                .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
                .arg (.Constant (.ByteString b2, ty2)) ρ :: π) ρ ta) := by
          intro π ρ
          cases isPrefix
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
            exact reaches_of_steps 4 (bin_head .AppendByteString _ ρ _ _)
          · simp only [↓reduceIte]
            refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
            exact bin_left_lit_reaches (b := .AppendByteString) rfl _ ρ _ _ ta
        split at hm
        · rename_i hle
          by_cases hmatch : (if isPrefix = true then b2.extract 0 b1.size == b1
              else b2.extract (b2.size - b1.size) b2.size == b1) = true
          · have hy : y = .App (.App (.Builtin .EqualsByteString) a)
                (.Lit (.ByteString (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)), .AtomicType .TypeByteString)) := by
              cases isPrefix <;> simp_all
            subst hy
            refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta)
                (.Constant (.ByteString (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)), .AtomicType .TypeByteString)),
              by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
            intro ρ π _ _ _ hF
            refine obsRefines_of_reaches (hprefixL π ρ)
              (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
            refine obsRefines_of_continuation ?_
            intro va hva
            obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
            have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
            obtain ⟨hokApp, hokb2, hresMatch, _⟩ :=
              eval_appendLit_cmp isPrefix b1 b2 ba (by omega) hb2
            obtain ⟨_, hokrem, hcmp, _⟩ := hresMatch hle hmatch
            have happ : evalBuiltin .AppendByteString
                (if isPrefix = true then [.VCon (.ByteString ba), .VCon (.ByteString b1)]
                 else [.VCon (.ByteString b1), .VCon (.ByteString ba)]) =
                some (.VCon (.ByteString (if isPrefix then b1 ++ ba else ba ++ b1))) := by
              cases isPrefix
              · exact eval_appendByteString ba b1 hoka hokb1
              · exact eval_appendByteString b1 ba hokb1 hoka
            have hfinL : Reaches
                (.ret ((if isPrefix = true then
                  [.funV (.VBuiltin .AppendByteString [.VCon (.ByteString b1)] (.one .argV))]
                else
                  [.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))),
                   .arg (.Constant (.ByteString b1, ty1)) ρ]) ++
                  .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
                  .arg (.Constant (.ByteString b2, ty2)) ρ :: π) (.VCon (.ByteString ba)))
                (.ret π (.VCon (.Bool (ba == (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)))))) := by
              cases isPrefix
              · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at happ hcmp ⊢
                refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
                refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hcmp]
                exact bin_right_lit_finish (b := .EqualsByteString) rfl
                  (eval_equalsByteString _ b2 hokApp hokb2)
              · simp only [↓reduceIte, List.cons_append, List.nil_append] at happ hcmp ⊢
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hcmp]
                exact bin_right_lit_finish (b := .EqualsByteString) rfl
                  (eval_equalsByteString _ b2 hokApp hokb2)
            have hfinR : Reaches
                (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
                  .arg (.Constant (.ByteString (if isPrefix then b2.extract b1.size b2.size
                    else b2.extract 0 (b2.size - b1.size)), .AtomicType .TypeByteString)) ρ :: π)
                  (.VCon (.ByteString ba)))
                (.ret π (.VCon (.Bool (ba == (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)))))) :=
              bin_right_lit_finish (b := .EqualsByteString) rfl (eval_equalsByteString ba _ hoka hokrem)
            exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
          · have hfalse : (if isPrefix = true then b2.extract 0 b1.size == b1
                else b2.extract (b2.size - b1.size) b2.size == b1) = false := by
              cases hb : (if isPrefix = true then b2.extract 0 b1.size == b1
                  else b2.extract (b2.size - b1.size) b2.size == b1) <;> simp_all
            have htot_y : totalWithFacts 64 Γ a = true ∧ y = .Lit (.Bool false, .AtomicType .TypeBool) := by
              cases isPrefix <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfalse hm
              · rw [hfalse] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
                by_cases hc : (totalWithFacts 64 Γ a && semanticTraceFree a) = true
                · rw [if_pos hc] at hm; cases hm
                  simp only [Bool.and_eq_true] at hc; exact ⟨hc.1, rfl⟩
                · rw [if_neg hc] at hm; cases hm
              · rw [hfalse] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
                by_cases hc : (totalWithFacts 64 Γ a && semanticTraceFree a) = true
                · rw [if_pos hc] at hm; cases hm
                  simp only [Bool.and_eq_true] at hc; exact ⟨hc.1, rfl⟩
                · rw [if_neg hc] at hm; cases hm
            obtain ⟨htot, rfl⟩ := htot_y
            refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
            intro ρ π henv _ _ hF
            obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
              (wellSized_of_wellFormed henv) hta
            obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
            have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
            obtain ⟨hokApp, hokb2, _, hresMis⟩ :=
              eval_appendLit_cmp isPrefix b1 b2 ba (by omega) hb2
            obtain ⟨hmis1, _⟩ := hresMis (.inr hfalse)
            have happ : evalBuiltin .AppendByteString
                (if isPrefix = true then [.VCon (.ByteString ba), .VCon (.ByteString b1)]
                 else [.VCon (.ByteString b1), .VCon (.ByteString ba)]) =
                some (.VCon (.ByteString (if isPrefix then b1 ++ ba else ba ++ b1))) := by
              cases isPrefix
              · exact eval_appendByteString ba b1 hoka hokb1
              · exact eval_appendByteString b1 ba hokb1 hoka
            have hsrc : Reaches
                (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
                  (if isPrefix = true then
                    Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
                  else
                    Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1))))
                  (.Constant (.ByteString b2, ty2))))
                (.ret π (.VCon (.Bool false))) := by
              refine reaches_trans (hprefixL π ρ) ?_
              refine reaches_trans (halts_on_stack hva _) ?_
              cases isPrefix
              · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at happ hmis1 ⊢
                refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
                refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis1]
                exact bin_right_lit_finish (b := .EqualsByteString) rfl
                  (eval_equalsByteString _ b2 hokApp hokb2)
              · simp only [↓reduceIte, List.cons_append, List.nil_append] at happ hmis1 ⊢
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis1]
                exact bin_right_lit_finish (b := .EqualsByteString) rfl
                  (eval_equalsByteString _ b2 hokApp hokb2)
            exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
        · rename_i hnotle
          by_cases hc : (totalWithFacts 64 Γ a && semanticTraceFree a) = true
          · rw [if_pos hc] at hm; cases hm
            simp only [Bool.and_eq_true] at hc
            refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
            intro ρ π henv _ _ hF
            obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hc.1 hF hd hfa
              (wellSized_of_wellFormed henv) hta
            obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
            have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
            obtain ⟨hokApp, hokb2, _, hresMis⟩ :=
              eval_appendLit_cmp isPrefix b1 b2 ba (by omega) hb2
            obtain ⟨hmis1, _⟩ := hresMis (.inl (by simpa using hnotle))
            have happ : evalBuiltin .AppendByteString
                (if isPrefix = true then [.VCon (.ByteString ba), .VCon (.ByteString b1)]
                 else [.VCon (.ByteString b1), .VCon (.ByteString ba)]) =
                some (.VCon (.ByteString (if isPrefix then b1 ++ ba else ba ++ b1))) := by
              cases isPrefix
              · exact eval_appendByteString ba b1 hoka hokb1
              · exact eval_appendByteString b1 ba hokb1 hoka
            have hsrc : Reaches
                (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
                  (if isPrefix = true then
                    Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
                  else
                    Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1))))
                  (.Constant (.ByteString b2, ty2))))
                (.ret π (.VCon (.Bool false))) := by
              refine reaches_trans (hprefixL π ρ) ?_
              refine reaches_trans (halts_on_stack hva _) ?_
              cases isPrefix
              · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at happ hmis1 ⊢
                refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
                refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis1]
                exact bin_right_lit_finish (b := .EqualsByteString) rfl
                  (eval_equalsByteString _ b2 hokApp hokb2)
              · simp only [↓reduceIte, List.cons_append, List.nil_append] at happ hmis1 ⊢
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis1]
                exact bin_right_lit_finish (b := .EqualsByteString) rfl
                  (eval_equalsByteString _ b2 hokApp hokb2)
            exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
          · rw [if_neg hc] at hm; cases hm
      · cases hm
  · cases hm

theorem matchAppendLit_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {isPrefix : Bool} {b1 b2 : ByteArray} {ty1 ty2 : BuiltinType} {a y : Expr}
    (hm : matchAppendLit Γ isPrefix b1 b2 a = some y) :
    let appExpr :=
      if isPrefix then
        Expr.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b1, ty1))) a
      else
        Expr.App (.App (.Builtin .AppendByteString) a) (.Lit (.ByteString b1, ty1))
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString) (.Lit (.ByteString b2, ty2))) appExpr) y := by
  intro appExpr env t _ hd hfresh _ _ hlow
  have hfa : freshIn env a = true := by
    cases isPrefix
    · simp only [appExpr, Bool.false_eq_true, ↓reduceIte, freshIn, Bool.and_eq_true] at hfresh
      exact hfresh.2.1.2
    · simp only [appExpr, ↓reduceIte, freshIn, Bool.and_eq_true] at hfresh
      exact hfresh.2.2
  obtain ⟨tb2, tapp, htb2, htapp, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htb2; cases htb2
  have htapp_eq : ∃ ta, lowerTotalExpr env a = some ta ∧
      tapp = (if isPrefix then
          Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
        else
          Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1))) := by
    cases isPrefix
    · simp only [appExpr, Bool.false_eq_true, ↓reduceIte] at htapp
      obtain ⟨ta, tb1, hta, htb1, rfl⟩ := lowerTotalExpr_binary htapp
      rw [lowerTotalExpr_lit] at htb1; cases htb1
      exact ⟨ta, hta, rfl⟩
    · simp only [appExpr, ↓reduceIte] at htapp
      obtain ⟨tb1, ta, htb1, hta, rfl⟩ := lowerTotalExpr_binary htapp
      rw [lowerTotalExpr_lit] at htb1; cases htb1
      exact ⟨ta, hta, rfl⟩
  obtain ⟨ta, hta, rfl⟩ := htapp_eq
  unfold matchAppendLit at hm
  split at hm
  · rename_i hb2
    cases hma : maxByteStringSize 64 Γ a with
    | none => rw [hma] at hm; cases hm
    | some ma =>
      rw [hma] at hm; dsimp only at hm
      split at hm
      · rename_i hb1ma
        have hokb1 : cByteStringOk sv b1 = true := cByteStringOk_of_size_le sv b1 (by omega)
        have hprefixL : ∀ (π : Stack) (ρ : CekEnv),
            Reaches
              (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
                (.Constant (.ByteString b2, ty2)))
                (if isPrefix = true then
                  Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
                else
                  Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1)))))
              (.compute (
                (if isPrefix = true then
                  [.funV (.VBuiltin .AppendByteString [.VCon (.ByteString b1)] (.one .argV))]
                else
                  [.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))),
                   .arg (.Constant (.ByteString b1, ty1)) ρ]) ++
                .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString b2)] (.one .argV)) :: π) ρ ta) := by
          intro π ρ
          refine reaches_trans (bin_left_lit_reaches (b := .EqualsByteString) rfl π ρ _ _ _) ?_
          cases isPrefix
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact reaches_of_steps 4 (bin_head .AppendByteString _ ρ _ _)
          · simp only [↓reduceIte]
            exact bin_left_lit_reaches (b := .AppendByteString) rfl _ ρ _ _ ta
        split at hm
        · rename_i hle
          by_cases hmatch : (if isPrefix = true then b2.extract 0 b1.size == b1
              else b2.extract (b2.size - b1.size) b2.size == b1) = true
          · have hy : y = .App (.App (.Builtin .EqualsByteString) a)
                (.Lit (.ByteString (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)), .AtomicType .TypeByteString)) := by
              cases isPrefix <;> simp_all
            subst hy
            refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta)
                (.Constant (.ByteString (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)), .AtomicType .TypeByteString)),
              by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
            intro ρ π _ _ _ hF
            refine obsRefines_of_reaches (hprefixL π ρ)
              (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
            refine obsRefines_of_continuation ?_
            intro va hva
            obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
            have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
            obtain ⟨hokApp, hokb2, hresMatch, _⟩ :=
              eval_appendLit_cmp isPrefix b1 b2 ba (by omega) hb2
            obtain ⟨_, hokrem, _, hcmp⟩ := hresMatch hle hmatch
            have happ : evalBuiltin .AppendByteString
                (if isPrefix = true then [.VCon (.ByteString ba), .VCon (.ByteString b1)]
                 else [.VCon (.ByteString b1), .VCon (.ByteString ba)]) =
                some (.VCon (.ByteString (if isPrefix then b1 ++ ba else ba ++ b1))) := by
              cases isPrefix
              · exact eval_appendByteString ba b1 hoka hokb1
              · exact eval_appendByteString b1 ba hokb1 hoka
            have hfinL : Reaches
                (.ret ((if isPrefix = true then
                  [.funV (.VBuiltin .AppendByteString [.VCon (.ByteString b1)] (.one .argV))]
                else
                  [.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))),
                   .arg (.Constant (.ByteString b1, ty1)) ρ]) ++
                  .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString b2)] (.one .argV)) :: π)
                  (.VCon (.ByteString ba)))
                (.ret π (.VCon (.Bool (ba == (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)))))) := by
              cases isPrefix
              · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at happ hcmp ⊢
                refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
                refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hcmp]
                exact ret_builtin_final rfl rfl (eval_equalsByteString b2 _ hokb2 hokApp)
              · simp only [↓reduceIte, List.cons_append, List.nil_append] at happ hcmp ⊢
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hcmp]
                exact ret_builtin_final rfl rfl (eval_equalsByteString b2 _ hokb2 hokApp)
            have hfinR : Reaches
                (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
                  .arg (.Constant (.ByteString (if isPrefix then b2.extract b1.size b2.size
                    else b2.extract 0 (b2.size - b1.size)), .AtomicType .TypeByteString)) ρ :: π)
                  (.VCon (.ByteString ba)))
                (.ret π (.VCon (.Bool (ba == (if isPrefix then b2.extract b1.size b2.size
                  else b2.extract 0 (b2.size - b1.size)))))) :=
              bin_right_lit_finish (b := .EqualsByteString) rfl (eval_equalsByteString ba _ hoka hokrem)
            exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
          · have hfalse : (if isPrefix = true then b2.extract 0 b1.size == b1
                else b2.extract (b2.size - b1.size) b2.size == b1) = false := by
              cases hb : (if isPrefix = true then b2.extract 0 b1.size == b1
                  else b2.extract (b2.size - b1.size) b2.size == b1) <;> simp_all
            have htot_y : totalWithFacts 64 Γ a = true ∧ y = .Lit (.Bool false, .AtomicType .TypeBool) := by
              cases isPrefix <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfalse hm
              · rw [hfalse] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
                by_cases hc : (totalWithFacts 64 Γ a && semanticTraceFree a) = true
                · rw [if_pos hc] at hm; cases hm
                  simp only [Bool.and_eq_true] at hc; exact ⟨hc.1, rfl⟩
                · rw [if_neg hc] at hm; cases hm
              · rw [hfalse] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
                by_cases hc : (totalWithFacts 64 Γ a && semanticTraceFree a) = true
                · rw [if_pos hc] at hm; cases hm
                  simp only [Bool.and_eq_true] at hc; exact ⟨hc.1, rfl⟩
                · rw [if_neg hc] at hm; cases hm
            obtain ⟨htot, rfl⟩ := htot_y
            refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
            intro ρ π henv _ _ hF
            obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
              (wellSized_of_wellFormed henv) hta
            obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
            have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
            obtain ⟨hokApp, hokb2, _, hresMis⟩ :=
              eval_appendLit_cmp isPrefix b1 b2 ba (by omega) hb2
            obtain ⟨_, hmis2⟩ := hresMis (.inr hfalse)
            have happ : evalBuiltin .AppendByteString
                (if isPrefix = true then [.VCon (.ByteString ba), .VCon (.ByteString b1)]
                 else [.VCon (.ByteString b1), .VCon (.ByteString ba)]) =
                some (.VCon (.ByteString (if isPrefix then b1 ++ ba else ba ++ b1))) := by
              cases isPrefix
              · exact eval_appendByteString ba b1 hoka hokb1
              · exact eval_appendByteString b1 ba hokb1 hoka
            have hsrc : Reaches
                (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
                  (.Constant (.ByteString b2, ty2)))
                  (if isPrefix = true then
                    Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
                  else
                    Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1)))))
                (.ret π (.VCon (.Bool false))) := by
              refine reaches_trans (hprefixL π ρ) ?_
              refine reaches_trans (halts_on_stack hva _) ?_
              cases isPrefix
              · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at happ hmis2 ⊢
                refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
                refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis2]
                exact ret_builtin_final rfl rfl (eval_equalsByteString b2 _ hokb2 hokApp)
              · simp only [↓reduceIte, List.cons_append, List.nil_append] at happ hmis2 ⊢
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis2]
                exact ret_builtin_final rfl rfl (eval_equalsByteString b2 _ hokb2 hokApp)
            exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
        · rename_i hnotle
          by_cases hc : (totalWithFacts 64 Γ a && semanticTraceFree a) = true
          · rw [if_pos hc] at hm; cases hm
            simp only [Bool.and_eq_true] at hc
            refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
            intro ρ π henv _ _ hF
            obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hc.1 hF hd hfa
              (wellSized_of_wellFormed henv) hta
            obtain ⟨ba, rfl, hbaSz⟩ := maxByteStringSize_sound PF_hP 64 Γ a hma hF hd hfa hta hva
            have hoka : cByteStringOk sv ba = true := cByteStringOk_of_size_le sv ba (by omega)
            obtain ⟨hokApp, hokb2, _, hresMis⟩ :=
              eval_appendLit_cmp isPrefix b1 b2 ba (by omega) hb2
            obtain ⟨_, hmis2⟩ := hresMis (.inl (by simpa using hnotle))
            have happ : evalBuiltin .AppendByteString
                (if isPrefix = true then [.VCon (.ByteString ba), .VCon (.ByteString b1)]
                 else [.VCon (.ByteString b1), .VCon (.ByteString ba)]) =
                some (.VCon (.ByteString (if isPrefix then b1 ++ ba else ba ++ b1))) := by
              cases isPrefix
              · exact eval_appendByteString ba b1 hoka hokb1
              · exact eval_appendByteString b1 ba hokb1 hoka
            have hsrc : Reaches
                (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
                  (.Constant (.ByteString b2, ty2)))
                  (if isPrefix = true then
                    Term.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b1, ty1))) ta
                  else
                    Term.Apply (.Apply (.Builtin .AppendByteString) ta) (.Constant (.ByteString b1, ty1)))))
                (.ret π (.VCon (.Bool false))) := by
              refine reaches_trans (hprefixL π ρ) ?_
              refine reaches_trans (halts_on_stack hva _) ?_
              cases isPrefix
              · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at happ hmis2 ⊢
                refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl _ ρ _ _)) ?_
                refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis2]
                exact ret_builtin_final rfl rfl (eval_equalsByteString b2 _ hokb2 hokApp)
              · simp only [↓reduceIte, List.cons_append, List.nil_append] at happ hmis2 ⊢
                refine reaches_trans (ret_builtin_final rfl rfl happ) ?_
                rw [← hmis2]
                exact ret_builtin_final rfl rfl (eval_equalsByteString b2 _ hokb2 hokApp)
            exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
          · rw [if_neg hc] at hm; cases hm
      · cases hm
  · cases hm

theorem eqAppendLitStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : eqAppendLitStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold eqAppendLitStep at h
  split at h
  · rename_i lhs rhs
    split at h
    · rename_i b2 ty2
      cases hparts : asAppendLitParts lhs with
      | none => rw [hparts] at h; cases h
      | some triple =>
        obtain ⟨isP, b1, a⟩ := triple
        rw [hparts] at h
        unfold asAppendLitParts at hparts
        split at hparts
        · cases hparts; exact matchAppendLit_left_factRel (isPrefix := true) h
        · cases hparts; exact matchAppendLit_left_factRel (isPrefix := false) h
        · cases hparts
    · rename_i b2 ty2
      cases hparts : asAppendLitParts rhs with
      | none => rw [hparts] at h; cases h
      | some triple =>
        obtain ⟨isP, b1, a⟩ := triple
        rw [hparts] at h
        unfold asAppendLitParts at hparts
        split at hparts
        · cases hparts; exact matchAppendLit_right_factRel (isPrefix := true) h
        · cases hparts; exact matchAppendLit_right_factRel (isPrefix := false) h
        · cases hparts
    · cases h
  · cases h

/-- Rule 4a: `cmp (ConsByteString w1 a) (ConsByteString w2 b)`. -/
theorem consConsCmpStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : consConsCmpStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold consConsCmpStep at h
  split at h
  · rename_i cmp w1 ty1 a w2 ty2 b
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨hcmp, hw1⟩, hw2⟩, ha⟩, hb⟩ := hcond
      have hcmpExp : expectedArgs cmp = .more .argV (.one .argV) := by
        cases cmp <;> simp [isByteCmpBuiltin] at hcmp <;> rfl
      split at h
      · rename_i hweq
        have hwEq : w1 = w2 := by simpa using hweq
        subst hwEq
        cases h
        intro env t _ hd hfresh _ _ hlow
        simp only [freshIn, Bool.and_eq_true] at hfresh
        have hfa : freshIn env a = true := hfresh.1.2.2
        have hfb : freshIn env b = true := hfresh.2.2
        obtain ⟨tc1, tc2, htc1, htc2, rfl⟩ := lowerTotalExpr_binary hlow
        obtain ⟨tw1, ta, htw1, hta, rfl⟩ := lowerTotalExpr_binary htc1
        obtain ⟨tw2, tb, htw2, htb, rfl⟩ := lowerTotalExpr_binary htc2
        rw [lowerTotalExpr_lit] at htw1 htw2; cases htw1; cases htw2
        refine ⟨.Apply (.Apply (.Builtin cmp) ta) tb,
          by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb], ?_⟩
        intro ρ π _ _ _ hF
        have hL1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Builtin cmp)
              (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w1, ty1))) ta))
              (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w1, ty2))) tb)))
            (.compute (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w1)] (.one .argV)) ::
              .funV (.VBuiltin cmp [] (expectedArgs cmp)) ::
              .arg (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w1, ty2))) tb) ρ :: π)
              ρ ta) :=
          reaches_trans (reaches_of_steps 4 (bin_head cmp π ρ _ _))
            (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ _ _ ta)
        have hR1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Builtin cmp) ta) tb))
            (.compute (.funV (.VBuiltin cmp [] (expectedArgs cmp)) :: .arg tb ρ :: π) ρ ta) :=
          reaches_of_steps 4 (bin_head cmp π ρ _ _)
        refine obsRefines_of_reaches hL1 hR1 ?_
        refine obsRefines_of_continuation ?_
        intro va hva
        obtain ⟨ba, rfl, hbaSz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta hva
        obtain ⟨hevC1, _, _, _, _⟩ := eval_consByteString (sv := sv) w1 hw1 ba hbaSz
        have hL2 : Reaches
            (.ret (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w1)] (.one .argV)) ::
              .funV (.VBuiltin cmp [] (expectedArgs cmp)) ::
              .arg (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w1, ty2))) tb) ρ :: π)
              (.VCon (.ByteString ba)))
            (.compute (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w1)] (.one .argV)) ::
              .funV (.VBuiltin cmp [.VCon (.ByteString (ByteArray.mk #[w1.toNat.toUInt8] ++ ba))]
                (.one .argV)) :: π) ρ tb) := by
          refine reaches_trans (ret_builtin_final rfl rfl hevC1) ?_
          refine reaches_trans (reaches_of_steps 2 (by rw [hcmpExp])) ?_
          exact bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ _ _ tb
        have hR2 : Reaches
            (.ret (.funV (.VBuiltin cmp [] (expectedArgs cmp)) :: .arg tb ρ :: π)
              (.VCon (.ByteString ba)))
            (.compute (.funV (.VBuiltin cmp [.VCon (.ByteString ba)] (.one .argV)) :: π) ρ tb) :=
          reaches_of_steps 2 (by rw [hcmpExp]; rfl)
        refine obsRefines_of_reaches hL2 hR2 ?_
        refine obsRefines_of_continuation ?_
        intro vb hvb
        obtain ⟨bb, rfl, hbbSz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ b hb hF hd hfb htb hvb
        obtain ⟨hevC2, _, _, _, _⟩ := eval_consByteString (sv := sv) w1 hw1 bb hbbSz
        have hevalEq := eval_cmpByteString_cons_eq (sv := sv) cmp hcmp w1 hw1 ba bb hbaSz hbbSz
        have hoka : cByteStringOk sv ba = true :=
          cByteStringOk_of_size_le sv ba (by simp [maxBoundByteString]; omega)
        have hokb : cByteStringOk sv bb = true :=
          cByteStringOk_of_size_le sv bb (by simp [maxBoundByteString]; omega)
        have hevR : ∃ res, evalBuiltin cmp [.VCon (.ByteString bb), .VCon (.ByteString ba)] = some res := by
          cases cmp <;> simp [isByteCmpBuiltin] at hcmp
          · exact ⟨_, eval_equalsByteString ba bb hoka hokb⟩
          · rw [show [CekValue.VCon (.ByteString bb), .VCon (.ByteString ba)] =
                [Const.ByteString bb, .ByteString ba].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl]
            dsimp [evalBuiltinConst]; rw [if_pos (by simp [hoka, hokb])]; exact ⟨_, rfl⟩
          · rw [show [CekValue.VCon (.ByteString bb), .VCon (.ByteString ba)] =
                [Const.ByteString bb, .ByteString ba].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl]
            dsimp [evalBuiltinConst]; rw [if_pos (by simp [hoka, hokb])]; exact ⟨_, rfl⟩
        obtain ⟨res, hres⟩ := hevR
        have hfinL : Reaches
            (.ret (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w1)] (.one .argV)) ::
              .funV (.VBuiltin cmp [.VCon (.ByteString (ByteArray.mk #[w1.toNat.toUInt8] ++ ba))]
                (.one .argV)) :: π) (.VCon (.ByteString bb)))
            (.ret π res) := by
          refine reaches_trans (ret_builtin_final rfl rfl hevC2) ?_
          exact ret_builtin_final rfl rfl (by rw [hevalEq, hres])
        have hfinR : Reaches
            (.ret (.funV (.VBuiltin cmp [.VCon (.ByteString ba)] (.one .argV)) :: π)
              (.VCon (.ByteString bb)))
            (.ret π res) :=
          ret_builtin_final rfl rfl hres
        exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
      · rename_i hwne
        have hne : w1 ≠ w2 := by simpa using hwne
        split at h
        · rename_i hcond2
          simp only [Bool.and_eq_true] at hcond2
          obtain ⟨⟨⟨⟨hneqEq, hta_tot⟩, _⟩, htb_tot⟩, _⟩ := hcond2
          have hcmpOrd : cmp = .LessThanByteString ∨ cmp = .LessThanEqualsByteString := by
            cases cmp <;> simp [isByteCmpBuiltin] at hcmp <;>
              first | exact absurd hneqEq (by decide) | simp
          cases h
          intro env t _ hd hfresh _ _ hlow
          simp only [freshIn, Bool.and_eq_true] at hfresh
          have hfa : freshIn env a = true := hfresh.1.2.2
          have hfb : freshIn env b = true := hfresh.2.2
          obtain ⟨tc1, tc2, htc1, htc2, rfl⟩ := lowerTotalExpr_binary hlow
          obtain ⟨tw1, ta, htw1, hta, rfl⟩ := lowerTotalExpr_binary htc1
          obtain ⟨tw2, tb, htw2, htb, rfl⟩ := lowerTotalExpr_binary htc2
          rw [lowerTotalExpr_lit] at htw1 htw2; cases htw1; cases htw2
          refine ⟨.Constant (.Bool (decide (w1 < w2)), .AtomicType .TypeBool),
            lowerTotalExpr_lit env _ _, ?_⟩
          intro ρ π henv _ _ hF
          have hws := wellSized_of_wellFormed henv
          obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hta_tot hF hd hfa hws hta
          obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htb_tot hF hd hfb hws htb
          obtain ⟨ba, rfl, hbaSz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta hva
          obtain ⟨bb, rfl, hbbSz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ b hb hF hd hfb htb hvb
          obtain ⟨hevC1, _, _, _, _⟩ := eval_consByteString (sv := sv) w1 hw1 ba hbaSz
          obtain ⟨hevC2, _, _, _, _⟩ := eval_consByteString (sv := sv) w2 hw2 bb hbbSz
          have hevOrd := eval_cmpByteString_cons_ne (sv := sv) cmp hcmpOrd hw1 hw2 hne ba bb hbaSz hbbSz
          have hsrc : Reaches
              (.compute π ρ (.Apply (.Apply (.Builtin cmp)
                (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w1, ty1))) ta))
                (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w2, ty2))) tb)))
              (.ret π (.VCon (.Bool (decide (w1 < w2))))) := by
            refine reaches_trans (reaches_of_steps 4 (bin_head cmp π ρ _ _)) ?_
            refine reaches_trans (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ _ _ ta) ?_
            refine reaches_trans (halts_on_stack hva _) ?_
            refine reaches_trans (ret_builtin_final rfl rfl hevC1) ?_
            refine reaches_trans (reaches_of_steps 2 (by rw [hcmpExp])) ?_
            refine reaches_trans (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ _ _ tb) ?_
            refine reaches_trans (halts_on_stack hvb _) ?_
            refine reaches_trans (ret_builtin_final rfl rfl hevC2) ?_
            exact ret_builtin_final rfl rfl hevOrd
          exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
        · cases h
    · cases h
  · cases h

/-- Rule 4b: `EqualsByteString (ConsByteString w a) bs` (and symmetric) when first byte matches. -/
theorem consLitMatchStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : consLitMatchStep Γ x = some y) : FactRel G PF Γ x y := by
  have heqByte : ∀ (w : Int) (hw : word8Ok w = true) (ba bs : ByteArray),
      0 < bs.size → w.toNat = (bs.get! 0).toNat →
      (ByteArray.mk #[w.toNat.toUInt8] ++ ba == bs) = (ba == bs.extract 1 bs.size) ∧
      (bs == ByteArray.mk #[w.toNat.toUInt8] ++ ba) = (ba == bs.extract 1 bs.size) := by
    intro w hw ba bs hbspos hfirst
    have hsplit := byteArray_extract_split bs (k := 1) hbspos
    have hfirstByte : bs.get! 0 = w.toNat.toUInt8 := by
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      change (bs.get! 0).toNat = w.toNat.toUInt8.toNat
      rw [word8_toUInt8_toNat hw, hfirst]
    rw [byteArray_extract_one_singleton hbspos, hfirstByte] at hsplit
    have h1 : (ByteArray.mk #[w.toNat.toUInt8] ++ ba == bs) = (ba == bs.extract 1 bs.size) :=
      (congrArg (fun z => (ByteArray.mk #[w.toNat.toUInt8] ++ ba == z)) hsplit.symm).trans
        (byteArray_append_cancel_left (ByteArray.mk #[w.toNat.toUInt8]) ba (bs.extract 1 bs.size))
    have h2 : (bs == ByteArray.mk #[w.toNat.toUInt8] ++ ba) = (ba == bs.extract 1 bs.size) := by
      rw [← h1, byteArray_beq_iff, byteArray_beq_iff]
      simp [eq_comm]
    exact ⟨h1, h2⟩
  unfold consLitMatchStep at h
  split at h
  · split at h
    · rename_i w tyw a bs tybs
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨hw, hbspos⟩, hbsmax⟩, hfirst⟩, ha⟩ := hcond
        cases h
        intro env t _ hd hfresh _ _ hlow
        simp only [freshIn, Bool.and_eq_true] at hfresh
        have hfa : freshIn env a = true := hfresh.1.2.2
        obtain ⟨tcons, tbs, htcons, htbs, rfl⟩ := lowerTotalExpr_binary hlow
        obtain ⟨tw, ta, htw, hta, rfl⟩ := lowerTotalExpr_binary htcons
        rw [lowerTotalExpr_lit] at htw htbs; cases htw; cases htbs
        refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta)
            (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)),
          by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
        intro ρ π _ _ _ hF
        have hL1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
              (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w, tyw))) ta))
              (.Constant (.ByteString bs, tybs))))
            (.compute (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) ::
              .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString bs, tybs)) ρ :: π) ρ ta) :=
          reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _))
            (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ _ _ ta)
        have hR1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) ta)
              (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString))))
            (.compute (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)) ρ :: π)
              ρ ta) :=
          reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)
        refine obsRefines_of_reaches hL1 hR1 ?_
        refine obsRefines_of_continuation ?_
        intro va hva
        obtain ⟨ba, rfl, hbaSz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta hva
        obtain ⟨hevC, _, _, hokC, _⟩ := eval_consByteString (sv := sv) w hw ba hbaSz
        have hoka : cByteStringOk sv ba = true :=
          cByteStringOk_of_size_le sv ba (by simp [maxBoundByteString]; omega)
        have hokbs : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs hbsmax
        have hokrem : cByteStringOk sv (bs.extract 1 bs.size) = true := by
          apply cByteStringOk_of_size_le
          have := byteArray_extract_size_le bs 1 bs.size
          omega
        obtain ⟨heq1, _⟩ := heqByte w hw ba bs hbspos hfirst
        have hfinL : Reaches
            (.ret (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) ::
              .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString bs, tybs)) ρ :: π) (.VCon (.ByteString ba)))
            (.ret π (.VCon (.Bool (ba == bs.extract 1 bs.size)))) := by
          refine reaches_trans (ret_builtin_final rfl rfl hevC) ?_
          rw [← heq1]
          exact bin_right_lit_finish (b := .EqualsByteString) rfl (eval_equalsByteString _ bs hokC hokbs)
        have hfinR : Reaches
            (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)) ρ :: π)
              (.VCon (.ByteString ba)))
            (.ret π (.VCon (.Bool (ba == bs.extract 1 bs.size)))) :=
          bin_right_lit_finish (b := .EqualsByteString) rfl
            (eval_equalsByteString ba (bs.extract 1 bs.size) hoka hokrem)
        exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
      · cases h
    · rename_i bs tybs w tyw a
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨hw, hbspos⟩, hbsmax⟩, hfirst⟩, ha⟩ := hcond
        cases h
        intro env t _ hd hfresh _ _ hlow
        simp only [freshIn, Bool.and_eq_true] at hfresh
        have hfa : freshIn env a = true := hfresh.2.2
        obtain ⟨tbs, tcons, htbs, htcons, rfl⟩ := lowerTotalExpr_binary hlow
        obtain ⟨tw, ta, htw, hta, rfl⟩ := lowerTotalExpr_binary htcons
        rw [lowerTotalExpr_lit] at htw htbs; cases htw; cases htbs
        refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta)
            (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)),
          by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
        intro ρ π _ _ _ hF
        have hL1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
              (.Constant (.ByteString bs, tybs)))
              (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w, tyw))) ta)))
            (.compute (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) ::
              .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString bs)] (.one .argV)) :: π) ρ ta) :=
          reaches_trans (bin_left_lit_reaches (b := .EqualsByteString) rfl π ρ _ _ _)
            (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ _ _ ta)
        have hR1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) ta)
              (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString))))
            (.compute (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)) ρ :: π)
              ρ ta) :=
          reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)
        refine obsRefines_of_reaches hL1 hR1 ?_
        refine obsRefines_of_continuation ?_
        intro va hva
        obtain ⟨ba, rfl, hbaSz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta hva
        obtain ⟨hevC, _, _, hokC, _⟩ := eval_consByteString (sv := sv) w hw ba hbaSz
        have hoka : cByteStringOk sv ba = true :=
          cByteStringOk_of_size_le sv ba (by simp [maxBoundByteString]; omega)
        have hokbs : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs hbsmax
        have hokrem : cByteStringOk sv (bs.extract 1 bs.size) = true := by
          apply cByteStringOk_of_size_le
          have := byteArray_extract_size_le bs 1 bs.size
          omega
        obtain ⟨_, heq2⟩ := heqByte w hw ba bs hbspos hfirst
        have hfinL : Reaches
            (.ret (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) ::
              .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString bs)] (.one .argV)) :: π)
              (.VCon (.ByteString ba)))
            (.ret π (.VCon (.Bool (ba == bs.extract 1 bs.size)))) := by
          refine reaches_trans (ret_builtin_final rfl rfl hevC) ?_
          rw [← heq2]
          exact ret_builtin_final rfl rfl (eval_equalsByteString bs _ hokbs hokC)
        have hfinR : Reaches
            (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.ByteString (bs.extract 1 bs.size), .AtomicType .TypeByteString)) ρ :: π)
              (.VCon (.ByteString ba)))
            (.ret π (.VCon (.Bool (ba == bs.extract 1 bs.size)))) :=
          bin_right_lit_finish (b := .EqualsByteString) rfl
            (eval_equalsByteString ba (bs.extract 1 bs.size) hoka hokrem)
        exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
      · cases h
    · cases h
  · cases h

/-- Rule 6: `ShiftByteString (ReplicateByte n b) shift ⟶ ReplicateByte n 0`. -/
theorem shiftReplicateStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : shiftReplicateStep x = some y) : FactRel G PF Γ x y := by
  unfold shiftReplicateStep at h
  split at h
  · rename_i n tyn b tyb shift tyshift
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨hn0, hn8⟩, hb⟩, hs64⟩, hge⟩ := hcond
      cases h
      intro env t _ _ _ _ _ hlow
      obtain ⟨trep, tshift, htrep, htshift, rfl⟩ := lowerTotalExpr_binary hlow
      obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary htrep
      rw [lowerTotalExpr_lit] at htn htb htshift; cases htn; cases htb; cases htshift
      refine ⟨.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, .AtomicType .TypeInteger)))
          (.Constant (.Integer 0, .AtomicType .TypeInteger)),
        by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit], ?_⟩
      intro ρ π _ _ _ _
      obtain ⟨hevRep1, hevSh, hevRep0⟩ :=
        eval_shiftByteString_replicate_zero (sv := sv) hn0 hn8 hb hs64 hge
      have hsrc : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .ShiftByteString)
            (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyn)))
              (.Constant (.Integer b, tyb))))
            (.Constant (.Integer shift, tyshift))))
          (.ret π (.VCon (.ByteString (ByteArray.mk (Array.replicate n.toNat 0))))) := by
        refine reaches_trans (reaches_of_steps 4 (bin_head .ShiftByteString π ρ _ _)) ?_
        refine reaches_trans (bin_left_lit_reaches (b := .ReplicateByte) rfl _ ρ _ _ _) ?_
        refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
        refine reaches_trans (ret_builtin_final rfl rfl hevRep1) ?_
        exact bin_right_lit_finish (b := .ShiftByteString) rfl hevSh
      have hdst : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .ReplicateByte)
            (.Constant (.Integer n, .AtomicType .TypeInteger)))
            (.Constant (.Integer 0, .AtomicType .TypeInteger))))
          (.ret π (.VCon (.ByteString (ByteArray.mk (Array.replicate n.toNat 0))))) := by
        refine reaches_trans (bin_left_lit_reaches (b := .ReplicateByte) rfl π ρ _ _ _) ?_
        refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
        exact ret_builtin_final rfl rfl hevRep0
      exact obsRefines_of_reaches hsrc hdst (obsRefines_refl _)
    · cases h
  · cases h

/-- Rule 5: `ReadBit (ComplementByteString bs) idx ⟶ Case (ReadBit bs idx) [true, false]`. -/
theorem readBitComplementStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : readBitComplementStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold readBitComplementStep at h
  split at h
  · rename_i bs idx
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases h
      intro env t _ hd hfresh _ _ hlow
      simp only [freshIn, Bool.and_eq_true] at hfresh
      have hfbs : freshIn env bs = true := hfresh.1.2.2
      obtain ⟨tcomp, tidx, htcomp, htidx, rfl⟩ := lowerTotalExpr_binary hlow
      obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary htcomp
      refine ⟨.Case (.Apply (.Apply (.Builtin .ReadBit) tbs) tidx)
          [.Constant (.Bool true, .AtomicType .TypeBool),
           .Constant (.Bool false, .AtomicType .TypeBool)],
        by simp [MIR.lowerTotalExpr_case, MIR.lowerTotalExpr_app,
            lowerTotalExpr_builtin, expandFixList, expandFix, lowerTotalList, lowerTotal, htbs, htidx], ?_⟩
      intro ρ π _ _ _ hF
      have hL1 : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .ReadBit) (.Apply (.Builtin .ComplementByteString) tbs)) tidx))
          (.compute (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
            .funV (.VBuiltin .ReadBit [] (.more .argV (.one .argV))) ::
            .arg tidx ρ :: π) ρ tbs) :=
        reaches_trans (reaches_of_steps 4 (bin_head .ReadBit π ρ _ _)) (reaches_of_steps 3 rfl)
      have hR1 : Reaches
          (.compute π ρ (.Case (.Apply (.Apply (.Builtin .ReadBit) tbs) tidx)
            [.Constant (.Bool true, .AtomicType .TypeBool),
             .Constant (.Bool false, .AtomicType .TypeBool)]))
          (.compute (.funV (.VBuiltin .ReadBit [] (.more .argV (.one .argV))) ::
            .arg tidx ρ :: .caseScrutinee
              [.Constant (.Bool true, .AtomicType .TypeBool),
               .Constant (.Bool false, .AtomicType .TypeBool)] ρ :: π) ρ tbs) :=
        reaches_trans (reaches_of_steps 1 rfl)
          (reaches_of_steps 4 (bin_head .ReadBit _ ρ _ _))
      refine obsRefines_of_reaches hL1 hR1 ?_
      refine obsRefines_of_continuation ?_
      intro vbs hvbs
      obtain ⟨ba, rfl, hok⟩ := ByteStringCmpAlgebra.boundedByteString_sound PF_hP 64 Γ bs
        hcond.1 hF hd hfbs htbs hvbs
      let comp : ByteArray :=
        Id.run (forIn [:ba.size] (ByteArray.emptyWithCapacity ba.size) fun i acc =>
          pure (ForInStep.yield (acc.push (ba.get! i ^^^ 255))))
      obtain ⟨hcomp, _⟩ := eval_readBit_complement (sv := sv) ba hok 0
      have hL2 : Reaches
          (.ret (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
            .funV (.VBuiltin .ReadBit [] (.more .argV (.one .argV))) ::
            .arg tidx ρ :: π) (.VCon (.ByteString ba)))
          (.compute (.funV (.VBuiltin .ReadBit [.VCon (.ByteString comp)] (.one .argV)) :: π) ρ tidx) := by
        refine reaches_trans (ret_builtin_final rfl rfl hcomp) ?_
        exact reaches_of_steps 2 (bin_mid (b := .ReadBit) rfl π ρ _ _)
      have hR2 : Reaches
          (.ret (.funV (.VBuiltin .ReadBit [] (.more .argV (.one .argV))) ::
            .arg tidx ρ :: .caseScrutinee
              [.Constant (.Bool true, .AtomicType .TypeBool),
               .Constant (.Bool false, .AtomicType .TypeBool)] ρ :: π)
            (.VCon (.ByteString ba)))
          (.compute (.funV (.VBuiltin .ReadBit [.VCon (.ByteString ba)] (.one .argV)) ::
            .caseScrutinee
              [.Constant (.Bool true, .AtomicType .TypeBool),
               .Constant (.Bool false, .AtomicType .TypeBool)] ρ :: π) ρ tidx) :=
        reaches_of_steps 2 (bin_mid (b := .ReadBit) rfl _ ρ _ _)
      refine obsRefines_of_reaches hL2 hR2 ?_
      refine obsRefines_of_continuation ?_
      intro vidx hvidx
      obtain ⟨idx, rfl⟩ := knownInteger_sound PF_produces 64 Γ _ hcond.2 hF hd htidx hvidx
      obtain ⟨_, hcases⟩ := eval_readBit_complement (sv := sv) ba hok idx
      rcases hcases with ⟨b, hbsRead, hcompRead⟩ | ⟨hbsNone, hcompNone⟩
      · have hfinL : Reaches
            (.ret (.funV (.VBuiltin .ReadBit [.VCon (.ByteString comp)] (.one .argV)) :: π)
              (.VCon (.Integer idx)))
            (.ret π (.VCon (.Bool (!b)))) :=
          ret_builtin_final rfl rfl hcompRead
        have hfinR : Reaches
            (.ret (.funV (.VBuiltin .ReadBit [.VCon (.ByteString ba)] (.one .argV)) ::
              .caseScrutinee
                [.Constant (.Bool true, .AtomicType .TypeBool),
                 .Constant (.Bool false, .AtomicType .TypeBool)] ρ :: π)
              (.VCon (.Integer idx)))
            (.ret π (.VCon (.Bool (!b)))) := by
          refine reaches_trans (ret_builtin_final rfl rfl hbsRead) ?_
          cases b
          · exact reaches_of_steps 2 (by simp [steps, step, constToTagAndFields])
          · exact reaches_of_steps 2 (by simp [steps, step, constToTagAndFields])
        exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
      · have hcompNone' : evalBuiltin .ReadBit
            [.VCon (.Integer idx), .VCon (.ByteString comp)] = none := hcompNone
        have herrL : Reaches
            (.ret (.funV (.VBuiltin .ReadBit [.VCon (.ByteString comp)] (.one .argV)) :: π)
              (.VCon (.Integer idx)))
            .error :=
          reaches_of_steps 1 (by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hcompNone'])
        have herrR : Reaches
            (.ret (.funV (.VBuiltin .ReadBit [.VCon (.ByteString ba)] (.one .argV)) ::
              .caseScrutinee
                [.Constant (.Bool true, .AtomicType .TypeBool),
                 .Constant (.Bool false, .AtomicType .TypeBool)] ρ :: π)
              (.VCon (.Integer idx)))
            .error :=
          reaches_of_steps 1 (by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hbsNone])
        exact obsRefines_of_reaches herrL herrR (obsRefines_refl .error)
    · cases h
  · cases h

/-! ## Freshness preservation, loop/walk `FactRel`, and `simplifyByteDeep_refines` -/

omit sv in
private theorem andPadStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : andPadStep Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold andPadStep at h
  split at h
  · split at h
    · cases h; simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2
    · split at h
      · cases h; simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
      · cases h
  · cases h

omit sv in
private theorem eqAppendCancelStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : eqAppendCancelStep Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold eqAppendCancelStep at h
  split at h
  · rename_i l1 r1 l2 r2
    by_cases hp : sameVarOrByteStringLit l1 l2 = true
    · rw [if_pos hp] at h
      cases hmp : maxByteStringSize 64 Γ l1 with
      | none => rw [hmp] at h; cases h
      | some mp =>
        cases hma : maxByteStringSize 64 Γ r1 with
        | none => rw [hmp, hma] at h; cases h
        | some ma =>
          cases hmb : maxByteStringSize 64 Γ r2 with
          | none => rw [hmp, hma, hmb] at h; cases h
          | some mb =>
            rw [hmp, hma, hmb] at h; dsimp only at h
            split at h
            · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
              exact ⟨⟨trivial, hx.1.2.2⟩, hx.2.2⟩
            · cases h
    · rw [if_neg hp] at h
      by_cases hs : sameVarOrByteStringLit r1 r2 = true
      · rw [if_pos hs] at h
        cases hms : maxByteStringSize 64 Γ r1 with
        | none => rw [hms] at h; cases h
        | some ms =>
          cases hma : maxByteStringSize 64 Γ l1 with
          | none => rw [hms, hma] at h; cases h
          | some ma =>
            cases hmb : maxByteStringSize 64 Γ l2 with
            | none => rw [hms, hma, hmb] at h; cases h
            | some mb =>
              rw [hms, hma, hmb] at h; dsimp only at h
              split at h
              · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
                exact ⟨⟨trivial, hx.1.2.1.2⟩, hx.2.1.2⟩
              · cases h
      · rw [if_neg hs] at h; cases h
  · cases h

omit sv in
private theorem matchAppendLit_fresh {Γ : List (VarId × Expr)} {isPrefix : Bool}
    {b1 b2 : ByteArray} {a y : Expr} {env : List VarId}
    (h : matchAppendLit Γ isPrefix b1 b2 a = some y) (ha : freshIn env a = true) :
    freshIn env y = true := by
  unfold matchAppendLit at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · cases h; simp [freshIn, ha]
            · split at h
              · cases h; simp [freshIn]
              · cases h
          · split at h
            · cases h; simp [freshIn, ha]
            · split at h
              · cases h; simp [freshIn]
              · cases h
        · split at h
          · cases h; simp [freshIn]
          · cases h
      · cases h
    · cases h
  · cases h

omit sv in
private theorem asAppendLitParts_fresh {e : Expr} {isP : Bool} {b1 : ByteArray} {a : Expr}
    {env : List VarId} (hp : asAppendLitParts e = some (isP, b1, a)) (he : freshIn env e = true) :
    freshIn env a = true := by
  unfold asAppendLitParts at hp
  split at hp <;> cases hp <;> simp only [freshIn, Bool.and_eq_true] at he
  · exact he.2
  · exact he.1.2

omit sv in
private theorem eqAppendLitStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : eqAppendLitStep Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold eqAppendLitStep at h
  split at h
  · rename_i lhs rhs
    simp only [freshIn, Bool.and_eq_true] at hx
    split at h
    · cases hparts : asAppendLitParts lhs with
      | none => rw [hparts] at h; cases h
      | some triple =>
        obtain ⟨isP, b1, a⟩ := triple
        rw [hparts] at h
        exact matchAppendLit_fresh h (asAppendLitParts_fresh hparts hx.1.2)
    · cases hparts : asAppendLitParts rhs with
      | none => rw [hparts] at h; cases h
      | some triple =>
        obtain ⟨isP, b1, a⟩ := triple
        rw [hparts] at h
        exact matchAppendLit_fresh h (asAppendLitParts_fresh hparts hx.2)
    · cases h
  · cases h

omit sv in
private theorem consConsCmpStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : consConsCmpStep Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold consConsCmpStep at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
        exact ⟨⟨trivial, hx.1.2.2⟩, hx.2.2⟩
      · split at h
        · cases h; simp [freshIn]
        · cases h
    · cases h
  · cases h

omit sv in
private theorem consLitMatchStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : consLitMatchStep Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold consLitMatchStep at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
        exact ⟨⟨trivial, hx.1.2.2⟩, trivial⟩
      · cases h
    · split at h
      · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
        exact ⟨⟨trivial, hx.2.2⟩, trivial⟩
      · cases h
    · cases h
  · cases h

omit sv in
private theorem shiftReplicateStep_fresh {x y : Expr} {env : List VarId}
    (h : shiftReplicateStep x = some y) : freshIn env y = true := by
  unfold shiftReplicateStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
theorem byteDeepDecreasingStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : byteDeepDecreasingStep Γ x = some y) (hx : freshIn env x = true) :
    freshIn env y = true := by
  unfold byteDeepDecreasingStep at h
  rcases h1 : andPadStep Γ x with _ | r1
  · rw [h1] at h
    rcases h2 : eqAppendCancelStep Γ x with _ | r2
    · rw [h2] at h
      rcases h3 : eqAppendLitStep Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : consConsCmpStep Γ x with _ | r4
        · rw [h4] at h
          rcases h5 : consLitMatchStep Γ x with _ | r5
          · rw [h5] at h
            exact shiftReplicateStep_fresh (by simpa [Option.orElse] using h)
          · rw [h5] at h; cases h; exact consLitMatchStep_fresh h5 hx
        · rw [h4] at h; cases h; exact consConsCmpStep_fresh h4 hx
      · rw [h3] at h; cases h; exact eqAppendLitStep_fresh h3 hx
    · rw [h2] at h; cases h; exact eqAppendCancelStep_fresh h2 hx
  · rw [h1] at h; cases h; exact andPadStep_fresh h1 hx

omit sv in
theorem byteDeepLoop_fresh (Γ : List (VarId × Expr)) (x : Expr) {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (byteDeepLoop Γ x) = true := by
  rw [byteDeepLoop]
  by_cases hsome : (byteDeepDecreasingStep Γ x).isSome = true
  · rw [dif_pos hsome]
    exact byteDeepLoop_fresh Γ ((byteDeepDecreasingStep Γ x).get hsome)
      (byteDeepDecreasingStep_fresh (Option.get_mem hsome) hx)
  · rw [dif_neg hsome]
    exact hx
termination_by exprSize x
decreasing_by exact byteDeepDecreasingStep_decreases (Option.get_mem hsome)

omit sv in
theorem readBitComplementRewrite_fresh (Γ : List (VarId × Expr)) (x : Expr) {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (readBitComplementRewrite Γ x) = true := by
  unfold readBitComplementRewrite
  cases h : readBitComplementStep Γ x with
  | none => exact hx
  | some y =>
    unfold readBitComplementStep at h
    split at h
    · split at h
      · cases h
        dsimp only [Option.getD]
        simp only [freshIn, Bool.and_eq_true] at hx
        rw [freshIn.eq_11]
        simp only [Bool.and_eq_true, freshInList_iff, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        exact ⟨by simp [freshIn, hx.1.2.2, hx.2], by simp [freshIn], by simp [freshIn]⟩
      · cases h
    · cases h

omit sv in
theorem byteDeepRewrite_fresh (Γ : List (VarId × Expr)) (x : Expr) {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (byteDeepRewrite Γ x) = true :=
  readBitComplementRewrite_fresh Γ _ (byteDeepLoop_fresh Γ x hx)

theorem byteDeepDecreasingStep_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : byteDeepDecreasingStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold byteDeepDecreasingStep at h
  rcases h1 : andPadStep Γ x with _ | r1
  · rw [h1] at h
    rcases h2 : eqAppendCancelStep Γ x with _ | r2
    · rw [h2] at h
      rcases h3 : eqAppendLitStep Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : consConsCmpStep Γ x with _ | r4
        · rw [h4] at h
          rcases h5 : consLitMatchStep Γ x with _ | r5
          · rw [h5] at h
            exact shiftReplicateStep_factRel (by simpa [Option.orElse] using h)
          · rw [h5] at h; cases h; exact consLitMatchStep_factRel h5
        · rw [h4] at h; cases h; exact consConsCmpStep_factRel h4
      · rw [h3] at h; cases h; exact eqAppendLitStep_factRel h3
    · rw [h2] at h; cases h; exact eqAppendCancelStep_factRel h2
  · rw [h1] at h; cases h; exact andPadStep_factRel h1

theorem byteDeepLoop_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (byteDeepLoop Γ x) := by
  rw [byteDeepLoop]
  by_cases hsome : (byteDeepDecreasingStep Γ x).isSome = true
  · rw [dif_pos hsome]
    have hstep := byteDeepDecreasingStep_factRel (G := G) Γ (Option.get_mem hsome)
    have hrest := byteDeepLoop_factRel (G := G) Γ ((byteDeepDecreasingStep Γ x).get hsome)
    exact hstep.trans hrest (fun _ _ hf => byteDeepDecreasingStep_fresh (Option.get_mem hsome) hf)
  · rw [dif_neg hsome]
    exact FactRel.refl _ _ _ _
termination_by exprSize x
decreasing_by exact byteDeepDecreasingStep_decreases (Option.get_mem hsome)

theorem readBitComplementRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (readBitComplementRewrite Γ x) := by
  unfold readBitComplementRewrite
  cases h : readBitComplementStep Γ x with
  | none => exact FactRel.refl _ _ _ _
  | some y => exact readBitComplementStep_factRel h

theorem byteDeepRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (byteDeepRewrite Γ x) :=
  (byteDeepLoop_factRel Γ x).trans (readBitComplementRewrite_factRel Γ _)
    (fun _ _ hx => byteDeepLoop_fresh Γ x hx)

omit sv in
theorem byteDeepBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (byteDeepWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (byteDeepWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (byteDeepBindings Γ bindings).1
          (byteDeepWalk (byteDeepBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [byteDeepBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [byteDeepBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      byteDeepBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, byteDeepWalk Γ r) :: envCleared x Γ) (x :: env) hfrest⟩

omit sv in
theorem byteDeepWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (byteDeepWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [byteDeepWalk.eq_1]
    have hbinds := byteDeepBindings_fresh body
      (fun Γ' env' hf' => byteDeepWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => byteDeepWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [byteDeepWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteDeepWalk_fresh b (envCleared x Γ) (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [byteDeepWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteDeepWalk_fresh b (envCleared x Γ) (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [byteDeepWalk.eq_4]
    apply byteDeepRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteDeepWalk_fresh f Γ env hf.1, byteDeepWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [byteDeepWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact byteDeepWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [byteDeepWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact byteDeepWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [byteDeepWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteDeepWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [byteDeepWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨byteDeepWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteDeepWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [byteDeepWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [byteDeepWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [byteDeepWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [byteDeepWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem byteDeepBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (byteDeepWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (byteDeepWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (byteDeepWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (byteDeepWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (byteDeepBindings Γ bindings).1 (byteDeepWalk (byteDeepBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [byteDeepBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [byteDeepBindings.eq_2]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := byteDeepBindings_factRel body hb hbf rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb')) ((x, byteDeepWalk Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (byteDeepWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem byteDeepWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (byteDeepWalk Γ e)
  | .Let bindings body, Γ => by
    rw [byteDeepWalk.eq_1]
    have hbinds := byteDeepBindings_factRel body
      (fun Γ' => byteDeepWalk_factRel body Γ')
      (fun Γ' env' hf' => byteDeepWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' => byteDeepWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => byteDeepWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [byteDeepWalk.eq_2]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    exact (byteDeepWalk_factRel b Γ).lam trivial env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [byteDeepWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [byteDeepWalk.eq_2]
      have hfresh' := hfresh
      simp only [freshIn, Bool.and_eq_true] at hfresh'
      have hf_none := find?_none_of_unbound hk hfresh'.1
      have hx_env : (envLookupT env x).isNone = true := by
        have hfx := hfresh'.2.1
        rw [envLookupT_cons] at hfx
        split at hfx
        · cases hfx
        · simpa using hfx
      have hx_none := find?_none_of_unbound hk hx_env
      rw [envCleared_eq_of_find?_none hf_none, envCleared_eq_of_find?_none hx_none]
      exact (byteDeepWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [byteDeepWalk.eq_4]
    refine ((byteDeepWalk_factRel f Γ).app (byteDeepWalk_factRel a Γ)).trans
      (byteDeepRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteDeepWalk_fresh f Γ env hf.1, byteDeepWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [byteDeepWalk.eq_5]
    exact (byteDeepWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [byteDeepWalk.eq_6]
    exact (byteDeepWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [byteDeepWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => byteDeepWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [byteDeepWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (byteDeepWalk Γ c) :=
      fun c _ => byteDeepWalk_factRel c Γ
    exact FactRel.case (byteDeepWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)
  | .Var _, _ => by rw [byteDeepWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [byteDeepWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [byteDeepWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [byteDeepWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ByteStringDeepAlgebra

namespace Moist.Verified.ByteStringDeepAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteStringDeepAlgebra

/-- Pass W2-M27 (`simplifyByteDeep`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyByteDeep_refines (e : Expr) :
    MIRCtxRefines e (simplifyByteDeep e) := by
  unfold simplifyByteDeep
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (byteDeepWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ByteStringDeepAlgebra
