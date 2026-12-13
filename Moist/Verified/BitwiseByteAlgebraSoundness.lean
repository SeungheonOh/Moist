import Lean
import Moist.MIR.Optimize.Advanced.BitwiseByteAlgebra
import Moist.Verified.ByteListAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Bitwise & ByteString Algebraic Simplifications (`simplifyBitwiseByte`)

Proves `Moist.Verified.BitwiseByteAlgebra.simplifyBitwiseByte_refines :
  MIRCtxRefines e (simplifyBitwiseByte e)` for every `SemVariant` (`C` and `E`):

1. Soundness of `universalBoundedByteString`, `nonNegBoundedInt64`, and
   `boundedSizeByteString` (`smallSizeByteString`).
2. Semantic lemmas for `bitwiseOp`, `complementBS`, `shiftBS`, `rotateBS`,
   `countSetBitsBS`, `findFirstSetBitBS`, `writeBitsHelper`, `intToBytesBE`,
   `integerToBS`, `bytesToIntBE`, and `bytesToIntLE`.
3. `FactRel` soundness for all 11 rewrite rules, freshness preservation
   (`bitwiseByteWalk_fresh`), and top-level `simplifyBitwiseByte_refines`.
-/

namespace Moist.Verified.ShapeFacts.BitwiseByteAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.BitwiseByteAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt knownBoolean totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString boundedString
  boundedByteString)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (ByteStringValue BoundedStringValue BoundedByteStringValue
   knownByteString_sound boundedString_sound boundedByteString_sound
   cByteStringOk_of_size_le replicateByte_bounded
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg
   lowerTotalExpr_unary_builtin lowerTotalExpr_ternary)

/-! ## Basic evaluation & `forIn` / `ByteArray` / `UInt8` helpers -/

theorem eval_lengthOfByteString (bs : ByteArray) :
    evalBuiltin .LengthOfByteString [.VCon (.ByteString bs)] =
      some (.VCon (.Integer (Int.ofNat bs.size))) := by
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

omit sv in
private theorem byteArray_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp [ByteArray.append, ByteArray.copySlice, ByteArray.size]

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

omit sv in
private theorem byteArray_empty_data : ByteArray.empty.data = #[] := rfl

omit sv in
private theorem uint8_and_self (x : UInt8) : x &&& x = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.and_self

omit sv in
private theorem uint8_or_self (x : UInt8) : x ||| x = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.or_self

omit sv in
private theorem uint8_zero_or (x : UInt8) : (0 : UInt8) ||| x = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.zero_or

omit sv in
private theorem uint8_or_zero (x : UInt8) : x ||| (0 : UInt8) = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.or_zero

omit sv in
private theorem uint8_zero_xor (x : UInt8) : (0 : UInt8) ^^^ x = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.zero_xor

omit sv in
private theorem uint8_xor_zero (x : UInt8) : x ^^^ (0 : UInt8) = x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.xor_zero

omit sv in
private theorem uint8_xor_ff_xor_ff (x y : UInt8) :
    (x ^^^ 0xFF) ^^^ (y ^^^ 0xFF) = x ^^^ y := by
  apply UInt8.toBitVec_inj.mp
  change (x.toBitVec ^^^ 0xFF#8) ^^^ (y.toBitVec ^^^ 0xFF#8) = x.toBitVec ^^^ y.toBitVec
  rw [BitVec.xor_assoc, BitVec.xor_comm y.toBitVec 0xFF#8,
    ← BitVec.xor_assoc 0xFF#8 0xFF#8 y.toBitVec, BitVec.xor_self, BitVec.zero_xor]

omit sv in
private theorem uint8_xor_ff_eq_sub {b : Int} (hb : word8Ok b = true) :
    b.toNat.toUInt8 ^^^ 0xFF = (255 - b).toNat.toUInt8 := by
  simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hlt : b.toNat < 256 := by omega
  have hsub : (255 - b).toNat = 255 - b.toNat := by omega
  rw [hsub]
  change UInt8.ofNat b.toNat ^^^ 0xFF = UInt8.ofNat (255 - b.toNat)
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 b.toNat ^^^ BitVec.allOnes 8).toNat = (BitVec.ofNat 8 (255 - b.toNat)).toNat
  rw [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show 255 - b.toNat < 256 by omega)]

private theorem cByteStringOk_empty : cByteStringOk sv ByteArray.empty = true := by
  apply cByteStringOk_of_size_le
  simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, maxBoundByteString]

/-! ## `evalBuiltin` lemmas for Rules 1–5 -/

theorem eval_andByteString_self (pad : Bool) (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .AndByteString
        [.VCon (.ByteString bs), .VCon (.ByteString bs), .VCon (.Bool pad)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs), .VCon (.Bool pad)] =
      [Const.ByteString bs, .ByteString bs, .Bool pad].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  delta_suffix "bitwiseOp"
  cases pad
  · change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min bs.size bs.size]
        (ByteArray.emptyWithCapacity (min bs.size bs.size))
        (fun i acc => pure (.yield (acc.push (bs.get! i &&& bs.get! i)))))))) = _
    have hres : Id.run (forIn (m := Id) [:min bs.size bs.size]
        (ByteArray.emptyWithCapacity (min bs.size bs.size))
        (fun i acc => pure (.yield (acc.push (bs.get! i &&& bs.get! i))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, Nat.min_self]
      have hm : List.map (fun i => bs.get! i &&& bs.get! i) (List.range bs.size) =
          List.map (fun i => bs.get! i) (List.range bs.size) :=
        List.map_congr_left fun i _ => uint8_and_self _
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl
  · change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max bs.size bs.size]
        (ByteArray.emptyWithCapacity (max bs.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0xFF) &&&
           (if i < bs.size then bs.get! i else 0xFF))))))))) = _
    have hres : Id.run (forIn (m := Id) [:max bs.size bs.size]
        (ByteArray.emptyWithCapacity (max bs.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0xFF) &&&
           (if i < bs.size then bs.get! i else 0xFF)))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, Nat.max_self]
      have hm : List.map (fun i =>
          (if i < bs.size then bs.get! i else 0xFF) &&& (if i < bs.size then bs.get! i else 0xFF))
          (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
        apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_and_self]
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl

theorem eval_orByteString_self (pad : Bool) (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .OrByteString
        [.VCon (.ByteString bs), .VCon (.ByteString bs), .VCon (.Bool pad)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs), .VCon (.Bool pad)] =
      [Const.ByteString bs, .ByteString bs, .Bool pad].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  delta_suffix "bitwiseOp"
  cases pad
  · change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min bs.size bs.size]
        (ByteArray.emptyWithCapacity (min bs.size bs.size))
        (fun i acc => pure (.yield (acc.push (bs.get! i ||| bs.get! i)))))))) = _
    have hres : Id.run (forIn (m := Id) [:min bs.size bs.size]
        (ByteArray.emptyWithCapacity (min bs.size bs.size))
        (fun i acc => pure (.yield (acc.push (bs.get! i ||| bs.get! i))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, Nat.min_self]
      have hm : List.map (fun i => bs.get! i ||| bs.get! i) (List.range bs.size) =
          List.map (fun i => bs.get! i) (List.range bs.size) :=
        List.map_congr_left fun i _ => uint8_or_self _
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl
  · change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max bs.size bs.size]
        (ByteArray.emptyWithCapacity (max bs.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0x00) |||
           (if i < bs.size then bs.get! i else 0x00))))))))) = _
    have hres : Id.run (forIn (m := Id) [:max bs.size bs.size]
        (ByteArray.emptyWithCapacity (max bs.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0x00) |||
           (if i < bs.size then bs.get! i else 0x00)))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, Nat.max_self]
      have hm : List.map (fun i =>
          (if i < bs.size then bs.get! i else 0x00) ||| (if i < bs.size then bs.get! i else 0x00))
          (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
        apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_or_self]
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl

omit sv in
private theorem bitwise_false_empty_left_eq (f : UInt8 → UInt8 → UInt8) (bs : ByteArray) :
    Id.run (forIn (m := Id) [:min ByteArray.empty.size bs.size]
      (ByteArray.emptyWithCapacity (min ByteArray.empty.size bs.size))
      (fun i acc => pure (.yield (acc.push (f (ByteArray.empty.get! i) (bs.get! i)))))) =
    ByteArray.empty := by
  have hmin : min ByteArray.empty.size bs.size = 0 := by simp [ByteArray.size, byteArray_empty_data]
  apply ByteArray.ext
  rw [forIn_range_push_data, hmin, List.range_zero, List.map_nil, byteArray_empty_data]

omit sv in
private theorem bitwise_false_empty_right_eq (f : UInt8 → UInt8 → UInt8) (bs : ByteArray) :
    Id.run (forIn (m := Id) [:min bs.size ByteArray.empty.size]
      (ByteArray.emptyWithCapacity (min bs.size ByteArray.empty.size))
      (fun i acc => pure (.yield (acc.push (f (bs.get! i) (ByteArray.empty.get! i)))))) =
    ByteArray.empty := by
  have hmin : min bs.size ByteArray.empty.size = 0 := by simp [ByteArray.size, byteArray_empty_data]
  apply ByteArray.ext
  rw [forIn_range_push_data, hmin, List.range_zero, List.map_nil, byteArray_empty_data]

theorem eval_bitwise_false_empty_left (b : BuiltinFun)
    (hb : b = .AndByteString ∨ b = .OrByteString ∨ b = .XorByteString)
    (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin b [.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool false)] =
      some (.VCon (.ByteString ByteArray.empty)) := by
  have hp : evalBuiltinPassThrough b
      [CekValue.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool false)] = none := by
    rcases hb with rfl | rfl | rfl <;> rfl
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool false)] =
      [Const.ByteString bs, .ByteString ByteArray.empty, .Bool false].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ hp]
  rcases hb with rfl | rfl | rfl
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    dsimp only; rw [if_neg (by simp)]
    exact congrArg (fun x : ByteArray => some (CekValue.VCon (Const.ByteString x)))
      (bitwise_false_empty_left_eq _ bs)
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    dsimp only; rw [if_neg (by simp)]
    exact congrArg (fun x : ByteArray => some (CekValue.VCon (Const.ByteString x)))
      (bitwise_false_empty_left_eq _ bs)
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    dsimp only; rw [if_neg (by simp)]
    exact congrArg (fun x : ByteArray => some (CekValue.VCon (Const.ByteString x)))
      (bitwise_false_empty_left_eq _ bs)

theorem eval_bitwise_false_empty_right (b : BuiltinFun)
    (hb : b = .AndByteString ∨ b = .OrByteString ∨ b = .XorByteString)
    (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin b [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool false)] =
      some (.VCon (.ByteString ByteArray.empty)) := by
  have hp : evalBuiltinPassThrough b
      [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool false)] = none := by
    rcases hb with rfl | rfl | rfl <;> rfl
  rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool false)] =
      [Const.ByteString ByteArray.empty, .ByteString bs, .Bool false].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ hp]
  rcases hb with rfl | rfl | rfl
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    dsimp only; rw [if_neg (by simp)]
    exact congrArg (fun x : ByteArray => some (CekValue.VCon (Const.ByteString x)))
      (bitwise_false_empty_right_eq _ bs)
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    dsimp only; rw [if_neg (by simp)]
    exact congrArg (fun x : ByteArray => some (CekValue.VCon (Const.ByteString x)))
      (bitwise_false_empty_right_eq _ bs)
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    dsimp only; rw [if_neg (by simp)]
    exact congrArg (fun x : ByteArray => some (CekValue.VCon (Const.ByteString x)))
      (bitwise_false_empty_right_eq _ bs)

theorem eval_orXor_true_empty_left (b : BuiltinFun)
    (hb : b = .OrByteString ∨ b = .XorByteString)
    (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin b [.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool true)] =
      some (.VCon (.ByteString bs)) := by
  have hp : evalBuiltinPassThrough b
      [CekValue.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool true)] = none := by
    rcases hb with rfl | rfl <;> rfl
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty), .VCon (.Bool true)] =
      [Const.ByteString bs, .ByteString ByteArray.empty, .Bool true].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ hp]
  have hempty : ByteArray.empty.size = 0 := by simp [ByteArray.size, byteArray_empty_data]
  rcases hb with rfl | rfl
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max ByteArray.empty.size bs.size]
        (ByteArray.emptyWithCapacity (max ByteArray.empty.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00) |||
           (if i < bs.size then bs.get! i else 0x00))))))))) = _
    have hres : Id.run (forIn (m := Id) [:max ByteArray.empty.size bs.size]
        (ByteArray.emptyWithCapacity (max ByteArray.empty.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00) |||
           (if i < bs.size then bs.get! i else 0x00)))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, hempty, Nat.zero_max]
      have hm : List.map (fun i =>
          (if i < 0 then ByteArray.empty.get! i else 0x00) ||| (if i < bs.size then bs.get! i else 0x00))
          (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
        apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_zero_or]
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max ByteArray.empty.size bs.size]
        (ByteArray.emptyWithCapacity (max ByteArray.empty.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00) ^^^
           (if i < bs.size then bs.get! i else 0x00))))))))) = _
    have hres : Id.run (forIn (m := Id) [:max ByteArray.empty.size bs.size]
        (ByteArray.emptyWithCapacity (max ByteArray.empty.size bs.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00) ^^^
           (if i < bs.size then bs.get! i else 0x00)))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, hempty, Nat.zero_max]
      have hm : List.map (fun i =>
          (if i < 0 then ByteArray.empty.get! i else 0x00) ^^^ (if i < bs.size then bs.get! i else 0x00))
          (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
        apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_zero_xor]
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl

theorem eval_orXor_true_empty_right (b : BuiltinFun)
    (hb : b = .OrByteString ∨ b = .XorByteString)
    (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin b [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool true)] =
      some (.VCon (.ByteString bs)) := by
  have hp : evalBuiltinPassThrough b
      [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool true)] = none := by
    rcases hb with rfl | rfl <;> rfl
  rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs), .VCon (.Bool true)] =
      [Const.ByteString ByteArray.empty, .ByteString bs, .Bool true].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ hp]
  have hempty : ByteArray.empty.size = 0 := by simp [ByteArray.size, byteArray_empty_data]
  rcases hb with rfl | rfl
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max bs.size ByteArray.empty.size]
        (ByteArray.emptyWithCapacity (max bs.size ByteArray.empty.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0x00) |||
           (if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00))))))))) = _
    have hres : Id.run (forIn (m := Id) [:max bs.size ByteArray.empty.size]
        (ByteArray.emptyWithCapacity (max bs.size ByteArray.empty.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0x00) |||
           (if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00)))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, hempty, Nat.max_zero]
      have hm : List.map (fun i =>
          (if i < bs.size then bs.get! i else 0x00) ||| (if i < 0 then ByteArray.empty.get! i else 0x00))
          (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
        apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_or_zero]
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl
  · dsimp [evalBuiltinConst]; rw [if_pos (by simp [cByteStringOk_empty, hok])]; delta_suffix "bitwiseOp"
    change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max bs.size ByteArray.empty.size]
        (ByteArray.emptyWithCapacity (max bs.size ByteArray.empty.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0x00) ^^^
           (if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00))))))))) = _
    have hres : Id.run (forIn (m := Id) [:max bs.size ByteArray.empty.size]
        (ByteArray.emptyWithCapacity (max bs.size ByteArray.empty.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < bs.size then bs.get! i else 0x00) ^^^
           (if i < ByteArray.empty.size then ByteArray.empty.get! i else 0x00)))))) = bs := by
      apply ByteArray.ext
      rw [forIn_range_push_data, hempty, Nat.max_zero]
      have hm : List.map (fun i =>
          (if i < bs.size then bs.get! i else 0x00) ^^^ (if i < 0 then ByteArray.empty.get! i else 0x00))
          (List.range bs.size) = List.map (fun i => bs.get! i) (List.range bs.size) := by
        apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; simp [hi, uint8_xor_zero]
      rw [hm, byteArray_ext_range_get]
    rw [hres]; rfl

theorem eval_complementBS_step (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    let comp := Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
      (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))
    evalBuiltin .ComplementByteString [.VCon (.ByteString bs)] = some (.VCon (.ByteString comp)) ∧
      comp.size = bs.size ∧ cByteStringOk sv comp = true := by
  let comp := Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
    (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))
  have hsz : comp.size = bs.size := by
    simp only [comp, ByteArray.size, forIn_range_push_data, List.size_toArray, List.length_map,
      List.length_range]
  have hok' : cByteStringOk sv comp = true := by
    cases sv
    · rfl
    · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hok ⊢
      rw [hsz]; exact hok
  refine ⟨?_, hsz, hok'⟩
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos hok]
  delta_suffix "complementBS"
  rfl

theorem eval_xorByteString_false_complement (ba bb : ByteArray)
    (ha : cByteStringOk sv ba = true) (hb : cByteStringOk sv bb = true) :
    ∃ ba' bb' res,
      evalBuiltin .ComplementByteString [.VCon (.ByteString ba)] = some (.VCon (.ByteString ba')) ∧
      evalBuiltin .ComplementByteString [.VCon (.ByteString bb)] = some (.VCon (.ByteString bb')) ∧
      evalBuiltin .XorByteString [.VCon (.ByteString bb'), .VCon (.ByteString ba'), .VCon (.Bool false)] =
        some (.VCon (.ByteString res)) ∧
      evalBuiltin .XorByteString [.VCon (.ByteString bb), .VCon (.ByteString ba), .VCon (.Bool false)] =
        some (.VCon (.ByteString res)) := by
  obtain ⟨hca, hsza, hoka'⟩ := eval_complementBS_step ba ha
  obtain ⟨hcb, hszb, hokb'⟩ := eval_complementBS_step bb hb
  let ba' := Id.run (forIn (m := Id) [:ba.size] (ByteArray.emptyWithCapacity ba.size)
    (fun i acc => pure (.yield (acc.push (ba.get! i ^^^ 0xFF)))))
  let bb' := Id.run (forIn (m := Id) [:bb.size] (ByteArray.emptyWithCapacity bb.size)
    (fun i acc => pure (.yield (acc.push (bb.get! i ^^^ 0xFF)))))
  let res := Id.run (forIn (m := Id) [:min ba.size bb.size] (ByteArray.emptyWithCapacity (min ba.size bb.size))
    (fun i acc => pure (.yield (acc.push (ba.get! i ^^^ bb.get! i)))))
  refine ⟨ba', bb', res, hca, hcb, ?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString bb'), .VCon (.ByteString ba'), .VCon (.Bool false)] =
        [Const.ByteString bb', .ByteString ba', .Bool false].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hoka'' : cByteStringOk sv ba' = true := hoka'
    have hokb'' : cByteStringOk sv bb' = true := hokb'
    rw [if_pos (by simp [hoka'', hokb''])]
    delta_suffix "bitwiseOp"
    change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min ba'.size bb'.size]
        (ByteArray.emptyWithCapacity (min ba'.size bb'.size))
        (fun i acc => pure (.yield (acc.push (ba'.get! i ^^^ bb'.get! i)))))))) = _
    have hcompEq : Id.run (forIn (m := Id) [:min ba'.size bb'.size]
        (ByteArray.emptyWithCapacity (min ba'.size bb'.size))
        (fun i acc => pure (.yield (acc.push (ba'.get! i ^^^ bb'.get! i))))) = res := by
      apply ByteArray.ext
      dsimp only [res]
      rw [forIn_range_push_data, forIn_range_push_data, hsza, hszb]
      have hbaData : ba'.data = ((List.range ba.size).map (fun i => ba.get! i ^^^ 0xFF)).toArray :=
        forIn_range_push_data _ _
      have hbbData : bb'.data = ((List.range bb.size).map (fun i => bb.get! i ^^^ 0xFF)).toArray :=
        forIn_range_push_data _ _
      have hm : List.map (fun i => ba'.get! i ^^^ bb'.get! i) (List.range (min ba.size bb.size)) =
          List.map (fun i => ba.get! i ^^^ bb.get! i) (List.range (min ba.size bb.size)) := by
        apply List.map_congr_left
        intro i hi
        simp only [List.mem_range] at hi
        have ha' : ba'.get! i = ba.get! i ^^^ 0xFF := by
          change ba'.data[i]! = _
          have hl : i < ba'.data.size := by rw [hbaData, List.size_toArray, List.length_map, List.length_range]; omega
          rw [getElem!_pos ba'.data i hl]
          simp [hbaData]
        have hb' : bb'.get! i = bb.get! i ^^^ 0xFF := by
          change bb'.data[i]! = _
          have hl : i < bb'.data.size := by rw [hbbData, List.size_toArray, List.length_map, List.length_range]; omega
          rw [getElem!_pos bb'.data i hl]
          simp [hbbData]
        rw [ha', hb', uint8_xor_ff_xor_ff]
      rw [hm]
    rw [hcompEq]; rfl
  · rw [show [CekValue.VCon (.ByteString bb), .VCon (.ByteString ba), .VCon (.Bool false)] =
        [Const.ByteString bb, .ByteString ba, .Bool false].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [ha, hb])]
    delta_suffix "bitwiseOp"
    rfl

theorem eval_complement_replicateByte {n b : Int}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    ∃ bs bs',
      evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] = some (.VCon (.ByteString bs)) ∧
      evalBuiltin .ComplementByteString [.VCon (.ByteString bs)] = some (.VCon (.ByteString bs')) ∧
      evalBuiltin .ReplicateByte [.VCon (.Integer (255 - b)), .VCon (.Integer n)] = some (.VCon (.ByteString bs')) := by
  have hb' : word8Ok (255 - b) = true := by
    simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢; omega
  let bs := ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)
  let bs' := ByteArray.mk (Array.replicate n.toNat (255 - b).toNat.toUInt8)
  have hok : cByteStringOk sv bs = true := by
    apply cByteStringOk_of_size_le
    simp only [bs, ByteArray.size, Array.size_replicate, maxBoundByteString]; omega
  have hrep1 : evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] =
      some (.VCon (.ByteString bs)) := by
    rw [show [CekValue.VCon (.Integer b), .VCon (.Integer n)] =
        [Const.Integer b, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok b) = false := by simp [hb]; omega
    rw [if_neg (by simp [hcond])]; rfl
  have hrep2 : evalBuiltin .ReplicateByte [.VCon (.Integer (255 - b)), .VCon (.Integer n)] =
      some (.VCon (.ByteString bs')) := by
    rw [show [CekValue.VCon (.Integer (255 - b)), .VCon (.Integer n)] =
        [Const.Integer (255 - b), .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok (255 - b)) = false := by simp [hb']; omega
    rw [if_neg (by simp [hcond])]; rfl
  obtain ⟨hc, _, _⟩ := eval_complementBS_step bs hok
  have heq : Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
      (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF))))) = bs' := by
    apply ByteArray.ext
    rw [forIn_range_push_data]
    have hsz : bs.size = n.toNat := by simp [bs, ByteArray.size]
    rw [hsz]
    apply Array.toList_inj.mp
    simp only [bs', Array.toList_toArray, Array.toList_replicate]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hget : bs.get! i = b.toNat.toUInt8 := by
        change bs.data[i]! = _
        have hl : i < bs.data.size := by
          simp only [List.length_replicate] at h2
          simp only [bs, Array.size_replicate]; exact h2
        rw [getElem!_pos bs.data i hl]
        simp [bs]
      rw [hget, uint8_xor_ff_eq_sub hb]
  rw [heq] at hc
  exact ⟨bs, bs', hrep1, hc, hrep2⟩

/-! ## `shiftBS` & `rotateBS` mathematical lemmas (Rules 6–8) -/

omit sv in
private theorem natToBytesBE_size (len n : Nat) :
    (ByteArray.mk ((Array.range len).map fun i => (n / 256 ^ (len - 1 - i) % 256).toUInt8)).size = len := by
  simp [ByteArray.size]

omit sv in
private theorem bytesToNatBE_list_cons_init (init : Nat) (xs : List UInt8) :
    xs.foldl (fun acc b => acc * 256 + b.toNat) init =
      init * 256 ^ xs.length + xs.foldl (fun acc b => acc * 256 + b.toNat) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]
    rw [ih (init * 256 + x.toNat), ih x.toNat, Nat.pow_succ']
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

omit sv in
private theorem bytesToNatBE_list_append (xs ys : List UInt8) :
    (xs ++ ys).foldl (fun acc b => acc * 256 + b.toNat) 0 =
      xs.foldl (fun acc b => acc * 256 + b.toNat) 0 * 256 ^ ys.length +
      ys.foldl (fun acc b => acc * 256 + b.toNat) 0 := by
  rw [List.foldl_append, bytesToNatBE_list_cons_init]

omit sv in
private theorem bytesToNatBE_list_lt (xs : List UInt8) :
    xs.foldl (fun acc b => acc * 256 + b.toNat) 0 < 2 ^ (xs.length * 8) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]
    rw [bytesToNatBE_list_cons_init]
    have hx : x.toNat < 256 := UInt8.toNat_lt x
    have h256 : (256 : Nat) ^ xs.length = 2 ^ (xs.length * 8) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm]
    have hp : 2 ^ ((xs.length + 1) * 8) = 256 * 2 ^ (xs.length * 8) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide, Nat.mul_comm]
    rw [h256, hp]
    have h1 : x.toNat * 2 ^ (xs.length * 8) + xs.foldl (fun acc b => acc * 256 + b.toNat) 0 <
        x.toNat * 2 ^ (xs.length * 8) + 2 ^ (xs.length * 8) := Nat.add_lt_add_left ih _
    have h2 : x.toNat * 2 ^ (xs.length * 8) + 2 ^ (xs.length * 8) =
        (x.toNat + 1) * 2 ^ (xs.length * 8) := by rw [Nat.succ_mul]
    have h3 : (x.toNat + 1) * 2 ^ (xs.length * 8) ≤ 256 * 2 ^ (xs.length * 8) :=
      Nat.mul_le_mul_right _ hx
    omega

omit sv in
private theorem natToBytesBE_succ_toList (len n : Nat) :
    ((Array.range (len + 1)).map fun i => (n / 256 ^ (len + 1 - 1 - i) % 256).toUInt8).toList =
      ((Array.range len).map fun i => ((n / 256) / 256 ^ (len - 1 - i) % 256).toUInt8).toList ++
      [(n % 256).toUInt8] := by
  rw [Array.toList_map, Array.toList_map, Array.toList_range, Array.toList_range, List.range_succ,
    List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have hsub : len + 1 - 1 - i = (len - 1 - i) + 1 := by omega
    rw [hsub, Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm]
  · simp

omit sv in
private theorem bytesToNatBE_natToBytesBE_list (len n : Nat) :
    (((Array.range len).map fun i => (n / 256 ^ (len - 1 - i) % 256).toUInt8).foldl
      (fun acc b => acc * 256 + b.toNat) 0) = n % 2 ^ (len * 8) := by
  induction len generalizing n with
  | zero => simp [Array.range, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ len ih =>
    rw [← Array.foldl_toList, natToBytesBE_succ_toList, bytesToNatBE_list_append,
      Array.foldl_toList, ih (n / 256)]
    simp only [List.length_singleton, Nat.pow_one, List.foldl_cons, List.foldl_nil,
      Nat.zero_mul, Nat.zero_add, UInt8.toNat_ofNat']
    have hmod : (n % 256) % 2 ^ 8 = n % 256 := Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))
    rw [hmod]
    have hpow : 2 ^ ((len + 1) * 8) = 2 ^ (len * 8) * 256 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide]
    rw [hpow]
    let B := 2 ^ (len * 8)
    have hB : 0 < B := Nat.two_pow_pos (len * 8)
    have hlt : (n / 256) % B * 256 + n % 256 < B * 256 := by
      have ha : (n / 256) % B < B := Nat.mod_lt _ hB
      have hb : n % 256 < 256 := Nat.mod_lt _ (by decide)
      omega
    have h1 := Nat.div_add_mod (n / 256) B
    have h2 := Nat.div_add_mod n 256
    have hmul_eq : n = B * 256 * ((n / 256) / B) + ((n / 256) % B * 256 + n % 256) := by
      calc n = 256 * (n / 256) + n % 256 := h2.symm
        _ = 256 * (B * ((n / 256) / B) + (n / 256) % B) + n % 256 := by rw [h1]
        _ = B * 256 * ((n / 256) / B) + ((n / 256) % B * 256 + n % 256) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 B]; omega
    calc (n / 256) % B * 256 + n % 256
      _ = ((n / 256) % B * 256 + n % 256) % (B * 256) := (Nat.mod_eq_of_lt hlt).symm
      _ = (B * 256 * ((n / 256) / B) + ((n / 256) % B * 256 + n % 256)) % (B * 256) := by
          rw [Nat.mul_add_mod]
      _ = n % (B * 256) := by rw [← hmul_eq]

omit sv in
private theorem foldl_natToBytesBE_getElem (xs : List UInt8) :
    ∀ i (hi : i < xs.length),
      ((xs.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0) / 256 ^ (xs.length - 1 - i) % 256).toUInt8 = xs[i] := by
  induction xs with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    intro i hi
    simp only [List.length_cons, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    rw [bytesToNatBE_list_cons_init]
    have hx : x.toNat < 256 := UInt8.toNat_lt x
    have hlt := bytesToNatBE_list_lt xs
    have h256 : (256 : Nat) ^ xs.length = 2 ^ (xs.length * 8) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm]
    rw [← h256] at hlt
    cases i with
    | zero =>
      simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getElem_cons_zero]
      have hdiv : (x.toNat * 256 ^ xs.length + xs.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0) /
          256 ^ xs.length = x.toNat := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv, Nat.mod_eq_of_lt hx]
      exact UInt8.ofNat_toNat
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have hi' : i' < xs.length := by simp only [List.length_cons] at hi; omega
      have hsub : xs.length + 1 - 1 - (i' + 1) = xs.length - 1 - i' := by omega
      rw [hsub]
      have hsplit : xs.length = (xs.length - 1 - i') + (i' + 1) := by omega
      have hmul : (x.toNat * 256 ^ xs.length + xs.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0) /
          256 ^ (xs.length - 1 - i') =
          x.toNat * 256 ^ (i' + 1) +
            xs.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0 / 256 ^ (xs.length - 1 - i') := by
        have hmul_pow : x.toNat * 256 ^ xs.length =
            256 ^ (xs.length - 1 - i') * (x.toNat * 256 ^ (i' + 1)) := by
          calc x.toNat * 256 ^ xs.length
            _ = x.toNat * 256 ^ ((xs.length - 1 - i') + (i' + 1)) := by rw [← hsplit]
            _ = x.toNat * (256 ^ (xs.length - 1 - i') * 256 ^ (i' + 1)) := by rw [Nat.pow_add]
            _ = 256 ^ (xs.length - 1 - i') * (x.toNat * 256 ^ (i' + 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm x.toNat _, Nat.mul_assoc]
        rw [hmul_pow, Nat.mul_add_div (Nat.pow_pos (by decide))]
      rw [hmul, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 256, Nat.mul_add_mod]
      exact ih i' hi'

omit sv in
private theorem foldl_natToBytesBE_eq_self' (xs : List UInt8) :
    ((Array.range xs.length).map fun i =>
        ((xs.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) 0) / 256 ^ (xs.length - 1 - i) % 256).toUInt8).toList =
      xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [Array.toList_map, Array.toList_range, List.getElem_map, List.getElem_range]
    exact foldl_natToBytesBE_getElem xs i h2

omit sv in
private theorem natToBytesBE_ext_mod (len a b : Nat) (h : a % 2 ^ (len * 8) = b % 2 ^ (len * 8)) :
    ByteArray.mk ((Array.range len).map fun i => (a / 256 ^ (len - 1 - i) % 256).toUInt8) =
      ByteArray.mk ((Array.range len).map fun i => (b / 256 ^ (len - 1 - i) % 256).toUInt8) := by
  have h1 := foldl_natToBytesBE_eq_self'
    ((Array.range len).map fun i => (a / 256 ^ (len - 1 - i) % 256).toUInt8).toList
  have h2 := foldl_natToBytesBE_eq_self'
    ((Array.range len).map fun i => (b / 256 ^ (len - 1 - i) % 256).toUInt8).toList
  have ha_val := bytesToNatBE_natToBytesBE_list len a
  have hb_val := bytesToNatBE_natToBytesBE_list len b
  rw [← Array.foldl_toList] at ha_val hb_val
  rw [Array.length_toList, Array.size_map, Array.size_range, ha_val] at h1
  rw [Array.length_toList, Array.size_map, Array.size_range, hb_val] at h2
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [← h1, ← h2, h]

omit sv in
private theorem natToBytesBE_zero (len : Nat) :
    ByteArray.mk ((Array.range len).map fun i => (0 / 256 ^ (len - 1 - i) % 256).toUInt8) =
      ByteArray.mk (Array.replicate len 0) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Nat.zero_div, Nat.zero_mod, Array.toList_map, Array.toList_range,
    Array.toList_replicate]
  change List.map (fun _ => (0 : UInt8)) (List.range len) = List.replicate len 0
  rw [List.map_const', List.length_range]

omit sv in
private theorem mod_pow_two_testBit (x L i : Nat) :
    (x % 2 ^ L).testBit i = (decide (i < L) && x.testBit i) :=
  Nat.testBit_mod_two_pow x L i

omit sv in
private theorem rotNat_testBit (v L k i : Nat) (hv : v < 2 ^ L) (hk : k < L) (hi : i < L) :
    (((v <<< k) ||| (v >>> (L - k))) % 2 ^ L).testBit i =
      v.testBit ((i + L - k) % L) := by
  rw [mod_pow_two_testBit]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hge : k ≤ i
  · have h1 : decide (k ≤ i) = true := decide_eq_true hge
    have hmod : (i + L - k) % L = i - k := by
      have : i + L - k = (i - k) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hhi : L - k + i ≥ L := by omega
    have hv_zero : v.testBit (L - k + i) = false := Nat.testBit_lt_two_pow (by
      calc v < 2 ^ L := hv
        _ ≤ 2 ^ (L - k + i) := Nat.pow_le_pow_right (by decide) hhi)
    simp only [h1, decide_true, Bool.true_and]
    rw [hv_zero, Bool.or_false, hmod]
  · have h1 : decide (k ≤ i) = false := decide_eq_false hge
    have hmod : (i + L - k) % L = L - k + i := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [h1, Bool.false_and, Bool.false_or, hmod]

omit sv in
private theorem rotNat_compose (v L k1 k2 : Nat) (hv : v < 2 ^ L) (hk1 : k1 < L) (hk2 : k2 < L) :
    (((((v <<< k1) ||| (v >>> (L - k1))) % 2 ^ L) <<< k2) |||
      ((((v <<< k1) ||| (v >>> (L - k1))) % 2 ^ L) >>> (L - k2))) % 2 ^ L =
    ((v <<< ((k1 + k2) % L)) ||| (v >>> (L - ((k1 + k2) % L)))) % 2 ^ L := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · have hv1 : ((v <<< k1) ||| (v >>> (L - k1))) % 2 ^ L < 2 ^ L :=
      Nat.mod_lt _ (Nat.two_pow_pos L)
    rw [rotNat_testBit _ L k2 i hv1 hk2 hi]
    have hidx : (i + L - k2) % L < L := Nat.mod_lt _ (by omega)
    rw [rotNat_testBit v L k1 _ hv hk1 hidx]
    rw [rotNat_testBit v L ((k1 + k2) % L) i hv (Nat.mod_lt _ (by omega)) hi]
    congr 1
    have h_lhs : ((i + L - k2) % L + L - k1) % L = (i + 2 * L - (k1 + k2)) % L := by
      have hsub1 : (i + L - k2) % L + L - k1 = ((i + L - k2) % L + (L - k1)) := by omega
      rw [hsub1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : i + L - k2 + (L - k1) = i + 2 * L - (k1 + k2) := by omega
      rw [this]
    have h_rhs : (i + L - (k1 + k2) % L) % L = (i + 2 * L - (k1 + k2)) % L := by
      by_cases hsum : k1 + k2 < L
      · rw [Nat.mod_eq_of_lt hsum]
        have : i + 2 * L - (k1 + k2) = (i + L - (k1 + k2)) + L := by omega
        rw [this, Nat.add_mod_right]
      · have hmod : (k1 + k2) % L = k1 + k2 - L := by
          have hsub : k1 + k2 - L < L := by omega
          calc (k1 + k2) % L = ((k1 + k2 - L) + L) % L := by congr 1; omega
            _ = (k1 + k2 - L) % L := Nat.add_mod_right _ _
            _ = k1 + k2 - L := Nat.mod_eq_of_lt hsub
        rw [hmod]
        have : i + L - (k1 + k2 - L) = i + 2 * L - (k1 + k2) := by omega
        rw [this]
    rw [h_lhs, h_rhs]
  · have hlt1 : (((((v <<< k1) ||| (v >>> (L - k1))) % 2 ^ L) <<< k2) |||
        ((((v <<< k1) ||| (v >>> (L - k1))) % 2 ^ L) >>> (L - k2))) % 2 ^ L < 2 ^ L :=
      Nat.mod_lt _ (Nat.two_pow_pos L)
    have hlt2 : ((v <<< ((k1 + k2) % L)) ||| (v >>> (L - ((k1 + k2) % L)))) % 2 ^ L < 2 ^ L :=
      Nat.mod_lt _ (Nat.two_pow_pos L)
    have hb : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hb),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hb)]

omit sv in
private theorem int_emod_toNat_add (n m : Int) (L : Nat) (hL : 0 < L) :
    ((n % (L : Int)).toNat + (m % (L : Int)).toNat) % L = ((n + m) % (L : Int)).toNat := by
  have hn0 : 0 ≤ n % (L : Int) := Int.emod_nonneg n (by omega)
  have hm0 : 0 ≤ m % (L : Int) := Int.emod_nonneg m (by omega)
  have hnm0 : 0 ≤ (n + m) % (L : Int) := Int.emod_nonneg (n + m) (by omega)
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg hn0, Int.toNat_of_nonneg hm0,
    ← Int.add_emod, Int.toNat_of_nonneg hnm0]

omit sv in
private theorem shiftLeft_mod_compose (v L a b : Nat) :
    (((v <<< a) % 2 ^ L) <<< b) % 2 ^ L = (v <<< (a + b)) % 2 ^ L := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mod_pow_two_testBit, mod_pow_two_testBit]
  by_cases hi : i < L
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases hbi : b ≤ i
    · have h1 : decide (b ≤ i) = true := decide_eq_true hbi
      have hlt : i - b < L := by omega
      rw [h1, Bool.true_and, mod_pow_two_testBit]
      simp only [hlt, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
      by_cases hai : a ≤ i - b
      · have h2 : decide (a ≤ i - b) = true := decide_eq_true hai
        have h3 : decide (a + b ≤ i) = true := decide_eq_true (by omega)
        rw [h2, h3, Bool.true_and, Bool.true_and]
        congr 1; omega
      · have h2 : decide (a ≤ i - b) = false := decide_eq_false hai
        have h3 : decide (a + b ≤ i) = false := decide_eq_false (by omega)
        rw [h2, h3, Bool.false_and, Bool.false_and]
    · have h1 : decide (b ≤ i) = false := decide_eq_false hbi
      have h3 : decide (a + b ≤ i) = false := decide_eq_false (by omega)
      rw [h1, h3, Bool.false_and, Bool.false_and]
  · simp [hi]

omit sv in
private theorem shiftLeft_ge_mod_zero (v L a : Nat) (h : L ≤ a) :
    (v <<< a) % 2 ^ L = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mod_pow_two_testBit, Nat.zero_testBit]
  by_cases hi : i < L
  · have hnot : ¬ (a ≤ i) := by omega
    simp [hi, Nat.testBit_shiftLeft, hnot]
  · simp [hi]

theorem eval_shiftBS_size (bs : ByteArray) (n : Int) (hok : int64Ok n = true) :
    ∃ r, evalBuiltin .ShiftByteString [.VCon (.Integer n), .VCon (.ByteString bs)] =
        some (.VCon (.ByteString r)) ∧ r.size = bs.size := by
  rw [show [CekValue.VCon (.Integer n), .VCon (.ByteString bs)] =
      [Const.Integer n, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  delta_suffix "shiftBS"
  refine ⟨_, rfl, ?_⟩
  dsimp only
  split
  · rfl
  · split
    · simp [ByteArray.size]
    · delta_suffix "natToBytesBE"; exact natToBytesBE_size _ _

theorem eval_rotateBS_size (bs : ByteArray) (n : Int) (hok : int64Ok n = true) :
    ∃ r, evalBuiltin .RotateByteString [.VCon (.Integer n), .VCon (.ByteString bs)] =
        some (.VCon (.ByteString r)) ∧ r.size = bs.size := by
  rw [show [CekValue.VCon (.Integer n), .VCon (.ByteString bs)] =
      [Const.Integer n, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  delta_suffix "rotateBS"
  refine ⟨_, rfl, ?_⟩
  dsimp only
  split
  · rfl
  · split
    · rfl
    · delta_suffix "natToBytesBE"; exact natToBytesBE_size _ _

theorem eval_rotateBS_compose (bs : ByteArray) {n m : Int}
    (hn : int64Ok n = true) (hm : int64Ok m = true) (hnm : int64Ok (n + m) = true) :
    ∃ r₁ r₂,
      evalBuiltin .RotateByteString [.VCon (.Integer n), .VCon (.ByteString bs)] =
        some (.VCon (.ByteString r₁)) ∧
      evalBuiltin .RotateByteString [.VCon (.Integer m), .VCon (.ByteString r₁)] =
        some (.VCon (.ByteString r₂)) ∧
      (n + m = 0 → r₂ = bs) ∧
      (n + m ≠ 0 →
        evalBuiltin .RotateByteString [.VCon (.Integer (n + m)), .VCon (.ByteString bs)] =
          some (.VCon (.ByteString r₂))) := by
  rw [show [CekValue.VCon (.Integer n), .VCon (.ByteString bs)] =
      [Const.Integer n, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hn])]
  have hres2 : ∀ x : ByteArray,
      evalBuiltin .RotateByteString [.VCon (.Integer m), .VCon (.ByteString x)] =
        (evalBuiltinConst .RotateByteString [.Integer m, .ByteString x]).map CekValue.VCon := fun x => by
    rw [show [CekValue.VCon (.Integer m), .VCon (.ByteString x)] =
        [Const.Integer m, .ByteString x].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  delta_suffix "rotateBS"
  dsimp only
  by_cases hzero : bs.size = 0
  · refine ⟨bs, bs, ?_, ?_, fun _ => rfl, fun _ => ?_⟩
    · simp [hzero]
    · rw [hres2 bs]; dsimp [evalBuiltinConst]; rw [if_pos (by simp [hm])]
      delta_suffix "rotateBS"; simp [hzero]
    · rw [show [CekValue.VCon (.Integer (n + m)), .VCon (.ByteString bs)] =
          [Const.Integer (n + m), .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hnm])]; delta_suffix "rotateBS"; simp [hzero]
  · have hpos : 0 < bs.size := Nat.pos_of_ne_zero hzero
    have hLpos : 0 < bs.size * 8 := by omega
    let L := bs.size * 8
    let k1 := (n % (L : Int)).toNat
    let k2 := (m % (L : Int)).toNat
    have hk1_lt : k1 < L := by
      have h1 : (n % (L : Int)) < L := Int.emod_lt_of_pos n (by omega)
      have h2 : 0 ≤ n % (L : Int) := Int.emod_nonneg n (by omega)
      omega
    have hk2_lt : k2 < L := by
      have h1 : (m % (L : Int)) < L := Int.emod_lt_of_pos m (by omega)
      have h2 : 0 ≤ m % (L : Int) := Int.emod_nonneg m (by omega)
      omega
    have hrot_step : ∀ (x : ByteArray) (j : Int), x.size = bs.size →
        (if (x.size == 0) = true then x
         else if ((j % ((x.size * 8 : Nat) : Int)).toNat == 0) = true then x
         else ByteArray.mk ((Array.range x.size).map fun i =>
           (((x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< (j % ((x.size * 8 : Nat) : Int)).toNat |||
              x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> (x.size * 8 - (j % ((x.size * 8 : Nat) : Int)).toNat)) % 2 ^ (x.size * 8))
             / 256 ^ (x.size - 1 - i) % 256).toUInt8)) =
        ByteArray.mk ((Array.range bs.size).map fun i =>
          (((x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< (j % (L : Int)).toNat |||
             x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> (L - (j % (L : Int)).toNat)) % 2 ^ L)
            / 256 ^ (bs.size - 1 - i) % 256).toUInt8) := by
      intro x j hxsz
      rw [hxsz]
      simp only [show (bs.size == 0) = false from beq_false_of_ne hzero, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hk0
        have hk0' : (j % (L : Int)).toNat = 0 := by simpa using hk0
        rw [hk0', Nat.sub_zero, Nat.shiftLeft_zero]
        have hvlt := bytesToNatBE_list_lt x.data.toList
        simp only [Array.length_toList] at hvlt
        have hxsz' : x.data.size = bs.size := hxsz
        rw [hxsz'] at hvlt
        have hr0 : x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> L = 0 := by
          rw [← Array.foldl_toList, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hvlt]
        rw [hr0, Nat.or_zero]
        rw [show x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 % 2 ^ L =
            x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 by
          rw [← Array.foldl_toList]; exact Nat.mod_eq_of_lt hvlt]
        apply ByteArray.ext; apply Array.toList_inj.mp
        have hself := foldl_natToBytesBE_eq_self' x.data.toList
        simp only [Array.length_toList] at hself
        rw [hxsz', Array.foldl_toList] at hself
        exact hself.symm
      · rfl
    let v := bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0
    have hvlt : v < 2 ^ L := by
      have h := bytesToNatBE_list_lt bs.data.toList
      simpa [v, L, Array.foldl_toList] using h
    let r₁ := ByteArray.mk ((Array.range bs.size).map fun i =>
      (((v <<< k1 ||| v >>> (L - k1)) % 2 ^ L) / 256 ^ (bs.size - 1 - i) % 256).toUInt8)
    have hr₁_sz : r₁.size = bs.size := natToBytesBE_size _ _
    have hr₁_val : r₁.data.foldl (fun acc b => acc * 256 + b.toNat) 0 =
        (v <<< k1 ||| v >>> (L - k1)) % 2 ^ L := by
      have h := bytesToNatBE_natToBytesBE_list bs.size ((v <<< k1 ||| v >>> (L - k1)) % 2 ^ L)
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))] at h
      exact h
    let r₂ := ByteArray.mk ((Array.range bs.size).map fun i =>
      (((v <<< ((n + m) % (L : Int)).toNat ||| v >>> (L - ((n + m) % (L : Int)).toNat)) % 2 ^ L)
        / 256 ^ (bs.size - 1 - i) % 256).toUInt8)
    have hcomp : ByteArray.mk ((Array.range bs.size).map fun i =>
        (((r₁.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< k2 |||
           r₁.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> (L - k2)) % 2 ^ L)
          / 256 ^ (bs.size - 1 - i) % 256).toUInt8) = r₂ := by
      rw [hr₁_val]
      apply natToBytesBE_ext_mod
      rw [Nat.mod_mod, Nat.mod_mod, rotNat_compose v L k1 k2 hvlt hk1_lt hk2_lt,
        int_emod_toNat_add n m L hLpos]
    refine ⟨r₁, r₂, ?_, ?_, ?_, ?_⟩
    · dsimp only
      delta_suffix "bytesToNatBE"; delta_suffix "natToBytesBE"
      rw [hrot_step bs n rfl]
      rfl
    · rw [hres2 r₁]; dsimp [evalBuiltinConst]; rw [if_pos (by simp [hm])]
      delta_suffix "rotateBS"; dsimp only; delta_suffix "bytesToNatBE"; delta_suffix "natToBytesBE"
      rw [hrot_step r₁ m hr₁_sz, hcomp]
      rfl
    · intro h0
      have hk0 : ((n + m) % (L : Int)).toNat = 0 := by rw [h0]; simp
      simp only [r₂, hk0, Nat.sub_zero, Nat.shiftLeft_zero]
      have hr0 : v >>> L = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hvlt]
      rw [hr0, Nat.or_zero, Nat.mod_eq_of_lt hvlt]
      apply ByteArray.ext; apply Array.toList_inj.mp
      have hself := foldl_natToBytesBE_eq_self' bs.data.toList
      simpa [v, Array.foldl_toList] using hself
    · intro _
      rw [show [CekValue.VCon (.Integer (n + m)), .VCon (.ByteString bs)] =
          [Const.Integer (n + m), .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hnm])]
      delta_suffix "rotateBS"; dsimp only; delta_suffix "bytesToNatBE"; delta_suffix "natToBytesBE"
      rw [hrot_step bs (n + m) rfl]
      rfl

theorem eval_shiftBS_compose (bs : ByteArray) {n m : Int}
    (hn : int64Ok n = true) (hm : int64Ok m = true) (hnm : int64Ok (n + m) = true)
    (hsign : (0 ≤ n ∧ 0 ≤ m) ∨ (n ≤ 0 ∧ m ≤ 0)) :
    ∃ r₁ r₂,
      evalBuiltin .ShiftByteString [.VCon (.Integer n), .VCon (.ByteString bs)] =
        some (.VCon (.ByteString r₁)) ∧
      evalBuiltin .ShiftByteString [.VCon (.Integer m), .VCon (.ByteString r₁)] =
        some (.VCon (.ByteString r₂)) ∧
      evalBuiltin .ShiftByteString [.VCon (.Integer (n + m)), .VCon (.ByteString bs)] =
        some (.VCon (.ByteString r₂)) := by
  have eval_at : ∀ (x : ByteArray) (k : Int), int64Ok k = true →
      ∃ r, evalBuiltin .ShiftByteString [.VCon (.Integer k), .VCon (.ByteString x)] =
          some (.VCon (.ByteString r)) ∧
        r = (if x.size == 0 then x
             else if k ≥ 0 then
               ByteArray.mk ((Array.range x.size).map fun i =>
                 (((x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< k.toNat) % 2 ^ (x.size * 8))
                   / 256 ^ (x.size - 1 - i) % 256).toUInt8)
             else
               ByteArray.mk ((Array.range x.size).map fun i =>
                 ((x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> k.natAbs)
                   / 256 ^ (x.size - 1 - i) % 256).toUInt8)) := by
    intro x k hk
    rw [show [CekValue.VCon (.Integer k), .VCon (.ByteString x)] =
        [Const.Integer k, .ByteString x].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos (by simp [hk])]
    delta_suffix "shiftBS"; delta_suffix "bytesToNatBE"; delta_suffix "natToBytesBE"
    refine ⟨_, rfl, ?_⟩
    dsimp only
    by_cases hxz : x.size = 0
    · simp [hxz]
    · simp only [show (x.size == 0) = false from beq_false_of_ne hxz, Bool.false_eq_true, Bool.false_or]
      have hxlt : x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 < 2 ^ (x.size * 8) := by
        simpa [Array.foldl_toList] using bytesToNatBE_list_lt x.data.toList
      by_cases hk0 : k = 0
      · subst hk0
        simp only [beq_self_eq_true, ↓reduceIte, ge_iff_le, Int.le_refl, Int.toNat_zero, Nat.shiftLeft_zero]
        rw [Nat.mod_eq_of_lt hxlt]
        apply ByteArray.ext; apply Array.toList_inj.mp
        have hself := foldl_natToBytesBE_eq_self' x.data.toList
        simp only [Array.length_toList] at hself
        rw [Array.foldl_toList] at hself
        exact hself.symm
      · simp only [show (k == 0) = false from beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hge : k ≥ 0
        · have hkpos : 0 < k := by omega
          simp only [hge, ↓reduceIte, gt_iff_lt, hkpos]
          split
          · rename_i hbig
            have hnat : x.size * 8 ≤ k.toNat := by omega
            rw [shiftLeft_ge_mod_zero _ _ _ hnat, natToBytesBE_zero]
          · rfl
        · have hkneg : ¬ (0 < k) := by omega
          simp only [hge, ↓reduceIte, gt_iff_lt, hkneg]
          split
          · rename_i hbig
            have hlt0 : x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 < 2 ^ k.natAbs :=
              Nat.lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide) hbig)
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt0, natToBytesBE_zero]
          · rfl
  obtain ⟨r₁, hr₁, hr₁eq⟩ := eval_at bs n hn
  obtain ⟨r₂, hr₂, hr₂eq⟩ := eval_at r₁ m hm
  obtain ⟨r₃, hr₃, hr₃eq⟩ := eval_at bs (n + m) hnm
  have hr23 : r₂ = r₃ := by
    by_cases hsz : bs.size = 0
    · simp only [hsz, beq_self_eq_true, ↓reduceIte] at hr₁eq
      subst hr₁eq
      simp only [hsz, beq_self_eq_true, ↓reduceIte] at hr₂eq hr₃eq
      rw [hr₂eq, hr₃eq]
    · have hszb : (bs.size == 0) = false := beq_false_of_ne hsz
      have hr₁sz : r₁.size = bs.size := by
        rw [hr₁eq, if_neg (by simp [hszb])]
        split <;> exact natToBytesBE_size _ _
      have hr₁szb : (r₁.size == 0) = false := by rw [hr₁sz]; exact hszb
      rw [if_neg (by simp [hszb])] at hr₁eq hr₃eq
      rw [if_neg (by simp [hr₁szb])] at hr₂eq
      rcases hsign with ⟨hn0, hm0⟩ | ⟨hn0, hm0⟩
      · have hnm0 : n + m ≥ 0 := by omega
        rw [if_pos hn0] at hr₁eq
        rw [if_pos hm0] at hr₂eq
        rw [if_pos hnm0] at hr₃eq
        rw [hr₂eq, hr₃eq, hr₁sz]
        have hr₁val : r₁.data.foldl (fun acc b => acc * 256 + b.toNat) 0 =
            (bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< n.toNat) % 2 ^ (bs.size * 8) := by
          rw [hr₁eq]
          have h := bytesToNatBE_natToBytesBE_list bs.size
            ((bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< n.toNat) % 2 ^ (bs.size * 8))
          rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))] at h
          exact h
        rw [hr₁val]
        apply natToBytesBE_ext_mod
        rw [Nat.mod_mod, Nat.mod_mod, shiftLeft_mod_compose, show (n + m).toNat = n.toNat + m.toNat by omega]
      · have hlt_or : ∀ (x : ByteArray) (k : Int),
            x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 < 2 ^ (x.size * 8) → k ≤ 0 →
            (if k ≥ 0 then
              ByteArray.mk ((Array.range x.size).map fun i =>
                (((x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< k.toNat) % 2 ^ (x.size * 8))
                  / 256 ^ (x.size - 1 - i) % 256).toUInt8)
            else ByteArray.mk ((Array.range x.size).map fun i =>
                ((x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> k.natAbs)
                  / 256 ^ (x.size - 1 - i) % 256).toUInt8)) =
            ByteArray.mk ((Array.range x.size).map fun i =>
                ((x.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> k.natAbs)
                  / 256 ^ (x.size - 1 - i) % 256).toUInt8) := by
          intro x k hxlt hk
          split
          · have hk0 : k = 0 := by omega
            subst hk0
            simp [Nat.mod_eq_of_lt hxlt]
          · rfl
        have hvlt : bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 < 2 ^ (bs.size * 8) := by
          simpa [Array.foldl_toList] using bytesToNatBE_list_lt bs.data.toList
        have hr₁lt : r₁.data.foldl (fun acc b => acc * 256 + b.toNat) 0 < 2 ^ (r₁.size * 8) := by
          simpa [Array.foldl_toList] using bytesToNatBE_list_lt r₁.data.toList
        rw [hlt_or bs n hvlt hn0] at hr₁eq
        rw [hlt_or r₁ m hr₁lt hm0, hr₁sz] at hr₂eq
        rw [hlt_or bs (n + m) hvlt (by omega)] at hr₃eq
        rw [hr₂eq, hr₃eq]
        have hr₁val : r₁.data.foldl (fun acc b => acc * 256 + b.toNat) 0 =
            (bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> n.natAbs) % 2 ^ (bs.size * 8) := by
          rw [hr₁eq]
          have h := bytesToNatBE_natToBytesBE_list bs.size
            (bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> n.natAbs)
          exact h
        have hsh_lt : bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> n.natAbs < 2 ^ (bs.size * 8) := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hvlt
        rw [hr₁val, Nat.mod_eq_of_lt hsh_lt, ← Nat.shiftRight_add,
          show n.natAbs + m.natAbs = (n + m).natAbs by omega]
  subst hr23
  exact ⟨r₁, r₂, hr₁, hr₂, hr₃⟩

/-! ## `countSetBitsBS`, `findFirstSetBitBS`, `WriteBits` lemmas (Rules 9–10) -/

omit sv in
private theorem countSetBits_go_zero (pop : UInt8 → Nat) (hpop0 : pop 0 = 0)
    (go : ByteArray → Nat → Nat → Nat)
    (hgo : ∀ bs i acc, go bs i acc = if i >= bs.size then acc else go bs (i + 1) (acc + pop (bs.get! i)))
    (bs : ByteArray) (hzero : ∀ j, j < bs.size → bs.get! j = 0) :
    ∀ k i acc, bs.size - i ≤ k → go bs i acc = acc := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    rw [hgo]
    have hge : i >= bs.size := by omega
    simp [hge]
  | succ k ih =>
    intro i acc hk
    rw [hgo]
    by_cases hge : i >= bs.size
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have hi : i < bs.size := by omega
      rw [hzero i hi, hpop0, Nat.add_zero]
      exact ih (i + 1) acc (by omega)

omit sv in
private theorem findFirstSetBit_go_zero (go : ByteArray → Nat → Nat → Int)
    (hgo : ∀ bs bitIdx totalBits, go bs bitIdx totalBits =
      if bitIdx >= totalBits then -1
      else
        let byteIdx := bs.size - 1 - bitIdx / 8
        let bitInByte := bitIdx % 8
        let byte := bs.get! byteIdx
        let mask : UInt8 := 1 <<< bitInByte.toUInt8
        if (byte &&& mask) != 0 then Int.ofNat bitIdx
        else go bs (bitIdx + 1) totalBits)
    (bs : ByteArray) (hzero : ∀ j, j < bs.size → bs.get! j = 0) (hpos : 0 < bs.size) :
    ∀ k bitIdx, bs.size * 8 - bitIdx ≤ k → go bs bitIdx (bs.size * 8) = -1 := by
  intro k
  induction k with
  | zero =>
    intro bitIdx hk
    rw [hgo]
    have hge : bitIdx >= bs.size * 8 := by omega
    simp [hge]
  | succ k ih =>
    intro bitIdx hk
    rw [hgo]
    by_cases hge : bitIdx >= bs.size * 8
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have hlt : bs.size - 1 - bitIdx / 8 < bs.size := by omega
      rw [hzero _ hlt]
      have hand : ((0 : UInt8) &&& ((1 : UInt8) <<< (bitIdx % 8).toUInt8)) = 0 := by
        apply UInt8.toBitVec_inj.mp; change 0#8 &&& _ = 0#8; exact BitVec.zero_and
      simp only [hand, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (bitIdx + 1) (by omega)

theorem eval_countSetBits_replicate_zero {n : Int} (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) :
    ∃ bs,
      evalBuiltin .ReplicateByte [.VCon (.Integer 0), .VCon (.Integer n)] = some (.VCon (.ByteString bs)) ∧
      evalBuiltin .CountSetBits [.VCon (.ByteString bs)] = some (.VCon (.Integer 0)) := by
  let bs := ByteArray.mk (Array.replicate n.toNat (0 : UInt8))
  have hok : cByteStringOk sv bs = true := by
    apply cByteStringOk_of_size_le
    simp only [bs, ByteArray.size, Array.size_replicate, maxBoundByteString]; omega
  refine ⟨bs, ?_, ?_⟩
  · rw [show [CekValue.VCon (.Integer 0), .VCon (.Integer n)] =
        [Const.Integer 0, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok 0) = false := by
      simp [show word8Ok 0 = true from rfl]; omega
    rw [if_neg (by simp [hcond])]; rfl
  · rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos hok]
    delta_suffix "countSetBitsBS"
    have hzero : ∀ j, j < bs.size → bs.get! j = 0 := by
      intro j hj
      change bs.data[j]! = 0
      have hl : j < bs.data.size := hj
      rw [getElem!_pos bs.data j hl]
      simp [bs]
    let pop : UInt8 → Nat := fun b =>
      (if b &&& 1 != 0 then 1 else 0) + (if b &&& 2 != 0 then 1 else 0) +
      (if b &&& 4 != 0 then 1 else 0) + (if b &&& 8 != 0 then 1 else 0) +
      (if b &&& 16 != 0 then 1 else 0) + (if b &&& 32 != 0 then 1 else 0) +
      (if b &&& 64 != 0 then 1 else 0) + (if b &&& 128 != 0 then 1 else 0)
    exact congrArg (fun z => some (CekValue.VCon (Const.Integer (Int.ofNat z))))
      (countSetBits_go_zero pop (by decide) _
        (fun b i a => by rw_private_eq_def "countSetBitsBS.go"; delta_suffix "popcount8"; rfl)
        bs hzero bs.size 0 0 (by omega))

theorem eval_findFirstSetBit_replicate_zero {n : Int} (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) :
    ∃ bs,
      evalBuiltin .ReplicateByte [.VCon (.Integer 0), .VCon (.Integer n)] = some (.VCon (.ByteString bs)) ∧
      evalBuiltin .FindFirstSetBit [.VCon (.ByteString bs)] = some (.VCon (.Integer (-1))) := by
  let bs := ByteArray.mk (Array.replicate n.toNat (0 : UInt8))
  have hok : cByteStringOk sv bs = true := by
    apply cByteStringOk_of_size_le
    simp only [bs, ByteArray.size, Array.size_replicate, maxBoundByteString]; omega
  refine ⟨bs, ?_, ?_⟩
  · rw [show [CekValue.VCon (.Integer 0), .VCon (.Integer n)] =
        [Const.Integer 0, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok 0) = false := by
      simp [show word8Ok 0 = true from rfl]; omega
    rw [if_neg (by simp [hcond])]; rfl
  · rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos hok]
    delta_suffix "findFirstSetBitBS"
    by_cases hsz : bs.size = 0
    · rw_private_eq_def "findFirstSetBitBS.go"
      rw [hsz]
      rfl
    · have hzero : ∀ j, j < bs.size → bs.get! j = 0 := by
        intro j hj
        change bs.data[j]! = 0
        have hl : j < bs.data.size := hj
        rw [getElem!_pos bs.data j hl]
        simp [bs]
      exact congrArg (fun z => some (CekValue.VCon (Const.Integer z)))
        (findFirstSetBit_go_zero _ (fun b bit tot => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
          bs hzero (Nat.pos_of_ne_zero hsz) (bs.size * 8) 0 (by omega))

theorem eval_writeBits_empty (bs : ByteArray) (hbs : bs.size ≤ 4096) (val : Bool) :
    evalBuiltin .WriteBits
        [.VCon (.Bool val), .VCon (.ConstList (.AtomicType .TypeInteger) []), .VCon (.ByteString bs)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.Bool val), .VCon (.ConstList (.AtomicType .TypeInteger) []), .VCon (.ByteString bs)] =
      [Const.Bool val, .ConstList (.AtomicType .TypeInteger) [], .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hcond : (decide (BuiltinType.AtomicType AtomicType.TypeInteger = .AtomicType .TypeInteger) &&
      (!sv.ensurable || decide (bs.size ≤ 4096))) = true := by
    cases sv <;> simp [SemVariant.ensurable, hbs]
  rw [if_pos hcond]
  delta_suffix "constListToInts"
  dsimp only
  delta_suffix "writeBitsHelper"
  rfl

/-! ## `intToBytesBE`, `integerToBS`, `bytesToIntBE`, `bytesToIntLE` lemmas (Rules 10 & 11) -/

omit sv in
private theorem reverseBA_toList (bs : ByteArray) :
    (Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
      (fun i acc => pure (.yield (acc.push (bs.get! (bs.size - 1 - i))))))).data.toList =
      bs.data.toList.reverse := by
  rw [forIn_range_push_data]
  simp only [List.toList_toArray]
  apply List.ext_getElem
  · simp [ByteArray.size]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
    have hlen : bs.size - 1 - i < bs.data.size := by
      simp only [List.length_map, List.length_range] at h1
      change bs.size - 1 - i < bs.size; omega
    change bs.data[bs.size - 1 - i]! = bs.data[bs.data.size - 1 - i]
    rw [getElem!_pos bs.data _ hlen]
    rfl

omit sv in
private theorem reverseBA_do_toList (bs : ByteArray) :
    (do
      let r ← forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
        (fun i r => do pure PUnit.unit; pure (ForInStep.yield (r.push (bs.get! (bs.size - 1 - i)))))
      pure r).run.data.toList = bs.data.toList.reverse :=
  reverseBA_toList bs

omit sv in
private theorem intToBytesBE_go_size (go : Nat → List UInt8 → ByteArray)
    (hgo : ∀ rem acc, go rem acc =
      if rem == 0 then ByteArray.mk acc.toArray else go (rem / 256) (rem.toUInt8 :: acc)) :
    ∀ k rem acc, rem < 256 ^ k → (go rem acc).size ≤ k + acc.length := by
  intro k
  induction k with
  | zero =>
    intro rem acc h
    have h0 : rem = 0 := by simp at h; exact h
    subst h0
    rw [hgo]
    simp [ByteArray.size]
  | succ k ih =>
    intro rem acc h
    rw [hgo]
    by_cases h0 : rem = 0
    · subst h0; simp [ByteArray.size]
    · simp only [show (rem == 0) = false from beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      have hdiv : rem / 256 < 256 ^ k := by
        rw [Nat.pow_succ'] at h
        exact Nat.div_lt_of_lt_mul h
      have ih' := ih (rem / 256) (rem.toUInt8 :: acc) hdiv
      simp only [List.length_cons] at ih'
      omega

omit sv in
private theorem intToBytesBE_go_val (go : Nat → List UInt8 → ByteArray)
    (hgo : ∀ rem acc, go rem acc =
      if rem == 0 then ByteArray.mk acc.toArray else go (rem / 256) (rem.toUInt8 :: acc)) :
    ∀ rem acc,
      (go rem acc).data.toList.foldl (fun s b => s * 256 + b.toNat) 0 =
        rem * 256 ^ acc.length + acc.foldl (fun s b => s * 256 + b.toNat) 0 := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro acc
    rw [hgo]
    by_cases h0 : rem = 0
    · subst h0; simp
    · simp only [show (rem == 0) = false from beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      have hlt : rem / 256 < rem := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (rem / 256) hlt (rem.toUInt8 :: acc)]
      simp only [List.length_cons, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
      rw [bytesToNatBE_list_cons_init]
      simp only [UInt8.toNat_ofNat', Nat.pow_succ']
      have hmod : rem % 2 ^ 8 = rem % 256 := rfl
      have hdm := Nat.div_add_mod rem 256
      have hmul1 : rem / 256 * (256 * 256 ^ acc.length) = (rem / 256 * 256) * 256 ^ acc.length := by
        rw [← Nat.mul_assoc]
      have hmul2 : (rem / 256 * 256) * 256 ^ acc.length + rem % 256 * 256 ^ acc.length =
          (rem / 256 * 256 + rem % 256) * 256 ^ acc.length := by
        rw [Nat.add_mul]
      have hdm'' : rem / 256 * 256 + rem % 256 = rem := by rw [Nat.mul_comm]; exact hdm
      rw [hmod, hmul1, ← Nat.add_assoc, hmul2, hdm'']

omit sv in
private theorem bytesToIntBE_go_eq (go : ByteArray → Nat → Nat → Int)
    (hgo : ∀ bs i acc, go bs i acc =
      if i >= bs.size then Int.ofNat acc else go bs (i + 1) (acc * 256 + (bs.get! i).toNat)) :
    ∀ bs k i acc, bs.size - i ≤ k →
      go bs i acc = Int.ofNat ((bs.data.toList.drop i).foldl (fun s b => s * 256 + b.toNat) acc) := by
  intro bs k
  induction k with
  | zero =>
    intro i acc hk
    rw [hgo]
    have hge : i >= bs.size := by omega
    simp only [hge, ↓reduceIte]
    have hdrop : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa [ByteArray.size] using hge)
    rw [hdrop]; rfl
  | succ k ih =>
    intro i acc hk
    rw [hgo]
    by_cases hge : i >= bs.size
    · simp only [hge, ↓reduceIte]
      have hdrop : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa [ByteArray.size] using hge)
      rw [hdrop]; rfl
    · simp only [hge, ↓reduceIte]
      have hi : i < bs.size := by omega
      have hdrop : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i + 1) := by
        have hi' : i < bs.data.toList.length := by simpa [ByteArray.size] using hi
        rw [List.drop_eq_getElem_cons hi']
        congr 1
        change bs.data[i] = bs.data[i]!
        exact (getElem!_pos bs.data i hi').symm
      rw [hdrop, List.foldl_cons]
      exact ih (i + 1) (acc * 256 + (bs.get! i).toNat) (by omega)

omit sv in
private theorem bytesToIntLE_go_eq (go : ByteArray → Nat → Nat → Nat → Int)
    (hgo : ∀ bs i acc base, go bs i acc base =
      if i >= bs.size then Int.ofNat acc else go bs (i + 1) (acc + (bs.get! i).toNat * base) (base * 256)) :
    ∀ bs k i acc base, bs.size - i ≤ k →
      go bs i acc base =
        Int.ofNat (acc + base * (bs.data.toList.drop i).reverse.foldl (fun s b => s * 256 + b.toNat) 0) := by
  intro bs k
  induction k with
  | zero =>
    intro i acc base hk
    rw [hgo]
    have hge : i >= bs.size := by omega
    simp only [hge, ↓reduceIte]
    have hdrop : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa [ByteArray.size] using hge)
    rw [hdrop]; simp
  | succ k ih =>
    intro i acc base hk
    rw [hgo]
    by_cases hge : i >= bs.size
    · simp only [hge, ↓reduceIte]
      have hdrop : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa [ByteArray.size] using hge)
      rw [hdrop]; simp
    · simp only [hge, ↓reduceIte]
      have hi : i < bs.size := by omega
      have hdrop : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i + 1) := by
        have hi' : i < bs.data.toList.length := by simpa [ByteArray.size] using hi
        rw [List.drop_eq_getElem_cons hi']
        congr 1
        change bs.data[i] = bs.data[i]!
        exact (getElem!_pos bs.data i hi').symm
      rw [ih (i + 1) (acc + (bs.get! i).toNat * base) (base * 256) (by omega)]
      rw [hdrop, List.reverse_cons, bytesToNatBE_list_append]
      simp only [List.length_singleton, Nat.pow_one, List.foldl_cons, List.foldl_nil,
        Nat.zero_mul, Nat.zero_add]
      congr 1
      have h1 : base * (List.foldl (fun s b => s * 256 + b.toNat) 0 (List.drop (i + 1) bs.data.toList).reverse * 256 +
          (bs.get! i).toNat) =
          (base * 256) * List.foldl (fun s b => s * 256 + b.toNat) 0 (List.drop (i + 1) bs.data.toList).reverse +
            (bs.get! i).toNat * base := by
        rw [Nat.mul_add, Nat.mul_comm _ 256, ← Nat.mul_assoc, Nat.mul_comm base (bs.get! i).toNat]
      omega

omit sv in
private theorem eq_of_bytesToIntLE_go
    (go : ByteArray → Nat → Nat → Nat → Int)
    (hgo : ∀ bs i acc base, go bs i acc base =
      if i >= bs.size then Int.ofNat acc else go bs (i + 1) (acc + (bs.get! i).toNat * base) (base * 256))
    (bs : ByteArray) (n : Int)
    (hval : Int.ofNat (bs.data.toList.reverse.foldl (fun s b => s * 256 + b.toNat) 0) = n) :
    Option.map CekValue.VCon (some (Const.Integer (go bs 0 0 1))) = some (CekValue.VCon (Const.Integer n)) := by
  have h := bytesToIntLE_go_eq go hgo bs bs.size 0 0 1 (Nat.le_refl _)
  simp only [List.drop_zero, Nat.zero_add, Nat.one_mul] at h
  rw [h, hval]; rfl

omit sv in
private theorem eq_of_bytesToIntBE_go
    (go : ByteArray → Nat → Nat → Int)
    (hgo : ∀ bs i acc, go bs i acc =
      if i >= bs.size then Int.ofNat acc else go bs (i + 1) (acc * 256 + (bs.get! i).toNat))
    (bs : ByteArray) (n : Int)
    (hval : Int.ofNat (bs.data.toList.foldl (fun s b => s * 256 + b.toNat) 0) = n) :
    Option.map CekValue.VCon (some (Const.Integer (go bs 0 0))) = some (CekValue.VCon (Const.Integer n)) := by
  have h := bytesToIntBE_go_eq go hgo bs bs.size 0 0 (Nat.le_refl _)
  simp only [List.drop_zero] at h
  rw [h, hval]; rfl

omit sv in
private theorem integerToBS_width_pos_size_abstract
    (be : ByteArray) (rev : ByteArray → ByteArray) (hrev : ∀ ba, (rev ba).size = ba.size)
    (n w : Int) (e : Bool) (bs : ByteArray)
    (hn0 : 0 ≤ n) (hw1 : 1 ≤ w) :
    let padded := if (w.toNat == 0) = true then some be
      else if be.size > w.toNat then none
      else some (ByteArray.mk (Array.replicate (w.toNat - be.size) 0) ++ be)
    (match (if n < 0 then none else match padded with | none => none | some x => if (if e then 0 else 1 : Int) == 1 then some (rev x) else some x) with
     | some r => if (w == 0 && decide (r.size > 8192)) = true then none else some (Const.ByteString r)
     | none => none) = some (Const.ByteString bs) →
    bs.size = w.toNat := by
  intro padded h
  have hw0_nat : (w.toNat == 0) = false := beq_false_of_ne (by omega)
  have hw0_int : (w == 0) = false := beq_false_of_ne (by omega)
  rw [if_neg (by omega)] at h
  dsimp only [padded] at h
  rw [hw0_nat] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hbe : be.size > w.toNat
  · rw [if_pos hbe] at h; cases h
  · rw [if_neg hbe] at h
    have hle' : be.size ≤ w.toNat := by omega
    have hpad_sz : (ByteArray.mk (Array.replicate (w.toNat - be.size) 0) ++ be).size = w.toNat := by
      rw [byteArray_size_append]; simp only [ByteArray.size, Array.size_replicate]
      change (w.toNat - be.size) + be.size = w.toNat; omega
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hw0_int, Bool.false_and] at h
      cases h
      rw [hrev]
      exact hpad_sz
    · simp only [↓reduceIte, show ((0 : Int) == 1) = false from rfl, Bool.false_eq_true, hw0_int,
        Bool.false_and] at h
      cases h
      exact hpad_sz

theorem eval_integerToByteString_width_pos_size {n w : Int} {e : Bool} {bs : ByteArray}
    (hw1 : 1 ≤ w) (hw8 : w ≤ 8192)
    (h : evalBuiltinConst .IntegerToByteString [.Integer n, .Integer w, .Bool e] = some (.ByteString bs)) :
    bs.size = w.toNat := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
  · rename_i hc
    have hn0 : 0 ≤ n := by
      by_cases hlt : n < 0
      · have htrue : (decide (n < 0) || decide (w < 0) || decide (w > 8192)) = true := by simp [hlt]
        exact absurd htrue hc
      · omega
    revert h
    delta_suffix "integerToBS"
    intro h
    dsimp only at h
    refine integerToBS_width_pos_size_abstract _ _ (fun ba => ?_) n w e bs hn0 hw1 h
    delta_suffix "reverseBA"
    dsimp only
    rw [ByteArray.size, ← Array.length_toList, reverseBA_do_toList, List.length_reverse, Array.length_toList]; rfl

theorem eval_integerToByteString_is_bytestring {x w : Int} {e : Bool} {c : Const}
    (h : evalBuiltinConst .IntegerToByteString [.Integer x, .Integer w, .Bool e] = some c) :
    ∃ bs, c = .ByteString bs := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
  · revert h
    delta_suffix "integerToBS"
    intro h
    dsimp only at h
    split at h
    · split at h <;> cases h <;> exact ⟨_, rfl⟩
    · cases h

omit sv in
private theorem itb_zero_abstract
    (go_itb : Nat → List UInt8 → ByteArray)
    (h_itb : ∀ rem acc, go_itb rem acc =
      if rem == 0 then ByteArray.mk acc.toArray else go_itb (rem / 256) (rem.toUInt8 :: acc))
    (rev : ByteArray → ByteArray)
    (h_rev : ∀ ba, (rev ba).data.toList = ba.data.toList.reverse)
    (n : Int) (e : Bool) (hn : word64Ok n = true) :
    let be := if (n == 0) = true then ByteArray.empty else go_itb n.toNat []
    let bs := if (if e then 0 else 1 : Int) == 1 then rev be else be
    bs.size ≤ 8 ∧
    be.data.toList.foldl (fun s b => s * 256 + b.toNat) 0 = n.toNat ∧
    (if (true && decide (bs.size > 8192)) = true then none else some (Const.ByteString bs)) =
      some (Const.ByteString bs) := by
  simp only [word64Ok, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hn0, hn64⟩ := hn
  have hn_lt : n.toNat < 256 ^ 8 := by
    have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    rw [hpow]; omega
  let be := if (n == 0) = true then ByteArray.empty else go_itb n.toNat []
  have hbe_sz : be.size ≤ 8 := by
    dsimp [be]
    split
    · simp [ByteArray.size, byteArray_empty_data]
    · exact intToBytesBE_go_size go_itb h_itb 8 n.toNat [] hn_lt
  have hbe_val : be.data.toList.foldl (fun s b => s * 256 + b.toNat) 0 = n.toNat := by
    dsimp [be]
    split
    · rename_i h0
      have h0' : n = 0 := by simpa using h0
      subst h0'; simp [byteArray_empty_data]
    · rw [intToBytesBE_go_val go_itb h_itb]; simp
  let bs := if (if e then 0 else 1 : Int) == 1 then rev be else be
  have hbs_sz : bs.size ≤ 8 := by
    dsimp [bs]
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [ByteArray.size, ← Array.length_toList, h_rev, List.length_reverse, Array.length_toList]
      exact hbe_sz
    · simp only [↓reduceIte, show ((0 : Int) == 1) = false from rfl, Bool.false_eq_true]
      exact hbe_sz
  have hgt' : ¬ (bs.size > 8192) := by omega
  have hgt : decide (bs.size > 8192) = false := decide_eq_false hgt'
  refine ⟨hbs_sz, hbe_val, ?_⟩
  rw [Bool.true_and, hgt]; rfl

omit sv in
private theorem itb_zero_size
    (go_itb : Nat → List UInt8 → ByteArray)
    (h_itb : ∀ rem acc, go_itb rem acc =
      if rem == 0 then ByteArray.mk acc.toArray else go_itb (rem / 256) (rem.toUInt8 :: acc))
    (rev : ByteArray → ByteArray)
    (h_rev : ∀ ba, (rev ba).data.toList = ba.data.toList.reverse)
    (n : Int) (e : Bool) (hn : word64Ok n = true) :
    (if (if e then 0 else 1 : Int) == 1 then
       rev (if (n == 0) = true then ByteArray.empty else go_itb n.toNat [])
     else (if (n == 0) = true then ByteArray.empty else go_itb n.toNat [])).size ≤ 8 :=
  (itb_zero_abstract go_itb h_itb rev h_rev n e hn).1

omit sv in
private theorem itb_zero_val
    (go_itb : Nat → List UInt8 → ByteArray)
    (h_itb : ∀ rem acc, go_itb rem acc =
      if rem == 0 then ByteArray.mk acc.toArray else go_itb (rem / 256) (rem.toUInt8 :: acc))
    (n : Int) (hn : word64Ok n = true) :
    (if (n == 0) = true then ByteArray.empty else go_itb n.toNat []).data.toList.foldl
      (fun s b => s * 256 + b.toNat) 0 = n.toNat :=
  (itb_zero_abstract go_itb h_itb (fun ba => ByteArray.mk ba.data.toList.reverse.toArray)
    (fun _ => rfl) n true hn).2.1

omit sv in
private theorem itb_zero_some
    (go_itb : Nat → List UInt8 → ByteArray)
    (h_itb : ∀ rem acc, go_itb rem acc =
      if rem == 0 then ByteArray.mk acc.toArray else go_itb (rem / 256) (rem.toUInt8 :: acc))
    (rev : ByteArray → ByteArray)
    (h_rev : ∀ ba, (rev ba).data.toList = ba.data.toList.reverse)
    (n : Int) (e : Bool) (hn : word64Ok n = true) :
    (if (true && decide ((if (if e then 0 else 1 : Int) == 1 then
           rev (if (n == 0) = true then ByteArray.empty else go_itb n.toNat [])
         else (if (n == 0) = true then ByteArray.empty else go_itb n.toNat [])).size > 8192)) = true then none
     else some (Const.ByteString
       (if (if e then 0 else 1 : Int) == 1 then
          rev (if (n == 0) = true then ByteArray.empty else go_itb n.toNat [])
        else (if (n == 0) = true then ByteArray.empty else go_itb n.toNat [])))) =
      some (Const.ByteString
        (if (if e then 0 else 1 : Int) == 1 then
           rev (if (n == 0) = true then ByteArray.empty else go_itb n.toNat [])
         else (if (n == 0) = true then ByteArray.empty else go_itb n.toNat []))) :=
  (itb_zero_abstract go_itb h_itb rev h_rev n e hn).2.2

theorem eval_integerToByteString_zero_word64 {n : Int} (e : Bool) (hn : word64Ok n = true) :
    ∃ bs,
      evalBuiltin .IntegerToByteString [.VCon (.Integer n), .VCon (.Integer 0), .VCon (.Bool e)] =
        some (.VCon (.ByteString bs)) ∧
      bs.size ≤ 8 ∧
      cByteStringOk sv bs = true ∧
      evalBuiltin .ByteStringToInteger [.VCon (.ByteString bs), .VCon (.Bool e)] =
        some (.VCon (.Integer n)) := by
  have hn0 : 0 ≤ n := by
    simp only [word64Ok, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.1
  rw [show [CekValue.VCon (.Integer n), .VCon (.Integer 0), .VCon (.Bool e)] =
      [Const.Integer n, .Integer 0, .Bool e].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hcond : (decide (n < 0) || decide ((0 : Int) < 0) || decide ((0 : Int) > 8192)) = false := by
    simp [show ¬ (n < 0) by omega]
  rw [if_neg (by simp [hn0])]
  delta_suffix "integerToBS"
  dsimp only
  simp only [show ¬ (n < 0) by omega, ↓reduceIte, beq_self_eq_true]
  delta_suffix "intToBytesBE"
  have h_if_some : ∀ {α : Type} (c : Bool) (a b : α),
      (if c = true then some a else some b) = some (if c = true then a else b) := fun c a b => by
    cases c <;> rfl
  rw [h_if_some]
  dsimp only
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [Option.map]
    rw [itb_zero_some _ ?h_go _ ?h_rev n e hn]
    case h_go => intro r a; rw_private_eq_def "intToBytesBE.go"; rfl
    case h_rev => intro ba; delta_suffix "reverseBA"; dsimp only; exact reverseBA_do_toList ba
  · refine itb_zero_size _ ?h_go _ ?h_rev n e hn
    case h_go => intro r a; rw_private_eq_def "intToBytesBE.go"; rfl
    case h_rev => intro ba; delta_suffix "reverseBA"; dsimp only; exact reverseBA_do_toList ba
  · apply cByteStringOk_of_size_le
    refine Nat.le_trans (itb_zero_size _ ?h_go _ ?h_rev n e hn) (by decide)
    case h_go => intro r a; rw_private_eq_def "intToBytesBE.go"; rfl
    case h_rev => intro ba; delta_suffix "reverseBA"; dsimp only; exact reverseBA_do_toList ba
  · rw [show ∀ x : ByteArray, [CekValue.VCon (.ByteString x), .VCon (.Bool e)] =
        [Const.ByteString x, .Bool e].map CekValue.VCon from fun _ => rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos ?hok]
    case hok =>
      apply cByteStringOk_of_size_le
      refine Nat.le_trans (itb_zero_size _ ?h_go _ ?h_rev n e hn) (by decide)
      case h_go => intro r a; rw_private_eq_def "intToBytesBE.go"; rfl
      case h_rev => intro ba; delta_suffix "reverseBA"; dsimp only; exact reverseBA_do_toList ba
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      delta_suffix "bytesToIntLE"
      apply eq_of_bytesToIntLE_go
      · intro b i a ba; rw_private_eq_def "bytesToIntLE.go"; rfl
      · delta_suffix "reverseBA"; dsimp only
        rw [reverseBA_do_toList, List.reverse_reverse, itb_zero_val _ ?h_go n hn,
          show Int.ofNat n.toNat = n by rw [Int.ofNat_eq_natCast]; omega]
        case h_go => intro r a; rw_private_eq_def "intToBytesBE.go"; rfl
    · simp only [↓reduceIte, show ((0 : Int) == 1) = false from rfl, Bool.false_eq_true]
      delta_suffix "bytesToIntBE"
      apply eq_of_bytesToIntBE_go
      · intro b i a; rw_private_eq_def "bytesToIntBE.go"; rfl
      · rw [itb_zero_val _ ?h_go n hn, show Int.ofNat n.toNat = n by rw [Int.ofNat_eq_natCast]; omega]
        case h_go => intro r a; rw_private_eq_def "intToBytesBE.go"; rfl

omit sv in
private theorem countSetBits_go_le (pop : UInt8 → Nat) (hpop : ∀ b, pop b ≤ 8)
    (go : ByteArray → Nat → Nat → Nat)
    (hgo : ∀ bs i acc, go bs i acc = if i >= bs.size then acc else go bs (i + 1) (acc + pop (bs.get! i)))
    (bs : ByteArray) :
    ∀ k i acc, bs.size - i ≤ k → go bs i acc ≤ acc + (bs.size - i) * 8 := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    rw [hgo, if_pos (by omega)]; simp
  | succ k ih =>
    intro i acc hk
    rw [hgo]
    by_cases hge : i >= bs.size
    · rw [if_pos hge]; simp
    · rw [if_neg hge]
      have h1 := ih (i + 1) (acc + pop (bs.get! i)) (by omega)
      have h2 := hpop (bs.get! i)
      have h3 : bs.size - i = (bs.size - (i + 1)) + 1 := by omega
      rw [h3, Nat.add_mul, Nat.one_mul]; omega

theorem eval_countSetBits_le (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    ∃ m : Nat, evalBuiltin .CountSetBits [.VCon (.ByteString bs)] = some (.VCon (.Integer (Int.ofNat m))) ∧
      m ≤ bs.size * 8 := by
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [if_pos hok]
  delta_suffix "countSetBitsBS"
  refine ⟨_, rfl, ?_⟩
  dsimp only
  let pop : UInt8 → Nat := fun b =>
    (if b &&& 1 != 0 then 1 else 0) + (if b &&& 2 != 0 then 1 else 0) +
    (if b &&& 4 != 0 then 1 else 0) + (if b &&& 8 != 0 then 1 else 0) +
    (if b &&& 16 != 0 then 1 else 0) + (if b &&& 32 != 0 then 1 else 0) +
    (if b &&& 64 != 0 then 1 else 0) + (if b &&& 128 != 0 then 1 else 0)
  have hpop : ∀ b : UInt8, pop b ≤ 8 := by
    intro b
    have h01 : ∀ p : Bool, (if p then 1 else 0) ≤ 1 := by intro p; cases p <;> decide
    have h0 := h01 (b &&& 1 != 0); have h1 := h01 (b &&& 2 != 0)
    have h2 := h01 (b &&& 4 != 0); have h3 := h01 (b &&& 8 != 0)
    have h4 := h01 (b &&& 16 != 0); have h5 := h01 (b &&& 32 != 0)
    have h6 := h01 (b &&& 64 != 0); have h7 := h01 (b &&& 128 != 0)
    dsimp [pop]; omega
  refine Nat.le_trans (countSetBits_go_le pop hpop _
    (fun b i a => by rw_private_eq_def "countSetBitsBS.go"; delta_suffix "popcount8"; rfl)
    bs bs.size 0 0 (by omega)) (by simp)

end PrivateUnfold

/-! ## Literal extractor lemmas -/

omit sv in
theorem isEmptyByteStringLiteral_eq {e : Expr} (h : isEmptyByteStringLiteral e = true) :
    e = .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString) := by
  cases e with
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c with
    | ByteString bs =>
      cases ty with
      | AtomicType aty =>
        cases aty <;> simp [isEmptyByteStringLiteral] at h
        have hempty : bs = ByteArray.empty := by
          cases bs with
          | mk d =>
            simp only [ByteArray.isEmpty, ByteArray.size, beq_iff_eq] at h
            have hd : d = #[] := Array.eq_empty_of_size_eq_zero h
            subst hd; rfl
        subst hempty; rfl
      | _ => simp [isEmptyByteStringLiteral] at h
    | _ => simp [isEmptyByteStringLiteral] at h
  | _ => simp [isEmptyByteStringLiteral] at h

omit sv in
theorem isEmptyIntListLiteral_eq {e : Expr} (h : isEmptyIntListLiteral e = true) :
    e = .Lit (.ConstList (.AtomicType .TypeInteger) [],
      .TypeOperator (.TypeList (.AtomicType .TypeInteger))) := by
  cases e with
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c with
    | ConstList ety l =>
      cases ety with
      | AtomicType aty =>
        cases aty with
        | TypeInteger =>
          cases l with
          | nil =>
            cases ty with
            | TypeOperator op =>
              cases op with
              | TypeList ity =>
                cases ity with
                | AtomicType aty2 =>
                  cases aty2 with
                  | TypeInteger => rfl
                  | _ => simp [isEmptyIntListLiteral] at h
                | _ => simp [isEmptyIntListLiteral] at h
              | _ => simp [isEmptyIntListLiteral] at h
            | _ => simp [isEmptyIntListLiteral] at h
          | cons _ _ => simp [isEmptyIntListLiteral] at h
        | _ => simp [isEmptyIntListLiteral] at h
      | _ => simp [isEmptyIntListLiteral] at h
    | _ => simp [isEmptyIntListLiteral] at h
  | _ => simp [isEmptyIntListLiteral] at h

omit sv in
theorem asBoolLit_eq {e : Expr} {b : Bool} (h : asBoolLit e = some b) :
    e = .Lit (.Bool b, .AtomicType .TypeBool) := by
  cases e with
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c with
    | Bool b' =>
      cases ty with
      | AtomicType aty =>
        cases aty <;> simp [asBoolLit] at h
        subst h; rfl
      | _ => simp [asBoolLit] at h
    | _ => simp [asBoolLit] at h
  | _ => simp [asBoolLit] at h

omit sv in
theorem asIntLitAny_eq {e : Expr} {n : Int} (h : asIntLitAny e = some n) :
    ∃ ty, e = .Lit (.Integer n, ty) := by
  cases e with
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c with
    | Integer m => simp [asIntLitAny] at h; subst h; exact ⟨ty, rfl⟩
    | _ => simp [asIntLitAny] at h
  | _ => simp [asIntLitAny] at h

omit sv in
theorem asInt64LitAny_eq {e : Expr} {n : Int} (h : asInt64LitAny e = some n) :
    (∃ ty, e = .Lit (.Integer n, ty)) ∧ int64Ok n = true := by
  cases e with
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c with
    | Integer m =>
      simp only [asInt64LitAny] at h
      split at h
      · cases h; exact ⟨⟨ty, rfl⟩, by assumption⟩
      · cases h
    | _ => simp [asInt64LitAny] at h
  | _ => simp [asInt64LitAny] at h

omit sv in
theorem asWord8LitAny_eq {e : Expr} {n : Int} (h : asWord8LitAny e = some n) :
    (∃ ty, e = .Lit (.Integer n, ty)) ∧ word8Ok n = true := by
  cases e with
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c with
    | Integer m =>
      simp only [asWord8LitAny] at h
      split at h
      · cases h; exact ⟨⟨ty, rfl⟩, by assumption⟩
      · cases h
    | _ => simp [asWord8LitAny] at h
  | _ => simp [asWord8LitAny] at h

omit sv in
theorem asReplicateCountLitAny_eq {e : Expr} {n : Int} (h : asReplicateCountLitAny e = some n) :
    (∃ ty, e = .Lit (.Integer n, ty)) ∧ 0 ≤ n ∧ n ≤ 8192 := by
  cases e with
  | Lit lit =>
    obtain ⟨c, ty⟩ := lit
    cases c with
    | Integer m =>
      simp only [asReplicateCountLitAny] at h
      split at h
      · cases h
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨⟨ty, rfl⟩, hcond.1, hcond.2⟩
      · cases h
    | _ => simp [asReplicateCountLitAny] at h
  | _ => simp [asReplicateCountLitAny] at h

/-! ## Small environment / size / lowering helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem byteArray_extract_size_le_sub (bs : ByteArray) (a b : Nat) :
    (bs.extract a b).size ≤ b - a := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

omit sv in
private theorem byteArray_extract_size_le (bs : ByteArray) (a b : Nat) :
    (bs.extract a b).size ≤ bs.size := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

omit sv in
private theorem lowerTotalExpr_binary_builtin {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Builtin b) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Builtin b) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, ht₁, rfl⟩ := lowerTotalExpr_unary_builtin htf
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

/-! ## Soundness of `universalBoundedByteString`, `nonNegBoundedInt64`, `boundedSizeByteString`, `smallSizeByteString` -/

def UniversalBoundedBSValue : CekValue → Prop
  | .VCon (.ByteString bs) => bs.size ≤ maxBoundByteString
  | _ => False

def NonNegInt64Value : CekValue → Prop
  | .VCon (.Integer n) => word64Ok n = true
  | _ => False

def BoundedSizeBSValue (maxSize : Nat) : CekValue → Prop
  | .VCon (.ByteString bs) => bs.size ≤ maxSize
  | _ => False

omit sv in
private theorem extractConsts_two {a b : CekValue} {cs : List Const}
    (h : extractConsts [a, b] = some cs) :
    ∃ ca cb, a = .VCon ca ∧ b = .VCon cb ∧ cs = [ca, cb] := by
  cases a with
  | VCon ca =>
    cases b with
    | VCon cb =>
      simp only [extractConsts, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      exact ⟨_, _, rfl, rfl, h.symm⟩
    | _ => simp [extractConsts] at h
  | _ => simp [extractConsts] at h

omit sv in
private theorem extractConsts_three {a b c : CekValue} {cs : List Const}
    (h : extractConsts [a, b, c] = some cs) :
    ∃ ca cb cc, a = .VCon ca ∧ b = .VCon cb ∧ c = .VCon cc ∧ cs = [ca, cb, cc] := by
  cases a with
  | VCon ca =>
    cases b with
    | VCon cb =>
      cases c with
      | VCon cc =>
        simp only [extractConsts, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩
      | _ => simp [extractConsts] at h
    | _ => simp [extractConsts] at h
  | _ => simp [extractConsts] at h

private theorem resolveHead_app_split_builtin
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f a₁ : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App (.Builtin b) a₁)
    (hargs : expectedArgs b = .more .argV (.one .argV) ∨
      expectedArgs b = .more .argV (.more .argV (.one .argV)))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (htf : lowerTotalExpr env f = some tf) (hwf : Halts ρ tf wf) :
    ∃ (k : Nat) (ta₁ : Term) (wa₁ : CekValue) (rem : ExpectedArgs),
      k ≤ env.length ∧
      lowerTotalExpr (env.drop k) a₁ = some ta₁ ∧
      Halts (dropEnv k ρ) ta₁ wa₁ ∧
      freshIn (env.drop k) a₁ = true ∧
      FactsHold P Γ (env.drop k) (dropEnv k ρ) ∧
      EnvDistinct (env.drop k) ∧
      (expectedArgs b).tail = some rem ∧
      wf = .VBuiltin b [wa₁] rem := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  obtain ⟨k, m, e₁, t₁, ta₁, w₁, wa₁, hk, _, hres₁, ht₁, hta₁, hw₁, hwa₁, happ, _, hfa₁, hfacts', hd'⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh htf hwf
  have hw₁' := resolveHead_forced_halts m Γ e₁ hres₁ (b := b) (rem := expectedArgs b) rfl (hfacts'.mono hProd) hd' ht₁
  rw [halts_unique hw₁ hw₁'] at happ
  rcases hargs with h2 | h3
  · rw [h2] at happ ⊢
    rcases apply_reaches happ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
    · cases imp
    · cases heq
      rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht
        exact ⟨k, ta₁, wa₁, .one .argV, hk, hta₁, hwa₁, hfa₁, hfacts', hd', rfl, rfl⟩
      · cases ht
  · rw [h3] at happ ⊢
    rcases apply_reaches happ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
    · cases imp
    · cases heq
      rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht
        exact ⟨k, ta₁, wa₁, .more .argV (.one .argV), hk, hta₁, hwa₁, hfa₁, hfacts', hd', rfl, rfl⟩
      · cases ht

private theorem resolveHead_app2_split_builtin
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f a₁ a₂ : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App (.App (.Builtin b) a₁) a₂)
    (h3 : expectedArgs b = .more .argV (.more .argV (.one .argV)))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (htf : lowerTotalExpr env f = some tf) (hwf : Halts ρ tf wf) :
    ∃ (k₁ k₂ : Nat) (ta₂ : Term) (wa₁ wa₂ : CekValue),
      k₁ ≤ env.length ∧
      k₂ ≤ (env.drop k₁).length ∧
      lowerTotalExpr (env.drop k₁) a₂ = some ta₂ ∧
      Halts (dropEnv k₁ ρ) ta₂ wa₂ ∧
      freshIn (env.drop k₁) a₂ = true ∧
      FactsHold P Γ (env.drop k₁) (dropEnv k₁ ρ) ∧
      EnvDistinct (env.drop k₁) ∧
      wf = .VBuiltin b [wa₂, wa₁] (.one .argV) := by
  obtain ⟨k₁, m₁, e₁, t₁, ta₂, w₁, wa₂, hk₁, _, hres₁, ht₁, hta₂, hw₁, hwa₂, happ₁, hfe₁, hfa₂, hfacts₁, hd₁⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh htf hwf
  obtain ⟨k₂, _, wa₁, rem, hk₂, _, _, _, _, _, htail, hw₁eq⟩ :=
    resolveHead_app_split_builtin hP hres₁ (.inr h3) hfacts₁ hd₁ hfe₁ ht₁ hw₁
  rw [h3] at htail; cases htail
  rw [hw₁eq] at happ₁
  rcases apply_reaches happ₁ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
  · cases imp
  · cases heq
    rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
    · cases ht
      exact ⟨k₁, k₂, ta₂, wa₁, wa₂, hk₁, hk₂, hta₂, hwa₂, hfa₂, hfacts₁, hd₁, rfl⟩
    · cases ht

theorem universalBoundedByteString_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      universalBoundedByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      UniversalBoundedBSValue v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [universalBoundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [universalBoundedByteString] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hf'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' hf' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [universalBoundedByteString] at h
      exact h
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [universalBoundedByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result UniversalBoundedBSValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      have hwa := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
      cases w with
      | VCon c =>
        cases c with
        | ByteString bs => exact ⟨_, rfl, hwa⟩
        | _ => simp [UniversalBoundedBSValue] at hwa
      | _ => simp [UniversalBoundedBSValue] at hwa
    | App f a =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [universalBoundedByteString] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead (b := .EncodeUtf8) (rem := .one .argV) rfl
          (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        obtain ⟨s, rfl, hs⟩ := boundedString_sound hProd n Γ a h hfacts hd hta hwa
        rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
        · cases imp
        · cases heq
          rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
          · cases ht
          · rw [show [CekValue.VCon (.String s)] = [Const.String s].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl] at heval
            dsimp [evalBuiltinConst] at heval
            cases heval
            change (s.toUTF8).size ≤ maxBoundByteString
            rw [String.size_toUTF8]
            exact hs
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead
          (b := .ComplementByteString) (rem := .one .argV) rfl (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        have hwa' := ih Γ a h hfacts hd hfresh.2 hta hwa
        cases wa with
        | VCon c =>
          cases c with
          | ByteString bs =>
            obtain ⟨hcomp, hsz, _⟩ := eval_complementBS_step (sv := sv) bs (cByteStringOk_of_size_le sv bs hwa')
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
            · cases imp
            · cases heq
              rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · rw [hcomp] at heval; cases heval
                change _ ≤ maxBoundByteString
                rw [hsz]; exact hwa'
          | _ => simp [UniversalBoundedBSValue] at hwa'
        | _ => simp [UniversalBoundedBSValue] at hwa'
      · rename_i arg1 hhead
        have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.ReplicateByte, .one .argV) := by
          rw [hhead]; rfl
        have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
        rw [← hcs, show valueArity (expectedArgs .ReplicateByte) = 2 from rfl] at hlen
        rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
        cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
        dsimp [evalBuiltinConst] at hc
        split at hc
        · cases hc
        · cases hc
          rename_i hcond
          simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Int.not_lt] at hcond
          change (ByteArray.mk (Array.replicate _ _)).size ≤ maxBoundByteString
          simp only [ByteArray.size, Array.size_replicate, maxBoundByteString]
          omega
      · rename_i startArg lenLit hhead
        simp only [Bool.or_eq_true] at h
        rcases h with hlen | ha
        · split at hlen
          · rename_i len hlit
            simp only [decide_eq_true_eq] at hlen
            obtain ⟨⟨ty, rfl⟩, _⟩ := asInt64LitAny_eq hlit
            obtain ⟨k₁, k₂, tlen, wstart, wlen, _, _, htlen, hwlen, _, _, _, rfl⟩ :=
              resolveHead_app2_split_builtin hP hhead rfl hfacts hd hfresh.1 htf hwf
            rw [lowerTotalExpr_lit] at htlen; cases htlen
            have hwlen_eq := halts_constant hwlen
            subst hwlen_eq
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
            · cases imp
            · cases heq
              rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · dsimp only [evalBuiltin] at heval
                rw [show evalBuiltinPassThrough .SliceByteString [wa, .VCon (.Integer len), wstart] = none from rfl] at heval
                simp only at heval
                cases hx : extractConsts [wa, .VCon (.Integer len), wstart] with
                | none => rw [hx] at heval; cases heval
                | some cs =>
                  obtain ⟨ca, _, cstart, rfl, heq_len, rfl, rfl⟩ := extractConsts_three hx
                  cases heq_len
                  rw [hx] at heval; dsimp only at heval
                  cases ca with
                  | ByteString inner =>
                    cases cstart with
                    | Integer start =>
                      cases hres : evalBuiltinConst .SliceByteString
                          [Const.ByteString inner, Const.Integer len, Const.Integer start] with
                      | none => rw [hres] at heval; cases heval
                      | some c =>
                        rw [hres] at heval; cases heval
                        dsimp [evalBuiltinConst] at hres
                        split at hres
                        · cases hres
                          dsimp only [UniversalBoundedBSValue]
                          refine Nat.le_trans (byteArray_extract_size_le_sub _ _ _) ?_
                          simp only [maxBoundByteString, Int.ofNat_eq_natCast] at hlen ⊢
                          by_cases hneg : len < 0 <;> simp [hneg] <;> omega
                        · cases hres
                    | _ => dsimp [evalBuiltinConst] at heval; cases heval
                  | _ => dsimp [evalBuiltinConst] at heval; cases heval
          · cases hlen
        · have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.SliceByteString, .one .argV) := by
            rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
          rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _⟩⟩⟩ <;> simp at hlen
          have hwa' := ih Γ a ha hfacts hd hfresh.2 hta hwa
          dsimp only [evalBuiltin] at heval
          rw [show evalBuiltinPassThrough .SliceByteString [wa, a1, a2] = none from rfl] at heval
          simp only at heval
          cases hx : extractConsts [wa, a1, a2] with
          | none => rw [hx] at heval; cases heval
          | some cs =>
            obtain ⟨ca, c1, c2, rfl, rfl, rfl, rfl⟩ := extractConsts_three hx
            rw [hx] at heval; dsimp only at heval
            cases ca with
            | ByteString inner =>
              cases c1 with
              | Integer len =>
                cases c2 with
                | Integer start =>
                  cases hres : evalBuiltinConst .SliceByteString
                      [Const.ByteString inner, Const.Integer len, Const.Integer start] with
                  | none => rw [hres] at heval; cases heval
                  | some c =>
                    rw [hres] at heval; cases heval
                    dsimp [evalBuiltinConst] at hres
                    split at hres
                    · cases hres
                      dsimp only [UniversalBoundedBSValue] at hwa' ⊢
                      exact Nat.le_trans (byteArray_extract_size_le inner _ _) hwa'
                    · cases hres
                | _ => dsimp [evalBuiltinConst] at heval; cases heval
              | _ => dsimp [evalBuiltinConst] at heval; cases heval
            | _ => simp [UniversalBoundedBSValue] at hwa'
      · cases h
    | _ => simp [universalBoundedByteString] at h

theorem nonNegBoundedInt64_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      nonNegBoundedInt64 n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      NonNegInt64Value v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [nonNegBoundedInt64] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [nonNegBoundedInt64] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hf'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' hf' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [nonNegBoundedInt64] at h
      exact h
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [nonNegBoundedInt64, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result NonNegInt64Value hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      have hwa := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
      cases w with
      | VCon c =>
        cases c with
        | Integer m => exact ⟨_, rfl, hwa⟩
        | _ => simp [NonNegInt64Value] at hwa
      | _ => simp [NonNegInt64Value] at hwa
    | App f a =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [nonNegBoundedInt64] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead
          (b := .LengthOfByteString) (rem := .one .argV) rfl (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        have hwa' := universalBoundedByteString_sound hP n Γ a h hfacts hd hfresh.2 hta hwa
        cases wa with
        | VCon c =>
          cases c with
          | ByteString bs =>
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
            · cases imp
            · cases heq
              rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · rw [eval_lengthOfByteString] at heval; cases heval
                simp only [NonNegInt64Value, word64Ok, Bool.and_eq_true, decide_eq_true_eq]
                change 0 ≤ (bs.size : Int) ∧ (bs.size : Int) < ((2 ^ 64 : Nat) : Int)
                simp only [UniversalBoundedBSValue, maxBoundByteString] at hwa'
                omega
          | _ => simp [UniversalBoundedBSValue] at hwa'
        | _ => simp [UniversalBoundedBSValue] at hwa'
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead
          (b := .CountSetBits) (rem := .one .argV) rfl (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        have hwa' := universalBoundedByteString_sound hP n Γ a h hfacts hd hfresh.2 hta hwa
        cases wa with
        | VCon c =>
          cases c with
          | ByteString bs =>
            have hok : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs hwa'
            obtain ⟨m, heval_cnt, hm⟩ := eval_countSetBits_le bs hok
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
            · cases imp
            · cases heq
              rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · rw [heval_cnt] at heval; cases heval
                simp only [NonNegInt64Value, word64Ok, Bool.and_eq_true, decide_eq_true_eq]
                simp only [UniversalBoundedBSValue, maxBoundByteString] at hwa'
                have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                change 0 ≤ (m : Int) ∧ (m : Int) < ((2 ^ 64 : Nat) : Int)
                omega
          | _ => simp [UniversalBoundedBSValue] at hwa'
        | _ => simp [UniversalBoundedBSValue] at hwa'
      · cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
        | none => rw [hp] at h; cases h
        | some pr =>
          obtain ⟨b, rem⟩ := pr
          rw [hp] at h
          simp only [Option.any_some, Bool.and_eq_true] at h
          obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
          have hb_eq : b = .IndexByteString := by cases b <;> first | rfl | cases hb
          subst hb_eq
          have hrem : rem = .one .argV := by
            cases rem with
            | one k =>
              simp only [ExpectedArgs.head] at hhead
              cases k
              · rfl
              · exact absurd hhead (by decide)
            | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
          subst hrem
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .IndexByteString) = 2 from rfl] at hlen
          rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
          cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · cases hc
            simp only [NonNegInt64Value, word64Ok, Bool.and_eq_true, decide_eq_true_eq]
            have hlt : ∀ u : UInt8, (u.toNat : Int) < ((2 ^ 64 : Nat) : Int) := fun u => by
              have hu := UInt8.toNat_lt u
              have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
              omega
            exact ⟨Int.natCast_nonneg _, hlt _⟩
          · cases hc
    | _ => simp [nonNegBoundedInt64] at h

theorem boundedSizeByteString_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n maxSize : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedSizeByteString maxSize n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      BoundedSizeBSValue maxSize v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro maxSize Γ e env ρ t v h; simp [boundedSizeByteString] at h
  | succ n ih =>
    intro maxSize Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [boundedSizeByteString] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hf'⟩ := hP _ _ _ _ hp
        exact ih maxSize Γ entry.2 (by simpa using h) hfacts' hd' hf' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [boundedSizeByteString] at h
      exact h
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [boundedSizeByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedSizeBSValue maxSize) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      have hwa := ih maxSize Γ a (hall a ha) hfacts hd hfa hlowa hw
      cases w with
      | VCon c =>
        cases c with
        | ByteString bs => exact ⟨_, rfl, hwa⟩
        | _ => simp [BoundedSizeBSValue] at hwa
      | _ => simp [BoundedSizeBSValue] at hwa
    | App f a =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [boundedSizeByteString] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · -- ReplicateByte countLit a
        rename_i countLit hhead
        cases hcnt : asReplicateCountLitAny countLit with
        | none => rw [hcnt] at h; cases h
        | some cnt =>
          rw [hcnt] at h
          simp only [decide_eq_true_eq] at h
          obtain ⟨⟨tyCnt, rfl⟩, hcnt0, hcnt8⟩ := asReplicateCountLitAny_eq hcnt
          obtain ⟨k₁, tcnt, wcnt, rem, _, htcnt, hwcnt, _, _, _, htail, rfl⟩ :=
            resolveHead_app_split_builtin hP hhead (.inl rfl) hfacts hd hfresh.1 htf hwf
          cases htail
          rw [lowerTotalExpr_lit] at htcnt; cases htcnt
          have hwcnt_eq := halts_constant hwcnt
          subst hwcnt_eq
          rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
          · cases imp
          · cases heq
            rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
            · cases ht
            · dsimp only [evalBuiltin] at heval
              rw [show evalBuiltinPassThrough .ReplicateByte [wa, .VCon (.Integer cnt)] = none from rfl] at heval
              simp only at heval
              cases hx : extractConsts [wa, .VCon (.Integer cnt)] with
              | none => rw [hx] at heval; cases heval
              | some cs =>
                obtain ⟨ca, _, rfl, heq_cnt, rfl⟩ := extractConsts_two hx
                cases heq_cnt
                rw [hx] at heval; dsimp only at heval
                cases ca with
                | Integer byte =>
                  cases hres : evalBuiltinConst .ReplicateByte [Const.Integer byte, Const.Integer cnt] with
                  | none => rw [hres] at heval; cases heval
                  | some c =>
                    rw [hres] at heval; cases heval
                    dsimp [evalBuiltinConst] at hres
                    split at hres
                    · cases hres
                    · cases hres
                      dsimp only [BoundedSizeBSValue]
                      simp only [ByteArray.size, Array.size_replicate]
                      exact h
                | _ => dsimp [evalBuiltinConst] at heval; cases heval
      · -- SliceByteString startArg lenLit a
        rename_i startArg lenLit hhead
        cases hlen : asInt64LitAny lenLit with
        | none => rw [hlen] at h; cases h
        | some len =>
          rw [hlen] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hlen0, hlenMax⟩ := h
          obtain ⟨⟨tyLen, rfl⟩, _⟩ := asInt64LitAny_eq hlen
          obtain ⟨k₁, k₂, tlen, wstart, wlen, _, _, htlen, hwlen, _, _, _, rfl⟩ :=
            resolveHead_app2_split_builtin hP hhead rfl hfacts hd hfresh.1 htf hwf
          rw [lowerTotalExpr_lit] at htlen; cases htlen
          have hwlen_eq := halts_constant hwlen
          subst hwlen_eq
          rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
          · cases imp
          · cases heq
            rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
            · cases ht
            · dsimp only [evalBuiltin] at heval
              rw [show evalBuiltinPassThrough .SliceByteString [wa, .VCon (.Integer len), wstart] = none from rfl] at heval
              simp only at heval
              cases hx : extractConsts [wa, .VCon (.Integer len), wstart] with
              | none => rw [hx] at heval; cases heval
              | some cs =>
                obtain ⟨ca, _, cstart, rfl, heq_len, rfl, rfl⟩ := extractConsts_three hx
                cases heq_len
                rw [hx] at heval; dsimp only at heval
                cases ca with
                | ByteString inner =>
                  cases cstart with
                  | Integer start =>
                    cases hres : evalBuiltinConst .SliceByteString
                        [Const.ByteString inner, Const.Integer len, Const.Integer start] with
                    | none => rw [hres] at heval; cases heval
                    | some c =>
                      rw [hres] at heval; cases heval
                      dsimp [evalBuiltinConst] at hres
                      split at hres
                      · cases hres
                        dsimp only [BoundedSizeBSValue]
                        refine Nat.le_trans (byteArray_extract_size_le_sub _ _ _) ?_
                        simp only [Int.ofNat_eq_natCast] at hlenMax
                        by_cases hneg : len < 0 <;> simp [hneg] <;> omega
                      · cases hres
                  | _ => dsimp [evalBuiltinConst] at heval; cases heval
                | _ => dsimp [evalBuiltinConst] at heval; cases heval
      · -- ConsByteString byteArg a
        rename_i byteArg hhead
        by_cases hzero : maxSize = 0
        · simp [hzero] at h
        · rw [if_neg (by simp [hzero])] at h
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.ConsByteString, .one .argV) := by
            rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          rw [show valueArity (expectedArgs .ConsByteString) = 2 from rfl] at hlen
          rcases args with _ | ⟨wbyte, _ | _⟩ <;> simp at hlen
          have hwa' := ih (maxSize - 1) Γ a h hfacts hd hfresh.2 hta hwa
          dsimp only [evalBuiltin] at heval
          rw [show evalBuiltinPassThrough .ConsByteString [wa, wbyte] = none from rfl] at heval
          simp only at heval
          cases hx : extractConsts [wa, wbyte] with
          | none => rw [hx] at heval; cases heval
          | some cs =>
            obtain ⟨ca, cbyte, rfl, rfl, rfl⟩ := extractConsts_two hx
            rw [hx] at heval; dsimp only at heval
            cases ca with
            | ByteString bs =>
              cases cbyte with
              | Integer bval =>
                cases hres : evalBuiltinConst .ConsByteString [Const.ByteString bs, Const.Integer bval] with
                | none => rw [hres] at heval; cases heval
                | some c =>
                  rw [hres] at heval; cases heval
                  dsimp [evalBuiltinConst] at hres
                  split at hres
                  · cases hres
                    dsimp only [BoundedSizeBSValue] at hwa' ⊢
                    rw [byteArray_size_append]
                    change 1 + bs.size ≤ maxSize
                    omega
                  · cases hres
              | _ => dsimp [evalBuiltinConst] at heval; cases heval
            | _ => simp [BoundedSizeBSValue] at hwa'
      · -- IntegerToByteString endianArg widthLit a
        rename_i endianArg widthLit hhead
        cases hw : asIntLitAny widthLit with
        | none => rw [hw] at h; cases h
        | some w =>
          rw [hw] at h
          dsimp only at h
          obtain ⟨tyW, rfl⟩ := asIntLitAny_eq hw
          obtain ⟨k₁, k₂, tw, wend, ww, _, _, htw, hww, _, _, _, rfl⟩ :=
            resolveHead_app2_split_builtin hP hhead rfl hfacts hd hfresh.1 htf hwf
          rw [lowerTotalExpr_lit] at htw; cases htw
          have hww_eq := halts_constant hww
          subst hww_eq
          by_cases hw0 : w == 0
          · have hw_eq : w = 0 := by simpa using hw0
            subst hw_eq
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨h8, hnonneg⟩ := h
            have hwa' := nonNegBoundedInt64_sound hP n Γ a hnonneg hfacts hd hfresh.2 hta hwa
            cases wa with
            | VCon c =>
              cases c with
              | Integer x =>
                rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
                · cases imp
                · cases heq
                  rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
                  · cases ht
                  · dsimp only [evalBuiltin] at heval
                    rw [show evalBuiltinPassThrough .IntegerToByteString
                        [.VCon (.Integer x), .VCon (.Integer 0), wend] = none from rfl] at heval
                    simp only at heval
                    cases hx : extractConsts [.VCon (.Integer x), .VCon (.Integer 0), wend] with
                    | none => rw [hx] at heval; cases heval
                    | some cs =>
                      obtain ⟨_, _, cend, heq1, heq2, rfl, rfl⟩ := extractConsts_three hx
                      cases heq1; cases heq2
                      cases cend with
                      | Bool eBool =>
                        obtain ⟨bs, heval_zero, hbs8, _, _⟩ := eval_integerToByteString_zero_word64 (sv := sv) eBool hwa'
                        rw [show [CekValue.VCon (.Integer x), .VCon (.Integer 0), .VCon (.Bool eBool)] =
                            [Const.Integer x, .Integer 0, .Bool eBool].map CekValue.VCon from rfl,
                          evalBuiltin_consts _ _ rfl] at heval_zero
                        rw [hx] at heval; dsimp only at heval
                        cases hitb_c : evalBuiltinConst .IntegerToByteString
                            [Const.Integer x, Const.Integer 0, Const.Bool eBool] with
                        | none =>
                          rw [hitb_c] at heval; cases heval
                        | some c_itb =>
                          rw [hitb_c] at heval_zero heval
                          cases heval_zero; cases heval
                          dsimp only [BoundedSizeBSValue]
                          omega
                      | _ => rw [hx] at heval; dsimp [evalBuiltinConst] at heval; cases heval
              | _ => simp [NonNegInt64Value] at hwa'
            | _ => simp [NonNegInt64Value] at hwa'
          · rw [if_neg hw0] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨hw1, hw4⟩, hwMax⟩ := h
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
            · cases imp
            · cases heq
              rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · dsimp only [evalBuiltin] at heval
                rw [show evalBuiltinPassThrough .IntegerToByteString [wa, .VCon (.Integer w), wend] = none from rfl] at heval
                simp only at heval
                cases hx : extractConsts [wa, .VCon (.Integer w), wend] with
                | none => rw [hx] at heval; cases heval
                | some cs =>
                  obtain ⟨cx, _, cend, rfl, heq_w, rfl, rfl⟩ := extractConsts_three hx
                  cases heq_w
                  rw [hx] at heval; dsimp only at heval
                  cases cx with
                  | Integer x =>
                    cases cend with
                    | Bool eBool =>
                      cases hres : evalBuiltinConst .IntegerToByteString [Const.Integer x, Const.Integer w, Const.Bool eBool] with
                      | none => rw [hres] at heval; cases heval
                      | some c =>
                        rw [hres] at heval; cases heval
                        obtain ⟨bs, rfl⟩ := eval_integerToByteString_is_bytestring hres
                        have hsz := eval_integerToByteString_width_pos_size (sv := sv) hw1 (by omega) hres
                        dsimp only [BoundedSizeBSValue]
                        rw [hsz]; exact hwMax
                    | _ => dsimp [evalBuiltinConst] at heval; cases heval
                  | _ => dsimp [evalBuiltinConst] at heval; cases heval
      · cases h
    | _ => simp [boundedSizeByteString] at h

theorem smallSizeByteString_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (h : smallSizeByteString n Γ e = true) (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true) (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    BoundedSizeBSValue 4096 v :=
  boundedSizeByteString_sound hP n 4096 Γ e h hfacts hd hfresh hlow hv

/-! ## `FactRel` theorems for Rules 1–11 -/

/-- Rule 1: `AndByteString pad (.Var x) (.Var y)` / `OrByteString pad (.Var x) (.Var y)` ⟶ `.Var x`. -/
theorem bitwise_self_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {pad : Expr} {x y : VarId}
    (hb : b = .AndByteString ∨ b = .OrByteString)
    (hxy : (x == y) = true)
    (hbool : knownBoolean 64 Γ pad = true)
    (htot : totalWithFacts 64 Γ pad = true)
    (hbounded : boundedByteString 64 Γ (.Var x) = true) :
    FactRel G PF Γ (.App (.App (.App (.Builtin b) pad) (.Var x)) (.Var y)) (.Var x) := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfpad : freshIn env pad = true := hfresh.1.1.2
  obtain ⟨tf2, ty, htf2, hty, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, tx, htf1, htx, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tpad, htpad, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  have htx_eq : tx = ty := by
    rw [lowerTotalExpr_var, envLookupT_congr hxy env] at htx
    rw [lowerTotalExpr_var] at hty
    rw [htx] at hty; cases hty; rfl
  subst htx_eq
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vpad, hvpad⟩ := totalWithFacts_sound PF_hP 64 Γ pad htot hF hd hfpad
    (wellSized_of_wellFormed henv) htpad
  have hbp := knownBoolean_sound PF_hP 64 Γ pad hbool hF hd hfpad htpad hvpad
  cases vpad with
  | VCon c =>
    cases c with
    | Bool bpad =>
      obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some htx
      obtain ⟨w, hw_lookup⟩ := wellSized_of_wellFormed henv (i + 1) (by omega)
        (by have := envLookupT_bound env x i hi; omega)
      have hvar : Halts ρ (.Var (i + 1)) w := halts_var_of_lookup hw_lookup
      obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ (.Var x) hbounded hF hd htx hvar
      rcases hb with rfl | rfl
      · have heval := eval_andByteString_self (sv := sv) bpad bs hok
        have hlhs1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .AndByteString) tpad) (.Var (i + 1))) (.Var (i + 1))))
            (.compute (.funV (.VBuiltin .AndByteString [] (.more .argV (.more .argV (.one .argV)))) ::
              .arg (.Var (i + 1)) ρ :: .arg (.Var (i + 1)) ρ :: π) ρ tpad) :=
          reaches_of_steps 5 rfl
        have hlhs2 : Reaches
            (.compute (.funV (.VBuiltin .AndByteString [] (.more .argV (.more .argV (.one .argV)))) ::
              .arg (.Var (i + 1)) ρ :: .arg (.Var (i + 1)) ρ :: π) ρ tpad)
            (.ret π (.VCon (.ByteString bs))) := by
          refine reaches_trans (halts_on_stack hvpad _) ?_
          refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
          refine reaches_trans (halts_on_stack hvar _) ?_
          refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
          refine reaches_trans (halts_on_stack hvar _) ?_
          exact ret_builtin_final rfl rfl heval
        exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (halts_on_stack hvar π) (obsRefines_refl _)
      · have heval := eval_orByteString_self (sv := sv) bpad bs hok
        have hlhs1 : Reaches
            (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .OrByteString) tpad) (.Var (i + 1))) (.Var (i + 1))))
            (.compute (.funV (.VBuiltin .OrByteString [] (.more .argV (.more .argV (.one .argV)))) ::
              .arg (.Var (i + 1)) ρ :: .arg (.Var (i + 1)) ρ :: π) ρ tpad) :=
          reaches_of_steps 5 rfl
        have hlhs2 : Reaches
            (.compute (.funV (.VBuiltin .OrByteString [] (.more .argV (.more .argV (.one .argV)))) ::
              .arg (.Var (i + 1)) ρ :: .arg (.Var (i + 1)) ρ :: π) ρ tpad)
            (.ret π (.VCon (.ByteString bs))) := by
          refine reaches_trans (halts_on_stack hvpad _) ?_
          refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
          refine reaches_trans (halts_on_stack hvar _) ?_
          refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
          refine reaches_trans (halts_on_stack hvar _) ?_
          exact ret_builtin_final rfl rfl heval
        exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (halts_on_stack hvar π) (obsRefines_refl _)
    | _ => simp [BoolValue] at hbp
  | _ => simp [BoolValue] at hbp

/-- Rule 2 (left): `And/Or/XorByteString false #"" rhs ⟶ #""`. -/
theorem bitwise_false_empty_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {rhs : Expr}
    (hb : b = .AndByteString ∨ b = .OrByteString ∨ b = .XorByteString)
    (hbounded : boundedByteString 64 Γ rhs = true)
    (htot : totalWithFacts 64 Γ rhs = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin b) (.Lit (.Bool false, .AtomicType .TypeBool)))
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) rhs)
      (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfrhs : freshIn env rhs = true := hfresh.2
  obtain ⟨tf2, trhs, htf2, htrhs, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, te, htf1, hte, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tpad, htpad, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  rw [lowerTotalExpr_lit] at htpad hte; cases htpad; cases hte
  refine ⟨.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vrhs, hvrhs⟩ := totalWithFacts_sound PF_hP 64 Γ rhs htot hF hd hfrhs
    (wellSized_of_wellFormed henv) htrhs
  obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ rhs hbounded hF hd htrhs hvrhs
  rcases hb with rfl | rfl | rfl
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .AndByteString) (.Constant (.Bool false, .AtomicType .TypeBool)))
          (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) trhs))
        (.compute (.funV (.VBuiltin .AndByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool false)]
          (.one .argV)) :: π) ρ trhs) :=
      reaches_of_steps 11 rfl
    have hlhs2 : Reaches
        (.compute (.funV (.VBuiltin .AndByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool false)]
          (.one .argV)) :: π) ρ trhs)
        (.ret π (.VCon (.ByteString ByteArray.empty))) :=
      reaches_trans (halts_on_stack hvrhs _)
        (ret_builtin_final rfl rfl (eval_bitwise_false_empty_left .AndByteString (.inl rfl) bs hok))
    exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (reaches_of_steps 1 rfl) (obsRefines_refl _)
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .OrByteString) (.Constant (.Bool false, .AtomicType .TypeBool)))
          (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) trhs))
        (.compute (.funV (.VBuiltin .OrByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool false)]
          (.one .argV)) :: π) ρ trhs) :=
      reaches_of_steps 11 rfl
    have hlhs2 : Reaches
        (.compute (.funV (.VBuiltin .OrByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool false)]
          (.one .argV)) :: π) ρ trhs)
        (.ret π (.VCon (.ByteString ByteArray.empty))) :=
      reaches_trans (halts_on_stack hvrhs _)
        (ret_builtin_final rfl rfl (eval_bitwise_false_empty_left .OrByteString (.inr (.inl rfl)) bs hok))
    exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (reaches_of_steps 1 rfl) (obsRefines_refl _)
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .XorByteString) (.Constant (.Bool false, .AtomicType .TypeBool)))
          (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) trhs))
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool false)]
          (.one .argV)) :: π) ρ trhs) :=
      reaches_of_steps 11 rfl
    have hlhs2 : Reaches
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool false)]
          (.one .argV)) :: π) ρ trhs)
        (.ret π (.VCon (.ByteString ByteArray.empty))) :=
      reaches_trans (halts_on_stack hvrhs _)
        (ret_builtin_final rfl rfl (eval_bitwise_false_empty_left .XorByteString (.inr (.inr rfl)) bs hok))
    exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (reaches_of_steps 1 rfl) (obsRefines_refl _)

/-- Rule 2 (right): `And/Or/XorByteString false lhs #"" ⟶ #""`. -/
theorem bitwise_false_empty_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {lhs : Expr}
    (hb : b = .AndByteString ∨ b = .OrByteString ∨ b = .XorByteString)
    (hbounded : boundedByteString 64 Γ lhs = true)
    (htot : totalWithFacts 64 Γ lhs = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin b) (.Lit (.Bool false, .AtomicType .TypeBool))) lhs)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
      (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hflhs : freshIn env lhs = true := hfresh.1.2
  obtain ⟨tf2, te, htf2, hte, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, tlhs, htf1, htlhs, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tpad, htpad, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  rw [lowerTotalExpr_lit] at htpad hte; cases htpad; cases hte
  refine ⟨.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vlhs, hvlhs⟩ := totalWithFacts_sound PF_hP 64 Γ lhs htot hF hd hflhs
    (wellSized_of_wellFormed henv) htlhs
  obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ lhs hbounded hF hd htlhs hvlhs
  rcases hb with rfl | rfl | rfl
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .AndByteString) (.Constant (.Bool false, .AtomicType .TypeBool)))
          tlhs) (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
        (.compute (.funV (.VBuiltin .AndByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs) :=
      reaches_of_steps 8 rfl
    have hlhs2 : Reaches
        (.compute (.funV (.VBuiltin .AndByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs)
        (.ret π (.VCon (.ByteString ByteArray.empty))) := by
      refine reaches_trans (halts_on_stack hvlhs _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact ret_builtin_final rfl rfl (eval_bitwise_false_empty_right .AndByteString (.inl rfl) bs hok)
    exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (reaches_of_steps 1 rfl) (obsRefines_refl _)
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .OrByteString) (.Constant (.Bool false, .AtomicType .TypeBool)))
          tlhs) (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
        (.compute (.funV (.VBuiltin .OrByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs) :=
      reaches_of_steps 8 rfl
    have hlhs2 : Reaches
        (.compute (.funV (.VBuiltin .OrByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs)
        (.ret π (.VCon (.ByteString ByteArray.empty))) := by
      refine reaches_trans (halts_on_stack hvlhs _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact ret_builtin_final rfl rfl (eval_bitwise_false_empty_right .OrByteString (.inr (.inl rfl)) bs hok)
    exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (reaches_of_steps 1 rfl) (obsRefines_refl _)
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .XorByteString) (.Constant (.Bool false, .AtomicType .TypeBool)))
          tlhs) (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs) :=
      reaches_of_steps 8 rfl
    have hlhs2 : Reaches
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs)
        (.ret π (.VCon (.ByteString ByteArray.empty))) := by
      refine reaches_trans (halts_on_stack hvlhs _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact ret_builtin_final rfl rfl (eval_bitwise_false_empty_right .XorByteString (.inr (.inr rfl)) bs hok)
    exact obsRefines_of_reaches (reaches_trans hlhs1 hlhs2) (reaches_of_steps 1 rfl) (obsRefines_refl _)

/-- Rule 3 (left): `Or/XorByteString true #"" rhs ⟶ rhs`. -/
theorem orXor_true_empty_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {rhs : Expr}
    (hb : b = .OrByteString ∨ b = .XorByteString)
    (hbounded : boundedByteString 64 Γ rhs = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin b) (.Lit (.Bool true, .AtomicType .TypeBool)))
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) rhs)
      rhs := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tf2, trhs, htf2, htrhs, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, te, htf1, hte, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tpad, htpad, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  rw [lowerTotalExpr_lit] at htpad hte; cases htpad; cases hte
  refine ⟨trhs, htrhs, ?_⟩
  intro ρ π _ _ _ hF
  rcases hb with rfl | rfl
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .OrByteString) (.Constant (.Bool true, .AtomicType .TypeBool)))
          (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) trhs))
        (.compute (.funV (.VBuiltin .OrByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool true)]
          (.one .argV)) :: π) ρ trhs) :=
      reaches_of_steps 11 rfl
    refine obsRefines_of_reaches hlhs1 (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vrhs hvrhs
    obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ rhs hbounded hF hd htrhs hvrhs
    exact obsRefines_of_reaches (ret_builtin_final rfl rfl (eval_orXor_true_empty_left .OrByteString (.inl rfl) bs hok))
      (reaches_refl _) (obsRefines_refl _)
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .XorByteString) (.Constant (.Bool true, .AtomicType .TypeBool)))
          (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) trhs))
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.ByteString ByteArray.empty), .VCon (.Bool true)]
          (.one .argV)) :: π) ρ trhs) :=
      reaches_of_steps 11 rfl
    refine obsRefines_of_reaches hlhs1 (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vrhs hvrhs
    obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ rhs hbounded hF hd htrhs hvrhs
    exact obsRefines_of_reaches (ret_builtin_final rfl rfl (eval_orXor_true_empty_left .XorByteString (.inr rfl) bs hok))
      (reaches_refl _) (obsRefines_refl _)

/-- Rule 3 (right): `Or/XorByteString true lhs #"" ⟶ lhs`. -/
theorem orXor_true_empty_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {lhs : Expr}
    (hb : b = .OrByteString ∨ b = .XorByteString)
    (hbounded : boundedByteString 64 Γ lhs = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin b) (.Lit (.Bool true, .AtomicType .TypeBool))) lhs)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
      lhs := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tf2, te, htf2, hte, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, tlhs, htf1, htlhs, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tpad, htpad, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  rw [lowerTotalExpr_lit] at htpad hte; cases htpad; cases hte
  refine ⟨tlhs, htlhs, ?_⟩
  intro ρ π _ _ _ hF
  rcases hb with rfl | rfl
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .OrByteString) (.Constant (.Bool true, .AtomicType .TypeBool)))
          tlhs) (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
        (.compute (.funV (.VBuiltin .OrByteString [.VCon (.Bool true)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs) :=
      reaches_of_steps 8 rfl
    refine obsRefines_of_reaches hlhs1 (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vlhs hvlhs
    obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ lhs hbounded hF hd htlhs hvlhs
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .OrByteString [.VCon (.Bool true)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π)
          (.VCon (.ByteString bs)))
        (.ret π (.VCon (.ByteString bs))) :=
      reaches_trans (ret_builtin_partial_arg rfl rfl)
        (reaches_trans (reaches_of_steps 1 rfl)
          (ret_builtin_final rfl rfl (eval_orXor_true_empty_right .OrByteString (.inl rfl) bs hok)))
    exact obsRefines_of_reaches hfinL (reaches_refl _) (obsRefines_refl _)
  · have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .XorByteString) (.Constant (.Bool true, .AtomicType .TypeBool)))
          tlhs) (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.Bool true)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π) ρ tlhs) :=
      reaches_of_steps 8 rfl
    refine obsRefines_of_reaches hlhs1 (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vlhs hvlhs
    obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ lhs hbounded hF hd htlhs hvlhs
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .XorByteString [.VCon (.Bool true)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π)
          (.VCon (.ByteString bs)))
        (.ret π (.VCon (.ByteString bs))) :=
      reaches_trans (ret_builtin_partial_arg rfl rfl)
        (reaches_trans (reaches_of_steps 1 rfl)
          (ret_builtin_final rfl rfl (eval_orXor_true_empty_right .XorByteString (.inr rfl) bs hok)))
    exact obsRefines_of_reaches hfinL (reaches_refl _) (obsRefines_refl _)

/-- Rule 4: `XorByteString false (Complement a) (Complement b) ⟶ XorByteString false a b`. -/
theorem xor_complement_complement_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a b : Expr}
    (ha : boundedByteString 64 Γ a = true)
    (hb : boundedByteString 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .XorByteString) (.Lit (.Bool false, .AtomicType .TypeBool)))
        (.App (.Builtin .ComplementByteString) a)) (.App (.Builtin .ComplementByteString) b))
      (.App (.App (.App (.Builtin .XorByteString) (.Lit (.Bool false, .AtomicType .TypeBool))) a) b) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tf2, tcb, htf2, htcb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, tca, htf1, htca, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tpad, htpad, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  rw [lowerTotalExpr_lit] at htpad; cases htpad
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin htca
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_unary_builtin htcb
  refine ⟨.Apply (.Apply (.Apply (.Builtin .XorByteString) (.Constant (.Bool false, .AtomicType .TypeBool))) ta) tb,
    ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app,
      lowerTotalExpr_builtin, lowerTotalExpr_lit, hta, htb]; rfl
  · intro ρ π _ _ _ hF
    have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .XorByteString)
          (.Constant (.Bool false, .AtomicType .TypeBool)))
          (.Apply (.Builtin .ComplementByteString) ta)) (.Apply (.Builtin .ComplementByteString) tb)))
        (.compute (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
          .funV (.VBuiltin .XorByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Builtin .ComplementByteString) tb) ρ :: π) ρ ta) :=
      reaches_of_steps 11 rfl
    have hrhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .XorByteString)
          (.Constant (.Bool false, .AtomicType .TypeBool))) ta) tb))
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg tb ρ :: π) ρ ta) :=
      reaches_of_steps 8 rfl
    refine obsRefines_of_reaches hlhs1 hrhs1 ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨ba, rfl, hoka⟩ := boundedByteString_sound PF_produces 64 Γ a ha hF hd hta hva
    obtain ⟨hca_step, _, _⟩ := eval_complementBS_step ba hoka
    have hlhs2 : Reaches
        (.ret (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
          .funV (.VBuiltin .XorByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Builtin .ComplementByteString) tb) ρ :: π) (.VCon (.ByteString ba)))
        (.compute (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
          .funV (.VBuiltin .XorByteString [.VCon (.ByteString _), .VCon (.Bool false)] (.one .argV)) :: π)
          ρ tb) :=
      reaches_trans (ret_builtin_final rfl rfl hca_step)
        (reaches_trans (ret_builtin_partial_arg rfl rfl) (reaches_of_steps 3 rfl))
    have hrhs2 : Reaches
        (.ret (.funV (.VBuiltin .XorByteString [.VCon (.Bool false)] (.more .argV (.one .argV))) ::
          .arg tb ρ :: π) (.VCon (.ByteString ba)))
        (.compute (.funV (.VBuiltin .XorByteString [.VCon (.ByteString ba), .VCon (.Bool false)]
          (.one .argV)) :: π) ρ tb) :=
      ret_builtin_partial_arg rfl rfl
    refine obsRefines_of_reaches hlhs2 hrhs2 ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨bb, rfl, hokb⟩ := boundedByteString_sound PF_produces 64 Γ b hb hF hd htb hvb
    obtain ⟨ba'₁, bb'₁, res₁, hca₁, hcb₁, hxor'₁, hxor₁⟩ :=
      eval_xorByteString_false_complement ba bb hoka hokb
    have hba'_eq : ba'₁ = Id.run (forIn (m := Id) [:ba.size] (ByteArray.emptyWithCapacity ba.size)
        (fun i acc => pure (.yield (acc.push (ba.get! i ^^^ 0xFF))))) := by
      rw [hca_step] at hca₁; cases hca₁; rfl
    subst hba'_eq
    have hlhs3 : Reaches
        (.ret (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
          .funV (.VBuiltin .XorByteString [.VCon (.ByteString _), .VCon (.Bool false)] (.one .argV)) :: π)
          (.VCon (.ByteString bb)))
        (.ret π (.VCon (.ByteString res₁))) :=
      reaches_trans (ret_builtin_final rfl rfl hcb₁) (ret_builtin_final rfl rfl hxor'₁)
    have hrhs3 : Reaches
        (.ret (.funV (.VBuiltin .XorByteString [.VCon (.ByteString ba), .VCon (.Bool false)]
          (.one .argV)) :: π) (.VCon (.ByteString bb)))
        (.ret π (.VCon (.ByteString res₁))) :=
      ret_builtin_final rfl rfl hxor₁
    exact obsRefines_of_reaches hlhs3 hrhs3 (obsRefines_refl _)

/-- Rule 5: `ComplementByteString (ReplicateByte n b) ⟶ ReplicateByte n (255 - b)`. -/
theorem complement_replicateByte_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {n b : Int} {tyN tyB : BuiltinType}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    FactRel G PF Γ
      (.App (.Builtin .ComplementByteString)
        (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, tyN))) (.Lit (.Integer b, tyB))))
      (.App (.App (.Builtin .ReplicateByte)
        (.Lit (.Integer n, .AtomicType .TypeInteger)))
        (.Lit (.Integer (255 - b), .AtomicType .TypeInteger))) := by
  intro env t _ _ _ _ _ hlow
  obtain ⟨trep, htrep, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary_builtin htrep
  rw [lowerTotalExpr_lit] at htn htb; cases htn; cases htb
  refine ⟨.Apply (.Apply (.Builtin .ReplicateByte)
      (.Constant (.Integer n, .AtomicType .TypeInteger)))
      (.Constant (.Integer (255 - b), .AtomicType .TypeInteger)), ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, lowerTotalExpr_builtin,
      lowerTotalExpr_lit, lowerTotalExpr_lit]; rfl
  · intro ρ π _ _ _ _
    obtain ⟨bs, bs', hrep1, hcomp, hrep2⟩ := eval_complement_replicateByte (sv := sv) hn0 hn8 hb
    have hlhs : Reaches
        (.compute π ρ (.Apply (.Builtin .ComplementByteString)
          (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyN))) (.Constant (.Integer b, tyB)))))
        (.ret π (.VCon (.ByteString bs'))) :=
      reaches_trans (reaches_of_steps 11 rfl)
        (reaches_trans (ret_builtin_final rfl rfl hrep1) (ret_builtin_final rfl rfl hcomp))
    have hrhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ReplicateByte)
          (.Constant (.Integer n, .AtomicType .TypeInteger)))
          (.Constant (.Integer (255 - b), .AtomicType .TypeInteger))))
        (.ret π (.VCon (.ByteString bs'))) :=
      reaches_trans (reaches_of_steps 8 rfl) (ret_builtin_final rfl rfl hrep2)
    exact obsRefines_of_reaches hlhs hrhs (obsRefines_refl _)

/-- Rule 6: `LengthOfByteString (ShiftByteString bs n)` / `LengthOfByteString (RotateByteString bs n)`
    ⟶ `LengthOfByteString bs`. -/
theorem lengthOf_shiftRotate_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {bs : Expr} {n : Int} {tyN : BuiltinType}
    (hb : b = .ShiftByteString ∨ b = .RotateByteString)
    (hn : int64Ok n = true)
    (hk : knownByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.Builtin .LengthOfByteString)
        (.App (.App (.Builtin b) bs) (.Lit (.Integer n, tyN))))
      (.App (.Builtin .LengthOfByteString) bs) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tinner, htinner, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tbs, tn, htbs, htn, rfl⟩ := lowerTotalExpr_binary_builtin htinner
  rw [lowerTotalExpr_lit] at htn; cases htn
  refine ⟨.Apply (.Builtin .LengthOfByteString) tbs, ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htbs]; rfl
  · intro ρ π _ _ _ hF
    rcases hb with rfl | rfl
    · have hlhs1 : Reaches
          (.compute π ρ (.Apply (.Builtin .LengthOfByteString)
            (.Apply (.Apply (.Builtin .ShiftByteString) tbs) (.Constant (.Integer n, tyN)))))
          (.compute (.funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer n, tyN)) ρ ::
            .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) ρ tbs) :=
        reaches_of_steps 7 rfl
      have hrhs1 : Reaches
          (.compute π ρ (.Apply (.Builtin .LengthOfByteString) tbs))
          (.compute (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) ρ tbs) :=
        reaches_of_steps 3 rfl
      refine obsRefines_of_reaches hlhs1 hrhs1 ?_
      refine obsRefines_of_continuation ?_
      intro vbs hvbs
      obtain ⟨bsVal, rfl⟩ := knownByteString_sound PF_produces 64 Γ bs hk hF hd htbs hvbs
      obtain ⟨r, hshift, hsz⟩ := eval_shiftBS_size (sv := sv) bsVal n hn
      have hfinL : Reaches
          (.ret (.funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer n, tyN)) ρ ::
            .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) (.VCon (.ByteString bsVal)))
          (.ret π (.VCon (.Integer (Int.ofNat bsVal.size)))) := by
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (ret_builtin_final rfl rfl hshift) ?_
        rw [← hsz]
        exact ret_builtin_final rfl rfl (eval_lengthOfByteString r)
      exact obsRefines_of_reaches hfinL (ret_builtin_final rfl rfl (eval_lengthOfByteString bsVal))
        (obsRefines_refl _)
    · have hlhs1 : Reaches
          (.compute π ρ (.Apply (.Builtin .LengthOfByteString)
            (.Apply (.Apply (.Builtin .RotateByteString) tbs) (.Constant (.Integer n, tyN)))))
          (.compute (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer n, tyN)) ρ ::
            .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) ρ tbs) :=
        reaches_of_steps 7 rfl
      have hrhs1 : Reaches
          (.compute π ρ (.Apply (.Builtin .LengthOfByteString) tbs))
          (.compute (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) ρ tbs) :=
        reaches_of_steps 3 rfl
      refine obsRefines_of_reaches hlhs1 hrhs1 ?_
      refine obsRefines_of_continuation ?_
      intro vbs hvbs
      obtain ⟨bsVal, rfl⟩ := knownByteString_sound PF_produces 64 Γ bs hk hF hd htbs hvbs
      obtain ⟨r, hrot, hsz⟩ := eval_rotateBS_size (sv := sv) bsVal n hn
      have hfinL : Reaches
          (.ret (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer n, tyN)) ρ ::
            .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) (.VCon (.ByteString bsVal)))
          (.ret π (.VCon (.Integer (Int.ofNat bsVal.size)))) := by
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (ret_builtin_final rfl rfl hrot) ?_
        rw [← hsz]
        exact ret_builtin_final rfl rfl (eval_lengthOfByteString r)
      exact obsRefines_of_reaches hfinL (ret_builtin_final rfl rfl (eval_lengthOfByteString bsVal))
        (obsRefines_refl _)

/-- Rule 7: `RotateByteString (RotateByteString bs n) m ⟶ if n + m == 0 then bs else RotateByteString bs (n + m)`. -/
theorem rotate_rotate_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {bs : Expr} {n m : Int} {tyN tyM : BuiltinType}
    (hn : int64Ok n = true) (hm : int64Ok m = true) (hnm : int64Ok (n + m) = true)
    (hk : knownByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .RotateByteString)
        (.App (.App (.Builtin .RotateByteString) bs) (.Lit (.Integer n, tyN))))
        (.Lit (.Integer m, tyM)))
      (if n + m == 0 then bs
       else .App (.App (.Builtin .RotateByteString) bs)
         (.Lit (.Integer (n + m), .AtomicType .TypeInteger))) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tf1, tm, htf1, htm, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨b1, hrot1, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  obtain ⟨tbs, tn, htbs, htn, rfl⟩ := lowerTotalExpr_binary_builtin hrot1
  rw [lowerTotalExpr_lit] at htn htm; cases htn; cases htm
  by_cases hzero : n + m == 0
  · have hzero_eq : n + m = 0 := by simpa using hzero
    rw [if_pos hzero]
    refine ⟨tbs, htbs, ?_⟩
    intro ρ π _ _ _ hF
    have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .RotateByteString)
          (.Apply (.Apply (.Builtin .RotateByteString) tbs) (.Constant (.Integer n, tyN))))
          (.Constant (.Integer m, tyM))))
        (.compute (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer n, tyN)) ρ ::
          .funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer m, tyM)) ρ :: π) ρ tbs) :=
      reaches_of_steps 8 rfl
    refine obsRefines_of_reaches hlhs1 (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vbs hvbs
    obtain ⟨bsVal, rfl⟩ := knownByteString_sound PF_produces 64 Γ bs hk hF hd htbs hvbs
    obtain ⟨r1, r2, hr1, hr2, hzero_res, _⟩ := eval_rotateBS_compose (sv := sv) bsVal hn hm hnm
    rw [hzero_res hzero_eq] at hr2
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer n, tyN)) ρ ::
          .funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer m, tyM)) ρ :: π) (.VCon (.ByteString bsVal)))
        (.ret π (.VCon (.ByteString bsVal))) := by
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (ret_builtin_final rfl rfl hr1) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact ret_builtin_final rfl rfl hr2
    exact obsRefines_of_reaches hfinL (reaches_refl _) (obsRefines_refl _)
  · have hzero_ne : n + m ≠ 0 := by simpa using hzero
    rw [if_neg hzero]
    refine ⟨.Apply (.Apply (.Builtin .RotateByteString) tbs)
        (.Constant (.Integer (n + m), .AtomicType .TypeInteger)), ?_, ?_⟩
    · rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htbs,
        lowerTotalExpr_lit]; rfl
    · intro ρ π _ _ _ hF
      have hlhs1 : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .RotateByteString)
            (.Apply (.Apply (.Builtin .RotateByteString) tbs) (.Constant (.Integer n, tyN))))
            (.Constant (.Integer m, tyM))))
          (.compute (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer n, tyN)) ρ ::
            .funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer m, tyM)) ρ :: π) ρ tbs) :=
        reaches_of_steps 8 rfl
      have hrhs1 : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin .RotateByteString) tbs)
            (.Constant (.Integer (n + m), .AtomicType .TypeInteger))))
          (.compute (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer (n + m), .AtomicType .TypeInteger)) ρ :: π) ρ tbs) :=
        reaches_of_steps 4 rfl
      refine obsRefines_of_reaches hlhs1 hrhs1 ?_
      refine obsRefines_of_continuation ?_
      intro vbs hvbs
      obtain ⟨bsVal, rfl⟩ := knownByteString_sound PF_produces 64 Γ bs hk hF hd htbs hvbs
      obtain ⟨r1, r2, hr1, hr2, _, hnz_res⟩ := eval_rotateBS_compose (sv := sv) bsVal hn hm hnm
      have hfinL : Reaches
          (.ret (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer n, tyN)) ρ ::
            .funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer m, tyM)) ρ :: π) (.VCon (.ByteString bsVal)))
          (.ret π (.VCon (.ByteString r2))) := by
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (ret_builtin_final rfl rfl hr1) ?_
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        exact ret_builtin_final rfl rfl hr2
      have hfinR : Reaches
          (.ret (.funV (.VBuiltin .RotateByteString [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer (n + m), .AtomicType .TypeInteger)) ρ :: π)
            (.VCon (.ByteString bsVal)))
          (.ret π (.VCon (.ByteString r2))) := by
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        exact ret_builtin_final rfl rfl (hnz_res hzero_ne)
      exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 8: `ShiftByteString (ShiftByteString bs n) m ⟶ ShiftByteString bs (n + m)` (same sign). -/
theorem shift_shift_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {bs : Expr} {n m : Int} {tyN tyM : BuiltinType}
    (hn : int64Ok n = true) (hm : int64Ok m = true) (hnm : int64Ok (n + m) = true)
    (hsign : (0 ≤ n ∧ 0 ≤ m) ∨ (n ≤ 0 ∧ m ≤ 0))
    (hk : knownByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ShiftByteString)
        (.App (.App (.Builtin .ShiftByteString) bs) (.Lit (.Integer n, tyN))))
        (.Lit (.Integer m, tyM)))
      (.App (.App (.Builtin .ShiftByteString) bs)
        (.Lit (.Integer (n + m), .AtomicType .TypeInteger))) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tf1, tm, htf1, htm, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨b1, hsh1, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  obtain ⟨tbs, tn, htbs, htn, rfl⟩ := lowerTotalExpr_binary_builtin hsh1
  rw [lowerTotalExpr_lit] at htn htm; cases htn; cases htm
  refine ⟨.Apply (.Apply (.Builtin .ShiftByteString) tbs)
      (.Constant (.Integer (n + m), .AtomicType .TypeInteger)), ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htbs,
      lowerTotalExpr_lit]; rfl
  · intro ρ π _ _ _ hF
    have hlhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ShiftByteString)
          (.Apply (.Apply (.Builtin .ShiftByteString) tbs) (.Constant (.Integer n, tyN))))
          (.Constant (.Integer m, tyM))))
        (.compute (.funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer n, tyN)) ρ ::
          .funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer m, tyM)) ρ :: π) ρ tbs) :=
      reaches_of_steps 8 rfl
    have hrhs1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ShiftByteString) tbs)
          (.Constant (.Integer (n + m), .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer (n + m), .AtomicType .TypeInteger)) ρ :: π) ρ tbs) :=
      reaches_of_steps 4 rfl
    refine obsRefines_of_reaches hlhs1 hrhs1 ?_
    refine obsRefines_of_continuation ?_
    intro vbs hvbs
    obtain ⟨bsVal, rfl⟩ := knownByteString_sound PF_produces 64 Γ bs hk hF hd htbs hvbs
    obtain ⟨r1, r2, hr1, hr2, hr12⟩ := eval_shiftBS_compose (sv := sv) bsVal hn hm hnm hsign
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer n, tyN)) ρ ::
          .funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer m, tyM)) ρ :: π) (.VCon (.ByteString bsVal)))
        (.ret π (.VCon (.ByteString r2))) := by
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (ret_builtin_final rfl rfl hr1) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact ret_builtin_final rfl rfl hr2
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .ShiftByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer (n + m), .AtomicType .TypeInteger)) ρ :: π)
          (.VCon (.ByteString bsVal)))
        (.ret π (.VCon (.ByteString r2))) := by
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact ret_builtin_final rfl rfl hr12
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 9: `CountSetBits (ReplicateByte n 0)` ⟶ `0` and `FindFirstSetBit (ReplicateByte n 0)` ⟶ `-1`. -/
theorem countOrFind_replicate_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {n : Int} {tyN tyB : BuiltinType}
    (hb : b = .CountSetBits ∨ b = .FindFirstSetBit)
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) :
    FactRel G PF Γ
      (.App (.Builtin b)
        (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, tyN))) (.Lit (.Integer 0, tyB))))
      (.Lit (.Integer (if b == .CountSetBits then 0 else -1), .AtomicType .TypeInteger)) := by
  intro env t _ _ _ _ _ hlow
  obtain ⟨trep, htrep, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary_builtin htrep
  rw [lowerTotalExpr_lit] at htn htb; cases htn; cases htb
  refine ⟨.Constant (.Integer (if b == .CountSetBits then 0 else -1), .AtomicType .TypeInteger),
    lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ _
  rcases hb with rfl | rfl
  · obtain ⟨bs, hrep, hcnt⟩ := eval_countSetBits_replicate_zero (sv := sv) hn0 hn8
    have hlhs : Reaches
        (.compute π ρ (.Apply (.Builtin .CountSetBits)
          (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyN))) (.Constant (.Integer 0, tyB)))))
        (.ret π (.VCon (.Integer 0))) :=
      reaches_trans (reaches_of_steps 11 rfl)
        (reaches_trans (ret_builtin_final rfl rfl hrep) (ret_builtin_final rfl rfl hcnt))
    exact obsRefines_of_reaches hlhs (reaches_of_steps 1 rfl) (obsRefines_refl _)
  · obtain ⟨bs, hrep, hffs⟩ := eval_findFirstSetBit_replicate_zero (sv := sv) hn0 hn8
    have hlhs : Reaches
        (.compute π ρ (.Apply (.Builtin .FindFirstSetBit)
          (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyN))) (.Constant (.Integer 0, tyB)))))
        (.ret π (.VCon (.Integer (-1)))) :=
      reaches_trans (reaches_of_steps 11 rfl)
        (reaches_trans (ret_builtin_final rfl rfl hrep) (ret_builtin_final rfl rfl hffs))
    exact obsRefines_of_reaches hlhs (reaches_of_steps 1 rfl) (obsRefines_refl _)

/-- Rule 10: `WriteBits bs [] val ⟶ bs` (`smallSizeByteString`, `knownBoolean val`, `totalWithFacts val`). -/
theorem writeBits_empty_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {bs val : Expr}
    (hsmall : smallSizeByteString 64 Γ bs = true)
    (hbool : knownBoolean 64 Γ val = true)
    (htot : totalWithFacts 64 Γ val = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .WriteBits) bs)
        (.Lit (.ConstList (.AtomicType .TypeInteger) [],
          .TypeOperator (.TypeList (.AtomicType .TypeInteger))))) val)
      bs := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.1.1.2
  have hfval : freshIn env val = true := hfresh.2
  obtain ⟨tf2, tval, htf2, htval, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, tidx, htf1, htidx, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  rw [lowerTotalExpr_lit] at htidx; cases htidx
  refine ⟨tbs, htbs, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vval, hvval⟩ := totalWithFacts_sound PF_hP 64 Γ val htot hF hd hfval
    (wellSized_of_wellFormed henv) htval
  have hbv := knownBoolean_sound PF_hP 64 Γ val hbool hF hd hfval htval hvval
  cases vval with
  | VCon c =>
    cases c with
    | Bool bval =>
      have hlhs1 : Reaches
          (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .WriteBits) tbs)
            (.Constant (.ConstList (.AtomicType .TypeInteger) [],
              .TypeOperator (.TypeList (.AtomicType .TypeInteger))))) tval))
          (.compute (.funV (.VBuiltin .WriteBits [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg (.Constant (.ConstList (.AtomicType .TypeInteger) [],
              .TypeOperator (.TypeList (.AtomicType .TypeInteger)))) ρ ::
            .arg tval ρ :: π) ρ tbs) :=
        reaches_of_steps 5 rfl
      refine obsRefines_of_reaches hlhs1 (reaches_refl _) ?_
      refine obsRefines_of_continuation ?_
      intro vbs hvbs
      have hbs_sz := smallSizeByteString_sound PF_hP 64 Γ bs hsmall hF hd hfbs htbs hvbs
      cases vbs with
      | VCon cbs =>
        cases cbs with
        | ByteString bsVal =>
          have hfinL : Reaches
              (.ret (.funV (.VBuiltin .WriteBits [] (.more .argV (.more .argV (.one .argV)))) ::
                .arg (.Constant (.ConstList (.AtomicType .TypeInteger) [],
                  .TypeOperator (.TypeList (.AtomicType .TypeInteger)))) ρ ::
                .arg tval ρ :: π) (.VCon (.ByteString bsVal)))
              (.ret π (.VCon (.ByteString bsVal))) := by
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (reaches_of_steps 1 rfl) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvval _) ?_
            exact ret_builtin_final rfl rfl (eval_writeBits_empty bsVal hbs_sz bval)
          exact obsRefines_of_reaches hfinL (reaches_refl _) (obsRefines_refl _)
        | _ => simp [BoundedSizeBSValue] at hbs_sz
      | _ => simp [BoundedSizeBSValue] at hbs_sz
    | _ => simp [BoolValue] at hbv
  | _ => simp [BoolValue] at hbv

/-- Rule 11: `ByteStringToInteger e1 (IntegerToByteString e2 0 x) ⟶ x` (`e1 == e2`, `nonNegBoundedInt64 x`). -/
theorem byteStringToInteger_integerToByteString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {e1 e2 : Bool} {ty1 ty2 ty0 : BuiltinType} {x : Expr}
    (he : e1 = e2)
    (hnonneg : nonNegBoundedInt64 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, ty1)))
        (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, ty2)))
          (.Lit (.Integer 0, ty0))) x))
      x := by
  subst he
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx : freshIn env x = true := hfresh.2.2
  obtain ⟨tf1, tinner, htf1, htinner, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨te1, hte1, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  rw [lowerTotalExpr_lit] at hte1; cases hte1
  obtain ⟨tf2, tx, htf2, htx, rfl⟩ := lowerTotalExpr_app_some htinner
  obtain ⟨te2, t0, hte2, ht0, rfl⟩ := lowerTotalExpr_binary_builtin htf2
  rw [lowerTotalExpr_lit] at hte2 ht0; cases hte2; cases ht0
  refine ⟨tx, htx, ?_⟩
  intro ρ π _ _ _ hF
  have hlhs1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .ByteStringToInteger) (.Constant (.Bool e1, ty1)))
        (.Apply (.Apply (.Apply (.Builtin .IntegerToByteString) (.Constant (.Bool e1, ty2)))
          (.Constant (.Integer 0, ty0))) tx)))
      (.compute (.funV (.VBuiltin .IntegerToByteString [.VCon (.Integer 0), .VCon (.Bool e1)]
          (.one .argV)) ::
        .funV (.VBuiltin .ByteStringToInteger [.VCon (.Bool e1)] (.one .argV)) :: π) ρ tx) :=
    reaches_of_steps 18 rfl
  refine obsRefines_of_reaches hlhs1 (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vx hvx
  have hx_val := nonNegBoundedInt64_sound PF_hP 64 Γ x hnonneg hF hd hfx htx hvx
  cases vx with
  | VCon cx =>
    cases cx with
    | Integer n =>
      obtain ⟨bs, hitb, _, _, hbs2i⟩ := eval_integerToByteString_zero_word64 (sv := sv) e1 hx_val
      have hfinL : Reaches
          (.ret (.funV (.VBuiltin .IntegerToByteString [.VCon (.Integer 0), .VCon (.Bool e1)]
              (.one .argV)) ::
            .funV (.VBuiltin .ByteStringToInteger [.VCon (.Bool e1)] (.one .argV)) :: π)
            (.VCon (.Integer n)))
          (.ret π (.VCon (.Integer n))) :=
        reaches_trans (ret_builtin_final rfl rfl hitb) (ret_builtin_final rfl rfl hbs2i)
      exact obsRefines_of_reaches hfinL (reaches_refl _) (obsRefines_refl _)
    | _ => simp [NonNegInt64Value] at hx_val
  | _ => simp [NonNegInt64Value] at hx_val

/-! ## Freshness and top-level `FactRel` for `bitwiseByteRewrite` and `bitwiseByteWalk` -/

omit sv in
private theorem bitwiseByteRewrite_and_gen_fresh {Γ : List (VarId × Expr)} {a2 a1 rhs : Expr} {env : List VarId}
    (hf : freshIn env (.App (.App (.App (.Builtin .AndByteString) a2) a1) rhs) = true)
    (hrewr : bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .AndByteString) a2) a1) rhs) =
      match asBoolLit a2 with
      | some false =>
        if isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
            totalWithFacts 64 Γ rhs && semanticTraceFree rhs then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else if isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1 then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else .App (.App (.App (.Builtin .AndByteString) a2) a1) rhs
      | _ => .App (.App (.App (.Builtin .AndByteString) a2) a1) rhs) :
    freshIn env (bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .AndByteString) a2) a1) rhs)) = true := by
  rw [hrewr]
  cases asBoolLit a2 with
  | none => exact hf
  | some padVal =>
    cases padVal
    · dsimp only
      by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
          totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
      · rw [if_pos hl]; simp [freshIn]
      · rw [if_neg hl]
        by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1) = true
        · rw [if_pos hr]; simp [freshIn]
        · rw [if_neg hr]; exact hf
    · exact hf

omit sv in
private theorem bitwiseByteRewrite_or_gen_fresh {Γ : List (VarId × Expr)} {a2 a1 rhs : Expr} {env : List VarId}
    (hf : freshIn env (.App (.App (.App (.Builtin .OrByteString) a2) a1) rhs) = true)
    (hrewr : bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .OrByteString) a2) a1) rhs) =
      match asBoolLit a2 with
      | some false =>
        if isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
            totalWithFacts 64 Γ rhs && semanticTraceFree rhs then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else if isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1 then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else .App (.App (.App (.Builtin .OrByteString) a2) a1) rhs
      | some true =>
        if isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs then rhs
        else if isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 then a1
        else .App (.App (.App (.Builtin .OrByteString) a2) a1) rhs
      | none => .App (.App (.App (.Builtin .OrByteString) a2) a1) rhs) :
    freshIn env (bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .OrByteString) a2) a1) rhs)) = true := by
  rw [hrewr]
  cases asBoolLit a2 with
  | none => exact hf
  | some padVal =>
    cases padVal
    · dsimp only
      by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
          totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
      · rw [if_pos hl]; simp [freshIn]
      · rw [if_neg hl]
        by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1) = true
        · rw [if_pos hr]; simp [freshIn]
        · rw [if_neg hr]; exact hf
    · dsimp only
      by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs) = true
      · rw [if_pos hl]; simp only [freshIn, Bool.and_eq_true] at hf; exact hf.2
      · rw [if_neg hl]
        by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1) = true
        · rw [if_pos hr]; simp only [freshIn, Bool.and_eq_true] at hf; exact hf.1.2
        · rw [if_neg hr]; exact hf

omit sv in
theorem bitwiseByteRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {env : List VarId}
    (hf : freshIn env e = true) :
    freshIn env (bitwiseByteRewrite Γ e) = true := by
  cases e with
  | App f rhs =>
    cases f with
    | Builtin b1 =>
      cases b1 with
      | ComplementByteString =>
        cases rhs with
        | App f' bLit =>
          cases f' with
          | App f'' nLit =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ReplicateByte =>
                dsimp only [bitwiseByteRewrite]
                cases hn : asReplicateCountLitAny nLit with
                | none => simp only []; exact hf
                | some n =>
                  cases hb : asWord8LitAny bLit with
                  | none => simp only []; exact hf
                  | some b => dsimp only; simp [freshIn]
              | _ => exact hf
            | _ => exact hf
          | _ => exact hf
        | _ => exact hf
      | LengthOfByteString =>
        cases rhs with
        | App f' nLit =>
          cases f' with
          | App f'' bs =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ShiftByteString =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : ((asInt64LitAny nLit).isSome && knownByteString 64 Γ bs) = true
                · rw [if_pos hc]; simp only [freshIn, Bool.and_eq_true] at hf ⊢; exact ⟨trivial, hf.2.1.2⟩
                · rw [if_neg hc]; exact hf
              | RotateByteString =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : ((asInt64LitAny nLit).isSome && knownByteString 64 Γ bs) = true
                · rw [if_pos hc]; simp only [freshIn, Bool.and_eq_true] at hf ⊢; exact ⟨trivial, hf.2.1.2⟩
                · rw [if_neg hc]; exact hf
              | _ => exact hf
            | _ => exact hf
          | _ => exact hf
        | _ => exact hf
      | CountSetBits =>
        cases rhs with
        | App f' bLit =>
          cases f' with
          | App f'' nLit =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ReplicateByte =>
                dsimp only [bitwiseByteRewrite]
                cases hn : asReplicateCountLitAny nLit with
                | none => simp only []; exact hf
                | some n =>
                  cases hb : asIntLitAny bLit with
                  | none => simp only []; exact hf
                  | some b =>
                    by_cases hb0 : b = 0
                    · subst hb0
                      split
                      · simp [freshIn]
                      · rename_i hne; exact absurd rfl (hne n rfl)
                    · cases b with
                      | ofNat k =>
                        cases k with
                        | zero => exact absurd rfl hb0
                        | succ _ => simp only []; exact hf
                      | negSucc _ => simp only []; exact hf
              | _ => exact hf
            | _ => exact hf
          | _ => exact hf
        | _ => exact hf
      | FindFirstSetBit =>
        cases rhs with
        | App f' bLit =>
          cases f' with
          | App f'' nLit =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ReplicateByte =>
                dsimp only [bitwiseByteRewrite]
                cases hn : asReplicateCountLitAny nLit with
                | none => simp only []; exact hf
                | some n =>
                  cases hb : asIntLitAny bLit with
                  | none => simp only []; exact hf
                  | some b =>
                    by_cases hb0 : b = 0
                    · subst hb0
                      split
                      · simp [freshIn]
                      · rename_i hne; exact absurd rfl (hne n rfl)
                    · cases b with
                      | ofNat k =>
                        cases k with
                        | zero => exact absurd rfl hb0
                        | succ _ => simp only []; exact hf
                      | negSucc _ => simp only []; exact hf
              | _ => exact hf
            | _ => exact hf
          | _ => exact hf
        | _ => exact hf
      | _ => exact hf
    | App f1 a1 =>
      cases f1 with
      | Builtin b2 =>
        cases b2 with
        | RotateByteString =>
          cases a1 with
          | App f' nLit =>
            cases f' with
            | App f'' bs =>
              cases f'' with
              | Builtin b'' =>
                cases b'' with
                | RotateByteString =>
                  dsimp only [bitwiseByteRewrite]
                  cases hn : asInt64LitAny nLit with
                  | none => simp only []; exact hf
                  | some n =>
                    cases hm : asInt64LitAny rhs with
                    | none => simp only []; exact hf
                    | some m =>
                      simp only []
                      by_cases hc : (int64Ok (n + m) && knownByteString 64 Γ bs) = true
                      · rw [if_pos hc]
                        by_cases hz : (n + m == 0) = true
                        · rw [if_pos hz]; simp only [freshIn, Bool.and_eq_true] at hf; exact hf.1.2.1.2
                        · rw [if_neg hz]; simp only [freshIn, Bool.and_eq_true] at hf ⊢; exact ⟨⟨trivial, hf.1.2.1.2⟩, trivial⟩
                      · rw [if_neg hc]; exact hf
                | _ => exact hf
              | _ => exact hf
            | _ => exact hf
          | _ => exact hf
        | ShiftByteString =>
          cases a1 with
          | App f' nLit =>
            cases f' with
            | App f'' bs =>
              cases f'' with
              | Builtin b'' =>
                cases b'' with
                | ShiftByteString =>
                  dsimp only [bitwiseByteRewrite]
                  cases hn : asInt64LitAny nLit with
                  | none => simp only []; exact hf
                  | some n =>
                    cases hm : asInt64LitAny rhs with
                    | none => simp only []; exact hf
                    | some m =>
                      simp only []
                      by_cases hc : (((0 ≤ n && 0 ≤ m) || (n ≤ 0 && m ≤ 0)) &&
                          int64Ok (n + m) && knownByteString 64 Γ bs) = true
                      · rw [if_pos hc]; simp only [freshIn, Bool.and_eq_true] at hf ⊢; exact ⟨⟨trivial, hf.1.2.1.2⟩, trivial⟩
                      · rw [if_neg hc]; exact hf
                | _ => exact hf
              | _ => exact hf
            | _ => exact hf
          | _ => exact hf
        | ByteStringToInteger =>
          cases a1 with
          | Lit p1 =>
            cases p1 with
            | mk c1 ty1 =>
              cases c1 with
              | Bool e1 =>
                cases rhs with
                | App f2 x =>
                  cases f2 with
                  | App f3 zLit =>
                    cases f3 with
                    | App f4 e2Lit =>
                      cases f4 with
                      | Builtin b4 =>
                        cases b4 with
                        | IntegerToByteString =>
                          cases e2Lit with
                          | Lit p2 =>
                            cases p2 with
                            | mk c2 ty2 =>
                              cases c2 with
                              | Bool e2 =>
                                cases zLit with
                                | Lit p0 =>
                                  cases p0 with
                                  | mk c0 ty0 =>
                                    cases c0 with
                                    | Integer z =>
                                      by_cases hz : z = 0
                                      · subst hz
                                        have hrewr : bitwiseByteRewrite Γ
                                            (.App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, ty1)))
                                              (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, ty2)))
                                                (.Lit (.Integer 0, ty0))) x)) =
                                          (if (e1 == e2) && nonNegBoundedInt64 64 Γ x then x
                                           else .App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, ty1)))
                                             (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, ty2)))
                                               (.Lit (.Integer 0, ty0))) x)) := rfl
                                        rw [hrewr]
                                        by_cases hc : ((e1 == e2) && nonNegBoundedInt64 64 Γ x) = true
                                        · rw [if_pos hc]; simp only [freshIn, Bool.and_eq_true] at hf; exact hf.2.2
                                        · rw [if_neg hc]; exact hf
                                      · cases z with
                                        | ofNat zn =>
                                          cases zn with
                                          | zero => exact absurd rfl hz
                                          | succ _ => exact hf
                                        | negSucc _ => exact hf
                                    | _ => exact hf
                                | _ => exact hf
                              | _ => exact hf
                          | _ => exact hf
                        | _ => exact hf
                      | _ => exact hf
                    | _ => exact hf
                  | _ => exact hf
                | _ => exact hf
              | _ => exact hf
          | _ => exact hf
        | _ => exact hf
      | App f2 a2 =>
        cases f2 with
        | Builtin b3 =>
          cases b3 with
          | AndByteString =>
            cases a1 with
            | Var x =>
              cases rhs with
              | Var y =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : (x == y && knownBoolean 64 Γ a2 && totalWithFacts 64 Γ a2 &&
                    semanticTraceFree a2 && boundedByteString 64 Γ (.Var x)) = true
                · rw [if_pos hc]
                  simp only [freshIn, Bool.and_eq_true] at hf ⊢
                · rw [if_neg hc]; exact hf
              | _ => exact bitwiseByteRewrite_and_gen_fresh hf rfl
            | _ => exact bitwiseByteRewrite_and_gen_fresh hf rfl
          | OrByteString =>
            cases a1 with
            | Var x =>
              cases rhs with
              | Var y =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : (x == y && knownBoolean 64 Γ a2 && totalWithFacts 64 Γ a2 &&
                    semanticTraceFree a2 && boundedByteString 64 Γ (.Var x)) = true
                · rw [if_pos hc]
                  simp only [freshIn, Bool.and_eq_true] at hf ⊢
                · rw [if_neg hc]; exact hf
              | _ => exact bitwiseByteRewrite_or_gen_fresh hf rfl
            | _ => exact bitwiseByteRewrite_or_gen_fresh hf rfl
          | XorByteString =>
            dsimp only [bitwiseByteRewrite]
            cases hpad : asBoolLit a2 with
            | none => simp only []; exact hf
            | some padVal =>
              cases padVal
              · simp only []
                by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
                    totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
                · rw [if_pos hl]; simp [freshIn]
                · rw [if_neg hl]
                  by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
                      totalWithFacts 64 Γ a1 && semanticTraceFree a1) = true
                  · rw [if_pos hr]; simp [freshIn]
                  · rw [if_neg hr]
                    cases a1 with
                    | App fa a' =>
                      cases fa with
                      | Builtin ba =>
                        cases ba with
                        | ComplementByteString =>
                          cases rhs with
                          | App fb b' =>
                            cases fb with
                            | Builtin bb =>
                              cases bb with
                              | ComplementByteString =>
                                simp only []
                                by_cases hcomp : (boundedByteString 64 Γ a' &&
                                    boundedByteString 64 Γ b') = true
                                · rw [if_pos hcomp]
                                  simp only [freshIn, Bool.and_eq_true] at hf ⊢
                                  simp_all
                                · rw [if_neg hcomp]; exact hf
                              | _ => exact hf
                            | _ => exact hf
                          | _ => exact hf
                        | _ => exact hf
                      | _ => exact hf
                    | _ => exact hf
              · simp only []
                by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs) = true
                · rw [if_pos hl]; simp only [freshIn, Bool.and_eq_true] at hf; exact hf.2
                · rw [if_neg hl]
                  by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1) = true
                  · rw [if_pos hr]; simp only [freshIn, Bool.and_eq_true] at hf; exact hf.1.2
                  · rw [if_neg hr]; exact hf
          | WriteBits =>
            dsimp only [bitwiseByteRewrite]
            by_cases hc : (isEmptyIntListLiteral a1 && smallSizeByteString 64 Γ a2 &&
                knownBoolean 64 Γ rhs && totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
            · rw [if_pos hc]; simp only [freshIn, Bool.and_eq_true] at hf; exact hf.1.1.2
            · rw [if_neg hc]; exact hf
          | _ => exact hf
        | _ => exact hf
      | _ => exact hf
    | _ => exact hf
  | _ => exact hf

private theorem bitwiseByteRewrite_and_gen_factRel {G : VarId → Prop}
    {Γ : List (VarId × Expr)} {a2 a1 rhs : Expr}
    (hrewr : bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .AndByteString) a2) a1) rhs) =
      match asBoolLit a2 with
      | some false =>
        if isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
            totalWithFacts 64 Γ rhs && semanticTraceFree rhs then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else if isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1 then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else .App (.App (.App (.Builtin .AndByteString) a2) a1) rhs
      | _ => .App (.App (.App (.Builtin .AndByteString) a2) a1) rhs) :
    FactRel G PF Γ (.App (.App (.App (.Builtin .AndByteString) a2) a1) rhs)
      (bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .AndByteString) a2) a1) rhs)) := by
  rw [hrewr]
  cases hpad : asBoolLit a2 with
  | none => exact FactRel.refl _ _ _ _
  | some padVal =>
    cases padVal
    · dsimp only
      by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
          totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
      · rw [if_pos hl]
        simp only [Bool.and_eq_true] at hl
        rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hl.1.1.1]
        exact bitwise_false_empty_left_factRel (.inl rfl) hl.1.1.2 hl.1.2
      · rw [if_neg hl]
        by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1) = true
        · rw [if_pos hr]
          simp only [Bool.and_eq_true] at hr
          rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hr.1.1.1]
          exact bitwise_false_empty_right_factRel (.inl rfl) hr.1.1.2 hr.1.2
        · rw [if_neg hr]; exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _

private theorem bitwiseByteRewrite_or_gen_factRel {G : VarId → Prop}
    {Γ : List (VarId × Expr)} {a2 a1 rhs : Expr}
    (hrewr : bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .OrByteString) a2) a1) rhs) =
      match asBoolLit a2 with
      | some false =>
        if isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
            totalWithFacts 64 Γ rhs && semanticTraceFree rhs then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else if isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1 then
          .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
        else .App (.App (.App (.Builtin .OrByteString) a2) a1) rhs
      | some true =>
        if isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs then rhs
        else if isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 then a1
        else .App (.App (.App (.Builtin .OrByteString) a2) a1) rhs
      | none => .App (.App (.App (.Builtin .OrByteString) a2) a1) rhs) :
    FactRel G PF Γ (.App (.App (.App (.Builtin .OrByteString) a2) a1) rhs)
      (bitwiseByteRewrite Γ (.App (.App (.App (.Builtin .OrByteString) a2) a1) rhs)) := by
  rw [hrewr]
  cases hpad : asBoolLit a2 with
  | none => exact FactRel.refl _ _ _ _
  | some padVal =>
    cases padVal
    · dsimp only
      by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
          totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
      · rw [if_pos hl]
        simp only [Bool.and_eq_true] at hl
        rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hl.1.1.1]
        exact bitwise_false_empty_left_factRel (.inr (.inl rfl)) hl.1.1.2 hl.1.2
      · rw [if_neg hl]
        by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
            totalWithFacts 64 Γ a1 && semanticTraceFree a1) = true
        · rw [if_pos hr]
          simp only [Bool.and_eq_true] at hr
          rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hr.1.1.1]
          exact bitwise_false_empty_right_factRel (.inr (.inl rfl)) hr.1.1.2 hr.1.2
        · rw [if_neg hr]; exact FactRel.refl _ _ _ _
    · dsimp only
      by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs) = true
      · rw [if_pos hl]
        simp only [Bool.and_eq_true] at hl
        rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hl.1]
        exact orXor_true_empty_left_factRel (.inl rfl) hl.2
      · rw [if_neg hl]
        by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1) = true
        · rw [if_pos hr]
          simp only [Bool.and_eq_true] at hr
          rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hr.1]
          exact orXor_true_empty_right_factRel (.inl rfl) hr.2
        · rw [if_neg hr]; exact FactRel.refl _ _ _ _

theorem bitwiseByteRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (bitwiseByteRewrite Γ e) := by
  cases e with
  | App f rhs =>
    cases f with
    | Builtin b1 =>
      cases b1 with
      | ComplementByteString =>
        cases rhs with
        | App f' bLit =>
          cases f' with
          | App f'' nLit =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ReplicateByte =>
                dsimp only [bitwiseByteRewrite]
                cases hn : asReplicateCountLitAny nLit with
                | none => simp only []; exact FactRel.refl _ _ _ _
                | some n =>
                  cases hb : asWord8LitAny bLit with
                  | none => simp only []; exact FactRel.refl _ _ _ _
                  | some b =>
                    simp only []
                    obtain ⟨⟨tyN, rfl⟩, hn0, hn8⟩ := asReplicateCountLitAny_eq hn
                    obtain ⟨⟨tyB, rfl⟩, hbok⟩ := asWord8LitAny_eq hb
                    exact complement_replicateByte_factRel hn0 hn8 hbok
              | _ => exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | LengthOfByteString =>
        cases rhs with
        | App f' nLit =>
          cases f' with
          | App f'' bs =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ShiftByteString =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : ((asInt64LitAny nLit).isSome && knownByteString 64 Γ bs) = true
                · rw [if_pos hc]
                  simp only [Bool.and_eq_true] at hc
                  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hc.1
                  obtain ⟨⟨tyN, rfl⟩, hnok⟩ := asInt64LitAny_eq hn
                  exact lengthOf_shiftRotate_factRel (.inl rfl) hnok hc.2
                · rw [if_neg hc]; exact FactRel.refl _ _ _ _
              | RotateByteString =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : ((asInt64LitAny nLit).isSome && knownByteString 64 Γ bs) = true
                · rw [if_pos hc]
                  simp only [Bool.and_eq_true] at hc
                  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hc.1
                  obtain ⟨⟨tyN, rfl⟩, hnok⟩ := asInt64LitAny_eq hn
                  exact lengthOf_shiftRotate_factRel (.inr rfl) hnok hc.2
                · rw [if_neg hc]; exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | CountSetBits =>
        cases rhs with
        | App f' bLit =>
          cases f' with
          | App f'' nLit =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ReplicateByte =>
                dsimp only [bitwiseByteRewrite]
                cases hn : asReplicateCountLitAny nLit with
                | none => simp only []; exact FactRel.refl _ _ _ _
                | some n =>
                  cases hb : asIntLitAny bLit with
                  | none => simp only []; exact FactRel.refl _ _ _ _
                  | some b =>
                    by_cases hb0 : b = 0
                    · subst hb0
                      split
                      · obtain ⟨⟨tyN, rfl⟩, hn0, hn8⟩ := asReplicateCountLitAny_eq hn
                        obtain ⟨tyB, rfl⟩ := asIntLitAny_eq hb
                        exact countOrFind_replicate_zero_factRel (.inl rfl) hn0 hn8
                      · rename_i hne; exact absurd rfl (hne n rfl)
                    · cases b with
                      | ofNat k =>
                        cases k with
                        | zero => exact absurd rfl hb0
                        | succ _ => simp only []; exact FactRel.refl _ _ _ _
                      | negSucc _ => simp only []; exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | FindFirstSetBit =>
        cases rhs with
        | App f' bLit =>
          cases f' with
          | App f'' nLit =>
            cases f'' with
            | Builtin b'' =>
              cases b'' with
              | ReplicateByte =>
                dsimp only [bitwiseByteRewrite]
                cases hn : asReplicateCountLitAny nLit with
                | none => simp only []; exact FactRel.refl _ _ _ _
                | some n =>
                  cases hb : asIntLitAny bLit with
                  | none => simp only []; exact FactRel.refl _ _ _ _
                  | some b =>
                    by_cases hb0 : b = 0
                    · subst hb0
                      split
                      · obtain ⟨⟨tyN, rfl⟩, hn0, hn8⟩ := asReplicateCountLitAny_eq hn
                        obtain ⟨tyB, rfl⟩ := asIntLitAny_eq hb
                        exact countOrFind_replicate_zero_factRel (.inr rfl) hn0 hn8
                      · rename_i hne; exact absurd rfl (hne n rfl)
                    · cases b with
                      | ofNat k =>
                        cases k with
                        | zero => exact absurd rfl hb0
                        | succ _ => simp only []; exact FactRel.refl _ _ _ _
                      | negSucc _ => simp only []; exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | _ => exact FactRel.refl _ _ _ _
    | App f1 a1 =>
      cases f1 with
      | Builtin b2 =>
        cases b2 with
        | RotateByteString =>
          cases a1 with
          | App f' nLit =>
            cases f' with
            | App f'' bs =>
              cases f'' with
              | Builtin b'' =>
                cases b'' with
                | RotateByteString =>
                  dsimp only [bitwiseByteRewrite]
                  cases hn : asInt64LitAny nLit with
                  | none => simp only []; exact FactRel.refl _ _ _ _
                  | some n =>
                    cases hm : asInt64LitAny rhs with
                    | none => simp only []; exact FactRel.refl _ _ _ _
                    | some m =>
                      simp only []
                      by_cases hc : (int64Ok (n + m) && knownByteString 64 Γ bs) = true
                      · rw [if_pos hc]
                        simp only [Bool.and_eq_true] at hc
                        obtain ⟨⟨tyN, rfl⟩, hnok⟩ := asInt64LitAny_eq hn
                        obtain ⟨⟨tyM, rfl⟩, hmok⟩ := asInt64LitAny_eq hm
                        exact rotate_rotate_factRel hnok hmok hc.1 hc.2
                      · rw [if_neg hc]; exact FactRel.refl _ _ _ _
                | _ => exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | ShiftByteString =>
          cases a1 with
          | App f' nLit =>
            cases f' with
            | App f'' bs =>
              cases f'' with
              | Builtin b'' =>
                cases b'' with
                | ShiftByteString =>
                  dsimp only [bitwiseByteRewrite]
                  cases hn : asInt64LitAny nLit with
                  | none => simp only []; exact FactRel.refl _ _ _ _
                  | some n =>
                    cases hm : asInt64LitAny rhs with
                    | none => simp only []; exact FactRel.refl _ _ _ _
                    | some m =>
                      simp only []
                      by_cases hc : (((0 ≤ n && 0 ≤ m) || (n ≤ 0 && m ≤ 0)) &&
                          int64Ok (n + m) && knownByteString 64 Γ bs) = true
                      · rw [if_pos hc]
                        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
                        obtain ⟨⟨tyN, rfl⟩, hnok⟩ := asInt64LitAny_eq hn
                        obtain ⟨⟨tyM, rfl⟩, hmok⟩ := asInt64LitAny_eq hm
                        exact shift_shift_factRel hnok hmok hc.1.2 hc.1.1 hc.2
                      · rw [if_neg hc]; exact FactRel.refl _ _ _ _
                | _ => exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
            | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | ByteStringToInteger =>
          cases a1 with
          | Lit p1 =>
            cases p1 with
            | mk c1 ty1 =>
              cases c1 with
              | Bool e1 =>
                cases rhs with
                | App f2 x =>
                  cases f2 with
                  | App f3 zLit =>
                    cases f3 with
                    | App f4 e2Lit =>
                      cases f4 with
                      | Builtin b4 =>
                        cases b4 with
                        | IntegerToByteString =>
                          cases e2Lit with
                          | Lit p2 =>
                            cases p2 with
                            | mk c2 ty2 =>
                              cases c2 with
                              | Bool e2 =>
                                cases zLit with
                                | Lit p0 =>
                                  cases p0 with
                                  | mk c0 ty0 =>
                                    cases c0 with
                                    | Integer z =>
                                      by_cases hz : z = 0
                                      · subst hz
                                        have hrewr : bitwiseByteRewrite Γ
                                            (.App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, ty1)))
                                              (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, ty2)))
                                                (.Lit (.Integer 0, ty0))) x)) =
                                          (if (e1 == e2) && nonNegBoundedInt64 64 Γ x then x
                                           else .App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, ty1)))
                                             (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, ty2)))
                                               (.Lit (.Integer 0, ty0))) x)) := rfl
                                        rw [hrewr]
                                        by_cases hc : ((e1 == e2) && nonNegBoundedInt64 64 Γ x) = true
                                        · rw [if_pos hc]
                                          simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                          exact byteStringToInteger_integerToByteString_factRel hc.1 hc.2
                                        · rw [if_neg hc]; exact FactRel.refl _ _ _ _
                                      · cases z with
                                        | ofNat zn =>
                                          cases zn with
                                          | zero => exact absurd rfl hz
                                          | succ _ => exact FactRel.refl _ _ _ _
                                        | negSucc _ => exact FactRel.refl _ _ _ _
                                    | _ => exact FactRel.refl _ _ _ _
                                | _ => exact FactRel.refl _ _ _ _
                              | _ => exact FactRel.refl _ _ _ _
                          | _ => exact FactRel.refl _ _ _ _
                        | _ => exact FactRel.refl _ _ _ _
                      | _ => exact FactRel.refl _ _ _ _
                    | _ => exact FactRel.refl _ _ _ _
                  | _ => exact FactRel.refl _ _ _ _
                | _ => exact FactRel.refl _ _ _ _
              | _ => exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | App f2 a2 =>
        cases f2 with
        | Builtin b3 =>
          cases b3 with
          | AndByteString =>
            cases a1 with
            | Var x =>
              cases rhs with
              | Var y =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : (x == y && knownBoolean 64 Γ a2 && totalWithFacts 64 Γ a2 &&
                    semanticTraceFree a2 && boundedByteString 64 Γ (.Var x)) = true
                · rw [if_pos hc]
                  simp only [Bool.and_eq_true] at hc
                  exact bitwise_self_factRel (.inl rfl) hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.2
                · rw [if_neg hc]; exact FactRel.refl _ _ _ _
              | _ => exact bitwiseByteRewrite_and_gen_factRel rfl
            | _ => exact bitwiseByteRewrite_and_gen_factRel rfl
          | OrByteString =>
            cases a1 with
            | Var x =>
              cases rhs with
              | Var y =>
                dsimp only [bitwiseByteRewrite]
                by_cases hc : (x == y && knownBoolean 64 Γ a2 && totalWithFacts 64 Γ a2 &&
                    semanticTraceFree a2 && boundedByteString 64 Γ (.Var x)) = true
                · rw [if_pos hc]
                  simp only [Bool.and_eq_true] at hc
                  exact bitwise_self_factRel (.inr rfl) hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.2
                · rw [if_neg hc]; exact FactRel.refl _ _ _ _
              | _ => exact bitwiseByteRewrite_or_gen_factRel rfl
            | _ => exact bitwiseByteRewrite_or_gen_factRel rfl
          | XorByteString =>
            dsimp only [bitwiseByteRewrite]
            cases hpad : asBoolLit a2 with
            | none => simp only []; exact FactRel.refl _ _ _ _
            | some padVal =>
              cases padVal
              · simp only []
                by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs &&
                    totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
                · rw [if_pos hl]
                  simp only [Bool.and_eq_true] at hl
                  rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hl.1.1.1]
                  exact bitwise_false_empty_left_factRel (.inr (.inr rfl)) hl.1.1.2 hl.1.2
                · rw [if_neg hl]
                  by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1 &&
                      totalWithFacts 64 Γ a1 && semanticTraceFree a1) = true
                  · rw [if_pos hr]
                    simp only [Bool.and_eq_true] at hr
                    rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hr.1.1.1]
                    exact bitwise_false_empty_right_factRel (.inr (.inr rfl)) hr.1.1.2 hr.1.2
                  · rw [if_neg hr]
                    cases a1 with
                    | App fa a' =>
                      cases fa with
                      | Builtin ba =>
                        cases ba with
                        | ComplementByteString =>
                          cases rhs with
                          | App fb b' =>
                            cases fb with
                            | Builtin bb =>
                              cases bb with
                              | ComplementByteString =>
                                simp only []
                                by_cases hcomp : (boundedByteString 64 Γ a' &&
                                    boundedByteString 64 Γ b') = true
                                · rw [if_pos hcomp]
                                  simp only [Bool.and_eq_true] at hcomp
                                  rw [asBoolLit_eq hpad]
                                  exact xor_complement_complement_factRel hcomp.1 hcomp.2
                                · rw [if_neg hcomp]; exact FactRel.refl _ _ _ _
                              | _ => exact FactRel.refl _ _ _ _
                            | _ => exact FactRel.refl _ _ _ _
                          | _ => exact FactRel.refl _ _ _ _
                        | _ => exact FactRel.refl _ _ _ _
                      | _ => exact FactRel.refl _ _ _ _
                    | _ => exact FactRel.refl _ _ _ _
              · simp only []
                by_cases hl : (isEmptyByteStringLiteral a1 && boundedByteString 64 Γ rhs) = true
                · rw [if_pos hl]
                  simp only [Bool.and_eq_true] at hl
                  rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hl.1]
                  exact orXor_true_empty_left_factRel (.inr rfl) hl.2
                · rw [if_neg hl]
                  by_cases hr : (isEmptyByteStringLiteral rhs && boundedByteString 64 Γ a1) = true
                  · rw [if_pos hr]
                    simp only [Bool.and_eq_true] at hr
                    rw [asBoolLit_eq hpad, isEmptyByteStringLiteral_eq hr.1]
                    exact orXor_true_empty_right_factRel (.inr rfl) hr.2
                  · rw [if_neg hr]; exact FactRel.refl _ _ _ _
          | WriteBits =>
            dsimp only [bitwiseByteRewrite]
            by_cases hc : (isEmptyIntListLiteral a1 && smallSizeByteString 64 Γ a2 &&
                knownBoolean 64 Γ rhs && totalWithFacts 64 Γ rhs && semanticTraceFree rhs) = true
            · rw [if_pos hc]
              simp only [Bool.and_eq_true] at hc
              rw [isEmptyIntListLiteral_eq hc.1.1.1.1]
              exact writeBits_empty_factRel hc.1.1.1.2 hc.1.1.2 hc.1.2
            · rw [if_neg hc]; exact FactRel.refl _ _ _ _
          | _ => exact FactRel.refl _ _ _ _
        | _ => exact FactRel.refl _ _ _ _
      | _ => exact FactRel.refl _ _ _ _
    | _ => exact FactRel.refl _ _ _ _
  | _ => exact FactRel.refl _ _ _ _

omit sv in
theorem bitwiseByteBindings_fresh (body : Expr)
    (hbody : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (bitwiseByteWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool))
      (_ : ∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (bitwiseByteWalk Γ b.2.1) = true)
      (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env (.Let bindings body) = true →
      freshIn env (.Let (bitwiseByteBindings Γ bindings).1
        (bitwiseByteWalk (bitwiseByteBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [bitwiseByteBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hbody Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [bitwiseByteBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      bitwiseByteBindings_fresh body hbody rest (fun b hb' => hr b (.tail _ hb'))
        ((x, bitwiseByteWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem bitwiseByteWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (bitwiseByteWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_1]
    have hf' := bitwiseByteBindings_fresh body
      (fun Γ' env' hf' => bitwiseByteWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => bitwiseByteWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hf'
      exact hf'
    · exact hf'
  | .Lam x b, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, bitwiseByteWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, bitwiseByteWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_4]
    simp only [freshIn, Bool.and_eq_true] at hf
    exact bitwiseByteRewrite_fresh (by
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨bitwiseByteWalk_fresh f Γ env hf.1, bitwiseByteWalk_fresh a Γ env hf.2⟩)
  | .Force b, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact bitwiseByteWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact bitwiseByteWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact bitwiseByteWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [bitwiseByteWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨bitwiseByteWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact bitwiseByteWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [bitwiseByteWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [bitwiseByteWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [bitwiseByteWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [bitwiseByteWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem bitwiseByteBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (bitwiseByteWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (bitwiseByteWalk Γ b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (bitwiseByteBindings Γ bindings).1
            (bitwiseByteWalk (bitwiseByteBindings Γ bindings).2 body))
  | [], _, Γ => by
    rw [bitwiseByteBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, Γ => by
    rw [bitwiseByteBindings.eq_2]
    simp only []
    have ih := bitwiseByteBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((x, bitwiseByteWalk Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (bitwiseByteWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, bitwiseByteWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem bitwiseByteWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (bitwiseByteWalk Γ e)
  | .Let bindings body, Γ => by
    rw [bitwiseByteWalk.eq_1]
    have hbinds := bitwiseByteBindings_factRel body
      (fun Γ' => bitwiseByteWalk_factRel body Γ')
      bindings (fun b _ Γ' => bitwiseByteWalk_factRel b.2.1 Γ') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [bitwiseByteWalk.eq_2]
    exact (bitwiseByteWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [bitwiseByteWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [bitwiseByteWalk.eq_2]
      exact (bitwiseByteWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [bitwiseByteWalk.eq_4]
    refine ((bitwiseByteWalk_factRel f Γ).app (bitwiseByteWalk_factRel a Γ)).trans
      (bitwiseByteRewrite_factRel _ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨bitwiseByteWalk_fresh f Γ env hf.1, bitwiseByteWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [bitwiseByteWalk.eq_5]
    exact (bitwiseByteWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [bitwiseByteWalk.eq_6]
    exact (bitwiseByteWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [bitwiseByteWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => bitwiseByteWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [bitwiseByteWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (bitwiseByteWalk Γ c) :=
      fun c _ => bitwiseByteWalk_factRel c Γ
    exact FactRel.case (bitwiseByteWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)
  | .Var _, _ => by rw [bitwiseByteWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [bitwiseByteWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [bitwiseByteWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [bitwiseByteWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.BitwiseByteAlgebra

namespace Moist.Verified.BitwiseByteAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.BitwiseByteAlgebra

/-- Pass W2-M5 (`simplifyBitwiseByte`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyBitwiseByte_refines (e : Expr) : MIRCtxRefines e (simplifyBitwiseByte e) := by
  unfold simplifyBitwiseByte
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (bitwiseByteWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.BitwiseByteAlgebra
