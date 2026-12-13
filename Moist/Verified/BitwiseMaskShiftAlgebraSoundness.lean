import Lean
import Moist.MIR.Optimize.Advanced.BitwiseMaskShiftAlgebra
import Moist.Verified.BitwiseByteAlgebraSoundness
import Moist.Verified.ByteStringSliceIndexSoundness

section BitwiseMaskShiftSoundnessSection

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Bitwise Mask, Conversion & Slice-Replicate Algebra (`simplifyBitwiseMaskShift`)

Proves `Moist.Verified.BitwiseMaskShiftAlgebra.simplifyBitwiseMaskShift_refines :
  MIRCtxRefines e (simplifyBitwiseMaskShift e)` for every `SemVariant` (`C` and `E`):

1. Soundness of `BitwiseMaskShiftAlgebra.boundedByteString` (excluding `Opaque.hash`
   and `UnBData`).
2. Builtin evaluation lemmas for nonzero-width `IntegerToByteString`/`ByteStringToInteger`
   on `word64Ok`, `AndByteString`/`OrByteString` bitwise absorption (`pad = false` and
   `pad = true`), and `SliceByteString` of `ReplicateByte`.
3. `FactRel` soundness for all 4 rewrite rules, fixpoint loop `bitwiseMaskShiftRewrite`,
   freshness preservation (`bitwiseMaskShiftWalk_fresh`), shadowed binder clearing
   (`envCleared` on `.Lam`, `.Fix`, `.Let`, `Case` lambda arms), and top-level
   `simplifyBitwiseMaskShift_refines`.
-/

namespace Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.BitwiseMaskShiftAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt knownBoolean totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)
open Moist.MIR.Advanced.BitwiseByteAlgebra (universalBoundedByteString nonNegBoundedInt64)
open Moist.MIR.Advanced.ByteStringSliceIndex (knownWord8)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (BoundedByteStringValue cByteStringOk_of_size_le
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg
   lowerTotalExpr_unary_builtin lowerTotalExpr_ternary)
open Moist.Verified.ShapeFacts.BitwiseByteAlgebra
  (eval_lengthOfByteString nonNegBoundedInt64_sound)
open Moist.Verified.ShapeFacts.ByteStringSliceIndex
  (Word8Val knownWord8_sound)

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
  obtain ⟨t₁, ht₁, rfl⟩ := lowerTotalExpr_unary_builtin htf
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem envCleared_congr (binder : VarId) :
    ∀ x y : VarId, (x == y) = true → (!(x == binder)) = (!(y == binder)) := by
  intro x y hxy
  have h1 := (VarId.beq_true_iff x y).mp hxy
  show (!(x.origin == binder.origin && x.uid == binder.uid)) =
       (!(y.origin == binder.origin && y.uid == binder.uid))
  rw [h1.1, h1.2]

private theorem factRel_filter_env {G : VarId → Prop}
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {binder : VarId} {e e' : Expr}
    (h : FactRel G P (envCleared binder Γ) e e') : FactRel G P Γ e e' := by
  intro env t hG hd hfresh hk hsc hlow
  have hk' : KeysBound (envCleared binder Γ) env := fun entry hmem =>
    hk entry (List.mem_filter.mp hmem).1
  have hsc' : FactsScoped (envCleared binder Γ) env := fun x entry i hf hl =>
    hsc x entry i (find?_filter_key (fun k => !(k == binder)) (envCleared_congr binder) x Γ hf) hl
  obtain ⟨t', ht', hr⟩ := h env t hG hd hfresh hk' hsc' hlow
  refine ⟨t', ht', hr.mono fun ρ hF => ?_⟩
  exact hF.filter (fun k => !(k == binder)) (envCleared_congr binder)

omit sv in
private theorem find?_cons_envCleared (binder : VarId) (rhs : Expr) (Γ : List (VarId × Expr))
    (x : VarId) :
    ((binder, rhs) :: envCleared binder Γ).find? (fun entry => entry.1 == x) =
      ((binder, rhs) :: Γ).find? (fun entry => entry.1 == x) := by
  by_cases hbx : (binder == x) = true
  · simp only [List.find?_cons, hbx]
  · have hbx' : (binder == x) = false := by simpa using hbx
    simp only [List.find?_cons, hbx']
    cases hf : (envCleared binder Γ).find? (fun entry => entry.1 == x) with
    | some entry =>
      exact (find?_filter_key (fun k => !(k == binder)) (envCleared_congr binder) x Γ hf).symm
    | none =>
      cases hg : Γ.find? (fun entry => entry.1 == x) with
      | none => rfl
      | some entry =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hg
        have hkey : (entry.1 == x) = true := by simpa using List.find?_some hg
        have hnot : (!(entry.1 == binder)) = true := by
          cases heb : (entry.1 == binder)
          · rfl
          · have : (binder == x) = true := by
              have h1 := (VarId.beq_true_iff entry.1 binder).mp heb
              have h2 := (VarId.beq_true_iff entry.1 x).mp hkey
              exact (VarId.beq_true_iff binder x).mpr ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
            rw [this] at hbx'; cases hbx'
        have hmem_filt : entry ∈ envCleared binder Γ := List.mem_filter.mpr ⟨hmem, hnot⟩
        have := List.find?_eq_none.mp hf entry hmem_filt
        simp [hkey] at this

private theorem factRel_cons_envCleared {G : VarId → Prop}
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {binder : VarId} {rhs : Expr} {e e' : Expr}
    (h : FactRel G P ((binder, rhs) :: envCleared binder Γ) e e') :
    FactRel G P ((binder, rhs) :: Γ) e e' := by
  intro env t hG hd hfresh hk hsc hlow
  have hk' : KeysBound ((binder, rhs) :: envCleared binder Γ) env := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hk _ (.head _)
    · exact hk entry (.tail _ (List.mem_filter.mp hmem).1)
  have hsc' : FactsScoped ((binder, rhs) :: envCleared binder Γ) env := by
    intro x entry i hf hl
    rw [find?_cons_envCleared] at hf
    exact hsc x entry i hf hl
  obtain ⟨t', ht', hr⟩ := h env t hG hd hfresh hk' hsc' hlow
  refine ⟨t', ht', hr.mono fun ρ hF x entry i hf hl => ?_⟩
  rw [find?_cons_envCleared] at hf
  exact hF x entry i hf hl

/-! ## `ByteArray` & `UInt8` helpers -/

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
private theorem byteArray_empty_data : ByteArray.empty.data = #[] := rfl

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
private theorem byteArray_extract_size_exact (bs : ByteArray) {s e : Nat}
    (hse : s ≤ e) (he : e ≤ bs.size) : (bs.extract s e).size = e - s := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity] at he ⊢
  omega

omit sv in
private theorem byteArray_extract_get! (bs : ByteArray) {s e i : Nat}
    (hsi : s + i < e) (he : e ≤ bs.size) :
    (bs.extract s e).get! i = bs.get! (s + i) := by
  have hi : i < (bs.extract s e).size := by
    rw [byteArray_extract_size_exact bs (by omega) he]; omega
  change (bs.extract s e).data[i]! = bs.data[s + i]!
  rw [getElem!_pos (bs.extract s e).data i hi,
    getElem!_pos bs.data (s + i) (by change s + i < bs.size; omega)]
  have hi2 : i < (bs.data.extract s e).size := by
    rw [← byteArray_data_extract]; exact hi
  have hsi' : s + i < bs.data.size := by change s + i < bs.size; omega
  calc (bs.extract s e).data[i]
      = (bs.data.extract s e)[i] := by simp only [byteArray_data_extract]
    _ = bs.data[s + i] := by rw [Array.getElem_extract]

omit sv in
private theorem byteArray_replicate_get! (n : Nat) (b : UInt8) {idx : Nat} (h : idx < n) :
    (ByteArray.mk (Array.replicate n b)).get! idx = b := by
  change (ByteArray.mk (Array.replicate n b)).data[idx]! = b
  rw [getElem!_pos _ idx (by simp [h])]
  simp

omit sv in
private theorem uint8_and_comm (x y : UInt8) : x &&& y = y &&& x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.and_comm x.toBitVec y.toBitVec

omit sv in
private theorem uint8_and_absorb_right (x y : UInt8) : (x &&& y) &&& y = x &&& y := by
  apply UInt8.toBitVec_inj.mp
  change (x.toBitVec &&& y.toBitVec) &&& y.toBitVec = x.toBitVec &&& y.toBitVec
  rw [BitVec.and_assoc, BitVec.and_self]

omit sv in
private theorem uint8_and_absorb_left (x y : UInt8) : y &&& (x &&& y) = x &&& y := by
  rw [uint8_and_comm y (x &&& y), uint8_and_absorb_right]

omit sv in
private theorem uint8_or_comm (x y : UInt8) : x ||| y = y ||| x := by
  apply UInt8.toBitVec_inj.mp; exact BitVec.or_comm x.toBitVec y.toBitVec

omit sv in
private theorem uint8_or_absorb_right (x y : UInt8) : (x ||| y) ||| y = x ||| y := by
  apply UInt8.toBitVec_inj.mp
  change (x.toBitVec ||| y.toBitVec) ||| y.toBitVec = x.toBitVec ||| y.toBitVec
  rw [BitVec.or_assoc, BitVec.or_self]

omit sv in
private theorem uint8_or_absorb_left (x y : UInt8) : y ||| (x ||| y) = x ||| y := by
  rw [uint8_or_comm y (x ||| y), uint8_or_absorb_right]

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
private theorem forIn_range_push_size (f : Nat → UInt8) (n : Nat) :
    (Id.run (forIn (m := Id) [:n] (ByteArray.emptyWithCapacity n)
      (fun i acc => pure (.yield (acc.push (f i)))))).size = n := by
  simp only [ByteArray.size, forIn_range_push_data, List.size_toArray, List.length_map,
    List.length_range]

omit sv in
private theorem forIn_range_push_get! (f : Nat → UInt8) (n i : Nat) (hi : i < n) :
    (Id.run (forIn (m := Id) [:n] (ByteArray.emptyWithCapacity n)
      (fun j acc => pure (.yield (acc.push (f j)))))).get! i = f i := by
  let arr := Id.run (forIn (m := Id) [:n] (ByteArray.emptyWithCapacity n)
    (fun j acc => pure (.yield (acc.push (f j)))))
  have hdata : arr.data = ((List.range n).map f).toArray := forIn_range_push_data f n
  have hlt : i < arr.data.size := by rw [hdata]; simp [hi]
  change arr.data[i]! = f i
  rw [getElem!_pos arr.data i hlt]
  simp [hdata]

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
private theorem replicate_zero_foldl (k : Nat) :
    (List.replicate k (0 : UInt8)).foldl (fun acc b => acc * 256 + b.toNat) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons, Nat.zero_mul, Nat.zero_add, UInt8.toNat_zero]
    exact ih

omit sv in
private theorem reverseBA_toList (bs : ByteArray) :
    (Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
      (fun i acc => pure (.yield (acc.push (bs.get! (bs.size - 1 - i))))))).data.toList =
      bs.data.toList.reverse := by
  rw [forIn_range_push_data]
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
    subst h0; rw [hgo]; simp [ByteArray.size]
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

/-! ## Rules 1 & 2: Nonzero-width `IntegerToByteString` / `ByteStringToInteger` on `word64Ok` -/

omit sv in
private theorem itb_width8_abstract
    (go_itb : Nat → List UInt8 → ByteArray)
    (h_itb : ∀ rem acc, go_itb rem acc =
      if rem == 0 then ByteArray.mk acc.toArray else go_itb (rem / 256) (rem.toUInt8 :: acc))
    (rev : ByteArray → ByteArray)
    (h_rev : ∀ ba, (rev ba).data.toList = ba.data.toList.reverse)
    (n w : Int) (e : Bool) (hn : word64Ok n = true) (hw8 : 8 ≤ w) (hw8192 : w ≤ 8192) :
    let be := if (n == 0) = true then ByteArray.empty else go_itb n.toNat []
    let padded : Option ByteArray :=
      if (w.toNat == 0) = true then some be
      else if be.size > w.toNat then none
      else some (ByteArray.mk (Array.replicate (w.toNat - be.size) 0) ++ be)
    ∃ bs : ByteArray,
      (match padded with
       | none => none
       | some x => if (if e then 0 else 1 : Int) == 1 then some (rev x) else some x) = some bs ∧
      bs.size = w.toNat ∧
      (if e then bs.data.toList else bs.data.toList.reverse).foldl (fun s b => s * 256 + b.toNat) 0 = n.toNat := by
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
  have hw_le : be.size ≤ w.toNat := by omega
  have hw0 : (w.toNat == 0) = false := beq_false_of_ne (by omega)
  have hgt : ¬ (be.size > w.toNat) := by omega
  let padBA := ByteArray.mk (Array.replicate (w.toNat - be.size) 0) ++ be
  have hpad_sz : padBA.size = w.toNat := by
    dsimp [padBA]
    rw [byteArray_size_append]
    simp only [ByteArray.size, Array.size_replicate]
    change (w.toNat - be.size) + be.size = w.toNat
    omega
  have hpad_val : padBA.data.toList.foldl (fun s b => s * 256 + b.toNat) 0 = n.toNat := by
    dsimp [padBA]
    rw [byteArray_data_append, Array.toList_append, bytesToNatBE_list_append]
    simp only [Array.toList_replicate, replicate_zero_foldl, Nat.zero_mul, Nat.zero_add]
    exact hbe_val
  cases e
  · refine ⟨rev padBA, ?_, ?_, ?_⟩
    · rw [hw0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (show ¬ (if (n == 0) = true then ByteArray.empty else go_itb n.toNat []).size > w.toNat from hgt)]
      simp [padBA, be]
    · rw [ByteArray.size, ← Array.length_toList, h_rev, List.length_reverse, Array.length_toList]
      exact hpad_sz
    · simp only [Bool.false_eq_true, ↓reduceIte, h_rev, List.reverse_reverse]
      exact hpad_val
  · refine ⟨padBA, ?_, hpad_sz, ?_⟩
    · rw [hw0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (show ¬ (if (n == 0) = true then ByteArray.empty else go_itb n.toNat []).size > w.toNat from hgt)]
      simp [padBA, be]
    · simp only [↓reduceIte]
      exact hpad_val

theorem eval_integerToByteString_width8_word64 {n w : Int} (e : Bool)
    (hw8 : 8 ≤ w) (hw8192 : w ≤ 8192) (hn : word64Ok n = true) :
    ∃ bs,
      evalBuiltin .IntegerToByteString [.VCon (.Integer n), .VCon (.Integer w), .VCon (.Bool e)] =
        some (.VCon (.ByteString bs)) ∧
      bs.size = w.toNat ∧
      cByteStringOk sv bs = true ∧
      evalBuiltin .ByteStringToInteger [.VCon (.ByteString bs), .VCon (.Bool e)] =
        some (.VCon (.Integer n)) := by
  have hn0 : 0 ≤ n := by
    simp only [word64Ok, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.1
  have hcond : (decide (n < 0) || decide (w < 0) || decide (w > 8192)) = false := by
    have h1 : decide (n < 0) = false := decide_eq_false (by omega)
    have h2 : decide (w < 0) = false := decide_eq_false (by omega)
    have h3 : decide (w > 8192) = false := decide_eq_false (by omega)
    simp [h1, h2, h3]
  have hw0_int : (w == 0) = false := beq_false_of_ne (by omega)
  have hw0_nat : (w.toNat == 0) = false := beq_false_of_ne (by omega)
  have hn_eq : Int.ofNat n.toNat = n := by rw [Int.ofNat_eq_natCast]; omega
  rw [show [CekValue.VCon (.Integer n), .VCon (.Integer w), .VCon (.Bool e)] =
      [Const.Integer n, .Integer w, .Bool e].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_neg (by simp [hcond])]
  delta_suffix "integerToBS"
  dsimp only
  rw [if_neg (by omega)]
  delta_suffix "intToBytesBE"
  have h_abs :
      ∀ (go_itb : Nat → List UInt8 → ByteArray)
        (h_itb : ∀ rem acc, go_itb rem acc =
          if rem == 0 then ByteArray.mk acc.toArray else go_itb (rem / 256) (rem.toUInt8 :: acc))
        (rev : ByteArray → ByteArray)
        (h_rev : ∀ ba, (rev ba).data.toList = ba.data.toList.reverse),
        ∃ bs : ByteArray,
          Option.map CekValue.VCon (match
            (let be := if (n == 0) = true then ByteArray.empty else go_itb n.toNat []
             let padded : Option ByteArray :=
               if (w.toNat == 0) = true then some be
               else if be.size > w.toNat then none
               else some (ByteArray.mk (Array.replicate (w.toNat - be.size) 0) ++ be)
             match padded with
             | none => none
             | some x => if (if e then 0 else 1 : Int) == 1 then some (rev x) else some x) with
           | some r => if (w == 0 && decide (r.size > 8192)) = true then none else some (Const.ByteString r)
           | none => none) = some (CekValue.VCon (Const.ByteString bs)) ∧
          bs.size = w.toNat ∧
          cByteStringOk sv bs = true ∧
          ((if e then bs.data.toList else bs.data.toList.reverse).foldl (fun s b => s * 256 + b.toNat) 0 = n.toNat) := by
    intro go_itb h_itb rev h_rev
    obtain ⟨bs, hbs_eq, hbs_sz, hbs_val⟩ := itb_width8_abstract go_itb h_itb rev h_rev n w e hn hw8 hw8192
    have hok : cByteStringOk sv bs = true := by
      apply cByteStringOk_of_size_le
      simp only [maxBoundByteString]; omega
    refine ⟨bs, ?_, hbs_sz, hok, hbs_val⟩
    dsimp only at hbs_eq ⊢
    rw [hbs_eq]
    dsimp only
    rw [hw0_int]
    rfl
  refine Exists.elim (h_abs _ (fun r a => ?_) _ (fun ba => ?_))
    fun bs ⟨hitb, hbs_sz, hok, hbs_val⟩ => ⟨bs, hitb, hbs_sz, hok, ?_⟩
  · rw_private_eq_def "intToBytesBE.go"; rfl
  · delta_suffix "reverseBA"; dsimp only; exact reverseBA_do_toList ba
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Bool e)] =
        [Const.ByteString bs, .Bool e].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos hok]
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbs_val ⊢
      delta_suffix "bytesToIntLE"
      apply eq_of_bytesToIntLE_go
      · intro b i a ba; rw_private_eq_def "bytesToIntLE.go"; rfl
      · rw [hbs_val, hn_eq]
    · simp only [↓reduceIte] at hbs_val ⊢
      delta_suffix "bytesToIntBE"
      apply eq_of_bytesToIntBE_go
      · intro b i a; rw_private_eq_def "bytesToIntBE.go"; rfl
      · rw [hbs_val, hn_eq]

/-! ## Rule 3: `AndByteString` / `OrByteString` bitwise absorption lemmas -/

theorem eval_andByteString_absorb (pad : Bool) (bx by_ : ByteArray)
    (hx : cByteStringOk sv bx = true) (hy : cByteStringOk sv by_ = true) :
    ∃ r,
      evalBuiltin .AndByteString [.VCon (.ByteString by_), .VCon (.ByteString bx), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin .AndByteString [.VCon (.ByteString bx), .VCon (.ByteString by_), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin .AndByteString [.VCon (.ByteString by_), .VCon (.ByteString r), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin .AndByteString [.VCon (.ByteString r), .VCon (.ByteString by_), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) := by
  let f_false : Nat → UInt8 := fun i => bx.get! i &&& by_.get! i
  let f_true : Nat → UInt8 := fun i =>
    (if i < bx.size then bx.get! i else 0xFF) &&& (if i < by_.size then by_.get! i else 0xFF)
  cases pad
  · let r := Id.run (forIn (m := Id) [:min bx.size by_.size]
      (ByteArray.emptyWithCapacity (min bx.size by_.size))
      (fun i acc => pure (.yield (acc.push (f_false i)))))
    have hsz : r.size = min bx.size by_.size := forIn_range_push_size f_false _
    have hokr : cByteStringOk sv r = true := by
      cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq] at hx ⊢
        omega
    have hcomm : Id.run (forIn (m := Id) [:min by_.size bx.size]
        (ByteArray.emptyWithCapacity (min by_.size bx.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i &&& bx.get! i))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, Nat.min_comm]
      congr 1; apply List.map_congr_left
      intro i _; exact uint8_and_comm _ _
    have habsR : Id.run (forIn (m := Id) [:min r.size by_.size]
        (ByteArray.emptyWithCapacity (min r.size by_.size))
        (fun i acc => pure (.yield (acc.push (r.get! i &&& by_.get! i))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show min r.size by_.size = min bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      rw [forIn_range_push_get! f_false _ i hi]
      exact uint8_and_absorb_right _ _
    have habsL : Id.run (forIn (m := Id) [:min by_.size r.size]
        (ByteArray.emptyWithCapacity (min by_.size r.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i &&& r.get! i))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show min by_.size r.size = min bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      rw [forIn_range_push_get! f_false _ i hi]
      exact uint8_and_absorb_left _ _
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString bx), .VCon (.Bool false)] =
          [Const.ByteString by_, .ByteString bx, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"; rfl
    · rw [show [CekValue.VCon (.ByteString bx), .VCon (.ByteString by_), .VCon (.Bool false)] =
          [Const.ByteString bx, .ByteString by_, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min by_.size bx.size]
        (ByteArray.emptyWithCapacity (min by_.size bx.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i &&& bx.get! i)))))))) = _
      rw [hcomm]; rfl
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString r), .VCon (.Bool false)] =
          [Const.ByteString by_, .ByteString r, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min r.size by_.size]
        (ByteArray.emptyWithCapacity (min r.size by_.size))
        (fun i acc => pure (.yield (acc.push (r.get! i &&& by_.get! i)))))))) = _
      rw [habsR]; rfl
    · rw [show [CekValue.VCon (.ByteString r), .VCon (.ByteString by_), .VCon (.Bool false)] =
          [Const.ByteString r, .ByteString by_, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min by_.size r.size]
        (ByteArray.emptyWithCapacity (min by_.size r.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i &&& r.get! i)))))))) = _
      rw [habsL]; rfl
  · let r := Id.run (forIn (m := Id) [:max bx.size by_.size]
      (ByteArray.emptyWithCapacity (max bx.size by_.size))
      (fun i acc => pure (.yield (acc.push (f_true i)))))
    have hsz : r.size = max bx.size by_.size := forIn_range_push_size f_true _
    have hokr : cByteStringOk sv r = true := by
      cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq] at hx hy ⊢
        omega
    have hcomm : Id.run (forIn (m := Id) [:max by_.size bx.size]
        (ByteArray.emptyWithCapacity (max by_.size bx.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0xFF) &&&
           (if i < bx.size then bx.get! i else 0xFF)))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, Nat.max_comm]
      congr 1; apply List.map_congr_left
      intro i _; exact uint8_and_comm _ _
    have habsR : Id.run (forIn (m := Id) [:max r.size by_.size]
        (ByteArray.emptyWithCapacity (max r.size by_.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < r.size then r.get! i else 0xFF) &&&
           (if i < by_.size then by_.get! i else 0xFF)))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show max r.size by_.size = max bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      have hir : i < r.size := by omega
      simp only [hir, ↓reduceIte]
      rw [forIn_range_push_get! f_true _ i hi]
      exact uint8_and_absorb_right _ _
    have habsL : Id.run (forIn (m := Id) [:max by_.size r.size]
        (ByteArray.emptyWithCapacity (max by_.size r.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0xFF) &&&
           (if i < r.size then r.get! i else 0xFF)))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show max by_.size r.size = max bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      have hir : i < r.size := by omega
      simp only [hir, ↓reduceIte]
      rw [forIn_range_push_get! f_true _ i hi]
      exact uint8_and_absorb_left _ _
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString bx), .VCon (.Bool true)] =
          [Const.ByteString by_, .ByteString bx, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"; rfl
    · rw [show [CekValue.VCon (.ByteString bx), .VCon (.ByteString by_), .VCon (.Bool true)] =
          [Const.ByteString bx, .ByteString by_, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max by_.size bx.size]
        (ByteArray.emptyWithCapacity (max by_.size bx.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0xFF) &&&
           (if i < bx.size then bx.get! i else 0xFF))))))))) = _
      rw [hcomm]; rfl
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString r), .VCon (.Bool true)] =
          [Const.ByteString by_, .ByteString r, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max r.size by_.size]
        (ByteArray.emptyWithCapacity (max r.size by_.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < r.size then r.get! i else 0xFF) &&&
           (if i < by_.size then by_.get! i else 0xFF))))))))) = _
      rw [habsR]; rfl
    · rw [show [CekValue.VCon (.ByteString r), .VCon (.ByteString by_), .VCon (.Bool true)] =
          [Const.ByteString r, .ByteString by_, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max by_.size r.size]
        (ByteArray.emptyWithCapacity (max by_.size r.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0xFF) &&&
           (if i < r.size then r.get! i else 0xFF))))))))) = _
      rw [habsL]; rfl

theorem eval_orByteString_absorb (pad : Bool) (bx by_ : ByteArray)
    (hx : cByteStringOk sv bx = true) (hy : cByteStringOk sv by_ = true) :
    ∃ r,
      evalBuiltin .OrByteString [.VCon (.ByteString by_), .VCon (.ByteString bx), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin .OrByteString [.VCon (.ByteString bx), .VCon (.ByteString by_), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin .OrByteString [.VCon (.ByteString by_), .VCon (.ByteString r), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin .OrByteString [.VCon (.ByteString r), .VCon (.ByteString by_), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) := by
  let f_false : Nat → UInt8 := fun i => bx.get! i ||| by_.get! i
  let f_true : Nat → UInt8 := fun i =>
    (if i < bx.size then bx.get! i else 0x00) ||| (if i < by_.size then by_.get! i else 0x00)
  cases pad
  · let r := Id.run (forIn (m := Id) [:min bx.size by_.size]
      (ByteArray.emptyWithCapacity (min bx.size by_.size))
      (fun i acc => pure (.yield (acc.push (f_false i)))))
    have hsz : r.size = min bx.size by_.size := forIn_range_push_size f_false _
    have hokr : cByteStringOk sv r = true := by
      cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq] at hx ⊢
        omega
    have hcomm : Id.run (forIn (m := Id) [:min by_.size bx.size]
        (ByteArray.emptyWithCapacity (min by_.size bx.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i ||| bx.get! i))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, Nat.min_comm]
      congr 1; apply List.map_congr_left
      intro i _; exact uint8_or_comm _ _
    have habsR : Id.run (forIn (m := Id) [:min r.size by_.size]
        (ByteArray.emptyWithCapacity (min r.size by_.size))
        (fun i acc => pure (.yield (acc.push (r.get! i ||| by_.get! i))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show min r.size by_.size = min bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      rw [forIn_range_push_get! f_false _ i hi]
      exact uint8_or_absorb_right _ _
    have habsL : Id.run (forIn (m := Id) [:min by_.size r.size]
        (ByteArray.emptyWithCapacity (min by_.size r.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i ||| r.get! i))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show min by_.size r.size = min bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      rw [forIn_range_push_get! f_false _ i hi]
      exact uint8_or_absorb_left _ _
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString bx), .VCon (.Bool false)] =
          [Const.ByteString by_, .ByteString bx, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"; rfl
    · rw [show [CekValue.VCon (.ByteString bx), .VCon (.ByteString by_), .VCon (.Bool false)] =
          [Const.ByteString bx, .ByteString by_, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min by_.size bx.size]
        (ByteArray.emptyWithCapacity (min by_.size bx.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i ||| bx.get! i)))))))) = _
      rw [hcomm]; rfl
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString r), .VCon (.Bool false)] =
          [Const.ByteString by_, .ByteString r, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min r.size by_.size]
        (ByteArray.emptyWithCapacity (min r.size by_.size))
        (fun i acc => pure (.yield (acc.push (r.get! i ||| by_.get! i)))))))) = _
      rw [habsR]; rfl
    · rw [show [CekValue.VCon (.ByteString r), .VCon (.ByteString by_), .VCon (.Bool false)] =
          [Const.ByteString r, .ByteString by_, .Bool false].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:min by_.size r.size]
        (ByteArray.emptyWithCapacity (min by_.size r.size))
        (fun i acc => pure (.yield (acc.push (by_.get! i ||| r.get! i)))))))) = _
      rw [habsL]; rfl
  · let r := Id.run (forIn (m := Id) [:max bx.size by_.size]
      (ByteArray.emptyWithCapacity (max bx.size by_.size))
      (fun i acc => pure (.yield (acc.push (f_true i)))))
    have hsz : r.size = max bx.size by_.size := forIn_range_push_size f_true _
    have hokr : cByteStringOk sv r = true := by
      cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq] at hx hy ⊢
        omega
    have hcomm : Id.run (forIn (m := Id) [:max by_.size bx.size]
        (ByteArray.emptyWithCapacity (max by_.size bx.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0x00) |||
           (if i < bx.size then bx.get! i else 0x00)))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, Nat.max_comm]
      congr 1; apply List.map_congr_left
      intro i _; exact uint8_or_comm _ _
    have habsR : Id.run (forIn (m := Id) [:max r.size by_.size]
        (ByteArray.emptyWithCapacity (max r.size by_.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < r.size then r.get! i else 0x00) |||
           (if i < by_.size then by_.get! i else 0x00)))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show max r.size by_.size = max bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      have hir : i < r.size := by omega
      simp only [hir, ↓reduceIte]
      rw [forIn_range_push_get! f_true _ i hi]
      exact uint8_or_absorb_right _ _
    have habsL : Id.run (forIn (m := Id) [:max by_.size r.size]
        (ByteArray.emptyWithCapacity (max by_.size r.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0x00) |||
           (if i < r.size then r.get! i else 0x00)))))) = r := by
      apply ByteArray.ext
      rw [forIn_range_push_data, forIn_range_push_data, show max by_.size r.size = max bx.size by_.size by omega]
      congr 1; apply List.map_congr_left
      intro i hi; simp only [List.mem_range] at hi
      have hir : i < r.size := by omega
      simp only [hir, ↓reduceIte]
      rw [forIn_range_push_get! f_true _ i hi]
      exact uint8_or_absorb_left _ _
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString bx), .VCon (.Bool true)] =
          [Const.ByteString by_, .ByteString bx, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"; rfl
    · rw [show [CekValue.VCon (.ByteString bx), .VCon (.ByteString by_), .VCon (.Bool true)] =
          [Const.ByteString bx, .ByteString by_, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hx, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max by_.size bx.size]
        (ByteArray.emptyWithCapacity (max by_.size bx.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0x00) |||
           (if i < bx.size then bx.get! i else 0x00))))))))) = _
      rw [hcomm]; rfl
    · rw [show [CekValue.VCon (.ByteString by_), .VCon (.ByteString r), .VCon (.Bool true)] =
          [Const.ByteString by_, .ByteString r, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max r.size by_.size]
        (ByteArray.emptyWithCapacity (max r.size by_.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < r.size then r.get! i else 0x00) |||
           (if i < by_.size then by_.get! i else 0x00))))))))) = _
      rw [habsR]; rfl
    · rw [show [CekValue.VCon (.ByteString r), .VCon (.ByteString by_), .VCon (.Bool true)] =
          [Const.ByteString r, .ByteString by_, .Bool true].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]; rw [if_pos (by simp [hokr, hy])]; delta_suffix "bitwiseOp"
      change Option.map CekValue.VCon (some (Const.ByteString (Id.run (forIn (m := Id) [:max by_.size r.size]
        (ByteArray.emptyWithCapacity (max by_.size r.size))
        (fun i acc => pure (.yield (acc.push
          ((if i < by_.size then by_.get! i else 0x00) |||
           (if i < r.size then r.get! i else 0x00))))))))) = _
      rw [habsL]; rfl

/-! ## `boundedByteString` helpers for `ShiftByteString`, `RotateByteString`, `And/Or/XorByteString`, `IntegerToByteString` -/

omit sv in
private theorem natToBytesBE_size (len n : Nat) :
    (ByteArray.mk ((Array.range len).map fun i => (n / 256 ^ (len - 1 - i) % 256).toUInt8)).size = len := by
  simp [ByteArray.size]

omit sv in
private theorem shiftBS_size_abstract (bs : ByteArray) (n : Int) :
    (if bs.size == 0 || n == 0 then bs
     else if n.natAbs ≥ bs.size * 8 then ByteArray.mk (Array.replicate bs.size 0)
     else ByteArray.mk ((Array.range bs.size).map fun i =>
       ((if n > 0 then (bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< n.toNat) % 2 ^ (bs.size * 8)
         else bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>> n.natAbs) /
         256 ^ (bs.size - 1 - i) % 256).toUInt8)).size = bs.size := by
  split
  · rfl
  · split
    · simp [ByteArray.size]
    · exact natToBytesBE_size _ _

omit sv in
private theorem rotateBS_size_abstract (bs : ByteArray) (n : Int) :
    (if bs.size == 0 then bs
     else if (n % ↑(bs.size * 8)).toNat == 0 then bs
     else ByteArray.mk ((Array.range bs.size).map fun i =>
       ((((bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 <<< (n % ↑(bs.size * 8)).toNat) |||
          (bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 >>>
            (bs.size * 8 - (n % ↑(bs.size * 8)).toNat))) % 2 ^ (bs.size * 8)) /
         256 ^ (bs.size - 1 - i) % 256).toUInt8)).size = bs.size := by
  split
  · rfl
  · split
    · rfl
    · exact natToBytesBE_size _ _

omit sv in
private theorem bitwiseOp_size_le (f : UInt8 → UInt8 → UInt8) (pad : Bool) (pb : UInt8)
    (bs1 bs2 : ByteArray) :
    (Id.run (if pad then do
        let len := max bs1.size bs2.size
        let mut result := ByteArray.emptyWithCapacity len
        for i in [:len] do
          let a := if i < bs1.size then bs1.get! i else pb
          let b := if i < bs2.size then bs2.get! i else pb
          result := result.push (f a b)
        return result
      else do
        let len := min bs1.size bs2.size
        let mut result := ByteArray.emptyWithCapacity len
        for i in [:len] do
          result := result.push (f (bs1.get! i) (bs2.get! i))
        return result)).size ≤ max bs1.size bs2.size := by
  cases pad
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (Id.run (forIn (m := Id) [:min bs1.size bs2.size]
      (ByteArray.emptyWithCapacity (min bs1.size bs2.size))
      (fun i acc => pure (.yield (acc.push (f (bs1.get! i) (bs2.get! i))))))).size ≤ max bs1.size bs2.size
    rw [forIn_range_push_size]; omega
  · simp only [↓reduceIte]
    change (Id.run (forIn (m := Id) [:max bs1.size bs2.size]
      (ByteArray.emptyWithCapacity (max bs1.size bs2.size))
      (fun i acc => pure (.yield (acc.push
        (f (if i < bs1.size then bs1.get! i else pb) (if i < bs2.size then bs2.get! i else pb))))))).size ≤ max bs1.size bs2.size
    rw [forIn_range_push_size]; exact Nat.le_refl _

omit sv in
private theorem integerToBS_size_le_8192_abstract
    (be : ByteArray) (rev : ByteArray → ByteArray) (hrev : ∀ ba, (rev ba).size = ba.size)
    (n w : Int) (e : Bool) (bs : ByteArray)
    (hw0 : 0 ≤ w) (hw8192 : w ≤ 8192) :
    let padded := if (w.toNat == 0) = true then some be
      else if be.size > w.toNat then none
      else some (ByteArray.mk (Array.replicate (w.toNat - be.size) 0) ++ be)
    (match (if n < 0 then none else match padded with | none => none | some x => if (if e then 0 else 1 : Int) == 1 then some (rev x) else some x) with
     | some r => if (w == 0 && decide (r.size > 8192)) = true then none else some (Const.ByteString r)
     | none => none) = some (Const.ByteString bs) →
    bs.size ≤ 8192 := by
  intro padded h
  by_cases hn : n < 0
  · rw [if_pos hn] at h; cases h
  · rw [if_neg hn] at h
    cases hp : padded with
    | none => rw [hp] at h; cases h
    | some x =>
      rw [hp] at h; dsimp only at h
      by_cases he : ((if e then 0 else 1 : Int) == 1) = true
      · rw [if_pos he] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hcond
          cases h
          by_cases hw_zero : w = 0
          · subst hw_zero
            simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hcond
            exact Nat.le_of_not_lt hcond
          · have hw0_nat : (w.toNat == 0) = false := beq_false_of_ne (by omega)
            dsimp only [padded] at hp
            rw [hw0_nat] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
            split at hp
            · cases hp
            · cases hp
              rw [hrev, byteArray_size_append]
              simp only [ByteArray.size, Array.size_replicate] at *
              omega
      · rw [if_neg he] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hcond
          cases h
          by_cases hw_zero : w = 0
          · subst hw_zero
            simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hcond
            exact Nat.le_of_not_lt hcond
          · have hw0_nat : (w.toNat == 0) = false := beq_false_of_ne (by omega)
            dsimp only [padded] at hp
            rw [hw0_nat] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
            split at hp
            · cases hp
            · cases hp
              rw [byteArray_size_append]
              simp only [ByteArray.size, Array.size_replicate] at *
              omega

private theorem integerToByteString_bounded {n w : Int} {e : Bool} {bs : ByteArray}
    (h : evalBuiltinConst .IntegerToByteString [.Integer n, .Integer w, .Bool e] = some (.ByteString bs)) :
    cByteStringOk sv bs = true := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
  · rename_i hc
    have h1 : ¬ (n < 0 ∨ w < 0 ∨ w > 8192) := by
      intro hdisj
      rcases hdisj with h1 | h2 | h3
      · have : (decide (n < 0) || decide (w < 0) || decide (w > 8192)) = true := by simp [h1]
        exact absurd this hc
      · have : (decide (n < 0) || decide (w < 0) || decide (w > 8192)) = true := by simp [h2]
        exact absurd this hc
      · have : (decide (n < 0) || decide (w < 0) || decide (w > 8192)) = true := by simp [h3]
        exact absurd this hc
    have hw0 : 0 ≤ w := by omega
    have hw8192 : w ≤ 8192 := by omega
    revert h
    delta_suffix "integerToBS"
    intro h
    dsimp only at h
    have hsz : bs.size ≤ 8192 :=
      integerToBS_size_le_8192_abstract _ _ (fun ba => by
        delta_suffix "reverseBA"; dsimp only
        rw [ByteArray.size, ← Array.length_toList, reverseBA_do_toList, List.length_reverse, Array.length_toList]; rfl)
        n w e bs hw0 hw8192 h
    apply cByteStringOk_of_size_le
    simp only [maxBoundByteString]; omega

/-! ## Rule 4: `SliceByteString s len (ReplicateByte n b)` lemma -/

theorem eval_slice_replicate {n b s len : Int}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192)
    (hs : int64Ok s = true) (hlen : int64Ok len = true) (hb : word8Ok b = true) :
    let startN := if s < 0 then 0 else min s.toNat n.toNat
    let lenN := if len < 0 then 0 else len.toNat
    let outLen := (min (startN + lenN) n.toNat) - startN
    ∃ bs res,
      evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] =
        some (.VCon (.ByteString bs)) ∧
      evalBuiltin .SliceByteString [.VCon (.ByteString bs), .VCon (.Integer len), .VCon (.Integer s)] =
        some (.VCon (.ByteString res)) ∧
      (outLen = 0 → res = ByteArray.empty) ∧
      (outLen ≠ 0 →
        evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer (Int.ofNat outLen))] =
          some (.VCon (.ByteString res))) := by
  intro startN lenN outLen
  let bs := ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)
  have hok : cByteStringOk sv bs = true := by
    apply cByteStringOk_of_size_le
    simp only [bs, ByteArray.size, Array.size_replicate, maxBoundByteString]; omega
  have hbs_sz : bs.size = n.toNat := by simp [bs, ByteArray.size]
  let startN₀ := if s < 0 then 0 else s.toNat
  let endN := min (startN₀ + lenN) bs.size
  let startN₁ := min startN₀ bs.size
  have hstart_eq : startN₁ = startN := by
    dsimp [startN₁, startN₀, startN]
    rw [hbs_sz]
    split <;> simp
  have hend_eq : endN - startN₁ = outLen := by
    dsimp [endN, startN₁, startN₀, outLen, startN]
    rw [hbs_sz]
    split <;> omega
  have hse : startN₁ ≤ endN := by
    dsimp [startN₁, endN]; omega
  have he : endN ≤ bs.size := by
    dsimp [endN]; exact Nat.min_le_right _ _
  let res := bs.extract startN₁ endN
  have hres_sz : res.size = outLen := by
    dsimp [res]
    rw [byteArray_extract_size_exact bs hse he, hend_eq]
  have hrep1 : evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] =
      some (.VCon (.ByteString bs)) := by
    rw [show [CekValue.VCon (.Integer b), .VCon (.Integer n)] =
        [Const.Integer b, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok b) = false := by simp [hb]; omega
    rw [if_neg (by simp [hcond])]; rfl
  have hsl : evalBuiltin .SliceByteString [.VCon (.ByteString bs), .VCon (.Integer len), .VCon (.Integer s)] =
      some (.VCon (.ByteString res)) := by
    rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer len), .VCon (.Integer s)] =
        [Const.ByteString bs, .Integer len, .Integer s].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hs, hlen, hok])]
    rfl
  refine ⟨bs, res, hrep1, hsl, ?_, ?_⟩
  · intro hout0
    apply ByteArray.ext
    have h0 : res.size = 0 := hres_sz.trans hout0
    have hd : res.data = #[] := Array.eq_empty_of_size_eq_zero (by simpa [ByteArray.size] using h0)
    simpa [ByteArray.empty, ByteArray.emptyWithCapacity] using hd
  · intro hout_ne
    have hout_le : outLen ≤ 8192 := by
      dsimp [outLen]; omega
    have hres_eq : res = ByteArray.mk (Array.replicate outLen b.toNat.toUInt8) := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      apply List.ext_getElem
      · simp [ByteArray.size] at hres_sz; simpa using hres_sz
      · intro i h1 h2
        have hi_out : i < outLen := by simp at h2; exact h2
        have hi_res : i < res.size := by simpa [ByteArray.size] using h1
        have hsi : startN₁ + i < endN := by omega
        have hg1 : res.data[i] = res.get! i := (getElem!_pos res.data i h1).symm
        rw [Array.getElem_toList, hg1]
        dsimp [res]
        rw [byteArray_extract_get! bs hsi he, byteArray_replicate_get! n.toNat b.toNat.toUInt8 (by omega)]
        simp
    rw [hres_eq]
    rw [show [CekValue.VCon (.Integer b), .VCon (.Integer (Int.ofNat outLen))] =
        [Const.Integer b, .Integer (Int.ofNat outLen)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide ((outLen : Int) < 0) || decide ((outLen : Int) > 8192) || !word8Ok b) = false := by
      have h1 : decide ((outLen : Int) < 0) = false := decide_eq_false (by omega)
      have h2 : decide ((outLen : Int) > 8192) = false := decide_eq_false (by omega)
      simp [h1, h2, hb]
    rw [if_neg (Bool.eq_false_iff.mp hcond)]
    rfl

/-! ## Soundness of `BitwiseMaskShiftAlgebra.boundedByteString` -/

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

theorem boundedByteString_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedByteString n Γ e = true →
      FactsHold P Γ env ρ → EnvDistinct env → freshIn env e = true →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedByteStringValue sv v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    simp only [boundedByteString, Bool.or_eq_true] at h
    rcases h with hbase | h
    · exact ByteStringSliceIndex.boundedByteString_sound hP (n + 1) Γ e hbase hfacts hd hfresh hlow hv
    · cases e with
      | Var x =>
        dsimp only at h
        cases hf : Γ.find? (fun entry => entry.1 == x) with
        | none => rw [hf] at h; cases h
        | some entry =>
          rw [hf] at h
          obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
          obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
          exact ih Γ entry.2 (by simpa using h) hfacts' hd' hfr' ht' hv'
      | App f a =>
        dsimp only at h
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
        split at h
        · -- ComplementByteString
          rename_i hhead
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) =
              some (.ComplementByteString, .one .argV) := by rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .ComplementByteString) = 1 from rfl] at hlen
          rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
          cases x with
          | ByteString bs =>
            dsimp [evalBuiltinConst] at hc
            split at hc
            · rename_i hok
              cases hc
              obtain ⟨heval_c, _, hok_c⟩ := BitwiseByteAlgebra.eval_complementBS_step (sv := sv) bs hok
              rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval_c
              dsimp [evalBuiltinConst] at heval_c
              rw [if_pos hok] at heval_c
              exact ⟨_, rfl, Const.ByteString.inj (CekValue.VCon.inj (Option.some.inj heval_c)) ▸ hok_c⟩
            · cases hc
          | _ => dsimp [evalBuiltinConst] at hc; cases hc
        · -- ShiftByteString
          rename_i bsExpr hhead
          obtain ⟨k, m1, e₁, t₁, tbs, w₁, wbs, hk, hm1, hres₁, ht₁, htbs, hw₁, hwbs,
              happ, hfe₁, hfr_bs, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hhead hfacts hd hfresh.1 htf hwf
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) =
              some (.ShiftByteString, .one .argV) := by rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .ShiftByteString) = 2 from rfl] at hlen
          rcases cs with _ | ⟨xn, _ | ⟨xbs, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
          cases xn <;> (try cases hc) <;> cases xbs <;> (try cases hc)
          have hbs_val : BoundedByteStringValue sv wbs :=
            ih Γ bsExpr h hfacts' hd' hfr_bs htbs hwbs
          have hwf_eq : wf = .VBuiltin .ShiftByteString [wbs] (.one .argV) := by
            have hb1 := resolveHead_forced_halts m1 Γ e₁ hres₁
              (b := .ShiftByteString) (rem := .more .argV (.one .argV)) rfl (hfacts'.mono hProd) hd' ht₁
            rw [halts_unique hw₁ hb1] at happ
            rcases apply_reaches happ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
            · cases imp
            · cases heq
              rcases hres with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
              · cases ht; rfl
              · cases ht
          rw [hwf_eq] at rest
          rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
          · cases imp
          · cases heq
            rcases hres with ⟨_, ht, _⟩ | ⟨_, heval'⟩
            · cases ht
            · obtain ⟨bsVal, rfl, hok_bs⟩ := hbs_val
              dsimp only [evalBuiltin] at heval'
              rw [show evalBuiltinPassThrough .ShiftByteString [wa, .VCon (.ByteString bsVal)] = none from rfl] at heval'
              simp only at heval'
              cases hx : extractConsts [wa, .VCon (.ByteString bsVal)] with
              | none => rw [hx] at heval'; cases heval'
              | some cs' =>
                obtain ⟨ca, _, rfl, heq_bs, rfl⟩ := extractConsts_two hx
                cases heq_bs
                rw [hx] at heval'; dsimp only at heval'
                cases ca <;> try (dsimp [evalBuiltinConst, Option.map] at heval'; cases heval')
                rename_i sh
                dsimp [evalBuiltinConst] at heval'
                split at heval'
                · rename_i c' heq'
                  split at heq'
                  · cases heq'
                    cases heval'
                    refine ⟨_, rfl, ?_⟩
                    cases sv
                    · rfl
                    · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
                        decide_eq_true_eq] at hok_bs ⊢
                      delta_suffix "shiftBS"
                      delta_suffix "natToBytesBE"
                      delta_suffix "bytesToNatBE"
                      dsimp only
                      rw [shiftBS_size_abstract]
                      exact hok_bs
                  · cases heq'
                · cases heval'
        · -- RotateByteString
          rename_i bsExpr hhead
          obtain ⟨k, m1, e₁, t₁, tbs, w₁, wbs, _, _, hres₁, ht₁, htbs, hw₁, hwbs, happ, _, hfr_bs, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hhead hfacts hd hfresh.1 htf hwf
          have hbs_val := ih Γ bsExpr h hfacts' hd' hfr_bs htbs hwbs
          have hb1 := resolveHead_forced_halts m1 Γ e₁ hres₁
            (b := .RotateByteString) (rem := .more .argV (.one .argV)) rfl (hfacts'.mono hProd) hd' ht₁
          rw [halts_unique hw₁ hb1] at happ
          have hwf_eq : wf = .VBuiltin .RotateByteString [wbs] (.one .argV) := by
            rcases apply_reaches happ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
            · cases imp
            · cases heq
              rcases hres with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
              · cases ht; rfl
              · cases ht
          rw [hwf_eq] at rest
          rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
          · cases imp
          · cases heq
            rcases hres with ⟨_, ht, _⟩ | ⟨_, heval'⟩
            · cases ht
            · obtain ⟨bsVal, rfl, hok_bs⟩ := hbs_val
              dsimp only [evalBuiltin] at heval'
              rw [show evalBuiltinPassThrough .RotateByteString [wa, .VCon (.ByteString bsVal)] = none from rfl] at heval'
              simp only at heval'
              cases hx : extractConsts [wa, .VCon (.ByteString bsVal)] with
              | none => rw [hx] at heval'; cases heval'
              | some cs' =>
                obtain ⟨ca, _, rfl, heq_bs, rfl⟩ := extractConsts_two hx
                cases heq_bs
                rw [hx] at heval'; dsimp only at heval'
                cases ca <;> try (dsimp [evalBuiltinConst, Option.map] at heval'; cases heval')
                rename_i rot
                dsimp [evalBuiltinConst] at heval'
                split at heval'
                · rename_i c' heq'
                  split at heq'
                  · cases heq'
                    cases heval'
                    refine ⟨_, rfl, ?_⟩
                    cases sv
                    · rfl
                    · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
                        decide_eq_true_eq] at hok_bs ⊢
                      delta_suffix "rotateBS"
                      delta_suffix "natToBytesBE"
                      delta_suffix "bytesToNatBE"
                      dsimp only
                      rw [rotateBS_size_abstract]
                      exact hok_bs
                  · cases heq'
                · cases heval'
        · -- AndByteString
          rename_i padArg a1 hhead
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) =
              some (.AndByteString, .one .argV) := by rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .AndByteString) = 3 from rfl] at hlen
          rcases cs with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
          cases x2 <;> (try cases hc) <;> cases x1 <;> (try cases hc) <;> cases x0 <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · cases hc
            rename_i bs2 bs1 pad hoks
            simp only [Bool.and_eq_true] at hoks
            refine ⟨_, rfl, ?_⟩
            cases sv
            · rfl
            · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
                decide_eq_true_eq] at hoks ⊢
              delta_suffix "bitwiseOp"
              exact Nat.le_trans (bitwiseOp_size_le _ _ _ _ _) (by omega)
          · cases hc
        · -- OrByteString
          rename_i padArg a1 hhead
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) =
              some (.OrByteString, .one .argV) := by rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .OrByteString) = 3 from rfl] at hlen
          rcases cs with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
          cases x2 <;> (try cases hc) <;> cases x1 <;> (try cases hc) <;> cases x0 <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · cases hc
            rename_i bs2 bs1 pad hoks
            simp only [Bool.and_eq_true] at hoks
            refine ⟨_, rfl, ?_⟩
            cases sv
            · rfl
            · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
                decide_eq_true_eq] at hoks ⊢
              delta_suffix "bitwiseOp"
              exact Nat.le_trans (bitwiseOp_size_le _ _ _ _ _) (by omega)
          · cases hc
        · -- XorByteString
          rename_i padArg a1 hhead
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) =
              some (.XorByteString, .one .argV) := by rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .XorByteString) = 3 from rfl] at hlen
          rcases cs with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
          cases x2 <;> (try cases hc) <;> cases x1 <;> (try cases hc) <;> cases x0 <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · cases hc
            rename_i bs2 bs1 pad hoks
            simp only [Bool.and_eq_true] at hoks
            refine ⟨_, rfl, ?_⟩
            cases sv
            · rfl
            · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
                decide_eq_true_eq] at hoks ⊢
              delta_suffix "bitwiseOp"
              exact Nat.le_trans (bitwiseOp_size_le _ _ _ _ _) (by omega)
          · cases hc
        · -- IntegerToByteString
          rename_i endianArg widthArg hhead
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) =
              some (.IntegerToByteString, .one .argV) := by rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .IntegerToByteString) = 3 from rfl] at hlen
          rcases cs with _ | ⟨x2, _ | ⟨x1, _ | ⟨x0, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
          cases x2 <;> (try cases hc) <;> cases x1 <;> (try cases hc) <;> cases x0 <;> (try cases hc)
          have hcp := hc
          dsimp [evalBuiltinConst] at hcp
          split at hcp
          · cases hcp
          · split at hcp
            · split at hcp
              · cases hcp
              · cases hcp
                exact ⟨_, rfl, integerToByteString_bounded hc⟩
            · cases hcp
        · cases h
      | Case _ alts =>
        dsimp only at h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨_, hall⟩ := h
        obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
        refine case_result (BoundedByteStringValue sv) hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        have hfa : freshIn env a = true := by
          have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
        obtain ⟨bs, rfl, hok⟩ := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
        exact ⟨_, rfl, ⟨bs, rfl, hok⟩⟩
      | Lit _ | Builtin _ | Lam _ _ | Fix _ _ | Force _ | Delay _ | Constr _ _ | Let _ _ | Error =>
        dsimp only at h; exact absurd h Bool.false_ne_true

end PrivateUnfold

/-! ## `FactRel` theorems for Rules 1–4 -/

/-- Rule 1: `ByteStringToInteger (.Lit (.Bool e1, _)) (IntegerToByteString (.Lit (.Bool e2, _)) (.Lit (.Integer w, _)) x) ⟶ x`. -/
theorem btiItbNonZero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {e1 e2 : Bool} {ty1 ty2 tyW : BuiltinType} {w : Int} {x : Expr}
    (he : e1 = e2) (hw8 : 8 ≤ w) (hw8192 : w ≤ 8192)
    (hx : nonNegBoundedInt64 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, ty1)))
        (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, ty2)))
          (.Lit (.Integer w, tyW))) x))
      x := by
  subst he
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx : freshIn env x = true := hfresh.2.2
  obtain ⟨te1, titb, hte1, htitb, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at hte1; cases hte1
  obtain ⟨te2, tw, tx, hte2, htw, htx, rfl⟩ := lowerTotalExpr_ternary htitb
  rw [lowerTotalExpr_lit] at hte2 htw; cases hte2; cases htw
  refine ⟨tx, htx, ?_⟩
  intro ρ π _ _ _ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .ByteStringToInteger) (.Constant (.Bool e1, ty1)))
        (.Apply (.Apply (.Apply (.Builtin .IntegerToByteString) (.Constant (.Bool e1, ty2)))
          (.Constant (.Integer w, tyW))) tx)))
      (.compute (.funV (.VBuiltin .IntegerToByteString [.VCon (.Integer w), .VCon (.Bool e1)] (.one .argV)) ::
        .funV (.VBuiltin .ByteStringToInteger [.VCon (.Bool e1)] (.one .argV)) :: π) ρ tx) :=
    reaches_trans (reaches_of_steps 7 rfl) (reaches_of_steps 11 rfl)
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vx hvx
  have hx' := nonNegBoundedInt64_sound PF_hP 64 Γ x hx hF hd hfx htx hvx
  cases vx with
  | VCon c =>
    cases c with
    | Integer nx =>
      obtain ⟨bs, hitb, _, _, hbti⟩ := eval_integerToByteString_width8_word64 (sv := sv) e1 hw8 hw8192 hx'
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .IntegerToByteString [.VCon (.Integer w), .VCon (.Bool e1)] (.one .argV)) ::
            .funV (.VBuiltin .ByteStringToInteger [.VCon (.Bool e1)] (.one .argV)) :: π) (.VCon (.Integer nx)))
          (.ret π (.VCon (.Integer nx))) :=
        reaches_trans (ret_builtin_final rfl rfl hitb) (ret_builtin_final rfl rfl hbti)
      exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)
    | _ => simp [BitwiseByteAlgebra.NonNegInt64Value] at hx'
  | _ => simp [BitwiseByteAlgebra.NonNegInt64Value] at hx'

/-- Rule 2: `LengthOfByteString (IntegerToByteString endian (.Lit (.Integer w, _)) x) ⟶ w`. -/
theorem lenItb_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {endian x : Expr} {w : Int} {tyW : BuiltinType}
    (hw8 : 8 ≤ w) (hw8192 : w ≤ 8192)
    (hendBool : knownBoolean 64 Γ endian = true)
    (hendTot : totalWithFacts 64 Γ endian = true)
    (hxBounded : nonNegBoundedInt64 64 Γ x = true)
    (hxTot : totalWithFacts 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.Builtin .LengthOfByteString)
        (.App (.App (.App (.Builtin .IntegerToByteString) endian) (.Lit (.Integer w, tyW))) x))
      (.Lit (.Integer w, .AtomicType .TypeInteger)) := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfend : freshIn env endian = true := hfresh.2.1.1.2
  have hfx : freshIn env x = true := hfresh.2.2
  obtain ⟨titb, htitb, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tend, tw, tx, htend, htw, htx, rfl⟩ := lowerTotalExpr_ternary htitb
  rw [lowerTotalExpr_lit] at htw; cases htw
  refine ⟨.Constant (.Integer w, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vend, hvend⟩ := totalWithFacts_sound PF_hP 64 Γ endian hendTot hF hd hfend
    (wellSized_of_wellFormed henv) htend
  have hend_b := knownBoolean_sound PF_hP 64 Γ endian hendBool hF hd hfend htend hvend
  obtain ⟨vx, hvx⟩ := totalWithFacts_sound PF_hP 64 Γ x hxTot hF hd hfx
    (wellSized_of_wellFormed henv) htx
  have hx' := nonNegBoundedInt64_sound PF_hP 64 Γ x hxBounded hF hd hfx htx hvx
  cases vend with
  | VCon ce =>
    cases ce with
    | Bool e =>
      cases vx with
      | VCon cx =>
        cases cx with
        | Integer nx =>
          obtain ⟨bs, hitb, hbs_sz, _, _⟩ := eval_integerToByteString_width8_word64 (sv := sv) e hw8 hw8192 hx'
          have hlen := eval_lengthOfByteString bs
          have hw_eq : Int.ofNat bs.size = w := by rw [hbs_sz, Int.ofNat_eq_natCast]; omega
          rw [hw_eq] at hlen
          have hsrc : Reaches
              (.compute π ρ (.Apply (.Builtin .LengthOfByteString)
                (.Apply (.Apply (.Apply (.Builtin .IntegerToByteString) tend)
                  (.Constant (.Integer w, tyW))) tx)))
              (.ret π (.VCon (.Integer w))) := by
            refine reaches_trans (reaches_of_steps 8 rfl) ?_
            refine reaches_trans (halts_on_stack hvend _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvx _) ?_
            exact reaches_trans (ret_builtin_final rfl rfl hitb) (ret_builtin_final rfl rfl hlen)
          exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
        | _ => simp [BitwiseByteAlgebra.NonNegInt64Value] at hx'
      | _ => simp [BitwiseByteAlgebra.NonNegInt64Value] at hx'
    | _ => simp [BoolValue] at hend_b
  | _ => simp [BoolValue] at hend_b

private theorem eval_andOr_absorb (op : BuiltinFun) (hop : isAndOrBuiltin op = true)
    (pad : Bool) (bx by_ : ByteArray)
    (hx : cByteStringOk sv bx = true) (hy : cByteStringOk sv by_ = true) :
    ∃ r,
      evalBuiltin op [.VCon (.ByteString by_), .VCon (.ByteString bx), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin op [.VCon (.ByteString bx), .VCon (.ByteString by_), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin op [.VCon (.ByteString by_), .VCon (.ByteString r), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) ∧
      evalBuiltin op [.VCon (.ByteString r), .VCon (.ByteString by_), .VCon (.Bool pad)] =
        some (.VCon (.ByteString r)) := by
  cases op <;> simp [isAndOrBuiltin] at hop
  · exact eval_andByteString_absorb pad bx by_ hx hy
  · exact eval_orByteString_absorb pad bx by_ hx hy

omit sv in
private theorem isAndOrBuiltin_expectedArgs {op : BuiltinFun} (hop : isAndOrBuiltin op = true) :
    expectedArgs op = .more .argV (.more .argV (.one .argV)) := by
  cases op <;> simp [isAndOrBuiltin] at hop <;> rfl

omit sv in
private theorem matchInnerRight_eq_some {op : BuiltinFun} {pad : Expr} {y' : VarId} {e x : Expr} {y : VarId}
    (h : matchInnerRight op pad y' e = some (x, y)) :
    ∃ op' pad', op = op' ∧ alphaEq pad pad' = true ∧ (y == y') = true ∧
      e = .App (.App (.App (.Builtin op') pad') x) (.Var y) := by
  unfold matchInnerRight at h
  split at h
  · rename_i op' pad' x0 y0
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact ⟨op', pad', MIR.builtinFun_eq_of_beq hcond.1.1, hcond.1.2, hcond.2, rfl⟩
    · cases h
  · cases h

omit sv in
private theorem matchInnerLeft_eq_some {op : BuiltinFun} {pad : Expr} {y' : VarId} {e x : Expr} {y : VarId}
    (h : matchInnerLeft op pad y' e = some (x, y)) :
    ∃ op' pad', op = op' ∧ alphaEq pad pad' = true ∧ (y == y') = true ∧
      e = .App (.App (.App (.Builtin op') pad') (.Var y)) x := by
  unfold matchInnerLeft at h
  split at h
  · rename_i op' pad' y0 x0
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact ⟨op', pad', MIR.builtinFun_eq_of_beq hcond.1.1, hcond.1.2, hcond.2, rfl⟩
    · cases h
  · cases h

omit sv in
private theorem extractAbsorbOperands_cases {op : BuiltinFun} {pad a b x : Expr} {y : VarId}
    (hext : extractAbsorbOperands op pad a b = some (x, y)) :
    ∃ (pad' : Expr) (y' : VarId),
      alphaEq pad pad' = true ∧ (y == y') = true ∧
      ((a = .App (.App (.App (.Builtin op) pad') x) (.Var y) ∧ b = .Var y') ∨
       (a = .App (.App (.App (.Builtin op) pad') (.Var y)) x ∧ b = .Var y') ∨
       (a = .Var y' ∧ b = .App (.App (.App (.Builtin op) pad') x) (.Var y)) ∨
       (a = .Var y' ∧ b = .App (.App (.App (.Builtin op) pad') (.Var y)) x)) := by
  unfold extractAbsorbOperands at hext
  cases hb_c : b with
  | Var y' =>
    rw [hb_c] at hext; dsimp only at hext
    cases hmr : matchInnerRight op pad y' a with
    | some p =>
      rw [hmr] at hext; cases hext
      obtain ⟨op', pad', hop', halpha, hy', ha⟩ := matchInnerRight_eq_some hmr
      subst hop'
      exact ⟨pad', y', halpha, hy', .inl ⟨ha, rfl⟩⟩
    | none =>
      rw [hmr] at hext
      have hml : matchInnerLeft op pad y' a = some (x, y) := by simpa [Option.orElse] using hext
      obtain ⟨op', pad', hop', halpha, hy', ha⟩ := matchInnerLeft_eq_some hml
      subst hop'
      exact ⟨pad', y', halpha, hy', .inr (.inl ⟨ha, rfl⟩)⟩
  | _ =>
    rw [hb_c] at hext; dsimp only at hext
    cases ha_c : a with
    | Var y' =>
      rw [ha_c] at hext; dsimp only at hext
      cases hmr : matchInnerRight op pad y' _ with
      | some p =>
        rw [hmr] at hext; cases hext
        obtain ⟨op', pad', hop', halpha, hy', hb⟩ := matchInnerRight_eq_some hmr
        subst hop'
        exact ⟨pad', y', halpha, hy', .inr (.inr (.inl ⟨rfl, hb⟩))⟩
      | none =>
        rw [hmr] at hext
        obtain ⟨op', pad', hop', halpha, hy', hb⟩ :=
          matchInnerLeft_eq_some (by simpa [Option.orElse] using hext)
        subst hop'
        exact ⟨pad', y', halpha, hy', .inr (.inr (.inr ⟨rfl, hb⟩))⟩
    | _ => rw [ha_c] at hext; cases hext

/-- Rule 3: `AndByteString`/`OrByteString` bitwise absorption across all 4 nesting/operand forms. -/
theorem bitwiseAbsorb_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {op : BuiltinFun} {pad a b x : Expr} {y : VarId}
    (hop : isAndOrBuiltin op = true)
    (hpadBool : knownBoolean 64 Γ pad = true)
    (hpadTot : totalWithFacts 64 Γ pad = true)
    (hext : extractAbsorbOperands op pad a b = some (x, y))
    (hxB : boundedByteString 64 Γ x = true)
    (hyB : boundedByteString 64 Γ (.Var y) = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin op) pad) a) b)
      (.App (.App (.App (.Builtin op) pad) x) (.Var y)) := by
  have hop_eq : op = .AndByteString ∨ op = .OrByteString := by
    cases op <;> simp [isAndOrBuiltin] at hop <;> simp
  intro env t _ hd hfresh _ _ hlow
  obtain ⟨tf2, tb, htf2, htb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf1, ta, htf1, hta, rfl⟩ := lowerTotalExpr_app_some htf2
  obtain ⟨tpad, htpad, rfl⟩ := lowerTotalExpr_unary_builtin htf1
  -- Extract freshIn for pad, a, b
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfpad : freshIn env pad = true := hfresh.1.1.2
  have hfa : freshIn env a = true := hfresh.1.2
  have hfb : freshIn env b = true := hfresh.2
  obtain ⟨pad', y', halpha_pad, hyy', hform⟩ := extractAbsorbOperands_cases hext
  -- Common lowering of RHS: `op pad x (.Var y)`
  have htx_hfy : ∃ tx ty, lowerTotalExpr env x = some tx ∧ lowerTotalExpr env (.Var y) = some ty ∧
      freshIn env x = true := by
    rcases hform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨tf1', ty0, htf1', hty0, rfl⟩ := lowerTotalExpr_app_some hta
      obtain ⟨tf2', tx0, htf2', htx0, rfl⟩ := lowerTotalExpr_app_some htf1'
      simp only [freshIn, Bool.and_eq_true] at hfa
      exact ⟨tx0, ty0, htx0, hty0, hfa.1.2⟩
    · obtain ⟨tf1', tx0, htf1', htx0, rfl⟩ := lowerTotalExpr_app_some hta
      obtain ⟨tf2', ty0, htf2', hty0, rfl⟩ := lowerTotalExpr_app_some htf1'
      simp only [freshIn, Bool.and_eq_true] at hfa
      exact ⟨tx0, ty0, htx0, hty0, hfa.2⟩
    · obtain ⟨tf1', ty0, htf1', hty0, rfl⟩ := lowerTotalExpr_app_some htb
      obtain ⟨tf2', tx0, htf2', htx0, rfl⟩ := lowerTotalExpr_app_some htf1'
      simp only [freshIn, Bool.and_eq_true] at hfb
      exact ⟨tx0, ty0, htx0, hty0, hfb.1.2⟩
    · obtain ⟨tf1', tx0, htf1', htx0, rfl⟩ := lowerTotalExpr_app_some htb
      obtain ⟨tf2', ty0, htf2', hty0, rfl⟩ := lowerTotalExpr_app_some htf1'
      simp only [freshIn, Bool.and_eq_true] at hfb
      exact ⟨tx0, ty0, htx0, hty0, hfb.2⟩
  obtain ⟨tx, ty, htx, hty, hfx⟩ := htx_hfy
  obtain ⟨iy, hiy, rfl⟩ := lowerTotalExpr_var_some hty
  have hty_eq_var : lowerTotalExpr env (.Var y) = some (.Var (iy + 1)) := hty
  have hty'_eq : lowerTotalExpr env (.Var y') = some (.Var (iy + 1)) := by
    rw [lowerTotalExpr_var, ← envLookupT_congr hyy' env]
    simpa [lowerTotalExpr_var] using hty
  have htpad'_eq : lowerTotalExpr env pad' = some tpad := by
    rw [← MIR.alphaEq_lowerTotalExpr_eq halpha_pad env]; exact htpad
  refine ⟨.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1)), ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app,
      lowerTotalExpr_builtin, htpad, htx, hty]; rfl
  · intro ρ π henv _ _ hF
    obtain ⟨vpad, hvpad⟩ := totalWithFacts_sound PF_hP 64 Γ pad hpadTot hF hd hfpad
      (wellSized_of_wellFormed henv) htpad
    have hbp := knownBoolean_sound PF_hP 64 Γ pad hpadBool hF hd hfpad htpad hvpad
    cases vpad with
    | VCon c =>
      cases c with
      | Bool bpad =>
        obtain ⟨wy, hwy_lookup⟩ := wellSized_of_wellFormed henv (iy + 1) (by omega)
          (by have := envLookupT_bound env y iy hiy; omega)
        have hvar : Halts ρ (.Var (iy + 1)) wy := halts_var_of_lookup hwy_lookup
        obtain ⟨by_, rfl, hy_ok⟩ := boundedByteString_sound PF_hP 64 Γ (.Var y) hyB hF hd
          (by simp [freshIn]) hty_eq_var hvar
        have hrhs_pre : Reaches
            (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1))))
            (.compute (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
              .arg (.Var (iy + 1)) ρ :: π) ρ tx) := by
          have h5 : steps 5 (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1)))) =
              .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                .arg tx ρ :: .arg (.Var (iy + 1)) ρ :: π) ρ tpad := by
            rcases hop_eq with rfl | rfl <;> rfl
          refine reaches_trans (reaches_of_steps 5 h5) ?_
          refine reaches_trans (halts_on_stack hvpad _) ?_
          exact ret_builtin_partial_arg rfl rfl
        rcases hform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · -- Form 1: op pad (op pad' x (.Var y)) (.Var y')
          rw [hty'_eq] at htb; cases htb
          obtain ⟨tf1', ty1, htf1', hty1, rfl⟩ := lowerTotalExpr_app_some hta
          obtain ⟨tf2', tx1, htf2', htx1, rfl⟩ := lowerTotalExpr_app_some htf1'
          obtain ⟨tpad', htpad', rfl⟩ := lowerTotalExpr_unary_builtin htf2'
          rw [htpad'_eq] at htpad'; cases htpad'
          rw [htx] at htx1; cases htx1
          rw [hty_eq_var] at hty1; cases hty1
          have hlhs_pre : Reaches
              (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad)
                (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1)))) (.Var (iy + 1))))
              (.compute (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ ::
                .funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) ρ tx) := by
            have h5a : steps 5 (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad)
                (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1)))) (.Var (iy + 1)))) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1))) ρ ::
                  .arg (.Var (iy + 1)) ρ :: π) ρ tpad := by
              rcases hop_eq with rfl | rfl <;> rfl
            have h5b : ∀ s : Stack,
                steps 5 (.compute s ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1)))) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg tx ρ :: .arg (.Var (iy + 1)) ρ :: s) ρ tpad := by
              intro s; rcases hop_eq with rfl | rfl <;> rfl
            refine reaches_trans (reaches_of_steps 5 h5a) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (reaches_of_steps 5 (h5b _)) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            exact ret_builtin_partial_arg rfl rfl
          refine obsRefines_of_reaches hlhs_pre hrhs_pre ?_
          refine obsRefines_of_continuation ?_
          intro vx hvx
          obtain ⟨bx, rfl, hx_ok⟩ := boundedByteString_sound PF_hP 64 Γ x hxB hF hd hfx htx hvx
          obtain ⟨r, hev1, _, hev3, _⟩ := eval_andOr_absorb op hop bpad bx by_ hx_ok hy_ok
          have hfinL : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ ::
                .funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) := by
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            refine reaches_trans (ret_builtin_final rfl rfl hev1) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_final rfl rfl hev3
          have hfinR : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) := by
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_final rfl rfl hev1
          exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
        · -- Form 2: op pad (op pad' (.Var y) x) (.Var y')
          rw [hty'_eq] at htb; cases htb
          obtain ⟨tf1', tx1, htf1', htx1, rfl⟩ := lowerTotalExpr_app_some hta
          obtain ⟨tf2', ty1, htf2', hty1, rfl⟩ := lowerTotalExpr_app_some htf1'
          obtain ⟨tpad', htpad', rfl⟩ := lowerTotalExpr_unary_builtin htf2'
          rw [htpad'_eq] at htpad'; cases htpad'
          rw [htx] at htx1; cases htx1
          rw [hty_eq_var] at hty1; cases hty1
          have hlhs_pre : Reaches
              (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad)
                (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx)) (.Var (iy + 1))))
              (.compute (.funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) ::
                .funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) ρ tx) := by
            have h5a : steps 5 (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad)
                (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx)) (.Var (iy + 1)))) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx) ρ ::
                  .arg (.Var (iy + 1)) ρ :: π) ρ tpad := by
              rcases hop_eq with rfl | rfl <;> rfl
            have h5b : ∀ s : Stack,
                steps 5 (.compute s ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx)) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Var (iy + 1)) ρ :: .arg tx ρ :: s) ρ tpad := by
              intro s; rcases hop_eq with rfl | rfl <;> rfl
            refine reaches_trans (reaches_of_steps 5 h5a) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (reaches_of_steps 5 (h5b _)) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_partial_arg rfl rfl
          refine obsRefines_of_reaches hlhs_pre hrhs_pre ?_
          refine obsRefines_of_continuation ?_
          intro vx hvx
          obtain ⟨bx, rfl, hx_ok⟩ := boundedByteString_sound PF_hP 64 Γ x hxB hF hd hfx htx hvx
          obtain ⟨r, hev1, hev2, hev3, _⟩ := eval_andOr_absorb op hop bpad bx by_ hx_ok hy_ok
          have hfinL : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) ::
                .funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) := by
            refine reaches_trans (ret_builtin_final rfl rfl hev2) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_final rfl rfl hev3
          have hfinR : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) := by
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_final rfl rfl hev1
          exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
        · -- Form 3: op pad (.Var y') (op pad' x (.Var y))
          rw [hty'_eq] at hta; cases hta
          obtain ⟨tf1', ty1, htf1', hty1, rfl⟩ := lowerTotalExpr_app_some htb
          obtain ⟨tf2', tx1, htf2', htx1, rfl⟩ := lowerTotalExpr_app_some htf1'
          obtain ⟨tpad', htpad', rfl⟩ := lowerTotalExpr_unary_builtin htf2'
          rw [htpad'_eq] at htpad'; cases htpad'
          rw [htx] at htx1; cases htx1
          rw [hty_eq_var] at hty1; cases hty1
          have hlhs_pre : Reaches
              (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1)))
                (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1)))))
              (.compute (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ ::
                .funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) :: π) ρ tx) := by
            have h5a : steps 5 (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1)))
                (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1))))) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Var (iy + 1)) ρ ::
                  .arg (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1))) ρ :: π) ρ tpad := by
              rcases hop_eq with rfl | rfl <;> rfl
            have h5b : ∀ s : Stack,
                steps 5 (.compute s ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) tx) (.Var (iy + 1)))) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg tx ρ :: .arg (.Var (iy + 1)) ρ :: s) ρ tpad := by
              intro s; rcases hop_eq with rfl | rfl <;> rfl
            refine reaches_trans (reaches_of_steps 5 h5a) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (reaches_of_steps 5 (h5b _)) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            exact ret_builtin_partial_arg rfl rfl
          refine obsRefines_of_reaches hlhs_pre hrhs_pre ?_
          refine obsRefines_of_continuation ?_
          intro vx hvx
          obtain ⟨bx, rfl, hx_ok⟩ := boundedByteString_sound PF_hP 64 Γ x hxB hF hd hfx htx hvx
          obtain ⟨r, hev1, _, _, hev4⟩ := eval_andOr_absorb op hop bpad bx by_ hx_ok hy_ok
          have hfinL : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ ::
                .funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) :: π)
                (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) := by
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            refine reaches_trans (ret_builtin_final rfl rfl hev1) ?_
            exact ret_builtin_final rfl rfl hev4
          have hfinR : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) := by
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_final rfl rfl hev1
          exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
        · -- Form 4: op pad (.Var y') (op pad' (.Var y) x)
          rw [hty'_eq] at hta; cases hta
          obtain ⟨tf1', tx1, htf1', htx1, rfl⟩ := lowerTotalExpr_app_some htb
          obtain ⟨tf2', ty1, htf2', hty1, rfl⟩ := lowerTotalExpr_app_some htf1'
          obtain ⟨tpad', htpad', rfl⟩ := lowerTotalExpr_unary_builtin htf2'
          rw [htpad'_eq] at htpad'; cases htpad'
          rw [htx] at htx1; cases htx1
          rw [hty_eq_var] at hty1; cases hty1
          have hlhs_pre : Reaches
              (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1)))
                (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx)))
              (.compute (.funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) ::
                .funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) :: π) ρ tx) := by
            have h5a : steps 5 (.compute π ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1)))
                (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx))) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Var (iy + 1)) ρ ::
                  .arg (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx) ρ :: π) ρ tpad := by
              rcases hop_eq with rfl | rfl <;> rfl
            have h5b : ∀ s : Stack,
                steps 5 (.compute s ρ (.Apply (.Apply (.Apply (.Builtin op) tpad) (.Var (iy + 1))) tx)) =
                .compute (.funV (.VBuiltin op [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg (.Var (iy + 1)) ρ :: .arg tx ρ :: s) ρ tpad := by
              intro s; rcases hop_eq with rfl | rfl <;> rfl
            refine reaches_trans (reaches_of_steps 5 h5a) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (reaches_of_steps 5 (h5b _)) ?_
            refine reaches_trans (halts_on_stack hvpad _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_partial_arg rfl rfl
          refine obsRefines_of_reaches hlhs_pre hrhs_pre ?_
          refine obsRefines_of_continuation ?_
          intro vx hvx
          obtain ⟨bx, rfl, hx_ok⟩ := boundedByteString_sound PF_hP 64 Γ x hxB hF hd hfx htx hvx
          obtain ⟨r, hev1, hev2, _, hev4⟩ := eval_andOr_absorb op hop bpad bx by_ hx_ok hy_ok
          have hfinL : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) ::
                .funV (.VBuiltin op [.VCon (.ByteString by_), .VCon (.Bool bpad)] (.one .argV)) :: π)
                (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) :=
            reaches_trans (ret_builtin_final rfl rfl hev2) (ret_builtin_final rfl rfl hev4)
          have hfinR : Reaches
              (.ret (.funV (.VBuiltin op [.VCon (.Bool bpad)] (.more .argV (.one .argV))) ::
                .arg (.Var (iy + 1)) ρ :: π) (.VCon (.ByteString bx)))
              (.ret π (.VCon (.ByteString r))) := by
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack hvar _) ?_
            exact ret_builtin_final rfl rfl hev1
          exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
      | _ => simp [BoolValue] at hbp
    | _ => simp [BoolValue] at hbp

/-- Rule 4: `SliceByteString s len (ReplicateByte n b)` ⟶ `retainEvalTraceFree base Γ b #""`
    if `outLen == 0` else `ReplicateByte outLen b`. -/
theorem sliceReplicate_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {s len n : Int} {tyS tyLen tyN : BuiltinType} {b : Expr}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192)
    (hs : int64Ok s = true) (hlen : int64Ok len = true)
    (hb : knownWord8 64 Γ b = true) :
    let startN := if s < 0 then 0 else min s.toNat n.toNat
    let lenN := if len < 0 then 0 else len.toNat
    let outLen := (min (startN + lenN) n.toNat) - startN
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s, tyS))) (.Lit (.Integer len, tyLen)))
        (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, tyN))) b))
      (if outLen == 0 then
         retainEvalTraceFree base Γ b (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))
       else
         .App (.App (.Builtin .ReplicateByte) (.Lit (.Integer (Int.ofNat outLen), .AtomicType .TypeInteger))) b) := by
  intro startN lenN outLen
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfb : freshIn env b = true := hfresh.2.2
  obtain ⟨ts, tl, trep, hts, htl, htrep, rfl⟩ := lowerTotalExpr_ternary hlow
  rw [lowerTotalExpr_lit] at hts htl; cases hts; cases htl
  obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary htrep
  rw [lowerTotalExpr_lit] at htn; cases htn
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
          (.Constant (.Integer s, tyS))) (.Constant (.Integer len, tyLen)))
          (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyN))) tb)))
        (.compute (.funV (.VBuiltin .ReplicateByte [.VCon (.Integer n)] (.one .argV)) ::
          .funV (.VBuiltin .SliceByteString [.VCon (.Integer len), .VCon (.Integer s)] (.one .argV)) :: π) ρ tb) :=
    fun π ρ => reaches_trans (reaches_of_steps 11 rfl) (reaches_of_steps 7 rfl)
  by_cases hout : outLen == 0
  · rw [if_pos hout]
    have hout_eq : outLen = 0 := by simpa using hout
    unfold retainEvalTraceFree
    split
    · rename_i htotal
      simp only [Bool.and_eq_true] at htotal
      refine ⟨.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString),
        lowerTotalExpr_lit env _ _, ?_⟩
      intro ρ π henv _ _ hF
      obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htotal.1 hF hd hfb
        (wellSized_of_wellFormed henv) htb
      obtain ⟨bv, rfl, hbv_ok⟩ := knownWord8_sound PF_produces 64 Γ b hb hF hd htb hvb
      obtain ⟨bs, res, hrep1, hsl, hzero, _⟩ := eval_slice_replicate (sv := sv) hn0 hn8 hs hlen hbv_ok
      rw [hzero hout_eq] at hsl
      have hsrc : Reaches
          (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
            (.Constant (.Integer s, tyS))) (.Constant (.Integer len, tyLen)))
            (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyN))) tb)))
          (.ret π (.VCon (.ByteString ByteArray.empty))) := by
        refine reaches_trans (hhead π ρ) ?_
        refine reaches_trans (halts_on_stack hvb _) ?_
        exact reaches_trans (ret_builtin_final rfl rfl hrep1) (ret_builtin_final rfl rfl hsl)
      exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
    · refine ⟨.Apply (.Lam 0 (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) tb, ?_, ?_⟩
      · rw [lowerTotalExpr_let_single, htb, lowerTotalExpr_lit]; rfl
      · intro ρ π _ _ _ hF
        refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
        refine obsRefines_of_continuation ?_
        intro vb hvb
        obtain ⟨bv, rfl, hbv_ok⟩ := knownWord8_sound PF_produces 64 Γ b hb hF hd htb hvb
        obtain ⟨bs, res, hrep1, hsl, hzero, _⟩ := eval_slice_replicate (sv := sv) hn0 hn8 hs hlen hbv_ok
        rw [hzero hout_eq] at hsl
        have hfin : Reaches
            (.ret (.funV (.VBuiltin .ReplicateByte [.VCon (.Integer n)] (.one .argV)) ::
              .funV (.VBuiltin .SliceByteString [.VCon (.Integer len), .VCon (.Integer s)] (.one .argV)) :: π)
              (.VCon (.Integer bv)))
            (.ret π (.VCon (.ByteString ByteArray.empty))) :=
          reaches_trans (ret_builtin_final rfl rfl hrep1) (ret_builtin_final rfl rfl hsl)
        exact obsRefines_of_reaches hfin (reaches_of_steps 2 rfl) (obsRefines_refl _)
  · rw [if_neg hout]
    have hout_ne : outLen ≠ 0 := by simpa using hout
    refine ⟨.Apply (.Apply (.Builtin .ReplicateByte)
        (.Constant (.Integer (Int.ofNat outLen), .AtomicType .TypeInteger))) tb, ?_, ?_⟩
    · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htb]
    · intro ρ π _ _ _ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 7 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vb hvb
      obtain ⟨bv, rfl, hbv_ok⟩ := knownWord8_sound PF_produces 64 Γ b hb hF hd htb hvb
      obtain ⟨bs, res, hrep1, hsl, _, hnz⟩ := eval_slice_replicate (sv := sv) hn0 hn8 hs hlen hbv_ok
      have hfinL : Reaches
          (.ret (.funV (.VBuiltin .ReplicateByte [.VCon (.Integer n)] (.one .argV)) ::
            .funV (.VBuiltin .SliceByteString [.VCon (.Integer len), .VCon (.Integer s)] (.one .argV)) :: π)
            (.VCon (.Integer bv)))
          (.ret π (.VCon (.ByteString res))) :=
        reaches_trans (ret_builtin_final rfl rfl hrep1) (ret_builtin_final rfl rfl hsl)
      have hfinR : Reaches
          (.ret (.funV (.VBuiltin .ReplicateByte [.VCon (.Integer (Int.ofNat outLen))] (.one .argV)) :: π)
            (.VCon (.Integer bv)))
          (.ret π (.VCon (.ByteString res))) :=
        ret_builtin_final rfl rfl (hnz hout_ne)
      exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-! ## Freshness preservation -/

omit sv in
theorem extractAbsorbOperands_fresh {op : BuiltinFun} {pad a b x : Expr} {y : VarId}
    {env : List VarId} (h : extractAbsorbOperands op pad a b = some (x, y))
    (hfa : freshIn env a = true) (hfb : freshIn env b = true) :
    freshIn env x = true := by
  obtain ⟨pad', y', _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ :=
    extractAbsorbOperands_cases h
  · simp only [freshIn, Bool.and_eq_true] at hfa; exact hfa.1.2
  · simp only [freshIn, Bool.and_eq_true] at hfa; exact hfa.2
  · simp only [freshIn, Bool.and_eq_true] at hfb; exact hfb.1.2
  · simp only [freshIn, Bool.and_eq_true] at hfb; exact hfb.2

theorem bitwiseMaskShiftRewriteStep_fresh {base : Nat} {Γ : List (VarId × Expr)} {e next : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (hstep : bitwiseMaskShiftRewriteStep base Γ e = some next)
    (hf : freshIn env e = true) :
    freshIn env next = true := by
  unfold bitwiseMaskShiftRewriteStep at hstep
  rcases h1 : btiItbNonZeroStep Γ e with _ | r1
  · rw [h1] at hstep
    rcases h2 : lenItbStep Γ e with _ | r2
    · rw [h2] at hstep
      rcases h3 : bitwiseAbsorbStep Γ e with _ | r3
      · rw [h3] at hstep
        have h4 : sliceReplicateStep base Γ e = some next := by simpa [Option.orElse] using hstep
        unfold sliceReplicateStep at h4
        split at h4
        · rename_i s _ len _ n _ b
          split at h4
          · dsimp only at h4
            let startN := if s < 0 then 0 else min s.toNat n.toNat
            let lenN := if len < 0 then 0 else len.toNat
            let outLen := (min (startN + lenN) n.toNat) - startN
            change (if outLen == 0 then _ else _) = some next at h4
            by_cases hout : outLen == 0
            · rw [if_pos hout] at h4; cases h4
              simp only [freshIn, Bool.and_eq_true] at hf
              exact ByteListAlgebra.retainEvalTraceFree_fresh hG hf.2.2 (by simp [freshIn])
            · rw [if_neg hout] at h4; cases h4
              simp only [freshIn, Bool.and_eq_true] at hf ⊢
              exact ⟨⟨trivial, trivial⟩, hf.2.2⟩
          · cases h4
        · cases h4
      · rw [h3] at hstep; cases hstep
        unfold bitwiseAbsorbStep at h3
        split at h3
        · rename_i op pad a b
          split at h3
          · cases he : extractAbsorbOperands op pad a b with
            | none => rw [he] at h3; cases h3
            | some p =>
              obtain ⟨x, y⟩ := p
              rw [he] at h3; dsimp only at h3
              split at h3
              · cases h3
                simp only [freshIn, Bool.and_eq_true] at hf ⊢
                exact ⟨⟨⟨trivial, hf.1.1.2⟩, extractAbsorbOperands_fresh he hf.1.2 hf.2⟩, by simp⟩
              · cases h3
          · cases h3
        · cases h3
    · rw [h2] at hstep; cases hstep
      unfold lenItbStep at h2
      split at h2
      · split at h2
        · cases h2; simp [freshIn]
        · cases h2
      · cases h2
  · rw [h1] at hstep; cases hstep
    unfold btiItbNonZeroStep at h1
    split at h1
    · split at h1
      · cases h1
        simp only [freshIn, Bool.and_eq_true] at hf
        exact hf.2.2
      · cases h1
    · cases h1

theorem bitwiseMaskShiftRewrite_fresh {base : Nat} (Γ : List (VarId × Expr)) (x : Expr)
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (hx : freshIn env x = true) :
    freshIn env (bitwiseMaskShiftRewrite base Γ x) = true := by
  rw [bitwiseMaskShiftRewrite]
  by_cases hsome : (bitwiseMaskShiftRewriteStep base Γ x).isSome = true
  · rw [dif_pos hsome]
    exact bitwiseMaskShiftRewrite_fresh Γ ((bitwiseMaskShiftRewriteStep base Γ x).get hsome) hG
      (bitwiseMaskShiftRewriteStep_fresh hG (Option.get_mem hsome) hx)
  · rw [dif_neg hsome]
    exact hx
termination_by exprSize x
decreasing_by exact bitwiseMaskShiftRewriteStep_decreases (Option.get_mem hsome)

omit sv in
theorem bitwiseMaskShiftBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (bitwiseMaskShiftWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (bitwiseMaskShiftWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (bitwiseMaskShiftBindings base Γ bindings).1
          (bitwiseMaskShiftWalk base (bitwiseMaskShiftBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [bitwiseMaskShiftBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [bitwiseMaskShiftBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      bitwiseMaskShiftBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb'))
        ((x, bitwiseMaskShiftWalk base Γ r) :: envCleared x Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem bitwiseMaskShiftWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (bitwiseMaskShiftWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := bitwiseMaskShiftBindings_fresh base body
      (fun Γ' env' hG' hf' => bitwiseMaskShiftWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => bitwiseMaskShiftWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, bitwiseMaskShiftWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, bitwiseMaskShiftWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply bitwiseMaskShiftRewrite_fresh Γ _ hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨bitwiseMaskShiftWalk_fresh base f Γ env hG (by omega) hf.1,
      bitwiseMaskShiftWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact bitwiseMaskShiftWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact bitwiseMaskShiftWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact bitwiseMaskShiftWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [bitwiseMaskShiftWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨bitwiseMaskShiftWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact bitwiseMaskShiftWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [bitwiseMaskShiftWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [bitwiseMaskShiftWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [bitwiseMaskShiftWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [bitwiseMaskShiftWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Rewrite, walk `FactRel`, and top-level `simplifyBitwiseMaskShift_refines` -/

theorem btiItbNonZeroStep_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : btiItbNonZeroStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold btiItbNonZeroStep at h
  split at h
  · rename_i e1 ty1 e2 ty2 w tyW arg
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact btiItbNonZero_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
    · cases h
  · cases h

theorem lenItbStep_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : lenItbStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold lenItbStep at h
  split at h
  · rename_i endian w tyW arg
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact lenItb_factRel hcond.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2
        hcond.1.1.1.1.2 hcond.1.1.2 hcond.1.2
    · cases h
  · cases h

theorem bitwiseAbsorbStep_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {e next : Expr}
    (h : bitwiseAbsorbStep Γ e = some next) : FactRel G PF Γ e next := by
  unfold bitwiseAbsorbStep at h
  split at h
  · rename_i op pad a b
    split at h
    · rename_i hpad
      simp only [Bool.and_eq_true] at hpad
      cases he : extractAbsorbOperands op pad a b with
      | none => rw [he] at h; cases h
      | some p =>
        obtain ⟨x, y⟩ := p
        rw [he] at h; dsimp only at h
        split at h
        · rename_i hbounds
          cases h
          simp only [Bool.and_eq_true] at hbounds
          exact bitwiseAbsorb_factRel hpad.1.1.1 hpad.1.1.2 hpad.1.2 he hbounds.1 hbounds.2
        · cases h
    · cases h
  · cases h

theorem sliceReplicateStep_factRel {G : VarId → Prop} (base : Nat) (Γ : List (VarId × Expr))
    {e next : Expr} (h : sliceReplicateStep base Γ e = some next) : FactRel G PF Γ e next := by
  unfold sliceReplicateStep at h
  split at h
  · rename_i s tyS len tyLen n tyN b
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hsr := sliceReplicate_factRel (G := G) (Γ := Γ) base (tyS := tyS) (tyLen := tyLen)
        (tyN := tyN) hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2
      let startN : Nat := if s < 0 then 0 else min s.toNat n.toNat
      let lenN : Nat := if len < 0 then 0 else len.toNat
      let outLen : Nat := (min (startN + lenN) n.toNat) - startN
      change FactRel G PF Γ _ (if outLen == 0 then
          retainEvalTraceFree base Γ b (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))
        else .App (.App (.Builtin .ReplicateByte) (.Lit (.Integer (Int.ofNat outLen), .AtomicType .TypeInteger))) b) at hsr
      change (if outLen == 0 then
          some (retainEvalTraceFree base Γ b (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
        else some (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer (Int.ofNat outLen), .AtomicType .TypeInteger))) b)) = some next at h
      by_cases hout : outLen == 0
      · rw [if_pos hout] at hsr h; cases h; exact hsr
      · rw [if_neg hout] at hsr h; cases h; exact hsr
    · cases h
  · cases h

theorem bitwiseMaskShiftRewriteStep_factRel {G : VarId → Prop} (base : Nat)
    (Γ : List (VarId × Expr)) {x y : Expr}
    (h : bitwiseMaskShiftRewriteStep base Γ x = some y) : FactRel G PF Γ x y := by
  unfold bitwiseMaskShiftRewriteStep at h
  rcases h1 : btiItbNonZeroStep Γ x with _ | r1
  · rw [h1] at h
    rcases h2 : lenItbStep Γ x with _ | r2
    · rw [h2] at h
      rcases h3 : bitwiseAbsorbStep Γ x with _ | r3
      · rw [h3] at h
        exact sliceReplicateStep_factRel base Γ (by simpa [Option.orElse] using h)
      · rw [h3] at h; cases h; exact bitwiseAbsorbStep_factRel Γ h3
    · rw [h2] at h; cases h; exact lenItbStep_factRel Γ h2
  · rw [h1] at h; cases h; exact btiItbNonZeroStep_factRel Γ h1

theorem bitwiseMaskShiftRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (bitwiseMaskShiftRewrite base Γ x) := by
  rw [bitwiseMaskShiftRewrite]
  by_cases hsome : (bitwiseMaskShiftRewriteStep base Γ x).isSome = true
  · rw [dif_pos hsome]
    have hstep := bitwiseMaskShiftRewriteStep_factRel (G := GenSafe base) base Γ (Option.get_mem hsome)
    have hrest := bitwiseMaskShiftRewrite_factRel base Γ ((bitwiseMaskShiftRewriteStep base Γ x).get hsome)
    exact hstep.trans hrest (fun _ hG hf => bitwiseMaskShiftRewriteStep_fresh hG (Option.get_mem hsome) hf)
  · rw [dif_neg hsome]
    exact FactRel.refl _ _ _ _
termination_by exprSize x
decreasing_by exact bitwiseMaskShiftRewriteStep_decreases (Option.get_mem hsome)

theorem bitwiseMaskShiftBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (bitwiseMaskShiftWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (bitwiseMaskShiftWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (bitwiseMaskShiftWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (bitwiseMaskShiftWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (bitwiseMaskShiftBindings base Γ bindings).1
            (bitwiseMaskShiftWalk base (bitwiseMaskShiftBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [bitwiseMaskShiftBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [bitwiseMaskShiftBindings.eq_2]
    simp only []
    have ih := factRel_cons_envCleared
      (bitwiseMaskShiftBindings_factRel base body hb hbf rest
        (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb'))
        (fun b hb' => hrf b (.tail _ hb'))
        ((x, bitwiseMaskShiftWalk base Γ r) :: envCleared x Γ))
    exact (FactRel.let_single (er := er) (bitwiseMaskShiftWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem bitwiseMaskShiftWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (bitwiseMaskShiftWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := bitwiseMaskShiftBindings_factRel base body
      (fun Γ' => bitwiseMaskShiftWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => bitwiseMaskShiftWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => bitwiseMaskShiftWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => bitwiseMaskShiftWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_2]
    simp only [maxUidExpr] at hmax
    exact (factRel_filter_env (bitwiseMaskShiftWalk_factRel base b (envCleared x Γ) (by omega))).lam
      (.inl (by omega))
  | .Fix f b, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [bitwiseMaskShiftWalk.eq_2]
      simp only [maxUidExpr] at hmax
      have hinner := factRel_filter_env (factRel_filter_env
        (bitwiseMaskShiftWalk_factRel base inner (envCleared x (envCleared f Γ)) (by omega)))
      exact hinner.fix_lam (.inl (by omega)) (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((bitwiseMaskShiftWalk_factRel base f Γ (by omega)).app
      (bitwiseMaskShiftWalk_factRel base a Γ (by omega))).trans
      (bitwiseMaskShiftRewrite_factRel base Γ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨bitwiseMaskShiftWalk_fresh base f Γ env hG (by omega) hf.1,
      bitwiseMaskShiftWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (bitwiseMaskShiftWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (bitwiseMaskShiftWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      bitwiseMaskShiftWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [bitwiseMaskShiftWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (bitwiseMaskShiftWalk base Γ c) :=
      fun c hc => bitwiseMaskShiftWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (bitwiseMaskShiftWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [bitwiseMaskShiftWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [bitwiseMaskShiftWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [bitwiseMaskShiftWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [bitwiseMaskShiftWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra

end BitwiseMaskShiftSoundnessSection

namespace Moist.Verified.BitwiseMaskShiftAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.BitwiseMaskShiftAlgebra

/-- Pass W2-M40 (`simplifyBitwiseMaskShift`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyBitwiseMaskShift_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (simplifyBitwiseMaskShift e) := by
  unfold simplifyBitwiseMaskShift
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (bitwiseMaskShiftWalk_factRel _ _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.BitwiseMaskShiftAlgebra
