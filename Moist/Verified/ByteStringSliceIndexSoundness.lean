import Lean
import Moist.MIR.Optimize.Advanced.ByteStringSliceIndex
import Moist.Verified.ByteListAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of ByteString Slice & Index Simplifications (`simplifyByteSliceIndex`)

Proves `Moist.Verified.ByteStringSliceIndex.simplifyByteSliceIndex_refines :
  MIRCtxRefines e (simplifyByteSliceIndex e)` for every `SemVariant` (`C` and `E`):

1. Soundness of `maxByteStringSize`, `strictlyBoundedByteString`, `boundedByteString`,
   and `knownWord8`.
2. `ByteArray` indexing and slicing lemmas (`get!` on `ConsByteString`/`ReplicateByte`,
   `extract` composition for `SliceByteString`, `extract` shift for `ConsByteString`,
   and `extract` prefix for `AppendByteString`).
3. `FactRel` soundness for all 6 rewrite rules, `byteSliceIndexRewrite` fixpoint loop,
   freshness preservation, and top-level `simplifyByteSliceIndex_refines`.
-/

namespace Moist.Verified.ShapeFacts.ByteStringSliceIndex

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ByteStringSliceIndex
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedString)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (BoundedByteStringValue boundedString_sound cByteStringOk_of_size_le
   replicateByte_bounded sliceByteString_bounded
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg
   lowerTotalExpr_unary_builtin lowerTotalExpr_ternary)

/-! ## Value predicates -/

def MaxByteStringSizeVal (m : Nat) (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ bs.size ≤ m ∧ m ≤ maxBoundByteString

def StrictlyBoundedByteStringVal (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ bs.size ≤ 65535

def Word8Val (v : CekValue) : Prop :=
  ∃ i, v = .VCon (.Integer i) ∧ word8Ok i = true

/-! ## Basic `ByteArray` and `evalBuiltin` helpers -/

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
    (bs.extract s e).size ≤ e - s := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

omit sv in
private theorem byteArray_extract_size_le_self (bs : ByteArray) (s e : Nat) :
    (bs.extract s e).size ≤ bs.size := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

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
private theorem byteArray_extract_ext {a b : ByteArray} {sa ea sb eb : Nat}
    (hsz : (a.extract sa ea).size = (b.extract sb eb).size)
    (hsa : sa ≤ ea) (hea : ea ≤ a.size) (hsb : sb ≤ eb) (heb : eb ≤ b.size)
    (heq : ∀ i, i < (a.extract sa ea).size → a.get! (sa + i) = b.get! (sb + i)) :
    a.extract sa ea = b.extract sb eb := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  apply List.ext_getElem
  · simpa [ByteArray.size] using hsz
  · intro i h1 h2
    have hi1 : i < (a.extract sa ea).size := by simpa [ByteArray.size] using h1
    have hsz1 : (a.extract sa ea).size = ea - sa := byteArray_extract_size_exact a hsa hea
    have hsz2 : (b.extract sb eb).size = eb - sb := byteArray_extract_size_exact b hsb heb
    have hg1 : (a.extract sa ea).data[i] = (a.extract sa ea).get! i :=
      (getElem!_pos (a.extract sa ea).data i h1).symm
    have hg2 : (b.extract sb eb).data[i] = (b.extract sb eb).get! i :=
      (getElem!_pos (b.extract sb eb).data i h2).symm
    rw [Array.getElem_toList, Array.getElem_toList, hg1, hg2,
      byteArray_extract_get! a (by omega) hea, byteArray_extract_get! b (by omega) heb]
    exact heq i hi1

omit sv in
private theorem byteArray_append_singleton_get!_zero (w : UInt8) (bs : ByteArray) :
    (ByteArray.mk #[w] ++ bs).get! 0 = w := by
  have hsz : 0 < (ByteArray.mk #[w] ++ bs).size := by
    rw [byteArray_size_append]; change 0 < 1 + bs.size; omega
  change (ByteArray.mk #[w] ++ bs).data[0]! = w
  rw [getElem!_pos (ByteArray.mk #[w] ++ bs).data 0 hsz]
  have h0 : 0 < (#[w] ++ bs.data).size := by simp [Array.size_append]; omega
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
  rw [getElem!_pos _ (k + 1) hsz, getElem!_pos bs.data k hk]
  have h1 : (#[w] : Array UInt8).size = 1 := rfl
  have hlen : k + 1 < (#[w] ++ bs.data).size := by
    rw [Array.size_append]; change k + 1 < 1 + bs.size; omega
  calc (ByteArray.mk #[w] ++ bs).data[k + 1]
      = (#[w] ++ bs.data)[k + 1] := by simp only [byteArray_data_append]
    _ = bs.data[k] := by
      rw [Array.getElem_append_right (by omega)]
      simp [h1]

omit sv in
private theorem byteArray_replicate_get! (n : Nat) (b : UInt8) {idx : Nat} (h : idx < n) :
    (ByteArray.mk (Array.replicate n b)).get! idx = b := by
  change (ByteArray.mk (Array.replicate n b)).data[idx]! = b
  rw [getElem!_pos _ idx (by simp [h])]
  simp

omit sv in
private theorem byteArray_append_extract_left (a b : ByteArray) {l : Nat} (hl : l ≤ a.size) :
    (a ++ b).extract 0 l = a.extract 0 l := by
  have hsz_ab : l ≤ (a ++ b).size := by rw [byteArray_size_append]; omega
  refine byteArray_extract_ext ?_ (Nat.zero_le l) hsz_ab (Nat.zero_le l) hl ?_
  · rw [byteArray_extract_size_exact (a ++ b) (Nat.zero_le l) hsz_ab,
      byteArray_extract_size_exact a (Nat.zero_le l) hl]
  · intro i hi
    rw [byteArray_extract_size_exact (a ++ b) (Nat.zero_le l) hsz_ab] at hi
    simp only [Nat.zero_add]
    have hia : i < a.size := by omega
    change (a ++ b).data[i]! = a.data[i]!
    have hiab : i < (a ++ b).size := by rw [byteArray_size_append]; omega
    rw [getElem!_pos (a ++ b).data i hiab, getElem!_pos a.data i hia]
    have hlen : i < (a.data ++ b.data).size := by
      rw [Array.size_append]; change i < a.size + b.size; omega
    calc (a ++ b).data[i]
        = (a.data ++ b.data)[i] := by simp only [byteArray_data_append]
      _ = a.data[i] := Array.getElem_append_left hia

omit sv in
private theorem byteArray_extract_compose (bs : ByteArray) (s1 l1 s2 l2 : Nat) :
    ((bs.extract (min s2 bs.size) (min (s2 + l2) bs.size)).extract
        (min s1 (bs.extract (min s2 bs.size) (min (s2 + l2) bs.size)).size)
        (min (s1 + l1) (bs.extract (min s2 bs.size) (min (s2 + l2) bs.size)).size)) =
      bs.extract (min (s2 + s1) bs.size) (min ((s2 + s1) + min l1 (l2 - s1)) bs.size) := by
  let a := min s2 bs.size
  let b := min (s2 + l2) bs.size
  have hab : a ≤ b := by omega
  have hb : b ≤ bs.size := Nat.min_le_right _ _
  have hsz2 : (bs.extract a b).size = b - a := byteArray_extract_size_exact bs hab hb
  let c := min s1 (b - a)
  let d := min (s1 + l1) (b - a)
  have hcd : c ≤ d := by omega
  let sr := min (s2 + s1) bs.size
  let er := min ((s2 + s1) + min l1 (l2 - s1)) bs.size
  have hsr : sr ≤ er := by omega
  have her : er ≤ bs.size := Nat.min_le_right _ _
  have hszL : ((bs.extract a b).extract c d).size = d - c :=
    byteArray_extract_size_exact (bs.extract a b) hcd (by rw [hsz2]; omega)
  have hszR : (bs.extract sr er).size = er - sr := byteArray_extract_size_exact bs hsr her
  have hlenEq : d - c = er - sr := by omega
  rw [show (bs.extract a b).size = b - a from hsz2]
  refine byteArray_extract_ext (by rw [hszL, hszR, hlenEq]) hcd (by rw [hsz2]; omega) hsr her ?_
  intro i hi
  rw [hszL] at hi
  rw [byteArray_extract_get! bs (by omega) hb]
  congr 1; omega

omit sv in
private theorem byteArray_extract_cons (w : UInt8) (bs : ByteArray) {s l : Nat} (hs : 1 ≤ s) :
    ((ByteArray.mk #[w] ++ bs).extract (min s (ByteArray.mk #[w] ++ bs).size)
        (min (s + l) (ByteArray.mk #[w] ++ bs).size)) =
      bs.extract (min (s - 1) bs.size) (min ((s - 1) + l) bs.size) := by
  have hsz_cons : (ByteArray.mk #[w] ++ bs).size = 1 + bs.size := by
    rw [byteArray_size_append]; rfl
  rw [hsz_cons]
  have hsL : min s (1 + bs.size) = 1 + min (s - 1) bs.size := by omega
  have heL : min (s + l) (1 + bs.size) = 1 + min ((s - 1) + l) bs.size := by omega
  rw [hsL, heL]
  let sr := min (s - 1) bs.size
  let er := min ((s - 1) + l) bs.size
  have hsr : sr ≤ er := by omega
  have her : er ≤ bs.size := Nat.min_le_right _ _
  have hszL : ((ByteArray.mk #[w] ++ bs).extract (1 + sr) (1 + er)).size = (1 + er) - (1 + sr) :=
    byteArray_extract_size_exact _ (by omega) (by rw [hsz_cons]; omega)
  have hszR : (bs.extract sr er).size = er - sr := byteArray_extract_size_exact bs hsr her
  refine byteArray_extract_ext (by rw [hszL, hszR]; omega) (by omega)
    (by rw [hsz_cons]; omega) hsr her ?_
  intro i hi
  rw [hszL] at hi
  rw [show 1 + sr + i = (sr + i) + 1 by omega]
  exact byteArray_append_singleton_get!_succ w bs (sr + i) (by omega)

/-! ## Soundness of `maxByteStringSize`, `strictlyBoundedByteString`, `boundedByteString`, `knownWord8` -/

private theorem eval_of_apply_second {b : BuiltinFun} {w₀ wa wf v : CekValue}
    (h2 : valueArity (expectedArgs b) = 2)
    {w₁ : CekValue} (h1 : BuiltinState b (.more .argV (.one .argV)) w₁)
    (happ : Reaches (.ret [.funV w₁] w₀) (.halt wf))
    (rest : Reaches (.ret [.funV wf] wa) (.halt v)) :
    evalBuiltin b [wa, w₀] = some v := by
  obtain ⟨args₀, rfl, hlen₀⟩ := h1
  have hnil : args₀ = [] := by
    cases args₀ with | nil => rfl | cons _ _ => simp [valueArity, h2] at hlen₀
  subst hnil
  have hwf : wf = .VBuiltin b [w₀] (.one .argV) := by
    rcases apply_reaches happ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht; rfl
      · cases ht
  subst hwf
  rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
  · cases imp
  · cases heq
    rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
    · cases ht
    · exact heval

private theorem eval_of_apply_third {b : BuiltinFun} {w₁ w₂ w₃ wf₁ wf₂ v : CekValue}
    (h3 : valueArity (expectedArgs b) = 3)
    {w₀ : CekValue} (h0 : BuiltinState b (.more .argV (.more .argV (.one .argV))) w₀)
    (happ1 : Reaches (.ret [.funV w₀] w₁) (.halt wf₁))
    (happ2 : Reaches (.ret [.funV wf₁] w₂) (.halt wf₂))
    (rest : Reaches (.ret [.funV wf₂] w₃) (.halt v)) :
    evalBuiltin b [w₃, w₂, w₁] = some v := by
  obtain ⟨args₀, rfl, hlen₀⟩ := h0
  have hnil : args₀ = [] := by
    cases args₀ with | nil => rfl | cons _ _ => simp [valueArity, h3] at hlen₀
  subst hnil
  have hwf1 : wf₁ = .VBuiltin b [w₁] (.more .argV (.one .argV)) := by
    rcases apply_reaches happ1 with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht; rfl
      · cases ht
  subst hwf1
  have hwf2 : wf₂ = .VBuiltin b [w₂, w₁] (.one .argV) := by
    rcases apply_reaches happ2 with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht; rfl
      · cases ht
  subst hwf2
  rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
  · cases imp
  · cases heq
    rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
    · cases ht
    · exact heval

omit sv in
private theorem maxSizeAlts_le_bound {fn : Expr → Option Nat}
    (hbound : ∀ a m, fn a = some m → m ≤ maxBoundByteString) :
    ∀ alts m, maxSizeAlts fn alts = some m → m ≤ maxBoundByteString
  | [], _, h => by simp [maxSizeAlts] at h
  | [a], m, h => hbound a m (by simpa [maxSizeAlts] using h)
  | a :: b :: rest, m, h => by
    simp only [maxSizeAlts] at h
    split at h
    · rename_i m1 m2 h1 h2
      cases h
      have hb1 := hbound a m1 h1
      have hb2 := maxSizeAlts_le_bound hbound (b :: rest) m2 h2
      omega
    · cases h

omit sv in
private theorem asReplicateCountLit_eq {e : Expr} {v : Int} (h : asReplicateCountLit e = some v) :
    ∃ ty, e = .Lit (.Integer v, ty) ∧ 0 ≤ v ∧ v ≤ 8192 := by
  unfold asReplicateCountLit at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨_, rfl, hcond.1, hcond.2⟩
    · cases h
  · cases h

omit sv in
private theorem asInt64Lit_eq {e : Expr} {v : Int} (h : asInt64Lit e = some v) :
    ∃ ty, e = .Lit (.Integer v, ty) ∧ int64Ok v = true := by
  unfold asInt64Lit at h
  split at h
  · split at h
    · rename_i hok; cases h; exact ⟨_, rfl, hok⟩
    · cases h
  · cases h

omit sv in
theorem maxByteStringSize_le_bound :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) (m : Nat),
      maxByteStringSize n Γ e = some m → m ≤ maxBoundByteString
  | 0, _, _, _, h => by simp [maxByteStringSize] at h
  | n + 1, Γ, e, m, h => by
    cases e with
    | Lit l =>
      obtain ⟨c, ty⟩ := l
      cases c <;> simp [maxByteStringSize] at h
      rw [← h.2]; exact h.1
    | Var x =>
      simp only [maxByteStringSize] at h
      split at h
      · exact maxByteStringSize_le_bound n Γ _ m h
      · cases h
    | Case _ alts =>
      simp only [maxByteStringSize] at h
      exact maxSizeAlts_le_bound (fun a ma ha => maxByteStringSize_le_bound n Γ a ma ha) alts m h
    | App f a =>
      simp only [maxByteStringSize] at h
      split at h
      · rename_i countLit _
        cases hcnt : asReplicateCountLit countLit with
        | none => rw [hcnt] at h; cases h
        | some cnt =>
          rw [hcnt] at h; cases h
          obtain ⟨_, _, h0, h8⟩ := asReplicateCountLit_eq hcnt
          simp [maxBoundByteString]; omega
      · rename_i _ lenLit _
        cases hlen : asInt64Lit lenLit with
        | none => rw [hlen] at h; cases h
        | some len =>
          rw [hlen] at h
          dsimp only at h
          by_cases hle : len ≤ Int.ofNat maxBoundByteString
          · rw [if_pos hle] at h; cases h
            simp only [maxBoundByteString] at hle ⊢
            change len ≤ (65536 : Int) at hle
            omega
          · rw [if_neg hle] at h; cases h
      · cases hm : maxByteStringSize n Γ a with
        | none => rw [hm] at h; cases h
        | some k =>
          rw [hm] at h; dsimp only at h
          by_cases hk : k + 1 ≤ maxBoundByteString
          · rw [if_pos hk] at h; cases h; exact hk
          · rw [if_neg hk] at h; cases h
      · rename_i left _
        cases h1 : maxByteStringSize n Γ left with
        | none => rw [h1] at h; cases h
        | some k1 =>
          cases h2 : maxByteStringSize n Γ a with
          | none => rw [h1, h2] at h; cases h
          | some k2 =>
            rw [h1, h2] at h; dsimp only at h
            by_cases hk : k1 + k2 ≤ maxBoundByteString
            · rw [if_pos hk] at h; cases h; exact hk
            · rw [if_neg hk] at h; cases h
      · cases h
    | _ => simp [maxByteStringSize] at h

omit sv in
private theorem maxSizeAlts_mem_le (fn : Expr → Option Nat) :
    ∀ alts m, maxSizeAlts fn alts = some m → ∀ a ∈ alts, ∃ k, fn a = some k ∧ k ≤ m
  | [], _, h => by simp [maxSizeAlts] at h
  | [a], m, h => by
    simp only [maxSizeAlts] at h
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨m, h, Nat.le_refl _⟩
  | a :: b :: rest, m, h => by
    simp only [maxSizeAlts] at h
    cases h1 : fn a with
    | none => rw [h1] at h; cases h
    | some m1 =>
      cases h2 : maxSizeAlts fn (b :: rest) with
      | none => rw [h1, h2] at h; cases h
      | some m2 =>
        rw [h1, h2] at h; cases h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨m1, h1, Nat.le_max_left m1 m2⟩
        · obtain ⟨k, hk, hkm2⟩ := maxSizeAlts_mem_le fn (b :: rest) m2 h2 x hx'
          exact ⟨k, hk, Nat.le_trans hkm2 (Nat.le_max_right m1 m2)⟩

private theorem consByteString_size_bound {bs : ByteArray} {ww v : CekValue}
    (h : evalBuiltin .ConsByteString [.VCon (.ByteString bs), ww] = some v) :
    ∃ bs', v = .VCon (.ByteString bs') ∧ bs'.size = 1 + bs.size := by
  cases ww with
  | VCon c =>
    rw [show [CekValue.VCon (.ByteString bs), .VCon c] =
        [Const.ByteString bs, c].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl] at h
    cases c <;> (try cases h)
    dsimp [evalBuiltinConst] at h
    split at h
    · cases h
      exact ⟨_, rfl, by rw [byteArray_size_append]; rfl⟩
    · cases h
  | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at h

private theorem replicateByte_size_bound {cnt : Int} {wb v : CekValue}
    (h : evalBuiltin .ReplicateByte [wb, .VCon (.Integer cnt)] = some v) :
    ∃ bs, v = .VCon (.ByteString bs) ∧ bs.size = cnt.toNat := by
  cases wb with
  | VCon c =>
    rw [show [CekValue.VCon c, .VCon (.Integer cnt)] =
        [c, .Integer cnt].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl] at h
    cases c <;> (try cases h)
    dsimp [evalBuiltinConst] at h
    split at h
    · cases h
    · cases h
      exact ⟨_, rfl, by simp [ByteArray.size, Array.size_replicate]⟩
  | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at h

private theorem sliceByteString_size_bound {len : Int} {wa ws v : CekValue}
    (h : evalBuiltin .SliceByteString [wa, .VCon (.Integer len), ws] = some v) :
    ∃ bs, v = .VCon (.ByteString bs) ∧ bs.size ≤ len.toNat := by
  cases wa with
  | VCon ca =>
    cases ws with
    | VCon cs =>
      rw [show [CekValue.VCon ca, .VCon (.Integer len), .VCon cs] =
          [ca, .Integer len, cs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl] at h
      cases ca <;> (try cases h)
      cases cs <;> (try cases h)
      dsimp [evalBuiltinConst] at h
      split at h
      · cases h
        have hsz := byteArray_extract_size_le ‹ByteArray›
          (min (if ‹Int› < 0 then 0 else ‹Int›.toNat) ‹ByteArray›.size)
          (min ((if ‹Int› < 0 then 0 else ‹Int›.toNat) + (if len < 0 then 0 else len.toNat))
            ‹ByteArray›.size)
        have hlenN : (if len < 0 then 0 else len.toNat) = len.toNat := by split <;> omega
        rw [hlenN] at hsz ⊢
        exact ⟨_, rfl, by omega⟩
      · cases h
    | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at h
  | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at h

variable {P : List VarId → CekEnv → Expr → CekValue → Prop}

theorem maxByteStringSize_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) (m : Nat) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      maxByteStringSize n Γ e = some m → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → MaxByteStringSizeVal m v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e m env ρ t v h; simp [maxByteStringSize] at h
  | succ n ih =>
    intro Γ e m env ρ t v h hfacts hd hfresh hlow hv
    have hmBound : m ≤ maxBoundByteString := maxByteStringSize_le_bound (n + 1) Γ e m h
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [maxByteStringSize] at h
      exact ⟨_, rfl, Nat.le_of_eq h.2, hmBound⟩
    | Var x =>
      simp only [maxByteStringSize] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 m h hfacts' hd' hfr' ht' hv'
    | Case s alts =>
      simp only [maxByteStringSize] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      have hmemFresh : ∀ a ∈ alts, freshIn env a = true := by
        intro a ha
        have hfl := hfresh.2
        rw [freshInList_iff] at hfl
        exact hfl a ha
      have hAlts := maxSizeAlts_mem_le (maxByteStringSize n Γ) alts m h
      refine case_result (MaxByteStringSizeVal m) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨k, hfn, hkm⟩ := hAlts a ha
      obtain ⟨bs, rfl, hsz, _⟩ := ih Γ a k hfn hfacts hd (hmemFresh a ha) hlowa hw
      exact ⟨_, rfl, ⟨bs, rfl, Nat.le_trans hsz hkm, hmBound⟩⟩
    | App f a =>
      simp only [maxByteStringSize] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hres : resolveHead n Γ f with
      | App g1 a1 =>
        rw [hres] at h
        cases g1 with
        | Builtin b =>
          cases b <;> try (simp at h; done)
          · -- AppendByteString
            dsimp only at h
            cases h1 : maxByteStringSize n Γ a1 with
            | none => rw [h1] at h; cases h
            | some k1 =>
              cases h2 : maxByteStringSize n Γ a with
              | none => rw [h1, h2] at h; cases h
              | some k2 =>
                rw [h1, h2] at h; dsimp only at h
                by_cases hsum : k1 + k2 ≤ maxBoundByteString
                · rw [if_pos hsum] at h; cases h
                  obtain ⟨k, m1, e₁, t₁, ta1, w₁, wa1, _, _, hres₁, ht₁, hta1, hw₁, hwa1,
                    happ, _, hfa1, hfacts', hd'⟩ :=
                    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
                  have hbp : builtinProtocolAfterSuccess (resolveHead m1 Γ e₁) =
                      some (.AppendByteString, .more .argV (.one .argV)) := by
                    rw [hres₁]; rfl
                  have hstate₁ := resolveHead_protocol hProd m1 Γ e₁ hbp hfacts' hd' ht₁ hw₁
                  have heval := eval_of_apply_second rfl hstate₁ happ rest
                  obtain ⟨bs1, rfl, hsz1, _⟩ := ih Γ a1 k1 h1 hfacts' hd' hfa1 hta1 hwa1
                  obtain ⟨bs2, rfl, hsz2, _⟩ := ih Γ a k2 h2 hfacts hd hfresh.2 hta hwa
                  rw [show [CekValue.VCon (.ByteString bs2), .VCon (.ByteString bs1)] =
                      [Const.ByteString bs2, .ByteString bs1].map CekValue.VCon from rfl,
                    evalBuiltin_consts _ _ rfl] at heval
                  dsimp [evalBuiltinConst] at heval
                  split at heval
                  · cases heval
                    refine ⟨bs1 ++ bs2, rfl, ?_, hmBound⟩
                    rw [byteArray_size_append]; omega
                  · cases heval
                · rw [if_neg hsum] at h; cases h
          · -- ConsByteString
            dsimp only at h
            cases h2 : maxByteStringSize n Γ a with
            | none => rw [h2] at h; cases h
            | some k2 =>
              rw [h2] at h; dsimp only at h
              by_cases hsum : k2 + 1 ≤ maxBoundByteString
              · rw [if_pos hsum] at h; cases h
                obtain ⟨k, m1, e₁, t₁, ta1, w₁, wa1, _, _, hres₁, ht₁, _, hw₁, _,
                  happ, _, _, hfacts', hd'⟩ :=
                  resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
                have hbp : builtinProtocolAfterSuccess (resolveHead m1 Γ e₁) =
                    some (.ConsByteString, .more .argV (.one .argV)) := by
                  rw [hres₁]; rfl
                have hstate₁ := resolveHead_protocol hProd m1 Γ e₁ hbp hfacts' hd' ht₁ hw₁
                have heval := eval_of_apply_second rfl hstate₁ happ rest
                obtain ⟨bs2, rfl, hsz2, _⟩ := ih Γ a k2 h2 hfacts hd hfresh.2 hta hwa
                obtain ⟨bs', rfl, hsz'⟩ := consByteString_size_bound heval
                exact ⟨bs', rfl, by omega, hmBound⟩
              · rw [if_neg hsum] at h; cases h
          · -- ReplicateByte
            dsimp only at h
            cases hn : asReplicateCountLit a1 with
            | none => rw [hn] at h; cases h
            | some cnt =>
              rw [hn] at h; cases h
              obtain ⟨ty, ha1Eq, _, _⟩ := asReplicateCountLit_eq hn
              subst ha1Eq
              obtain ⟨k, m1, e₁, t₁, ta1, w₁, wa1, _, _, hres₁, ht₁, hta1, hw₁, hwa1,
                happ, _, _, hfacts', hd'⟩ :=
                resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
              have hbp : builtinProtocolAfterSuccess (resolveHead m1 Γ e₁) =
                  some (.ReplicateByte, .more .argV (.one .argV)) := by
                rw [hres₁]; rfl
              have hstate₁ := resolveHead_protocol hProd m1 Γ e₁ hbp hfacts' hd' ht₁ hw₁
              have heval := eval_of_apply_second rfl hstate₁ happ rest
              rw [lowerTotalExpr_lit] at hta1; cases hta1
              rw [halts_constant hwa1] at heval
              obtain ⟨bs, rfl, hsz⟩ := replicateByte_size_bound heval
              exact ⟨bs, rfl, Nat.le_of_eq hsz, hmBound⟩
        | App g2 a2 =>
          cases g2 with
          | Builtin b =>
            cases b <;> try (simp at h; done)
            -- SliceByteString
            dsimp only at h
            cases hl : asInt64Lit a1 with
            | none => rw [hl] at h; cases h
            | some len =>
              rw [hl] at h; dsimp only at h
              by_cases hle : len ≤ Int.ofNat maxBoundByteString
              · rw [if_pos hle] at h; cases h
                obtain ⟨ty, ha1Eq, _⟩ := asInt64Lit_eq hl
                subst ha1Eq
                obtain ⟨k, m1, e₁, t₁, ta1, w₁, wa1, _, _, hres₁, ht₁, hta1, hw₁, hwa1,
                  happ, hfe1, _, hfacts', hd'⟩ :=
                  resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
                obtain ⟨k0, m0, e₀, t₀, ta2, w₀, wa2, _, _, hres₀, ht₀, hta2, hw₀, hwa2,
                  happ₀, _, _, hfacts0, hd0⟩ :=
                  resolveHead_app_unfold hP m1 Γ e₁ hres₁ hfacts' hd' hfe1 ht₁ hw₁
                have hbp0 : builtinProtocolAfterSuccess (resolveHead m0 Γ e₀) =
                    some (.SliceByteString, .more .argV (.more .argV (.one .argV))) := by
                  rw [hres₀]; rfl
                have hstate₀ := resolveHead_protocol hProd m0 Γ e₀ hbp0 hfacts0 hd0 ht₀ hw₀
                have heval3 := eval_of_apply_third rfl hstate₀ happ₀ happ rest
                rw [lowerTotalExpr_lit] at hta1; cases hta1
                rw [halts_constant hwa1] at heval3
                obtain ⟨bs, rfl, hsz⟩ := sliceByteString_size_bound heval3
                exact ⟨bs, rfl, hsz, hmBound⟩
              · rw [if_neg hle] at h; cases h
          | _ => dsimp only at h; cases h
        | _ => dsimp only at h; cases h
      | _ => rw [hres] at h; dsimp only at h; cases h
    | _ => simp [maxByteStringSize] at h

theorem strictlyBoundedByteString_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (h : strictlyBoundedByteString n Γ e = true) (hfacts : FactsHold P Γ env ρ)
    (hd : EnvDistinct env) (hfresh : freshIn env e = true)
    (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    StrictlyBoundedByteStringVal v := by
  unfold strictlyBoundedByteString at h
  cases hm : maxByteStringSize n Γ e with
  | none => rw [hm] at h; cases h
  | some m =>
    rw [hm] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨bs, rfl, hsz, _⟩ := maxByteStringSize_sound hP n Γ e m hm hfacts hd hfresh hlow hv
    exact ⟨bs, rfl, Nat.le_trans hsz h⟩

theorem boundedByteString_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      BoundedByteStringValue sv v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    simp only [boundedByteString, Bool.or_eq_true] at h
    rcases h with hm | h
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hm
      obtain ⟨bs, rfl, hsz, hmB⟩ := maxByteStringSize_sound hP (n + 1) Γ e m hm hfacts hd hfresh hlow hv
      exact ⟨bs, rfl, cByteStringOk_of_size_le sv bs (Nat.le_trans hsz hmB)⟩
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
        simp only [Bool.or_eq_true] at h
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
        rcases h with h1 | h2
        · cases hres : resolveHead n Γ f <;> simp [hres] at h1
          rename_i b'
          cases b' <;> simp at h1
          have hwf' := resolveHead_forced_halts n Γ f hres (b := .EncodeUtf8) (rem := .one .argV) rfl
            (hfacts.mono hProd) hd htf
          rw [halts_unique hwf hwf'] at rest
          obtain ⟨s, rfl, hs⟩ := boundedString_sound hProd n Γ a h1 hfacts hd hta hwa
          rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
          · cases imp
          · cases heq
            rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
            · cases ht
            · rw [show [CekValue.VCon (.String s)] = [Const.String s].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              dsimp [evalBuiltinConst] at heval
              cases heval
              refine ⟨s.toUTF8, rfl, cByteStringOk_of_size_le sv _ ?_⟩
              rw [String.size_toUTF8]
              exact hs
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
            have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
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
              obtain ⟨bs, rfl, hok⟩ := replicateByte_bounded hc
              exact ⟨bs, rfl, hok⟩
            · rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
              rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
              cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
              obtain ⟨bs, rfl, hok⟩ := sliceByteString_bounded hc
              exact ⟨bs, rfl, hok⟩
      | Case s alts =>
        dsimp only at h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨_, hall⟩ := h
        obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
        refine case_result (BoundedByteStringValue sv) hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        have hfa : freshIn env a = true := by
          have hfl := hfresh.2
          rw [freshInList_iff] at hfl
          exact hfl a ha
        obtain ⟨bs, rfl, hok⟩ := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
        exact ⟨_, rfl, ⟨bs, rfl, hok⟩⟩
      | _ => simp at h

private theorem evalBuiltinConst_trace (cs : List Const) :
    evalBuiltinConst .Trace cs = none := rfl

private theorem evalBuiltin_trace_eq (wa msg v : CekValue)
    (h : evalBuiltin .Trace [wa, msg] = some v) : v = wa := by
  unfold evalBuiltin at h
  cases hpt : evalBuiltinPassThrough .Trace [wa, msg] with
  | some r =>
    rw [hpt] at h
    cases h
    cases msg with
    | VCon c =>
      cases c <;> simp [evalBuiltinPassThrough] at hpt
      exact hpt.symm
    | _ => simp [evalBuiltinPassThrough] at hpt
  | none =>
    rw [hpt] at h
    cases hex : extractConsts [wa, msg] with
    | none => rw [hex] at h; cases h
    | some cs => rw [hex] at h; dsimp only at h; rw [evalBuiltinConst_trace cs] at h; cases h

theorem knownWord8_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownWord8 n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → Word8Val v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownWord8] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [knownWord8] at h
      exact ⟨_, rfl, h⟩
    | Var x =>
      simp only [knownWord8] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | App f a =>
      simp only [knownWord8] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        simp only [Option.any_some, Bool.and_eq_true, Bool.or_eq_true] at h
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
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        rcases hb with hb | hb
        · have hbe : b = .IndexByteString := by cases b <;> first | rfl | cases hb
          subst hbe
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .IndexByteString) = 2 from rfl] at hlen
          rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
          cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
          obtain rfl := eq_of_ite_some hc
          refine ⟨_, rfl, ?_⟩
          have hlt := UInt8.toNat_lt (ByteArray.get! ‹ByteArray› ‹Int›.toNat)
          simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_coe]
          omega
        · have hbe : b = .Trace := by cases b <;> first | rfl | cases hb.1
          subst hbe
          have ha_w8 := hb.2
          rw [show valueArity (expectedArgs .Trace) = 2 from rfl] at hlen
          rcases args with _ | ⟨msg, _ | ⟨z, _⟩⟩ <;> simp at hlen
          obtain rfl := evalBuiltin_trace_eq wa msg v heval
          exact ih Γ a ha_w8 hfacts hd hta hwa
    | Case s alts =>
      simp only [knownWord8, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result Word8Val hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hok⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hok⟩⟩
    | _ => simp [knownWord8] at h

/-! ## Lowering helpers -/

omit sv in
private theorem lowerTotalExpr_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Builtin b) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Builtin b) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, ht₁, rfl⟩ := lowerTotalExpr_unary_builtin htf
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

/-! ## Builtin evaluation lemmas for all 6 rules -/

theorem eval_indexByteString_cons_zero {w : Int} {bs : ByteArray}
    (hw : word8Ok w = true) (hbs : bs.size ≤ 65535) :
    ∃ bs',
      evalBuiltin .ConsByteString [.VCon (.ByteString bs), .VCon (.Integer w)] =
        some (.VCon (.ByteString bs')) ∧
      evalBuiltin .IndexByteString [.VCon (.Integer 0), .VCon (.ByteString bs')] =
        some (.VCon (.Integer w)) := by
  have hok : cByteStringOk sv bs = true :=
    cByteStringOk_of_size_le sv bs (by simp [maxBoundByteString]; omega)
  let bs' := ByteArray.mk #[w.toNat.toUInt8] ++ bs
  have hsz' : bs'.size = 1 + bs.size := by simp [bs', byteArray_size_append]; rfl
  have hok' : cByteStringOk sv bs' = true :=
    cByteStringOk_of_size_le sv bs' (by simp [maxBoundByteString]; omega)
  refine ⟨bs', ?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer w)] =
        [Const.ByteString bs, .Integer w].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos (by simp [hw, hok])]; rfl
  · rw [show [CekValue.VCon (.Integer 0), .VCon (.ByteString bs')] =
        [Const.Integer 0, .ByteString bs'].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hlt0 : (0 : Int) < (bs'.size : Int) := by omega
    have hcond : (cByteStringOk sv bs' && int64Ok 0 && decide (0 ≤ (0 : Int)) &&
        decide ((0 : Int) < (bs'.size : Int))) = true := by
      simp only [hok', Bool.true_and, show int64Ok 0 = true from rfl, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨Int.le_refl _, hlt0⟩
    rw [if_pos hcond]
    simp only [bs', byteArray_append_singleton_get!_zero]
    simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hnat : (w.toNat.toUInt8).toNat = w.toNat := by
      change (UInt8.ofNat w.toNat).toNat = w.toNat
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by change w.toNat < 256; omega)]
    rw [hnat]
    change Option.map CekValue.VCon (some (Const.Integer (w.toNat : Int))) = _
    rw [show (w.toNat : Int) = w by omega]
    rfl

theorem eval_indexByteString_cons_succ {w k : Int} {bs : ByteArray}
    (hw : word8Ok w = true) (hk0 : 0 < k) (hk : int64Ok k = true) (hbs : bs.size ≤ 65535) :
    ∃ bs',
      evalBuiltin .ConsByteString [.VCon (.ByteString bs), .VCon (.Integer w)] =
        some (.VCon (.ByteString bs')) ∧
      evalBuiltin .IndexByteString [.VCon (.Integer k), .VCon (.ByteString bs')] =
        evalBuiltin .IndexByteString [.VCon (.Integer (k - 1)), .VCon (.ByteString bs)] := by
  have hok : cByteStringOk sv bs = true :=
    cByteStringOk_of_size_le sv bs (by simp [maxBoundByteString]; omega)
  let bs' := ByteArray.mk #[w.toNat.toUInt8] ++ bs
  have hsz' : bs'.size = 1 + bs.size := by simp [bs', byteArray_size_append]; rfl
  have hok' : cByteStringOk sv bs' = true :=
    cByteStringOk_of_size_le sv bs' (by simp [maxBoundByteString]; omega)
  have hk1 : int64Ok (k - 1) = true := by
    simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hk ⊢; omega
  refine ⟨bs', ?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer w)] =
        [Const.ByteString bs, .Integer w].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos (by simp [hw, hok])]; rfl
  · rw [show [CekValue.VCon (.Integer k), .VCon (.ByteString bs')] =
        [Const.Integer k, .ByteString bs'].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    rw [show [CekValue.VCon (.Integer (k - 1)), .VCon (.ByteString bs)] =
        [Const.Integer (k - 1), .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    simp only [hok', hk, hok, hk1, Bool.true_and]
    have hsz'_coe : (bs'.size : Int) = 1 + (bs.size : Int) := by omega
    by_cases hlt : k - 1 < (bs.size : Int)
    · have hlt' : k < (bs'.size : Int) := by omega
      have hge1 : 0 ≤ k := by omega
      have hge2 : 0 ≤ k - 1 := by omega
      simp only [decide_eq_true hlt', decide_eq_true hlt, decide_eq_true hge1, decide_eq_true hge2,
        Bool.and_true, ↓reduceIte]
      have htoNat : k.toNat = (k - 1).toNat + 1 := by omega
      have hkNat : (k - 1).toNat < bs.size := by omega
      rw [htoNat, byteArray_append_singleton_get!_succ _ bs (k - 1).toNat hkNat]
    · have hlt' : ¬ (k < (bs'.size : Int)) := by omega
      simp [hlt', hlt]

theorem eval_indexByteString_replicate {n b idx : Int}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hidx0 : 0 ≤ idx) (hidxn : idx < n) (hb : word8Ok b = true) :
    ∃ bs,
      evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] =
        some (.VCon (.ByteString bs)) ∧
      evalBuiltin .IndexByteString [.VCon (.Integer idx), .VCon (.ByteString bs)] =
        some (.VCon (.Integer b)) := by
  let bs := ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)
  have hok : cByteStringOk sv bs = true := by
    apply cByteStringOk_of_size_le
    simp only [bs, ByteArray.size, Array.size_replicate, maxBoundByteString]; omega
  have hidxOk : int64Ok idx = true := by
    simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq]; omega
  refine ⟨bs, ?_, ?_⟩
  · rw [show [CekValue.VCon (.Integer b), .VCon (.Integer n)] =
        [Const.Integer b, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok b) = false := by
      simp [hb]; omega
    rw [if_neg (by simp [hcond])]; rfl
  · rw [show [CekValue.VCon (.Integer idx), .VCon (.ByteString bs)] =
        [Const.Integer idx, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hsz : bs.size = n.toNat := by simp [bs, ByteArray.size]
    have hltIdx : idx < (bs.size : Int) := by omega
    have hcond : (cByteStringOk sv bs && int64Ok idx && decide (0 ≤ idx) &&
        decide (idx < (bs.size : Int))) = true := by
      simp only [hok, hidxOk, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hidx0, hltIdx⟩
    rw [if_pos hcond]
    rw [byteArray_replicate_get! n.toNat b.toNat.toUInt8 (by omega)]
    simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hnat : (b.toNat.toUInt8).toNat = b.toNat := by
      change (UInt8.ofNat b.toNat).toNat = b.toNat
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by change b.toNat < 256; omega)]
    rw [hnat]
    change Option.map CekValue.VCon (some (Const.Integer (b.toNat : Int))) = _
    rw [show (b.toNat : Int) = b by omega]
    rfl

theorem eval_sliceByteString_compose {s1 l1 s2 l2 : Int} {bs : ByteArray}
    (hs1_nn : 0 ≤ s1) (hl1_nn : 0 ≤ l1) (hs2_nn : 0 ≤ s2) (hl2_nn : 0 ≤ l2)
    (hs1 : int64Ok s1 = true) (hl1 : int64Ok l1 = true)
    (hs2 : int64Ok s2 = true) (hl2 : int64Ok l2 = true)
    (hs12 : int64Ok (s2 + s1) = true) (hok : cByteStringOk sv bs = true) :
    ∃ bs2 res,
      evalBuiltin .SliceByteString [.VCon (.ByteString bs), .VCon (.Integer l2), .VCon (.Integer s2)] =
        some (.VCon (.ByteString bs2)) ∧
      evalBuiltin .SliceByteString [.VCon (.ByteString bs2), .VCon (.Integer l1), .VCon (.Integer s1)] =
        some (.VCon (.ByteString res)) ∧
      evalBuiltin .SliceByteString [.VCon (.ByteString bs),
          .VCon (.Integer (min l1 (max 0 (l2 - s1)))), .VCon (.Integer (s2 + s1))] =
        some (.VCon (.ByteString res)) := by
  have hl_ok : int64Ok (min l1 (max 0 (l2 - s1))) = true := by
    simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hl1 hl2 ⊢
    omega
  let bs2 := bs.extract (min s2.toNat bs.size) (min (s2.toNat + l2.toNat) bs.size)
  let res := bs.extract (min (s2 + s1).toNat bs.size)
    (min ((s2 + s1).toNat + (min l1 (max 0 (l2 - s1))).toNat) bs.size)
  have hok2 : cByteStringOk sv bs2 = true := by
    cases sv
    · rfl
    · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hok ⊢
      exact Nat.le_trans (byteArray_extract_size_le_self _ _ _) hok
  have hs2_lt : ¬ (s2 < 0) := by omega
  have hl2_lt : ¬ (l2 < 0) := by omega
  have hs1_lt : ¬ (s1 < 0) := by omega
  have hl1_lt : ¬ (l1 < 0) := by omega
  have hs12_lt : ¬ (s2 + s1 < 0) := by omega
  have hl'_lt : ¬ (min l1 (max 0 (l2 - s1)) < 0) := by omega
  refine ⟨bs2, res, ?_, ?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer l2), .VCon (.Integer s2)] =
        [Const.ByteString bs, .Integer l2, .Integer s2].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hs2, hl2, hok])]
    simp only [hs2_lt, hl2_lt, ↓reduceIte]
    rfl
  · rw [show [CekValue.VCon (.ByteString bs2), .VCon (.Integer l1), .VCon (.Integer s1)] =
        [Const.ByteString bs2, .Integer l1, .Integer s1].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hs1, hl1, hok2])]
    simp only [hs1_lt, hl1_lt, ↓reduceIte]
    have hcomp := byteArray_extract_compose bs s1.toNat l1.toNat s2.toNat l2.toNat
    have hs12_eq : (s2 + s1).toNat = s2.toNat + s1.toNat := by omega
    have hl'_eq : (min l1 (max 0 (l2 - s1))).toNat = min l1.toNat (l2.toNat - s1.toNat) := by omega
    have hinner : bs2.extract (min s1.toNat bs2.size) (min (s1.toNat + l1.toNat) bs2.size) = res := by
      dsimp only [bs2, res]
      rw [hs12_eq, hl'_eq]
      exact hcomp
    change Option.map CekValue.VCon (some (Const.ByteString _)) =
      some (CekValue.VCon (Const.ByteString res))
    rw [hinner]; rfl
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer (min l1 (max 0 (l2 - s1)))),
          .VCon (.Integer (s2 + s1))] =
        [Const.ByteString bs, .Integer (min l1 (max 0 (l2 - s1))), .Integer (s2 + s1)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hs12, hl_ok, hok])]
    simp only [hs12_lt, hl'_lt, ↓reduceIte]
    rfl

theorem eval_sliceByteString_cons {s len w : Int} {bs : ByteArray}
    (hs1 : 1 ≤ s) (hs : int64Ok s = true) (hlen : int64Ok len = true)
    (hw : word8Ok w = true) (hbs : bs.size ≤ 65535) :
    ∃ bs' res,
      evalBuiltin .ConsByteString [.VCon (.ByteString bs), .VCon (.Integer w)] =
        some (.VCon (.ByteString bs')) ∧
      evalBuiltin .SliceByteString [.VCon (.ByteString bs'), .VCon (.Integer len), .VCon (.Integer s)] =
        some (.VCon (.ByteString res)) ∧
      evalBuiltin .SliceByteString [.VCon (.ByteString bs), .VCon (.Integer len), .VCon (.Integer (s - 1))] =
        some (.VCon (.ByteString res)) := by
  have hok : cByteStringOk sv bs = true :=
    cByteStringOk_of_size_le sv bs (by simp [maxBoundByteString]; omega)
  let bs' := ByteArray.mk #[w.toNat.toUInt8] ++ bs
  have hsz' : bs'.size = 1 + bs.size := by simp [bs', byteArray_size_append]; rfl
  have hok' : cByteStringOk sv bs' = true :=
    cByteStringOk_of_size_le sv bs' (by simp [maxBoundByteString]; omega)
  have hs_sub : int64Ok (s - 1) = true := by
    simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢; omega
  let lenN := if len < 0 then 0 else len.toNat
  let res := bs.extract (min (s - 1).toNat bs.size) (min ((s - 1).toNat + lenN) bs.size)
  have hs_lt : ¬ (s < 0) := by omega
  have hsub_lt : ¬ (s - 1 < 0) := by omega
  refine ⟨bs', res, ?_, ?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer w)] =
        [Const.ByteString bs, .Integer w].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos (by simp [hw, hok])]; rfl
  · rw [show [CekValue.VCon (.ByteString bs'), .VCon (.Integer len), .VCon (.Integer s)] =
        [Const.ByteString bs', .Integer len, .Integer s].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos (by simp [hs, hlen, hok'])]
    simp only [hs_lt, ↓reduceIte]
    have hcons := byteArray_extract_cons w.toNat.toUInt8 bs (s := s.toNat) (l := lenN) (by omega)
    have hsub_eq : s.toNat - 1 = (s - 1).toNat := by omega
    rw [hsub_eq] at hcons
    have hinner : bs'.extract (min s.toNat bs'.size) (min (s.toNat + lenN) bs'.size) = res :=
      hcons
    change Option.map CekValue.VCon (some (Const.ByteString _)) =
      some (CekValue.VCon (Const.ByteString res))
    rw [hinner]; rfl
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer len), .VCon (.Integer (s - 1))] =
        [Const.ByteString bs, .Integer len, .Integer (s - 1)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos (by simp [hs_sub, hlen, hok])]
    simp only [hsub_lt, ↓reduceIte]
    rfl

theorem eval_sliceByteString_append_left {len : Int} {a b : ByteArray}
    (hl0 : 0 ≤ len) (hl : int64Ok len = true) (hle : len ≤ Int.ofNat a.size)
    (hsum : a.size + b.size ≤ maxBoundByteString) :
    evalBuiltin .AppendByteString [.VCon (.ByteString b), .VCon (.ByteString a)] =
        some (.VCon (.ByteString (a ++ b))) ∧
      evalBuiltin .SliceByteString
          [.VCon (.ByteString (a ++ b)), .VCon (.Integer len), .VCon (.Integer 0)] =
        some (.VCon (.ByteString (a.extract 0 len.toNat))) := by
  have hoka : cByteStringOk sv a = true := cByteStringOk_of_size_le sv a (by omega)
  have hokb : cByteStringOk sv b = true := cByteStringOk_of_size_le sv b (by omega)
  have hokab : cByteStringOk sv (a ++ b) = true :=
    cByteStringOk_of_size_le sv (a ++ b) (by rw [byteArray_size_append]; omega)
  refine ⟨?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString b), .VCon (.ByteString a)] =
        [Const.ByteString b, .ByteString a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [if_pos (by simp [hoka, hokb])]; rfl
  · rw [show [CekValue.VCon (.ByteString (a ++ b)), .VCon (.Integer len), .VCon (.Integer 0)] =
        [Const.ByteString (a ++ b), .Integer len, .Integer 0].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [show int64Ok 0 = true from rfl, hl, hokab])]
    have hl_lt : ¬ (len < 0) := by omega
    simp only [hl_lt, ↓reduceIte, Nat.zero_add, Nat.zero_min]
    have hlen_le_a : len.toNat ≤ a.size := by
      change len ≤ (a.size : Int) at hle; omega
    have hmin : min len.toNat (a ++ b).size = len.toNat := by
      rw [byteArray_size_append]; exact Nat.min_eq_left (by omega)
    change Option.map CekValue.VCon (some (Const.ByteString _)) = _
    rw [hmin, byteArray_append_extract_left a b hlen_le_a]
    rfl

/-! ## `FactRel` proofs for all 6 rewrite rules -/

/-- Rule 1: `IndexByteString (ConsByteString w bs) 0 ⟶ w`
    when `knownWord8 64 Γ w`, `strictlyBoundedByteString 64 Γ bs`, `totalWithFacts 64 Γ bs`, `semanticTraceFree bs`. -/
theorem indexCons_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w bs : Expr} {ty0 : BuiltinType}
    (hw : knownWord8 64 Γ w = true) (hbs : strictlyBoundedByteString 64 Γ bs = true)
    (htot : totalWithFacts 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .IndexByteString)
        (.App (.App (.Builtin .ConsByteString) w) bs)) (.Lit (.Integer 0, ty0)))
      w := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.1.2.2
  obtain ⟨tcons, t0, htcons, ht0, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tw, tbs, htw, htbs, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  refine ⟨tw, htw, ?_⟩
  intro ρ π henv _ _ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .IndexByteString)
        (.Apply (.Apply (.Builtin .ConsByteString) tw) tbs)) (.Constant (.Integer 0, ty0))))
      (.compute (.funV (.VBuiltin .ConsByteString [] (.more .argV (.one .argV))) ::
        .arg tbs ρ :: .funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer 0, ty0)) ρ :: π) ρ tw) :=
    reaches_of_steps 8 rfl
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vw hvw
  obtain ⟨iw, rfl, hwok⟩ := knownWord8_sound PF_produces 64 Γ w hw hF hd htw hvw
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htot hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hsz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ bs hbs hF hd hfbs htbs hvbs
  obtain ⟨ba', hcons, hidx⟩ := eval_indexByteString_cons_zero hwok hsz
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .ConsByteString [] (.more .argV (.one .argV))) ::
        .arg tbs ρ :: .funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer 0, ty0)) ρ :: π) (.VCon (.Integer iw)))
      (.ret π (.VCon (.Integer iw))) := by
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl hidx
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- Rule 2: `IndexByteString (ConsByteString w bs) k ⟶ IndexByteString bs (k - 1)`
    when `0 < k`, `int64Ok k`, `knownWord8 64 Γ w`, `totalWithFacts 64 Γ w`,
    `strictlyBoundedByteString 64 Γ bs`. -/
theorem indexCons_succ_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w bs : Expr} {k : Int} {tyk : BuiltinType}
    (hk0 : 0 < k) (hk : int64Ok k = true) (hw : knownWord8 64 Γ w = true)
    (htot : totalWithFacts 64 Γ w = true) (hbs : strictlyBoundedByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .IndexByteString)
        (.App (.App (.Builtin .ConsByteString) w) bs)) (.Lit (.Integer k, tyk)))
      (.App (.App (.Builtin .IndexByteString) bs) (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfw : freshIn env w = true := hfresh.1.2.1.2
  have hfbs : freshIn env bs = true := hfresh.1.2.2
  obtain ⟨tcons, tk, htcons, htk, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tw, tbs, htw, htbs, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at htk; cases htk
  refine ⟨.Apply (.Apply (.Builtin .IndexByteString) tbs)
      (.Constant (.Integer (k - 1), .AtomicType .TypeInteger)), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htbs]
  · intro ρ π henv _ _ hF
    obtain ⟨vw, hvw⟩ := totalWithFacts_sound PF_hP 64 Γ w htot hF hd hfw
      (wellSized_of_wellFormed henv) htw
    obtain ⟨iw, rfl, hwok⟩ := knownWord8_sound PF_produces 64 Γ w hw hF hd htw hvw
    have hlhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .IndexByteString)
          (.Apply (.Apply (.Builtin .ConsByteString) tw) tbs)) (.Constant (.Integer k, tyk))))
        (.compute (.funV (.VBuiltin .ConsByteString [.VCon (.Integer iw)] (.one .argV)) ::
          .funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer k, tyk)) ρ :: π) ρ tbs) := by
      refine reaches_trans (reaches_of_steps 8 rfl) ?_
      refine reaches_trans (halts_on_stack hvw _) ?_
      exact reaches_of_steps 2 rfl
    have hrhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .IndexByteString) tbs)
          (.Constant (.Integer (k - 1), .AtomicType .TypeInteger))))
        (.compute (.funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer (k - 1), .AtomicType .TypeInteger)) ρ :: π) ρ tbs) :=
      reaches_of_steps 4 rfl
    refine obsRefines_of_reaches hlhs hrhs ?_
    refine obsRefines_of_continuation ?_
    intro vbs hvbs
    obtain ⟨ba, rfl, hsz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ bs hbs hF hd hfbs htbs hvbs
    obtain ⟨ba', hcons, hevalEq⟩ := eval_indexByteString_cons_succ hwok hk0 hk hsz
    have hLmid : Reaches
        (.ret (.funV (.VBuiltin .ConsByteString [.VCon (.Integer iw)] (.one .argV)) ::
          .funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer k, tyk)) ρ :: π) (.VCon (.ByteString ba)))
        (.ret (.funV (.VBuiltin .IndexByteString [.VCon (.ByteString ba')] (.one .argV)) :: π)
          (.VCon (.Integer k))) := by
      refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact halts_on_stack (halts_constant_of _ _) _
    have hRmid : Reaches
        (.ret (.funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer (k - 1), .AtomicType .TypeInteger)) ρ :: π)
          (.VCon (.ByteString ba)))
        (.ret (.funV (.VBuiltin .IndexByteString [.VCon (.ByteString ba)] (.one .argV)) :: π)
          (.VCon (.Integer (k - 1)))) := by
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact halts_on_stack (halts_constant_of _ _) _
    cases hev : evalBuiltin .IndexByteString [.VCon (.Integer (k - 1)), .VCon (.ByteString ba)] with
    | some r =>
      have hev' : evalBuiltin .IndexByteString [.VCon (.Integer k), .VCon (.ByteString ba')] = some r := by
        rw [hevalEq, hev]
      exact obsRefines_of_reaches (reaches_trans hLmid (ret_builtin_final rfl rfl hev'))
        (reaches_trans hRmid (ret_builtin_final rfl rfl hev)) (obsRefines_refl _)
    | none =>
      have hev' : evalBuiltin .IndexByteString [.VCon (.Integer k), .VCon (.ByteString ba')] = none := by
        rw [hevalEq, hev]
      have herrL : Reaches
          (.ret (.funV (.VBuiltin .IndexByteString [.VCon (.ByteString ba')] (.one .argV)) :: π)
            (.VCon (.Integer k))) .error :=
        ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail, hev']⟩
      have herrR : Reaches
          (.ret (.funV (.VBuiltin .IndexByteString [.VCon (.ByteString ba)] (.one .argV)) :: π)
            (.VCon (.Integer (k - 1)))) .error :=
        ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail, hev]⟩
      exact obsRefines_of_errors (reaches_trans hLmid herrL) (reaches_trans hRmid herrR)

/-- Rule 3: `IndexByteString (ReplicateByte n b) idx ⟶ b`
    when `0 ≤ n ≤ 8192`, `0 ≤ idx < n`, `knownWord8 64 Γ b`. -/
theorem indexReplicate_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {n idx : Int} {tyn tyidx : BuiltinType} {b : Expr}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hidx0 : 0 ≤ idx) (hidxn : idx < n)
    (hb : knownWord8 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .IndexByteString)
        (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, tyn))) b))
        (.Lit (.Integer idx, tyidx)))
      b := by
  intro env tm _ hd _ _ _ hlow
  obtain ⟨trep, tidx, htrep, htidx, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary htrep
  rw [lowerTotalExpr_lit] at htn; cases htn
  rw [lowerTotalExpr_lit] at htidx; cases htidx
  refine ⟨tb, htb, ?_⟩
  intro ρ π _ _ _ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .IndexByteString)
        (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyn))) tb))
        (.Constant (.Integer idx, tyidx))))
      (.compute (.funV (.VBuiltin .ReplicateByte [.VCon (.Integer n)] (.one .argV)) ::
        .funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer idx, tyidx)) ρ :: π) ρ tb) := by
    refine reaches_trans (reaches_of_steps 8 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 2 rfl
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vb hvb
  obtain ⟨ib, rfl, hbok⟩ := knownWord8_sound PF_produces 64 Γ b hb hF hd htb hvb
  obtain ⟨ba, hrep, hidx⟩ := eval_indexByteString_replicate hn0 hn8 hidx0 hidxn hbok
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .ReplicateByte [.VCon (.Integer n)] (.one .argV)) ::
        .funV (.VBuiltin .IndexByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer idx, tyidx)) ρ :: π) (.VCon (.Integer ib)))
      (.ret π (.VCon (.Integer ib))) := by
    refine reaches_trans (ret_builtin_final rfl rfl hrep) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl hidx
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- Rule 4: `SliceByteString s1 l1 (SliceByteString s2 l2 bs) ⟶ SliceByteString (s2 + s1) (min l1 (max 0 (l2 - s1))) bs`
    when `0 ≤ s1, l1, s2, l2`, `int64Ok` on all four and `s2 + s1`, and `boundedByteString 64 Γ bs`. -/
theorem sliceSlice_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 l1 s2 l2 : Int} {tys1 tyl1 tys2 tyl2 : BuiltinType} {bs : Expr}
    (hs1_nn : 0 ≤ s1) (hl1_nn : 0 ≤ l1) (hs2_nn : 0 ≤ s2) (hl2_nn : 0 ≤ l2)
    (hs1 : int64Ok s1 = true) (hl1 : int64Ok l1 = true)
    (hs2 : int64Ok s2 = true) (hl2 : int64Ok l2 = true)
    (hs12 : int64Ok (s2 + s1) = true) (hbs : boundedByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s1, tys1))) (.Lit (.Integer l1, tyl1)))
        (.App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s2, tys2))) (.Lit (.Integer l2, tyl2))) bs))
      (.App (.App (.App (.Builtin .SliceByteString)
        (.Lit (.Integer (s2 + s1), .AtomicType .TypeInteger)))
        (.Lit (.Integer (min l1 (max 0 (l2 - s1))), .AtomicType .TypeInteger))) bs) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.2.2
  obtain ⟨ts1, tl1, tinner, hts1, htl1, htinner, rfl⟩ := lowerTotalExpr_ternary hlow
  obtain ⟨ts2, tl2, tbs, hts2, htl2, htbs, rfl⟩ := lowerTotalExpr_ternary htinner
  rw [lowerTotalExpr_lit] at hts1 htl1 hts2 htl2
  cases hts1; cases htl1; cases hts2; cases htl2
  refine ⟨.Apply (.Apply (.Apply (.Builtin .SliceByteString)
      (.Constant (.Integer (s2 + s1), .AtomicType .TypeInteger)))
      (.Constant (.Integer (min l1 (max 0 (l2 - s1))), .AtomicType .TypeInteger))) tbs, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htbs]
  · intro ρ π _ _ _ hF
    have hlhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
            (.Constant (.Integer s1, tys1))) (.Constant (.Integer l1, tyl1)))
          (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
            (.Constant (.Integer s2, tys2))) (.Constant (.Integer l2, tyl2))) tbs)))
        (.compute (.funV (.VBuiltin .SliceByteString [.VCon (.Integer l2), .VCon (.Integer s2)] (.one .argV)) ::
          .funV (.VBuiltin .SliceByteString [.VCon (.Integer l1), .VCon (.Integer s1)] (.one .argV)) :: π)
          ρ tbs) := by
      refine reaches_trans (reaches_of_steps 5 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 7 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 2 rfl
    have hrhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
          (.Constant (.Integer (s2 + s1), .AtomicType .TypeInteger)))
          (.Constant (.Integer (min l1 (max 0 (l2 - s1))), .AtomicType .TypeInteger))) tbs))
        (.compute (.funV (.VBuiltin .SliceByteString
            [.VCon (.Integer (min l1 (max 0 (l2 - s1)))), .VCon (.Integer (s2 + s1))] (.one .argV)) :: π)
          ρ tbs) := by
      refine reaches_trans (reaches_of_steps 5 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 2 rfl
    refine obsRefines_of_reaches hlhs hrhs ?_
    refine obsRefines_of_continuation ?_
    intro vbs hvbs
    obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_hP 64 Γ bs hbs hF hd hfbs htbs hvbs
    obtain ⟨bs2, res, h2, h1, h12⟩ :=
      eval_sliceByteString_compose hs1_nn hl1_nn hs2_nn hl2_nn hs1 hl1 hs2 hl2 hs12 hok
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .SliceByteString [.VCon (.Integer l2), .VCon (.Integer s2)] (.one .argV)) ::
          .funV (.VBuiltin .SliceByteString [.VCon (.Integer l1), .VCon (.Integer s1)] (.one .argV)) :: π)
          (.VCon (.ByteString ba)))
        (.ret π (.VCon (.ByteString res))) :=
      reaches_trans (ret_builtin_final rfl rfl h2) (ret_builtin_final rfl rfl h1)
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .SliceByteString
            [.VCon (.Integer (min l1 (max 0 (l2 - s1)))), .VCon (.Integer (s2 + s1))] (.one .argV)) :: π)
          (.VCon (.ByteString ba)))
        (.ret π (.VCon (.ByteString res))) :=
      ret_builtin_final rfl rfl h12
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 5: `SliceByteString s len (ConsByteString w bs) ⟶ SliceByteString (s - 1) len bs`
    when `1 ≤ s`, `int64Ok s`, `int64Ok len`, `knownWord8 64 Γ w`, `totalWithFacts 64 Γ w`,
    `strictlyBoundedByteString 64 Γ bs`. -/
theorem sliceCons_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s len : Int} {tys tylen : BuiltinType} {w bs : Expr}
    (hs1 : 1 ≤ s) (hs : int64Ok s = true) (hlen : int64Ok len = true)
    (hw : knownWord8 64 Γ w = true) (htot : totalWithFacts 64 Γ w = true)
    (hbs : strictlyBoundedByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s, tys))) (.Lit (.Integer len, tylen)))
        (.App (.App (.Builtin .ConsByteString) w) bs))
      (.App (.App (.App (.Builtin .SliceByteString)
        (.Lit (.Integer (s - 1), .AtomicType .TypeInteger)))
        (.Lit (.Integer len, .AtomicType .TypeInteger))) bs) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfw : freshIn env w = true := hfresh.2.1.2
  have hfbs : freshIn env bs = true := hfresh.2.2
  obtain ⟨ts, tlen, tcons, hts, htlen, htcons, rfl⟩ := lowerTotalExpr_ternary hlow
  obtain ⟨tw, tbs, htw, htbs, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at hts htlen
  cases hts; cases htlen
  refine ⟨.Apply (.Apply (.Apply (.Builtin .SliceByteString)
      (.Constant (.Integer (s - 1), .AtomicType .TypeInteger)))
      (.Constant (.Integer len, .AtomicType .TypeInteger))) tbs, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htbs]
  · intro ρ π henv _ _ hF
    obtain ⟨vw, hvw⟩ := totalWithFacts_sound PF_hP 64 Γ w htot hF hd hfw
      (wellSized_of_wellFormed henv) htw
    obtain ⟨iw, rfl, hwok⟩ := knownWord8_sound PF_produces 64 Γ w hw hF hd htw hvw
    have hlhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
            (.Constant (.Integer s, tys))) (.Constant (.Integer len, tylen)))
          (.Apply (.Apply (.Builtin .ConsByteString) tw) tbs)))
        (.compute (.funV (.VBuiltin .ConsByteString [.VCon (.Integer iw)] (.one .argV)) ::
          .funV (.VBuiltin .SliceByteString [.VCon (.Integer len), .VCon (.Integer s)] (.one .argV)) :: π)
          ρ tbs) := by
      refine reaches_trans (reaches_of_steps 5 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack hvw _) ?_
      exact reaches_of_steps 2 rfl
    have hrhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
          (.Constant (.Integer (s - 1), .AtomicType .TypeInteger)))
          (.Constant (.Integer len, .AtomicType .TypeInteger))) tbs))
        (.compute (.funV (.VBuiltin .SliceByteString [.VCon (.Integer len), .VCon (.Integer (s - 1))] (.one .argV)) :: π)
          ρ tbs) := by
      refine reaches_trans (reaches_of_steps 5 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 2 rfl
    refine obsRefines_of_reaches hlhs hrhs ?_
    refine obsRefines_of_continuation ?_
    intro vbs hvbs
    obtain ⟨ba, rfl, hsz⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ bs hbs hF hd hfbs htbs hvbs
    obtain ⟨ba', res, hcons, hsl1, hsl2⟩ := eval_sliceByteString_cons hs1 hs hlen hwok hsz
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .ConsByteString [.VCon (.Integer iw)] (.one .argV)) ::
          .funV (.VBuiltin .SliceByteString [.VCon (.Integer len), .VCon (.Integer s)] (.one .argV)) :: π)
          (.VCon (.ByteString ba)))
        (.ret π (.VCon (.ByteString res))) :=
      reaches_trans (ret_builtin_final rfl rfl hcons) (ret_builtin_final rfl rfl hsl1)
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .SliceByteString [.VCon (.Integer len), .VCon (.Integer (s - 1))] (.one .argV)) :: π)
          (.VCon (.ByteString ba)))
        (.ret π (.VCon (.ByteString res))) :=
      ret_builtin_final rfl rfl hsl2
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 6: `SliceByteString 0 len (AppendByteString aLit b) ⟶ aLit.extract 0 len.toNat`
    when `0 ≤ len`, `int64Ok len`, `len ≤ a.size`, `maxByteStringSize 64 Γ b = some mb`,
    `a.size + mb ≤ 65536`, and `totalWithFacts 64 Γ b`. -/
theorem sliceAppend_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {len : Int} {ty0 tylen tya : BuiltinType} {a : ByteArray} {b : Expr} {mb : Nat}
    (hl0 : 0 ≤ len) (hl : int64Ok len = true) (hle : len ≤ Int.ofNat a.size)
    (hmb : maxByteStringSize 64 Γ b = some mb) (hsum : a.size + mb ≤ maxBoundByteString)
    (htot : totalWithFacts 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer 0, ty0))) (.Lit (.Integer len, tylen)))
        (.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString a, tya))) b))
      (.Lit (.ByteString (a.extract 0 len.toNat), .AtomicType .TypeByteString)) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfb : freshIn env b = true := hfresh.2.2
  obtain ⟨t0, tlen, tapp, ht0, htlen, htapp, rfl⟩ := lowerTotalExpr_ternary hlow
  obtain ⟨ta, tb, hta, htb, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at ht0 htlen hta
  cases ht0; cases htlen; cases hta
  refine ⟨.Constant (.ByteString (a.extract 0 len.toNat), .AtomicType .TypeByteString),
      lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htot hF hd hfb
    (wellSized_of_wellFormed henv) htb
  obtain ⟨bb, rfl, hszb, _⟩ := maxByteStringSize_sound PF_hP 64 Γ b mb hmb hF hd hfb htb hvb
  obtain ⟨happ, hsl⟩ := eval_sliceByteString_append_left hl0 hl hle
    (Nat.le_trans (Nat.add_le_add_left hszb a.size) hsum)
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
          (.Constant (.Integer 0, ty0))) (.Constant (.Integer len, tylen)))
        (.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString a, tya))) tb)))
      (.ret π (.VCon (.ByteString (a.extract 0 len.toNat)))) := by
    refine reaches_trans (reaches_of_steps 5 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvb _) ?_
    exact reaches_trans (ret_builtin_final rfl rfl happ) (ret_builtin_final rfl rfl hsl)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Freshness preservation -/

omit sv in
private theorem indexConsRewrite_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : indexConsRewrite Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold indexConsRewrite at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2.1.2
      · cases h
    · split at h
      · split at h
        · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
          exact ⟨⟨trivial, hx.1.2.2⟩, trivial⟩
        · cases h
      · cases h
  · cases h

omit sv in
private theorem indexReplicateRewrite_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : indexReplicateRewrite Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold indexReplicateRewrite at h
  split at h
  · split at h
    · cases h; simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2.2
    · cases h
  · cases h

omit sv in
private theorem sliceSliceRewrite_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : sliceSliceRewrite Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold sliceSliceRewrite at h
  split at h
  · split at h
    · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hx.2.2⟩
    · cases h
  · cases h

omit sv in
private theorem sliceConsRewrite_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : sliceConsRewrite Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold sliceConsRewrite at h
  split at h
  · split at h
    · cases h; simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hx.2.2⟩
    · cases h
  · cases h

omit sv in
private theorem sliceAppendRewrite_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : sliceAppendRewrite Γ x = some y) (hx : freshIn env x = true) : freshIn env y = true := by
  unfold sliceAppendRewrite at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; simp [freshIn]
        · cases h
      · cases h
    · cases h
  · cases h

omit sv in
theorem byteSliceIndexRewriteStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : byteSliceIndexRewriteStep Γ x = some y) (hx : freshIn env x = true) :
    freshIn env y = true := by
  unfold byteSliceIndexRewriteStep at h
  rcases h1 : indexConsRewrite Γ x with _ | r1
  · rw [h1] at h
    rcases h2 : indexReplicateRewrite Γ x with _ | r2
    · rw [h2] at h
      rcases h3 : sliceSliceRewrite Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : sliceConsRewrite Γ x with _ | r4
        · rw [h4] at h
          exact sliceAppendRewrite_fresh (by simpa [Option.orElse] using h) hx
        · rw [h4] at h; cases h; exact sliceConsRewrite_fresh h4 hx
      · rw [h3] at h; cases h; exact sliceSliceRewrite_fresh h3 hx
    · rw [h2] at h; cases h; exact indexReplicateRewrite_fresh h2 hx
  · rw [h1] at h; cases h; exact indexConsRewrite_fresh h1 hx

omit sv in
theorem byteSliceIndexRewrite_fresh (Γ : List (VarId × Expr)) (x : Expr) {env : List VarId}
    (hx : freshIn env x = true) :
    freshIn env (byteSliceIndexRewrite Γ x) = true := by
  rw [byteSliceIndexRewrite]
  by_cases hsome : (byteSliceIndexRewriteStep Γ x).isSome = true
  · rw [dif_pos hsome]
    exact byteSliceIndexRewrite_fresh Γ ((byteSliceIndexRewriteStep Γ x).get hsome)
      (byteSliceIndexRewriteStep_fresh (Option.get_mem hsome) hx)
  · rw [dif_neg hsome]
    exact hx
termination_by exprSize x
decreasing_by exact byteSliceIndexRewriteStep_decreases (Option.get_mem hsome)

omit sv in
theorem byteSliceIndexBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (byteSliceIndexWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (byteSliceIndexWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (byteSliceIndexBindings Γ bindings).1
          (byteSliceIndexWalk (byteSliceIndexBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [byteSliceIndexBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [byteSliceIndexBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      byteSliceIndexBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, byteSliceIndexWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem byteSliceIndexWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (byteSliceIndexWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_1]
    have hbinds := byteSliceIndexBindings_fresh body
      (fun Γ' env' hf' => byteSliceIndexWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => byteSliceIndexWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteSliceIndexWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteSliceIndexWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_4]
    apply byteSliceIndexRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteSliceIndexWalk_fresh f Γ env hf.1, byteSliceIndexWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact byteSliceIndexWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact byteSliceIndexWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteSliceIndexWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [byteSliceIndexWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨byteSliceIndexWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteSliceIndexWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [byteSliceIndexWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [byteSliceIndexWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [byteSliceIndexWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [byteSliceIndexWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Rewrite, walk `FactRel`, and top-level `simplifyByteSliceIndex_refines` -/

theorem indexConsRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : indexConsRewrite Γ x = some y) : FactRel G PF Γ x y := by
  unfold indexConsRewrite at h
  split at h
  · rename_i w bs k tyk
    split at h
    · rename_i hk0
      have hkEq : k = 0 := by simpa using hk0
      subst hkEq
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true] at hcond
        exact indexCons_zero_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2
      · cases h
    · split at h
      · rename_i hkcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkcond
        split at h
        · rename_i hcond
          cases h
          simp only [Bool.and_eq_true] at hcond
          exact indexCons_succ_factRel hkcond.1 hkcond.2 hcond.1.1.1 hcond.1.1.2 hcond.2
        · cases h
      · cases h
  · cases h

theorem indexReplicateRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : indexReplicateRewrite Γ x = some y) : FactRel G PF Γ x y := by
  unfold indexReplicateRewrite at h
  split at h
  · rename_i n tyn b idx tyidx
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact indexReplicate_factRel hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2
    · cases h
  · cases h

theorem sliceSliceRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : sliceSliceRewrite Γ x = some y) : FactRel G PF Γ x y := by
  unfold sliceSliceRewrite at h
  split at h
  · rename_i s1 tys1 l1 tyl1 s2 tys2 l2 tyl2 bs
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact sliceSlice_factRel hcond.1.1.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.1.1.2
        hcond.1.1.1.1.1.1.1.2 hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2
        hcond.1.1.1.1.2 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2
    · cases h
  · cases h

theorem sliceConsRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : sliceConsRewrite Γ x = some y) : FactRel G PF Γ x y := by
  unfold sliceConsRewrite at h
  split at h
  · rename_i s tys len tylen w bs
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact sliceCons_factRel hcond.1.1.1.1.1.1 hcond.1.1.1.1.1.2 hcond.1.1.1.1.2
        hcond.1.1.1.2 hcond.1.1.2 hcond.2
    · cases h
  · cases h

theorem sliceAppendRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : sliceAppendRewrite Γ x = some y) : FactRel G PF Γ x y := by
  unfold sliceAppendRewrite at h
  split at h
  · rename_i ty0 len tylen a tya b
    split at h
    · rename_i hlen
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
      split at h
      · rename_i mb hmb
        split at h
        · rename_i hcond
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact sliceAppend_factRel hlen.1.1 hlen.1.2 hlen.2 hmb hcond.1.1 hcond.1.2
        · cases h
      · cases h
    · cases h
  · cases h

theorem byteSliceIndexRewriteStep_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) {x y : Expr}
    (h : byteSliceIndexRewriteStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold byteSliceIndexRewriteStep at h
  rcases h1 : indexConsRewrite Γ x with _ | r1
  · rw [h1] at h
    rcases h2 : indexReplicateRewrite Γ x with _ | r2
    · rw [h2] at h
      rcases h3 : sliceSliceRewrite Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : sliceConsRewrite Γ x with _ | r4
        · rw [h4] at h
          exact sliceAppendRewrite_factRel Γ (by simpa [Option.orElse] using h)
        · rw [h4] at h; cases h; exact sliceConsRewrite_factRel Γ h4
      · rw [h3] at h; cases h; exact sliceSliceRewrite_factRel Γ h3
    · rw [h2] at h; cases h; exact indexReplicateRewrite_factRel Γ h2
  · rw [h1] at h; cases h; exact indexConsRewrite_factRel Γ h1

theorem byteSliceIndexRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (byteSliceIndexRewrite Γ x) := by
  rw [byteSliceIndexRewrite]
  by_cases hsome : (byteSliceIndexRewriteStep Γ x).isSome = true
  · rw [dif_pos hsome]
    have hstep := byteSliceIndexRewriteStep_factRel (G := G) Γ (Option.get_mem hsome)
    have hrest := byteSliceIndexRewrite_factRel (G := G) Γ ((byteSliceIndexRewriteStep Γ x).get hsome)
    exact hstep.trans hrest (fun _ _ hf => byteSliceIndexRewriteStep_fresh (Option.get_mem hsome) hf)
  · rw [dif_neg hsome]
    exact FactRel.refl _ _ _ _
termination_by exprSize x
decreasing_by exact byteSliceIndexRewriteStep_decreases (Option.get_mem hsome)

theorem byteSliceIndexBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (byteSliceIndexWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (byteSliceIndexWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (byteSliceIndexWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (byteSliceIndexWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (byteSliceIndexBindings Γ bindings).1
            (byteSliceIndexWalk (byteSliceIndexBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [byteSliceIndexBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [byteSliceIndexBindings.eq_2]
    simp only []
    have ih := byteSliceIndexBindings_factRel body hb hbf rest
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, byteSliceIndexWalk Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (byteSliceIndexWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem byteSliceIndexWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (byteSliceIndexWalk Γ e)
  | .Let bindings body, Γ => by
    rw [byteSliceIndexWalk.eq_1]
    have hbinds := byteSliceIndexBindings_factRel body
      (fun Γ' => byteSliceIndexWalk_factRel body Γ')
      (fun Γ' env' hf' => byteSliceIndexWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' => byteSliceIndexWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => byteSliceIndexWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [byteSliceIndexWalk.eq_2]
    exact (byteSliceIndexWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [byteSliceIndexWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [byteSliceIndexWalk.eq_2]
      exact (byteSliceIndexWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [byteSliceIndexWalk.eq_4]
    refine ((byteSliceIndexWalk_factRel f Γ).app (byteSliceIndexWalk_factRel a Γ)).trans
      (byteSliceIndexRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteSliceIndexWalk_fresh f Γ env hf.1, byteSliceIndexWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [byteSliceIndexWalk.eq_5]
    exact (byteSliceIndexWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [byteSliceIndexWalk.eq_6]
    exact (byteSliceIndexWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [byteSliceIndexWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => byteSliceIndexWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [byteSliceIndexWalk.eq_8]
    exact FactRel.case (byteSliceIndexWalk_factRel scrut Γ)
      (listRel_attach_map alts _ fun c _ => byteSliceIndexWalk_factRel c Γ)
  | .Var _, _ => by rw [byteSliceIndexWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [byteSliceIndexWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [byteSliceIndexWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [byteSliceIndexWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ByteStringSliceIndex

namespace Moist.Verified.ByteStringSliceIndex

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteStringSliceIndex

/-- Pass W2-M6 (`simplifyByteSliceIndex`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyByteSliceIndex_refines (e : Expr) :
    MIRCtxRefines e (simplifyByteSliceIndex e) := by
  unfold simplifyByteSliceIndex
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws
      (fun _ _ => trivial) (fun _ _ => trivial) (byteSliceIndexWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ByteStringSliceIndex
