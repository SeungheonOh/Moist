import Lean
import Moist.MIR.Optimize.Advanced.StringAlgebraExt
import Moist.Verified.TextAlgebraSoundness
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.ConstrPairReuseSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Extended String Algebra & UTF-8 Witness (`simplifyStringAlgebra`)

Proves `Moist.Verified.StringAlgebraExt.simplifyStringAlgebra_refines`:
`MIRCtxRefines e (simplifyStringAlgebra e)` for every `SemVariant` (`C` and `E`),
with zero `sorry`, zero `partial def`, and zero custom axioms:

1. `toUTF8_fromUTF8` (`(String.fromUTF8 bs h).toUTF8 = bs`) and `String` prefix/suffix
   cancellation & mismatch lemmas.
2. `Utf8FactsBound` / `Utf8FactsHold` / `StringRel` with shadowed binder clearing
   across `.Lam`, `.Fix`, `.Let`, and `Case` lambda binders.
3. Soundness for all 5 rewrite rules, bounded-fuel `stringAlgebraRewrite`,
   `stringAlgebraWalk_fresh`, `stringAlgebraWalk_stringRel`, and top-level
   `simplifyStringAlgebra_refines`.
-/

namespace Moist.Verified.ShapeFacts.StringAlgebraExt

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.StringAlgebraExt
open Moist.MIR.Advanced (resolveHead knownString exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ConstrPairReuse
  (varId_beq_false_symm envLookupT_extend_neq isNone_of_cons_isNone
   KeysBound.cons_env dropEnvFact_bound)

/-! ## Private `String.validateUTF8` / `String.fromUTF8` round-trip proof -/

section Utf8RoundTrip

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
private theorem fin256_all (P : Fin 256 → Prop) [DecidablePred P]
    (h0 : ∀ i : Fin 64, P ⟨i.1, by omega⟩)
    (h1 : ∀ i : Fin 64, P ⟨i.1 + 64, by omega⟩)
    (h2 : ∀ i : Fin 64, P ⟨i.1 + 128, by omega⟩)
    (h3 : ∀ i : Fin 64, P ⟨i.1 + 192, by omega⟩) :
    ∀ k : Fin 256, P k := by
  intro ⟨k, hk⟩
  by_cases c0 : k < 64
  · exact h0 ⟨k, c0⟩
  · by_cases c1 : k < 128
    · simpa [show k - 64 + 64 = k by omega] using h1 ⟨k - 64, by omega⟩
    · by_cases c2 : k < 192
      · simpa [show k - 128 + 128 = k by omega] using h2 ⟨k - 128, by omega⟩
      · simpa [show k - 192 + 192 = k by omega] using h3 ⟨k - 192, by omega⟩

omit sv in
private theorem b128_eq (b : UInt8) (h : (b &&& 128 == 0) = true) : b.toNat ≤ 127 := by
  have hall : ∀ k : Fin 256, (UInt8.ofNat k.1 &&& 128 == 0) = true → k.1 ≤ 127 :=
    fin256_all _ (by decide) (by decide) (by decide) (by decide)
  exact hall ⟨b.toNat, b.toNat_lt⟩ (by simpa [UInt8.ofNat_toNat] using h)

omit sv in
private theorem b192_eq (b : UInt8) (h1 : (b &&& 128 == 0) = false) (h2 : (b &&& 224 == 192) = true) :
    (b &&& 31).toUInt32 = UInt32.ofNat (b.toNat - 192) ∧ 192 ≤ b.toNat ∧ b.toNat < 224 := by
  have hall : ∀ k : Fin 256, (UInt8.ofNat k.1 &&& 128 == 0) = false →
      (UInt8.ofNat k.1 &&& 224 == 192) = true →
      (UInt8.ofNat k.1 &&& 31).toUInt32 = UInt32.ofNat (k.1 - 192) ∧ 192 ≤ k.1 ∧ k.1 < 224 :=
    fin256_all _ (by decide) (by decide) (by decide) (by decide)
  have res := hall ⟨b.toNat, b.toNat_lt⟩ (by simpa [UInt8.ofNat_toNat] using h1)
    (by simpa [UInt8.ofNat_toNat] using h2)
  simpa [UInt8.ofNat_toNat] using res

omit sv in
private theorem b224_eq (b : UInt8) (h1 : (b &&& 128 == 0) = false) (h2 : (b &&& 224 == 192) = false)
    (h3 : (b &&& 240 == 224) = true) :
    (b &&& 15).toUInt32 = UInt32.ofNat (b.toNat - 224) ∧ 224 ≤ b.toNat ∧ b.toNat < 240 := by
  have hall : ∀ k : Fin 256, (UInt8.ofNat k.1 &&& 128 == 0) = false →
      (UInt8.ofNat k.1 &&& 224 == 192) = false → (UInt8.ofNat k.1 &&& 240 == 224) = true →
      (UInt8.ofNat k.1 &&& 15).toUInt32 = UInt32.ofNat (k.1 - 224) ∧ 224 ≤ k.1 ∧ k.1 < 240 :=
    fin256_all _ (by decide) (by decide) (by decide) (by decide)
  have res := hall ⟨b.toNat, b.toNat_lt⟩ (by simpa [UInt8.ofNat_toNat] using h1)
    (by simpa [UInt8.ofNat_toNat] using h2) (by simpa [UInt8.ofNat_toNat] using h3)
  simpa [UInt8.ofNat_toNat] using res

omit sv in
private theorem b240_eq (b : UInt8) (h1 : (b &&& 128 == 0) = false) (h2 : (b &&& 224 == 192) = false)
    (h3 : (b &&& 240 == 224) = false) (h4 : (b &&& 248 == 240) = true) :
    (b &&& 7).toUInt32 = UInt32.ofNat (b.toNat - 240) ∧ 240 ≤ b.toNat ∧ b.toNat < 248 := by
  have hall : ∀ k : Fin 256, (UInt8.ofNat k.1 &&& 128 == 0) = false →
      (UInt8.ofNat k.1 &&& 224 == 192) = false → (UInt8.ofNat k.1 &&& 240 == 224) = false →
      (UInt8.ofNat k.1 &&& 248 == 240) = true →
      (UInt8.ofNat k.1 &&& 7).toUInt32 = UInt32.ofNat (k.1 - 240) ∧ 240 ≤ k.1 ∧ k.1 < 248 :=
    fin256_all _ (by decide) (by decide) (by decide) (by decide)
  have res := hall ⟨b.toNat, b.toNat_lt⟩ (by simpa [UInt8.ofNat_toNat] using h1)
    (by simpa [UInt8.ofNat_toNat] using h2) (by simpa [UInt8.ofNat_toNat] using h3)
    (by simpa [UInt8.ofNat_toNat] using h4)
  simpa [UInt8.ofNat_toNat] using res

omit sv in
private theorem bcont_eq (b : UInt8) (h : (b &&& 192 == 128) = true) :
    (b &&& 63).toUInt32 = UInt32.ofNat (b.toNat - 128) ∧ 128 ≤ b.toNat ∧ b.toNat < 192 := by
  have hall : ∀ k : Fin 256, (UInt8.ofNat k.1 &&& 192 == 128) = true →
      (UInt8.ofNat k.1 &&& 63).toUInt32 = UInt32.ofNat (k.1 - 128) ∧ 128 ≤ k.1 ∧ k.1 < 192 :=
    fin256_all _ (by decide) (by decide) (by decide) (by decide)
  have res := hall ⟨b.toNat, b.toNat_lt⟩ (by simpa [UInt8.ofNat_toNat] using h)
  simpa [UInt8.ofNat_toNat] using res

omit sv in
private theorem nat_shift6_or (a b : Nat) (hb : b < 64) : (a <<< 6) ||| b = 64 * a + b := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add a (i := 6) hb j]
  by_cases hj : j < 6
  · simp [hj, show ¬(j ≥ 6) by omega]
  · have hb_lt : b < 2 ^ j :=
      Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j))
    simp [hj, show j ≥ 6 by omega, Nat.testBit_lt_two_pow hb_lt]

omit sv in
private theorem nat_shiftLeft_add (a m n : Nat) : a <<< (m + n) = (a <<< m) <<< n := by
  simp [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]

omit sv in
private theorem nat_or_shift6 (x y : Nat) : (x <<< 6) ||| (y <<< 6) = (x ||| y) <<< 6 := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  cases decide (j ≥ 6) <;> simp

omit sv in
private theorem nat_shift12_or_shift6 (a b c : Nat) (hb : b < 64) (hc : c < 64) :
    (a <<< 12) ||| (b <<< 6) ||| c = 4096 * a + 64 * b + c := by
  rw [show (12 : Nat) = 6 + 6 by rfl, nat_shiftLeft_add, nat_or_shift6,
      nat_shift6_or (a <<< 6 ||| b) c hc, nat_shift6_or a b hb]
  omega

omit sv in
private theorem nat_shift18_or_shift12_or_shift6 (a b c d : Nat)
    (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    (a <<< 18) ||| (b <<< 12) ||| (c <<< 6) ||| d = 262144 * a + 4096 * b + 64 * c + d := by
  have h1 : (a <<< 18) ||| (b <<< 12) ||| (c <<< 6) = ((a <<< 12) ||| (b <<< 6) ||| c) <<< 6 := by
    rw [show (18 : Nat) = 12 + 6 by rfl, show (12 : Nat) = 6 + 6 by rfl,
        nat_shiftLeft_add a 12 6, nat_shiftLeft_add b 6 6,
        nat_or_shift6 (a <<< (6 + 6)) (b <<< 6), nat_or_shift6]
  rw [h1, nat_shift6_or _ d hd, nat_shift12_or_shift6 a b c hb hc]
  omega

omit sv in
private theorem u32_shift6_or (a b : Nat) (ha : a < 32) (hb : b < 64) :
    UInt32.ofNat a <<< 6 ||| UInt32.ofNat b = UInt32.ofNat (64 * a + b) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat a <<< 6 ||| UInt32.ofNat b).toNat = (UInt32.ofNat (64 * a + b)).toNat
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat']
  rw [show (6 : UInt32).toNat % 32 = 6 by decide,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : a <<< 6 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 64 * a + b < 2 ^ 32)]
  exact nat_shift6_or a b hb

omit sv in
private theorem u32_shift12_or_shift6 (a b c : Nat) (ha : a < 16) (hb : b < 64) (hc : c < 64) :
    UInt32.ofNat a <<< 12 ||| UInt32.ofNat b <<< 6 ||| UInt32.ofNat c =
      UInt32.ofNat (4096 * a + 64 * b + c) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat a <<< 12 ||| UInt32.ofNat b <<< 6 ||| UInt32.ofNat c).toNat =
    (UInt32.ofNat (4096 * a + 64 * b + c)).toNat
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat']
  rw [show (12 : UInt32).toNat % 32 = 12 by decide, show (6 : UInt32).toNat % 32 = 6 by decide,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : a <<< 12 < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : b <<< 6 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 4096 * a + 64 * b + c < 2 ^ 32)]
  exact nat_shift12_or_shift6 a b c hb hc

omit sv in
private theorem u32_shift18_or_shift12_or_shift6 (a b c d : Nat)
    (ha : a < 8) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    UInt32.ofNat a <<< 18 ||| UInt32.ofNat b <<< 12 ||| UInt32.ofNat c <<< 6 ||| UInt32.ofNat d =
      UInt32.ofNat (262144 * a + 4096 * b + 64 * c + d) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UInt32.ofNat a <<< 18 ||| UInt32.ofNat b <<< 12 ||| UInt32.ofNat c <<< 6 ||| UInt32.ofNat d).toNat =
    (UInt32.ofNat (262144 * a + 4096 * b + 64 * c + d)).toNat
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat']
  rw [show (18 : UInt32).toNat % 32 = 18 by decide, show (12 : UInt32).toNat % 32 = 12 by decide,
      show (6 : UInt32).toNat % 32 = 6 by decide,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : a <<< 18 < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : b <<< 12 < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : c <<< 6 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 262144 * a + 4096 * b + 64 * c + d < 2 ^ 32)]
  exact nat_shift18_or_shift12_or_shift6 a b c d hb hc hd

omit sv in
private theorem ui8_ofNat_toNat (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

omit sv in
private theorem ui8_toUInt32_toNat (b : UInt8) : b.toUInt32.toNat = b.toNat := by
  have hall : ∀ k : Fin 256, (UInt8.ofNat k.1).toUInt32.toNat = k.1 :=
    fin256_all _ (by decide) (by decide) (by decide) (by decide)
  have res := hall ⟨b.toNat, b.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at res
  exact res

omit sv in
private theorem option_bind_if_eq_some {α : Type} (p : Prop) [Decidable p] (f : Unit → Option α) (x : α) :
    (Option.bind (if p then some () else failure) f = some x) → p ∧ f () = some x := by
  intro h
  by_cases hp : p
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; cases h

omit sv in
private theorem byteArray_getElem?_to_list {a : ByteArray} {j : Nat} {b : UInt8}
    (h : a[j]? = some b) :
    j < a.size ∧ a.data.toList[j]'(by simp [ByteArray.size] at *; exact (Array.getElem?_eq_some_iff.mp h).1) = b := by
  change a.data[j]? = some b at h
  have hlt : j < a.size := (Array.getElem?_eq_some_iff.mp h).1
  refine ⟨hlt, ?_⟩
  have heq := Array.getElem?_eq_getElem hlt
  rw [h] at heq; cases heq; rfl

omit sv in
private theorem div_262144 (a b c d : Nat) (ha : a < 8) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    (262144 * a + 4096 * b + 64 * c + d) / 262144 % 8 = a := by omega
omit sv in
private theorem div_4096 (a b c d : Nat) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    (262144 * a + 4096 * b + 64 * c + d) / 4096 % 64 = b := by omega
omit sv in
private theorem div_64 (a b c d : Nat) (hc : c < 64) (hd : d < 64) :
    (262144 * a + 4096 * b + 64 * c + d) / 64 % 64 = c := by omega
omit sv in
private theorem mod_64 (a b c d : Nat) (hd : d < 64) :
    (262144 * a + 4096 * b + 64 * c + d) % 64 = d := by omega

omit sv in
private theorem dite_option_some {p : Prop} [Decidable p] (f : p → Char) (c : Char)
    (h : (if hp : p then some (f hp) else none) = some c) : ∃ hp : p, f hp = c := by
  by_cases hp : p
  · rw [dif_pos hp] at h; simp only [Option.some.injEq] at h; exact ⟨hp, h⟩
  · rw [dif_neg hp] at h; cases h

omit sv in
private theorem utf8EncodeChar_of_decodeChar? (a : ByteArray) (i : Nat) (c : Char)
    (h : String.utf8DecodeChar? a i = some c) :
    i + c.utf8Size ≤ a.size ∧
    String.utf8EncodeChar c = (a.data.toList.drop i).take c.utf8Size := by
  unfold String.utf8DecodeChar? at h
  cases hi0 : a[i]? with
  | none => rw [hi0] at h; cases h
  | some b0 =>
    rw [hi0] at h
    obtain ⟨hi0_lt, h0'⟩ := byteArray_getElem?_to_list hi0
    dsimp only [Bind.bind, Option.bind] at h
    by_cases h128 : (b0 &&& 128 == 0) = true
    · rw [if_pos h128] at h
      simp only [Option.some.injEq] at h
      have hcval : c.val = b0.toUInt32 := by rw [← h]
      have hb0 := b128_eq b0 h128
      have hval : c.val.toNat = b0.toNat := by rw [hcval, ui8_toUInt32_toNat]
      have hsz : c.utf8Size = 1 := by
        simp only [Char.utf8Size]
        rw [if_pos (by change c.val.toNat ≤ 127; omega)]
      rw [hsz]
      refine ⟨by omega, ?_⟩
      unfold String.utf8EncodeChar; dsimp only
      rw [if_pos (by omega), hval]
      have hdrop : (a.data.toList.drop i).take 1 = [b0] := by
        rw [List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi0_lt)]
        simp only [List.take_succ_cons, List.take_zero, h0']
      rw [hdrop]
      simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj]
      rw [ui8_ofNat_toNat b0.toNat (by omega)]
    · rw [if_neg h128] at h
      have h128f : (b0 &&& 128 == 0) = false := Bool.eq_false_iff.mpr h128
      by_cases h224 : (b0 &&& 224 == 192) = true
      · rw [if_pos h224] at h
        cases hi1 : a[i + 1]? with
        | none => rw [hi1] at h; cases h
        | some b1 =>
          rw [hi1] at h
          dsimp only [Bind.bind, Option.bind, guard, Pure.pure] at h
          by_cases hc1 : (b1 &&& 192 == 128) = true
          · rw [if_pos hc1] at h
            obtain ⟨hr128, h⟩ := option_bind_if_eq_some
              ((128 : UInt32) ≤ ((b0 &&& 31).toUInt32 <<< 6 ||| (b1 &&& 63).toUInt32)) _ c h
            have hb0 := b192_eq b0 h128f h224
            have hb1 := bcont_eq b1 hc1
            have hr : (b0 &&& 31).toUInt32 <<< 6 ||| (b1 &&& 63).toUInt32 =
                UInt32.ofNat (64 * (b0.toNat - 192) + (b1.toNat - 128)) := by
              rw [hb0.1, hb1.1]; exact u32_shift6_or _ _ (by omega) (by omega)
            obtain ⟨_, hchar⟩ := dite_option_some _ c h
            have hcval : c.val = ((b0 &&& 31).toUInt32 <<< 6 ||| (b1 &&& 63).toUInt32) := by
              rw [← hchar]
            obtain ⟨hi1_lt, h1'⟩ := byteArray_getElem?_to_list hi1
            have hval : c.val.toNat = 64 * (b0.toNat - 192) + (b1.toNat - 128) := by
              rw [hcval, hr]
              simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 64 * (b0.toNat - 192) + (b1.toNat - 128) < 2 ^ 32)]
            have hr128' : 128 ≤ 64 * (b0.toNat - 192) + (b1.toNat - 128) := by
              change (128 : Nat) ≤ ((b0 &&& 31).toUInt32 <<< 6 ||| (b1 &&& 63).toUInt32).toNat at hr128
              rw [hr] at hr128
              simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 64 * (b0.toNat - 192) + (b1.toNat - 128) < 2 ^ 32)] using hr128
            have hsz : c.utf8Size = 2 := by
              simp only [Char.utf8Size]
              rw [if_neg (by change ¬(c.val.toNat ≤ 127); omega),
                  if_pos (by change c.val.toNat ≤ 2047; omega)]
            rw [hsz]
            refine ⟨by omega, ?_⟩
            unfold String.utf8EncodeChar; dsimp only
            rw [if_neg (by omega), if_pos (by omega), hval]
            have hdrop : (a.data.toList.drop i).take 2 = [b0, b1] := by
              rw [List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi0_lt),
                  List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi1_lt)]
              simp only [List.take_succ_cons, List.take_zero, h0', h1']
            rw [hdrop]
            simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj]
            constructor
            · have hlt : (64 * (b0.toNat - 192) + (b1.toNat - 128)) / 64 % 32 + 192 < 256 := by
                have := Nat.mod_lt ((64 * (b0.toNat - 192) + (b1.toNat - 128)) / 64) (by decide : 0 < 32); omega
              rw [ui8_ofNat_toNat _ hlt]; omega
            · have hlt : (64 * (b0.toNat - 192) + (b1.toNat - 128)) % 64 + 128 < 256 := by
                have := Nat.mod_lt (64 * (b0.toNat - 192) + (b1.toNat - 128)) (by decide : 0 < 64); omega
              rw [ui8_ofNat_toNat _ hlt]; omega
          · rw [if_neg hc1] at h; cases h
      · rw [if_neg h224] at h
        have h224f : (b0 &&& 224 == 192) = false := Bool.eq_false_iff.mpr h224
        by_cases h240 : (b0 &&& 240 == 224) = true
        · rw [if_pos h240] at h
          cases hi1 : a[i + 1]? with
          | none => rw [hi1] at h; cases h
          | some b1 =>
            cases hi2 : a[i + 2]? with
            | none => rw [hi1, hi2] at h; cases h
            | some b2 =>
              rw [hi1, hi2] at h
              dsimp only [Bind.bind, Option.bind, guard, Pure.pure] at h
              by_cases hc12 : (b1 &&& 192 == 128 && b2 &&& 192 == 128) = true
              · rw [if_pos hc12] at h
                obtain ⟨hr2048, h⟩ := option_bind_if_eq_some
                  ((2048 : UInt32) ≤ ((b0 &&& 15).toUInt32 <<< 12 ||| (b1 &&& 63).toUInt32 <<< 6 ||| (b2 &&& 63).toUInt32)) _ c h
                simp only [Bool.and_eq_true] at hc12
                have hb0 := b224_eq b0 h128f h224f h240
                have hb1 := bcont_eq b1 hc12.1
                have hb2 := bcont_eq b2 hc12.2
                have hr : (b0 &&& 15).toUInt32 <<< 12 ||| (b1 &&& 63).toUInt32 <<< 6 ||| (b2 &&& 63).toUInt32 =
                    UInt32.ofNat (4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128)) := by
                  rw [hb0.1, hb1.1, hb2.1]; exact u32_shift12_or_shift6 _ _ _ (by omega) (by omega) (by omega)
                obtain ⟨_, hchar⟩ := dite_option_some _ c h
                have hcval : c.val = ((b0 &&& 15).toUInt32 <<< 12 ||| (b1 &&& 63).toUInt32 <<< 6 ||| (b2 &&& 63).toUInt32) := by
                  rw [← hchar]
                obtain ⟨hi1_lt, h1'⟩ := byteArray_getElem?_to_list hi1
                obtain ⟨hi2_lt, h2'⟩ := byteArray_getElem?_to_list hi2
                have hval : c.val.toNat = 4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128) := by
                  rw [hcval, hr]
                  simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128) < 2 ^ 32)]
                have hr2048' : 2048 ≤ 4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128) := by
                  change (2048 : Nat) ≤ ((b0 &&& 15).toUInt32 <<< 12 ||| (b1 &&& 63).toUInt32 <<< 6 ||| (b2 &&& 63).toUInt32).toNat at hr2048
                  rw [hr] at hr2048
                  simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128) < 2 ^ 32)] using hr2048
                have hsz : c.utf8Size = 3 := by
                  simp only [Char.utf8Size]
                  rw [if_neg (by change ¬(c.val.toNat ≤ 127); omega),
                      if_neg (by change ¬(c.val.toNat ≤ 2047); omega),
                      if_pos (by change c.val.toNat ≤ 65535; omega)]
                rw [hsz]
                refine ⟨by omega, ?_⟩
                unfold String.utf8EncodeChar; dsimp only
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hval]
                have hdrop : (a.data.toList.drop i).take 3 = [b0, b1, b2] := by
                  rw [List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi0_lt),
                      List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi1_lt),
                      List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi2_lt)]
                  simp only [List.take_succ_cons, List.take_zero, h0', h1', h2']
                rw [hdrop]
                simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj]
                refine ⟨?_, ?_, ?_⟩
                · have hlt : (4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128)) / 4096 % 16 + 224 < 256 := by
                    have := Nat.mod_lt ((4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128)) / 4096) (by decide : 0 < 16); omega
                  rw [ui8_ofNat_toNat _ hlt]; omega
                · have hlt : (4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128)) / 64 % 64 + 128 < 256 := by
                    have := Nat.mod_lt ((4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128)) / 64) (by decide : 0 < 64); omega
                  rw [ui8_ofNat_toNat _ hlt]; omega
                · have hlt : (4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128)) % 64 + 128 < 256 := by
                    have := Nat.mod_lt (4096 * (b0.toNat - 224) + 64 * (b1.toNat - 128) + (b2.toNat - 128)) (by decide : 0 < 64); omega
                  rw [ui8_ofNat_toNat _ hlt]; omega
              · rw [if_neg hc12] at h; cases h
        · rw [if_neg h240] at h
          have h240f : (b0 &&& 240 == 224) = false := Bool.eq_false_iff.mpr h240
          by_cases h248 : (b0 &&& 248 == 240) = true
          · rw [if_pos h248] at h
            cases hi1 : a[i + 1]? with
            | none => rw [hi1] at h; cases h
            | some b1 =>
              cases hi2 : a[i + 2]? with
              | none => rw [hi1, hi2] at h; cases h
              | some b2 =>
                cases hi3 : a[i + 3]? with
                | none => rw [hi1, hi2, hi3] at h; cases h
                | some b3 =>
                  rw [hi1, hi2, hi3] at h
                  dsimp only [Bind.bind, Option.bind, guard, Pure.pure] at h
                  by_cases hc123 : (b1 &&& 192 == 128 && b2 &&& 192 == 128 && b3 &&& 192 == 128) = true
                  · rw [if_pos hc123] at h
                    dsimp only at h
                    simp only [Bool.and_eq_true] at hc123
                    have hb0 := b240_eq b0 h128f h224f h240f h248
                    have hb1 := bcont_eq b1 hc123.1.1
                    have hb2 := bcont_eq b2 hc123.1.2
                    have hb3 := bcont_eq b3 hc123.2
                    have hr : (b0 &&& 7).toUInt32 <<< 18 ||| (b1 &&& 63).toUInt32 <<< 12 |||
                        (b2 &&& 63).toUInt32 <<< 6 ||| (b3 &&& 63).toUInt32 =
                        UInt32.ofNat (262144 * (b0.toNat - 240) + 4096 * (b1.toNat - 128) +
                          64 * (b2.toNat - 128) + (b3.toNat - 128)) := by
                      rw [hb0.1, hb1.1, hb2.1, hb3.1]
                      exact u32_shift18_or_shift12_or_shift6 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
                    obtain ⟨hrange, hchar⟩ := dite_option_some _ c h
                    have hcval : c.val = ((b0 &&& 7).toUInt32 <<< 18 ||| (b1 &&& 63).toUInt32 <<< 12 |||
                        (b2 &&& 63).toUInt32 <<< 6 ||| (b3 &&& 63).toUInt32) := by rw [← hchar]
                    obtain ⟨hi1_lt, h1'⟩ := byteArray_getElem?_to_list hi1
                    obtain ⟨hi2_lt, h2'⟩ := byteArray_getElem?_to_list hi2
                    obtain ⟨hi3_lt, h3'⟩ := byteArray_getElem?_to_list hi3
                    have hval : c.val.toNat = 262144 * (b0.toNat - 240) + 4096 * (b1.toNat - 128) +
                        64 * (b2.toNat - 128) + (b3.toNat - 128) := by
                      rw [hcval, hr]
                      simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 262144 * (b0.toNat - 240) + 4096 * (b1.toNat - 128) + 64 * (b2.toNat - 128) + (b3.toNat - 128) < 2 ^ 32)]
                    have h65536 : 65536 ≤ c.val.toNat := by
                      have h65 := hrange.1
                      change (65536 : Nat) ≤ ((b0 &&& 7).toUInt32 <<< 18 ||| (b1 &&& 63).toUInt32 <<< 12 |||
                        (b2 &&& 63).toUInt32 <<< 6 ||| (b3 &&& 63).toUInt32).toNat at h65
                      rw [hr] at h65
                      simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 262144 * (b0.toNat - 240) + 4096 * (b1.toNat - 128) + 64 * (b2.toNat - 128) + (b3.toNat - 128) < 2 ^ 32), ← hval] using h65
                    have hsz : c.utf8Size = 4 := by
                      simp only [Char.utf8Size]
                      rw [if_neg (by change ¬(c.val.toNat ≤ 127); omega),
                          if_neg (by change ¬(c.val.toNat ≤ 2047); omega),
                          if_neg (by change ¬(c.val.toNat ≤ 65535); omega)]
                    rw [hsz]
                    refine ⟨by omega, ?_⟩
                    unfold String.utf8EncodeChar; dsimp only
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hval]
                    have hdrop : (a.data.toList.drop i).take 4 = [b0, b1, b2, b3] := by
                      rw [List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi0_lt),
                          List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi1_lt),
                          List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi2_lt),
                          List.drop_eq_getElem_cons (by simpa [ByteArray.size] using hi3_lt)]
                      simp only [List.take_succ_cons, List.take_zero, h0', h1', h2', h3']
                    rw [hdrop]
                    simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj]
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · rw [div_262144 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
                          ui8_ofNat_toNat _ (by omega)]; omega
                    · rw [div_4096 _ _ _ _ (by omega) (by omega) (by omega),
                          ui8_ofNat_toNat _ (by omega)]; omega
                    · rw [div_64 _ _ _ _ (by omega) (by omega),
                          ui8_ofNat_toNat _ (by omega)]; omega
                    · rw [mod_64 _ _ _ _ (by omega),
                          ui8_ofNat_toNat _ (by omega)]; omega
                  · rw [if_neg hc123] at h; cases h
          · rw [if_neg h248] at h; cases h

omit sv in
theorem toUTF8_fromUTF8 (bs : ByteArray) (h : String.validateUTF8 bs = true) :
    (String.fromUTF8 bs h).toUTF8 = bs := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold String.toUTF8 String.fromUTF8
  suffices hmain : ∀ (f : ByteArray → Nat → Option Unit) (g : ByteArray → Nat → String → String),
      (f bs 0).isSome = true →
      (∀ a j, f a j = if j < a.size then (do let c ← String.utf8DecodeChar? a j; f a (j + c.utf8Size)) else pure ()) →
      (∀ a j acc', g a j acc' = if j < a.size then
        let c := (String.utf8DecodeChar? a j).getD default
        g a (j + c.utf8Size) (acc'.push c) else acc') →
      (g bs 0 "").data.flatMap String.utf8EncodeChar = bs.data.toList by
    exact hmain _ _ (by unfold String.validateUTF8 at h; exact h)
      (fun a j => by rw_private_eq_def "validateUTF8.loop"; rfl)
      (fun a j acc' => by rw_private_eq_def "fromUTF8.loop"; rfl)
  intro f g htop hf hg
  have hlen : bs.data.toList.length = bs.size := by simp [ByteArray.size]
  have hval : ∀ (k i : Nat) (acc : String), bs.size - i ≤ k →
      (f bs i).isSome = true →
      (g bs i acc).data.flatMap String.utf8EncodeChar =
        acc.data.flatMap String.utf8EncodeChar ++ bs.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i acc hle _
      have hi : ¬(i < bs.size) := by omega
      rw [hg, if_neg hi]
      have hdrop : bs.data.toList.drop i = [] := List.drop_of_length_le (by omega)
      simp [hdrop]
    | succ k ih =>
      intro i acc hle hfi
      rw [hg]
      by_cases hi : i < bs.size
      · rw [if_pos hi]
        rw [hf, if_pos hi] at hfi
        cases hdec : String.utf8DecodeChar? bs i with
        | none => rw [hdec] at hfi; simp [Bind.bind, Option.bind] at hfi
        | some c =>
          rw [hdec] at hfi
          simp only [Bind.bind, Option.bind] at hfi
          dsimp only [Option.getD]
          have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
          obtain ⟨hle_c, henc⟩ := utf8EncodeChar_of_decodeChar? bs i c hdec
          have hrest := ih (i + c.utf8Size) (acc.push c) (by omega) hfi
          rw [hrest]
          have hpush : (acc.push c).data.flatMap String.utf8EncodeChar =
              acc.data.flatMap String.utf8EncodeChar ++ String.utf8EncodeChar c := by
            simp [String.push, List.flatMap_append]
          rw [hpush, List.append_assoc, henc]
          congr 1
          rw [← List.drop_drop, List.take_append_drop]
      · rw [if_neg hi]
        have hdrop : bs.data.toList.drop i = [] := List.drop_of_length_le (by omega)
        simp [hdrop]
  simpa using hval bs.size 0 "" (by omega) htop

end Utf8RoundTrip

/-! ## String algebra and builtin evaluation helpers -/

omit sv in
private theorem string_append_left_inj (p a b : String) : (p ++ a == p ++ b) = (a == b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have hne : p ++ a ≠ p ++ b := by
      intro heq
      have hdata := congrArg String.data heq
      simp only [String.data_append] at hdata
      exact hab (String.ext (List.append_cancel_left hdata))
    simp [beq_false_of_ne hne, beq_false_of_ne hab]

omit sv in
private theorem string_append_right_inj (a b s : String) : (a ++ s == b ++ s) = (a == b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a ++ s ≠ b ++ s := by
      intro heq
      have hdata := congrArg String.data heq
      simp only [String.data_append] at hdata
      exact hab (String.ext (List.append_cancel_right hdata))
    simp [beq_false_of_ne hne, beq_false_of_ne hab]

omit sv in
private theorem string_beq_comm (a b : String) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : b ≠ a := fun hba => h hba.symm
    simp [beq_false_of_ne h, beq_false_of_ne hne]

omit sv in
private theorem string_not_prefix_ne {s1 s2 : String} (h : s1.data.isPrefixOf s2.data = false)
    (sa : String) : (s1 ++ sa == s2) = false := by
  apply beq_false_of_ne
  intro heq
  have hdata := congrArg String.data heq
  rw [String.data_append] at hdata
  have hp : s1.data <+: s2.data := ⟨sa.data, hdata⟩
  have ht := List.isPrefixOf_iff_prefix.mpr hp
  rw [ht] at h; cases h

omit sv in
private theorem string_not_suffix_ne {s1 s2 : String} (h : s1.data.isSuffixOf s2.data = false)
    (sa : String) : (sa ++ s1 == s2) = false := by
  apply beq_false_of_ne
  intro heq
  have hdata := congrArg String.data heq
  rw [String.data_append] at hdata
  have hs : s1.data <:+ s2.data := ⟨sa.data, hdata⟩
  have ht := List.isSuffixOf_iff_suffix.mpr hs
  rw [ht] at h; cases h

omit sv in
private theorem expr_beq_decodeUtf8 {e : Expr}
    (h : (e == .Builtin .DecodeUtf8) = true) : e = .Builtin .DecodeUtf8 := by
  cases e with
  | Builtin b' =>
    cases b' <;> first | rfl | (change false = true at h; cases h)
  | Lit x =>
    rcases x with ⟨c, t⟩
    change false = true at h; cases h
  | _ =>
    change false = true at h; cases h

omit sv in
private theorem expr_beq_encodeUtf8 {e : Expr}
    (h : (e == .Builtin .EncodeUtf8) = true) : e = .Builtin .EncodeUtf8 := by
  cases e with
  | Builtin b' =>
    cases b' <;> first | rfl | (change false = true at h; cases h)
  | Lit x =>
    rcases x with ⟨c, t⟩
    change false = true at h; cases h
  | _ =>
    change false = true at h; cases h

omit sv in
private theorem sameStringAtom_spec {p p' : Expr} (h : sameStringAtom p p' = true) :
    (∃ x y, p = .Var x ∧ p' = .Var y ∧ (x == y) = true) ∨
    (∃ s1 ty1 s2 ty2, p = .Lit (.String s1, ty1) ∧ p' = .Lit (.String s2, ty2) ∧ s1 = s2) := by
  unfold sameStringAtom at h
  split at h
  · exact Or.inl ⟨_, _, rfl, rfl, h⟩
  · exact Or.inr ⟨_, _, _, _, rfl, rfl, beq_iff_eq.mp h⟩
  · cases h

theorem eval_appendString (s1 s2 : String) :
    evalBuiltin .AppendString [.VCon (.String s2), .VCon (.String s1)] =
      some (.VCon (.String (s1 ++ s2))) := by
  rw [show [CekValue.VCon (.String s2), .VCon (.String s1)] =
      [Const.String s2, .String s1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_equalsString (s1 s2 : String) :
    evalBuiltin .EqualsString [.VCon (.String s2), .VCon (.String s1)] =
      some (.VCon (.Bool (s1 == s2))) := by
  rw [show [CekValue.VCon (.String s2), .VCon (.String s1)] =
      [Const.String s2, .String s1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_decodeUtf8_some {w v : CekValue} (h : evalBuiltin .DecodeUtf8 [w] = some v) :
    ∃ bytes, ∃ (hval : String.validateUTF8 bytes = true),
      w = .VCon (.ByteString bytes) ∧ v = .VCon (.String (String.fromUTF8 bytes hval)) := by
  have hpt : evalBuiltinPassThrough .DecodeUtf8 [w] = none := by cases w <;> rfl
  rw [evalBuiltin, hpt] at h
  cases hw : w with
  | VCon cw =>
    rw [hw] at h
    cases cw <;> (try cases h)
    rename_i bytes
    change (match evalBuiltinConst BuiltinFun.DecodeUtf8 [Const.ByteString bytes] with
      | some c => some (CekValue.VCon c)
      | none => none) = some v at h
    rw [show evalBuiltinConst BuiltinFun.DecodeUtf8 [Const.ByteString bytes] =
      (if cByteStringOk sv bytes = true then
        if hval : String.validateUTF8 bytes = true then
          some (Const.String (String.fromUTF8 bytes hval))
        else none
      else none) from rfl] at h
    by_cases hcb : cByteStringOk sv bytes = true
    · rw [if_pos hcb] at h
      by_cases hval : String.validateUTF8 bytes = true
      · rw [dif_pos hval] at h
        cases h
        exact ⟨bytes, hval, rfl, rfl⟩
      · rw [dif_neg hval] at h; cases h
    · rw [if_neg hcb] at h; cases h
  | _ => rw [hw] at h; cases h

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
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

/-! ## `Utf8SourceFacts` Bounds, Holding, and `StringRel` Combinators -/

def Utf8FactsBound (U : List (VarId × VarId)) (env : List VarId) : Prop :=
  ∀ x bs, (x, bs) ∈ U → (envLookupT env x).isSome = true ∧ (envLookupT env bs).isSome = true

def Utf8FactHolds (x bs : VarId) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∃ (ix ibs : Nat) (bytes : ByteArray) (hval : String.validateUTF8 bytes = true),
    envLookupT env x = some ix ∧
    envLookupT env bs = some ibs ∧
    ρ.lookup (ibs + 1) = some (.VCon (.ByteString bytes)) ∧
    ρ.lookup (ix + 1) = some (.VCon (.String (String.fromUTF8 bytes hval)))

def Utf8FactsHold (U : List (VarId × VarId)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ x bs, (x, bs) ∈ U → Utf8FactHolds x bs env ρ

def StringFactsHold (Γ : List (VarId × Expr)) (U : List (VarId × VarId))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ Utf8FactsHold U env ρ

def StringRel (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env → FactsScoped Γ env →
    Utf8FactsBound U env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (StringFactsHold Γ U env) t t'

omit sv in
theorem Utf8FactsBound.nil (env : List VarId) : Utf8FactsBound [] env := by
  intro x bs h; cases h

omit sv in
theorem Utf8FactsHold.nil (env : List VarId) (ρ : CekEnv) : Utf8FactsHold [] env ρ := by
  intro x bs h; cases h

omit sv in
theorem Utf8FactsBound.cons_env {U : List (VarId × VarId)} {env : List VarId}
    (h : Utf8FactsBound U env) (y : VarId) : Utf8FactsBound U (y :: env) := by
  intro x bs hmem
  obtain ⟨hx, hbs⟩ := h x bs hmem
  constructor
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]
  · rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem Utf8FactsBound.add {U : List (VarId × VarId)} {env : List VarId} {x bs : VarId}
    (h : Utf8FactsBound U env) (hx : (envLookupT env x).isSome = true)
    (hbs : (envLookupT env bs).isSome = true) : Utf8FactsBound ((x, bs) :: U) env := by
  intro x' bs' hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact ⟨hx, hbs⟩
  · exact h x' bs' hmem

omit sv in
theorem dropUtf8Facts_bound {U : List (VarId × VarId)} {env : List VarId} {y : VarId}
    (hU : Utf8FactsBound U env) (hy : (envLookupT env y).isNone = true) :
    dropUtf8Facts y U = U := by
  unfold dropUtf8Facts
  induction U with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x, bs⟩ := entry
    obtain ⟨hx, hbs⟩ := hU x bs (.head _)
    have hxy : (x == y) = false := envLookupT_extend_neq hx hy
    have hbs_y : (bs == y) = false := envLookupT_extend_neq hbs hy
    rw [List.filter_cons_of_pos (by simp [hxy, hbs_y]),
        ih (fun x' bs' hmem => hU x' bs' (.tail _ hmem))]

omit sv in
theorem Utf8FactHolds.extend {x bs : VarId} {env : List VarId} {ρ : CekEnv} {y : VarId}
    (w : CekValue) (h : Utf8FactHolds x bs env ρ)
    (hx : (envLookupT env x).isSome = true) (hbs : (envLookupT env bs).isSome = true)
    (hy : (envLookupT env y).isNone = true) :
    Utf8FactHolds x bs (y :: env) (ρ.extend w) := by
  have stepVar : ∀ {z : VarId} {iz : Nat}, (envLookupT env z).isSome = true →
      envLookupT env z = some iz → envLookupT (y :: env) z = some (iz + 1) := by
    intro z iz hzs hz
    have hne := envLookupT_extend_neq hzs hy
    rw [envLookupT_cons_neq y z env (varId_beq_false_symm hne), hz]; rfl
  obtain ⟨ix, ibs, bytes, hval, hix, hibs, hvbs, hvx⟩ := h
  exact ⟨ix + 1, ibs + 1, bytes, hval, stepVar hx hix, stepVar hbs hibs, hvbs, hvx⟩

omit sv in
theorem Utf8FactsHold.extend {U : List (VarId × VarId)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (w : CekValue) (h : Utf8FactsHold U env ρ)
    (hU : Utf8FactsBound U env) (hy : (envLookupT env y).isNone = true) :
    Utf8FactsHold U (y :: env) (ρ.extend w) := by
  intro x bs hmem
  obtain ⟨hx, hbs⟩ := hU x bs hmem
  exact (h x bs hmem).extend w hx hbs hy

omit sv in
theorem Utf8FactsHold.add {U : List (VarId × VarId)} {env : List VarId} {ρ : CekEnv}
    {x bs : VarId} (h : Utf8FactsHold U env ρ)
    (hxf : Utf8FactHolds x bs env ρ) : Utf8FactsHold ((x, bs) :: U) env ρ := by
  intro x' bs' hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact hxf
  · exact h x' bs' hmem

theorem StringFactsHold.extend {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : StringFactsHold Γ U env ρ) (hU : Utf8FactsBound U env)
    (hy : (envLookupT env y).isNone = true) (hnone : Γ.find? (fun e => e.1 == y) = none) :
    StringFactsHold Γ U (y :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.extend w hU hy⟩

omit sv in
theorem Utf8FactHolds.congr {x x' bs : VarId} {env : List VarId} {ρ : CekEnv}
    (hxx : (x == x') = true) (h : Utf8FactHolds x bs env ρ) :
    Utf8FactHolds x' bs env ρ := by
  have hcongr := envLookupT_congr hxx env
  obtain ⟨ix, ibs, bytes, hval, hix, hibs, hvbs, hvx⟩ := h
  exact ⟨ix, ibs, bytes, hval, by rw [← hcongr]; exact hix, hibs, hvbs, hvx⟩

omit sv in
theorem lookupUtf8Source_holds {U : List (VarId × VarId)} {x bs : VarId}
    {env : List VarId} {ρ : CekEnv}
    (hlook : lookupUtf8Source U x = some bs) (hU : Utf8FactsHold U env ρ) :
    Utf8FactHolds x bs env ρ := by
  unfold lookupUtf8Source at hlook
  cases hf : U.find? (fun entry => entry.1 == x) with
  | none => rw [hf] at hlook; cases hlook
  | some entry =>
    rw [hf] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
    rcases entry with ⟨y, bs'⟩
    dsimp only at hlook
    cases hlook
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (y == x) = true := by simpa using List.find?_some hf
    exact (hU y bs hmem).congr hbeq

omit sv in
theorem lookupUtf8Source_bound {U : List (VarId × VarId)} {x bs : VarId} {env : List VarId}
    (hlook : lookupUtf8Source U x = some bs) (hU : Utf8FactsBound U env) :
    (envLookupT env x).isSome = true ∧ (envLookupT env bs).isSome = true := by
  unfold lookupUtf8Source at hlook
  cases hf : U.find? (fun entry => entry.1 == x) with
  | none => rw [hf] at hlook; cases hlook
  | some entry =>
    rw [hf] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
    rcases entry with ⟨y, bs'⟩
    dsimp only at hlook
    cases hlook
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq : (y == x) = true := by simpa using List.find?_some hf
    obtain ⟨hx, hbs⟩ := hU y bs hmem
    exact ⟨by rw [← envLookupT_congr hbeq]; exact hx, hbs⟩

theorem StringRel.refl (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (e : Expr) :
    StringRel Γ U e e :=
  fun _ t _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem StringRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr} (h : StringRel Γ [] e e') :
    FactRel (fun _ => True) PF Γ e e' := by
  intro env t _ hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs (Utf8FactsBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, Utf8FactsHold.nil env ρ⟩⟩

theorem StringRel.of_factRel {Γ : List (VarId × Expr)} {U : List (VarId × VarId)} {e e' : Expr}
    (h : FactRel (fun _ => True) PF Γ e e') : StringRel Γ U e e' := by
  intro env t hd hf hk hs _ hlow
  obtain ⟨t', ht', hr⟩ := h env t (fun _ _ => trivial) hd hf hk hs hlow
  exact ⟨t', ht', hr.mono fun _ hF => hF.1⟩

theorem StringRel.trans {Γ : List (VarId × Expr)} {U : List (VarId × VarId)} {a b c : Expr}
    (h₁ : StringRel Γ U a b) (h₂ : StringRel Γ U b c)
    (hfr : ∀ env, freshIn env a = true → freshIn env b = true) :
    StringRel Γ U a c := by
  intro env t hd hf hk hs hU hlow
  obtain ⟨t', ht', r₁⟩ := h₁ env t hd hf hk hs hU hlow
  obtain ⟨t'', ht'', r₂⟩ := h₂ env t' hd (hfr env hf) hk hs hU ht'
  exact ⟨t'', ht'', r₁.trans r₂⟩

theorem StringRel.congr_left {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {e₀ e e' : Expr} (h : StringRel Γ U e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : StringRel Γ U e e' := by
  intro env t hd hf hk hs hU ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hs hU ht

theorem StringRel.congr_right {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {e e₀ e' : Expr} (h : StringRel Γ U e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : StringRel Γ U e e' := by
  intro env t hd hf hk hs hU ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs hU ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem StringRel.lam_drop {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {x : VarId} {b b' : Expr} (h : StringRel (dropEnvFact x Γ) (dropUtf8Facts x U) b b') :
    StringRel Γ U (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hs hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hk_eq := dropEnvFact_bound hk hfresh.1
  have hU_eq := dropUtf8Facts_bound hU hfresh.1
  have hU' := hU.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb hd' hfresh.2 (by rw [hk_eq]; exact hk')
    (by rw [hk_eq]; exact hs') (by rw [hU_eq]; exact hU') htb
  rw [hk_eq, hU_eq] at hr
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => StringFactsHold.extend v hF hU hfresh.1 hnone) (by simpa using hr)

theorem StringRel.fix_lam {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {f x : VarId} {b b' : Expr} (h : StringRel Γ U b b') :
    StringRel Γ U (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hU hlow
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
      have : (s == f) = false := varId_beq_false_symm hfs
      simp only [this, Bool.false_eq_true, if_false]; simpa using hf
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
    obtain ⟨hd₁, hk₁, hs₁, hn₁⟩ := enter_binder (x := s) hd hk hsc (by simp [hs_env])
    obtain ⟨hd₂, hk₂, hs₂, hn₂⟩ := enter_binder hd₁ hk₁ hs₁ hf'
    obtain ⟨hd₃, hk₃, hs₃, hn₃⟩ := enter_binder hd₂ hk₂ hs₂ hx'
    have hU₁ := hU.cons_env s
    have hU₂ := hU₁.cons_env f
    have hU₃ := hU₂.cons_env x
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
    obtain ⟨tb', htb', hr⟩ := h (x :: f :: s :: env) tb hd₃ hfresh₃ hk₃ hs₃ hU₃ htb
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
      exact StringFactsHold.extend v₃
        (StringFactsHold.extend v₂
          (StringFactsHold.extend v₁ hF hU (by simp [hs_env]) hn₁)
          hU₁ hf' hn₂)
        hU₂ hx' hn₃

theorem StringRel.fix_lam_drop {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {f x : VarId} {b b' : Expr}
    (h : StringRel (dropEnvFact x (dropEnvFact f Γ)) (dropUtf8Facts x (dropUtf8Facts f U)) b b') :
    StringRel Γ U (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hd hfresh hk hsc hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx_none : (envLookupT env x).isNone = true := isNone_of_cons_isNone hfresh.2.1
  have hk_eq : dropEnvFact x (dropEnvFact f Γ) = Γ := by
    rw [dropEnvFact_bound hk hfresh.1, dropEnvFact_bound hk hfx_none]
  have hU_eq : dropUtf8Facts x (dropUtf8Facts f U) = U := by
    rw [dropUtf8Facts_bound hU hfresh.1, dropUtf8Facts_bound hU hfx_none]
  rw [hk_eq, hU_eq] at h
  exact StringRel.fix_lam h env t hd (by simp [freshIn, hfresh.1, hfresh.2.1, hfresh.2.2]) hk hsc hU hlow

theorem StringRel.delay {Γ : List (VarId × Expr)} {U : List (VarId × VarId)} {b b' : Expr}
    (h : StringRel Γ U b b') : StringRel Γ U (.Delay b) (.Delay b') := by
  intro env t hd hfresh hk hs hU hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hU htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem StringRel.force {Γ : List (VarId × Expr)} {U : List (VarId × VarId)} {b b' : Expr}
    (h : StringRel Γ U b b') : StringRel Γ U (.Force b) (.Force b') := by
  intro env t hd hfresh hk hs hU hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hU htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem StringRel.app {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {f f' a a' : Expr} (hf : StringRel Γ U f f') (ha : StringRel Γ U a a') :
    StringRel Γ U (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hs hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hs hU htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hs hU hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem StringRel.list {Γ : List (VarId × Expr)} {U : List (VarId × VarId)} :
    ∀ {es es' : List Expr}, ListRel (StringRel Γ U) es es' →
      ∀ env ts, EnvDistinct env → freshInList env es = true → KeysBound Γ env →
        FactsScoped Γ env → Utf8FactsBound U env → MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (StringFactsHold Γ U env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hd, hfresh, hk, hs, hU, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hd hfresh.1 hk hs hU he
        obtain ⟨tes', htes', hrs⟩ := StringRel.list h.2 env tes hd hfresh.2 hk hs hU hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem StringRel.constr {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {tag : Nat} {es es' : List Expr} (h : ListRel (StringRel Γ U) es es') :
    StringRel Γ U (.Constr tag es) (.Constr tag es') := by
  intro env t hd hfresh hk hs hU hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := StringRel.list h env ts hd hfresh hk hs hU hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem StringRel.case {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {s s' : Expr} {alts alts' : List Expr}
    (hs : StringRel Γ U s s') (halts : ListRel (StringRel Γ U) alts alts') :
    StringRel Γ U (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hU hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hd hfresh.1 hk hsc hU hts
  obtain ⟨talts', htalts', hra⟩ := StringRel.list halts env talts hd hfresh.2 hk hsc hU htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

private theorem decodeUtf8_var_value {Γ : List (VarId × Expr)} {fn : Expr} {bs : VarId}
    {env : List VarId} {ρ : CekEnv} {tr : Term} {v : CekValue}
    (hres : resolveHead 64 Γ fn = .Builtin .DecodeUtf8)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (htr : lowerTotalExpr env (.App fn (.Var bs)) = some tr) (hv : Halts ρ tr v) :
    ∃ ibs bytes, ∃ (hval : String.validateUTF8 bytes = true),
      envLookupT env bs = some ibs ∧
      ρ.lookup (ibs + 1) = some (.VCon (.ByteString bytes)) ∧
      v = .VCon (.String (String.fromUTF8 bytes hval)) := by
  obtain ⟨tfn, tbs, htfn, htbs, rfl⟩ := lowerTotalExpr_app_some htr
  obtain ⟨ibs, hibs, rfl⟩ := lowerTotalExpr_var_some htbs
  obtain ⟨wfn, wbs, hwfn, hwbs, rest⟩ := halts_apply hv
  have hwfn' := resolveHead_forced_halts 64 Γ fn hres (b := .DecodeUtf8) (rem := .one .argV) rfl
    (hF.mono PF_produces) hd htfn
  rw [halts_unique hwfn hwfn'] at rest
  have hwbs_eq : ∃ w, ρ.lookup (ibs + 1) = some w ∧ w = wbs := by
    cases hl : ρ.lookup (ibs + 1) with
    | some w =>
      exact ⟨w, rfl, halts_unique (halts_var_of_lookup hl) hwbs⟩
    | none =>
      obtain ⟨n, hn⟩ := hwbs
      cases n with
      | zero => simp [steps] at hn
      | succ n =>
        dsimp [steps] at hn
        simp only [step, hl] at hn
        rw [steps_error] at hn
        cases hn
  obtain ⟨w, hlk, rfl⟩ := hwbs_eq
  rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
  · cases imp
  · cases heq
    rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
    · cases ht
    · obtain ⟨bytes, hval, rfl, rfl⟩ := eval_decodeUtf8_some heval
      exact ⟨ibs, bytes, hval, hibs, hlk, rfl⟩

theorem StringRel.let_single_drop {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {x : VarId} {er : Bool} {r r' body body' : Expr}
    (hr : StringRel Γ U r r')
    (hfr' : ∀ env, freshIn env r = true → freshIn env r' = true)
    (hbody : StringRel ((x, r') :: dropEnvFact x Γ)
      (match extractDecodeUtf8Var Γ r' with
       | some bs => if x != bs then (x, bs) :: dropUtf8Facts x U else dropUtf8Facts x U
       | none => dropUtf8Facts x U)
      body body') :
    StringRel Γ U (.Let [(x, r, er)] body) (.Let [(x, r', er)] body') := by
  intro env t hd hfresh hk hsc hU hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc hU htr
  have hk_eq := dropEnvFact_bound hk hx
  have hU_eq := dropUtf8Facts_bound hU hx
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hsc.push (by simp [htr'])
  have hU' := hU.cons_env x
  have hk'' : KeysBound ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hk'
  have hs'' : FactsScoped ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hs'
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb
  have hrhs : FactRefines env.length (StringFactsHold Γ U env)
      (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  cases hex : extractDecodeUtf8Var Γ r' with
  | none =>
    rw [hex] at hbody
    dsimp only at hbody
    have hU'' : Utf8FactsBound (dropUtf8Facts x U) (x :: env) := by rw [hU_eq]; exact hU'
    obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk'' hs'' hU'' htb
    rw [hk_eq, hU_eq] at hrb
    refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
    simp only [List.length_cons] at hrb
    have hbd : FactRefines env.length (StringFactsHold Γ U env)
        (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
      apply factRefines_let 0 0 closedTr' _ hrb
      intro ρ v hF hv
      exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩, hF.2.extend v hU hx⟩
    exact hrhs.trans hbd
  | some bs =>
    rw [hex] at hbody
    dsimp only at hbody
    by_cases hne : (x != bs) = true
    · rw [if_pos hne] at hbody
      unfold extractDecodeUtf8Var at hex
      cases r' with
      | App fn arg =>
        cases arg with
        | Var bs' =>
          dsimp only at hex
          split at hex
          · rename_i hres
            simp only [Option.some.injEq] at hex
            subst hex
            obtain ⟨tfn, tbs', htfn, htbs', _⟩ := lowerTotalExpr_app_some htr'
            obtain ⟨ibs0, hibs0, _⟩ := lowerTotalExpr_var_some htbs'
            have hbs_bound : (envLookupT (x :: env) bs').isSome = true := by
              rw [envLookupT_cons]; split <;> simp [hibs0]
            have hx_bound : (envLookupT (x :: env) x).isSome = true := by
              simp [envLookupT_cons, varId_beq_self]
            have hU'' : Utf8FactsBound ((x, bs') :: dropUtf8Facts x U) (x :: env) := by
              rw [hU_eq]; exact hU'.add hx_bound hbs_bound
            obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk'' hs'' hU'' htb
            rw [hk_eq, hU_eq] at hrb
            refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
            simp only [List.length_cons] at hrb
            have hbd : FactRefines env.length (StringFactsHold Γ U env)
                (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
              apply factRefines_let 0 0 closedTr' _ hrb
              intro ρ v hF hv
              refine ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩, ?_⟩
              refine (hF.2.extend v hU hx).add ?_
              have hres' : resolveHead 64 Γ fn = .Builtin .DecodeUtf8 :=
                expr_beq_decodeUtf8 hres
              obtain ⟨ibs, bytes, hval, hibs, hlk, rfl⟩ :=
                decodeUtf8_var_value hres' hF.1 hd htr' hv
              have hx_bs_false : (x == bs') = false := by
                cases hxb : (x == bs') with
                | false => rfl
                | true => simp [bne, hxb] at hne
              refine ⟨0, ibs + 1, bytes, hval, by simp [envLookupT_cons, varId_beq_self],
                by rw [envLookupT_cons_neq x bs' env hx_bs_false, hibs]; rfl, ?_, ?_⟩
              · exact hlk
              · rfl
            exact hrhs.trans hbd
          · cases hex
        | _ => simp at hex
      | _ => simp at hex
    · rw [if_neg hne] at hbody
      have hU'' : Utf8FactsBound (dropUtf8Facts x U) (x :: env) := by rw [hU_eq]; exact hU'
      obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk'' hs'' hU'' htb
      rw [hk_eq, hU_eq] at hrb
      refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
      simp only [List.length_cons] at hrb
      have hbd : FactRefines env.length (StringFactsHold Γ U env)
          (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
        apply factRefines_let 0 0 closedTr' _ hrb
        intro ρ v hF hv
        exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩, hF.2.extend v hU hx⟩
      exact hrhs.trans hbd

/-! ## `FactRel` and `StringRel` proofs for Rules 1–5 -/

/-- Rule 1: `EqualsString (AppendString p a) (AppendString p' b) ⟶ EqualsString a b`. -/
theorem commonPrefixCancel_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {p p' a b : Expr} (hsame : sameStringAtom p p' = true)
    (hp : knownString 64 Γ p = true) (ha : knownString 64 Γ a = true)
    (hb : knownString 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.App (.App (.Builtin .AppendString) p) a))
        (.App (.App (.Builtin .AppendString) p') b))
      (.App (.App (.Builtin .EqualsString) a) b) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨_, hfa_app⟩, hfb_app⟩ := hfresh
  obtain ⟨tp_app, tb_app, htp_app, htb_app, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tp, ta, htp, hta, rfl⟩ := lowerTotalExpr_binary htp_app
  obtain ⟨tp', tb, htp', htb, rfl⟩ := lowerTotalExpr_binary htb_app
  refine ⟨.Apply (.Apply (.Builtin .EqualsString) ta) tb,
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb], ?_⟩
  intro ρ π henv hlen hπ hF
  rcases sameStringAtom_spec hsame with ⟨x, y, rfl, rfl, hxy⟩ | ⟨sp, ty1, sp', ty2, rfl, rfl, rfl⟩
  · -- Var x, Var y
    obtain ⟨ip, hip, rfl⟩ := lowerTotalExpr_var_some htp
    rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hip] at htp'; cases htp'
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ip + 1) (by omega)
      (by have := envLookupT_bound env x ip hip; omega)
    obtain ⟨sp, rfl⟩ := knownString_sound PF_produces 64 Γ (.Var x) hp hF hd htp (halts_var_of_lookup hw)
    have hsrc1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
          (.Apply (.Apply (.Builtin .AppendString) (.Var (ip + 1))) ta))
          (.Apply (.Apply (.Builtin .AppendString) (.Var (ip + 1))) tb)))
        (.compute (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) (.Var (ip + 1))) tb) ρ :: π) ρ ta) := by
      refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _)) ?_
      refine reaches_trans (reaches_of_steps 4 (bin_head .AppendString _ ρ _ _)) ?_
      refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
      exact reaches_of_steps 2 (bin_mid (b := .AppendString) rfl _ ρ ta _)
    have htgt1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta) tb))
        (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) ρ ta) :=
      reaches_of_steps 4 (bin_head .EqualsString π ρ ta tb)
    refine obsRefines_of_reaches hsrc1 htgt1 ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
    have hsrc2 : Reaches
        (.ret (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) (.Var (ip + 1))) tb) ρ :: π)
          (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sp ++ sa))] (.one .argV)) :: π) ρ tb) := by
      refine reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString sp sa))) ?_
      refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ _ _)) ?_
      refine reaches_trans (reaches_of_steps 4 (bin_head .AppendString _ ρ _ _)) ?_
      refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
      exact reaches_of_steps 2 (bin_mid (b := .AppendString) rfl _ ρ tb _)
    have htgt2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ tb _)
    refine obsRefines_of_reaches hsrc2 htgt2 ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨sb, rfl⟩ := knownString_sound PF_produces 64 Γ b hb hF hd htb hvb
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sp ++ sa))] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sp ++ sa == sp ++ sb)))) :=
      reaches_trans
        (reaches_of_steps 1 (bin_final (eval_appendString sp sb)))
        (reaches_of_steps 1 (bin_final (eval_equalsString (sp ++ sa) (sp ++ sb))))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sa == sb)))) :=
      reaches_of_steps 1 (bin_final (eval_equalsString sa sb))
    rw [string_append_left_inj] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
  · -- Lit (.String sp, ty1), Lit (.String sp, ty2)
    rw [lowerTotalExpr_lit] at htp htp'; cases htp; cases htp'
    have hsrc1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
          (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String sp, ty1))) ta))
          (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String sp, ty2))) tb)))
        (.compute (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String sp, ty2))) tb) ρ :: π)
          ρ ta) :=
      reaches_trans (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _))
        (bin_left_lit_reaches (b := .AppendString) rfl _ ρ (.String sp) ty1 ta)
    have htgt1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta) tb))
        (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) ρ ta) :=
      reaches_of_steps 4 (bin_head .EqualsString π ρ ta tb)
    refine obsRefines_of_reaches hsrc1 htgt1 ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
    have hsrc2 : Reaches
        (.ret (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String sp, ty2))) tb) ρ :: π)
          (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sp ++ sa))] (.one .argV)) :: π) ρ tb) :=
      reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString sp sa)))
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ _ _))
          (bin_left_lit_reaches (b := .AppendString) rfl _ ρ (.String sp) ty2 tb))
    have htgt2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ tb _)
    refine obsRefines_of_reaches hsrc2 htgt2 ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨sb, rfl⟩ := knownString_sound PF_produces 64 Γ b hb hF hd htb hvb
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendString [.VCon (.String sp)] (.one .argV)) ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sp ++ sa))] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sp ++ sa == sp ++ sb)))) :=
      reaches_trans
        (reaches_of_steps 1 (bin_final (eval_appendString sp sb)))
        (reaches_of_steps 1 (bin_final (eval_equalsString (sp ++ sa) (sp ++ sb))))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sa == sb)))) :=
      reaches_of_steps 1 (bin_final (eval_equalsString sa sb))
    rw [string_append_left_inj] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 2: `EqualsString (AppendString a s) (AppendString b s') ⟶ EqualsString a b`. -/
theorem commonSuffixCancel_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a s b s' : Expr} (hsame : sameStringAtom s s' = true)
    (hs : knownString 64 Γ s = true) (ha : knownString 64 Γ a = true)
    (hb : knownString 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.App (.App (.Builtin .AppendString) a) s))
        (.App (.App (.Builtin .AppendString) b) s'))
      (.App (.App (.Builtin .EqualsString) a) b) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ta_app, tb_app, hta_app, htb_app, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, ts, hta, hts, rfl⟩ := lowerTotalExpr_binary hta_app
  obtain ⟨tb, ts', htb, hts', rfl⟩ := lowerTotalExpr_binary htb_app
  refine ⟨.Apply (.Apply (.Builtin .EqualsString) ta) tb,
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb], ?_⟩
  intro ρ π henv hlen hπ hF
  rcases sameStringAtom_spec hsame with ⟨x, y, rfl, rfl, hxy⟩ | ⟨ss, ty1, ss', ty2, rfl, rfl, rfl⟩
  · -- Var x, Var y
    obtain ⟨is, his, rfl⟩ := lowerTotalExpr_var_some hts
    rw [lowerTotalExpr_var, ← envLookupT_congr hxy, his] at hts'; cases hts'
    obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := is + 1) (by omega)
      (by have := envLookupT_bound env x is his; omega)
    obtain ⟨ss, rfl⟩ := knownString_sound PF_produces 64 Γ (.Var x) hs hF hd hts (halts_var_of_lookup hw)
    have hsrc1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
          (.Apply (.Apply (.Builtin .AppendString) ta) (.Var (is + 1))))
          (.Apply (.Apply (.Builtin .AppendString) tb) (.Var (is + 1)))))
        (.compute (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Var (is + 1)) ρ ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) tb) (.Var (is + 1))) ρ :: π) ρ ta) :=
      reaches_trans (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _))
        (reaches_of_steps 4 (bin_head .AppendString _ ρ ta _))
    have htgt1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta) tb))
        (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) ρ ta) :=
      reaches_of_steps 4 (bin_head .EqualsString π ρ ta tb)
    refine obsRefines_of_reaches hsrc1 htgt1 ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
    have hsrc2 : Reaches
        (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Var (is + 1)) ρ ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) tb) (.Var (is + 1))) ρ :: π)
          (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Var (is + 1)) ρ ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sa ++ ss))] (.one .argV)) :: π) ρ tb) := by
      refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendString) rfl _ ρ _ _)) ?_
      refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
      refine reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString sa ss))) ?_
      refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ _ _)) ?_
      exact reaches_of_steps 4 (bin_head .AppendString _ ρ tb _)
    have htgt2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ tb _)
    refine obsRefines_of_reaches hsrc2 htgt2 ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨sb, rfl⟩ := knownString_sound PF_produces 64 Γ b hb hF hd htb hvb
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Var (is + 1)) ρ ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sa ++ ss))] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sa ++ ss == sb ++ ss)))) := by
      refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendString) rfl _ ρ _ _)) ?_
      refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
      refine reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString sb ss))) ?_
      exact reaches_of_steps 1 (bin_final (eval_equalsString (sa ++ ss) (sb ++ ss)))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sa == sb)))) :=
      reaches_of_steps 1 (bin_final (eval_equalsString sa sb))
    rw [string_append_right_inj] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
  · -- Lit (.String ss, ty1), Lit (.String ss, ty2)
    rw [lowerTotalExpr_lit] at hts hts'; cases hts; cases hts'
    have hsrc1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
          (.Apply (.Apply (.Builtin .AppendString) ta) (.Constant (.String ss, ty1))))
          (.Apply (.Apply (.Builtin .AppendString) tb) (.Constant (.String ss, ty2)))))
        (.compute (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String ss, ty1)) ρ ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) tb) (.Constant (.String ss, ty2))) ρ :: π)
          ρ ta) :=
      reaches_trans (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _))
        (reaches_of_steps 4 (bin_head .AppendString _ ρ ta _))
    have htgt1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta) tb))
        (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) ρ ta) :=
      reaches_of_steps 4 (bin_head .EqualsString π ρ ta tb)
    refine obsRefines_of_reaches hsrc1 htgt1 ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
    have hsrc2 : Reaches
        (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String ss, ty1)) ρ ::
          .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg (.Apply (.Apply (.Builtin .AppendString) tb) (.Constant (.String ss, ty2))) ρ :: π)
          (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String ss, ty2)) ρ ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sa ++ ss))] (.one .argV)) :: π) ρ tb) :=
      reaches_trans (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sa ss))
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ _ _))
          (reaches_of_steps 4 (bin_head .AppendString _ ρ tb _)))
    have htgt2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
          .arg tb ρ :: π) (.VCon (.String sa)))
        (.compute (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ tb _)
    refine obsRefines_of_reaches hsrc2 htgt2 ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨sb, rfl⟩ := knownString_sound PF_produces 64 Γ b hb hF hd htb hvb
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String ss, ty2)) ρ ::
          .funV (.VBuiltin .EqualsString [.VCon (.String (sa ++ ss))] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sa ++ ss == sb ++ ss)))) :=
      reaches_trans (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sb ss))
        (reaches_of_steps 1 (bin_final (eval_equalsString (sa ++ ss) (sb ++ ss))))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [.VCon (.String sa)] (.one .argV)) :: π)
          (.VCon (.String sb)))
        (.ret π (.VCon (.Bool (sa == sb)))) :=
      reaches_of_steps 1 (bin_final (eval_equalsString sa sb))
    rw [string_append_right_inj] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 3a (forward match): `EqualsString (AppendString s1 a) s2 ⟶ EqualsString a rem`. -/
theorem litPrefix_match_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 rem : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (hconcat : s1 ++ rem = s2) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString)
        (.App (.App (.Builtin .AppendString) (.Lit (.String s1, ty1))) a))
        (.Lit (.String s2, ty2)))
      (.App (.App (.Builtin .EqualsString) a) (.Lit (.String rem, .AtomicType .TypeString))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tapp, ts2, htapp, hts2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ts1, ta, hts1, hta, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Apply (.Apply (.Builtin .EqualsString) ta)
      (.Constant (.String rem, .AtomicType .TypeString)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π henv hlen hπ hF
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
        (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String s1, ty1))) ta))
        (.Constant (.String s2, ty2))))
      (.compute (.funV (.VBuiltin .AppendString [.VCon (.String s1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String s2, ty2)) ρ :: π) ρ ta) := reaches_trans
    (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _))
    (bin_left_lit_reaches (b := .AppendString) rfl _ ρ (.String s1) ty1 ta)
  have htgt : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta)
        (.Constant (.String rem, .AtomicType .TypeString))))
      (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 (bin_head .EqualsString π ρ ta _)
  refine obsRefines_of_reaches hsrc htgt ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hfinL : Reaches
      (.ret (.funV (.VBuiltin .AppendString [.VCon (.String s1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String s2, ty2)) ρ :: π) (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (s1 ++ sa == s2)))) :=
    reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString s1 sa)))
      (bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString (s1 ++ sa) s2))
  have hfinR : Reaches
      (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (sa == rem)))) :=
    bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString sa rem)
  rw [show (s1 ++ sa == s2) = (sa == rem) by rw [← hconcat, string_append_left_inj]] at hfinL
  exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 3b (symmetric match): `EqualsString s2 (AppendString s1 a) ⟶ EqualsString a rem`. -/
theorem litPrefix_match_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 rem : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (hconcat : s1 ++ rem = s2) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.Lit (.String s2, ty2)))
        (.App (.App (.Builtin .AppendString) (.Lit (.String s1, ty1))) a))
      (.App (.App (.Builtin .EqualsString) a) (.Lit (.String rem, .AtomicType .TypeString))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ts2, tapp, hts2, htapp, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ts1, ta, hts1, hta, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Apply (.Apply (.Builtin .EqualsString) ta)
      (.Constant (.String rem, .AtomicType .TypeString)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π henv hlen hπ hF
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) (.Constant (.String s2, ty2)))
        (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String s1, ty1))) ta)))
      (.compute (.funV (.VBuiltin .AppendString [.VCon (.String s1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsString [.VCon (.String s2)] (.one .argV)) :: π) ρ ta) := reaches_trans
    (bin_left_lit_reaches (b := .EqualsString) rfl π ρ (.String s2) ty2 _)
    (bin_left_lit_reaches (b := .AppendString) rfl _ ρ (.String s1) ty1 ta)
  have htgt : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta)
        (.Constant (.String rem, .AtomicType .TypeString))))
      (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 (bin_head .EqualsString π ρ ta _)
  refine obsRefines_of_reaches hsrc htgt ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hfinL : Reaches
      (.ret (.funV (.VBuiltin .AppendString [.VCon (.String s1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsString [.VCon (.String s2)] (.one .argV)) :: π)
        (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (s2 == s1 ++ sa)))) :=
    reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString s1 sa)))
      (reaches_of_steps 1 (bin_final (eval_equalsString s2 (s1 ++ sa))))
  have hfinR : Reaches
      (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (sa == rem)))) :=
    bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString sa rem)
  rw [show (s2 == s1 ++ sa) = (sa == rem) by
    rw [← hconcat, string_append_left_inj, string_beq_comm]] at hfinL
  exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 3a (forward mismatch): `EqualsString (AppendString s1 a) s2 ⟶ False`. -/
theorem litPrefix_mismatch_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (htot : totalWithFacts 64 Γ a = true)
    (hnot : s1.data.isPrefixOf s2.data = false) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString)
        (.App (.App (.Builtin .AppendString) (.Lit (.String s1, ty1))) a))
        (.Lit (.String s2, ty2)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.1.2.2
  obtain ⟨tapp, ts2, htapp, hts2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ts1, ta, hts1, hta, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
    (wellSized_of_wellFormed henv) hta
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
        (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String s1, ty1))) ta))
        (.Constant (.String s2, ty2))))
      (.ret π (.VCon (.Bool (s1 ++ sa == s2)))) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _)) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .AppendString) rfl _ ρ (.String s1) ty1 ta) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString s1 sa))) ?_
    exact bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString (s1 ++ sa) s2)
  rw [string_not_prefix_ne hnot sa] at hsrc
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3b (symmetric mismatch): `EqualsString s2 (AppendString s1 a) ⟶ False`. -/
theorem litPrefix_mismatch_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (htot : totalWithFacts 64 Γ a = true)
    (hnot : s1.data.isPrefixOf s2.data = false) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.Lit (.String s2, ty2)))
        (.App (.App (.Builtin .AppendString) (.Lit (.String s1, ty1))) a))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.2.2
  obtain ⟨ts2, tapp, hts2, htapp, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ts1, ta, hts1, hta, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
    (wellSized_of_wellFormed henv) hta
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) (.Constant (.String s2, ty2)))
        (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String s1, ty1))) ta)))
      (.ret π (.VCon (.Bool (s2 == s1 ++ sa)))) := by
    refine reaches_trans (bin_left_lit_reaches (b := .EqualsString) rfl π ρ (.String s2) ty2 _) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .AppendString) rfl _ ρ (.String s1) ty1 ta) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (reaches_of_steps 1 (bin_final (eval_appendString s1 sa))) ?_
    exact reaches_of_steps 1 (bin_final (eval_equalsString s2 (s1 ++ sa)))
  rw [string_beq_comm, string_not_prefix_ne hnot sa] at hsrc
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4a (forward match): `EqualsString (AppendString a s1) s2 ⟶ EqualsString a rem`. -/
theorem litSuffix_match_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 rem : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (hconcat : rem ++ s1 = s2) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString)
        (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, ty1))))
        (.Lit (.String s2, ty2)))
      (.App (.App (.Builtin .EqualsString) a) (.Lit (.String rem, .AtomicType .TypeString))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tapp, ts2, htapp, hts2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, ts1, hta, hts1, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Apply (.Apply (.Builtin .EqualsString) ta)
      (.Constant (.String rem, .AtomicType .TypeString)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π henv hlen hπ hF
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
        (.Apply (.Apply (.Builtin .AppendString) ta) (.Constant (.String s1, ty1))))
        (.Constant (.String s2, ty2))))
      (.compute (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
        .arg (.Constant (.String s1, ty1)) ρ ::
        .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String s2, ty2)) ρ :: π) ρ ta) := reaches_trans
    (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _))
    (reaches_of_steps 4 (bin_head .AppendString _ ρ ta _))
  have htgt : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta)
        (.Constant (.String rem, .AtomicType .TypeString))))
      (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 (bin_head .EqualsString π ρ ta _)
  refine obsRefines_of_reaches hsrc htgt ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hfinL : Reaches
      (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
        .arg (.Constant (.String s1, ty1)) ρ ::
        .funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String s2, ty2)) ρ :: π) (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (sa ++ s1 == s2)))) :=
    reaches_trans (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sa s1))
      (bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString (sa ++ s1) s2))
  have hfinR : Reaches
      (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (sa == rem)))) :=
    bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString sa rem)
  rw [show (sa ++ s1 == s2) = (sa == rem) by rw [← hconcat, string_append_right_inj]] at hfinL
  exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 4b (symmetric match): `EqualsString s2 (AppendString a s1) ⟶ EqualsString a rem`. -/
theorem litSuffix_match_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 rem : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (hconcat : rem ++ s1 = s2) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.Lit (.String s2, ty2)))
        (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, ty1))))
      (.App (.App (.Builtin .EqualsString) a) (.Lit (.String rem, .AtomicType .TypeString))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ts2, tapp, hts2, htapp, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, ts1, hta, hts1, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Apply (.Apply (.Builtin .EqualsString) ta)
      (.Constant (.String rem, .AtomicType .TypeString)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π henv hlen hπ hF
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) (.Constant (.String s2, ty2)))
        (.Apply (.Apply (.Builtin .AppendString) ta) (.Constant (.String s1, ty1)))))
      (.compute (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
        .arg (.Constant (.String s1, ty1)) ρ ::
        .funV (.VBuiltin .EqualsString [.VCon (.String s2)] (.one .argV)) :: π) ρ ta) := reaches_trans
    (bin_left_lit_reaches (b := .EqualsString) rfl π ρ (.String s2) ty2 _)
    (reaches_of_steps 4 (bin_head .AppendString _ ρ ta _))
  have htgt : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ta)
        (.Constant (.String rem, .AtomicType .TypeString))))
      (.compute (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 (bin_head .EqualsString π ρ ta _)
  refine obsRefines_of_reaches hsrc htgt ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hfinL : Reaches
      (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
        .arg (.Constant (.String s1, ty1)) ρ ::
        .funV (.VBuiltin .EqualsString [.VCon (.String s2)] (.one .argV)) :: π)
        (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (s2 == sa ++ s1)))) :=
    reaches_trans (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sa s1))
      (reaches_of_steps 1 (bin_final (eval_equalsString s2 (sa ++ s1))))
  have hfinR : Reaches
      (.ret (.funV (.VBuiltin .EqualsString [] (expectedArgs .EqualsString)) ::
        .arg (.Constant (.String rem, .AtomicType .TypeString)) ρ :: π) (.VCon (.String sa)))
      (.ret π (.VCon (.Bool (sa == rem)))) :=
    bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString sa rem)
  rw [show (s2 == sa ++ s1) = (sa == rem) by
    rw [← hconcat, string_append_right_inj, string_beq_comm]] at hfinL
  exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 4a (forward mismatch): `EqualsString (AppendString a s1) s2 ⟶ False`. -/
theorem litSuffix_mismatch_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (htot : totalWithFacts 64 Γ a = true)
    (hnot : s1.data.isSuffixOf s2.data = false) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString)
        (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, ty1))))
        (.Lit (.String s2, ty2)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.1.2.1.2
  obtain ⟨tapp, ts2, htapp, hts2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, ts1, hta, hts1, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
    (wellSized_of_wellFormed henv) hta
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString)
        (.Apply (.Apply (.Builtin .AppendString) ta) (.Constant (.String s1, ty1))))
        (.Constant (.String s2, ty2))))
      (.ret π (.VCon (.Bool (sa ++ s1 == s2)))) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _)) ?_
    refine reaches_trans (reaches_of_steps 4 (bin_head .AppendString _ ρ ta _)) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sa s1)) ?_
    exact bin_right_lit_finish (b := .EqualsString) rfl (eval_equalsString (sa ++ s1) s2)
  rw [string_not_suffix_ne hnot sa] at hsrc
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4b (symmetric mismatch): `EqualsString s2 (AppendString a s1) ⟶ False`. -/
theorem litSuffix_mismatch_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {a : Expr}
    (ha : knownString 64 Γ a = true) (htot : totalWithFacts 64 Γ a = true)
    (hnot : s1.data.isSuffixOf s2.data = false) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.Lit (.String s2, ty2)))
        (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, ty1))))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.2.1.2
  obtain ⟨ts2, tapp, hts2, htapp, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, ts1, hta, hts1, rfl⟩ := lowerTotalExpr_binary htapp
  rw [lowerTotalExpr_lit] at hts1 hts2; cases hts1; cases hts2
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htot hF hd hfa
    (wellSized_of_wellFormed henv) hta
  obtain ⟨sa, rfl⟩ := knownString_sound PF_produces 64 Γ a ha hF hd hta hva
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) (.Constant (.String s2, ty2)))
        (.Apply (.Apply (.Builtin .AppendString) ta) (.Constant (.String s1, ty1)))))
      (.ret π (.VCon (.Bool (s2 == sa ++ s1)))) := by
    refine reaches_trans (bin_left_lit_reaches (b := .EqualsString) rfl π ρ (.String s2) ty2 _) ?_
    refine reaches_trans (reaches_of_steps 4 (bin_head .AppendString _ ρ ta _)) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sa s1)) ?_
    exact reaches_of_steps 1 (bin_final (eval_equalsString s2 (sa ++ s1)))
  rw [string_beq_comm, string_not_suffix_ne hnot sa] at hsrc
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 5: `EncodeUtf8 (.Var x) ⟶ .Var bs` when `(x, bs) ∈ utf8SourceFacts`. -/
theorem utf8Witness_stringRel {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {encFn : Expr} {x bs : VarId}
    (henc : resolveHead 64 Γ encFn = .Builtin .EncodeUtf8)
    (hlook : lookupUtf8Source U x = some bs) :
    StringRel Γ U (.App encFn (.Var x)) (.Var bs) := by
  intro env t hd _ hk hsc hU hlow
  obtain ⟨tenc, tx, htenc, htx, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htx
  obtain ⟨_, hbs_bound⟩ := lookupUtf8Source_bound hlook hU
  obtain ⟨ibs, hibs⟩ := Option.isSome_iff_exists.mp hbs_bound
  refine ⟨.Var (ibs + 1), by rw [lowerTotalExpr_var, hibs]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨ix', ibs', bytes, hval, hix', hibs', hlk_bs, hlk_x⟩ :=
    lookupUtf8Source_holds hlook hF.2
  rw [hix] at hix'; cases hix'
  rw [hibs] at hibs'; cases hibs'
  have hwf := resolveHead_forced_halts 64 Γ encFn henc (b := .EncodeUtf8) (rem := .one .argV) rfl
    (hF.1.mono PF_produces) hd htenc
  have hhead : ExpectedArgs.head (.one .argV) = .argV := rfl
  have htail : ExpectedArgs.tail (.one .argV) = none := rfl
  have hsrc : Reaches
      (.compute π ρ (.Apply tenc (.Var (ix + 1))))
      (.ret π (.VCon (.ByteString bytes))) := by
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack hwf _) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_var_of_lookup hlk_x) _) ?_
    refine reaches_of_steps 1 ?_
    show step (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π)
        (.VCon (.String (String.fromUTF8 bytes hval)))) =
      .ret π (.VCon (.ByteString bytes))
    simp only [step, hhead, htail, eval_encodeUtf8, toUTF8_fromUTF8]
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_var_of_lookup hlk_bs) _)
    (obsRefines_refl _)

/-! ## Step, Rewrite, Freshness, and Walk Soundness -/

private theorem commonPrefixCancelStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {e r : Expr} (h : commonPrefixCancelStep Γ e = some r) : FactRel G PF Γ e r := by
  unfold commonPrefixCancelStep at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact commonPrefixCancel_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
    · cases h
  · cases h

private theorem commonSuffixCancelStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {e r : Expr} (h : commonSuffixCancelStep Γ e = some r) : FactRel G PF Γ e r := by
  unfold commonSuffixCancelStep at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact commonSuffixCancel_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
    · cases h
  · cases h

private theorem matchPrefixLit_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {a r : Expr}
    (h : matchPrefixLit Γ s1 a s2 = some r) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString)
        (.App (.App (.Builtin .AppendString) (.Lit (.String s1, ty1))) a))
        (.Lit (.String s2, ty2))) r := by
  unfold matchPrefixLit at h
  split at h
  · rename_i ha
    split at h
    · dsimp only at h
      split at h
      · rename_i hbeq
        cases h
        exact litPrefix_match_left_factRel ha (beq_iff_eq.mp hbeq)
      · cases h
    · split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact litPrefix_mismatch_left_factRel ha hcond.1.2 hcond.1.1
      · cases h
  · cases h

private theorem matchPrefixLit_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {a r : Expr}
    (h : matchPrefixLit Γ s1 a s2 = some r) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.Lit (.String s2, ty2)))
        (.App (.App (.Builtin .AppendString) (.Lit (.String s1, ty1))) a)) r := by
  unfold matchPrefixLit at h
  split at h
  · rename_i ha
    split at h
    · dsimp only at h
      split at h
      · rename_i hbeq
        cases h
        exact litPrefix_match_right_factRel ha (beq_iff_eq.mp hbeq)
      · cases h
    · split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact litPrefix_mismatch_right_factRel ha hcond.1.2 hcond.1.1
      · cases h
  · cases h

private theorem litPrefixMatchStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {e r : Expr} (h : litPrefixMatchStep Γ e = some r) : FactRel G PF Γ e r := by
  unfold litPrefixMatchStep at h
  split at h
  · exact matchPrefixLit_left_factRel h
  · exact matchPrefixLit_right_factRel h
  · cases h

private theorem matchSuffixLit_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a : Expr} {s1 s2 : String} {ty1 ty2 : BuiltinType} {r : Expr}
    (h : matchSuffixLit Γ a s1 s2 = some r) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString)
        (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, ty1))))
        (.Lit (.String s2, ty2))) r := by
  unfold matchSuffixLit at h
  split at h
  · rename_i ha
    split at h
    · dsimp only at h
      split at h
      · rename_i hbeq
        cases h
        exact litSuffix_match_left_factRel ha (beq_iff_eq.mp hbeq)
      · cases h
    · split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact litSuffix_mismatch_left_factRel ha hcond.1.2 hcond.1.1
      · cases h
  · cases h

private theorem matchSuffixLit_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a : Expr} {s1 s2 : String} {ty1 ty2 : BuiltinType} {r : Expr}
    (h : matchSuffixLit Γ a s1 s2 = some r) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsString) (.Lit (.String s2, ty2)))
        (.App (.App (.Builtin .AppendString) a) (.Lit (.String s1, ty1)))) r := by
  unfold matchSuffixLit at h
  split at h
  · rename_i ha
    split at h
    · dsimp only at h
      split at h
      · rename_i hbeq
        cases h
        exact litSuffix_match_right_factRel ha (beq_iff_eq.mp hbeq)
      · cases h
    · split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact litSuffix_mismatch_right_factRel ha hcond.1.2 hcond.1.1
      · cases h
  · cases h

private theorem litSuffixMatchStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {e r : Expr} (h : litSuffixMatchStep Γ e = some r) : FactRel G PF Γ e r := by
  unfold litSuffixMatchStep at h
  split at h
  · exact matchSuffixLit_left_factRel h
  · exact matchSuffixLit_right_factRel h
  · cases h

private theorem utf8WitnessStep_stringRel {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {e r : Expr} (h : utf8WitnessStep Γ U e = some r) : StringRel Γ U e r := by
  unfold utf8WitnessStep at h
  split at h
  · split at h
    · rename_i henc
      cases hlook : lookupUtf8Source U _ with
      | none => rw [hlook] at h; cases h
      | some bs =>
        rw [hlook] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact utf8Witness_stringRel (expr_beq_encodeUtf8 henc) hlook
    · cases h
  · cases h

theorem stringAlgebraStep_stringRel {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {e r : Expr} (h : stringAlgebraStep Γ U e = some r) : StringRel Γ U e r := by
  unfold stringAlgebraStep at h
  rcases h1 : commonPrefixCancelStep Γ e with _ | r1
  · rw [h1] at h
    rcases h2 : commonSuffixCancelStep Γ e with _ | r2
    · rw [h2] at h
      rcases h3 : litPrefixMatchStep Γ e with _ | r3
      · rw [h3] at h
        rcases h4 : litSuffixMatchStep Γ e with _ | r4
        · rw [h4] at h
          exact utf8WitnessStep_stringRel (by simpa [Option.orElse] using h)
        · rw [h4] at h; cases h; exact StringRel.of_factRel (litSuffixMatchStep_factRel h4)
      · rw [h3] at h; cases h; exact StringRel.of_factRel (litPrefixMatchStep_factRel h3)
    · rw [h2] at h; cases h; exact StringRel.of_factRel (commonSuffixCancelStep_factRel h2)
  · rw [h1] at h; cases h; exact StringRel.of_factRel (commonPrefixCancelStep_factRel h1)

omit sv in
private theorem commonPrefixCancelStep_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : commonPrefixCancelStep Γ e = some r) : freshIn env r = true := by
  unfold commonPrefixCancelStep at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at he ⊢
      exact ⟨⟨trivial, he.1.2.2⟩, he.2.2⟩
    · cases h
  · cases h

omit sv in
private theorem commonSuffixCancelStep_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : commonSuffixCancelStep Γ e = some r) : freshIn env r = true := by
  unfold commonSuffixCancelStep at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at he ⊢
      exact ⟨⟨trivial, he.1.2.1.2⟩, he.2.1.2⟩
    · cases h
  · cases h

omit sv in
private theorem matchPrefixLit_fresh {Γ : List (VarId × Expr)} {s1 s2 : String} {a r : Expr}
    {env : List VarId} (ha : freshIn env a = true) (h : matchPrefixLit Γ s1 a s2 = some r) :
    freshIn env r = true := by
  unfold matchPrefixLit at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h; simp [freshIn, ha]
      · cases h
    · split at h
      · cases h; simp [freshIn]
      · cases h
  · cases h

omit sv in
private theorem litPrefixMatchStep_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : litPrefixMatchStep Γ e = some r) : freshIn env r = true := by
  unfold litPrefixMatchStep at h
  split at h
  · simp only [freshIn, Bool.and_eq_true] at he
    exact matchPrefixLit_fresh he.1.2.2 h
  · simp only [freshIn, Bool.and_eq_true] at he
    exact matchPrefixLit_fresh he.2.2 h
  · cases h

omit sv in
private theorem matchSuffixLit_fresh {Γ : List (VarId × Expr)} {a r : Expr} {s1 s2 : String}
    {env : List VarId} (ha : freshIn env a = true) (h : matchSuffixLit Γ a s1 s2 = some r) :
    freshIn env r = true := by
  unfold matchSuffixLit at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h; simp [freshIn, ha]
      · cases h
    · split at h
      · cases h; simp [freshIn]
      · cases h
  · cases h

omit sv in
private theorem litSuffixMatchStep_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : litSuffixMatchStep Γ e = some r) : freshIn env r = true := by
  unfold litSuffixMatchStep at h
  split at h
  · simp only [freshIn, Bool.and_eq_true] at he
    exact matchSuffixLit_fresh he.1.2.1.2 h
  · simp only [freshIn, Bool.and_eq_true] at he
    exact matchSuffixLit_fresh he.2.1.2 h
  · cases h

omit sv in
private theorem utf8WitnessStep_fresh {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {e r : Expr} {env : List VarId} (h : utf8WitnessStep Γ U e = some r) :
    freshIn env r = true := by
  unfold utf8WitnessStep at h
  split at h
  · split at h
    · cases hlook : lookupUtf8Source U _ with
      | none => rw [hlook] at h; cases h
      | some bs => rw [hlook] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; simp [freshIn]
    · cases h
  · cases h

omit sv in
theorem stringAlgebraStep_fresh {Γ : List (VarId × Expr)} {U : List (VarId × VarId)}
    {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : stringAlgebraStep Γ U e = some r) :
    freshIn env r = true := by
  unfold stringAlgebraStep at h
  rcases h1 : commonPrefixCancelStep Γ e with _ | r1
  · rw [h1] at h
    rcases h2 : commonSuffixCancelStep Γ e with _ | r2
    · rw [h2] at h
      rcases h3 : litPrefixMatchStep Γ e with _ | r3
      · rw [h3] at h
        rcases h4 : litSuffixMatchStep Γ e with _ | r4
        · rw [h4] at h
          exact utf8WitnessStep_fresh (by simpa [Option.orElse] using h)
        · rw [h4] at h; cases h; exact litSuffixMatchStep_fresh he h4
      · rw [h3] at h; cases h; exact litPrefixMatchStep_fresh he h3
    · rw [h2] at h; cases h; exact commonSuffixCancelStep_fresh he h2
  · rw [h1] at h; cases h; exact commonPrefixCancelStep_fresh he h1

omit sv in
theorem stringAlgebraRewrite_fresh :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (U : List (VarId × VarId))
      {e : Expr} {env : List VarId},
      freshIn env e = true → freshIn env (stringAlgebraRewrite fuel Γ U e) = true
  | 0, _, _, _, _, he => he
  | fuel + 1, Γ, U, e, env, he => by
    unfold stringAlgebraRewrite
    cases hs : stringAlgebraStep Γ U e with
    | none => exact he
    | some next => exact stringAlgebraRewrite_fresh fuel Γ U (stringAlgebraStep_fresh he hs)

theorem stringAlgebraRewrite_stringRel :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (e : Expr),
      StringRel Γ U e (stringAlgebraRewrite fuel Γ U e)
  | 0, Γ, U, e => StringRel.refl Γ U e
  | fuel + 1, Γ, U, e => by
    unfold stringAlgebraRewrite
    cases hs : stringAlgebraStep Γ U e with
    | none => exact StringRel.refl Γ U e
    | some next =>
      exact (stringAlgebraStep_stringRel hs).trans
        (stringAlgebraRewrite_stringRel fuel Γ U next)
        (fun _ hf => stringAlgebraStep_fresh hf hs)

omit sv in
theorem stringAlgebraBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (env : List VarId),
      freshIn env body = true → freshIn env (stringAlgebraWalk Γ U body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (stringAlgebraWalk Γ U b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (stringAlgebraBindings Γ U bindings).1
          (stringAlgebraWalk (stringAlgebraBindings Γ U bindings).2.1
            (stringAlgebraBindings Γ U bindings).2.2 body)) = true
  | [], _, Γ, U, env, hf => by
    rw [stringAlgebraBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ U env hf
  | (x, r, er) :: rest, hr, Γ, U, env, hf => by
    rw [stringAlgebraBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ U env hfr, hxe⟩,
      stringAlgebraBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        _ _ (x :: env) hfrest⟩

omit sv in
theorem stringAlgebraWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (env : List VarId),
      freshIn env e = true → freshIn env (stringAlgebraWalk Γ U e) = true
  | .Let bindings body, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_1]
    have hbinds := stringAlgebraBindings_fresh body
      (fun Γ' U' env' hf' => stringAlgebraWalk_fresh body Γ' U' env' hf')
      bindings (fun b _ Γ' U' env' hf' => stringAlgebraWalk_fresh b.2.1 Γ' U' env' hf') Γ U env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, stringAlgebraWalk_fresh b _ _ (x :: env) hf.2⟩
  | .Fix x b, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, stringAlgebraWalk_fresh b _ _ (x :: env) hf.2⟩
  | .App f a, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_4]
    apply stringAlgebraRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨stringAlgebraWalk_fresh f Γ U env hf.1, stringAlgebraWalk_fresh a Γ U env hf.2⟩
  | .Force b, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact stringAlgebraWalk_fresh b Γ U env hf
  | .Delay b, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact stringAlgebraWalk_fresh b Γ U env hf
  | .Constr tag fields, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact stringAlgebraWalk_fresh c Γ U env (hf c hc)
  | .Case scrut alts, Γ, U, env, hf => by
    rw [stringAlgebraWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨stringAlgebraWalk_fresh scrut Γ U env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact stringAlgebraWalk_fresh c Γ U env (hf2 c hc)
  | .Var _, _, _, _, hf => by rw [stringAlgebraWalk.eq_9]; exact hf
  | .Lit _, _, _, _, hf => by rw [stringAlgebraWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, hf => by rw [stringAlgebraWalk.eq_11]; exact hf
  | .Error, _, _, _, hf => by rw [stringAlgebraWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

omit sv in
private theorem attach_map_eq {α β : Type _} (g : α → β) :
    ∀ (xs : List α) (f : {x // x ∈ xs} → β), (∀ x h, f ⟨x, h⟩ = g x) → xs.attach.map f = xs.map g
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · exact h x (.head _)
    · exact attach_map_eq g xs (fun ⟨y, hy⟩ => f ⟨y, .tail _ hy⟩) (fun y hy => h y (.tail _ hy))

theorem stringAlgebraBindings_stringRel (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (U : List (VarId × VarId)),
      StringRel Γ U body (stringAlgebraWalk Γ U body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (U : List (VarId × VarId)),
        StringRel Γ U b.2.1 (stringAlgebraWalk Γ U b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (U : List (VarId × VarId)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (stringAlgebraWalk Γ U b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (U : List (VarId × VarId)),
        StringRel Γ U (.Let bindings body)
          (.Let (stringAlgebraBindings Γ U bindings).1
            (stringAlgebraWalk (stringAlgebraBindings Γ U bindings).2.1
              (stringAlgebraBindings Γ U bindings).2.2 body))
  | [], _, _, Γ, U => by
    rw [stringAlgebraBindings.eq_1]
    exact ((hb Γ U).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ, U => by
    rw [stringAlgebraBindings.eq_2]
    simp only []
    have ih := stringAlgebraBindings_stringRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb'))
      ((x, stringAlgebraWalk Γ U r) :: dropEnvFact x Γ)
      (match extractDecodeUtf8Var Γ (stringAlgebraWalk Γ U r) with
       | some bs => if x != bs then (x, bs) :: dropUtf8Facts x U else dropUtf8Facts x U
       | none => dropUtf8Facts x U)
    have hkeep := (StringRel.let_single_drop (er := er) (hr _ (.head _) Γ U)
      (fun env hf => hrf _ (.head _) Γ U env hf) ih).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
    exact hkeep.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem stringAlgebraWalk_stringRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (U : List (VarId × VarId)),
      StringRel Γ U e (stringAlgebraWalk Γ U e)
  | .Let bindings body, Γ, U => by
    rw [stringAlgebraWalk.eq_1]
    have hbinds := stringAlgebraBindings_stringRel body
      (fun Γ' U' => stringAlgebraWalk_stringRel body Γ' U')
      bindings (fun b _ Γ' U' => stringAlgebraWalk_stringRel b.2.1 Γ' U')
      (fun b _ Γ' U' env' hf' => stringAlgebraWalk_fresh b.2.1 Γ' U' env' hf') Γ U
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, U => by
    rw [stringAlgebraWalk.eq_2]
    exact StringRel.lam_drop (stringAlgebraWalk_stringRel b _ _)
  | .Fix f b, Γ, U => by
    rw [stringAlgebraWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [stringAlgebraWalk.eq_2]
      exact StringRel.fix_lam_drop (stringAlgebraWalk_stringRel inner _ _)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, U => by
    rw [stringAlgebraWalk.eq_4]
    refine ((stringAlgebraWalk_stringRel f Γ U).app
      (stringAlgebraWalk_stringRel a Γ U)).trans (stringAlgebraRewrite_stringRel 16 Γ U _) ?_
    intro env hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨stringAlgebraWalk_fresh f Γ U env hf.1, stringAlgebraWalk_fresh a Γ U env hf.2⟩
  | .Force b, Γ, U => by
    rw [stringAlgebraWalk.eq_5]
    exact (stringAlgebraWalk_stringRel b Γ U).force
  | .Delay b, Γ, U => by
    rw [stringAlgebraWalk.eq_6]
    exact (stringAlgebraWalk_stringRel b Γ U).delay
  | .Constr tag fields, Γ, U => by
    rw [stringAlgebraWalk.eq_7]
    have hmap : (fields.attach.map fun ⟨c, _⟩ => stringAlgebraWalk Γ U c) =
        fields.map (stringAlgebraWalk Γ U) :=
      attach_map_eq (stringAlgebraWalk Γ U) fields _ (fun _ _ => rfl)
    rw [hmap]
    have hrel : ListRel (StringRel Γ U) fields (fields.map (stringAlgebraWalk Γ U)) := by
      suffices ∀ (fs : List Expr), (∀ c ∈ fs, exprSize c < exprSize (.Constr tag fields)) →
          ListRel (StringRel Γ U) fs (fs.map (stringAlgebraWalk Γ U)) by
        exact this fields (fun c hc => by have := exprSize_lt_of_mem hc; simp only [exprSize]; omega)
      intro fs hsz
      induction fs with
      | nil => trivial
      | cons c cs ih =>
        have _hlt := hsz c (.head _)
        exact ⟨stringAlgebraWalk_stringRel c Γ U, ih (fun d hd => hsz d (.tail _ hd))⟩
    exact StringRel.constr hrel
  | .Case scrut alts, Γ, U => by
    rw [stringAlgebraWalk.eq_8]
    have hmap : (alts.attach.map fun ⟨c, _⟩ => stringAlgebraWalk Γ U c) =
        alts.map (stringAlgebraWalk Γ U) :=
      attach_map_eq (stringAlgebraWalk Γ U) alts _ (fun _ _ => rfl)
    rw [hmap]
    have hrel : ListRel (StringRel Γ U) alts (alts.map (stringAlgebraWalk Γ U)) := by
      suffices ∀ (as : List Expr), (∀ c ∈ as, exprSize c < exprSize (.Case scrut alts)) →
          ListRel (StringRel Γ U) as (as.map (stringAlgebraWalk Γ U)) by
        exact this alts (fun c hc => by have := exprSize_lt_of_mem hc; simp only [exprSize]; omega)
      intro as hsz
      induction as with
      | nil => trivial
      | cons c cs ih =>
        have _hlt := hsz c (.head _)
        exact ⟨stringAlgebraWalk_stringRel c Γ U, ih (fun d hd => hsz d (.tail _ hd))⟩
    exact StringRel.case (stringAlgebraWalk_stringRel scrut Γ U) hrel
  | .Var _, _, _ => by rw [stringAlgebraWalk.eq_9]; exact StringRel.refl _ _ _
  | .Lit _, _, _ => by rw [stringAlgebraWalk.eq_10]; exact StringRel.refl _ _ _
  | .Builtin _, _, _ => by rw [stringAlgebraWalk.eq_11]; exact StringRel.refl _ _ _
  | .Error, _, _ => by rw [stringAlgebraWalk.eq_12]; exact StringRel.refl _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (assumption)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.StringAlgebraExt

namespace Moist.Verified.StringAlgebraExt

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.StringAlgebraExt

/-- Pass W2-M26 (`simplifyStringAlgebra`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyStringAlgebra_refines (e : Expr) :
    MIRCtxRefines e (simplifyStringAlgebra e) := by
  unfold simplifyStringAlgebra
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (stringAlgebraWalk_stringRel _ [] []).to_factRel
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.StringAlgebraExt
