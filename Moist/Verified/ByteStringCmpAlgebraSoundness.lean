import Lean
import Moist.MIR.Optimize.Advanced.ByteStringCmpAlgebra
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.TextAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of ByteString Comparison Algebraic Simplifications (`simplifyByteCmp`)

Proves `Moist.Verified.ByteStringCmpAlgebra.simplifyByteCmp_refines :
  MIRCtxRefines e (simplifyByteCmp e)` for every `SemVariant` (`C` and `E`):

1. Soundness of `maxByteStringSize`, `strictlyBoundedByteString`, `boundedByteString`,
   and `knownWord8` (under `FactsHold PF`).
2. Builtin evaluation lemmas for `LessThanByteString`, `LessThanEqualsByteString`,
   `EqualsByteString`, `ConsByteString`, `ReplicateByte`, `EncodeUtf8`, and `EqualsString`
   (including injectivity of `String.toUTF8` via `fromUTF8_toUTF8`).
3. `FactRel` soundness for all 8 rewrite rules, freshness preservation (`byteCmpWalk_fresh`),
   and top-level `simplifyByteCmp_refines`.
-/

namespace Moist.Verified.ShapeFacts.ByteStringCmpAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ByteStringCmpAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedString)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (cByteStringOk_of_size_le ret_builtin_final ret_builtin_partial ret_builtin_partial_arg
   lowerTotalExpr_unary_builtin)

/-! ## Value predicates -/

def Word8Value (v : CekValue) : Prop :=
  ∃ w : Int, v = .VCon (.Integer w) ∧ word8Ok w = true

def MaxSizeByteStringValue (maxSize : Nat) (v : CekValue) : Prop :=
  ∃ bs : ByteArray, v = .VCon (.ByteString bs) ∧ bs.size ≤ maxSize

def StrictlyBoundedByteStringValue (v : CekValue) : Prop :=
  MaxSizeByteStringValue 65535 v

/-! ## Multi-argument application helpers -/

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

private theorem eval_of_apply_third {b : BuiltinFun} {w₀ w₁ wa wf₁ wf v : CekValue}
    (h3 : valueArity (expectedArgs b) = 3)
    {w₂ : CekValue} (h2 : BuiltinState b (.more .argV (.more .argV (.one .argV))) w₂)
    (happ₁ : Reaches (.ret [.funV w₂] w₀) (.halt wf₁))
    (happ₂ : Reaches (.ret [.funV wf₁] w₁) (.halt wf))
    (rest : Reaches (.ret [.funV wf] wa) (.halt v)) :
    evalBuiltin b [wa, w₁, w₀] = some v := by
  obtain ⟨args₀, rfl, hlen₀⟩ := h2
  have hnil : args₀ = [] := by
    cases args₀ with | nil => rfl | cons _ _ => simp [valueArity, h3] at hlen₀
  subst hnil
  have hwf₁ : wf₁ = .VBuiltin b [w₀] (.more .argV (.one .argV)) := by
    rcases apply_reaches happ₁ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht; rfl
      · cases ht
  subst hwf₁
  have hwf : wf = .VBuiltin b [w₁, w₀] (.one .argV) := by
    rcases apply_reaches happ₂ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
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

/-! ## Soundness of `maxByteStringSize`, `strictlyBoundedByteString`, `boundedByteString`, `knownWord8` -/

omit sv in
private theorem asInt64Lit_eq {e : Expr} {v : Int} (h : asInt64Lit e = some v) :
    (∃ ty, e = .Lit (.Integer v, ty)) ∧ int64Ok v = true := by
  unfold asInt64Lit at h
  split at h
  · rename_i value ty
    split at h
    · rename_i hok; cases h; exact ⟨⟨ty, rfl⟩, hok⟩
    · cases h
  · cases h

omit sv in
private theorem asReplicateCountLit_eq {e : Expr} {v : Int} (h : asReplicateCountLit e = some v) :
    (∃ ty, e = .Lit (.Integer v, ty)) ∧ 0 ≤ v ∧ v ≤ 8192 := by
  unfold asReplicateCountLit at h
  split at h
  · rename_i value ty
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨⟨ty, rfl⟩, hcond.1, hcond.2⟩
    · cases h
  · cases h

omit sv in
private theorem maxSizeAlts_spec {fn : Expr → Option Nat} :
    ∀ {alts : List Expr} {k : Nat},
      maxSizeAlts fn alts = some k →
      alts ≠ [] ∧ ∀ a ∈ alts, ∃ m, fn a = some m ∧ m ≤ k
  | [], _, h => by simp [maxSizeAlts] at h
  | [alt], k, h => by
    simp only [maxSizeAlts] at h
    exact ⟨by simp, fun a ha => by
      simp only [List.mem_singleton] at ha; subst ha; exact ⟨k, h, Nat.le_refl _⟩⟩
  | alt :: a2 :: rest, k, h => by
    simp only [maxSizeAlts] at h
    cases h1 : fn alt with
    | none => rw [h1] at h; cases h
    | some m1 =>
      cases h2 : maxSizeAlts fn (a2 :: rest) with
      | none => rw [h1, h2] at h; cases h
      | some m2 =>
        rw [h1, h2] at h; cases h
        have ih := maxSizeAlts_spec h2
        refine ⟨by simp, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨m1, h1, Nat.le_max_left _ _⟩
        · obtain ⟨m, hm, hle⟩ := ih.2 a ha'
          exact ⟨m, hm, Nat.le_trans hle (Nat.le_max_right _ _)⟩

omit sv in
private theorem maxSizeAlts_le {fn : Expr → Option Nat} {bound : Nat}
    (hfn : ∀ a k, fn a = some k → k ≤ bound) :
    ∀ {alts : List Expr} {k : Nat}, maxSizeAlts fn alts = some k → k ≤ bound
  | [], _, h => by simp [maxSizeAlts] at h
  | [alt], k, h => hfn alt k h
  | alt :: a2 :: rest, k, h => by
    simp only [maxSizeAlts] at h
    cases h1 : fn alt with
    | none => rw [h1] at h; cases h
    | some m1 =>
      cases h2 : maxSizeAlts fn (a2 :: rest) with
      | none => rw [h1, h2] at h; cases h
      | some m2 =>
        rw [h1, h2] at h; cases h
        exact Nat.max_le.mpr ⟨hfn alt m1 h1, maxSizeAlts_le hfn h2⟩

omit sv in
theorem maxByteStringSize_le_maxBound :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : Nat},
      maxByteStringSize n Γ e = some k → k ≤ maxBoundByteString := by
  intro n
  induction n with
  | zero => intro Γ e k h; simp [maxByteStringSize] at h
  | succ n ih =>
    intro Γ e k h
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      cases c <;> simp [maxByteStringSize] at h
      omega
    | Var x =>
      simp only [maxByteStringSize] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry => rw [hf] at h; exact ih Γ entry.2 h
    | Case s alts =>
      simp only [maxByteStringSize] at h
      exact maxSizeAlts_le (fun a k' ha => ih Γ a ha) h
    | App f a =>
      simp only [maxByteStringSize] at h
      split at h
      · rename_i countLit _
        cases hc : asReplicateCountLit countLit with
        | none => rw [hc] at h; cases h
        | some count =>
          rw [hc] at h; cases h
          obtain ⟨_, hn0, hn8⟩ := asReplicateCountLit_eq hc
          simp only [maxBoundByteString]; omega
      · rename_i lenLit _
        cases hl : asInt64Lit lenLit with
        | none => rw [hl] at h; cases h
        | some len =>
          rw [hl] at h
          dsimp only at h
          by_cases hle : len ≤ Int.ofNat Moist.CEK.maxBoundByteString
          · rw [if_pos hle] at h; cases h
            simp only [maxBoundByteString, Int.ofNat_eq_natCast] at hle ⊢; omega
          · rw [if_neg hle] at h; cases h
      · cases ha : maxByteStringSize n Γ a with
        | none => rw [ha] at h; cases h
        | some m =>
          rw [ha] at h
          dsimp only at h
          by_cases hle : m + 1 ≤ Moist.CEK.maxBoundByteString
          · rw [if_pos hle] at h; cases h; exact hle
          · rw [if_neg hle] at h; cases h
      · rename_i leftExpr _
        cases hl : maxByteStringSize n Γ leftExpr with
        | none => rw [hl] at h; cases h
        | some k1 =>
          cases ha : maxByteStringSize n Γ a with
          | none => rw [hl, ha] at h; cases h
          | some k2 =>
            rw [hl, ha] at h
            dsimp only at h
            by_cases hle : k1 + k2 ≤ Moist.CEK.maxBoundByteString
            · rw [if_pos hle] at h; cases h; exact hle
            · rw [if_neg hle] at h; cases h
      · cases h
    | _ => simp [maxByteStringSize] at h

omit sv in
private theorem byteArray_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp [ByteArray.append, ByteArray.copySlice, ByteArray.size]

omit sv in
private theorem byteArray_extract_size_le (inner : ByteArray) (s e : Nat) :
    (inner.extract s e).size ≤ e - s := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

theorem maxByteStringSize_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : Nat}
      {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue},
      maxByteStringSize n Γ e = some k → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      MaxSizeByteStringValue k v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e k env ρ t v h; simp [maxByteStringSize] at h
  | succ n ih =>
    intro Γ e k env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [maxByteStringSize] at h
      exact ⟨_, rfl, Nat.le_of_eq h.2⟩
    | Var x =>
      simp only [maxByteStringSize] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨j, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 h hfacts' hd' hfr' ht' hv'
    | Case s alts =>
      simp only [maxByteStringSize] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨_, hall⟩ := maxSizeAlts_spec h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (MaxSizeByteStringValue k) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨m, hm, hle⟩ := hall a ha
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2
        rw [freshInList_iff] at hfl
        exact hfl a ha
      obtain ⟨bs, rfl, hsz⟩ := ih Γ a hm hfacts hd hfa hlowa hw
      exact ⟨_, rfl, ⟨bs, rfl, Nat.le_trans hsz hle⟩⟩
    | App f a =>
      simp only [maxByteStringSize] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · -- ReplicateByte countLit
        rename_i countLit hres
        cases hc : asReplicateCountLit countLit with
        | none => rw [hc] at h; cases h
        | some count =>
          rw [hc] at h; cases h
          obtain ⟨⟨tyc, rfl⟩, hn0, _⟩ := asReplicateCountLit_eq hc
          obtain ⟨_, m, e₁, t₁, tc, w₁, wc, _, _, hres₁, ht₁, htc, hw₁, hwc, happ, _, _, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
          rw [lowerTotalExpr_lit] at htc; cases htc
          rw [halts_constant hwc] at happ
          have hbp : builtinProtocolAfterSuccess (resolveHead m Γ e₁) =
              some (.ReplicateByte, .more .argV (.one .argV)) := by rw [hres₁]; rfl
          have hstate₁ := resolveHead_protocol hProd m Γ e₁ hbp hfacts' hd' ht₁ hw₁
          have heval := eval_of_apply_second rfl hstate₁ happ rest
          cases wa with
          | VCon ca =>
            rw [show [CekValue.VCon ca, CekValue.VCon (.Integer count)] =
                [ca, .Integer count].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl] at heval
            cases ca <;> (try cases heval)
            dsimp [evalBuiltinConst] at heval
            split at heval
            · cases heval
            · cases heval
              refine ⟨_, rfl, ?_⟩
              simp [ByteArray.size]
          | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
      · -- SliceByteString startExpr lenLit
        rename_i startExpr lenLit hres
        cases hl : asInt64Lit lenLit with
        | none => rw [hl] at h; cases h
        | some len =>
          rw [hl] at h
          dsimp only at h
          by_cases hle : len ≤ Int.ofNat Moist.CEK.maxBoundByteString
          · rw [if_pos hle] at h; cases h
            obtain ⟨⟨tyl, rfl⟩, _⟩ := asInt64Lit_eq hl
            obtain ⟨_, m₁, e₁, t₁, tl, w₁, wl, _, _, hres₁, ht₁, htl, hw₁, hwl, happ₁, hf₁, _, hfacts₁, hd₁⟩ :=
              resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
            rw [lowerTotalExpr_lit] at htl; cases htl
            rw [halts_constant hwl] at happ₁
            obtain ⟨_, m₂, e₂, t₂, ts, w₂, ws, _, _, hres₂, ht₂, _, hw₂, _, happ₂, _, _, hfacts₂, hd₂⟩ :=
              resolveHead_app_unfold hP m₁ Γ e₁ hres₁ hfacts₁ hd₁ hf₁ ht₁ hw₁
            have hbp : builtinProtocolAfterSuccess (resolveHead m₂ Γ e₂) =
                some (.SliceByteString, .more .argV (.more .argV (.one .argV))) := by rw [hres₂]; rfl
            have hstate₂ := resolveHead_protocol hProd m₂ Γ e₂ hbp hfacts₂ hd₂ ht₂ hw₂
            have heval := eval_of_apply_third rfl hstate₂ happ₂ happ₁ rest
            cases wa with
            | VCon ca =>
              cases ws with
              | VCon cs₀ =>
                rw [show [CekValue.VCon ca, CekValue.VCon (.Integer len), CekValue.VCon cs₀] =
                    [ca, .Integer len, cs₀].map CekValue.VCon from rfl,
                  evalBuiltin_consts _ _ rfl] at heval
                cases ca with
                | ByteString inner =>
                  cases cs₀ with
                  | Integer startVal =>
                    dsimp [evalBuiltinConst] at heval
                    split at heval
                    · simp only [Option.map_some, Option.some.injEq] at heval; subst heval
                      refine ⟨_, rfl, ?_⟩
                      dsimp [Moist.CEK.maxBoundByteString] at hle ⊢
                      by_cases hneg : len < 0
                      · have hlen0 : len.toNat = 0 := Int.toNat_of_nonpos (by omega)
                        have hex := byteArray_extract_size_le inner
                          (min (if startVal < 0 then 0 else startVal.toNat) inner.size)
                          (min ((if startVal < 0 then 0 else startVal.toNat) + 0) inner.size)
                        simp only [hneg, ↓reduceIte] at hex ⊢
                        omega
                      · have hex := byteArray_extract_size_le inner
                          (min (if startVal < 0 then 0 else startVal.toNat) inner.size)
                          (min ((if startVal < 0 then 0 else startVal.toNat) + len.toNat) inner.size)
                        simp only [hneg, ↓reduceIte] at hex ⊢
                        omega
                    · cases heval
                  | _ => cases heval
                | _ => cases heval
              | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
            | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
          · rw [if_neg hle] at h; cases h
      · -- ConsByteString wExpr
        rename_i wExpr hres
        cases ha : maxByteStringSize n Γ a with
        | none => rw [ha] at h; cases h
        | some m =>
          rw [ha] at h
          dsimp only at h
          by_cases hle : m + 1 ≤ Moist.CEK.maxBoundByteString
          · rw [if_pos hle] at h; cases h
            obtain ⟨ba, rfl, hba⟩ := ih Γ a ha hfacts hd hfresh.2 hta hwa
            obtain ⟨_, m₁, e₁, t₁, tw, w₁, ww, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', hd'⟩ :=
              resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
            have hbp : builtinProtocolAfterSuccess (resolveHead m₁ Γ e₁) =
                some (.ConsByteString, .more .argV (.one .argV)) := by rw [hres₁]; rfl
            have hstate₁ := resolveHead_protocol hProd m₁ Γ e₁ hbp hfacts' hd' ht₁ hw₁
            have heval := eval_of_apply_second rfl hstate₁ happ rest
            cases ww with
            | VCon cw =>
              rw [show [CekValue.VCon (.ByteString ba), CekValue.VCon cw] =
                  [Const.ByteString ba, cw].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              cases cw <;> (try cases heval)
              dsimp [evalBuiltinConst] at heval
              split at heval
              · simp only [Option.map_some, Option.some.injEq] at heval; subst heval
                refine ⟨_, rfl, ?_⟩
                have h1 : ∀ u : UInt8, (ByteArray.mk #[u]).size = 1 := fun _ => rfl
                rw [byteArray_size_append, h1]
                omega
              · cases heval
            | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
          · rw [if_neg hle] at h; cases h
      · -- AppendByteString leftExpr
        rename_i leftExpr hres
        cases hl : maxByteStringSize n Γ leftExpr with
        | none => rw [hl] at h; cases h
        | some k1 =>
          cases ha : maxByteStringSize n Γ a with
          | none => rw [hl, ha] at h; cases h
          | some k2 =>
            rw [hl, ha] at h
            dsimp only at h
            by_cases hle : k1 + k2 ≤ Moist.CEK.maxBoundByteString
            · rw [if_pos hle] at h; cases h
              obtain ⟨b2, rfl, hb2⟩ := ih Γ a ha hfacts hd hfresh.2 hta hwa
              obtain ⟨_, m₁, e₁, t₁, tl, w₁, wl, _, _, hres₁, ht₁, htl, hw₁, hwl, happ, _, hfl, hfacts', hd'⟩ :=
                resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh.1 htf hwf
              obtain ⟨b1, rfl, hb1⟩ := ih Γ leftExpr hl hfacts' hd' hfl htl hwl
              have hbp : builtinProtocolAfterSuccess (resolveHead m₁ Γ e₁) =
                  some (.AppendByteString, .more .argV (.one .argV)) := by rw [hres₁]; rfl
              have hstate₁ := resolveHead_protocol hProd m₁ Γ e₁ hbp hfacts' hd' ht₁ hw₁
              have heval := eval_of_apply_second rfl hstate₁ happ rest
              rw [show [CekValue.VCon (.ByteString b2), .VCon (.ByteString b1)] =
                  [Const.ByteString b2, .ByteString b1].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              dsimp [evalBuiltinConst] at heval
              split at heval
              · simp only [Option.map_some, Option.some.injEq] at heval; subst heval
                refine ⟨_, rfl, ?_⟩
                rw [byteArray_size_append]; omega
              · cases heval
            · rw [if_neg hle] at h; cases h
      · cases h
    | _ => simp [maxByteStringSize] at h

theorem strictlyBoundedByteString_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (h : strictlyBoundedByteString n Γ e = true) (hfacts : FactsHold P Γ env ρ)
    (hd : EnvDistinct env) (hfresh : freshIn env e = true)
    (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    StrictlyBoundedByteStringValue v := by
  unfold strictlyBoundedByteString at h
  cases hm : maxByteStringSize n Γ e with
  | none => rw [hm] at h; cases h
  | some k =>
    rw [hm] at h
    have hle : k ≤ 65535 := by simpa using h
    obtain ⟨bs, rfl, hsz⟩ := maxByteStringSize_sound hP n Γ e hm hfacts hd hfresh hlow hv
    exact ⟨bs, rfl, Nat.le_trans hsz hle⟩

theorem boundedByteString_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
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
    rcases h with hmax | h
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hmax
      obtain ⟨bs, rfl, hsz⟩ := maxByteStringSize_sound hP (n + 1) Γ e hk hfacts hd hfresh hlow hv
      have hbound := maxByteStringSize_le_maxBound (n + 1) Γ e hk
      exact ⟨bs, rfl, cByteStringOk_of_size_le sv bs (Nat.le_trans hsz hbound)⟩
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
        simp only [Bool.or_eq_true] at h
        rcases h with h1 | h2
        · cases hres : resolveHead n Γ f <;> simp [hres] at h1
          rename_i b'
          cases b' <;> simp at h1
          have hwf' := resolveHead_forced_halts n Γ f hres (b := .EncodeUtf8) (rem := .one .argV) rfl
            (hfacts.mono hProd) hd htf
          rw [halts_unique hwf hwf'] at rest
          obtain ⟨s, rfl, hs⟩ := ByteListAlgebra.boundedString_sound hProd n Γ a h1 hfacts hd hta hwa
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
              obtain ⟨bs, rfl, hok⟩ := ByteListAlgebra.replicateByte_bounded hc
              exact ⟨bs, rfl, hok⟩
            · rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
              rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
              cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
              obtain ⟨bs, rfl, hok⟩ := ByteListAlgebra.sliceByteString_bounded hc
              exact ⟨bs, rfl, hok⟩
      | Case s alts =>
        dsimp only at h
        simp only [freshIn, Bool.and_eq_true] at hfresh
        simp only [Bool.and_eq_true, List.all_eq_true] at h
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

theorem knownWord8_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownWord8 n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → Word8Value v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownWord8] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownWord8] at h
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
      cases c <;> simp [knownWord8] at h
      exact ⟨_, rfl, h⟩
    | App f _ =>
      simp only [knownWord8] at h
      obtain ⟨tf, _, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, _, hwf, _, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        simp only [Option.any_some, Bool.and_eq_true] at h
        obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
        have hbe : b = .IndexByteString := by cases b <;> first | rfl | cases hb
        subst hbe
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
        obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
        rw [← hcs, show valueArity (expectedArgs .IndexByteString) = 2 from rfl] at hlen
        rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
        cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
        dsimp [evalBuiltinConst] at hc
        split at hc
        · cases hc
          refine ⟨_, rfl, ?_⟩
          simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Int.ofNat_zero_le _, Int.ofNat_lt.mpr (UInt8.toNat_lt _)⟩
        · cases hc
    | Case _ alts =>
      simp only [knownWord8, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result Word8Value hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨wn, rfl, hok⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨wn, rfl, hok⟩⟩
    | _ => simp [knownWord8] at h

/-! ## Builtin evaluation lemmas -/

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

private theorem cByteStringOk_empty : cByteStringOk sv ByteArray.empty = true := by
  apply cByteStringOk_of_size_le
  simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, maxBoundByteString]

omit sv in
private theorem empty_byteArray_size : ByteArray.empty.size = 0 := by
  simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]

theorem eval_lessThanByteString_empty_right (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .LessThanByteString
        [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      [Const.ByteString ByteArray.empty, .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok, cByteStringOk_empty])]
  delta_suffix "bsLt"
  rw_private_eq_def "bsLt.go"
  have hmin : min bs.size ByteArray.empty.size = 0 := by simp [empty_byteArray_size]
  rw [hmin]
  rfl

theorem eval_lessThanEqualsByteString_empty_left (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .LessThanEqualsByteString
        [.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty)] =
      [Const.ByteString bs, .ByteString ByteArray.empty].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok, cByteStringOk_empty])]
  delta_suffix "bsLe"
  rw_private_eq_def "bsLe.go"
  have hmin : min ByteArray.empty.size bs.size = 0 := by simp [empty_byteArray_size]
  rw [hmin]
  simp [empty_byteArray_size]

theorem eval_lessThanEqualsByteString_empty_right (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .LessThanEqualsByteString
        [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      some (.VCon (.Bool (bs == ByteArray.empty))) := by
  rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      [Const.ByteString ByteArray.empty, .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok, cByteStringOk_empty])]
  delta_suffix "bsLe"
  rw_private_eq_def "bsLe.go"
  have hmin : min bs.size ByteArray.empty.size = 0 := by simp [empty_byteArray_size]
  rw [hmin, empty_byteArray_size]
  simp only [ge_iff_le, Nat.le_refl, ↓reduceIte, Option.map_some, Option.some.injEq,
    CekValue.VCon.injEq, Const.Bool.injEq]
  by_cases h0 : bs.size = 0
  · have hbs : bs = ByteArray.empty := by
      apply ByteArray.ext
      have : bs.data = #[] := Array.eq_empty_of_size_eq_zero h0
      simp [ByteArray.empty, ByteArray.emptyWithCapacity, this]
    subst hbs
    simp only [empty_byteArray_size, Nat.le_refl, decide_true]
    exact (Array.isEqv_self ByteArray.empty.data).symm
  · have hne : (bs == ByteArray.empty) = false := by
      cases hbeq : (bs == ByteArray.empty)
      · rfl
      · have heq : bs = ByteArray.empty := ByteArray.ext (Array.eq_of_isEqv bs.data ByteArray.empty.data hbeq)
        subst heq; exact absurd empty_byteArray_size h0
    have hnot : ¬ (bs.size ≤ 0) := by omega
    simp [hnot, hne]

end PrivateUnfold

theorem eval_equalsByteString_empty_right (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .EqualsByteString
        [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      some (.VCon (.Bool (bs == ByteArray.empty))) := by
  rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      [Const.ByteString ByteArray.empty, .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok, cByteStringOk_empty])]
  rfl

omit sv in
private theorem byteArray_cons_get0 (b : UInt8) (a : ByteArray) :
    (ByteArray.mk #[b] ++ a).get! 0 = b := by
  change (ByteArray.append { data := #[b] } a).data[0]! = b
  simp only [ByteArray.append, ByteArray.copySlice, ByteArray.size]
  have h1 : (#[b] : Array UInt8).extract = #[b] := by simp
  rw [h1]
  have hlt1 : 0 < (#[b] ++ a.data.extract 0 (0 + a.data.size)).size := by simp; omega
  have hlt2 : 0 < (#[b] : Array UInt8).size := by simp
  rw [getElem!_pos _ 0 (by simp; omega),
      Array.getElem_append_left hlt1,
      Array.getElem_append_left hlt2]
  simp

theorem eval_consByteString (w : Int) (hw : word8Ok w = true) (a : ByteArray)
    (ha : a.size ≤ 65535) :
    let consBS := ByteArray.mk #[w.toNat.toUInt8] ++ a
    evalBuiltin .ConsByteString [.VCon (.ByteString a), .VCon (.Integer w)] =
        some (.VCon (.ByteString consBS)) ∧
      consBS.size = 1 + a.size ∧
      consBS.size ≤ maxBoundByteString ∧
      cByteStringOk sv consBS = true ∧
      consBS.get! 0 = w.toNat.toUInt8 := by
  have hoka : cByteStringOk sv a = true := cByteStringOk_of_size_le sv a (by simp only [maxBoundByteString]; omega)
  have hsz : (ByteArray.mk #[w.toNat.toUInt8] ++ a).size = 1 + a.size := by
    rw [byteArray_size_append]; rfl
  have hbound : (ByteArray.mk #[w.toNat.toUInt8] ++ a).size ≤ maxBoundByteString := by
    simp only [maxBoundByteString]; omega
  refine ⟨?_, hsz, hbound, cByteStringOk_of_size_le sv _ hbound, byteArray_cons_get0 _ a⟩
  rw [show [CekValue.VCon (.ByteString a), .VCon (.Integer w)] =
      [Const.ByteString a, .Integer w].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hw, hoka])]
  rfl

omit sv in
private theorem byteArray_beq_false_of_ne {a b : ByteArray} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : (a == b)
  · rfl
  · exact absurd (ByteArray.ext (Array.eq_of_isEqv a.data b.data hbeq)) h

theorem eval_equalsByteString_cons_empty (w : Int) (hw : word8Ok w = true)
    (a : ByteArray) (ha : a.size ≤ 65535) :
    let consBS := ByteArray.mk #[w.toNat.toUInt8] ++ a
    evalBuiltin .EqualsByteString [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString consBS)] =
        some (.VCon (.Bool false)) ∧
      evalBuiltin .EqualsByteString [.VCon (.ByteString consBS), .VCon (.ByteString ByteArray.empty)] =
        some (.VCon (.Bool false)) := by
  obtain ⟨_, hsz, _, hok, _⟩ := eval_consByteString (sv := sv) w hw a ha
  intro consBS
  have hne : consBS ≠ ByteArray.empty := by
    intro heq
    have hs := congrArg ByteArray.size heq
    rw [hsz, empty_byteArray_size] at hs
    omega
  constructor
  · rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString consBS)] =
        [Const.ByteString ByteArray.empty, .ByteString consBS].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [consBS, hok, cByteStringOk_empty]), byteArray_beq_false_of_ne hne]
    rfl
  · rw [show [CekValue.VCon (.ByteString consBS), .VCon (.ByteString ByteArray.empty)] =
        [Const.ByteString consBS, .ByteString ByteArray.empty].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [consBS, hok, cByteStringOk_empty]), byteArray_beq_false_of_ne hne.symm]
    rfl

omit sv in
private theorem word8_toUInt8_toNat {w : Int} (hw : word8Ok w = true) :
    w.toNat.toUInt8.toNat = w.toNat := by
  simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w.toNat < 256)]

theorem eval_equalsByteString_cons_cons {w1 w2 : Int}
    (hw1 : word8Ok w1 = true) (hw2 : word8Ok w2 = true) (hne : (w1 != w2) = true)
    (a b : ByteArray) (ha : a.size ≤ 65535) (hb : b.size ≤ 65535) :
    let c1 := ByteArray.mk #[w1.toNat.toUInt8] ++ a
    let c2 := ByteArray.mk #[w2.toNat.toUInt8] ++ b
    evalBuiltin .EqualsByteString [.VCon (.ByteString c2), .VCon (.ByteString c1)] =
      some (.VCon (.Bool false)) := by
  obtain ⟨_, _, _, hok1, hg1⟩ := eval_consByteString (sv := sv) w1 hw1 a ha
  obtain ⟨_, _, _, hok2, hg2⟩ := eval_consByteString (sv := sv) w2 hw2 b hb
  intro c1 c2
  have hcne : c1 ≠ c2 := by
    intro heq
    have hg := congrArg (fun x => (x.get! 0).toNat) heq
    dsimp only [c1, c2] at hg
    rw [hg1, hg2, word8_toUInt8_toNat hw1, word8_toUInt8_toNat hw2] at hg
    simp only [word8Ok, Bool.and_eq_true, decide_eq_true_eq] at hw1 hw2
    simp only [bne_iff_ne, ne_eq] at hne
    omega
  rw [show [CekValue.VCon (.ByteString c2), .VCon (.ByteString c1)] =
      [Const.ByteString c2, .ByteString c1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [c1, c2, hok1, hok2]), byteArray_beq_false_of_ne hcne]
  rfl

theorem eval_equalsByteString_cons_lit {w : Int} (hw : word8Ok w = true)
    (a bs : ByteArray) (ha : a.size ≤ 65535) (hbs : bs.size ≤ maxBoundByteString)
    (hne : (w.toNat != (bs.get! 0).toNat) = true) :
    let c1 := ByteArray.mk #[w.toNat.toUInt8] ++ a
    evalBuiltin .EqualsByteString [.VCon (.ByteString bs), .VCon (.ByteString c1)] =
        some (.VCon (.Bool false)) ∧
      evalBuiltin .EqualsByteString [.VCon (.ByteString c1), .VCon (.ByteString bs)] =
        some (.VCon (.Bool false)) := by
  obtain ⟨_, _, _, hok1, hg1⟩ := eval_consByteString (sv := sv) w hw a ha
  have hokbs : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs hbs
  intro c1
  have hcne : c1 ≠ bs := by
    intro heq
    have hg := congrArg (fun x => (x.get! 0).toNat) heq
    dsimp only [c1] at hg
    rw [hg1, word8_toUInt8_toNat hw] at hg
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne hg
  constructor
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString c1)] =
        [Const.ByteString bs, .ByteString c1].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [c1, hok1, hokbs]), byteArray_beq_false_of_ne hcne]
    rfl
  · rw [show [CekValue.VCon (.ByteString c1), .VCon (.ByteString bs)] =
        [Const.ByteString c1, .ByteString bs].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [c1, hok1, hokbs]), byteArray_beq_false_of_ne hcne.symm]
    rfl

theorem eval_equalsByteString_replicate_empty {n b : Int}
    (hn0 : 0 < n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    let repBS := ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)
    evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] =
        some (.VCon (.ByteString repBS)) ∧
      evalBuiltin .EqualsByteString [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString repBS)] =
        some (.VCon (.Bool false)) ∧
      evalBuiltin .EqualsByteString [.VCon (.ByteString repBS), .VCon (.ByteString ByteArray.empty)] =
        some (.VCon (.Bool false)) := by
  let repBS := ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)
  have hsz : repBS.size = n.toNat := by simp [repBS, ByteArray.size]
  have hok : cByteStringOk sv repBS = true := by
    apply cByteStringOk_of_size_le
    simp only [maxBoundByteString]; omega
  have hne : repBS ≠ ByteArray.empty := by
    intro heq
    have hs := congrArg ByteArray.size heq
    rw [hsz, empty_byteArray_size] at hs
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show [CekValue.VCon (.Integer b), .VCon (.Integer n)] =
        [Const.Integer b, .Integer n].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok b) = false := by
      simp [hb]; omega
    rw [if_neg (by simp [hcond])]; rfl
  · rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString repBS)] =
        [Const.ByteString ByteArray.empty, .ByteString repBS].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hok, cByteStringOk_empty]), byteArray_beq_false_of_ne hne]
    rfl
  · rw [show [CekValue.VCon (.ByteString repBS), .VCon (.ByteString ByteArray.empty)] =
        [Const.ByteString repBS, .ByteString ByteArray.empty].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hok, cByteStringOk_empty]), byteArray_beq_false_of_ne hne.symm]
    rfl

omit sv in
private theorem fromUTF8_congr {a b : ByteArray} (hab : a = b)
    (ha : String.validateUTF8 a = true) (hb : String.validateUTF8 b = true) :
    String.fromUTF8 a ha = String.fromUTF8 b hb := by
  subst hab; rfl

omit sv in
private theorem toUTF8_inj {s1 s2 : String} (h : s1.toUTF8 = s2.toUTF8) : s1 = s2 := by
  have hv1 := validateUTF8_toUTF8 s1
  have hv2 := validateUTF8_toUTF8 s2
  rw [← fromUTF8_toUTF8 s1 hv1, ← fromUTF8_toUTF8 s2 hv2]
  exact fromUTF8_congr h hv1 hv2

theorem eval_equalsByteString_encodeUtf8 (s1 s2 : String)
    (hs1 : s1.utf8ByteSize ≤ maxBoundByteString)
    (hs2 : s2.utf8ByteSize ≤ maxBoundByteString) :
    evalBuiltin .EqualsByteString
        [.VCon (.ByteString s2.toUTF8), .VCon (.ByteString s1.toUTF8)] =
      some (.VCon (.Bool (s1 == s2))) := by
  have hok1 : cByteStringOk sv s1.toUTF8 = true := by
    apply cByteStringOk_of_size_le; rw [String.size_toUTF8]; exact hs1
  have hok2 : cByteStringOk sv s2.toUTF8 = true := by
    apply cByteStringOk_of_size_le; rw [String.size_toUTF8]; exact hs2
  rw [show [CekValue.VCon (.ByteString s2.toUTF8), .VCon (.ByteString s1.toUTF8)] =
      [Const.ByteString s2.toUTF8, .ByteString s1.toUTF8].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok1, hok2])]
  have hbool : (s1.toUTF8 == s2.toUTF8) = (s1 == s2) := by
    by_cases heq : s1 = s2
    · subst heq
      change s1.toUTF8.data.isEqv s1.toUTF8.data (fun x1 x2 => decide (x1 = x2)) = (s1 == s1)
      rw [Array.isEqv_self s1.toUTF8.data, beq_self_eq_true]
    · have hne_s : (s1 == s2) = false := beq_false_of_ne heq
      have hne_bs : (s1.toUTF8 == s2.toUTF8) = false := by
        cases hbeq : (s1.toUTF8 == s2.toUTF8)
        · rfl
        · exact absurd (toUTF8_inj (ByteArray.ext (Array.eq_of_isEqv s1.toUTF8.data s2.toUTF8.data hbeq))) heq
      rw [hne_s, hne_bs]
  rw [hbool]
  rfl

theorem eval_equalsString (s1 s2 : String) :
    evalBuiltin .EqualsString [.VCon (.String s2), .VCon (.String s1)] =
      some (.VCon (.Bool (s1 == s2))) := by
  rw [show [CekValue.VCon (.String s2), .VCon (.String s1)] =
      [Const.String s2, .String s1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

/-! ## `FactRel` proofs for Rules 1–8 -/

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

/-- Rule 1: `LessThanByteString bs #"" ⟶ False` when `boundedByteString` and total. -/
theorem lessThan_empty_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {bs : Expr}
    (hbound : boundedByteString 64 Γ bs = true) (htot : totalWithFacts 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanByteString) bs)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.1.2
  obtain ⟨tbs, tempty, htbs, htempty, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htempty; cases htempty
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htot hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_hP 64 Γ bs hbound hF hd hfbs htbs hvbs
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanByteString) tbs)
        (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .LessThanByteString π ρ _ _)) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    exact bin_right_lit_finish (b := .LessThanByteString) rfl
      (eval_lessThanByteString_empty_right ba hok)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 2: `LessThanEqualsByteString #"" bs ⟶ True` when `boundedByteString` and total. -/
theorem lessThanEquals_empty_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {bs : Expr}
    (hbound : boundedByteString 64 Γ bs = true) (htot : totalWithFacts 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanEqualsByteString)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) bs)
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.2
  obtain ⟨tempty, tbs, htempty, htbs, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htempty; cases htempty
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htot hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_hP 64 Γ bs hbound hF hd hfbs htbs hvbs
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanEqualsByteString)
        (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) tbs))
      (.ret π (.VCon (.Bool true))) := by
    refine reaches_trans
      (bin_left_lit_reaches (b := .LessThanEqualsByteString) rfl π ρ
        (.ByteString ByteArray.empty) (.AtomicType .TypeByteString) tbs) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    exact ret_builtin_final rfl rfl (eval_lessThanEqualsByteString_empty_left ba hok)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3: `LessThanEqualsByteString bs #"" ⟶ EqualsByteString bs #""` when `boundedByteString`. -/
theorem lessThanEquals_empty_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {bs : Expr}
    (hbound : boundedByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanEqualsByteString) bs)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
      (.App (.App (.Builtin .EqualsByteString) bs)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.1.2
  obtain ⟨tbs, tempty, htbs, htempty, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htempty; cases htempty
  refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) tbs)
      (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htbs]
  · intro ρ π henv hlen hπ hF
    refine obsRefines_of_reaches
      (reaches_of_steps 4 (bin_head .LessThanEqualsByteString π ρ _ _))
      (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_hP 64 Γ bs hbound hF hd hfbs htbs hv
    exact obsRefines_of_reaches
      (bin_right_lit_finish (b := .LessThanEqualsByteString) rfl
        (eval_lessThanEqualsByteString_empty_right ba hok))
      (bin_right_lit_finish (b := .EqualsByteString) rfl
        (eval_equalsByteString_empty_right ba hok))
      (obsRefines_refl _)

/-- Rule 4a: `EqualsByteString (ConsByteString w a) #"" ⟶ False`. -/
theorem equals_cons_empty_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {w a : Expr}
    (hw : knownWord8 64 Γ w = true) (htw : totalWithFacts 64 Γ w = true)
    (ha : strictlyBoundedByteString 64 Γ a = true) (hta : totalWithFacts 64 Γ a = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString) (.App (.App (.Builtin .ConsByteString) w) a))
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfw : freshIn env w = true := hfresh.1.2.1.2
  have hfa : freshIn env a = true := hfresh.1.2.2
  obtain ⟨tcons, tempty, htcons, htempty, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tw, ta, htw_low, hta_low, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at htempty; cases htempty
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vw, hvw⟩ := totalWithFacts_sound PF_hP 64 Γ w htw hF hd hfw hws htw_low
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hta hF hd hfa hws hta_low
  obtain ⟨wn, rfl, hwn⟩ := knownWord8_sound PF_produces 64 Γ w hw hF hd htw_low hvw
  obtain ⟨ba, rfl, hba⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta_low hva
  obtain ⟨hevCons, _, _, _, _⟩ := eval_consByteString (sv := sv) wn hwn ba hba
  obtain ⟨hevEq, _⟩ := eval_equalsByteString_cons_empty (sv := sv) wn hwn ba hba
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Apply (.Apply (.Builtin .ConsByteString) tw) ta))
        (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
    refine reaches_trans (reaches_of_steps 4 (bin_head .ConsByteString _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack hvw _) ?_
    refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .ConsByteString) rfl _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevCons) ?_
    exact bin_right_lit_finish (b := .EqualsByteString) rfl hevEq
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4b: `EqualsByteString #"" (ConsByteString w a) ⟶ False`. -/
theorem equals_cons_empty_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {w a : Expr}
    (hw : knownWord8 64 Γ w = true) (htw : totalWithFacts 64 Γ w = true)
    (ha : strictlyBoundedByteString 64 Γ a = true) (hta : totalWithFacts 64 Γ a = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
        (.App (.App (.Builtin .ConsByteString) w) a))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfw : freshIn env w = true := hfresh.2.1.2
  have hfa : freshIn env a = true := hfresh.2.2
  obtain ⟨tempty, tcons, htempty, htcons, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tw, ta, htw_low, hta_low, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at htempty; cases htempty
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vw, hvw⟩ := totalWithFacts_sound PF_hP 64 Γ w htw hF hd hfw hws htw_low
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hta hF hd hfa hws hta_low
  obtain ⟨wn, rfl, hwn⟩ := knownWord8_sound PF_produces 64 Γ w hw hF hd htw_low hvw
  obtain ⟨ba, rfl, hba⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta_low hva
  obtain ⟨hevCons, _, _, _, _⟩ := eval_consByteString (sv := sv) wn hwn ba hba
  obtain ⟨_, hevEq⟩ := eval_equalsByteString_cons_empty (sv := sv) wn hwn ba hba
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
        (.Apply (.Apply (.Builtin .ConsByteString) tw) ta)))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans
      (bin_left_lit_reaches (b := .EqualsByteString) rfl π ρ
        (.ByteString ByteArray.empty) (.AtomicType .TypeByteString) _) ?_
    refine reaches_trans (reaches_of_steps 4 (bin_head .ConsByteString _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack hvw _) ?_
    refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .ConsByteString) rfl _ ρ _ _)) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevCons) ?_
    exact ret_builtin_final rfl rfl hevEq
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 5: `EqualsByteString (ConsByteString w1 a) (ConsByteString w2 b) ⟶ False` when `w1 != w2`. -/
theorem equals_cons_cons_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w1 w2 : Int} {ty1 ty2 : BuiltinType} {a b : Expr}
    (hw1 : word8Ok w1 = true) (hw2 : word8Ok w2 = true) (hne : (w1 != w2) = true)
    (ha : strictlyBoundedByteString 64 Γ a = true) (hta : totalWithFacts 64 Γ a = true)
    (hb : strictlyBoundedByteString 64 Γ b = true) (htb : totalWithFacts 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString)
        (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w1, ty1))) a))
        (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w2, ty2))) b))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.1.2.2
  have hfb : freshIn env b = true := hfresh.2.2
  obtain ⟨tc1, tc2, htc1, htc2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tw1, ta, htw1, hta_low, rfl⟩ := lowerTotalExpr_binary htc1
  obtain ⟨tw2, tb, htw2, htb_low, rfl⟩ := lowerTotalExpr_binary htc2
  rw [lowerTotalExpr_lit] at htw1 htw2; cases htw1; cases htw2
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hta hF hd hfa hws hta_low
  obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htb hF hd hfb hws htb_low
  obtain ⟨ba, rfl, hba⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta_low hva
  obtain ⟨bb, rfl, hbb⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ b hb hF hd hfb htb_low hvb
  obtain ⟨hevC1, _, _, _, _⟩ := eval_consByteString (sv := sv) w1 hw1 ba hba
  obtain ⟨hevC2, _, _, _, _⟩ := eval_consByteString (sv := sv) w2 hw2 bb hbb
  have hevEq := eval_equalsByteString_cons_cons (sv := sv) hw1 hw2 hne ba bb hba hbb
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w1, ty1))) ta))
        (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w2, ty2))) tb)))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ (.Integer w1) ty1 ta) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevC1) ?_
    refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsByteString) rfl _ ρ _ _)) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ (.Integer w2) ty2 tb) ?_
    refine reaches_trans (halts_on_stack hvb _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevC2) ?_
    exact ret_builtin_final rfl rfl hevEq
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 6a: `EqualsByteString (ConsByteString w a) (.Lit (.ByteString bs, _)) ⟶ False`. -/
theorem equals_cons_lit_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w : Int} {tyw tybs : BuiltinType} {a : Expr} {bs : ByteArray}
    (hw : word8Ok w = true) (hbs : bs.size ≤ maxBoundByteString)
    (hne : (w.toNat != (bs.get! 0).toNat) = true)
    (ha : strictlyBoundedByteString 64 Γ a = true) (hta : totalWithFacts 64 Γ a = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString)
        (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, tyw))) a))
        (.Lit (.ByteString bs, tybs)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.1.2.2
  obtain ⟨tcons, tbs, htcons, htbs, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tw, ta, htw, hta_low, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at htw htbs; cases htw; cases htbs
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hta hF hd hfa
    (wellSized_of_wellFormed henv) hta_low
  obtain ⟨ba, rfl, hba⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta_low hva
  obtain ⟨hevC, _, _, _, _⟩ := eval_consByteString (sv := sv) w hw ba hba
  obtain ⟨hevEq, _⟩ := eval_equalsByteString_cons_lit (sv := sv) hw ba bs hba hbs hne
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w, tyw))) ta))
        (.Constant (.ByteString bs, tybs))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ (.Integer w) tyw ta) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevC) ?_
    exact bin_right_lit_finish (b := .EqualsByteString) rfl hevEq
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 6b: `EqualsByteString (.Lit (.ByteString bs, _)) (ConsByteString w a) ⟶ False`. -/
theorem equals_cons_lit_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w : Int} {tyw tybs : BuiltinType} {a : Expr} {bs : ByteArray}
    (hw : word8Ok w = true) (hbs : bs.size ≤ maxBoundByteString)
    (hne : (w.toNat != (bs.get! 0).toNat) = true)
    (ha : strictlyBoundedByteString 64 Γ a = true) (hta : totalWithFacts 64 Γ a = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString) (.Lit (.ByteString bs, tybs)))
        (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, tyw))) a))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.2.2
  obtain ⟨tbs, tcons, htbs, htcons, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tw, ta, htw, hta_low, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at htw htbs; cases htw; cases htbs
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a hta hF hd hfa
    (wellSized_of_wellFormed henv) hta_low
  obtain ⟨ba, rfl, hba⟩ := strictlyBoundedByteString_sound PF_hP 64 Γ a ha hF hd hfa hta_low hva
  obtain ⟨hevC, _, _, _, _⟩ := eval_consByteString (sv := sv) w hw ba hba
  obtain ⟨_, hevEq⟩ := eval_equalsByteString_cons_lit (sv := sv) hw ba bs hba hbs hne
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Constant (.ByteString bs, tybs)))
        (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w, tyw))) ta)))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans
      (bin_left_lit_reaches (b := .EqualsByteString) rfl π ρ (.ByteString bs) tybs _) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .ConsByteString) rfl _ ρ (.Integer w) tyw ta) ?_
    refine reaches_trans (halts_on_stack hva _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevC) ?_
    exact ret_builtin_final rfl rfl hevEq
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 7a: `EqualsByteString (ReplicateByte n b) #"" ⟶ False`. -/
theorem equals_replicate_empty_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {n b : Int} {tyn tyb : BuiltinType}
    (hn0 : 0 < n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString)
        (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, tyn))) (.Lit (.Integer b, tyb))))
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨trep, tempty, htrep, htempty, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary htrep
  rw [lowerTotalExpr_lit] at htn htb htempty; cases htn; cases htb; cases htempty
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨hevRep, hevEq, _⟩ := eval_equalsByteString_replicate_empty (sv := sv) hn0 hn8 hb
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyn)))
          (.Constant (.Integer b, tyb))))
        (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .ReplicateByte) rfl _ ρ (.Integer n) tyn _) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevRep) ?_
    exact bin_right_lit_finish (b := .EqualsByteString) rfl hevEq
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 7b: `EqualsByteString #"" (ReplicateByte n b) ⟶ False`. -/
theorem equals_replicate_empty_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {n b : Int} {tyn tyb : BuiltinType}
    (hn0 : 0 < n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
        (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, tyn))) (.Lit (.Integer b, tyb))))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨tempty, trep, htempty, htrep, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary htrep
  rw [lowerTotalExpr_lit] at htn htb htempty; cases htn; cases htb; cases htempty
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨hevRep, _, hevEq⟩ := eval_equalsByteString_replicate_empty (sv := sv) hn0 hn8 hb
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString)
        (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
        (.Apply (.Apply (.Builtin .ReplicateByte) (.Constant (.Integer n, tyn)))
          (.Constant (.Integer b, tyb)))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans
      (bin_left_lit_reaches (b := .EqualsByteString) rfl π ρ
        (.ByteString ByteArray.empty) (.AtomicType .TypeByteString) _) ?_
    refine reaches_trans (bin_left_lit_reaches (b := .ReplicateByte) rfl _ ρ (.Integer n) tyn _) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hevRep) ?_
    exact ret_builtin_final rfl rfl hevEq
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 8: `EqualsByteString (EncodeUtf8 s1) (EncodeUtf8 s2) ⟶ EqualsString s1 s2`. -/
theorem equals_encodeUtf8_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {s1 s2 : Expr}
    (hs1 : boundedString 64 Γ s1 = true) (hs2 : boundedString 64 Γ s2 = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsByteString) (.App (.Builtin .EncodeUtf8) s1))
        (.App (.Builtin .EncodeUtf8) s2))
      (.App (.App (.Builtin .EqualsString) s1) s2) := by
  intro env t hG hd _ _ _ hlow
  obtain ⟨te1, te2, hte1, hte2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ts1, hts1, rfl⟩ := lowerTotalExpr_unary_builtin hte1
  obtain ⟨ts2, hts2, rfl⟩ := lowerTotalExpr_unary_builtin hte2
  refine ⟨.Apply (.Apply (.Builtin .EqualsString) ts1) ts2, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hts1, hts2]
  · intro ρ π henv hlen hπ hF
    have hL1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) (.Apply (.Builtin .EncodeUtf8) ts1))
          (.Apply (.Builtin .EncodeUtf8) ts2)))
        (.compute (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Builtin .EncodeUtf8) ts2) ρ :: π) ρ ts1) :=
      reaches_trans (reaches_of_steps 4 (bin_head .EqualsByteString π ρ _ _)) (reaches_of_steps 3 rfl)
    have hR1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) ts1) ts2))
        (.compute (.funV (.VBuiltin .EqualsString [] (.more .argV (.one .argV))) ::
          .arg ts2 ρ :: π) ρ ts1) :=
      reaches_of_steps 4 (bin_head .EqualsString π ρ _ _)
    refine obsRefines_of_reaches hL1 hR1 ?_
    refine obsRefines_of_continuation ?_
    intro v1 hv1
    obtain ⟨str1, rfl, hlen1⟩ := ByteListAlgebra.boundedString_sound PF_produces 64 Γ s1 hs1 hF hd hts1 hv1
    have hL2 : Reaches
        (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Builtin .EncodeUtf8) ts2) ρ :: π) (.VCon (.String str1)))
        (.compute (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString str1.toUTF8)] (.one .argV)) :: π) ρ ts2) :=
      reaches_trans (ret_builtin_final rfl rfl (eval_encodeUtf8 str1))
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsByteString) rfl π ρ _ _))
          (reaches_of_steps 3 rfl))
    have hR2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [] (.more .argV (.one .argV))) ::
          .arg ts2 ρ :: π) (.VCon (.String str1)))
        (.compute (.funV (.VBuiltin .EqualsString [.VCon (.String str1)] (.one .argV)) :: π) ρ ts2) :=
      reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ _ _)
    refine obsRefines_of_reaches hL2 hR2 ?_
    refine obsRefines_of_continuation ?_
    intro v2 hv2
    obtain ⟨str2, rfl, hlen2⟩ := ByteListAlgebra.boundedString_sound PF_produces 64 Γ s2 hs2 hF hd hts2 hv2
    have hL3 : Reaches
        (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsByteString [.VCon (.ByteString str1.toUTF8)] (.one .argV)) :: π)
          (.VCon (.String str2)))
        (.ret π (.VCon (.Bool (str1 == str2)))) :=
      reaches_trans (ret_builtin_final rfl rfl (eval_encodeUtf8 str2))
        (ret_builtin_final rfl rfl (eval_equalsByteString_encodeUtf8 str1 str2 hlen1 hlen2))
    have hR3 : Reaches
        (.ret (.funV (.VBuiltin .EqualsString [.VCon (.String str1)] (.one .argV)) :: π)
          (.VCon (.String str2)))
        (.ret π (.VCon (.Bool (str1 == str2)))) :=
      ret_builtin_final rfl rfl (eval_equalsString str1 str2)
    exact obsRefines_of_reaches hL3 hR3 (obsRefines_refl _)

/-! ## Rewrite, freshness, and walk soundness -/

theorem lessThanStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : lessThanStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold lessThanStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases h
      rw [isEmptyByteStringLiteral_eq hcond.1.1.1]
      exact lessThan_empty_right_factRel hcond.1.1.2 hcond.1.2
    · cases h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases h
      rw [isEmptyByteStringLiteral_eq hcond.1.1.1]
      exact lessThanEquals_empty_left_factRel hcond.1.1.2 hcond.1.2
    · split at h
      · rename_i _ hcond
        simp only [Bool.and_eq_true] at hcond
        cases h
        rw [isEmptyByteStringLiteral_eq hcond.1]
        exact lessThanEquals_empty_right_factRel hcond.2
      · cases h
  · cases h

theorem equalsConsEmptyLeftStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsConsEmptyLeftStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold equalsConsEmptyLeftStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨he, hw⟩, htw⟩, _⟩, ha⟩, hta⟩, _⟩ := hcond
      cases h
      rw [isEmptyByteStringLiteral_eq he]
      exact equals_cons_empty_left_factRel hw htw ha hta
    · cases h
  · cases h

theorem equalsConsEmptyRightStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsConsEmptyRightStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold equalsConsEmptyRightStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨he, hw⟩, htw⟩, _⟩, ha⟩, hta⟩, _⟩ := hcond
      cases h
      rw [isEmptyByteStringLiteral_eq he]
      exact equals_cons_empty_right_factRel hw htw ha hta
    · cases h
  · cases h

theorem equalsConsConsStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsConsConsStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold equalsConsConsStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw1, hw2⟩, hne⟩, ha⟩, hta⟩, _⟩, hb⟩, htb⟩, _⟩ := hcond
      cases h
      exact equals_cons_cons_factRel hw1 hw2 hne ha hta hb htb
    · cases h
  · cases h

theorem equalsConsLitLeftStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsConsLitLeftStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold equalsConsLitLeftStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨hw, hbs⟩, _⟩, hne⟩, ha⟩, hta⟩, _⟩ := hcond
      cases h
      exact equals_cons_lit_left_factRel hw hbs hne ha hta
    · cases h
  · cases h

theorem equalsConsLitRightStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsConsLitRightStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold equalsConsLitRightStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨hw, hbs⟩, _⟩, hne⟩, ha⟩, hta⟩, _⟩ := hcond
      cases h
      exact equals_cons_lit_right_factRel hw hbs hne ha hta
    · cases h
  · cases h

theorem equalsReplicateEmptyLeftStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsReplicateEmptyLeftStep x = some y) : FactRel G PF Γ x y := by
  unfold equalsReplicateEmptyLeftStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨he, hn0⟩, hn8⟩, hb⟩ := hcond
      cases h
      rw [isEmptyByteStringLiteral_eq he]
      exact equals_replicate_empty_left_factRel hn0 hn8 hb
    · cases h
  · cases h

theorem equalsReplicateEmptyRightStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsReplicateEmptyRightStep x = some y) : FactRel G PF Γ x y := by
  unfold equalsReplicateEmptyRightStep at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨he, hn0⟩, hn8⟩, hb⟩ := hcond
      cases h
      rw [isEmptyByteStringLiteral_eq he]
      exact equals_replicate_empty_right_factRel hn0 hn8 hb
    · cases h
  · cases h

theorem equalsEncodeUtf8Step_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsEncodeUtf8Step Γ x = some y) : FactRel G PF Γ x y := by
  unfold equalsEncodeUtf8Step at h
  split at h
  · split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases h
      exact equals_encodeUtf8_factRel hcond.1 hcond.2
    · cases h
  · cases h

theorem equalsByteStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : equalsByteStep Γ x = some y) : FactRel G PF Γ x y := by
  unfold equalsByteStep at h
  rcases h1 : equalsConsEmptyLeftStep Γ x with _ | r1
  · rw [h1] at h
    rcases h2 : equalsConsEmptyRightStep Γ x with _ | r2
    · rw [h2] at h
      rcases h3 : equalsConsConsStep Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : equalsConsLitLeftStep Γ x with _ | r4
        · rw [h4] at h
          rcases h5 : equalsConsLitRightStep Γ x with _ | r5
          · rw [h5] at h
            rcases h6 : equalsReplicateEmptyLeftStep x with _ | r6
            · rw [h6] at h
              rcases h7 : equalsReplicateEmptyRightStep x with _ | r7
              · rw [h7] at h
                exact equalsEncodeUtf8Step_factRel (by simpa [Option.orElse] using h)
              · rw [h7] at h; cases h; exact equalsReplicateEmptyRightStep_factRel h7
            · rw [h6] at h; cases h; exact equalsReplicateEmptyLeftStep_factRel h6
          · rw [h5] at h; cases h; exact equalsConsLitRightStep_factRel h5
        · rw [h4] at h; cases h; exact equalsConsLitLeftStep_factRel h4
      · rw [h3] at h; cases h; exact equalsConsConsStep_factRel h3
    · rw [h2] at h; cases h; exact equalsConsEmptyRightStep_factRel h2
  · rw [h1] at h; cases h; exact equalsConsEmptyLeftStep_factRel h1

theorem lessThanRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (lessThanRewrite Γ x) := by
  unfold lessThanRewrite
  cases h : lessThanStep Γ x with
  | none => exact FactRel.refl _ _ _ _
  | some y => exact lessThanStep_factRel h

theorem equalsByteRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (equalsByteRewrite Γ x) := by
  unfold equalsByteRewrite
  cases h : equalsByteStep Γ x with
  | none => exact FactRel.refl _ _ _ _
  | some y => exact equalsByteStep_factRel h

omit sv in
theorem lessThanStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (hx : freshIn env x = true) (h : lessThanStep Γ x = some y) : freshIn env y = true := by
  unfold lessThanStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · split at h
    · cases h; simp [freshIn]
    · split at h
      · cases h
        simp only [freshIn, Bool.and_eq_true] at hx ⊢
        exact ⟨⟨trivial, hx.1.2⟩, hx.2⟩
      · cases h
  · cases h

omit sv in
theorem lessThanRewrite_fresh (Γ : List (VarId × Expr)) {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (lessThanRewrite Γ x) = true := by
  unfold lessThanRewrite
  cases h : lessThanStep Γ x with
  | none => exact hx
  | some y => exact lessThanStep_fresh hx h

omit sv in
private theorem equalsConsEmptyLeftStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : equalsConsEmptyLeftStep Γ x = some y) : freshIn env y = true := by
  unfold equalsConsEmptyLeftStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
private theorem equalsConsEmptyRightStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : equalsConsEmptyRightStep Γ x = some y) : freshIn env y = true := by
  unfold equalsConsEmptyRightStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
private theorem equalsConsConsStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : equalsConsConsStep Γ x = some y) : freshIn env y = true := by
  unfold equalsConsConsStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
private theorem equalsConsLitLeftStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : equalsConsLitLeftStep Γ x = some y) : freshIn env y = true := by
  unfold equalsConsLitLeftStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
private theorem equalsConsLitRightStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (h : equalsConsLitRightStep Γ x = some y) : freshIn env y = true := by
  unfold equalsConsLitRightStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
private theorem equalsReplicateEmptyLeftStep_fresh {x y : Expr} {env : List VarId}
    (h : equalsReplicateEmptyLeftStep x = some y) : freshIn env y = true := by
  unfold equalsReplicateEmptyLeftStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
private theorem equalsReplicateEmptyRightStep_fresh {x y : Expr} {env : List VarId}
    (h : equalsReplicateEmptyRightStep x = some y) : freshIn env y = true := by
  unfold equalsReplicateEmptyRightStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
private theorem equalsEncodeUtf8Step_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (hx : freshIn env x = true) (h : equalsEncodeUtf8Step Γ x = some y) : freshIn env y = true := by
  unfold equalsEncodeUtf8Step at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, hx.1.2.2⟩, hx.2.2⟩
    · cases h
  · cases h

omit sv in
theorem equalsByteStep_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (hx : freshIn env x = true) (h : equalsByteStep Γ x = some y) : freshIn env y = true := by
  unfold equalsByteStep at h
  rcases h1 : equalsConsEmptyLeftStep Γ x with _ | r1
  · rw [h1] at h
    rcases h2 : equalsConsEmptyRightStep Γ x with _ | r2
    · rw [h2] at h
      rcases h3 : equalsConsConsStep Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : equalsConsLitLeftStep Γ x with _ | r4
        · rw [h4] at h
          rcases h5 : equalsConsLitRightStep Γ x with _ | r5
          · rw [h5] at h
            rcases h6 : equalsReplicateEmptyLeftStep x with _ | r6
            · rw [h6] at h
              rcases h7 : equalsReplicateEmptyRightStep x with _ | r7
              · rw [h7] at h
                exact equalsEncodeUtf8Step_fresh hx (by simpa [Option.orElse] using h)
              · rw [h7] at h; cases h; exact equalsReplicateEmptyRightStep_fresh h7
            · rw [h6] at h; cases h; exact equalsReplicateEmptyLeftStep_fresh h6
          · rw [h5] at h; cases h; exact equalsConsLitRightStep_fresh h5
        · rw [h4] at h; cases h; exact equalsConsLitLeftStep_fresh h4
      · rw [h3] at h; cases h; exact equalsConsConsStep_fresh h3
    · rw [h2] at h; cases h; exact equalsConsEmptyRightStep_fresh h2
  · rw [h1] at h; cases h; exact equalsConsEmptyLeftStep_fresh h1

omit sv in
theorem equalsByteRewrite_fresh (Γ : List (VarId × Expr)) {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (equalsByteRewrite Γ x) = true := by
  unfold equalsByteRewrite
  cases h : equalsByteStep Γ x with
  | none => exact hx
  | some y => exact equalsByteStep_fresh hx h

theorem byteCmpRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (byteCmpRewrite Γ x) :=
  (lessThanRewrite_factRel Γ x).trans (equalsByteRewrite_factRel Γ _)
    (fun _ _ hx => lessThanRewrite_fresh Γ hx)

omit sv in
theorem byteCmpRewrite_fresh (Γ : List (VarId × Expr)) {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (byteCmpRewrite Γ x) = true :=
  equalsByteRewrite_fresh Γ (lessThanRewrite_fresh Γ hx)

omit sv in
theorem byteCmpBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (byteCmpWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (byteCmpWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (byteCmpBindings Γ bindings).1
          (byteCmpWalk (byteCmpBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [byteCmpBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [byteCmpBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      byteCmpBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, byteCmpWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem byteCmpWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (byteCmpWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [byteCmpWalk.eq_1]
    have hbinds := byteCmpBindings_fresh body
      (fun Γ' env' hf' => byteCmpWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => byteCmpWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [byteCmpWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteCmpWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [byteCmpWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteCmpWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [byteCmpWalk.eq_4]
    apply byteCmpRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteCmpWalk_fresh f Γ env hf.1, byteCmpWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [byteCmpWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact byteCmpWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [byteCmpWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact byteCmpWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [byteCmpWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteCmpWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [byteCmpWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨byteCmpWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteCmpWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [byteCmpWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [byteCmpWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [byteCmpWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [byteCmpWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem byteCmpBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) PF Γ body (byteCmpWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (byteCmpWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (byteCmpWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (byteCmpBindings Γ bindings).1 (byteCmpWalk (byteCmpBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [byteCmpBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [byteCmpBindings.eq_2]
    simp only []
    have ih := byteCmpBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb')) ((x, byteCmpWalk Γ r) :: Γ)
    have hkeep := (FactRel.let_single (er := er) (byteCmpWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
    exact hkeep.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem byteCmpWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (byteCmpWalk Γ e)
  | .Let bindings body, Γ => by
    rw [byteCmpWalk.eq_1]
    have hbinds := byteCmpBindings_factRel body
      (fun Γ' => byteCmpWalk_factRel body Γ')
      bindings (fun b _ Γ' => byteCmpWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => byteCmpWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [byteCmpWalk.eq_2]
    exact (byteCmpWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [byteCmpWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [byteCmpWalk.eq_2]
      exact (byteCmpWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [byteCmpWalk.eq_4]
    refine ((byteCmpWalk_factRel f Γ).app (byteCmpWalk_factRel a Γ)).trans (byteCmpRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteCmpWalk_fresh f Γ env hf.1, byteCmpWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [byteCmpWalk.eq_5]
    exact (byteCmpWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [byteCmpWalk.eq_6]
    exact (byteCmpWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [byteCmpWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => byteCmpWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [byteCmpWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (byteCmpWalk Γ c) :=
      fun c _ => byteCmpWalk_factRel c Γ
    exact FactRel.case (byteCmpWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)
  | .Var _, _ => by rw [byteCmpWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [byteCmpWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [byteCmpWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [byteCmpWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ByteStringCmpAlgebra

namespace Moist.Verified.ByteStringCmpAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteStringCmpAlgebra

/-- Pass W2-M7 (`simplifyByteCmp`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyByteCmp_refines (e : Expr) : MIRCtxRefines e (simplifyByteCmp e) := by
  unfold simplifyByteCmp
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (byteCmpWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ByteStringCmpAlgebra
