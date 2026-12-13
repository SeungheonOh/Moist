import Lean
import Moist.MIR.Optimize.Advanced.StringByteCoalesce
import Moist.Verified.TextAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of String & ByteString Coalescing (`simplifyStringByteCoalesce`)

Proves `Moist.Verified.StringByteCoalesce.simplifyStringByteCoalesce_refines :
  MIRCtxRefines e (simplifyStringByteCoalesce e)` for every `SemVariant` (`C` and `E`):

1. `ByteArray` and `String.toUTF8` concatenation lemmas.
2. Soundness of `maxByteStringSize` (excluding `Opaque.hash`) and `boundedByteString`
   via `resolveHead_app_eval`.
3. `FactRel` soundness for all 6 coalescing rules, freshness preservation, walk
   soundness, and top-level `simplifyStringByteCoalesce_refines`.
-/

namespace Moist.Verified.ShapeFacts.StringByteCoalesce

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.StringByteCoalesce
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess knownString boundedString
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

/-! ## Value predicates and basic `ByteArray` / `String` lemmas -/

def MaxByteStringSizeVal (m : Nat) (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ bs.size ≤ m ∧ m ≤ maxBoundByteString

def BoundedByteStringVal (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ cByteStringOk sv bs = true

omit sv in
private theorem byteArray_size_append (a b : ByteArray) :
    (a ++ b).size = a.size + b.size := by
  simp [ByteArray.append, ByteArray.copySlice, ByteArray.size]

omit sv in
private theorem byteArray_append_data (a b : ByteArray) :
    (a ++ b).data = a.data ++ b.data := by
  apply Array.toList_inj.mp
  apply List.ext_getElem
  · have h := byteArray_size_append a b
    simpa [ByteArray.size] using h
  · intro i h1 h2
    simp only [Array.getElem_toList]
    change (b.copySlice 0 a a.size b.size false).data[i] = (a.data ++ b.data)[i]
    simp only [ByteArray.copySlice, ByteArray.size, Nat.sub_zero, Nat.min_self]
    have hrem : a.data.extract (a.data.size + b.data.size) a.data.size = #[] := by
      simp [Array.extract_eq_empty_iff]
    simp only [hrem, Array.append_empty, Nat.zero_add, Array.extract_size]

omit sv in
private theorem byteArray_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext
  simp [byteArray_append_data, Array.append_assoc]

omit sv in
private theorem byteArray_eq_empty_of_size_zero {bs : ByteArray} (h : bs.size = 0) :
    bs = ByteArray.empty := by
  apply ByteArray.ext
  have hdata : bs.data = #[] := Array.eq_empty_of_size_eq_zero h
  simp [ByteArray.empty, ByteArray.emptyWithCapacity, hdata]

omit sv in
private theorem byteArray_empty_append (bs : ByteArray) :
    ByteArray.empty ++ bs = bs := by
  apply ByteArray.ext
  simp [byteArray_append_data, ByteArray.empty, ByteArray.emptyWithCapacity]

omit sv in
private theorem byteArray_append_empty (bs : ByteArray) :
    bs ++ ByteArray.empty = bs := by
  apply ByteArray.ext
  simp [byteArray_append_data, ByteArray.empty, ByteArray.emptyWithCapacity]

omit sv in
private theorem byteArray_extract_size_le (bs : ByteArray) (s e : Nat) :
    (bs.extract s e).size ≤ e - s := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

omit sv in
private theorem string_toUTF8_append (s1 s2 : String) :
    (s1 ++ s2).toUTF8 = s1.toUTF8 ++ s2.toUTF8 := by
  apply ByteArray.ext
  rw [byteArray_append_data]
  cases s1 with | mk d1 =>
  cases s2 with | mk d2 =>
  change ByteArray.data ⟨⟨(d1 ++ d2).flatMap String.utf8EncodeChar⟩⟩ =
    (ByteArray.mk ⟨d1.flatMap String.utf8EncodeChar⟩).data ++
    (ByteArray.mk ⟨d2.flatMap String.utf8EncodeChar⟩).data
  simp [List.flatMap_append]

omit sv in
private theorem cByteStringOk_of_size_le (sv' : SemVariant) (bs : ByteArray)
    (h : bs.size ≤ maxBoundByteString) : cByteStringOk sv' bs = true := by
  cases sv'
  · rfl
  · simp [cByteStringOk, SemVariant.ensurable, h]

/-! ## `evalBuiltin` helpers -/

theorem eval_appendByteString (bs1 bs2 : ByteArray)
    (h1 : cByteStringOk sv bs1 = true) (h2 : cByteStringOk sv bs2 = true) :
    evalBuiltin .AppendByteString [.VCon (.ByteString bs2), .VCon (.ByteString bs1)] =
      some (.VCon (.ByteString (bs1 ++ bs2))) := by
  rw [show [CekValue.VCon (.ByteString bs2), .VCon (.ByteString bs1)] =
      [Const.ByteString bs2, .ByteString bs1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [h1, h2])]
  rfl

theorem eval_appendString (s1 s2 : String) :
    evalBuiltin .AppendString [.VCon (.String s2), .VCon (.String s1)] =
      some (.VCon (.String (s1 ++ s2))) := by
  rw [show [CekValue.VCon (.String s2), .VCon (.String s1)] =
      [Const.String s2, .String s1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_consByteString (w : Int) (bs : ByteArray)
    (hw : word8Ok w = true) (hbs : cByteStringOk sv bs = true) :
    evalBuiltin .ConsByteString [.VCon (.ByteString bs), .VCon (.Integer w)] =
      some (.VCon (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ bs))) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer w)] =
      [Const.ByteString bs, .Integer w].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hw, hbs])]
  rfl

/-! ## Soundness of `maxByteStringSize` and `boundedByteString` -/

variable {P : List VarId → CekEnv → Expr → CekValue → Prop}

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

private theorem eval_of_apply_second_of_three {b : BuiltinFun} {w₀ wa wf v : CekValue}
    (h3 : valueArity (expectedArgs b) = 3)
    {w₁ : CekValue} (h1 : BuiltinState b (.more .argV (.one .argV)) w₁)
    (happ : Reaches (.ret [.funV w₁] w₀) (.halt wf))
    (rest : Reaches (.ret [.funV wf] wa) (.halt v)) :
    ∃ w_prev, evalBuiltin b [wa, w₀, w_prev] = some v := by
  obtain ⟨args₀, rfl, hlen₀⟩ := h1
  have hsingle : ∃ w_prev, args₀ = [w_prev] := by
    cases args₀ with
    | nil => simp [valueArity, h3] at hlen₀
    | cons x rest0 =>
      cases rest0 with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [valueArity, h3] at hlen₀
  obtain ⟨w_prev, rfl⟩ := hsingle
  have hwf : wf = .VBuiltin b [w₀, w_prev] (.one .argV) := by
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
    · exact ⟨w_prev, heval⟩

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
theorem maxByteStringSize_le_bound :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) (m : Nat),
      maxByteStringSize n Γ e = some m → m ≤ maxBoundByteString
  | 0, _, _, _, h => by simp [maxByteStringSize] at h
  | n + 1, Γ, e, m, h => by
    cases e with
    | Lit l =>
      obtain ⟨c, ty⟩ := l
      cases c <;> simp [maxByteStringSize] at h
      exact h.2 ▸ h.1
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
        | some val =>
          rw [hcnt] at h
          unfold asReplicateCountLit at hcnt
          cases countLit with
          | Lit lit1 =>
            obtain ⟨c1, ty1⟩ := lit1
            cases c1 <;> simp at hcnt
            obtain ⟨⟨_, h8⟩, hval⟩ := hcnt
            subst hval
            cases h
            exact Nat.le_trans (Int.toNat_le.mpr (by omega)) (by simp [maxBoundByteString])
          | _ => simp at hcnt
      · rename_i _ lenLit _
        cases hlen : asInt64Lit lenLit with
        | none => rw [hlen] at h; cases h
        | some len =>
          rw [hlen] at h
          dsimp only at h
          by_cases hle : len ≤ Int.ofNat maxBoundByteString
          · rw [if_pos hle] at h; cases h
            exact Int.toNat_le.mpr hle
          · rw [if_neg hle] at h; cases h
      · split at h
        · rename_i k hk
          by_cases hle : k + 1 ≤ maxBoundByteString
          · rw [if_pos hle] at h; cases h; exact hle
          · rw [if_neg hle] at h; cases h
        · cases h
      · rename_i left _
        split at h
        · rename_i k1 k2 hk1 hk2
          by_cases hle : k1 + k2 ≤ maxBoundByteString
          · rw [if_pos hle] at h; cases h; exact hle
          · rw [if_neg hle] at h; cases h
        · cases h
      · cases h
    | _ => simp [maxByteStringSize] at h

theorem resolveHead_app_eval
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e g a : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {w : CekValue},
      resolveHead n Γ e = .App g a →
      FactsHold P Γ env ρ → EnvDistinct env → freshIn env e = true →
      lowerTotalExpr env e = some t → Halts ρ t w →
      ∃ (m : Nat) (f' : Expr) (env' : List VarId) (ρ' : CekEnv) (tf' ta : Term) (wf' wa : CekValue),
        m ≤ n ∧ resolveHead m Γ f' = g ∧
        FactsHold P Γ env' ρ' ∧ EnvDistinct env' ∧ freshIn env' a = true ∧
        lowerTotalExpr env' f' = some tf' ∧ lowerTotalExpr env' a = some ta ∧
        Halts ρ' tf' wf' ∧ Halts ρ' ta wa ∧ Reaches (.ret [.funV wf'] wa) (.halt w) := by
  intro n
  induction n with
  | zero =>
    intro Γ e g a env ρ t w h hfacts hd hfresh hlow hw
    rw [resolveHead_zero] at h
    subst h
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨tf', ta, htf', hta, rfl⟩ := lowerTotalExpr_app_some hlow
    obtain ⟨wf', wa, hwf', hwa, rest⟩ := halts_apply hw
    exact ⟨0, g, env, ρ, tf', ta, wf', wa, Nat.le_refl 0, resolveHead_zero Γ g,
      hfacts, hd, hfresh.2, htf', hta, hwf', hwa, rest⟩
  | succ n ih =>
    intro Γ e g a env ρ t w h hfacts hd hfresh hlow hw
    cases e with
    | Var x =>
      rw [resolveHead_var] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hw
        obtain ⟨⟨t', ht', hw'⟩, hfr'⟩ := hP _ _ _ _ hp
        obtain ⟨m, f', env', ρ', tf', ta, wf', wa, hm, hres, hF', hd'', hfa', htf', hta, hwf', hwa, rest⟩ :=
          ih Γ entry.2 g a h hfacts' hd' hfr' ht' hw'
        exact ⟨m, f', env', ρ', tf', ta, wf', wa, Nat.le_trans hm (Nat.le_succ n), hres,
          hF', hd'', hfa', htf', hta, hwf', hwa, rest⟩
    | App f0 a0 =>
      rw [resolveHead_app] at h
      simp only [Expr.App.injEq] at h
      obtain ⟨hfg, rfl⟩ := h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf0, ta0, htf0, hta0, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf0, wa0, hwf0, hwa0, rest⟩ := halts_apply hw
      exact ⟨n, f0, env, ρ, tf0, ta0, wf0, wa0, Nat.le_succ n, hfg,
        hfacts, hd, hfresh.2, htf0, hta0, hwf0, hwa0, rest⟩
    | Force _ => rw [resolveHead_force] at h; cases h
    | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ =>
      simp [resolveHead] at h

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
      obtain ⟨ts, talts, hlen_alts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      have hmemFresh : ∀ a ∈ alts, freshIn env a = true := by
        intro a ha
        have hfl := hfresh.2
        rw [freshInList_iff] at hfl
        exact hfl a ha
      suffices hAlts : ∀ a ∈ alts, ∃ k, maxByteStringSize n Γ a = some k ∧ k ≤ m by
        refine case_result (MaxByteStringSizeVal m) hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        obtain ⟨k, hfn, hkm⟩ := hAlts a ha
        obtain ⟨bs, rfl, hsz, _⟩ := ih Γ a k hfn hfacts hd (hmemFresh a ha) hlowa hw
        exact ⟨_, rfl, ⟨bs, rfl, Nat.le_trans hsz hkm, hmBound⟩⟩
      clear hlow hlen_alts hv htalts ts talts hfresh hmemFresh hmBound
      induction alts generalizing m with
      | nil => simp [maxSizeAlts] at h
      | cons a rest ihRest =>
        cases rest with
        | nil =>
          simp only [maxSizeAlts] at h
          intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨m, h, Nat.le_refl _⟩
        | cons a2 rest2 =>
          simp only [maxSizeAlts] at h
          cases h1 : maxByteStringSize n Γ a with
          | none => rw [h1] at h; cases h
          | some m1 =>
            cases h2 : maxSizeAlts (maxByteStringSize n Γ) (a2 :: rest2) with
            | none => rw [h1, h2] at h; cases h
            | some m2 =>
              rw [h1, h2] at h; cases h
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨m1, h1, Nat.le_max_left m1 m2⟩
              · obtain ⟨k, hk, hkm2⟩ := ihRest m2 h2 x hx'
                exact ⟨k, hk, Nat.le_trans hkm2 (Nat.le_max_right m1 m2)⟩
    | App f a =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hres : resolveHead n Γ f with
      | App g1 a1 =>
        simp only [maxByteStringSize, hres] at h
        cases g1 with
        | Builtin b =>
          cases b <;> try (simp at h; done)
          · -- AppendByteString
            dsimp only at h
            cases hleft : maxByteStringSize n Γ a1 with
            | none => rw [hleft] at h; cases h
            | some k1 =>
              cases hright : maxByteStringSize n Γ a with
              | none => rw [hleft, hright] at h; cases h
              | some k2 =>
                rw [hleft, hright] at h
                dsimp only at h
                by_cases hsum : k1 + k2 ≤ maxBoundByteString
                · rw [if_pos hsum] at h; cases h
                  obtain ⟨m0, f', env', ρ', tf', ta1, wf', wa1, _, hres', hF', hd', hfa1, htf', hta1, hwf', hwa1, rest1⟩ :=
                    resolveHead_app_eval hP n Γ f (.Builtin .AppendByteString) a1 hres hfacts hd hfresh.1 htf hwf
                  have hbp : builtinProtocolAfterSuccess (resolveHead m0 Γ f') =
                      some (.AppendByteString, .more .argV (.one .argV)) := by rw [hres']; rfl
                  have heval := eval_of_apply_second rfl
                    (resolveHead_protocol hProd m0 Γ f' hbp hF' hd' htf' hwf') rest1 rest
                  obtain ⟨bs1, rfl, hsz1, _⟩ := ih Γ a1 k1 hleft hF' hd' hfa1 hta1 hwa1
                  obtain ⟨bs2, rfl, hsz2, _⟩ := ih Γ a k2 hright hfacts hd hfresh.2 hta hwa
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
            cases harg : maxByteStringSize n Γ a with
            | none => rw [harg] at h; cases h
            | some k =>
              rw [harg] at h
              dsimp only at h
              by_cases hk : k + 1 ≤ maxBoundByteString
              · rw [if_pos hk] at h; cases h
                obtain ⟨m0, f', env', ρ', tf', ta1, wf', wa1, _, hres', hF', hd', _, htf', hta1, hwf', hwa1, rest1⟩ :=
                  resolveHead_app_eval hP n Γ f (.Builtin .ConsByteString) a1 hres hfacts hd hfresh.1 htf hwf
                have hbp : builtinProtocolAfterSuccess (resolveHead m0 Γ f') =
                    some (.ConsByteString, .more .argV (.one .argV)) := by rw [hres']; rfl
                have heval := eval_of_apply_second rfl
                  (resolveHead_protocol hProd m0 Γ f' hbp hF' hd' htf' hwf') rest1 rest
                obtain ⟨bs, rfl, hsz, _⟩ := ih Γ a k harg hfacts hd hfresh.2 hta hwa
                cases wa1 with
                | VCon cw =>
                  rw [show [CekValue.VCon (.ByteString bs), CekValue.VCon cw] =
                      [Const.ByteString bs, cw].map CekValue.VCon from rfl,
                    evalBuiltin_consts _ _ rfl] at heval
                  cases cw <;> (try cases heval)
                  dsimp [evalBuiltinConst] at heval
                  split at heval
                  · cases heval
                    refine ⟨_, rfl, ?_, hmBound⟩
                    rw [byteArray_size_append]
                    change 1 + bs.size ≤ k + 1
                    omega
                  · cases heval
                | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
              · rw [if_neg hk] at h; cases h
          · -- ReplicateByte
            dsimp only at h
            cases a1 with
            | Lit lit1 =>
              obtain ⟨c1, ty1⟩ := lit1
              cases c1 <;> (try (simp [asReplicateCountLit] at h; done))
              rename_i countVal
              cases hcnt : asReplicateCountLit (.Lit (.Integer countVal, ty1)) with
              | none => rw [hcnt] at h; cases h
              | some nCnt =>
                rw [hcnt] at h
                have hnc : countVal = nCnt := by
                  simp [asReplicateCountLit] at hcnt
                  exact hcnt.2
                rw [← hnc] at h
                cases h
                obtain ⟨m0, f', env', ρ', tf', ta1, wf', wa1, _, hres', hF', hd', _, htf', hta1, hwf', hwa1, rest1⟩ :=
                  resolveHead_app_eval hP n Γ f (.Builtin .ReplicateByte) (.Lit (.Integer countVal, ty1))
                    hres hfacts hd hfresh.1 htf hwf
                rw [lowerTotalExpr_lit] at hta1; cases hta1
                rw [halts_constant hwa1] at rest1
                have hbp : builtinProtocolAfterSuccess (resolveHead m0 Γ f') =
                    some (.ReplicateByte, .more .argV (.one .argV)) := by rw [hres']; rfl
                have heval := eval_of_apply_second rfl
                  (resolveHead_protocol hProd m0 Γ f' hbp hF' hd' htf' hwf') rest1 rest
                cases wa with
                | VCon cb =>
                  rw [show [CekValue.VCon cb, .VCon (.Integer countVal)] =
                      [cb, .Integer countVal].map CekValue.VCon from rfl,
                    evalBuiltin_consts _ _ rfl] at heval
                  cases cb <;> (try cases heval)
                  dsimp [evalBuiltinConst] at heval
                  split at heval
                  · cases heval
                  · cases heval
                    rename_i byteVal _
                    refine ⟨_, rfl, ?_, hmBound⟩
                    have hsz : (ByteArray.mk (Array.replicate countVal.toNat byteVal.toNat.toUInt8)).size =
                        countVal.toNat := by
                      dsimp [ByteArray.size]; exact Array.size_replicate
                    omega
                | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
            | _ => simp [asReplicateCountLit] at h
        | App g2 a2 =>
          cases g2 with
          | Builtin b =>
            cases b <;> try (simp at h; done)
            dsimp only at h
            cases a1 with
            | Lit lit1 =>
              obtain ⟨c1, ty1⟩ := lit1
              cases c1 <;> (try (simp [asInt64Lit] at h; done))
              rename_i lenVal
              cases hlen : asInt64Lit (.Lit (.Integer lenVal, ty1)) with
              | none => rw [hlen] at h; cases h
              | some nLen =>
                rw [hlen] at h
                have hn : lenVal = nLen := by
                  simp [asInt64Lit] at hlen
                  exact hlen.2
                rw [← hn] at h
                dsimp only at h
                by_cases hle : lenVal ≤ Int.ofNat maxBoundByteString
                · rw [if_pos hle] at h; cases h
                  obtain ⟨m0, f', env', ρ', tf', ta1, wf', wa1, _, hres', hF', hd', _, htf', hta1, hwf', hwa1, rest1⟩ :=
                    resolveHead_app_eval hP n Γ f (.App (.Builtin .SliceByteString) a2)
                      (.Lit (.Integer lenVal, ty1)) hres hfacts hd hfresh.1 htf hwf
                  rw [lowerTotalExpr_lit] at hta1; cases hta1
                  rw [halts_constant hwa1] at rest1
                  have hbp : builtinProtocolAfterSuccess (resolveHead m0 Γ f') =
                      some (.SliceByteString, .more .argV (.one .argV)) := by rw [hres']; rfl
                  obtain ⟨w_prev, heval⟩ := eval_of_apply_second_of_three rfl
                    (resolveHead_protocol hProd m0 Γ f' hbp hF' hd' htf' hwf') rest1 rest
                  cases wa with
                  | VCon cbs =>
                    cases w_prev with
                    | VCon cstart =>
                      rw [show [CekValue.VCon cbs, .VCon (.Integer lenVal), CekValue.VCon cstart] =
                          [cbs, .Integer lenVal, cstart].map CekValue.VCon from rfl,
                        evalBuiltin_consts _ _ rfl] at heval
                      cases cbs <;> (try cases heval)
                      cases cstart <;> (try cases heval)
                      dsimp [evalBuiltinConst] at heval
                      split at heval
                      · cases heval
                        refine ⟨_, rfl, ?_, hmBound⟩
                        refine Nat.le_trans (byteArray_extract_size_le _ _ _) ?_
                        by_cases hneg : lenVal < 0
                        · simp [hneg]
                        · simp [hneg]; omega
                      · cases heval
                    | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
                  | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
                · rw [if_neg hle] at h; cases h
            | _ => simp [asInt64Lit] at h
          | _ => simp at h
        | _ => simp at h
      | _ => simp only [maxByteStringSize, hres] at h; cases h
    | _ => simp [maxByteStringSize] at h

theorem boundedByteString_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → BoundedByteStringVal sv v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    simp only [boundedByteString, Bool.or_eq_true] at h
    rcases h with hmax | hrest
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hmax
      obtain ⟨bs, rfl, hsz, hmB⟩ := maxByteStringSize_sound hP (n + 1) Γ e m hm hfacts hd hfresh hlow hv
      exact ⟨bs, rfl, cByteStringOk_of_size_le sv bs (Nat.le_trans hsz hmB)⟩
    · cases e with
      | Var x =>
        simp only at hrest
        cases hf : Γ.find? (fun entry => entry.1 == x) with
        | none => rw [hf] at hrest; cases hrest
        | some entry =>
          rw [hf] at hrest
          obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
          obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
          exact ih Γ entry.2 (by simpa using hrest) hfacts' hd' hfr' ht' hv'
      | App f a =>
        simp only [Bool.or_eq_true] at hrest
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
        rcases hrest with h1 | h2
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
        simp only [Bool.and_eq_true, List.all_eq_true] at hrest
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨_, hall⟩ := hrest
        obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
        refine case_result (BoundedByteStringVal sv) hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        have hfa : freshIn env a = true := by
          have hfl := hfresh.2
          rw [freshInList_iff] at hfl
          exact hfl a ha
        obtain ⟨bs, rfl, hok⟩ := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
        exact ⟨_, rfl, ⟨bs, rfl, hok⟩⟩
      | _ => simp at hrest

/-! ## `FactRel` soundness for all 6 coalescing rules -/

private theorem canCoalesceByteString_ok
    {Γ : List (VarId × Expr)} {emptyLit : ByteArray} {totalLitSize : Nat}
    {x : Expr} {env : List VarId} {ρ : CekEnv} {tx : Term} {vx : CekValue}
    (hcoal : canCoalesceByteString Γ (emptyLit.size == 0) totalLitSize x = true)
    (hle : emptyLit.size ≤ totalLitSize)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (hfx : freshIn env x = true)
    (htx : lowerTotalExpr env x = some tx) (hvx : Halts ρ tx vx) :
    ∃ bx, vx = .VCon (.ByteString bx) ∧
      cByteStringOk sv bx = true ∧
      cByteStringOk sv (emptyLit ++ bx) = true ∧
      cByteStringOk sv (bx ++ emptyLit) = true := by
  unfold canCoalesceByteString at hcoal
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hcoal
  obtain ⟨hbounded, hguard⟩ := hcoal
  obtain ⟨bx, rfl, hokx⟩ := boundedByteString_sound PF_hP 64 Γ x hbounded hF hd hfx htx hvx
  refine ⟨bx, rfl, hokx, ?_, ?_⟩
  · rcases hguard with hempty | hmax
    · simp only [beq_iff_eq] at hempty
      rw [byteArray_eq_empty_of_size_zero hempty, byteArray_empty_append]
      exact hokx
    · cases hm : maxByteStringSize 64 Γ x with
      | none => rw [hm] at hmax; cases hmax
      | some mx =>
        rw [hm] at hmax
        simp only [decide_eq_true_eq] at hmax
        obtain ⟨bx', heq, hsz, _⟩ := maxByteStringSize_sound PF_hP 64 Γ x mx hm hF hd hfx htx hvx
        cases heq
        apply cByteStringOk_of_size_le
        rw [byteArray_size_append]
        omega
  · rcases hguard with hempty | hmax
    · simp only [beq_iff_eq] at hempty
      rw [byteArray_eq_empty_of_size_zero hempty, byteArray_append_empty]
      exact hokx
    · cases hm : maxByteStringSize 64 Γ x with
      | none => rw [hm] at hmax; cases hmax
      | some mx =>
        rw [hm] at hmax
        simp only [decide_eq_true_eq] at hmax
        obtain ⟨bx', heq, hsz, _⟩ := maxByteStringSize_sound PF_hP 64 Γ x mx hm hF hd hfx htx hvx
        cases heq
        apply cByteStringOk_of_size_le
        rw [byteArray_size_append]
        omega

/-- Rule 1: `AppendByteString b1 (AppendByteString b2 x) ⟶ AppendByteString (b1 ++ b2) x`. -/
theorem appendByteString_assoc_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b1 b2 : ByteArray} {ty1 ty2 : BuiltinType} {x : Expr}
    (hb1 : b1.size ≤ maxBoundByteString) (hb2 : b2.size ≤ maxBoundByteString)
    (hsum : b1.size + b2.size ≤ 1024)
    (hcoal : canCoalesceByteString Γ (b2.size == 0) (b1.size + b2.size) x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b1, ty1)))
        (.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b2, ty2))) x))
      (.App (.App (.Builtin .AppendByteString)
        (.Lit (.ByteString (b1 ++ b2), .AtomicType .TypeByteString))) x) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht1; cases ht1
  obtain ⟨t21, tx, ht21, htx, rfl⟩ := lowerTotalExpr_binary ht2
  rw [lowerTotalExpr_lit] at ht21; cases ht21
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx : freshIn env x = true := hfresh.2.2
  refine ⟨.Apply (.Apply (.Builtin .AppendByteString)
      (.Constant (.ByteString (b1 ++ b2), .AtomicType .TypeByteString))) tx, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htx]
  · intro ρ π henv hlen hπ hF
    have hsrc := reaches_trans
      (bin_left_lit_reaches (b := .AppendByteString) rfl π ρ (.ByteString b1) ty1
        (.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b2, ty2))) tx))
      (bin_left_lit_reaches (b := .AppendByteString) rfl
        (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString b1)] (.one .argV)) :: π) ρ
        (.ByteString b2) ty2 tx)
    have htgt := bin_left_lit_reaches (b := .AppendByteString) rfl π ρ
      (.ByteString (b1 ++ b2)) (.AtomicType .TypeByteString) tx
    refine obsRefines_of_reaches hsrc htgt ?_
    refine obsRefines_of_continuation ?_
    intro vx hvx
    obtain ⟨bx, rfl, hokx, hok_b2x, _⟩ :=
      canCoalesceByteString_ok hcoal (by omega) hF hd hfx htx hvx
    have hok1 : cByteStringOk sv b1 = true := cByteStringOk_of_size_le sv b1 hb1
    have hok2 : cByteStringOk sv b2 = true := cByteStringOk_of_size_le sv b2 hb2
    have hok12 : cByteStringOk sv (b1 ++ b2) = true := by
      apply cByteStringOk_of_size_le
      rw [byteArray_size_append]; simp [maxBoundByteString]; omega
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString b2)] (.one .argV)) ::
          .funV (.VBuiltin .AppendByteString [.VCon (.ByteString b1)] (.one .argV)) :: π)
          (.VCon (.ByteString bx)))
        (.ret π (.VCon (.ByteString (b1 ++ (b2 ++ bx))))) :=
      reaches_trans
        (reaches_of_steps 1 (bin_final (eval_appendByteString b2 bx hok2 hokx)))
        (reaches_of_steps 1 (bin_final (eval_appendByteString b1 (b2 ++ bx) hok1 hok_b2x)))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString (b1 ++ b2))] (.one .argV)) :: π)
          (.VCon (.ByteString bx)))
        (.ret π (.VCon (.ByteString ((b1 ++ b2) ++ bx)))) :=
      reaches_of_steps 1 (bin_final (eval_appendByteString (b1 ++ b2) bx hok12 hokx))
    rw [← byteArray_append_assoc] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 2: `AppendByteString (AppendByteString x b1) b2 ⟶ AppendByteString x (b1 ++ b2)`. -/
theorem appendByteString_assoc_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b1 b2 : ByteArray} {ty1 ty2 : BuiltinType} {x : Expr}
    (hb1 : b1.size ≤ maxBoundByteString) (hb2 : b2.size ≤ maxBoundByteString)
    (hsum : b1.size + b2.size ≤ 1024)
    (hcoal : canCoalesceByteString Γ (b1.size == 0) (b1.size + b2.size) x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendByteString)
        (.App (.App (.Builtin .AppendByteString) x) (.Lit (.ByteString b1, ty1))))
        (.Lit (.ByteString b2, ty2)))
      (.App (.App (.Builtin .AppendByteString) x)
        (.Lit (.ByteString (b1 ++ b2), .AtomicType .TypeByteString))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht2; cases ht2
  obtain ⟨tx, t12, htx, ht12, rfl⟩ := lowerTotalExpr_binary ht1
  rw [lowerTotalExpr_lit] at ht12; cases ht12
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx : freshIn env x = true := hfresh.1.2.1.2
  refine ⟨.Apply (.Apply (.Builtin .AppendByteString) tx)
      (.Constant (.ByteString (b1 ++ b2), .AtomicType .TypeByteString)), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htx]
  · intro ρ π henv hlen hπ hF
    have hsrc := reaches_trans
      (reaches_of_steps 4 (bin_head .AppendByteString π ρ
        (.Apply (.Apply (.Builtin .AppendByteString) tx) (.Constant (.ByteString b1, ty1)))
        (.Constant (.ByteString b2, ty2))))
      (reaches_of_steps 4 (bin_head .AppendByteString
        (.funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
          .arg (.Constant (.ByteString b2, ty2)) ρ :: π)
        ρ tx (.Constant (.ByteString b1, ty1))))
    have htgt := reaches_of_steps 4 (bin_head .AppendByteString π ρ tx
      (.Constant (.ByteString (b1 ++ b2), .AtomicType .TypeByteString)))
    refine obsRefines_of_reaches hsrc htgt ?_
    refine obsRefines_of_continuation ?_
    intro vx hvx
    obtain ⟨bx, rfl, hokx, _, hok_xb1⟩ :=
      canCoalesceByteString_ok hcoal (by omega) hF hd hfx htx hvx
    have hok1 : cByteStringOk sv b1 = true := cByteStringOk_of_size_le sv b1 hb1
    have hok2 : cByteStringOk sv b2 = true := cByteStringOk_of_size_le sv b2 hb2
    have hok12 : cByteStringOk sv (b1 ++ b2) = true := by
      apply cByteStringOk_of_size_le
      rw [byteArray_size_append]; simp [maxBoundByteString]; omega
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
          .arg (.Constant (.ByteString b1, ty1)) ρ ::
          .funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
          .arg (.Constant (.ByteString b2, ty2)) ρ :: π)
          (.VCon (.ByteString bx)))
        (.ret π (.VCon (.ByteString ((bx ++ b1) ++ b2)))) :=
      reaches_trans
        (bin_right_lit_finish (b := .AppendByteString) rfl (eval_appendByteString bx b1 hokx hok1))
        (bin_right_lit_finish (b := .AppendByteString) rfl (eval_appendByteString (bx ++ b1) b2 hok_xb1 hok2))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
          .arg (.Constant (.ByteString (b1 ++ b2), .AtomicType .TypeByteString)) ρ :: π)
          (.VCon (.ByteString bx)))
        (.ret π (.VCon (.ByteString (bx ++ (b1 ++ b2))))) :=
      bin_right_lit_finish (b := .AppendByteString) rfl (eval_appendByteString bx (b1 ++ b2) hokx hok12)
    rw [byteArray_append_assoc] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 3: `AppendString s1 (AppendString s2 x) ⟶ AppendString (s1 ++ s2) x`. -/
theorem appendString_assoc_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {x : Expr}
    (hknown : knownString 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendString) (.Lit (.String s1, ty1)))
        (.App (.App (.Builtin .AppendString) (.Lit (.String s2, ty2))) x))
      (.App (.App (.Builtin .AppendString)
        (.Lit (.String (s1 ++ s2), .AtomicType .TypeString))) x) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht1; cases ht1
  obtain ⟨t21, tx, ht21, htx, rfl⟩ := lowerTotalExpr_binary ht2
  rw [lowerTotalExpr_lit] at ht21; cases ht21
  refine ⟨.Apply (.Apply (.Builtin .AppendString)
      (.Constant (.String (s1 ++ s2), .AtomicType .TypeString))) tx, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htx]
  · intro ρ π henv hlen hπ hF
    have hsrc := reaches_trans
      (bin_left_lit_reaches (b := .AppendString) rfl π ρ (.String s1) ty1
        (.Apply (.Apply (.Builtin .AppendString) (.Constant (.String s2, ty2))) tx))
      (bin_left_lit_reaches (b := .AppendString) rfl
        (.funV (.VBuiltin .AppendString [.VCon (.String s1)] (.one .argV)) :: π) ρ
        (.String s2) ty2 tx)
    have htgt := bin_left_lit_reaches (b := .AppendString) rfl π ρ
      (.String (s1 ++ s2)) (.AtomicType .TypeString) tx
    refine obsRefines_of_reaches hsrc htgt ?_
    refine obsRefines_of_continuation ?_
    intro vx hvx
    obtain ⟨sx, rfl⟩ := knownString_sound PF_produces 64 Γ x hknown hF hd htx hvx
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendString [.VCon (.String s2)] (.one .argV)) ::
          .funV (.VBuiltin .AppendString [.VCon (.String s1)] (.one .argV)) :: π)
          (.VCon (.String sx)))
        (.ret π (.VCon (.String (s1 ++ (s2 ++ sx))))) :=
      reaches_trans
        (reaches_of_steps 1 (bin_final (eval_appendString s2 sx)))
        (reaches_of_steps 1 (bin_final (eval_appendString s1 (s2 ++ sx))))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .AppendString [.VCon (.String (s1 ++ s2))] (.one .argV)) :: π)
          (.VCon (.String sx)))
        (.ret π (.VCon (.String ((s1 ++ s2) ++ sx)))) :=
      reaches_of_steps 1 (bin_final (eval_appendString (s1 ++ s2) sx))
    rw [← String.append_assoc] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 4: `AppendString (AppendString x s1) s2 ⟶ AppendString x (s1 ++ s2)`. -/
theorem appendString_assoc_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {s1 s2 : String} {ty1 ty2 : BuiltinType} {x : Expr}
    (hknown : knownString 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendString)
        (.App (.App (.Builtin .AppendString) x) (.Lit (.String s1, ty1))))
        (.Lit (.String s2, ty2)))
      (.App (.App (.Builtin .AppendString) x)
        (.Lit (.String (s1 ++ s2), .AtomicType .TypeString))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht2; cases ht2
  obtain ⟨tx, t12, htx, ht12, rfl⟩ := lowerTotalExpr_binary ht1
  rw [lowerTotalExpr_lit] at ht12; cases ht12
  refine ⟨.Apply (.Apply (.Builtin .AppendString) tx)
      (.Constant (.String (s1 ++ s2), .AtomicType .TypeString)), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htx]
  · intro ρ π henv hlen hπ hF
    have hsrc := reaches_trans
      (reaches_of_steps 4 (bin_head .AppendString π ρ
        (.Apply (.Apply (.Builtin .AppendString) tx) (.Constant (.String s1, ty1)))
        (.Constant (.String s2, ty2))))
      (reaches_of_steps 4 (bin_head .AppendString
        (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String s2, ty2)) ρ :: π)
        ρ tx (.Constant (.String s1, ty1))))
    have htgt := reaches_of_steps 4 (bin_head .AppendString π ρ tx
      (.Constant (.String (s1 ++ s2), .AtomicType .TypeString)))
    refine obsRefines_of_reaches hsrc htgt ?_
    refine obsRefines_of_continuation ?_
    intro vx hvx
    obtain ⟨sx, rfl⟩ := knownString_sound PF_produces 64 Γ x hknown hF hd htx hvx
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String s1, ty1)) ρ ::
          .funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String s2, ty2)) ρ :: π)
          (.VCon (.String sx)))
        (.ret π (.VCon (.String ((sx ++ s1) ++ s2)))) :=
      reaches_trans
        (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sx s1))
        (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString (sx ++ s1) s2))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg (.Constant (.String (s1 ++ s2), .AtomicType .TypeString)) ρ :: π)
          (.VCon (.String sx)))
        (.ret π (.VCon (.String (sx ++ (s1 ++ s2))))) :=
      bin_right_lit_finish (b := .AppendString) rfl (eval_appendString sx (s1 ++ s2))
    rw [String.append_assoc] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 5: `ConsByteString w (AppendByteString b x) ⟶ AppendByteString ([w] ++ b) x`. -/
theorem cons_appendByteString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w : Int} {b : ByteArray} {tyw tyb : BuiltinType} {x : Expr}
    (hw : word8Ok w = true) (hb : b.size ≤ maxBoundByteString) (hsum : b.size + 1 ≤ 1024)
    (hcoal : canCoalesceByteString Γ (b.size == 0) (1 + b.size) x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, tyw)))
        (.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b, tyb))) x))
      (.App (.App (.Builtin .AppendByteString)
        (.Lit (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ b), .AtomicType .TypeByteString))) x) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht1; cases ht1
  obtain ⟨t21, tx, ht21, htx, rfl⟩ := lowerTotalExpr_binary ht2
  rw [lowerTotalExpr_lit] at ht21; cases ht21
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfx : freshIn env x = true := hfresh.2.2
  refine ⟨.Apply (.Apply (.Builtin .AppendByteString)
      (.Constant (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ b), .AtomicType .TypeByteString)))
      tx, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htx]
  · intro ρ π henv hlen hπ hF
    have hsrc := reaches_trans
      (bin_left_lit_reaches (b := .ConsByteString) rfl π ρ (.Integer w) tyw
        (.Apply (.Apply (.Builtin .AppendByteString) (.Constant (.ByteString b, tyb))) tx))
      (bin_left_lit_reaches (b := .AppendByteString) rfl
        (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) :: π) ρ
        (.ByteString b) tyb tx)
    have htgt := bin_left_lit_reaches (b := .AppendByteString) rfl π ρ
      (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ b)) (.AtomicType .TypeByteString) tx
    refine obsRefines_of_reaches hsrc htgt ?_
    refine obsRefines_of_continuation ?_
    intro vx hvx
    obtain ⟨bx, rfl, hokx, hok_bx, _⟩ :=
      canCoalesceByteString_ok hcoal (by omega) hF hd hfx htx hvx
    have hokb : cByteStringOk sv b = true := cByteStringOk_of_size_le sv b hb
    have hokwb : cByteStringOk sv (ByteArray.mk #[w.toNat.toUInt8] ++ b) = true := by
      apply cByteStringOk_of_size_le
      rw [byteArray_size_append]
      change 1 + b.size ≤ maxBoundByteString
      simp [maxBoundByteString]; omega
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString b)] (.one .argV)) ::
          .funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) :: π)
          (.VCon (.ByteString bx)))
        (.ret π (.VCon (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ (b ++ bx))))) :=
      reaches_trans
        (reaches_of_steps 1 (bin_final (eval_appendByteString b bx hokb hokx)))
        (reaches_of_steps 1 (bin_final (eval_consByteString w (b ++ bx) hw hok_bx)))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .AppendByteString
          [.VCon (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ b))] (.one .argV)) :: π)
          (.VCon (.ByteString bx)))
        (.ret π (.VCon (.ByteString ((ByteArray.mk #[w.toNat.toUInt8] ++ b) ++ bx)))) :=
      reaches_of_steps 1 (bin_final (eval_appendByteString (ByteArray.mk #[w.toNat.toUInt8] ++ b) bx hokwb hokx))
    rw [← byteArray_append_assoc] at hfinL
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 6: `AppendByteString (EncodeUtf8 s1) (EncodeUtf8 s2) ⟶ EncodeUtf8 (AppendString s1 s2)`. -/
theorem appendByteString_encodeUtf8_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {enc1 enc2 s1 s2 : Expr}
    (henc1 : resolveHead 64 Γ enc1 = .Builtin .EncodeUtf8)
    (henc2 : resolveHead 64 Γ enc2 = .Builtin .EncodeUtf8)
    (hs1 : boundedString 64 Γ s1 = true) (hs2 : boundedString 64 Γ s2 = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendByteString) (.App enc1 s1)) (.App enc2 s2))
      (.App (.Builtin .EncodeUtf8) (.App (.App (.Builtin .AppendString) s1) s2)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tenc1, ts1, htenc1, hts1, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tenc2, ts2, htenc2, hts2, rfl⟩ := lowerTotalExpr_app_some ht2
  refine ⟨.Apply (.Builtin .EncodeUtf8) (.Apply (.Apply (.Builtin .AppendString) ts1) ts2), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hts1, hts2]
  · intro ρ π henv hlen hπ hF
    have hwf1 := resolveHead_forced_halts 64 Γ enc1 henc1 (b := .EncodeUtf8) (rem := .one .argV) rfl
      (hF.mono PF_produces) hd htenc1
    have hwf2 := resolveHead_forced_halts 64 Γ enc2 henc2 (b := .EncodeUtf8) (rem := .one .argV) rfl
      (hF.mono PF_produces) hd htenc2
    have hsrc1 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .AppendByteString) (.Apply tenc1 ts1)) (.Apply tenc2 ts2)))
        (.compute (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
          .arg (.Apply tenc2 ts2) ρ :: π) ρ ts1) := by
      refine reaches_trans (reaches_of_steps 4 (bin_head .AppendByteString π ρ _ _)) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact reaches_trans (halts_on_stack hwf1 _) (reaches_of_steps 1 rfl)
    have htgt1 : Reaches
        (.compute π ρ (.Apply (.Builtin .EncodeUtf8) (.Apply (.Apply (.Builtin .AppendString) ts1) ts2)))
        (.compute (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg ts2 ρ :: .funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π) ρ ts1) := by
      have h3 : steps 3 (.compute π ρ
          (.Apply (.Builtin .EncodeUtf8) (.Apply (.Apply (.Builtin .AppendString) ts1) ts2))) =
          .compute (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π) ρ
            (.Apply (.Apply (.Builtin .AppendString) ts1) ts2) := by
        simp [steps, step, show expectedArgs .EncodeUtf8 = .one .argV from rfl]
      exact reaches_trans (reaches_of_steps 3 h3)
        (reaches_of_steps 4 (bin_head .AppendString (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π) ρ ts1 ts2))
    refine obsRefines_of_reaches hsrc1 htgt1 ?_
    refine obsRefines_of_continuation ?_
    intro v1 hv1
    obtain ⟨str1, rfl, hstr1⟩ := boundedString_sound PF_produces 64 Γ s1 hs1 hF hd hts1 hv1
    have hsrc2 : Reaches
        (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
          .arg (.Apply tenc2 ts2) ρ :: π) (.VCon (.String str1)))
        (.compute (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .AppendByteString [.VCon (.ByteString str1.toUTF8)] (.one .argV)) :: π)
          ρ ts2) := by
      have h_enc : step (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
          .arg (.Apply tenc2 ts2) ρ :: π) (.VCon (.String str1))) =
          .ret (.funV (.VBuiltin .AppendByteString [] (expectedArgs .AppendByteString)) ::
            .arg (.Apply tenc2 ts2) ρ :: π) (.VCon (.ByteString str1.toUTF8)) := by
        simp [step, ExpectedArgs.head, ExpectedArgs.tail, eval_encodeUtf8]
      refine reaches_trans (reaches_of_steps 1 h_enc) ?_
      refine reaches_trans (reaches_of_steps 2 (bin_mid (b := .AppendByteString) rfl π ρ _ _)) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      exact reaches_trans (halts_on_stack hwf2 _) (reaches_of_steps 1 rfl)
    have htgt2 : Reaches
        (.ret (.funV (.VBuiltin .AppendString [] (expectedArgs .AppendString)) ::
          .arg ts2 ρ :: .funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π)
          (.VCon (.String str1)))
        (.compute (.funV (.VBuiltin .AppendString [.VCon (.String str1)] (.one .argV)) ::
          .funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π) ρ ts2) :=
      reaches_of_steps 2 (bin_mid (b := .AppendString) rfl
        (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π) ρ ts2 (.VCon (.String str1)))
    refine obsRefines_of_reaches hsrc2 htgt2 ?_
    refine obsRefines_of_continuation ?_
    intro v2 hv2
    obtain ⟨str2, rfl, hstr2⟩ := boundedString_sound PF_produces 64 Γ s2 hs2 hF hd hts2 hv2
    have hok1 : cByteStringOk sv str1.toUTF8 = true := by
      apply cByteStringOk_of_size_le; rw [String.size_toUTF8]; exact hstr1
    have hok2 : cByteStringOk sv str2.toUTF8 = true := by
      apply cByteStringOk_of_size_le; rw [String.size_toUTF8]; exact hstr2
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .AppendByteString [.VCon (.ByteString str1.toUTF8)] (.one .argV)) :: π)
          (.VCon (.String str2)))
        (.ret π (.VCon (.ByteString (str1.toUTF8 ++ str2.toUTF8)))) := by
      have h_enc : step (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
          .funV (.VBuiltin .AppendByteString [.VCon (.ByteString str1.toUTF8)] (.one .argV)) :: π)
          (.VCon (.String str2))) =
          .ret (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString str1.toUTF8)] (.one .argV)) :: π)
            (.VCon (.ByteString str2.toUTF8)) := by
        simp [step, ExpectedArgs.head, ExpectedArgs.tail, eval_encodeUtf8]
      exact reaches_trans (reaches_of_steps 1 h_enc)
        (reaches_of_steps 1 (bin_final (eval_appendByteString str1.toUTF8 str2.toUTF8 hok1 hok2)))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .AppendString [.VCon (.String str1)] (.one .argV)) ::
          .funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π)
          (.VCon (.String str2)))
        (.ret π (.VCon (.ByteString (str1 ++ str2).toUTF8))) := by
      have h_enc : step (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) :: π)
          (.VCon (.String (str1 ++ str2)))) =
          .ret π (.VCon (.ByteString (str1 ++ str2).toUTF8)) := by
        simp [step, ExpectedArgs.head, ExpectedArgs.tail, eval_encodeUtf8]
      exact reaches_trans
        (reaches_of_steps 1 (bin_final (eval_appendString str1 str2)))
        (reaches_of_steps 1 h_enc)
    rw [string_toUTF8_append] at hfinR
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-! ## Rewrite, freshness, and walk soundness -/

omit sv in
private theorem coalesceAppendByteLeft_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : coalesceAppendByteLeft Γ e = some r) :
    freshIn env r = true := by
  unfold coalesceAppendByteLeft at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at he ⊢
      exact ⟨⟨trivial, trivial⟩, he.2.2⟩
    · cases h
  · cases h

omit sv in
private theorem coalesceAppendByteRight_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : coalesceAppendByteRight Γ e = some r) :
    freshIn env r = true := by
  unfold coalesceAppendByteRight at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at he ⊢
      exact ⟨⟨trivial, he.1.2.1.2⟩, trivial⟩
    · cases h
  · cases h

omit sv in
private theorem coalesceAppendStringLeft_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : coalesceAppendStringLeft Γ e = some r) :
    freshIn env r = true := by
  unfold coalesceAppendStringLeft at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at he ⊢
      exact ⟨⟨trivial, trivial⟩, he.2.2⟩
    · cases h
  · cases h

omit sv in
private theorem coalesceAppendStringRight_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : coalesceAppendStringRight Γ e = some r) :
    freshIn env r = true := by
  unfold coalesceAppendStringRight at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at he ⊢
      exact ⟨⟨trivial, he.1.2.1.2⟩, trivial⟩
    · cases h
  · cases h

omit sv in
private theorem coalesceConsAppendByte_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : coalesceConsAppendByte Γ e = some r) :
    freshIn env r = true := by
  unfold coalesceConsAppendByte at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at he ⊢
      exact ⟨⟨trivial, trivial⟩, he.2.2⟩
    · cases h
  · cases h

omit sv in
private theorem coalesceEncodeUtf8_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : coalesceEncodeUtf8 Γ e = some r) :
    freshIn env r = true := by
  unfold coalesceEncodeUtf8 at h
  split at h
  · split at h
    · split at h
      · cases h
        simp only [freshIn, Bool.and_eq_true] at he ⊢
        exact ⟨trivial, ⟨⟨trivial, he.1.2.2⟩, he.2.2⟩⟩
      · cases h
    · cases h
  · cases h

omit sv in
theorem stringByteCoalesceStep_fresh {Γ : List (VarId × Expr)} {e r : Expr} {env : List VarId}
    (he : freshIn env e = true) (h : stringByteCoalesceStep Γ e = some r) :
    freshIn env r = true := by
  unfold stringByteCoalesceStep at h
  rcases h1 : coalesceAppendByteLeft Γ e with _ | r1
  · rw [h1] at h
    rcases h2 : coalesceAppendByteRight Γ e with _ | r2
    · rw [h2] at h
      rcases h3 : coalesceAppendStringLeft Γ e with _ | r3
      · rw [h3] at h
        rcases h4 : coalesceAppendStringRight Γ e with _ | r4
        · rw [h4] at h
          rcases h5 : coalesceConsAppendByte Γ e with _ | r5
          · rw [h5] at h
            exact coalesceEncodeUtf8_fresh he (by simpa [Option.orElse] using h)
          · rw [h5] at h; cases h; exact coalesceConsAppendByte_fresh he h5
        · rw [h4] at h; cases h; exact coalesceAppendStringRight_fresh he h4
      · rw [h3] at h; cases h; exact coalesceAppendStringLeft_fresh he h3
    · rw [h2] at h; cases h; exact coalesceAppendByteRight_fresh he h2
  · rw [h1] at h; cases h; exact coalesceAppendByteLeft_fresh he h1

private theorem coalesceAppendByteLeft_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e r : Expr}
    (h : coalesceAppendByteLeft Γ e = some r) : FactRel G PF Γ e r := by
  unfold coalesceAppendByteLeft at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact appendByteString_assoc_left_factRel
        (by simpa [decide_eq_true_eq] using hcond.1.1.1)
        (by simpa [decide_eq_true_eq] using hcond.1.1.2)
        (by simpa [decide_eq_true_eq] using hcond.1.2)
        hcond.2
    · cases h
  · cases h

private theorem coalesceAppendByteRight_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e r : Expr}
    (h : coalesceAppendByteRight Γ e = some r) : FactRel G PF Γ e r := by
  unfold coalesceAppendByteRight at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact appendByteString_assoc_right_factRel
        (by simpa [decide_eq_true_eq] using hcond.1.1.1)
        (by simpa [decide_eq_true_eq] using hcond.1.1.2)
        (by simpa [decide_eq_true_eq] using hcond.1.2)
        hcond.2
    · cases h
  · cases h

private theorem coalesceAppendStringLeft_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e r : Expr}
    (h : coalesceAppendStringLeft Γ e = some r) : FactRel G PF Γ e r := by
  unfold coalesceAppendStringLeft at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact appendString_assoc_left_factRel hcond.2
    · cases h
  · cases h

private theorem coalesceAppendStringRight_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e r : Expr}
    (h : coalesceAppendStringRight Γ e = some r) : FactRel G PF Γ e r := by
  unfold coalesceAppendStringRight at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact appendString_assoc_right_factRel hcond.2
    · cases h
  · cases h

private theorem coalesceConsAppendByte_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e r : Expr}
    (h : coalesceConsAppendByte Γ e = some r) : FactRel G PF Γ e r := by
  unfold coalesceConsAppendByte at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      exact cons_appendByteString_factRel hcond.1.1.1
        (by simpa [decide_eq_true_eq] using hcond.1.1.2)
        (by simpa [decide_eq_true_eq] using hcond.1.2)
        hcond.2
    · cases h
  · cases h

private theorem coalesceEncodeUtf8_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e r : Expr}
    (h : coalesceEncodeUtf8 Γ e = some r) : FactRel G PF Γ e r := by
  unfold coalesceEncodeUtf8 at h
  split at h
  · split at h
    · rename_i henc1 henc2
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true] at hcond
        exact appendByteString_encodeUtf8_factRel henc1 henc2 hcond.1 hcond.2
      · cases h
    · cases h
  · cases h

theorem stringByteCoalesceStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e r : Expr}
    (h : stringByteCoalesceStep Γ e = some r) : FactRel G PF Γ e r := by
  unfold stringByteCoalesceStep at h
  rcases h1 : coalesceAppendByteLeft Γ e with _ | r1
  · rw [h1] at h
    rcases h2 : coalesceAppendByteRight Γ e with _ | r2
    · rw [h2] at h
      rcases h3 : coalesceAppendStringLeft Γ e with _ | r3
      · rw [h3] at h
        rcases h4 : coalesceAppendStringRight Γ e with _ | r4
        · rw [h4] at h
          rcases h5 : coalesceConsAppendByte Γ e with _ | r5
          · rw [h5] at h
            exact coalesceEncodeUtf8_factRel (by simpa [Option.orElse] using h)
          · rw [h5] at h; cases h; exact coalesceConsAppendByte_factRel h5
        · rw [h4] at h; cases h; exact coalesceAppendStringRight_factRel h4
      · rw [h3] at h; cases h; exact coalesceAppendStringLeft_factRel h3
    · rw [h2] at h; cases h; exact coalesceAppendByteRight_factRel h2
  · rw [h1] at h; cases h; exact coalesceAppendByteLeft_factRel h1

omit sv in
theorem stringByteCoalesceRewrite_fresh (Γ : List (VarId × Expr)) {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (stringByteCoalesceRewrite Γ x) = true := by
  unfold stringByteCoalesceRewrite
  cases h : stringByteCoalesceStep Γ x with
  | none => exact hx
  | some r => exact stringByteCoalesceStep_fresh hx h

theorem stringByteCoalesceRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (stringByteCoalesceRewrite Γ x) := by
  unfold stringByteCoalesceRewrite
  cases h : stringByteCoalesceStep Γ x with
  | none => exact FactRel.refl _ _ _ _
  | some r => exact stringByteCoalesceStep_factRel h

omit sv in
theorem stringByteCoalesceBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (stringByteCoalesceWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (stringByteCoalesceWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (stringByteCoalesceBindings Γ bindings).1
          (stringByteCoalesceWalk (stringByteCoalesceBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [stringByteCoalesceBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [stringByteCoalesceBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      stringByteCoalesceBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, stringByteCoalesceWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem stringByteCoalesceWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (stringByteCoalesceWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_1]
    have hbinds := stringByteCoalesceBindings_fresh body
      (fun Γ' env' hf' => stringByteCoalesceWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => stringByteCoalesceWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, stringByteCoalesceWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, stringByteCoalesceWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_4]
    apply stringByteCoalesceRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨stringByteCoalesceWalk_fresh f Γ env hf.1, stringByteCoalesceWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact stringByteCoalesceWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact stringByteCoalesceWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact stringByteCoalesceWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [stringByteCoalesceWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨stringByteCoalesceWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact stringByteCoalesceWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [stringByteCoalesceWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [stringByteCoalesceWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [stringByteCoalesceWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [stringByteCoalesceWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem stringByteCoalesceBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (stringByteCoalesceWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (stringByteCoalesceWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (stringByteCoalesceWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (stringByteCoalesceBindings Γ bindings).1
            (stringByteCoalesceWalk (stringByteCoalesceBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [stringByteCoalesceBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [stringByteCoalesceBindings.eq_2]
    simp only []
    have ih := stringByteCoalesceBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb')) ((x, stringByteCoalesceWalk Γ r) :: Γ)
    have hkeep := (FactRel.let_single (er := er) (stringByteCoalesceWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
    exact hkeep.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem stringByteCoalesceWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (stringByteCoalesceWalk Γ e)
  | .Let bindings body, Γ => by
    rw [stringByteCoalesceWalk.eq_1]
    have hbinds := stringByteCoalesceBindings_factRel body
      (fun Γ' => stringByteCoalesceWalk_factRel body Γ')
      bindings (fun b _ Γ' => stringByteCoalesceWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => stringByteCoalesceWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [stringByteCoalesceWalk.eq_2]
    exact (stringByteCoalesceWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [stringByteCoalesceWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [stringByteCoalesceWalk.eq_2]
      exact (stringByteCoalesceWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [stringByteCoalesceWalk.eq_4]
    refine ((stringByteCoalesceWalk_factRel f Γ).app
      (stringByteCoalesceWalk_factRel a Γ)).trans (stringByteCoalesceRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨stringByteCoalesceWalk_fresh f Γ env hf.1, stringByteCoalesceWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [stringByteCoalesceWalk.eq_5]
    exact (stringByteCoalesceWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [stringByteCoalesceWalk.eq_6]
    exact (stringByteCoalesceWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [stringByteCoalesceWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => stringByteCoalesceWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [stringByteCoalesceWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (stringByteCoalesceWalk Γ c) :=
      fun c _ => stringByteCoalesceWalk_factRel c Γ
    exact FactRel.case (stringByteCoalesceWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)
  | .Var _, _ => by rw [stringByteCoalesceWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [stringByteCoalesceWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [stringByteCoalesceWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [stringByteCoalesceWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.StringByteCoalesce

namespace Moist.Verified.StringByteCoalesce

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.StringByteCoalesce

/-- Pass W2-M8 (`simplifyStringByteCoalesce`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyStringByteCoalesce_refines (e : Expr) :
    MIRCtxRefines e (simplifyStringByteCoalesce e) := by
  unfold simplifyStringByteCoalesce
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (stringByteCoalesceWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.StringByteCoalesce
