import Lean
import Moist.MIR.Optimize.Advanced.ValueDeepAlgebra
import Moist.Verified.ValueAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Deep Value Algebraic Simplifications (`simplifyValueDeep`)

Proves `Moist.Verified.ValueDeepAlgebra.simplifyValueDeep_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyValueDeep e)`
for every `SemVariant` (`C` and `E`):

1. Pure `Moist.Plutus.Value` lemmas: `negativeAmounts` preservation under `insertCoin`,
   `scaleValue`, `unionValue`; `totalSize` bounds under `insertCoin`, `scaleValue`,
   `unionValue`; `scaleValue` on empty value; `valueContains` with empty value;
   `lookupCoin_insertCoin_nonzero`; `insertCoin_insertCoin_overwrite`; `unValueData_valueData`.
2. Soundness of `knownNonNegValue`, `knownShortKey`, and `maxValueSize`.
3. `FactRel` soundness for all 6 rewrite rules, freshness preservation (`valueDeepWalk_fresh`),
   `valueDeepWalk_factRel` (with `envCleared` on shadowed binders), and top-level
   `simplifyValueDeep_refines`.
-/

namespace Moist.Verified.ShapeFacts.ValueDeepAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ValueDeepAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt knownInteger totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString boundedByteString
  retainEvalTraceFree)
open Moist.MIR.Advanced.ValueAlgebra (emptyValueLit isEmptyValueLit sameVarOrByteStringLit)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (ByteStringValue knownByteString_sound retainEvalTraceFree_fresh
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.ValueAlgebra
  (WellFormedEntries WellFormedValue NonNegValue
   keyLt_irrefl keyLt_trans keyLt_ne ascending_head_lt ascending_tail
   find?_mem_of_ascending find?_not_mem find?_erase_of_ascending find?_upsert_self
   mem_erase_mem mem_upsert_mem
   upsert_preserves_ascending erase_preserves_ascending mergeWith_spec
   build?_eq_some_of_isSome wellFormedEntries_parts wellFormedEntries_of_parts
   unValueData_wellFormed scaleValue_wellFormed unionValue_wellFormed insertCoin_wellFormed
   knownWellFormedValue_sound)

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem lowerTotalExpr_unary {env : List VarId} {b : BuiltinFun} {e₁ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e₁) = some t) :
    ∃ t₁, lowerTotalExpr env e₁ = some t₁ ∧ t = .Apply (.Builtin b) t₁ := by
  obtain ⟨tb, t₁, htb, ht₁, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, ht₁, rfl⟩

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
private theorem lowerTotalExpr_ternary {env : List VarId} {b : BuiltinFun}
    {e₁ e₂ e₃ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.App (.Builtin b) e₁) e₂) e₃) = some t) :
    ∃ t₁ t₂ t₃, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      lowerTotalExpr env e₃ = some t₃ ∧
      t = .Apply (.Apply (.Apply (.Builtin b) t₁) t₂) t₃ := by
  obtain ⟨tf, t₃, htf, ht₃, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary htf
  exact ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, rfl⟩

omit sv in
private theorem lowerTotalExpr_quaternary {env : List VarId} {b : BuiltinFun}
    {e₁ e₂ e₃ e₄ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.App (.App (.Builtin b) e₁) e₂) e₃) e₄) = some t) :
    ∃ t₁ t₂ t₃ t₄, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      lowerTotalExpr env e₃ = some t₃ ∧ lowerTotalExpr env e₄ = some t₄ ∧
      t = .Apply (.Apply (.Apply (.Apply (.Builtin b) t₁) t₂) t₃) t₄ := by
  obtain ⟨tf, t₄, htf, ht₄, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, rfl⟩ := lowerTotalExpr_ternary htf
  exact ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, rfl⟩

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

omit sv in
private theorem builtinProtocol_rem_one_argV {rem : ExpectedArgs}
    (hhead : rem.head = .argV) (hfinal : rem.isFinal = true) :
    rem = .one .argV := by
  cases rem with
  | one k =>
    cases k
    · rfl
    · exact absurd hhead (by decide)
  | more _ _ => simp [ExpectedArgs.isFinal] at hfinal

private theorem resolveHead_app_arg
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f g a₀ : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App g a₀)
    (hbp : builtinProtocolAfterSuccess (.App g a₀) = some (b, .one .argV))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (hlow : lowerTotalExpr env f = some tf) (hf : Halts ρ tf wf) :
    ∃ k ta₀ wa₀ prevArgs, k ≤ env.length ∧
      lowerTotalExpr (env.drop k) a₀ = some ta₀ ∧
      Halts (dropEnv k ρ) ta₀ wa₀ ∧
      freshIn (env.drop k) a₀ = true ∧
      FactsHold P Γ (env.drop k) (dropEnv k ρ) ∧ EnvDistinct (env.drop k) ∧
      wf = .VBuiltin b (wa₀ :: prevArgs) (.one .argV) ∧
      prevArgs.length + 2 = valueArity (expectedArgs b) := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  obtain ⟨k, m, e₁, t₁, ta₀, wf₁, wa₀, hk, _, hres₁, ht₁, hta₀, hwf₁, hwa₀, happ, _, hfa₀, hfacts', hd'⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh hlow hf
  obtain ⟨rem', hbp', hhead', htail'⟩ := protocol_app hbp
  have hrem' : rem' = .more .argV (.one .argV) := by
    cases rem' with
    | one _ => cases htail'
    | more k r => cases hhead'; cases htail'; rfl
  subst hrem'
  obtain ⟨prevArgs, rfl, hlen⟩ :=
    resolveHead_protocol hProd m Γ e₁ (hres₁ ▸ hbp') hfacts' hd' ht₁ hwf₁
  have hwf_eq := apply_partial (rest := .one .argV) rfl happ
  refine ⟨k, ta₀, wa₀, prevArgs, hk, hta₀, hwa₀, hfa₀, hfacts', hd', hwf_eq, ?_⟩
  simpa [valueArity] using hlen

omit sv in
private theorem byteArray_extract_size_le (bs : ByteArray) (s e : Nat) :
    (bs.extract s e).size ≤ e - s := by
  simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
    ByteArray.emptyWithCapacity]
  omega

private theorem eval_of_apply_final {b : BuiltinFun} {args : List CekValue} {wa v : CekValue}
    (rest : Reaches (.ret [.funV (.VBuiltin b args (.one .argV))] wa) (.halt v)) :
    evalBuiltin b (wa :: args) = some v := by
  rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
  · cases imp
  · cases heq
    rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
    · cases ht
    · exact heval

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

/-! ## Value predicates -/

def ShortKeyValue (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ Moist.Plutus.Value.keyOk bs = true

def SizedValue (bound : Nat) (v : CekValue) : Prop :=
  ∃ entries, v = .VCon (.Value entries) ∧ WellFormedEntries entries ∧
    Moist.Plutus.Value.totalSize entries ≤ bound

/-! ## `Moist.Plutus.Value` pure lemmas -/

section ValueLemmas

open Moist.Plutus (ByteString)
open Moist.Plutus.Value

omit sv in
private theorem byteString_eq_of_beq {a b : ByteString} (h : (a == b) = true) : a = b := by
  cases a; cases b; congr 1
  rename_i x y
  change (x == y) = true at h
  exact eq_of_beq h

omit sv in
private theorem byteString_beq_refl (a : ByteString) : (a == a) = true := by
  cases a; rename_i x; change (x == x) = true; exact beq_self_eq_true x

omit sv in
private theorem foldl_add_init {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init f xs (init + f x), foldl_add_init f xs (f x)]
    omega

omit sv in
theorem negativeAmounts_nil : negativeAmounts [] = 0 := rfl

omit sv in
theorem negativeAmounts_cons (c : ByteString) (inner : List (ByteString × Int)) (rest : Entries) :
    negativeAmounts ((c, inner) :: rest) =
      (inner.filter (fun item => decide (item.2 < 0))).length + negativeAmounts rest := by
  unfold negativeAmounts
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_init _ rest _

omit sv in
theorem negativeAmounts_eq_zero_iff :
    ∀ (entries : Entries), negativeAmounts entries = 0 ↔
      ∀ e ∈ entries, ∀ p ∈ e.2, 0 ≤ p.2
  | [] => by simp [negativeAmounts_nil]
  | (c, inner) :: rest => by
    rw [negativeAmounts_cons, Nat.add_eq_zero_iff, List.length_eq_zero_iff,
      List.filter_eq_nil_iff, negativeAmounts_eq_zero_iff rest]
    constructor
    · rintro ⟨hhead, htail⟩ e he p hp
      rcases List.mem_cons.mp he with rfl | he'
      · have := hhead p hp; simp only [decide_eq_true_eq] at this; omega
      · exact htail e he' p hp
    · intro hall
      refine ⟨fun p hp => by
        simp only [decide_eq_true_eq]
        have := hall (c, inner) (.head _) p hp
        omega, fun e he p hp => hall e (.tail _ he) p hp⟩

omit sv in
private theorem mem_find?_mem {α : Type} {k : ByteString} {v : α} :
    ∀ {l : List (ByteString × α)}, find? k l = some v → (k, v) ∈ l
  | [], h => by cases h
  | (k₀, v₀) :: rest, h => by
    simp only [find?] at h
    split at h
    · cases h; rename_i heq
      have := byteString_eq_of_beq heq; subst this; exact .head _
    · exact .tail _ (mem_find?_mem h)

omit sv in
theorem insertCoin_nonNeg {c t : ByteString} {amt : Int} {entries entries' : Entries}
    (ha : 0 ≤ amt) (hnn : negativeAmounts entries = 0)
    (h : insertCoin c t amt entries = some entries') :
    negativeAmounts entries' = 0 := by
  rw [negativeAmounts_eq_zero_iff] at hnn ⊢
  unfold insertCoin at h
  split at h
  · cases h
    unfold deleteCoin
    cases hf : find? c entries with
    | none => simpa [hf] using hnn
    | some inner =>
      have hmem : (c, inner) ∈ entries := mem_find?_mem hf
      dsimp only
      split
      · intro e he p hp
        exact hnn e (mem_erase_mem he) p hp
      · intro e he p hp
        rcases mem_upsert_mem he with rfl | he'
        · exact hnn (c, inner) hmem p (mem_erase_mem hp)
        · exact hnn e he' p hp
  · split at h
    · cases h
    · cases h
      intro e he p hp
      rcases mem_upsert_mem he with rfl | he'
      · rcases mem_upsert_mem hp with rfl | hp'
        · exact ha
        · cases hf : find? c entries with
          | none => simp [hf] at hp'
          | some inner =>
            simp only [hf, Option.getD_some] at hp'
            exact hnn (c, inner) (mem_find?_mem hf) p hp'
      · exact hnn e he' p hp

omit sv in
theorem scaleValue_nonNeg {factor : Int} {entries entries' : Entries}
    (hf : 0 ≤ factor) (hnn : negativeAmounts entries = 0)
    (h : scaleValue factor entries = some entries') :
    negativeAmounts entries' = 0 := by
  unfold scaleValue at h
  split at h
  · cases h; rfl
  · rw [negativeAmounts_eq_zero_iff] at hnn ⊢
    have go_inner : ∀ (xs ys : List (ByteString × Int)),
        (∀ p ∈ xs, 0 ≤ p.2) →
        xs.mapM (fun (token, amount) =>
          if quantityOk (factor * amount) then some (token, factor * amount) else none) = some ys →
        ∀ q ∈ ys, 0 ≤ q.2 := by
      intro xs
      induction xs with
      | nil =>
        intro ys _ hm q hq
        simp only [List.mapM_nil, pure, Option.some.injEq] at hm
        subst hm; cases hq
      | cons hd tl ih =>
        intro ys hxs hm q hq
        obtain ⟨tok, amt⟩ := hd
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at hm
        split at hm
        · obtain ⟨_, h1, rest', h2, hys⟩ := hm
          cases h1; cases hys
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Int.mul_nonneg hf (hxs (tok, amt) (.head _))
          · exact ih rest' (fun p hp => hxs p (.tail _ hp)) h2 q hq'
        · simp at hm
    have go_outer : ∀ (xs ys : Entries),
        (∀ e ∈ xs, ∀ p ∈ e.2, 0 ≤ p.2) →
        xs.mapM (fun (currency, inner) => do
          let inner' ← inner.mapM fun (token, amount) =>
            if quantityOk (factor * amount) then some (token, factor * amount) else none
          some (currency, inner')) = some ys →
        ∀ e ∈ ys, ∀ p ∈ e.2, 0 ≤ p.2 := by
      intro xs
      induction xs with
      | nil =>
        intro ys _ hm e he
        simp only [List.mapM_nil, pure, Option.some.injEq] at hm
        subst hm; cases he
      | cons hd tl ih =>
        intro ys hxs hm e he p hp
        obtain ⟨cur, inner⟩ := hd
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at hm
        obtain ⟨⟨cur', inner'⟩, h1, rest', h2, hys⟩ := hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨inner'', hmInner, rfl, rfl⟩ := h1
        cases hys
        rcases List.mem_cons.mp he with rfl | he'
        · exact go_inner inner inner'' (fun q hq => hxs (cur, inner) (.head _) q hq) hmInner p hp
        · exact ih rest' (fun e' he'' => hxs e' (.tail _ he'')) h2 e he' p hp
    exact go_outer entries entries' hnn h

omit sv in
private theorem mergeWith_mem_spec {α : Type} (combine : α → α → Option (Option α))
    (P : ByteString × α → Prop)
    (hcomb : ∀ k x y z, P (k, x) → P (k, y) → combine x y = some (some z) → P (k, z)) :
    ∀ (n : Nat) (xs ys zs : List (ByteString × α)),
      xs.length + ys.length ≤ n →
      (∀ p ∈ xs, P p) → (∀ p ∈ ys, P p) →
      mergeWith combine xs ys = some zs →
      ∀ p ∈ zs, P p := by
  intro n
  induction n with
  | zero =>
    intro xs ys zs hlen hxs hys hm p hp
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy
    simp only [mergeWith, Option.some.injEq] at hm; subst hm; cases hp
  | succ n ih =>
    intro xs ys zs hlen hxs hys hm p hp
    cases xs with
    | nil =>
      simp only [mergeWith, Option.some.injEq] at hm; subst hm; exact hys p hp
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [mergeWith, Option.some.injEq] at hm; subst hm; exact hxs p hp
      | cons y ys' =>
        obtain ⟨kx, vx⟩ := x
        obtain ⟨ky, vy⟩ := y
        rw [mergeWith] at hm
        by_cases heq : (kx == ky) = true
        · have hkxy : kx = ky := byteString_eq_of_beq heq
          subst hkxy
          simp only [heq, ↓reduceIte, bind, Option.bind_eq_some_iff] at hm
          obtain ⟨merged, hcm, rest, hrm, hmres⟩ := hm
          have ih' := ih xs' ys' rest (by simp at hlen; omega)
            (fun q hq => hxs q (.tail _ hq)) (fun q hq => hys q (.tail _ hq)) hrm
          cases merged with
          | none =>
            simp only [Option.some.injEq] at hmres; subst hmres
            exact ih' p hp
          | some vz =>
            simp only [Option.some.injEq] at hmres; subst hmres
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hcomb kx vx vy vz (hxs (kx, vx) (.head _)) (hys (kx, vy) (.head _)) hcm
            · exact ih' p hp'
        · have heqf : (kx == ky) = false := by simpa using heq
          by_cases hlt : keyLt kx ky = true
          · simp only [heqf, Bool.false_eq_true, ↓reduceIte, hlt, bind,
              Option.bind_eq_some_iff] at hm
            obtain ⟨rest, hrm, hmres⟩ := hm
            simp only [Option.some.injEq] at hmres; subst hmres
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hxs (kx, vx) (.head _)
            · exact ih xs' ((ky, vy) :: ys') rest (by simp only [List.length_cons] at hlen ⊢; omega)
                (fun q hq => hxs q (.tail _ hq)) hys hrm p hp'
          · have hltf : keyLt kx ky = false := by simpa using hlt
            simp only [heqf, Bool.false_eq_true, ↓reduceIte, hltf, bind,
              Option.bind_eq_some_iff] at hm
            obtain ⟨rest, hrm, hmres⟩ := hm
            simp only [Option.some.injEq] at hmres; subst hmres
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hys (ky, vy) (.head _)
            · exact ih ((kx, vx) :: xs') ys' rest (by simp only [List.length_cons] at hlen ⊢; omega)
                hxs (fun q hq => hys q (.tail _ hq)) hrm p hp'

omit sv in
theorem unionValue_nonNeg {a b entries' : Entries}
    (hnna : negativeAmounts a = 0) (hnnb : negativeAmounts b = 0)
    (h : unionValue a b = some entries') :
    negativeAmounts entries' = 0 := by
  rw [negativeAmounts_eq_zero_iff] at hnna hnnb ⊢
  unfold unionValue at h
  split at h
  · cases h; exact hnnb
  · split at h
    · cases h; exact hnna
    · exact mergeWith_mem_spec _ (fun e => ∀ p ∈ e.2, 0 ≤ p.2)
        (fun _ innerA innerB innerRes hA hB hm => by
          simp only [bind, Option.bind_eq_some_iff] at hm
          obtain ⟨innerRes', hmRes, hif⟩ := hm
          split at hif
          · cases hif
          · cases hif
            exact mergeWith_mem_spec _ (fun p => 0 ≤ p.2)
              (fun _ x y z hx hy hcm => by
                split at hcm
                · cases hcm
                · split at hcm
                  · cases hcm
                  · cases hcm; exact Int.add_nonneg hx hy)
              (innerA.length + innerB.length) innerA innerB innerRes (Nat.le_refl _) hA hB hmRes)
        (a.length + b.length) a b entries' (Nat.le_refl _) hnna hnnb h

omit sv in
theorem totalSize_nil : totalSize [] = 0 := rfl

omit sv in
theorem totalSize_cons (c : ByteString) (inner : List (ByteString × Int)) (rest : Entries) :
    totalSize ((c, inner) :: rest) = inner.length + totalSize rest := by
  unfold totalSize
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_init (fun e : ByteString × List (ByteString × Int) => e.2.length) rest inner.length

omit sv in
theorem totalSize_pos_of_wellFormed_nonempty {entries : Entries}
    (hwf : WellFormedEntries entries) (hne : !entries.isEmpty = true) :
    0 < totalSize entries := by
  cases entries with
  | nil => cases hne
  | cons hd tl =>
    obtain ⟨c, inner⟩ := hd
    obtain ⟨_, hall⟩ := wellFormedEntries_parts hwf
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hine : (!inner.isEmpty) = true := hall.1.1.2
    have hpos : 0 < inner.length := by
      cases inner with | nil => cases hine | cons _ _ => simp
    rw [totalSize_cons]
    omega

omit sv in
private theorem totalSize_erase_le (k : ByteString) :
    ∀ (l : Entries), totalSize (erase k l) ≤ totalSize l
  | [] => Nat.le_refl 0
  | (k₀, inner) :: rest => by
    simp only [erase]
    split
    · rw [totalSize_cons]; omega
    · simp only [totalSize_cons]
      exact Nat.add_le_add_left (totalSize_erase_le k rest) _

omit sv in
private theorem length_upsert_le {α : Type} (k : ByteString) (v : α) :
    ∀ (l : List (ByteString × α)), (upsert k v l).length ≤ l.length + 1
  | [] => by simp [upsert]
  | (k₀, v₀) :: rest => by
    simp only [upsert]
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]
        have := length_upsert_le k v rest
        omega

omit sv in
private theorem totalSize_upsert_le (k : ByteString) (v : List (ByteString × Int)) :
    ∀ (l : Entries), ascending l = true →
      totalSize (upsert k v l) + (match find? k l with | some old => old.length | none => 0) ≤
        totalSize l + v.length
  | [], _ => by simp [upsert, find?, totalSize_cons, totalSize_nil]
  | (k₀, v₀) :: rest, hasc => by
    simp only [upsert, find?]
    by_cases heq : (k₀ == k) = true
    · simp only [heq, ↓reduceIte, totalSize_cons]
      omega
    · have hnef : (k₀ == k) = false := by simpa using heq
      simp only [hnef, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hlt
        have hnone : find? k rest = none :=
          find?_not_mem fun p hp => (keyLt_ne (keyLt_trans hlt (ascending_head_lt hasc p hp))).2
        rw [hnone]
        simp only [totalSize_cons]
        omega
      · have ih := totalSize_upsert_le k v rest (ascending_tail hasc)
        cases hfk : find? k rest with
        | none =>
          rw [hfk] at ih
          simp only [totalSize_cons] at ih ⊢
          omega
        | some old =>
          rw [hfk] at ih
          simp only [totalSize_cons] at ih ⊢
          omega

omit sv in
private theorem length_erase_le {α : Type} (k : ByteString) :
    ∀ (l : List (ByteString × α)), (erase k l).length ≤ l.length
  | [] => Nat.le_refl 0
  | (k₀, _) :: rest => by
    simp only [erase]; split
    · exact Nat.le_succ _
    · exact Nat.succ_le_succ (length_erase_le k rest)

omit sv in
theorem insertCoin_totalSize_le {c t : ByteString} {amt : Int} {entries entries' : Entries}
    (hwf : WellFormedEntries entries) (h : insertCoin c t amt entries = some entries') :
    totalSize entries' ≤ totalSize entries + 1 := by
  obtain ⟨hasc, _⟩ := wellFormedEntries_parts hwf
  unfold insertCoin at h
  split at h
  · cases h
    unfold deleteCoin
    cases hf : find? c entries with
    | none => simp
    | some inner =>
      dsimp only
      split
      · have := totalSize_erase_le c entries; omega
      · have hup := totalSize_upsert_le c (erase t inner) entries hasc
        rw [hf] at hup
        dsimp only at hup
        have her := length_erase_le t inner
        omega
  · split at h
    · cases h
    · cases h
      have hup := totalSize_upsert_le c (upsert t amt ((find? c entries).getD [])) entries hasc
      cases hf : find? c entries with
      | none =>
        rw [hf] at hup
        simp only [Option.getD_none, upsert, List.length_singleton, Nat.add_zero] at hup
        exact hup
      | some inner =>
        rw [hf] at hup
        simp only [Option.getD_some] at hup ⊢
        have hlu := length_upsert_le t amt inner
        omega

omit sv in
theorem scaleValue_totalSize_le {factor : Int} {entries entries' : Entries}
    (h : scaleValue factor entries = some entries') :
    totalSize entries' ≤ totalSize entries := by
  unfold scaleValue at h
  split at h
  · cases h; simp [totalSize_nil]
  · have map_inner : ∀ (xs ys : List (ByteString × Int)),
        xs.mapM (fun (token, amount) =>
          if quantityOk (factor * amount) then some (token, factor * amount) else none) = some ys →
        ys.length = xs.length := by
      intro xs
      induction xs with
      | nil =>
        intro ys hm
        simp only [List.mapM_nil, pure, Option.some.injEq] at hm
        subst hm; rfl
      | cons hd tl ih =>
        intro ys hm
        obtain ⟨tok, amt⟩ := hd
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at hm
        split at hm
        · obtain ⟨_, h1, rest', h2, hys⟩ := hm
          cases h1; cases hys
          simp [ih rest' h2]
        · simp at hm
    have map_outer : ∀ (xs ys : Entries),
        xs.mapM (fun (currency, inner) => do
          let inner' ← inner.mapM fun (token, amount) =>
            if quantityOk (factor * amount) then some (token, factor * amount) else none
          some (currency, inner')) = some ys →
        totalSize ys ≤ totalSize xs := by
      intro xs
      induction xs with
      | nil =>
        intro ys hm
        simp only [List.mapM_nil, pure, Option.some.injEq] at hm
        subst hm; exact Nat.le_refl 0
      | cons hd tl ih =>
        intro ys hm
        obtain ⟨cur, inner⟩ := hd
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at hm
        obtain ⟨⟨cur', inner'⟩, h1, rest', h2, hys⟩ := hm
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨inner'', hmInner, rfl, rfl⟩ := h1
        cases hys
        have hlen := map_inner inner inner'' hmInner
        have htl := ih rest' h2
        simp only [totalSize_cons]
        omega
    exact map_outer entries entries' h

omit sv in
private theorem mergeWith_measure_le {α : Type} (m : α → Nat)
    (combine : α → α → Option (Option α))
    (hcomb : ∀ x y z, combine x y = some (some z) → m z ≤ m x + m y)
    (foldSum : List (ByteString × α) → Nat)
    (hfold_nil : foldSum [] = 0)
    (hfold_cons : ∀ k v rest, foldSum ((k, v) :: rest) = m v + foldSum rest) :
    ∀ (n : Nat) (xs ys zs : List (ByteString × α)),
      xs.length + ys.length ≤ n →
      mergeWith combine xs ys = some zs →
      foldSum zs ≤ foldSum xs + foldSum ys := by
  intro n
  induction n with
  | zero =>
    intro xs ys zs hlen hm
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy
    simp only [mergeWith, Option.some.injEq] at hm; subst hm
    simp [hfold_nil]
  | succ n ih =>
    intro xs ys zs hlen hm
    cases xs with
    | nil =>
      simp only [mergeWith, Option.some.injEq] at hm; subst hm
      simp [hfold_nil]
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [mergeWith, Option.some.injEq] at hm; subst hm
        simp [hfold_nil]
      | cons y ys' =>
        obtain ⟨kx, vx⟩ := x
        obtain ⟨ky, vy⟩ := y
        rw [mergeWith] at hm
        by_cases heq : (kx == ky) = true
        · simp only [heq, ↓reduceIte, bind, Option.bind_eq_some_iff] at hm
          obtain ⟨merged, hcm, rest, hrm, hmres⟩ := hm
          have ih' := ih xs' ys' rest (by simp at hlen; omega) hrm
          cases merged with
          | none =>
            simp only [Option.some.injEq] at hmres; subst hmres
            rw [hfold_cons, hfold_cons]; omega
          | some vz =>
            simp only [Option.some.injEq] at hmres; subst hmres
            have hcz := hcomb vx vy vz hcm
            rw [hfold_cons, hfold_cons, hfold_cons]; omega
        · have heqf : (kx == ky) = false := by simpa using heq
          by_cases hlt : keyLt kx ky = true
          · simp only [heqf, Bool.false_eq_true, ↓reduceIte, hlt, bind, Option.bind_eq_some_iff] at hm
            obtain ⟨rest, hrm, hmres⟩ := hm
            simp only [Option.some.injEq] at hmres; subst hmres
            have ih' := ih xs' ((ky, vy) :: ys') rest (by simp only [List.length_cons] at hlen ⊢; omega) hrm
            rw [hfold_cons] at ih'
            rw [hfold_cons, hfold_cons, hfold_cons]
            omega
          · have hltf : keyLt kx ky = false := by simpa using hlt
            simp only [heqf, Bool.false_eq_true, ↓reduceIte, hltf, bind, Option.bind_eq_some_iff] at hm
            obtain ⟨rest, hrm, hmres⟩ := hm
            simp only [Option.some.injEq] at hmres; subst hmres
            have ih' := ih ((kx, vx) :: xs') ys' rest (by simp only [List.length_cons] at hlen ⊢; omega) hrm
            rw [hfold_cons] at ih'
            rw [hfold_cons, hfold_cons, hfold_cons]
            omega

omit sv in
theorem unionValue_totalSize_le {a b entries' : Entries}
    (h : unionValue a b = some entries') :
    totalSize entries' ≤ totalSize a + totalSize b := by
  unfold unionValue at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · refine mergeWith_measure_le List.length _ ?_ totalSize totalSize_nil totalSize_cons
        (a.length + b.length) a b entries' (Nat.le_refl _) h
      intro innerA innerB innerRes hm
      simp only [bind, Option.bind_eq_some_iff] at hm
      obtain ⟨innerRes', hmRes, hif⟩ := hm
      split at hif
      · cases hif
      · cases hif
        refine mergeWith_measure_le (fun _ => 1) _ (fun x y z hcm => ?_)
          List.length rfl (fun _ _ rest => by simp; omega)
          (innerA.length + innerB.length) innerA innerB innerRes (Nat.le_refl _) hmRes
        dsimp only; omega

omit sv in
theorem scaleValue_empty (k : Int) : scaleValue k [] = some [] := by
  unfold scaleValue; split <;> rfl

omit sv in
theorem valueContains_empty_right {entries : Entries} (hnn : negativeAmounts entries = 0) :
    valueContains entries [] = some true := by
  unfold valueContains
  simp [hnn, negativeAmounts_nil, totalSize_nil, submap]

omit sv in
theorem valueContains_empty_left {entries : Entries} (hwf : WellFormedEntries entries)
    (hne : !entries.isEmpty = true) (hnn : negativeAmounts entries = 0) :
    valueContains [] entries = some false := by
  have hpos := totalSize_pos_of_wellFormed_nonempty hwf hne
  unfold valueContains
  simp [negativeAmounts_nil, hnn, totalSize_nil, hpos]

omit sv in
theorem lookupCoin_insertCoin_nonzero {c t : ByteString} {a : Int} {entries : Entries}
    (hc : keyOk c = true) (ht : keyOk t = true) (ha : a ≠ 0) (hq : quantityOk a = true) :
    ∃ entries', insertCoin c t a entries = some entries' ∧ lookupCoin c t entries' = a := by
  have hanz : (a == 0) = false := beq_false_of_ne ha
  refine ⟨upsert c (upsert t a ((find? c entries).getD [])) entries, ?_, ?_⟩
  · simp [insertCoin, hanz, hc, ht, hq]
  · simp [lookupCoin, find?_upsert_self]

omit sv in
private theorem erase_of_find?_none {α : Type} {k : ByteString} :
    ∀ {l : List (ByteString × α)}, find? k l = none → erase k l = l
  | [], _ => rfl
  | (k₀, v₀) :: rest, hf => by
    simp only [find?] at hf
    split at hf
    · cases hf
    · rename_i hne
      have hnef : (k₀ == k) = false := by simpa using hne
      simp only [erase, hnef, Bool.false_eq_true, ↓reduceIte, erase_of_find?_none hf]

omit sv in
private theorem erase_upsert_of_ascending {α : Type} (k : ByteString) (v : α) :
    ∀ {l : List (ByteString × α)}, ascending l = true → erase k (upsert k v l) = erase k l
  | [], _ => by simp [upsert, erase, byteString_beq_refl]
  | (k₀, v₀) :: rest, hasc => by
    simp only [upsert]
    split
    · rename_i heq
      simp only [erase, byteString_beq_refl, heq, ↓reduceIte]
    · rename_i hne
      have hnef : (k₀ == k) = false := by simpa using hne
      split
      · rename_i hlt
        simp only [erase, byteString_beq_refl, ↓reduceIte, hnef, Bool.false_eq_true]
        congr 1
        symm
        exact erase_of_find?_none (find?_not_mem fun p hp =>
          (keyLt_ne (keyLt_trans hlt (ascending_head_lt hasc p hp))).2)
      · simp only [erase, hnef, Bool.false_eq_true, ↓reduceIte,
          erase_upsert_of_ascending k v (ascending_tail hasc)]

omit sv in
private theorem upsert_upsert_of_ascending {α : Type} (k : ByteString) (v1 v2 : α) :
    ∀ {l : List (ByteString × α)}, ascending l = true →
      upsert k v1 (upsert k v2 l) = upsert k v1 l
  | [], _ => by simp [upsert, byteString_beq_refl]
  | (k₀, v₀) :: rest, hasc => by
    simp only [upsert]
    split
    · simp only [upsert, byteString_beq_refl, ↓reduceIte]
    · rename_i hne
      have hnef : (k₀ == k) = false := by simpa using hne
      split
      · simp only [upsert, byteString_beq_refl, ↓reduceIte]
      · rename_i hnlt
        have hnltf : keyLt k k₀ = false := by simpa using hnlt
        simp only [upsert, hnef, hnltf, Bool.false_eq_true, ↓reduceIte,
          upsert_upsert_of_ascending k v1 v2 (ascending_tail hasc)]

omit sv in
private theorem upsert_erase_of_ascending {α : Type} (k : ByteString) (v : α) :
    ∀ {l : List (ByteString × α)}, ascending l = true →
      upsert k v (erase k l) = upsert k v l
  | [], _ => rfl
  | (k₀, v₀) :: rest, hasc => by
    simp only [erase]
    split
    · rename_i heq
      have hk : k₀ = k := byteString_eq_of_beq heq
      subst hk
      simp only [upsert, byteString_beq_refl, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons p ps =>
        obtain ⟨kp, vp⟩ := p
        have hlt := ascending_head_lt hasc (kp, vp) (.head _)
        have hne := (keyLt_ne hlt).2
        simp only [upsert, hne, hlt, Bool.false_eq_true, ↓reduceIte]
    · rename_i hne
      have hnef : (k₀ == k) = false := by simpa using hne
      simp only [upsert, hnef, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hlt
        congr 1; congr 1
        exact erase_of_find?_none (find?_not_mem fun p hp =>
          (keyLt_ne (keyLt_trans hlt (ascending_head_lt hasc p hp))).2)
      · rw [upsert_erase_of_ascending k v (ascending_tail hasc)]

omit sv in
private theorem erase_erase {α : Type} (k : ByteString) :
    ∀ {l : List (ByteString × α)}, ascending l = true → erase k (erase k l) = erase k l
  | [], _ => rfl
  | (k₀, v₀) :: rest, hasc => by
    simp only [erase]
    split
    · rename_i heq
      have hk : k₀ = k := byteString_eq_of_beq heq
      subst hk
      exact erase_of_find?_none (find?_not_mem fun p hp =>
        (keyLt_ne (ascending_head_lt hasc p hp)).2)
    · rename_i hne
      have hnef : (k₀ == k) = false := by simpa using hne
      simp only [erase, hnef, Bool.false_eq_true, ↓reduceIte,
        erase_erase k (ascending_tail hasc)]

omit sv in
private theorem upsert_find?_self {α : Type} {k : ByteString} {v : α} :
    ∀ {l : List (ByteString × α)}, ascending l = true → find? k l = some v → upsert k v l = l
  | [], _, hf => by cases hf
  | (k₀, v₀) :: rest, hasc, hf => by
    simp only [find?] at hf
    split at hf
    · rename_i heq
      cases hf
      have hk : k₀ = k := byteString_eq_of_beq heq
      subst hk
      simp [upsert, byteString_beq_refl]
    · rename_i hne
      have hnef : (k₀ == k) = false := by simpa using hne
      have hmem := mem_find?_mem hf
      have hlt : keyLt k₀ k = true := ascending_head_lt hasc (k, v) hmem
      have hnlt : keyLt k k₀ = false := by
        cases h : keyLt k k₀
        · rfl
        · exact absurd (keyLt_trans hlt h) (by rw [keyLt_irrefl]; decide)
      simp only [upsert, hnef, hnlt, Bool.false_eq_true, ↓reduceIte,
        upsert_find?_self (ascending_tail hasc) hf]

omit sv in
theorem insertCoin_insertCoin_overwrite {c t : ByteString} (a1 : Int) {a2 : Int}
    {entries : Entries} (hwf : WellFormedEntries entries)
    (h2 : a2 = 0 ∨ (keyOk c = true ∧ keyOk t = true ∧ quantityOk a2 = true)) :
    ∃ entries2, insertCoin c t a2 entries = some entries2 ∧
      insertCoin c t a1 entries2 = insertCoin c t a1 entries := by
  obtain ⟨hasc, hall⟩ := wellFormedEntries_parts hwf
  have hinnerAsc : ∀ inner, find? c entries = some inner → ascending inner = true := by
    intro inner hf
    have hpred := (List.all_eq_true.mp hall) (c, inner) (mem_find?_mem hf)
    simp only [Bool.and_eq_true, innerOk] at hpred
    exact hpred.2.1
  by_cases ha2z : a2 = 0
  · subst ha2z
    refine ⟨deleteCoin c t entries, by simp [insertCoin], ?_⟩
    unfold deleteCoin
    cases hfc : find? c entries with
    | none => simp
    | some inner =>
      have hiAsc := hinnerAsc inner hfc
      dsimp only
      by_cases hemp : (erase t inner).isEmpty = true
      · simp only [hemp, ↓reduceIte]
        unfold insertCoin
        split
        · unfold deleteCoin
          rw [find?_erase_of_ascending hasc, hfc]
          simp only [hemp, ↓reduceIte]
        · split
          · rfl
          · rw [find?_erase_of_ascending hasc, hfc]
            simp only [Option.getD_none, Option.getD_some]
            have her : erase t inner = [] := List.isEmpty_iff.mp hemp
            have hup := upsert_erase_of_ascending t a1 hiAsc
            rw [her] at hup
            rw [← hup, upsert_erase_of_ascending c _ hasc]
      · have hempf : (erase t inner).isEmpty = false := by simpa using hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte]
        unfold insertCoin
        split
        · unfold deleteCoin
          rw [find?_upsert_self, hfc]
          simp only [erase_erase t hiAsc, hempf, Bool.false_eq_true, ↓reduceIte,
            upsert_upsert_of_ascending c _ _ hasc]
        · split
          · rfl
          · rw [find?_upsert_self, hfc]
            simp only [Option.getD_some]
            rw [upsert_erase_of_ascending t a1 hiAsc, upsert_upsert_of_ascending c _ _ hasc]
  · have h2ok : keyOk c = true ∧ keyOk t = true ∧ quantityOk a2 = true := by
      rcases h2 with rfl | hok
      · exact absurd rfl ha2z
      · exact hok
    have ha2nz : (a2 == 0) = false := beq_false_of_ne ha2z
    let inner := (find? c entries).getD []
    have hiAsc : ascending inner = true := by
      cases hfc : find? c entries with
      | none => simp [inner, hfc, ascending]
      | some l => simpa [inner, hfc] using hinnerAsc l hfc
    refine ⟨upsert c (upsert t a2 inner) entries,
      by simp [insertCoin, ha2nz, h2ok.1, h2ok.2.1, h2ok.2.2, inner], ?_⟩
    unfold insertCoin
    split
    · unfold deleteCoin
      rw [find?_upsert_self]
      dsimp only
      rw [erase_upsert_of_ascending t a2 hiAsc]
      cases hfc : find? c entries with
      | none =>
        have hinnerNil : inner = [] := by simp [inner, hfc]
        have hemp : (erase t inner).isEmpty = true := by simp [hinnerNil, erase]
        simp only [hemp, ↓reduceIte]
        rw [erase_upsert_of_ascending c _ hasc, erase_of_find?_none hfc]
      | some l =>
        have hinnerEq : inner = l := by simp [inner, hfc]
        rw [hinnerEq]
        by_cases hemp : (erase t l).isEmpty = true
        · simp only [hemp, ↓reduceIte]
          rw [erase_upsert_of_ascending c _ hasc]
        · have hempf : (erase t l).isEmpty = false := by simpa using hemp
          simp only [hempf, Bool.false_eq_true, ↓reduceIte]
          rw [upsert_upsert_of_ascending c _ _ hasc]
    · split
      · rfl
      · rw [find?_upsert_self]
        simp only [Option.getD_some]
        rw [upsert_upsert_of_ascending t a1 a2 hiAsc, upsert_upsert_of_ascending c _ _ hasc]

omit sv in
theorem unValueData_valueData {entries : Entries}
    (hwf : WellFormedEntries entries) (hsz : totalSize entries ≤ valueDataMaxSize) :
    ∃ d, valueData entries = some d ∧ unValueData d = some entries := by
  obtain ⟨_, hall⟩ := wellFormedEntries_parts hwf
  have unTokens_map : ∀ (inner : List (ByteString × Int)),
      inner.all (fun (token, amount) => keyOk token && quantityOk amount && amount != 0) = true →
      unTokens (inner.map fun (token, amount) => (.B token, .I amount)) = some inner := by
    intro inner hok
    induction inner with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨tok, amt⟩ := hd
      simp only [List.all_cons, Bool.and_eq_true] at hok
      simp only [List.map_cons, unTokens, hok.1.1.1, hok.1.1.2, Bool.and_self, ↓reduceIte,
        bind, ih hok.2, Option.bind_some, pure]
  have unCurrencies_map : ∀ (xs : Entries),
      xs.all (fun (c, inner) => keyOk c && !inner.isEmpty && innerOk inner) = true →
      unCurrencies (xs.map fun (currency, inner) =>
        (.B currency, .Map (inner.map fun (token, amount) => (.B token, .I amount)))) = some xs := by
    intro xs hok
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨cur, inner⟩ := hd
      simp only [List.all_cons, Bool.and_eq_true, innerOk] at hok
      simp only [List.map_cons, unCurrencies, hok.1.1.1, ↓reduceIte, bind,
        unTokens_map inner hok.1.2.2, ih hok.2, Option.bind_some, pure]
  refine ⟨.Map (entries.map fun (currency, inner) =>
      (.B currency, .Map (inner.map fun (token, amount) => (.B token, .I amount)))),
    by simp [valueData, hsz], ?_⟩
  simp only [unValueData, bind, unCurrencies_map entries hall, Option.bind_some]
  exact hwf

end ValueLemmas

/-! ## Builtin evaluation lemmas -/

theorem eval_scaleValue_empty (k : Int) :
    evalBuiltin .ScaleValue [.VCon (.Value []), .VCon (.Integer k)] =
      some (.VCon (.Value [])) := by
  rw [show [CekValue.VCon (.Value []), .VCon (.Integer k)] =
      [Const.Value [], .Integer k].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [scaleValue_empty]; rfl

theorem eval_valueContains_empty_right {entries : Moist.Plutus.Value.Entries}
    (hnn : Moist.Plutus.Value.negativeAmounts entries = 0) :
    evalBuiltin .ValueContains [.VCon (.Value []), .VCon (.Value entries)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Value []), .VCon (.Value entries)] =
      [Const.Value [], .Value entries].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [valueContains_empty_right hnn]; rfl

theorem eval_valueContains_empty_left {entries : Moist.Plutus.Value.Entries}
    (hwf : WellFormedEntries entries) (hne : !entries.isEmpty = true)
    (hnn : Moist.Plutus.Value.negativeAmounts entries = 0) :
    evalBuiltin .ValueContains [.VCon (.Value entries), .VCon (.Value [])] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Value entries), .VCon (.Value [])] =
      [Const.Value entries, .Value []].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [valueContains_empty_left hwf hne hnn]; rfl

theorem eval_lookupCoin_insertCoin_nonzero (c t : Moist.Plutus.ByteString) (a : Int)
    (entries : Moist.Plutus.Value.Entries)
    (hc : Moist.Plutus.Value.keyOk c = true) (ht : Moist.Plutus.Value.keyOk t = true)
    (ha : a ≠ 0) (hq : Moist.Plutus.Value.quantityOk a = true) :
    ∃ entries',
      evalBuiltin .InsertCoin
        [.VCon (.Value entries), .VCon (.Integer a), .VCon (.ByteString t), .VCon (.ByteString c)] =
          some (.VCon (.Value entries')) ∧
      evalBuiltin .LookupCoin
        [.VCon (.Value entries'), .VCon (.ByteString t), .VCon (.ByteString c)] =
          some (.VCon (.Integer a)) := by
  obtain ⟨entries', hins, hlook⟩ := lookupCoin_insertCoin_nonzero hc ht ha hq (entries := entries)
  refine ⟨entries', ?_, ?_⟩
  · rw [show [CekValue.VCon (.Value entries), .VCon (.Integer a),
          .VCon (.ByteString t), .VCon (.ByteString c)] =
        [Const.Value entries, .Integer a, .ByteString t, .ByteString c].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [hins]; rfl
  · rw [show [CekValue.VCon (.Value entries'), .VCon (.ByteString t), .VCon (.ByteString c)] =
        [Const.Value entries', .ByteString t, .ByteString c].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [hlook]

theorem eval_insertCoin_insertCoin_overwrite (c t : Moist.Plutus.ByteString) (a1 a2 : Int)
    {entries : Moist.Plutus.Value.Entries} (hwf : WellFormedEntries entries)
    (h2 : a2 = 0 ∨ (Moist.Plutus.Value.keyOk c = true ∧ Moist.Plutus.Value.keyOk t = true ∧
      Moist.Plutus.Value.quantityOk a2 = true)) :
    ∃ entries2,
      evalBuiltin .InsertCoin
        [.VCon (.Value entries), .VCon (.Integer a2), .VCon (.ByteString t), .VCon (.ByteString c)] =
          some (.VCon (.Value entries2)) ∧
      evalBuiltin .InsertCoin
        [.VCon (.Value entries2), .VCon (.Integer a1), .VCon (.ByteString t), .VCon (.ByteString c)] =
      evalBuiltin .InsertCoin
        [.VCon (.Value entries), .VCon (.Integer a1), .VCon (.ByteString t), .VCon (.ByteString c)] := by
  obtain ⟨entries2, h2eq, h1eq⟩ := insertCoin_insertCoin_overwrite a1 hwf h2
  refine ⟨entries2, ?_, ?_⟩
  · rw [show [CekValue.VCon (.Value entries), .VCon (.Integer a2),
          .VCon (.ByteString t), .VCon (.ByteString c)] =
        [Const.Value entries, .Integer a2, .ByteString t, .ByteString c].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [h2eq]; rfl
  · rw [show [CekValue.VCon (.Value entries2), .VCon (.Integer a1),
          .VCon (.ByteString t), .VCon (.ByteString c)] =
        [Const.Value entries2, .Integer a1, .ByteString t, .ByteString c].map CekValue.VCon from rfl,
      show [CekValue.VCon (.Value entries), .VCon (.Integer a1),
          .VCon (.ByteString t), .VCon (.ByteString c)] =
        [Const.Value entries, .Integer a1, .ByteString t, .ByteString c].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [h1eq]

theorem eval_unValueData_valueData {entries : Moist.Plutus.Value.Entries}
    (hwf : WellFormedEntries entries)
    (hsz : Moist.Plutus.Value.totalSize entries ≤ Moist.Plutus.Value.valueDataMaxSize) :
    ∃ d,
      evalBuiltin .ValueData [.VCon (.Value entries)] = some (.VCon (.Data d)) ∧
      evalBuiltin .UnValueData [.VCon (.Data d)] = some (.VCon (.Value entries)) := by
  obtain ⟨d, hvd, huv⟩ := unValueData_valueData hwf hsz
  refine ⟨d, ?_, ?_⟩
  · rw [show [CekValue.VCon (.Value entries)] = [Const.Value entries].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [hvd]; rfl
  · rw [show [CekValue.VCon (.Data d)] = [Const.Data d].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [huv]; rfl

/-! ## Soundness of `knownNonNegValue`, `knownShortKey`, `maxValueSize` -/

variable {P : List VarId → CekEnv → Expr → CekValue → Prop}

theorem knownNonNegValue_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownNonNegValue n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → NonNegValue v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownNonNegValue] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [knownNonNegValue] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' hfr' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [knownNonNegValue] at h
      exact ⟨_, rfl, build?_eq_some_of_isSome h.1, h.2⟩
    | Case s alts =>
      simp only [knownNonNegValue, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result NonNegValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      obtain ⟨entries, rfl, hwf, hnn⟩ := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
      exact ⟨_, rfl, ⟨entries, rfl, hwf, hnn⟩⟩
    | App f a =>
      simp only [knownNonNegValue] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        cases b <;> simp at h
        · -- InsertCoin
          obtain ⟨⟨hhead, hfinal⟩, hmatch⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          cases hres : resolveHead n Γ f with
          | App g amt =>
            rw [hres] at hp hmatch
            cases amt with
            | Lit litAmt =>
              obtain ⟨cAmt, tyAmt⟩ := litAmt
              cases cAmt with
              | Integer aVal =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                obtain ⟨⟨haPos, hq⟩, hann⟩ := hmatch
                obtain ⟨k, ta₀, wa₀, prevArgs, _, hta₀, hwa₀, _, _, _, rfl, hlen⟩ :=
                  resolveHead_app_arg hP hres hp hfacts hd hfresh.1 htf hwf
                rw [lowerTotalExpr_lit] at hta₀; cases hta₀
                obtain rfl := halts_constant hwa₀
                have heval := eval_of_apply_final rest
                obtain ⟨entries, rfl, hwfE, hnnE⟩ := ih Γ a hann hfacts hd hfresh.2 hta hwa
                rw [show valueArity (expectedArgs .InsertCoin) = 4 from rfl] at hlen
                rcases prevArgs with _ | ⟨wt, _ | ⟨wc, _ | _⟩⟩ <;> simp at hlen
                cases wt with
                | VCon ct =>
                  cases wc with
                  | VCon cc =>
                    rw [show [CekValue.VCon (.Value entries), .VCon (.Integer aVal), .VCon ct, .VCon cc] =
                        [Const.Value entries, .Integer aVal, ct, cc].map CekValue.VCon from rfl,
                      evalBuiltin_consts _ _ rfl] at heval
                    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp heval
                    cases ct <;> (try cases hc)
                    cases cc <;> (try cases hc)
                    obtain ⟨entries', hins, rfl⟩ := Option.map_eq_some_iff.mp hc
                    exact ⟨entries', rfl, insertCoin_wellFormed hwfE hins,
                      insertCoin_nonNeg haPos hnnE hins⟩
                  | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                    simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
                | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                  simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
              | _ => simp at hmatch
            | _ => simp at hmatch
          | _ => rw [hres] at hmatch; simp at hmatch
        · -- ScaleValue
          obtain ⟨⟨hhead, hfinal⟩, hmatch⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          cases hres : resolveHead n Γ f with
          | App g kExpr =>
            rw [hres] at hp hmatch
            cases kExpr with
            | Lit litK =>
              obtain ⟨cK, tyK⟩ := litK
              cases cK with
              | Integer kVal =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                obtain ⟨hkPos, hann⟩ := hmatch
                obtain ⟨k, ta₀, wa₀, prevArgs, _, hta₀, hwa₀, _, _, _, rfl, hlen⟩ :=
                  resolveHead_app_arg hP hres hp hfacts hd hfresh.1 htf hwf
                rw [lowerTotalExpr_lit] at hta₀; cases hta₀
                obtain rfl := halts_constant hwa₀
                rw [show valueArity (expectedArgs .ScaleValue) = 2 from rfl] at hlen
                cases prevArgs with
                | cons _ _ => simp at hlen
                | nil =>
                  have heval := eval_of_apply_final rest
                  obtain ⟨entries, rfl, hwfE, hnnE⟩ := ih Γ a hann hfacts hd hfresh.2 hta hwa
                  rw [show [CekValue.VCon (.Value entries), .VCon (.Integer kVal)] =
                      [Const.Value entries, .Integer kVal].map CekValue.VCon from rfl,
                    evalBuiltin_consts _ _ rfl] at heval
                  dsimp [evalBuiltinConst] at heval
                  cases hsc : Moist.Plutus.Value.scaleValue kVal entries with
                  | none => simp [hsc] at heval
                  | some entries' =>
                    simp [hsc] at heval; cases heval
                    exact ⟨entries', rfl, scaleValue_wellFormed hwfE hsc,
                      scaleValue_nonNeg hkPos hnnE hsc⟩
              | _ => simp at hmatch
            | _ => simp at hmatch
          | _ => rw [hres] at hmatch; simp at hmatch
        · -- UnionValue
          obtain ⟨⟨hhead, hfinal⟩, hmatch⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          cases hres : resolveHead n Γ f with
          | App g first =>
            rw [hres] at hp hmatch
            simp only [Bool.and_eq_true] at hmatch
            obtain ⟨hfnn, hann⟩ := hmatch
            obtain ⟨k, tfirst, wfirst, prevArgs, _, htfirst, hwfirst, hffirst, hfacts', hd', rfl, hlen⟩ :=
              resolveHead_app_arg hP hres hp hfacts hd hfresh.1 htf hwf
            rw [show valueArity (expectedArgs .UnionValue) = 2 from rfl] at hlen
            cases prevArgs with
            | cons _ _ => simp at hlen
            | nil =>
              have heval := eval_of_apply_final rest
              obtain ⟨e1, rfl, hwf1, hnn1⟩ := ih Γ first hfnn hfacts' hd' hffirst htfirst hwfirst
              obtain ⟨e2, rfl, hwf2, hnn2⟩ := ih Γ a hann hfacts hd hfresh.2 hta hwa
              rw [show [CekValue.VCon (.Value e2), .VCon (.Value e1)] =
                  [Const.Value e2, .Value e1].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              dsimp [evalBuiltinConst] at heval
              cases hun : Moist.Plutus.Value.unionValue e1 e2 with
              | none => simp [hun] at heval
              | some entries' =>
                simp [hun] at heval; cases heval
                exact ⟨entries', rfl, unionValue_wellFormed hwf1 hwf2 hun,
                  unionValue_nonNeg hnn1 hnn2 hun⟩
          | _ => rw [hres] at hmatch; simp at hmatch
    | _ => simp [knownNonNegValue] at h

theorem knownShortKey_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownShortKey n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → ShortKeyValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownShortKey] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [knownShortKey] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' hfr' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [knownShortKey] at h
      exact ⟨_, rfl, h⟩
    | Case s alts =>
      simp only [knownShortKey, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ShortKeyValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      obtain ⟨bs, rfl, hok⟩ := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
      exact ⟨_, rfl, ⟨bs, rfl, hok⟩⟩
    | App f a =>
      simp only [knownShortKey] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        cases b <;> simp at h
        · -- SliceByteString
          obtain ⟨⟨hhead, hfinal⟩, hmatch⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          cases hres : resolveHead n Γ f with
          | App g lenExpr =>
            rw [hres] at hp hmatch
            cases lenExpr with
            | Lit litLen =>
              obtain ⟨cLen, tyLen⟩ := litLen
              cases cLen with
              | Integer lenVal =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                obtain ⟨⟨hlen0, hlen32⟩, _⟩ := hmatch
                obtain ⟨k, ta₀, wa₀, prevArgs, _, hta₀, hwa₀, _, _, _, rfl, hlen⟩ :=
                  resolveHead_app_arg hP hres hp hfacts hd hfresh.1 htf hwf
                rw [lowerTotalExpr_lit] at hta₀; cases hta₀
                obtain rfl := halts_constant hwa₀
                rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
                rcases prevArgs with _ | ⟨wstart, _ | _⟩ <;> simp at hlen
                have heval := eval_of_apply_final rest
                cases wa with
                | VCon c₀ =>
                  cases wstart with
                  | VCon cs0 =>
                    rw [show [CekValue.VCon c₀, .VCon (.Integer lenVal), .VCon cs0] =
                        [c₀, .Integer lenVal, cs0].map CekValue.VCon from rfl,
                      evalBuiltin_consts _ _ rfl] at heval
                    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp heval
                    cases c₀ with
                    | ByteString bs =>
                      cases cs0 with
                      | Integer startVal =>
                        dsimp [evalBuiltinConst] at hc
                        split at hc
                        · cases hc
                          refine ⟨_, rfl, ?_⟩
                          simp only [Moist.Plutus.Value.keyOk, Moist.Plutus.Value.maxKeyLen,
                            decide_eq_true_eq]
                          have hsz := byteArray_extract_size_le bs
                            (min (if startVal < 0 then 0 else startVal.toNat) bs.size)
                            (min ((if startVal < 0 then 0 else startVal.toNat) +
                              (if lenVal < 0 then 0 else lenVal.toNat)) bs.size)
                          have hneg : ¬ lenVal < 0 := Int.not_lt.mpr hlen0
                          simp only [hneg, ↓reduceIte] at hsz ⊢
                          have hle32 : lenVal.toNat ≤ 32 := Int.toNat_le.mpr hlen32
                          omega
                        · cases hc
                      | _ => cases hc
                    | _ => cases cs0 <;> cases hc
                  | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                    simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
                | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                  simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
              | _ => simp at hmatch
            | _ => simp at hmatch
          | _ => rw [hres] at hmatch; simp at hmatch
        · -- ReplicateByte
          obtain ⟨⟨hhead, hfinal⟩, hmatch⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          cases hres : resolveHead n Γ f with
          | App g nExpr =>
            rw [hres] at hp hmatch
            cases nExpr with
            | Lit litN =>
              obtain ⟨cN, tyN⟩ := litN
              cases cN with
              | Integer nVal =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                obtain ⟨hn0, hn32⟩ := hmatch
                obtain ⟨k, ta₀, wa₀, prevArgs, _, hta₀, hwa₀, _, _, _, rfl, hlen⟩ :=
                  resolveHead_app_arg hP hres hp hfacts hd hfresh.1 htf hwf
                rw [lowerTotalExpr_lit] at hta₀; cases hta₀
                obtain rfl := halts_constant hwa₀
                rw [show valueArity (expectedArgs .ReplicateByte) = 2 from rfl] at hlen
                cases prevArgs with
                | cons _ _ => simp at hlen
                | nil =>
                  have heval := eval_of_apply_final rest
                  cases wa with
                  | VCon c₀ =>
                    rw [show [CekValue.VCon c₀, .VCon (.Integer nVal)] =
                        [c₀, .Integer nVal].map CekValue.VCon from rfl,
                      evalBuiltin_consts _ _ rfl] at heval
                    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp heval
                    cases c₀ with
                    | Integer byte =>
                      dsimp [evalBuiltinConst] at hc
                      split at hc
                      · cases hc
                      · cases hc
                        refine ⟨_, rfl, ?_⟩
                        simp only [Moist.Plutus.Value.keyOk, Moist.Plutus.Value.maxKeyLen,
                          ByteArray.size, Array.size_replicate, decide_eq_true_eq]
                        have hle32 : nVal.toNat ≤ 32 := Int.toNat_le.mpr hn32
                        exact hle32
                    | _ => cases hc
                  | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                    simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
              | _ => simp at hmatch
            | _ => simp at hmatch
          | _ => rw [hres] at hmatch; simp at hmatch
    | _ => simp [knownShortKey] at h

omit sv in
private theorem maxOptionList_mem {f : Expr → Option Nat} :
    ∀ {alts : List Expr} {bound : Nat},
      maxOptionList f alts = some bound →
      ∀ a ∈ alts, ∃ sa, f a = some sa ∧ sa ≤ bound
  | [], _, h, _, ha => by cases ha
  | [x], bound, h, a, ha => by
    simp only [maxOptionList] at h
    rcases List.mem_singleton.mp ha with rfl
    exact ⟨bound, h, Nat.le_refl _⟩
  | x :: y :: rest, bound, h, a, ha => by
    simp only [maxOptionList, bind, Option.bind_eq_some_iff] at h
    obtain ⟨sx, hfx, srest, hrest, heq⟩ := h
    cases heq
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨sx, hfx, Nat.le_max_left _ _⟩
    · obtain ⟨sa, hfa, hle⟩ := maxOptionList_mem hrest a ha'
      exact ⟨sa, hfa, Nat.le_trans hle (Nat.le_max_right _ _)⟩

theorem maxValueSize_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {bound : Nat} {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      maxValueSize n Γ e = some bound → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → SizedValue bound v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e bound env ρ t v h; simp [maxValueSize] at h
  | succ n ih =>
    intro Γ e bound env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [maxValueSize] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' hfr' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [maxValueSize] at h
      obtain ⟨hwf, rfl⟩ := h
      exact ⟨_, rfl, build?_eq_some_of_isSome hwf, Nat.le_refl _⟩
    | Case s alts =>
      simp only [maxValueSize] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (SizedValue bound) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨sa, hsa, hle⟩ := maxOptionList_mem h a ha
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      obtain ⟨entries, rfl, hwf, hsz⟩ := ih Γ a hsa hfacts hd hfa hlowa hw
      exact ⟨_, rfl, ⟨entries, rfl, hwf, Nat.le_trans hsz hle⟩⟩
    | App f a =>
      simp only [maxValueSize] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        cases b <;> simp at h
        · -- InsertCoin
          obtain ⟨⟨hhead, hfinal⟩, hmap⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          obtain ⟨s0, hs0, rfl⟩ := hmap
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args', rfl, hlen'⟩ := hstate
          have heval := eval_of_apply_final rest
          cases wa with
          | VCon c₀ =>
            obtain ⟨entries, hwa_c, hwfE, hsz0⟩ := ih Γ a hs0 hfacts hd hfresh.2 hta hwa
            cases hwa_c
            rw [show valueArity (expectedArgs .InsertCoin) = 4 from rfl,
              show valueArity (.one .argV) = 1 from rfl] at hlen'
            rcases args' with _ | ⟨w2, _ | ⟨w1, _ | ⟨w0, _ | _⟩⟩⟩ <;> simp at hlen'
            cases w2 with
            | VCon cw2 =>
              cases w1 with
              | VCon cw1 =>
                cases w0 with
                | VCon cw0 =>
                  rw [show [CekValue.VCon (.Value entries), .VCon cw2, .VCon cw1, .VCon cw0] =
                      [Const.Value entries, cw2, cw1, cw0].map CekValue.VCon from rfl,
                    evalBuiltin_consts _ _ rfl] at heval
                  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp heval
                  cases cw2 <;> (try cases hc) <;> cases cw1 <;> (try cases hc) <;> cases cw0 <;> (try cases hc)
                  obtain ⟨entries', hins, rfl⟩ := Option.map_eq_some_iff.mp hc
                  exact ⟨entries', rfl, insertCoin_wellFormed hwfE hins,
                    Nat.le_trans (insertCoin_totalSize_le hwfE hins) (by omega)⟩
                | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                  simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
              | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
            | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
              simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
          | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
            simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
        · -- ScaleValue
          obtain ⟨⟨hhead, hfinal⟩, hs0⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args', rfl, hlen'⟩ := hstate
          have heval := eval_of_apply_final rest
          cases wa with
          | VCon c₀ =>
            obtain ⟨entries, hwa_c, hwfE, hsz0⟩ := ih Γ a hs0 hfacts hd hfresh.2 hta hwa
            cases hwa_c
            rw [show valueArity (expectedArgs .ScaleValue) = 2 from rfl,
              show valueArity (.one .argV) = 1 from rfl] at hlen'
            rcases args' with _ | ⟨w0, _ | _⟩ <;> simp at hlen'
            cases w0 with
            | VCon cw0 =>
              rw [show [CekValue.VCon (.Value entries), .VCon cw0] =
                  [Const.Value entries, cw0].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp heval
              cases cw0 <;> (try cases hc)
              obtain ⟨entries', hsc, rfl⟩ := Option.map_eq_some_iff.mp hc
              exact ⟨entries', rfl, scaleValue_wellFormed hwfE hsc,
                Nat.le_trans (scaleValue_totalSize_le hsc) hsz0⟩
            | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
              simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
          | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
            simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
        · -- UnionValue
          obtain ⟨⟨hhead, hfinal⟩, hmatch⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          cases hres : resolveHead n Γ f with
          | App g first =>
            rw [hres] at hp hmatch
            simp only [Option.bind_eq_some_iff] at hmatch
            obtain ⟨s1, hs1, s2, hs2, heq⟩ := hmatch
            cases heq
            obtain ⟨k, tfirst, wfirst, prevArgs, _, htfirst, hwfirst, hffirst, hfacts', hd', rfl, hlen⟩ :=
              resolveHead_app_arg hP hres hp hfacts hd hfresh.1 htf hwf
            rw [show valueArity (expectedArgs .UnionValue) = 2 from rfl] at hlen
            cases prevArgs with
            | cons _ _ => simp at hlen
            | nil =>
              have heval := eval_of_apply_final rest
              obtain ⟨e1, rfl, hwf1, hsz1⟩ := ih Γ first hs1 hfacts' hd' hffirst htfirst hwfirst
              obtain ⟨e2, rfl, hwf2, hsz2⟩ := ih Γ a hs2 hfacts hd hfresh.2 hta hwa
              rw [show [CekValue.VCon (.Value e2), .VCon (.Value e1)] =
                  [Const.Value e2, .Value e1].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              dsimp [evalBuiltinConst] at heval
              cases hun : Moist.Plutus.Value.unionValue e1 e2 with
              | none => simp [hun] at heval
              | some entries' =>
                simp [hun] at heval; cases heval
                exact ⟨entries', rfl, unionValue_wellFormed hwf1 hwf2 hun,
                  Nat.le_trans (unionValue_totalSize_le hun) (by omega)⟩
          | _ => rw [hres] at hmatch; simp at hmatch
    | _ => simp [maxValueSize] at h

/-! ## `FactRel` proofs for all 6 rewrite rules -/

/-- 1. `ScaleValue k (Value []) ⟶ retainEvalTraceFree base Γ k (Value [])`
    when `knownInteger 64 Γ k`. -/
theorem scaleValue_empty_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {k : Expr} (hk : knownInteger 64 Γ k = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ScaleValue) k) (.Lit (.Value [], .AtomicType .TypeValue)))
      (retainEvalTraceFree base Γ k emptyValueLit) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfk : freshIn env k = true := hfresh.1.2
  obtain ⟨tk, te, htk, hte, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at hte; cases hte
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ScaleValue) tk)
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.compute (.funV (.VBuiltin .ScaleValue [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tk) :=
    fun π ρ => reaches_of_steps 4 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Value [], .AtomicType .TypeValue), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vk, hvk⟩ := totalWithFacts_sound PF_hP 64 Γ k htotal.1 hF hd hfk
      (wellSized_of_wellFormed henv) htk
    obtain ⟨kVal, rfl⟩ := knownInteger_sound PF_produces 64 Γ k hk hF hd htk hvk
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ScaleValue) tk)
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.ret π (.VCon (.Value []))) :=
      reaches_trans (hhead π ρ)
        (reaches_trans (halts_on_stack hvk _)
          (reaches_trans (ret_builtin_partial_arg rfl rfl)
            (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
              (ret_builtin_final rfl rfl (eval_scaleValue_empty kVal)))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Value [], .AtomicType .TypeValue))) tk, ?_, ?_⟩
    · dsimp only [emptyValueLit]; rw [lowerTotalExpr_let_single, htk, lowerTotalExpr_lit]; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vk hvk
      obtain ⟨kVal, rfl⟩ := knownInteger_sound PF_produces 64 Γ k hk hF hd htk hvk
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .ScaleValue [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) (.VCon (.Integer kVal)))
          (.ret π (.VCon (.Value []))) :=
        reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (ret_builtin_final rfl rfl (eval_scaleValue_empty kVal)))
      exact obsRefines_of_reaches hfin (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 2. `ValueContains big (Value []) ⟶ retainEvalTraceFree base Γ big true`
    when `knownNonNegValue 64 Γ big`. -/
theorem valueContains_empty_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {big : Expr} (hnn : knownNonNegValue 64 Γ big = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ValueContains) big) (.Lit (.Value [], .AtomicType .TypeValue)))
      (retainEvalTraceFree base Γ big (.Lit (.Bool true, .AtomicType .TypeBool))) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfb : freshIn env big = true := hfresh.1.2
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at hte; cases hte
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ValueContains) tb)
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.compute (.funV (.VBuiltin .ValueContains [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tb) :=
    fun π ρ => reaches_of_steps 4 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ big htotal.1 hF hd hfb
      (wellSized_of_wellFormed henv) htb
    obtain ⟨entries, rfl, _, hnnE⟩ := knownNonNegValue_sound PF_hP 64 Γ big hnn hF hd hfb htb hvb
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ValueContains) tb)
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.ret π (.VCon (.Bool true))) :=
      reaches_trans (hhead π ρ)
        (reaches_trans (halts_on_stack hvb _)
          (reaches_trans (ret_builtin_partial_arg rfl rfl)
            (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
              (ret_builtin_final rfl rfl (eval_valueContains_empty_right hnnE)))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Bool true, .AtomicType .TypeBool))) tb, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htb, lowerTotalExpr_lit]; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vb hvb
      obtain ⟨entries, rfl, _, hnnE⟩ := knownNonNegValue_sound PF_hP 64 Γ big hnn hF hd hfb htb hvb
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .ValueContains [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) (.VCon (.Value entries)))
          (.ret π (.VCon (.Bool true))) :=
        reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (ret_builtin_final rfl rfl (eval_valueContains_empty_right hnnE)))
      exact obsRefines_of_reaches hfin (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 3. `ValueContains (Value []) (Value entries) ⟶ false`
    when `(Value.build? entries).isSome && !entries.isEmpty && Value.negativeAmounts entries == 0`. -/
theorem valueContains_empty_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {entries : Moist.Plutus.Value.Entries}
    (hwf : (Moist.Plutus.Value.build? entries).isSome = true)
    (hne : !entries.isEmpty = true) (hnn : Moist.Plutus.Value.negativeAmounts entries == 0) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ValueContains) (.Lit (.Value [], .AtomicType .TypeValue)))
        (.Lit (.Value entries, .AtomicType .TypeValue)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t _ _ _ _ _ hlow
  obtain ⟨t1, t2, ht1, ht2, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht1 ht2; cases ht1; cases ht2
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ _
  have hwfE : WellFormedEntries entries := build?_eq_some_of_isSome hwf
  have hnnE : Moist.Plutus.Value.negativeAmounts entries = 0 := by simpa using hnn
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .ValueContains)
        (.Constant (.Value [], .AtomicType .TypeValue)))
        (.Constant (.Value entries, .AtomicType .TypeValue))))
      (.ret π (.VCon (.Bool false))) :=
    reaches_trans (reaches_of_steps 4 rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
        (reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (ret_builtin_final rfl rfl (eval_valueContains_empty_left hwfE hne hnnE)))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

private theorem sameVarOrByteStringLit_halts {Γ : List (VarId × Expr)} {e₁ e₂ : Expr}
    (hsame : sameVarOrByteStringLit e₁ e₂ = true) (hbs : knownByteString 64 Γ e₁ = true)
    {env : List VarId} {ρ : CekEnv} {t₁ t₂ : Term}
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (henv : EnvWellFormed env.length ρ) (_ : env.length ≤ ρ.length)
    (ht₁ : lowerTotalExpr env e₁ = some t₁) (ht₂ : lowerTotalExpr env e₂ = some t₂) :
    ∃ bs, Halts ρ t₁ (.VCon (.ByteString bs)) ∧ Halts ρ t₂ (.VCon (.ByteString bs)) := by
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
      obtain ⟨bs, rfl⟩ := knownByteString_sound PF_produces 64 Γ (.Var x) hbs hF hd ht₁ hhalt
      exact ⟨bs, hhalt, hhalt⟩
    | _ => simp [sameVarOrByteStringLit] at hsame
  | Lit lit1 =>
    obtain ⟨c1, ty1⟩ := lit1
    cases c1 with
    | ByteString bs1 =>
      cases ty1 with
      | AtomicType at1 =>
        cases at1 with
        | TypeByteString =>
          cases e₂ with
          | Lit lit2 =>
            obtain ⟨c2, ty2⟩ := lit2
            cases c2 with
            | ByteString bs2 =>
              cases ty2 with
              | AtomicType at2 =>
                cases at2 with
                | TypeByteString =>
                  have heq : bs1 = bs2 := byteString_eq_of_beq (by simpa [sameVarOrByteStringLit] using hsame)
                  subst heq
                  rw [lowerTotalExpr_lit] at ht₁; cases ht₁
                  rw [lowerTotalExpr_lit] at ht₂; cases ht₂
                  exact ⟨bs1, halts_constant_of _ _, halts_constant_of _ _⟩
                | _ => simp [sameVarOrByteStringLit] at hsame
              | _ => simp [sameVarOrByteStringLit] at hsame
            | _ => simp [sameVarOrByteStringLit] at hsame
          | _ => simp [sameVarOrByteStringLit] at hsame
        | _ => simp [sameVarOrByteStringLit] at hsame
      | _ => simp [sameVarOrByteStringLit] at hsame
    | _ => simp [sameVarOrByteStringLit] at hsame
  | _ => simp [sameVarOrByteStringLit] at hsame

private theorem sameVarOrByteStringLit_shortKey_halts {Γ : List (VarId × Expr)} {e₁ e₂ : Expr}
    (hsame : sameVarOrByteStringLit e₁ e₂ = true) (hsk : knownShortKey 64 Γ e₁ = true)
    {env : List VarId} {ρ : CekEnv} {t₁ t₂ : Term}
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (hf₁ : freshIn env e₁ = true)
    (henv : EnvWellFormed env.length ρ) (_ : env.length ≤ ρ.length)
    (ht₁ : lowerTotalExpr env e₁ = some t₁) (ht₂ : lowerTotalExpr env e₂ = some t₂) :
    ∃ bs, Moist.Plutus.Value.keyOk bs = true ∧
      Halts ρ t₁ (.VCon (.ByteString bs)) ∧ Halts ρ t₂ (.VCon (.ByteString bs)) := by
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
      obtain ⟨bs, rfl, hok⟩ := knownShortKey_sound PF_hP 64 Γ (.Var x) hsk hF hd hf₁ ht₁ hhalt
      exact ⟨bs, hok, hhalt, hhalt⟩
    | _ => simp [sameVarOrByteStringLit] at hsame
  | Lit lit1 =>
    obtain ⟨c1, ty1⟩ := lit1
    cases c1 with
    | ByteString bs1 =>
      cases ty1 with
      | AtomicType at1 =>
        cases at1 with
        | TypeByteString =>
          cases e₂ with
          | Lit lit2 =>
            obtain ⟨c2, ty2⟩ := lit2
            cases c2 with
            | ByteString bs2 =>
              cases ty2 with
              | AtomicType at2 =>
                cases at2 with
                | TypeByteString =>
                  have heq : bs1 = bs2 := byteString_eq_of_beq (by simpa [sameVarOrByteStringLit] using hsame)
                  subst heq
                  rw [lowerTotalExpr_lit] at ht₁; cases ht₁
                  rw [lowerTotalExpr_lit] at ht₂; cases ht₂
                  have hok : Moist.Plutus.Value.keyOk bs1 = true := by simpa [knownShortKey] using hsk
                  exact ⟨bs1, hok, halts_constant_of _ _, halts_constant_of _ _⟩
                | _ => simp [sameVarOrByteStringLit] at hsame
              | _ => simp [sameVarOrByteStringLit] at hsame
            | _ => simp [sameVarOrByteStringLit] at hsame
          | _ => simp [sameVarOrByteStringLit] at hsame
        | _ => simp [sameVarOrByteStringLit] at hsame
      | _ => simp [sameVarOrByteStringLit] at hsame
    | _ => simp [sameVarOrByteStringLit] at hsame
  | _ => simp [sameVarOrByteStringLit] at hsame

/-- 4. `LookupCoin c1 t1 (InsertCoin c2 t2 a v) ⟶ retainEvalTraceFree base Γ v a`
    when `(c1, t1)` and `(c2, t2)` match via `sameVarOrByteStringLit`,
    `c1`/`t1` are `knownShortKey`, `a != 0 && quantityOk a`, and `v` is `knownWellFormedValue`. -/
theorem lookupCoin_insertCoin_nonzero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {c1 t1 c2 t2 v : Expr} {a : Int}
    (hc : sameVarOrByteStringLit c1 c2 = true) (ht : sameVarOrByteStringLit t1 t2 = true)
    (hcsk : knownShortKey 64 Γ c1 = true) (htsk : knownShortKey 64 Γ t1 = true)
    (hanz : a ≠ 0) (hq : Moist.Plutus.Value.quantityOk a = true)
    (hwf : knownWellFormedValue 64 Γ v = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .LookupCoin) c1) t1)
        (.App (.App (.App (.App (.Builtin .InsertCoin) c2) t2)
          (.Lit (.Integer a, .AtomicType .TypeInteger))) v))
      (retainEvalTraceFree base Γ v (.Lit (.Integer a, .AtomicType .TypeInteger))) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc1 : freshIn env c1 = true := hfresh.1.1.2
  have hft1 : freshIn env t1 = true := hfresh.1.2
  have hfv : freshIn env v = true := hfresh.2.2
  obtain ⟨tc1, tt1, tins, htc1, htt1, htins, rfl⟩ := lowerTotalExpr_ternary hlow
  obtain ⟨tc2, tt2, ta, tv, htc2, htt2, hta, htv, rfl⟩ := lowerTotalExpr_quaternary htins
  rw [lowerTotalExpr_lit] at hta; cases hta
  have hprefix : ∀ (π : Stack) (ρ : CekEnv) (bc bt : Moist.Plutus.ByteString),
      Halts ρ tc1 (.VCon (.ByteString bc)) → Halts ρ tt1 (.VCon (.ByteString bt)) →
      Halts ρ tc2 (.VCon (.ByteString bc)) → Halts ρ tt2 (.VCon (.ByteString bt)) →
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .LookupCoin) tc1) tt1)
          (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc2) tt2)
            (.Constant (.Integer a, .AtomicType .TypeInteger))) tv)))
        (.compute (.funV (.VBuiltin .InsertCoin
            [.VCon (.Integer a), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) ::
          .funV (.VBuiltin .LookupCoin
            [.VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π) ρ tv) := by
    intro π ρ bc bt h1 h2 h3 h4
    refine reaches_trans (reaches_of_steps 5 rfl) ?_
    refine reaches_trans (halts_on_stack h1 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack h2 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack h3 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack h4 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 2 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Integer a, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨bc, hbcOk, hc1, hc2⟩ :=
      sameVarOrByteStringLit_shortKey_halts hc hcsk hF hd hfc1 henv hlen htc1 htc2
    obtain ⟨bt, hbtOk, ht1', ht2'⟩ :=
      sameVarOrByteStringLit_shortKey_halts ht htsk hF hd hft1 henv hlen htt1 htt2
    obtain ⟨vv, hvv⟩ := totalWithFacts_sound PF_hP 64 Γ v htotal.1 hF hd hfv
      (wellSized_of_wellFormed henv) htv
    obtain ⟨entries, rfl, _⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
    obtain ⟨entries', hins, hlook⟩ := eval_lookupCoin_insertCoin_nonzero bc bt a entries hbcOk hbtOk hanz hq
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .LookupCoin) tc1) tt1)
          (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc2) tt2)
            (.Constant (.Integer a, .AtomicType .TypeInteger))) tv)))
        (.ret π (.VCon (.Integer a))) :=
      reaches_trans (hprefix π ρ bc bt hc1 ht1' hc2 ht2')
        (reaches_trans (halts_on_stack hvv _)
          (reaches_trans (ret_builtin_final rfl rfl hins) (ret_builtin_final rfl rfl hlook)))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Integer a, .AtomicType .TypeInteger))) tv, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htv, lowerTotalExpr_lit]; rfl
    · intro ρ π henv hlen hπ hF
      obtain ⟨bc, hbcOk, hc1, hc2⟩ :=
        sameVarOrByteStringLit_shortKey_halts hc hcsk hF hd hfc1 henv hlen htc1 htc2
      obtain ⟨bt, hbtOk, ht1', ht2'⟩ :=
        sameVarOrByteStringLit_shortKey_halts ht htsk hF hd hft1 henv hlen htt1 htt2
      refine obsRefines_of_reaches (hprefix π ρ bc bt hc1 ht1' hc2 ht2') (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vv hvv
      obtain ⟨entries, rfl, _⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
      obtain ⟨entries', hins, hlook⟩ := eval_lookupCoin_insertCoin_nonzero bc bt a entries hbcOk hbtOk hanz hq
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .InsertCoin
              [.VCon (.Integer a), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) ::
            .funV (.VBuiltin .LookupCoin
              [.VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π)
            (.VCon (.Value entries)))
          (.ret π (.VCon (.Integer a))) :=
        reaches_trans (ret_builtin_final rfl rfl hins) (ret_builtin_final rfl rfl hlook)
      exact obsRefines_of_reaches hfin (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 5. `InsertCoin c1 t1 a1 (InsertCoin c2 t2 a2 v) ⟶ InsertCoin c1 t1 a1 v`. -/
theorem insertCoin_insertCoin_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {c1 t1 a1 c2 t2 v : Expr} {a2 : Int}
    (hc : sameVarOrByteStringLit c1 c2 = true) (ht : sameVarOrByteStringLit t1 t2 = true)
    (ha1k : knownInteger 64 Γ a1 = true) (ha1p : isPure a1 = true)
    (hwf : knownWellFormedValue 64 Γ v = true)
    (hguard : (a2 == 0 && knownByteString 64 Γ c1 && knownByteString 64 Γ t1) ||
      (Moist.Plutus.Value.quantityOk a2 && knownShortKey 64 Γ c1 && knownShortKey 64 Γ t1) = true) :
    FactRel G PF Γ
      (.App (.App (.App (.App (.Builtin .InsertCoin) c1) t1) a1)
        (.App (.App (.App (.App (.Builtin .InsertCoin) c2) t2)
          (.Lit (.Integer a2, .AtomicType .TypeInteger))) v))
      (.App (.App (.App (.App (.Builtin .InsertCoin) c1) t1) a1) v) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc1 : freshIn env c1 = true := hfresh.1.1.1.2
  have hft1 : freshIn env t1 = true := hfresh.1.1.2
  have hfa1 : freshIn env a1 = true := hfresh.1.2
  have hfv : freshIn env v = true := hfresh.2.2
  obtain ⟨tc1, tt1, ta1, tins, htc1, htt1, hta1, htins, rfl⟩ := lowerTotalExpr_quaternary hlow
  obtain ⟨tc2, tt2, ta2, tv, htc2, htt2, hta2, htv, rfl⟩ := lowerTotalExpr_quaternary htins
  rw [lowerTotalExpr_lit] at hta2; cases hta2
  refine ⟨.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc1) tt1) ta1) tv,
    by rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app,
      MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htc1, htt1, hta1, htv]; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  have ha1_tot : totalWithFacts 64 Γ a1 = true := by unfold totalWithFacts; simp [ha1p]
  obtain ⟨va1, hva1⟩ := totalWithFacts_sound PF_hP 64 Γ a1 ha1_tot hF hd hfa1
    (wellSized_of_wellFormed henv) hta1
  obtain ⟨n1, rfl⟩ := knownInteger_sound PF_produces 64 Γ a1 ha1k hF hd hta1 hva1
  obtain ⟨bc, bt, h2cond, hc1, hc2, ht1', ht2'⟩ :
      ∃ bc bt,
        (a2 = 0 ∨ (Moist.Plutus.Value.keyOk bc = true ∧ Moist.Plutus.Value.keyOk bt = true ∧
          Moist.Plutus.Value.quantityOk a2 = true)) ∧
        Halts ρ tc1 (.VCon (.ByteString bc)) ∧ Halts ρ tc2 (.VCon (.ByteString bc)) ∧
        Halts ρ tt1 (.VCon (.ByteString bt)) ∧ Halts ρ tt2 (.VCon (.ByteString bt)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hguard
    rcases hguard with ⟨⟨ha2z, hcbs⟩, htbs⟩ | ⟨⟨hq2, hcsk⟩, htsk⟩
    · obtain ⟨bc, hc1, hc2⟩ := sameVarOrByteStringLit_halts hc hcbs hF hd henv hlen htc1 htc2
      obtain ⟨bt, ht1', ht2'⟩ := sameVarOrByteStringLit_halts ht htbs hF hd henv hlen htt1 htt2
      exact ⟨bc, bt, .inl (by simpa using ha2z), hc1, hc2, ht1', ht2'⟩
    · obtain ⟨bc, hbcOk, hc1, hc2⟩ :=
        sameVarOrByteStringLit_shortKey_halts hc hcsk hF hd hfc1 henv hlen htc1 htc2
      obtain ⟨bt, hbtOk, ht1', ht2'⟩ :=
        sameVarOrByteStringLit_shortKey_halts ht htsk hF hd hft1 henv hlen htt1 htt2
      exact ⟨bc, bt, .inr ⟨hbcOk, hbtOk, hq2⟩, hc1, hc2, ht1', ht2'⟩
  have hlhs : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc1) tt1) ta1)
        (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc2) tt2)
          (.Constant (.Integer a2, .AtomicType .TypeInteger))) tv)))
      (.compute (.funV (.VBuiltin .InsertCoin
          [.VCon (.Integer a2), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) ::
        .funV (.VBuiltin .InsertCoin
          [.VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π) ρ tv) := by
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack hc1 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack ht1' _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hva1 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack hc2 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack ht2' _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 2 rfl
  have hrhs : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc1) tt1) ta1) tv))
      (.compute (.funV (.VBuiltin .InsertCoin
          [.VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π) ρ tv) := by
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack hc1 _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack ht1' _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hva1 _) ?_
    exact reaches_of_steps 2 rfl
  refine obsRefines_of_reaches hlhs hrhs ?_
  refine obsRefines_of_continuation ?_
  intro vv hvv
  obtain ⟨entries, rfl, hwfE⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
  obtain ⟨entries2, h2eval, h1eval⟩ := eval_insertCoin_insertCoin_overwrite bc bt n1 a2 hwfE h2cond
  cases hres : evalBuiltin .InsertCoin
      [.VCon (.Value entries), .VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] with
  | none =>
    have h1none : evalBuiltin .InsertCoin
        [.VCon (.Value entries2), .VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] = none := by
      rw [h1eval, hres]
    have hl_err : Reaches
        (.ret (.funV (.VBuiltin .InsertCoin
            [.VCon (.Integer a2), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) ::
          .funV (.VBuiltin .InsertCoin
            [.VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π)
          (.VCon (.Value entries)))
        .error :=
      reaches_trans (ret_builtin_final rfl rfl h2eval)
        (reaches_of_steps 1 (by simp only [steps, step, ExpectedArgs.head, ExpectedArgs.tail, h1none]))
    have hr_err : Reaches
        (.ret (.funV (.VBuiltin .InsertCoin
            [.VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π)
          (.VCon (.Value entries)))
        .error :=
      reaches_of_steps 1 (by simp only [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hres])
    exact obsRefines_of_reaches hl_err hr_err (obsRefines_refl .error)
  | some wres =>
    have h1some : evalBuiltin .InsertCoin
        [.VCon (.Value entries2), .VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] = some wres := by
      rw [h1eval, hres]
    have hl_ok : Reaches
        (.ret (.funV (.VBuiltin .InsertCoin
            [.VCon (.Integer a2), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) ::
          .funV (.VBuiltin .InsertCoin
            [.VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π)
          (.VCon (.Value entries)))
        (.ret π wres) :=
      reaches_trans (ret_builtin_final rfl rfl h2eval) (ret_builtin_final rfl rfl h1some)
    have hr_ok : Reaches
        (.ret (.funV (.VBuiltin .InsertCoin
            [.VCon (.Integer n1), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π)
          (.VCon (.Value entries)))
        (.ret π wres) :=
      ret_builtin_final rfl rfl hres
    exact obsRefines_of_reaches hl_ok hr_ok (obsRefines_refl _)

/-- 6. `UnValueData (ValueData v) ⟶ v`
    when `knownWellFormedValue 64 Γ v && (maxValueSize 64 Γ v).any (· ≤ valueDataMaxSize)`. -/
theorem unValueData_valueData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {v : Expr} {bound : Nat}
    (hwf : knownWellFormedValue 64 Γ v = true)
    (hmax : maxValueSize 64 Γ v = some bound)
    (hle : bound ≤ Moist.Plutus.Value.valueDataMaxSize) :
    FactRel G PF Γ (.App (.Builtin .UnValueData) (.App (.Builtin .ValueData) v)) v := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfv : freshIn env v = true := hfresh.2.2
  obtain ⟨tval, hval, rfl⟩ := lowerTotalExpr_unary hlow
  obtain ⟨tv, htv, rfl⟩ := lowerTotalExpr_unary hval
  refine ⟨tv, htv, ?_⟩
  intro ρ π henv hlen hπ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Builtin .UnValueData) (.Apply (.Builtin .ValueData) tv)))
      (.compute (.funV (.VBuiltin .ValueData [] (.one .argV)) ::
        .funV (.VBuiltin .UnValueData [] (.one .argV)) :: π) ρ tv) :=
    reaches_of_steps 6 rfl
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vv hvv
  obtain ⟨entries, rfl, hwfE⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
  obtain ⟨entries', heq, _, hsz⟩ := maxValueSize_sound PF_hP 64 Γ v hmax hF hd hfv htv hvv
  cases heq
  obtain ⟨d, hvd, huv⟩ := eval_unValueData_valueData hwfE (Nat.le_trans hsz hle)
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .ValueData [] (.one .argV)) ::
        .funV (.VBuiltin .UnValueData [] (.one .argV)) :: π) (.VCon (.Value entries)))
      (.ret π (.VCon (.Value entries))) :=
    reaches_trans (ret_builtin_final rfl rfl hvd) (ret_builtin_final rfl rfl huv)
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-! ## Rewrite, freshness, and walk soundness -/

theorem valueDeepRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (valueDeepRewrite base Γ x) = true := by
  unfold valueDeepRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1.2 (by simp [freshIn, emptyValueLit])
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1.2 (by simp [freshIn])
    · split
      · split
        · split
          · simp [freshIn]
          · exact hx
        · exact hx
      · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2.2 (by simp [freshIn])
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨hx.1, hx.2.2⟩
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact hx.2.2
    · exact hx
  · exact hx

omit sv in
private theorem isEmptyValueLit_eq {e : Expr} (h : isEmptyValueLit e = true) :
    e = .Lit (.Value [], .AtomicType .TypeValue) := by
  unfold isEmptyValueLit at h
  split at h
  · rename_i entries
    have : entries = [] := by simpa using h
    subst this; rfl
  · cases h

theorem valueDeepRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (valueDeepRewrite base Γ x) := by
  unfold valueDeepRewrite
  split
  · -- Rule 1: ScaleValue
    rename_i factor v
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isEmptyValueLit_eq hcond.1]
      exact scaleValue_empty_factRel base hcond.2
    · exact FactRel.refl _ _ _ _
  · -- Rules 2 & 3: ValueContains
    rename_i big small
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isEmptyValueLit_eq hcond.1]
      exact valueContains_empty_right_factRel base hcond.2
    · split
      · rename_i _ hbig
        rw [isEmptyValueLit_eq hbig]
        split
        · rename_i entries
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            exact valueContains_empty_left_factRel hcond.1.1 (by simpa using hcond.1.2) hcond.2
          · exact FactRel.refl _ _ _ _
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
  · -- Rule 4: LookupCoin _ _ (InsertCoin _ _ a v)
    rename_i c1 t1 c2 t2 amount v
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      exact lookupCoin_insertCoin_nonzero_factRel base
        hcond.1.1.1.1.1.1 hcond.1.1.1.1.1.2
        hcond.1.1.1.1.2 hcond.1.1.1.2
        hcond.1.1.2 hcond.1.2 hcond.2
    · exact FactRel.refl _ _ _ _
  · -- Rule 5: InsertCoin _ _ a1 (InsertCoin _ _ a2 v)
    rename_i c1 t1 a1 c2 t2 a2 v
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact insertCoin_insertCoin_factRel
        hcond.1.1.1.1.1.1 hcond.1.1.1.1.1.2
        hcond.1.1.1.1.2 hcond.1.1.1.2
        hcond.1.2 (by simpa using hcond.2)
    · exact FactRel.refl _ _ _ _
  · -- Rule 6: UnValueData (ValueData v)
    rename_i v
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases hmax : maxValueSize 64 Γ v with
      | none => rw [hmax] at hcond; simp at hcond
      | some bound =>
        rw [hmax] at hcond
        have hle : bound ≤ Moist.Plutus.Value.valueDataMaxSize := by simpa using hcond.2
        exact unValueData_valueData_factRel hcond.1 hmax hle
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

omit sv in
theorem valueDeepBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (valueDeepWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (valueDeepWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (valueDeepBindings base Γ bindings).1
          (valueDeepWalk base (valueDeepBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [valueDeepBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [valueDeepBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      valueDeepBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, valueDeepWalk base Γ r) :: envCleared x Γ)
        (x :: env) (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem valueDeepWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (valueDeepWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := valueDeepBindings_fresh base body
      (fun Γ' env' hG' hf' => valueDeepWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => valueDeepWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, valueDeepWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, valueDeepWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply valueDeepRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨valueDeepWalk_fresh base f Γ env hG (by omega) hf.1,
      valueDeepWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact valueDeepWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact valueDeepWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact valueDeepWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [valueDeepWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨valueDeepWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact valueDeepWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [valueDeepWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [valueDeepWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [valueDeepWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [valueDeepWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem valueDeepBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (valueDeepWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (valueDeepWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (valueDeepWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (valueDeepWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (valueDeepBindings base Γ bindings).1
            (valueDeepWalk base (valueDeepBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [valueDeepBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [valueDeepBindings.eq_2]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := valueDeepBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, valueDeepWalk base Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (valueDeepWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem valueDeepWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (valueDeepWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [valueDeepWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := valueDeepBindings_factRel base body
      (fun Γ' => valueDeepWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => valueDeepWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => valueDeepWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => valueDeepWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    intro env t hG hd hfresh hk hsc hlow
    rw [valueDeepWalk.eq_2]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    simp only [maxUidExpr] at hmax
    exact (valueDeepWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
      env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ, hmax => by
    intro env t hG hd hfresh hk hsc hlow
    rw [valueDeepWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [valueDeepWalk.eq_2]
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
      simp only [maxUidExpr] at hmax
      exact (valueDeepWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [valueDeepWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((valueDeepWalk_factRel base f Γ (by omega)).app
      (valueDeepWalk_factRel base a Γ (by omega))).trans (valueDeepRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨valueDeepWalk_fresh base f Γ env hG (by omega) hf.1,
      valueDeepWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [valueDeepWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (valueDeepWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [valueDeepWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (valueDeepWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [valueDeepWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      valueDeepWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [valueDeepWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (valueDeepWalk base Γ c) :=
      fun c hc => valueDeepWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (valueDeepWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [valueDeepWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [valueDeepWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [valueDeepWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [valueDeepWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ValueDeepAlgebra

namespace Moist.Verified.ValueDeepAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ValueDeepAlgebra

/-- Pass W2-M22 (`simplifyValueDeep`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyValueDeep_refines (e : Expr) :
    MIRCtxRefines e (simplifyValueDeep e) := by
  unfold simplifyValueDeep
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (valueDeepWalk_factRel _ _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ValueDeepAlgebra
