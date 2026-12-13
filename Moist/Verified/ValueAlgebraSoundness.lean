import Lean
import Moist.MIR.Optimize.Advanced.ValueAlgebra
import Moist.Verified.ByteListAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Value Algebraic Simplifications (`simplifyValueAlgebra`)

Proves `Moist.Verified.ValueAlgebra.simplifyValueAlgebra_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyValueAlgebra e)`
for every `SemVariant` (`C` and `E`):

1. Pure `Moist.Plutus.Value` invariant and algebraic lemmas (`build?` preservation
   under `unValueData`, `scaleValue`, `unionValue`, `insertCoin`; `scaleValue` 0/1;
   `unionValue` empty identities; `lookupCoin` on empty and after `insertCoin _ _ 0`;
   `valueContains` reflexivity on non-negative well-formed values).
2. Soundness of `knownValue`, `knownWellFormedValue`, and `knownNonNegValue`.
3. `FactRel` soundness for all 7 rewrite rules, freshness preservation
   (`valueAlgebraWalk_fresh`), `valueAlgebraWalk_factRel`, and top-level
   `simplifyValueAlgebra_refines`.
-/

namespace Moist.Verified.ShapeFacts.ValueAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ValueAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString isIntLitVal
  retainEvalTraceFree)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (ByteStringValue knownByteString_sound retainEvalTraceFree_fresh
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)

/-! ## Small helpers -/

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

def ValueValue (v : CekValue) : Prop :=
  ∃ entries, v = .VCon (.Value entries)

def WellFormedEntries (entries : Moist.Plutus.Value.Entries) : Prop :=
  Moist.Plutus.Value.build? entries = some entries

def WellFormedValue (v : CekValue) : Prop :=
  ∃ entries, v = .VCon (.Value entries) ∧ WellFormedEntries entries

def NonNegValue (v : CekValue) : Prop :=
  ∃ entries, v = .VCon (.Value entries) ∧ WellFormedEntries entries ∧
    Moist.Plutus.Value.negativeAmounts entries = 0

/-! ## `Moist.Plutus.Value` well-formedness & algebraic lemmas -/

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
  cases a
  rename_i x
  change (x == x) = true
  exact beq_self_eq_true x

omit sv in
private theorem byteString_beq_false_of_ne {a b : ByteString} (h : a ≠ b) : (a == b) = false := by
  cases a; cases b
  rename_i x y
  change (x == y) = false
  exact beq_false_of_ne (fun hd => h (by subst hd; rfl))

omit sv in
private theorem byteString_ne_of_beq_false {a b : ByteString} (h : (a == b) = false) : a ≠ b := by
  cases a; cases b
  rename_i x y
  change (x == y) = false at h
  intro hd; cases hd
  rw [beq_self_eq_true] at h; cases h

omit sv in
private theorem byteString_beq_comm (a b : ByteString) : (a == b) = (b == a) := by
  cases a; cases b
  rename_i x y
  change (x == y) = (y == x)
  exact Bool.eq_iff_iff.mpr ⟨fun h => by rw [eq_of_beq h, beq_self_eq_true],
    fun h => by rw [eq_of_beq h, beq_self_eq_true]⟩

omit sv in
private theorem list_lt_irrefl : ∀ (xs : List UInt8), ¬ (xs < xs)
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | rel hlt => exact Nat.lt_irrefl x.toNat hlt
    | cons htl => exact list_lt_irrefl xs htl

omit sv in
private theorem list_lt_trans : ∀ {xs ys zs : List UInt8}, xs < ys → ys < zs → xs < zs
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, [], _, h1, _ => by cases h1
  | _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    cases h1 with
    | rel hxy =>
      cases h2 with
      | rel hyz => exact List.Lex.rel (Nat.lt_trans hxy hyz)
      | cons _ => exact List.Lex.rel hxy
    | cons hxs =>
      cases h2 with
      | rel hyz => exact List.Lex.rel hyz
      | cons hys => exact List.Lex.cons (list_lt_trans hxs hys)

omit sv in
private theorem list_lt_trichotomy : ∀ (xs ys : List UInt8), xs < ys ∨ xs = ys ∨ ys < xs
  | [], [] => .inr (.inl rfl)
  | [], _ :: _ => .inl List.Lex.nil
  | _ :: _, [] => .inr (.inr List.Lex.nil)
  | x :: xs, y :: ys => by
    rcases Nat.lt_trichotomy x.toNat y.toNat with hxy | hxy | hyx
    · exact .inl (List.Lex.rel hxy)
    · have hxeq : x = y := UInt8.toNat_inj.mp hxy
      subst hxeq
      rcases list_lt_trichotomy xs ys with h | rfl | h
      · exact .inl (List.Lex.cons h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (List.Lex.cons h))
    · exact .inr (.inr (List.Lex.rel hyx))

omit sv in
private theorem byteArray_eq_of_data_toList_eq {a b : ByteString}
    (h : a.data.toList = b.data.toList) : a = b := by
  apply ByteArray.ext
  exact Array.ext' h

omit sv in
theorem keyLt_irrefl (a : ByteString) : keyLt a a = false := by
  simp only [keyLt, decide_eq_false_iff_not]
  exact list_lt_irrefl _

omit sv in
theorem keyLt_trans {a b c : ByteString} (h1 : keyLt a b = true) (h2 : keyLt b c = true) :
    keyLt a c = true := by
  simp only [keyLt, decide_eq_true_eq] at h1 h2 ⊢
  exact list_lt_trans h1 h2

omit sv in
theorem keyLt_ne {a b : ByteString} (h : keyLt a b = true) :
    (a == b) = false ∧ (b == a) = false := by
  simp only [keyLt, decide_eq_true_eq] at h
  have hne : a ≠ b := by
    intro heq; subst heq; exact list_lt_irrefl _ h
  exact ⟨byteString_beq_false_of_ne hne, byteString_beq_false_of_ne hne.symm⟩

omit sv in
theorem keyLt_of_ne_of_not_lt {a b : ByteString} (hne : (a == b) = false)
    (hnlt : keyLt b a = false) : keyLt a b = true := by
  simp only [keyLt, decide_eq_false_iff_not, decide_eq_true_eq] at hnlt ⊢
  have hne' : a ≠ b := byteString_ne_of_beq_false hne
  rcases list_lt_trichotomy a.data.toList b.data.toList with h | heq | h
  · exact h
  · exact absurd (byteArray_eq_of_data_toList_eq heq) hne'
  · exact absurd h hnlt

omit sv in
theorem ascending_head_lt {α : Type} :
    ∀ {k : ByteString} {v : α} {rest : List (ByteString × α)},
      ascending ((k, v) :: rest) = true → ∀ p ∈ rest, keyLt k p.1 = true
  | _, _, [], _, _, hp => by cases hp
  | k, v, (k₁, v₁) :: rest, hasc, p, hp => by
    simp only [ascending, Bool.and_eq_true] at hasc
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hasc.1
    · exact keyLt_trans hasc.1 (ascending_head_lt hasc.2 p hp')

omit sv in
theorem ascending_tail {α : Type} {k : ByteString} {v : α} {rest : List (ByteString × α)}
    (hasc : ascending ((k, v) :: rest) = true) : ascending rest = true := by
  cases rest with
  | nil => rfl
  | cons p ps =>
    simp only [ascending, Bool.and_eq_true] at hasc
    exact hasc.2

omit sv in
theorem find?_mem_of_ascending {α : Type} :
    ∀ {l : List (ByteString × α)}, ascending l = true → ∀ {k : ByteString} {v : α},
      (k, v) ∈ l → find? k l = some v
  | [], _, _, _, hmem => by cases hmem
  | (k₀, v₀) :: rest, hasc, k, v, hmem => by
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      simp [find?, byteString_beq_refl]
    · have hne : (k₀ == k) = false := (keyLt_ne (ascending_head_lt hasc (k, v) hrest)).1
      simp only [find?, hne, Bool.false_eq_true, ↓reduceIte]
      exact find?_mem_of_ascending (ascending_tail hasc) hrest

omit sv in
theorem find?_not_mem {α : Type} :
    ∀ {l : List (ByteString × α)} {k : ByteString},
      (∀ p ∈ l, (p.1 == k) = false) → find? k l = none
  | [], _, _ => rfl
  | (k₀, v₀) :: rest, k, h => by
    have h0 := h (k₀, v₀) (.head _)
    simp only [find?, h0, Bool.false_eq_true, ↓reduceIte]
    exact find?_not_mem fun p hp => h p (.tail _ hp)

omit sv in
theorem find?_erase_of_ascending {α : Type} :
    ∀ {l : List (ByteString × α)} {k : ByteString},
      ascending l = true → find? k (erase k l) = none
  | [], _, _ => rfl
  | (k₀, v₀) :: rest, k, hasc => by
    simp only [erase]
    by_cases h : (k₀ == k) = true
    · simp only [h, ↓reduceIte]
      have hk₀ : k₀ = k := byteString_eq_of_beq h
      subst hk₀
      exact find?_not_mem fun p hp => (keyLt_ne (ascending_head_lt hasc p hp)).2
    · have hf : (k₀ == k) = false := by simpa using h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, find?]
      exact find?_erase_of_ascending (ascending_tail hasc)

omit sv in
theorem find?_upsert_self {α : Type} (k : ByteString) (v : α) :
    ∀ (l : List (ByteString × α)), find? k (upsert k v l) = some v
  | [] => by simp [upsert, find?, byteString_beq_refl]
  | (k₀, v₀) :: rest => by
    simp only [upsert]
    split
    · simp [find?, byteString_beq_refl]
    · split
      · simp [find?, byteString_beq_refl]
      · rename_i hne _
        simp only [find?, hne, Bool.false_eq_true, ↓reduceIte]
        exact find?_upsert_self k v rest

omit sv in
theorem mem_erase_mem {α : Type} {k : ByteString} :
    ∀ {l : List (ByteString × α)} {p : ByteString × α}, p ∈ erase k l → p ∈ l
  | [], _, hp => by cases hp
  | (k₀, v₀) :: rest, p, hp => by
    simp only [erase] at hp
    split at hp
    · exact .tail _ hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact .head _
      · exact .tail _ (mem_erase_mem hp')

omit sv in
theorem erase_preserves_all {α : Type} (k : ByteString) (pred : ByteString × α → Bool) :
    ∀ {l : List (ByteString × α)}, l.all pred = true → (erase k l).all pred = true
  | [], _ => rfl
  | (k₀, v₀) :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [erase]
    split
    · exact hall.2
    · simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨hall.1, erase_preserves_all k pred hall.2⟩

omit sv in
theorem ascending_cons_of_lt {α : Type} {k : ByteString} {v : α} {rest : List (ByteString × α)}
    (hlt : ∀ p ∈ rest, keyLt k p.1 = true) (hasc : ascending rest = true) :
    ascending ((k, v) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons p ps =>
    simp only [ascending, Bool.and_eq_true]
    exact ⟨hlt p (.head _), hasc⟩

omit sv in
theorem erase_preserves_ascending {α : Type} (k : ByteString) :
    ∀ {l : List (ByteString × α)}, ascending l = true → ascending (erase k l) = true
  | [], _ => rfl
  | (k₀, v₀) :: rest, hasc => by
    simp only [erase]
    split
    · exact ascending_tail hasc
    · apply ascending_cons_of_lt
      · intro p hp
        exact ascending_head_lt hasc p (mem_erase_mem hp)
      · exact erase_preserves_ascending k (ascending_tail hasc)

omit sv in
theorem mem_upsert_mem {α : Type} {k : ByteString} {v : α} :
    ∀ {l : List (ByteString × α)} {p : ByteString × α},
      p ∈ upsert k v l → p = (k, v) ∨ p ∈ l
  | [], p, hp => by simp only [upsert, List.mem_singleton] at hp; exact .inl hp
  | (k₀, v₀) :: rest, p, hp => by
    simp only [upsert] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | h
      · exact .inl rfl
      · exact .inr (.tail _ h)
    · split at hp
      · rcases List.mem_cons.mp hp with rfl | h
        · exact .inl rfl
        · exact .inr h
      · rcases List.mem_cons.mp hp with rfl | h
        · exact .inr (.head _)
        · rcases mem_upsert_mem h with rfl | h'
          · exact .inl rfl
          · exact .inr (.tail _ h')

omit sv in
theorem upsert_preserves_all {α : Type} (k : ByteString) (v : α) (pred : ByteString × α → Bool)
    (hp : pred (k, v) = true) :
    ∀ {l : List (ByteString × α)}, l.all pred = true → (upsert k v l).all pred = true
  | [], _ => by simp [upsert, hp]
  | (k₀, v₀) :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [upsert]
    split
    · simp [hp, hall.2]
    · split
      · simp [hp, hall.1, hall.2]
      · simp [hall.1, upsert_preserves_all k v pred hp hall.2]

omit sv in
theorem upsert_preserves_ascending {α : Type} (k : ByteString) (v : α) :
    ∀ {l : List (ByteString × α)}, ascending l = true → ascending (upsert k v l) = true
  | [], _ => rfl
  | (k₀, v₀) :: rest, hasc => by
    simp only [upsert]
    split
    · rename_i heq
      have hk : k₀ = k := byteString_eq_of_beq heq
      subst hk
      exact ascending_cons_of_lt (ascending_head_lt hasc) (ascending_tail hasc)
    · split
      · rename_i hlt
        simp only [ascending, Bool.and_eq_true]
        exact ⟨hlt, hasc⟩
      · rename_i hne hnlt
        have hne' : (k₀ == k) = false := by simpa using hne
        have hnlt' : keyLt k k₀ = false := by simpa using hnlt
        have hk₀lt : keyLt k₀ k = true := keyLt_of_ne_of_not_lt hne' hnlt'
        apply ascending_cons_of_lt
        · intro p hp
          rcases mem_upsert_mem hp with rfl | hp'
          · exact hk₀lt
          · exact ascending_head_lt hasc p hp'
        · exact upsert_preserves_ascending k v (ascending_tail hasc)

omit sv in
theorem mergeWith_spec {α : Type} (combine : α → α → Option (Option α))
    (pred : ByteString × α → Bool)
    (hcomb : ∀ k x y z, pred (k, x) = true → pred (k, y) = true →
      combine x y = some (some z) → pred (k, z) = true) :
    ∀ (n : Nat) (xs ys zs : List (ByteString × α)),
      xs.length + ys.length ≤ n →
      ascending xs = true → ascending ys = true →
      xs.all pred = true → ys.all pred = true →
      mergeWith combine xs ys = some zs →
      ascending zs = true ∧ zs.all pred = true ∧
        ∀ p ∈ zs, (∃ q ∈ xs, p.1 = q.1) ∨ (∃ q ∈ ys, p.1 = q.1) := by
  intro n
  induction n with
  | zero =>
    intro xs ys zs hlen hascX hascY hallX hallY hm
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy
    simp only [mergeWith, Option.some.injEq] at hm; subst hm
    exact ⟨rfl, rfl, fun _ hp => by cases hp⟩
  | succ n ih =>
    intro xs ys zs hlen hascX hascY hallX hallY hm
    cases xs with
    | nil =>
      simp only [mergeWith, Option.some.injEq] at hm; subst hm
      exact ⟨hascY, hallY, fun p hp => .inr ⟨p, hp, rfl⟩⟩
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [mergeWith, Option.some.injEq] at hm; subst hm
        exact ⟨hascX, hallX, fun p hp => .inl ⟨p, hp, rfl⟩⟩
      | cons y ys' =>
        obtain ⟨kx, vx⟩ := x
        obtain ⟨ky, vy⟩ := y
        simp only [List.all_cons, Bool.and_eq_true] at hallX hallY
        rw [mergeWith] at hm
        by_cases heq : (kx == ky) = true
        · have hkxy : kx = ky := byteString_eq_of_beq heq
          subst hkxy
          simp only [heq, ↓reduceIte, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at hm
          obtain ⟨merged, hcm, rest, hrm, hmres⟩ := hm
          have ⟨hascR, hallR, hmemR⟩ := ih xs' ys' rest (by simp at hlen; omega)
            (ascending_tail hascX) (ascending_tail hascY) hallX.2 hallY.2 hrm
          cases merged with
          | none =>
            simp only [Option.some.injEq] at hmres; subst hmres
            refine ⟨hascR, hallR, fun p hp => ?_⟩
            rcases hmemR p hp with ⟨q, hq, hpk⟩ | ⟨q, hq, hpk⟩
            · exact .inl ⟨q, .tail _ hq, hpk⟩
            · exact .inr ⟨q, .tail _ hq, hpk⟩
          | some vz =>
            simp only [Option.some.injEq] at hmres; subst hmres
            have hpredz : pred (kx, vz) = true := hcomb kx vx vy vz hallX.1 hallY.1 hcm
            have hltR : ∀ p ∈ rest, keyLt kx p.1 = true := by
              intro p hp
              rcases hmemR p hp with ⟨q, hq, hpk⟩ | ⟨q, hq, hpk⟩
              · rw [hpk]; exact ascending_head_lt hascX q hq
              · rw [hpk]; exact ascending_head_lt hascY q hq
            refine ⟨ascending_cons_of_lt hltR hascR, by simp [hpredz, hallR], fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact .inl ⟨(kx, vx), .head _, rfl⟩
            · rcases hmemR p hp' with ⟨q, hq, hpk⟩ | ⟨q, hq, hpk⟩
              · exact .inl ⟨q, .tail _ hq, hpk⟩
              · exact .inr ⟨q, .tail _ hq, hpk⟩
        · have heqf : (kx == ky) = false := by simpa using heq
          by_cases hlt : keyLt kx ky = true
          · simp only [heqf, Bool.false_eq_true, ↓reduceIte, hlt, bind, Option.bind_eq_bind,
              Option.bind_eq_some_iff, pure] at hm
            obtain ⟨rest, hrm, hmres⟩ := hm
            simp only [Option.some.injEq] at hmres; subst hmres
            have ⟨hascR, hallR, hmemR⟩ := ih xs' ((ky, vy) :: ys') rest
              (by simp only [List.length_cons] at hlen ⊢; omega)
              (ascending_tail hascX) hascY hallX.2 (by simp [hallY.1, hallY.2]) hrm
            have hltR : ∀ p ∈ rest, keyLt kx p.1 = true := by
              intro p hp
              rcases hmemR p hp with ⟨q, hq, hpk⟩ | ⟨q, hq, hpk⟩
              · rw [hpk]; exact ascending_head_lt hascX q hq
              · rcases List.mem_cons.mp hq with rfl | hq'
                · rw [hpk]; exact hlt
                · rw [hpk]; exact keyLt_trans hlt (ascending_head_lt hascY q hq')
            refine ⟨ascending_cons_of_lt hltR hascR, by simp [hallX.1, hallR], fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact .inl ⟨(kx, vx), .head _, rfl⟩
            · rcases hmemR p hp' with ⟨q, hq, hpk⟩ | ⟨q, hq, hpk⟩
              · exact .inl ⟨q, .tail _ hq, hpk⟩
              · exact .inr ⟨q, hq, hpk⟩
          · have hltf : keyLt kx ky = false := by simpa using hlt
            have hlt' : keyLt ky kx = true :=
              keyLt_of_ne_of_not_lt (by rw [byteString_beq_comm]; exact heqf) hltf
            simp only [heqf, Bool.false_eq_true, ↓reduceIte, hltf, bind, Option.bind_eq_bind,
              Option.bind_eq_some_iff, pure] at hm
            obtain ⟨rest, hrm, hmres⟩ := hm
            simp only [Option.some.injEq] at hmres; subst hmres
            have ⟨hascR, hallR, hmemR⟩ := ih ((kx, vx) :: xs') ys' rest
              (by simp only [List.length_cons] at hlen ⊢; omega)
              hascX (ascending_tail hascY) (by simp [hallX.1, hallX.2]) hallY.2 hrm
            have hltR : ∀ p ∈ rest, keyLt ky p.1 = true := by
              intro p hp
              rcases hmemR p hp with ⟨q, hq, hpk⟩ | ⟨q, hq, hpk⟩
              · rcases List.mem_cons.mp hq with rfl | hq'
                · rw [hpk]; exact hlt'
                · rw [hpk]; exact keyLt_trans hlt' (ascending_head_lt hascX q hq')
              · rw [hpk]; exact ascending_head_lt hascY q hq
            refine ⟨ascending_cons_of_lt hltR hascR, by simp [hallY.1, hallR], fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact .inr ⟨(ky, vy), .head _, rfl⟩
            · rcases hmemR p hp' with ⟨q, hq, hpk⟩ | ⟨q, hq, hpk⟩
              · exact .inl ⟨q, hq, hpk⟩
              · exact .inr ⟨q, .tail _ hq, hpk⟩

omit sv in
theorem build?_eq_some_of_isSome {entries : Entries} (h : (build? entries).isSome = true) :
    WellFormedEntries entries := by
  unfold WellFormedEntries
  unfold build? at h ⊢
  split at h
  · rename_i hc; rw [if_pos hc]
  · cases h

omit sv in
theorem build?_some_self {entries res : Entries} (h : build? entries = some res) :
    res = entries ∧ WellFormedEntries entries := by
  unfold build? at h
  split at h
  · cases h; exact ⟨rfl, by unfold WellFormedEntries build?; rw [if_pos ‹_›]⟩
  · cases h

omit sv in
theorem wellFormedEntries_parts {entries : Entries} (hwf : WellFormedEntries entries) :
    ascending entries = true ∧
      entries.all (fun (currency, inner) => keyOk currency && !inner.isEmpty && innerOk inner) = true := by
  unfold WellFormedEntries build? at hwf
  split at hwf
  · rename_i hc
    simpa [Bool.and_eq_true] using hc
  · cases hwf

omit sv in
theorem wellFormedEntries_of_parts {entries : Entries}
    (hasc : ascending entries = true)
    (hall : entries.all (fun (currency, inner) => keyOk currency && !inner.isEmpty && innerOk inner) = true) :
    WellFormedEntries entries := by
  unfold WellFormedEntries build?
  rw [if_pos (by simp [hasc, hall])]

omit sv in
theorem unValueData_wellFormed {d : Moist.Plutus.Data} {entries : Entries}
    (h : unValueData d = some entries) : WellFormedEntries entries := by
  cases d with
  | Map currencies =>
    dsimp only [unValueData] at h
    cases hu : unCurrencies currencies with
    | none => simp [hu] at h
    | some es => simp [hu] at h; rcases build?_some_self h with ⟨rfl, hwf⟩; exact hwf
  | Constr _ _ | List _ | I _ | B _ => simp [unValueData] at h

omit sv in
theorem scaleValue_wellFormed {factor : Int} {entries entries' : Entries}
    (hwf : WellFormedEntries entries) (h : scaleValue factor entries = some entries') :
    WellFormedEntries entries' := by
  unfold scaleValue at h
  split at h
  · cases h; rfl
  · rename_i hnz
    have hfne : factor ≠ 0 := by
      intro heq; subst heq; exact hnz rfl
    obtain ⟨hasc, hall⟩ := wellFormedEntries_parts hwf
    have map_inner : ∀ (inner inner' : List (ByteString × Int)),
        innerOk inner = true →
        inner.mapM (fun (token, amount) =>
          if quantityOk (factor * amount) then some (token, factor * amount) else none) = some inner' →
        innerOk inner' = true ∧ inner'.length = inner.length := by
      intro inner
      induction inner with
      | nil =>
        intro inner' _ hm
        simp only [List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at hm
        subst hm; exact ⟨rfl, rfl⟩
      | cons pair rest ih =>
        intro inner' hok hm
        obtain ⟨tok, amt⟩ := pair
        simp only [List.mapM_cons, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at hm
        split at hm
        · rename_i hq
          obtain ⟨⟨tok', amt'⟩, h1, rest', h2, heq⟩ := hm
          cases h1; cases heq
          simp only [innerOk, Bool.and_eq_true, List.all_cons, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
          have htailok : innerOk rest = true := by
            simp only [innerOk, Bool.and_eq_true]
            exact ⟨ascending_tail hok.1, hok.2.2⟩
          obtain ⟨hrestok, hlen⟩ := ih rest' htailok h2
          have hprodnz : factor * amt ≠ 0 := Int.mul_ne_zero hfne hok.2.1.2
          have hhead : (keyOk tok && quantityOk (factor * amt) && (factor * amt != 0)) = true := by
            simp [hok.2.1.1, hq, hprodnz]
          have hkeys : ∀ q ∈ rest', (∃ p ∈ rest, q.1 = p.1) := by
            clear hrestok hlen hhead hok hq hfne htailok
            have go : ∀ (xs ys : List (ByteString × Int)),
                xs.mapM (fun (token, amount) =>
                  if quantityOk (factor * amount) then some (token, factor * amount) else none) = some ys →
                ∀ q ∈ ys, ∃ p ∈ xs, q.1 = p.1 := by
              intro xs
              induction xs with
              | nil =>
                intro ys hys q hq
                simp only [List.mapM_nil, pure, Option.some.injEq] at hys
                subst hys; cases hq
              | cons hd tl ih2 =>
                intro ys hys q hq
                obtain ⟨tok2, amt2⟩ := hd
                simp only [List.mapM_cons, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at hys
                split at hys
                · obtain ⟨_, h1', tl', h2', heq'⟩ := hys
                  cases h1'; cases heq'
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · exact ⟨(tok2, amt2), .head _, rfl⟩
                  · obtain ⟨p, hp, hpk⟩ := ih2 tl' h2' q hq'
                    exact ⟨p, .tail _ hp, hpk⟩
                · simp [bind, pure] at hys
            exact go rest rest' h2
          have hasc' : ascending ((tok, factor * amt) :: rest') = true := by
            apply ascending_cons_of_lt
            · intro q hq
              obtain ⟨p, hp, hpk⟩ := hkeys q hq
              rw [hpk]
              exact ascending_head_lt hok.1 p hp
            · exact (by simp only [innerOk, Bool.and_eq_true] at hrestok; exact hrestok.1)
          have hall' : ((tok, factor * amt) :: rest').all
              (fun (t, a) => keyOk t && quantityOk a && a != 0) = true := by
            simp only [List.all_cons, Bool.and_eq_true]
            simp only [Bool.and_eq_true] at hhead
            exact ⟨⟨hhead.1, hhead.2⟩, (by simp only [innerOk, Bool.and_eq_true] at hrestok; exact hrestok.2)⟩
          exact ⟨by simp [innerOk, hasc', hall'], by simp [hlen]⟩
        · simp [bind, pure] at hm
    have map_outer : ∀ (xs ys : Entries),
        ascending xs = true →
        xs.all (fun (c, inner) => keyOk c && !inner.isEmpty && innerOk inner) = true →
        xs.mapM (fun (currency, inner) => do
          let inner' ← inner.mapM fun (token, amount) =>
            if quantityOk (factor * amount) then some (token, factor * amount) else none
          some (currency, inner')) = some ys →
        ascending ys = true ∧
        ys.all (fun (c, inner) => keyOk c && !inner.isEmpty && innerOk inner) = true ∧
        ∀ q ∈ ys, ∃ p ∈ xs, q.1 = p.1 := by
      intro xs
      induction xs with
      | nil =>
        intro ys _ _ hm
        simp only [List.mapM_nil, pure, Option.some.injEq] at hm
        subst hm; exact ⟨rfl, rfl, fun _ hq => by cases hq⟩
      | cons hd tl ih =>
        intro ys hascX hallX hm
        obtain ⟨cur, inner⟩ := hd
        simp only [List.all_cons, Bool.and_eq_true] at hallX
        simp only [List.mapM_cons, bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at hm
        obtain ⟨⟨cur', inner'⟩, h1, rest', h2, heq⟩ := hm
        cases heq
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨inner'', hmInner, hcurEq, heq1⟩ := h1
        subst hcurEq; subst heq1
        obtain ⟨hiok, hilen⟩ := map_inner inner inner'' hallX.1.2 hmInner
        obtain ⟨hascR, hallR, hmemR⟩ := ih rest' (ascending_tail hascX) hallX.2 h2
        have hne' : (!inner''.isEmpty) = true := by
          have := hallX.1.1.2
          cases inner with
          | nil => simp at this
          | cons _ _ =>
            cases inner'' with
            | nil => simp at hilen
            | cons _ _ => rfl
        have hascY : ascending ((cur, inner'') :: rest') = true := by
          apply ascending_cons_of_lt
          · intro q hq
            obtain ⟨p, hp, hpk⟩ := hmemR q hq
            rw [hpk]
            exact ascending_head_lt hascX p hp
          · exact hascR
        have hallY : ((cur, inner'') :: rest').all
            (fun (c, inner) => keyOk c && !inner.isEmpty && innerOk inner) = true := by
          simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨⟨⟨hallX.1.1.1, hne'⟩, hiok⟩, hallR⟩
        refine ⟨by simpa using hascY, by simpa using hallY, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨(cur, inner), .head _, rfl⟩
        · obtain ⟨p, hp, hpk⟩ := hmemR q hq'
          exact ⟨p, .tail _ hp, hpk⟩
    obtain ⟨hasc', hall', _⟩ := map_outer entries entries' hasc hall h
    exact wellFormedEntries_of_parts hasc' hall'

omit sv in
theorem unionValue_wellFormed {a b entries' : Entries}
    (hwfa : WellFormedEntries a) (hwfb : WellFormedEntries b)
    (h : unionValue a b = some entries') : WellFormedEntries entries' := by
  unfold unionValue at h
  split at h
  · cases h; exact hwfb
  · split at h
    · cases h; exact hwfa
    · obtain ⟨hascA, hallA⟩ := wellFormedEntries_parts hwfa
      obtain ⟨hascB, hallB⟩ := wellFormedEntries_parts hwfb
      have ⟨hasc', hall', _⟩ := mergeWith_spec
        (fun innerA innerB => do
          let inner ← mergeWith (fun x y =>
            let z := x + y
            if !quantityOk z then none
            else if z == 0 then some none else some (some z)) innerA innerB
          if inner.isEmpty then some none else some (some inner))
        (fun (currency, inner) => keyOk currency && !inner.isEmpty && innerOk inner)
        (fun k x y z hx hy hm => by
          simp only [Bool.and_eq_true] at hx hy ⊢
          have hxok := hx.2
          have hyok := hy.2
          simp only [innerOk, Bool.and_eq_true] at hxok hyok
          simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at hm
          obtain ⟨innerRes, hmi, hif⟩ := hm
          split at hif
          · cases hif
          · rename_i hne
            simp only [Option.some.injEq] at hif
            subst hif
            have hne' : (!innerRes.isEmpty) = true := by simp [hne]
            have ⟨hascI, hallI, _⟩ := mergeWith_spec
              (fun x y =>
                let z := x + y
                if !quantityOk z then none
                else if z == 0 then some none else some (some z))
              (fun (token, amount) => keyOk token && quantityOk amount && amount != 0)
              (fun tok x' y' z' hx' hy' hcm => by
                simp only [Bool.and_eq_true] at hx' hy' ⊢
                dsimp only at hcm
                split at hcm
                · cases hcm
                · rename_i hq
                  split at hcm
                  · cases hcm
                  · rename_i hnz
                    cases hcm
                    have hq' : quantityOk (x' + y') = true := by simpa using hq
                    exact ⟨⟨hx'.1.1, hq'⟩, by simpa using hnz⟩)
              (x.length + y.length) x y innerRes (Nat.le_refl _) hxok.1 hyok.1 hxok.2 hyok.2 hmi
            exact ⟨⟨hx.1.1, hne'⟩, by simp [innerOk, hascI, hallI]⟩)
        (a.length + b.length) a b entries' (Nat.le_refl _) hascA hascB hallA hallB h
      exact wellFormedEntries_of_parts hasc' hall'

omit sv in
theorem insertCoin_wellFormed {c t : ByteString} {amt : Int} {entries entries' : Entries}
    (hwf : WellFormedEntries entries) (h : insertCoin c t amt entries = some entries') :
    WellFormedEntries entries' := by
  obtain ⟨hasc, hall⟩ := wellFormedEntries_parts hwf
  unfold insertCoin at h
  split at h
  · -- amt == 0: deleteCoin
    cases h
    unfold deleteCoin
    cases hf : find? c entries with
    | none => exact hwf
    | some inner =>
      have hmem : (c, inner) ∈ entries := by
        clear hwf hall hasc
        induction entries with
        | nil => cases hf
        | cons hd tl ih =>
          simp only [find?] at hf
          split at hf
          · cases hf; rename_i heq; have := byteString_eq_of_beq heq; subst this; exact .head _
          · exact .tail _ (ih hf)
      have hpred := (List.all_eq_true.mp hall) (c, inner) hmem
      simp only [Bool.and_eq_true] at hpred
      have hiok := hpred.2
      simp only [innerOk, Bool.and_eq_true] at hiok
      dsimp only
      split
      · -- erase c entries
        exact wellFormedEntries_of_parts
          (erase_preserves_ascending c hasc)
          (erase_preserves_all c _ hall)
      · -- upsert c (erase t inner) entries
        rename_i hne
        have hne' : (!(erase t inner).isEmpty) = true := by simp [hne]
        have hiok' : innerOk (erase t inner) = true := by
          simp only [innerOk, Bool.and_eq_true]
          exact ⟨erase_preserves_ascending t hiok.1, erase_preserves_all t _ hiok.2⟩
        have hpred' : (keyOk c && !(erase t inner).isEmpty && innerOk (erase t inner)) = true := by
          simp [hpred.1.1, hne', hiok']
        exact wellFormedEntries_of_parts
          (upsert_preserves_ascending c (erase t inner) hasc)
          (upsert_preserves_all c (erase t inner) _ hpred' hall)
  · split at h
    · cases h
    · rename_i hne0 hok
      cases h
      have hok' : keyOk c = true ∧ keyOk t = true ∧ quantityOk amt = true := by
        simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.not_eq_false'] at hok
        by_cases h1 : keyOk c = true <;> by_cases h2 : keyOk t = true <;> by_cases h3 : quantityOk amt = true
        · exact ⟨h1, h2, h3⟩
        all_goals simp_all
      have hnz : amt ≠ 0 := by
        intro heq; subst heq; exact hne0 rfl
      let inner := (find? c entries).getD []
      have hiok : innerOk inner = true := by
        cases hf : find? c entries with
        | none => simp [inner, hf, innerOk, ascending]
        | some l =>
          have hmem : (c, l) ∈ entries := by
            clear hwf hall hasc hok' hnz
            induction entries with
            | nil => cases hf
            | cons hd tl ih =>
              simp only [find?] at hf
              split at hf
              · cases hf; rename_i heq; have := byteString_eq_of_beq heq; subst this; exact .head _
              · exact .tail _ (ih hf)
          have hp := (List.all_eq_true.mp hall) (c, l) hmem
          simp only [Bool.and_eq_true] at hp
          simpa [inner, hf] using hp.2
      simp only [innerOk, Bool.and_eq_true] at hiok
      have hi'ok : innerOk (upsert t amt inner) = true := by
        simp only [innerOk, Bool.and_eq_true]
        refine ⟨upsert_preserves_ascending t amt hiok.1, upsert_preserves_all t amt _ ?_ hiok.2⟩
        simp [hok'.2.1, hok'.2.2, hnz]
      have hne' : (!(upsert t amt inner).isEmpty) = true := by
        cases hup : upsert t amt inner with
        | nil =>
          exfalso
          have : (t, amt) ∈ upsert t amt inner := by
            clear hall hasc hiok hi'ok hup
            induction inner with
            | nil => simp [upsert]
            | cons hd tl ih =>
              simp only [upsert]
              split
              · exact .head _
              · split
                · exact .head _
                · exact .tail _ ih
          rw [hup] at this; cases this
        | cons _ _ => rfl
      have hpred' : (keyOk c && !(upsert t amt inner).isEmpty && innerOk (upsert t amt inner)) = true := by
        simp [hok'.1, hne', hi'ok]
      exact wellFormedEntries_of_parts
        (upsert_preserves_ascending c (upsert t amt inner) hasc)
        (upsert_preserves_all c (upsert t amt inner) _ hpred' hall)

omit sv in
theorem scaleValue_zero (entries : Entries) : scaleValue 0 entries = some [] := by
  simp [scaleValue]

omit sv in
theorem scaleValue_one {entries : Entries} (hwf : WellFormedEntries entries) :
    scaleValue 1 entries = some entries := by
  obtain ⟨_, hall⟩ := wellFormedEntries_parts hwf
  unfold scaleValue
  rw [if_neg (by decide)]
  have map_inner : ∀ (inner : List (ByteString × Int)),
      innerOk inner = true →
      inner.mapM (fun (token, amount) =>
        if quantityOk (1 * amount) then some (token, 1 * amount) else none) = some inner := by
    intro inner hok
    induction inner with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨tok, amt⟩ := hd
      simp only [innerOk, Bool.and_eq_true, List.all_cons] at hok
      have htail : innerOk tl = true := by
        simp only [innerOk, Bool.and_eq_true]
        exact ⟨ascending_tail hok.1, hok.2.2⟩
      rw [List.mapM_cons]
      dsimp only
      rw [Int.one_mul, hok.2.1.1.2]
      simp only [↓reduceIte, bind, ih htail, Option.bind_some, pure]
  have map_outer : ∀ (xs : Entries),
      xs.all (fun (c, inner) => keyOk c && !inner.isEmpty && innerOk inner) = true →
      xs.mapM (fun (currency, inner) => do
        let inner' ← inner.mapM fun (token, amount) =>
          if quantityOk (1 * amount) then some (token, 1 * amount) else none
        some (currency, inner')) = some xs := by
    intro xs hallX
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨cur, inner⟩ := hd
      simp only [List.all_cons, Bool.and_eq_true] at hallX
      have h1 := map_inner inner hallX.1.2
      have h2 := ih hallX.2
      rw [List.mapM_cons]
      simp only [bind, Option.bind_eq_bind, Option.bind_eq_some_iff, pure]
      exact ⟨(cur, inner), ⟨inner, h1, rfl⟩, tl, h2, rfl⟩
  exact map_outer entries hall

omit sv in
theorem unionValue_empty_right {entries : Entries} (hwf : WellFormedEntries entries) :
    unionValue entries [] = some entries := by
  unfold unionValue
  split
  · rename_i htz
    cases entries with
    | nil => rfl
    | cons hd tl =>
      obtain ⟨_, hall⟩ := wellFormedEntries_parts hwf
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hne : (!hd.2.isEmpty) = true := hall.1.1.2
      have hpos : 0 < hd.2.length := by
        cases h : hd.2 with
        | nil => simp [h] at hne
        | cons _ _ => simp
      have hfold : ∀ (xs : Entries) (init : Nat), init ≤ xs.foldl (fun acc e => acc + e.2.length) init := by
        intro xs
        induction xs with
        | nil => intro init; exact Nat.le_refl _
        | cons x rest ih =>
          intro init
          simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_add_right _ _) (ih _)
      have : 0 < totalSize (hd :: tl) := by
        unfold totalSize
        simp only [List.foldl_cons, Nat.zero_add]
        exact Nat.lt_of_lt_of_le hpos (hfold tl hd.2.length)
      simp only [beq_iff_eq] at htz
      omega
  · simp [totalSize]

omit sv in
theorem unionValue_empty_left (entries : Entries) : unionValue [] entries = some entries := by
  simp [unionValue, totalSize]

omit sv in
theorem lookupCoin_empty (c t : ByteString) : lookupCoin c t [] = 0 := by
  simp [lookupCoin, find?]

omit sv in
theorem insertCoin_zero_empty (c t : ByteString) : insertCoin c t 0 [] = some [] := by
  simp [insertCoin, deleteCoin, find?]

omit sv in
theorem lookupCoin_insertCoin_zero (c t : ByteString) {entries : Entries}
    (hwf : WellFormedEntries entries) :
    ∃ entries', insertCoin c t 0 entries = some entries' ∧ lookupCoin c t entries' = 0 := by
  refine ⟨deleteCoin c t entries, by simp [insertCoin], ?_⟩
  obtain ⟨hasc, hall⟩ := wellFormedEntries_parts hwf
  unfold deleteCoin lookupCoin
  cases hf : find? c entries with
  | none => simp [hf]
  | some inner =>
    have hmem : (c, inner) ∈ entries := by
      clear hwf hall hasc
      induction entries with
      | nil => cases hf
      | cons hd tl ih =>
        simp only [find?] at hf
        split at hf
        · cases hf; rename_i heq; have := byteString_eq_of_beq heq; subst this; exact .head _
        · exact .tail _ (ih hf)
    have hpred := (List.all_eq_true.mp hall) (c, inner) hmem
    simp only [Bool.and_eq_true, innerOk] at hpred
    have hascInner : ascending inner = true := hpred.2.1
    by_cases hemp : (erase t inner).isEmpty = true
    · simp [hemp, find?_erase_of_ascending hasc]
    · simp [hemp, find?_upsert_self, find?_erase_of_ascending hascInner]

omit sv in
theorem valueContains_self {entries : Entries} (hwf : WellFormedEntries entries)
    (hnn : negativeAmounts entries = 0) :
    valueContains entries entries = some true := by
  obtain ⟨hasc, hall⟩ := wellFormedEntries_parts hwf
  unfold valueContains
  simp only [hnn, Nat.lt_irrefl, ↓reduceIte]
  suffices submap entries entries = true by rw [this]
  unfold submap
  rw [List.all_eq_true]
  intro ⟨c, inner⟩ hmem
  dsimp only
  rw [find?_mem_of_ascending hasc hmem]
  have hpred := (List.all_eq_true.mp hall) (c, inner) hmem
  simp only [Bool.and_eq_true, innerOk] at hpred
  have hascInner : ascending inner = true := hpred.2.1
  rw [List.all_eq_true]
  intro ⟨tok, amt⟩ hmemI
  dsimp only
  rw [find?_mem_of_ascending hascInner hmemI]
  simp

end ValueLemmas

/-! ## Builtin evaluation lemmas -/

theorem eval_scaleValue_zero (entries : Moist.Plutus.Value.Entries) :
    evalBuiltin .ScaleValue [.VCon (.Value entries), .VCon (.Integer 0)] =
      some (.VCon (.Value [])) := by
  rw [show [CekValue.VCon (.Value entries), .VCon (.Integer 0)] =
      [Const.Value entries, .Integer 0].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [scaleValue_zero]; rfl

theorem eval_scaleValue_one {entries : Moist.Plutus.Value.Entries}
    (hwf : WellFormedEntries entries) :
    evalBuiltin .ScaleValue [.VCon (.Value entries), .VCon (.Integer 1)] =
      some (.VCon (.Value entries)) := by
  rw [show [CekValue.VCon (.Value entries), .VCon (.Integer 1)] =
      [Const.Value entries, .Integer 1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [scaleValue_one hwf]; rfl

theorem eval_unionValue_right {entries : Moist.Plutus.Value.Entries}
    (hwf : WellFormedEntries entries) :
    evalBuiltin .UnionValue [.VCon (.Value []), .VCon (.Value entries)] =
      some (.VCon (.Value entries)) := by
  rw [show [CekValue.VCon (.Value []), .VCon (.Value entries)] =
      [Const.Value [], .Value entries].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [unionValue_empty_right hwf]; rfl

theorem eval_unionValue_left (entries : Moist.Plutus.Value.Entries) :
    evalBuiltin .UnionValue [.VCon (.Value entries), .VCon (.Value [])] =
      some (.VCon (.Value entries)) := by
  rw [show [CekValue.VCon (.Value entries), .VCon (.Value [])] =
      [Const.Value entries, .Value []].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [unionValue_empty_left entries]; rfl

theorem eval_lookupCoin_empty (c t : Moist.Plutus.ByteString) :
    evalBuiltin .LookupCoin [.VCon (.Value []), .VCon (.ByteString t), .VCon (.ByteString c)] =
      some (.VCon (.Integer 0)) := by
  rw [show [CekValue.VCon (.Value []), .VCon (.ByteString t), .VCon (.ByteString c)] =
      [Const.Value [], .ByteString t, .ByteString c].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [lookupCoin_empty]

theorem eval_insertCoin_zero_empty (c t : Moist.Plutus.ByteString) :
    evalBuiltin .InsertCoin
        [.VCon (.Value []), .VCon (.Integer 0), .VCon (.ByteString t), .VCon (.ByteString c)] =
      some (.VCon (.Value [])) := by
  rw [show [CekValue.VCon (.Value []), .VCon (.Integer 0),
        .VCon (.ByteString t), .VCon (.ByteString c)] =
      [Const.Value [], .Integer 0, .ByteString t, .ByteString c].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [insertCoin_zero_empty]; rfl

theorem eval_lookupCoin_insertCoin_zero (c t : Moist.Plutus.ByteString)
    {entries : Moist.Plutus.Value.Entries} (hwf : WellFormedEntries entries) :
    ∃ entries',
      evalBuiltin .InsertCoin
        [.VCon (.Value entries), .VCon (.Integer 0), .VCon (.ByteString t), .VCon (.ByteString c)] =
          some (.VCon (.Value entries')) ∧
      evalBuiltin .LookupCoin
        [.VCon (.Value entries'), .VCon (.ByteString t), .VCon (.ByteString c)] =
          some (.VCon (.Integer 0)) := by
  obtain ⟨entries', hins, hlook⟩ := lookupCoin_insertCoin_zero c t hwf
  refine ⟨entries', ?_, ?_⟩
  · rw [show [CekValue.VCon (.Value entries), .VCon (.Integer 0),
          .VCon (.ByteString t), .VCon (.ByteString c)] =
        [Const.Value entries, .Integer 0, .ByteString t, .ByteString c].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [hins]; rfl
  · rw [show [CekValue.VCon (.Value entries'), .VCon (.ByteString t), .VCon (.ByteString c)] =
        [Const.Value entries', .ByteString t, .ByteString c].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]; rw [hlook]

theorem eval_valueContains_self {entries : Moist.Plutus.Value.Entries}
    (hwf : WellFormedEntries entries) (hnn : Moist.Plutus.Value.negativeAmounts entries = 0) :
    evalBuiltin .ValueContains [.VCon (.Value entries), .VCon (.Value entries)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Value entries), .VCon (.Value entries)] =
      [Const.Value entries, .Value entries].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]; rw [valueContains_self hwf hnn]; rfl

/-! ## Soundness of `knownValue`, `knownWellFormedValue`, `knownNonNegValue` -/

theorem valueBuiltin_result {b : BuiltinFun} (hb : valueBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : ValueValue v := by
  have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp [valueBuiltin] at hb <;> decide
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np h
  rw [← hcs] at hlen
  suffices ∃ entries, c = .Value entries by obtain ⟨entries, rfl⟩ := this; exact ⟨entries, rfl⟩
  cases b <;> (try exact absurd hb (by decide))
  · -- InsertCoin
    rw [show valueArity (expectedArgs .InsertCoin) = 4 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;>
      cases z <;> (try cases hc) <;> cases w <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- ScaleValue
    rw [show valueArity (expectedArgs .ScaleValue) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- UnionValue
    rw [show valueArity (expectedArgs .UnionValue) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- UnValueData
    rw [show valueArity (expectedArgs .UnValueData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩

variable {P : List VarId → CekEnv → Expr → CekValue → Prop}

theorem knownValue_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownValue n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → ValueValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownValue] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownValue] at h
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
      cases c <;> simp [knownValue] at h
      exact ⟨_, rfl⟩
    | App f a =>
      simp only [knownValue] at h
      obtain ⟨tf, ta, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, _, rest⟩ := halts_apply hv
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
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        exact valueBuiltin_result hb hlen heval
    | Case s alts =>
      simp only [knownValue, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ValueValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨entries, rfl⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨entries, rfl⟩⟩
    | _ => simp [knownValue] at h

omit sv in
private theorem builtinProtocol_unionValue_rem :
    ∀ (e : Expr) (r : ExpectedArgs),
      builtinProtocolAfterSuccess e = some (.UnionValue, r) →
      r = .one .argV ∨ r = .more .argV (.one .argV)
  | .Builtin b, r, hr => by
    simp only [builtinProtocolAfterSuccess, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .inr rfl
  | .Force f, r, hr => by
    simp only [builtinProtocolAfterSuccess, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨b', rem'⟩, hb', hq⟩ := hr
    split at hq
    · contradiction
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨_, _, rfl, rfl⟩ := hq
      rcases builtinProtocol_unionValue_rem f rem' hb' with rfl | rfl <;> contradiction
  | .App f _, r, hr => by
    simp only [builtinProtocolAfterSuccess, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨b', rem'⟩, hb', hv⟩ := hr
    split at hv
    · contradiction
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rest', ht', rfl, rfl⟩ := hv
      rcases builtinProtocol_unionValue_rem f rem' hb' with rfl | rfl
      · simp [ExpectedArgs.tail] at ht'
      · simp only [ExpectedArgs.tail, Option.some.injEq] at ht'; subst ht'; exact .inl rfl
  | .Var _, _, hr | .Lit _, _, hr | .Lam _ _, _, hr | .Fix _ _, _, hr
  | .Delay _, _, hr | .Constr _ _, _, hr | .Case _ _, _, hr | .Let _ _, _, hr
  | .Error, _, hr => by simp [builtinProtocolAfterSuccess] at hr

omit sv in
private theorem builtinProtocol_unionValue_eq {head : Expr}
    (h : builtinProtocolAfterSuccess head = some (.UnionValue, .one .argV)) :
    ∃ v1, head = .App (.Builtin .UnionValue) v1 := by
  cases head with
  | Builtin b =>
    simp only [builtinProtocolAfterSuccess, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h; cases h2
  | Force f =>
    simp only [builtinProtocolAfterSuccess, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, rem⟩, hf, h1⟩ := h
    split at h1
    · contradiction
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨_, _, rfl, _⟩ := h1
      rcases builtinProtocol_unionValue_rem f rem hf with rfl | rfl <;> contradiction
  | App fn v1 =>
    simp only [builtinProtocolAfterSuccess, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, rem⟩, hfn, h1⟩ := h
    split at h1
    · contradiction
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rest, htail, rfl, hrest⟩ := h1
      rcases builtinProtocol_unionValue_rem fn rem hfn with rfl | rfl
      · simp [ExpectedArgs.tail] at htail
      · cases fn with
        | Builtin b' =>
          simp only [builtinProtocolAfterSuccess, Option.some.injEq, Prod.mk.injEq] at hfn
          obtain ⟨rfl, _⟩ := hfn
          exact ⟨v1, rfl⟩
        | Force f' =>
          simp only [builtinProtocolAfterSuccess, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfn
          obtain ⟨⟨b', rem'⟩, hf', h2⟩ := hfn
          split at h2
          · contradiction
          · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨_, _, rfl, _⟩ := h2
            rcases builtinProtocol_unionValue_rem f' rem' hf' with rfl | rfl <;> contradiction
        | App f' _ =>
          simp only [builtinProtocolAfterSuccess, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfn
          obtain ⟨⟨b', rem'⟩, hf', h2⟩ := hfn
          split at h2
          · contradiction
          · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨_, ht', rfl, hrest'⟩ := h2
            rcases builtinProtocol_unionValue_rem f' rem' hf' with rfl | rfl
            · simp [ExpectedArgs.tail] at ht'
            · simp only [ExpectedArgs.tail, Option.some.injEq] at ht'; subst ht'; cases hrest'
        | Var _ | Lit _ | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ | Error =>
          simp [builtinProtocolAfterSuccess] at hfn
  | Var _ | Lit _ | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ | Error =>
    simp [builtinProtocolAfterSuccess] at h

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

theorem knownWellFormedValue_sound
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownWellFormedValue n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → WellFormedValue v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownWellFormedValue] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [knownWellFormedValue] at h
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
      cases c <;> simp [knownWellFormedValue] at h
      exact ⟨_, rfl, build?_eq_some_of_isSome h⟩
    | Case s alts =>
      simp only [knownWellFormedValue, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result WellFormedValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      obtain ⟨entries, rfl, hwf⟩ := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
      exact ⟨_, rfl, ⟨entries, rfl, hwf⟩⟩
    | App f a =>
      simp only [knownWellFormedValue] at h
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
          obtain ⟨⟨hhead, hfinal⟩, hawf⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          simp only [evalBuiltin, evalBuiltinPassThrough] at heval
          cases hcs : extractConsts (wa :: args) with
          | none => rw [hcs] at heval; cases heval
          | some cs =>
            rw [hcs] at heval
            have hcsLen := extractConsts_length hcs
            rw [← hcsLen, show valueArity (expectedArgs .InsertCoin) = 4 from rfl] at hlen
            cases wa with
            | VCon c₀ =>
              simp only [extractConsts, bind, Option.bind_eq_some_iff, Option.some.injEq] at hcs
              obtain ⟨restCs, _, rfl⟩ := hcs
              obtain ⟨entries, hwa_c, hwf_entries⟩ := ih Γ a hawf hfacts hd hfresh.2 hta hwa
              cases hwa_c
              rcases restCs with _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩ <;> simp at hlen
              cases y <;> (try cases heval) <;> cases z <;> (try cases heval) <;> cases w <;> (try cases heval)
              dsimp [evalBuiltinConst] at heval
              split at heval
              · rename_i c hc
                cases heval
                obtain ⟨entries', hins, rfl⟩ := Option.map_eq_some_iff.mp hc
                exact ⟨entries', rfl, insertCoin_wellFormed hwf_entries hins⟩
              · cases heval
            | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
              dsimp [extractConsts] at hcs; cases hcs
        · -- ScaleValue
          obtain ⟨⟨hhead, hfinal⟩, hawf⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          simp only [evalBuiltin, evalBuiltinPassThrough] at heval
          cases hcs : extractConsts (wa :: args) with
          | none => rw [hcs] at heval; cases heval
          | some cs =>
            rw [hcs] at heval
            have hcsLen := extractConsts_length hcs
            rw [← hcsLen, show valueArity (expectedArgs .ScaleValue) = 2 from rfl] at hlen
            cases wa with
            | VCon c₀ =>
              simp only [extractConsts, bind, Option.bind_eq_some_iff, Option.some.injEq] at hcs
              obtain ⟨restCs, _, rfl⟩ := hcs
              obtain ⟨entries, hwa_c, hwf_entries⟩ := ih Γ a hawf hfacts hd hfresh.2 hta hwa
              cases hwa_c
              rcases restCs with _ | ⟨y, _ | _⟩ <;> simp at hlen
              cases y <;> (try cases heval)
              dsimp [evalBuiltinConst] at heval
              split at heval
              · rename_i c hc
                cases heval
                obtain ⟨entries', hsc, rfl⟩ := Option.map_eq_some_iff.mp hc
                exact ⟨entries', rfl, scaleValue_wellFormed hwf_entries hsc⟩
              · cases heval
            | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
              dsimp [extractConsts] at hcs; cases hcs
        · -- UnionValue
          obtain ⟨⟨hhead, hfinal⟩, hmatch⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          have hp' : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.UnionValue, .one .argV) := hp
          obtain ⟨v1, hv1⟩ := builtinProtocol_unionValue_eq hp'
          rw [hv1] at hmatch
          simp only [Bool.and_eq_true] at hmatch
          obtain ⟨hv1wf, hawf⟩ := hmatch
          obtain ⟨k, m, e₁, t₁, tv1, w₁, wv1, _, _, hres₁, ht₁, htv1, hw₁, hwv1, happ, _, hfv1, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hv1 hfacts hd hfresh.1 htf hwf
          have hbp : builtinProtocolAfterSuccess (resolveHead m Γ e₁) =
              some (.UnionValue, .more .argV (.one .argV)) := by rw [hres₁]; rfl
          have hstate₁ := resolveHead_protocol hProd m Γ e₁ hbp hfacts' hd' ht₁ hw₁
          have heval := eval_of_apply_second rfl hstate₁ happ rest
          obtain ⟨eA, rfl, hwfA⟩ := ih Γ v1 hv1wf hfacts' hd' hfv1 htv1 hwv1
          obtain ⟨eB, rfl, hwfB⟩ := ih Γ a hawf hfacts hd hfresh.2 hta hwa
          rw [show [CekValue.VCon (.Value eB), .VCon (.Value eA)] =
              [Const.Value eB, .Value eA].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl] at heval
          dsimp [evalBuiltinConst] at heval
          cases hun : Moist.Plutus.Value.unionValue eA eB with
          | none => simp [hun] at heval
          | some entries' =>
            simp [hun] at heval; cases heval
            exact ⟨entries', rfl, unionValue_wellFormed hwfA hwfB hun⟩
        · -- UnValueData
          obtain ⟨hhead, hfinal⟩ := h
          have hrem' : rem = .one .argV := by
            apply builtinProtocol_rem_one_argV _ hfinal
            cases hkh : rem.head with
            | argV => rfl
            | argQ => rw [hkh] at hhead; cases hhead
          subst hrem'
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .UnValueData) = 1 from rfl] at hlen
          rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
          cases x <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          obtain ⟨entries, hun, rfl⟩ := Option.map_eq_some_iff.mp hc
          exact ⟨entries, rfl, unValueData_wellFormed hun⟩
    | _ => simp [knownWellFormedValue] at h

theorem knownNonNegValue_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownNonNegValue n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → NonNegValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownNonNegValue] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownNonNegValue] at h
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
      cases c <;> simp [knownNonNegValue] at h
      exact ⟨_, rfl, build?_eq_some_of_isSome h.1, h.2⟩
    | Case s alts =>
      simp only [knownNonNegValue, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result NonNegValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨entries, rfl, hwf, hnn⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨entries, rfl, hwf, hnn⟩⟩
    | _ => simp [knownNonNegValue] at h

/-! ## `FactRel` proofs for the 7 algebraic identities -/

/-- 1. `ScaleValue 0 v ⟶ retainEvalTraceFree base Γ v (Value [])`
    when `knownValue 64 Γ v`. -/
theorem scaleValue_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {v : Expr} (hval : knownValue 64 Γ v = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ScaleValue) (.Lit (.Integer 0, .AtomicType .TypeInteger))) v)
      (retainEvalTraceFree base Γ v emptyValueLit) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfv : freshIn env v = true := hfresh.2
  obtain ⟨t0, tv, ht0, htv, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ScaleValue)
          (.Constant (.Integer 0, .AtomicType .TypeInteger))) tv))
        (.compute (.funV (.VBuiltin .ScaleValue [.VCon (.Integer 0)] (.one .argV)) :: π) ρ tv) := by
    intro π ρ
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 2 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Value [], .AtomicType .TypeValue), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vv, hvv⟩ := totalWithFacts_sound PF_hP 64 Γ v htotal.1 hF hd hfv
      (wellSized_of_wellFormed henv) htv
    obtain ⟨entries, rfl⟩ := knownValue_sound PF_produces 64 Γ v hval hF hd htv hvv
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .ScaleValue)
          (.Constant (.Integer 0, .AtomicType .TypeInteger))) tv))
        (.ret π (.VCon (.Value []))) :=
      reaches_trans (hhead π ρ)
        (reaches_trans (halts_on_stack hvv _) (ret_builtin_final rfl rfl (eval_scaleValue_zero entries)))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Value [], .AtomicType .TypeValue))) tv, ?_, ?_⟩
    · dsimp only [emptyValueLit]; rw [lowerTotalExpr_let_single, htv, lowerTotalExpr_lit]; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vv hvv
      obtain ⟨entries, rfl⟩ := knownValue_sound PF_produces 64 Γ v hval hF hd htv hvv
      exact obsRefines_of_reaches (ret_builtin_final rfl rfl (eval_scaleValue_zero entries))
        (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 2. `ScaleValue 1 v ⟶ v` when `knownWellFormedValue 64 Γ v`. -/
theorem scaleValue_one_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {v : Expr} (hwf : knownWellFormedValue 64 Γ v = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ScaleValue) (.Lit (.Integer 1, .AtomicType .TypeInteger))) v) v := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfv : freshIn env v = true := hfresh.2
  obtain ⟨t1, tv, ht1, htv, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht1; cases ht1
  refine ⟨tv, htv, ?_⟩
  intro ρ π henv hlen hπ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .ScaleValue)
        (.Constant (.Integer 1, .AtomicType .TypeInteger))) tv))
      (.compute (.funV (.VBuiltin .ScaleValue [.VCon (.Integer 1)] (.one .argV)) :: π) ρ tv) :=
    reaches_trans (reaches_of_steps 4 rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _) (reaches_of_steps 2 rfl))
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vv hvv
  obtain ⟨entries, rfl, hwfE⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
  exact obsRefines_of_reaches (ret_builtin_final rfl rfl (eval_scaleValue_one hwfE))
    (reaches_refl _) (obsRefines_refl _)

/-- 3a. `UnionValue v (Value []) ⟶ v` when `knownWellFormedValue 64 Γ v`. -/
theorem unionValue_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {v : Expr} (hwf : knownWellFormedValue 64 Γ v = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .UnionValue) v) (.Lit (.Value [], .AtomicType .TypeValue))) v := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfv : freshIn env v = true := hfresh.1.2
  obtain ⟨tv, te, htv, hte, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at hte; cases hte
  refine ⟨tv, htv, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 4 rfl) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vv hvv
  obtain ⟨entries, rfl, hwfE⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .UnionValue [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π)
        (.VCon (.Value entries)))
      (.ret π (.VCon (.Value entries))) :=
    reaches_trans (ret_builtin_partial_arg rfl rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
        (ret_builtin_final rfl rfl (eval_unionValue_right hwfE)))
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- 3b. `UnionValue (Value []) v ⟶ v` when `knownWellFormedValue 64 Γ v`. -/
theorem unionValue_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {v : Expr} (hwf : knownWellFormedValue 64 Γ v = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .UnionValue) (.Lit (.Value [], .AtomicType .TypeValue))) v) v := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfv : freshIn env v = true := hfresh.2
  obtain ⟨te, tv, hte, htv, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at hte; cases hte
  refine ⟨tv, htv, ?_⟩
  intro ρ π henv hlen hπ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .UnionValue)
        (.Constant (.Value [], .AtomicType .TypeValue))) tv))
      (.compute (.funV (.VBuiltin .UnionValue [.VCon (.Value [])] (.one .argV)) :: π) ρ tv) :=
    reaches_trans (reaches_of_steps 4 rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _) (ret_builtin_partial_arg rfl rfl))
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vv hvv
  obtain ⟨entries, rfl, _⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
  exact obsRefines_of_reaches (ret_builtin_final rfl rfl (eval_unionValue_left entries))
    (reaches_refl _) (obsRefines_refl _)

/-- Helper for the second operand `tok` of `LookupCoin c tok (Value [])`. -/
private theorem lookupCoin_empty_tail_spec {Γ : List (VarId × Expr)}
    (base : Nat) {tok : Expr} (htok : knownByteString 64 Γ tok = true)
    {env : List VarId} (hd : EnvDistinct env) (hfTok : freshIn env tok = true)
    {tTok : Term} (htTok : lowerTotalExpr env tok = some tTok) :
    ∃ t_inner,
      lowerTotalExpr env (retainEvalTraceFree base Γ tok zeroIntLit) = some t_inner ∧
      ∀ (ρ : CekEnv) (π : Stack) (bc : Moist.Plutus.ByteString),
        EnvWellFormed env.length ρ → env.length ≤ ρ.length → StackWellFormed π →
        FactsHold PF Γ env ρ →
        ObsRefines
          (.compute (.funV (.VBuiltin .LookupCoin [.VCon (.ByteString bc)] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tTok)
          (.compute π ρ t_inner) := by
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π bc henv _ _ hF
    obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ tok htotal.1 hF hd hfTok
      (wellSized_of_wellFormed henv) htTok
    obtain ⟨bt, rfl⟩ := knownByteString_sound PF_produces 64 Γ tok htok hF hd htTok hvt
    have hsrc : Reaches
        (.compute (.funV (.VBuiltin .LookupCoin [.VCon (.ByteString bc)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tTok)
        (.ret π (.VCon (.Integer 0))) :=
      reaches_trans (halts_on_stack hvt _)
        (reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (ret_builtin_final rfl rfl (eval_lookupCoin_empty bc bt))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Integer 0, .AtomicType .TypeInteger))) tTok, ?_, ?_⟩
    · dsimp only [zeroIntLit]; rw [lowerTotalExpr_let_single, htTok, lowerTotalExpr_lit]; rfl
    · intro ρ π bc _ _ _ hF
      refine obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vt hvt
      obtain ⟨bt, rfl⟩ := knownByteString_sound PF_produces 64 Γ tok htok hF hd htTok hvt
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .LookupCoin [.VCon (.ByteString bc)] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) (.VCon (.ByteString bt)))
          (.ret π (.VCon (.Integer 0))) :=
        reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (ret_builtin_final rfl rfl (eval_lookupCoin_empty bc bt)))
      exact obsRefines_of_reaches hsrc (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 4. `LookupCoin c t (Value []) ⟶ retainEvalTraceFree base Γ c (retainEvalTraceFree base Γ t 0)`
    when `knownByteString 64 Γ c && knownByteString 64 Γ t`. -/
theorem lookupCoin_empty_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {c tok : Expr}
    (hc : knownByteString 64 Γ c = true) (htok : knownByteString 64 Γ tok = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .LookupCoin) c) tok) (.Lit (.Value [], .AtomicType .TypeValue)))
      (retainEvalTraceFree base Γ c (retainEvalTraceFree base Γ tok zeroIntLit)) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc : freshIn env c = true := hfresh.1.1.2
  have hft : freshIn env tok = true := hfresh.1.2
  obtain ⟨tc, tt, te, htc, htt, hte, rfl⟩ := lowerTotalExpr_ternary hlow
  rw [lowerTotalExpr_lit] at hte; cases hte
  obtain ⟨t_inner, ht_inner, hspec⟩ := lookupCoin_empty_tail_spec base htok hd hft htt
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .LookupCoin) tc) tt)
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.compute (.funV (.VBuiltin .LookupCoin [] (.more .argV (.more .argV (.one .argV)))) ::
          .arg tt ρ :: .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tc) :=
    fun π ρ => reaches_of_steps 5 rfl
  unfold retainEvalTraceFree
  conv => rhs; unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨t_inner, ht_inner, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vc, hvc⟩ := totalWithFacts_sound PF_hP 64 Γ c htotal.1 hF hd hfc
      (wellSized_of_wellFormed henv) htc
    obtain ⟨bc, rfl⟩ := knownByteString_sound PF_produces 64 Γ c hc hF hd htc hvc
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .LookupCoin) tc) tt)
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.compute (.funV (.VBuiltin .LookupCoin [.VCon (.ByteString bc)] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tt) :=
      reaches_trans (hhead π ρ)
        (reaches_trans (halts_on_stack hvc _) (ret_builtin_partial_arg rfl rfl))
    exact obsRefines_of_reaches hsrc (reaches_refl _) (hspec ρ π bc henv hlen hπ hF)
  · let inner := retainEvalTraceFree base Γ tok zeroIntLit
    let unused : VarId := {
      uid := max base (max (maxUidExpr c) (maxUidExpr inner) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_inner : (freeVars inner).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have hinner' : lowerTotalExpr (unused :: env) inner = some (renameTerm (shiftRename 1) t_inner) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused inner hunused_inner, ht_inner]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) t_inner)) tc, ?_, ?_⟩
    · change lowerTotalExpr env (.Let [(unused, c, false)] inner) = some _
      rw [lowerTotalExpr_let_single, htc, hinner']; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vc hvc
      obtain ⟨bc, rfl⟩ := knownByteString_sound PF_produces 64 Γ c hc hF hd htc hvc
      have hclosedInner := MIR.lowerTotalExpr_closedAt ht_inner
      refine obsRefines_of_reaches (ret_builtin_partial_arg rfl rfl) (reaches_of_steps 1 rfl) ?_
      exact obsRefines_trans (hspec ρ π bc henv hlen hπ hF)
        (obsEq_shift (.VCon (.ByteString bc)) henv hπ hclosedInner).1

/-- Helper for the second operand `tok` of `InsertCoin c tok 0 (Value [])`. -/
private theorem insertCoin_zero_empty_tail_spec {Γ : List (VarId × Expr)}
    (base : Nat) {tok : Expr} (htok : knownByteString 64 Γ tok = true)
    {env : List VarId} (hd : EnvDistinct env) (hfTok : freshIn env tok = true)
    {tTok : Term} (htTok : lowerTotalExpr env tok = some tTok) :
    ∃ t_inner,
      lowerTotalExpr env (retainEvalTraceFree base Γ tok emptyValueLit) = some t_inner ∧
      ∀ (ρ : CekEnv) (π : Stack) (bc : Moist.Plutus.ByteString),
        EnvWellFormed env.length ρ → env.length ≤ ρ.length → StackWellFormed π →
        FactsHold PF Γ env ρ →
        ObsRefines
          (.compute (.funV (.VBuiltin .InsertCoin [.VCon (.ByteString bc)]
              (.more .argV (.more .argV (.one .argV)))) ::
            .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ ::
            .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tTok)
          (.compute π ρ t_inner) := by
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Value [], .AtomicType .TypeValue), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π bc henv _ _ hF
    obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ tok htotal.1 hF hd hfTok
      (wellSized_of_wellFormed henv) htTok
    obtain ⟨bt, rfl⟩ := knownByteString_sound PF_produces 64 Γ tok htok hF hd htTok hvt
    have hsrc : Reaches
        (.compute (.funV (.VBuiltin .InsertCoin [.VCon (.ByteString bc)]
            (.more .argV (.more .argV (.one .argV)))) ::
          .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ ::
          .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tTok)
        (.ret π (.VCon (.Value []))) :=
      reaches_trans (halts_on_stack hvt _)
        (reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (reaches_trans (ret_builtin_partial_arg rfl rfl)
              (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
                (ret_builtin_final rfl rfl (eval_insertCoin_zero_empty bc bt))))))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Value [], .AtomicType .TypeValue))) tTok, ?_, ?_⟩
    · dsimp only [emptyValueLit]; rw [lowerTotalExpr_let_single, htTok, lowerTotalExpr_lit]; rfl
    · intro ρ π bc _ _ _ hF
      refine obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vt hvt
      obtain ⟨bt, rfl⟩ := knownByteString_sound PF_produces 64 Γ tok htok hF hd htTok hvt
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .InsertCoin [.VCon (.ByteString bc)]
              (.more .argV (.more .argV (.one .argV)))) ::
            .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ ::
            .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) (.VCon (.ByteString bt)))
          (.ret π (.VCon (.Value []))) :=
        reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (reaches_trans (ret_builtin_partial_arg rfl rfl)
              (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
                (ret_builtin_final rfl rfl (eval_insertCoin_zero_empty bc bt)))))
      exact obsRefines_of_reaches hsrc (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 5. `InsertCoin c t 0 (Value []) ⟶ retainEvalTraceFree base Γ c (retainEvalTraceFree base Γ t (Value []))`
    when `knownByteString 64 Γ c && knownByteString 64 Γ t`. -/
theorem insertCoin_zero_empty_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {c tok : Expr}
    (hc : knownByteString 64 Γ c = true) (htok : knownByteString 64 Γ tok = true) :
    FactRel G PF Γ
      (.App (.App (.App (.App (.Builtin .InsertCoin) c) tok)
        (.Lit (.Integer 0, .AtomicType .TypeInteger))) (.Lit (.Value [], .AtomicType .TypeValue)))
      (retainEvalTraceFree base Γ c (retainEvalTraceFree base Γ tok emptyValueLit)) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc : freshIn env c = true := hfresh.1.1.1.2
  have hft : freshIn env tok = true := hfresh.1.1.2
  obtain ⟨tc, tt, t0, te, htc, htt, ht0, hte, rfl⟩ := lowerTotalExpr_quaternary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  rw [lowerTotalExpr_lit] at hte; cases hte
  obtain ⟨t_inner, ht_inner, hspec⟩ := insertCoin_zero_empty_tail_spec base htok hd hft htt
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc) tt)
          (.Constant (.Integer 0, .AtomicType .TypeInteger)))
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.compute (.funV (.VBuiltin .InsertCoin []
            (.more .argV (.more .argV (.more .argV (.one .argV))))) ::
          .arg tt ρ :: .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ ::
          .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tc) :=
    fun π ρ => reaches_of_steps 6 rfl
  unfold retainEvalTraceFree
  conv => rhs; unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨t_inner, ht_inner, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vc, hvc⟩ := totalWithFacts_sound PF_hP 64 Γ c htotal.1 hF hd hfc
      (wellSized_of_wellFormed henv) htc
    obtain ⟨bc, rfl⟩ := knownByteString_sound PF_produces 64 Γ c hc hF hd htc hvc
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc) tt)
          (.Constant (.Integer 0, .AtomicType .TypeInteger)))
          (.Constant (.Value [], .AtomicType .TypeValue))))
        (.compute (.funV (.VBuiltin .InsertCoin [.VCon (.ByteString bc)]
            (.more .argV (.more .argV (.one .argV)))) ::
          .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ ::
          .arg (.Constant (.Value [], .AtomicType .TypeValue)) ρ :: π) ρ tt) :=
      reaches_trans (hhead π ρ)
        (reaches_trans (halts_on_stack hvc _) (ret_builtin_partial_arg rfl rfl))
    exact obsRefines_of_reaches hsrc (reaches_refl _) (hspec ρ π bc henv hlen hπ hF)
  · let inner := retainEvalTraceFree base Γ tok emptyValueLit
    let unused : VarId := {
      uid := max base (max (maxUidExpr c) (maxUidExpr inner) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_inner : (freeVars inner).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have hinner' : lowerTotalExpr (unused :: env) inner = some (renameTerm (shiftRename 1) t_inner) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused inner hunused_inner, ht_inner]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) t_inner)) tc, ?_, ?_⟩
    · change lowerTotalExpr env (.Let [(unused, c, false)] inner) = some _
      rw [lowerTotalExpr_let_single, htc, hinner']; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vc hvc
      obtain ⟨bc, rfl⟩ := knownByteString_sound PF_produces 64 Γ c hc hF hd htc hvc
      have hclosedInner := MIR.lowerTotalExpr_closedAt ht_inner
      refine obsRefines_of_reaches (ret_builtin_partial_arg rfl rfl) (reaches_of_steps 1 rfl) ?_
      exact obsRefines_trans (hspec ρ π bc henv hlen hπ hF)
        (obsEq_shift (.VCon (.ByteString bc)) henv hπ hclosedInner).1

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

/-- 6. `LookupCoin c1 t1 (InsertCoin c2 t2 0 v) ⟶ retainEvalTraceFree base Γ v 0`
    when `(c1, t1)` and `(c2, t2)` match via `sameVarOrByteStringLit`,
    `c1`/`t1` are `knownByteString`, and `v` is `knownWellFormedValue`. -/
theorem lookupCoin_insertCoin_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {c1 t1 c2 t2 v : Expr}
    (hc : sameVarOrByteStringLit c1 c2 = true) (ht : sameVarOrByteStringLit t1 t2 = true)
    (hcbs : knownByteString 64 Γ c1 = true) (htbs : knownByteString 64 Γ t1 = true)
    (hwf : knownWellFormedValue 64 Γ v = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .LookupCoin) c1) t1)
        (.App (.App (.App (.App (.Builtin .InsertCoin) c2) t2)
          (.Lit (.Integer 0, .AtomicType .TypeInteger))) v))
      (retainEvalTraceFree base Γ v zeroIntLit) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfv : freshIn env v = true := hfresh.2.2
  obtain ⟨tc1, tt1, tins, htc1, htt1, htins, rfl⟩ := lowerTotalExpr_ternary hlow
  obtain ⟨tc2, tt2, t0, tv, htc2, htt2, ht0, htv, rfl⟩ := lowerTotalExpr_quaternary htins
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  have hprefix : ∀ (π : Stack) (ρ : CekEnv) (bc bt : Moist.Plutus.ByteString),
      Halts ρ tc1 (.VCon (.ByteString bc)) → Halts ρ tt1 (.VCon (.ByteString bt)) →
      Halts ρ tc2 (.VCon (.ByteString bc)) → Halts ρ tt2 (.VCon (.ByteString bt)) →
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .LookupCoin) tc1) tt1)
          (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc2) tt2)
            (.Constant (.Integer 0, .AtomicType .TypeInteger))) tv)))
        (.compute (.funV (.VBuiltin .InsertCoin
            [.VCon (.Integer 0), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) ::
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
    refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨bc, hc1, hc2⟩ := sameVarOrByteStringLit_halts hc hcbs hF hd henv hlen htc1 htc2
    obtain ⟨bt, ht1', ht2'⟩ := sameVarOrByteStringLit_halts ht htbs hF hd henv hlen htt1 htt2
    obtain ⟨vv, hvv⟩ := totalWithFacts_sound PF_hP 64 Γ v htotal.1 hF hd hfv
      (wellSized_of_wellFormed henv) htv
    obtain ⟨entries, rfl, hwfE⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
    obtain ⟨entries', hins, hlook⟩ := eval_lookupCoin_insertCoin_zero bc bt hwfE
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .LookupCoin) tc1) tt1)
          (.Apply (.Apply (.Apply (.Apply (.Builtin .InsertCoin) tc2) tt2)
            (.Constant (.Integer 0, .AtomicType .TypeInteger))) tv)))
        (.ret π (.VCon (.Integer 0))) :=
      reaches_trans (hprefix π ρ bc bt hc1 ht1' hc2 ht2')
        (reaches_trans (halts_on_stack hvv _)
          (reaches_trans (ret_builtin_final rfl rfl hins) (ret_builtin_final rfl rfl hlook)))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Integer 0, .AtomicType .TypeInteger))) tv, ?_, ?_⟩
    · dsimp only [zeroIntLit]; rw [lowerTotalExpr_let_single, htv, lowerTotalExpr_lit]; rfl
    · intro ρ π henv hlen hπ hF
      obtain ⟨bc, hc1, hc2⟩ := sameVarOrByteStringLit_halts hc hcbs hF hd henv hlen htc1 htc2
      obtain ⟨bt, ht1', ht2'⟩ := sameVarOrByteStringLit_halts ht htbs hF hd henv hlen htt1 htt2
      refine obsRefines_of_reaches (hprefix π ρ bc bt hc1 ht1' hc2 ht2') (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vv hvv
      obtain ⟨entries, rfl, hwfE⟩ := knownWellFormedValue_sound PF_hP 64 Γ v hwf hF hd hfv htv hvv
      obtain ⟨entries', hins, hlook⟩ := eval_lookupCoin_insertCoin_zero bc bt hwfE
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .InsertCoin
              [.VCon (.Integer 0), .VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) ::
            .funV (.VBuiltin .LookupCoin
              [.VCon (.ByteString bt), .VCon (.ByteString bc)] (.one .argV)) :: π)
            (.VCon (.Value entries)))
          (.ret π (.VCon (.Integer 0))) :=
        reaches_trans (ret_builtin_final rfl rfl hins) (ret_builtin_final rfl rfl hlook)
      exact obsRefines_of_reaches hfin (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 7. `ValueContains (.Var x) (.Var y) ⟶ true`
    when `x == y && knownNonNegValue 64 Γ (.Var x)`. -/
theorem valueContains_self_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x y : VarId} (hxy : (x == y) = true) (hnn : knownNonNegValue 64 Γ (.Var x) = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .ValueContains) (.Var x)) (.Var y))
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨tx, ty, htx, hty, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some htx
  rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hi] at hty; cases hty
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env x i hi; omega)
  have hhalt : Halts ρ (.Var (i + 1)) w := halts_var_of_lookup hw
  obtain ⟨entries, rfl, hwfE, hnnE⟩ := knownNonNegValue_sound PF_produces 64 Γ (.Var x) hnn hF hd htx hhalt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .ValueContains) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Bool true))) :=
    reaches_trans (reaches_of_steps 4 rfl)
      (reaches_trans (halts_on_stack hhalt _)
        (reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack hhalt _)
            (ret_builtin_final rfl rfl (eval_valueContains_self hwfE hnnE)))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Rewrite, freshness, and walk soundness -/

theorem valueAlgebraRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (valueAlgebraRewrite base Γ x) = true := by
  unfold valueAlgebraRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2 (by simp [freshIn, emptyValueLit])
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2
      · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2
      · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1.1.2
        (retainEvalTraceFree_fresh hG hx.1.2 (by simp [freshIn, zeroIntLit]))
    · split
      · split
        · simp only [freshIn, Bool.and_eq_true] at hx
          exact retainEvalTraceFree_fresh hG hx.2.2 (by simp [freshIn, zeroIntLit])
        · exact hx
      · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1.1.1.2
        (retainEvalTraceFree_fresh hG hx.1.1.2 (by simp [freshIn, emptyValueLit]))
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · exact hx

omit sv in
private theorem isIntLitVal_eq {e : Expr} {v : Int} (h : isIntLitVal e v = true) :
    e = .Lit (.Integer v, .AtomicType .TypeInteger) := by
  unfold isIntLitVal at h
  split at h
  · rename_i actual
    have : actual = v := by simpa using h
    subst this; rfl
  · cases h

omit sv in
private theorem isEmptyValueLit_eq {e : Expr} (h : isEmptyValueLit e = true) :
    e = .Lit (.Value [], .AtomicType .TypeValue) := by
  unfold isEmptyValueLit at h
  split at h
  · rename_i entries
    have : entries = [] := by simpa using h
    subst this; rfl
  · cases h

theorem valueAlgebraRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (valueAlgebraRewrite base Γ x) := by
  unfold valueAlgebraRewrite
  split
  · -- ScaleValue
    rename_i factor v
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isIntLitVal_eq hcond.1]
      exact scaleValue_zero_factRel base hcond.2
    · split
      · rename_i _ hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isIntLitVal_eq hcond.1]
        exact scaleValue_one_factRel hcond.2
      · exact FactRel.refl _ _ _ _
  · -- UnionValue
    rename_i v1 v2
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isEmptyValueLit_eq hcond.1]
      exact unionValue_right_factRel hcond.2
    · split
      · rename_i _ hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isEmptyValueLit_eq hcond.1]
        exact unionValue_left_factRel hcond.2
      · exact FactRel.refl _ _ _ _
  · -- LookupCoin
    rename_i c1 t1 val
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isEmptyValueLit_eq hcond.1.1]
      exact lookupCoin_empty_factRel base hcond.1.2 hcond.2
    · split
      · rename_i c2 t2 amount v _
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          rw [isIntLitVal_eq hcond.1.1.1.1.1.1.1.1.1]
          exact lookupCoin_insertCoin_zero_factRel base
            hcond.1.1.1.1.1.1.1.1.2 hcond.1.1.1.1.1.1.1.2
            hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.1.2
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
  · -- InsertCoin 0 (Value [])
    rename_i c t amount val
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isIntLitVal_eq hcond.1.1.1, isEmptyValueLit_eq hcond.1.1.2]
      exact insertCoin_zero_empty_factRel base hcond.1.2 hcond.2
    · exact FactRel.refl _ _ _ _
  · -- ValueContains x x
    rename_i x' y'
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact valueContains_self_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

omit sv in
theorem valueAlgebraBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (valueAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (valueAlgebraWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (valueAlgebraBindings base Γ bindings).1
          (valueAlgebraWalk base (valueAlgebraBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [valueAlgebraBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [valueAlgebraBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      valueAlgebraBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, valueAlgebraWalk base Γ r) :: Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem valueAlgebraWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (valueAlgebraWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := valueAlgebraBindings_fresh base body
      (fun Γ' env' hG' hf' => valueAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => valueAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, valueAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, valueAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply valueAlgebraRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨valueAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      valueAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact valueAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact valueAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact valueAlgebraWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [valueAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨valueAlgebraWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact valueAlgebraWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [valueAlgebraWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [valueAlgebraWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [valueAlgebraWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [valueAlgebraWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem valueAlgebraBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (valueAlgebraWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (valueAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (valueAlgebraWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (valueAlgebraWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (valueAlgebraBindings base Γ bindings).1
            (valueAlgebraWalk base (valueAlgebraBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [valueAlgebraBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [valueAlgebraBindings.eq_2]
    simp only []
    have ih := valueAlgebraBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, valueAlgebraWalk base Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (valueAlgebraWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem valueAlgebraWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (valueAlgebraWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [valueAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := valueAlgebraBindings_factRel base body
      (fun Γ' => valueAlgebraWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => valueAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => valueAlgebraWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => valueAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [valueAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    exact (valueAlgebraWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
  | .Fix f b, Γ, hmax => by
    rw [valueAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [valueAlgebraWalk.eq_2]
      simp only [maxUidExpr] at hmax
      exact (valueAlgebraWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [valueAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((valueAlgebraWalk_factRel base f Γ (by omega)).app
      (valueAlgebraWalk_factRel base a Γ (by omega))).trans (valueAlgebraRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨valueAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      valueAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [valueAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (valueAlgebraWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [valueAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (valueAlgebraWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [valueAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      valueAlgebraWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [valueAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (valueAlgebraWalk base Γ c) :=
      fun c hc => valueAlgebraWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (valueAlgebraWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [valueAlgebraWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [valueAlgebraWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [valueAlgebraWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [valueAlgebraWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ValueAlgebra

namespace Moist.Verified.ValueAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ValueAlgebra

/-- Pass W2-M1 (`simplifyValueAlgebra`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyValueAlgebra_refines (e : Expr) :
    MIRCtxRefines e (simplifyValueAlgebra e) := by
  unfold simplifyValueAlgebra
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (valueAlgebraWalk_factRel _ _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ValueAlgebra
