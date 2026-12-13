import Lean
import Moist.MIR.Optimize.Advanced.TextAlgebra
import Moist.Verified.ShapesSoundness.Simplify

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of ByteString & String algebraic simplifications (`textAlgebra`)

Proves `textAlgebra_refines : MIRCtxRefines e (textAlgebra e)` for every
`SemVariant`.

`knownString` guarantees a `String` constant on success; `knownByteString`
guarantees a `ByteString` constant; `boundedByteString` guarantees a
`ByteString` constant satisfying `cByteStringOk sv bs = true` (`size ≤ 65536`
under Variant E). Because `UnBData` is excluded from `boundedByteString`,
ByteString identities never drop or bypass Variant E's length check.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines

/-! ## Value predicates and builtin result shapes -/

def StringValue (v : CekValue) : Prop := ∃ s, v = .VCon (.String s)

def ByteStringValue (v : CekValue) : Prop := ∃ bs, v = .VCon (.ByteString bs)

def BoundedStringValue (v : CekValue) : Prop :=
  ∃ s, v = .VCon (.String s) ∧ s.utf8ByteSize ≤ maxBoundByteString

def BoundedByteStringValue (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ cByteStringOk sv bs = true

theorem stringBuiltin_result {b : BuiltinFun} (hb : stringBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : StringValue v := by
  have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp [stringBuiltin] at hb <;> decide
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np h
  rw [← hcs] at hlen
  suffices ∃ s, c = .String s by obtain ⟨s, rfl⟩ := this; exact ⟨s, rfl⟩
  cases b <;> simp [stringBuiltin] at hb
  · rw [show valueArity (expectedArgs .AppendString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .DecodeUtf8) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · split at hc
      · cases hc; exact ⟨_, rfl⟩
      · cases hc
    · cases hc

theorem byteStringBuiltin_result {b : BuiltinFun} (hb : byteStringBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : ByteStringValue v := by
  have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp [byteStringBuiltin] at hb <;> decide
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np h
  rw [← hcs] at hlen
  suffices ∃ bs, c = .ByteString bs by obtain ⟨bs, rfl⟩ := this; exact ⟨bs, rfl⟩
  cases b <;> (try exact absurd hb (by decide))
  · -- AppendByteString
    rw [show valueArity (expectedArgs .AppendByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- ConsByteString
    rw [show valueArity (expectedArgs .ConsByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- SliceByteString
    rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- Sha2_256
    rw [show valueArity (expectedArgs .Sha2_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Sha3_256
    rw [show valueArity (expectedArgs .Sha3_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Blake2b_256
    rw [show valueArity (expectedArgs .Blake2b_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- EncodeUtf8
    rw [show valueArity (expectedArgs .EncodeUtf8) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    exact ⟨_, rfl⟩
  · -- UnBData
    rw [show valueArity (expectedArgs .UnBData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    rename_i d; cases d <;> (try cases hc); exact ⟨_, rfl⟩
  · -- SerializeData
    rw [show valueArity (expectedArgs .SerializeData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    exact ⟨_, rfl⟩
  · -- Bls12_381_G1_compress
    rw [show valueArity (expectedArgs .Bls12_381_G1_compress) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Bls12_381_G2_compress
    rw [show valueArity (expectedArgs .Bls12_381_G2_compress) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Keccak_256
    rw [show valueArity (expectedArgs .Keccak_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Blake2b_224
    rw [show valueArity (expectedArgs .Blake2b_224) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- IntegerToByteString
    rw [show valueArity (expectedArgs .IntegerToByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · cases hc
    · split at hc
      · split at hc
        · cases hc
        · cases hc; exact ⟨_, rfl⟩
      · cases hc
  · -- AndByteString
    rw [show valueArity (expectedArgs .AndByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- OrByteString
    rw [show valueArity (expectedArgs .OrByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- XorByteString
    rw [show valueArity (expectedArgs .XorByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- ComplementByteString
    rw [show valueArity (expectedArgs .ComplementByteString) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- WriteBits
    rw [show valueArity (expectedArgs .WriteBits) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · split at hc
      · split at hc
        · cases hc; exact ⟨_, rfl⟩
        · cases hc
      · cases hc
    · cases hc
  · -- ReplicateByte
    rw [show valueArity (expectedArgs .ReplicateByte) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc <;> cases hc; exact ⟨_, rfl⟩
  · -- ShiftByteString
    rw [show valueArity (expectedArgs .ShiftByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- RotateByteString
    rw [show valueArity (expectedArgs .RotateByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · -- Ripemd_160
    rw [show valueArity (expectedArgs .Ripemd_160) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩

/-! ## Soundness of `knownString`, `knownByteString`, `boundedString`, `boundedByteString` -/

variable {P : List VarId → CekEnv → Expr → CekValue → Prop}

theorem knownString_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → StringValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownString] at h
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
      cases c <;> simp [knownString] at h
      exact ⟨_, rfl⟩
    | App f a =>
      simp only [knownString] at h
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
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        exact stringBuiltin_result hb hlen heval
    | Case s alts =>
      simp only [knownString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result StringValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨s, rfl⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨s, rfl⟩⟩
    | _ => simp [knownString] at h

theorem knownByteString_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → ByteStringValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownByteString] at h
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
      cases c <;> simp [knownByteString] at h
      exact ⟨_, rfl⟩
    | App f a =>
      simp only [knownByteString] at h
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
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        exact byteStringBuiltin_result hb hlen heval
    | Case s alts =>
      simp only [knownByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ByteStringValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨bs, rfl⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨bs, rfl⟩⟩
    | _ => simp [knownByteString] at h

theorem boundedString_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedStringValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [boundedString] at h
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
      cases c <;> simp [boundedString] at h
      exact ⟨_, rfl, h⟩
    | Case s alts =>
      simp only [boundedString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result BoundedStringValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨s, rfl, hs⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨s, rfl, hs⟩⟩
    | _ => simp [boundedString] at h

omit sv in
theorem cByteStringOk_of_size_le (sv' : SemVariant) (bs : ByteArray) (h : bs.size ≤ maxBoundByteString) :
    cByteStringOk sv' bs = true := by
  cases sv'
  · rfl
  · simp [cByteStringOk, SemVariant.ensurable, h]

theorem replicateByte_bounded {byte count : Int} {c : Const}
    (h : evalBuiltinConst .ReplicateByte [.Integer byte, .Integer count] = some c) :
    ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
  · cases h
    rename_i hcond
    refine ⟨_, rfl, ?_⟩
    apply cByteStringOk_of_size_le
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Int.not_lt] at hcond
    simp only [ByteArray.size, Array.size_replicate, maxBoundByteString]
    omega

theorem sliceByteString_bounded {inner : ByteArray} {len start : Int} {c : Const}
    (h : evalBuiltinConst .SliceByteString [.ByteString inner, .Integer len, .Integer start] = some c) :
    ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
    rename_i hcond
    refine ⟨_, rfl, ?_⟩
    cases sv
    · rfl
    · simp only [Bool.and_eq_true] at hcond
      have hok := hcond.2
      simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, maxBoundByteString] at hok ⊢
      have hex : ∀ s e, (inner.extract s e).size ≤ inner.size := fun s e => by
        simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
          ByteArray.emptyWithCapacity]
        omega
      exact Nat.le_trans (hex _ _) hok
  · cases h

theorem boundedByteString_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      boundedByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedByteStringValue sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [boundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [boundedByteString] at h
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
      cases c <;> simp [boundedByteString] at h
      exact ⟨_, rfl, cByteStringOk_of_size_le sv _ h⟩
    | App f a =>
      simp only [boundedByteString, Bool.or_eq_true] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      rcases h with h1 | h2
      · cases hres : resolveHead n Γ f <;> simp [hres] at h1
        rename_i b'
        cases b' <;> simp at h1
        have hwf' := resolveHead_forced_halts n Γ f hres (b := .EncodeUtf8) (rem := .one .argV) rfl
          (hfacts.mono fun _ _ _ _ h => hP _ _ _ _ h) hd htf
        rw [halts_unique hwf hwf'] at rest
        obtain ⟨s, rfl, hs⟩ := boundedString_sound hP n Γ a h1 hfacts hd hta hwa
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
          have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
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
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest'⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := replicateByte_bounded hc
            exact ⟨bs, rfl, hok⟩
          · rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest'⟩⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := sliceByteString_bounded hc
            exact ⟨bs, rfl, hok⟩
    | Case s alts =>
      simp only [boundedByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedByteStringValue sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨bs, rfl, hok⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨bs, rfl, hok⟩⟩
    | _ => simp [boundedByteString] at h

/-! ## Builtin evaluation lemmas for String and ByteString identities -/

section PrivateUnfold

open Lean Meta Elab Tactic in
local elab "delta_suffix " suf:str : tactic => do
  let sufStr := suf.getString
  liftMetaTactic fun mvarId => do
    let tgt ← mvarId.getType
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

omit sv in
private theorem go_lt_self (f : Nat → Nat → ByteArray → ByteArray → Bool)
    (heq : ∀ i len a b, f i len a b =
      if i ≥ len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else f (i + 1) len a b)
    (bs : ByteArray) (len : Nat) : ∀ k i, len - i ≤ k → f i len bs bs = false := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [heq]
    have : i ≥ len := by omega
    simp [this]
  | succ k ih =>
    intro i hi
    rw [heq]
    by_cases hge : i ≥ len
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have h1 : ¬ (bs.get! i < bs.get! i) := Nat.lt_irrefl _
      simp only [h1, ↓reduceIte]
      exact ih (i + 1) (by omega)

omit sv in
private theorem go_le_self (f : Nat → Nat → ByteArray → ByteArray → Bool)
    (heq : ∀ i len a b, f i len a b =
      if i ≥ len then decide (a.size <= b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else f (i + 1) len a b)
    (bs : ByteArray) (len : Nat) : ∀ k i, len - i ≤ k → f i len bs bs = true := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [heq]
    have : i ≥ len := by omega
    simp [this]
  | succ k ih =>
    intro i hi
    rw [heq]
    by_cases hge : i ≥ len
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      have h1 : ¬ (bs.get! i < bs.get! i) := Nat.lt_irrefl _
      simp only [h1, ↓reduceIte]
      exact ih (i + 1) (by omega)

theorem eval_appendString_left (s : String) :
    evalBuiltin .AppendString [.VCon (.String s), .VCon (.String "")] = some (.VCon (.String s)) := by
  rw [show [CekValue.VCon (.String s), .VCon (.String "")] =
      [Const.String s, .String ""].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]

theorem eval_appendString_right (s : String) :
    evalBuiltin .AppendString [.VCon (.String ""), .VCon (.String s)] = some (.VCon (.String s)) := by
  rw [show [CekValue.VCon (.String ""), .VCon (.String s)] =
      [Const.String "", .String s].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp

theorem eval_equalsString_self (s : String) :
    evalBuiltin .EqualsString [.VCon (.String s), .VCon (.String s)] = some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.String s), .VCon (.String s)] =
      [Const.String s, .String s].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp

omit sv in
private theorem byteArray_empty_append (bs : ByteArray) : ByteArray.empty ++ bs = bs := by
  apply ByteArray.ext
  change (bs.copySlice 0 ByteArray.empty 0 bs.size false).data = bs.data
  simp [ByteArray.copySlice, ByteArray.empty, ByteArray.emptyWithCapacity, ByteArray.size]

omit sv in
private theorem byteArray_append_empty (bs : ByteArray) : bs ++ ByteArray.empty = bs := by
  apply ByteArray.ext
  change (ByteArray.empty.copySlice 0 bs bs.size ByteArray.empty.size false).data = bs.data
  simp [ByteArray.copySlice, ByteArray.empty, ByteArray.emptyWithCapacity, ByteArray.size]

private theorem cByteStringOk_empty : cByteStringOk sv ByteArray.empty = true := by
  apply cByteStringOk_of_size_le
  simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, maxBoundByteString]

theorem eval_appendByteString_left (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .AppendByteString [.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString ByteArray.empty)] =
      [Const.ByteString bs, .ByteString ByteArray.empty].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [cByteStringOk_empty, hok]), byteArray_empty_append]
  rfl

theorem eval_appendByteString_right (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .AppendByteString [.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.ByteString ByteArray.empty), .VCon (.ByteString bs)] =
      [Const.ByteString ByteArray.empty, .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [cByteStringOk_empty, hok]), byteArray_append_empty]
  rfl

theorem eval_equalsByteString_self (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .EqualsByteString [.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      [Const.ByteString bs, .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  change Option.map CekValue.VCon (some (Const.Bool (bs.data.isEqv bs.data fun a b => decide (a = b)))) = _
  rw [Array.isEqv_self]
  rfl

theorem eval_lessThanByteString_self (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .LessThanByteString [.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      [Const.ByteString bs, .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  delta_suffix "bsLt"
  dsimp only
  simp only [Option.map_some, Option.some.injEq, CekValue.VCon.injEq, Const.Bool.injEq]
  exact go_lt_self _ (fun i len a b => by rw_private_eq_def "bsLt.go"; rfl) bs _ _ 0 (Nat.le_refl _)

theorem eval_lessThanEqualsByteString_self (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .LessThanEqualsByteString [.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      [Const.ByteString bs, .ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  delta_suffix "bsLe"
  dsimp only
  simp only [Option.map_some, Option.some.injEq, CekValue.VCon.injEq, Const.Bool.injEq]
  exact go_le_self _ (fun i len a b => by rw_private_eq_def "bsLe.go"; rfl) bs _ _ 0 (Nat.le_refl _)

omit sv in
private theorem nat_shift6_or (a b : Nat) (hb : b < 64) : (a <<< 6) ||| b = 64 * a + b := by
  apply Nat.eq_of_testBit_eq
  intro j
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
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  cases decide (j ≥ 6) <;> simp

omit sv in
private theorem nat_shift12_or_shift6 (a b c : Nat) (hb : b < 64) (hc : c < 64) :
    (a <<< 12) ||| (b <<< 6) ||| c = 4096 * a + 64 * b + c := by
  rw [show (12 : Nat) = 6 + 6 by rfl, nat_shiftLeft_add, nat_or_shift6,
      nat_shift6_or (a <<< 6 ||| b) c hc, nat_shift6_or a b hb]
  omega

omit sv in
private theorem nat_shift18_or_shift12_or_shift6 (a b c d : Nat) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    (a <<< 18) ||| (b <<< 12) ||| (c <<< 6) ||| d = 262144 * a + 4096 * b + 64 * c + d := by
  have h1 : (a <<< 18) ||| (b <<< 12) ||| (c <<< 6) = ((a <<< 12) ||| (b <<< 6) ||| c) <<< 6 := by
    rw [show (18 : Nat) = 12 + 6 by rfl, show (12 : Nat) = 6 + 6 by rfl,
        nat_shiftLeft_add a 12 6, nat_shiftLeft_add b 6 6,
        nat_or_shift6 (a <<< (6 + 6)) (b <<< 6), nat_or_shift6]
  rw [h1, nat_shift6_or _ d hd, nat_shift12_or_shift6 a b c hb hc]
  omega

omit sv in private theorem u8_lt128_mask128 : ∀ k : Fin 128, (UInt8.ofNat k.1 &&& 128 == 0) = true := by decide
omit sv in private theorem u8_192_mask128 : ∀ k : Fin 32, (UInt8.ofNat (k.1 + 192) &&& 128 == 0) = false := by decide
omit sv in private theorem u8_192_mask224 : ∀ k : Fin 32, (UInt8.ofNat (k.1 + 192) &&& 224 == 192) = true := by decide
omit sv in private theorem u8_192_mask31 : ∀ k : Fin 32, (UInt8.ofNat (k.1 + 192) &&& 31).toUInt32 = UInt32.ofNat k.1 := by decide
omit sv in private theorem u8_224_mask128 : ∀ k : Fin 16, (UInt8.ofNat (k.1 + 224) &&& 128 == 0) = false := by decide
omit sv in private theorem u8_224_mask224 : ∀ k : Fin 16, (UInt8.ofNat (k.1 + 224) &&& 224 == 192) = false := by decide
omit sv in private theorem u8_224_mask240 : ∀ k : Fin 16, (UInt8.ofNat (k.1 + 224) &&& 240 == 224) = true := by decide
omit sv in private theorem u8_224_mask15 : ∀ k : Fin 16, (UInt8.ofNat (k.1 + 224) &&& 15).toUInt32 = UInt32.ofNat k.1 := by decide
omit sv in private theorem u8_240_mask128 : ∀ k : Fin 8, (UInt8.ofNat (k.1 + 240) &&& 128 == 0) = false := by decide
omit sv in private theorem u8_240_mask224 : ∀ k : Fin 8, (UInt8.ofNat (k.1 + 240) &&& 224 == 192) = false := by decide
omit sv in private theorem u8_240_mask240 : ∀ k : Fin 8, (UInt8.ofNat (k.1 + 240) &&& 240 == 224) = false := by decide
omit sv in private theorem u8_240_mask248 : ∀ k : Fin 8, (UInt8.ofNat (k.1 + 240) &&& 248 == 240) = true := by decide
omit sv in private theorem u8_240_mask7 : ∀ k : Fin 8, (UInt8.ofNat (k.1 + 240) &&& 7).toUInt32 = UInt32.ofNat k.1 := by decide
omit sv in private theorem u8_128_mask192 : ∀ k : Fin 64, (UInt8.ofNat (k.1 + 128) &&& 192 == 128) = true := by decide
omit sv in private theorem u8_128_mask63 : ∀ k : Fin 64, (UInt8.ofNat (k.1 + 128) &&& 63).toUInt32 = UInt32.ofNat k.1 := by decide

omit sv in
private theorem getElem?_byteArray_append (pfx mid sfx : List UInt8) (j : Nat) (hj : j < mid.length) :
    (ByteArray.mk ⟨pfx ++ mid ++ sfx⟩)[pfx.length + j]? = some mid[j] := by
  have h1 : pfx.length + j < (pfx ++ mid ++ sfx).length := by simp; omega
  change (Array.mk (pfx ++ mid ++ sfx))[pfx.length + j]? = some mid[j]
  rw [Array.getElem?_eq_getElem h1]
  congr 1
  simp [List.getElem_append_right (by omega : pfx.length ≤ pfx.length + j),
        List.getElem_append_left (by omega : j < mid.length)]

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
private theorem u32_shift18_or_shift12_or_shift6 (a b c d : Nat) (ha : a < 8) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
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
private theorem utf8DecodeChar?_encodeChar (c : Char) (pfx sfx : List UInt8) :
    String.utf8DecodeChar? ⟨⟨pfx ++ String.utf8EncodeChar c ++ sfx⟩⟩ pfx.length = some c := by
  have hvalid := c.valid
  have hlt : c.val.toNat < 1114112 := by
    rcases hvalid with h | ⟨_, h⟩ <;> omega
  have hu : UInt32.ofNat c.val.toNat = c.val := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat c.val.toNat).toNat = c.val.toNat
    simp
  unfold String.utf8EncodeChar
  dsimp only
  split
  · rename_i h127
    have hg0 := getElem?_byteArray_append pfx [UInt8.ofNat c.val.toNat] sfx 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hg0
    unfold String.utf8DecodeChar?
    simp only [hg0, Bind.bind, Option.bind]
    rw [if_pos (u8_lt128_mask128 ⟨c.val.toNat, by omega⟩)]
    congr 1
    apply Char.ext
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat c.val.toNat).toUInt32.toNat = c.val.toNat
    simp [UInt8.toUInt32, Nat.mod_eq_of_lt (by omega : c.val.toNat < 256)]
  · split
    · rename_i h127 h2047
      have hg0 := getElem?_byteArray_append pfx
        [UInt8.ofNat (c.val.toNat / 64 % 32 + 192), UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 0 (by simp)
      have hg1 := getElem?_byteArray_append pfx
        [UInt8.ofNat (c.val.toNat / 64 % 32 + 192), UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 1 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1
      unfold String.utf8DecodeChar?
      simp only [hg0, hg1, Bind.bind, Option.bind]
      have hk0 : c.val.toNat / 64 % 32 < 32 := Nat.mod_lt _ (by decide)
      have hk1 : c.val.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
      have hr_eq : UInt32.ofNat (c.val.toNat / 64 % 32) <<< 6 ||| UInt32.ofNat (c.val.toNat % 64) = c.val := by
        rw [u32_shift6_or _ _ hk0 hk1, Nat.mod_eq_of_lt (by omega : c.val.toNat / 64 < 32),
            show 64 * (c.val.toNat / 64) + c.val.toNat % 64 = c.val.toNat by omega, hu]
      have hr1 : (128 : UInt32) ≤ c.val := by change (128 : Nat) ≤ c.val.toNat; omega
      have hr2 : c.val < (55296 : UInt32) := by change c.val.toNat < 55296; omega
      simp only [u8_192_mask128 ⟨_, hk0⟩, u8_192_mask224 ⟨_, hk0⟩,
        u8_128_mask192 ⟨_, hk1⟩, guard, Pure.pure,
        u8_192_mask31 ⟨_, hk0⟩, u8_128_mask63 ⟨_, hk1⟩,
        hr_eq, hr1, hr2, ↓reduceIte, Bool.false_eq_true]
      rfl
    · split
      · rename_i h127 h2047 h65535
        have hg0 := getElem?_byteArray_append pfx
          [UInt8.ofNat (c.val.toNat / 4096 % 16 + 224), UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
            UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 0 (by simp)
        have hg1 := getElem?_byteArray_append pfx
          [UInt8.ofNat (c.val.toNat / 4096 % 16 + 224), UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
            UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 1 (by simp)
        have hg2 := getElem?_byteArray_append pfx
          [UInt8.ofNat (c.val.toNat / 4096 % 16 + 224), UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
            UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 2 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hg2
        unfold String.utf8DecodeChar?
        simp only [hg0, hg1, hg2, Bind.bind, Option.bind]
        have hk0 : c.val.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
        have hk1 : c.val.toNat / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
        have hk2 : c.val.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
        have hr_eq : UInt32.ofNat (c.val.toNat / 4096 % 16) <<< 12 |||
            UInt32.ofNat (c.val.toNat / 64 % 64) <<< 6 ||| UInt32.ofNat (c.val.toNat % 64) = c.val := by
          rw [u32_shift12_or_shift6 _ _ _ hk0 hk1 hk2,
              Nat.mod_eq_of_lt (by omega : c.val.toNat / 4096 < 16),
              show 4096 * (c.val.toNat / 4096) + 64 * (c.val.toNat / 64 % 64) + c.val.toNat % 64 =
                c.val.toNat by omega, hu]
        have hr1 : (2048 : UInt32) ≤ c.val := by change (2048 : Nat) ≤ c.val.toNat; omega
        have hr2 : c.val < (55296 : UInt32) ∨ (57343 : UInt32) < c.val ∧ c.val < (1114112 : UInt32) := by
          simpa [UInt32.isValidChar] using hvalid
        simp only [u8_224_mask128 ⟨_, hk0⟩, u8_224_mask224 ⟨_, hk0⟩, u8_224_mask240 ⟨_, hk0⟩,
          u8_128_mask192 ⟨_, hk1⟩, u8_128_mask192 ⟨_, hk2⟩, Bool.and_self,
          guard, Pure.pure,
          u8_224_mask15 ⟨_, hk0⟩, u8_128_mask63 ⟨_, hk1⟩, u8_128_mask63 ⟨_, hk2⟩,
          hr_eq, hr1, hr2, ↓reduceIte, Bool.false_eq_true]
        rfl
      · rename_i h127 h2047 h65535
        have hg0 := getElem?_byteArray_append pfx
          [UInt8.ofNat (c.val.toNat / 262144 % 8 + 240), UInt8.ofNat (c.val.toNat / 4096 % 64 + 128),
            UInt8.ofNat (c.val.toNat / 64 % 64 + 128), UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 0 (by simp)
        have hg1 := getElem?_byteArray_append pfx
          [UInt8.ofNat (c.val.toNat / 262144 % 8 + 240), UInt8.ofNat (c.val.toNat / 4096 % 64 + 128),
            UInt8.ofNat (c.val.toNat / 64 % 64 + 128), UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 1 (by simp)
        have hg2 := getElem?_byteArray_append pfx
          [UInt8.ofNat (c.val.toNat / 262144 % 8 + 240), UInt8.ofNat (c.val.toNat / 4096 % 64 + 128),
            UInt8.ofNat (c.val.toNat / 64 % 64 + 128), UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 2 (by simp)
        have hg3 := getElem?_byteArray_append pfx
          [UInt8.ofNat (c.val.toNat / 262144 % 8 + 240), UInt8.ofNat (c.val.toNat / 4096 % 64 + 128),
            UInt8.ofNat (c.val.toNat / 64 % 64 + 128), UInt8.ofNat (c.val.toNat % 64 + 128)] sfx 3 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hg2 hg3
        unfold String.utf8DecodeChar?
        simp only [hg0, hg1, hg2, hg3, Bind.bind, Option.bind]
        have hk0 : c.val.toNat / 262144 % 8 < 8 := Nat.mod_lt _ (by decide)
        have hk1 : c.val.toNat / 4096 % 64 < 64 := Nat.mod_lt _ (by decide)
        have hk2 : c.val.toNat / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
        have hk3 : c.val.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
        have hr_eq : UInt32.ofNat (c.val.toNat / 262144 % 8) <<< 18 |||
            UInt32.ofNat (c.val.toNat / 4096 % 64) <<< 12 |||
            UInt32.ofNat (c.val.toNat / 64 % 64) <<< 6 ||| UInt32.ofNat (c.val.toNat % 64) = c.val := by
          rw [u32_shift18_or_shift12_or_shift6 _ _ _ _ hk0 hk1 hk2 hk3,
              Nat.mod_eq_of_lt (by omega : c.val.toNat / 262144 < 8),
              show 262144 * (c.val.toNat / 262144) + 4096 * (c.val.toNat / 4096 % 64) +
                64 * (c.val.toNat / 64 % 64) + c.val.toNat % 64 = c.val.toNat by omega, hu]
        have hr2 : (65536 : UInt32) ≤ c.val ∧ c.val < (1114112 : UInt32) := by
          constructor
          · change (65536 : Nat) ≤ c.val.toNat; omega
          · change c.val.toNat < 1114112; exact hlt
        simp only [u8_240_mask128 ⟨_, hk0⟩, u8_240_mask224 ⟨_, hk0⟩, u8_240_mask240 ⟨_, hk0⟩,
          u8_240_mask248 ⟨_, hk0⟩, u8_128_mask192 ⟨_, hk1⟩, u8_128_mask192 ⟨_, hk2⟩,
          u8_128_mask192 ⟨_, hk3⟩, Bool.and_self, guard, Pure.pure,
          u8_240_mask7 ⟨_, hk0⟩, u8_128_mask63 ⟨_, hk1⟩, u8_128_mask63 ⟨_, hk2⟩, u8_128_mask63 ⟨_, hk3⟩,
          hr_eq, hr2, ↓reduceIte, Bool.false_eq_true]
        rfl

omit sv in
theorem validateUTF8_toUTF8 (s : String) : String.validateUTF8 s.toUTF8 = true := by
  unfold String.validateUTF8 String.toUTF8
  suffices h : ∀ (cs : List Char) (pfx : List UInt8),
      (∀ f : ByteArray → Nat → Option Unit,
        (∀ a i, f a i = if i < a.size then (do let c ← String.utf8DecodeChar? a i; f a (i + c.utf8Size)) else pure ()) →
        (f ⟨⟨pfx ++ cs.flatMap String.utf8EncodeChar⟩⟩ pfx.length).isSome = true) by
    exact h s.data [] _ (fun a i => by rw_private_eq_def "validateUTF8.loop"; rfl)
  intro cs
  induction cs with
  | nil =>
    intro pfx f hf
    rw [hf]
    simp [ByteArray.size]
  | cons c cs ih =>
    intro pfx f hf
    rw [hf]
    have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
    have hlen : (String.utf8EncodeChar c).length = c.utf8Size := String.length_utf8EncodeChar c
    have hlt : pfx.length < (ByteArray.mk ⟨pfx ++ (c :: cs).flatMap String.utf8EncodeChar⟩).size := by
      simp [ByteArray.size, List.flatMap_cons]; omega
    rw [if_pos hlt]
    have heq : pfx ++ (c :: cs).flatMap String.utf8EncodeChar =
        pfx ++ String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [heq, utf8DecodeChar?_encodeChar]
    simp only [Bind.bind, Option.bind]
    have ih' := ih (pfx ++ String.utf8EncodeChar c) f hf
    simp only [List.length_append, hlen] at ih'
    simpa [List.append_assoc] using ih'

omit sv in
theorem fromUTF8_toUTF8 (s : String) (h : String.validateUTF8 s.toUTF8 = true) :
    String.fromUTF8 s.toUTF8 h = s := by
  unfold String.fromUTF8 String.toUTF8
  have hs_eq : s = String.mk ("".data ++ s.data) := by simp
  rw [hs_eq]
  suffices hmain : ∀ (cs : List Char) (pfx : List UInt8) (acc : String),
      (∀ f : ByteArray → Nat → String → String,
        (∀ a i acc, f a i acc = if i < a.size then
          let c := (String.utf8DecodeChar? a i).getD default
          f a (i + c.utf8Size) (acc.push c) else acc) →
        f ⟨⟨pfx ++ cs.flatMap String.utf8EncodeChar⟩⟩ pfx.length acc = ⟨acc.data ++ cs⟩) by
    exact hmain s.data [] "" _ (fun a i acc => by rw_private_eq_def "fromUTF8.loop"; rfl)
  intro cs
  induction cs with
  | nil =>
    intro pfx acc f hf
    rw [hf]
    simp [ByteArray.size]
  | cons c cs ih =>
    intro pfx acc f hf
    rw [hf]
    have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
    have hlen : (String.utf8EncodeChar c).length = c.utf8Size := String.length_utf8EncodeChar c
    have hlt : pfx.length < (ByteArray.mk ⟨pfx ++ (c :: cs).flatMap String.utf8EncodeChar⟩).size := by
      simp [ByteArray.size, List.flatMap_cons]; omega
    rw [if_pos hlt]
    have heq : pfx ++ (c :: cs).flatMap String.utf8EncodeChar =
        pfx ++ String.utf8EncodeChar c ++ cs.flatMap String.utf8EncodeChar := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [heq, utf8DecodeChar?_encodeChar]
    dsimp only [Option.getD]
    have ih' := ih (pfx ++ String.utf8EncodeChar c) (acc.push c) f hf
    simp only [List.length_append, hlen] at ih'
    have hpush : (acc.push c).data = acc.data ++ [c] := by simp [String.push]
    rw [hpush, List.append_assoc] at ih'
    simpa [List.append_assoc] using ih'

theorem eval_encodeUtf8 (s : String) :
    evalBuiltin .EncodeUtf8 [.VCon (.String s)] = some (.VCon (.ByteString s.toUTF8)) := by
  rw [show [CekValue.VCon (.String s)] = [Const.String s].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_decodeUtf8_encodeUtf8 (s : String) (hs : s.utf8ByteSize ≤ maxBoundByteString) :
    evalBuiltin .DecodeUtf8 [.VCon (.ByteString s.toUTF8)] = some (.VCon (.String s)) := by
  rw [show [CekValue.VCon (.ByteString s.toUTF8)] = [Const.ByteString s.toUTF8].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hok : cByteStringOk sv s.toUTF8 = true := by
    apply cByteStringOk_of_size_le
    rw [String.size_toUTF8]
    exact hs
  have hval : String.validateUTF8 s.toUTF8 = true := validateUTF8_toUTF8 s
  rw [if_pos hok, dif_pos hval, fromUTF8_toUTF8 s hval]
  rfl

end PrivateUnfold

/-! ## `FactRel` lemmas for String & ByteString identities -/

theorem bin_left_lit_reaches {b : BuiltinFun} (hb : binaryInteger b) (π : Stack) (ρ : CekEnv)
    (c : Const) (ty : BuiltinType) (t₂ : Term) :
    Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant (c, ty))) t₂))
      (.compute (.funV (.VBuiltin b [.VCon c] (.one .argV)) :: π) ρ t₂) :=
  reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ t₂))
    (reaches_trans (halts_on_stack (halts_constant_of _ _) _) (reaches_of_steps 2 (bin_mid hb π ρ t₂ _)))

theorem bin_right_lit_finish {b : BuiltinFun} (hb : binaryInteger b) {π : Stack} {ρ : CekEnv}
    {c : Const} {ty : BuiltinType} {vf r : CekValue}
    (h : evalBuiltin b [.VCon c, vf] = some r) :
    Reaches (.ret (.funV (.VBuiltin b [] (expectedArgs b)) ::
        .arg (.Constant (c, ty)) ρ :: π) vf) (.ret π r) :=
  reaches_trans (reaches_of_steps 2 (bin_mid hb π ρ _ vf))
    (reaches_trans (halts_on_stack (halts_constant_of _ _) _) (reaches_of_steps 1 (bin_final h)))

theorem left_emptyString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e₂ : Expr}
    (hknown : knownString 64 Γ e₂ = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendString) (.Lit (.String "", .AtomicType .TypeString))) e₂) e₂ := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht₁; cases ht₁
  refine ⟨t₂, ht₂, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches
    (bin_left_lit_reaches (b := .AppendString) rfl π ρ (.String "") (.AtomicType .TypeString) t₂)
    (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨s, rfl⟩ := knownString_sound PF_produces 64 Γ e₂ hknown hF hd ht₂ hv
  exact obsRefines_of_reaches (reaches_of_steps 1 (bin_final (eval_appendString_left s)))
    (reaches_refl _) (obsRefines_refl _)

theorem right_emptyString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e₁ : Expr}
    (hknown : knownString 64 Γ e₁ = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendString) e₁) (.Lit (.String "", .AtomicType .TypeString))) e₁ := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht₂; cases ht₂
  refine ⟨t₁, ht₁, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 4 (bin_head .AppendString π ρ t₁ _))
    (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨s, rfl⟩ := knownString_sound PF_produces 64 Γ e₁ hknown hF hd ht₁ hv
  exact obsRefines_of_reaches
    (bin_right_lit_finish (b := .AppendString) rfl (eval_appendString_right s))
    (reaches_refl _) (obsRefines_refl _)

theorem left_emptyByteString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e₂ : Expr}
    (hbounded : boundedByteString 64 Γ e₂ = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendByteString)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) e₂) e₂ := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht₁; cases ht₁
  refine ⟨t₂, ht₂, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches
    (bin_left_lit_reaches (b := .AppendByteString) rfl π ρ
      (.ByteString ByteArray.empty) (.AtomicType .TypeByteString) t₂)
    (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ e₂ hbounded hF hd ht₂ hv
  exact obsRefines_of_reaches (reaches_of_steps 1 (bin_final (eval_appendByteString_left bs hok)))
    (reaches_refl _) (obsRefines_refl _)

theorem right_emptyByteString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {e₁ : Expr}
    (hbounded : boundedByteString 64 Γ e₁ = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendByteString) e₁)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) e₁ := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht₂; cases ht₂
  refine ⟨t₁, ht₁, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 4 (bin_head .AppendByteString π ρ t₁ _))
    (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ e₁ hbounded hF hd ht₁ hv
  exact obsRefines_of_reaches
    (bin_right_lit_finish (b := .AppendByteString) rfl (eval_appendByteString_right bs hok))
    (reaches_refl _) (obsRefines_refl _)

theorem self_string_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {l r : VarId}
    (hlr : (l == r) = true) (hknown : knownString 64 Γ (.Var l) = true) :
    FactRel G PF Γ (.App (.App (.Builtin .EqualsString) (.Var l)) (.Var r))
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some ht₁
  rw [lowerTotalExpr_var, ← envLookupT_congr hlr, hi] at ht₂; cases ht₂
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env l i hi; omega)
  obtain ⟨s, rfl⟩ := knownString_sound PF_produces 64 Γ (.Var l) hknown hF hd ht₁ (halts_var_of_lookup hw)
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Bool true))) :=
    reaches_trans (reaches_of_steps 4 (bin_head .EqualsString π ρ _ _))
      (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
        (reaches_trans (reaches_of_steps 2 (bin_mid (b := .EqualsString) rfl π ρ _ _))
          (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
            (reaches_of_steps 1 (bin_final (eval_equalsString_self s))))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem self_bytestring_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {l r : VarId} {res : Bool}
    (hb : binaryInteger b) (hlr : (l == r) = true)
    (hbounded : boundedByteString 64 Γ (.Var l) = true)
    (hop : ∀ bs, cByteStringOk sv bs = true →
      evalBuiltin b [.VCon (.ByteString bs), .VCon (.ByteString bs)] = some (.VCon (.Bool res))) :
    FactRel G PF Γ (.App (.App (.Builtin b) (.Var l)) (.Var r))
      (.Lit (.Bool res, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some ht₁
  rw [lowerTotalExpr_var, ← envLookupT_congr hlr, hi] at ht₂; cases ht₂
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env l i hi; omega)
  obtain ⟨bs, rfl, hok⟩ :=
    boundedByteString_sound PF_produces 64 Γ (.Var l) hbounded hF hd ht₁ (halts_var_of_lookup hw)
  have hsrc : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Bool res))) :=
    reaches_trans (reaches_of_steps 4 (bin_head b π ρ _ _))
      (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
        (reaches_trans (reaches_of_steps 2 (bin_mid hb π ρ _ _))
          (reaches_trans (halts_on_stack (halts_var_of_lookup hw) _)
            (reaches_of_steps 1 (bin_final (hop bs hok))))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## `DecodeUtf8 (EncodeUtf8 s)` round-trip rules -/

theorem decodeUtf8_encodeUtf8_app_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {encFn s : Expr} (henc : resolveHead 64 Γ encFn = .Builtin .EncodeUtf8)
    (hbounded : boundedString 64 Γ s = true) :
    FactRel G PF Γ (.App (.Builtin .DecodeUtf8) (.App encFn s)) s := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tdec, tapp, htdec, htapp, rfl⟩ := lowerTotalExpr_app_some hlow
  rw [lowerTotalExpr_builtin] at htdec; cases htdec
  obtain ⟨tenc, ts, htenc, hts, rfl⟩ := lowerTotalExpr_app_some htapp
  refine ⟨ts, hts, ?_⟩
  intro ρ π henv hlen hπ hF
  have hwf := resolveHead_forced_halts 64 Γ encFn henc (b := .EncodeUtf8) (rem := .one .argV) rfl
    (hF.mono PF_produces) hd htenc
  have hhead : ExpectedArgs.head (.one .argV) = .argV := rfl
  have htail : ExpectedArgs.tail (.one .argV) = none := rfl
  have h4 : steps 4 (.compute π ρ (.Apply (.Builtin .DecodeUtf8) (.Apply tenc ts))) =
      .compute (.arg ts ρ :: .funV (.VBuiltin .DecodeUtf8 [] (.one .argV)) :: π) ρ tenc := by
    simp [steps, step, show expectedArgs .DecodeUtf8 = .one .argV from rfl]
  have hreach : Reaches
      (.compute π ρ (.Apply (.Builtin .DecodeUtf8) (.Apply tenc ts)))
      (.compute (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
        .funV (.VBuiltin .DecodeUtf8 [] (.one .argV)) :: π) ρ ts) :=
    reaches_trans (reaches_of_steps 4 h4)
      (reaches_trans (halts_on_stack hwf _) (reaches_of_steps 1 rfl))
  refine obsRefines_of_reaches hreach (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨str, rfl, hstr⟩ := boundedString_sound PF_produces 64 Γ s hbounded hF hd hts hv
  have hs1 : step (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
        .funV (.VBuiltin .DecodeUtf8 [] (.one .argV)) :: π) (.VCon (.String str))) =
      .ret (.funV (.VBuiltin .DecodeUtf8 [] (.one .argV)) :: π) (.VCon (.ByteString str.toUTF8)) := by
    simp [step, hhead, htail, eval_encodeUtf8]
  have hs2 : step (.ret (.funV (.VBuiltin .DecodeUtf8 [] (.one .argV)) :: π)
        (.VCon (.ByteString str.toUTF8))) =
      .ret π (.VCon (.String str)) := by
    simp [step, hhead, htail, eval_decodeUtf8_encodeUtf8 str hstr]
  have hsrc : Reaches
      (.ret (.funV (.VBuiltin .EncodeUtf8 [] (.one .argV)) ::
        .funV (.VBuiltin .DecodeUtf8 [] (.one .argV)) :: π) (.VCon (.String str)))
      (.ret π (.VCon (.String str))) :=
    reaches_trans (reaches_of_steps 1 hs1) (reaches_of_steps 1 hs2)
  exact obsRefines_of_reaches hsrc (reaches_refl _) (obsRefines_refl _)

theorem roundTrip_DecodeUtf8_EncodeUtf8 {vo wc : CekValue} (hq : BoundedStringValue vo)
    (h : evalBuiltin .EncodeUtf8 [vo] = some wc) : evalBuiltin .DecodeUtf8 [wc] = some vo := by
  obtain ⟨str, rfl, hstr⟩ := hq
  rw [eval_encodeUtf8] at h; cases h
  exact eval_decodeUtf8_encodeUtf8 str hstr

theorem decodeUtf8_encodeUtf8_var_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {bs original : VarId}
    (hres : resolveHead 64 Γ (.Var bs) = .App (.Builtin .EncodeUtf8) (.Var original))
    (hbounded : boundedString 64 Γ (.Var original) = true) :
    FactRel G PF Γ (.App (.Builtin .DecodeUtf8) (.Var bs)) (.Var original) :=
  roundTrip_shape_factRel hres rfl rfl
    (fun hF hd hl hv => boundedString_sound PF_produces 64 Γ _ hbounded hF hd hl hv)
    (fun _ _ hq h => roundTrip_DecodeUtf8_EncodeUtf8 hq h)

theorem resolveHead_encodeUtf8_lit (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {str : String} {ty : BuiltinType}
      {env : List VarId} {ρ : CekEnv} {t : Term} {w : CekValue},
      resolveHead n Γ e = .App (.Builtin .EncodeUtf8) (.Lit (.String str, ty)) →
      FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t w → w = .VCon (.ByteString str.toUTF8) := by
  intro n
  induction n with
  | zero =>
    intro Γ e str ty env ρ t w h _ _ hlow hw
    rw [resolveHead_zero] at h; subst h
    obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
    rw [lowerTotalExpr_builtin] at htf; cases htf
    rw [lowerTotalExpr_lit] at hta; cases hta
    have hhead : ExpectedArgs.head (.one .argV) = .argV := rfl
    have htail : ExpectedArgs.tail (.one .argV) = none := rfl
    have h6 : steps 6 (.compute [] ρ (.Apply (.Builtin .EncodeUtf8) (.Constant (.String str, ty)))) =
        .halt (.VCon (.ByteString str.toUTF8)) := by
      simp [steps, step, show expectedArgs .EncodeUtf8 = .one .argV from rfl, hhead, htail,
        eval_encodeUtf8]
    exact halts_unique hw ⟨6, h6⟩
  | succ n ih =>
    intro Γ e str ty env ρ t w h hfacts hd hlow hw
    cases e with
    | Var x =>
      rw [resolveHead_var] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hw
        obtain ⟨t', ht', hw'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 h hfacts' hd' ht' hw'
    | App f a =>
      rw [resolveHead_app] at h
      simp only [Expr.App.injEq] at h
      obtain ⟨hf, rfl⟩ := h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      rw [lowerTotalExpr_lit] at hta; cases hta
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hw
      have hwf' := resolveHead_forced_halts n Γ f hf (b := .EncodeUtf8) (rem := .one .argV) rfl
        (hfacts.mono fun _ _ _ _ hp => hP _ _ _ _ hp) hd htf
      rw [halts_unique hwf hwf', halts_constant hwa] at rest
      rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
      · cases imp
      · cases heq
        rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
        · cases ht
        · rw [eval_encodeUtf8] at heval; cases heval; rfl
    | Force _ => rw [resolveHead_force] at h; cases h
    | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ =>
      simp [resolveHead] at h

theorem decodeUtf8_encodeUtf8_lit_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {bs : VarId} {str : String} {ty : BuiltinType}
    (hres : resolveHead 64 Γ (.Var bs) = .App (.Builtin .EncodeUtf8) (.Lit (.String str, ty)))
    (hstr : str.utf8ByteSize ≤ maxBoundByteString) :
    FactRel G PF Γ (.App (.Builtin .DecodeUtf8) (.Var bs)) (.Lit (.String str, ty)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tdec, tbs, htdec, htbs, rfl⟩ := lowerTotalExpr_app_some hlow
  rw [lowerTotalExpr_builtin] at htdec; cases htdec
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some htbs
  refine ⟨.Constant (.String str, ty), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env bs i hi; omega)
  have hval := resolveHead_encodeUtf8_lit PF_produces 64 Γ (.Var bs) hres hF hd
    (by rw [lowerTotalExpr_var, hi]; rfl) (halts_var_of_lookup hw)
  subst hval
  have hhead : ExpectedArgs.head (.one .argV) = .argV := rfl
  have htail : ExpectedArgs.tail (.one .argV) = none := rfl
  have hsrc : Reaches (.compute π ρ (.Apply (.Builtin .DecodeUtf8) (.Var (i + 1))))
      (.ret π (.VCon (.String str))) := by
    have h4 : steps 4 (.compute π ρ (.Apply (.Builtin .DecodeUtf8) (.Var (i + 1)))) =
        .ret (.funV (.VBuiltin .DecodeUtf8 [] (.one .argV)) :: π) (.VCon (.ByteString str.toUTF8)) := by
      simp [steps, step, hw, show expectedArgs .DecodeUtf8 = .one .argV from rfl]
    refine reaches_trans (reaches_of_steps 4 h4) ⟨1, ?_⟩
    simp [steps, step, hhead, htail, eval_decodeUtf8_encodeUtf8 str hstr]
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Soundness and freshness of `textIdentity` and `textWalk` -/

omit sv in
theorem isEmptyStringLiteral_eq {e : Expr} (h : isEmptyStringLiteral e = true) :
    e = .Lit (.String "", .AtomicType .TypeString) := by
  unfold isEmptyStringLiteral at h
  split at h
  · rename_i s
    have hs : s = "" := by
      cases s with | mk cs =>
        cases cs with
        | nil => rfl
        | cons c cs =>
          simp only [String.isEmpty, String.endPos, String.utf8ByteSize, String.utf8ByteSize.go,
            BEq.beq, decide_eq_true_eq] at h
          have h' := congrArg String.Pos.byteIdx h
          change String.utf8ByteSize.go cs + c.utf8Size = 0 at h'
          have := Char.utf8Size_pos c
          omega
    subst hs; rfl
  · cases h

omit sv in
theorem isEmptyByteStringLiteral_eq {e : Expr} (h : isEmptyByteStringLiteral e = true) :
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

theorem textIdentity_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x y : Expr}
    (h : textIdentity Γ x = some y) : FactRel G PF Γ x y := by
  unfold textIdentity at h
  split at h
  · rename_i inner
    split at h
    · rename_i encFn s
      split at h
      · rename_i henc
        split at h
        · rename_i hbounded
          cases h
          exact decodeUtf8_encodeUtf8_app_factRel henc hbounded
        · cases h
      · cases h
    · rename_i bs
      split at h
      · rename_i original hres
        split at h
        · rename_i hbounded
          cases h
          exact decodeUtf8_encodeUtf8_var_factRel hres hbounded
        · cases h
      · rename_i str ty hres
        split at h
        · rename_i hbounded
          cases h
          have hstr : str.utf8ByteSize ≤ maxBoundByteString := by
            simpa [boundedString] using hbounded
          exact decodeUtf8_encodeUtf8_lit_factRel hres hstr
        · cases h
      · cases h
    · cases h
  · rename_i b first second
    split at h
    · -- AppendString
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        cases h
        rw [isEmptyStringLiteral_eq hcond.1]
        exact left_emptyString_factRel hcond.2
      · split at h
        · rename_i _ hcond
          simp only [Bool.and_eq_true] at hcond
          cases h
          rw [isEmptyStringLiteral_eq hcond.1]
          exact right_emptyString_factRel hcond.2
        · cases h
    · -- EqualsString
      split at h
      · rename_i l r
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          cases h
          exact self_string_factRel hcond.1 hcond.2
        · cases h
      · cases h
    · -- AppendByteString
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        cases h
        rw [isEmptyByteStringLiteral_eq hcond.1]
        exact left_emptyByteString_factRel hcond.2
      · split at h
        · rename_i _ hcond
          simp only [Bool.and_eq_true] at hcond
          cases h
          rw [isEmptyByteStringLiteral_eq hcond.1]
          exact right_emptyByteString_factRel hcond.2
        · cases h
    · -- EqualsByteString
      split at h
      · rename_i l r
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          cases h
          exact self_bytestring_factRel rfl hcond.1 hcond.2 eval_equalsByteString_self
        · cases h
      · cases h
    · -- LessThanByteString
      split at h
      · rename_i l r
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          cases h
          exact self_bytestring_factRel rfl hcond.1 hcond.2 eval_lessThanByteString_self
        · cases h
      · cases h
    · -- LessThanEqualsByteString
      split at h
      · rename_i l r
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          cases h
          exact self_bytestring_factRel rfl hcond.1 hcond.2 eval_lessThanEqualsByteString_self
        · cases h
      · cases h
    · cases h
  · cases h

omit sv in
theorem textIdentity_fresh {Γ : List (VarId × Expr)} {x y : Expr} {env : List VarId}
    (hx : freshIn env x = true) (h : textIdentity Γ x = some y) : freshIn env y = true := by
  unfold textIdentity at h
  split at h
  · rename_i inner
    simp only [freshIn, Bool.and_eq_true] at hx
    have hinner := hx.2
    split at h
    · rename_i encFn s
      simp only [freshIn, Bool.and_eq_true] at hinner
      split at h
      · split at h
        · cases h; exact hinner.2
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h; simp [freshIn]
        · cases h
      · split at h
        · cases h; simp [freshIn]
        · cases h
      · cases h
    · cases h
  · rename_i b first second
    simp only [freshIn, Bool.and_eq_true] at hx
    obtain ⟨⟨_, hf₁⟩, hf₂⟩ := hx
    have hlit : ∀ c, freshIn env (.Lit c) = true := fun _ => by simp [freshIn]
    split at h
    · split at h
      · cases h; exact hf₂
      · split at h
        · cases h; exact hf₁
        · cases h
    · split at h
      · split at h
        · cases h; exact hlit _
        · cases h
      · cases h
    · split at h
      · cases h; exact hf₂
      · split at h
        · cases h; exact hf₁
        · cases h
    · split at h
      · split at h
        · cases h; exact hlit _
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h; exact hlit _
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h; exact hlit _
        · cases h
      · cases h
    · cases h
  · cases h

theorem textRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (textRewrite Γ x) := by
  unfold textRewrite
  cases h : textIdentity Γ x with
  | none => exact FactRel.refl _ _ _ _
  | some y => exact textIdentity_factRel h

omit sv in
theorem textRewrite_fresh (Γ : List (VarId × Expr)) {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (textRewrite Γ x) = true := by
  unfold textRewrite
  cases h : textIdentity Γ x with
  | none => exact hx
  | some y => exact textIdentity_fresh hx h

omit sv in
theorem textWalkBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (textWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (textWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (textWalkBindings Γ bindings).1
          (textWalk (textWalkBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [textWalkBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [textWalkBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      textWalkBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, textWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem textWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (textWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [textWalk.eq_1]
    have hbinds := textWalkBindings_fresh body
      (fun Γ' env' hf' => textWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => textWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [textWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, textWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [textWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, textWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [textWalk.eq_4]
    apply textRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨textWalk_fresh f Γ env hf.1, textWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [textWalk.eq_5]
    apply textRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact textWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [textWalk.eq_6]
    apply textRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact textWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [textWalk.eq_7]
    apply textRewrite_fresh
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact textWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [textWalk.eq_8]
    apply textRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨textWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact textWalk_fresh c Γ env (hf2 c hc)
  | .Var _, Γ, env, hf => by rw [textWalk.eq_9]; exact textRewrite_fresh Γ hf
  | .Lit _, Γ, env, hf => by rw [textWalk.eq_10]; exact textRewrite_fresh Γ hf
  | .Builtin _, Γ, env, hf => by rw [textWalk.eq_11]; exact textRewrite_fresh Γ hf
  | .Error, Γ, env, hf => by rw [textWalk.eq_12]; exact textRewrite_fresh Γ hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem textWalkBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) PF Γ body (textWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (textWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (textWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (textWalkBindings Γ bindings).1 (textWalk (textWalkBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [textWalkBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [textWalkBindings.eq_2]
    simp only []
    have ih := textWalkBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb')) ((x, textWalk Γ r) :: Γ)
    have hkeep := (FactRel.let_single (er := er) (textWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
    exact hkeep.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem textWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (textWalk Γ e)
  | .Let bindings body, Γ => by
    rw [textWalk.eq_1]
    have hbinds := textWalkBindings_factRel body
      (fun Γ' => textWalk_factRel body Γ')
      bindings (fun b _ Γ' => textWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => textWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [textWalk.eq_2]
    exact (textWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [textWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [textWalk.eq_2]
      exact (textWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [textWalk.eq_4]
    refine ((textWalk_factRel f Γ).app (textWalk_factRel a Γ)).trans (textRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨textWalk_fresh f Γ env hf.1, textWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [textWalk.eq_5]
    refine (textWalk_factRel b Γ).force.trans (textRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn] at hf ⊢
    exact textWalk_fresh b Γ env hf
  | .Delay b, Γ => by
    rw [textWalk.eq_6]
    refine (textWalk_factRel b Γ).delay.trans (textRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn] at hf ⊢
    exact textWalk_fresh b Γ env hf
  | .Constr tag fields, Γ => by
    rw [textWalk.eq_7]
    refine (FactRel.constr (listRel_attach_map fields _ fun c _ => textWalk_factRel c Γ)).trans
      (textRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact textWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ => by
    rw [textWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (textWalk Γ c) :=
      fun c _ => textWalk_factRel c Γ
    refine (FactRel.case (textWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)).trans
      (textRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨textWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact textWalk_fresh c Γ env (hf2 c hc)
  | .Var _, Γ => by rw [textWalk.eq_9]; exact textRewrite_factRel Γ _
  | .Lit _, Γ => by rw [textWalk.eq_10]; exact textRewrite_factRel Γ _
  | .Builtin _, Γ => by rw [textWalk.eq_11]; exact textRewrite_factRel Γ _
  | .Error, Γ => by rw [textWalk.eq_12]; exact textRewrite_factRel Γ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- Pass 7 (`textAlgebra`) refines its input under every `SemVariant`. -/
theorem textAlgebra_refines (e : Expr) : MIRCtxRefines e (textAlgebra e) := by
  unfold textAlgebra
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (textWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
