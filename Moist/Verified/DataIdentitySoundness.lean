import Lean
import Moist.MIR.Optimize.Advanced.DataIdentity
import Moist.Verified.ShapesSoundness.Simplify

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Data & Identity Simplifications (`simplifyDataIdentity`)

Proves `Moist.Verified.DataIdentity.simplifyDataIdentity_refines :
  MIRCtxRefines e (simplifyDataIdentity e)` for every `SemVariant` (`C` and `E`):

1. Soundness of local shape and classification predicates (`knownString`,
   `knownByteString`, `boundedString`, `boundedByteString`, `knownUnit`,
   `knownDataPair`, `knownData`, `dataKind`, `pureDataKind`, `resolveConstrArg`).
2. Variant E size-bound lemmas (`cByteStringOk` for `EncodeUtf8`, `ReplicateByte`,
   `SliceByteString`, `AndByteString`, `OrByteString`, `XorByteString`,
   `ComplementByteString`) and Data equality / constructor lemmas.
3. `FactRel` soundness for all 5 rewrites (`equalsData (bData a) (bData b)`,
   disjoint `pureDataKind` in `equalsData`, reflexive `.Var` comparisons,
   `Case (UnConstrData (ConstrData ...))`, and `MkNilData` / `MkNilPairData`),
   freshness preservation (`dataIdentityWalk_fresh`), and top-level
   `simplifyDataIdentity_refines`.
-/

namespace Moist.Verified.ShapeFacts.DataIdentity

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.DataIdentity
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

/-! ## Value predicates -/

def StringValue (v : CekValue) : Prop := ∃ s, v = .VCon (.String s)

def ByteStringValue (v : CekValue) : Prop := ∃ bs, v = .VCon (.ByteString bs)

def BoundedStringValue (v : CekValue) : Prop :=
  ∃ s, v = .VCon (.String s) ∧ s.utf8ByteSize ≤ maxBoundByteString

def BoundedByteStringValue (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ cByteStringOk sv bs = true

def UnitValue (v : CekValue) : Prop := v = .VCon .Unit

def DataValue (v : CekValue) : Prop := ∃ d, v = .VCon (.Data d)

def DataPairValue (v : CekValue) : Prop :=
  ∃ d₁ d₂, v = .VCon (.Pair (.Data d₁, .Data d₂))

def DataListValue (v : CekValue) : Prop := ∃ ds, v = .VCon (.dataList ds)

def PairDataListValue (v : CekValue) : Prop := ∃ ps, v = .VCon (.pairDataList ps)

/-! ## Builtin result shapes -/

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
  · rw [show valueArity (expectedArgs .AppendByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .ConsByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Sha2_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Sha3_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Blake2b_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .EncodeUtf8) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .UnBData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    rename_i d; cases d <;> (try cases hc); exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .SerializeData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Bls12_381_G1_compress) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Bls12_381_G2_compress) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Keccak_256) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Blake2b_224) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .IntegerToByteString) = 3 from rfl] at hlen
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
  · rw [show valueArity (expectedArgs .AndByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .OrByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .XorByteString) = 3 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _⟩⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .ComplementByteString) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .WriteBits) = 3 from rfl] at hlen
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
  · rw [show valueArity (expectedArgs .ReplicateByte) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc <;> cases hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .ShiftByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .RotateByteString) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    obtain rfl := eq_of_ite_some hc; exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .Ripemd_160) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩

theorem dataBuiltin_result {b : BuiltinFun} (hb : dataBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : DataValue v := by
  have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp [dataBuiltin] at hb <;> decide
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np h
  rw [← hcs] at hlen
  suffices ∃ d, c = .Data d by obtain ⟨d, rfl⟩ := this; exact ⟨d, rfl⟩
  cases b <;> (try exact absurd hb (by decide))
  · rw [show valueArity (expectedArgs .ConstrData) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc; cases hds; exact ⟨_, rfl⟩
    · cases hc
  · rw [show valueArity (expectedArgs .MapData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · obtain ⟨ps, _, hps⟩ := Option.bind_eq_some_iff.mp hc; cases hps; exact ⟨_, rfl⟩
    · cases hc
  · rw [show valueArity (expectedArgs .ListData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc; cases hds; exact ⟨_, rfl⟩
    · cases hc
  · rw [show valueArity (expectedArgs .IData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .BData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · rw [show valueArity (expectedArgs .ValueData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩

theorem mkPairData_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 2)
    (h : evalBuiltin .MkPairData vs = some v) : DataPairValue v := by
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) h
  rw [← hcs] at hlen
  rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
  cases x with
  | Data d₂ =>
    cases y with
    | Data d₁ =>
      dsimp [evalBuiltinConst] at hc
      cases hc
      exact ⟨d₁, d₂, rfl⟩
    | _ => cases hc
  | _ => cases hc

theorem fstPair_data_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (hpair : ∀ w ∈ vs, DataPairValue w) (h : evalBuiltin .FstPair vs = some v) : DataValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨d₁, d₂, rfl⟩ := hpair w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'; cases hc; exact ⟨d₁, rfl⟩

theorem sndPair_data_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (hpair : ∀ w ∈ vs, DataPairValue w) (h : evalBuiltin .SndPair vs = some v) : DataValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨d₁, d₂, rfl⟩ := hpair w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'; cases hc; exact ⟨d₂, rfl⟩

theorem headList_data_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (hlist : ∀ w ∈ vs, DataListValue w) (h : evalBuiltin .HeadList vs = some v) : DataValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨ds, rfl⟩ := hlist w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'
  cases ds with
  | nil => cases hc
  | cons d ds' => cases hc; exact ⟨d, rfl⟩

theorem headList_pairData_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (hlist : ∀ w ∈ vs, PairDataListValue w) (h : evalBuiltin .HeadList vs = some v) :
    DataPairValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨ps, rfl⟩ := hlist w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'
  cases ps with
  | nil => cases hc
  | cons p ps' => cases hc; exact ⟨p.1, p.2, rfl⟩

/-! ## Soundness of shape predicates -/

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
    let tgt ← mvarId.getType
    let r ← mvarId.rewrite tgt (mkConst eqDefName)
    let mvarId' ← mvarId.replaceTargetEq r.eNew r.eqProof
    return [mvarId']

omit sv in
private theorem forIn_list_push_size (f : Nat → UInt8) :
    ∀ (l : List Nat) (init : ByteArray),
      (Id.run (forIn (m := Id) l init (fun i acc => pure (.yield (acc.push (f i)))))).size =
        init.size + l.length := by
  intro l
  induction l with
  | nil => intro init; rfl
  | cons a as ih =>
    intro init
    have hstep : Id.run (forIn (m := Id) (a :: as) init (fun i acc => pure (.yield (acc.push (f i))))) =
        Id.run (forIn (m := Id) as (init.push (f a)) (fun i acc => pure (.yield (acc.push (f i))))) := by
      simp
    rw [hstep, ih (init.push (f a))]
    simp [ByteArray.size, ByteArray.push]
    omega

omit sv in
private theorem forIn_range_push_size (f : Nat → UInt8) (r : Std.Range) (init : ByteArray) :
    (Id.run (forIn (m := Id) r init (fun i acc => pure (.yield (acc.push (f i)))))).size =
      init.size + r.size := by
  rw [Std.Range.forIn_eq_forIn_range', forIn_list_push_size, List.length_range']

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

theorem bitwiseOp_bounded {op : BuiltinFun}
    (hop : op = .AndByteString ∨ op = .OrByteString ∨ op = .XorByteString)
    {pad : Bool} {bs1 bs2 : ByteArray} {c : Const}
    (h : evalBuiltinConst op [.ByteString bs2, .ByteString bs1, .Bool pad] = some c) :
    ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true := by
  have haux : ∀ (f : UInt8 → UInt8 → UInt8) (padByte : UInt8),
      (if cByteStringOk sv bs1 && cByteStringOk sv bs2 then
        some (Const.ByteString
          (if pad then
            Id.run do
              let len := max bs1.size bs2.size
              let mut result := ByteArray.emptyWithCapacity len
              for i in [:len] do
                let a := if i < bs1.size then bs1.get! i else padByte
                let b := if i < bs2.size then bs2.get! i else padByte
                result := result.push (f a b)
              return result
          else
            Id.run do
              let len := min bs1.size bs2.size
              let mut result := ByteArray.emptyWithCapacity len
              for i in [:len] do
                result := result.push (f (bs1.get! i) (bs2.get! i))
              return result))
      else none) = some c →
      ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true := by
    intro f padByte hif
    split at hif
    · rename_i hok
      cases hif
      refine ⟨_, rfl, ?_⟩
      cases sv
      · rfl
      · simp only [Bool.and_eq_true, cByteStringOk, SemVariant.ensurable, Bool.not_true,
          Bool.false_or, decide_eq_true_eq, maxBoundByteString] at hok ⊢
        cases pad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 := forIn_range_push_size (fun i => f (bs1.get! i) (bs2.get! i))
            [:min bs1.size bs2.size] (ByteArray.emptyWithCapacity (min bs1.size bs2.size))
          have h1 : (Id.run (forIn (m := Id) [:min bs1.size bs2.size]
              (ByteArray.emptyWithCapacity (min bs1.size bs2.size))
              (fun i acc => pure (.yield (acc.push (f (bs1.get! i) (bs2.get! i))))))).size =
              min bs1.size bs2.size := by
            rw [h0]; simp [ByteArray.emptyWithCapacity, ByteArray.size, Std.Range.size]
          change (Id.run (forIn (m := Id) [:min bs1.size bs2.size]
              (ByteArray.emptyWithCapacity (min bs1.size bs2.size))
              (fun i acc => pure (.yield (acc.push (f (bs1.get! i) (bs2.get! i))))))).size ≤ 65536
          rw [h1]
          omega
        · simp only [↓reduceIte]
          have h0 := forIn_range_push_size
            (fun i => f (if i < bs1.size then bs1.get! i else padByte)
                        (if i < bs2.size then bs2.get! i else padByte))
            [:max bs1.size bs2.size] (ByteArray.emptyWithCapacity (max bs1.size bs2.size))
          have h1 : (Id.run (forIn (m := Id) [:max bs1.size bs2.size]
              (ByteArray.emptyWithCapacity (max bs1.size bs2.size))
              (fun i acc => pure (.yield (acc.push
                (f (if i < bs1.size then bs1.get! i else padByte)
                   (if i < bs2.size then bs2.get! i else padByte))))))).size =
              max bs1.size bs2.size := by
            rw [h0]; simp [ByteArray.emptyWithCapacity, ByteArray.size, Std.Range.size]
          change (Id.run (forIn (m := Id) [:max bs1.size bs2.size]
              (ByteArray.emptyWithCapacity (max bs1.size bs2.size))
              (fun i acc => pure (.yield (acc.push
                (f (if i < bs1.size then bs1.get! i else padByte)
                   (if i < bs2.size then bs2.get! i else padByte))))))).size ≤ 65536
          rw [h1]
          omega
    · cases hif
  rcases hop with rfl | rfl | rfl
  · exact haux (· &&& ·) 0xFF (by revert h; dsimp [evalBuiltinConst]; delta_suffix "bitwiseOp"; exact id)
  · exact haux (· ||| ·) 0x00 (by revert h; dsimp [evalBuiltinConst]; delta_suffix "bitwiseOp"; exact id)
  · exact haux (· ^^^ ·) 0x00 (by revert h; dsimp [evalBuiltinConst]; delta_suffix "bitwiseOp"; exact id)

theorem complementBS_bounded {bs : ByteArray} {c : Const}
    (h : evalBuiltinConst .ComplementByteString [.ByteString bs] = some c) :
    ∃ r, c = .ByteString r ∧ cByteStringOk sv r = true := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
    rename_i hok
    refine ⟨_, rfl, ?_⟩
    delta_suffix "complementBS"
    cases sv
    · rfl
    · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, maxBoundByteString] at hok ⊢
      have h0 := forIn_range_push_size (fun i => bs.get! i ^^^ 0xFF) [:bs.size]
        (ByteArray.emptyWithCapacity bs.size)
      change (Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
        (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))).size ≤ 65536
      rw [h0]
      simp only [ByteArray.emptyWithCapacity, ByteArray.size, Array.size_empty, Nat.zero_add,
        Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
      exact hok
  · cases h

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

theorem eval_equalsString_self (s : String) :
    evalBuiltin .EqualsString [.VCon (.String s), .VCon (.String s)] = some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.String s), .VCon (.String s)] =
      [Const.String s, .String s].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp

theorem eval_equalsByteString_self (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .EqualsByteString [.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      [Const.ByteString bs, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  change Option.map CekValue.VCon (some (Const.Bool (bs.data.isEqv bs.data fun a b => decide (a = b)))) = _
  rw [Array.isEqv_self]
  rfl

theorem eval_lessThanByteString_self (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    evalBuiltin .LessThanByteString [.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString bs)] =
      [Const.ByteString bs, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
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
      [Const.ByteString bs, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hok])]
  delta_suffix "bsLe"
  dsimp only
  simp only [Option.map_some, Option.some.injEq, CekValue.VCon.injEq, Const.Bool.injEq]
  exact go_le_self _ (fun i len a b => by rw_private_eq_def "bsLe.go"; rfl) bs _ _ 0 (Nat.le_refl _)

end PrivateUnfold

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
          simp only [Option.any_some, Bool.and_eq_true] at h2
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
          have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
              b ≠ .ChooseList ∧ b ≠ .MkCons := by
            cases b <;> simp [boundedByteStringBuiltin] at hb <;> decide
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np heval
          rw [← hcs] at hlen
          cases b <;> simp only [boundedByteStringBuiltin] at hb <;> (try cases hb)
          · rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest'⟩⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := sliceByteString_bounded hc
            exact ⟨bs, rfl, hok⟩
          · rw [show valueArity (expectedArgs .AndByteString) = 3 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest'⟩⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := bitwiseOp_bounded (.inl rfl) hc
            exact ⟨bs, rfl, hok⟩
          · rw [show valueArity (expectedArgs .OrByteString) = 3 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest'⟩⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := bitwiseOp_bounded (.inr (.inl rfl)) hc
            exact ⟨bs, rfl, hok⟩
          · rw [show valueArity (expectedArgs .XorByteString) = 3 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest'⟩⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := bitwiseOp_bounded (.inr (.inr rfl)) hc
            exact ⟨bs, rfl, hok⟩
          · rw [show valueArity (expectedArgs .ComplementByteString) = 1 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, rest'⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := complementBS_bounded hc
            exact ⟨bs, rfl, hok⟩
          · rw [show valueArity (expectedArgs .ReplicateByte) = 2 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest'⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
            obtain ⟨bs, rfl, hok⟩ := replicateByte_bounded hc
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

theorem knownUnit_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownUnit n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → UnitValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownUnit] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownUnit] at h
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
      cases c <;> simp [knownUnit] at h
      rfl
    | _ => simp [knownUnit] at h

theorem knownDataPair_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownDataPair n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → DataPairValue v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownDataPair] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [knownDataPair] at h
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
      cases c <;> simp [knownDataPair] at h
      rename_i p; obtain ⟨a, b⟩ := p
      cases a <;> cases b <;> (try cases h)
      exact ⟨_, _, rfl⟩
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [knownDataPair, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result DataPairValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      obtain ⟨d₁, d₂, rfl⟩ := ih Γ a (h.2 a ha) hfacts hd hfa hlowa hw
      exact ⟨_, rfl, ⟨d₁, d₂, rfl⟩⟩
    | App f a =>
      simp only [knownDataPair] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i hhead
        have hstate := resolveHead_protocol hProd n Γ f (b := .HeadList) (by rw [hhead]; rfl)
          hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have hlist := knownPairDataList_sound hProd n Γ a h hfacts hd hta hwa
        have h1 : valueArity (expectedArgs .HeadList) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        exact headList_pairData_result hlen (by simpa using hlist) heval
      · cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
        | none => rw [hp] at h; cases h
        | some pr =>
          obtain ⟨b, rem⟩ := pr
          rw [hp] at h
          simp only [Option.any_some, Bool.and_eq_true] at h
          obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
          have hbe : b = .MkPairData := by cases b <;> first | rfl | cases hb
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
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact mkPairData_result hlen heval
    | _ => simp [knownDataPair] at h

theorem knownData_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownData n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → DataValue v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownData] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [knownData] at h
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
      cases c <;> simp [knownData] at h
      exact ⟨_, rfl⟩
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [knownData, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result DataValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      obtain ⟨d, rfl⟩ := ih Γ a (h.2 a ha) hfacts hd hfa hlowa hw
      exact ⟨_, rfl, ⟨d, rfl⟩⟩
    | App f a =>
      simp only [knownData] at h
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i hhead
        have hstate := resolveHead_protocol hProd n Γ f (b := .FstPair) (by rw [hhead]; rfl)
          hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have hpair := knownDataPair_sound hP n Γ a h hfacts hd hfresh.2 hta hwa
        have h1 : valueArity (expectedArgs .FstPair) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        exact fstPair_data_result hlen (by simpa using hpair) heval
      · rename_i hhead
        have hstate := resolveHead_protocol hProd n Γ f (b := .SndPair) (by rw [hhead]; rfl)
          hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have hpair := knownDataPair_sound hP n Γ a h hfacts hd hfresh.2 hta hwa
        have h1 : valueArity (expectedArgs .SndPair) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        exact sndPair_data_result hlen (by simpa using hpair) heval
      · rename_i hhead
        have hstate := resolveHead_protocol hProd n Γ f (b := .HeadList) (by rw [hhead]; rfl)
          hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have hlist := knownDataList_sound hProd n Γ a h hfacts hd hta hwa
        have h1 : valueArity (expectedArgs .HeadList) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        exact headList_data_result hlen (by simpa using hlist) heval
      · cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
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
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact dataBuiltin_result hb hlen heval
    | _ => simp [knownData] at h

/-! ## `DataKind`, `pureDataKind`, and `resolveConstrArg` soundness -/

def HasDataKind (k : DataKind) (v : CekValue) : Prop :=
  ∃ d, v = .VCon (.Data d) ∧ dataTagKind d = k

omit sv in
mutual
  theorem eqData_refl (d : Moist.Plutus.Data) : Moist.Plutus.eqData d d = true := by
    cases d with
    | Constr i args => simp [Moist.Plutus.eqData, eqDataList_refl args]
    | Map m => simp [Moist.Plutus.eqData, eqDataMap_refl m]
    | List l => simp [Moist.Plutus.eqData, eqDataList_refl l]
    | I i => simp [Moist.Plutus.eqData]
    | B b => simp [Moist.Plutus.eqData, BEq.beq, Array.isEqv_self]
  termination_by sizeOf d

  theorem eqDataList_refl (ds : List Moist.Plutus.Data) : Moist.Plutus.eqDataList ds ds = true := by
    cases ds with
    | nil => rfl
    | cons x xs => simp [Moist.Plutus.eqDataList, eqData_refl x, eqDataList_refl xs]
  termination_by sizeOf ds

  theorem eqDataMap_refl (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) :
      Moist.Plutus.eqDataMap ps ps = true := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      obtain ⟨k, v⟩ := p
      simp [Moist.Plutus.eqDataMap, eqData_refl k, eqData_refl v, eqDataMap_refl ps]
  termination_by sizeOf ps
end

omit sv in
theorem data_beq_self (d : Moist.Plutus.Data) : (d == d) = true :=
  eqData_refl d

omit sv in
theorem data_beq_false_of_kind_ne {da db : Moist.Plutus.Data}
    (hne : dataTagKind da ≠ dataTagKind db) : (da == db) = false := by
  cases da <;> cases db <;> simp [dataTagKind] at hne <;> try rfl
  rename_i ia _ ib _
  have hneq : (ia == ib) = false := beq_false_of_ne hne
  change (ia == ib && _) = false
  simp [hneq]

theorem eval_equalsData_self (d : Moist.Plutus.Data) :
    evalBuiltin .EqualsData [.VCon (.Data d), .VCon (.Data d)] = some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Data d), .VCon (.Data d)] =
      [Const.Data d, .Data d].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp [data_beq_self]

theorem eval_equalsData_disjoint {da db : Moist.Plutus.Data} (hne : dataTagKind da ≠ dataTagKind db) :
    evalBuiltin .EqualsData [.VCon (.Data db), .VCon (.Data da)] = some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Data db), .VCon (.Data da)] =
      [Const.Data db, .Data da].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp [data_beq_false_of_kind_ne hne]

omit sv in
theorem lowerTotalExpr_unary_builtin {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Builtin b) te := by
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
theorem lowerTotalExpr_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Builtin b) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Builtin b) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, t₁, htb, ht₁, rfl⟩ := lowerTotalExpr_app_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

private theorem evalBuiltin_constrData_some {wa : CekValue} {k : Int} {v : CekValue}
    (h : evalBuiltin .ConstrData [wa, .VCon (.Integer k)] = some v) :
    ∃ elems ds, wa = .VCon (.ConstList dataType elems) ∧
      constListToData elems = some ds ∧
      v = .VCon (.Data (.Constr k ds)) := by
  have hpt : evalBuiltinPassThrough .ConstrData [wa, .VCon (.Integer k)] = none := by
    cases wa <;> rfl
  rw [evalBuiltin, hpt] at h
  cases hwa : wa with
  | VCon cwa =>
    rw [hwa] at h
    rw [show [CekValue.VCon cwa, .VCon (.Integer k)] =
        [cwa, .Integer k].map CekValue.VCon from rfl,
      extractConsts_map] at h
    dsimp only at h
    cases hc : evalBuiltinConst .ConstrData [cwa, .Integer k] with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc] at h; cases h
      cases cwa with
      | ConstList ty elems =>
        change (if (decide (ty = dataType) && (!sv.ensurable || word64Ok k)) = true then
          (constListToData elems).bind (fun v => pure (Const.Data (.Constr k v)))
        else none) = some c' at hc
        split at hc
        · rename_i hty
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hty
          cases hds : constListToData elems with
          | none => simp [hds] at hc
          | some ds =>
            simp [hds] at hc
            cases hc
            exact ⟨elems, ds, by rw [hty.1], hds, rfl⟩
        · cases hc
      | _ => cases hc
  | _ => simp [hwa, extractConsts] at h

omit sv in
private theorem constListToData_eq_some_map :
    ∀ (elems : List Const) {ds : List Moist.Plutus.Data},
      constListToData elems = some ds → elems = ds.map Const.Data
  | [], ds, h => by simp [constListToData] at h; subst h; rfl
  | c :: cs, ds, h => by
    cases c with
    | Data d =>
      cases hcs : constListToData cs with
      | none => simp [constListToData, hcs] at h
      | some ds' =>
        simp [constListToData, hcs] at h
        subst h
        simp [constListToData_eq_some_map cs hcs]
    | _ => simp [constListToData] at h

theorem dataKind_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : DataKind} {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      dataKind n Γ e = some k → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → HasDataKind k v := by
  intro n
  induction n with
  | zero => intro Γ e k env ρ t v h; simp [dataKind] at h
  | succ n ih =>
    intro Γ e k env ρ t v h hfacts hd hlow hv
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c with
      | Data d =>
        cases ty with
        | AtomicType aty =>
          cases aty with
          | TypeData =>
            dsimp only [dataKind] at h
            cases h
            exact ⟨d, rfl, rfl⟩
          | _ => simp [dataKind] at h
        | TypeOperator _ => simp [dataKind] at h
      | _ => simp [dataKind] at h
    | Var x =>
      simp only [dataKind] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨j, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | App f a =>
      cases f with
      | Builtin b =>
        cases b <;> (try simp [dataKind] at h)
        · obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
          obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
          rw [halts_builtin hwf] at rest
          obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .MapData) ⟨[], rfl, rfl⟩ rest
          rw [show valueArity (expectedArgs .MapData) = 1 from rfl] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) hev
          cases c <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · obtain ⟨ps, _, hps⟩ := Option.bind_eq_some_iff.mp hc
            cases hps; cases h; exact ⟨_, rfl, rfl⟩
          · cases hc
        · obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
          obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
          rw [halts_builtin hwf] at rest
          obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .ListData) ⟨[], rfl, rfl⟩ rest
          rw [show valueArity (expectedArgs .ListData) = 1 from rfl] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) hev
          cases c <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc
            cases hds; cases h; exact ⟨_, rfl, rfl⟩
          · cases hc
        · obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
          obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
          rw [halts_builtin hwf] at rest
          obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .IData) ⟨[], rfl, rfl⟩ rest
          rw [show valueArity (expectedArgs .IData) = 1 from rfl] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) hev
          cases c <;> cases hc
          cases h; exact ⟨_, rfl, rfl⟩
        · obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
          obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
          rw [halts_builtin hwf] at rest
          obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .BData) ⟨[], rfl, rfl⟩ rest
          rw [show valueArity (expectedArgs .BData) = 1 from rfl] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) hev
          cases c <;> cases hc
          cases h; exact ⟨_, rfl, rfl⟩
      | App g tagExpr =>
        cases g with
        | Builtin b =>
          cases b <;> (try simp [dataKind] at h)
          cases tagExpr with
          | Lit lit =>
            obtain ⟨ctag, tytag⟩ := lit
            cases ctag with
            | Integer tag =>
              cases tytag with
              | AtomicType aty =>
                cases aty with
                | TypeInteger =>
                  dsimp only [dataKind] at h
                  split at h
                  · cases h
                    obtain ⟨ttag, tfs, httag, htfs, rfl⟩ := lowerTotalExpr_binary hlow
                    obtain ⟨wf, wa, hwf, _, rest⟩ := halts_apply hv
                    obtain ⟨wg, wtag, hwg, hwtag, rest1⟩ := halts_apply hwf
                    rw [halts_builtin hwg] at rest1
                    rw [lowerTotalExpr_lit] at httag; cases httag
                    rw [halts_constant hwtag] at rest1
                    have hwf' : wf = .VBuiltin .ConstrData [.VCon (.Integer tag)] (.one .argV) := by
                      rcases apply_reaches rest1 with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
                      · cases imp
                      · cases heq
                        rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
                        · cases ht; rfl
                        · cases ht
                    subst hwf'
                    have hev : evalBuiltin .ConstrData [wa, .VCon (.Integer tag)] = some v := by
                      rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
                      · cases imp
                      · cases heq
                        rcases hres' with ⟨_, ht, _⟩ | ⟨_, hev⟩
                        · cases ht
                        · exact hev
                    obtain ⟨elems, ds, _, _, rfl⟩ := evalBuiltin_constrData_some hev
                    exact ⟨_, rfl, rfl⟩
                  · cases h
                | _ => dsimp only [dataKind] at h; cases h
              | TypeOperator _ => dsimp only [dataKind] at h; cases h
            | _ => dsimp only [dataKind] at h; cases h
          | _ => dsimp only [dataKind] at h; cases h
        | _ => dsimp only [dataKind] at h; cases h
      | _ => dsimp only [dataKind] at h; cases h
    | _ => dsimp only [dataKind] at h; cases h

private theorem unary_builtin_reaches {b : BuiltinFun} (π : Stack) {ρ : CekEnv}
    {ta : Term} {va w : CekValue}
    (hb : expectedArgs b = .one .argV)
    (ha : Halts ρ ta va)
    (hev : evalBuiltin b [va] = some w) :
    Reaches (.compute π ρ (.Apply (.Builtin b) ta)) (.ret π w) := by
  have h1 : Reaches (.compute π ρ (.Apply (.Builtin b) ta))
      (.compute (.funV (.VBuiltin b [] (.one .argV)) :: π) ρ ta) := by
    refine ⟨3, ?_⟩
    simp [steps, step, hb]
  refine reaches_trans h1 (reaches_trans (halts_on_stack ha _) ⟨1, ?_⟩)
  simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]

private theorem unary_builtin_halts {b : BuiltinFun} {ρ : CekEnv}
    {ta : Term} {va w : CekValue}
    (hb : expectedArgs b = .one .argV)
    (ha : Halts ρ ta va)
    (hev : evalBuiltin b [va] = some w) :
    Halts ρ (.Apply (.Builtin b) ta) w :=
  reaches_trans (unary_builtin_reaches [] hb ha hev) ⟨1, rfl⟩

private theorem binary_builtin_reaches {b : BuiltinFun} (π : Stack) {ρ : CekEnv}
    {ta tb : Term} {va vb w : CekValue}
    (hb : expectedArgs b = .more .argV (.one .argV))
    (ha : Halts ρ ta va) (hvb : Halts ρ tb vb)
    (hev : evalBuiltin b [vb, va] = some w) :
    Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) ta) tb)) (.ret π w) := by
  have h1 : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) ta) tb))
      (.compute (.funV (.VBuiltin b [] (.more .argV (.one .argV))) :: .arg tb ρ :: π) ρ ta) := by
    refine ⟨4, ?_⟩
    simp [steps, step, hb]
  have h2 : Reaches
      (.ret (.funV (.VBuiltin b [] (.more .argV (.one .argV))) :: .arg tb ρ :: π) va)
      (.compute (.funV (.VBuiltin b [va] (.one .argV)) :: π) ρ tb) := by
    refine ⟨2, ?_⟩
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail]
  refine reaches_trans h1 (reaches_trans (halts_on_stack ha _)
    (reaches_trans h2 (reaches_trans (halts_on_stack hvb _) ⟨1, ?_⟩)))
  simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev]

private theorem binary_builtin_halts {b : BuiltinFun} {ρ : CekEnv}
    {ta tb : Term} {va vb w : CekValue}
    (hb : expectedArgs b = .more .argV (.one .argV))
    (ha : Halts ρ ta va) (hvb : Halts ρ tb vb)
    (hev : evalBuiltin b [vb, va] = some w) :
    Halts ρ (.Apply (.Apply (.Builtin b) ta) tb) w :=
  reaches_trans (binary_builtin_reaches [] hb ha hvb hev) ⟨1, rfl⟩

theorem pureDataKind_sound (Γ : List (VarId × Expr)) (e : Expr) {k : DataKind}
    (hk : pureDataKind Γ e = some k)
    {env : List VarId} {ρ : CekEnv} {t : Term}
    (hfacts : FactsHold PF Γ env ρ) (hd : EnvDistinct env) (henv : EnvWellFormed env.length ρ)
    (hlow : lowerTotalExpr env e = some t) :
    ∃ v, Halts ρ t v ∧ HasDataKind k v := by
  have hws := wellSized_of_wellFormed henv
  unfold pureDataKind at hk
  split at hk
  · rename_i d
    cases hk
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    exact ⟨.VCon (.Data d), halts_constant_of _ _, d, rfl, rfl⟩
  · rename_i binder
    obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some hlow
    obtain ⟨v, hv, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
      (by have := envLookupT_bound env binder i hi; omega)
    have hhalt := halts_var_of_lookup hv
    exact ⟨v, hhalt, dataKind_sound PF_produces 64 Γ (.Var binder) hk hfacts hd hlow hhalt⟩
  · rename_i x
    split at hk
    · rename_i hcond
      cases hk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
      obtain ⟨va, hva⟩ := Purity.isPure_halts (expandFix x) ta env ρ
        (Purity.isPure_expandFix x hcond.1) hta hws
      obtain ⟨i, rfl⟩ := knownInteger_sound PF_produces 64 Γ x hcond.2 hfacts hd hta hva
      refine ⟨.VCon (.Data (.I i)), ?_, .I i, rfl, rfl⟩
      exact unary_builtin_halts rfl hva rfl
    · cases hk
  · rename_i x
    split at hk
    · rename_i hcond
      cases hk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
      obtain ⟨va, hva⟩ := Purity.isPure_halts (expandFix x) ta env ρ
        (Purity.isPure_expandFix x hcond.1) hta hws
      obtain ⟨bs, rfl⟩ := knownByteString_sound PF_produces 64 Γ x hcond.2 hfacts hd hta hva
      refine ⟨.VCon (.Data (.B bs)), ?_, .B bs, rfl, rfl⟩
      exact unary_builtin_halts rfl hva rfl
    · cases hk
  · rename_i xs
    split at hk
    · rename_i hcond
      cases hk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
      obtain ⟨va, hva⟩ := Purity.isPure_halts (expandFix xs) ta env ρ
        (Purity.isPure_expandFix xs hcond.1) hta hws
      obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ xs hcond.2 hfacts hd hta hva
      refine ⟨.VCon (.Data (.List ds)), ?_, .List ds, rfl, rfl⟩
      exact unary_builtin_halts rfl hva (evalBuiltin_listData_dataList ds)
    · cases hk
  · rename_i ps
    split at hk
    · rename_i hcond
      cases hk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin hlow
      obtain ⟨va, hva⟩ := Purity.isPure_halts (expandFix ps) ta env ρ
        (Purity.isPure_expandFix ps hcond.1) hta hws
      obtain ⟨ps', rfl⟩ := knownPairDataList_sound PF_produces 64 Γ ps hcond.2 hfacts hd hta hva
      refine ⟨.VCon (.Data (.Map ps')), ?_, .Map ps', rfl, rfl⟩
      exact unary_builtin_halts rfl hva (evalBuiltin_mapData_pairDataList ps')
    · cases hk
  · rename_i tag fs
    split at hk
    · rename_i hcond
      cases hk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨hw64, hpfs⟩, hkdl⟩ := hcond
      obtain ⟨ttag, tfs, httag, htfs, rfl⟩ := lowerTotalExpr_binary hlow
      rw [lowerTotalExpr_lit] at httag; cases httag
      obtain ⟨vfs, hvfs⟩ := Purity.isPure_halts (expandFix fs) tfs env ρ
        (Purity.isPure_expandFix fs hpfs) htfs hws
      obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ fs hkdl hfacts hd htfs hvfs
      have hev : evalBuiltin .ConstrData [.VCon (.dataList ds), .VCon (.Integer tag)] =
          some (.VCon (.Data (.Constr tag ds))) := by
        rw [show [CekValue.VCon (.dataList ds), .VCon (.Integer tag)] =
            [Const.dataList ds, .Integer tag].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl]
        change Option.map CekValue.VCon
          (if (decide (dataType = dataType) && (!sv.ensurable || word64Ok tag)) = true then
            (constListToData (ds.map Const.Data)).bind (fun v => pure (Const.Data (.Constr tag v)))
          else none) = _
        have htrue : (decide (dataType = dataType) && (!sv.ensurable || word64Ok tag)) = true := by
          simp [hw64]
        rw [if_pos htrue, constListToData_map]
        rfl
      refine ⟨.VCon (.Data (.Constr tag ds)), ?_, .Constr tag ds, rfl, rfl⟩
      exact binary_builtin_halts rfl (halts_constant_of _ _) hvfs hev
    · cases hk
  · cases hk

theorem resolveConstrArg_sound :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : Int} {fields : Expr}
      {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue},
      resolveConstrArg n Γ e = some (k, fields) → FactsHold PF Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v →
      ∃ j ≤ env.length, ∃ tfields wfields ds,
        lowerTotalExpr (env.drop j) fields = some tfields ∧
        Halts (dropEnv j ρ) tfields wfields ∧
        wfields = .VCon (.dataList ds) ∧
        v = .VCon (.Data (.Constr k ds)) := by
  intro n
  induction n with
  | zero => intro Γ e k fields env ρ t v h; simp [resolveConstrArg] at h
  | succ n ih =>
    intro Γ e k fields env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [resolveConstrArg] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨j₁, hj₁, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := PF_produces _ _ _ _ hp
        obtain ⟨j₂, hj₂, tfields, wfields, ds, htf, hwf, rfl, rfl⟩ :=
          ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
        refine ⟨j₁ + j₂, ?_, tfields, .VCon (.dataList ds), ds, ?_, ?_, rfl, rfl⟩
        · simp at hj₂; omega
        · rw [← List.drop_drop]; exact htf
        · rw [← dropEnv_add]; exact hwf
    | App f fs =>
      cases f with
      | App g tagExpr =>
        cases g with
        | Builtin b =>
          cases b <;> (try simp [resolveConstrArg] at h)
          cases tagExpr with
          | Lit lit =>
            obtain ⟨ctag, tytag⟩ := lit
            cases ctag with
            | Integer tag =>
              cases tytag with
              | AtomicType aty =>
                cases aty with
                | TypeInteger =>
                  dsimp only [resolveConstrArg] at h
                  cases h
                  obtain ⟨ttag, tfs, httag, htfs, rfl⟩ := lowerTotalExpr_binary hlow
                  rw [lowerTotalExpr_lit] at httag; cases httag
                  obtain ⟨wf, wfs, hwf, hwfs, rest⟩ := halts_apply hv
                  obtain ⟨wg, wtag, hwg, hwtag, rest1⟩ := halts_apply hwf
                  rw [halts_builtin hwg] at rest1
                  rw [halts_constant hwtag] at rest1
                  have hwf' : wf = .VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV) := by
                    rcases apply_reaches rest1 with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
                    · cases imp
                    · cases heq
                      rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
                      · cases ht; rfl
                      · cases ht
                  subst hwf'
                  have hev : evalBuiltin .ConstrData [wfs, .VCon (.Integer k)] = some v := by
                    rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
                    · cases imp
                    · cases heq
                      rcases hres' with ⟨_, ht, _⟩ | ⟨_, hev⟩
                      · cases ht
                      · exact hev
                  obtain ⟨elems, ds, hwa, hds, rfl⟩ := evalBuiltin_constrData_some hev
                  subst hwa
                  refine ⟨0, Nat.zero_le _, tfs, .VCon (.ConstList dataType elems), ds,
                    by simpa using htfs, hwfs, ?_, rfl⟩
                  rw [constListToData_eq_some_map elems hds]; rfl
                | _ => dsimp only [resolveConstrArg] at h; cases h
              | TypeOperator _ => dsimp only [resolveConstrArg] at h; cases h
            | _ => dsimp only [resolveConstrArg] at h; cases h
          | _ => dsimp only [resolveConstrArg] at h; cases h
        | _ => dsimp only [resolveConstrArg] at h; cases h
      | _ => dsimp only [resolveConstrArg] at h; cases h
    | _ => dsimp only [resolveConstrArg] at h; cases h

/-! ## `FactRel` proofs for all 5 rules -/

/-- Rule 1: `equalsData (bData a) (bData b) ⟶ equalsByteString a b` when both `a` and `b`
    satisfy `boundedByteString 64 Γ`. -/
theorem equalsData_bData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {a b : Expr}
    (hba : boundedByteString 64 Γ a = true) (hbb : boundedByteString 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.App (.Builtin .BData) a)) (.App (.Builtin .BData) b))
      (.App (.App (.Builtin .EqualsByteString) a) b) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tba, tbb, htba, htbb, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin htba
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_unary_builtin htbb
  refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta) tb, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb]
  · intro ρ π henv hlen hπ hF
    have h7 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .BData) ta))
          (.Apply (.Builtin .BData) tb)))
        (.compute (.funV (.VBuiltin .BData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
          .arg ((Term.Builtin .BData).Apply tb) ρ :: π) ρ ta) :=
      reaches_of_steps 7 rfl
    have h4 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) ta) tb))
        (.compute (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: π) ρ ta) :=
      reaches_of_steps 4 rfl
    refine obsRefines_of_reaches h7 h4 ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨ba, rfl, hoka⟩ := boundedByteString_sound PF_produces 64 Γ a hba hF hd hta hva
    have h6 : Reaches
        (.ret (.funV (.VBuiltin .BData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
          .arg ((Term.Builtin .BData).Apply tb) ρ :: π) (.VCon (.ByteString ba)))
        (.compute (.funV (.VBuiltin .BData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [.VCon (.Data (.B ba))] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 6 rfl
    have h2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: π) (.VCon (.ByteString ba)))
        (.compute (.funV (.VBuiltin .EqualsByteString [.VCon (.ByteString ba)] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 2 rfl
    refine obsRefines_of_reaches h6 h2 ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨bb, rfl, hokb⟩ := boundedByteString_sound PF_produces 64 Γ b hbb hF hd htb hvb
    have hev_bd : evalBuiltin .BData [.VCon (.ByteString bb)] = some (.VCon (.Data (.B bb))) := by
      rw [show [CekValue.VCon (.ByteString bb)] = [Const.ByteString bb].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.B bb)), .VCon (.Data (.B ba))] =
        some (.VCon (.Bool (ba == bb))) := by
      rw [show [CekValue.VCon (.Data (.B bb)), .VCon (.Data (.B ba))] =
        [Const.Data (.B bb), .Data (.B ba)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      change Option.map CekValue.VCon (some (Const.Bool (Plutus.Data.B ba == Plutus.Data.B bb))) = _
      have : (Plutus.Data.B ba == Plutus.Data.B bb) = (ba == bb) := rfl
      rw [this]; rfl
    have hev_eb : evalBuiltin .EqualsByteString [.VCon (.ByteString bb), .VCon (.ByteString ba)] =
        some (.VCon (.Bool (ba == bb))) := by
      rw [show [CekValue.VCon (.ByteString bb), .VCon (.ByteString ba)] =
        [Const.ByteString bb, .ByteString ba].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]
      rw [if_pos (by simp [hoka, hokb])]
      rfl
    have hs1 : Reaches
        (.ret (.funV (.VBuiltin .BData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [.VCon (.Data (.B ba))] (.one .argV)) :: π)
          (.VCon (.ByteString bb)))
        (.ret π (.VCon (.Bool (ba == bb)))) := ⟨2, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_bd, hev_ed]⟩
    have hs2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsByteString [.VCon (.ByteString ba)] (.one .argV)) :: π)
          (.VCon (.ByteString bb)))
        (.ret π (.VCon (.Bool (ba == bb)))) := ⟨1, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_eb]⟩
    exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 2: `equalsData a b ⟶ false` when `pureDataKind Γ a = some ka`,
    `pureDataKind Γ b = some kb`, and `ka ≠ kb`. -/
theorem equalsData_disjoint_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {a b : Expr}
    {ka kb : DataKind} (hka : pureDataKind Γ a = some ka) (hkb : pureDataKind Γ b = some kb)
    (hne : ka ≠ kb) :
    FactRel G PF Γ (.App (.App (.Builtin .EqualsData) a) b)
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨ta, tb, hta, htb, rfl⟩ := lowerTotalExpr_binary hlow
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨va, hva, da, rfl, rfl⟩ := pureDataKind_sound Γ a hka hF hd henv hta
  obtain ⟨vb, hvb, db, rfl, rfl⟩ := pureDataKind_sound Γ b hkb hF hd henv htb
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) ta) tb))
      (.ret π (.VCon (.Bool false))) :=
    binary_builtin_reaches π rfl hva hvb (eval_equalsData_disjoint hne)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3a: `equalsData (.Var l) (.Var r) ⟶ true` when `l == r` and `knownData 64 Γ (.Var l)`. -/
theorem self_data_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {l r : VarId}
    (hlr : (l == r) = true) (hknown : knownData 64 Γ (.Var l) = true) :
    FactRel G PF Γ (.App (.App (.Builtin .EqualsData) (.Var l)) (.Var r))
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some ht₁
  rw [lowerTotalExpr_var, ← envLookupT_congr hlr, hi] at ht₂; cases ht₂
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env l i hi; omega)
  obtain ⟨d, rfl⟩ := knownData_sound PF_hP 64 Γ (.Var l) hknown hF hd (by simp [freshIn]) ht₁
    (halts_var_of_lookup hw)
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Bool true))) :=
    binary_builtin_reaches π rfl (halts_var_of_lookup hw) (halts_var_of_lookup hw)
      (eval_equalsData_self d)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3b: Reflexive ByteString comparisons (`equalsByteString`, `lessThanByteString`,
    `lessThanEqualsByteString`) on `.Var l` and `.Var r` with `l == r` and
    `boundedByteString 64 Γ (.Var l)`. -/
theorem self_bytestring_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {l r : VarId} {res : Bool}
    (hb : expectedArgs b = .more .argV (.one .argV)) (hlr : (l == r) = true)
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
  have hmid : ∀ vf π',
      steps 2 (.ret (.funV (.VBuiltin b [] (expectedArgs b)) :: .arg (.Var (i + 1)) ρ :: π') vf) =
        .compute (.funV (.VBuiltin b [vf] (.one .argV)) :: π') ρ (.Var (i + 1)) := by
    intro vf π'
    simp [steps, step, hb, ExpectedArgs.head, ExpectedArgs.tail]
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin b) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Bool res))) := by
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
    refine reaches_trans (reaches_of_steps 2 (hmid (.VCon (.ByteString bs)) π)) ?_
    refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
    exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hop bs hok]⟩
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3c: `equalsString (.Var l) (.Var r) ⟶ true` when `l == r` and `knownString 64 Γ (.Var l)`. -/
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
  obtain ⟨s, rfl⟩ := knownString_sound PF_produces 64 Γ (.Var l) hknown hF hd ht₁
    (halts_var_of_lookup hw)
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsString) (.Var (i + 1))) (.Var (i + 1))))
      (.ret π (.VCon (.Bool true))) :=
    binary_builtin_reaches π rfl (halts_var_of_lookup hw) (halts_var_of_lookup hw)
      (eval_equalsString_self s)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4a (direct `ConstrData`):
    `Case (UnConstrData (ConstrData (Lit Integer k) fields)) [.Lam t (.Lam f body)]`
    ⟶ `.Let [(t, Lit Integer k, false), (f, fields, false)] body`. -/
theorem unConstrCase_direct_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k : Int} {fields : Expr} {t f : VarId} {body : Expr}
    (hw64 : Moist.CEK.word64Ok k = true) (hp : isPure fields = true)
    (hkdl : knownDataList 64 Γ fields = true) (hfree : (freeVars fields).contains t = false) :
    FactRel G PF Γ
      (.Case (.App (.Builtin .UnConstrData)
        (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k, .AtomicType .TypeInteger))) fields))
        [.Lam t (.Lam f body)])
      (.Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false), (f, fields, false)] body) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  have hff : freshIn env fields = true := hfresh.1.2.2
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨tcd, htcd, rfl⟩ := lowerTotalExpr_unary_builtin htscrut
  obtain ⟨tk, tfs, httk, htfs, rfl⟩ := lowerTotalExpr_binary htcd
  rw [lowerTotalExpr_lit] at httk; cases httk
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases hlam1 : lowerTotalExpr env (.Lam t (.Lam f body)) with
  | none => rw [hlam1] at htalts; cases htalts
  | some tlam1 =>
    rw [hlam1] at htalts
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    obtain ⟨tlam2, htlam2, rfl⟩ := lowerTotalExpr_lam_some hlam1
    obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_lam_some htlam2
    have htfs' : lowerTotalExpr (t :: env) fields = some (renameTerm (shiftRename 1) tfs) := by
      rw [MIR.lowerTotalExpr_prepend_unused env t fields hfree, htfs]; rfl
    let tgt : Term := .Apply (.Lam 0 (.Apply (.Lam 0 tbody) (renameTerm (shiftRename 1) tfs)))
      (.Constant (.Integer k, .AtomicType .TypeInteger))
    have htgt : lowerTotalExpr env
        (.Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false), (f, fields, false)] body) =
        some tgt := by
      rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, lowerTotalExpr_lit]
      dsimp only [bind, Option.bind]
      rw [lowerTotalExpr_let_single, htfs', htbody]
      rfl
    refine ⟨tgt, htgt, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vfs, hvfs⟩ := Purity.isPure_halts (expandFix fields) tfs env ρ
      (Purity.isPure_expandFix fields hp) htfs (wellSized_of_wellFormed henv)
    obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ fields hkdl hF hd htfs hvfs
    have hev_cd : evalBuiltin .ConstrData [.VCon (.dataList ds), .VCon (.Integer k)] =
        some (.VCon (.Data (.Constr k ds))) := by
      rw [show [CekValue.VCon (.dataList ds), .VCon (.Integer k)] =
          [Const.dataList ds, .Integer k].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      change Option.map CekValue.VCon
        (if (decide (dataType = dataType) && (!sv.ensurable || word64Ok k)) = true then
          (constListToData (ds.map Const.Data)).bind (fun v => pure (Const.Data (.Constr k v)))
        else none) = _
      have htrue : (decide (dataType = dataType) && (!sv.ensurable || word64Ok k)) = true := by
        simp [hw64]
      rw [if_pos htrue, constListToData_map]
      rfl
    have hev_ucd : evalBuiltin .UnConstrData [.VCon (.Data (.Constr k ds))] =
        some (.VCon (.Pair (.Integer k, .dataList ds))) := by
      rw [show [CekValue.VCon (.Data (.Constr k ds))] =
          [Const.Data (.Constr k ds)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hsrc : Reaches
        (.compute π ρ (.Case (.Apply (.Builtin .UnConstrData)
          (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k, .AtomicType .TypeInteger))) tfs))
          [.Lam 0 (.Lam 0 tbody)]))
        (.compute π ((ρ.extend (.VCon (.Integer k))).extend (.VCon (.dataList ds))) tbody) := by
      have h11 : Reaches
          (.compute π ρ (.Case (.Apply (.Builtin .UnConstrData)
            (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k, .AtomicType .TypeInteger))) tfs))
            [.Lam 0 (.Lam 0 tbody)]))
          (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV)) ::
            .funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
            .caseScrutinee [.Lam 0 (.Lam 0 tbody)] ρ :: π) ρ tfs) :=
        reaches_of_steps 11 rfl
      refine reaches_trans h11 ?_
      refine reaches_trans (halts_on_stack hvfs _) ?_
      refine ⟨7, ?_⟩
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_cd, hev_ucd,
        constToTagAndFields, CekEnv.extend]
    have hclosedFs := MIR.lowerTotalExpr_closedAt htfs
    have hstk : StackWellFormed (.funV (.VLam tbody (ρ.extend (.VCon (.Integer k)))) :: π) := by
      have hctbody : closedAt (env.length + 1 + 1) tbody = true := by
        simpa [List.length_cons] using MIR.lowerTotalExpr_closedAt htbody
      exact .cons (.funV (.vlam (envWellFormed_extend env.length henv hlen (.vcon (.Integer k)))
        (by simp [CekEnv.extend, CekEnv.length]; omega) hctbody)) hπ
    have htgt1 : Reaches (.compute π ρ tgt)
        (.compute (.funV (.VLam tbody (ρ.extend (.VCon (.Integer k)))) :: π)
          (ρ.extend (.VCon (.Integer k))) (renameTerm (shiftRename 1) tfs)) :=
      reaches_of_steps 8 rfl
    refine obsRefines_of_reaches hsrc htgt1 ?_
    refine obsRefines_trans ?_ (obsEq_shift (.VCon (.Integer k)) henv hstk hclosedFs).1
    have ht_unshift : Reaches
        (.compute (.funV (.VLam tbody (ρ.extend (.VCon (.Integer k)))) :: π) ρ tfs)
        (.compute π ((ρ.extend (.VCon (.Integer k))).extend (.VCon (.dataList ds))) tbody) :=
      reaches_trans (halts_on_stack hvfs _) ⟨1, rfl⟩
    exact obsRefines_of_reaches (reaches_refl _) ht_unshift (obsRefines_refl _)

/-- Rule 4b (`.Var v` resolved via `Γ`):
    `Case (UnConstrData (.Var v)) [.Lam t (.Lam f body)]`
    ⟶ `.Let [(t, Lit Integer k, false), (f, fields, false)] body`. -/
theorem unConstrCase_var_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {v : VarId} {k : Int} {fields : Expr} {t f : VarId} {body : Expr}
    (hres : resolveConstrArg 64 Γ (.Var v) = some (k, fields))
    (hpat : isPureAtomOrDataLit fields = true)
    (hfree : (freeVars fields).contains t = false) :
    FactRel G PF Γ
      (.Case (.App (.Builtin .UnConstrData) (.Var v)) [.Lam t (.Lam f body)])
      (.Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false), (f, fields, false)] body) := by
  intro env tm hG hd hfresh hk hsc hlow
  obtain ⟨tscrut, talts, htscrut, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨tv, htv, rfl⟩ := lowerTotalExpr_unary_builtin htscrut
  obtain ⟨iv, hiv, rfl⟩ := lowerTotalExpr_var_some htv
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases hlam1 : lowerTotalExpr env (.Lam t (.Lam f body)) with
  | none => rw [hlam1] at htalts; cases htalts
  | some tlam1 =>
    rw [hlam1] at htalts
    rw [MIR.lowerTotalExprList_nil] at htalts; cases htalts
    obtain ⟨tlam2, htlam2, rfl⟩ := lowerTotalExpr_lam_some hlam1
    obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_lam_some htlam2
    -- Note: we need `lowerTotalExpr (t :: env) fields` to succeed and match `ρ.extend (.VCon (.Integer k))`.
    -- Handle both `.Var y` and `.Lit (.ConstList ...)` from `isPureAtomOrDataLit`.
    cases hfields : fields with
    | Var y =>
      subst hfields
      simp only [freeVars, VarSet.singleton_contains'] at hfree
      have hty : (t == y) = false := by
        cases h : (t == y)
        · rfl
        · exact absurd (varId_beq_symm h) (by simp [hfree])
      -- Wait: `envLookupT env y` is only guaranteed by `FactsScoped Γ env` + `EnvDistinct env`!
      -- Let's get `iy` from `FactsScoped Γ env` via a helper on `resolveConstrArg`?
      -- Even better: we know `FactsScoped Γ env` holds! Wait: `resolveConstrArg` lowers in `env.drop K`!
      -- Let's prove `resolveConstrArg_scoped` from `FactsScoped`!
      -- Wait: in `FactRel`, we have `hsc : FactsScoped Γ env` AND we return `∃ t', lowerTotalExpr env tgt = some t' ∧ ...`
      -- BEFORE `ρ` is introduced! So we MUST get `iy` from `hsc : FactsScoped Γ env`!
      have hscoped : ∃ j ≤ env.length, (lowerTotalExpr (env.drop j) (.Var y)).isSome = true := by
        clear hlow htscrut hlam1 htlam2 htbody
        have go : ∀ (n : Nat) (e : Expr), resolveConstrArg n Γ e = some (k, .Var y) →
            ∀ (env₀ : List VarId), FactsScoped Γ env₀ → EnvDistinct env₀ →
              (lowerTotalExpr env₀ e).isSome = true →
              ∃ j ≤ env₀.length, (lowerTotalExpr (env₀.drop j) (.Var y)).isSome = true := by
          intro n
          induction n with
          | zero => intro e h; simp [resolveConstrArg] at h
          | succ n ih =>
            intro e h env₀ hsc₀ hd₀ hlow₀
            cases e with
            | Var x =>
              simp only [resolveConstrArg] at h
              cases hf : Γ.find? (fun entry => entry.1 == x) with
              | none => rw [hf] at h; cases h
              | some entry =>
                rw [hf] at h
                rw [lowerTotalExpr_var] at hlow₀
                cases hi₀ : envLookupT env₀ x with
                | none => rw [hi₀] at hlow₀; simp at hlow₀
                | some ix₀ =>
                  obtain ⟨j₁, hj₁lt, hj₁le, hlow₁⟩ := hsc₀ x entry ix₀ hf hi₀
                  obtain ⟨j₂, hj₂, hlow₂⟩ := ih entry.2 (by simpa using h) (env₀.drop j₁)
                    (hsc₀.drop hd₀ j₁) (hd₀.drop j₁) hlow₁
                  refine ⟨j₁ + j₂, ?_, ?_⟩
                  · simp at hj₂; omega
                  · rw [← List.drop_drop]; exact hlow₂
            | App f fs =>
              cases f with
              | App g tagExpr =>
                cases g with
                | Builtin b =>
                  cases b <;> (try simp [resolveConstrArg] at h)
                  cases tagExpr with
                  | Lit lit =>
                    obtain ⟨ctag, tytag⟩ := lit
                    cases ctag with
                    | Integer _ =>
                      cases tytag with
                      | AtomicType aty =>
                        cases aty with
                        | TypeInteger =>
                          dsimp only [resolveConstrArg] at h
                          cases h
                          rw [MIR.lowerTotalExpr_app] at hlow₀
                          cases hfl : lowerTotalExpr env₀ _ with
                          | none => rw [hfl] at hlow₀; simp at hlow₀
                          | some _ =>
                            rw [hfl] at hlow₀
                            cases hfsl : lowerTotalExpr env₀ (.Var y) with
                            | none => rw [hfsl] at hlow₀; simp at hlow₀
                            | some _ => exact ⟨0, Nat.zero_le _, by simp [hfsl]⟩
                        | _ => dsimp only [resolveConstrArg] at h; cases h
                      | TypeOperator _ => dsimp only [resolveConstrArg] at h; cases h
                    | _ => dsimp only [resolveConstrArg] at h; cases h
                  | _ => dsimp only [resolveConstrArg] at h; cases h
                | _ => dsimp only [resolveConstrArg] at h; cases h
              | _ => dsimp only [resolveConstrArg] at h; cases h
            | _ => dsimp only [resolveConstrArg] at h; cases h
        exact go 64 (.Var v) hres env hsc hd (by simp [lowerTotalExpr_var, hiv])
      obtain ⟨j₀, _, hj₀⟩ := hscoped
      rw [lowerTotalExpr_var] at hj₀
      cases hy₀ : envLookupT (env.drop j₀) y with
      | none => rw [hy₀] at hj₀; simp at hj₀
      | some iy₀ =>
        have hiy := hd.drop_lookup j₀ hy₀
        have hy_cons : envLookupT (t :: env) y = some (iy₀ + j₀ + 1) := by
          rw [envLookupT_cons_neq t y env hty, hiy]; rfl
        let tgt : Term := .Apply (.Lam 0 (.Apply (.Lam 0 tbody) (.Var (iy₀ + j₀ + 2))))
          (.Constant (.Integer k, .AtomicType .TypeInteger))
        have htgt : lowerTotalExpr env
            (.Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false), (f, .Var y, false)] body) =
            some tgt := by
          rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, lowerTotalExpr_lit]
          dsimp only [bind, Option.bind]
          rw [lowerTotalExpr_let_single, lowerTotalExpr_var, hy_cons, htbody]
          rfl
        refine ⟨tgt, htgt, ?_⟩
        intro ρ π henv hlen hπ hF
        obtain ⟨wv, hwv, _⟩ := envWellFormed_lookup env.length henv (n := iv + 1) (by omega)
          (by have := envLookupT_bound env v iv hiv; omega)
        obtain ⟨j, hj, tfields, wfields, ds, htf, hwf, rfl, hve⟩ :=
          resolveConstrArg_sound 64 Γ (.Var v) hres hF hd
            (by rw [lowerTotalExpr_var, hiv]; rfl) (halts_var_of_lookup hwv)
        obtain ⟨iy', hiy', rfl⟩ := lowerTotalExpr_var_some htf
        have hiy_eq := hd.drop_lookup j hiy'
        rw [hiy] at hiy_eq
        have h_idx : iy' + j = iy₀ + j₀ := Option.some.inj hiy_eq.symm
        have hlookup_y : ρ.lookup (iy₀ + j₀ + 1) = some (.VCon (.dataList ds)) := by
          have hvar := halts_var hwf
          rw [dropEnv_lookup j ρ (iy' + 1) (by omega),
            show iy' + 1 + j = iy₀ + j₀ + 1 by omega] at hvar
          exact hvar
        have hev_ucd : evalBuiltin .UnConstrData [wv] =
            some (.VCon (.Pair (.Integer k, .dataList ds))) := by
          rw [hve]
          rw [show [CekValue.VCon (.Data (.Constr k ds))] =
              [Const.Data (.Constr k ds)].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl]
          rfl
        have hsrc : Reaches
            (.compute π ρ (.Case (.Apply (.Builtin .UnConstrData) (.Var (iv + 1)))
              [.Lam 0 (.Lam 0 tbody)]))
            (.compute π ((ρ.extend (.VCon (.Integer k))).extend (.VCon (.dataList ds))) tbody) := by
          have h4 : Reaches
              (.compute π ρ (.Case (.Apply (.Builtin .UnConstrData) (.Var (iv + 1)))
                [.Lam 0 (.Lam 0 tbody)]))
              (.compute (.funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
                .caseScrutinee [.Lam 0 (.Lam 0 tbody)] ρ :: π) ρ (.Var (iv + 1))) :=
            reaches_of_steps 4 rfl
          refine reaches_trans h4 ?_
          refine reaches_trans (halts_on_stack (halts_var_of_lookup hwv) _) ?_
          refine ⟨6, ?_⟩
          simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_ucd,
            constToTagAndFields, CekEnv.extend]
        have htgt_reaches : Reaches (.compute π ρ tgt)
            (.compute π ((ρ.extend (.VCon (.Integer k))).extend (.VCon (.dataList ds))) tbody) := by
          refine ⟨10, ?_⟩
          simp [tgt, steps, step, CekEnv.extend, CekEnv.lookup, hlookup_y]
        exact obsRefines_of_reaches hsrc htgt_reaches (obsRefines_refl _)
    | Lit lit =>
      subst hfields
      obtain ⟨c, ty⟩ := lit
      cases c with
      | ConstList elemTy items =>
        let tgt : Term := .Apply (.Lam 0 (.Apply (.Lam 0 tbody) (.Constant (.ConstList elemTy items, ty))))
          (.Constant (.Integer k, .AtomicType .TypeInteger))
        have htgt : lowerTotalExpr env
            (.Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false),
              (f, .Lit (.ConstList elemTy items, ty), false)] body) = some tgt := by
          rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, lowerTotalExpr_lit]
          dsimp only [bind, Option.bind]
          rw [lowerTotalExpr_let_single, lowerTotalExpr_lit, htbody]
          rfl
        refine ⟨tgt, htgt, ?_⟩
        intro ρ π henv hlen hπ hF
        obtain ⟨wv, hwv, _⟩ := envWellFormed_lookup env.length henv (n := iv + 1) (by omega)
          (by have := envLookupT_bound env v iv hiv; omega)
        obtain ⟨j, hj, tfields, wfields, ds, htf, hwf, hwfields, hve⟩ :=
          resolveConstrArg_sound 64 Γ (.Var v) hres hF hd
            (by rw [lowerTotalExpr_var, hiv]; rfl) (halts_var_of_lookup hwv)
        rw [lowerTotalExpr_lit] at htf; cases htf
        rw [halts_constant hwf] at hwfields
        have hev_ucd : evalBuiltin .UnConstrData [wv] =
            some (.VCon (.Pair (.Integer k, .dataList ds))) := by
          rw [hve]
          rw [show [CekValue.VCon (.Data (.Constr k ds))] =
              [Const.Data (.Constr k ds)].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl]
          rfl
        have hsrc : Reaches
            (.compute π ρ (.Case (.Apply (.Builtin .UnConstrData) (.Var (iv + 1)))
              [.Lam 0 (.Lam 0 tbody)]))
            (.compute π ((ρ.extend (.VCon (.Integer k))).extend (.VCon (.dataList ds))) tbody) := by
          have h4 : Reaches
              (.compute π ρ (.Case (.Apply (.Builtin .UnConstrData) (.Var (iv + 1)))
                [.Lam 0 (.Lam 0 tbody)]))
              (.compute (.funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
                .caseScrutinee [.Lam 0 (.Lam 0 tbody)] ρ :: π) ρ (.Var (iv + 1))) :=
            reaches_of_steps 4 rfl
          refine reaches_trans h4 ?_
          refine reaches_trans (halts_on_stack (halts_var_of_lookup hwv) _) ?_
          refine ⟨6, ?_⟩
          simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_ucd,
            constToTagAndFields, CekEnv.extend]
        have htgt_reaches : Reaches (.compute π ρ tgt)
            (.compute π ((ρ.extend (.VCon (.Integer k))).extend (.VCon (.dataList ds))) tbody) := by
          refine ⟨10, ?_⟩
          simp [tgt, steps, step, CekEnv.extend, hwfields]
        exact obsRefines_of_reaches hsrc htgt_reaches (obsRefines_refl _)
      | _ => simp [isPureAtomOrDataLit] at hpat
    | _ => rw [hfields] at hpat; simp [isPureAtomOrDataLit] at hpat

/-- Rule 5: `MkNilData u` / `MkNilPairData u` ⟶ empty `ConstList` literal when
    `isPure u && knownUnit 64 Γ u`. -/
theorem mkNilData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {u : Expr}
    (hp : isPure u = true) (hku : knownUnit 64 Γ u = true) :
    FactRel G PF Γ (.App (.Builtin .MkNilData) u)
      (.Lit (.ConstList (.AtomicType .TypeData) [], .TypeOperator (.TypeList (.AtomicType .TypeData)))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  refine ⟨.Constant (.ConstList (.AtomicType .TypeData) [],
      .TypeOperator (.TypeList (.AtomicType .TypeData))),
    lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨vu, hvu⟩ := Purity.isPure_halts (expandFix u) tu env ρ
    (Purity.isPure_expandFix u hp) htu (wellSized_of_wellFormed henv)
  have hunit := knownUnit_sound PF_produces 64 Γ u hku hF hd htu hvu
  cases hunit
  have hsrc : Reaches (.compute π ρ (.Apply (.Builtin .MkNilData) tu))
      (.ret π (.VCon (.ConstList (.AtomicType .TypeData) []))) :=
    unary_builtin_reaches π rfl hvu rfl
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

theorem mkNilPairData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {u : Expr}
    (hp : isPure u = true) (hku : knownUnit 64 Γ u = true) :
    FactRel G PF Γ (.App (.Builtin .MkNilPairData) u)
      (.Lit
        (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))) [],
         .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  refine ⟨.Constant
      (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))) [],
       .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))))),
    lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨vu, hvu⟩ := Purity.isPure_halts (expandFix u) tu env ρ
    (Purity.isPure_expandFix u hp) htu (wellSized_of_wellFormed henv)
  have hunit := knownUnit_sound PF_produces 64 Γ u hku hF hd htu hvu
  cases hunit
  have hsrc : Reaches (.compute π ρ (.Apply (.Builtin .MkNilPairData) tu))
      (.ret π (.VCon (.ConstList
        (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))) []))) :=
    unary_builtin_reaches π rfl hvu rfl
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Freshness preservation -/

omit sv in
private theorem lookup_none_avoids_var {avoid avoid' : List VarId} {t y : VarId}
    (hsub : ∀ z, (envLookupT avoid' z).isSome = true →
      (envLookupT avoid z).isSome = true ∨ (t == z) = true)
    (hy : (envLookupT avoid y).isNone = true) (hty : (y == t) = false) :
    (envLookupT avoid' y).isNone = true := by
  cases hl : envLookupT avoid' y with
  | none => rfl
  | some _ =>
    rcases hsub y (by simp [hl]) with h | h
    · simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at h hy
      exact absurd hy h
    · exact absurd (varId_beq_symm h) (by simp [hty])

omit sv in
private theorem sub_cons_var {avoid avoid' : List VarId} {t : VarId}
    (hsub : ∀ z, (envLookupT avoid' z).isSome = true →
      (envLookupT avoid z).isSome = true ∨ (t == z) = true)
    (y : VarId) :
    ∀ z, (envLookupT (y :: avoid') z).isSome = true →
      (envLookupT (y :: avoid) z).isSome = true ∨ (t == z) = true := by
  intro z hz
  rw [envLookupT_cons] at hz ⊢
  split at hz
  · rename_i hyz; simp [hyz]
  · rename_i hyz
    simp only [hyz, Bool.false_eq_true, if_false, Option.isSome_map] at hz ⊢
    exact hsub z hz

omit sv in
mutual
  theorem freshIn_avoidsBinder_aux :
      ∀ (e : Expr) (t : VarId) (avoid avoid' : List VarId),
        avoidsBinder t e = true →
        (∀ z, (envLookupT avoid' z).isSome = true →
          (envLookupT avoid z).isSome = true ∨ (t == z) = true) →
        freshIn avoid e = true → freshIn avoid' e = true
    | .Var _, _, _, _, _, _, _ | .Lit _, _, _, _, _, _, _
    | .Builtin _, _, _, _, _, _, _ | .Error, _, _, _, _, _, _ => by
      simp [freshIn]
    | .Lam y b, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder, Bool.and_eq_true, Bool.not_eq_true'] at hav
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨lookup_none_avoids_var hsub hf.1 hav.1,
        freshIn_avoidsBinder_aux b t (y :: avoid) (y :: avoid') hav.2 (sub_cons_var hsub y) hf.2⟩
    | .Fix y b, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder, Bool.and_eq_true, Bool.not_eq_true'] at hav
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨lookup_none_avoids_var hsub hf.1 hav.1,
        freshIn_avoidsBinder_aux b t (y :: avoid) (y :: avoid') hav.2 (sub_cons_var hsub y) hf.2⟩
    | .App f a, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder, Bool.and_eq_true] at hav
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨freshIn_avoidsBinder_aux f t avoid avoid' hav.1 hsub hf.1,
        freshIn_avoidsBinder_aux a t avoid avoid' hav.2 hsub hf.2⟩
    | .Force e, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder] at hav
      simp only [freshIn] at hf ⊢
      exact freshIn_avoidsBinder_aux e t avoid avoid' hav hsub hf
    | .Delay e, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder] at hav
      simp only [freshIn] at hf ⊢
      exact freshIn_avoidsBinder_aux e t avoid avoid' hav hsub hf
    | .Constr _ es, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder] at hav
      simp only [freshIn] at hf ⊢
      exact freshInList_avoidsBinder_aux es t avoid avoid' hav hsub hf
    | .Case s alts, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder, Bool.and_eq_true] at hav
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨freshIn_avoidsBinder_aux s t avoid avoid' hav.1 hsub hf.1,
        freshInList_avoidsBinder_aux alts t avoid avoid' hav.2 hsub hf.2⟩
    | .Let bs body, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinder, Bool.and_eq_true] at hav
      simp only [freshIn] at hf ⊢
      exact freshInLet_avoidsBinder_aux bs body t avoid avoid' hav.1 hav.2 hsub hf
  termination_by e => sizeOf e

  theorem freshInList_avoidsBinder_aux :
      ∀ (es : List Expr) (t : VarId) (avoid avoid' : List VarId),
        avoidsBinderList t es = true →
        (∀ z, (envLookupT avoid' z).isSome = true →
          (envLookupT avoid z).isSome = true ∨ (t == z) = true) →
        freshInList avoid es = true → freshInList avoid' es = true
    | [], _, _, _, _, _, _ => by simp [freshInList]
    | e :: es, t, avoid, avoid', hav, hsub, hf => by
      simp only [avoidsBinderList, Bool.and_eq_true] at hav
      simp only [freshInList, Bool.and_eq_true] at hf ⊢
      exact ⟨freshIn_avoidsBinder_aux e t avoid avoid' hav.1 hsub hf.1,
        freshInList_avoidsBinder_aux es t avoid avoid' hav.2 hsub hf.2⟩
  termination_by es => sizeOf es

  theorem freshInLet_avoidsBinder_aux :
      ∀ (bs : List (VarId × Expr × Bool)) (body : Expr) (t : VarId) (avoid avoid' : List VarId),
        avoidsBinderBinds t bs = true → avoidsBinder t body = true →
        (∀ z, (envLookupT avoid' z).isSome = true →
          (envLookupT avoid z).isSome = true ∨ (t == z) = true) →
        freshInLet avoid bs body = true → freshInLet avoid' bs body = true
    | [], body, t, avoid, avoid', _, hbody, hsub, hf => by
      simp only [freshInLet] at hf ⊢
      exact freshIn_avoidsBinder_aux body t avoid avoid' hbody hsub hf
    | (y, rhs, er) :: rest, body, t, avoid, avoid', hbs, hbody, hsub, hf => by
      simp only [avoidsBinderBinds, Bool.and_eq_true, Bool.not_eq_true'] at hbs
      simp only [freshInLet, Bool.and_eq_true] at hf ⊢
      exact ⟨⟨freshIn_avoidsBinder_aux rhs t avoid avoid' hbs.1.2 hsub hf.1.1,
        lookup_none_avoids_var hsub hf.1.2 hbs.1.1⟩,
        freshInLet_avoidsBinder_aux rest body t (y :: avoid) (y :: avoid') hbs.2 hbody
          (sub_cons_var hsub y) hf.2⟩
  termination_by bs body => sizeOf bs + sizeOf body
end

omit sv in
theorem freshIn_avoidsBinder (e : Expr) (t : VarId) (env : List VarId)
    (hav : avoidsBinder t e = true) (hf : freshIn env e = true) :
    freshIn (t :: env) e = true := by
  refine freshIn_avoidsBinder_aux e t env (t :: env) hav (fun z hz => ?_) hf
  rw [envLookupT_cons] at hz
  split at hz
  · rename_i htz; exact .inr htz
  · simp only [Option.isSome_map] at hz; exact .inl hz

omit sv in
theorem isPureAtomOrDataLit_fresh (fields : Expr) (env : List VarId)
    (h : isPureAtomOrDataLit fields = true) : freshIn env fields = true := by
  cases fields with
  | Var _ => simp [freshIn]
  | Lit _ => simp [freshIn]
  | _ => simp [isPureAtomOrDataLit] at h

omit sv in
theorem equalsDataRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (equalsDataRewrite Γ x) = true := by
  unfold equalsDataRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, hx.1.2.2⟩, hx.2.2⟩
    · exact hx
  · split
    · split
      · simp [freshIn]
      · exact hx
    · exact hx
  · exact hx

omit sv in
theorem reflexiveVarRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (reflexiveVarRewrite Γ x) = true := by
  unfold reflexiveVarRewrite
  split
  · split
    · split <;> (try exact hx) <;> (split <;> simp [freshIn, hx])
    · exact hx
  · exact hx

omit sv in
theorem unConstrCaseRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (unConstrCaseRewrite Γ x) = true := by
  unfold unConstrCaseRewrite
  split
  · rename_i arg t f body
    split
    · rename_i k fields
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        simp only [freshIn, freshInList, Bool.and_eq_true] at hx
        have hff : freshIn env fields = true := by simpa using hx.1.2.2
        have hlam : (envLookupT env t).isNone = true ∧
            (envLookupT (t :: env) f).isNone = true ∧
            freshIn (f :: t :: env) body = true := by
          simpa [freshIn, Bool.and_eq_true] using hx.2.1
        rw [freshIn_let_cons, freshIn_let_single]
        simp only [Bool.and_eq_true]
        refine ⟨⟨by simp [freshIn], hlam.1⟩, ?_⟩
        rw [freshIn_let_single]
        simp only [Bool.and_eq_true]
        exact ⟨⟨freshIn_avoidsBinder fields t env hcond.2 hff, hlam.2.1⟩, hlam.2.2⟩
      · exact hx
    · split
      · rename_i k fields _
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [freshIn, freshInList, Bool.and_eq_true] at hx
          have hlam : (envLookupT env t).isNone = true ∧
              (envLookupT (t :: env) f).isNone = true ∧
              freshIn (f :: t :: env) body = true := by
            simpa [freshIn, Bool.and_eq_true] using hx.2.1
          rw [freshIn_let_cons, freshIn_let_single]
          simp only [Bool.and_eq_true]
          refine ⟨⟨by simp [freshIn], hlam.1⟩, ?_⟩
          rw [freshIn_let_single]
          simp only [Bool.and_eq_true]
          exact ⟨⟨freshIn_avoidsBinder fields t env hcond.2
            (isPureAtomOrDataLit_fresh fields env hcond.1.1.2), hlam.2.1⟩, hlam.2.2⟩
        · exact hx
      · exact hx
    · exact hx
  · exact hx

omit sv in
theorem mkNilRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (mkNilRewrite Γ x) = true := by
  unfold mkNilRewrite
  split
  · split
    · simp [freshIn]
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · exact hx

omit sv in
theorem dataIdentityRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (dataIdentityRewrite Γ x) = true :=
  mkNilRewrite_fresh
    (unConstrCaseRewrite_fresh
      (reflexiveVarRewrite_fresh
        (equalsDataRewrite_fresh hx)))

omit sv in
theorem dataIdentityBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (dataIdentityWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (dataIdentityWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (dataIdentityBindings Γ bindings).1
          (dataIdentityWalk (dataIdentityBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [dataIdentityBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [dataIdentityBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      dataIdentityBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, dataIdentityWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem dataIdentityWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (dataIdentityWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [dataIdentityWalk.eq_1]
    have hbinds := dataIdentityBindings_fresh body
      (fun Γ' env' hf' => dataIdentityWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => dataIdentityWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [dataIdentityWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataIdentityWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [dataIdentityWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataIdentityWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [dataIdentityWalk.eq_4]
    apply dataIdentityRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataIdentityWalk_fresh f Γ env hf.1, dataIdentityWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [dataIdentityWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact dataIdentityWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [dataIdentityWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact dataIdentityWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [dataIdentityWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact dataIdentityWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [dataIdentityWalk.eq_8]
    apply dataIdentityRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨dataIdentityWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact dataIdentityWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [dataIdentityWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [dataIdentityWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [dataIdentityWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [dataIdentityWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `FactRel` and top-level `simplifyDataIdentity_refines` -/

omit sv in
private theorem dataKind_ne_of_bne {dk₁ dk₂ : DataKind} (h : (dk₁ != dk₂) = true) : dk₁ ≠ dk₂ := by
  intro hab
  subst hab
  cases dk₁ with
  | constr _ => simp [bne, BEq.beq, instBEqDataKind.beq] at h
  | _ => exact absurd h (by decide)

theorem equalsDataRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (equalsDataRewrite Γ x) := by
  unfold equalsDataRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact equalsData_bData_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i ka kb hka hkb
      split
      · rename_i hne
        exact equalsData_disjoint_factRel hka hkb (dataKind_ne_of_bne hne)
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem reflexiveVarRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (reflexiveVarRewrite Γ x) := by
  unfold reflexiveVarRewrite
  split
  · split
    · rename_i hlr
      split
      · split
        · rename_i hkd; exact self_data_factRel hlr hkd
        · exact FactRel.refl _ _ _ _
      · split
        · rename_i hbb
          exact self_bytestring_factRel rfl hlr hbb (fun bs hok => eval_equalsByteString_self bs hok)
        · exact FactRel.refl _ _ _ _
      · split
        · rename_i hbb
          exact self_bytestring_factRel rfl hlr hbb (fun bs hok => eval_lessThanByteString_self bs hok)
        · exact FactRel.refl _ _ _ _
      · split
        · rename_i hbb
          exact self_bytestring_factRel rfl hlr hbb
            (fun bs hok => eval_lessThanEqualsByteString_self bs hok)
        · exact FactRel.refl _ _ _ _
      · split
        · rename_i hks; exact self_string_factRel hlr hks
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem unConstrCaseRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (unConstrCaseRewrite Γ x) := by
  unfold unConstrCaseRewrite
  split
  · split
    · rename_i k fields
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact unConstrCase_direct_factRel hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2
      · exact FactRel.refl _ _ _ _
    · split
      · rename_i k fields hres
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          exact unConstrCase_var_factRel hres hcond.1.1.2 hcond.1.2
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem mkNilRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (mkNilRewrite Γ x) := by
  unfold mkNilRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact mkNilData_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact mkNilPairData_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem dataIdentityRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (dataIdentityRewrite Γ x) := by
  unfold dataIdentityRewrite
  refine (equalsDataRewrite_factRel Γ x).trans (reflexiveVarRewrite_factRel Γ _)
    (fun _ _ hf => equalsDataRewrite_fresh hf)
    |>.trans (unConstrCaseRewrite_factRel Γ _)
      (fun _ _ hf => reflexiveVarRewrite_fresh (equalsDataRewrite_fresh hf))
    |>.trans (mkNilRewrite_factRel Γ _)
      (fun _ _ hf => unConstrCaseRewrite_fresh (reflexiveVarRewrite_fresh (equalsDataRewrite_fresh hf)))

theorem dataIdentityBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (dataIdentityWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (dataIdentityWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (dataIdentityWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (dataIdentityBindings Γ bindings).1
            (dataIdentityWalk (dataIdentityBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [dataIdentityBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [dataIdentityBindings.eq_2]
    simp only []
    have ih := dataIdentityBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb')) ((x, dataIdentityWalk Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (dataIdentityWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem dataIdentityWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (dataIdentityWalk Γ e)
  | .Let bindings body, Γ => by
    rw [dataIdentityWalk.eq_1]
    have hbinds := dataIdentityBindings_factRel body
      (fun Γ' => dataIdentityWalk_factRel body Γ')
      bindings (fun b _ Γ' => dataIdentityWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => dataIdentityWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [dataIdentityWalk.eq_2]
    exact (dataIdentityWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [dataIdentityWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [dataIdentityWalk.eq_2]
      exact (dataIdentityWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [dataIdentityWalk.eq_4]
    refine ((dataIdentityWalk_factRel f Γ).app (dataIdentityWalk_factRel a Γ)).trans
      (dataIdentityRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataIdentityWalk_fresh f Γ env hf.1, dataIdentityWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [dataIdentityWalk.eq_5]
    exact (dataIdentityWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [dataIdentityWalk.eq_6]
    exact (dataIdentityWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [dataIdentityWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => dataIdentityWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [dataIdentityWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (dataIdentityWalk Γ c) :=
      fun c _ => dataIdentityWalk_factRel c Γ
    refine (FactRel.case (dataIdentityWalk_factRel scrut Γ)
      (listRel_attach_map alts _ ihalts)).trans (dataIdentityRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨dataIdentityWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact dataIdentityWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _ => by rw [dataIdentityWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [dataIdentityWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [dataIdentityWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [dataIdentityWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.DataIdentity

namespace Moist.Verified.DataIdentity

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR
open Moist.Verified.ShapeFacts Moist.Verified.ShapeFacts.DataIdentity

/-- Pass M26 (`simplifyDataIdentity`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyDataIdentity_refines (e : Expr) :
    MIRCtxRefines e (simplifyDataIdentity e) := by
  unfold simplifyDataIdentity
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (dataIdentityWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.DataIdentity

