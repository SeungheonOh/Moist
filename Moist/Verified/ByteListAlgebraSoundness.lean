import Lean
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.Verified.ShapesSoundness.Simplify

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of ByteString & Builtin-List Algebraic Simplifications (`byteListAlgebra`)

Proves `byteListAlgebra_refines : MIRCtxRefines e (byteListAlgebra e)` for every
`SemVariant` (`C` and `E`):

1. Soundness of local shape predicates (`knownByteString`, `boundedString`,
   `boundedByteString`, `knownData`, `knownDataPair`, `knownDataList`,
   `knownPairDataList`, `knownList`).
2. Builtin evaluation identities for `ShiftByteString`, `RotateByteString`,
   `SliceByteString`, `ReplicateByte`, `ConsByteString`, `AppendByteString`,
   `LengthOfByteString`, `DropList`, `MkCons`, `HeadList`, `TailList`, `NullList`.
3. `FactRel` soundness for all 8 algebraic rewrites, freshness preservation
   (`byteListAlgebraWalk_fresh`), and top-level `byteListAlgebra_refines`.
-/

namespace Moist.Verified.ShapeFacts.ByteListAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ByteListAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess constructorPair
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

/-! ## Value predicates -/

def ByteStringValue (v : CekValue) : Prop := ∃ bs, v = .VCon (.ByteString bs)

def BoundedStringValue (v : CekValue) : Prop :=
  ∃ s, v = .VCon (.String s) ∧ s.utf8ByteSize ≤ maxBoundByteString

def BoundedByteStringValue (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ cByteStringOk sv bs = true

def DataValue (v : CekValue) : Prop := ∃ d, v = .VCon (.Data d)

def DataPairValue (v : CekValue) : Prop :=
  ∃ d₁ d₂, v = .VCon (.Pair (.Data d₁, .Data d₂))

def DataListValue (v : CekValue) : Prop := ∃ ds, v = .VCon (.dataList ds)

def PairDataListValue (v : CekValue) : Prop := ∃ ps, v = .VCon (.pairDataList ps)

/-! ## Builtin result shapes -/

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
  · -- ConstrData
    rw [show valueArity (expectedArgs .ConstrData) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc; cases hds; exact ⟨_, rfl⟩
    · cases hc
  · -- MapData
    rw [show valueArity (expectedArgs .MapData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · obtain ⟨ps, _, hps⟩ := Option.bind_eq_some_iff.mp hc; cases hps; exact ⟨_, rfl⟩
    · cases hc
  · -- ListData
    rw [show valueArity (expectedArgs .ListData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    dsimp [evalBuiltinConst] at hc
    split at hc
    · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc; cases hds; exact ⟨_, rfl⟩
    · cases hc
  · -- IData
    rw [show valueArity (expectedArgs .IData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · -- BData
    rw [show valueArity (expectedArgs .BData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · -- ValueData
    rw [show valueArity (expectedArgs .ValueData) = 1 from rfl] at hlen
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
    (hlist : ∀ w ∈ vs, PairDataListValue w) (h : evalBuiltin .HeadList vs = some v) : DataPairValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨ps, rfl⟩ := hlist w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'
  cases ps with
  | nil => cases hc
  | cons p ps' => cases hc; exact ⟨p.1, p.2, rfl⟩

theorem unListData_dataList_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (h : evalBuiltin .UnListData vs = some v) : DataListValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases c <;> (try cases hc)
  rename_i d
  cases d <;> cases hc
  exact ⟨_, rfl⟩

theorem unMapData_pairDataList_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (h : evalBuiltin .UnMapData vs = some v) : PairDataListValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases c <;> (try cases hc)
  rename_i d
  cases d <;> cases hc
  exact ⟨_, rfl⟩

theorem mkNilData_dataList_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (h : evalBuiltin .MkNilData vs = some v) : DataListValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases c <;> cases hc
  exact ⟨[], rfl⟩

theorem mkNilPairData_pairDataList_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (h : evalBuiltin .MkNilPairData vs = some v) : PairDataListValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨c, r, rfl, hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases c <;> cases hc
  exact ⟨[], rfl⟩

theorem sndPair_dataList_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (hpair : ∀ w ∈ vs, PairValue w) (h : evalBuiltin .SndPair vs = some v) : DataListValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨i, fields, rfl⟩ := hpair w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'; cases hc
  exact ⟨fields, rfl⟩

theorem tailList_dataList_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (hlist : ∀ w ∈ vs, DataListValue w) (h : evalBuiltin .TailList vs = some v) : DataListValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨ds, rfl⟩ := hlist w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'
  cases ds with
  | nil => cases hc
  | cons _ ds' => cases hc; exact ⟨ds', rfl⟩

theorem tailList_pairDataList_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 1)
    (hlist : ∀ w ∈ vs, PairDataListValue w) (h : evalBuiltin .TailList vs = some v) : PairDataListValue v := by
  obtain ⟨w, rfl⟩ := single_of_length hlen
  obtain ⟨ps, rfl⟩ := hlist w (.head _)
  obtain ⟨c, r, hc', hc, rfl⟩ := evalBuiltin_single (by decide) h
  cases hc'
  cases ps with
  | nil => cases hc
  | cons _ ps' => cases hc; exact ⟨ps', rfl⟩

theorem dropList_dataList_result {wn wa v : CekValue}
    (hlist : DataListValue wa) (h : evalBuiltin .DropList [wa, wn] = some v) : DataListValue v := by
  obtain ⟨ds, rfl⟩ := hlist
  cases wn with
  | VCon cn =>
    rw [show [CekValue.VCon (.dataList ds), CekValue.VCon cn] =
      [Const.dataList ds, cn].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl] at h
    cases cn <;> (try cases h)
    rename_i n
    dsimp [evalBuiltinConst, Const.dataList] at h
    split at h
    · cases h; exact ⟨ds, rfl⟩
    · split at h
      · cases h
        refine ⟨ds.drop n.toNat, ?_⟩
        simp [Const.dataList, List.map_drop]
      · split at h
        · cases h; exact ⟨[], rfl⟩
        · cases h
  | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at h

theorem dropList_pairDataList_result {wn wa v : CekValue}
    (hlist : PairDataListValue wa) (h : evalBuiltin .DropList [wa, wn] = some v) : PairDataListValue v := by
  obtain ⟨ps, rfl⟩ := hlist
  cases wn with
  | VCon cn =>
    rw [show [CekValue.VCon (.pairDataList ps), CekValue.VCon cn] =
      [Const.pairDataList ps, cn].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl] at h
    cases cn <;> (try cases h)
    rename_i n
    dsimp [evalBuiltinConst, Const.pairDataList] at h
    split at h
    · cases h; exact ⟨ps, rfl⟩
    · split at h
      · cases h
        refine ⟨ps.drop n.toNat, ?_⟩
        simp [Const.pairDataList, List.map_drop]
      · split at h
        · cases h; exact ⟨[], rfl⟩
        · cases h
  | _ => simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at h

theorem mkCons_dataList_result {wh wt v : CekValue}
    (hh : DataValue wh) (ht : DataListValue wt) (h : evalBuiltin .MkCons [wt, wh] = some v) :
    DataListValue v := by
  obtain ⟨d, rfl⟩ := hh
  obtain ⟨ds, rfl⟩ := ht
  rw [show [CekValue.VCon (.dataList ds), CekValue.VCon (.Data d)] =
    [Const.dataList ds, .Data d].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl] at h
  dsimp [evalBuiltinConst] at h
  simp [Const.dataList, constType, dataType] at h
  subst h
  exact ⟨d :: ds, rfl⟩

theorem mkCons_pairDataList_result {wh wt v : CekValue}
    (hh : DataPairValue wh) (ht : PairDataListValue wt) (h : evalBuiltin .MkCons [wt, wh] = some v) :
    PairDataListValue v := by
  obtain ⟨k, val, rfl⟩ := hh
  obtain ⟨ps, rfl⟩ := ht
  rw [show [CekValue.VCon (.pairDataList ps), CekValue.VCon (.Pair (.Data k, .Data val))] =
    [Const.pairDataList ps, .Pair (.Data k, .Data val)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at h
  dsimp [evalBuiltinConst] at h
  simp [Const.pairDataList, constType, pairDataType, dataType] at h
  subst h
  exact ⟨(k, val) :: ps, rfl⟩

/-! ## Soundness of `knownByteString`, `boundedString`, `boundedByteString` -/

variable {P : List VarId → CekEnv → Expr → CekValue → Prop}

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

/-! ## Soundness of `knownData`, `knownDataPair`, `knownDataList`, `knownPairDataList`, `knownList` -/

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

theorem ret_builtin_final {b : BuiltinFun} {args : List CekValue} {ea : ExpectedArgs}
    {wa r : CekValue} {π : Stack} (hhead : ea.head = .argV) (htail : ea.tail = none)
    (h : evalBuiltin b (wa :: args) = some r) :
    Reaches (.ret (.funV (.VBuiltin b args ea) :: π) wa) (.ret π r) := by
  refine ⟨1, ?_⟩
  show step (.ret (.funV (.VBuiltin b args ea) :: π) wa) = .ret π r
  simp only [step, hhead, htail, h]

theorem ret_builtin_partial {b : BuiltinFun} {args : List CekValue} {ea rest : ExpectedArgs}
    {wa : CekValue} {π : Stack} (hhead : ea.head = .argV) (htail : ea.tail = some rest) :
    Reaches (.ret (.funV (.VBuiltin b args ea) :: π) wa) (.ret π (.VBuiltin b (wa :: args) rest)) := by
  refine ⟨1, ?_⟩
  show step (.ret (.funV (.VBuiltin b args ea) :: π) wa) = .ret π (.VBuiltin b (wa :: args) rest)
  simp only [step, hhead, htail]

theorem ret_builtin_partial_arg {b : BuiltinFun} {args : List CekValue} {ea rest : ExpectedArgs}
    {wa : CekValue} {t : Term} {ρ : CekEnv} {π : Stack}
    (hhead : ea.head = .argV) (htail : ea.tail = some rest) :
    Reaches (.ret (.funV (.VBuiltin b args ea) :: .arg t ρ :: π) wa)
      (.compute (.funV (.VBuiltin b (wa :: args) rest) :: π) ρ t) :=
  reaches_trans (ret_builtin_partial hhead htail) (reaches_of_steps 1 rfl)

theorem dataShapes_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      FactsHold P Γ env ρ → EnvDistinct env → freshIn env e = true →
      lowerTotalExpr env e = some t → Halts ρ t v →
      (knownData n Γ e = true → DataValue v) ∧
      (knownDataPair n Γ e = true → DataPairValue v) ∧
      (knownDataList n Γ e = true → DataListValue v) ∧
      (knownPairDataList n Γ e = true → PairDataListValue v) := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero =>
    intro Γ e env ρ t v _ _ _ _ _
    simp [knownData, knownDataPair, knownDataList, knownPairDataList]
  | succ n ih =>
    intro Γ e env ρ t v hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        intro h
        first
          | simp only [knownData] at h
          | simp only [knownDataPair] at h
          | simp only [knownDataList] at h
          | simp only [knownPairDataList] at h
        cases hf : Γ.find? (fun entry => entry.1 == x) with
        | none => rw [hf] at h; cases h
        | some entry =>
          rw [hf] at h
          obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
          obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hP _ _ _ _ hp
          have ih' := ih Γ entry.2 hfacts' hd' hfr' ht' hv'
          first
            | exact ih'.1 (by simpa using h)
            | exact ih'.2.1 (by simpa using h)
            | exact ih'.2.2.1 (by simpa using h)
            | exact ih'.2.2.2 (by simpa using h)
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; cases c <;> simp [knownData] at h; exact ⟨_, rfl⟩
      · intro h
        cases c <;> simp [knownDataPair] at h
        rename_i p; obtain ⟨a, b⟩ := p
        cases a <;> cases b <;> (try cases h)
        exact ⟨_, _, rfl⟩
      · intro h
        cases c <;> simp [knownDataList] at h
        obtain ⟨rfl, hall⟩ := h
        obtain ⟨ds, rfl⟩ := data_items (List.all_eq_true.mpr hall)
        exact ⟨ds, rfl⟩
      · intro h
        cases c <;> simp [knownPairDataList] at h
        obtain ⟨rfl, hall⟩ := h
        obtain ⟨ps, rfl⟩ := pairData_items (List.all_eq_true.mpr hall)
        exact ⟨ps, rfl⟩
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      have mem_fresh : ∀ a ∈ alts, freshIn env a = true := by
        intro a ha
        have hfl := hfresh.2
        rw [freshInList_iff] at hfl
        exact hfl a ha
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        simp only [knownData, Bool.and_eq_true, List.all_eq_true] at h
        refine case_result DataValue hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        obtain ⟨d, rfl⟩ := (ih Γ a hfacts hd (mem_fresh a ha) hlowa hw).1 (h.2 a ha)
        exact ⟨_, rfl, ⟨d, rfl⟩⟩
      · intro h
        simp only [knownDataPair, Bool.and_eq_true, List.all_eq_true] at h
        refine case_result DataPairValue hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        obtain ⟨d₁, d₂, rfl⟩ := (ih Γ a hfacts hd (mem_fresh a ha) hlowa hw).2.1 (h.2 a ha)
        exact ⟨_, rfl, ⟨d₁, d₂, rfl⟩⟩
      · intro h
        simp only [knownDataList, Bool.and_eq_true, List.all_eq_true] at h
        refine case_result DataListValue hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        obtain ⟨ds, rfl⟩ := (ih Γ a hfacts hd (mem_fresh a ha) hlowa hw).2.2.1 (h.2 a ha)
        exact ⟨_, rfl, ⟨ds, rfl⟩⟩
      · intro h
        simp only [knownPairDataList, Bool.and_eq_true, List.all_eq_true] at h
        refine case_result PairDataListValue hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        obtain ⟨ps, rfl⟩ := (ih Γ a hfacts hd (mem_fresh a ha) hlowa hw).2.2.2 (h.2 a ha)
        exact ⟨_, rfl, ⟨ps, rfl⟩⟩
    | App f a =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- knownData (App f a)
        intro h
        simp only [knownData] at h
        split at h
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .FstPair) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hpair := (ih Γ a hfacts hd hfresh.2 hta hwa).2.1 h
          have h1 : valueArity (expectedArgs .FstPair) = 1 := rfl
          rw [h1] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          exact fstPair_data_result hlen (by simpa using hpair) heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .SndPair) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hpair := (ih Γ a hfacts hd hfresh.2 hta hwa).2.1 h
          have h1 : valueArity (expectedArgs .SndPair) = 1 := rfl
          rw [h1] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          exact sndPair_data_result hlen (by simpa using hpair) heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .HeadList) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hlist := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.1 h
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
      · -- knownDataPair (App f a)
        intro h
        simp only [knownDataPair] at h
        split at h
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .HeadList) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hlist := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.2 h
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
      · -- knownDataList (App f a)
        intro h
        simp only [knownDataList] at h
        split at h
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .UnListData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact unListData_dataList_result hlen heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .MkNilData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact mkNilData_dataList_result hlen heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .SndPair) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hpair := constructorPair_sound hProd n Γ a h hfacts hd hta hwa
          have h1 : valueArity (expectedArgs .SndPair) = 1 := rfl
          rw [h1] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          exact sndPair_dataList_result hlen (by simpa using hpair) heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .TailList) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hlist := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.1 h
          have h1 : valueArity (expectedArgs .TailList) = 1 := rfl
          rw [h1] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          exact tailList_dataList_result hlen (by simpa using hlist) heval
        · rename_i dropArg hhead
          obtain ⟨k, m, e₁, t₁, tdrop, w₁, wdrop, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hhead hfacts hd hfresh.1 htf hwf
          have hbp : builtinProtocolAfterSuccess (resolveHead m Γ e₁) =
              some (.DropList, .more .argV (.one .argV)) := by rw [hres₁]; rfl
          have hstate₁ := resolveHead_protocol hProd m Γ e₁ hbp hfacts' hd' ht₁ hw₁
          have heval := eval_of_apply_second rfl hstate₁ happ rest
          have hlist := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.1 h
          exact dropList_dataList_result hlist heval
        · rename_i headExpr hhead
          simp only [Bool.and_eq_true] at h
          obtain ⟨hkh, hkt⟩ := h
          obtain ⟨k, m, e₁, t₁, th, w₁, wh, _, _, hres₁, ht₁, hth, hw₁, hwh, happ, _, hfh, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hhead hfacts hd hfresh.1 htf hwf
          have hbp : builtinProtocolAfterSuccess (resolveHead m Γ e₁) =
              some (.MkCons, .more .argV (.one .argV)) := by rw [hres₁]; rfl
          have hstate₁ := resolveHead_protocol hProd m Γ e₁ hbp hfacts' hd' ht₁ hw₁
          have heval := eval_of_apply_second rfl hstate₁ happ rest
          have hdv := (ih Γ headExpr hfacts' hd' hfh hth hwh).1 hkh
          have hdlv := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.1 hkt
          exact mkCons_dataList_result hdv hdlv heval
        · cases h
      · -- knownPairDataList (App f a)
        intro h
        simp only [knownPairDataList] at h
        split at h
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .UnMapData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact unMapData_pairDataList_result hlen heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .MkNilPairData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact mkNilPairData_pairDataList_result hlen heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .TailList) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hlist := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.2 h
          have h1 : valueArity (expectedArgs .TailList) = 1 := rfl
          rw [h1] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          exact tailList_pairDataList_result hlen (by simpa using hlist) heval
        · rename_i dropArg hhead
          obtain ⟨k, m, e₁, t₁, tdrop, w₁, wdrop, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hhead hfacts hd hfresh.1 htf hwf
          have hbp : builtinProtocolAfterSuccess (resolveHead m Γ e₁) =
              some (.DropList, .more .argV (.one .argV)) := by rw [hres₁]; rfl
          have hstate₁ := resolveHead_protocol hProd m Γ e₁ hbp hfacts' hd' ht₁ hw₁
          have heval := eval_of_apply_second rfl hstate₁ happ rest
          have hlist := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.2 h
          exact dropList_pairDataList_result hlist heval
        · rename_i headExpr hhead
          simp only [Bool.and_eq_true] at h
          obtain ⟨hkh, hkt⟩ := h
          obtain ⟨k, m, e₁, t₁, th, w₁, wh, _, _, hres₁, ht₁, hth, hw₁, hwh, happ, _, hfh, hfacts', hd'⟩ :=
            resolveHead_app_unfold hP n Γ f hhead hfacts hd hfresh.1 htf hwf
          have hbp : builtinProtocolAfterSuccess (resolveHead m Γ e₁) =
              some (.MkCons, .more .argV (.one .argV)) := by rw [hres₁]; rfl
          have hstate₁ := resolveHead_protocol hProd m Γ e₁ hbp hfacts' hd' ht₁ hw₁
          have heval := eval_of_apply_second rfl hstate₁ happ rest
          have hdpv := (ih Γ headExpr hfacts' hd' hfh hth hwh).2.1 hkh
          have hpdlv := (ih Γ a hfacts hd hfresh.2 hta hwa).2.2.2 hkt
          exact mkCons_pairDataList_result hdpv hpdlv heval
        · cases h
    | _ => simp [knownData, knownDataPair, knownDataList, knownPairDataList]

theorem knownData_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (h : knownData n Γ e = true) (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true) (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    DataValue v :=
  (dataShapes_sound hP n Γ e hfacts hd hfresh hlow hv).1 h

theorem knownDataPair_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (h : knownDataPair n Γ e = true) (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true) (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    DataPairValue v :=
  (dataShapes_sound hP n Γ e hfacts hd hfresh hlow hv).2.1 h

theorem knownDataList_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (h : knownDataList n Γ e = true) (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true) (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    DataListValue v :=
  (dataShapes_sound hP n Γ e hfacts hd hfresh hlow hv).2.2.1 h

theorem knownPairDataList_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
    {t : Term} {v : CekValue}
    (h : knownPairDataList n Γ e = true) (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true) (hlow : lowerTotalExpr env e = some t) (hv : Halts ρ t v) :
    PairDataListValue v :=
  (dataShapes_sound hP n Γ e hfacts hd hfresh hlow hv).2.2.2 h

theorem knownList_sound (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownList n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v → ListValue v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownList] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    simp only [knownList, Bool.or_eq_true] at h
    rcases h with (hdl | hpdl) | h
    · obtain ⟨ds, rfl⟩ := knownDataList_sound hP (n + 1) Γ e hdl hfacts hd hfresh hlow hv
      trivial
    · obtain ⟨ps, rfl⟩ := knownPairDataList_sound hP (n + 1) Γ e hpdl hfacts hd hfresh hlow hv
      trivial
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
      | Lit lit =>
        obtain ⟨c, ty⟩ := lit
        rw [lowerTotalExpr_lit] at hlow; cases hlow
        rw [halts_constant hv]
        cases c <;> simp at h
        trivial
      | App f a =>
        dsimp only at h
        simp only [freshIn, Bool.and_eq_true] at hfresh
        obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
        obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
        split at h
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .UnListData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact unListData_result hlen heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .UnMapData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨ps, rfl⟩ := unMapData_pairDataList_result hlen heval
          trivial
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .MkNilData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨ds, rfl⟩ := mkNilData_dataList_result hlen heval
          trivial
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .MkNilPairData) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨ps, rfl⟩ := mkNilPairData_pairDataList_result hlen heval
          trivial
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .TailList) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact tailList_result hlen heval
        · rename_i dropArg hhead
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.DropList, .one .argV) := by
            rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .DropList) = 2 from rfl] at hlen
          rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _⟩⟩⟩ <;> simp at hlen
          cases c1 <;> (try cases hc) <;> cases c2 <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · cases hc; trivial
          · split at hc
            · cases hc; trivial
            · split at hc <;> cases hc; trivial
        · rename_i headArg hhead
          have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.MkCons, .one .argV) := by
            rw [hhead]; rfl
          have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          simp only [evalBuiltin, evalBuiltinPassThrough] at heval
          cases hc : extractConsts (wa :: args) with
          | none => rw [hc] at heval; cases heval
          | some cs =>
            rw [hc] at heval
            have hcs := extractConsts_length hc
            rw [← hcs, show valueArity (expectedArgs .MkCons) = 2 from rfl] at hlen
            rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _⟩⟩⟩ <;> simp at hlen
            cases c1 <;> (try cases heval)
            rename_i ty₁ l₁
            dsimp [evalBuiltinConst] at heval
            by_cases hty : constType c2 = ty₁
            · simp [hty] at heval; cases heval; trivial
            · simp [hty] at heval
        · rename_i hhead
          have hstate := resolveHead_protocol hProd n Γ f (b := .SndPair) (by rw [hhead]; rfl)
            hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hpair := constructorPair_sound hProd n Γ a h hfacts hd hta hwa
          have h1 : valueArity (expectedArgs .SndPair) = 1 := rfl
          rw [h1] at hlen
          have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hargs
          exact sndPair_result hlen (by simpa using hpair) heval
        · cases h
      | Case s alts =>
        simp only [freshIn, Bool.and_eq_true] at hfresh
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
        refine case_result ListValue hv ?_
        intro alt hmem w hw
        obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
        have hfa : freshIn env a = true := by
          have hfl := hfresh.2
          rw [freshInList_iff] at hfl
          exact hfl a ha
        have hwa := ih Γ a (h.2 a ha) hfacts hd hfa hlowa hw
        cases w with
        | VCon c => exact ⟨c, rfl, hwa⟩
        | _ => simp [ListValue] at hwa
      | _ => simp at h

/-! ## Builtin evaluation lemmas -/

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

theorem eval_shiftByteString_zero (bs : ByteArray) :
    evalBuiltin .ShiftByteString [.VCon (.Integer 0), .VCon (.ByteString bs)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.Integer 0), .VCon (.ByteString bs)] =
      [Const.Integer 0, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hok : (!sv.ensurable || int64Ok 0) = true := by
    cases sv <;> simp [int64Ok, SemVariant.ensurable]
  rw [if_pos hok]
  delta_suffix "shiftBS"
  simp

theorem eval_rotateByteString_zero (bs : ByteArray) :
    evalBuiltin .RotateByteString [.VCon (.Integer 0), .VCon (.ByteString bs)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.Integer 0), .VCon (.ByteString bs)] =
      [Const.Integer 0, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hok : (!sv.ensurable || int64Ok 0) = true := by
    cases sv <;> simp [int64Ok, SemVariant.ensurable]
  rw [if_pos hok]
  delta_suffix "rotateBS"
  dsimp only
  split
  · rfl
  · simp

end PrivateUnfold

omit sv in
private theorem byteArray_extract_same (bs : ByteArray) (k : Nat) :
    bs.extract k k = ByteArray.empty := by
  apply ByteArray.ext
  simp [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, ByteArray.emptyWithCapacity]
  exact Nat.min_le_left _ _

theorem eval_sliceByteString_nonpos {s l : Int} {bs : ByteArray}
    (hs : int64Ok s = true) (hl : int64Ok l = true) (hle : l ≤ 0)
    (hok : cByteStringOk sv bs = true) :
    evalBuiltin .SliceByteString [.VCon (.ByteString bs), .VCon (.Integer l), .VCon (.Integer s)] =
      some (.VCon (.ByteString ByteArray.empty)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer l), .VCon (.Integer s)] =
      [Const.ByteString bs, .Integer l, .Integer s].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hs, hl, hok])]
  have hlen0 : (if l < 0 then 0 else l.toNat) = 0 := by
    split
    · rfl
    · omega
  rw [hlen0, Nat.add_zero]
  simp only [byteArray_extract_same]
  rfl

theorem eval_lengthOfByteString_replicateByte {n b : Int}
    (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    ∃ bs, evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] =
        some (.VCon (.ByteString bs)) ∧
      evalBuiltin .LengthOfByteString [.VCon (.ByteString bs)] = some (.VCon (.Integer n)) := by
  refine ⟨ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8), ?_, ?_⟩
  · rw [show [CekValue.VCon (.Integer b), .VCon (.Integer n)] =
        [Const.Integer b, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok b) = false := by
      simp [hb]; omega
    rw [if_neg (by simp [hcond])]
    rfl
  · rw [show [CekValue.VCon (.ByteString (ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8)))] =
        [Const.ByteString (ByteArray.mk (Array.replicate n.toNat b.toNat.toUInt8))].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    simp only [ByteArray.size, Array.size_replicate]
    have hof : (n.toNat : Int) = n := by omega
    change some (CekValue.VCon (Const.Integer (n.toNat : Int))) = _
    rw [hof]

omit sv in
private theorem byteArray_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp [ByteArray.append, ByteArray.copySlice, ByteArray.size]

theorem eval_lengthOfByteString_consByteString {w : Int} {bs : ByteArray}
    (hw : word8Ok w = true) (hok : cByteStringOk sv bs = true) :
    ∃ bs', evalBuiltin .ConsByteString [.VCon (.ByteString bs), .VCon (.Integer w)] =
        some (.VCon (.ByteString bs')) ∧
      evalBuiltin .LengthOfByteString [.VCon (.ByteString bs')] =
        some (.VCon (.Integer (1 + Int.ofNat bs.size))) ∧
      evalBuiltin .AddInteger [.VCon (.Integer (Int.ofNat bs.size)), .VCon (.Integer 1)] =
        some (.VCon (.Integer (1 + Int.ofNat bs.size))) := by
  refine ⟨ByteArray.mk #[w.toNat.toUInt8] ++ bs, ?_, ?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer w)] =
        [Const.ByteString bs, .Integer w].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hw, hok])]
    rfl
  · rw [show [CekValue.VCon (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ bs))] =
        [Const.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ bs)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [byteArray_size_append]
    have h1 : (ByteArray.mk #[w.toNat.toUInt8]).size = 1 := rfl
    rw [h1]
    have heq : ((1 + bs.size : Nat) : Int) = 1 + (bs.size : Int) := by omega
    change some (CekValue.VCon (Const.Integer ((1 + bs.size : Nat) : Int))) = _
    rw [heq]
  · rw [show [CekValue.VCon (.Integer (Int.ofNat bs.size)), .VCon (.Integer 1)] =
        [Const.Integer (Int.ofNat bs.size), .Integer 1].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hok1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
    have hok2 : cIntegerOk sv (bs.size : Int) = true := by
      cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq, maxBoundByteString] at hok
        apply cIntegerOk_of_natAbs_lt
        rw [Int.natAbs_natCast]
        omega
    rw [if_pos (by simp [hok1, hok2])]
    rfl

theorem eval_lengthOfByteString_appendByteString {a b : ByteArray}
    (ha : cByteStringOk sv a = true) (hb : cByteStringOk sv b = true) :
    evalBuiltin .AppendByteString [.VCon (.ByteString b), .VCon (.ByteString a)] =
        some (.VCon (.ByteString (a ++ b))) ∧
      evalBuiltin .LengthOfByteString [.VCon (.ByteString (a ++ b))] =
        some (.VCon (.Integer (Int.ofNat a.size + Int.ofNat b.size))) ∧
      evalBuiltin .AddInteger [.VCon (.Integer (Int.ofNat b.size)), .VCon (.Integer (Int.ofNat a.size))] =
        some (.VCon (.Integer (Int.ofNat a.size + Int.ofNat b.size))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show [CekValue.VCon (.ByteString b), .VCon (.ByteString a)] =
        [Const.ByteString b, .ByteString a].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [ha, hb])]
    rfl
  · rw [show [CekValue.VCon (.ByteString (a ++ b))] =
        [Const.ByteString (a ++ b)].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [byteArray_size_append]
    have heq : ((a.size + b.size : Nat) : Int) = (a.size : Int) + (b.size : Int) := by omega
    change some (CekValue.VCon (Const.Integer ((a.size + b.size : Nat) : Int))) = _
    rw [heq]
  · rw [show [CekValue.VCon (.Integer (Int.ofNat b.size)), .VCon (.Integer (Int.ofNat a.size))] =
        [Const.Integer (Int.ofNat b.size), .Integer (Int.ofNat a.size)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have hok : ∀ x : ByteArray, cByteStringOk sv x = true → cIntegerOk sv (x.size : Int) = true := by
      intro x hx
      cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq, maxBoundByteString] at hx
        apply cIntegerOk_of_natAbs_lt
        rw [Int.natAbs_natCast]
        omega
    rw [if_pos (by simp [hok a ha, hok b hb])]
    rfl

theorem eval_dropList_nonpos {n : Int} (hn : n ≤ 0) (ty : BuiltinType) (l : List Const) :
    evalBuiltin .DropList [.VCon (.ConstList ty l), .VCon (.Integer n)] =
      some (.VCon (.ConstList ty l)) := by
  rw [show [CekValue.VCon (.ConstList ty l), .VCon (.Integer n)] =
      [Const.ConstList ty l, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  by_cases hlt : n < 0
  · rw [if_pos hlt]; rfl
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [show ¬ (0 : Int) < 0 from Int.lt_irrefl 0, ↓reduceIte, Int.toNat_zero, List.drop_zero]
    rfl

theorem eval_mkCons_data (d : Moist.Plutus.Data) (ds : List Moist.Plutus.Data) :
    evalBuiltin .MkCons [.VCon (.dataList ds), .VCon (.Data d)] =
      some (.VCon (.dataList (d :: ds))) := by
  rw [show [CekValue.VCon (.dataList ds), .VCon (.Data d)] =
      [Const.dataList ds, .Data d].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp [Const.dataList, constType, dataType]

theorem eval_mkCons_pairData (d₁ d₂ : Moist.Plutus.Data) (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) :
    evalBuiltin .MkCons [.VCon (.pairDataList ps), .VCon (.Pair (.Data d₁, .Data d₂))] =
      some (.VCon (.pairDataList ((d₁, d₂) :: ps))) := by
  rw [show [CekValue.VCon (.pairDataList ps), .VCon (.Pair (.Data d₁, .Data d₂))] =
      [Const.pairDataList ps, .Pair (.Data d₁, .Data d₂)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp [Const.pairDataList, Const.pairData, constType, pairDataType, dataType]

theorem eval_headList_cons (ty : BuiltinType) (x : Const) (xs : List Const) :
    evalBuiltin .HeadList [.VCon (.ConstList ty (x :: xs))] = some (.VCon x) := by
  rw [show [CekValue.VCon (.ConstList ty (x :: xs))] =
      [Const.ConstList ty (x :: xs)].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_tailList_cons (ty : BuiltinType) (x : Const) (xs : List Const) :
    evalBuiltin .TailList [.VCon (.ConstList ty (x :: xs))] = some (.VCon (.ConstList ty xs)) := by
  rw [show [CekValue.VCon (.ConstList ty (x :: xs))] =
      [Const.ConstList ty (x :: xs)].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_nullList_cons (ty : BuiltinType) (x : Const) (xs : List Const) :
    evalBuiltin .NullList [.VCon (.ConstList ty (x :: xs))] = some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.ConstList ty (x :: xs))] =
      [Const.ConstList ty (x :: xs)].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  rfl

/-! ## Lowering helpers -/

omit sv in
theorem lowerTotalExpr_unary_builtin {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Builtin b) te := by
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
theorem lowerTotalExpr_forced1_unary {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Builtin b)) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Force (.Builtin b)) te := by
  obtain ⟨tf, te, htf, hte, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
theorem lowerTotalExpr_forced1_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Force (.Builtin b)) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Force (.Builtin b)) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, ht₁, rfl⟩ := lowerTotalExpr_forced1_unary htf
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
theorem lowerTotalExpr_ternary {env : List VarId} {b : BuiltinFun} {e₁ e₂ e₃ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.App (.Builtin b) e₁) e₂) e₃) = some t) :
    ∃ t₁ t₂ t₃, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      lowerTotalExpr env e₃ = some t₃ ∧
      t = .Apply (.Apply (.Apply (.Builtin b) t₁) t₂) t₃ := by
  obtain ⟨tf, t₃, htf, ht₃, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary htf
  exact ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, rfl⟩

/-! ## `FactRel` proofs for all 8 rewrites -/

/-- 1 & 2. `shiftByteString bs 0 ⟶ bs` and `rotateByteString bs 0 ⟶ bs` when `knownByteString 64 Γ bs`. -/
theorem shiftRotate_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {bs : Expr}
    (hb : b = .ShiftByteString ∨ b = .RotateByteString)
    (hk : knownByteString 64 Γ bs = true) :
    FactRel G PF Γ (.App (.App (.Builtin b) bs) (.Lit (.Integer 0, .AtomicType .TypeInteger))) bs := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨tbs, t0, htbs, ht0, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  refine ⟨tbs, htbs, ?_⟩
  intro ρ π henv hlen hπ hF
  have hhead : steps 4 (.compute π ρ (.Apply (.Apply (.Builtin b) tbs)
      (.Constant (.Integer 0, .AtomicType .TypeInteger)))) =
      .compute (.funV (.VBuiltin b [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ :: π) ρ tbs := by
    rcases hb with rfl | rfl <;> rfl
  refine obsRefines_of_reaches (reaches_of_steps 4 hhead) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ba, rfl⟩ := knownByteString_sound PF_produces 64 Γ bs hk hF hd htbs hv
  have hmid : Reaches
      (.ret (.funV (.VBuiltin b [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer 0, .AtomicType .TypeInteger)) ρ :: π) (.VCon (.ByteString ba)))
      (.ret π (.VCon (.ByteString ba))) := by
    rcases hb with rfl | rfl
    · refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact ret_builtin_final rfl rfl (eval_shiftByteString_zero ba)
    · refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact ret_builtin_final rfl rfl (eval_rotateByteString_zero ba)
  exact obsRefines_of_reaches hmid (reaches_refl _) (obsRefines_refl _)

/-- 3. `sliceByteString start len bs ⟶ retainEvalTraceFree base Γ bs #""` when
    `int64Ok start`, `int64Ok len`, `len ≤ 0`, and `boundedByteString 64 Γ bs`. -/
theorem sliceByteString_nonpos_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {s l : Int} {bs : Expr}
    (hs : int64Ok s = true) (hl : int64Ok l = true) (hle : l ≤ 0)
    (hbounded : boundedByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .SliceByteString)
        (.Lit (.Integer s, .AtomicType .TypeInteger)))
        (.Lit (.Integer l, .AtomicType .TypeInteger))) bs)
      (retainEvalTraceFree base Γ bs (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.2
  obtain ⟨ts, tl, tbs, hts, htl, htbs, rfl⟩ := lowerTotalExpr_ternary hlow
  rw [lowerTotalExpr_lit] at hts; cases hts
  rw [lowerTotalExpr_lit] at htl; cases htl
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
          (.Constant (.Integer s, .AtomicType .TypeInteger)))
          (.Constant (.Integer l, .AtomicType .TypeInteger))) tbs))
        (.compute (.funV (.VBuiltin .SliceByteString [.VCon (.Integer l), .VCon (.Integer s)] (.one .argV)) :: π) ρ tbs) := by
    intro π ρ
    refine reaches_trans (reaches_of_steps 5 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 2 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString),
      lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htotal.1 hF hd hfbs
      (wellSized_of_wellFormed henv) htbs
    obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
          (.Constant (.Integer s, .AtomicType .TypeInteger)))
          (.Constant (.Integer l, .AtomicType .TypeInteger))) tbs))
        (.ret π (.VCon (.ByteString ByteArray.empty))) := by
      refine reaches_trans (hhead π ρ) ?_
      refine reaches_trans (halts_on_stack hvbs _) ?_
      exact ret_builtin_final rfl rfl (eval_sliceByteString_nonpos hs hl hle hok)
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) tbs, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htbs, lowerTotalExpr_lit]; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vbs hvbs
      obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .SliceByteString [.VCon (.Integer l), .VCon (.Integer s)] (.one .argV)) :: π)
            (.VCon (.ByteString ba)))
          (.ret π (.VCon (.ByteString ByteArray.empty))) :=
        ret_builtin_final rfl rfl (eval_sliceByteString_nonpos hs hl hle hok)
      exact obsRefines_of_reaches hfin (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 4. `lengthOfByteString (replicateByte n b) ⟶ n` when `0 ≤ n ≤ 8192` and `word8Ok b`. -/
theorem lengthOf_replicateByte_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {n b : Int} (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    FactRel G PF Γ
      (.App (.Builtin .LengthOfByteString)
        (.App (.App (.Builtin .ReplicateByte)
          (.Lit (.Integer n, .AtomicType .TypeInteger)))
          (.Lit (.Integer b, .AtomicType .TypeInteger))))
      (.Lit (.Integer n, .AtomicType .TypeInteger)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨trep, htrep, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tn, tb, htn, htb, rfl⟩ := lowerTotalExpr_binary htrep
  rw [lowerTotalExpr_lit] at htn; cases htn
  rw [lowerTotalExpr_lit] at htb; cases htb
  refine ⟨.Constant (.Integer n, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨bs, hrep, hlenBs⟩ := eval_lengthOfByteString_replicateByte hn0 hn8 hb
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Builtin .LengthOfByteString)
        (.Apply (.Apply (.Builtin .ReplicateByte)
          (.Constant (.Integer n, .AtomicType .TypeInteger)))
          (.Constant (.Integer b, .AtomicType .TypeInteger)))))
      (.ret π (.VCon (.Integer n))) := by
    refine reaches_trans (reaches_of_steps 7 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_trans (ret_builtin_final rfl rfl hrep) (ret_builtin_final rfl rfl hlenBs)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- 5. `lengthOfByteString (consByteString w bs) ⟶ addInteger 1 (lengthOfByteString bs)`
    when `word8Ok w` and `boundedByteString 64 Γ bs`. -/
theorem lengthOf_consByteString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w : Int} {bs : Expr} (hw : word8Ok w = true) (hbounded : boundedByteString 64 Γ bs = true) :
    FactRel G PF Γ
      (.App (.Builtin .LengthOfByteString)
        (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, .AtomicType .TypeInteger))) bs))
      (.App (.App (.Builtin .AddInteger) (.Lit (.Integer 1, .AtomicType .TypeInteger)))
        (.App (.Builtin .LengthOfByteString) bs)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨tcons, htcons, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tw, tbs, htw, htbs, rfl⟩ := lowerTotalExpr_binary htcons
  rw [lowerTotalExpr_lit] at htw; cases htw
  refine ⟨.Apply (.Apply (.Builtin .AddInteger) (.Constant (.Integer 1, .AtomicType .TypeInteger)))
      (.Apply (.Builtin .LengthOfByteString) tbs), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, htbs]
  · intro ρ π henv hlen hπ hF
    have hlhs : Reaches
        (.compute π ρ (.Apply (.Builtin .LengthOfByteString)
          (.Apply (.Apply (.Builtin .ConsByteString) (.Constant (.Integer w, .AtomicType .TypeInteger))) tbs)))
        (.compute (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) ρ tbs) := by
      refine reaches_trans (reaches_of_steps 7 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 2 rfl
    have hrhs : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .AddInteger) (.Constant (.Integer 1, .AtomicType .TypeInteger)))
          (.Apply (.Builtin .LengthOfByteString) tbs)))
        (.compute (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) ::
          .funV (.VBuiltin .AddInteger [.VCon (.Integer 1)] (.one .argV)) :: π) ρ tbs) := by
      refine reaches_trans (reaches_of_steps 4 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 5 rfl
    refine obsRefines_of_reaches hlhs hrhs ?_
    refine obsRefines_of_continuation ?_
    intro vbs hvbs
    obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
    obtain ⟨ba', hcons, hlen', hadd⟩ := eval_lengthOfByteString_consByteString hw hok
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .ConsByteString [.VCon (.Integer w)] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) (.VCon (.ByteString ba)))
        (.ret π (.VCon (.Integer (1 + Int.ofNat ba.size)))) :=
      reaches_trans (ret_builtin_final rfl rfl hcons) (ret_builtin_final rfl rfl hlen')
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) ::
          .funV (.VBuiltin .AddInteger [.VCon (.Integer 1)] (.one .argV)) :: π) (.VCon (.ByteString ba)))
        (.ret π (.VCon (.Integer (1 + Int.ofNat ba.size)))) := by
      have hlen0 : evalBuiltin .LengthOfByteString [.VCon (.ByteString ba)] =
          some (.VCon (.Integer (Int.ofNat ba.size))) := by
        rw [show [CekValue.VCon (.ByteString ba)] = [Const.ByteString ba].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl]
        rfl
      exact reaches_trans (ret_builtin_final rfl rfl hlen0) (ret_builtin_final rfl rfl hadd)
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- 6. `lengthOfByteString (appendByteString a b) ⟶ addInteger (lengthOfByteString a) (lengthOfByteString b)`
    when `boundedByteString 64 Γ a && boundedByteString 64 Γ b`. -/
theorem lengthOf_appendByteString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a b : Expr} (ha : boundedByteString 64 Γ a = true) (hb : boundedByteString 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.Builtin .LengthOfByteString) (.App (.App (.Builtin .AppendByteString) a) b))
      (.App (.App (.Builtin .AddInteger) (.App (.Builtin .LengthOfByteString) a))
        (.App (.Builtin .LengthOfByteString) b)) := by
  intro env t hG hd hfresh _ _ hlow
  obtain ⟨tapp, htapp, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨ta, tb, hta, htb, rfl⟩ := lowerTotalExpr_binary htapp
  refine ⟨.Apply (.Apply (.Builtin .AddInteger) (.Apply (.Builtin .LengthOfByteString) ta))
      (.Apply (.Builtin .LengthOfByteString) tb), ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb]
  · intro ρ π henv hlen hπ hF
    refine obsRefines_of_reaches (reaches_of_steps 7 rfl) (reaches_of_steps 7 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨ba, rfl, hoka⟩ := boundedByteString_sound PF_produces 64 Γ a ha hF hd hta hva
    have hlenA : evalBuiltin .LengthOfByteString [.VCon (.ByteString ba)] =
        some (.VCon (.Integer (Int.ofNat ba.size))) := by
      rw [show [CekValue.VCon (.ByteString ba)] = [Const.ByteString ba].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hrhsMid : Reaches
        (.ret (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) ::
          .funV (.VBuiltin .AddInteger [] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Builtin .LengthOfByteString) tb) ρ :: π) (.VCon (.ByteString ba)))
        (.compute (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) ::
          .funV (.VBuiltin .AddInteger [.VCon (.Integer (Int.ofNat ba.size))] (.one .argV)) :: π) ρ tb) :=
      reaches_trans (ret_builtin_final rfl rfl hlenA)
        (reaches_trans (ret_builtin_partial_arg rfl rfl) (reaches_of_steps 3 rfl))
    refine obsRefines_of_reaches (reaches_of_steps 2 rfl) hrhsMid ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨bb, rfl, hokb⟩ := boundedByteString_sound PF_produces 64 Γ b hb hF hd htb hvb
    obtain ⟨happ, hlenAB, hadd⟩ := eval_lengthOfByteString_appendByteString hoka hokb
    have hlenB : evalBuiltin .LengthOfByteString [.VCon (.ByteString bb)] =
        some (.VCon (.Integer (Int.ofNat bb.size))) := by
      rw [show [CekValue.VCon (.ByteString bb)] = [Const.ByteString bb].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString ba)] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) (.VCon (.ByteString bb)))
        (.ret π (.VCon (.Integer (Int.ofNat ba.size + Int.ofNat bb.size)))) :=
      reaches_trans (ret_builtin_final rfl rfl happ) (ret_builtin_final rfl rfl hlenAB)
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) ::
          .funV (.VBuiltin .AddInteger [.VCon (.Integer (Int.ofNat ba.size))] (.one .argV)) :: π)
          (.VCon (.ByteString bb)))
        (.ret π (.VCon (.Integer (Int.ofNat ba.size + Int.ofNat bb.size)))) :=
      reaches_trans (ret_builtin_final rfl rfl hlenB) (ret_builtin_final rfl rfl hadd)
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- 7. `dropList n xs ⟶ xs` when `n ≤ 0` and `knownList 64 Γ xs`. -/
theorem dropList_nonpos_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {n : Int} {xs : Expr} (hn : n ≤ 0) (hk : knownList 64 Γ xs = true) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, .AtomicType .TypeInteger))) xs)
      xs := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfxs : freshIn env xs = true := hfresh.2
  obtain ⟨tn, txs, htn, htxs, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at htn; cases htn
  refine ⟨txs, htxs, ?_⟩
  intro ρ π henv hlen hπ hF
  have hlhs : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .DropList))
        (.Constant (.Integer n, .AtomicType .TypeInteger))) txs))
      (.compute (.funV (.VBuiltin .DropList [.VCon (.Integer n)] (.one .argV)) :: π) ρ txs) := by
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact reaches_of_steps 2 rfl
  refine obsRefines_of_reaches hlhs (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vxs hvxs
  have hlist := knownList_sound PF_hP 64 Γ xs hk hF hd hfxs htxs hvxs
  cases vxs with
  | VCon c =>
    cases c with
    | ConstList ty l =>
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .DropList [.VCon (.Integer n)] (.one .argV)) :: π)
            (.VCon (.ConstList ty l)))
          (.ret π (.VCon (.ConstList ty l))) :=
        ret_builtin_final rfl rfl (eval_dropList_nonpos hn ty l)
      exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)
    | _ => simp [ListValue] at hlist
  | _ => simp [ListValue] at hlist

/-- Compatibility predicate on values of `(h, t)` for `mkCons`: either `(Data, DataList)` or
    `(PairData, PairDataList)`. -/
def MkConsCompatVal (vh vt : CekValue) : Prop :=
  (DataValue vh ∧ DataListValue vt) ∨ (DataPairValue vh ∧ PairDataListValue vt)

theorem mkCons_compat_sound {Γ : List (VarId × Expr)} {h t : Expr}
    (hcompat : mkConsCompatible Γ h t = true)
    {env : List VarId} {ρ : CekEnv} {th tt : Term} {vh vt : CekValue}
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (hfh : freshIn env h = true) (hft : freshIn env t = true)
    (hth : lowerTotalExpr env h = some th) (htt : lowerTotalExpr env t = some tt)
    (hvh : Halts ρ th vh) (hvt : Halts ρ tt vt) :
    MkConsCompatVal vh vt := by
  simp only [mkConsCompatible, Bool.or_eq_true, Bool.and_eq_true] at hcompat
  rcases hcompat with ⟨hh, ht⟩ | ⟨hh, ht⟩
  · exact .inl ⟨knownData_sound PF_hP 64 Γ h hh hF hd hfh hth hvh,
      knownDataList_sound PF_hP 64 Γ t ht hF hd hft htt hvt⟩
  · exact .inr ⟨knownDataPair_sound PF_hP 64 Γ h hh hF hd hfh hth hvh,
      knownPairDataList_sound PF_hP 64 Γ t ht hF hd hft htt hvt⟩

theorem mkCons_compat_eval {vh vt : CekValue} (hc : MkConsCompatVal vh vt) :
    ∃ ty x xs, evalBuiltin .MkCons [vt, vh] = some (.VCon (.ConstList ty (x :: xs))) ∧
      .VCon x = vh ∧ .VCon (.ConstList ty xs) = vt := by
  rcases hc with ⟨⟨d, rfl⟩, ⟨ds, rfl⟩⟩ | ⟨⟨k, v, rfl⟩, ⟨ps, rfl⟩⟩
  · exact ⟨dataType, .Data d, ds.map Const.Data, eval_mkCons_data d ds, rfl, rfl⟩
  · exact ⟨pairDataType, .Pair (.Data k, .Data v), ps.map Const.pairData,
      eval_mkCons_pairData k v ps, rfl, rfl⟩

/-- 8a. `headList (mkCons h t) ⟶ preserveHeadConsEval base Γ h t` when `mkConsCompatible Γ h t`. -/
theorem headList_mkCons_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {h t : Expr} (hcompat : mkConsCompatible Γ h t = true) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .HeadList)) (.App (.App (.Force (.Builtin .MkCons)) h) t))
      (preserveHeadConsEval base Γ h t) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.2.1.2
  have hft : freshIn env t = true := hfresh.2.2
  obtain ⟨tcons, htcons, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .HeadList))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
          .arg tt ρ :: .funV (.VBuiltin .HeadList [] (.one .argV)) :: π) ρ th) :=
    fun π ρ => reaches_of_steps 11 rfl
  unfold preserveHeadConsEval
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨th, hth, ?_⟩
    intro ρ π henv hlen hπ hF
    refine obsRefines_of_reaches (hhead π ρ) (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vh hvh
    obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t htotal.1 hF hd hft
      (wellSized_of_wellFormed henv) htt
    obtain ⟨ty, x, xs, hcons, hx, _⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
    have hfin : Reaches
        (.ret (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
          .arg tt ρ :: .funV (.VBuiltin .HeadList [] (.one .argV)) :: π) vh)
        (.ret π vh) := by
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hvt _) ?_
      exact reaches_trans (ret_builtin_final rfl rfl hcons)
        (by rw [← hx]; exact ret_builtin_final rfl rfl (eval_headList_cons ty x xs))
    exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)
  · simp only []
    let m := max base (max (maxUidExpr h) (maxUidExpr t) + 1)
    let vhId : VarId := { uid := m, origin := .gen, hint := "head" }
    let unused : VarId := { uid := m + 1, origin := .gen, hint := "evaluated" }
    have hvh_ne : (unused == vhId) = false := by
      rw [VarId.beq_false_iff]; right; simp [unused, vhId]
    have hunused_t : (freeVars t).contains vhId = false := by
      apply maxUidExpr_fresh; simp [vhId, m]; omega
    have htt' : lowerTotalExpr (vhId :: env) t = some (renameTerm (shiftRename 1) tt) := by
      rw [MIR.lowerTotalExpr_prepend_unused env vhId t hunused_t, htt]; rfl
    have hvar : lowerTotalExpr (unused :: vhId :: env) (.Var vhId) = some (.Var 2) := by
      rw [lowerTotalExpr_var, envLookupT_cons_neq unused vhId _ hvh_ne,
        MIR.envLookupT_cons_of_beq (varId_beq_self vhId) env]
      rfl
    let tt' := renameTerm (shiftRename 1) tt
    let tgt : Term := .Apply (.Lam 0 (.Apply (.Lam 0 (.Var 2)) tt')) th
    have htgt : lowerTotalExpr env (.Let [(vhId, h, false), (unused, t, false)] (.Var vhId)) =
        some tgt := by
      rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, hth]
      dsimp only [bind, Option.bind]
      rw [lowerTotalExpr_let_single, htt', hvar]
      rfl
    refine ⟨tgt, htgt, ?_⟩
    intro ρ π henv hlen hπ hF
    refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro vh hvh
    have hws_vh : ValueWellFormed vh := by
      simp only [mkConsCompatible, Bool.or_eq_true, Bool.and_eq_true] at hcompat
      rcases hcompat with ⟨hh, _⟩ | ⟨hh, _⟩
      · obtain ⟨d, rfl⟩ := knownData_sound PF_hP 64 Γ h hh hF hd hfh hth hvh
        exact .vcon _
      · obtain ⟨d₁, d₂, rfl⟩ := knownDataPair_sound PF_hP 64 Γ h hh hF hd hfh hth hvh
        exact .vcon _
    have hclosedT := MIR.lowerTotalExpr_closedAt htt
    have hstk : StackWellFormed (.funV (.VLam (.Var 2) (ρ.extend vh)) :: π) :=
      .cons (.funV (.vlam (envWellFormed_extend env.length henv hlen hws_vh)
        (by simp [CekEnv.extend, CekEnv.length]; omega) (by simp [closedAt]))) hπ
    refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 4 rfl) ?_
    refine obsRefines_trans ?_ (obsEq_shift vh henv hstk hclosedT).1
    refine obsRefines_of_continuation ?_
    intro vt hvt
    obtain ⟨ty, x, xs, hcons, hx, _⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .HeadList [] (.one .argV)) :: π) vt)
        (.ret π vh) :=
      reaches_trans (ret_builtin_final rfl rfl hcons)
        (by rw [← hx]; exact ret_builtin_final rfl rfl (eval_headList_cons ty x xs))
    exact obsRefines_of_reaches hfinL (reaches_of_steps 2 (by
      simp [steps, step, CekEnv.extend, CekEnv.lookup])) (obsRefines_refl _)

/-- 8b. `tailList (mkCons h t) ⟶ retainEvalTraceFree base Γ h t` when `mkConsCompatible Γ h t`. -/
theorem tailList_mkCons_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {h t : Expr} (hcompat : mkConsCompatible Γ h t = true) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .TailList)) (.App (.App (.Force (.Builtin .MkCons)) h) t))
      (retainEvalTraceFree base Γ h t) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.2.1.2
  have hft : freshIn env t = true := hfresh.2.2
  obtain ⟨tcons, htcons, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .TailList))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
          .arg tt ρ :: .funV (.VBuiltin .TailList [] (.one .argV)) :: π) ρ th) :=
    fun π ρ => reaches_of_steps 11 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tt, htt, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h htotal.1 hF hd hfh
      (wellSized_of_wellFormed henv) hth
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .TailList))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .TailList [] (.one .argV)) :: π) ρ tt) :=
      reaches_trans (hhead π ρ) (reaches_trans (halts_on_stack hvh _) (reaches_of_steps 2 rfl))
    refine obsRefines_of_reaches hsrc (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vt hvt
    obtain ⟨ty, x, xs, hcons, _, hxs⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
    have hfin : Reaches
        (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .TailList [] (.one .argV)) :: π) vt)
        (.ret π vt) :=
      reaches_trans (ret_builtin_final rfl rfl hcons)
        (by rw [← hxs]; exact ret_builtin_final rfl rfl (eval_tailList_cons ty x xs))
    exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr h) (maxUidExpr t) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_t : (freeVars t).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htt' : lowerTotalExpr (unused :: env) t = some (renameTerm (shiftRename 1) tt) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused t hunused_t, htt]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tt)) th, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, hth, htt']; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vh hvh
      have hclosedT := MIR.lowerTotalExpr_closedAt htt
      refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
      refine obsRefines_trans ?_ (obsEq_shift vh henv hπ hclosedT).1
      refine obsRefines_of_continuation ?_
      intro vt hvt
      obtain ⟨ty, x, xs, hcons, _, hxs⟩ :=
        mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
            .funV (.VBuiltin .TailList [] (.one .argV)) :: π) vt)
          (.ret π vt) :=
        reaches_trans (ret_builtin_final rfl rfl hcons)
          (by rw [← hxs]; exact ret_builtin_final rfl rfl (eval_tailList_cons ty x xs))
      exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- Helper for the second operand `t` of `nullList (mkCons h t)`. -/
private theorem nullList_mkCons_tail_spec {Γ : List (VarId × Expr)}
    (base : Nat) {h t : Expr} (hcompat : mkConsCompatible Γ h t = true)
    {env : List VarId} (hd : EnvDistinct env) (hfh : freshIn env h = true) (hft : freshIn env t = true)
    {th tt : Term} (hth : lowerTotalExpr env h = some th) (htt : lowerTotalExpr env t = some tt) :
    ∃ t_inner,
      lowerTotalExpr env (retainEvalTraceFree base Γ t (.Lit (.Bool false, .AtomicType .TypeBool))) =
        some t_inner ∧
      ∀ (ρ : CekEnv) (π : Stack) (vh : CekValue),
        EnvWellFormed env.length ρ → env.length ≤ ρ.length → StackWellFormed π →
        FactsHold PF Γ env ρ → Halts ρ th vh →
        ObsRefines
          (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
            .funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tt)
          (.compute π ρ t_inner) := by
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π vh henv hlen hπ hF hvh
    obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t htotal.1 hF hd hft
      (wellSized_of_wellFormed henv) htt
    obtain ⟨ty, x, xs, hcons, _, _⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
    have hsrc : Reaches
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tt)
        (.ret π (.VCon (.Bool false))) :=
      reaches_trans (halts_on_stack hvt _)
        (reaches_trans (ret_builtin_final rfl rfl hcons)
          (ret_builtin_final rfl rfl (eval_nullList_cons ty x xs)))
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Bool false, .AtomicType .TypeBool))) tt, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htt, lowerTotalExpr_lit]; rfl
    · intro ρ π vh henv hlen hπ hF hvh
      refine obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vt hvt
      obtain ⟨ty, x, xs, hcons, _, _⟩ :=
        mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
            .funV (.VBuiltin .NullList [] (.one .argV)) :: π) vt)
          (.ret π (.VCon (.Bool false))) :=
        reaches_trans (ret_builtin_final rfl rfl hcons)
          (ret_builtin_final rfl rfl (eval_nullList_cons ty x xs))
      exact obsRefines_of_reaches hsrc (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- 8c. `nullList (mkCons h t) ⟶ preserveNullConsEval base Γ h t` when `mkConsCompatible Γ h t`. -/
theorem nullList_mkCons_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {h t : Expr} (hcompat : mkConsCompatible Γ h t = true) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .NullList)) (.App (.App (.Force (.Builtin .MkCons)) h) t))
      (preserveNullConsEval base Γ h t) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.2.1.2
  have hft : freshIn env t = true := hfresh.2.2
  obtain ⟨tcons, htcons, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  obtain ⟨t_inner, ht_inner, hspec⟩ :=
    nullList_mkCons_tail_spec base hcompat hd hfh hft hth htt
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .NullList))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
          .arg tt ρ :: .funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ th) :=
    fun π ρ => reaches_of_steps 11 rfl
  unfold preserveNullConsEval
  conv => rhs; unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨t_inner, ht_inner, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h htotal.1 hF hd hfh
      (wellSized_of_wellFormed henv) hth
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .NullList))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tt) :=
      reaches_trans (hhead π ρ) (reaches_trans (halts_on_stack hvh _) (reaches_of_steps 2 rfl))
    exact obsRefines_of_reaches hsrc (reaches_refl _) (hspec ρ π vh henv hlen hπ hF hvh)
  · let inner := retainEvalTraceFree base Γ t (.Lit (.Bool false, .AtomicType .TypeBool))
    let unused : VarId := {
      uid := max base (max (maxUidExpr h) (maxUidExpr inner) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_inner : (freeVars inner).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have hinner' : lowerTotalExpr (unused :: env) inner = some (renameTerm (shiftRename 1) t_inner) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused inner hunused_inner, ht_inner]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) t_inner)) th, ?_, ?_⟩
    · change lowerTotalExpr env (.Let [(unused, h, false)] inner) = some _
      rw [lowerTotalExpr_let_single, hth, hinner']; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vh hvh
      have hclosedInner := MIR.lowerTotalExpr_closedAt ht_inner
      refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
      exact obsRefines_trans (hspec ρ π vh henv hlen hπ hF hvh)
        (obsEq_shift vh henv hπ hclosedInner).1

/-! ## Freshness preservation -/

theorem retainEvalTraceFree_fresh {base : Nat} {Γ : List (VarId × Expr)} {e res : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (he : freshIn env e = true) (hr : freshIn env res = true) :
    freshIn env (retainEvalTraceFree base Γ e res) = true := by
  unfold retainEvalTraceFree
  split
  · exact hr
  · rw [freshIn_let_single]
    simp only [Bool.and_eq_true]
    refine ⟨⟨he, ?_⟩, ?_⟩
    · rw [lookup_none_of_not_G hG (not_genSafe (Nat.le_max_left _ _) rfl)]; rfl
    · exact freshIn_cons_of_big hr (by dsimp; omega)

theorem preserveHeadConsEval_fresh {base : Nat} {Γ : List (VarId × Expr)} {h t : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (hh : freshIn env h = true) (ht : freshIn env t = true) :
    freshIn env (preserveHeadConsEval base Γ h t) = true := by
  unfold preserveHeadConsEval
  split
  · exact hh
  · dsimp only
    rw [freshIn_let_cons, freshIn_let_single, freshIn_let_single]
    simp only [Bool.and_eq_true]
    refine ⟨⟨hh, ?_⟩, ⟨?_, ?_⟩, by simp [freshIn]⟩
    · rw [lookup_none_of_not_G hG (not_genSafe (Nat.le_max_left _ _) rfl)]; rfl
    · exact freshIn_cons_of_big ht (by dsimp; omega)
    · have hne : ({ uid := max base (max (maxUidExpr h) (maxUidExpr t) + 1), origin := .gen, hint := "head" } ==
          ({ uid := max base (max (maxUidExpr h) (maxUidExpr t) + 1) + 1, origin := .gen, hint := "evaluated" } : VarId)) = false := by
        rw [VarId.beq_false_iff]; right; dsimp; omega
      rw [envLookupT_cons_neq _ _ env hne,
        lookup_none_of_not_G hG (not_genSafe (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) rfl)]
      rfl

theorem preserveNullConsEval_fresh {base : Nat} {Γ : List (VarId × Expr)} {h t : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (hh : freshIn env h = true) (ht : freshIn env t = true) :
    freshIn env (preserveNullConsEval base Γ h t) = true :=
  retainEvalTraceFree_fresh hG hh (retainEvalTraceFree_fresh hG ht (by simp [freshIn]))

theorem byteAlgebraRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (byteAlgebraRewrite base Γ x) = true := by
  unfold byteAlgebraRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
    · exact hx
  · split
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx
        exact retainEvalTraceFree_fresh hG hx.2 (by simp [freshIn])
      · exact hx
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2.1.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, hx.2.2⟩⟩
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, ⟨trivial, hx.2.1.2⟩⟩, ⟨trivial, hx.2.2⟩⟩
    · exact hx
  · exact hx

theorem listAlgebraRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (listAlgebraRewrite base Γ x) = true := by
  unfold listAlgebraRewrite
  split
  · split
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2
      · exact hx
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact preserveHeadConsEval_fresh hG hx.2.1.2 hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2.1.2 hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact preserveNullConsEval_fresh hG hx.2.1.2 hx.2.2
    · exact hx
  · exact hx

theorem byteListAlgebraRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (byteListAlgebraRewrite base Γ x) = true :=
  listAlgebraRewrite_fresh hG (byteAlgebraRewrite_fresh hG hx)

omit sv in
theorem byteListAlgebraBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (byteListAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (byteListAlgebraWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (byteListAlgebraBindings base Γ bindings).1
          (byteListAlgebraWalk base (byteListAlgebraBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [byteListAlgebraBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [byteListAlgebraBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      byteListAlgebraBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, byteListAlgebraWalk base Γ r) :: Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem byteListAlgebraWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (byteListAlgebraWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := byteListAlgebraBindings_fresh base body
      (fun Γ' env' hG' hf' => byteListAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => byteListAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteListAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteListAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply byteListAlgebraRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteListAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      byteListAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact byteListAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact byteListAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact byteListAlgebraWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [byteListAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨byteListAlgebraWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact byteListAlgebraWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [byteListAlgebraWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [byteListAlgebraWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [byteListAlgebraWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [byteListAlgebraWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `FactRel` and top-level `byteListAlgebra_refines` -/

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
private theorem asIntLit_eq {e : Expr} {v : Int} (h : asIntLit e = some v) :
    e = .Lit (.Integer v, .AtomicType .TypeInteger) := by
  unfold asIntLit at h
  split at h
  · cases h; rfl
  · cases h

omit sv in
private theorem asInt64Lit_eq {e : Expr} {v : Int} (h : asInt64Lit e = some v) :
    e = .Lit (.Integer v, .AtomicType .TypeInteger) ∧ int64Ok v = true := by
  unfold asInt64Lit at h
  split at h
  · split at h
    · rename_i hok; cases h; exact ⟨rfl, hok⟩
    · cases h
  · cases h

omit sv in
private theorem asWord8Lit_eq {e : Expr} {v : Int} (h : asWord8Lit e = some v) :
    e = .Lit (.Integer v, .AtomicType .TypeInteger) ∧ word8Ok v = true := by
  unfold asWord8Lit at h
  split at h
  · split at h
    · rename_i hok; cases h; exact ⟨rfl, hok⟩
    · cases h
  · cases h

omit sv in
private theorem asReplicateCountLit_eq {e : Expr} {v : Int} (h : asReplicateCountLit e = some v) :
    e = .Lit (.Integer v, .AtomicType .TypeInteger) ∧ 0 ≤ v ∧ v ≤ 8192 := by
  unfold asReplicateCountLit at h
  split at h
  · split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, hcond.1, hcond.2⟩
    · cases h
  · cases h

theorem byteAlgebraRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (byteAlgebraRewrite base Γ x) := by
  unfold byteAlgebraRewrite
  split
  · -- ShiftByteString
    rename_i bs nLit
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isIntLitVal_eq hcond.1]
      exact shiftRotate_zero_factRel (.inl rfl) hcond.2
    · exact FactRel.refl _ _ _ _
  · -- RotateByteString
    rename_i bs nLit
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isIntLitVal_eq hcond.1]
      exact shiftRotate_zero_factRel (.inr rfl) hcond.2
    · exact FactRel.refl _ _ _ _
  · -- SliceByteString
    rename_i startLit lenLit bs
    split
    · rename_i s l hs hl
      obtain ⟨rfl, hsok⟩ := asInt64Lit_eq hs
      obtain ⟨rfl, hlok⟩ := asInt64Lit_eq hl
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact sliceByteString_nonpos_factRel base hsok hlok hcond.1 hcond.2
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · -- LengthOfByteString (ReplicateByte n b)
    rename_i nLit bLit
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hcond.1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hcond.2
      obtain ⟨rfl, hn0, hn8⟩ := asReplicateCountLit_eq hn
      obtain ⟨rfl, hbok⟩ := asWord8Lit_eq hb
      exact lengthOf_replicateByte_factRel hn0 hn8 hbok
    · exact FactRel.refl _ _ _ _
  · -- LengthOfByteString (ConsByteString w bs)
    rename_i wLit bs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hcond.1
      obtain ⟨rfl, hwok⟩ := asWord8Lit_eq hw
      exact lengthOf_consByteString_factRel hwok hcond.2
    · exact FactRel.refl _ _ _ _
  · -- LengthOfByteString (AppendByteString a b)
    rename_i a b
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lengthOf_appendByteString_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem listAlgebraRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (listAlgebraRewrite base Γ x) := by
  unfold listAlgebraRewrite
  split
  · -- DropList n xs
    rename_i nLit xs
    split
    · rename_i n hn
      obtain rfl := asIntLit_eq hn
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact dropList_nonpos_factRel hcond.1 hcond.2
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · -- HeadList (MkCons h t)
    rename_i h t
    split
    · rename_i hcompat; exact headList_mkCons_factRel base hcompat
    · exact FactRel.refl _ _ _ _
  · -- TailList (MkCons h t)
    rename_i h t
    split
    · rename_i hcompat; exact tailList_mkCons_factRel base hcompat
    · exact FactRel.refl _ _ _ _
  · -- NullList (MkCons h t)
    rename_i h t
    split
    · rename_i hcompat; exact nullList_mkCons_factRel base hcompat
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem byteListAlgebraRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (byteListAlgebraRewrite base Γ x) :=
  (byteAlgebraRewrite_factRel base Γ x).trans (listAlgebraRewrite_factRel base Γ _)
    (fun _ hG hx => byteAlgebraRewrite_fresh hG hx)

theorem byteListAlgebraBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (byteListAlgebraWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (byteListAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (byteListAlgebraWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (byteListAlgebraWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (byteListAlgebraBindings base Γ bindings).1
            (byteListAlgebraWalk base (byteListAlgebraBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [byteListAlgebraBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [byteListAlgebraBindings.eq_2]
    simp only []
    have ih := byteListAlgebraBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, byteListAlgebraWalk base Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (byteListAlgebraWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem byteListAlgebraWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (byteListAlgebraWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := byteListAlgebraBindings_factRel base body
      (fun Γ' => byteListAlgebraWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => byteListAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => byteListAlgebraWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => byteListAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    exact (byteListAlgebraWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
  | .Fix f b, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [byteListAlgebraWalk.eq_2]
      simp only [maxUidExpr] at hmax
      exact (byteListAlgebraWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((byteListAlgebraWalk_factRel base f Γ (by omega)).app
      (byteListAlgebraWalk_factRel base a Γ (by omega))).trans (byteListAlgebraRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteListAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      byteListAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (byteListAlgebraWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (byteListAlgebraWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      byteListAlgebraWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [byteListAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (byteListAlgebraWalk base Γ c) :=
      fun c hc => byteListAlgebraWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (byteListAlgebraWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [byteListAlgebraWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [byteListAlgebraWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [byteListAlgebraWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [byteListAlgebraWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ByteListAlgebra

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts.ByteListAlgebra
open Moist.Verified.ShapeFacts

/-- Pass 16 (`byteListAlgebra`) refines its input under every semantics variant (`C` and `E`). -/
theorem byteListAlgebra_refines (e : Expr) : MIRCtxRefines e (byteListAlgebra e) := by
  unfold byteListAlgebra
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (byteListAlgebraWalk_factRel _ _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
