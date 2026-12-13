import Moist.MIR.Optimize.Advanced.DataAlgebra
import Moist.Verified.ShapesSoundness.Simplify

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Direct Data & Pair Builtin Simplifications (`dataAlgebra`)

Proves `dataAlgebra_refines` for every `SemVariant` (`C` and `E`):

1. `knownByteString_sound`, `knownUnit_sound`, `knownDataPair_sound`, `knownData_sound`.
2. `FactRel` soundness for all 6 direct Data & Pair rewrites (`unIData (iData x)`,
   `unBData (bData x)`, `equalsData (iData a) (iData b)`, `fstPair (mkPairData a b)`,
   `sndPair (mkPairData a b)`, `nullList (mkNilData u)`, `nullList (mkNilPairData u)`,
   and delayed / pure-direct `chooseData`).
3. Freshness preservation (`dataAlgebraWalk_fresh`) and `dataAlgebra_refines`.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.MIR.Advanced.DataAlgebra (byteStringBuiltin knownByteString)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines

/-! ## Value predicates and shape analysis soundness -/

namespace DataAlgebra

def ByteStringValue (v : CekValue) : Prop := ∃ bs, v = .VCon (.ByteString bs)

end DataAlgebra

open DataAlgebra (ByteStringValue)

def UnitValue (v : CekValue) : Prop := v = .VCon .Unit

def DataPairValue (v : CekValue) : Prop :=
  ∃ d₁ d₂, v = .VCon (.Pair (.Data d₁, .Data d₂))

def DataValue (v : CekValue) : Prop := ∃ d, v = .VCon (.Data d)

namespace DataAlgebra

theorem byteStringBuiltin_result {b : BuiltinFun} (hb : byteStringBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : ByteStringValue v := by
  have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp [byteStringBuiltin] at hb <;> decide
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np h
  rw [← hcs] at hlen
  suffices ∃ bs, c = .ByteString bs by obtain ⟨bs, rfl⟩ := this; exact ⟨bs, rfl⟩
  cases b <;> simp only [byteStringBuiltin] at hb <;> (try cases hb)
  · -- AppendByteString
    change cs.length = 2 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    exact ⟨_, eq_of_ite_some hc⟩
  · -- ConsByteString
    change cs.length = 2 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    exact ⟨_, eq_of_ite_some hc⟩
  · -- SliceByteString
    change cs.length = 3 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    exact ⟨_, eq_of_ite_some hc⟩
  · -- Sha2_256
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Sha3_256
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Blake2b_256
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- EncodeUtf8
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · -- UnBData
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x with | Data d => cases d <;> cases hc; exact ⟨_, rfl⟩ | _ => cases hc
  · -- SerializeData
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc); exact ⟨_, rfl⟩
  · -- Bls12_381_G1_compress
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Bls12_381_G2_compress
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Keccak_256
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- Blake2b_224
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
  · -- IntegerToByteString
    change cs.length = 3 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    have hc' := hc
    change (if _ then none else _) = some c at hc'
    split at hc'
    · cases hc'
    · split at hc'
      · split at hc' <;> cases hc'; exact ⟨_, rfl⟩
      · cases hc'
  · -- AndByteString
    change cs.length = 3 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    have hc' := hc; change (if _ then some _ else none) = some c at hc'
    split at hc' <;> cases hc'; exact ⟨_, rfl⟩
  · -- OrByteString
    change cs.length = 3 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    have hc' := hc; change (if _ then some _ else none) = some c at hc'
    split at hc' <;> cases hc'; exact ⟨_, rfl⟩
  · -- XorByteString
    change cs.length = 3 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    have hc' := hc; change (if _ then some _ else none) = some c at hc'
    split at hc' <;> cases hc'; exact ⟨_, rfl⟩
  · -- ComplementByteString
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    have hc' := hc; change (if _ then some _ else none) = some c at hc'
    split at hc' <;> cases hc'; exact ⟨_, rfl⟩
  · -- WriteBits
    change cs.length = 3 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
    have hc' := hc
    change (if _ then _ else none) = some c at hc'
    split at hc'
    · split at hc'
      · split at hc' <;> cases hc'; exact ⟨_, rfl⟩
      · cases hc'
    · cases hc'
  · -- ReplicateByte
    change cs.length = 2 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    have hc' := hc
    change (if _ then none else some _) = some c at hc'
    split at hc' <;> cases hc'; exact ⟨_, rfl⟩
  · -- ShiftByteString
    change cs.length = 2 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    have hc' := hc; change (if _ then some _ else none) = some c at hc'
    split at hc' <;> cases hc'; exact ⟨_, rfl⟩
  · -- RotateByteString
    change cs.length = 2 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    have hc' := hc; change (if _ then some _ else none) = some c at hc'
    split at hc' <;> cases hc'; exact ⟨_, rfl⟩
  · -- Ripemd_160
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩

theorem knownByteString_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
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
    | _ => simp [knownByteString] at h

end DataAlgebra

open DataAlgebra (byteStringBuiltin_result knownByteString_sound)

theorem knownUnit_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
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

theorem dataBuiltin_result {b : BuiltinFun} (hb : dataBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : DataValue v := by
  have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp [dataBuiltin] at hb <;> decide
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np h
  rw [← hcs] at hlen
  suffices ∃ d, c = .Data d by obtain ⟨d, rfl⟩ := this; exact ⟨d, rfl⟩
  cases b <;> simp only [dataBuiltin] at hb <;> (try cases hb)
  · -- ConstrData
    change cs.length = 2 at hlen
    rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
    have hc' := hc
    change (if _ then _ else none) = some c at hc'
    split at hc'
    · obtain ⟨_, _, h_eq⟩ := Option.bind_eq_some_iff.mp hc'
      simp only [Option.pure_def, Option.some.injEq] at h_eq
      exact ⟨_, h_eq.symm⟩
    · cases hc'
  · -- MapData
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    have hc' := hc
    change (if _ then _ else none) = some c at hc'
    split at hc'
    · obtain ⟨_, _, h_eq⟩ := Option.bind_eq_some_iff.mp hc'
      simp only [Option.pure_def, Option.some.injEq] at h_eq
      exact ⟨_, h_eq.symm⟩
    · cases hc'
  · -- ListData
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    have hc' := hc
    change (if _ then _ else none) = some c at hc'
    split at hc'
    · obtain ⟨_, _, h_eq⟩ := Option.bind_eq_some_iff.mp hc'
      simp only [Option.pure_def, Option.some.injEq] at h_eq
      exact ⟨_, h_eq.symm⟩
    · cases hc'
  · -- IData
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    exact ⟨_, rfl⟩
  · -- BData
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    exact ⟨_, rfl⟩
  · -- HeadList
    change cs.length = 1 at hlen
    rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    cases x <;> (try cases hc)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩

private theorem mkPairData_result {vs : List CekValue} {v : CekValue} (hlen : vs.length = 2)
    (h : evalBuiltin .MkPairData vs = some v) : DataPairValue v := by
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) h
  rw [← hcs] at hlen
  rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
  cases x <;> (try cases hc)
  cases y <;> (try cases hc)
  exact ⟨_, _, rfl⟩

theorem knownDataPair_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownDataPair n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → DataPairValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownDataPair] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownDataPair] at h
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
      cases c <;> simp only [knownDataPair] at h <;> (try cases h)
      rename_i p; obtain ⟨a, b⟩ := p
      cases a <;> cases b <;> (try cases h)
      exact ⟨_, _, rfl⟩
    | App f a =>
      simp only [knownDataPair] at h
      obtain ⟨tf, ta, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, _, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        simp only [Option.any_some, Bool.and_eq_true] at h
        obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
        have hbe : b = .MkPairData := by cases b <;> first | rfl | exact absurd hb (by decide)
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
        exact mkPairData_result hlen heval
    | _ => simp [knownDataPair] at h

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

theorem knownData_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownData n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → DataValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownData] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownData] at h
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
      cases c <;> simp [knownData] at h
      exact ⟨_, rfl⟩
    | App f a =>
      simp only [knownData] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i hhead
        have hstate := resolveHead_protocol hP n Γ f (b := .FstPair) (by rw [hhead]; rfl)
          hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have hpair := knownDataPair_sound hP n Γ a h hfacts hd hta hwa
        have h1 : valueArity (expectedArgs .FstPair) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by
          cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        exact fstPair_data_result hlen (by simpa using hpair) heval
      · rename_i hhead
        have hstate := resolveHead_protocol hP n Γ f (b := .SndPair) (by rw [hhead]; rfl)
          hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have hpair := knownDataPair_sound hP n Γ a h hfacts hd hta hwa
        have h1 : valueArity (expectedArgs .SndPair) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by
          cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        exact sndPair_data_result hlen (by simpa using hpair) heval
      · rename_i hhead
        have hstate := resolveHead_protocol hP n Γ f (b := .HeadList) (by rw [hhead]; rfl)
          hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have hlist := knownDataList_sound hP n Γ a h hfacts hd hta hwa
        have h1 : valueArity (expectedArgs .HeadList) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by
          cases args with | nil => rfl | cons _ _ => simp at hlen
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
          have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          exact dataBuiltin_result hb hlen heval
    | _ => simp [knownData] at h

/-! ## Direct rewrite `FactRel` proofs -/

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
theorem lowerTotalExpr_forced2_unary {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Force (.Builtin b))) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Force (.Force (.Builtin b))) te := by
  obtain ⟨tf, te, htf, hte, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tf2, htf2, rfl⟩ := lowerTotalExpr_force_some htf
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf2
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

/-- 1. `unIData (iData x) ⟶ x` when `knownInteger 64 Γ x`. -/
theorem unIData_iData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : Expr}
    (hk : knownInteger 64 Γ x = true) :
    FactRel G PF Γ (.App (.Builtin .UnIData) (.App (.Builtin .IData) x)) x := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin hti
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 6 rfl) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨i, rfl⟩ := knownInteger_sound PF_produces 64 Γ x hk hF hd htx hv
  exact obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_refl _) (obsRefines_refl _)

/-- 2. `unBData (bData x) ⟶ x` when `knownByteString 64 Γ x`. -/
theorem unBData_bData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : Expr}
    (hk : knownByteString 64 Γ x = true) :
    FactRel G PF Γ (.App (.Builtin .UnBData) (.App (.Builtin .BData) x)) x := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin hti
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 6 rfl) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨bs, rfl⟩ := knownByteString_sound PF_produces 64 Γ x hk hF hd htx hv
  exact obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_refl _) (obsRefines_refl _)

/-- 2a. `unMapData (mapData xs) ⟶ xs` when `knownPairDataList 64 Γ xs`. -/
theorem unMapData_mapData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {xs : Expr}
    (hk : knownPairDataList 64 Γ xs = true) :
    FactRel G PF Γ (.App (.Builtin .UnMapData) (.App (.Builtin .MapData) xs)) xs := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tm, htm, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin htm
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  have h6 : Reaches
      (.compute π ρ (.Apply (.Builtin .UnMapData) (.Apply (.Builtin .MapData) tx)))
      (.compute (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .UnMapData [] (.one .argV)) :: π) ρ tx) :=
    reaches_of_steps 6 rfl
  refine obsRefines_of_reaches h6 (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ps, rfl⟩ := knownPairDataList_sound PF_produces 64 Γ xs hk hF hd htx hv
  have hev1 : evalBuiltin .MapData [.VCon (.pairDataList ps)] =
      some (.VCon (.Data (.Map ps))) := evalBuiltin_mapData_pairDataList ps
  have hev2 : evalBuiltin .UnMapData [.VCon (.Data (.Map ps))] =
      some (.VCon (.pairDataList ps)) := by
    rw [show [CekValue.VCon (.Data (.Map ps))] = [Const.Data (.Map ps)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have h2 : Reaches
      (.ret (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .UnMapData [] (.one .argV)) :: π) (.VCon (.pairDataList ps)))
      (.ret π (.VCon (.pairDataList ps))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev1, hev2]⟩
  exact obsRefines_of_reaches h2 (reaches_refl _) (obsRefines_refl _)

/-- 2b. `unListData (listData xs) ⟶ xs` when `knownDataList 64 Γ xs`. -/
theorem unListData_listData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {xs : Expr}
    (hk : knownDataList 64 Γ xs = true) :
    FactRel G PF Γ (.App (.Builtin .UnListData) (.App (.Builtin .ListData) xs)) xs := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tl, htl, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin htl
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  have h6 : Reaches
      (.compute π ρ (.Apply (.Builtin .UnListData) (.Apply (.Builtin .ListData) tx)))
      (.compute (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .UnListData [] (.one .argV)) :: π) ρ tx) :=
    reaches_of_steps 6 rfl
  refine obsRefines_of_reaches h6 (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ xs hk hF hd htx hv
  have hev1 : evalBuiltin .ListData [.VCon (.dataList ds)] =
      some (.VCon (.Data (.List ds))) := evalBuiltin_listData_dataList ds
  have hev2 : evalBuiltin .UnListData [.VCon (.Data (.List ds))] =
      some (.VCon (.dataList ds)) := by
    rw [show [CekValue.VCon (.Data (.List ds))] = [Const.Data (.List ds)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have h2 : Reaches
      (.ret (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .UnListData [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.dataList ds))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev1, hev2]⟩
  exact obsRefines_of_reaches h2 (reaches_refl _) (obsRefines_refl _)

/-- 3. `equalsData (iData a) (iData b) ⟶ equalsInteger a b` when `knownInteger` on both. -/
theorem equalsData_iData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {a b : Expr}
    (hka : knownInteger 64 Γ a = true) (hkb : knownInteger 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.App (.Builtin .IData) a)) (.App (.Builtin .IData) b))
      (.App (.App (.Builtin .EqualsInteger) a) b) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tia, tib, htia, htib, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin htia
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_unary_builtin htib
  refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) ta) tb, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta, htb]
  · intro ρ π henv hlen hπ hF
    have h7 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .IData) ta))
          (.Apply (.Builtin .IData) tb)))
        (.compute (.funV (.VBuiltin .IData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
          .arg ((Term.Builtin .IData).Apply tb) ρ :: π) ρ ta) :=
      reaches_of_steps 7 rfl
    have h4 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger) ta) tb))
        (.compute (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: π) ρ ta) :=
      reaches_of_steps 4 rfl
    refine obsRefines_of_reaches h7 h4 ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨ia, rfl⟩ := knownInteger_sound PF_produces 64 Γ a hka hF hd hta hva
    have h6 : Reaches
        (.ret (.funV (.VBuiltin .IData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
          .arg ((Term.Builtin .IData).Apply tb) ρ :: π) (.VCon (.Integer ia)))
        (.compute (.funV (.VBuiltin .IData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [.VCon (.Data (.I ia))] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 6 rfl
    have h2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: π) (.VCon (.Integer ia)))
        (.compute (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer ia)] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 2 rfl
    refine obsRefines_of_reaches h6 h2 ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨ib, rfl⟩ := knownInteger_sound PF_produces 64 Γ b hkb hF hd htb hvb
    have hev_id : evalBuiltin .IData [.VCon (.Integer ib)] = some (.VCon (.Data (.I ib))) := by
      rw [show [CekValue.VCon (.Integer ib)] = [Const.Integer ib].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.I ib)), .VCon (.Data (.I ia))] =
        some (.VCon (.Bool (ia == ib))) := by
      rw [show [CekValue.VCon (.Data (.I ib)), .VCon (.Data (.I ia))] =
        [Const.Data (.I ib), .Data (.I ia)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      change Option.map CekValue.VCon (some (Const.Bool (Plutus.Data.I ia == Plutus.Data.I ib))) = _
      have : (Plutus.Data.I ia == Plutus.Data.I ib) = (ia == ib) := rfl
      rw [this]; rfl
    have hev_ei : evalBuiltin .EqualsInteger [.VCon (.Integer ib), .VCon (.Integer ia)] =
        some (.VCon (.Bool (ia == ib))) := by
      rw [show [CekValue.VCon (.Integer ib), .VCon (.Integer ia)] =
        [Const.Integer ib, .Integer ia].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    have hs1 : Reaches
        (.ret (.funV (.VBuiltin .IData [] (.one .argV)) ::
          .funV (.VBuiltin .EqualsData [.VCon (.Data (.I ia))] (.one .argV)) :: π)
          (.VCon (.Integer ib)))
        (.ret π (.VCon (.Bool (ia == ib)))) := ⟨2, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_id, hev_ed]⟩
    have hs2 : Reaches
        (.ret (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer ia)] (.one .argV)) :: π)
          (.VCon (.Integer ib)))
        (.ret π (.VCon (.Bool (ia == ib)))) := ⟨1, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_ei]⟩
    exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-! ## `fstPair (mkPairData a b)` and `sndPair (mkPairData a b)` -/

/-- 4a. `fstPair (mkPairData a b)` preserving `a`-then-`b` evaluation order. -/
theorem fstPair_mkPairData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {a b : Expr}
    (hka : knownData 64 Γ a = true) (hkb : knownData 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.Force (.Force (.Builtin .FstPair))) (.App (.App (.Builtin .MkPairData) a) b))
      (preserveFstPairEval base Γ a b) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.2.1.2
  have hfb : freshIn env b = true := hfresh.2.2
  obtain ⟨tp, htp, rfl⟩ := lowerTotalExpr_forced2_unary hlow
  obtain ⟨ta, tb, hta, htb, rfl⟩ := lowerTotalExpr_binary htp
  unfold preserveFstPairEval
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨ta, hta, ?_⟩
    intro ρ π henv hlen hπ hF
    refine obsRefines_of_reaches (reaches_of_steps 11 rfl) (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro va hva
    obtain ⟨da, rfl⟩ := knownData_sound PF_produces 64 Γ a hka hF hd hta hva
    obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htotal.1 hF hd hfb
      (wellSized_of_wellFormed henv) htb
    obtain ⟨db, rfl⟩ := knownData_sound PF_produces 64 Γ b hkb hF hd htb hvb
    refine obsRefines_of_reaches ?_ (reaches_refl _) (obsRefines_refl _)
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvb _) ?_
    exact reaches_of_steps 2 rfl
  · simp only []
    let m := max base (max (maxUidExpr a) (maxUidExpr b) + 1)
    let va : VarId := { uid := m, origin := .gen, hint := "fst" }
    let unused : VarId := { uid := m + 1, origin := .gen, hint := "evaluated" }
    have hva_ne : (unused == va) = false := by
      rw [VarId.beq_false_iff]; right; simp [unused, va]
    have hunused_b : (freeVars b).contains va = false := by
      apply maxUidExpr_fresh; simp [va, m]; omega
    have htb' : lowerTotalExpr (va :: env) b = some (renameTerm (shiftRename 1) tb) := by
      rw [MIR.lowerTotalExpr_prepend_unused env va b hunused_b, htb]; rfl
    have hvar : lowerTotalExpr (unused :: va :: env) (.Var va) = some (.Var 2) := by
      rw [lowerTotalExpr_var, envLookupT_cons_neq unused va _ hva_ne,
        MIR.envLookupT_cons_of_beq (varId_beq_self va) env]
      rfl
    let tb' := renameTerm (shiftRename 1) tb
    let tgt : Term := .Apply (.Lam 0 (.Apply (.Lam 0 (.Var 2)) tb')) ta
    have htgt : lowerTotalExpr env (.Let [(va, a, false), (unused, b, false)] (.Var va)) =
        some tgt := by
      rw [lowerTotalExpr_let_cons, lowerTotalExpr_let_single, hta]
      dsimp [Bind.bind, Option.bind]
      rw [lowerTotalExpr_let_single, htb', hvar]
      rfl
    refine ⟨tgt, htgt, ?_⟩
    intro ρ π henv hlen hπ hF
    have h11 : Reaches
        (.compute π ρ (.Apply (.Force (.Force (.Builtin .FstPair)))
          (.Apply (.Apply (.Builtin .MkPairData) ta) tb)))
        (.compute (.funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) ρ ta) :=
      reaches_of_steps 11 rfl
    refine obsRefines_of_reaches h11 (reaches_of_steps 3 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro wa hwa
    obtain ⟨da, rfl⟩ := knownData_sound PF_produces 64 Γ a hka hF hd hta hwa
    have hclosedB := MIR.lowerTotalExpr_closedAt htb
    have hstk : StackWellFormed (.funV (.VLam (.Var 2) (ρ.extend (.VCon (.Data da)))) :: π) :=
      .cons (.funV (.vlam (envWellFormed_extend env.length henv hlen (.vcon (.Data da)))
        (by simp [CekEnv.extend, CekEnv.length]; omega) (by simp [closedAt]))) hπ
    have h2a : Reaches
        (.ret (.funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) (.VCon (.Data da)))
        (.compute (.funV (.VBuiltin .MkPairData [.VCon (.Data da)] (.one .argV)) ::
          .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) ρ tb) :=
      reaches_of_steps 2 rfl
    refine obsRefines_of_reaches h2a (reaches_of_steps 4 rfl) ?_
    refine obsRefines_trans ?_ (obsEq_shift (.VCon (.Data da)) henv hstk hclosedB).1
    refine obsRefines_of_continuation ?_
    intro wb hwb
    obtain ⟨db, rfl⟩ := knownData_sound PF_produces 64 Γ b hkb hF hd htb hwb
    have hev1 : evalBuiltin .MkPairData [.VCon (.Data db), .VCon (.Data da)] =
        some (.VCon (.pairData (da, db))) := by
      rw [show [CekValue.VCon (.Data db), .VCon (.Data da)] =
        [Const.Data db, .Data da].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
      rfl
    have hev2 : evalBuiltin .FstPair [.VCon (.pairData (da, db))] =
        some (.VCon (.Data da)) := by
      rw [show [CekValue.VCon (.pairData (da, db))] =
        [Const.pairData (da, db)].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
      rfl
    have hsrc2 : Reaches
        (.ret (.funV (.VBuiltin .MkPairData [.VCon (.Data da)] (.one .argV)) ::
          .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) (.VCon (.Data db)))
        (.ret π (.VCon (.Data da))) := ⟨2, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev1, hev2]⟩
    exact obsRefines_of_reaches hsrc2 (reaches_of_steps 2 (by
      simp [steps, step, CekEnv.extend, CekEnv.lookup])) (obsRefines_refl _)

/-- 4b. `sndPair (mkPairData a b) ⟶ retainEvalTraceFree base Γ a b`. -/
theorem sndPair_mkPairData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {a b : Expr}
    (hka : knownData 64 Γ a = true) (hkb : knownData 64 Γ b = true) :
    FactRel G PF Γ
      (.App (.Force (.Force (.Builtin .SndPair))) (.App (.App (.Builtin .MkPairData) a) b))
      (retainEvalTraceFree base Γ a b) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.2.1.2
  have hfb : freshIn env b = true := hfresh.2.2
  obtain ⟨tp, htp, rfl⟩ := lowerTotalExpr_forced2_unary hlow
  obtain ⟨ta, tb, hta, htb, rfl⟩ := lowerTotalExpr_binary htp
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tb, htb, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htotal.1 hF hd hfa
      (wellSized_of_wellFormed henv) hta
    obtain ⟨da, rfl⟩ := knownData_sound PF_produces 64 Γ a hka hF hd hta hva
    have h11 : Reaches
        (.compute π ρ (.Apply (.Force (.Force (.Builtin .SndPair)))
          (.Apply (.Apply (.Builtin .MkPairData) ta) tb)))
        (.compute (.funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg tb ρ :: .funV (.VBuiltin .SndPair [] (.one .argV)) :: π) ρ ta) :=
      reaches_of_steps 11 rfl
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Force (.Force (.Builtin .SndPair)))
          (.Apply (.Apply (.Builtin .MkPairData) ta) tb)))
        (.compute (.funV (.VBuiltin .MkPairData [.VCon (.Data da)] (.one .argV)) ::
          .funV (.VBuiltin .SndPair [] (.one .argV)) :: π) ρ tb) :=
      reaches_trans h11
        (reaches_trans (halts_on_stack hva _) (reaches_of_steps 2 rfl))
    refine obsRefines_of_reaches hsrc (reaches_refl _) ?_
    refine obsRefines_of_continuation ?_
    intro vb hvb
    obtain ⟨db, rfl⟩ := knownData_sound PF_produces 64 Γ b hkb hF hd htb hvb
    exact obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_refl _) (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr a) (maxUidExpr b) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_b : (freeVars b).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htb' : lowerTotalExpr (unused :: env) b = some (renameTerm (shiftRename 1) tb) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused b hunused_b, htb]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tb)) ta, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, hta, htb']; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (reaches_of_steps 11 rfl) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro va hva
      obtain ⟨da, rfl⟩ := knownData_sound PF_produces 64 Γ a hka hF hd hta hva
      have hclosedB := MIR.lowerTotalExpr_closedAt htb
      refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
      refine obsRefines_trans ?_ (obsEq_shift (.VCon (.Data da)) henv hπ hclosedB).1
      refine obsRefines_of_continuation ?_
      intro vb hwb
      obtain ⟨db, rfl⟩ := knownData_sound PF_produces 64 Γ b hkb hF hd htb hwb
      exact obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_refl _) (obsRefines_refl _)

/-- 5. `nullList (mkNilData u)` and `nullList (mkNilPairData u)`. -/
theorem nullList_mkNil_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {nilB : BuiltinFun} (hnil : nilB = .MkNilData ∨ nilB = .MkNilPairData) {u : Expr}
    (hku : knownUnit 64 Γ u = true) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .NullList)) (.App (.Builtin nilB) u))
      (retainEvalTraceFree base Γ u (.Lit (.Bool true, .AtomicType .TypeBool))) := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfu : freshIn env u = true := hfresh.2.2
  obtain ⟨tn, htn, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htn
  have hdone : ∀ π,
      Reaches (.ret (.funV (.VBuiltin nilB [] (expectedArgs nilB)) ::
        .funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon .Unit))
        (.ret π (.VCon (.Bool true))) := by
    intro π
    rcases hnil with rfl | rfl <;> exact ⟨2, rfl⟩
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF hd hfu
      (wellSized_of_wellFormed henv) htu
    have hunit := knownUnit_sound PF_produces 64 Γ u hku hF hd htu hvu
    rw [hunit] at hvu
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .NullList)) (.Apply (.Builtin nilB) tu)))
        (.ret π (.VCon (.Bool true))) := by
      refine reaches_trans (reaches_of_steps 8 rfl) ?_
      refine reaches_trans (halts_on_stack hvu _) (hdone π)
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Bool true, .AtomicType .TypeBool))) tu, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htu, lowerTotalExpr_lit]; rfl
    · intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (reaches_of_steps 8 rfl) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vu hvu
      have hunit := knownUnit_sound PF_produces 64 Γ u hku hF hd htu hvu
      rw [hunit]
      exact obsRefines_of_reaches (hdone π) (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-! ## `chooseData` simplifications -/

inductive DataKind where
  | constr | map | list | int | bytes

def DataKindPred : DataKind → CekValue → Prop
  | .constr, v => ∃ tag fields, v = .VCon (.Data (.Constr tag fields))
  | .map, v => ∃ ps, v = .VCon (.Data (.Map ps))
  | .list, v => ∃ ds, v = .VCon (.Data (.List ds))
  | .int, v => ∃ i, v = .VCon (.Data (.I i))
  | .bytes, v => ∃ bs, v = .VCon (.Data (.B bs))

def selectArm {α : Type} (c m l i b : α) : DataKind → α
  | .constr => c
  | .map => m
  | .list => l
  | .int => i
  | .bytes => b

theorem chooseData_delayed_head (π : Stack) (ρ : CekEnv) (tp tc tm tl ti tb : Term) :
    steps 11 (.compute π ρ (.Force (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply
      (.Force (.Builtin .ChooseData)) tp) (.Delay tc)) (.Delay tm)) (.Delay tl))
      (.Delay ti)) (.Delay tb)))) =
    .compute (.funV (.VBuiltin .ChooseData []
      (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
      .arg (.Delay tc) ρ :: .arg (.Delay tm) ρ :: .arg (.Delay tl) ρ ::
      .arg (.Delay ti) ρ :: .arg (.Delay tb) ρ :: .force :: π) ρ tp := rfl

theorem chooseData_pure_head (π : Stack) (ρ : CekEnv) (tp tc tm tl ti tb : Term) :
    steps 10 (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply
      (.Force (.Builtin .ChooseData)) tp) tc) tm) tl) ti) tb)) =
    .compute (.funV (.VBuiltin .ChooseData []
      (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
      .arg tc ρ :: .arg tm ρ :: .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) ρ tp := rfl

theorem chooseData_delayed_cont {ρ : CekEnv} {π : Stack} {tc tm tl ti tb : Term}
    {vp : CekValue} {k : DataKind} (hk : DataKindPred k vp) :
    Reaches (.ret (.funV (.VBuiltin .ChooseData []
      (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
      .arg (.Delay tc) ρ :: .arg (.Delay tm) ρ :: .arg (.Delay tl) ρ ::
      .arg (.Delay ti) ρ :: .arg (.Delay tb) ρ :: .force :: π) vp)
      (.compute π ρ (selectArm tc tm tl ti tb k)) := by
  cases k
  · obtain ⟨tag, fields, rfl⟩ := hk; exact ⟨17, rfl⟩
  · obtain ⟨ps, rfl⟩ := hk; exact ⟨17, rfl⟩
  · obtain ⟨ds, rfl⟩ := hk; exact ⟨17, rfl⟩
  · obtain ⟨i, rfl⟩ := hk; exact ⟨17, rfl⟩
  · obtain ⟨bs, rfl⟩ := hk; exact ⟨17, rfl⟩

theorem chooseData_pure_cont {ρ : CekEnv} {π : Stack} {tc tm tl ti tb : Term}
    {vp vc vm vl vi vb : CekValue} {k : DataKind} (hk : DataKindPred k vp)
    (hc : Halts ρ tc vc) (hm : Halts ρ tm vm) (hl : Halts ρ tl vl)
    (hi : Halts ρ ti vi) (hb : Halts ρ tb vb) :
    Reaches (.ret (.funV (.VBuiltin .ChooseData []
      (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
      .arg tc ρ :: .arg tm ρ :: .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) vp)
      (.ret π (selectArm vc vm vl vi vb k)) := by
  refine reaches_trans (reaches_of_steps 2 rfl) ?_
  refine reaches_trans (halts_on_stack hc _) ?_
  refine reaches_trans (reaches_of_steps 2 rfl) ?_
  refine reaches_trans (halts_on_stack hm _) ?_
  refine reaches_trans (reaches_of_steps 2 rfl) ?_
  refine reaches_trans (halts_on_stack hl _) ?_
  refine reaches_trans (reaches_of_steps 2 rfl) ?_
  refine reaches_trans (halts_on_stack hi _) ?_
  refine reaches_trans (reaches_of_steps 2 rfl) ?_
  refine reaches_trans (halts_on_stack hb _) ?_
  cases k
  · obtain ⟨tag, fields, rfl⟩ := hk; exact ⟨1, rfl⟩
  · obtain ⟨ps, rfl⟩ := hk; exact ⟨1, rfl⟩
  · obtain ⟨ds, rfl⟩ := hk; exact ⟨1, rfl⟩
  · obtain ⟨i, rfl⟩ := hk; exact ⟨1, rfl⟩
  · obtain ⟨bs, rfl⟩ := hk; exact ⟨1, rfl⟩

/-- Unified bridge from a `chooseData` payload to its selected target expression,
    covering both delayed and pure-direct `chooseData`. -/
def ChoosePayloadSpec (Γ : List (VarId × Expr)) (k : DataKind) (payload arm out : Expr) : Prop :=
  ∀ (env : List VarId) (tp tarm : Term),
    EnvDistinct env → freshIn env payload = true → freshIn env arm = true →
    lowerTotalExpr env payload = some tp → lowerTotalExpr env arm = some tarm →
    ∃ tout, lowerTotalExpr env out = some tout ∧
      ∀ (ρ : CekEnv) (π : Stack) (stkS : Stack),
        EnvWellFormed env.length ρ → env.length ≤ ρ.length → StackWellFormed π →
        FactsHold PF Γ env ρ →
        (∀ vp, DataKindPred k vp →
          ObsRefines
            (.ret (.funV (.VBuiltin .ChooseData []
              (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
              stkS) vp)
            (.compute π ρ tarm)) →
        ObsRefines
          (.compute (.funV (.VBuiltin .ChooseData []
            (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
            stkS) ρ tp)
          (.compute π ρ tout)

private theorem chooseTargetBridge_delayed {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k : DataKind} {payload c m l i b out : Expr}
    (hbr : ChoosePayloadSpec Γ k payload (selectArm c m l i b k) out) :
    FactRel G PF Γ
      (.Force (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) payload)
        (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b)))
      out := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨⟨⟨⟨⟨_, hfp⟩, hfc⟩, hfm⟩, hfl⟩, hfi⟩, hfb⟩ := hfresh
  obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨t2, tdb, ht2, htdb, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tdi, ht3, htdi, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tdl, ht4, htdl, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tdm, ht5, htdm, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨t6, tdc, ht6, htdc, rfl⟩ := lowerTotalExpr_app_some ht5
  obtain ⟨t7, tp, ht7, htp, rfl⟩ := lowerTotalExpr_app_some ht6
  obtain ⟨t8, ht8, rfl⟩ := lowerTotalExpr_force_some ht7
  rw [lowerTotalExpr_builtin] at ht8; cases ht8
  obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_delay_some htdc
  obtain ⟨tm, htm, rfl⟩ := lowerTotalExpr_delay_some htdm
  obtain ⟨tl, htl, rfl⟩ := lowerTotalExpr_delay_some htdl
  obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_delay_some htdi
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some htdb
  have hfarm : freshIn env (selectArm c m l i b k) = true := by
    cases k <;> assumption
  have htarm : lowerTotalExpr env (selectArm c m l i b k) = some (selectArm tc tm tl ti tb k) := by
    cases k <;> assumption
  obtain ⟨tout, htout, href⟩ := hbr env tp (selectArm tc tm tl ti tb k) hd hfp hfarm htp htarm
  refine ⟨tout, htout, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 11 (chooseData_delayed_head π ρ tp tc tm tl ti tb))
    (reaches_refl _) ?_
  refine href ρ π _ henv hlen hπ hF fun vp hvp =>
    obsRefines_of_reaches (chooseData_delayed_cont hvp) (reaches_refl _) (obsRefines_refl _)

private theorem chooseTargetBridge_pure {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k : DataKind} {payload c m l i b out : Expr}
    (hpc : isPure c = true) (hpm : isPure m = true) (hpl : isPure l = true)
    (hpi : isPure i = true) (hpb : isPure b = true)
    (hbr : ChoosePayloadSpec Γ k payload (selectArm c m l i b k) out) :
    FactRel G PF Γ
      (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData)) payload) c) m) l) i) b)
      out := by
  intro env t hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨⟨⟨⟨⟨_, hfp⟩, hfc⟩, hfm⟩, hfl⟩, hfi⟩, hfb⟩ := hfresh
  obtain ⟨t2, tb, ht2, htb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t3, ti, ht3, hti, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tl, ht4, htl, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tm, ht5, htm, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨t6, tc, ht6, htc, rfl⟩ := lowerTotalExpr_app_some ht5
  obtain ⟨t7, tp, ht7, htp, rfl⟩ := lowerTotalExpr_app_some ht6
  obtain ⟨t8, ht8, rfl⟩ := lowerTotalExpr_force_some ht7
  rw [lowerTotalExpr_builtin] at ht8; cases ht8
  have hfarm : freshIn env (selectArm c m l i b k) = true := by
    cases k <;> assumption
  have htarm : lowerTotalExpr env (selectArm c m l i b k) = some (selectArm tc tm tl ti tb k) := by
    cases k <;> assumption
  obtain ⟨tout, htout, href⟩ := hbr env tp (selectArm tc tm tl ti tb k) hd hfp hfarm htp htarm
  refine ⟨tout, htout, ?_⟩
  intro ρ π henv hlen hπ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
  obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm env ρ (Purity.isPure_expandFix m hpm) htm hws
  obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
  obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
  obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
  have hharm : Halts ρ (selectArm tc tm tl ti tb k) (selectArm vc vm vl vi vb k) := by
    cases k <;> assumption
  refine obsRefines_of_reaches (reaches_of_steps 10 (chooseData_pure_head π ρ tp tc tm tl ti tb))
    (reaches_refl _) ?_
  refine href ρ π _ henv hlen hπ hF fun vp hvp => ?_
  exact obsRefines_of_reaches (chooseData_pure_cont hvp hvc hvm hvl hvi hvb)
    (halts_on_stack hharm π) (obsRefines_refl _)

/-- Retained-payload `ChoosePayloadSpec`: evaluates `payload` first in a `Let`
    and then runs `arm`. -/
private theorem choosePayload_retain_full {Γ : List (VarId × Expr)} {k : DataKind}
    {payload arm : Expr} (unused : VarId) (hbig : maxUidExpr arm < unused.uid)
    (hkind : ∀ env ρ tp vp, EnvDistinct env → FactsHold PF Γ env ρ →
      lowerTotalExpr env payload = some tp → Halts ρ tp vp → DataKindPred k vp) :
    ChoosePayloadSpec Γ k payload arm (.Let [(unused, payload, false)] arm) := by
  intro env tp tarm hd _ _ htp htarm
  have hunused : (freeVars arm).contains unused = false := maxUidExpr_fresh _ _ hbig
  have htarm' : lowerTotalExpr (unused :: env) arm = some (renameTerm (shiftRename 1) tarm) := by
    rw [MIR.lowerTotalExpr_prepend_unused env unused arm hunused, htarm]; rfl
  refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tarm)) tp, ?_, ?_⟩
  · rw [lowerTotalExpr_let_single, htp, htarm']; rfl
  · intro ρ π stkS henv hlen hπ hF hfin
    have hclosed := MIR.lowerTotalExpr_closedAt htarm
    refine obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 3 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro vp hvp
    have hpred := hkind env ρ tp vp hd hF htp hvp
    refine obsRefines_trans (hfin vp hpred) ?_
    exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl)
      (obsEq_shift vp henv hπ hclosed).1

/-- Unary-constructor `ChoosePayloadSpec` with known inner shape, using
    `retainEvalTraceFree` to elide or retain only the inner argument `x`. -/
private theorem choosePayload_unary_known {Γ : List (VarId × Expr)} {k : DataKind}
    {conv : BuiltinFun} {x arm : Expr} (base : Nat)
    (hconv : expectedArgs conv = .one .argV)
    (hstep : ∀ env ρ tx vx, EnvDistinct env → FactsHold PF Γ env ρ →
      lowerTotalExpr env x = some tx → Halts ρ tx vx →
      ∃ vp, evalBuiltin conv [vx] = some vp ∧ DataKindPred k vp) :
    ChoosePayloadSpec Γ k (.App (.Builtin conv) x) arm (retainEvalTraceFree base Γ x arm) := by
  intro env tp tarm hd hfp _ htp htarm
  simp only [freshIn, Bool.and_eq_true] at hfp
  have hfx := hfp.2
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin htp
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      steps 3 (.compute π ρ (.Apply (.Builtin conv) tx)) =
        .compute (.funV (.VBuiltin conv [] (.one .argV)) :: π) ρ tx := by
    intro π ρ
    have h0 : steps 3 (.compute π ρ (.Apply (.Builtin conv) tx)) =
        .compute (.funV (.VBuiltin conv [] (expectedArgs conv)) :: π) ρ tx := rfl
    rw [h0, hconv]
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tarm, htarm, ?_⟩
    intro ρ π stkS henv hlen hπ hF hfin
    obtain ⟨vx, hvx⟩ := totalWithFacts_sound PF_hP 64 Γ x htotal.1 hF hd hfx
      (wellSized_of_wellFormed henv) htx
    obtain ⟨vp, hev, hpred⟩ := hstep env ρ tx vx hd hF htx hvx
    have hfin1 : Reaches (.ret (.funV (.VBuiltin conv [] (.one .argV)) ::
        .funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
          (.more .argV (.more .argV (.one .argV))))))) :: stkS) vx)
        (.ret (.funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
          (.more .argV (.more .argV (.one .argV))))))) :: stkS) vp) := by
      refine ⟨1, ?_⟩
      have h1 : steps 1 (.ret (.funV (.VBuiltin conv [] (.one .argV)) ::
          .funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
            (.more .argV (.more .argV (.one .argV))))))) :: stkS) vx) =
          step (.ret (.funV (.VBuiltin conv [] (expectedArgs conv)) ::
          .funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
            (.more .argV (.more .argV (.one .argV))))))) :: stkS) vx) := by
        rw [hconv]; rfl
      rw [h1]
      simp [step, hconv, hev, ExpectedArgs.head, ExpectedArgs.tail]
    have hreach := reaches_trans (reaches_of_steps 3 (hhead _ ρ))
      (reaches_trans (halts_on_stack hvx _) hfin1)
    exact obsRefines_of_reaches hreach (reaches_refl _) (hfin vp hpred)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr x) (maxUidExpr arm) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused : (freeVars arm).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htarm' : lowerTotalExpr (unused :: env) arm = some (renameTerm (shiftRename 1) tarm) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused arm hunused, htarm]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tarm)) tx, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htx, htarm']; rfl
    · intro ρ π stkS henv hlen hπ hF hfin
      have hclosed := MIR.lowerTotalExpr_closedAt htarm
      refine obsRefines_of_reaches (reaches_of_steps 3 (hhead _ ρ)) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vx hvx
      obtain ⟨vp, hev, hpred⟩ := hstep env ρ tx vx hd hF htx hvx
      have hfin1 : Reaches (.ret (.funV (.VBuiltin conv [] (.one .argV)) ::
          .funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
            (.more .argV (.more .argV (.one .argV))))))) :: stkS) vx)
          (.ret (.funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
            (.more .argV (.more .argV (.one .argV))))))) :: stkS) vp) := by
        refine ⟨1, ?_⟩
        have h1 : steps 1 (.ret (.funV (.VBuiltin conv [] (.one .argV)) ::
            .funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
              (.more .argV (.more .argV (.one .argV))))))) :: stkS) vx) =
            step (.ret (.funV (.VBuiltin conv [] (expectedArgs conv)) ::
            .funV (.VBuiltin .ChooseData [] (.more .argV (.more .argV (.more .argV
              (.more .argV (.more .argV (.one .argV))))))) :: stkS) vx) := by
          rw [hconv]; rfl
        rw [h1]
        simp [step, hconv, hev, ExpectedArgs.head, ExpectedArgs.tail]
      refine obsRefines_trans (obsRefines_of_reaches hfin1 (reaches_refl _) (hfin vp hpred)) ?_
      exact obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl)
        (obsEq_shift vx henv hπ hclosed).1

theorem chooseDataTarget_spec {base : Nat} {Γ : List (VarId × Expr)}
    {payload c m l i b out : Expr}
    (h : chooseDataTarget base Γ payload c m l i b = some out) :
    ∃ k : DataKind, ChoosePayloadSpec Γ k payload (selectArm c m l i b k) out := by
  unfold chooseDataTarget at h
  split at h
  · -- IData x
    rename_i x
    refine ⟨.int, ?_⟩
    split at h
    · rename_i hk
      cases h
      exact choosePayload_unary_known base rfl fun env ρ tx vx hd hF htx hvx => by
        obtain ⟨iv, rfl⟩ := knownInteger_sound PF_produces 64 Γ x hk hF hd htx hvx
        exact ⟨.VCon (.Data (.I iv)), rfl, iv, rfl⟩
    · cases h
      exact choosePayload_retain_full _ (by dsimp [selectArm]; omega) fun env ρ tp vp _ _ htp hvp => by
        obtain ⟨tf, tx, htf, htx, rfl⟩ := lowerTotalExpr_app_some htp
        rw [lowerTotalExpr_builtin] at htf; cases htf
        obtain ⟨wf, vx, hwf, _, rest⟩ := halts_apply hvp
        have hwf' := halts_builtin hwf
        subst hwf'
        obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .IData) ⟨[], rfl, rfl⟩ rest
        have h1 : valueArity (expectedArgs .IData) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
        cases c₀ <;> cases hc
        exact ⟨_, rfl⟩
  · -- BData x
    rename_i x
    refine ⟨.bytes, ?_⟩
    split at h
    · rename_i hk
      cases h
      exact choosePayload_unary_known base rfl fun env ρ tx vx hd hF htx hvx => by
        obtain ⟨bs, rfl⟩ := knownByteString_sound PF_produces 64 Γ x hk hF hd htx hvx
        exact ⟨.VCon (.Data (.B bs)), rfl, bs, rfl⟩
    · cases h
      exact choosePayload_retain_full _ (by dsimp [selectArm]; omega) fun env ρ tp vp _ _ htp hvp => by
        obtain ⟨tf, tx, htf, htx, rfl⟩ := lowerTotalExpr_app_some htp
        rw [lowerTotalExpr_builtin] at htf; cases htf
        obtain ⟨wf, vx, hwf, _, rest⟩ := halts_apply hvp
        have hwf' := halts_builtin hwf
        subst hwf'
        obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .BData) ⟨[], rfl, rfl⟩ rest
        have h1 : valueArity (expectedArgs .BData) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
        cases c₀ <;> cases hc
        exact ⟨_, rfl⟩
  · -- ListData xs
    rename_i xs
    refine ⟨.list, ?_⟩
    split at h
    · rename_i hk
      cases h
      exact choosePayload_unary_known base rfl fun env ρ tx vx hd hF htx hvx => by
        obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ xs hk hF hd htx hvx
        exact ⟨.VCon (.Data (.List ds)), evalBuiltin_listData_dataList ds, ds, rfl⟩
    · cases h
      exact choosePayload_retain_full _ (by dsimp [selectArm]; omega) fun env ρ tp vp _ _ htp hvp => by
        obtain ⟨tf, tx, htf, htx, rfl⟩ := lowerTotalExpr_app_some htp
        rw [lowerTotalExpr_builtin] at htf; cases htf
        obtain ⟨wf, vx, hwf, _, rest⟩ := halts_apply hvp
        have hwf' := halts_builtin hwf
        subst hwf'
        obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .ListData) ⟨[], rfl, rfl⟩ rest
        have h1 : valueArity (expectedArgs .ListData) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
        cases c₀ with
        | ConstList ty elems =>
          have hc' := hc
          change (if ty = dataType then (constListToData elems).bind (fun v => some (Const.Data (.List v))) else none) = some r at hc'
          split at hc'
          · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc'
            cases hds
            exact ⟨ds, rfl⟩
          · cases hc'
        | _ => cases hc
  · -- MapData ps
    rename_i ps
    refine ⟨.map, ?_⟩
    split at h
    · rename_i hk
      cases h
      exact choosePayload_unary_known base rfl fun env ρ tx vx hd hF htx hvx => by
        obtain ⟨ps', rfl⟩ := knownPairDataList_sound PF_produces 64 Γ ps hk hF hd htx hvx
        exact ⟨.VCon (.Data (.Map ps')), evalBuiltin_mapData_pairDataList ps', ps', rfl⟩
    · cases h
      exact choosePayload_retain_full _ (by dsimp [selectArm]; omega) fun env ρ tp vp _ _ htp hvp => by
        obtain ⟨tf, tx, htf, htx, rfl⟩ := lowerTotalExpr_app_some htp
        rw [lowerTotalExpr_builtin] at htf; cases htf
        obtain ⟨wf, vx, hwf, _, rest⟩ := halts_apply hvp
        have hwf' := halts_builtin hwf
        subst hwf'
        obtain ⟨args, hlen, hev⟩ := saturated_apply (b := .MapData) ⟨[], rfl, rfl⟩ rest
        have h1 : valueArity (expectedArgs .MapData) = 1 := rfl
        rw [h1] at hlen
        have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen
        subst hargs
        obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
        cases c₀ with
        | ConstList ty elems =>
          have hc' := hc
          change (if ty = pairDataType then (constListToPairData elems).bind (fun v => some (Const.Data (.Map v))) else none) = some r at hc'
          split at hc'
          · obtain ⟨ps', _, hps⟩ := Option.bind_eq_some_iff.mp hc'
            cases hps
            exact ⟨ps', rfl⟩
          · cases hc'
        | _ => cases hc
  · -- ConstrData tag fields
    rename_i tag fields
    refine ⟨.constr, ?_⟩
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨hw64, hkdl⟩, htot⟩, _⟩ := hcond
      cases tag with
      | Lit lit =>
        obtain ⟨ctag, tytag⟩ := lit
        cases ctag with
        | Integer kval =>
          cases tytag with
          | AtomicType aty =>
            cases aty with
            | TypeInteger =>
              have hwk : word64Ok kval = true := hw64
              intro env tp tarm hd hfp _ htp htarm
              simp only [freshIn, Bool.and_eq_true] at hfp
              have hff := hfp.2
              obtain ⟨ttag, tfields, httag, htfields, rfl⟩ := lowerTotalExpr_binary htp
              rw [lowerTotalExpr_lit] at httag; cases httag
              refine ⟨tarm, htarm, ?_⟩
              intro ρ π stkS henv hlen hπ hF hfin
              obtain ⟨vf, hvf⟩ := totalWithFacts_sound PF_hP 64 Γ fields htot hF hd hff
                (wellSized_of_wellFormed henv) htfields
              obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ fields hkdl hF hd htfields hvf
              have hev : evalBuiltin .ConstrData [.VCon (.dataList ds), .VCon (.Integer kval)] =
                  some (.VCon (.Data (.Constr kval ds))) := by
                rw [show [CekValue.VCon (.dataList ds), .VCon (.Integer kval)] =
                  [Const.dataList ds, .Integer kval].map CekValue.VCon from rfl,
                  evalBuiltin_consts _ _ rfl]
                change (Option.map CekValue.VCon (if (decide (dataType = dataType) && (!sv.ensurable || word64Ok kval)) = true then
                  (constListToData (ds.map Const.Data)).bind (fun v => pure (Const.Data (.Constr kval v)))
                  else none)) = _
                have htrue : (decide (dataType = dataType) && (!sv.ensurable || word64Ok kval)) = true := by
                  simp [hwk]
                rw [if_pos htrue, constListToData_map]
                rfl
              have h7 : Reaches
                  (.compute (.funV (.VBuiltin .ChooseData []
                    (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) :: stkS) ρ
                    (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer kval, .AtomicType .TypeInteger))) tfields))
                  (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer kval)] (.one .argV)) ::
                    .funV (.VBuiltin .ChooseData []
                      (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) :: stkS) ρ
                    tfields) := reaches_of_steps 7 rfl
              have hsrc : Reaches (.compute (.funV (.VBuiltin .ChooseData []
                  (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) :: stkS) ρ
                  (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer kval, .AtomicType .TypeInteger))) tfields))
                  (.ret (.funV (.VBuiltin .ChooseData []
                    (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) :: stkS)
                    (.VCon (.Data (.Constr kval ds)))) := by
                refine reaches_trans h7 ?_
                refine reaches_trans (halts_on_stack hvf _) ?_
                refine ⟨1, ?_⟩
                simp [steps, step, hev, ExpectedArgs.head, ExpectedArgs.tail]
              exact obsRefines_of_reaches hsrc (reaches_refl _) (hfin _ ⟨kval, ds, rfl⟩)
            | _ => cases hw64
          | _ => cases hw64
        | _ => cases hw64
      | _ => cases hw64
    · cases h
      exact choosePayload_retain_full _ (by dsimp [selectArm]; omega) fun env ρ tp vp _ _ htp hvp => by
        obtain ⟨tf, tfields, htf, _, rfl⟩ := lowerTotalExpr_app_some htp
        obtain ⟨tb, ttag, htb, _, rfl⟩ := lowerTotalExpr_app_some htf
        rw [lowerTotalExpr_builtin] at htb; cases htb
        obtain ⟨wf, wfields, hwf, _, rest⟩ := halts_apply hvp
        obtain ⟨wb, wtag, hwb, _, rest1⟩ := halts_apply hwf
        have hwb' := halts_builtin hwb
        subst hwb'
        have hstate : BuiltinState .ConstrData (.one .argV) wf :=
          apply_builtin_state (b := .ConstrData) (rem := .more .argV (.one .argV))
            ⟨[], rfl, rfl⟩ rfl rest1
        obtain ⟨args, hlen, hev⟩ := saturated_apply hstate rest
        have h1 : valueArity (expectedArgs .ConstrData) = 2 := rfl
        rw [h1] at hlen
        obtain ⟨a1, a2, ha⟩ : ∃ a1 a2, wfields :: args = [a1, a2] := by
          rcases args with _ | ⟨x, _ | ⟨y, _⟩⟩ <;> simp at hlen
          exact ⟨wfields, x, rfl⟩
        rw [ha] at hev
        obtain ⟨cs, r, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) hev
        rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _⟩⟩⟩ <;> simp at hcs
        cases c1 <;> (try cases hc)
        cases c2 <;> (try cases hc)
        have hc' := hc
        change (if _ then _ else none) = some r at hc'
        split at hc'
        · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc'
          cases hds
          exact ⟨_, _, rfl⟩
        · cases hc'
  · -- Var payload resolved via `resolveHead`
    rename_i x
    split at h
    · -- IData
      rename_i _ hres
      cases h
      refine ⟨.int, fun env tp tarm hd _ _ htp htarm => ⟨tarm, htarm, fun ρ π stkS henv hlen hπ hF hfin => ?_⟩⟩
      obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htp
      obtain ⟨vp, hvp_lk, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
        (by have := envLookupT_bound env x ix hix; omega)
      have hvp := halts_var_of_lookup hvp_lk
      have hstate := resolveHead_app_unfold PF_hP 64 Γ (.Var x) hres hF hd (by simp [freshIn]) htp hvp
      obtain ⟨k, m, e₁, t₁, ta, w₁, wa, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', _⟩ := hstate
      have hb₁ := resolveHead_forced_halts m Γ e₁ hres₁ (b := .IData) (rem := expectedArgs .IData)
        rfl (hfacts'.mono PF_produces) (hd.drop k) ht₁
      have heq := halts_unique hw₁ hb₁; subst heq
      obtain ⟨args, hlen', hev⟩ := saturated_apply (b := .IData) ⟨[], rfl, rfl⟩ happ
      have h1 : valueArity (expectedArgs .IData) = 1 := rfl
      rw [h1] at hlen'
      have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen'
      subst hargs
      obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
      cases c₀ <;> cases hc
      exact obsRefines_of_reaches (halts_on_stack hvp _) (reaches_refl _) (hfin _ ⟨_, rfl⟩)
    · -- BData
      rename_i _ hres
      cases h
      refine ⟨.bytes, fun env tp tarm hd _ _ htp htarm => ⟨tarm, htarm, fun ρ π stkS henv hlen hπ hF hfin => ?_⟩⟩
      obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htp
      obtain ⟨vp, hvp_lk, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
        (by have := envLookupT_bound env x ix hix; omega)
      have hvp := halts_var_of_lookup hvp_lk
      have hstate := resolveHead_app_unfold PF_hP 64 Γ (.Var x) hres hF hd (by simp [freshIn]) htp hvp
      obtain ⟨k, m, e₁, t₁, ta, w₁, wa, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', _⟩ := hstate
      have hb₁ := resolveHead_forced_halts m Γ e₁ hres₁ (b := .BData) (rem := expectedArgs .BData)
        rfl (hfacts'.mono PF_produces) (hd.drop k) ht₁
      have heq := halts_unique hw₁ hb₁; subst heq
      obtain ⟨args, hlen', hev⟩ := saturated_apply (b := .BData) ⟨[], rfl, rfl⟩ happ
      have h1 : valueArity (expectedArgs .BData) = 1 := rfl
      rw [h1] at hlen'
      have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen'
      subst hargs
      obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
      cases c₀ <;> cases hc
      exact obsRefines_of_reaches (halts_on_stack hvp _) (reaches_refl _) (hfin _ ⟨_, rfl⟩)
    · -- ListData
      rename_i _ hres
      cases h
      refine ⟨.list, fun env tp tarm hd _ _ htp htarm => ⟨tarm, htarm, fun ρ π stkS henv hlen hπ hF hfin => ?_⟩⟩
      obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htp
      obtain ⟨vp, hvp_lk, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
        (by have := envLookupT_bound env x ix hix; omega)
      have hvp := halts_var_of_lookup hvp_lk
      have hstate := resolveHead_app_unfold PF_hP 64 Γ (.Var x) hres hF hd (by simp [freshIn]) htp hvp
      obtain ⟨k, m, e₁, t₁, ta, w₁, wa, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', _⟩ := hstate
      have hb₁ := resolveHead_forced_halts m Γ e₁ hres₁ (b := .ListData) (rem := expectedArgs .ListData)
        rfl (hfacts'.mono PF_produces) (hd.drop k) ht₁
      have heq := halts_unique hw₁ hb₁; subst heq
      obtain ⟨args, hlen', hev⟩ := saturated_apply (b := .ListData) ⟨[], rfl, rfl⟩ happ
      have h1 : valueArity (expectedArgs .ListData) = 1 := rfl
      rw [h1] at hlen'
      have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen'
      subst hargs
      obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
      cases c₀ with
      | ConstList ty elems =>
        have hc' := hc
        change (if ty = dataType then (constListToData elems).bind (fun v => some (Const.Data (.List v))) else none) = some r at hc'
        split at hc'
        · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc'
          cases hds
          exact obsRefines_of_reaches (halts_on_stack hvp _) (reaches_refl _) (hfin _ ⟨ds, rfl⟩)
        · cases hc'
      | _ => cases hc
    · -- MapData
      rename_i _ hres
      cases h
      refine ⟨.map, fun env tp tarm hd _ _ htp htarm => ⟨tarm, htarm, fun ρ π stkS henv hlen hπ hF hfin => ?_⟩⟩
      obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htp
      obtain ⟨vp, hvp_lk, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
        (by have := envLookupT_bound env x ix hix; omega)
      have hvp := halts_var_of_lookup hvp_lk
      have hstate := resolveHead_app_unfold PF_hP 64 Γ (.Var x) hres hF hd (by simp [freshIn]) htp hvp
      obtain ⟨k, m, e₁, t₁, ta, w₁, wa, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', _⟩ := hstate
      have hb₁ := resolveHead_forced_halts m Γ e₁ hres₁ (b := .MapData) (rem := expectedArgs .MapData)
        rfl (hfacts'.mono PF_produces) (hd.drop k) ht₁
      have heq := halts_unique hw₁ hb₁; subst heq
      obtain ⟨args, hlen', hev⟩ := saturated_apply (b := .MapData) ⟨[], rfl, rfl⟩ happ
      have h1 : valueArity (expectedArgs .MapData) = 1 := rfl
      rw [h1] at hlen'
      have hargs : args = [] := by cases args with | nil => rfl | cons _ _ => simp at hlen'
      subst hargs
      obtain ⟨c₀, r, _, hc, rfl⟩ := evalBuiltin_single (by decide) hev
      cases c₀ with
      | ConstList ty elems =>
        have hc' := hc
        change (if ty = pairDataType then (constListToPairData elems).bind (fun v => some (Const.Data (.Map v))) else none) = some r at hc'
        split at hc'
        · obtain ⟨ps', _, hps⟩ := Option.bind_eq_some_iff.mp hc'
          cases hps
          exact obsRefines_of_reaches (halts_on_stack hvp _) (reaches_refl _) (hfin _ ⟨ps', rfl⟩)
        · cases hc'
      | _ => cases hc
    · -- ConstrData
      rename_i _ hres
      cases h
      refine ⟨.constr, fun env tp tarm hd _ _ htp htarm => ⟨tarm, htarm, fun ρ π stkS henv hlen hπ hF hfin => ?_⟩⟩
      obtain ⟨ix, hix, rfl⟩ := lowerTotalExpr_var_some htp
      obtain ⟨vp, hvp_lk, _⟩ := envWellFormed_lookup env.length henv (n := ix + 1) (by omega)
        (by have := envLookupT_bound env x ix hix; omega)
      have hvp := halts_var_of_lookup hvp_lk
      have hstate := resolveHead_app_unfold PF_hP 64 Γ (.Var x) hres hF hd (by simp [freshIn]) htp hvp
      obtain ⟨k, m, e₁, t₁, ta, w₁, wa, _, _, hres₁, ht₁, _, hw₁, _, happ, _, _, hfacts', _⟩ := hstate
      have hbp : builtinProtocolAfterSuccess (resolveHead m Γ e₁) =
          some (.ConstrData, .one .argV) := by
        rw [hres₁]; rfl
      have hw₁' := resolveHead_protocol PF_produces m Γ e₁ hbp hfacts' (hd.drop k) ht₁ hw₁
      obtain ⟨args, hlen', hev⟩ := saturated_apply hw₁' happ
      have h1 : valueArity (expectedArgs .ConstrData) = 2 := rfl
      rw [h1] at hlen'
      obtain ⟨a1, a2, ha⟩ : ∃ a1 a2, wa :: args = [a1, a2] := by
        rcases args with _ | ⟨y, _ | ⟨z, _⟩⟩ <;> simp at hlen'
        exact ⟨wa, y, rfl⟩
      rw [ha] at hev
      obtain ⟨cs, r, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) hev
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _⟩⟩⟩ <;> simp at hcs
      cases c1 <;> (try cases hc)
      cases c2 <;> (try cases hc)
      have hc' := hc
      change (if _ then _ else none) = some r at hc'
      split at hc'
      · obtain ⟨ds, _, hds⟩ := Option.bind_eq_some_iff.mp hc'
        cases hds
        exact obsRefines_of_reaches (halts_on_stack hvp _) (reaches_refl _) (hfin _ ⟨_, ds, rfl⟩)
      · cases hc'
    · cases h
  · cases h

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

theorem preserveFstPairEval_fresh {base : Nat} {Γ : List (VarId × Expr)} {a b : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y)
    (ha : freshIn env a = true) (hb : freshIn env b = true) :
    freshIn env (preserveFstPairEval base Γ a b) = true := by
  unfold preserveFstPairEval
  split
  · exact ha
  · dsimp only
    rw [freshIn_let_cons, freshIn_let_single, freshIn_let_single]
    simp only [Bool.and_eq_true]
    refine ⟨⟨ha, ?_⟩, ⟨?_, ?_⟩, by simp [freshIn]⟩
    · rw [lookup_none_of_not_G hG (not_genSafe (Nat.le_max_left _ _) rfl)]; rfl
    · exact freshIn_cons_of_big hb (by dsimp; omega)
    · have hne : ({ uid := max base (max (maxUidExpr a) (maxUidExpr b) + 1), origin := .gen, hint := "fst" } ==
          ({ uid := max base (max (maxUidExpr a) (maxUidExpr b) + 1) + 1, origin := .gen, hint := "evaluated" } : VarId)) = false := by
        rw [VarId.beq_false_iff]; right; dsimp; omega
      rw [envLookupT_cons_neq _ _ env hne,
        lookup_none_of_not_G hG (not_genSafe (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) rfl)]
      rfl

theorem chooseDataTarget_fresh {base : Nat} {Γ : List (VarId × Expr)}
    {payload c m l i b out : Expr} {env : List VarId}
    (hG : ∀ y ∈ env, GenSafe base y)
    (hfp : freshIn env payload = true) (hfc : freshIn env c = true)
    (hfm : freshIn env m = true) (hfl : freshIn env l = true)
    (hfi : freshIn env i = true) (hfb : freshIn env b = true)
    (h : chooseDataTarget base Γ payload c m l i b = some out) :
    freshIn env out = true := by
  have let_fresh : ∀ (p arm : Expr) (uid : Nat),
      base ≤ uid → maxUidExpr arm < uid →
      freshIn env p = true → freshIn env arm = true →
      freshIn env (.Let [({ uid := uid, origin := .gen, hint := "evaluated" }, p, false)] arm) = true := by
    intro p arm uid hbase harm hfp' hfa'
    rw [freshIn_let_single]
    simp only [Bool.and_eq_true]
    refine ⟨⟨hfp', ?_⟩, ?_⟩
    · rw [lookup_none_of_not_G hG (not_genSafe hbase rfl)]; rfl
    · exact freshIn_cons_of_big hfa' harm
  unfold chooseDataTarget at h
  split at h
  · simp only [freshIn, Bool.and_eq_true] at hfp
    split at h
    · cases h; exact retainEvalTraceFree_fresh hG hfp.2 hfi
    · cases h; exact let_fresh _ i _ (Nat.le_max_left _ _) (by omega)
        (by simp [freshIn, hfp.2]) hfi
  · simp only [freshIn, Bool.and_eq_true] at hfp
    split at h
    · cases h; exact retainEvalTraceFree_fresh hG hfp.2 hfb
    · cases h; exact let_fresh _ b _ (Nat.le_max_left _ _) (by omega)
        (by simp [freshIn, hfp.2]) hfb
  · simp only [freshIn, Bool.and_eq_true] at hfp
    split at h
    · cases h; exact retainEvalTraceFree_fresh hG hfp.2 hfl
    · cases h; exact let_fresh _ l _ (Nat.le_max_left _ _) (by omega)
        (by simp [freshIn, hfp.2]) hfl
  · simp only [freshIn, Bool.and_eq_true] at hfp
    split at h
    · cases h; exact retainEvalTraceFree_fresh hG hfp.2 hfm
    · cases h; exact let_fresh _ m _ (Nat.le_max_left _ _) (by omega)
        (by simp [freshIn, hfp.2]) hfm
  · split at h
    · cases h; exact hfc
    · cases h; exact let_fresh _ c _ (Nat.le_max_left _ _) (by omega) hfp hfc
  · split at h
    · cases h; exact hfi
    · cases h; exact hfb
    · cases h; exact hfl
    · cases h; exact hfm
    · cases h; exact hfc
    · cases h
  · cases h

omit sv in
theorem unaryDataRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hx : freshIn env x = true) :
    freshIn env (unaryDataRewrite Γ x) = true := by
  unfold unaryDataRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.2.2
    · exact hx
  · exact hx

theorem binaryDataPairRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (binaryDataPairRewrite base Γ x) = true := by
  unfold binaryDataPairRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, hx.1.2.2⟩, hx.2.2⟩
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact preserveFstPairEval_fresh hG hx.2.1.2 hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2.1.2 hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2.2 (by simp [freshIn])
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2.2 (by simp [freshIn])
    · exact hx
  · exact hx

theorem dataPairRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (dataPairRewrite base Γ x) = true :=
  binaryDataPairRewrite_fresh hG (unaryDataRewrite_fresh hx)

theorem chooseDataRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (chooseDataRewrite base Γ x) = true := by
  unfold chooseDataRewrite
  split
  · rename_i payload c m l i b
    cases ho : chooseDataTarget base Γ payload c m l i b with
    | none => simp [hx]
    | some out =>
      simp only [Option.getD_some]
      simp only [freshIn, Bool.and_eq_true] at hx
      exact chooseDataTarget_fresh hG hx.1.1.1.1.1.2 hx.1.1.1.1.2 hx.1.1.1.2
        hx.1.1.2 hx.1.2 hx.2 ho
  · rename_i payload c m l i b
    split
    · cases ho : chooseDataTarget base Γ payload c m l i b with
      | none => simp [hx]
      | some out =>
        simp only [Option.getD_some]
        simp only [freshIn, Bool.and_eq_true] at hx
        exact chooseDataTarget_fresh hG hx.1.1.1.1.1.2 hx.1.1.1.1.2 hx.1.1.1.2
          hx.1.1.2 hx.1.2 hx.2 ho
    · exact hx
  · exact hx

theorem dataAlgebraRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (dataAlgebraRewrite base Γ x) = true :=
  chooseDataRewrite_fresh hG (dataPairRewrite_fresh hG hx)

omit sv in
theorem dataAlgebraBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (dataAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (dataAlgebraWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (dataAlgebraBindings base Γ bindings).1
          (dataAlgebraWalk base (dataAlgebraBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [dataAlgebraBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [dataAlgebraBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      dataAlgebraBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, dataAlgebraWalk base Γ r) :: Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem dataAlgebraWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (dataAlgebraWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := dataAlgebraBindings_fresh base body
      (fun Γ' env' hG' hf' => dataAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => dataAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply dataAlgebraRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      dataAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    apply dataAlgebraRewrite_fresh hG
    simp only [freshIn] at hf ⊢
    exact dataAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact dataAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact dataAlgebraWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [dataAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨dataAlgebraWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact dataAlgebraWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [dataAlgebraWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [dataAlgebraWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [dataAlgebraWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [dataAlgebraWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `FactRel` and top-level `dataAlgebra_refines` -/

theorem unaryDataRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (unaryDataRewrite Γ x) := by
  unfold unaryDataRewrite
  split
  · split
    · rename_i hk; exact unIData_iData_factRel hk
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hk; exact unBData_bData_factRel hk
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hk; exact unMapData_mapData_factRel hk
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hk; exact unListData_listData_factRel hk
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem binaryDataPairRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (binaryDataPairRewrite base Γ x) := by
  unfold binaryDataPairRewrite
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact equalsData_iData_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact fstPair_mkPairData_factRel base hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact sndPair_mkPairData_factRel base hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hk; exact nullList_mkNil_factRel base (.inl rfl) hk
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hk; exact nullList_mkNil_factRel base (.inr rfl) hk
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem dataPairRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (dataPairRewrite base Γ x) :=
  (unaryDataRewrite_factRel base Γ x).trans (binaryDataPairRewrite_factRel base Γ _)
    (fun _ _ hf => unaryDataRewrite_fresh hf)

theorem chooseDataRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (chooseDataRewrite base Γ x) := by
  unfold chooseDataRewrite
  split
  · rename_i payload c m l i b
    cases ho : chooseDataTarget base Γ payload c m l i b with
    | none => simp; exact FactRel.refl _ _ _ _
    | some out =>
      simp only [Option.getD_some]
      obtain ⟨k, hk⟩ := chooseDataTarget_spec ho
      exact chooseTargetBridge_delayed hk
  · rename_i payload c m l i b
    split
    · rename_i hp
      simp only [Bool.and_eq_true] at hp
      cases ho : chooseDataTarget base Γ payload c m l i b with
      | none => simp; exact FactRel.refl _ _ _ _
      | some out =>
        simp only [Option.getD_some]
        obtain ⟨k, hk⟩ := chooseDataTarget_spec ho
        exact chooseTargetBridge_pure hp.1.1.1.1 hp.1.1.1.2 hp.1.1.2 hp.1.2 hp.2 hk
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem dataAlgebraRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (dataAlgebraRewrite base Γ x) :=
  (dataPairRewrite_factRel base Γ x).trans (chooseDataRewrite_factRel base Γ _)
    (fun _ hG hx => dataPairRewrite_fresh hG hx)

theorem dataAlgebraBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (GenSafe base) PF Γ body (dataAlgebraWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (dataAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (dataAlgebraWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (dataAlgebraWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (dataAlgebraBindings base Γ bindings).1
            (dataAlgebraWalk base (dataAlgebraBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [dataAlgebraBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [dataAlgebraBindings.eq_2]
    simp only []
    have ih := dataAlgebraBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, dataAlgebraWalk base Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (dataAlgebraWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem dataAlgebraWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (dataAlgebraWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [dataAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := dataAlgebraBindings_factRel base body
      (fun Γ' => dataAlgebraWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => dataAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => dataAlgebraWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => dataAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [dataAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    exact (dataAlgebraWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
  | .Fix f b, Γ, hmax => by
    rw [dataAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [dataAlgebraWalk.eq_2]
      simp only [maxUidExpr] at hmax
      exact (dataAlgebraWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [dataAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((dataAlgebraWalk_factRel base f Γ (by omega)).app
      (dataAlgebraWalk_factRel base a Γ (by omega))).trans (dataAlgebraRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      dataAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [dataAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    refine (dataAlgebraWalk_factRel base b Γ (by omega)).force.trans
      (dataAlgebraRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn] at hf ⊢
    exact dataAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, hmax => by
    rw [dataAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (dataAlgebraWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [dataAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      dataAlgebraWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [dataAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (dataAlgebraWalk base Γ c) :=
      fun c hc => dataAlgebraWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (dataAlgebraWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [dataAlgebraWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [dataAlgebraWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [dataAlgebraWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [dataAlgebraWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- Pass 8 (`dataAlgebra`) refines its input under every semantics variant (`C` and `E`). -/
theorem dataAlgebra_refines (e : Expr) : MIRCtxRefines e (dataAlgebra e) := by
  unfold dataAlgebra
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (dataAlgebraWalk_factRel _ _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
