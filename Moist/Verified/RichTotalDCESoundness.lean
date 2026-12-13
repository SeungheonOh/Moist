import Lean
import Moist.MIR.Optimize.Advanced.RichTotalDCE
import Moist.Verified.ShapesSoundness.Simplify
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.DataIdentitySoundness
import Moist.Verified.IntegerMulDivSoundness
import Moist.Verified.BitwiseArrayValueSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Rich Totality Dead Code Elimination (`eliminateRichDeadLets`)

Proves:
1. Soundness of local shape predicates (`knownWord64`, `knownInt64`,
   `knownReplicateCount`, `knownWord8`, `knownNonZeroBoundedInt`, `knownArray`,
   `knownValue`, `knownNatLt`, `knownZeroInt`).
2. `richTotal_halts` (for `PF`) and `richTotal_sound` (parametric over `P`):
   any expression accepted by `richTotal` halts without error under `FactsHold`
   and `WellSizedEnv` in every `SemVariant` (`.C` and `.E`).
3. `FactRel` soundness of `richTotalDCEWalk` (dropping unused `Let` bindings and
   unused `App (Lam x body) arg` beta redexes, clearing shadowed binders on
   `Lam`/`Fix`/`Let`/`Case` lambdas) and freshness preservation
   (`richTotalDCEWalk_fresh`).
4. Top-level `Moist.Verified.RichTotalDCE.eliminateRichDeadLets_refines :
   MIRCtxRefines e (Moist.MIR.Advanced.eliminateRichDeadLets e)`.
-/

namespace Moist.Verified.ShapeFacts.RichTotalDCE

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.RichTotalDCE
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString knownData
  knownDataPair knownDataList knownPairDataList knownList mkConsCompatible)
open Moist.MIR.Advanced.DataIdentity (knownString boundedByteString)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal)
open Moist.MIR.Advanced.BitwiseArrayValue (knownUnit)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (ByteStringValue DataValue DataPairValue DataListValue PairDataListValue
   knownByteString_sound knownData_sound knownDataPair_sound knownDataList_sound
   knownPairDataList_sound knownList_sound mkCons_compat_sound mkCons_compat_eval
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.DataIdentity
  (StringValue BoundedByteStringValue knownString_sound boundedByteString_sound)
open Moist.Verified.ShapeFacts.IntegerMulDiv
  (BoundedIntVal boundedIntVal_sound indexByteString_bounded countSetBits_bounded
   lengthOfByteString_bounded)
open Moist.Verified.ShapeFacts.BitwiseArrayValue
  (UnitValue knownUnit_sound)

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem wellSizedEnv_extend {d : Nat} {ρ : CekEnv} (v : CekValue)
    (h : Semantics.WellSizedEnv d ρ) :
    Semantics.WellSizedEnv (d + 1) (ρ.extend v) := by
  intro n hn hle
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact ⟨v, rfl⟩
    | succ m' => exact h (m' + 1) (by omega) (by omega)

omit sv in
private theorem wellSizedEnv_extend_many :
    ∀ {vs : List CekValue} {d : Nat} {ρ : CekEnv},
      Semantics.WellSizedEnv d ρ →
      Semantics.WellSizedEnv (d + vs.length) (vs.foldl CekEnv.extend ρ)
  | [], d, ρ, h => h
  | v :: vs, d, ρ, h => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := wellSizedEnv_extend v h
    have ih := wellSizedEnv_extend_many (vs := vs) h1
    simpa [Nat.add_comm 1 vs.length, Nat.add_assoc] using ih

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

omit sv in
private theorem rem_one_argV_of {rem : ExpectedArgs}
    (hhead : rem.head = .argV) (hfinal : rem.isFinal = true) :
    rem = .one .argV := by
  cases rem with
  | one k =>
    cases k
    · rfl
    · exact absurd hhead (by decide)
  | more _ _ => simp [ExpectedArgs.isFinal] at hfinal

omit sv in
private theorem argKind_beq_argV {k : ArgKind} (h : (k == .argV) = true) : k = .argV := by
  cases k <;> first | rfl | exact absurd h (by decide)

omit sv in
private theorem argKind_beq_argQ {k : ArgKind} (h : (k == .argQ) = true) : k = .argQ := by
  cases k <;> first | rfl | exact absurd h (by decide)

omit sv in
private theorem lowerTotalExprList_length {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term},
      MIR.lowerTotalExprList env es = some ts → ts.length = es.length
  | [], _, h => by rw [MIR.lowerTotalExprList_nil] at h; cases h; rfl
  | e :: es, _, h => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases he : lowerTotalExpr env e with
    | none => rw [he] at h; cases h
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at h; cases h
      | some tes =>
        rw [he, hes] at h; cases h
        simp [lowerTotalExprList_length hes]

omit sv in
private theorem lowerTotalExprList_getElem? {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term},
      MIR.lowerTotalExprList env es = some ts →
      ∀ (i : Nat) {t : Term}, ts[i]? = some t →
        ∃ e, es[i]? = some e ∧ lowerTotalExpr env e = some t
  | [], _, h, i, t, ht => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h; simp at ht
  | e :: es, _, h, i, t, ht => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases he : lowerTotalExpr env e with
    | none => rw [he] at h; cases h
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at h; cases h
      | some tes =>
        rw [he, hes] at h; cases h
        cases i with
        | zero => simp at ht; subst ht; exact ⟨e, rfl, he⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at ht ⊢
          exact lowerTotalExprList_getElem? hes i' ht

omit sv in
private theorem freshInList_getElem? {avoid : List VarId} :
    ∀ {es : List Expr}, freshInList avoid es = true →
      ∀ (i : Nat) {e : Expr}, es[i]? = some e → freshIn avoid e = true
  | [], _, i, e, he => by simp at he
  | x :: xs, hf, i, e, he => by
    simp only [freshInList, Bool.and_eq_true] at hf
    cases i with
    | zero => simp at he; subst he; exact hf.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at he
      exact freshInList_getElem? hf.2 i' he

omit sv in
private theorem lowerTotalExpr_constr_some {env : List VarId} {tag : Nat} {fields : List Expr}
    {t : Term} (h : lowerTotalExpr env (.Constr tag fields) = some t) :
    ∃ tfields, MIR.lowerTotalExprList env fields = some tfields ∧ t = .Constr tag tfields := by
  rw [MIR.lowerTotalExpr_constr_of_list] at h
  cases hfs : MIR.lowerTotalExprList env fields with
  | none => rw [hfs] at h; cases h
  | some tfs => rw [hfs] at h; cases h; exact ⟨tfs, rfl, rfl⟩

omit sv in
private theorem mem_lowerTotalExprList {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term},
      MIR.lowerTotalExprList env es = some ts →
      ∀ {e : Expr}, e ∈ es → ∃ te ∈ ts, lowerTotalExpr env e = some te
  | [], _, h, _, he => by cases he
  | a :: as, _, h, e, he => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at h; cases h
    | some ta =>
      cases has : MIR.lowerTotalExprList env as with
      | none => rw [ha, has] at h; cases h
      | some tas =>
        rw [ha, has] at h; cases h
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨ta, .head _, ha⟩
        · obtain ⟨te, hte, hlow⟩ := mem_lowerTotalExprList has he'
          exact ⟨te, .tail _ hte, hlow⟩

/-! ## Value predicates and soundness -/

def Word64Value (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ (!sv.ensurable || word64Ok i) = true

def Int64Value (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ int64Ok i = true

def ReplicateCountValue (v : CekValue) : Prop :=
  ∃ n : Int, v = .VCon (.Integer n) ∧ 0 ≤ n ∧ n ≤ 8192

def Word8Value (v : CekValue) : Prop :=
  ∃ b : Int, v = .VCon (.Integer b) ∧ word8Ok b = true

def NonZeroBoundedIntVal (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ i : Int, v = .VCon (.Integer i) ∧ i ≠ 0 ∧ cIntegerOk sv i = true

def ArrayValue (v : CekValue) : Prop :=
  ∃ elemTy items, v = .VCon (.ConstArray elemTy items)

def ValueValue (v : CekValue) : Prop :=
  ∃ entries, v = .VCon (.Value entries)

def NatLtValue (bound : Nat) (v : CekValue) : Prop :=
  ∃ n : Int, v = .VCon (.Integer n) ∧ 0 ≤ n ∧ n.toNat < bound

def ZeroIntValue (v : CekValue) : Prop :=
  v = .VCon (.Integer 0)

omit sv in
private theorem word64Ok_of_nat_lt {k : Nat} (hk : k < 2 ^ 64) :
    word64Ok (Int.ofNat k) = true := by
  simp only [word64Ok, Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]
  omega

omit sv in
private theorem word64Value_of_nat_lt (sv : SemVariant) {k : Nat} (hk : k < 2 ^ 64) :
    Word64Value sv (.VCon (.Integer (Int.ofNat k))) := by
  refine ⟨Int.ofNat k, rfl, ?_⟩
  cases sv
  · rfl
  · simp only [SemVariant.ensurable, Bool.not_true, Bool.false_or]
    exact word64Ok_of_nat_lt hk

theorem knownWord64_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownWord64 n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → Word64Value sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownWord64] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownWord64] at h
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
      cases c with
      | Integer val =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownWord64] at h
          exact ⟨_, rfl, by simp [h]⟩
        | _ => simp [knownWord64] at h
      | _ => simp [knownWord64] at h
    | App f a =>
      simp only [knownWord64] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        simp only [Option.any_some, Bool.and_eq_true] at h
        obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
        have hrem := rem_one_argV_of (argKind_beq_argV hhead) hfinal
        subst hrem
        have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
        cases b <;> (dsimp at hb; try exact absurd hb (by decide))
        · -- LengthOfByteString
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hbv := lengthOfByteString_bounded hP hb hfacts hd hta hwa hstate rest
          obtain ⟨i, rfl, hok, hE⟩ := hbv
          rw [show valueArity (expectedArgs .LengthOfByteString) = 1 from rfl] at hlen
          have hnil : args = [] := by
            cases args with | nil => rfl | cons _ _ => simp at hlen
          subst hnil
          obtain ⟨bs, hbs, _⟩ := ByteListAlgebra.boundedByteString_sound hP n Γ a hb hfacts hd hta hwa
          rw [hbs] at heval
          rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl] at heval
          dsimp [evalBuiltinConst] at heval
          cases heval
          cases sv
          · exact ⟨_, rfl, rfl⟩
          · have hlt : bs.size < 2 ^ 64 := by
              have := hE rfl
              rw [Int.natAbs_natCast] at this
              exact this
            exact word64Value_of_nat_lt .E hlt
        · -- IndexByteString
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, heq⟩ := evalBuiltin_const (by decide) heval
          cases heq
          rw [show valueArity (expectedArgs .IndexByteString) = 2 from rfl] at hlen
          have hlen2 : cs.length = 2 := by rw [hcs]; simpa using hlen
          rcases cs with _ | ⟨x, _ | ⟨y, _ | rest'⟩⟩ <;> simp at hlen2
          cases x with
          | Integer idx =>
            cases y with
            | ByteString bs =>
              dsimp [evalBuiltinConst] at hc
              split at hc
              · cases hc
                have hlt : (UInt8.toNat (bs.get! idx.toNat)) < 2 ^ 64 :=
                  Nat.lt_trans (UInt8.toNat_lt _) (by decide)
                exact word64Value_of_nat_lt sv hlt
              · cases hc
            | _ => dsimp [evalBuiltinConst] at hc; cases hc
          | _ => dsimp [evalBuiltinConst] at hc; cases hc
        · -- CountSetBits
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          have hbv := countSetBits_bounded hlen heval
          obtain ⟨i, rfl, hok, hE⟩ := hbv
          obtain ⟨cs, c, hcs, hc, heq⟩ := evalBuiltin_const (by decide) heval
          cases heq
          rw [show valueArity (expectedArgs .CountSetBits) = 1 from rfl] at hlen
          have hlen1 : cs.length = 1 := by rw [hcs]; simpa using hlen
          rcases cs with _ | ⟨x, _ | rest'⟩ <;> simp at hlen1
          cases x with
          | ByteString bs =>
            dsimp [evalBuiltinConst] at hc
            split at hc
            · cases hc
              cases sv
              · exact ⟨_, rfl, rfl⟩
              · refine ⟨_, rfl, ?_⟩
                simp only [SemVariant.ensurable, Bool.not_true, Bool.false_or]
                exact word64Ok_of_nat_lt (by have := hE rfl; simpa [Int.natAbs_natCast] using this)
            · cases hc
          | _ => dsimp [evalBuiltinConst] at hc; cases hc
    | Case _ alts =>
      simp only [knownWord64, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (Word64Value sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hi⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hi⟩⟩
    | _ => simp [knownWord64] at h

theorem knownInt64_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownInt64 n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → Int64Value v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownInt64] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownInt64] at h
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
      cases c with
      | Integer val =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownInt64] at h
          exact ⟨_, rfl, h⟩
        | _ => simp [knownInt64] at h
      | _ => simp [knownInt64] at h
    | Case _ alts =>
      simp only [knownInt64, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result Int64Value hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hi⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hi⟩⟩
    | _ => simp [knownInt64] at h

theorem knownReplicateCount_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownReplicateCount n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → ReplicateCountValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownReplicateCount] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownReplicateCount] at h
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
      cases c with
      | Integer val =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownReplicateCount] at h
          exact ⟨_, rfl, h.1, h.2⟩
        | _ => simp [knownReplicateCount] at h
      | _ => simp [knownReplicateCount] at h
    | Case _ alts =>
      simp only [knownReplicateCount, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ReplicateCountValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨k, rfl, hk1, hk2⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨k, rfl, hk1, hk2⟩⟩
    | _ => simp [knownReplicateCount] at h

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
      cases c with
      | Integer val =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownWord8] at h
          exact ⟨_, rfl, h⟩
        | _ => simp [knownWord8] at h
      | _ => simp [knownWord8] at h
    | Case _ alts =>
      simp only [knownWord8, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result Word8Value hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨b, rfl, hb⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨b, rfl, hb⟩⟩
    | _ => simp [knownWord8] at h

theorem knownNonZeroBoundedInt_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownNonZeroBoundedInt n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → NonZeroBoundedIntVal sv v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownNonZeroBoundedInt] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownNonZeroBoundedInt] at h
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
      cases c with
      | Integer val =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownNonZeroBoundedInt] at h
          exact ⟨_, rfl, h.1, cIntegerOk_of_natAbs_lt sv _ h.2⟩
        | _ => simp [knownNonZeroBoundedInt] at h
      | _ => simp [knownNonZeroBoundedInt] at h
    | Case _ alts =>
      simp only [knownNonZeroBoundedInt, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (NonZeroBoundedIntVal sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨i, rfl, hnz, hok⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨i, rfl, hnz, hok⟩⟩
    | _ => simp [knownNonZeroBoundedInt] at h

omit sv in
private theorem beq_listToArray {x : Expr} (h : (x == Expr.Force (.Builtin .ListToArray)) = true) :
    x = .Force (.Builtin .ListToArray) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.ListToArray) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

theorem knownArray_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownArray n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → ArrayValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownArray] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownArray] at h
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
      cases c with
      | ConstArray elemTy items =>
        cases ty with
        | TypeOperator op =>
          cases op with
          | TypeArray _ => exact ⟨_, _, rfl⟩
          | _ => simp [knownArray] at h
        | _ => simp [knownArray] at h
      | _ => simp [knownArray] at h
    | App f _ =>
      change (resolveHead n Γ f == Expr.Force (.Builtin .ListToArray)) = true at h
      have hres := beq_listToArray h
      obtain ⟨tf, _, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, _, hwf, _, rest⟩ := halts_apply hv
      have hp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.ListToArray, .one .argV) := by
        rw [hres]; rfl
      have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
      obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
      obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
      rw [show valueArity (expectedArgs .ListToArray) = 1 from rfl] at hlen
      rw [← hcs] at hlen
      rcases cs with _ | ⟨x, _ | rest'⟩ <;> simp at hlen
      cases x with
      | ConstList _ _ =>
        dsimp [evalBuiltinConst] at hc
        cases hc; exact ⟨_, _, rfl⟩
      | _ => dsimp [evalBuiltinConst] at hc; cases hc
    | Case _ alts =>
      simp only [knownArray, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ArrayValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨ty, items, rfl⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨ty, items, rfl⟩⟩
    | _ => simp [knownArray] at h

theorem valueBuiltin_result {b : BuiltinFun} (hb : valueBuiltin b = true)
    {vs : List CekValue} {v : CekValue} (hlen : vs.length = valueArity (expectedArgs b))
    (h : evalBuiltin b vs = some v) : ValueValue v := by
  have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp [valueBuiltin] at hb <;> decide
  obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np h
  rw [← hcs] at hlen
  suffices ∃ entries, c = .Value entries by
    obtain ⟨entries, rfl⟩ := this; exact ⟨entries, rfl⟩
  cases b <;> (dsimp [valueBuiltin] at hb; try exact absurd hb (by decide))
  · -- InsertCoin
    rw [show valueArity (expectedArgs .InsertCoin) = 4 from rfl] at hlen
    rcases cs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | rest⟩⟩⟩⟩ <;> simp at hlen
    cases x1 with
    | Value v =>
      cases x2 with
      | Integer a =>
        cases x3 with
        | ByteString t =>
          cases x4 with
          | ByteString c =>
            dsimp [evalBuiltinConst] at hc
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
          | _ => dsimp [evalBuiltinConst] at hc; cases hc
        | _ => dsimp [evalBuiltinConst] at hc; cases hc
      | _ => dsimp [evalBuiltinConst] at hc; cases hc
    | _ => dsimp [evalBuiltinConst] at hc; cases hc
  · -- ScaleValue
    rw [show valueArity (expectedArgs .ScaleValue) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x1, _ | ⟨x2, _ | rest⟩⟩ <;> simp at hlen
    cases x1 with
    | Value v =>
      cases x2 with
      | Integer f =>
        dsimp [evalBuiltinConst] at hc
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
      | _ => dsimp [evalBuiltinConst] at hc; cases hc
    | _ => dsimp [evalBuiltinConst] at hc; cases hc
  · -- UnionValue
    rw [show valueArity (expectedArgs .UnionValue) = 2 from rfl] at hlen
    rcases cs with _ | ⟨x1, _ | ⟨x2, _ | rest⟩⟩ <;> simp at hlen
    cases x1 with
    | Value v1 =>
      cases x2 with
      | Value v2 =>
        dsimp [evalBuiltinConst] at hc
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
      | _ => dsimp [evalBuiltinConst] at hc; cases hc
    | _ => dsimp [evalBuiltinConst] at hc; cases hc
  · -- UnValueData
    rw [show valueArity (expectedArgs .UnValueData) = 1 from rfl] at hlen
    rcases cs with _ | ⟨x1, _ | rest⟩ <;> simp at hlen
    cases x1 with
    | Data d =>
      dsimp [evalBuiltinConst] at hc
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact ⟨_, rfl⟩
    | _ => dsimp [evalBuiltinConst] at hc; cases hc

theorem knownValue_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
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
      cases c with
      | Value entries =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownValue] at h
          exact ⟨_, rfl⟩
        | _ => simp [knownValue] at h
      | _ => simp [knownValue] at h
    | App f _ =>
      simp only [knownValue] at h
      obtain ⟨tf, _, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, _, hwf, _, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        simp only [Option.any_some, Bool.and_eq_true] at h
        obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
        have hrem := rem_one_argV_of (argKind_beq_argV hhead) hfinal
        subst hrem
        have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        exact valueBuiltin_result hb hlen heval
    | Case _ alts =>
      simp only [knownValue, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ValueValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨entries, rfl⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨entries, rfl⟩⟩
    | _ => simp [knownValue] at h

theorem knownNatLt_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) (bound : Nat) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownNatLt bound n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → NatLtValue bound v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownNatLt] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownNatLt] at h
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
      cases c with
      | Integer val =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownNatLt] at h
          rcases h with ⟨h1, h2⟩
          refine ⟨_, rfl, h1, ?_⟩
          cases val with
          | ofNat m => exact Int.ofNat_lt.mp h2
          | negSucc m => cases h1
        | _ => simp [knownNatLt] at h
      | _ => simp [knownNatLt] at h
    | Case _ alts =>
      simp only [knownNatLt, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (NatLtValue bound) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨k, rfl, hk1, hk2⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨k, rfl, hk1, hk2⟩⟩
    | _ => simp [knownNatLt] at h

theorem knownZeroInt_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownZeroInt n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → ZeroIntValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownZeroInt] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownZeroInt] at h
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
      cases c with
      | Integer val =>
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp [knownZeroInt] at h
          rw [h]; rfl
        | _ => simp [knownZeroInt] at h
      | _ => simp [knownZeroInt] at h
    | Case _ alts =>
      simp only [knownZeroInt, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ZeroIntValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hz := ih Γ a (hall a ha) hfacts hd hlowa hw
      rw [ZeroIntValue] at hz; subst hz
      exact ⟨.Integer 0, rfl, rfl⟩
    | _ => simp [knownZeroInt] at h

/-! ## `resolveHead` multi-argument state extraction -/

theorem resolveHead_unary_state
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v)
    {n : Nat} {Γ : List (VarId × Expr)} {f : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (b, .one .argV))
    (hva : valueArity (expectedArgs b) = 1)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hlow : lowerTotalExpr env f = some tf) (hf : Halts ρ tf wf) :
    wf = .VBuiltin b [] (.one .argV) := by
  obtain ⟨args, rfl, hlen⟩ := resolveHead_protocol hP n Γ f hbp hfacts hd hlow hf
  rw [hva] at hlen
  have hnil : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ => rw [show valueArity (.one .argV) = 1 from rfl] at hlen; simp at hlen
  subst hnil; rfl

theorem resolveHead_binary_state
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f g a₀ : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App g a₀)
    (hbp : builtinProtocolAfterSuccess (.App g a₀) = some (b, .one .argV))
    (hva : valueArity (expectedArgs b) = 2)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (hlow : lowerTotalExpr env f = some tf) (hf : Halts ρ tf wf) :
    ∃ k ta₀ wa₀, k ≤ env.length ∧
      lowerTotalExpr (env.drop k) a₀ = some ta₀ ∧
      Halts (dropEnv k ρ) ta₀ wa₀ ∧
      freshIn (env.drop k) a₀ = true ∧
      FactsHold P Γ (env.drop k) (dropEnv k ρ) ∧ EnvDistinct (env.drop k) ∧
      wf = .VBuiltin b [wa₀] (.one .argV) := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  obtain ⟨k, m, e₁, t₁, ta₀, wf₁, wa₀, hk, _, hres₁, ht₁, hta₀, hwf₁, hwa₀, happ, _, hfa₀, hfacts', hd'⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh hlow hf
  obtain ⟨rem', hbp', hhead', htail'⟩ := protocol_app hbp
  have hrem' : rem' = .more .argV (.one .argV) := by
    cases rem' with
    | one _ => cases htail'
    | more k r => cases hhead'; cases htail'; rfl
  subst hrem'
  have hb₁ := resolveHead_protocol hProd m Γ e₁ (hres₁ ▸ hbp') hfacts' hd' ht₁ hwf₁
  obtain ⟨args, rfl, hlen⟩ := hb₁
  rw [hva] at hlen
  have hnil : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ => rw [show valueArity (.more .argV (.one .argV)) = 2 from rfl] at hlen; simp at hlen
  subst hnil
  have hwf_eq := apply_partial (rest := .one .argV) rfl happ
  exact ⟨k, ta₀, wa₀, hk, hta₀, hwa₀, hfa₀, hfacts', hd', hwf_eq⟩

theorem resolveHead_ternary_state
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f g a₀ a₁ : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App (.App g a₀) a₁)
    (hbp : builtinProtocolAfterSuccess (.App (.App g a₀) a₁) = some (b, .one .argV))
    (hva : valueArity (expectedArgs b) = 3)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (hlow : lowerTotalExpr env f = some tf) (hf : Halts ρ tf wf) :
    ∃ k₁ ta₀ wa₀ k₂ ta₁ wa₁,
      k₁ ≤ env.length ∧
      lowerTotalExpr (env.drop k₁) a₀ = some ta₀ ∧
      Halts (dropEnv k₁ ρ) ta₀ wa₀ ∧
      freshIn (env.drop k₁) a₀ = true ∧
      FactsHold P Γ (env.drop k₁) (dropEnv k₁ ρ) ∧ EnvDistinct (env.drop k₁) ∧
      k₂ ≤ env.length ∧
      lowerTotalExpr (env.drop k₂) a₁ = some ta₁ ∧
      Halts (dropEnv k₂ ρ) ta₁ wa₁ ∧
      freshIn (env.drop k₂) a₁ = true ∧
      FactsHold P Γ (env.drop k₂) (dropEnv k₂ ρ) ∧ EnvDistinct (env.drop k₂) ∧
      wf = .VBuiltin b [wa₁, wa₀] (.one .argV) := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  obtain ⟨k₂, m₂, e₂, t₂, ta₁, wf₂, wa₁, hk₂, _, hres₂, ht₂, hta₁, hwf₂, hwa₁, happ₂, hfe₂, hfa₁, hfacts₂, hd₂⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh hlow hf
  obtain ⟨k₁, m₁, e₁, t₁, ta₀, wf₁, wa₀, hk₁, _, hres₁, ht₁, hta₀, hwf₁, hwa₀, happ₁, _, hfa₀, hfacts₁, hd₁⟩ :=
    resolveHead_app_unfold hP m₂ Γ e₂ hres₂ hfacts₂ hd₂ hfe₂ ht₂ hwf₂
  obtain ⟨rem₂, hbp₂, hhead₂, htail₂⟩ := protocol_app hbp
  have hrem₂ : rem₂ = .more .argV (.one .argV) := by
    cases rem₂ with
    | one _ => cases htail₂
    | more k r => cases hhead₂; cases htail₂; rfl
  subst hrem₂
  obtain ⟨rem₁, hbp₁, hhead₁, htail₁⟩ := protocol_app hbp₂
  have hrem₁ : rem₁ = .more .argV (.more .argV (.one .argV)) := by
    cases rem₁ with
    | one _ => cases htail₁
    | more k r => cases hhead₁; cases htail₁; rfl
  subst hrem₁
  have hb₁ := resolveHead_protocol hProd m₁ Γ e₁ (hres₁ ▸ hbp₁) hfacts₁ hd₁ ht₁ hwf₁
  obtain ⟨args, rfl, hlen⟩ := hb₁
  rw [hva] at hlen
  have hnil : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ =>
      rw [show valueArity (.more .argV (.more .argV (.one .argV))) = 3 from rfl] at hlen
      simp at hlen
  subst hnil
  have hwf₂_eq := apply_partial (rest := .more .argV (.one .argV)) rfl happ₁
  subst hwf₂_eq
  have hwf_eq := apply_partial (rest := .one .argV) rfl happ₂
  rw [List.drop_drop] at hta₀ hfa₀ hfacts₁ hd₁
  rw [dropEnv_add] at hwa₀ hfacts₁
  rw [List.length_drop] at hk₁
  refine ⟨k₂ + k₁, ta₀, wa₀, k₂, ta₁, wa₁, by omega, hta₀, hwa₀, hfa₀, hfacts₁, hd₁,
    hk₂, hta₁, hwa₁, hfa₁, hfacts₂, hd₂, hwf_eq⟩

theorem resolveHead_chooseData_state
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f g d a1 a2 a3 a4 : Expr}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App (.App (.App (.App (.App g d) a1) a2) a3) a4)
    (hbp : builtinProtocolAfterSuccess (.App (.App (.App (.App (.App g d) a1) a2) a3) a4) =
      some (.ChooseData, .one .argV))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (hlow : lowerTotalExpr env f = some tf) (hf : Halts ρ tf wf) :
    ∃ k td vd va1 va2 va3 va4,
      k ≤ env.length ∧
      lowerTotalExpr (env.drop k) d = some td ∧
      Halts (dropEnv k ρ) td vd ∧
      freshIn (env.drop k) d = true ∧
      FactsHold P Γ (env.drop k) (dropEnv k ρ) ∧ EnvDistinct (env.drop k) ∧
      wf = .VBuiltin .ChooseData [va4, va3, va2, va1, vd] (.one .argV) := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  obtain ⟨k5, m5, e5, t5, ta4, wf5, va4, hk5, _, hres5, ht5, _, hwf5, _, happ5, hfe5, _, hfacts5, hd5⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh hlow hf
  obtain ⟨k4, m4, e4, t4, ta3, wf4, va3, hk4, _, hres4, ht4, _, hwf4, _, happ4, hfe4, _, hfacts4, hd4⟩ :=
    resolveHead_app_unfold hP m5 Γ e5 hres5 hfacts5 hd5 hfe5 ht5 hwf5
  obtain ⟨k3, m3, e3, t3, ta2, wf3, va2, hk3, _, hres3, ht3, _, hwf3, _, happ3, hfe3, _, hfacts3, hd3⟩ :=
    resolveHead_app_unfold hP m4 Γ e4 hres4 hfacts4 hd4 hfe4 ht4 hwf4
  obtain ⟨k2, m2, e2, t2, ta1, wf2, va1, hk2, _, hres2, ht2, _, hwf2, _, happ2, hfe2, _, hfacts2, hd2⟩ :=
    resolveHead_app_unfold hP m3 Γ e3 hres3 hfacts3 hd3 hfe3 ht3 hwf3
  obtain ⟨k1, m1, e1, t1, td, wf1, vd, hk1, _, hres1, ht1, htd, hwf1, hvd, happ1, _, hfd, hfacts1, hd1⟩ :=
    resolveHead_app_unfold hP m2 Γ e2 hres2 hfacts2 hd2 hfe2 ht2 hwf2
  obtain ⟨r5, hbp5, h5, ht5'⟩ := protocol_app hbp
  have hr5 : r5 = .more .argV (.one .argV) := by cases r5 <;> cases ht5'; cases h5; rfl
  subst hr5
  obtain ⟨r4, hbp4, h4, ht4'⟩ := protocol_app hbp5
  have hr4 : r4 = .more .argV (.more .argV (.one .argV)) := by cases r4 <;> cases ht4'; cases h4; rfl
  subst hr4
  obtain ⟨r3, hbp3, h3, ht3'⟩ := protocol_app hbp4
  have hr3 : r3 = .more .argV (.more .argV (.more .argV (.one .argV))) := by
    cases r3 <;> cases ht3'; cases h3; rfl
  subst hr3
  obtain ⟨r2, hbp2, h2, ht2'⟩ := protocol_app hbp3
  have hr2 : r2 = .more .argV (.more .argV (.more .argV (.more .argV (.one .argV)))) := by
    cases r2 <;> cases ht2'; cases h2; rfl
  subst hr2
  obtain ⟨r1, hbp1, h1, ht1'⟩ := protocol_app hbp2
  have hr1 : r1 = .more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))) := by
    cases r1 <;> cases ht1'; cases h1; rfl
  subst hr1
  have hb1 := resolveHead_protocol hProd m1 Γ e1 (hres1 ▸ hbp1) hfacts1 hd1 ht1 hwf1
  obtain ⟨args, rfl, hlen⟩ := hb1
  rw [show valueArity (expectedArgs .ChooseData) = 6 from rfl] at hlen
  have hnil : args = [] := by
    cases args with
    | nil => rfl
    | cons _ _ =>
      rw [show valueArity (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV)))))) = 6 from rfl] at hlen
      simp at hlen
  subst hnil
  have hw2 := apply_partial (rest := .more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))) rfl happ1
  subst hw2
  have hw3 := apply_partial (rest := .more .argV (.more .argV (.more .argV (.one .argV)))) rfl happ2
  subst hw3
  have hw4 := apply_partial (rest := .more .argV (.more .argV (.one .argV))) rfl happ3
  subst hw4
  have hw5 := apply_partial (rest := .more .argV (.one .argV)) rfl happ4
  subst hw5
  have hwf_eq := apply_partial (rest := .one .argV) rfl happ5
  simp only [List.length_drop] at hk4 hk3 hk2 hk1
  simp only [List.drop_drop, dropEnv_add] at htd hvd hfd hfacts1 hd1
  exact ⟨k5 + k4 + k3 + k2 + k1, td, vd, va1, va2, va3, va4, by omega,
    htd, hvd, hfd, hfacts1, hd1, hwf_eq⟩

/-! ## Builtin totality lemmas -/

private theorem eval_dropList_int64 {n : Int} (hn : int64Ok n = true) (ty : BuiltinType) (l : List Const) :
    ∃ r, evalBuiltin .DropList [.VCon (.ConstList ty l), .VCon (.Integer n)] = some r := by
  rw [show [CekValue.VCon (.ConstList ty l), .VCon (.Integer n)] =
    [Const.ConstList ty l, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  by_cases hlt : n < 0
  · rw [if_pos hlt]; exact ⟨_, rfl⟩
  · have hn' : n < 9223372036854775808 := by
      simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hn; omega
    rw [if_neg hlt, if_pos hn']; exact ⟨_, rfl⟩

private theorem eval_constrData_ok {tag : Int} (htag : (!sv.ensurable || word64Ok tag) = true)
    (ds : List Moist.Plutus.Data) :
    ∃ r, evalBuiltin .ConstrData [.VCon (.dataList ds), .VCon (.Integer tag)] = some r := by
  rw [show [CekValue.VCon (.dataList ds), .VCon (.Integer tag)] =
    [Const.dataList ds, .Integer tag].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst, Const.dataList]
  rw [if_pos (by simp [htag])]
  rw [constListToData_map]
  exact ⟨_, rfl⟩

private theorem eval_replicateByte_ok {n b : Int} (hn0 : 0 ≤ n) (hn8 : n ≤ 8192) (hb : word8Ok b = true) :
    ∃ r, evalBuiltin .ReplicateByte [.VCon (.Integer b), .VCon (.Integer n)] = some r := by
  rw [show [CekValue.VCon (.Integer b), .VCon (.Integer n)] =
    [Const.Integer b, .Integer n].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hcond : (decide (n < 0) || decide (n > 8192) || !word8Ok b) = false := by
    simp [hb]; omega
  rw [if_neg (by simp [hcond])]; exact ⟨_, rfl⟩

private theorem eval_divMod_ok {b : BuiltinFun}
    (hb : b = .DivideInteger ∨ b = .QuotientInteger ∨ b = .RemainderInteger ∨ b = .ModInteger)
    {x y : Int} (hx : cIntegerOk sv x = true) (hy : cIntegerOk sv y = true) (hnz : y ≠ 0) :
    ∃ r, evalBuiltin b [.VCon (.Integer y), .VCon (.Integer x)] = some r := by
  have hcond : (cIntegerOk sv x && cIntegerOk sv y && (y != 0)) = true := by
    simp [hx, hy, hnz]
  rcases hb with rfl | rfl | rfl | rfl <;>
    · rw [show [CekValue.VCon (.Integer y), .VCon (.Integer x)] =
        [Const.Integer y, .Integer x].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]
      rw [if_pos hcond]
      exact ⟨_, rfl⟩

private theorem eval_intArithCmp_ok {b : BuiltinFun}
    (hb : b = .LessThanInteger ∨ b = .LessThanEqualsInteger ∨ b = .AddInteger ∨
      b = .SubtractInteger ∨ b = .MultiplyInteger)
    {x y : Int} (hx : cIntegerOk sv x = true) (hy : cIntegerOk sv y = true) :
    ∃ r, evalBuiltin b [.VCon (.Integer y), .VCon (.Integer x)] = some r := by
  have hcond : (cIntegerOk sv x && cIntegerOk sv y) = true := by simp [hx, hy]
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    · rw [show [CekValue.VCon (.Integer y), .VCon (.Integer x)] =
        [Const.Integer y, .Integer x].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]
      rw [if_pos hcond]
      exact ⟨_, rfl⟩

private theorem eval_bsCmpAppend_ok {b : BuiltinFun}
    (hb : b = .EqualsByteString ∨ b = .LessThanByteString ∨
      b = .LessThanEqualsByteString ∨ b = .AppendByteString)
    {bs1 bs2 : ByteArray} (h1 : cByteStringOk sv bs1 = true) (h2 : cByteStringOk sv bs2 = true) :
    ∃ r, evalBuiltin b [.VCon (.ByteString bs2), .VCon (.ByteString bs1)] = some r := by
  have hcond : (cByteStringOk sv bs1 && cByteStringOk sv bs2) = true := by simp [h1, h2]
  rcases hb with rfl | rfl | rfl | rfl <;>
    · rw [show [CekValue.VCon (.ByteString bs2), .VCon (.ByteString bs1)] =
        [Const.ByteString bs2, .ByteString bs1].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]
      rw [if_pos hcond]
      exact ⟨_, rfl⟩

private theorem eval_bitwiseBS_ok {b : BuiltinFun}
    (hb : b = .AndByteString ∨ b = .OrByteString ∨ b = .XorByteString)
    (pad : Bool) {bs1 bs2 : ByteArray}
    (h1 : cByteStringOk sv bs1 = true) (h2 : cByteStringOk sv bs2 = true) :
    ∃ r, evalBuiltin b [.VCon (.ByteString bs2), .VCon (.ByteString bs1), .VCon (.Bool pad)] = some r := by
  have hcond : (cByteStringOk sv bs1 && cByteStringOk sv bs2) = true := by simp [h1, h2]
  rcases hb with rfl | rfl | rfl <;>
    · rw [show [CekValue.VCon (.ByteString bs2), .VCon (.ByteString bs1), .VCon (.Bool pad)] =
        [Const.ByteString bs2, .ByteString bs1, .Bool pad].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]
      rw [if_pos hcond]
      exact ⟨_, rfl⟩

private theorem eval_bsUnary_ok {b : BuiltinFun}
    (hb : b = .ComplementByteString ∨ b = .CountSetBits ∨ b = .FindFirstSetBit)
    {bs : ByteArray} (hok : cByteStringOk sv bs = true) :
    ∃ r, evalBuiltin b [.VCon (.ByteString bs)] = some r := by
  rcases hb with rfl | rfl | rfl <;>
    · rw [show [CekValue.VCon (.ByteString bs)] =
        [Const.ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
      dsimp [evalBuiltinConst]
      rw [if_pos hok]
      exact ⟨_, rfl⟩

private theorem richTotalBuiltinArgs_halts
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {fuel : Nat} {Γ : List (VarId × Expr)} {builtin : BuiltinFun} {f head argument : Expr}
    {env : List VarId} {ρ : CekEnv} {tf ta : Term} {wf wa : CekValue}
    (hres : resolveHead fuel Γ f = head)
    (hbp : builtinProtocolAfterSuccess head = some (builtin, .one .argV))
    (hargs : richTotalBuiltinArgs fuel Γ builtin head argument = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hff : freshIn env f = true) (hfa : freshIn env argument = true)
    (htf : lowerTotalExpr env f = some tf) (hta : lowerTotalExpr env argument = some ta)
    (hwf : Halts ρ tf wf) (hwa : Halts ρ ta wa) :
    ∃ v, Halts ρ (.Apply tf ta) v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  cases builtin with
  | IData =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨i, rfl⟩ := knownInteger_sound hProd fuel Γ argument hargs hfacts hd hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | BData =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨bs, rfl⟩ := knownByteString_sound hProd fuel Γ argument hargs hfacts hd hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | ListData =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨ds, rfl⟩ := Moist.Verified.ShapeFacts.ByteListAlgebra.knownDataList_sound
      hP fuel Γ argument hargs hfacts hd hfa hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl (evalBuiltin_listData_dataList ds))⟩
  | MapData =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨ps, rfl⟩ := Moist.Verified.ShapeFacts.ByteListAlgebra.knownPairDataList_sound
      hP fuel Γ argument hargs hfacts hd hfa hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl (evalBuiltin_mapData_pairDataList ps))⟩
  | MkNilData | MkNilPairData =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    have hu := knownUnit_sound hProd fuel Γ argument hargs hfacts hd hta hwa
    rw [UnitValue] at hu; subst hu
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | LengthOfByteString =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨bs, rfl⟩ := knownByteString_sound hProd fuel Γ argument hargs hfacts hd hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | NullList | ListToArray =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    have hl := Moist.Verified.ShapeFacts.ByteListAlgebra.knownList_sound
      hP fuel Γ argument hargs hfacts hd hfa hta hwa
    cases wa with
    | VCon c =>
      cases c with
      | ConstList ty l => exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
      | _ => contradiction
    | _ => contradiction
  | EncodeUtf8 =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨s, rfl⟩ := knownString_sound hProd fuel Γ argument hargs hfacts hd hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | ComplementByteString | CountSetBits | FindFirstSetBit =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound hProd fuel Γ argument hargs hfacts hd hta hwa
    first
    | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
        (eval_bsUnary_ok (b := .ComplementByteString) (Or.inl rfl) hok).choose_spec)⟩
    | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
        (eval_bsUnary_ok (b := .CountSetBits) (Or.inr (Or.inl rfl)) hok).choose_spec)⟩
    | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
        (eval_bsUnary_ok (b := .FindFirstSetBit) (Or.inr (Or.inr rfl)) hok).choose_spec)⟩
  | SerializeData =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨d, rfl⟩ := knownData_sound hP fuel Γ argument hargs hfacts hd hfa hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | LengthOfArray =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    obtain ⟨ty, items, rfl⟩ := knownArray_sound hProd fuel Γ argument hargs hfacts hd hta hwa
    exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | FstPair | SndPair =>
    have hwf_eq := resolveHead_unary_state hProd (hres ▸ hbp) rfl hfacts hd htf hwf
    subst hwf_eq
    dsimp [richTotalBuiltinArgs] at hargs
    simp only [Bool.or_eq_true] at hargs
    rcases hargs with hpair | hdpair
    · obtain ⟨d1, d2, rfl⟩ := constructorPair_sound hProd fuel Γ argument hpair hfacts hd hta hwa
      exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
    · obtain ⟨d1, d2, rfl⟩ := knownDataPair_sound hP fuel Γ argument hdpair hfacts hd hfa hta hwa
      exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
  | ConstrData =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨tag, rfl, htag⟩ := knownWord64_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨ds, rfl⟩ := Moist.Verified.ShapeFacts.ByteListAlgebra.knownDataList_sound
        hP fuel Γ argument hargs.2 hfacts hd hfa hta hwa
      obtain ⟨r, hr⟩ := eval_constrData_ok htag ds
      exact ⟨r, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl hr)⟩
    | _ => rw [hhead] at hargs; cases hargs
  | MkPairData =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, hfa0, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨d1, rfl⟩ := knownData_sound hP fuel Γ a0 hargs.1 hfacts' hd' hfa0 hta0 hwa0
      obtain ⟨d2, rfl⟩ := knownData_sound hP fuel Γ argument hargs.2 hfacts hd hfa hta hwa
      exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
    | _ => rw [hhead] at hargs; cases hargs
  | MkCons =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, hfa0, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs, mkConsCompatible] at hargs
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hargs
      rcases hargs with ⟨hd1, hdl⟩ | ⟨hdp, hpdl⟩
      · obtain ⟨d, rfl⟩ := knownData_sound hP 64 Γ a0 hd1 hfacts' hd' hfa0 hta0 hwa0
        obtain ⟨ds, rfl⟩ := Moist.Verified.ShapeFacts.ByteListAlgebra.knownDataList_sound
          hP 64 Γ argument hdl hfacts hd hfa hta hwa
        exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (ByteListAlgebra.eval_mkCons_data d ds))⟩
      · obtain ⟨d1, d2, rfl⟩ := knownDataPair_sound hP 64 Γ a0 hdp hfacts' hd' hfa0 hta0 hwa0
        obtain ⟨ps, rfl⟩ := Moist.Verified.ShapeFacts.ByteListAlgebra.knownPairDataList_sound
          hP 64 Γ argument hpdl hfacts hd hfa hta hwa
        exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (ByteListAlgebra.eval_mkCons_pairData d1 d2 ps))⟩
    | _ => rw [hhead] at hargs; cases hargs
  | DropList =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨n, rfl, hn⟩ := knownInt64_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      have hl := Moist.Verified.ShapeFacts.ByteListAlgebra.knownList_sound
        hP fuel Γ argument hargs.2 hfacts hd hfa hta hwa
      cases wa with
      | VCon c =>
        cases c with
        | ConstList ty l =>
          obtain ⟨r, hr⟩ := eval_dropList_int64 hn ty l
          exact ⟨r, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl hr)⟩
        | _ => contradiction
      | _ => contradiction
    | _ => rw [hhead] at hargs; cases hargs
  | EqualsString | AppendString =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨s1, rfl⟩ := knownString_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨s2, rfl⟩ := knownString_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
    | _ => rw [hhead] at hargs; dsimp [richTotalBuiltinArgs] at hargs; cases hargs
  | EqualsByteString | LessThanByteString | LessThanEqualsByteString | AppendByteString =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨bs1, rfl, h1⟩ := boundedByteString_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨bs2, rfl, h2⟩ := boundedByteString_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      first
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_bsCmpAppend_ok (b := .EqualsByteString) (Or.inl rfl) h1 h2).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_bsCmpAppend_ok (b := .LessThanByteString) (Or.inr (Or.inl rfl)) h1 h2).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_bsCmpAppend_ok (b := .LessThanEqualsByteString) (Or.inr (Or.inr (Or.inl rfl))) h1 h2).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_bsCmpAppend_ok (b := .AppendByteString) (Or.inr (Or.inr (Or.inr rfl))) h1 h2).choose_spec)⟩
    | _ => rw [hhead] at hargs; dsimp [richTotalBuiltinArgs] at hargs; cases hargs
  | ByteStringToInteger =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, hfa0, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨endian, rfl⟩ := knownBoolean_sound hP fuel Γ a0 hargs.1 hfacts' hd' hfa0 hta0 hwa0
      obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      cases endian
      · exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl (by
          rw [show [CekValue.VCon (.ByteString bs), .VCon (.Bool false)] =
            [Const.ByteString bs, .Bool false].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
          dsimp [evalBuiltinConst]; rw [if_pos hok]; rfl))⟩
      · exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl (by
          rw [show [CekValue.VCon (.ByteString bs), .VCon (.Bool true)] =
            [Const.ByteString bs, .Bool true].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
          dsimp [evalBuiltinConst]; rw [if_pos hok]; rfl))⟩
    | _ => rw [hhead] at hargs; cases hargs
  | ShiftByteString | RotateByteString =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨bs, rfl⟩ := knownByteString_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨n, rfl, hn⟩ := knownInt64_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      first
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl (by
          rw [show [CekValue.VCon (.Integer n), .VCon (.ByteString bs)] =
            [Const.Integer n, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
          dsimp [evalBuiltinConst]; rw [if_pos (by simp [hn])]; rfl))⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl (by
          rw [show [CekValue.VCon (.Integer n), .VCon (.ByteString bs)] =
            [Const.Integer n, .ByteString bs].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
          dsimp [evalBuiltinConst]; rw [if_pos (by simp [hn])]; rfl))⟩
    | _ => rw [hhead] at hargs; dsimp [richTotalBuiltinArgs] at hargs; cases hargs
  | ReplicateByte =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨cnt, rfl, hc1, hc2⟩ := knownReplicateCount_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨b8, rfl, hb8⟩ := knownWord8_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      obtain ⟨r, hr⟩ := eval_replicateByte_ok hc1 hc2 hb8
      exact ⟨r, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl hr)⟩
    | _ => rw [hhead] at hargs; cases hargs
  | EqualsData =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, hfa0, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨d1, rfl⟩ := knownData_sound hP fuel Γ a0 hargs.1 hfacts' hd' hfa0 hta0 hwa0
      obtain ⟨d2, rfl⟩ := knownData_sound hP fuel Γ argument hargs.2 hfacts hd hfa hta hwa
      exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
    | _ => rw [hhead] at hargs; cases hargs
  | EqualsInteger =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨i1, rfl⟩ := knownInteger_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨i2, rfl⟩ := knownInteger_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
    | _ => rw [hhead] at hargs; cases hargs
  | LessThanInteger | LessThanEqualsInteger | AddInteger | SubtractInteger | MultiplyInteger =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨i1, rfl, hi1, _⟩ := boundedIntVal_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨i2, rfl, hi2, _⟩ := boundedIntVal_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      first
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_intArithCmp_ok (b := .LessThanInteger) (Or.inl rfl) hi1 hi2).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_intArithCmp_ok (b := .LessThanEqualsInteger) (Or.inr (Or.inl rfl)) hi1 hi2).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_intArithCmp_ok (b := .AddInteger) (Or.inr (Or.inr (Or.inl rfl))) hi1 hi2).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_intArithCmp_ok (b := .SubtractInteger) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hi1 hi2).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_intArithCmp_ok (b := .MultiplyInteger) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hi1 hi2).choose_spec)⟩
    | _ => rw [hhead] at hargs; dsimp [richTotalBuiltinArgs] at hargs; cases hargs
  | DivideInteger | QuotientInteger | RemainderInteger | ModInteger =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨i1, rfl, hi1, _⟩ := boundedIntVal_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      obtain ⟨i2, rfl, hnz, hi2⟩ := knownNonZeroBoundedInt_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      first
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_divMod_ok (b := .DivideInteger) (Or.inl rfl) hi1 hi2 hnz).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_divMod_ok (b := .QuotientInteger) (Or.inr (Or.inl rfl)) hi1 hi2 hnz).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_divMod_ok (b := .RemainderInteger) (Or.inr (Or.inr (Or.inl rfl))) hi1 hi2 hnz).choose_spec)⟩
      | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
          (eval_divMod_ok (b := .ModInteger) (Or.inr (Or.inr (Or.inr rfl))) hi1 hi2 hnz).choose_spec)⟩
    | _ => rw [hhead] at hargs; dsimp [richTotalBuiltinArgs] at hargs; cases hargs
  | ChooseUnit =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp [richTotalBuiltinArgs] at hargs
      have hu := knownUnit_sound hProd fuel Γ a0 hargs hfacts' hd' hta0 hwa0
      rw [UnitValue] at hu; subst hu
      exact ⟨wa, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
    | _ => rw [hhead] at hargs; cases hargs
  | ScaleValue =>
    cases hhead : head with
    | App g a0 =>
      rw [hhead] at hargs hres hbp
      obtain ⟨_, ta0, wa0, _, hta0, hwa0, _, hfacts', hd', hwf_eq⟩ :=
        resolveHead_binary_state hP hres hbp rfl hfacts hd hff htf hwf
      subst hwf_eq
      dsimp only [richTotalBuiltinArgs] at hargs
      simp only [Bool.and_eq_true] at hargs
      have hz := knownZeroInt_sound hProd fuel Γ a0 hargs.1 hfacts' hd' hta0 hwa0
      rw [ZeroIntValue] at hz; subst hz
      obtain ⟨entries, rfl⟩ := knownValue_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
      have hev : ∃ r, evalBuiltin .ScaleValue [.VCon (.Value entries), .VCon (.Integer 0)] = some r := by
        rw [show [CekValue.VCon (.Value entries), .VCon (.Integer 0)] =
          [Const.Value entries, .Integer 0].map CekValue.VCon from rfl, evalBuiltin_consts _ _ rfl]
        exact ⟨_, rfl⟩
      exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl hev.choose_spec)⟩
    | _ => rw [hhead] at hargs; cases hargs
  | SliceByteString =>
    cases hhead : head with
    | App g a1 =>
      cases hg : g with
      | App g0 a0 =>
        rw [hhead, hg] at hargs hres hbp
        obtain ⟨_, ta0, wa0, _, ta1, wa1, _, hta0, hwa0, _, hfacts1, hd1,
                _, hta1, hwa1, _, hfacts2, hd2, hwf_eq⟩ :=
          resolveHead_ternary_state hP hres hbp rfl hfacts hd hff htf hwf
        subst hwf_eq
        dsimp only [richTotalBuiltinArgs] at hargs
        simp only [Bool.and_eq_true] at hargs
        obtain ⟨s0, rfl, hs0⟩ := knownInt64_sound hProd fuel Γ a0 hargs.1.1 hfacts1 hd1 hta0 hwa0
        obtain ⟨l0, rfl, hl0⟩ := knownInt64_sound hProd fuel Γ a1 hargs.1.2 hfacts2 hd2 hta1 hwa1
        obtain ⟨bs, rfl, hok⟩ := boundedByteString_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
        have hev : ∃ r, evalBuiltin .SliceByteString
            [.VCon (.ByteString bs), .VCon (.Integer l0), .VCon (.Integer s0)] = some r := by
          rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer l0), .VCon (.Integer s0)] =
            [Const.ByteString bs, .Integer l0, .Integer s0].map CekValue.VCon from rfl,
            evalBuiltin_consts _ _ rfl]
          dsimp [evalBuiltinConst]; rw [if_pos (by simp [hs0, hl0, hok])]; exact ⟨_, rfl⟩
        exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl hev.choose_spec)⟩
      | _ => rw [hhead, hg] at hargs; cases hargs
    | _ => rw [hhead] at hargs; cases hargs
  | AndByteString | OrByteString | XorByteString =>
    cases hhead : head with
    | App g a1 =>
      cases hg : g with
      | App g0 a0 =>
        rw [hhead, hg] at hargs hres hbp
        obtain ⟨_, ta0, wa0, _, ta1, wa1, _, hta0, hwa0, hfa0, hfacts1, hd1,
                _, hta1, hwa1, _, hfacts2, hd2, hwf_eq⟩ :=
          resolveHead_ternary_state hP hres hbp rfl hfacts hd hff htf hwf
        subst hwf_eq
        dsimp only [richTotalBuiltinArgs] at hargs
        simp only [Bool.and_eq_true] at hargs
        obtain ⟨pad, rfl⟩ := knownBoolean_sound hP fuel Γ a0 hargs.1.1 hfacts1 hd1 hfa0 hta0 hwa0
        obtain ⟨bs1, rfl, h1⟩ := boundedByteString_sound hProd fuel Γ a1 hargs.1.2 hfacts2 hd2 hta1 hwa1
        obtain ⟨bs2, rfl, h2⟩ := boundedByteString_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
        first
        | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
            (eval_bitwiseBS_ok (b := .AndByteString) (Or.inl rfl) pad h1 h2).choose_spec)⟩
        | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
            (eval_bitwiseBS_ok (b := .OrByteString) (Or.inr (Or.inl rfl)) pad h1 h2).choose_spec)⟩
        | exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl
            (eval_bitwiseBS_ok (b := .XorByteString) (Or.inr (Or.inr rfl)) pad h1 h2).choose_spec)⟩
      | _ => rw [hhead, hg] at hargs; dsimp [richTotalBuiltinArgs] at hargs; cases hargs
    | _ => rw [hhead] at hargs; dsimp [richTotalBuiltinArgs] at hargs; cases hargs
  | LookupCoin =>
    cases hhead : head with
    | App g a1 =>
      cases hg : g with
      | App g0 a0 =>
        rw [hhead, hg] at hargs hres hbp
        obtain ⟨_, ta0, wa0, _, ta1, wa1, _, hta0, hwa0, _, hfacts1, hd1,
                _, hta1, hwa1, _, hfacts2, hd2, hwf_eq⟩ :=
          resolveHead_ternary_state hP hres hbp rfl hfacts hd hff htf hwf
        subst hwf_eq
        dsimp only [richTotalBuiltinArgs] at hargs
        simp only [Bool.and_eq_true] at hargs
        obtain ⟨bs1, rfl⟩ := knownByteString_sound hProd fuel Γ a0 hargs.1.1 hfacts1 hd1 hta0 hwa0
        obtain ⟨bs2, rfl⟩ := knownByteString_sound hProd fuel Γ a1 hargs.1.2 hfacts2 hd2 hta1 hwa1
        obtain ⟨entries, rfl⟩ := knownValue_sound hProd fuel Γ argument hargs.2 hfacts hd hta hwa
        exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
      | _ => rw [hhead, hg] at hargs; cases hargs
    | _ => rw [hhead] at hargs; cases hargs
  | IfThenElse =>
    cases hhead : head with
    | App g a1 =>
      cases hg : g with
      | App g0 a0 =>
        rw [hhead, hg] at hargs hres hbp
        obtain ⟨_, ta0, wa0, _, ta1, wa1, _, hta0, hwa0, hfa0, hfacts1, hd1,
                _, hta1, hwa1, _, _, _, hwf_eq⟩ :=
          resolveHead_ternary_state hP hres hbp rfl hfacts hd hff htf hwf
        subst hwf_eq
        dsimp [richTotalBuiltinArgs] at hargs
        obtain ⟨c, rfl⟩ := knownBoolean_sound hP fuel Γ a0 hargs hfacts1 hd1 hfa0 hta0 hwa0
        refine ⟨if c then wa1 else wa, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl ?_)⟩
        cases c <;> rfl
      | _ => rw [hhead, hg] at hargs; cases hargs
    | _ => rw [hhead] at hargs; cases hargs
  | ChooseList =>
    cases hhead : head with
    | App g a1 =>
      cases hg : g with
      | App g0 a0 =>
        rw [hhead, hg] at hargs hres hbp
        obtain ⟨_, ta0, wa0, _, ta1, wa1, _, hta0, hwa0, hfa0, hfacts1, hd1,
                _, hta1, hwa1, _, _, _, hwf_eq⟩ :=
          resolveHead_ternary_state hP hres hbp rfl hfacts hd hff htf hwf
        subst hwf_eq
        dsimp [richTotalBuiltinArgs] at hargs
        have hl := Moist.Verified.ShapeFacts.ByteListAlgebra.knownList_sound
          hP fuel Γ a0 hargs hfacts1 hd1 hfa0 hta0 hwa0
        cases wa0 with
        | VCon c =>
          cases c with
          | ConstList ty l =>
            refine ⟨if l.isEmpty then wa1 else wa, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl ?_)⟩
            cases l <;> rfl
          | _ => contradiction
        | _ => contradiction
      | _ => rw [hhead, hg] at hargs; cases hargs
    | _ => rw [hhead] at hargs; cases hargs
  | ChooseData =>
    cases hhead : head with
    | App g4 a4 =>
      cases hg4 : g4 with
      | App g3 a3 =>
        cases hg3 : g3 with
        | App g2 a2 =>
          cases hg2 : g2 with
          | App g1 a1 =>
            cases hg1 : g1 with
            | App g0 d =>
              rw [hhead, hg4, hg3, hg2, hg1] at hargs hres hbp
              obtain ⟨_, td, vd, va1, va2, va3, va4, _, htd, hvd, hfd, hfacts', hd', hwf_eq⟩ :=
                resolveHead_chooseData_state hP hres hbp hfacts hd hff htf hwf
              subst hwf_eq
              dsimp [richTotalBuiltinArgs] at hargs
              obtain ⟨datum, rfl⟩ := knownData_sound hP fuel Γ d hargs hfacts' hd' hfd htd hvd
              cases datum <;>
                exact ⟨_, halts_apply_intro hwf hwa (builtin_final_reaches rfl rfl rfl)⟩
            | _ => rw [hhead, hg4, hg3, hg2, hg1] at hargs; cases hargs
          | _ => rw [hhead, hg4, hg3, hg2] at hargs; cases hargs
        | _ => rw [hhead, hg4, hg3] at hargs; cases hargs
      | _ => rw [hhead, hg4] at hargs; cases hargs
    | _ => rw [hhead] at hargs; cases hargs
  | _ => dsimp [richTotalBuiltinArgs] at hargs; cases hargs

/-! ## `Case`, `stripLams`, and `Constr` helpers for `richTotal_halts` -/

omit sv in
private theorem stripLams_lowerTotalExpr :
    ∀ (k : Nat) (env : List VarId) (alt : Expr) (ps : List VarId) (body : Expr) (talt : Term),
      stripLams k alt = some (ps, body) →
      lowerTotalExpr env alt = some talt →
      ∃ tbody, lowerTotalExpr (ps.reverse ++ env) body = some tbody ∧
        talt = ps.foldr (fun _ acc => .Lam 0 acc) tbody
  | 0, env, alt, ps, body, talt, hst, hlow => by
    simp only [stripLams, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨talt, hlow, rfl⟩
  | k + 1, env, alt, ps, body, talt, hst, hlow => by
    cases alt with
    | Lam x inner =>
      simp only [stripLams, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
      obtain ⟨⟨bs, b⟩, hst', hp⟩ := hst
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨tinner, htinner, rfl⟩ := lowerTotalExpr_lam_some hlow
      obtain ⟨tbody, htbody, rfl⟩ := stripLams_lowerTotalExpr k (x :: env) inner bs b tinner hst' htinner
      refine ⟨tbody, ?_, rfl⟩
      simpa [List.reverse_cons, List.append_assoc] using htbody
    | _ => simp [stripLams] at hst

omit sv in
private theorem stripLams_freshIn :
    ∀ (k : Nat) (env : List VarId) (alt : Expr) (ps : List VarId) (body : Expr),
      stripLams k alt = some (ps, body) →
      freshIn env alt = true →
      EnvDistinct env →
      EnvDistinct (ps.reverse ++ env) ∧ freshIn (ps.reverse ++ env) body = true ∧
        ∀ p ∈ ps, (envLookupT env p).isNone = true
  | 0, env, alt, ps, body, hst, hfresh, hd => by
    simp only [stripLams, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨hd, hfresh, fun _ hp => by cases hp⟩
  | k + 1, env, alt, ps, body, hst, hfresh, hd => by
    cases alt with
    | Lam x inner =>
      simp only [stripLams, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
      obtain ⟨⟨bs, b⟩, hst', hp⟩ := hst
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨hx, hinner⟩ := hfresh
      obtain ⟨hd', hbody, hmem⟩ := stripLams_freshIn k (x :: env) inner bs b hst' hinner (hd.cons hx)
      refine ⟨?_, ?_, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using hd'
      · simpa [List.reverse_cons, List.append_assoc] using hbody
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hp''
        · exact hx
        · have hxp := hmem p hp''
          rw [envLookupT_cons] at hxp
          split at hxp
          · cases hxp
          · simpa using hxp
    | _ => simp [stripLams] at hst

omit sv in
private theorem stripLams_length {k : Nat} {alt : Expr} {ps : List VarId} {body : Expr}
    (h : stripLams k alt = some (ps, body)) : ps.length = k := by
  induction k generalizing alt ps body with
  | zero =>
    simp only [stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | succ k ih =>
    cases alt with
    | Lam x inner =>
      simp only [stripLams, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨bs, b⟩, hst, hp⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp [ih hst]
    | _ => simp [stripLams] at h

omit sv in
private theorem contains_varId_congr (ps : List VarId) {x y : VarId} (h : (x == y) = true) :
    ps.contains x = ps.contains y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.contains_cons]
    have h1 := (VarId.beq_true_iff x y).mp h
    have hxp : (x == p) = (y == p) := by
      show (x.origin == p.origin && x.uid == p.uid) = (y.origin == p.origin && y.uid == p.uid)
      rw [h1.1, h1.2]
    rw [hxp, ih]

omit sv in
private theorem contains_varId_of_mem : ∀ {ps : List VarId} {p : VarId}, p ∈ ps → ps.contains p = true
  | [], _, hp => by cases hp
  | a :: as, p, hp => by
    simp only [List.contains_cons, Bool.or_eq_true]
    rcases List.mem_cons.mp hp with rfl | hp'
    · left; exact (VarId.beq_true_iff p p).mpr ⟨rfl, rfl⟩
    · right; exact contains_varId_of_mem hp'

omit sv in
private theorem find?_clearBinders_none {ps : List VarId} {Γ : List (VarId × Expr)} {p : VarId}
    (hp : p ∈ ps) : (clearBinders ps Γ).find? (fun e => e.1 == p) = none := by
  rw [clearBinders, List.find?_eq_none]
  intro entry hmem
  rw [List.mem_filter] at hmem
  simp only [Bool.not_eq_true'] at hmem
  cases heq : (entry.1 == p)
  · simp
  · have hc : ps.contains entry.1 = true := by
      rw [contains_varId_congr ps heq]
      exact contains_varId_of_mem hp
    rw [hc] at hmem; cases hmem.2

omit sv in
private theorem FactsHold.extend_many {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} :
    ∀ (ps : List VarId) (vs : List CekValue) (env : List VarId) (ρ : CekEnv),
      ps.length = vs.length →
      FactsHold P Γ env ρ →
      (∀ p ∈ ps, Γ.find? (fun e => e.1 == p) = none) →
      FactsHold P Γ (ps.reverse ++ env) (vs.foldl CekEnv.extend ρ)
  | [], [], _, _, _, hfacts, _ => hfacts
  | [], _ :: _, _, _, hlen, _, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _, _ => by cases hlen
  | p :: ps, v :: vs, env, ρ, hlen, hfacts, hnone => by
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.foldl_cons]
    have h1 := FactsHold.extend v hfacts (hnone p (.head _))
    exact FactsHold.extend_many ps vs (p :: env) (ρ.extend v) (by simpa using hlen) h1
      fun q hq => hnone q (.tail _ hq)

omit sv in
private theorem FactsHold.clearBinders {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {env : List VarId} {ρ : CekEnv}
    (hfacts : FactsHold P Γ env ρ) (ps : List VarId) :
    FactsHold P (clearBinders ps Γ) env ρ :=
  hfacts.filter (fun x => !ps.contains x) (fun x y h => by dsimp only; rw [contains_varId_congr ps h])

private theorem applyArgs_lams_reaches :
    ∀ (ps : List VarId) (vs : List CekValue) (ρ : CekEnv) (π : Stack) (tbody : Term),
      ps.length = vs.length →
      Reaches (.compute (vs.map Frame.applyArg ++ π) ρ (ps.foldr (fun _ acc => .Lam 0 acc) tbody))
        (.compute π (vs.foldl CekEnv.extend ρ) tbody)
  | [], [], ρ, π, tbody, _ => reaches_refl _
  | [], _ :: _, _, _, _, hlen => by cases hlen
  | _ :: _, [], _, _, _, hlen => by cases hlen
  | p :: ps, v :: vs, ρ, π, tbody, hlen => by
    simp only [List.map_cons, List.cons_append, List.foldr_cons, List.foldl_cons]
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    exact applyArgs_lams_reaches ps vs (ρ.extend v) π tbody (by simpa using hlen)

private theorem constrField_reaches (tag : Nat) (ρ : CekEnv) :
    ∀ (ms : List Term) (done : List CekValue) (v : CekValue),
      (∀ tf ∈ ms, ∃ w, Halts ρ tf w) →
      ∃ vs, vs.length = done.length + 1 + ms.length ∧
        Reaches (.ret [.constrField tag done ms ρ] v) (.halt (.VConstr tag vs))
  | [], done, v, _ => ⟨(v :: done).reverse, by simp, ⟨2, rfl⟩⟩
  | m :: ms, done, v, hm => by
    obtain ⟨w, hw⟩ := hm m (.head _)
    obtain ⟨vs, hlen, hrest⟩ := constrField_reaches tag ρ ms (v :: done) w
      (fun tf htf => hm tf (.tail _ htf))
    refine ⟨vs, by simp only [List.length_cons] at hlen ⊢; omega, ?_⟩
    exact reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (halts_on_stack hw _) hrest)

private theorem constr_halts_of_fields (tag : Nat) (tfields : List Term) (ρ : CekEnv)
    (hfields : ∀ tf ∈ tfields, ∃ v, Halts ρ tf v) :
    ∃ vs, vs.length = tfields.length ∧ Halts ρ (.Constr tag tfields) (.VConstr tag vs) := by
  cases tfields with
  | nil => exact ⟨[], rfl, ⟨2, rfl⟩⟩
  | cons m ms =>
    obtain ⟨v, hv⟩ := hfields m (.head _)
    obtain ⟨vs, hlen, hrest⟩ := constrField_reaches tag ρ ms [] v (fun tf htf => hfields tf (.tail _ htf))
    refine ⟨vs, ?_, ?_⟩
    · simp only [List.length_nil, List.length_cons] at hlen ⊢; omega
    · exact reaches_trans (reaches_of_steps 1 rfl) (reaches_trans (halts_on_stack hv _) hrest)

/-! ## Soundness of `richTotal` (`richTotal_halts` and `richTotal_sound`) -/

omit sv in
private theorem isPureList_mem :
    ∀ {xs : List Expr}, isPureList xs = true → ∀ x ∈ xs, isPure x = true
  | [], _, _, hx => by cases hx
  | a :: as, hp, x, hx => by
    simp only [isPureList, Bool.and_eq_true] at hp
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hp.1
    · exact isPureList_mem hp.2 x hx'

omit sv in
private theorem isPure_force_of_isForceable {e : Expr}
    (hdelay : ∀ b, e ≠ .Delay b) (hf : isForceable e = true) :
    isPure (.Force e) = true := by
  cases e with
  | Delay b => exact absurd rfl (hdelay b)
  | Builtin b =>
    simpa [isPure, isForceable] using hf
  | Force e' =>
    cases e' with
    | Builtin b =>
      simp only [isForceable] at hf
      cases hexp : expectedArgs b with
      | one _ => rw [hexp] at hf; simp at hf
      | more k rest =>
        rw [hexp] at hf
        cases k with
        | argV => simp at hf
        | argQ =>
          dsimp only [ExpectedArgs.head] at hf
          simp only [isPure, isForceable, hexp, ExpectedArgs.head, Bool.and_true]
          simp [hf]; decide
    | _ => simp [isForceable] at hf
  | _ => simp [isForceable] at hf

private theorem richTotal_isPure_halts {e : Expr} {env : List VarId} {ρ : CekEnv} {t : Term}
    (hp : isPure e = true) (hw : Semantics.WellSizedEnv env.length ρ)
    (hlow : lowerTotalExpr env e = some t) : ∃ v, Halts ρ t v :=
  Purity.isPure_halts (expandFix e) t env ρ (Purity.isPure_expandFix e hp) hlow hw

/-- Soundness of `richTotal` under `PF` (`Produces` + `freshIn`): every expression
    accepted by `richTotal` halts without error in every `SemVariant` (`.C` and `.E`). -/
theorem richTotal_halts (fuel : Nat) :
    ∀ (N : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv} {t : Term},
      exprSize e ≤ N →
      richTotal fuel Γ e = true → FactsHold PF Γ env ρ → EnvDistinct env →
      freshIn env e = true → Semantics.WellSizedEnv env.length ρ →
      lowerTotalExpr env e = some t → ∃ v, Halts ρ t v := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro Γ e env ρ t hsz hrt hfacts hd hfresh hw hlow
    have hProd : ∀ env ρ rhs v, PF env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => h.1
    cases fuel with
    | zero =>
      rw [richTotal.eq_def] at hrt
      exact richTotal_isPure_halts hrt hw hlow
    | succ fuel' =>
      let fuel := fuel' + 1
      have hfuel : fuel ≠ 0 := by omega
      change richTotal fuel Γ e = true at hrt
      rw [richTotal.eq_def] at hrt
      rw [if_neg (by simp [hfuel])] at hrt
      simp only [Bool.or_eq_true] at hrt
      rcases hrt with hp | hrt
      · exact richTotal_isPure_halts hp hw hlow
      · cases e with
        | Lam x b => exact richTotal_isPure_halts (by simp [isPure]) hw hlow
        | Delay b => exact richTotal_isPure_halts (by simp [isPure]) hw hlow
        | Var x => exact richTotal_isPure_halts (by simp [isPure]) hw hlow
        | Lit l => exact richTotal_isPure_halts (by simp [isPure]) hw hlow
        | Builtin b => exact richTotal_isPure_halts (by simp [isPure]) hw hlow
        | Error | Fix _ _ => dsimp only at hrt; cases hrt
        | Force body =>
          simp only [freshIn] at hfresh
          obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
          cases body with
          | Delay inner =>
            dsimp only at hrt
            simp only [freshIn] at hfresh
            obtain ⟨tinner, htinner, rfl⟩ := lowerTotalExpr_delay_some htb
            exact ⟨_, reaches_trans (reaches_of_steps 3 rfl)
              (ih (exprSize inner) (by simp only [exprSize] at hsz ⊢; omega)
                Γ inner (Nat.le_refl _) hrt hfacts hd hfresh hw htinner).choose_spec⟩
          | _ =>
            dsimp only at hrt
            simp only [Bool.and_eq_true] at hrt
            exact richTotal_isPure_halts
              (isPure_force_of_isForceable (fun _ h => by cases h) hrt.1) hw hlow
        | Constr tag fields =>
          dsimp only at hrt
          simp only [List.all_eq_true, List.mem_attach, Subtype.forall] at hrt
          simp only [freshIn] at hfresh
          obtain ⟨tfields, htfields, rfl⟩ := lowerTotalExpr_constr_some hlow
          have htf : ∀ tf ∈ tfields, ∃ v, Halts ρ tf v := by
            intro tf htf
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htf
            obtain ⟨f, hf, hlowf⟩ := lowerTotalExprList_getElem? htfields i hi
            have hfmem := List.mem_of_getElem? hf
            have hfsz := exprSize_lt_of_mem hfmem
            have hff := freshInList_getElem? hfresh i hf
            exact ih (exprSize f) (by simp only [exprSize] at hsz; omega)
              Γ f (Nat.le_refl _) (by simpa using hrt f hfmem) hfacts hd hff hw hlowf
          obtain ⟨vs, _, hres⟩ := constr_halts_of_fields tag tfields ρ htf
          exact ⟨.VConstr tag vs, hres⟩
        | Let bindings body =>
          dsimp only at hrt
          cases bindings with
          | nil =>
            rw [richTotalBinds.eq_def] at hrt
            dsimp only at hrt
            rw [lowerTotalExpr_let_nil] at hlow
            rw [freshIn_let_nil] at hfresh
            exact ih (exprSize body) (by simp only [exprSize, exprSizeBinds] at hsz; omega)
              Γ body (Nat.le_refl _) hrt hfacts hd hfresh hw hlow
          | cons binding rest =>
            obtain ⟨x, rhs, er⟩ := binding
            rw [richTotalBinds.eq_def] at hrt
            dsimp only at hrt
            simp only [Bool.and_eq_true] at hrt
            rw [lowerTotalExpr_let_cons] at hlow
            rw [freshIn_let_cons, freshIn_let_single] at hfresh
            simp only [Bool.and_eq_true] at hfresh
            obtain ⟨⟨hfr, hx⟩, hfrest⟩ := hfresh
            obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
            have hpos_r := exprSize_pos rhs
            have hpos_b := exprSize_pos body
            have hvr := ih (exprSize rhs)
              (by simp only [exprSize, exprSizeBinds] at hsz; omega)
              Γ rhs (Nat.le_refl _) hrt.1 hfacts hd hfr hw htr
            obtain ⟨vr, hvr⟩ := hvr
            have hrt_rest : richTotal fuel ((x, rhs) :: Γ) (.Let rest body) = true := by
              rw [richTotal.eq_def]
              rw [if_neg (by simp [hfuel])]
              dsimp only
              rw [Bool.or_eq_true]
              right
              exact hrt.2
            have hfacts' : FactsHold PF ((x, rhs) :: Γ) (x :: env) (ρ.extend vr) :=
              FactsHold.push hfacts ⟨⟨tr, htr, hvr⟩, hfr⟩
            have htb_halts := ih (exprSize (.Let rest body))
              (by simp only [exprSize, exprSizeBinds] at hsz ⊢; omega)
              ((x, rhs) :: Γ) (.Let rest body) (Nat.le_refl _) hrt_rest hfacts' (hd.cons hx)
              hfrest (wellSizedEnv_extend vr hw) htb
            obtain ⟨v, hv⟩ := htb_halts
            exact ⟨v, reaches_trans (reaches_of_steps 3 rfl)
              (reaches_trans (halts_on_stack hvr _) (reaches_trans (reaches_of_steps 1 rfl) hv))⟩
        | App function argument =>
          dsimp only at hrt
          simp only [Bool.and_eq_true] at hrt
          obtain ⟨⟨hrtf, hrta⟩, happ⟩ := hrt
          simp only [freshIn, Bool.and_eq_true] at hfresh
          obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
          obtain ⟨wf, hwf⟩ := ih (exprSize function)
            (by simp only [exprSize] at hsz; omega)
            Γ function (Nat.le_refl _) hrtf hfacts hd hfresh.1 hw htf
          obtain ⟨wa, hwa⟩ := ih (exprSize argument)
            (by simp only [exprSize] at hsz; omega)
            Γ argument (Nat.le_refl _) hrta hfacts hd hfresh.2 hw hta
          cases hbp : builtinProtocolAfterSuccess (resolveHead fuel Γ function) with
          | none => rw [hbp] at happ; cases happ
          | some pr =>
            obtain ⟨b, rem⟩ := pr
            rw [hbp] at happ
            simp only [Bool.and_eq_true] at happ
            obtain ⟨hhead, hfinal⟩ := happ
            have hhead' : rem.head = .argV := argKind_beq_argV hhead
            by_cases hfbool : rem.isFinal = true
            · rw [if_pos hfbool] at hfinal
              have hrem := rem_one_argV_of hhead' hfbool
              subst hrem
              exact richTotalBuiltinArgs_halts PF_hP rfl hbp hfinal hfacts hd
                hfresh.1 hfresh.2 htf hta hwf hwa
            · rw [if_neg hfbool] at hfinal
              have hstate := resolveHead_protocol hProd fuel Γ function hbp hfacts hd htf hwf
              obtain ⟨args, rfl, _⟩ := hstate
              cases htail : rem.tail with
              | none =>
                exfalso
                cases rem <;> simp [ExpectedArgs.tail, ExpectedArgs.isFinal] at htail hfbool
              | some rest =>
                exact ⟨_, halts_apply_intro hwf hwa (builtin_partial_reaches hhead' htail)⟩
        | Case scrut alts =>
          dsimp only at hrt
          simp only [Bool.and_eq_true] at hrt
          obtain ⟨hrts, hcase⟩ := hrt
          simp only [freshIn, Bool.and_eq_true] at hfresh
          obtain ⟨hfs, hfalts⟩ := hfresh
          obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
          obtain ⟨vs, hvs⟩ := ih (exprSize scrut)
            (by simp only [exprSize] at hsz; omega)
            Γ scrut (Nat.le_refl _) hrts hfacts hd hfs hw hts
          have hlen_eq := lowerTotalExprList_length htalts
          -- Dispatch by scrutinee classification
          split at hcase
          · -- knownBoolean
            rename_i hbool
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach,
              Subtype.forall] at hcase
            obtain ⟨hlen2, halts⟩ := hcase
            obtain ⟨c, rfl⟩ := knownBoolean_sound PF_hP fuel Γ scrut hbool hfacts hd hfs hts hvs
            have hlt : (if c then 1 else 0) < talts.length := by
              rw [hlen_eq, hlen2]; cases c <;> decide
            cases htalt : talts[if c then 1 else 0]? with
            | none => exfalso; rw [List.getElem?_eq_none_iff] at htalt; omega
            | some talt =>
              obtain ⟨alt, halt, hlow_alt⟩ := lowerTotalExprList_getElem? htalts _ htalt
              have halt_mem := List.mem_of_getElem? halt
              have halt_sz := exprSize_lt_of_mem halt_mem
              have hfa := freshInList_getElem? hfalts _ halt
              obtain ⟨v, hv⟩ := ih (exprSize alt)
                (by simp only [exprSize] at hsz; omega)
                Γ alt (Nat.le_refl _) (by simpa using halts alt halt_mem) hfacts hd hfa hw hlow_alt
              refine ⟨v, reaches_trans (reaches_of_steps 1 rfl)
                (reaches_trans (halts_on_stack hvs _) (reaches_trans (reaches_of_steps 1 ?_) hv))⟩
              have hnotgt : ¬ 2 < talts.length := by omega
              dsimp only [steps]
              cases c
              · simp only [Bool.false_eq_true, ↓reduceIte] at htalt
                simp [step, constToTagAndFields, hnotgt, htalt]
              · simp only [↓reduceIte] at htalt
                simp [step, constToTagAndFields, hnotgt, htalt]
          · split at hcase
            · -- knownUnit
              rename_i hunit
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach,
                Subtype.forall] at hcase
              obtain ⟨hlen1, halts⟩ := hcase
              have hu := knownUnit_sound hProd fuel Γ scrut hunit hfacts hd hts hvs
              rw [UnitValue] at hu; subst hu
              have hlt : 0 < talts.length := by omega
              cases htalt : talts[0]? with
              | none => exfalso; rw [List.getElem?_eq_none_iff] at htalt; omega
              | some talt =>
                obtain ⟨alt, halt, hlow_alt⟩ := lowerTotalExprList_getElem? htalts _ htalt
                have halt_mem := List.mem_of_getElem? halt
                have halt_sz := exprSize_lt_of_mem halt_mem
                have hfa := freshInList_getElem? hfalts _ halt
                obtain ⟨v, hv⟩ := ih (exprSize alt)
                  (by simp only [exprSize] at hsz; omega)
                  Γ alt (Nat.le_refl _) (by simpa using halts alt halt_mem) hfacts hd hfa hw hlow_alt
                refine ⟨v, reaches_trans (reaches_of_steps 1 rfl)
                  (reaches_trans (halts_on_stack hvs _) (reaches_trans (reaches_of_steps 1 ?_) hv))⟩
                have hnotgt : ¬ 1 < talts.length := by omega
                dsimp only [steps]; simp [step, constToTagAndFields, hnotgt, htalt]
            · split at hcase
              · -- knownList
                rename_i hlist
                cases alts with
                | nil => simp at hcase
                | cons consAlt rest1 =>
                  cases rest1 with
                  | nil => simp at hcase
                  | cons nilAlt rest2 =>
                    cases rest2 with
                    | cons _ _ => simp at hcase
                    | nil =>
                      dsimp only at hcase
                      simp only [Bool.and_eq_true] at hcase
                      obtain ⟨hcons, hnil⟩ := hcase
                      have hl := Moist.Verified.ShapeFacts.ByteListAlgebra.knownList_sound
                        PF_hP fuel Γ scrut hlist hfacts hd hfs hts hvs
                      obtain ⟨ty, l, rfl⟩ : ∃ ty l, vs = .VCon (.ConstList ty l) := by
                        cases vs with
                        | VCon c =>
                          cases c with
                          | ConstList ty l => exact ⟨ty, l, rfl⟩
                          | _ => contradiction
                        | _ => contradiction
                      rw [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_cons,
                        MIR.lowerTotalExprList_nil] at htalts
                      cases htc : lowerTotalExpr env consAlt with
                      | none => rw [htc] at htalts; simp at htalts
                      | some tCons =>
                        cases htn : lowerTotalExpr env nilAlt with
                        | none => rw [htc, htn] at htalts; simp at htalts
                        | some tNil =>
                          rw [htc, htn] at htalts; simp at htalts
                          subst htalts
                          cases l with
                          | nil =>
                            have hfn : freshIn env nilAlt = true :=
                              freshInList_getElem? hfalts 1 rfl
                            obtain ⟨v, hv⟩ := ih (exprSize nilAlt)
                              (by simp only [exprSize, exprSizeList] at hsz; omega)
                              Γ nilAlt (Nat.le_refl _) hnil hfacts hd hfn hw htn
                            refine ⟨v, reaches_trans (reaches_of_steps 1 rfl)
                              (reaches_trans (halts_on_stack hvs _)
                                (reaches_trans (reaches_of_steps 1 ?_) hv))⟩
                            rfl
                          | cons hdL tlL =>
                            cases hst : stripLams 2 consAlt with
                            | none => rw [hst] at hcons; simp at hcons
                            | some pair =>
                              obtain ⟨ps, body⟩ := pair
                              rw [hst] at hcons
                              dsimp only at hcons
                              have hps_len := stripLams_length hst
                              obtain ⟨tbody, htbody, rfl⟩ := stripLams_lowerTotalExpr 2 env consAlt ps body tCons hst htc
                              have hfc : freshIn env consAlt = true :=
                                freshInList_getElem? hfalts 0 rfl
                              obtain ⟨hd', hfbody, hnone⟩ := stripLams_freshIn 2 env consAlt ps body hst hfc hd
                              have hfacts' : FactsHold PF (clearBinders ps Γ) (ps.reverse ++ env)
                                  ([CekValue.VCon hdL, .VCon (.ConstList ty tlL)].foldl CekEnv.extend ρ) :=
                                FactsHold.extend_many ps _ env ρ (by simp [hps_len])
                                  (FactsHold.clearBinders hfacts ps) (fun p hp => find?_clearBinders_none hp)
                              have hw' : Semantics.WellSizedEnv (ps.reverse ++ env).length
                                  ([CekValue.VCon hdL, .VCon (.ConstList ty tlL)].foldl CekEnv.extend ρ) := by
                                simp only [List.length_append, List.length_reverse, hps_len]
                                simpa [Nat.add_comm] using
                                  wellSizedEnv_extend_many (vs := [CekValue.VCon hdL, .VCon (.ConstList ty tlL)]) hw
                              have hbody_sz : exprSize body < exprSize (.Case scrut [consAlt, nilAlt]) := by
                                have := exprSize_stripLams_le hst
                                simp only [exprSize, exprSizeList]; omega
                              obtain ⟨v, hv⟩ := ih (exprSize body) (by omega)
                                (clearBinders ps Γ) body (Nat.le_refl _) hcons hfacts' hd' hfbody hw' htbody
                              refine ⟨v, reaches_trans (reaches_of_steps 1 rfl)
                                (reaches_trans (halts_on_stack hvs _)
                                  (reaches_trans (reaches_of_steps 1 ?_)
                                    (reaches_trans (applyArgs_lams_reaches ps
                                      [CekValue.VCon hdL, .VCon (.ConstList ty tlL)] ρ [] tbody
                                      (by simp [hps_len])) hv)))⟩
                              rfl
              · split at hcase
                · -- constructorPair || knownDataPair
                  rename_i hpair
                  cases alts with
                  | nil => simp at hcase
                  | cons pairAlt rest1 =>
                    cases rest1 with
                    | cons _ _ => simp at hcase
                    | nil =>
                      dsimp only at hcase
                      have hdp : ∃ a b : Const, vs = .VCon (.Pair (a, b)) := by
                        rcases hpair with h1 | h2
                        · obtain ⟨i, fields, rfl⟩ := constructorPair_sound hProd fuel Γ scrut h1 hfacts hd hts hvs
                          exact ⟨.Integer i, .dataList fields, rfl⟩
                        · obtain ⟨d1, d2, rfl⟩ := knownDataPair_sound PF_hP fuel Γ scrut h2 hfacts hd hfs hts hvs
                          exact ⟨.Data d1, .Data d2, rfl⟩
                      obtain ⟨pa, pb, rfl⟩ := hdp
                      rw [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil] at htalts
                      cases htp : lowerTotalExpr env pairAlt with
                      | none => rw [htp] at htalts; simp at htalts
                      | some tPair =>
                        rw [htp] at htalts; simp at htalts; subst htalts
                        cases hst : stripLams 2 pairAlt with
                        | none => rw [hst] at hcase; simp at hcase
                        | some pair =>
                          obtain ⟨ps, body⟩ := pair
                          rw [hst] at hcase
                          dsimp only at hcase
                          have hps_len := stripLams_length hst
                          obtain ⟨tbody, htbody, rfl⟩ := stripLams_lowerTotalExpr 2 env pairAlt ps body tPair hst htp
                          have hfp : freshIn env pairAlt = true := freshInList_getElem? hfalts 0 rfl
                          obtain ⟨hd', hfbody, _⟩ := stripLams_freshIn 2 env pairAlt ps body hst hfp hd
                          have hfacts' : FactsHold PF (clearBinders ps Γ) (ps.reverse ++ env)
                              ([CekValue.VCon pa, .VCon pb].foldl CekEnv.extend ρ) :=
                            FactsHold.extend_many ps _ env ρ (by simp [hps_len])
                              (FactsHold.clearBinders hfacts ps) (fun p hp => find?_clearBinders_none hp)
                          have hw' : Semantics.WellSizedEnv (ps.reverse ++ env).length
                              ([CekValue.VCon pa, .VCon pb].foldl CekEnv.extend ρ) := by
                            simp only [List.length_append, List.length_reverse, hps_len]
                            simpa [Nat.add_comm] using
                              wellSizedEnv_extend_many (vs := [CekValue.VCon pa, .VCon pb]) hw
                          have hbody_sz : exprSize body < exprSize (.Case scrut [pairAlt]) := by
                            have := exprSize_stripLams_le hst
                            simp only [exprSize, exprSizeList]; omega
                          obtain ⟨v, hv⟩ := ih (exprSize body) (by omega)
                            (clearBinders ps Γ) body (Nat.le_refl _) hcase hfacts' hd' hfbody hw' htbody
                          refine ⟨v, reaches_trans (reaches_of_steps 1 rfl)
                            (reaches_trans (halts_on_stack hvs _)
                              (reaches_trans (reaches_of_steps 1 ?_)
                                (reaches_trans (applyArgs_lams_reaches ps
                                  [CekValue.VCon pa, .VCon pb] ρ [] tbody
                                  (by simp [hps_len])) hv)))⟩
                          rfl
                · split at hcase
                  · -- knownNatLt
                    rename_i hnat
                    simp only [List.all_eq_true, List.mem_attach, Subtype.forall] at hcase
                    obtain ⟨k, rfl, hk0, hklt⟩ := knownNatLt_sound hProd alts.length fuel Γ scrut hnat
                      hfacts hd hts hvs
                    have hlt : k.toNat < talts.length := by omega
                    cases htalt : talts[k.toNat]? with
                    | none => exfalso; rw [List.getElem?_eq_none_iff] at htalt; omega
                    | some talt =>
                      obtain ⟨alt, halt, hlow_alt⟩ := lowerTotalExprList_getElem? htalts _ htalt
                      have halt_mem := List.mem_of_getElem? halt
                      have halt_sz := exprSize_lt_of_mem halt_mem
                      have hfa := freshInList_getElem? hfalts _ halt
                      obtain ⟨v, hv⟩ := ih (exprSize alt)
                        (by simp only [exprSize] at hsz; omega)
                        Γ alt (Nat.le_refl _) (by simpa using hcase alt halt_mem) hfacts hd hfa hw hlow_alt
                      refine ⟨v, reaches_trans (reaches_of_steps 1 rfl)
                        (reaches_trans (halts_on_stack hvs _) (reaches_trans (reaches_of_steps 1 ?_) hv))⟩
                      dsimp only [steps]; simp [step, constToTagAndFields, hk0, htalt]
                  · -- scrut = .Constr tag fields
                    cases scrut with
                    | Constr ctag cfields =>
                      dsimp only at hcase
                      cases hget : alts[ctag]? with
                      | none => rw [hget] at hcase; simp at hcase
                      | some alt =>
                        rw [hget] at hcase
                        dsimp only at hcase
                        cases hst : stripLams cfields.length alt with
                        | none => rw [hst] at hcase; simp at hcase
                        | some pair =>
                          obtain ⟨ps, body⟩ := pair
                          rw [hst] at hcase
                          dsimp only at hcase
                          have hps_len := stripLams_length hst
                          obtain ⟨tfields, htfields, rfl⟩ := lowerTotalExpr_constr_some hts
                          have hlen_f := lowerTotalExprList_length htfields
                          -- Show vs = .VConstr ctag fvs with fvs.length = cfields.length
                          have hcf_halts : ∀ tf ∈ tfields, ∃ w, Halts ρ tf w := by
                            intro tf htf
                            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htf
                            obtain ⟨f, hf, hlowf⟩ := lowerTotalExprList_getElem? htfields i hi
                            have hf_mem := List.mem_of_getElem? hf
                            have hfsz := exprSize_lt_of_mem hf_mem
                            have hfs' : freshInList env cfields = true := by simpa [freshIn] using hfs
                            have hff := freshInList_getElem? hfs' i hf
                            have hrts_f : richTotal fuel Γ f = true := by
                              rw [richTotal.eq_def, if_neg (by simp [hfuel])] at hrts
                              dsimp only at hrts
                              simp only [Bool.or_eq_true] at hrts
                              rcases hrts with hp_c | hrt_c
                              · rw [isPure.eq_def] at hp_c
                                rw [richTotal.eq_def, if_neg (by simp [hfuel])]
                                simp [isPureList_mem hp_c f hf_mem]
                              · simp only [List.all_eq_true, List.mem_attach, Subtype.forall] at hrt_c
                                simpa using hrt_c f hf_mem
                            exact ih (exprSize f) (by simp only [exprSize] at hsz; omega)
                              Γ f (Nat.le_refl _) hrts_f hfacts hd hff hw hlowf
                          -- Actually, we can extract fvs directly from constr_halts_of_fields + halts_unique!
                          obtain ⟨fvs, hfvs_len, hfvs_halts⟩ := constr_halts_of_fields ctag tfields ρ hcf_halts
                          have hvs_eq := halts_unique hvs hfvs_halts
                          subst hvs_eq
                          obtain ⟨hlt_a, _⟩ := List.getElem?_eq_some_iff.mp hget
                          have hlt : ctag < talts.length := by omega
                          cases htalt : talts[ctag]? with
                          | none => exfalso; rw [List.getElem?_eq_none_iff] at htalt; omega
                          | some talt =>
                            obtain ⟨alt', halt', hlow_alt⟩ := lowerTotalExprList_getElem? htalts ctag htalt
                            rw [hget] at halt'; cases halt'
                            obtain ⟨tbody, htbody, rfl⟩ :=
                              stripLams_lowerTotalExpr cfields.length env alt ps body talt hst hlow_alt
                            have hfa := freshInList_getElem? hfalts ctag hget
                            obtain ⟨hd', hfbody, _⟩ := stripLams_freshIn cfields.length env alt ps body hst hfa hd
                            have hfacts' : FactsHold PF (clearBinders ps Γ) (ps.reverse ++ env)
                                (fvs.foldl CekEnv.extend ρ) :=
                              FactsHold.extend_many ps fvs env ρ (by omega)
                                (FactsHold.clearBinders hfacts ps) (fun p hp => find?_clearBinders_none hp)
                            have hw' : Semantics.WellSizedEnv (ps.reverse ++ env).length
                                (fvs.foldl CekEnv.extend ρ) := by
                              simp only [List.length_append, List.length_reverse]
                              rw [hps_len, ← hlen_f, ← hfvs_len]
                              simpa [Nat.add_comm] using wellSizedEnv_extend_many hw
                            have hbody_sz : exprSize body < exprSize (.Case (.Constr ctag cfields) alts) := by
                              have := exprSize_stripLams_le hst
                              have := exprSize_lt_getElem? hget
                              simp only [exprSize]; omega
                            obtain ⟨v, hv⟩ := ih (exprSize body) (by omega)
                              (clearBinders ps Γ) body (Nat.le_refl _) hcase hfacts' hd' hfbody hw' htbody
                            refine ⟨v, reaches_trans (reaches_of_steps 1 rfl)
                              (reaches_trans (halts_on_stack hvs _)
                                (reaches_trans (reaches_of_steps 1 ?_)
                                  (reaches_trans (applyArgs_lams_reaches ps fvs ρ [] tbody (by omega)) hv)))⟩
                            dsimp only [steps]; simp [step, htalt]
                    | _ => simp at hcase

/-- Parametric soundness of `richTotal` for any fact predicate `P` satisfying
    `Produces ∧ freshIn` in every `SemVariant` (`.C` and `.E`). -/
theorem richTotal_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (fuel : Nat) (Γ : List (VarId × Expr)) (e : Expr)
    {env : List VarId} {ρ : CekEnv} {t : Term}
    (hrt : richTotal fuel Γ e = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true)
    (hw : Semantics.WellSizedEnv env.length ρ)
    (hlow : lowerTotalExpr env e = some t) :
    ∃ v, Halts ρ t v :=
  richTotal_halts fuel (exprSize e) Γ e (Nat.le_refl _) hrt
    (hfacts.mono fun _ _ _ _ hp => hP _ _ _ _ hp) hd hfresh hw hlow

/-! ## Dead-`Let` and dead-beta `FactRel` rules -/

/-- Drop an unused single `Let` binding whose RHS satisfies `richTotal 64 Γ`. -/
theorem dead_let_rich_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : VarId} {rhs body : Expr} {er : Bool}
    (hrich : richTotal 64 Γ rhs = true)
    (hunused : (freeVars body).contains x = false) :
    FactRel G PF Γ (.Let [(x, rhs, er)] body) body := by
  intro env t hG hd hfresh hk hs hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, _⟩, _⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  have hprep := MIR.lowerTotalExpr_prepend_unused env x body hunused
  rw [htb] at hprep
  cases hbody_low : lowerTotalExpr env body with
  | none => rw [hbody_low] at hprep; cases hprep
  | some tbody =>
    have hbody_eq : lowerTotalExpr env body = some tbody := hbody_low
    rw [hbody_low] at hprep
    simp only [Option.map_some, Option.some.injEq] at hprep
    subst hprep
    refine ⟨tbody, rfl, ?_⟩
    have hclosed : closedAt env.length tbody = true := MIR.lowerTotalExpr_closedAt hbody_eq
    refine factRefines_dead_let 0 hclosed fun ρ hF henv _ => ?_
    exact richTotal_halts 64 (exprSize rhs) Γ rhs (Nat.le_refl _)
      hrich hF hd hfr (wellSized_of_wellFormed henv) htr

/-- Drop an unused beta redex `.App (.Lam x body) arg` whose argument satisfies `richTotal 64 Γ`. -/
theorem dead_app_lam_rich_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : VarId} {body arg : Expr}
    (hrich : richTotal 64 Γ arg = true)
    (hunused : (freeVars body).contains x = false) :
    FactRel G PF Γ (.App (.Lam x body) arg) body := by
  intro env t hG hd hfresh hk hs hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfa : freshIn env arg = true := hfresh.2
  obtain ⟨tlam, targ, htlam, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some htlam
  have hprep := MIR.lowerTotalExpr_prepend_unused env x body hunused
  rw [htb] at hprep
  cases hbody_low : lowerTotalExpr env body with
  | none => rw [hbody_low] at hprep; cases hprep
  | some tbody =>
    have hbody_eq : lowerTotalExpr env body = some tbody := hbody_low
    rw [hbody_low] at hprep
    simp only [Option.map_some, Option.some.injEq] at hprep
    subst hprep
    refine ⟨tbody, rfl, ?_⟩
    have hclosed : closedAt env.length tbody = true := MIR.lowerTotalExpr_closedAt hbody_eq
    refine factRefines_dead_let 0 hclosed fun ρ hF henv _ => ?_
    exact richTotal_halts 64 (exprSize arg) Γ arg (Nat.le_refl _)
      hrich hF hd hfa (wellSized_of_wellFormed henv) hta

omit sv in
private theorem freeVars_let_nil (body : Expr) :
    freeVars (.Let [] body) = freeVars body := by
  rw [MIR.freeVars.eq_def]
  dsimp only
  rw [MIR.freeVarsLet.eq_def]

/-! ## Freshness and `FactRel` preservation of `richTotalDCEWalk` -/

private def retainedExpr (retained : List (VarId × Expr × Bool)) (body : Expr) : Expr :=
  if retained.isEmpty then body else .Let retained body

omit sv in
private theorem lowerTotalExpr_retained (env : List VarId)
    (retained : List (VarId × Expr × Bool)) (body : Expr) :
    lowerTotalExpr env (retainedExpr retained body) =
      lowerTotalExpr env (.Let retained body) := by
  unfold retainedExpr
  cases retained with
  | nil => simp [lowerTotalExpr_let_nil]
  | cons b bs => rfl

omit sv in
private theorem lowerTotalExpr_let_cons_retained (env : List VarId)
    (b : VarId × Expr × Bool) (suffix : List (VarId × Expr × Bool)) (body : Expr) :
    lowerTotalExpr env (.Let [b] (retainedExpr suffix body)) =
      lowerTotalExpr env (.Let (b :: suffix) body) := by
  unfold retainedExpr
  cases suffix with
  | nil => rfl
  | cons b' bs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    conv => rhs; rw [lowerTotalExpr_let_cons]

omit sv in
private theorem freshIn_retained_iff (env : List VarId)
    (retained : List (VarId × Expr × Bool)) (body : Expr) :
    freshIn env (retainedExpr retained body) = freshIn env (.Let retained body) := by
  unfold retainedExpr
  cases retained with
  | nil => simp [freshIn_let_nil]
  | cons b bs => rfl

theorem richTotalDCEBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (richTotalDCEWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (richTotalDCEWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        let processed := richTotalDCEBindings Γ bindings
        let body' := richTotalDCEWalk processed.2 body
        let retained := retainRichBindings body' processed.1
        freshIn env (retainedExpr retained body') = true
  | [], _, _, Γ, env, hG, hf => by
    rw [richTotalDCEBindings]
    dsimp only [retainRichBindings]
    rw [freshIn_retained_iff, freshIn_let_nil]
    rw [freshIn_let_nil] at hf
    exact hb Γ env hG hf
  | (x, rhs, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [richTotalDCEBindings]
    dsimp only
    rw [freshIn_let_cons, freshIn_let_single] at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨hfr, hxn⟩, hfrest⟩ := hf
    have hfr' : freshIn env (richTotalDCEWalk Γ rhs) = true :=
      hr _ (.head _) Γ env hG hfr
    have hG' : ∀ y ∈ x :: env, GenSafe base y := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact .inl (hx _ (.head _))
      · exact hG y hy'
    have ih := richTotalDCEBindings_fresh base body hb rest
      (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb'))
      ((x, richTotalDCEWalk Γ rhs) :: Γ) (x :: env) hG' hfrest
    dsimp only at ih
    dsimp only [retainRichBindings]
    split
    · exact freshIn_avoids _ ih (avoids_drop_head x env _)
    · rw [freshIn_retained_iff] at ih ⊢
      rw [freshIn_let_cons, freshIn_let_single]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hfr', hxn⟩, ih⟩

theorem richTotalDCEWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base →
      freshIn env e = true →
      freshIn env (richTotalDCEWalk Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    exact richTotalDCEBindings_fresh base body
      (fun Γ' env' hG' hf' => richTotalDCEWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings
      (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' =>
        have := exprSizeBinds_mem_lt hb
        richTotalDCEWalk_fresh base b.2.1 Γ' env' hG'
          (by have := (maxUidExprBinds_mem hb).2; omega) hf')
      Γ env hG hf
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨hf.1, richTotalDCEWalk_fresh base b (envCleared x Γ) (x :: env) (fun y hy => ?_) (by omega) hf.2⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact .inl (by omega)
    · exact hG y hy'
  | .Fix f b, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨hf.1, richTotalDCEWalk_fresh base b (envCleared f Γ) (f :: env) (fun y hy => ?_) (by omega) hf.2⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact .inl (by omega)
    · exact hG y hy'
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf
    have hff := richTotalDCEWalk_fresh base f Γ env hG (by omega) hf.1
    have hfa := richTotalDCEWalk_fresh base a Γ env hG (by omega) hf.2
    cases hfn : richTotalDCEWalk Γ f with
    | Lam x body =>
      rw [hfn] at hff
      dsimp only
      split
      · simp only [freshIn, Bool.and_eq_true] at hff
        exact freshIn_avoids _ hff.2 (avoids_drop_head x env _)
      · simp only [freshIn, Bool.and_eq_true] at hff ⊢
        exact ⟨hff, hfa⟩
    | _ =>
      rw [hfn] at hff
      dsimp only
      simp only [freshIn, Bool.and_eq_true] at hff ⊢
      exact ⟨hff, hfa⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact richTotalDCEWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact richTotalDCEWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    have := exprSize_lt_of_mem hc
    exact richTotalDCEWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨richTotalDCEWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    have := exprSize_lt_of_mem hc
    exact richTotalDCEWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [richTotalDCEWalk]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [richTotalDCEWalk]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [richTotalDCEWalk]; exact hf
  | .Error, _, _, _, _, hf => by rw [richTotalDCEWalk]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (subst_vars; have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (subst_vars; have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

theorem richTotalDCEBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (richTotalDCEWalk Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (richTotalDCEWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (richTotalDCEWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (richTotalDCEWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        let processed := richTotalDCEBindings Γ bindings
        let body' := richTotalDCEWalk processed.2 body
        let retained := retainRichBindings body' processed.1
        FactRel (GenSafe base) PF Γ (.Let bindings body) (retainedExpr retained body')
  | [], _, _, _, Γ => by
    rw [richTotalDCEBindings]
    dsimp only [retainRichBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => (lowerTotalExpr_retained env [] _).trans (lowerTotalExpr_let_nil env _) |>.symm)
  | (x, rhs, er) :: rest, hx, hr, hrf, Γ => by
    rw [richTotalDCEBindings]
    dsimp only
    let rhs' := richTotalDCEWalk Γ rhs
    let resRest := richTotalDCEBindings ((x, rhs') :: Γ) rest
    let body' := richTotalDCEWalk resRest.2 body
    let suffix := retainRichBindings body' resRest.1
    have ih := richTotalDCEBindings_factRel base body hb hbf rest
      (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb'))
      ((x, rhs') :: Γ)
    dsimp only at ih
    have hstep : FactRel (GenSafe base) PF Γ
        (.Let ((x, rhs, er) :: rest) body) (.Let [(x, rhs', er)] (retainedExpr suffix body')) :=
      (FactRel.let_single (er := er) rhs' (.inl (hx _ (.head _))) (.inr rfl)
        (hr _ (.head _) Γ) ih
        (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
        (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
    dsimp only [retainRichBindings]
    split
    · rename_i hdrop
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
      obtain ⟨⟨hrich, _⟩, hunused⟩ := hdrop
      have hunused_ret : (freeVars (retainedExpr suffix body')).contains x = false := by
        change (freeVars (.Let suffix body')).contains x = false at hunused
        unfold retainedExpr
        cases hsf : suffix with
        | nil => rw [hsf, freeVars_let_nil] at hunused; exact hunused
        | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rw [← hsf]; exact hunused
      refine hstep.trans (dead_let_rich_factRel hrich hunused_ret) ?_
      intro env hG hf
      rw [freshIn_let_cons, freshIn_let_single] at hf
      rw [freshIn_let_single]
      simp only [Bool.and_eq_true] at hf ⊢
      refine ⟨⟨hrf _ (.head _) Γ env hG hf.1.1, hf.1.2⟩, ?_⟩
      have hG' : ∀ y ∈ x :: env, GenSafe base y := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact .inl (hx _ (.head _))
        · exact hG y hy'
      exact richTotalDCEBindings_fresh base body hbf rest
        (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hrf b (.tail _ hb'))
        ((x, rhs') :: Γ) (x :: env) hG' hf.2
    · exact hstep.congr_right fun env =>
        ((lowerTotalExpr_let_cons_retained env (x, rhs', er) suffix body').trans
          (lowerTotalExpr_retained env ((x, rhs', er) :: suffix) body').symm).symm

theorem richTotalDCEWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (richTotalDCEWalk Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    exact richTotalDCEBindings_factRel base body
      (fun Γ' => richTotalDCEWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => richTotalDCEWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings
      (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' =>
        have := exprSizeBinds_mem_lt hb
        richTotalDCEWalk_factRel base b.2.1 Γ'
          (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' =>
        have := exprSizeBinds_mem_lt hb
        richTotalDCEWalk_fresh base b.2.1 Γ' env' hG'
          (by have := (maxUidExprBinds_mem hb).2; omega) hf')
      Γ
  | .Lam x b, Γ, hmax => by
    intro env t hG hd hfresh hk hs hlow
    rw [richTotalDCEWalk]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    simp only [maxUidExpr] at hmax
    exact (richTotalDCEWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
      env t hG hd hfresh hk hs hlow
  | .Fix f b, Γ, hmax => by
    intro env t hG hd hfresh hk hs hlow
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [richTotalDCEWalk]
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
      exact (richTotalDCEWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp)) env t hG hd hfresh hk hs hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    have hstep := (richTotalDCEWalk_factRel base f Γ (by omega)).app
      (richTotalDCEWalk_factRel base a Γ (by omega))
    cases hf_eq : richTotalDCEWalk Γ f with
    | Lam x body =>
      rw [hf_eq] at hstep
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        refine hstep.trans (dead_app_lam_rich_factRel hcond.1.2 hcond.1.1) ?_
        intro env hG hf
        simp only [freshIn, Bool.and_eq_true] at hf ⊢
        have hff := richTotalDCEWalk_fresh base f Γ env hG (by omega) hf.1
        rw [hf_eq] at hff
        simp only [freshIn, Bool.and_eq_true] at hff
        exact ⟨hff, richTotalDCEWalk_fresh base a Γ env hG (by omega) hf.2⟩
      · exact hstep
    | _ =>
      rw [hf_eq] at hstep
      dsimp only
      exact hstep
  | .Force b, Γ, hmax => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    exact (richTotalDCEWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    exact (richTotalDCEWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      have := exprSize_lt_of_mem hc
      richTotalDCEWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [richTotalDCEWalk]
    simp only [maxUidExpr] at hmax
    exact FactRel.case (richTotalDCEWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ fun c hc =>
        have := exprSize_lt_of_mem hc
        richTotalDCEWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Var _, _, _ => by rw [richTotalDCEWalk]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [richTotalDCEWalk]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [richTotalDCEWalk]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [richTotalDCEWalk]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (subst_vars; have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (subst_vars; have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.RichTotalDCE

namespace Moist.Verified.RichTotalDCE

open Moist.CEK Moist.Plutus.Term Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.RichTotalDCE

/-- Soundness of `richTotal` under `PF` (`Produces` + `freshIn`) in every `SemVariant`. -/
theorem richTotal_halts (fuel : Nat)
    (N : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv} {t : Term}
    (hsz : exprSize e ≤ N)
    (hrt : richTotal fuel Γ e = true) (hfacts : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true) (hw : Semantics.WellSizedEnv env.length ρ)
    (hlow : lowerTotalExpr env e = some t) : ∃ v, Halts ρ t v :=
  Moist.Verified.ShapeFacts.RichTotalDCE.richTotal_halts fuel N Γ e hsz hrt hfacts hd hfresh hw hlow

/-- Parametric soundness of `richTotal` for any fact predicate `P` satisfying
    `Produces ∧ freshIn` in every `SemVariant` (`.C` and `.E`). -/
theorem richTotal_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    (fuel : Nat) (Γ : List (VarId × Expr)) (e : Expr)
    {env : List VarId} {ρ : CekEnv} {t : Term}
    (hrt : richTotal fuel Γ e = true)
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env)
    (hfresh : freshIn env e = true)
    (hw : Semantics.WellSizedEnv env.length ρ)
    (hlow : lowerTotalExpr env e = some t) :
    ∃ v, Halts ρ t v :=
  Moist.Verified.ShapeFacts.RichTotalDCE.richTotal_sound hP fuel Γ e hrt hfacts hd hfresh hw hlow

/-- Pass W2-M15 (`eliminateRichDeadLets`) contextually refines its input under
    every `SemVariant` (`.C` and `.E`). -/
theorem eliminateRichDeadLets_refines (e : Expr) :
    MIRCtxRefines e (eliminateRichDeadLets e) := by
  unfold eliminateRichDeadLets
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (richTotalDCEWalk_factRel (maxUidExpr (uniqueOptimizationBinders e) + 1)
        (uniqueOptimizationBinders e) [] (by omega))
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.RichTotalDCE
