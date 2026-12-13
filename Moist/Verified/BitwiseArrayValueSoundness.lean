import Lean
import Moist.MIR.Optimize.Advanced.BitwiseArrayValue
import Moist.Verified.ShapesSoundness.Simplify

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Bitwise, Array, Value Constant Folding & Algebraic Simplifications (`simplifyBitwiseArrayValue`)

Proves `Moist.Verified.BitwiseArrayValue.simplifyBitwiseArrayValue_refines :
  MIRCtxRefines e (simplifyBitwiseArrayValue e)` for every `SemVariant` (`C` and `E`):

1. Soundness of `constantValue` & `foldConstant` for Batch 5–7 builtins via
   `Moist.CEK.evalBuiltinAgreed_spec`.
2. Soundness of `boundedString`, `boundedByteString` (including `cByteStringOk` and
   `size < 2^63`), and `knownUnit`.
3. `ComplementByteString` involutivity and size preservation, `ChooseUnit`,
   `AppendByteString`, and `SliceByteString 0 (LengthOfByteString x) x` evaluation lemmas.
4. `FactRel` soundness for `foldConstant`, all 5 algebraic rewrites, freshness
   preservation (`bitwiseArrayValueWalk_fresh`), and top-level
   `simplifyBitwiseArrayValue_refines`.
-/

namespace Moist.Verified.ShapeFacts.BitwiseArrayValue

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.BitwiseArrayValue
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt
  resolveHead builtinProtocolAfterSuccess)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts

/-! ## Closed constant evaluation for `foldConstant` -/

private def ClosedConstantEvaluation (expression : Expr) (value : CekValue) : Prop :=
  ∃ term, (∀ environment, lowerTotalExpr environment expression = some term) ∧
    Moist.Verified.closedAt 0 term = true ∧
    ∀ environment stack, ∃ fuel, steps fuel (.compute stack environment term) = .ret stack value

private theorem closedEvaluation_force {inner : Expr} {builtin : BuiltinFun}
    {arguments : List CekValue} {remaining rest : ExpectedArgs}
    (evaluates : ClosedConstantEvaluation inner (.VBuiltin builtin arguments remaining))
    (head : remaining.head = .argQ) (tail : remaining.tail = some rest) :
    ClosedConstantEvaluation (.Force inner) (.VBuiltin builtin arguments rest) := by
  obtain ⟨term, lowering, closed, evaluation⟩ := evaluates
  refine ⟨.Force term, ?_, ?_, ?_⟩
  · intro environment; rw [MIR.lowerTotalExpr_force, lowering]; rfl
  · simpa [Moist.Verified.closedAt] using closed
  · intro environment stack
    obtain ⟨fuel, returns⟩ := evaluation environment (.force :: stack)
    refine ⟨1 + fuel + 1, ?_⟩
    rw [show 1 + fuel + 1 = 1 + (fuel + 1) by omega, steps_trans]
    change steps (fuel + 1) (.compute (.force :: stack) environment term) = _
    rw [steps_trans, returns]
    simp [steps, step, head, tail]

private theorem closedEvaluation_app {function argument : Expr}
    {functionValue argumentValue result : CekValue}
    (functionEvaluates : ClosedConstantEvaluation function functionValue)
    (argumentEvaluates : ClosedConstantEvaluation argument argumentValue)
    (applies : ∀ stack, step (.ret (.funV functionValue :: stack) argumentValue) = .ret stack result) :
    ClosedConstantEvaluation (.App function argument) result := by
  obtain ⟨functionTerm, functionLowering, functionClosed, functionEvaluation⟩ := functionEvaluates
  obtain ⟨argumentTerm, argumentLowering, argumentClosed, argumentEvaluation⟩ := argumentEvaluates
  refine ⟨.Apply functionTerm argumentTerm, ?_, ?_, ?_⟩
  · intro environment; rw [MIR.lowerTotalExpr_app, functionLowering, argumentLowering]; rfl
  · simp [Moist.Verified.closedAt, functionClosed, argumentClosed]
  · intro environment stack
    obtain ⟨functionFuel, functionReturns⟩ :=
      functionEvaluation environment (.arg argumentTerm environment :: stack)
    obtain ⟨argumentFuel, argumentReturns⟩ :=
      argumentEvaluation environment (.funV functionValue :: stack)
    refine ⟨1 + (functionFuel + (1 + (argumentFuel + 1))), ?_⟩
    rw [steps_trans]
    change steps (functionFuel + (1 + (argumentFuel + 1)))
      (.compute (.arg argumentTerm environment :: stack) environment functionTerm) = _
    rw [steps_trans, functionReturns, steps_trans]
    change steps (argumentFuel + 1) (.compute (.funV functionValue :: stack) environment argumentTerm) = _
    rw [steps_trans, argumentReturns]
    exact applies stack

theorem constantValue_evaluates (expression : Expr) (value : CekValue)
    (accepted : constantValue expression = some value) :
    ClosedConstantEvaluation expression value := by
  cases expression with
  | Lit literal =>
    obtain ⟨constant, annotation⟩ := literal
    simp only [constantValue] at accepted
    split at accepted
    · cases accepted
      refine ⟨.Constant (constant, annotation), ?_, ?_, ?_⟩
      · intro environment; simp [lowerTotalExpr, expandFix, lowerTotal]
      · simp [Moist.Verified.closedAt]
      · intro environment stack; exact ⟨1, rfl⟩
    · contradiction
  | Builtin builtin =>
    simp only [constantValue] at accepted
    split at accepted
    · cases accepted
      refine ⟨.Builtin builtin, ?_, ?_, ?_⟩
      · intro environment; simp [lowerTotalExpr, expandFix, lowerTotal]
      · simp [Moist.Verified.closedAt]
      · intro environment stack; exact ⟨1, rfl⟩
    · contradiction
  | Force inner =>
    simp only [constantValue, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨innerValue, innerAccepted, result⟩ := accepted
    cases innerValue <;> try contradiction
    rename_i builtin arguments remaining
    dsimp only at result
    split at result
    · contradiction
    · rename_i head
      simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at result
      obtain ⟨rest, tail, rfl⟩ := result
      apply closedEvaluation_force (constantValue_evaluates inner _ innerAccepted) _ tail
      cases headValue : remaining.head with
      | argQ => rfl
      | argV => exact False.elim (head (by rw [headValue]; rfl))
  | App function argument =>
    simp only [constantValue, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨functionValue, functionAccepted, result⟩ := accepted
    cases functionValue <;> try contradiction
    rename_i builtin arguments remaining
    simp only [Option.bind_eq_some_iff] at result
    obtain ⟨argumentValue, argumentAccepted, result⟩ := result
    split at result
    · contradiction
    · rename_i head
      have headEqual : remaining.head = .argV := by
        cases headValue : remaining.head with
        | argV => rfl
        | argQ => exact False.elim (head (by rw [headValue]; rfl))
      split at result
      · rename_i rest tail
        cases result
        apply closedEvaluation_app (constantValue_evaluates function _ functionAccepted)
          (constantValue_evaluates argument _ argumentAccepted)
        intro stack; simp [step, headEqual, tail]
      · rename_i tail
        simp only [Option.bind_eq_some_iff] at result
        obtain ⟨constant, agreed, result⟩ := result
        have evaluation := evalBuiltinAgreed_spec agreed
        split at result
        · cases result
          apply closedEvaluation_app (constantValue_evaluates function _ functionAccepted)
            (constantValue_evaluates argument _ argumentAccepted)
          intro stack; simp [step, headEqual, tail, evaluation]
        · contradiction
  | Var _ | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ | Case _ _ | Let _ _ =>
    simp [constantValue] at accepted
termination_by sizeOf expression

theorem foldConstant_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} (e : Expr) :
    FactRel G PF Γ e (foldConstant e) := by
  unfold foldConstant
  split
  · exact FactRel.refl _ _ _ _
  · split
    · rename_i constant accepted
      split
      · intro env t _ _ _ _ _ hlow
        obtain ⟨term, lowering, _, evaluates⟩ := constantValue_evaluates e _ accepted
        rw [lowering] at hlow
        cases hlow
        refine ⟨.Constant (constant, constType constant), lowerTotalExpr_lit env _ _, ?_⟩
        intro ρ π _ _ _ _
        obtain ⟨fuel, returns⟩ := evaluates ρ π
        exact obsRefines_of_reaches ⟨fuel, returns⟩ (halts_on_stack (halts_constant_of _ _) _)
          (obsRefines_refl _)
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _

omit sv in
theorem foldConstant_fresh {e : Expr} {env : List VarId} (he : freshIn env e = true) :
    freshIn env (foldConstant e) = true := by
  unfold foldConstant
  split
  · exact he
  · split
    · split
      · simp [freshIn]
      · exact he
    · exact he

/-! ## Value predicates and shape soundness -/

def BoundedStringValue (v : CekValue) : Prop :=
  ∃ s, v = .VCon (.String s) ∧ s.utf8ByteSize ≤ maxBoundByteString

def BoundedByteStringValue (sv : SemVariant) (v : CekValue) : Prop :=
  ∃ bs, v = .VCon (.ByteString bs) ∧ cByteStringOk sv bs = true ∧ bs.size < 2 ^ 63

def UnitValue (v : CekValue) : Prop := v = .VCon .Unit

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

omit sv in
private theorem forIn_list_push_data (f : Nat → UInt8) (l : List Nat) (init : ByteArray) :
    (Id.run (forIn (m := Id) l init (fun i acc => pure (.yield (acc.push (f i)))))).data =
      init.data ++ (l.map f).toArray := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    have hstep : Id.run (forIn (m := Id) (a :: as) init (fun i acc => pure (.yield (acc.push (f i))))) =
        Id.run (forIn (m := Id) as (init.push (f a)) (fun i acc => pure (.yield (acc.push (f i))))) := by
      simp
    rw [hstep, ih (init.push (f a))]
    simp [ByteArray.push]

omit sv in
private theorem forIn_range_push_data (f : Nat → UInt8) (n : Nat) :
    (Id.run (forIn (m := Id) [:n] (ByteArray.emptyWithCapacity n)
      (fun i acc => pure (.yield (acc.push (f i)))))).data =
      ((List.range n).map f).toArray := by
  rw [Std.Range.forIn_eq_forIn_range', forIn_list_push_data]
  simp [ByteArray.emptyWithCapacity, List.range_eq_range']

omit sv in
private theorem cByteStringOk_of_size_le (sv' : SemVariant) (bs : ByteArray)
    (h : bs.size ≤ maxBoundByteString) : cByteStringOk sv' bs = true := by
  cases sv'
  · rfl
  · simp [cByteStringOk, SemVariant.ensurable, h]

omit sv in
private theorem maxBoundByteString_lt : maxBoundByteString < 2 ^ 63 := by
  simp [maxBoundByteString]

theorem complementBS_size (bs : ByteArray) :
    (Moist.CEK.evalBuiltinConst .ComplementByteString [.ByteString bs] =
      evalBuiltinConst .ComplementByteString [.ByteString bs]) →
    ∀ r, evalBuiltinConst .ComplementByteString [.ByteString bs] = some (.ByteString r) →
      r.size = bs.size := by
  intro _ r hr
  dsimp [evalBuiltinConst] at hr
  split at hr
  · cases hr
    delta_suffix "complementBS"
    change (Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
      (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))).size = bs.size
    simp only [ByteArray.size, forIn_range_push_data, List.size_toArray, List.length_map,
      List.length_range]
  · cases hr

theorem complementBS_bounded {bs : ByteArray} {c : Const}
    (hbs : bs.size < 2 ^ 63)
    (h : evalBuiltinConst .ComplementByteString [.ByteString bs] = some c) :
    ∃ r, c = .ByteString r ∧ cByteStringOk sv r = true ∧ r.size < 2 ^ 63 := by
  dsimp [evalBuiltinConst] at h
  split at h
  · rename_i hok
    cases h
    have hsz : ∀ (ba : ByteArray),
        (Id.run (forIn (m := Id) [:ba.size] (ByteArray.emptyWithCapacity ba.size)
          (fun i acc => pure (.yield (acc.push (ba.get! i ^^^ 0xFF)))))).size = ba.size := by
      intro ba
      simp only [ByteArray.size, forIn_range_push_data, List.size_toArray, List.length_map,
        List.length_range]
    refine ⟨_, rfl, ?_, ?_⟩
    · delta_suffix "complementBS"
      change cByteStringOk sv (Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
        (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))) = true
      cases sv
      · rfl
      · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
          decide_eq_true_eq] at hok ⊢
        rw [hsz bs]; exact hok
    · delta_suffix "complementBS"
      change (Id.run (forIn (m := Id) [:bs.size] (ByteArray.emptyWithCapacity bs.size)
        (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))).size < 2 ^ 63
      rw [hsz bs]; exact hbs
  · cases h

omit sv in
private theorem uint8_xor_ff_ff (x : UInt8) : (x ^^^ 0xFF) ^^^ 0xFF = x := by
  apply UInt8.toBitVec_inj.mp
  change (x.toBitVec ^^^ 0xFF#8) ^^^ 0xFF#8 = x.toBitVec
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem complementBS_involutive (bs : ByteArray) (hok : cByteStringOk sv bs = true) :
    ∃ bs', evalBuiltin .ComplementByteString [.VCon (.ByteString bs)] =
        some (.VCon (.ByteString bs')) ∧
      bs'.size = bs.size ∧
      evalBuiltin .ComplementByteString [.VCon (.ByteString bs')] =
        some (.VCon (.ByteString bs)) := by
  have hev1 : evalBuiltin .ComplementByteString [.VCon (.ByteString bs)] =
      some (.VCon (.ByteString (Id.run (forIn (m := Id) [:bs.size]
        (ByteArray.emptyWithCapacity bs.size) (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))))) := by
    rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos hok]
    delta_suffix "complementBS"
    rfl
  let bs' := Id.run (forIn (m := Id) [:bs.size]
    (ByteArray.emptyWithCapacity bs.size) (fun i acc => pure (.yield (acc.push (bs.get! i ^^^ 0xFF)))))
  have hbs'Data : bs'.data = ((List.range bs.size).map (fun i => bs.get! i ^^^ 0xFF)).toArray :=
    forIn_range_push_data (fun i => bs.get! i ^^^ 0xFF) bs.size
  have hbs'Size : bs'.size = bs.size := by
    simp only [ByteArray.size, hbs'Data, List.size_toArray, List.length_map, List.length_range]
  have hok' : cByteStringOk sv bs' = true := by
    cases sv
    · rfl
    · simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hok ⊢
      rw [hbs'Size]; exact hok
  have hbs'' : Id.run (forIn (m := Id) [:bs'.size]
      (ByteArray.emptyWithCapacity bs'.size) (fun i acc => pure (.yield (acc.push (bs'.get! i ^^^ 0xFF))))) = bs := by
    apply ByteArray.ext
    rw [forIn_range_push_data, hbs'Size]
    have hmap : List.map (fun i => bs'.get! i ^^^ 0xFF) (List.range bs.size) =
        List.map (fun i => bs.get! i) (List.range bs.size) := by
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      have hget : bs'.get! i = bs.get! i ^^^ 0xFF := by
        change bs'.data[i]! = bs.get! i ^^^ 0xFF
        have hlen : i < bs'.data.size := by
          rw [hbs'Data, List.size_toArray, List.length_map, List.length_range]; exact hi
        rw [getElem!_pos bs'.data i hlen]
        simp only [hbs'Data, List.getElem_toArray, List.getElem_map, List.getElem_range]
      rw [hget, uint8_xor_ff_ff]
    rw [hmap]
    have hlist : List.map (fun i => bs.get! i) (List.range bs.size) = bs.data.toList := by
      apply List.ext_getElem
      · simp [ByteArray.size]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        change bs.data[i]! = bs.data[i]
        rw [getElem!_pos bs.data i h2]
    rw [hlist, Array.toArray_toList]
  have hev2 : evalBuiltin .ComplementByteString [.VCon (.ByteString bs')] =
      some (.VCon (.ByteString bs)) := by
    rw [show [CekValue.VCon (.ByteString bs')] = [Const.ByteString bs'].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos hok']
    delta_suffix "complementBS"
    change Option.map CekValue.VCon (some (Const.ByteString
      (Id.run (forIn (m := Id) [:bs'.size] (ByteArray.emptyWithCapacity bs'.size)
        (fun i acc => pure (.yield (acc.push (bs'.get! i ^^^ 0xFF)))))))) = _
    rw [hbs'']
    rfl
  exact ⟨bs', hev1, hbs'Size, hev2⟩

end PrivateUnfold

theorem replicateByte_bounded {byte count : Int} {c : Const}
    (h : evalBuiltinConst .ReplicateByte [.Integer byte, .Integer count] = some c) :
    ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true ∧ bs.size < 2 ^ 63 := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
  · cases h
    rename_i hcond
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Int.not_lt] at hcond
    have hsz : (ByteArray.mk (Array.replicate count.toNat byte.toNat.toUInt8)).size ≤ maxBoundByteString := by
      simp only [ByteArray.size, Array.size_replicate, maxBoundByteString]; omega
    exact ⟨_, rfl, cByteStringOk_of_size_le sv _ hsz, by have := maxBoundByteString_lt; omega⟩

theorem sliceByteString_bounded {inner : ByteArray} {len start : Int} {c : Const}
    (h : evalBuiltinConst .SliceByteString [.ByteString inner, .Integer len, .Integer start] = some c) :
    ∃ bs, c = .ByteString bs ∧ cByteStringOk sv bs = true ∧ bs.size < 2 ^ 63 := by
  dsimp [evalBuiltinConst] at h
  split at h
  · cases h
    rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    have hlen : int64Ok len = true := hcond.1.2
    simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hlen
    have hex_le_len : ∀ (s l : Nat), (inner.extract (min s inner.size) (min (s + l) inner.size)).size ≤ l := by
      intro s l
      simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
        ByteArray.emptyWithCapacity]
      omega
    have hsz_lt : (inner.extract (min (if start < 0 then 0 else start.toNat) inner.size)
        (min ((if start < 0 then 0 else start.toNat) + (if len < 0 then 0 else len.toNat)) inner.size)).size <
        2 ^ 63 := by
      have h1 := hex_le_len (if start < 0 then 0 else start.toNat) (if len < 0 then 0 else len.toNat)
      have h2 : (if len < 0 then 0 else len.toNat) < 2 ^ 63 := by
        split <;> omega
      omega
    refine ⟨_, rfl, ?_, hsz_lt⟩
    cases sv
    · rfl
    · have hok := hcond.2
      simp only [cByteStringOk, SemVariant.ensurable, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, maxBoundByteString] at hok ⊢
      have hex : ∀ s e, (inner.extract s e).size ≤ inner.size := fun s e => by
        simp [ByteArray.extract, ByteArray.size, ByteArray.copySlice, ByteArray.empty,
          ByteArray.emptyWithCapacity]
        omega
      exact Nat.le_trans (hex _ _) hok
  · cases h

variable {P : List VarId → CekEnv → Expr → CekValue → Prop}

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
      refine ⟨_, rfl, cByteStringOk_of_size_le sv _ h, by have := maxBoundByteString_lt; omega⟩
    | App f a =>
      simp only [boundedByteString, Bool.or_eq_true] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      rcases h with h1 | h2
      · cases hres : resolveHead n Γ f <;> simp [hres] at h1
        rename_i b'
        cases b' <;> simp at h1
        · -- EncodeUtf8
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
              have hsz : s.toUTF8.size ≤ maxBoundByteString := by
                rw [String.size_toUTF8]; exact hs
              exact ⟨s.toUTF8, rfl, cByteStringOk_of_size_le sv _ hsz, by have := maxBoundByteString_lt; omega⟩
        · -- ComplementByteString
          have hwf' := resolveHead_forced_halts n Γ f hres (b := .ComplementByteString)
            (rem := .one .argV) rfl (hfacts.mono fun _ _ _ _ h => hP _ _ _ _ h) hd htf
          rw [halts_unique hwf hwf'] at rest
          obtain ⟨bs, rfl, _, hbs⟩ := ih Γ a h1 hfacts hd hta hwa
          rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
          · cases imp
          · cases heq
            rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
            · cases ht
            · rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl] at heval
              obtain ⟨c, hmap, rfl⟩ : ∃ c, evalBuiltinConst .ComplementByteString [.ByteString bs] = some c ∧
                  v = .VCon c := by
                cases he : evalBuiltinConst .ComplementByteString [.ByteString bs] with
                | none => rw [he] at heval; cases heval
                | some c => rw [he] at heval; cases heval; exact ⟨c, rfl, rfl⟩
              obtain ⟨r, rfl, hok, hr⟩ := complementBS_bounded hbs hmap
              exact ⟨r, rfl, hok, hr⟩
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
            obtain ⟨bs, rfl, hok, hsz⟩ := replicateByte_bounded hc
            exact ⟨bs, rfl, hok, hsz⟩
          · rw [show valueArity (expectedArgs .SliceByteString) = 3 from rfl] at hlen
            rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest'⟩⟩⟩⟩ <;> simp at hlen
            cases x <;> (try cases hc) <;> cases y <;> (try cases hc) <;> cases z <;> (try cases hc)
            obtain ⟨bs, rfl, hok, hsz⟩ := sliceByteString_bounded hc
            exact ⟨bs, rfl, hok, hsz⟩
    | Case s alts =>
      simp only [boundedByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedByteStringValue sv) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨bs, rfl, hok, hsz⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨bs, rfl, hok, hsz⟩⟩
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
    | Case s alts =>
      simp only [knownUnit, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result UnitValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hwu := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨.Unit, hwu, rfl⟩
    | _ => simp [knownUnit] at h

/-! ## Builtin evaluation lemmas -/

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

omit sv in
private theorem byteArray_extract_full (bs : ByteArray) : bs.extract 0 bs.size = bs := by
  apply ByteArray.ext
  change (bs.copySlice 0 ByteArray.empty 0 (bs.size - 0) false).data = bs.data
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

theorem eval_lengthOfByteString (bs : ByteArray) :
    evalBuiltin .LengthOfByteString [.VCon (.ByteString bs)] =
      some (.VCon (.Integer (Int.ofNat bs.size))) := by
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_sliceByteString_full (bs : ByteArray) (hok : cByteStringOk sv bs = true)
    (hsz : bs.size < 2 ^ 63) :
    evalBuiltin .SliceByteString
        [.VCon (.ByteString bs), .VCon (.Integer (Int.ofNat bs.size)), .VCon (.Integer 0)] =
      some (.VCon (.ByteString bs)) := by
  rw [show [CekValue.VCon (.ByteString bs), .VCon (.Integer (Int.ofNat bs.size)), .VCon (.Integer 0)] =
      [Const.ByteString bs, .Integer (Int.ofNat bs.size), .Integer 0].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have h0 : int64Ok 0 = true := by decide
  have hlen : int64Ok (bs.size : Int) = true := by
    simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [if_pos (by simp [h0, hlen, hok])]
  have hn0 : ¬ ((0 : Int) < 0) := by omega
  have hnl : ¬ ((bs.size : Int) < 0) := by omega
  change Option.map CekValue.VCon (some (Const.ByteString
    (bs.extract (min (if (0 : Int) < 0 then 0 else (0 : Int).toNat) bs.size)
      (min ((if (0 : Int) < 0 then 0 else (0 : Int).toNat) +
        (if (bs.size : Int) < 0 then 0 else (bs.size : Int).toNat)) bs.size)))) = _
  rw [if_neg hn0, if_neg hnl]
  simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_add, Nat.min_self, Nat.zero_le,
    Nat.min_eq_left, byteArray_extract_full]
  rfl

/-! ## Lowering & machine-step helpers -/

omit sv in
private theorem lowerTotalExpr_unary_builtin {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Builtin b) te := by
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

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
private theorem lowerTotalExpr_ternary {env : List VarId} {b : BuiltinFun} {e₁ e₂ e₃ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.App (.Builtin b) e₁) e₂) e₃) = some t) :
    ∃ t₁ t₂ t₃, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      lowerTotalExpr env e₃ = some t₃ ∧
      t = .Apply (.Apply (.Apply (.Builtin b) t₁) t₂) t₃ := by
  obtain ⟨tf, t₃, htf, ht₃, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary htf
  exact ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, rfl⟩

omit sv in
private theorem lowerTotalExpr_forced1_binary {env : List VarId} {b : BuiltinFun}
    {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Force (.Builtin b)) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Force (.Builtin b)) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tff, t₁, htff, ht₁, rfl⟩ := lowerTotalExpr_app_some htf
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htff
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

private theorem ret_builtin_final {b : BuiltinFun} {args : List CekValue} {ea : ExpectedArgs}
    {wa r : CekValue} {π : Stack} (hhead : ea.head = .argV) (htail : ea.tail = none)
    (h : evalBuiltin b (wa :: args) = some r) :
    Reaches (.ret (.funV (.VBuiltin b args ea) :: π) wa) (.ret π r) := by
  refine ⟨1, ?_⟩
  show step (.ret (.funV (.VBuiltin b args ea) :: π) wa) = .ret π r
  simp only [step, hhead, htail, h]

private theorem ret_builtin_partial {b : BuiltinFun} {args : List CekValue} {ea rest : ExpectedArgs}
    {wa : CekValue} {π : Stack} (hhead : ea.head = .argV) (htail : ea.tail = some rest) :
    Reaches (.ret (.funV (.VBuiltin b args ea) :: π) wa) (.ret π (.VBuiltin b (wa :: args) rest)) := by
  refine ⟨1, ?_⟩
  show step (.ret (.funV (.VBuiltin b args ea) :: π) wa) = .ret π (.VBuiltin b (wa :: args) rest)
  simp only [step, hhead, htail]

private theorem ret_builtin_partial_arg {b : BuiltinFun} {args : List CekValue}
    {ea rest : ExpectedArgs} {wa : CekValue} {t : Term} {ρ : CekEnv} {π : Stack}
    (hhead : ea.head = .argV) (htail : ea.tail = some rest) :
    Reaches (.ret (.funV (.VBuiltin b args ea) :: .arg t ρ :: π) wa)
      (.compute (.funV (.VBuiltin b (wa :: args) rest) :: π) ρ t) :=
  reaches_trans (ret_builtin_partial hhead htail) (reaches_of_steps 1 rfl)

/-! ## `FactRel` proofs for the 5 algebraic identities -/

/-- 1a. `appendByteString #"" x ⟶ x` when `boundedByteString 64 Γ x`. -/
theorem appendByteString_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : Expr}
    (hbounded : boundedByteString 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendByteString)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) x) x := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht₁; cases ht₁
  refine ⟨t₂, ht₂, ?_⟩
  intro ρ π henv hlen hπ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .AppendByteString)
        (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) t₂))
      (.compute (.funV (.VBuiltin .AppendByteString [.VCon (.ByteString ByteArray.empty)] (.one .argV)) :: π) ρ t₂) :=
    reaches_trans (reaches_of_steps 4 rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _) (ret_builtin_partial_arg rfl rfl))
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨bs, rfl, hok, _⟩ := boundedByteString_sound PF_produces 64 Γ x hbounded hF hd ht₂ hv
  exact obsRefines_of_reaches (ret_builtin_final rfl rfl (eval_appendByteString_left bs hok))
    (reaches_refl _) (obsRefines_refl _)

/-- 1b. `appendByteString x #"" ⟶ x` when `boundedByteString 64 Γ x`. -/
theorem appendByteString_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x : Expr}
    (hbounded : boundedByteString 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .AppendByteString) x)
        (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))) x := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht₂; cases ht₂
  refine ⟨t₁, ht₁, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 4 rfl) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨bs, rfl, hok, _⟩ := boundedByteString_sound PF_produces 64 Γ x hbounded hF hd ht₁ hv
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .AppendByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.ByteString ByteArray.empty, .AtomicType .TypeByteString)) ρ :: π)
        (.VCon (.ByteString bs)))
      (.ret π (.VCon (.ByteString bs))) :=
    reaches_trans (ret_builtin_partial_arg rfl rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
        (ret_builtin_final rfl rfl (eval_appendByteString_right bs hok)))
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- 2. `complementByteString (complementByteString x) ⟶ x` when `boundedByteString 64 Γ x`. -/
theorem complementByteString_involutive_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} (hbounded : boundedByteString 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.Builtin .ComplementByteString) (.App (.Builtin .ComplementByteString) x)) x := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, htinner, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin htinner
  refine ⟨tx, htx, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 6 rfl) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨bs, rfl, hok, _⟩ := boundedByteString_sound PF_produces 64 Γ x hbounded hF hd htx hv
  obtain ⟨bs', hev1, _, hev2⟩ := complementBS_involutive bs hok
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
        .funV (.VBuiltin .ComplementByteString [] (.one .argV)) :: π) (.VCon (.ByteString bs)))
      (.ret π (.VCon (.ByteString bs))) :=
    reaches_trans (ret_builtin_final rfl rfl hev1) (ret_builtin_final rfl rfl hev2)
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- 3. `lengthOfByteString (complementByteString x) ⟶ lengthOfByteString x`
    when `boundedByteString 64 Γ x`. -/
theorem lengthOf_complementByteString_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x : Expr} (hbounded : boundedByteString 64 Γ x = true) :
    FactRel G PF Γ
      (.App (.Builtin .LengthOfByteString) (.App (.Builtin .ComplementByteString) x))
      (.App (.Builtin .LengthOfByteString) x) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tinner, htinner, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin htinner
  refine ⟨.Apply (.Builtin .LengthOfByteString) tx, ?_, ?_⟩
  · simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htx]
  · intro ρ π henv hlen hπ hF
    refine obsRefines_of_reaches (reaches_of_steps 6 rfl) (reaches_of_steps 3 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    obtain ⟨bs, rfl, hok, _⟩ := boundedByteString_sound PF_produces 64 Γ x hbounded hF hd htx hv
    obtain ⟨bs', hev1, hsz, _⟩ := complementBS_involutive bs hok
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .ComplementByteString [] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) (.VCon (.ByteString bs)))
        (.ret π (.VCon (.Integer (Int.ofNat bs.size)))) := by
      refine reaches_trans (ret_builtin_final rfl rfl hev1) ?_
      rw [← hsz]
      exact ret_builtin_final rfl rfl (eval_lengthOfByteString bs')
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .LengthOfByteString [] (.one .argV)) :: π) (.VCon (.ByteString bs)))
        (.ret π (.VCon (.Integer (Int.ofNat bs.size)))) :=
      ret_builtin_final rfl rfl (eval_lengthOfByteString bs)
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- 4. `chooseUnit u body ⟶ body` when `isPure u && knownUnit 64 Γ u`. -/
theorem chooseUnit_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {u body : Expr} (hpure : isPure u = true) (hunit : knownUnit 64 Γ u = true) :
    FactRel G PF Γ (.App (.App (.Force (.Builtin .ChooseUnit)) u) body) body := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tu, tbody, htu, htbody, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  refine ⟨tbody, htbody, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨vu, hvu⟩ := Purity.isPure_halts (expandFix u) tu env ρ
    (Purity.isPure_expandFix u hpure) htu (wellSized_of_wellFormed henv)
  have hunitV : vu = .VCon .Unit := knownUnit_sound PF_produces 64 Γ u hunit hF hd htu hvu
  subst hunitV
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .ChooseUnit)) tu) tbody))
      (.compute (.funV (.VBuiltin .ChooseUnit [.VCon .Unit] (.one .argV)) :: π) ρ tbody) :=
    reaches_trans (reaches_of_steps 6 rfl)
      (reaches_trans (halts_on_stack hvu _) (ret_builtin_partial_arg rfl rfl))
  refine obsRefines_of_reaches hsrc (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vb _
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .ChooseUnit [.VCon .Unit] (.one .argV)) :: π) vb)
      (.ret π vb) :=
    ret_builtin_final rfl rfl (by simp [evalBuiltin, evalBuiltinPassThrough])
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- 5. `sliceByteString 0 (lengthOfByteString x) y ⟶ x`
    when `x == y && boundedByteString 64 Γ (.Var x)`. -/
theorem sliceByteString_full_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {x y : VarId} (hxy : (x == y) = true) (hbounded : boundedByteString 64 Γ (.Var x) = true) :
    FactRel G PF Γ
      (.App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
        (.App (.Builtin .LengthOfByteString) (.Var x))) (.Var y))
      (.Var x) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t0, tlen, ty, ht0, htlen, hty, rfl⟩ := lowerTotalExpr_ternary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_unary_builtin htlen
  obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some htx
  rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hi] at hty; cases hty
  refine ⟨.Var (i + 1), htx, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := i + 1) (by omega)
    (by have := envLookupT_bound env x i hi; omega)
  have hhalt : Halts ρ (.Var (i + 1)) w := halts_var_of_lookup hw
  obtain ⟨bs, rfl, hok, hsz⟩ :=
    boundedByteString_sound PF_produces 64 Γ (.Var x) hbounded hF hd htx hhalt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply (.Builtin .SliceByteString)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)))
        (.Apply (.Builtin .LengthOfByteString) (.Var (i + 1)))) (.Var (i + 1))))
      (.ret π (.VCon (.ByteString bs))) := by
    refine reaches_trans (reaches_of_steps 5 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hhalt _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfByteString bs)) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hhalt _) ?_
    exact ret_builtin_final rfl rfl (eval_sliceByteString_full bs hok hsz)
  exact obsRefines_of_reaches hsrc (halts_on_stack hhalt _) (obsRefines_refl _)

/-! ## Rewrite, freshness, and walk soundness -/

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

omit sv in
theorem algebraRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (algebraRewrite Γ x) = true := by
  unfold algebraRewrite
  split
  · have hx' := hx
    simp only [freshIn, Bool.and_eq_true] at hx'
    split
    · exact hx'.1.2
    · split
      · exact hx'.2
      · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact hx.2.2
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨trivial, hx.2.2⟩
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact hx.2
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · exact hx

theorem algebraRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (algebraRewrite Γ x) := by
  unfold algebraRewrite
  split
  · rename_i first second
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rw [isEmptyByteStringLiteral_eq hcond.1]
      exact appendByteString_right_factRel hcond.2
    · split
      · rename_i _ hcond
        simp only [Bool.and_eq_true] at hcond
        rw [isEmptyByteStringLiteral_eq hcond.1]
        exact appendByteString_left_factRel hcond.2
      · exact FactRel.refl _ _ _ _
  · rename_i inner
    split
    · rename_i hbound
      exact complementByteString_involutive_factRel hbound
    · exact FactRel.refl _ _ _ _
  · rename_i inner
    split
    · rename_i hbound
      exact lengthOf_complementByteString_factRel hbound
    · exact FactRel.refl _ _ _ _
  · rename_i u body
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact chooseUnit_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · rename_i x' y'
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact sliceByteString_full_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

omit sv in
theorem bitwiseArrayValueRewrite_fresh (Γ : List (VarId × Expr)) {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (bitwiseArrayValueRewrite Γ x) = true :=
  algebraRewrite_fresh (foldConstant_fresh hx)

theorem bitwiseArrayValueRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (bitwiseArrayValueRewrite Γ x) :=
  (foldConstant_factRel x).trans (algebraRewrite_factRel Γ _)
    (fun _ _ hx => foldConstant_fresh hx)

omit sv in
theorem bitwiseArrayValueBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (bitwiseArrayValueWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (bitwiseArrayValueWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (bitwiseArrayValueBindings Γ bindings).1
          (bitwiseArrayValueWalk (bitwiseArrayValueBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [bitwiseArrayValueBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [bitwiseArrayValueBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      bitwiseArrayValueBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, bitwiseArrayValueWalk Γ r) :: Γ) (x :: env) hfrest⟩

omit sv in
theorem bitwiseArrayValueWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (bitwiseArrayValueWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_1]
    have hbinds := bitwiseArrayValueBindings_fresh body
      (fun Γ' env' hf' => bitwiseArrayValueWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => bitwiseArrayValueWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, bitwiseArrayValueWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, bitwiseArrayValueWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_4]
    apply bitwiseArrayValueRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨bitwiseArrayValueWalk_fresh f Γ env hf.1, bitwiseArrayValueWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact bitwiseArrayValueWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact bitwiseArrayValueWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact bitwiseArrayValueWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [bitwiseArrayValueWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨bitwiseArrayValueWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact bitwiseArrayValueWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [bitwiseArrayValueWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [bitwiseArrayValueWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [bitwiseArrayValueWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [bitwiseArrayValueWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem bitwiseArrayValueBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) PF Γ body (bitwiseArrayValueWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (bitwiseArrayValueWalk Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (bitwiseArrayValueWalk Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (bitwiseArrayValueBindings Γ bindings).1
            (bitwiseArrayValueWalk (bitwiseArrayValueBindings Γ bindings).2 body))
  | [], _, _, Γ => by
    rw [bitwiseArrayValueBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, hrf, Γ => by
    rw [bitwiseArrayValueBindings.eq_2]
    simp only []
    have ih := bitwiseArrayValueBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      (fun b hb' => hrf b (.tail _ hb')) ((x, bitwiseArrayValueWalk Γ r) :: Γ)
    have hkeep := (FactRel.let_single (er := er) (bitwiseArrayValueWalk Γ r) trivial
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
    exact hkeep.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem bitwiseArrayValueWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (bitwiseArrayValueWalk Γ e)
  | .Let bindings body, Γ => by
    rw [bitwiseArrayValueWalk.eq_1]
    have hbinds := bitwiseArrayValueBindings_factRel body
      (fun Γ' => bitwiseArrayValueWalk_factRel body Γ')
      bindings (fun b _ Γ' => bitwiseArrayValueWalk_factRel b.2.1 Γ')
      (fun b _ Γ' env' hf' => bitwiseArrayValueWalk_fresh b.2.1 Γ' env' hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    rw [bitwiseArrayValueWalk.eq_2]
    exact (bitwiseArrayValueWalk_factRel b Γ).lam trivial
  | .Fix f b, Γ => by
    rw [bitwiseArrayValueWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [bitwiseArrayValueWalk.eq_2]
      exact (bitwiseArrayValueWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [bitwiseArrayValueWalk.eq_4]
    refine ((bitwiseArrayValueWalk_factRel f Γ).app
      (bitwiseArrayValueWalk_factRel a Γ)).trans (bitwiseArrayValueRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨bitwiseArrayValueWalk_fresh f Γ env hf.1, bitwiseArrayValueWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [bitwiseArrayValueWalk.eq_5]
    exact (bitwiseArrayValueWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [bitwiseArrayValueWalk.eq_6]
    exact (bitwiseArrayValueWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [bitwiseArrayValueWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => bitwiseArrayValueWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [bitwiseArrayValueWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (bitwiseArrayValueWalk Γ c) :=
      fun c _ => bitwiseArrayValueWalk_factRel c Γ
    exact FactRel.case (bitwiseArrayValueWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)
  | .Var _, _ => by rw [bitwiseArrayValueWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [bitwiseArrayValueWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [bitwiseArrayValueWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [bitwiseArrayValueWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.BitwiseArrayValue

namespace Moist.Verified.BitwiseArrayValue

open Moist.MIR Moist.MIR.Advanced Moist.Verified.MIR Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.BitwiseArrayValue

/-- Pass M28 (`simplifyBitwiseArrayValue`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyBitwiseArrayValue_refines (e : Expr) :
    MIRCtxRefines e (simplifyBitwiseArrayValue e) := by
  unfold simplifyBitwiseArrayValue
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (bitwiseArrayValueWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.BitwiseArrayValue
