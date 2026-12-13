import Lean
import Moist.MIR.Optimize.Advanced.ByteLengthBounds
import Moist.Verified.EqualArmsAlgebraSoundness
import Moist.Verified.IntegerMulDivSoundness

section
variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of ByteString Length / Popcount / FindFirstSetBit Bounds (`simplifyByteLengthBounds`)

Proves `Moist.Verified.ByteLengthBounds.simplifyByteLengthBounds_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyByteLengthBounds e)`
for every semantics variant (`C` and `E`), with zero `sorry` and zero custom axioms.
-/

namespace Moist.Verified.ShapeFacts.ByteLengthBounds

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ByteLengthBounds
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString semanticTraceFree)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (BoundedByteStringValue boundedByteString_sound ret_builtin_final ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.IntegerMulDiv
  (BoundedIntVal boundedIntVal_of_natAbs_lt cByteStringOk_E_size_le findFirstSetBit_bounded)
open Moist.Verified.ShapeFacts.EqualArmsAlgebra
  (eval_lengthOf_bounded eval_countSetBits_nonneg_bounded)

/-! ## Basic Helpers -/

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
private theorem lowerTotalExpr_unary_builtin {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Builtin b) te := by
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

/-! ## Builtin Lower-Bound & Comparison Lemmas -/

section FindFirstSetBitBound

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
private theorem go_findFirstSetBit_ge_neg_one (f : ByteArray → Nat → Nat → Int)
    (heq : ∀ bs bitIdx totalBits, f bs bitIdx totalBits =
      if bitIdx >= totalBits then -1
      else
        let byteIdx := bs.size - 1 - bitIdx / 8
        let bitInByte := bitIdx % 8
        let byte := bs.get! byteIdx
        let mask : UInt8 := 1 <<< bitInByte.toUInt8
        if (byte &&& mask) != 0 then Int.ofNat bitIdx
        else f bs (bitIdx + 1) totalBits)
    (bs : ByteArray) (totalBits : Nat) :
    ∀ k bitIdx, totalBits - bitIdx ≤ k → -1 ≤ f bs bitIdx totalBits := by
  intro k
  induction k with
  | zero =>
    intro bitIdx hi
    rw [heq]; have hge : bitIdx ≥ totalBits := by omega
    simp [hge]
  | succ k ih =>
    intro bitIdx hi
    rw [heq]
    by_cases hge : bitIdx ≥ totalBits
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      split
      · simp only [Int.ofNat_eq_natCast]; omega
      · exact ih (bitIdx + 1) (by omega)

theorem eval_findFirstSetBit_bounded {bs : ByteArray} (hok : cByteStringOk sv bs = true) :
    ∃ n : Int,
      evalBuiltin .FindFirstSetBit [.VCon (.ByteString bs)] = some (.VCon (.Integer n)) ∧
      cIntegerOk sv n = true ∧ -1 ≤ n := by
  have hev : ∃ n : Int,
      evalBuiltin .FindFirstSetBit [.VCon (.ByteString bs)] = some (.VCon (.Integer n)) := by
    rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos hok]
    exact ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := hev
  obtain ⟨n', heq, hok', _⟩ := findFirstSetBit_bounded (sv := sv) (vs := [.VCon (.ByteString bs)]) rfl hn
  cases heq
  refine ⟨n, hn, hok', ?_⟩
  rw [show [CekValue.VCon (.ByteString bs)] = [Const.ByteString bs].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at hn
  dsimp [evalBuiltinConst] at hn
  rw [if_pos hok] at hn
  cases hn
  delta_suffix "findFirstSetBitBS"
  exact go_findFirstSetBit_ge_neg_one _
    (fun bs bi tb => by rw_private_eq_def "findFirstSetBitBS.go"; rfl)
    bs (bs.size * 8) (bs.size * 8) 0 (Nat.le_refl _)

end FindFirstSetBitBound

theorem eval_lengthOf_bounded_lb {bs : ByteArray} (hok : cByteStringOk sv bs = true) :
    ∃ n : Int,
      evalBuiltin .LengthOfByteString [.VCon (.ByteString bs)] = some (.VCon (.Integer n)) ∧
      cIntegerOk sv n = true ∧ 0 ≤ n := by
  obtain ⟨hev, hokInt⟩ := eval_lengthOf_bounded (sv := sv) hok
  exact ⟨Int.ofNat bs.size, hev, hokInt, Int.natCast_nonneg bs.size⟩

theorem eval_countSetBits_bounded_lb {bs : ByteArray} (hok : cByteStringOk sv bs = true) :
    ∃ n : Int,
      evalBuiltin .CountSetBits [.VCon (.ByteString bs)] = some (.VCon (.Integer n)) ∧
      cIntegerOk sv n = true ∧ 0 ≤ n := by
  obtain ⟨k, hev, hokInt⟩ := eval_countSetBits_nonneg_bounded (sv := sv) hok
  exact ⟨Int.ofNat k, hev, hokInt, Int.natCast_nonneg k⟩

theorem eval_lessThan_true {a b : Int}
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) (hlt : a < b) :
    evalBuiltin .LessThanInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Integer b), CekValue.VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [ha, hb])]
  simp [hlt]

theorem eval_lessThan_false {a b : Int}
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) (hle : b ≤ a) :
    evalBuiltin .LessThanInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer b), CekValue.VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [ha, hb])]
  have hnotlt : ¬ (a < b) := by omega
  simp [hnotlt]

theorem eval_lessThanEquals_true {a b : Int}
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) (hle : a ≤ b) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Integer b), CekValue.VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [ha, hb])]
  simp [hle]

theorem eval_lessThanEquals_false {a b : Int}
    (ha : cIntegerOk sv a = true) (hb : cIntegerOk sv b = true) (hlt : b < a) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer b), CekValue.VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [ha, hb])]
  have hnotle : ¬ (a ≤ b) := by omega
  simp [hnotle]

theorem eval_equals_false {a b : Int} (hne : a ≠ b) :
    evalBuiltin .EqualsInteger [.VCon (.Integer b), .VCon (.Integer a)] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer b), CekValue.VCon (.Integer a)] =
      [Const.Integer b, .Integer a].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hbeq : (a == b) = false := by
    by_cases h : (a == b) = true
    · exact absurd (by simpa using h) hne
    · simpa using h
  simp [hbeq]

/-! ## Generic `FactRel` Schemas for Unary ByteString Lower-Bound Comparisons -/

/-- Left-literal comparison: `cmp (.Lit k) (.App (.Builtin unOp) bs) ⟶ boolLit res`. -/
theorem left_lit_cmp_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {cmp unOp : BuiltinFun} {k : Int} {bs : Expr} {res : Bool}
    (hcmp_args : expectedArgs cmp = .more .argV (.one .argV))
    (hun_args : expectedArgs unOp = .one .argV)
    (hbounded : boundedByteString 64 Γ bs = true) (htotal : totalWithFacts 64 Γ bs = true)
    (heval : ∀ ba : ByteArray, cByteStringOk sv ba = true →
      ∃ n : Int,
        evalBuiltin unOp [.VCon (.ByteString ba)] = some (.VCon (.Integer n)) ∧
        evalBuiltin cmp [.VCon (.Integer n), .VCon (.Integer k)] = some (.VCon (.Bool res))) :
    FactRel G PF Γ
      (.App (.App (.Builtin cmp) (.Lit (.Integer k, .AtomicType .TypeInteger)))
        (.App (.Builtin unOp) bs))
      (boolLit res) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.2.2
  obtain ⟨tk, tun, htk, htun, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htk; cases htk
  obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary_builtin htun
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htotal hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
  obtain ⟨n, hunEv, hcmpEv⟩ := heval ba hok
  have hcmp_head : (expectedArgs cmp).head = .argV := by rw [hcmp_args]; rfl
  have hcmp_tail : (expectedArgs cmp).tail = some (.one .argV) := by rw [hcmp_args]; rfl
  have hun_head : (expectedArgs unOp).head = .argV := by rw [hun_args]; rfl
  have hun_tail : (expectedArgs unOp).tail = none := by rw [hun_args]; rfl
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin cmp)
        (.Constant (.Integer k, .AtomicType .TypeInteger)))
        (.Apply (.Builtin unOp) tbs)))
      (.ret π (.VCon (.Bool res))) := by
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg hcmp_head hcmp_tail) ?_
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    refine reaches_trans (ret_builtin_final hun_head hun_tail hunEv) ?_
    exact ret_builtin_final rfl rfl hcmpEv
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Right-literal comparison: `cmp (.App (.Builtin unOp) bs) (.Lit k) ⟶ boolLit res`. -/
theorem right_lit_cmp_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {cmp unOp : BuiltinFun} {k : Int} {bs : Expr} {res : Bool}
    (hcmp_args : expectedArgs cmp = .more .argV (.one .argV))
    (hun_args : expectedArgs unOp = .one .argV)
    (hbounded : boundedByteString 64 Γ bs = true) (htotal : totalWithFacts 64 Γ bs = true)
    (heval : ∀ ba : ByteArray, cByteStringOk sv ba = true →
      ∃ n : Int,
        evalBuiltin unOp [.VCon (.ByteString ba)] = some (.VCon (.Integer n)) ∧
        evalBuiltin cmp [.VCon (.Integer k), .VCon (.Integer n)] = some (.VCon (.Bool res))) :
    FactRel G PF Γ
      (.App (.App (.Builtin cmp) (.App (.Builtin unOp) bs))
        (.Lit (.Integer k, .AtomicType .TypeInteger)))
      (boolLit res) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfbs : freshIn env bs = true := hfresh.1.2.2
  obtain ⟨tun, tk, htun, htk, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tbs, htbs, rfl⟩ := lowerTotalExpr_unary_builtin htun
  rw [lowerTotalExpr_lit] at htk; cases htk
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vbs, hvbs⟩ := totalWithFacts_sound PF_hP 64 Γ bs htotal hF hd hfbs
    (wellSized_of_wellFormed henv) htbs
  obtain ⟨ba, rfl, hok⟩ := boundedByteString_sound PF_produces 64 Γ bs hbounded hF hd htbs hvbs
  obtain ⟨n, hunEv, hcmpEv⟩ := heval ba hok
  have hcmp_head : (expectedArgs cmp).head = .argV := by rw [hcmp_args]; rfl
  have hcmp_tail : (expectedArgs cmp).tail = some (.one .argV) := by rw [hcmp_args]; rfl
  have hun_head : (expectedArgs unOp).head = .argV := by rw [hun_args]; rfl
  have hun_tail : (expectedArgs unOp).tail = none := by rw [hun_args]; rfl
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin cmp)
        (.Apply (.Builtin unOp) tbs))
        (.Constant (.Integer k, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Bool res))) := by
    refine reaches_trans (reaches_of_steps 7 rfl) ?_
    refine reaches_trans (halts_on_stack hvbs _) ?_
    refine reaches_trans (ret_builtin_final hun_head hun_tail hunEv) ?_
    refine reaches_trans (ret_builtin_partial_arg hcmp_head hcmp_tail) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl hcmpEv
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Step Freshness & `FactRel` for `byteLengthBoundStep` and `byteLengthBoundsRewrite` -/

omit sv in
theorem asByteUnOp_eq {e : Expr} {unOp : BuiltinFun} {bs : Expr}
    (h : asByteUnOp e = some (unOp, bs)) :
    e = .App (.Builtin unOp) bs ∧ expectedArgs unOp = .one .argV := by
  unfold asByteUnOp at h
  split at h <;> cases h <;> exact ⟨rfl, rfl⟩

omit sv in
theorem byteLengthBoundStep_fresh {Γ : List (VarId × Expr)} {x next : Expr} {env : List VarId}
    (h : byteLengthBoundStep Γ x = some next) : freshIn env next = true := by
  unfold byteLengthBoundStep at h
  split at h
  · split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; simp [freshIn, boolLit]
      · cases h
    · cases h
  · split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; simp [freshIn, boolLit]
      · cases h
    · cases h
  · cases h

omit sv in
theorem byteLengthBoundsRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (byteLengthBoundsRewrite Γ x) = true := by
  unfold byteLengthBoundsRewrite
  cases h : byteLengthBoundStep Γ x with
  | none => exact hx
  | some next => exact byteLengthBoundStep_fresh h

theorem byteLengthCmpResult_sound {cmp unOp : BuiltinFun} {litLeft : Bool} {k : Int} {res : Bool}
    (hkabs : k.natAbs < 2 ^ 64) (hres : byteLengthCmpResult cmp unOp litLeft k = some res) :
    expectedArgs cmp = .more .argV (.one .argV) ∧
    expectedArgs unOp = .one .argV ∧
    (∀ ba : ByteArray, cByteStringOk sv ba = true →
      ∃ n : Int,
        evalBuiltin unOp [.VCon (.ByteString ba)] = some (.VCon (.Integer n)) ∧
        evalBuiltin cmp (if litLeft then [.VCon (.Integer n), .VCon (.Integer k)]
          else [.VCon (.Integer k), .VCon (.Integer n)]) = some (.VCon (.Bool res))) := by
  have hkok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hkabs
  have hun : unOp = .LengthOfByteString ∨ unOp = .CountSetBits ∨ unOp = .FindFirstSetBit := by
    cases unOp <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | cases hres
  have hcmp : cmp = .LessThanInteger ∨ cmp = .LessThanEqualsInteger ∨ cmp = .EqualsInteger := by
    rcases hun with rfl | rfl | rfl <;>
      (cases cmp <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | cases hres)
  rcases hun with rfl | rfl | rfl <;> rcases hcmp with rfl | rfl | rfl <;> cases litLeft <;>
    simp only [byteLengthCmpResult, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hres
  all_goals try cases hres
  all_goals split at hres <;> (try cases hres)
  all_goals refine ⟨rfl, rfl, fun ba hok => ?_⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_lengthOf_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_lessThan_true hkok hn (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_lengthOf_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_lessThanEquals_false hn hkok (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_lengthOf_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_equals_false (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_lengthOf_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_equals_false (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_countSetBits_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_lessThan_true hkok hn (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_countSetBits_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_lessThanEquals_false hn hkok (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_countSetBits_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_equals_false (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_countSetBits_bounded_lb (sv := sv) hok
    exact ⟨n, hev, eval_equals_false (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_findFirstSetBit_bounded (sv := sv) hok
    exact ⟨n, hev, eval_lessThan_false hn hkok (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_findFirstSetBit_bounded (sv := sv) hok
    exact ⟨n, hev, eval_lessThan_true hkok hn (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_findFirstSetBit_bounded (sv := sv) hok
    exact ⟨n, hev, eval_lessThanEquals_false hn hkok (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_findFirstSetBit_bounded (sv := sv) hok
    exact ⟨n, hev, eval_lessThanEquals_true hkok hn (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_findFirstSetBit_bounded (sv := sv) hok
    exact ⟨n, hev, eval_equals_false (by omega)⟩
  · obtain ⟨n, hev, hn, hlb⟩ := eval_findFirstSetBit_bounded (sv := sv) hok
    exact ⟨n, hev, eval_equals_false (by omega)⟩

theorem byteLengthBoundStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x next : Expr}
    (h : byteLengthBoundStep Γ x = some next) : FactRel G PF Γ x next := by
  unfold byteLengthBoundStep at h
  split at h
  · rename_i cmp k unExpr
    split at h
    · rename_i unOp bs hun
      obtain ⟨rfl, _⟩ := asByteUnOp_eq hun
      split at h
      · rename_i hcond
        simp only [isBoundedTotalBS, Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hkabs, ⟨hbd, htot⟩, _⟩ := hcond
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨res, hres, rfl⟩ := h
        obtain ⟨hcmp_args, hun_args, heval⟩ := byteLengthCmpResult_sound hkabs hres
        exact left_lit_cmp_factRel hcmp_args hun_args hbd htot heval
      · cases h
    · cases h
  · rename_i cmp unExpr k
    split at h
    · rename_i unOp bs hun
      obtain ⟨rfl, _⟩ := asByteUnOp_eq hun
      split at h
      · rename_i hcond
        simp only [isBoundedTotalBS, Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hkabs, ⟨hbd, htot⟩, _⟩ := hcond
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨res, hres, rfl⟩ := h
        obtain ⟨hcmp_args, hun_args, heval⟩ := byteLengthCmpResult_sound hkabs hres
        exact right_lit_cmp_factRel hcmp_args hun_args hbd htot heval
      · cases h
    · cases h
  · cases h

theorem byteLengthBoundsRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (byteLengthBoundsRewrite Γ x) := by
  unfold byteLengthBoundsRewrite
  cases h : byteLengthBoundStep Γ x with
  | none => exact FactRel.refl _ _ _ _
  | some next => exact byteLengthBoundStep_factRel h

/-! ## Walk Freshness & `FactRel` -/

omit sv in
theorem byteLengthBindings_fresh (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env body = true → freshIn env (byteLengthWalk Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env b.2.1 = true → freshIn env (byteLengthWalk Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (byteLengthBindings Γ bindings).1
          (byteLengthWalk (byteLengthBindings Γ bindings).2 body)) = true
  | [], _, Γ, env, hf => by
    rw [byteLengthBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hf
  | (x, r, er) :: rest, hr, Γ, env, hf => by
    rw [byteLengthBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxe⟩,
      byteLengthBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((x, byteLengthWalk Γ r) :: envCleared x Γ) (x :: env) hfrest⟩

omit sv in
theorem byteLengthWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env e = true → freshIn env (byteLengthWalk Γ e) = true
  | .Let bindings body, Γ, env, hf => by
    rw [byteLengthWalk.eq_1]
    have hbinds := byteLengthBindings_fresh body
      (fun Γ' env' hf' => byteLengthWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => byteLengthWalk_fresh b.2.1 Γ' env' hf') Γ env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hf => by
    rw [byteLengthWalk.eq_2]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteLengthWalk_fresh b (envCleared x Γ) (x :: env) hf.2⟩
  | .Fix x b, Γ, env, hf => by
    rw [byteLengthWalk.eq_3]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, byteLengthWalk_fresh b (envCleared x Γ) (x :: env) hf.2⟩
  | .App f a, Γ, env, hf => by
    rw [byteLengthWalk.eq_4]
    apply byteLengthBoundsRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteLengthWalk_fresh f Γ env hf.1, byteLengthWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ, env, hf => by
    rw [byteLengthWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact byteLengthWalk_fresh b Γ env hf
  | .Delay b, Γ, env, hf => by
    rw [byteLengthWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact byteLengthWalk_fresh b Γ env hf
  | .Constr tag fields, Γ, env, hf => by
    rw [byteLengthWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteLengthWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts, Γ, env, hf => by
    rw [byteLengthWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨byteLengthWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact byteLengthWalk_fresh c Γ env (hf2 c hc)
  | .Var _, _, _, hf => by rw [byteLengthWalk.eq_9]; exact hf
  | .Lit _, _, _, hf => by rw [byteLengthWalk.eq_10]; exact hf
  | .Builtin _, _, _, hf => by rw [byteLengthWalk.eq_11]; exact hf
  | .Error, _, _, hf => by rw [byteLengthWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem byteLengthBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr), FactRel (fun _ => True) PF Γ body (byteLengthWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (byteLengthWalk Γ b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (byteLengthBindings Γ bindings).1
            (byteLengthWalk (byteLengthBindings Γ bindings).2 body))
  | [], _, Γ => by
    rw [byteLengthBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [byteLengthBindings.eq_2]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ :=
      envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := byteLengthBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((x, byteLengthWalk Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (byteLengthWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, byteLengthWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem byteLengthWalk_factRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ e (byteLengthWalk Γ e)
  | .Let bindings body, Γ => by
    rw [byteLengthWalk.eq_1]
    have hbinds := byteLengthBindings_factRel body
      (fun Γ' => byteLengthWalk_factRel body Γ')
      bindings (fun b _ Γ' => byteLengthWalk_factRel b.2.1 Γ') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [byteLengthWalk.eq_2]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    exact (byteLengthWalk_factRel b Γ).lam trivial env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [byteLengthWalk.eq_3]
    cases b with
    | Lam x inner =>
      rw [byteLengthWalk.eq_2]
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
      exact (byteLengthWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [byteLengthWalk.eq_4]
    refine ((byteLengthWalk_factRel f Γ).app (byteLengthWalk_factRel a Γ)).trans
      (byteLengthBoundsRewrite_factRel _ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨byteLengthWalk_fresh f Γ env hf.1, byteLengthWalk_fresh a Γ env hf.2⟩
  | .Force b, Γ => by
    rw [byteLengthWalk.eq_5]
    exact (byteLengthWalk_factRel b Γ).force
  | .Delay b, Γ => by
    rw [byteLengthWalk.eq_6]
    exact (byteLengthWalk_factRel b Γ).delay
  | .Constr tag fields, Γ => by
    rw [byteLengthWalk.eq_7]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => byteLengthWalk_factRel c Γ)
  | .Case scrut alts, Γ => by
    rw [byteLengthWalk.eq_8]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (byteLengthWalk Γ c) :=
      fun c _ => byteLengthWalk_factRel c Γ
    exact FactRel.case (byteLengthWalk_factRel scrut Γ) (listRel_attach_map alts _ ihalts)
  | .Var _, _ => by rw [byteLengthWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [byteLengthWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [byteLengthWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [byteLengthWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ByteLengthBounds
end

namespace Moist.Verified.ByteLengthBounds

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteLengthBounds

/-- Pass W2-M42 (`simplifyByteLengthBounds`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyByteLengthBounds_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (simplifyByteLengthBounds e) := by
  refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
  unfold simplifyByteLengthBounds
  dsimp only
  split
  · rename_i hws
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (byteLengthWalk_factRel _ [])
  · exact mirCtxRefines_refl _

end Moist.Verified.ByteLengthBounds
