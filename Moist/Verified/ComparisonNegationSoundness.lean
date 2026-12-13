import Lean
import Moist.MIR.Optimize.Advanced.ComparisonNegation
import Moist.Verified.IntegerMulDivSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Comparison Negation & Offset Simplification (`simplifyComparisonNegation`)

Proves `Moist.Verified.ComparisonNegation.simplifyComparisonNegation_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyComparisonNegation e)`
for every `SemVariant` (`C` and `E`):

1. ByteString `<`/`<=` negation identities (`bsLt`/`bsLe` duality) and general
   `evalBuiltin` negation/swap equivalence for `<`/`<=` on Integers and ByteStrings.
2. `FactRel` soundness for Rule 1 (`negatedCmpRewrite_factRel`), Rule 2
   (`iteBoolRewrite_factRel`), and Rule 3 (`intOffsetCmpRewrite_factRel`).
3. Freshness preservation (`comparisonNegationWalk_fresh`), `FactRel` for
   `comparisonNegationWalk`, and top-level `simplifyComparisonNegation_refines`.
-/

namespace Moist.Verified.ShapeFacts.ComparisonNegation

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.ComparisonNegation
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra (ret_builtin_final ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.IntegerMulDiv (boundedIntVal_sound)

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

private theorem obsRefines_of_errors {s₁ s₂ : State}
    (h₁ : Reaches s₁ .error) (h₂ : Reaches s₂ .error) : ObsRefines s₁ s₂ :=
  obsRefines_of_reaches h₁ h₂ (obsRefines_refl .error)

omit sv in
private theorem beq_varId_symm {x y : VarId} (h : (x == y) = true) : (y == x) = true := by
  have h' := (VarId.beq_true_iff x y).mp h
  exact (VarId.beq_true_iff y x).mpr ⟨h'.1.symm, h'.2.symm⟩

omit sv in
private theorem boundedIntVal_var_congr (n : Nat) (Γ : List (VarId × Expr))
    {x y : VarId} (hxy : (x == y) = true) :
    boundedIntVal n Γ (.Var x) = boundedIntVal n Γ (.Var y) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [boundedIntVal]
    have hfn : (fun entry : VarId × Expr => entry.1 == x) = (fun entry => entry.1 == y) := by
      funext entry
      exact Bool.eq_iff_iff.mpr
        ⟨fun h => VarId.beq_trans _ _ _ h hxy,
         fun h => VarId.beq_trans _ _ _ h (beq_varId_symm hxy)⟩
    rw [hfn]

omit sv in
private theorem beq_ifThenElse {x : Expr} (h : (x == Expr.Force (.Builtin .IfThenElse)) = true) :
    x = .Force (.Builtin .IfThenElse) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.IfThenElse) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_addInteger {x : Expr} (h : (x == Expr.Builtin .AddInteger) = true) :
    x = .Builtin .AddInteger := by
  cases x with
  | Builtin b =>
    have : (b == BuiltinFun.AddInteger) = true := h
    cases b <;> first | rfl | cases this
  | _ => cases h

omit sv in
private theorem cIntegerOk_of_natAbs_lt_65 (sv' : SemVariant) (i : Int) (h : i.natAbs < 2 ^ 65) :
    cIntegerOk sv' i = true := by
  cases sv' with
  | C => rfl
  | E =>
    have hb : (2 ^ 65 : Nat) ≤ 2 ^ 262143 := by
      have : (65 : Nat) ≤ 262143 := by decide
      exact Nat.pow_le_pow_right (by decide) this
    simp only [cIntegerOk, SemVariant.ensurable, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq]
    unfold maxBoundInteger minBoundInteger
    generalize (2 ^ 262143 : Nat) = B at hb
    generalize (2 ^ 65 : Nat) = C at hb h
    omega

omit sv in
private theorem cIntegerOk_add_of_64 (sv' : SemVariant) (x k : Int)
    (hx : sv' = .E → x.natAbs < 2 ^ 64) (hk : k.natAbs < 2 ^ 64) :
    cIntegerOk sv' (x + k) = true := by
  cases sv' with
  | C => rfl
  | E =>
    have hx64 := hx rfl
    apply cIntegerOk_of_natAbs_lt_65 .E
    have hpow : (2 ^ 64 : Nat) + 2 ^ 64 = 2 ^ 65 := by decide
    omega

/-! ## `bsLt`/`bsLe` duality and comparison negation equivalence -/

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
private theorem go_lt_not_eq_go_le
    (flt fle : Nat → Nat → ByteArray → ByteArray → Bool)
    (hlt : ∀ i len a b, flt i len a b =
      if i ≥ len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else flt (i + 1) len a b)
    (hle : ∀ i len a b, fle i len a b =
      if i ≥ len then decide (a.size ≤ b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fle (i + 1) len a b)
    (a b : ByteArray) (len : Nat) :
    ∀ k i, len - i ≤ k → flt i len a b = !(fle i len b a) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [hlt, hle]
    have hge : i ≥ len := by omega
    simp only [hge, ↓reduceIte]
    cases h : decide (a.size < b.size) with
    | true =>
      have : a.size < b.size := of_decide_eq_true h
      have : ¬ (b.size ≤ a.size) := by omega
      simp [this]
    | false =>
      have : ¬ (a.size < b.size) := of_decide_eq_false h
      have : b.size ≤ a.size := by omega
      simp [this]
  | succ k ih =>
    intro i hi
    rw [hlt, hle]
    by_cases hge : i ≥ len
    · simp only [hge, ↓reduceIte]
      cases h : decide (a.size < b.size) with
      | true =>
        have : a.size < b.size := of_decide_eq_true h
        have : ¬ (b.size ≤ a.size) := by omega
        simp [this]
      | false =>
        have : ¬ (a.size < b.size) := of_decide_eq_false h
        have : b.size ≤ a.size := by omega
        simp [this]
    · simp only [hge, ↓reduceIte]
      by_cases h1 : a.get! i < b.get! i
      · have h1' : ¬ (b.get! i < a.get! i) := fun h => Nat.lt_asymm h1 h
        simp [h1, h1']
      · by_cases h2 : a.get! i > b.get! i
        · have h1' : b.get! i < a.get! i := h2
          simp [h1, h2]
        · have h1' : ¬ (b.get! i < a.get! i) := h2
          have h2' : ¬ (b.get! i > a.get! i) := h1
          simp only [h1, h2, ↓reduceIte]
          exact ih (i + 1) (by omega)

omit sv in
private theorem go_lt_not_eq_go_le_neg
    (flt fle : Nat → Nat → ByteArray → ByteArray → Bool)
    (hlt : ∀ i len a b, flt i len a b =
      if i ≥ len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else flt (i + 1) len a b)
    (hle : ∀ i len a b, fle i len a b =
      if i ≥ len then decide (a.size ≤ b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fle (i + 1) len a b)
    (a b : ByteArray) (len : Nat) (k i : Nat) (hi : len - i ≤ k) :
    (!(flt i len a b)) = fle i len b a := by
  rw [go_lt_not_eq_go_le flt fle hlt hle a b len k i hi]
  simp

omit sv in
private theorem go_le_not_eq_go_lt
    (fle flt : Nat → Nat → ByteArray → ByteArray → Bool)
    (hle : ∀ i len a b, fle i len a b =
      if i ≥ len then decide (a.size ≤ b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else fle (i + 1) len a b)
    (hlt : ∀ i len a b, flt i len a b =
      if i ≥ len then decide (a.size < b.size)
      else
        let ai := a.get! i
        let bi := b.get! i
        if ai < bi then true
        else if ai > bi then false
        else flt (i + 1) len a b)
    (a b : ByteArray) (len : Nat) (k i : Nat) (hi : len - i ≤ k) :
    (!(fle i len a b)) = flt i len b a := by
  have h := go_lt_not_eq_go_le flt fle hlt hle b a len k i hi
  rw [h]

theorem eval_negatedCmp_swap {bfn bfn' : BuiltinFun}
    (htgt : negatedCmpTarget bfn = some bfn') (va vb : CekValue) :
    (match evalBuiltin bfn [vb, va] with
     | some (.VCon (.Bool res)) => some (.VCon (.Bool (!res)))
     | _ => none) =
      evalBuiltin bfn' [va, vb] := by
  have hpass : evalBuiltinPassThrough bfn [vb, va] = none := by
    cases bfn <;> cases htgt <;> rfl
  have hpass' : evalBuiltinPassThrough bfn' [va, vb] = none := by
    cases bfn <;> cases htgt <;> rfl
  cases va with
  | VCon ca =>
    cases vb with
    | VCon cb =>
      have hev1 : evalBuiltin bfn [CekValue.VCon cb, CekValue.VCon ca] =
          (evalBuiltinConst bfn [cb, ca]).map CekValue.VCon :=
        evalBuiltin_consts bfn [cb, ca] hpass
      have hev2 : evalBuiltin bfn' [CekValue.VCon ca, CekValue.VCon cb] =
          (evalBuiltinConst bfn' [ca, cb]).map CekValue.VCon :=
        evalBuiltin_consts bfn' [ca, cb] hpass'
      rw [hev1, hev2]
      cases bfn <;> cases htgt
      · -- LessThanInteger -> LessThanEqualsInteger
        cases ca <;> cases cb <;> try rfl
        rename_i ia ib
        dsimp [evalBuiltinConst]
        rw [Bool.and_comm (cIntegerOk sv ia) (cIntegerOk sv ib)]
        by_cases hok : cIntegerOk sv ib && cIntegerOk sv ia
        · simp only [hok, ↓reduceIte, Option.map_some, Option.some.injEq, CekValue.VCon.injEq,
            Const.Bool.injEq]
          by_cases hlt : ia < ib
          · have hnot : ¬ (ib ≤ ia) := Int.not_le.mpr hlt
            simp [hlt, hnot]
          · have hle : ib ≤ ia := Int.not_lt.mp hlt
            simp [hlt, hle]
        · simp [hok]
      · -- LessThanEqualsInteger -> LessThanInteger
        cases ca <;> cases cb <;> try rfl
        rename_i ia ib
        dsimp [evalBuiltinConst]
        rw [Bool.and_comm (cIntegerOk sv ia) (cIntegerOk sv ib)]
        by_cases hok : cIntegerOk sv ib && cIntegerOk sv ia
        · simp only [hok, ↓reduceIte, Option.map_some, Option.some.injEq, CekValue.VCon.injEq,
            Const.Bool.injEq]
          by_cases hle : ia ≤ ib
          · have hnot : ¬ (ib < ia) := Int.not_lt.mpr hle
            simp [hle, hnot]
          · have hlt : ib < ia := Int.not_le.mp hle
            simp [hle, hlt]
        · simp [hok]
      · -- LessThanByteString -> LessThanEqualsByteString
        cases ca <;> cases cb <;> try rfl
        rename_i ba bb
        dsimp [evalBuiltinConst]
        rw [Bool.and_comm (cByteStringOk sv ba) (cByteStringOk sv bb)]
        by_cases hok : cByteStringOk sv bb && cByteStringOk sv ba
        · simp only [hok, ↓reduceIte, Option.map_some, Option.some.injEq, CekValue.VCon.injEq,
            Const.Bool.injEq]
          delta_suffix "bsLt"
          delta_suffix "bsLe"
          dsimp only
          rw [Nat.min_comm bb.size ba.size]
          exact go_lt_not_eq_go_le_neg _ _
            (fun i len x y => by rw_private_eq_def "bsLt.go"; rfl)
            (fun i len x y => by rw_private_eq_def "bsLe.go"; rfl)
            ba bb (min ba.size bb.size) (min ba.size bb.size) 0 (Nat.le_refl _)
        · simp [hok]
      · -- LessThanEqualsByteString -> LessThanByteString
        cases ca <;> cases cb <;> try rfl
        rename_i ba bb
        dsimp [evalBuiltinConst]
        rw [Bool.and_comm (cByteStringOk sv ba) (cByteStringOk sv bb)]
        by_cases hok : cByteStringOk sv bb && cByteStringOk sv ba
        · simp only [hok, ↓reduceIte, Option.map_some, Option.some.injEq, CekValue.VCon.injEq,
            Const.Bool.injEq]
          delta_suffix "bsLt"
          delta_suffix "bsLe"
          dsimp only
          rw [Nat.min_comm bb.size ba.size]
          exact go_le_not_eq_go_lt _ _
            (fun i len x y => by rw_private_eq_def "bsLe.go"; rfl)
            (fun i len x y => by rw_private_eq_def "bsLt.go"; rfl)
            ba bb (min ba.size bb.size) (min ba.size bb.size) 0 (Nat.le_refl _)
        · simp [hok]
    | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
      simp only [evalBuiltin, hpass, hpass', extractConsts]
      rfl
  | VLam t₁ ρ₁ =>
    have hex : extractConsts [vb, CekValue.VLam t₁ ρ₁] = none := by cases vb <;> rfl
    simp only [evalBuiltin, hpass, hpass', extractConsts, hex]
  | VDelay t₁ ρ₁ =>
    have hex : extractConsts [vb, CekValue.VDelay t₁ ρ₁] = none := by cases vb <;> rfl
    simp only [evalBuiltin, hpass, hpass', extractConsts, hex]
  | VConstr tag₁ fs₁ =>
    have hex : extractConsts [vb, CekValue.VConstr tag₁ fs₁] = none := by cases vb <;> rfl
    simp only [evalBuiltin, hpass, hpass', extractConsts, hex]
  | VBuiltin b₁ args₁ ea₁ =>
    have hex : extractConsts [vb, CekValue.VBuiltin b₁ args₁ ea₁] = none := by cases vb <;> rfl
    simp only [evalBuiltin, hpass, hpass', extractConsts, hex]

end PrivateUnfold

/-! ## Rule 1: `negatedCmpRewrite` soundness -/

omit sv in
private theorem negatedCmpTarget_args {bfn bfn' : BuiltinFun}
    (h : negatedCmpTarget bfn = some bfn') :
    expectedArgs bfn = .more .argV (.one .argV) ∧
    expectedArgs bfn' = .more .argV (.one .argV) := by
  cases bfn <;> simp [negatedCmpTarget] at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem negatedCmp_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {cmp a b : Expr} {bfn bfn' : BuiltinFun}
    (htota : totalWithFacts 64 Γ a = true) (htotb : totalWithFacts 64 Γ b = true)
    (hcmp : resolveHead 64 Γ cmp = .Builtin bfn)
    (htgt : negatedCmpTarget bfn = some bfn') :
    FactRel G PF Γ
      (.Case (.App (.App cmp a) b)
        [.Lit (.Bool true, .AtomicType .TypeBool), .Lit (.Bool false, .AtomicType .TypeBool)])
      (.App (.App (.Builtin bfn') b) a) := by
  obtain ⟨hea, hea'⟩ := negatedCmpTarget_args htgt
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  have hfa : freshIn env a = true := hfresh.1.1.2
  have hfb : freshIn env b = true := hfresh.1.2
  obtain ⟨tsc, talts, htsc, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  rw [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil,
    lowerTotalExpr_lit, lowerTotalExpr_lit] at htalts
  simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at htalts
  subst htalts
  obtain ⟨tapp1, tb, htapp1, htb, rfl⟩ := lowerTotalExpr_app_some htsc
  obtain ⟨tcmp, ta, htcmp, hta, rfl⟩ := lowerTotalExpr_app_some htapp1
  refine ⟨.Apply (.Apply (.Builtin bfn') tb) ta, ?_, ?_⟩
  · simp only [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htb, hta,
      Option.bind_eq_bind, Option.bind_some]
  · intro ρ π henv _ _ hF
    have hws := wellSized_of_wellFormed henv
    have hcmp_halts := resolveHead_forced_halts 64 Γ cmp hcmp (b := bfn)
      (rem := .more .argV (.one .argV)) (by simp [forcedBuiltin, hea])
      (hF.mono PF_produces) hd htcmp
    obtain ⟨va, hva⟩ := totalWithFacts_sound PF_hP 64 Γ a htota hF hd hfa hws hta
    obtain ⟨vb, hvb⟩ := totalWithFacts_sound PF_hP 64 Γ b htotb hF hd hfb hws htb
    have hlhs_head : Reaches
        (.compute π ρ (.Case (.Apply (.Apply tcmp ta) tb)
          [.Constant (.Bool true, .AtomicType .TypeBool),
           .Constant (.Bool false, .AtomicType .TypeBool)]))
        (.ret (.funV (.VBuiltin bfn [va] (.one .argV)) ::
          .caseScrutinee [.Constant (.Bool true, .AtomicType .TypeBool),
            .Constant (.Bool false, .AtomicType .TypeBool)] ρ :: π) vb) := by
      refine reaches_trans (reaches_of_steps 3 rfl) ?_
      refine reaches_trans (halts_on_stack hcmp_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hva _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact halts_on_stack hvb _
    have hrhs_head : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin bfn') tb) ta))
        (.ret (.funV (.VBuiltin bfn' [vb] (.one .argV)) :: π) va) := by
      have hbfn' : Halts ρ (.Builtin bfn') (.VBuiltin bfn' [] (.more .argV (.one .argV))) := by
        rw [← hea']; exact ⟨2, rfl⟩
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hbfn' _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hvb _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact halts_on_stack hva _
    have heq_ev := eval_negatedCmp_swap htgt va vb
    have hbool_or_none :
        evalBuiltin bfn [vb, va] = none ∨
        ∃ res : Bool, evalBuiltin bfn [vb, va] = some (.VCon (.Bool res)) := by
      have hpass : evalBuiltinPassThrough bfn [vb, va] = none := by
        cases bfn <;> cases htgt <;> rfl
      cases va with
      | VCon ca =>
        cases vb with
        | VCon cb =>
          have hev1 : evalBuiltin bfn [CekValue.VCon cb, CekValue.VCon ca] =
              (evalBuiltinConst bfn [cb, ca]).map CekValue.VCon :=
            evalBuiltin_consts bfn [cb, ca] hpass
          rw [hev1]
          cases bfn <;> cases htgt
          · cases ca <;> cases cb <;> try exact .inl rfl
            rename_i ia ib; dsimp [evalBuiltinConst]
            by_cases hok : cIntegerOk sv ia && cIntegerOk sv ib <;> simp [hok]
          · cases ca <;> cases cb <;> try exact .inl rfl
            rename_i ia ib; dsimp [evalBuiltinConst]
            by_cases hok : cIntegerOk sv ia && cIntegerOk sv ib <;> simp [hok]
          · cases ca <;> cases cb <;> try exact .inl rfl
            rename_i ba bb; dsimp [evalBuiltinConst]
            by_cases hok : cByteStringOk sv ba && cByteStringOk sv bb <;> simp [hok]
          · cases ca <;> cases cb <;> try exact .inl rfl
            rename_i ba bb; dsimp [evalBuiltinConst]
            by_cases hok : cByteStringOk sv ba && cByteStringOk sv bb <;> simp [hok]
        | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
          left; simp [evalBuiltin, hpass, extractConsts]
      | VLam t₁ ρ₁ =>
        have hex : extractConsts [vb, CekValue.VLam t₁ ρ₁] = none := by cases vb <;> rfl
        left; simp [evalBuiltin, hpass, hex]
      | VDelay t₁ ρ₁ =>
        have hex : extractConsts [vb, CekValue.VDelay t₁ ρ₁] = none := by cases vb <;> rfl
        left; simp [evalBuiltin, hpass, hex]
      | VConstr tag₁ fs₁ =>
        have hex : extractConsts [vb, CekValue.VConstr tag₁ fs₁] = none := by cases vb <;> rfl
        left; simp [evalBuiltin, hpass, hex]
      | VBuiltin b₁ args₁ ea₁ =>
        have hex : extractConsts [vb, CekValue.VBuiltin b₁ args₁ ea₁] = none := by cases vb <;> rfl
        left; simp [evalBuiltin, hpass, hex]
    rcases hbool_or_none with hev1 | ⟨res, hev1⟩
    · rw [hev1] at heq_ev
      have hev2 : evalBuiltin bfn' [va, vb] = none := heq_ev.symm
      have hsrc : Reaches
          (.compute π ρ (.Case (.Apply (.Apply tcmp ta) tb)
            [.Constant (.Bool true, .AtomicType .TypeBool),
             .Constant (.Bool false, .AtomicType .TypeBool)])) .error := by
        refine reaches_trans hlhs_head ?_
        exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev1]⟩
      have htgt_err : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin bfn') tb) ta)) .error := by
        refine reaches_trans hrhs_head ?_
        exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev2]⟩
      exact obsRefines_of_errors hsrc htgt_err
    · rw [hev1] at heq_ev
      have hev2 : evalBuiltin bfn' [va, vb] = some (.VCon (.Bool (!res))) := heq_ev.symm
      have hsrc : Reaches
          (.compute π ρ (.Case (.Apply (.Apply tcmp ta) tb)
            [.Constant (.Bool true, .AtomicType .TypeBool),
             .Constant (.Bool false, .AtomicType .TypeBool)]))
          (.ret π (.VCon (.Bool (!res)))) := by
        refine reaches_trans hlhs_head ?_
        refine reaches_trans (ret_builtin_final rfl rfl hev1) ?_
        cases res <;> exact ⟨2, by simp [steps, step, constToTagAndFields]⟩
      have htgt_ret : Reaches
          (.compute π ρ (.Apply (.Apply (.Builtin bfn') tb) ta))
          (.ret π (.VCon (.Bool (!res)))) :=
        reaches_trans hrhs_head (ret_builtin_final rfl rfl hev2)
      exact obsRefines_of_reaches hsrc htgt_ret (obsRefines_refl _)

theorem negatedCmpRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (negatedCmpRewrite Γ x) := by
  unfold negatedCmpRewrite
  split
  · rename_i cmp a b
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨htota, _⟩, htotb⟩, _⟩ := hcond
      cases hres : resolveHead 64 Γ cmp with
      | Builtin bfn =>
        dsimp only
        cases htgt : negatedCmpTarget bfn with
        | none => exact FactRel.refl _ _ _ _
        | some bfn' => exact negatedCmp_factRel htota htotb hres htgt
      | _ => exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 2: `iteBoolRewrite` soundness -/

theorem ite_true_false_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel cond : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (hbool : knownBoolean 64 Γ cond = true) :
    FactRel G PF Γ
      (.App (.App (.App sel cond) (.Lit (.Bool true, .AtomicType .TypeBool)))
        (.Lit (.Bool false, .AtomicType .TypeBool)))
      cond := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc : freshIn env cond = true := hfresh.1.1.2
  obtain ⟨t1, tf, ht1, htf, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, tt, ht2, htt, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tc, htsel, htc, rfl⟩ := lowerTotalExpr_app_some ht2
  rw [lowerTotalExpr_lit] at htt htf
  cases htt; cases htf
  refine ⟨tc, htc, ?_⟩
  intro ρ π henv _ _ hF
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  have hhead : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply tsel tc)
        (.Constant (.Bool true, .AtomicType .TypeBool)))
        (.Constant (.Bool false, .AtomicType .TypeBool))))
      (.compute (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
        .arg (.Constant (.Bool true, .AtomicType .TypeBool)) ρ ::
        .arg (.Constant (.Bool false, .AtomicType .TypeBool)) ρ :: π) ρ tc) :=
    reaches_trans (reaches_of_steps 3 rfl)
      (reaches_trans (halts_on_stack hsel_halts _) (reaches_of_steps 1 rfl))
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vc hvc
  obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ cond hbool hF hd hfc htc hvc
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
        .arg (.Constant (.Bool true, .AtomicType .TypeBool)) ρ ::
        .arg (.Constant (.Bool false, .AtomicType .TypeBool)) ρ :: π)
        (.VCon (.Bool b)))
      (.ret π (.VCon (.Bool b))) := by
    cases b <;> exact reaches_of_steps 7 rfl
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

theorem ite_false_true_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel cond : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (hbool : knownBoolean 64 Γ cond = true) :
    FactRel G PF Γ
      (.App (.App (.App sel cond) (.Lit (.Bool false, .AtomicType .TypeBool)))
        (.Lit (.Bool true, .AtomicType .TypeBool)))
      (.Case cond [.Lit (.Bool true, .AtomicType .TypeBool), .Lit (.Bool false, .AtomicType .TypeBool)]) := by
  intro env tm hG hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfc : freshIn env cond = true := hfresh.1.1.2
  obtain ⟨t1, tt, ht1, htt, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, tf, ht2, htf, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tc, htsel, htc, rfl⟩ := lowerTotalExpr_app_some ht2
  rw [lowerTotalExpr_lit] at htt htf
  cases htt; cases htf
  refine ⟨.Case tc
      [.Constant (.Bool true, .AtomicType .TypeBool),
       .Constant (.Bool false, .AtomicType .TypeBool)], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, htc, MIR.lowerTotalExprList_cons,
      MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, lowerTotalExpr_lit,
      lowerTotalExpr_lit]
    rfl
  · intro ρ π henv _ _ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    have hhead : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply tsel tc)
          (.Constant (.Bool false, .AtomicType .TypeBool)))
          (.Constant (.Bool true, .AtomicType .TypeBool))))
        (.compute (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
          .arg (.Constant (.Bool false, .AtomicType .TypeBool)) ρ ::
          .arg (.Constant (.Bool true, .AtomicType .TypeBool)) ρ :: π) ρ tc) :=
      reaches_trans (reaches_of_steps 3 rfl)
        (reaches_trans (halts_on_stack hsel_halts _) (reaches_of_steps 1 rfl))
    refine obsRefines_of_reaches hhead (reaches_of_steps 1 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro vc hvc
    obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ cond hbool hF hd hfc htc hvc
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
          .arg (.Constant (.Bool false, .AtomicType .TypeBool)) ρ ::
          .arg (.Constant (.Bool true, .AtomicType .TypeBool)) ρ :: π)
          (.VCon (.Bool b)))
        (.ret π (.VCon (.Bool (!b)))) := by
      cases b <;> exact reaches_of_steps 7 rfl
    have hfinR : Reaches
        (.ret (.caseScrutinee
          [.Constant (.Bool true, .AtomicType .TypeBool),
           .Constant (.Bool false, .AtomicType .TypeBool)] ρ :: π)
          (.VCon (.Bool b)))
        (.ret π (.VCon (.Bool (!b)))) := by
      cases b <;> exact ⟨2, by simp [steps, step, constToTagAndFields]⟩
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

theorem iteBoolRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (iteBoolRewrite Γ x) := by
  unfold iteBoolRewrite
  split
  · rename_i sel cond
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact ite_true_false_factRel (beq_ifThenElse hcond.1) hcond.2
    · exact FactRel.refl _ _ _ _
  · rename_i sel cond
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact ite_false_true_factRel (beq_ifThenElse hcond.1) hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 3: `intOffsetCmpRewrite` soundness -/

private theorem matchVarPlusIntLit_halts {Γ : List (VarId × Expr)} {e : Expr}
    {x : VarId} {k : Int} {env : List VarId} {ρ : CekEnv} {te : Term}
    (hm : matchVarPlusIntLit Γ e = some (x, k))
    (hk : k.natAbs < 2 ^ 64)
    (hbounded : boundedIntVal 64 Γ (.Var x) = true)
    (hfacts : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (hws : Semantics.WellSizedEnv env.length ρ)
    (hlow : lowerTotalExpr env e = some te) :
    ∃ i ix, envLookupT env x = some i ∧ ρ.lookup (i + 1) = some (.VCon (.Integer ix)) ∧
      cIntegerOk sv ix = true ∧ (sv = .E → ix.natAbs < 2 ^ 64) ∧
      cIntegerOk sv (ix + k) = true ∧
      Halts ρ te (.VCon (.Integer (ix + k))) := by
  have hk_ok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hk
  cases e with
  | App f a =>
    cases f with
    | App addOp a0 =>
      cases a0 with
      | Var x' =>
        cases a with
        | Lit lit =>
          obtain ⟨c, ty⟩ := lit
          cases c <;> try (simp [matchVarPlusIntLit] at hm; done)
          cases ty <;> try (simp [matchVarPlusIntLit] at hm; done)
          rename_i k' aty
          cases aty <;> try (simp [matchVarPlusIntLit] at hm; done)
          simp only [matchVarPlusIntLit] at hm
          split at hm
          · rename_i hadd
            cases hm
            obtain ⟨tapp, tk, htapp, htk, rfl⟩ := lowerTotalExpr_app_some hlow
            obtain ⟨tadd, tx, htadd, htx, rfl⟩ := lowerTotalExpr_app_some htapp
            rw [lowerTotalExpr_lit] at htk; cases htk
            obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some htx
            obtain ⟨wx, hwx⟩ := hws (i + 1) (by omega) (by have := envLookupT_bound env x i hi; omega)
            obtain ⟨ix, rfl, hix_ok, hix_E⟩ :=
              boundedIntVal_sound PF_produces 64 Γ (.Var x) hbounded hfacts hd htx
                (halts_var_of_lookup hwx)
            have hadd_halts := resolveHead_forced_halts 64 Γ addOp (beq_addInteger hadd) rfl
              (hfacts.mono PF_produces) hd htadd
            have hev : evalBuiltin .AddInteger [.VCon (.Integer k), .VCon (.Integer ix)] =
                some (.VCon (.Integer (ix + k))) := by
              rw [show [CekValue.VCon (.Integer k), CekValue.VCon (.Integer ix)] =
                  [Const.Integer k, .Integer ix].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl]
              dsimp [evalBuiltinConst]
              rw [if_pos (by simp [hix_ok, hk_ok])]
              rfl
            have hsum_ok := cIntegerOk_add_of_64 sv ix k hix_E hk
            refine ⟨i, ix, hi, hwx, hix_ok, hix_E, hsum_ok, ?_⟩
            refine reaches_trans (reaches_of_steps 2 rfl) ?_
            refine reaches_trans (halts_on_stack hadd_halts _) ?_
            refine reaches_trans (reaches_of_steps 1 rfl) ?_
            refine reaches_trans (halts_on_stack (halts_var_of_lookup hwx) _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
            exact builtin_final_reaches (ea := .one .argV) rfl rfl hev
          · cases hm
        | _ => simp [matchVarPlusIntLit] at hm
      | Lit lit =>
        obtain ⟨c, ty⟩ := lit
        cases c <;> try (simp [matchVarPlusIntLit] at hm; done)
        cases ty <;> try (simp [matchVarPlusIntLit] at hm; done)
        rename_i k' aty
        cases aty <;> try (simp [matchVarPlusIntLit] at hm; done)
        cases a with
        | Var x' =>
          simp only [matchVarPlusIntLit] at hm
          split at hm
          · rename_i hadd
            cases hm
            obtain ⟨tapp, tx, htapp, htx, rfl⟩ := lowerTotalExpr_app_some hlow
            obtain ⟨tadd, tk, htadd, htk, rfl⟩ := lowerTotalExpr_app_some htapp
            rw [lowerTotalExpr_lit] at htk; cases htk
            obtain ⟨i, hi, rfl⟩ := lowerTotalExpr_var_some htx
            obtain ⟨wx, hwx⟩ := hws (i + 1) (by omega) (by have := envLookupT_bound env x i hi; omega)
            obtain ⟨ix, rfl, hix_ok, hix_E⟩ :=
              boundedIntVal_sound PF_produces 64 Γ (.Var x) hbounded hfacts hd htx
                (halts_var_of_lookup hwx)
            have hadd_halts := resolveHead_forced_halts 64 Γ addOp (beq_addInteger hadd) rfl
              (hfacts.mono PF_produces) hd htadd
            have hev : evalBuiltin .AddInteger [.VCon (.Integer ix), .VCon (.Integer k)] =
                some (.VCon (.Integer (ix + k))) := by
              rw [show [CekValue.VCon (.Integer ix), CekValue.VCon (.Integer k)] =
                  [Const.Integer ix, .Integer k].map CekValue.VCon from rfl,
                evalBuiltin_consts _ _ rfl]
              dsimp [evalBuiltinConst]
              rw [if_pos (by simp [hix_ok, hk_ok]), Int.add_comm]
              rfl
            have hsum_ok := cIntegerOk_add_of_64 sv ix k hix_E hk
            refine ⟨i, ix, hi, hwx, hix_ok, hix_E, hsum_ok, ?_⟩
            refine reaches_trans (reaches_of_steps 2 rfl) ?_
            refine reaches_trans (halts_on_stack hadd_halts _) ?_
            refine reaches_trans (reaches_of_steps 1 rfl) ?_
            refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
            refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
            refine reaches_trans (halts_on_stack (halts_var_of_lookup hwx) _) ?_
            exact builtin_final_reaches (ea := .one .argV) rfl rfl hev
          · cases hm
        | _ => simp [matchVarPlusIntLit] at hm
      | _ => simp [matchVarPlusIntLit] at hm
    | _ => simp [matchVarPlusIntLit] at hm
  | _ => simp [matchVarPlusIntLit] at hm

private theorem binary_cmp_var_offset_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {cmp left right : Expr} {bfn : BuiltinFun} {x y : VarId} {k : Int} {res : Bool}
    (hcmp : resolveHead 64 Γ cmp = .Builtin bfn)
    (hea : expectedArgs bfn = .more .argV (.one .argV))
    (hxy : (x == y) = true) (hk : k.natAbs < 2 ^ 64)
    (hbounded : boundedIntVal 64 Γ (.Var x) = true)
    (hoff : (matchVarPlusIntLit Γ left = some (x, k) ∧ right = .Var y) ∨
            (left = .Var y ∧ matchVarPlusIntLit Γ right = some (x, k)))
    (hev : ∀ ix : Int, cIntegerOk sv ix = true → cIntegerOk sv (ix + k) = true →
      (matchVarPlusIntLit Γ left = some (x, k) →
        evalBuiltin bfn [.VCon (.Integer ix), .VCon (.Integer (ix + k))] = some (.VCon (.Bool res))) ∧
      (matchVarPlusIntLit Γ right = some (x, k) →
        evalBuiltin bfn [.VCon (.Integer (ix + k)), .VCon (.Integer ix)] = some (.VCon (.Bool res)))) :
    FactRel G PF Γ (.App (.App cmp left) right) (boolLitExpr res) := by
  intro env tm hG hd _ _ _ hlow
  obtain ⟨tapp, tr, htapp, htr, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tcmp, tl, htcmp, htl, rfl⟩ := lowerTotalExpr_app_some htapp
  refine ⟨.Constant (.Bool res, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  have hcmp_halts := resolveHead_forced_halts 64 Γ cmp hcmp (b := bfn)
    (rem := .more .argV (.one .argV)) (by simp [forcedBuiltin, hea])
    (hF.mono PF_produces) hd htcmp
  rcases hoff with ⟨hm, rfl⟩ | ⟨rfl, hm⟩
  · obtain ⟨i, ix, hi, hlook, hix_ok, _, hsum_ok, hl_halts⟩ :=
      matchVarPlusIntLit_halts hm hk hbounded hF hd hws htl
    rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hi] at htr; cases htr
    have hr_halts : Halts ρ (.Var (i + 1)) (.VCon (.Integer ix)) := halts_var_of_lookup hlook
    have hev' := (hev ix hix_ok hsum_ok).1 hm
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply tcmp tl) (.Var (i + 1))))
        (.ret π (.VCon (.Bool res))) := by
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hcmp_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hl_halts _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hr_halts _) ?_
      exact ret_builtin_final rfl rfl hev'
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · obtain ⟨i, ix, hi, hlook, hix_ok, _, hsum_ok, hr_halts⟩ :=
      matchVarPlusIntLit_halts hm hk hbounded hF hd hws htr
    rw [lowerTotalExpr_var, ← envLookupT_congr hxy, hi] at htl; cases htl
    have hl_halts : Halts ρ (.Var (i + 1)) (.VCon (.Integer ix)) := halts_var_of_lookup hlook
    have hev' := (hev ix hix_ok hsum_ok).2 hm
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply tcmp (.Var (i + 1))) tr))
        (.ret π (.VCon (.Bool res))) := by
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hcmp_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hl_halts _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hr_halts _) ?_
      exact ret_builtin_final rfl rfl hev'
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

private theorem eval_eqInt_offset_ne_zero (ix k : Int) (hk : k ≠ 0) :
    evalBuiltin .EqualsInteger [.VCon (.Integer ix), .VCon (.Integer (ix + k))] =
      some (.VCon (.Bool false)) ∧
    evalBuiltin .EqualsInteger [.VCon (.Integer (ix + k)), .VCon (.Integer ix)] =
      some (.VCon (.Bool false)) := by
  constructor
  · rw [show [CekValue.VCon (.Integer ix), CekValue.VCon (.Integer (ix + k))] =
        [Const.Integer ix, .Integer (ix + k)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have : (ix + k == ix) = false := by
      cases h : (ix + k == ix) with
      | false => rfl
      | true => have := beq_iff_eq.mp h; omega
    simp [this]
  · rw [show [CekValue.VCon (.Integer (ix + k)), CekValue.VCon (.Integer ix)] =
        [Const.Integer (ix + k), .Integer ix].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    have : (ix == ix + k) = false := by
      cases h : (ix == ix + k) with
      | false => rfl
      | true => have := beq_iff_eq.mp h; omega
    simp [this]

private theorem eval_ltInt_pos_offset (ix k : Int) (hk : 0 < k)
    (hix : cIntegerOk sv ix = true) (hsum : cIntegerOk sv (ix + k) = true) :
    evalBuiltin .LessThanInteger [.VCon (.Integer (ix + k)), .VCon (.Integer ix)] =
      some (.VCon (.Bool true)) ∧
    evalBuiltin .LessThanInteger [.VCon (.Integer ix), .VCon (.Integer (ix + k))] =
      some (.VCon (.Bool false)) := by
  constructor
  · rw [show [CekValue.VCon (.Integer (ix + k)), CekValue.VCon (.Integer ix)] =
        [Const.Integer (ix + k), .Integer ix].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hix, hsum])]
    have : ix < ix + k := by omega
    simp [this]
  · rw [show [CekValue.VCon (.Integer ix), CekValue.VCon (.Integer (ix + k))] =
        [Const.Integer ix, .Integer (ix + k)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hix, hsum])]
    have : ¬ (ix + k < ix) := by omega
    simp [this]

private theorem eval_leInt_nonneg_offset (ix k : Int) (hk : 0 ≤ k)
    (hix : cIntegerOk sv ix = true) (hsum : cIntegerOk sv (ix + k) = true) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer (ix + k)), .VCon (.Integer ix)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Integer (ix + k)), CekValue.VCon (.Integer ix)] =
      [Const.Integer (ix + k), .Integer ix].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hix, hsum])]
  have : ix ≤ ix + k := by omega
  simp [this]

theorem intOffsetCmpRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (intOffsetCmpRewrite Γ e) := by
  unfold intOffsetCmpRewrite
  split
  · rename_i cmp left right
    split
    · -- EqualsInteger
      rename_i hres
      split
      · rename_i x k y hml
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hxy, hkne⟩, hk64⟩, hbounded⟩ := hcond
          exact binary_cmp_var_offset_factRel hres rfl hxy hk64 hbounded (.inl ⟨hml, rfl⟩)
            (fun ix _ _ => ⟨fun _ => (eval_eqInt_offset_ne_zero ix k hkne).1,
              fun _ => (eval_eqInt_offset_ne_zero ix k hkne).2⟩)
        · exact FactRel.refl _ _ _ _
      · split
        · rename_i y x k hmr _
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hxy, hkne⟩, hk64⟩, hbounded⟩ := hcond
            exact binary_cmp_var_offset_factRel hres rfl hxy hk64 hbounded (.inr ⟨rfl, hmr⟩)
              (fun ix _ _ => ⟨fun _ => (eval_eqInt_offset_ne_zero ix k hkne).1,
                fun _ => (eval_eqInt_offset_ne_zero ix k hkne).2⟩)
          · exact FactRel.refl _ _ _ _
        · exact FactRel.refl _ _ _ _
    · -- LessThanInteger
      rename_i hres
      split
      · rename_i x y k hmr
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hxy, hkpos⟩, hk64⟩, hbounded⟩ := hcond
          rw [boundedIntVal_var_congr 64 Γ hxy] at hbounded
          exact binary_cmp_var_offset_factRel hres rfl (beq_varId_symm hxy) hk64 hbounded
            (.inr ⟨rfl, hmr⟩)
            (fun ix hix hsum => ⟨fun h => by simp [matchVarPlusIntLit] at h,
              fun _ => (eval_ltInt_pos_offset ix k hkpos hix hsum).1⟩)
        · exact FactRel.refl _ _ _ _
      · split
        · rename_i x k y hml _
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hxy, hkpos⟩, hk64⟩, hbounded⟩ := hcond
            exact binary_cmp_var_offset_factRel hres rfl hxy hk64 hbounded (.inl ⟨hml, rfl⟩)
              (fun ix hix hsum => ⟨fun _ => (eval_ltInt_pos_offset ix k hkpos hix hsum).2,
                fun h => by simp [matchVarPlusIntLit] at h⟩)
          · exact FactRel.refl _ _ _ _
        · exact FactRel.refl _ _ _ _
    · -- LessThanEqualsInteger
      rename_i hres
      split
      · rename_i x y k hmr
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hxy, hkge⟩, hk64⟩, hbounded⟩ := hcond
          rw [boundedIntVal_var_congr 64 Γ hxy] at hbounded
          exact binary_cmp_var_offset_factRel hres rfl (beq_varId_symm hxy) hk64 hbounded
            (.inr ⟨rfl, hmr⟩)
            (fun ix hix hsum => ⟨fun h => by simp [matchVarPlusIntLit] at h,
              fun _ => eval_leInt_nonneg_offset ix k hkge hix hsum⟩)
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Freshness preservation & combined walk `FactRel` -/

omit sv in
theorem boolLitExpr_fresh (avoid : List VarId) (b : Bool) :
    freshIn avoid (boolLitExpr b) = true := by
  simp [boolLitExpr, freshIn]

omit sv in
theorem negatedCmpRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (negatedCmpRewrite Γ e) = true := by
  unfold negatedCmpRewrite
  split
  · split
    · split
      · split
        · simp only [freshIn, freshInList, Bool.and_eq_true] at hf ⊢
          exact ⟨⟨trivial, hf.1.2⟩, hf.1.1.2⟩
        · exact hf
      · exact hf
    · exact hf
  · exact hf

omit sv in
theorem iteBoolRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (iteBoolRewrite Γ e) = true := by
  unfold iteBoolRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hf; exact hf.1.1.2
    · exact hf
  · split
    · simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1.1.2, by simp [freshInList, freshIn]⟩
    · exact hf
  · exact hf

omit sv in
theorem intOffsetCmpRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (intOffsetCmpRewrite Γ e) = true := by
  unfold intOffsetCmpRewrite
  split
  · split
    · split
      · split
        · exact boolLitExpr_fresh _ _
        · exact hf
      · split
        · split
          · exact boolLitExpr_fresh _ _
          · exact hf
        · exact hf
    · split
      · split
        · exact boolLitExpr_fresh _ _
        · exact hf
      · split
        · split
          · exact boolLitExpr_fresh _ _
          · exact hf
        · exact hf
    · split
      · split
        · exact boolLitExpr_fresh _ _
        · exact hf
      · exact hf
    · exact hf
  · exact hf

omit sv in
theorem comparisonNegationRewrite_fresh {Γ : List (VarId × Expr)} {e : Expr} {avoid : List VarId}
    (hf : freshIn avoid e = true) : freshIn avoid (comparisonNegationRewrite Γ e) = true :=
  intOffsetCmpRewrite_fresh (negatedCmpRewrite_fresh (iteBoolRewrite_fresh hf))

theorem comparisonNegationRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (comparisonNegationRewrite Γ e) :=
  ((iteBoolRewrite_factRel Γ e).trans (negatedCmpRewrite_factRel Γ _)
    (fun _ _ hf => iteBoolRewrite_fresh hf)).trans
    (intOffsetCmpRewrite_factRel Γ _)
    (fun _ _ hf => negatedCmpRewrite_fresh (iteBoolRewrite_fresh hf))

omit sv in
mutual
  theorem comparisonNegationWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (avoid : List VarId)
      (hf : freshIn avoid e = true) : freshIn avoid (comparisonNegationWalk Γ e) = true := by
    match e with
    | .Let bindings body =>
      rw [comparisonNegationWalk]
      exact comparisonNegationBindings_fresh body
        (fun Γ' avoid' hf' => comparisonNegationWalk_fresh body Γ' avoid' hf')
        bindings (fun b _ Γ' avoid' hf' => comparisonNegationWalk_fresh b.2.1 Γ' avoid' hf')
        Γ avoid hf
    | .Lam x b =>
      rw [comparisonNegationWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, comparisonNegationWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .Fix x b =>
      rw [comparisonNegationWalk]
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨hf.1, comparisonNegationWalk_fresh b Γ (x :: avoid) hf.2⟩
    | .App f a =>
      rw [comparisonNegationWalk]
      apply comparisonNegationRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      exact ⟨comparisonNegationWalk_fresh f Γ avoid hf.1,
        comparisonNegationWalk_fresh a Γ avoid hf.2⟩
    | .Force b =>
      rw [comparisonNegationWalk]
      simp only [freshIn] at hf ⊢
      exact comparisonNegationWalk_fresh b Γ avoid hf
    | .Delay b =>
      rw [comparisonNegationWalk]
      simp only [freshIn] at hf ⊢
      exact comparisonNegationWalk_fresh b Γ avoid hf
    | .Constr tag fields =>
      rw [comparisonNegationWalk]
      simp only [freshIn] at hf ⊢
      rw [freshInList_iff] at hf ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact comparisonNegationWalk_fresh c Γ avoid (hf c hc)
    | .Case scrut alts =>
      rw [comparisonNegationWalk]
      apply comparisonNegationRewrite_fresh
      simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨comparisonNegationWalk_fresh scrut Γ avoid hf.1, ?_⟩
      have hf2 := hf.2
      rw [freshInList_iff] at hf2 ⊢
      intro y hy
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact comparisonNegationWalk_fresh c Γ avoid (hf2 c hc)
    | .Var _ | .Lit _ | .Builtin _ | .Error =>
      rw [comparisonNegationWalk]; exact hf
  termination_by exprSize e
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

  theorem comparisonNegationBindings_fresh (body : Expr)
      (hb : ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
        freshIn avoid body = true → freshIn avoid (comparisonNegationWalk Γ body) = true) :
      ∀ (bindings : List (VarId × Expr × Bool)),
        (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid b.2.1 = true → freshIn avoid (comparisonNegationWalk Γ b.2.1) = true) →
        ∀ (Γ : List (VarId × Expr)) (avoid : List VarId),
          freshIn avoid (.Let bindings body) = true →
          freshIn avoid (.Let (comparisonNegationBindings Γ bindings).1
            (comparisonNegationWalk (comparisonNegationBindings Γ bindings).2 body)) = true
    | [], _, Γ, avoid, hf => by
      rw [comparisonNegationBindings]
      rw [freshIn_let_nil] at hf ⊢
      exact hb Γ avoid hf
    | (x, r, er) :: rest, hr, Γ, avoid, hf => by
      rw [comparisonNegationBindings]
      simp only []
      rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
      simp only [Bool.and_eq_true] at hf ⊢
      obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
      exact ⟨⟨hr _ (.head _) Γ avoid hfr, hxe⟩,
        comparisonNegationBindings_fresh body hb rest (fun b hb' => hr b (.tail _ hb'))
          ((x, comparisonNegationWalk Γ r) :: Γ) (x :: avoid) hfrest⟩
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)
end

theorem comparisonNegationBindings_factRel (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (fun _ => True) PF Γ body (comparisonNegationWalk Γ body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ b.2.1 (comparisonNegationWalk Γ b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (comparisonNegationBindings Γ bindings).1
            (comparisonNegationWalk (comparisonNegationBindings Γ bindings).2 body))
  | [], _, Γ => by
    rw [comparisonNegationBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hr, Γ => by
    rw [comparisonNegationBindings]
    simp only []
    have ih := comparisonNegationBindings_factRel body hb rest (fun b hb' => hr b (.tail _ hb'))
      ((x, comparisonNegationWalk Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (comparisonNegationWalk Γ r) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, comparisonNegationWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem comparisonNegationWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) PF Γ e (comparisonNegationWalk Γ e) := by
  match e with
  | .Let bindings body =>
    rw [comparisonNegationWalk]
    exact comparisonNegationBindings_factRel body
      (fun Γ' => comparisonNegationWalk_factRel body Γ')
      bindings (fun b _ Γ' => comparisonNegationWalk_factRel b.2.1 Γ') Γ
  | .Lam x b =>
    rw [comparisonNegationWalk]
    exact (comparisonNegationWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [comparisonNegationWalk]
    cases b with
    | Lam x inner =>
      rw [comparisonNegationWalk]
      exact (comparisonNegationWalk_factRel inner Γ).fix_lam trivial trivial (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [comparisonNegationWalk]
    refine ((comparisonNegationWalk_factRel f Γ).app (comparisonNegationWalk_factRel a Γ)).trans
      (comparisonNegationRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨comparisonNegationWalk_fresh f Γ env hf.1, comparisonNegationWalk_fresh a Γ env hf.2⟩
  | .Force b =>
    rw [comparisonNegationWalk]
    exact (comparisonNegationWalk_factRel b Γ).force
  | .Delay b =>
    rw [comparisonNegationWalk]
    exact (comparisonNegationWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [comparisonNegationWalk]
    exact FactRel.constr
      (listRel_attach_map fields _ fun c _ => comparisonNegationWalk_factRel c Γ)
  | .Case scrut alts =>
    rw [comparisonNegationWalk]
    have ihalts : ∀ c ∈ alts, FactRel (fun _ => True) PF Γ c (comparisonNegationWalk Γ c) :=
      fun c _ => comparisonNegationWalk_factRel c Γ
    refine (FactRel.case (comparisonNegationWalk_factRel scrut Γ)
      (listRel_attach_map alts _ ihalts)).trans (comparisonNegationRewrite_factRel _ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨comparisonNegationWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact comparisonNegationWalk_fresh c Γ env (hf2 c hc)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [comparisonNegationWalk]; exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ComparisonNegation

namespace Moist.Verified.ComparisonNegation

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.ComparisonNegation

/-- M35 (`simplifyComparisonNegation`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyComparisonNegation_refines (e : Expr) :
    MIRCtxRefines e (simplifyComparisonNegation e) := by
  unfold simplifyComparisonNegation
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (comparisonNegationWalk_factRel _ [])
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ComparisonNegation
