import Moist.MIR.Optimize.Advanced.Commutative
import Moist.Verified.AdvancedTraversal
import Moist.Verified.AdvancedRefinement

variable [sv : Moist.CEK.SemVariant]

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Plutus.Term Moist.CEK
open Moist.Verified.Contextual Moist.Verified.AdvancedRedexes

omit sv in
private theorem commutative_expectedArgs {b : BuiltinFun} (hb : isCommutativeBuiltin b = true) :
    expectedArgs b = .more .argV (.one .argV) := by
  cases b <;> first | contradiction | rfl

omit sv in
private theorem int_beq_symm (a b : Int) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

omit sv in
private theorem string_beq_symm (a b : String) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

omit sv in
private theorem bs_beq_symm (a b : ByteArray) : (a == b) = (b == a) := by
  show (a.data == b.data) = (b.data == a.data)
  by_cases h : a.data = b.data
  · rw [h]
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

omit sv in
mutual
  private theorem eqData_symm : ∀ (a b : Moist.Plutus.Data),
      Moist.Plutus.eqData a b = Moist.Plutus.eqData b a
    | .Constr i1 l1, .Constr i2 l2 => by
      simp only [Moist.Plutus.eqData, int_beq_symm i1 i2, eqDataList_symm l1 l2]
    | .Map m1, .Map m2 => by
      simp only [Moist.Plutus.eqData]
      exact eqDataMap_symm m1 m2
    | .List l1, .List l2 => by
      simp only [Moist.Plutus.eqData]
      exact eqDataList_symm l1 l2
    | .I i1, .I i2 => by
      simp only [Moist.Plutus.eqData, int_beq_symm i1 i2]
    | .B b1, .B b2 => by
      simp only [Moist.Plutus.eqData, bs_beq_symm b1 b2]
    | .Constr _ _, .Map _ | .Constr _ _, .List _ | .Constr _ _, .I _ | .Constr _ _, .B _
    | .Map _, .Constr _ _ | .Map _, .List _ | .Map _, .I _ | .Map _, .B _
    | .List _, .Constr _ _ | .List _, .Map _ | .List _, .I _ | .List _, .B _
    | .I _, .Constr _ _ | .I _, .Map _ | .I _, .List _ | .I _, .B _
    | .B _, .Constr _ _ | .B _, .Map _ | .B _, .List _ | .B _, .I _ => rfl

  private theorem eqDataList_symm : ∀ (l1 l2 : List Moist.Plutus.Data),
      Moist.Plutus.eqDataList l1 l2 = Moist.Plutus.eqDataList l2 l1
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | x :: xs, y :: ys => by
      simp only [Moist.Plutus.eqDataList]
      rw [eqData_symm x y, eqDataList_symm xs ys]

  private theorem eqDataMap_symm : ∀ (m1 m2 : List (Moist.Plutus.Data × Moist.Plutus.Data)),
      Moist.Plutus.eqDataMap m1 m2 = Moist.Plutus.eqDataMap m2 m1
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | (k1, v1) :: xs, (k2, v2) :: ys => by
      simp only [Moist.Plutus.eqDataMap]
      rw [eqData_symm k1 k2, eqData_symm v1 v2, eqDataMap_symm xs ys]
end

private theorem evalBuiltinConst_comm (b : BuiltinFun) (hb : isCommutativeBuiltin b = true)
    (c₁ c₂ : Const) :
    evalBuiltinConst b [c₂, c₁] = evalBuiltinConst b [c₁, c₂] := by
  cases b <;> simp only [isCommutativeBuiltin] at hb <;> try contradiction
  · cases c₁ with
    | Integer i₁ =>
      cases c₂ with
      | Integer i₂ =>
        change (if cIntegerOk sv i₁ && cIntegerOk sv i₂ then some (Const.Integer (i₁ + i₂)) else none) =
          (if cIntegerOk sv i₂ && cIntegerOk sv i₁ then some (Const.Integer (i₂ + i₁)) else none)
        rw [Bool.and_comm, Int.add_comm]
      | _ => rfl
    | _ => cases c₂ <;> rfl
  · cases c₁ with
    | Integer i₁ =>
      cases c₂ with
      | Integer i₂ =>
        change (if cIntegerOk sv i₁ && cIntegerOk sv i₂ then some (Const.Integer (i₁ * i₂)) else none) =
          (if cIntegerOk sv i₂ && cIntegerOk sv i₁ then some (Const.Integer (i₂ * i₁)) else none)
        rw [Bool.and_comm, Int.mul_comm]
      | _ => rfl
    | _ => cases c₂ <;> rfl
  · cases c₁ with
    | Integer i₁ =>
      cases c₂ with
      | Integer i₂ =>
        change some (Const.Bool (i₁ == i₂)) = some (Const.Bool (i₂ == i₁))
        rw [int_beq_symm]
      | _ => rfl
    | _ => cases c₂ <;> rfl
  · cases c₁ with
    | ByteString bs₁ =>
      cases c₂ with
      | ByteString bs₂ =>
        change (if cByteStringOk sv bs₁ && cByteStringOk sv bs₂ then some (Const.Bool (bs₁ == bs₂)) else none) =
          (if cByteStringOk sv bs₂ && cByteStringOk sv bs₁ then some (Const.Bool (bs₂ == bs₁)) else none)
        rw [Bool.and_comm, bs_beq_symm]
      | _ => rfl
    | _ => cases c₂ <;> rfl
  · cases c₁ with
    | String s₁ =>
      cases c₂ with
      | String s₂ =>
        change some (Const.Bool (s₁ == s₂)) = some (Const.Bool (s₂ == s₁))
        rw [string_beq_symm]
      | _ => rfl
    | _ => cases c₂ <;> rfl
  · cases c₁ with
    | Data d₁ =>
      cases c₂ with
      | Data d₂ =>
        change some (Const.Bool (d₁ == d₂)) = some (Const.Bool (d₂ == d₁))
        have hbeq : (d₁ == d₂) = (d₂ == d₁) := eqData_symm d₁ d₂
        rw [hbeq]
      | _ => rfl
    | _ => cases c₂ <;> rfl

private theorem evalBuiltin_comm (b : BuiltinFun) (hb : isCommutativeBuiltin b = true)
    (v₁ v₂ : CekValue) :
    evalBuiltin b [v₂, v₁] = evalBuiltin b [v₁, v₂] := by
  have hnot : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
    cases b <;> simp_all [isCommutativeBuiltin]
  cases v₁ with
  | VCon c₁ =>
    cases v₂ with
    | VCon c₂ =>
      have hp₁ : evalBuiltinPassThrough b ([c₂, c₁].map CekValue.VCon) = none :=
        evalBuiltinPassThrough_none_of_not_passthrough b _ hnot
      have hp₂ : evalBuiltinPassThrough b ([c₁, c₂].map CekValue.VCon) = none :=
        evalBuiltinPassThrough_none_of_not_passthrough b _ hnot
      change evalBuiltin b ([c₂, c₁].map CekValue.VCon) =
        evalBuiltin b ([c₁, c₂].map CekValue.VCon)
      rw [evalBuiltin_consts b [c₂, c₁] hp₁, evalBuiltin_consts b [c₁, c₂] hp₂,
        evalBuiltinConst_comm b hb c₁ c₂]
    | VLam _ _ | VBuiltin _ _ _ | VDelay _ _ | VConstr _ _ =>
      simp only [evalBuiltin, evalBuiltinPassThrough_none_of_not_passthrough b _ hnot,
        extractConsts, Option.bind_eq_bind, Option.bind_none]
  | VLam _ _ | VBuiltin _ _ _ | VDelay _ _ | VConstr _ _ =>
    cases v₂ with
    | VCon _ | VLam _ _ | VBuiltin _ _ _ | VDelay _ _ | VConstr _ _ =>
      simp only [evalBuiltin, evalBuiltinPassThrough_none_of_not_passthrough b _ hnot,
        extractConsts, Option.bind_eq_bind, Option.bind_none]

omit sv in
private def isTermAtom : Term → Bool
  | .Var _ | .Constant _ | .Builtin _ => true
  | _ => false

omit sv in
private def evalTermAtom (ρ : CekEnv) : Term → Option CekValue
  | .Var n => ρ.lookup n
  | .Constant (c, _) => some (.VCon c)
  | .Builtin b => some (.VBuiltin b [] (expectedArgs b))
  | _ => none

omit sv in
private theorem lowerTotalExpr_isTermAtom {env : List VarId} {e : Expr} {t : Term}
    (hatom : e.isAtom = true) (hlow : lowerTotalExpr env e = some t) :
    isTermAtom t = true := by
  cases e <;> simp only [Expr.isAtom] at hatom <;> try contradiction
  · simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
    split at hlow
    · injection hlow with hlow; subst hlow; rfl
    · contradiction
  · rename_i lit
    obtain ⟨c, ty⟩ := lit
    simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
    injection hlow with hlow; subst hlow; rfl
  · simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
    injection hlow with hlow; subst hlow; rfl

private theorem advance_apply_builtin2 (b : BuiltinFun) (hb : isCommutativeBuiltin b = true)
    (tl tr : Term) (htl : isTermAtom tl = true) (htr : isTermAtom tr = true)
    (ρ : CekEnv) (s : Stack) :
    advance 9 (.compute s ρ (.Apply (.Apply (.Builtin b) tl) tr)) =
      match evalTermAtom ρ tl, evalTermAtom ρ tr with
      | some vl, some vr =>
        match evalBuiltin b [vr, vl] with
        | some v => .ret s v
        | none => .error
      | _, _ => .error := by
  have hsig : expectedArgs b = .more .argV (.one .argV) := commutative_expectedArgs hb
  cases tl with
  | Var nl =>
    cases hlookl : ρ.lookup nl with
    | none =>
      simp [advance, step, hlookl, evalTermAtom]
    | some vl =>
      cases tr with
      | Var nr =>
        cases hlookr : ρ.lookup nr with
        | none =>
          simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
            hlookl, hlookr, evalTermAtom]
        | some vr =>
          simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
            hlookl, hlookr, evalTermAtom]
          rfl
      | Constant cr =>
        obtain ⟨cr', tyr⟩ := cr
        simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
          hlookl, evalTermAtom]
        rfl
      | Builtin br =>
        simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
          hlookl, evalTermAtom]
        rfl
      | Lam _ _ | Apply _ _ | Delay _ | Force _ | Constr _ _ | Case _ _ | Error =>
        simp [isTermAtom] at htr
  | Constant cl =>
    obtain ⟨cl', tyl⟩ := cl
    cases tr with
    | Var nr =>
      cases hlookr : ρ.lookup nr with
      | none =>
        simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
          hlookr, evalTermAtom]
      | some vr =>
        simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
          hlookr, evalTermAtom]
        rfl
    | Constant cr =>
      obtain ⟨cr', tyr⟩ := cr
      simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail, evalTermAtom]
      rfl
    | Builtin br =>
      simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail, evalTermAtom]
      rfl
    | Lam _ _ | Apply _ _ | Delay _ | Force _ | Constr _ _ | Case _ _ | Error =>
      simp [isTermAtom] at htr
  | Builtin bl =>
    cases tr with
    | Var nr =>
      cases hlookr : ρ.lookup nr with
      | none =>
        simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
          hlookr, evalTermAtom]
      | some vr =>
        simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail,
          hlookr, evalTermAtom]
        rfl
    | Constant cr =>
      obtain ⟨cr', tyr⟩ := cr
      simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail, evalTermAtom]
      rfl
    | Builtin br =>
      simp [advance, step, hsig, ExpectedArgs.head, ExpectedArgs.tail, evalTermAtom]
      rfl
    | Lam _ _ | Apply _ _ | Delay _ | Force _ | Constr _ _ | Case _ _ | Error =>
      simp [isTermAtom] at htr
  | Lam _ _ | Apply _ _ | Delay _ | Force _ | Constr _ _ | Case _ _ | Error =>
    simp [isTermAtom] at htl

private theorem commutative_apply_ctxRefines (depth : Nat) (b : BuiltinFun)
    (hb : isCommutativeBuiltin b = true) (tl tr : Term)
    (htl : isTermAtom tl = true) (htr : isTermAtom tr = true)
    (cl : Moist.Verified.closedAt depth tl = true)
    (cr : Moist.Verified.closedAt depth tr = true) :
    Moist.Verified.Contextual.CtxRefines
      (.Apply (.Apply (.Builtin b) tl) tr)
      (.Apply (.Apply (.Builtin b) tr) tl) := by
  apply AdvancedRefinement.contextual_of_uniform_join (depth := depth)
  · simp [Moist.Verified.closedAt, cl, cr]
  · intro scope hclosed
    simpa [Moist.Verified.closedAt, Bool.and_comm, Bool.and_assoc] using hclosed
  · intro environment stack
    refine ⟨9, 9, ?_⟩
    rw [advance_apply_builtin2 b hb tl tr htl htr environment stack,
      advance_apply_builtin2 b hb tr tl htr htl environment stack]
    cases evalTermAtom environment tl with
    | none =>
      cases evalTermAtom environment tr <;> rfl
    | some vl =>
      cases evalTermAtom environment tr with
      | none => rfl
      | some vr =>
        dsimp only
        rw [evalBuiltin_comm b hb vl vr]

theorem swapCommutativeArgs_refines (b : BuiltinFun) (hb : isCommutativeBuiltin b = true)
    (left right : Expr) (hl : left.isAtom = true) (hr : right.isAtom = true) :
    MIRCtxRefines
      (.App (.App (.Builtin b) left) right)
      (.App (.App (.Builtin b) right) left) := by
  intro env
  rw [lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app]
  have hbuiltin : lowerTotalExpr env (.Builtin b) = some (.Builtin b) := by
    simp only [lowerTotalExpr, Moist.MIR.expandFix, Moist.MIR.lowerTotal]
  rw [hbuiltin]
  cases hleft : lowerTotalExpr env left with
  | none =>
    cases hright : lowerTotalExpr env right <;> simp [Option.bind_eq_bind]
  | some tl =>
    cases hright : lowerTotalExpr env right with
    | none => simp [Option.bind_eq_bind]
    | some tr =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      refine ⟨fun _ => rfl, ?_⟩
      exact commutative_apply_ctxRefines env.length b hb tl tr
        (lowerTotalExpr_isTermAtom hl hleft)
        (lowerTotalExpr_isTermAtom hr hright)
        (lowerTotalExpr_closedAt hleft)
        (lowerTotalExpr_closedAt hright)

theorem commutativeRoot_refines (e : Expr) : MIRCtxRefines e (commutativeRoot e) := by
  cases e with
  | App fn right =>
    cases fn with
    | App head left =>
      cases head with
      | Builtin b =>
        dsimp only [commutativeRoot]
        split
        · rename_i hguard
          simp only [Bool.and_eq_true] at hguard
          exact swapCommutativeArgs_refines b hguard.1.1.1 left right hguard.1.1.2 hguard.1.2
        · exact mirCtxRefines_refl _
      | _ => exact mirCtxRefines_refl _
    | _ => exact mirCtxRefines_refl _
  | _ => exact mirCtxRefines_refl _

theorem canonicalizeCommutative_refines (e : Expr) :
    MIRCtxRefines e (canonicalizeCommutative e) :=
  rewriteBottomUp_refines commutativeRoot commutativeRoot_refines
    (fun _ _ => rfl) (Moist.MIR.exprSize e) e

end Moist.Verified.MIR
