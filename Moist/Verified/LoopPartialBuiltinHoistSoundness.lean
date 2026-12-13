import Moist.MIR.Optimize.Advanced.LoopPartialBuiltinHoist
import Moist.Verified.AdvancedTraversal
import Moist.Verified.AdvancedRefinement
import Moist.Verified.MIR.Hoist
import Moist.Verified.StaticArgumentsSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of `hoistLoopPartialBuiltins`

Proves `Moist.Verified.LoopPartialBuiltinHoist.hoistLoopPartialBuiltins_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (hoistLoopPartialBuiltins e)`
for every `SemVariant` (`C` and `E`), with zero `sorry`, zero `partial def`, and
standard Lean axioms only.
-/

namespace Moist.Verified.LoopPartialBuiltinHoist

open Moist.CEK
open Moist.Plutus.Term
open Moist.MIR
open Moist.MIR.Advanced
open Moist.MIR.Advanced.LoopPartialBuiltinHoist
open Moist.Verified (closedAt closedAtList)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual
open Moist.Verified.Contextual.SoundnessRefines
open Moist.Verified.Contextual.Guarded
open Moist.Verified.FundamentalRefines
open Moist.Verified.MIR
open Moist.Verified.MIR.StaticArguments (envLookupT_append lookup_none_of_avoid beq_false_of_uid)

/-! ## Part 1: Loop arithmetic and comparison canonicalization -/

private theorem cIntegerOk_of_lt_2_60 (c : Int) (hc : c.natAbs < 2 ^ 60) :
    cIntegerOk sv c = true := by
  have hlt : c.natAbs < 2 ^ 64 := Nat.lt_trans hc (by decide)
  exact Moist.CEK.cIntegerOk_of_natAbs_lt sv c hlt

private theorem cIntegerOk_neg_of_lt_2_60 (c : Int) (hc : c.natAbs < 2 ^ 60) :
    cIntegerOk sv (-c) = true := by
  have hlt : (-c).natAbs < 2 ^ 64 := by simpa [Int.natAbs_neg] using Nat.lt_trans hc (by decide)
  exact Moist.CEK.cIntegerOk_of_natAbs_lt sv (-c) hlt

private theorem valueRel_vcon_eq {k : Nat} {v₁ v₂ : CekValue}
    (hv : ValueRel Guard.trivial k v₁ v₂) :
    (∃ d, v₁ = .VCon d ∧ v₂ = .VCon d) ∨
      ((∀ d, v₁ ≠ .VCon d) ∧ (∀ d, v₂ ≠ .VCon d)) := by
  cases v₁ with
  | VCon d =>
    cases v₂ <;> cases k <;> simp only [ValueRel] at hv
    · subst hv; exact .inl ⟨d, rfl, rfl⟩
    · subst hv; exact .inl ⟨d, rfl, rfl⟩
  | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
    right
    refine ⟨(fun _ h => by cases h), fun d h => ?_⟩
    subst h; cases k <;> simp only [ValueRel] at hv

private theorem evalBuiltin_none_of_not_vcon {b : BuiltinFun}
    (hp : ∀ args, evalBuiltinPassThrough b args = none)
    {v₁ v₂ : CekValue} (hn : ∀ d, v₂ ≠ .VCon d) :
    evalBuiltin b [v₁, v₂] = none := by
  unfold evalBuiltin
  rw [hp]
  cases v₁ <;> cases v₂ <;> simp [extractConsts] at *

private theorem evalBuiltin_none_of_not_vcon_left {b : BuiltinFun}
    (hp : ∀ args, evalBuiltinPassThrough b args = none)
    {v₁ v₂ : CekValue} (hn : ∀ d, v₁ ≠ .VCon d) :
    evalBuiltin b [v₁, v₂] = none := by
  unfold evalBuiltin
  rw [hp]
  cases v₁ <;> cases v₂ <;> simp [extractConsts] at *

private theorem evalBuiltin_two_vcon {b : BuiltinFun}
    (hp : ∀ args, evalBuiltinPassThrough b args = none) (x y : Const) :
    evalBuiltin b [.VCon x, .VCon y] = (evalBuiltinConst b [x, y]).map .VCon := by
  simp only [evalBuiltin, hp]
  change (match evalBuiltinConst b [x, y] with
    | some c => some (CekValue.VCon c) | none => none) = _
  cases evalBuiltinConst b [x, y] <;> rfl

private theorem mirCtxRefines_binary_leftLit_comm
    (b₁ b₂ : BuiltinFun) (c₁ c₂ : Const) (ty : BuiltinType) (x : Expr)
    (hb₁ : expectedArgs b₁ = .more .argV (.one .argV))
    (hb₂ : expectedArgs b₂ = .more .argV (.one .argV))
    (hp₁ : ∀ args, evalBuiltinPassThrough b₁ args = none)
    (hp₂ : ∀ args, evalBuiltinPassThrough b₂ args = none)
    (heval : ∀ d, evalBuiltinConst b₁ [c₁, d] = evalBuiltinConst b₂ [d, c₂]) :
    MIRCtxRefines
      (.App (.App (.Builtin b₁) x) (.Lit (c₁, ty)))
      (.App (.App (.Builtin b₂) (.Lit (c₂, ty))) x) := by
  intro env
  rw [lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app, lowerTotalExpr_app]
  simp only [lowerTotalExpr, expandFix, lowerTotal, Option.bind_eq_bind, Option.bind_some]
  cases hx : lowerTotal env (expandFix x) with
  | none =>
    simp only [Option.bind_none]
    exact ⟨fun h => absurd h (by simp), trivial⟩
  | some tx =>
    simp only [Option.bind_some, Option.isSome_some]
    refine ⟨fun _ => trivial, ?_⟩
    have hx' : lowerTotalExpr env x = some tx := hx
    have hclx := lowerTotalExpr_closedAt hx'
    refine ctxRefines_of_openRefines (d := env.length) (fun k hk => ?_) ?_
    · simp only [closedAt, Bool.and_eq_true, Bool.and_true] at hk ⊢; exact hk
    · intro k j hkj ρ₁ ρ₂ henv i hi σ₁ σ₂ hσ
      let π₁ := Frame.funV (.VBuiltin b₁ [] (.more .argV (.one .argV))) ::
        .arg (.Constant (c₁, ty)) ρ₁ :: σ₁
      let π₂ := Frame.funV (.VBuiltin b₂ [.VCon c₂] (.one .argV)) :: σ₂
      have hsrc4 : steps 4 (.compute σ₁ ρ₁ (.Apply (.Apply (.Builtin b₁) tx) (.Constant (c₁, ty)))) =
          .compute π₁ ρ₁ tx := by simp [steps, step, hb₁, π₁]
      have htgt7 : steps 7 (.compute σ₂ ρ₂ (.Apply (.Apply (.Builtin b₂) (.Constant (c₂, ty))) tx)) =
          .compute π₂ ρ₂ tx := by simp [steps, step, hb₂, ExpectedArgs.head, ExpectedArgs.tail, π₂]
      refine obsRefinesK_of_steps_left hsrc4 (obsRefinesK_of_steps_right htgt7 ?_)
      refine ftlr env.length tx hclx j j (Nat.le_refl _) ρ₁ ρ₂ henv i hi π₁ π₂ ?_
      refine stackRefK_iff_stackRel.mpr ⟨trivial, trivial, ?_⟩
      intro i' hi' v₁ v₂ hv _ _
      have hs₁ : steps 4 (.ret π₁ v₁) =
          (match evalBuiltin b₁ [.VCon c₁, v₁] with
            | some r => .ret σ₁ r
            | none => .error) := by
        simp [π₁, steps, step, ExpectedArgs.head, ExpectedArgs.tail]; rfl
      have hs₂ : steps 1 (.ret π₂ v₂) =
          (match evalBuiltin b₂ [v₂, .VCon c₂] with
            | some r => .ret σ₂ r
            | none => .error) := by
        simp [π₂, steps, step, ExpectedArgs.head, ExpectedArgs.tail]; rfl
      refine obsRefinesK_of_steps_left hs₁ (obsRefinesK_of_steps_right hs₂ ?_)
      rcases valueRel_vcon_eq hv with ⟨d, rfl, rfl⟩ | ⟨hn₁, hn₂⟩
      · rw [evalBuiltin_two_vcon hp₁, evalBuiltin_two_vcon hp₂, heval d]
        cases hres : (evalBuiltinConst b₂ [d, c₂]).map CekValue.VCon with
        | none => exact obsRefinesK_error i'
        | some res =>
          cases hc : evalBuiltinConst b₂ [d, c₂] with
          | none => simp [hc] at hres
          | some c =>
            simp only [hc, Option.map_some, Option.some.injEq] at hres
            subst hres
            exact (stackRefK_iff_stackRel.mp hσ).2.2 i' hi' (.VCon c) (.VCon c)
              (valueRel_vcon i' c) trivial trivial
      · rw [evalBuiltin_none_of_not_vcon hp₁ hn₁, evalBuiltin_none_of_not_vcon_left hp₂ hn₂]
        exact obsRefinesK_error i'

private theorem mirCtxRefines_case_cmp_flip
    (b₁ b₂ : BuiltinFun) (c : Const) (ty : BuiltinType) (x falseArm trueArm : Expr)
    (hb₁ : expectedArgs b₁ = .more .argV (.one .argV))
    (hb₂ : expectedArgs b₂ = .more .argV (.one .argV))
    (hp₁ : ∀ args, evalBuiltinPassThrough b₁ args = none)
    (hp₂ : ∀ args, evalBuiltinPassThrough b₂ args = none)
    (heval : ∀ d,
      (evalBuiltinConst b₁ [c, d] = none ∧ evalBuiltinConst b₂ [d, c] = none) ∨
      (∃ bv : Bool, evalBuiltinConst b₁ [c, d] = some (.Bool bv) ∧
        evalBuiltinConst b₂ [d, c] = some (.Bool (!bv)))) :
    MIRCtxRefines
      (.Case (.App (.App (.Builtin b₁) x) (.Lit (c, ty))) [falseArm, trueArm])
      (.Case (.App (.App (.Builtin b₂) (.Lit (c, ty))) x) [trueArm, falseArm]) := by
  intro env
  rw [lowerTotalExpr_case, lowerTotalExpr_case, lowerTotalExpr_app, lowerTotalExpr_app,
    lowerTotalExpr_app, lowerTotalExpr_app]
  simp only [lowerTotalExpr, expandFix, expandFixList, lowerTotal, lowerTotalList,
    Option.bind_eq_bind, Option.bind_some]
  cases hx : lowerTotal env (expandFix x) with
  | none =>
    simp only [Option.bind_none, Option.isSome_none]
    exact ⟨fun h => absurd h (by simp), trivial⟩
  | some tx =>
    cases hf : lowerTotal env (expandFix falseArm) with
    | none =>
      simp only [Option.bind_none]
      exact ⟨fun h => absurd h (by simp), trivial⟩
    | some tfa =>
      cases ht : lowerTotal env (expandFix trueArm) with
      | none =>
        simp only [Option.bind_none]
        exact ⟨fun h => absurd h (by simp), trivial⟩
      | some tta =>
        simp only [Option.bind_some, Option.isSome_some]
        refine ⟨fun _ => trivial, ?_⟩
        have hx' : lowerTotalExpr env x = some tx := hx
        have hf' : lowerTotalExpr env falseArm = some tfa := hf
        have ht' : lowerTotalExpr env trueArm = some tta := ht
        have hclx := lowerTotalExpr_closedAt hx'
        have hclf := lowerTotalExpr_closedAt hf'
        have hclt := lowerTotalExpr_closedAt ht'
        refine ctxRefines_of_openRefines (d := env.length) (fun k hk => ?_) ?_
        · simp only [closedAt, closedAtList, Bool.and_eq_true, Bool.and_true] at hk ⊢
          exact ⟨hk.1, hk.2.2, hk.2.1⟩
        · intro k j hkj ρ₁ ρ₂ henv i hi σ₁ σ₂ hσ
          let π₁ := Frame.funV (.VBuiltin b₁ [] (.more .argV (.one .argV))) ::
            .arg (.Constant (c, ty)) ρ₁ :: .caseScrutinee [tfa, tta] ρ₁ :: σ₁
          let π₂ := Frame.funV (.VBuiltin b₂ [.VCon c] (.one .argV)) ::
            .caseScrutinee [tta, tfa] ρ₂ :: σ₂
          have hsrc5 : steps 5
              (.compute σ₁ ρ₁ (.Case (.Apply (.Apply (.Builtin b₁) tx) (.Constant (c, ty))) [tfa, tta])) =
              .compute π₁ ρ₁ tx := by simp [steps, step, hb₁, π₁]
          have htgt8 : steps 8
              (.compute σ₂ ρ₂ (.Case (.Apply (.Apply (.Builtin b₂) (.Constant (c, ty))) tx) [tta, tfa])) =
              .compute π₂ ρ₂ tx := by simp [steps, step, hb₂, ExpectedArgs.head, ExpectedArgs.tail, π₂]
          refine obsRefinesK_of_steps_left hsrc5 (obsRefinesK_of_steps_right htgt8 ?_)
          refine ftlr env.length tx hclx j j (Nat.le_refl _) ρ₁ ρ₂ henv i hi π₁ π₂ ?_
          refine stackRefK_iff_stackRel.mpr ⟨trivial, trivial, ?_⟩
          intro i' hi' v₁ v₂ hv _ _
          have hs₁ : steps 4 (.ret π₁ v₁) =
              (match evalBuiltin b₁ [.VCon c, v₁] with
                | some r => .ret (.caseScrutinee [tfa, tta] ρ₁ :: σ₁) r
                | none => .error) := by
            simp [π₁, steps, step, ExpectedArgs.head, ExpectedArgs.tail]; rfl
          have hs₂ : steps 1 (.ret π₂ v₂) =
              (match evalBuiltin b₂ [v₂, .VCon c] with
                | some r => .ret (.caseScrutinee [tta, tfa] ρ₂ :: σ₂) r
                | none => .error) := by
            simp [π₂, steps, step, ExpectedArgs.head, ExpectedArgs.tail]; rfl
          refine obsRefinesK_of_steps_left hs₁ (obsRefinesK_of_steps_right hs₂ ?_)
          rcases valueRel_vcon_eq hv with ⟨d, rfl, rfl⟩ | ⟨hn₁, hn₂⟩
          · rw [evalBuiltin_two_vcon hp₁, evalBuiltin_two_vcon hp₂]
            rcases heval d with ⟨h1, h2⟩ | ⟨bv, h1, h2⟩
            · simp [h1, h2]; exact obsRefinesK_error i'
            · simp only [h1, h2, Option.map_some]
              have hσ' := stackRefK_mono hi' hσ
              have henv' := envRefinesK_mono (Nat.le_trans hi' hi) henv
              cases bv with
              | false =>
                have hl : steps 1 (.ret (.caseScrutinee [tfa, tta] ρ₁ :: σ₁) (.VCon (.Bool false))) =
                    .compute σ₁ ρ₁ tfa := by simp [steps, step, constToTagAndFields]
                have hr : steps 1 (.ret (.caseScrutinee [tta, tfa] ρ₂ :: σ₂) (.VCon (.Bool true))) =
                    .compute σ₂ ρ₂ tfa := by simp [steps, step, constToTagAndFields]
                exact obsRefinesK_of_steps_left hl (obsRefinesK_of_steps_right hr
                  (ftlr env.length tfa hclf i' i' (Nat.le_refl _) ρ₁ ρ₂
                    henv' i' (Nat.le_refl _) σ₁ σ₂ hσ'))
              | true =>
                have hl : steps 1 (.ret (.caseScrutinee [tfa, tta] ρ₁ :: σ₁) (.VCon (.Bool true))) =
                    .compute σ₁ ρ₁ tta := by simp [steps, step, constToTagAndFields]
                have hr : steps 1 (.ret (.caseScrutinee [tta, tfa] ρ₂ :: σ₂) (.VCon (.Bool false))) =
                    .compute σ₂ ρ₂ tta := by simp [steps, step, constToTagAndFields]
                exact obsRefinesK_of_steps_left hl (obsRefinesK_of_steps_right hr
                  (ftlr env.length tta hclt i' i' (Nat.le_refl _) ρ₁ ρ₂
                    henv' i' (Nat.le_refl _) σ₁ σ₂ hσ'))
          · rw [evalBuiltin_none_of_not_vcon hp₁ hn₁, evalBuiltin_none_of_not_vcon_left hp₂ hn₂]
            exact obsRefinesK_error i'

theorem canonAppRoot_refines (fn arg : Expr) :
    MIRCtxRefines (.App fn arg) (canonAppRoot fn arg) := by
  cases fn with
  | App f2 x =>
    cases f2 with
    | Builtin b =>
      cases arg with
      | Lit p =>
        rcases p with ⟨c, ty⟩
        cases c with
        | Integer k =>
          dsimp only [canonAppRoot]
          split
          · split
            · next hlt =>
              apply mirCtxRefines_binary_leftLit_comm .SubtractInteger .AddInteger (.Integer k)
                (.Integer (-k)) ty x rfl rfl (fun _ => rfl) (fun _ => rfl)
              intro d; cases d with
              | Integer a =>
                change (if cIntegerOk sv a && cIntegerOk sv k then some (Const.Integer (a - k)) else none) =
                  (if cIntegerOk sv (-k) && cIntegerOk sv a then some (Const.Integer (-k + a)) else none)
                rw [cIntegerOk_of_lt_2_60 k hlt, cIntegerOk_neg_of_lt_2_60 k hlt,
                  Bool.and_true, Bool.true_and]
                cases hc : cIntegerOk sv a <;> simp [Int.sub_eq_add_neg, Int.add_comm]
              | _ => rfl
            · exact mirCtxRefines_refl _
          · apply mirCtxRefines_binary_leftLit_comm .EqualsInteger .EqualsInteger (.Integer k)
              (.Integer k) ty x rfl rfl (fun _ => rfl) (fun _ => rfl)
            intro d; cases d with
            | Integer a =>
              change some (Const.Bool (a == k)) = some (Const.Bool (k == a))
              by_cases h : a = k <;> simp [h, beq_false_of_ne, Ne.symm]
            | _ => rfl
          · apply mirCtxRefines_binary_leftLit_comm .AddInteger .AddInteger (.Integer k) (.Integer k) ty x
              rfl rfl (fun _ => rfl) (fun _ => rfl)
            intro d; cases d with
            | Integer a =>
              change (if cIntegerOk sv a && cIntegerOk sv k then some (Const.Integer (a + k)) else none) =
                (if cIntegerOk sv k && cIntegerOk sv a then some (Const.Integer (k + a)) else none)
              rw [Bool.and_comm, Int.add_comm]
            | _ => rfl
          · apply mirCtxRefines_binary_leftLit_comm .MultiplyInteger .MultiplyInteger (.Integer k)
              (.Integer k) ty x rfl rfl (fun _ => rfl) (fun _ => rfl)
            intro d; cases d with
            | Integer a =>
              change (if cIntegerOk sv a && cIntegerOk sv k then some (Const.Integer (a * k)) else none) =
                (if cIntegerOk sv k && cIntegerOk sv a then some (Const.Integer (k * a)) else none)
              rw [Bool.and_comm, Int.mul_comm]
            | _ => rfl
          · exact mirCtxRefines_refl _
        | _ => exact mirCtxRefines_refl _
      | _ => exact mirCtxRefines_refl _
    | _ => exact mirCtxRefines_refl _
  | _ => exact mirCtxRefines_refl _

theorem canonCaseRoot_refines (scrut : Expr) (alts : List Expr) :
    MIRCtxRefines (.Case scrut alts) (canonCaseRoot scrut alts) := by
  cases scrut with
  | App f1 a1 =>
    cases f1 with
    | App f2 x =>
      cases f2 with
      | Builtin b =>
        cases a1 with
        | Lit p =>
          rcases p with ⟨c, ty⟩
          cases c with
          | Integer k =>
            rcases alts with _ | ⟨fa, _ | ⟨ta, _ | rest⟩⟩
            · exact mirCtxRefines_refl _
            · exact mirCtxRefines_refl _
            · dsimp only [canonCaseRoot]
              split
              · apply mirCtxRefines_case_cmp_flip .LessThanEqualsInteger .LessThanInteger (.Integer k)
                  ty x fa ta rfl rfl (fun _ => rfl) (fun _ => rfl)
                intro d; cases d with
                | Integer a =>
                  by_cases hok : (cIntegerOk sv a && cIntegerOk sv k) = true
                  · have hok' : (cIntegerOk sv k && cIntegerOk sv a) = true := by
                      rw [Bool.and_comm]; exact hok
                    refine .inr ⟨decide (a ≤ k), ?_, ?_⟩
                    · change (if cIntegerOk sv a && cIntegerOk sv k then some (Const.Bool (decide (a ≤ k))) else none) = _
                      simp [hok]
                    · change (if cIntegerOk sv k && cIntegerOk sv a then some (Const.Bool (decide (k < a))) else none) = _
                      have hflip : (!decide (a ≤ k)) = decide (k < a) := by
                        by_cases h : a ≤ k
                        · simp [h, Int.not_lt.mpr h]
                        · simp [h, Int.not_le.mp h]
                      simp [hok', hflip]
                  · have hok_f : (cIntegerOk sv a && cIntegerOk sv k) = false := Bool.eq_false_iff.mpr hok
                    have hok'_f : (cIntegerOk sv k && cIntegerOk sv a) = false := by
                      rw [Bool.and_comm]; exact hok_f
                    refine .inl ⟨?_, ?_⟩
                    · change (if cIntegerOk sv a && cIntegerOk sv k then some (Const.Bool (decide (a ≤ k))) else none) = none
                      simp [hok_f]
                    · change (if cIntegerOk sv k && cIntegerOk sv a then some (Const.Bool (decide (k < a))) else none) = none
                      simp [hok'_f]
                | _ => exact .inl ⟨rfl, rfl⟩
              · apply mirCtxRefines_case_cmp_flip .LessThanInteger .LessThanEqualsInteger (.Integer k)
                  ty x fa ta rfl rfl (fun _ => rfl) (fun _ => rfl)
                intro d; cases d with
                | Integer a =>
                  by_cases hok : (cIntegerOk sv a && cIntegerOk sv k) = true
                  · have hok' : (cIntegerOk sv k && cIntegerOk sv a) = true := by
                      rw [Bool.and_comm]; exact hok
                    refine .inr ⟨decide (a < k), ?_, ?_⟩
                    · change (if cIntegerOk sv a && cIntegerOk sv k then some (Const.Bool (decide (a < k))) else none) = _
                      simp [hok]
                    · change (if cIntegerOk sv k && cIntegerOk sv a then some (Const.Bool (decide (k ≤ a))) else none) = _
                      have hflip : (!decide (a < k)) = decide (k ≤ a) := by
                        by_cases h : a < k
                        · simp [h, Int.not_le.mpr h]
                        · simp [h, Int.not_lt.mp h]
                      simp [hok', hflip]
                  · have hok_f : (cIntegerOk sv a && cIntegerOk sv k) = false := Bool.eq_false_iff.mpr hok
                    have hok'_f : (cIntegerOk sv k && cIntegerOk sv a) = false := by
                      rw [Bool.and_comm]; exact hok_f
                    refine .inl ⟨?_, ?_⟩
                    · change (if cIntegerOk sv a && cIntegerOk sv k then some (Const.Bool (decide (a < k))) else none) = none
                      simp [hok_f]
                    · change (if cIntegerOk sv k && cIntegerOk sv a then some (Const.Bool (decide (k ≤ a))) else none) = none
                      simp [hok'_f]
                | _ => exact .inl ⟨rfl, rfl⟩
              · exact mirCtxRefines_refl _
            · exact mirCtxRefines_refl _
          | _ => exact mirCtxRefines_refl _
        | _ => exact mirCtxRefines_refl _
      | _ => exact mirCtxRefines_refl _
    | _ => exact mirCtxRefines_refl _
  | _ => exact mirCtxRefines_refl _

theorem canonArithRoot_refines (e : Expr) : MIRCtxRefines e (canonArithRoot e) := by
  cases e with
  | App fn arg => exact canonAppRoot_refines fn arg
  | Case scrut alts => exact canonCaseRoot_refines scrut alts
  | _ => exact mirCtxRefines_refl _

theorem canonicalizeLoopArith_refines (e : Expr) :
    MIRCtxRefines e (canonicalizeLoopArith e) := by
  unfold canonicalizeLoopArith
  apply rewriteBottomUp_refines
  · intro expr
    unfold canonicalizeLoopArithRoot
    cases expr with
    | Fix f body =>
      cases body with
      | Lam p inner =>
        simp only
        rw [rewriteBottomUp_complete]
        simp only [canonArithRoot, mapChildren]
        exact mirCtxRefines_fix_lam
          (rewriteBottomUp_refines canonArithRoot canonArithRoot_refines (fun _ _ => rfl) _ inner)
      | _ => exact mirCtxRefines_fix_nonlam_lhs (fun _ _ h => by cases h)
    | _ => exact mirCtxRefines_refl _
  · intro binder body; rfl

/-! ## Part 2: Hoisting closed value-first unary partial builtins out of `Fix` -/

private def partialExpectedArgs (b : BuiltinFun) : ExpectedArgs :=
  match expectedArgs b with
  | .more .argV rest => rest
  | other => other

omit sv in
private theorem hoistable_expectedArgs {b : BuiltinFun} (hb : isHoistablePartialBuiltin b = true) :
    expectedArgs b = .more .argV (partialExpectedArgs b) := by
  cases b <;> first | contradiction | rfl

/- UPLC relation: `ts` contains `.Apply (.Builtin b) (.Constant (c, ty))` at
    zero or more subterms where `tt` has `.Var (k + 1)` pointing to the hoisted
    `.VBuiltin b [.VCon c] ea` binding inserted at depth `k`. -/
mutual
  inductive PRel (b : BuiltinFun) (c : Const) (ea : ExpectedArgs) (d : Nat) :
      Nat → Term → Term → Prop where
    | varLow {k n : Nat} : n < k → PRel b c ea d k (.Var (n + 1)) (.Var (n + 1))
    | varHigh {k n : Nat} : k ≤ n → n < k + d → PRel b c ea d k (.Var (n + 1)) (.Var (n + 2))
    | partialApp {k : Nat} {ty : BuiltinType} :
        PRel b c ea d k (.Apply (.Builtin b) (.Constant (c, ty))) (.Var (k + 1))
    | constant {k : Nat} {x : Const × BuiltinType} :
        PRel b c ea d k (.Constant x) (.Constant x)
    | builtin {k : Nat} {bf : BuiltinFun} : PRel b c ea d k (.Builtin bf) (.Builtin bf)
    | error {k : Nat} : PRel b c ea d k .Error .Error
    | lam {k : Nat} {bs bt : Term} :
        PRel b c ea d (k + 1) bs bt → PRel b c ea d k (.Lam 0 bs) (.Lam 0 bt)
    | force {k : Nat} {ts tt : Term} :
        PRel b c ea d k ts tt → PRel b c ea d k (.Force ts) (.Force tt)
    | delay {k : Nat} {ts tt : Term} :
        PRel b c ea d k ts tt → PRel b c ea d k (.Delay ts) (.Delay tt)
    | apply {k : Nat} {fs ft as at' : Term} :
        PRel b c ea d k fs ft → PRel b c ea d k as at' →
        PRel b c ea d k (.Apply fs as) (.Apply ft at')
    | constr {k tag : Nat} {ls lt : List Term} :
        PRelList b c ea d k ls lt → PRel b c ea d k (.Constr tag ls) (.Constr tag lt)
    | case {k : Nat} {ss st : Term} {ls lt : List Term} :
        PRel b c ea d k ss st → PRelList b c ea d k ls lt →
        PRel b c ea d k (.Case ss ls) (.Case st lt)

  inductive PRelList (b : BuiltinFun) (c : Const) (ea : ExpectedArgs) (d : Nat) :
      Nat → List Term → List Term → Prop where
    | nil {k : Nat} : PRelList b c ea d k [] []
    | cons {k : Nat} {s t : Term} {ls lt : List Term} :
        PRel b c ea d k s t → PRelList b c ea d k ls lt →
        PRelList b c ea d k (s :: ls) (t :: lt)
end

omit sv in
mutual
  theorem PRel.closedAt {b : BuiltinFun} {c : Const} {ea : ExpectedArgs} {d k : Nat}
      {ts tt : Term} (h : PRel b c ea d k ts tt) :
      ∀ m, k ≤ m → closedAt m ts = true → closedAt (m + 1) tt = true := by
    intro m hm hcl
    cases h with
    | varLow hn =>
      simp only [closedAt, decide_eq_true_eq] at hcl ⊢; omega
    | varHigh _ _ =>
      simp only [closedAt, decide_eq_true_eq] at hcl ⊢; omega
    | partialApp =>
      simp only [closedAt, decide_eq_true_eq]; omega
    | constant | builtin | error => simp [closedAt]
    | lam hb =>
      simp only [closedAt] at hcl ⊢
      exact hb.closedAt (m + 1) (by omega) hcl
    | force ht | delay ht =>
      simp only [closedAt] at hcl ⊢; exact ht.closedAt m hm hcl
    | apply hf ha =>
      simp only [closedAt, Bool.and_eq_true] at hcl ⊢
      exact ⟨hf.closedAt m hm hcl.1, ha.closedAt m hm hcl.2⟩
    | constr hl =>
      simp only [closedAt] at hcl ⊢; exact hl.closedAt m hm hcl
    | case hs hl =>
      simp only [closedAt, Bool.and_eq_true] at hcl ⊢
      exact ⟨hs.closedAt m hm hcl.1, hl.closedAt m hm hcl.2⟩

  theorem PRelList.closedAt {b : BuiltinFun} {c : Const} {ea : ExpectedArgs} {d k : Nat}
      {ls lt : List Term} (h : PRelList b c ea d k ls lt) :
      ∀ m, k ≤ m → closedAtList m ls = true → closedAtList (m + 1) lt = true := by
    intro m hm hcl
    cases h with
    | nil => simp [closedAtList]
    | cons hh ht =>
      simp only [closedAtList, Bool.and_eq_true] at hcl ⊢
      exact ⟨hh.closedAt m hm hcl.1, ht.closedAt m hm hcl.2⟩
end

private def RelEnv (b : BuiltinFun) (c : Const) (ea : ExpectedArgs) (d k j : Nat)
    (ρ₁ ρ₂ : CekEnv) : Prop :=
  (∀ n < k, ∃ v₁ v₂, ρ₁.lookup (n + 1) = some v₁ ∧ ρ₂.lookup (n + 1) = some v₂ ∧
    ValueRel Guard.trivial j v₁ v₂) ∧
  ρ₂.lookup (k + 1) = some (.VBuiltin b [.VCon c] ea) ∧
  (∀ n, k ≤ n → n < k + d → ∃ v₁ v₂, ρ₁.lookup (n + 1) = some v₁ ∧ ρ₂.lookup (n + 2) = some v₂ ∧
    ValueRel Guard.trivial j v₁ v₂)

private theorem relEnv_mono {b : BuiltinFun} {c : Const} {ea : ExpectedArgs} {d k j j' : Nat}
    {ρ₁ ρ₂ : CekEnv} (hle : j' ≤ j) (h : RelEnv b c ea d k j ρ₁ ρ₂) :
    RelEnv b c ea d k j' ρ₁ ρ₂ :=
  ⟨fun n hn => let ⟨v₁, v₂, h₁, h₂, hv⟩ := h.1 n hn; ⟨v₁, v₂, h₁, h₂, valueRel_mono hle hv⟩,
   h.2.1,
   fun n h1 h2 => let ⟨v₁, v₂, h₁, h₂, hv⟩ := h.2.2 n h1 h2; ⟨v₁, v₂, h₁, h₂, valueRel_mono hle hv⟩⟩

private theorem relEnv_extend {b : BuiltinFun} {c : Const} {ea : ExpectedArgs} {d k j : Nat}
    {ρ₁ ρ₂ : CekEnv} {a₁ a₂ : CekValue}
    (h : RelEnv b c ea d k j ρ₁ ρ₂) (ha : ValueRel Guard.trivial j a₁ a₂) :
    RelEnv b c ea d (k + 1) j (ρ₁.extend a₁) (ρ₂.extend a₂) := by
  refine ⟨fun n hn => ?_, ?_, fun n h1 h2 => ?_⟩
  · cases n with
    | zero => exact ⟨a₁, a₂, rfl, rfl, ha⟩
    | succ m => exact h.1 m (by omega)
  · exact h.2.1
  · cases n with
    | zero => omega
    | succ m => exact h.2.2 m (by omega) (by omega)

private theorem relEnv_intro_zero {b : BuiltinFun} {c : Const} {ea : ExpectedArgs} {d j : Nat}
    {ρ₁ ρ₂ : CekEnv} (henv : EnvRefinesK j d ρ₁ ρ₂) :
    RelEnv b c ea d 0 j ρ₁ (ρ₂.extend (.VBuiltin b [.VCon c] ea)) := by
  refine ⟨fun _ h => absurd h (by omega), rfl, fun n _ hn => ?_⟩
  obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv (n + 1) (Nat.succ_pos n) (by omega)
  exact ⟨v₁, v₂, h₁, h₂, (valueRel_trivial j v₁ v₂).mpr hv⟩

private theorem valueRel_vbuiltin_self (b : BuiltinFun) (c : Const) (ea : ExpectedArgs) (i : Nat) :
    ValueRel Guard.trivial i (.VBuiltin b [.VCon c] ea) (.VBuiltin b [.VCon c] ea) :=
  valueRel_builtin ⟨valueRel_vcon i c, trivial⟩

private theorem prel_builtin_eval {b : BuiltinFun} {c : Const} {ea : ExpectedArgs}
    (hea : expectedArgs b = .more .argV ea) {k : Nat} {ty : BuiltinType}
    {ρ₁ ρ₂ : CekEnv} (hlu : ρ₂.lookup (k + 1) = some (.VBuiltin b [.VCon c] ea)) (j : Nat) :
    Eval Guard.trivial j ρ₁ ρ₂ (.Apply (.Builtin b) (.Constant (c, ty))) (.Var (k + 1)) := by
  intro i _ π₁ π₂ hπ _ _
  have hl : steps 5 (.compute π₁ ρ₁ (.Apply (.Builtin b) (.Constant (c, ty)))) =
      .ret π₁ (.VBuiltin b [.VCon c] ea) := by
    simp [steps, step, hea, ExpectedArgs.head, ExpectedArgs.tail]
  have hr : steps 1 (.compute π₂ ρ₂ (.Var (k + 1))) =
      .ret π₂ (.VBuiltin b [.VCon c] ea) := by simp [steps, step, hlu]
  refine obsRefinesK_of_steps_left hl (obsRefinesK_of_steps_right hr ?_)
  exact ret_obs (valueRel_vbuiltin_self b c ea i) trivial trivial hπ

mutual
  private theorem prel_eval {b : BuiltinFun} {c : Const} {ea : ExpectedArgs}
      (hea : expectedArgs b = .more .argV ea) {d : Nat} :
      ∀ {k : Nat} {ts tt : Term}, PRel b c ea d k ts tt →
        ∀ {j : Nat} {ρ₁ ρ₂ : CekEnv}, RelEnv b c ea d k j ρ₁ ρ₂ →
          Eval Guard.trivial j ρ₁ ρ₂ ts tt
    | k, _, _, .varLow hn, j, ρ₁, ρ₂, henv => by
      intro i hi π₁ π₂ hπ _ _
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.1 _ hn
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        refine obsRefinesK_of_step_compute (by
          simp only [step, h₁, h₂]
          exact ret_obs (valueRel_mono (by omega) hv) trivial trivial (stackRel_mono (by omega) hπ))
    | k, _, _, .varHigh hn1 hn2, j, ρ₁, ρ₂, henv => by
      intro i hi π₁ π₂ hπ _ _
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := henv.2.2 _ hn1 hn2
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        refine obsRefinesK_of_step_compute (by
          simp only [step, h₁, h₂]
          exact ret_obs (valueRel_mono (by omega) hv) trivial trivial (stackRel_mono (by omega) hπ))
    | k, _, _, .partialApp, j, ρ₁, ρ₂, henv =>
      prel_builtin_eval hea henv.2.1 j
    | k, _, _, .constant, j, ρ₁, ρ₂, _ => by
      intro i _ π₁ π₂ hπ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        exact obsRefinesK_of_step_compute
          (ret_obs (valueRel_vcon i' _) trivial trivial (stackRel_mono (by omega) hπ))
    | k, _, _, .builtin, j, ρ₁, ρ₂, _ => by
      intro i _ π₁ π₂ hπ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        exact obsRefinesK_of_step_compute
          (ret_obs (valueRel_builtin trivial) trivial trivial (stackRel_mono (by omega) hπ))
    | k, _, _, .error, j, ρ₁, ρ₂, _ => by
      intro i _ _ _ _ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' => exact obsRefinesK_of_step_compute (obsRefinesK_error i')
    | k, _, _, .lam hb, j, ρ₁, ρ₂, henv => by
      intro i hi π₁ π₂ hπ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        refine obsRefinesK_of_step_compute ?_
        refine ret_obs (valueRel_lam trivial trivial fun j' hj' a₁ a₂ ha _ _ => ?_)
          trivial trivial (stackRel_mono (by omega) hπ)
        exact prel_eval hea hb (relEnv_extend (relEnv_mono (by omega) henv) ha)
    | k, _, _, .delay ht, j, ρ₁, ρ₂, henv => by
      intro i hi π₁ π₂ hπ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        refine obsRefinesK_of_step_compute ?_
        refine ret_obs (valueRel_delay trivial trivial fun j' hj' => ?_)
          trivial trivial (stackRel_mono (by omega) hπ)
        exact prel_eval hea ht (relEnv_mono (by omega) henv)
    | k, _, _, .force ht, j, ρ₁, ρ₂, henv => by
      intro i hi π₁ π₂ hπ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        refine obsRefinesK_of_step_compute ?_
        exact prel_eval hea ht henv i' (by omega) (.force :: π₁) (.force :: π₂)
          (force_stackRel (stackRel_mono (by omega) hπ)) trivial trivial
    | k, _, _, .apply hf ha, j, ρ₁, ρ₂, henv => by
      intro i hi π₁ π₂ hπ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        refine obsRefinesK_of_step_compute ?_
        have hea_a : Eval Guard.trivial i' ρ₁ ρ₂ _ _ := eval_mono (by omega) (prel_eval hea ha henv)
        exact prel_eval hea hf henv i' (by omega) _ _
          (arg_stackRel hea_a trivial trivial (stackRel_mono (by omega) hπ)) trivial trivial
    | k, _, _, .constr hl, j, ρ₁, ρ₂, henv => by
      cases hl with
      | nil =>
        intro i _ π₁ π₂ hπ _ _
        cases i with
        | zero => exact obsRefinesK_zero_compute
        | succ i' =>
          exact obsRefinesK_of_step_compute
            (ret_obs (valueRel_constr trivial) trivial trivial (stackRel_mono (by omega) hπ))
      | cons hh ht =>
        intro i hi π₁ π₂ hπ _ _
        cases i with
        | zero => exact obsRefinesK_zero_compute
        | succ i' =>
          refine obsRefinesK_of_step_compute ?_
          have hrem : ListRel (Eval Guard.trivial i' ρ₁ ρ₂) _ _ :=
            prelList_eval hea ht (relEnv_mono (by omega) henv)
          exact prel_eval hea hh henv i' (by omega) _ _
            (constrField_stackRel hrem trivial trivial trivial (stackRel_mono (by omega) hπ))
            trivial trivial
    | k, _, _, .case hs hl, j, ρ₁, ρ₂, henv => by
      intro i hi π₁ π₂ hπ _ _
      cases i with
      | zero => exact obsRefinesK_zero_compute
      | succ i' =>
        refine obsRefinesK_of_step_compute ?_
        have hlist : ListRel (Eval Guard.trivial i' ρ₁ ρ₂) _ _ :=
          prelList_eval hea hl (relEnv_mono (by omega) henv)
        have halts := altsRel_of_listRel hlist
        exact prel_eval hea hs henv i' (by omega) _ _
          (case_stackRel halts trivial trivial (stackRel_mono (by omega) hπ)) trivial trivial

  private theorem prelList_eval {b : BuiltinFun} {c : Const} {ea : ExpectedArgs}
      (hea : expectedArgs b = .more .argV ea) {d : Nat} :
      ∀ {k : Nat} {ls lt : List Term}, PRelList b c ea d k ls lt →
        ∀ {j : Nat} {ρ₁ ρ₂ : CekEnv}, RelEnv b c ea d k j ρ₁ ρ₂ →
          ListRel (Eval Guard.trivial j ρ₁ ρ₂) ls lt
    | _, _, _, .nil, _, _, _, _ => trivial
    | _, _, _, .cons hh ht, _, _, _, henv => ⟨prel_eval hea hh henv, prelList_eval hea ht henv⟩
end

private theorem openRefines_hoistOne {b : BuiltinFun} {c : Const} {ty : BuiltinType}
    (hb : isHoistablePartialBuiltin b = true) {d : Nat} {ts tb : Term}
    (hrel : PRel b c (partialExpectedArgs b) d 0 ts tb) :
    OpenRefines d ts (.Apply (.Lam 0 tb) (.Apply (.Builtin b) (.Constant (c, ty)))) := by
  have hea := hoistable_expectedArgs hb
  intro k j hkj ρ₁ ρ₂ henv i hi σ₁ σ₂ hσ
  have hsteps : steps 9
      (.compute σ₂ ρ₂ (.Apply (.Lam 0 tb) (.Apply (.Builtin b) (.Constant (c, ty))))) =
      .compute σ₂ (ρ₂.extend (.VBuiltin b [.VCon c] (partialExpectedArgs b))) tb := by
    simp [steps, step, hea, ExpectedArgs.head, ExpectedArgs.tail]
  refine obsRefinesK_of_steps_right hsteps ?_
  exact prel_eval hea hrel (relEnv_intro_zero henv) i hi σ₁ σ₂
    (stackRefK_iff_stackRel.mp hσ) trivial trivial

/-! ## Lowering bridge for `replacePartialBuiltin` -/

omit sv in
private theorem prel_wrap {b : BuiltinFun} {c : Const} {ea : ExpectedArgs} {d k : Nat}
    {ts tt : Term} (h : PRel b c ea d (k + 3) ts tt) :
    PRel b c ea d k (fixLamWrapUplc ts) (fixLamWrapUplc tt) :=
  .apply
    (.lam (.apply (.varLow (by omega)) (.varLow (by omega))))
    (.lam (.apply (.lam (.lam h))
      (.lam (.apply (.apply (.varLow (by omega)) (.varLow (by omega))) (.varLow (by omega))))))

omit sv in
private theorem envLookupT_cons_eq_self {x v : VarId} (h : (x == v) = true) (env : List VarId) :
    envLookupT (x :: env) v = some 0 := by
  simp only [envLookupT, envLookupT.go, h, ↓reduceIte]

omit sv in
private theorem replacePartialBuiltin_app_ne {b : BuiltinFun} {c : Const} {ty : BuiltinType}
    {v : VarId} {fn arg : Expr}
    (hne : ¬ (fn = .Builtin b ∧ arg = .Lit (c, ty))) :
    replacePartialBuiltin b c ty v (.App fn arg) =
      .App (replacePartialBuiltin b c ty v fn) (replacePartialBuiltin b c ty v arg) := by
  cases fn <;> cases arg <;> simp [replacePartialBuiltin]
  next b' p =>
    rcases p with ⟨c', ty'⟩
    have hne' : ¬ (b' = b ∧ c' = c ∧ ty' = ty) := fun ⟨hb, hc, hty⟩ => by
      apply hne; subst hb hc hty; exact ⟨rfl, rfl⟩
    rw [replacePartialBuiltin.eq_1, if_neg hne']

private abbrev LowerProp (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) (e : Expr) : Prop :=
  ∀ (bs : List VarId) (ts : Term),
    maxUidExpr e < v.uid →
    (∀ y ∈ bs, (y == v) = false) →
    lowerTotalExpr (bs ++ env) e = some ts →
    ∃ tt, lowerTotalExpr (bs ++ (v :: env)) (replacePartialBuiltin b c ty v e) = some tt ∧
      PRel b c (partialExpectedArgs b) env.length bs.length ts tt

private abbrev LowerListProp (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) (es : List Expr) : Prop :=
  ∀ (bs : List VarId) (ts : List Term),
    maxUidExprList es < v.uid →
    (∀ y ∈ bs, (y == v) = false) →
    lowerTotalExprList (bs ++ env) es = some ts →
    ∃ tt, lowerTotalExprList (bs ++ (v :: env)) (replacePartialBuiltinList b c ty v es) = some tt ∧
      PRelList b c (partialExpectedArgs b) env.length bs.length ts tt

private abbrev LowerLetProp (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) (binds : List (VarId × Expr × Bool)) (body : Expr) : Prop :=
  ∀ (bs : List VarId) (ts : Term),
    maxUidExprBinds binds < v.uid →
    maxUidExpr body < v.uid →
    (∀ y ∈ bs, (y == v) = false) →
    lowerTotalLet (bs ++ env) (expandFixBinds binds) (expandFix body) = some ts →
    ∃ tt, lowerTotalLet (bs ++ (v :: env))
        (expandFixBinds (replacePartialBuiltinBinds b c ty v binds))
        (expandFix (replacePartialBuiltin b c ty v body)) = some tt ∧
      PRel b c (partialExpectedArgs b) env.length bs.length ts tt

omit sv in
private theorem lower_step_app (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) (fn arg : Expr)
    (ih_e : ∀ e', sizeOf e' < sizeOf (Expr.App fn arg) → LowerProp b c ty v env e') :
    LowerProp b c ty v env (.App fn arg) := by
  intro bs ts hmax hbs hlow
  simp only [maxUidExpr, Nat.max_lt] at hmax
  by_cases hm : fn = .Builtin b ∧ arg = .Lit (c, ty)
  · rcases hm with ⟨rfl, rfl⟩
    rw [lowerTotalExpr_app] at hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at hlow
    subst hlow
    have hv_none : envLookupT bs v = none := lookup_none_of_avoid hbs (by simp [VarId.beq_true_iff])
    have hv_lu : envLookupT (bs ++ (v :: env)) v = some bs.length := by
      rw [envLookupT_append, hv_none, envLookupT_cons_eq_self (by simp [VarId.beq_true_iff])]
      simp
    refine ⟨.Var (bs.length + 1), ?_, .partialApp⟩
    simp only [replacePartialBuiltin, and_self, ↓reduceIte, lowerTotalExpr, expandFix, lowerTotal]
    rw [hv_lu]
  · rw [lowerTotalExpr_app] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨tf, htf, ta, hta, rfl⟩ := hlow
    obtain ⟨tf', htf', hrf⟩ := ih_e fn (by simp; omega) bs tf hmax.1 hbs htf
    obtain ⟨ta', hta', hra⟩ := ih_e arg (by simp; omega) bs ta hmax.2 hbs hta
    refine ⟨.Apply tf' ta', ?_, .apply hrf hra⟩
    rw [replacePartialBuiltin_app_ne hm, lowerTotalExpr_app, htf', hta']; rfl

omit sv in
private theorem lower_step_expr (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) (e : Expr)
    (ih_e : ∀ e', sizeOf e' < sizeOf e → LowerProp b c ty v env e')
    (ih_l : ∀ es, sizeOf es < sizeOf e → LowerListProp b c ty v env es)
    (ih_let : ∀ binds body, sizeOf binds + sizeOf body < sizeOf e → LowerLetProp b c ty v env binds body) :
    LowerProp b c ty v env e := by
  match e with
  | .App fn arg => exact lower_step_app b c ty v env fn arg ih_e
  | .Var x =>
    intro bs ts hmax hbs hlow
    simp only [maxUidExpr] at hmax
    have hxv : (x == v) = false := beq_false_of_uid (by omega)
    simp only [lowerTotalExpr, expandFix, lowerTotal] at hlow
    cases hidx : envLookupT (bs ++ env) x with
    | none => rw [hidx] at hlow; cases hlow
    | some idx =>
      rw [hidx] at hlow; simp only [Option.some.injEq] at hlow; subst hlow
      rw [envLookupT_append] at hidx
      cases hbs_lu : envLookupT bs x with
      | some n =>
        rw [hbs_lu] at hidx; simp only [Option.some.injEq] at hidx; subst hidx
        have hlt := envLookupT_bound bs x n hbs_lu
        have hlu' : envLookupT (bs ++ (v :: env)) x = some n := by rw [envLookupT_append, hbs_lu]
        refine ⟨.Var (n + 1), ?_, .varLow hlt⟩
        simp only [replacePartialBuiltin, lowerTotalExpr, expandFix, lowerTotal]
        rw [hlu']
      | none =>
        rw [hbs_lu] at hidx
        cases henv_lu : envLookupT env x with
        | none => rw [henv_lu] at hidx; simp at hidx
        | some j =>
          rw [henv_lu] at hidx; simp only [Option.map_some, Option.some.injEq] at hidx
          have hjlt := envLookupT_bound env x j henv_lu
          subst hidx
          have hlu' : envLookupT (bs ++ (v :: env)) x = some (j + 1 + bs.length) := by
            rw [envLookupT_append, hbs_lu]
            simp only [Option.map]
            rw [envLookupT_cons_neq v x env (beq_false_of_uid (by omega)), henv_lu]
            simp [Nat.add_comm]
          refine ⟨.Var (j + 1 + bs.length + 1), ?_, ?_⟩
          · simp only [replacePartialBuiltin, lowerTotalExpr, expandFix, lowerTotal]; rw [hlu']
          · rw [show j + 1 + bs.length + 1 = (j + bs.length) + 2 by omega]
            exact .varHigh (by omega) (by omega)
  | .Lit ⟨c', ty'⟩ =>
    intro bs ts _ _ hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow; subst hlow
    exact ⟨_, by simp only [replacePartialBuiltin, lowerTotalExpr, expandFix, lowerTotal], .constant⟩
  | .Builtin bf =>
    intro bs ts _ _ hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow; subst hlow
    exact ⟨_, by simp only [replacePartialBuiltin, lowerTotalExpr, expandFix, lowerTotal], .builtin⟩
  | .Error =>
    intro bs ts _ _ hlow
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.some.injEq] at hlow; subst hlow
    exact ⟨_, by simp only [replacePartialBuiltin, lowerTotalExpr, expandFix, lowerTotal], .error⟩
  | .Lam x body =>
    intro bs ts hmax hbs hlow
    simp only [maxUidExpr, Nat.max_lt] at hmax
    have hxv : (x == v) = false := beq_false_of_uid (by omega)
    rw [lowerTotalExpr_lam] at hlow
    obtain ⟨bS, hbS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    have hbs' : ∀ y ∈ x :: bs, (y == v) = false := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'; exact hxv; exact hbs y hy'
    obtain ⟨bT, hbT, hrel⟩ := ih_e body (by simp; omega) (x :: bs) bS hmax.2 hbs' hbS
    have hbT' : lowerTotalExpr (x :: (bs ++ (v :: env))) (replacePartialBuiltin b c ty v body) = some bT := hbT
    refine ⟨.Lam 0 bT, ?_, .lam hrel⟩
    simp only [replacePartialBuiltin]; rw [lowerTotalExpr_lam, hbT']; rfl
  | .Fix z body =>
    intro bs ts hmax hbs hlow
    rcases expandFix_nonlam_fix_unfold z body with hnon | ⟨y, inner, rfl⟩
    · simp only [lowerTotalExpr, hnon, lowerTotal] at hlow; cases hlow
    · simp only [maxUidExpr, Nat.max_lt] at hmax
      have hzv : (z == v) = false := beq_false_of_uid (by omega)
      have hyv : (y == v) = false := beq_false_of_uid (by omega)
      let inner' := replacePartialBuiltin b c ty v inner
      let s_pick : VarId := ⟨maxUidExpr (expandFix inner) + maxUidExpr (expandFix inner') +
        maxUidExpr inner + z.uid + y.uid + v.uid + 1, .gen, "s"⟩
      have hs1 : (freeVars (expandFix inner)).contains s_pick = false :=
        maxUidExpr_fresh _ s_pick (by simp [s_pick]; omega)
      have hs2 : (freeVars (expandFix inner')).contains s_pick = false :=
        maxUidExpr_fresh _ s_pick (by simp [s_pick]; omega)
      have hsv : (s_pick == v) = false := beq_false_of_uid (by simp [s_pick]; omega)
      rw [lowerTotalExpr_fix_lam_with_fresh (bs ++ env) z y inner s_pick hs1] at hlow
      obtain ⟨bS, hbS, rfl⟩ := Option.map_eq_some_iff.mp hlow
      have hbs' : ∀ w ∈ y :: z :: s_pick :: bs, (w == v) = false := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw; exact hyv
        rcases List.mem_cons.mp hw with rfl | hw; exact hzv
        rcases List.mem_cons.mp hw with rfl | hw; exact hsv
        exact hbs w hw
      have hbS' : lowerTotalExpr ((y :: z :: s_pick :: bs) ++ env) inner = some bS := hbS
      obtain ⟨bT, hbT, hrel⟩ := ih_e inner (by simp; omega) (y :: z :: s_pick :: bs) bS hmax.2.2 hbs' hbS'
      refine ⟨fixLamWrapUplc bT, ?_, ?_⟩
      · simp only [replacePartialBuiltin]
        rw [lowerTotalExpr_fix_lam_with_fresh (bs ++ (v :: env)) z y inner' s_pick hs2]
        have hbT' : lowerTotal (y :: z :: s_pick :: (bs ++ (v :: env))) (expandFix inner') = some bT := hbT
        rw [hbT']; rfl
      · simpa only [List.length_cons] using prel_wrap hrel
  | .Force t =>
    intro bs ts hmax hbs hlow
    simp only [maxUidExpr] at hmax
    rw [lowerTotalExpr_force] at hlow
    obtain ⟨tS, htS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    obtain ⟨tT, htT, hrel⟩ := ih_e t (by simp) bs tS hmax hbs htS
    refine ⟨.Force tT, ?_, .force hrel⟩
    simp only [replacePartialBuiltin]; rw [lowerTotalExpr_force, htT]; rfl
  | .Delay t =>
    intro bs ts hmax hbs hlow
    simp only [maxUidExpr] at hmax
    rw [lowerTotalExpr_delay] at hlow
    obtain ⟨tS, htS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    obtain ⟨tT, htT, hrel⟩ := ih_e t (by simp) bs tS hmax hbs htS
    refine ⟨.Delay tT, ?_, .delay hrel⟩
    simp only [replacePartialBuiltin]; rw [lowerTotalExpr_delay, htT]; rfl
  | .Constr tag es =>
    intro bs ts hmax hbs hlow
    simp only [maxUidExpr] at hmax
    rw [lowerTotalExpr_constr] at hlow
    obtain ⟨tsS, htsS, rfl⟩ := Option.map_eq_some_iff.mp hlow
    obtain ⟨tsT, htsT, hrels⟩ := ih_l es (by simp; omega) bs tsS hmax hbs htsS
    refine ⟨.Constr tag tsT, ?_, .constr hrels⟩
    simp only [replacePartialBuiltin]; rw [lowerTotalExpr_constr]
    have htsT' : lowerTotalList (bs ++ (v :: env)) (expandFixList (replacePartialBuiltinList b c ty v es)) =
        some tsT := htsT
    rw [htsT']; rfl
  | .Case scrut alts =>
    intro bs ts hmax hbs hlow
    simp only [maxUidExpr, Nat.max_lt] at hmax
    rw [lowerTotalExpr_case] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨sS, hsS, aS, haS, rfl⟩ := hlow
    obtain ⟨sT, hsT, hrels⟩ := ih_e scrut (by simp; omega) bs sS hmax.1 hbs hsS
    obtain ⟨aT, haT, hrela⟩ := ih_l alts (by simp; omega) bs aS hmax.2 hbs haS
    refine ⟨.Case sT aT, ?_, .case hrels hrela⟩
    simp only [replacePartialBuiltin]; rw [lowerTotalExpr_case]
    have haT' : lowerTotalList (bs ++ (v :: env)) (expandFixList (replacePartialBuiltinList b c ty v alts)) =
        some aT := haT
    rw [hsT, haT']; rfl
  | .Let binds body =>
    intro bs ts hmax hbs hlow
    simp only [maxUidExpr, Nat.max_lt] at hmax
    rw [lowerTotalExpr_let] at hlow
    obtain ⟨bT, hbT, hrel⟩ := ih_let binds body (by simp) bs ts hmax.1 hmax.2 hbs hlow
    refine ⟨bT, ?_, hrel⟩
    simp only [replacePartialBuiltin]; rw [lowerTotalExpr_let]; exact hbT

omit sv in
private theorem lower_step_list (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) (es : List Expr)
    (ih_e : ∀ e, sizeOf e < sizeOf es → LowerProp b c ty v env e)
    (ih_l : ∀ es', sizeOf es' < sizeOf es → LowerListProp b c ty v env es') :
    LowerListProp b c ty v env es := by
  intro bs ts hmax hbs hlow
  match es with
  | [] =>
    rw [lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], by simp only [replacePartialBuiltinList, lowerTotalExprList_nil], .nil⟩
  | e :: rest =>
    simp only [maxUidExprList, Nat.max_lt] at hmax
    rw [lowerTotalExprList_cons] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨t₁, ht₁, ts₁, hts₁, rfl⟩ := hlow
    obtain ⟨tt, htt, hrel⟩ := ih_e e (by simp; omega) bs t₁ hmax.1 hbs ht₁
    obtain ⟨tts, htts, hrels⟩ := ih_l rest (by simp; omega) bs ts₁ hmax.2 hbs hts₁
    refine ⟨tt :: tts, ?_, .cons hrel hrels⟩
    simp only [replacePartialBuiltinList]; rw [lowerTotalExprList_cons, htt, htts]; rfl

omit sv in
private theorem lower_step_let (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) (binds : List (VarId × Expr × Bool)) (body : Expr)
    (ih_e : ∀ e, sizeOf e < sizeOf binds + sizeOf body → LowerProp b c ty v env e)
    (ih_let : ∀ binds' body', sizeOf binds' + sizeOf body' < sizeOf binds + sizeOf body →
      LowerLetProp b c ty v env binds' body') :
    LowerLetProp b c ty v env binds body := by
  intro bs ts hmax_b hmax_body hbs hlow
  match binds with
  | [] =>
    simp only [expandFixBinds, lowerTotalLet] at hlow
    obtain ⟨tt, htt, hrel⟩ := ih_e body (by simp) bs ts hmax_body hbs hlow
    exact ⟨tt, by simpa only [replacePartialBuiltinBinds, expandFixBinds, lowerTotalLet] using htt, hrel⟩
  | (x, rhs, er) :: rest =>
    simp only [maxUidExprBinds, Nat.max_lt] at hmax_b
    have hxv : (x == v) = false := beq_false_of_uid (by omega)
    simp only [expandFixBinds, lowerTotalLet, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hlow
    obtain ⟨r₁, hr₁, rest₁, hrest₁, rfl⟩ := hlow
    have hbs' : ∀ y ∈ x :: bs, (y == v) = false := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'; exact hxv; exact hbs y hy'
    obtain ⟨tr, htr, hrr⟩ := ih_e rhs (by simp; omega) bs r₁ hmax_b.2.1 hbs hr₁
    obtain ⟨trest, htrest, hrrest⟩ := ih_let rest body (by simp; omega) (x :: bs) rest₁
      hmax_b.2.2 hmax_body hbs' hrest₁
    refine ⟨.Apply (.Lam 0 trest) tr, ?_, .apply (.lam hrrest) hrr⟩
    simp only [replacePartialBuiltinBinds, expandFixBinds, lowerTotalLet]
    rw [List.cons_append] at htrest
    have htr' : lowerTotal (bs ++ (v :: env)) (expandFix (replacePartialBuiltin b c ty v rhs)) =
        some tr := htr
    rw [htr', htrest]; rfl

private theorem lower_all (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId)
    (env : List VarId) :
    ∀ n : Nat,
      (∀ e, sizeOf e ≤ n → LowerProp b c ty v env e) ∧
      (∀ es, sizeOf es ≤ n → LowerListProp b c ty v env es) ∧
      (∀ binds body, sizeOf binds + sizeOf body ≤ n → LowerLetProp b c ty v env binds body)
  | 0 =>
    ⟨fun e h => by cases e <;> simp at h <;> omega,
     fun es h => by cases es <;> simp at h <;> omega,
     fun binds body h => by cases body <;> simp at h <;> omega⟩
  | n + 1 =>
    let ih := lower_all b c ty v env n
    ⟨fun e he => lower_step_expr b c ty v env e
       (fun e' h => ih.1 e' (by omega))
       (fun es h => ih.2.1 es (by omega))
       (fun binds body h => ih.2.2 binds body (by omega)),
     fun es hes => lower_step_list b c ty v env es
       (fun e h => ih.1 e (by omega))
       (fun es' h => ih.2.1 es' (by omega)),
     fun binds body hb => lower_step_let b c ty v env binds body
       (fun e h => ih.1 e (by omega))
       (fun binds' body' h => ih.2.2 binds' body' (by omega))⟩

theorem hoistOnePartial_refines (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId) (e : Expr)
    (hb : isHoistablePartialBuiltin b = true) (hv : maxUidExpr e < v.uid) :
    MIRCtxRefines e
      (.Let [(v, .App (.Builtin b) (.Lit (c, ty)), false)] (replacePartialBuiltin b c ty v e)) := by
  intro env
  rw [lowerTotalExpr_let_single, lowerTotalExpr_app]
  simp only [lowerTotalExpr, expandFix, lowerTotal, Option.bind_eq_bind, Option.bind_some]
  cases hs : lowerTotal env (expandFix e) with
  | none => exact ⟨fun h => absurd h (by simp), trivial⟩
  | some ts =>
    have hs' : lowerTotalExpr ([] ++ env) e = some ts := hs
    obtain ⟨tb, htb, hrel⟩ := (lower_all b c ty v env (sizeOf e)).1 e (Nat.le_refl _) [] ts hv
      (fun _ h => absurd h List.not_mem_nil) hs'
    have htb' : lowerTotal (v :: env) (expandFix (replacePartialBuiltin b c ty v e)) = some tb := htb
    simp only [htb', Option.map_some, Option.isSome_some]
    refine ⟨fun _ => trivial, ?_⟩
    refine ctxRefines_of_openRefines (d := env.length) (fun k hk => ?_) (openRefines_hoistOne hb hrel)
    simp only [closedAt, Bool.and_eq_true]
    exact ⟨hrel.closedAt k (Nat.zero_le k) hk, trivial, trivial⟩

theorem hoistPartialList_refines :
    ∀ (pairs : List (BuiltinFun × Const × BuiltinType)) (cur : Expr),
      MIRCtxRefines cur (hoistPartialList pairs cur)
  | [], cur => mirCtxRefines_refl cur
  | (b, c, ty) :: rest, cur => by
    unfold hoistPartialList
    split
    · next hb =>
      exact mirCtxRefines_trans (hoistOnePartial_refines b c ty _ cur hb (by simp))
        (hoistPartialList_refines rest _)
    · exact hoistPartialList_refines rest cur

theorem hoistFixPartialRoot_refines (e : Expr) :
    MIRCtxRefines e (hoistFixPartialRoot e) := by
  unfold hoistFixPartialRoot
  split
  · exact hoistPartialList_refines _ _
  · exact mirCtxRefines_refl _

theorem hoistFixPartialBuiltins_refines (e : Expr) :
    MIRCtxRefines e (hoistFixPartialBuiltins e) := by
  unfold hoistFixPartialBuiltins
  exact rewriteBottomUp_refines hoistFixPartialRoot hoistFixPartialRoot_refines (fun _ _ => rfl) _ e

theorem hoistLoopPartialBuiltins_refines (e : Expr) :
    MIRCtxRefines e (hoistLoopPartialBuiltins e) := by
  unfold hoistLoopPartialBuiltins
  exact mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _)
    (mirCtxRefines_trans (canonicalizeLoopArith_refines _) (hoistFixPartialBuiltins_refines _))

end Moist.Verified.LoopPartialBuiltinHoist
