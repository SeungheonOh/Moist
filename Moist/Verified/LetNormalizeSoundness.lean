import Moist.MIR.Optimize.Advanced.LetNormalize
import Moist.Verified.AdvancedTraversal
import Moist.Verified.MIR.Primitives.LetFlattenRhsHead
import Moist.Verified.HygieneSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of let-flattening and strict-context let-hoisting

Proves `normalizeLets_refines : MIRCtxRefines e (normalizeLets e)` for any
`SemVariant`. Every local rule in `letNormRoot` is unconditionally sound via
`lowerTotalExpr_let_flatten_body`, `mirCtxRefines_let_flatten_rhs_head`,
`mirCtxRefines_let_nil`, and `mirCtxRefines_hoist_wrapLet`, and `letNormRoot`
preserves `.Lam` nodes so `rewriteBottomUp_refines` lifts local soundness to
`normalizeLetsCore`. Composing with `Hygiene.uniqueOptimizationBinders_refines`
yields `normalizeLets_refines`. -/

namespace Moist.Verified.MIR

open Moist.MIR
open Moist.MIR.Advanced

private theorem mirCtxRefines_hoist_let (F : MFrame) (hA : F.Atomic)
    (bs : List (VarId × Expr × Bool)) (body : Expr) (hfresh : ∀ b ∈ bs, F.Fresh b.1) :
    MIRCtxRefines (F.fill (.Let bs body)) (wrapLet bs (F.fill body)) :=
  mirCtxRefines_trans
    (mirCtxRefines_fill F (mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_wrapLet bs body env).symm))
    (mirCtxRefines_hoist_wrapLet F hA bs body hfresh)

theorem flattenReadyBindsStep_refines (b : VarId × Expr × Bool)
    (rest : List (VarId × Expr × Bool)) (body : Expr) :
    MIRCtxRefines (.Let (b :: rest) body) (.Let (flattenReadyBindsStep b rest body) body) := by
  obtain ⟨v, rhs, er⟩ := b
  cases rhs with
  | Let inner innerRhs =>
    dsimp only [flattenReadyBindsStep]
    split
    · rename_i hcond
      simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcond
      exact mirCtxRefines_let_flatten_rhs_head v inner innerRhs er rest body fun ib hib =>
        ⟨fun r hr => (hcond ib hib).2 r hr, (hcond ib hib).1⟩
    · exact mirCtxRefines_refl _
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ =>
    exact mirCtxRefines_refl _

theorem flattenReadyBinds_refines (body : Expr) :
    ∀ (binds : List (VarId × Expr × Bool)),
      MIRCtxRefines (.Let binds body) (.Let (flattenReadyBinds body binds) body)
  | [] => mirCtxRefines_refl _
  | b :: rest => by
    have ih := flattenReadyBinds_refines body rest
    have hstep : MIRCtxRefines (.Let (b :: rest) body)
        (.Let (b :: flattenReadyBinds body rest) body) :=
      mirCtxRefines_trans
        (mirCtxRefines_of_lowerEq fun env => (lowerTotalExpr_let_flatten_body [b] rest body env).symm) <|
      mirCtxRefines_trans (mirCtxRefines_let_body ih) <|
      mirCtxRefines_of_lowerEq (lowerTotalExpr_let_flatten_body [b] _ body)
    exact mirCtxRefines_trans hstep (flattenReadyBindsStep_refines b _ body)

theorem normalizeLetNode_refines (binds : List (VarId × Expr × Bool)) (body : Expr) :
    MIRCtxRefines (.Let binds body) (normalizeLetNode binds body) := by
  have finish : ∀ (bs : List (VarId × Expr × Bool)) (b : Expr),
      MIRCtxRefines (.Let bs b) (match flattenReadyBinds b bs with | [] => b | _ => .Let (flattenReadyBinds b bs) b) := by
    intro bs b
    refine mirCtxRefines_trans (flattenReadyBinds_refines b bs) ?_
    cases h : flattenReadyBinds b bs with
    | nil => exact mirCtxRefines_let_nil
    | cons _ _ => exact mirCtxRefines_refl _
  cases body with
  | Let bs2 body2 =>
    dsimp only [normalizeLetNode]
    exact mirCtxRefines_trans
      (mirCtxRefines_of_lowerEq (lowerTotalExpr_let_flatten_body binds bs2 body2))
      (finish (binds ++ bs2) body2)
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ =>
    dsimp only [normalizeLetNode]
    exact finish binds _

theorem letNormAppAtom_refines (f a : Expr) :
    MIRCtxRefines (.App f a) (letNormAppAtom f a) := by
  cases a with
  | Let bs a' =>
    dsimp only [letNormAppAtom]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
      exact mirCtxRefines_hoist_let (.appArg f) hcond.1 bs a' hcond.2
    · exact mirCtxRefines_refl _
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ =>
    exact mirCtxRefines_refl _

theorem letNormApp_refines (f a : Expr) :
    MIRCtxRefines (.App f a) (letNormApp f a) := by
  cases f with
  | Let bs f' =>
    dsimp only [letNormApp]
    split
    · rename_i hcond
      simp only [List.all_eq_true, Bool.not_eq_true'] at hcond
      have hhoist := mirCtxRefines_hoist_let (.appFun a) trivial bs f' hcond
      have hinner := mirCtxRefines_wrapLet_body (bs := bs) (letNormAppAtom_refines f' a)
      refine mirCtxRefines_trans hhoist (mirCtxRefines_trans hinner ?_)
      cases hres : letNormAppAtom f' a with
      | Let bs2 innerBody =>
        refine mirCtxRefines_trans
          (mirCtxRefines_wrapLet_body (mirCtxRefines_of_lowerEq fun env =>
            (lowerTotalExpr_wrapLet bs2 innerBody env).symm))
          (mirCtxRefines_of_lowerEq fun env =>
            (lowerTotalExpr_wrapLet_append bs bs2 innerBody env).symm)
      | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ =>
        exact mirCtxRefines_refl _
    · exact mirCtxRefines_refl _
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ =>
    exact letNormAppAtom_refines _ a

theorem letNormRoot_refines (expression : Expr) :
    MIRCtxRefines expression (letNormRoot expression) := by
  cases expression with
  | Let binds body => exact normalizeLetNode_refines binds body
  | Case scrut alts =>
    cases scrut with
    | Let bs s =>
      dsimp only [letNormRoot]
      split
      · rename_i hcond
        simp only [List.all_eq_true, Bool.not_eq_true'] at hcond
        exact mirCtxRefines_hoist_let (.case alts) trivial bs s hcond
      · exact mirCtxRefines_refl _
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ =>
      exact mirCtxRefines_refl _
  | App f a => exact letNormApp_refines f a
  | Force inner =>
    cases inner with
    | Let bs e => exact mirCtxRefines_hoist_let .force trivial bs e fun _ _ => trivial
    | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ =>
      exact mirCtxRefines_refl _
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | Delay _ | Constr _ _ =>
    exact mirCtxRefines_refl _

theorem normalizeLetsCore_refines (expression : Expr) :
    MIRCtxRefines expression (normalizeLetsCore expression) :=
  rewriteBottomUp_refines letNormRoot letNormRoot_refines (fun _ _ => rfl)
    (exprSize expression) expression

/-- Pass 4 (`normalizeLets`) refines its input under every `SemVariant`. -/
theorem normalizeLets_refines (e : Expr) : MIRCtxRefines e (normalizeLets e) :=
  mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
    (normalizeLetsCore_refines _)

end Moist.Verified.MIR
