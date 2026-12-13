import Moist.Verified.EtaReduce.Local
import Moist.Verified.MIR
import Moist.Verified.FixLowering
import Moist.MIR.Optimize.EtaReduce

variable [sv : Moist.CEK.SemVariant]

/-! # The MIR eta rule

`λx. f x ⊑ f` at the MIR level when `x` is not free in `f` and `f` is a
callable value: a lambda, a `Fix` over a lambda, an unsaturated builtin state
with pure arguments whose next expected argument is a value, or a `let`-bound
variable known to hold such a callable value.
-/

namespace Moist.Verified.EtaReduce

open Moist.CEK
open Moist.Plutus.Term (Term BuiltinFun)
open Moist.MIR (Expr VarId expandFix lowerTotal lowerTotalList lowerTotalLet
  lowerTotalExpr freeVars isCallableValue isEtaCallable builtinRemainder
  isPure isPureList isPureBinds isForceable envLookupT)
open Moist.Verified (closedAt closedAtList renameTerm shiftRename)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual
open Moist.Verified.Semantics (WellSizedEnv)
open Moist.Verified.BuiltinState (Callable)
open Moist.Verified.MIR (MIRCtxRefines lowerTotal_closedAt lowerTotalExpr_closedAt)

omit sv in
theorem isCallableValue_expandFix (f : Expr) (callable : isCallableValue f = true) :
    isCallableValue (expandFix f) = true := by
  by_cases lambda : ∃ x body, f = .Lam x body
  · obtain ⟨x, body, rfl⟩ := lambda
    simp [expandFix, isCallableValue]
  · have remainder : (builtinRemainder f).any (·.head == .argV) = true := by
      unfold isCallableValue at callable
      split at callable
      · exact absurd ⟨_, _, rfl⟩ lambda
      · exact callable
    cases remaining : builtinRemainder f with
    | none => simp [remaining] at remainder
    | some state =>
      have expanded := BuiltinState.builtinRemainder_expandFix f state remaining
      rw [remaining] at remainder
      unfold isCallableValue
      split
      · rfl
      · rw [expanded]; exact remainder

omit sv in
theorem lowerTotalExpr_eta (env : List VarId) {x y : VarId} (same : (x == y) = true)
    (f : Expr) :
    lowerTotalExpr env (.Lam x (.App f (.Var y))) =
      (lowerTotal (x :: env) (expandFix f)).map
        (fun body => .Lam 0 (.Apply body (.Var 1))) := by
  have lookup : Moist.MIR.envLookupT (x :: env) y = some 0 := by
    simp [Moist.MIR.envLookupT, Moist.MIR.envLookupT.go, same]
  simp only [lowerTotalExpr, expandFix, lowerTotal, lookup, Option.bind_eq_bind]
  cases lowerTotal (x :: env) (expandFix f) <;> rfl

/-- Eta reduction of a callable head. -/
theorem eta_mirCtxRefines {x y : VarId} {f : Expr} (same : (x == y) = true)
    (unused : (freeVars f).contains x = false) (callable : isCallableValue f = true) :
    MIRCtxRefines (.Lam x (.App f (.Var y))) f := by
  intro env
  have unused' := Moist.MIR.expandFix_freeVars_not_contains f x unused
  rw [lowerTotalExpr_eta env same]
  cases lowered : lowerTotalExpr env f with
  | none =>
    have none' : lowerTotal (x :: env) (expandFix f) = none :=
      Moist.MIR.lowerTotal_prepend_unused_none env x _ unused' lowered
    simp [none']
  | some F =>
    have shifted := Moist.MIR.lowerTotal_prepend_unused env x _ unused' F lowered
    rw [shifted]
    refine ⟨fun _ => rfl, ?_⟩
    simp only [Option.map_some]
    refine eta_ctxRefines env.length F (lowerTotal_closedAt env _ F lowered) ?_
    intro ρ sized
    exact BuiltinState.isCallableValue_returns (expandFix f) env F
      (isCallableValue_expandFix f callable) lowered ρ sized

/-- Eta reduction of a `Fix g (Lam p inner)` head. -/
theorem eta_fix_mirCtxRefines {x y g p : VarId} {inner : Expr} (same : (x == y) = true)
    (unused : (freeVars (.Fix g (.Lam p inner))).contains x = false) :
    MIRCtxRefines (.Lam x (.App (.Fix g (.Lam p inner)) (.Var y))) (.Fix g (.Lam p inner)) := by
  intro env
  have unused' := Moist.MIR.expandFix_freeVars_not_contains (.Fix g (.Lam p inner)) x unused
  rw [lowerTotalExpr_eta env same]
  cases lowered : lowerTotalExpr env (.Fix g (.Lam p inner)) with
  | none =>
    have none' : lowerTotal (x :: env) (expandFix (.Fix g (.Lam p inner))) = none :=
      Moist.MIR.lowerTotal_prepend_unused_none env x _ unused' lowered
    simp [none']
  | some F =>
    have shifted := Moist.MIR.lowerTotal_prepend_unused env x _ unused' F lowered
    rw [shifted]
    refine ⟨fun _ => rfl, ?_⟩
    simp only [Option.map_some]
    refine eta_ctxRefines env.length F (lowerTotal_closedAt env _ F lowered) ?_
    intro ρ _
    rw [Moist.MIR.lowerTotalExpr_fix_lam_canonical] at lowered
    obtain ⟨tb, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
    exact ⟨Moist.Verified.FixLowering.recU ρ tb, trivial,
      fun π => ⟨16, Moist.Verified.FixLowering.steps_fixLamWrapUplc π ρ tb⟩⟩

/-! ## Environment-aware callable eta reduction -/

/-- Every variable in `callables` resolves within depth `d` to a `Callable` value in `ρ`. -/
def CallableEnv (callables env : List VarId) (d : Nat) (ρ : CekEnv) : Prop :=
  ∀ c ∈ callables, ∃ idx val, envLookupT env c = some idx ∧
    idx + 1 ≤ d ∧ ρ.lookup (idx + 1) = some val ∧ Callable val

/-- Eta open refinement parameterized by `CallableEnv` on the target environment. -/
theorem eta_openRel_callable (callables env : List VarId) (d : Nat) (F : Term)
    (closed : closedAt d F = true)
    (returns : ∀ ρ, WellSizedEnv d ρ → CallableEnv callables env d ρ →
      ∃ value, Callable value ∧
        ∀ π, ∃ fuel, steps fuel (.compute π ρ F) = .ret π value) :
    ∀ k ρ₁ ρ₂, EnvRel k d ρ₁ ρ₂ → CallableEnv callables env d ρ₂ →
      Eval k ρ₁ ρ₂ (.Lam 0 (.Apply (renameTerm (shiftRename 1) F) (.Var 1))) F := by
  intro k ρ₁ ρ₂ henv hcall j hj π₁ π₂ hπ
  obtain ⟨value, callable, returns⟩ := returns ρ₂ (envRel_wellSized henv) hcall
  obtain ⟨fuel, returned⟩ := returns π₂
  apply obsRefinesK_right_unsteps (n := fuel)
  rw [returned]
  refine obsRefinesK_left_budget (n := 1) rfl (fun _ h => by cases h) (fun h => by cases h) ?_
  refine ret_obs (etaRel_closure callable ?_) (stackRel_mono (by omega) hπ)
  intro j' hj' a₁ a₂ ha i hi σ₁ σ₂ hσ
  obtain ⟨fuel', returned'⟩ := returns (.arg (.Var 1) (ρ₂.extend a₂) :: σ₂)
  have target : steps (fuel' + 2) (.compute (.arg (.Var 1) (ρ₂.extend a₂) :: σ₂) ρ₂ F) =
      .ret (.funV value :: σ₂) a₂ := by
    rw [steps_trans, returned']
    rfl
  rw [← target]
  apply obsRefinesK_right_steps
  match i with
  | 0 => exact obsRefinesK_zero_compute
  | i + 1 =>
    refine obsRefinesK_left_budget (n := 1) rfl (fun _ h => by cases h) (fun h => by cases h) ?_
    simp only [Nat.add_sub_cancel]
    have shifted := rename_eval (shiftRename 1) id
      (Moist.Verified.FundamentalRefines.is0preserving_shiftRename (by omega))
      Moist.Verified.FundamentalRefines.is0preserving_id d F closed i
      (envRel_shift a₁ (envRel_mono (show i ≤ k by omega) henv))
    rw [Moist.Verified.renameTerm_id] at shifted
    have argument : Eval i (ρ₁.extend a₁) (ρ₂.extend a₂) (.Var 1) (.Var 1) :=
      fundamental 1 (.Var 1) (by simp [closedAt]) i _ _
        (fun n hn hnd => by
          have : n = 1 := by omega
          subst this
          exact ⟨a₁, a₂, rfl, rfl, etaRel_mono (by omega) ha⟩)
    exact shifted i (Nat.le_refl _) _ _ (arg_stackRel argument (stackRel_mono (by omega) hσ))

theorem envRel_extend {k d : Nat} {ρ₁ ρ₂ : CekEnv} {v₁ v₂ : CekValue}
    (h : EnvRel k d ρ₁ ρ₂) (hv : EtaRel k v₁ v₂) :
    EnvRel k (d + 1) (ρ₁.extend v₁) (ρ₂.extend v₂) := by
  intro n hn hnd
  match n with
  | 1 => exact ⟨v₁, v₂, rfl, rfl, hv⟩
  | n + 2 => exact h (n + 1) (by omega) (by omega)

omit sv in
private theorem no_builtin_one_argQ (b : BuiltinFun) : expectedArgs b ≠ .one .argQ := by
  cases b <;> (simp [expectedArgs]; try decide)

omit sv in
private theorem no_builtin_more_argQ_one_argQ (b : BuiltinFun) :
    expectedArgs b ≠ .more .argQ (.one .argQ) := by
  cases b <;> (simp [expectedArgs]; try decide)

private def PureListRel (ρ₁ ρ₂ : CekEnv) (k : Nat) :
    List Term → List (CekValue × CekValue) → Prop
  | [], [] => True
  | t :: ts, (p₁, p₂) :: ps =>
    (∀ π, ∃ m₁, steps m₁ (.compute π ρ₁ t) = .ret π p₁) ∧
    (∀ π, ∃ m₂, steps m₂ (.compute π ρ₂ t) = .ret π p₂) ∧
    EtaRel k p₁ p₂ ∧ PureListRel ρ₁ ρ₂ k ts ps
  | _, _ => False

private theorem constr_ret_etaRel (tag : Nat) (ρ₁ ρ₂ : CekEnv) (k : Nat) :
    ∀ (ts : List Term) (vs : List (CekValue × CekValue))
      (done₁ done₂ : List CekValue) (v₁ v₂ : CekValue),
      EtaRel k v₁ v₂ →
      ListRel (EtaRel k) done₁ done₂ →
      PureListRel ρ₁ ρ₂ k ts vs →
      ∃ r₁ r₂,
        (∀ π, ∃ m₁, steps m₁ (.ret (.constrField tag done₁ ts ρ₁ :: π) v₁) = .ret π r₁) ∧
        (∀ π, ∃ m₂, steps m₂ (.ret (.constrField tag done₂ ts ρ₂ :: π) v₂) = .ret π r₂) ∧
        EtaRel k r₁ r₂
  | [], [], done₁, done₂, v₁, v₂, hv, hdone, _ => by
    refine ⟨.VConstr tag (v₁ :: done₁).reverse, .VConstr tag (v₂ :: done₂).reverse,
      fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, ?_⟩
    exact etaRel_constr (listRel_reverse ⟨hv, hdone⟩)
  | [], _ :: _, _, _, _, _, _, _, h => absurd h id
  | _ :: _, [], _, _, _, _, _, _, h => absurd h id
  | t :: ts, (p₁, p₂) :: vs, done₁, done₂, v₁, v₂, hv, hdone, hrel => by
    obtain ⟨hm₁, hm₂, hp, hrest⟩ := hrel
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := constr_ret_etaRel tag ρ₁ ρ₂ k ts vs
      (v₁ :: done₁) (v₂ :: done₂) p₁ p₂ hp ⟨hv, hdone⟩ hrest
    refine ⟨r₁, r₂, fun π => ?_, fun π => ?_, hr⟩
    · obtain ⟨m₁, hm₁'⟩ := hm₁ (.constrField tag (v₁ :: done₁) ts ρ₁ :: π)
      obtain ⟨n₁, hn₁⟩ := hr₁ π
      exact ⟨1 + m₁ + n₁, by
        rw [show 1 + m₁ + n₁ = 1 + (m₁ + n₁) by omega, steps_trans]
        change steps (m₁ + n₁) (.compute (.constrField tag (v₁ :: done₁) ts ρ₁ :: π) ρ₁ t) = _
        rw [steps_trans, hm₁', hn₁]⟩
    · obtain ⟨m₂, hm₂'⟩ := hm₂ (.constrField tag (v₂ :: done₂) ts ρ₂ :: π)
      obtain ⟨n₂, hn₂⟩ := hr₂ π
      exact ⟨1 + m₂ + n₂, by
        rw [show 1 + m₂ + n₂ = 1 + (m₂ + n₂) by omega, steps_trans]
        change steps (m₂ + n₂) (.compute (.constrField tag (v₂ :: done₂) ts ρ₂ :: π) ρ₂ t) = _
        rw [steps_trans, hm₂', hn₂]⟩

mutual
  theorem isPure_etaRel (e : Expr) (env : List VarId) (t : Term) (d : Nat)
      (hpure : isPure e = true)
      (hlow : lowerTotal env e = some t)
      (hcl : closedAt d t = true) :
      ∀ k ρ₁ ρ₂, EnvRel k d ρ₁ ρ₂ →
        ∃ v₁ v₂,
          (∀ π, ∃ m₁, steps m₁ (.compute π ρ₁ t) = .ret π v₁) ∧
          (∀ π, ∃ m₂, steps m₂ (.compute π ρ₂ t) = .ret π v₂) ∧
          EtaRel k v₁ v₂ := by
    match e with
    | .Error => exact absurd hpure (by unfold isPure; decide)
    | .Fix _ _ => simp [lowerTotal] at hlow
    | .Case _ _ => exact absurd hpure (by unfold isPure; decide)
    | .App _ _ => exact absurd hpure (by unfold isPure; decide)
    | .Var x =>
      intro k ρ₁ ρ₂ henv
      simp only [lowerTotal.eq_1] at hlow
      split at hlow
      · rename_i idx _
        injection hlow with hlow; subst hlow
        simp only [closedAt, decide_eq_true_eq] at hcl
        obtain ⟨v₁, v₂, hl₁, hl₂, hv⟩ := henv (idx + 1) (by omega) hcl
        exact ⟨v₁, v₂, fun π => ⟨1, by simp [steps, step, hl₁]⟩,
          fun π => ⟨1, by simp [steps, step, hl₂]⟩, hv⟩
      · simp at hlow
    | .Lit (c, _) =>
      intro k ρ₁ ρ₂ _
      simp [lowerTotal] at hlow; subst hlow
      exact ⟨.VCon c, .VCon c, fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, etaRel_vcon k c⟩
    | .Builtin b =>
      intro k ρ₁ ρ₂ _
      simp [lowerTotal] at hlow; subst hlow
      exact ⟨.VBuiltin b [] (expectedArgs b), .VBuiltin b [] (expectedArgs b),
        fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, etaRel_builtin (k := k) trivial⟩
    | .Lam x body =>
      intro k ρ₁ ρ₂ henv
      simp only [lowerTotal.eq_5, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
      obtain ⟨tb, _, heq⟩ := hlow
      injection heq with heq; subst heq
      simp only [closedAt] at hcl
      refine ⟨.VLam tb ρ₁, .VLam tb ρ₂, fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, ?_⟩
      exact etaRel_lam fun j hj a₁ a₂ ha =>
        fundamental (d + 1) tb hcl j _ _ (envRel_extend (envRel_mono (by omega) henv) ha)
    | .Delay inner =>
      intro k ρ₁ ρ₂ henv
      simp only [lowerTotal.eq_8, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
      obtain ⟨ti, _, heq⟩ := hlow
      injection heq with heq; subst heq
      simp only [closedAt] at hcl
      refine ⟨.VDelay ti ρ₁, .VDelay ti ρ₂, fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, ?_⟩
      exact etaRel_delay fun j hj =>
        fundamental d ti hcl j ρ₁ ρ₂ (envRel_mono (by omega) henv)
    | .Force (.Delay body) =>
      intro k ρ₁ ρ₂ henv
      have hpb : isPure body = true := by
        change isPure (.Force (.Delay body)) = true at hpure
        simp only [isPure] at hpure; exact hpure
      simp only [lowerTotal.eq_7, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
      obtain ⟨inner', hinner, heq⟩ := hlow
      injection heq with heq; subst heq
      simp only [lowerTotal.eq_8, Option.bind_eq_bind, Option.bind_eq_some_iff] at hinner
      obtain ⟨tb, hbody, heq⟩ := hinner
      injection heq with heq; subst heq
      simp only [closedAt] at hcl
      obtain ⟨v₁, v₂, hm₁, hm₂, hv⟩ := isPure_etaRel body env tb d hpb hbody hcl k ρ₁ ρ₂ henv
      refine ⟨v₁, v₂, fun π => ?_, fun π => ?_, hv⟩
      · obtain ⟨m₁, hm₁'⟩ := hm₁ π
        exact ⟨3 + m₁, by rw [steps_trans]; exact hm₁'⟩
      · obtain ⟨m₂, hm₂'⟩ := hm₂ π
        exact ⟨3 + m₂, by rw [steps_trans]; exact hm₂'⟩
    | .Force (.Builtin b) =>
      intro k ρ₁ ρ₂ _
      simp only [lowerTotal.eq_7, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
      obtain ⟨inner', hinner, heq⟩ := hlow
      injection heq with heq; subst heq
      simp [lowerTotal] at hinner; subst hinner
      have hhead : ((expectedArgs b).head == .argQ) = true := by
        simp only [isPure, isForceable, Bool.and_true] at hpure; exact hpure
      cases hea : expectedArgs b with
      | more kind rest =>
        cases kind with
        | argQ =>
          exact ⟨.VBuiltin b [] rest, .VBuiltin b [] rest,
            fun π => ⟨3, by simp [steps, step, hea, ExpectedArgs.head, ExpectedArgs.tail]⟩,
            fun π => ⟨3, by simp [steps, step, hea, ExpectedArgs.head, ExpectedArgs.tail]⟩,
            etaRel_builtin (k := k) trivial⟩
        | argV =>
          exfalso; rw [hea] at hhead; simp [ExpectedArgs.head] at hhead
          exact absurd hhead (by decide)
      | one kind =>
        cases kind with
        | argQ => exfalso; exact no_builtin_one_argQ b hea
        | argV =>
          exfalso; rw [hea] at hhead; simp [ExpectedArgs.head] at hhead
          exact absurd hhead (by decide)
    | .Force (.Force (.Builtin b)) =>
      intro k ρ₁ ρ₂ _
      simp [lowerTotal] at hlow; subst hlow
      have hfc : isForceable (.Force (.Builtin b)) = true := by
        simp only [isPure, Bool.and_eq_true] at hpure; exact hpure.1
      have hfc' : (match expectedArgs b with
          | .more .argQ rest => rest.head == .argQ | _ => false) = true := by
        simp only [isForceable] at hfc; exact hfc
      cases hea : expectedArgs b with
      | more kind rest =>
        cases kind with
        | argQ =>
          rw [hea] at hfc'; simp at hfc'
          cases hrest : rest with
          | more kind2 rest2 =>
            cases kind2 with
            | argQ =>
              exact ⟨.VBuiltin b [] rest2, .VBuiltin b [] rest2,
                fun π => ⟨5, by simp [steps, step, hea, hrest, ExpectedArgs.head, ExpectedArgs.tail]⟩,
                fun π => ⟨5, by simp [steps, step, hea, hrest, ExpectedArgs.head, ExpectedArgs.tail]⟩,
                etaRel_builtin (k := k) trivial⟩
            | argV =>
              exfalso; rw [hrest] at hfc'; simp [ExpectedArgs.head] at hfc'
              exact absurd hfc' (by decide)
          | one kind2 =>
            cases kind2 with
            | argQ => exfalso; rw [hrest] at hea; exact no_builtin_more_argQ_one_argQ b hea
            | argV =>
              exfalso; rw [hrest] at hfc'; simp [ExpectedArgs.head] at hfc'
              exact absurd hfc' (by decide)
        | argV => rw [hea] at hfc'; simp at hfc'
      | one _ => rw [hea] at hfc'; simp at hfc'
    | .Force (.Var _) | .Force (.Lit _) | .Force (.Lam _ _) | .Force (.Fix _ _)
    | .Force (.App _ _) | .Force (.Constr _ _) | .Force (.Case _ _) | .Force (.Let _ _)
    | .Force .Error | .Force (.Force (.Var _)) | .Force (.Force (.Lit _))
    | .Force (.Force (.Lam _ _)) | .Force (.Force (.Fix _ _)) | .Force (.Force (.App _ _))
    | .Force (.Force (.Constr _ _)) | .Force (.Force (.Case _ _)) | .Force (.Force (.Let _ _))
    | .Force (.Force .Error) | .Force (.Force (.Delay _)) | .Force (.Force (.Force _)) =>
      exact absurd hpure (by unfold isPure isForceable; simp)
    | .Constr tag args =>
      intro k ρ₁ ρ₂ henv
      have hpure' : isPureList args = true := by
        change isPure (.Constr tag args) = true at hpure
        simp only [isPure] at hpure; exact hpure
      simp only [lowerTotal.eq_9, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
      obtain ⟨ts, hts, heq⟩ := hlow
      injection heq with heq; subst heq
      simp only [closedAt] at hcl
      cases args with
      | nil =>
        simp [lowerTotalList] at hts; subst hts
        exact ⟨.VConstr tag [], .VConstr tag [],
          fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, etaRel_constr (k := k) trivial⟩
      | cons a rest =>
        simp only [isPureList, Bool.and_eq_true] at hpure'
        simp only [lowerTotalList.eq_2, Option.bind_eq_bind, Option.bind_eq_some_iff] at hts
        obtain ⟨ta, hta, ts', hts', heq⟩ := hts
        injection heq with heq; subst heq
        simp only [closedAtList, Bool.and_eq_true] at hcl
        obtain ⟨va₁, va₂, hma₁, hma₂, hva⟩ :=
          isPure_etaRel a env ta d hpure'.1 hta hcl.1 k ρ₁ ρ₂ henv
        obtain ⟨vs, hvs⟩ := isPureList_etaRel rest env ts' d hpure'.2 hts' hcl.2 k ρ₁ ρ₂ henv
        obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ :=
          constr_ret_etaRel tag ρ₁ ρ₂ k ts' vs [] [] va₁ va₂ hva trivial hvs
        refine ⟨r₁, r₂, fun π => ?_, fun π => ?_, hr⟩
        · obtain ⟨m₁, hm₁⟩ := hma₁ (.constrField tag [] ts' ρ₁ :: π)
          obtain ⟨n₁, hn₁⟩ := hr₁ π
          exact ⟨1 + m₁ + n₁, by
            rw [show 1 + m₁ + n₁ = 1 + (m₁ + n₁) by omega, steps_trans]
            change steps (m₁ + n₁) (.compute (.constrField tag [] ts' ρ₁ :: π) ρ₁ ta) = _
            rw [steps_trans, hm₁, hn₁]⟩
        · obtain ⟨m₂, hm₂⟩ := hma₂ (.constrField tag [] ts' ρ₂ :: π)
          obtain ⟨n₂, hn₂⟩ := hr₂ π
          exact ⟨1 + m₂ + n₂, by
            rw [show 1 + m₂ + n₂ = 1 + (m₂ + n₂) by omega, steps_trans]
            change steps (m₂ + n₂) (.compute (.constrField tag [] ts' ρ₂ :: π) ρ₂ ta) = _
            rw [steps_trans, hm₂, hn₂]⟩
    | .Let binds body =>
      intro k ρ₁ ρ₂ henv
      have hpure' : isPureBinds binds = true ∧ isPure body = true := by
        change isPure (.Let binds body) = true at hpure
        simp only [isPure, Bool.and_eq_true] at hpure; exact hpure
      simp only [lowerTotal.eq_11] at hlow
      exact isPureBinds_etaRel binds body t env d hpure'.1 hpure'.2 hlow hcl k ρ₁ ρ₂ henv
  termination_by sizeOf e

  theorem isPureList_etaRel (args : List Expr) (env : List VarId) (ts : List Term) (d : Nat)
      (hpure : isPureList args = true)
      (hlow : lowerTotalList env args = some ts)
      (hcl : closedAtList d ts = true)
      (k : Nat) (ρ₁ ρ₂ : CekEnv) (henv : EnvRel k d ρ₁ ρ₂) :
      ∃ vs : List (CekValue × CekValue), PureListRel ρ₁ ρ₂ k ts vs := by
    match args with
    | [] =>
      simp [lowerTotalList] at hlow; subst hlow
      exact ⟨[], trivial⟩
    | a :: rest =>
      simp only [isPureList, Bool.and_eq_true] at hpure
      simp only [lowerTotalList.eq_2, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
      obtain ⟨ta, hta, ts', hts', heq⟩ := hlow
      injection heq with heq; subst heq
      simp only [closedAtList, Bool.and_eq_true] at hcl
      obtain ⟨va₁, va₂, hma₁, hma₂, hva⟩ :=
        isPure_etaRel a env ta d hpure.1 hta hcl.1 k ρ₁ ρ₂ henv
      obtain ⟨vs, hvs⟩ :=
        isPureList_etaRel rest env ts' d hpure.2 hts' hcl.2 k ρ₁ ρ₂ henv
      exact ⟨(va₁, va₂) :: vs, hma₁, hma₂, hva, hvs⟩
  termination_by sizeOf args

  theorem isPureBinds_etaRel (binds : List (VarId × Expr × Bool)) (body : Expr)
      (t : Term) (env : List VarId) (d : Nat)
      (hpureBinds : isPureBinds binds = true) (hpureBody : isPure body = true)
      (hlow : lowerTotalLet env binds body = some t)
      (hcl : closedAt d t = true)
      (k : Nat) (ρ₁ ρ₂ : CekEnv) (henv : EnvRel k d ρ₁ ρ₂) :
      ∃ v₁ v₂,
        (∀ π, ∃ m₁, steps m₁ (.compute π ρ₁ t) = .ret π v₁) ∧
        (∀ π, ∃ m₂, steps m₂ (.compute π ρ₂ t) = .ret π v₂) ∧
        EtaRel k v₁ v₂ := by
    match binds with
    | [] =>
      simp [lowerTotalLet] at hlow
      exact isPure_etaRel body env t d hpureBody hlow hcl k ρ₁ ρ₂ henv
    | (x, rhs, _) :: rest =>
      simp only [isPureBinds, Bool.and_eq_true] at hpureBinds
      simp only [lowerTotalLet.eq_2, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
      obtain ⟨tr, htr, tb, htb, heq⟩ := hlow
      injection heq with heq; subst heq
      simp only [closedAt, Bool.and_eq_true] at hcl
      obtain ⟨vr₁, vr₂, hmr₁, hmr₂, hvr⟩ :=
        isPure_etaRel rhs env tr d hpureBinds.1 htr hcl.2 k ρ₁ ρ₂ henv
      obtain ⟨w₁, w₂, hmb₁, hmb₂, hw⟩ :=
        isPureBinds_etaRel rest body tb (x :: env) (d + 1) hpureBinds.2 hpureBody htb hcl.1 k
          (ρ₁.extend vr₁) (ρ₂.extend vr₂) (envRel_extend henv hvr)
      refine ⟨w₁, w₂, fun π => ?_, fun π => ?_, hw⟩
      · obtain ⟨mr₁, hmr₁'⟩ := hmr₁ (.funV (.VLam tb ρ₁) :: π)
        obtain ⟨mb₁, hmb₁'⟩ := hmb₁ π
        exact ⟨3 + mr₁ + 1 + mb₁, by
          rw [show 3 + mr₁ + 1 + mb₁ = 3 + (mr₁ + (1 + mb₁)) by omega, steps_trans]
          change steps (mr₁ + (1 + mb₁)) (.compute (.funV (.VLam tb ρ₁) :: π) ρ₁ tr) = _
          rw [steps_trans, hmr₁', steps_trans]
          change steps mb₁ (.compute π (ρ₁.extend vr₁) tb) = _
          exact hmb₁'⟩
      · obtain ⟨mr₂, hmr₂'⟩ := hmr₂ (.funV (.VLam tb ρ₂) :: π)
        obtain ⟨mb₂, hmb₂'⟩ := hmb₂ π
        exact ⟨3 + mr₂ + 1 + mb₂, by
          rw [show 3 + mr₂ + 1 + mb₂ = 3 + (mr₂ + (1 + mb₂)) by omega, steps_trans]
          change steps (mr₂ + (1 + mb₂)) (.compute (.funV (.VLam tb ρ₂) :: π) ρ₂ tr) = _
          rw [steps_trans, hmr₂', steps_trans]
          change steps mb₂ (.compute π (ρ₂.extend vr₂) tb) = _
          exact hmb₂'⟩
  termination_by sizeOf binds + sizeOf body
end

theorem builtinRemainder_etaRel (e : Expr) (env : List VarId) (t : Term) (d : Nat)
    (remaining : ExpectedArgs)
    (checked : builtinRemainder e = some remaining)
    (hlow : lowerTotal env e = some t)
    (hcl : closedAt d t = true)
    (k : Nat) (ρ₁ ρ₂ : CekEnv) (henv : EnvRel k d ρ₁ ρ₂) :
    ∃ builtin args₁ args₂,
      (∀ π, ∃ m₁, steps m₁ (.compute π ρ₁ t) = .ret π (.VBuiltin builtin args₁ remaining)) ∧
      (∀ π, ∃ m₂, steps m₂ (.compute π ρ₂ t) = .ret π (.VBuiltin builtin args₂ remaining)) ∧
      ListRel (EtaRel k) args₁ args₂ := by
  match e with
  | .Builtin builtin =>
    simp only [builtinRemainder] at checked; cases checked
    simp only [lowerTotal] at hlow; cases hlow
    exact ⟨builtin, [], [], fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, trivial⟩
  | .Force inner =>
    simp only [builtinRemainder, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨state, innerChecked, checked⟩ := checked
    split at checked
    · rename_i headChecked
      cases state with
      | one kind => simp [ExpectedArgs.tail] at checked
      | more kind rest =>
        simp only [ExpectedArgs.tail] at checked
        cases checked
        cases kind with
        | argV => exact absurd headChecked (by change ¬(ArgKind.argV == ArgKind.argQ) = true; decide)
        | argQ =>
          simp only [lowerTotal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
          obtain ⟨ti, hti, equal⟩ := hlow
          cases equal
          simp only [closedAt] at hcl
          obtain ⟨builtin, args₁, args₂, hm₁, hm₂, hargs⟩ :=
            builtinRemainder_etaRel inner env ti d (.more .argQ remaining) innerChecked hti hcl k ρ₁ ρ₂ henv
          refine ⟨builtin, args₁, args₂, fun π => ?_, fun π => ?_, hargs⟩
          · obtain ⟨m₁, hm₁'⟩ := hm₁ (.force :: π)
            exact ⟨1 + m₁ + 1, by
              rw [show 1 + m₁ + 1 = 1 + (m₁ + 1) by omega, steps_trans]
              change steps (m₁ + 1) (.compute (.force :: π) ρ₁ ti) = _
              rw [steps_trans, hm₁']; rfl⟩
          · obtain ⟨m₂, hm₂'⟩ := hm₂ (.force :: π)
            exact ⟨1 + m₂ + 1, by
              rw [show 1 + m₂ + 1 = 1 + (m₂ + 1) by omega, steps_trans]
              change steps (m₂ + 1) (.compute (.force :: π) ρ₂ ti) = _
              rw [steps_trans, hm₂']; rfl⟩
    · contradiction
  | .App function argument =>
    simp only [builtinRemainder, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨state, functionChecked, checked⟩ := checked
    split at checked
    · rename_i safe
      have safe' := Bool.and_eq_true_iff.mp safe
      cases state with
      | one kind => simp [ExpectedArgs.tail] at checked
      | more kind rest =>
        simp only [ExpectedArgs.tail] at checked
        cases checked
        cases kind with
        | argQ => exact absurd safe'.1 (by change ¬(ArgKind.argQ == ArgKind.argV) = true; decide)
        | argV =>
          simp only [lowerTotal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hlow
          obtain ⟨tf, htf, ta, hta, equal⟩ := hlow
          cases equal
          simp only [closedAt, Bool.and_eq_true] at hcl
          obtain ⟨builtin, args₁, args₂, hmf₁, hmf₂, hargs⟩ :=
            builtinRemainder_etaRel function env tf d (.more .argV remaining)
              functionChecked htf hcl.1 k ρ₁ ρ₂ henv
          obtain ⟨a₁, a₂, hma₁, hma₂, ha⟩ :=
            isPure_etaRel argument env ta d safe'.2 hta hcl.2 k ρ₁ ρ₂ henv
          refine ⟨builtin, a₁ :: args₁, a₂ :: args₂, fun π => ?_, fun π => ?_, ⟨ha, hargs⟩⟩
          · obtain ⟨mf₁, hmf₁'⟩ := hmf₁ (.arg ta ρ₁ :: π)
            obtain ⟨ma₁, hma₁'⟩ := hma₁ (.funV (.VBuiltin builtin args₁ (.more .argV remaining)) :: π)
            exact ⟨1 + mf₁ + 1 + ma₁ + 1, by
              rw [show 1 + mf₁ + 1 + ma₁ + 1 = 1 + (mf₁ + (1 + (ma₁ + 1))) by omega, steps_trans]
              change steps (mf₁ + (1 + (ma₁ + 1))) (.compute (.arg ta ρ₁ :: π) ρ₁ tf) = _
              rw [steps_trans, hmf₁', steps_trans]
              change steps (ma₁ + 1)
                (.compute (.funV (.VBuiltin builtin args₁ (.more .argV remaining)) :: π) ρ₁ ta) = _
              rw [steps_trans, hma₁']; rfl⟩
          · obtain ⟨mf₂, hmf₂'⟩ := hmf₂ (.arg ta ρ₂ :: π)
            obtain ⟨ma₂, hma₂'⟩ := hma₂ (.funV (.VBuiltin builtin args₂ (.more .argV remaining)) :: π)
            exact ⟨1 + mf₂ + 1 + ma₂ + 1, by
              rw [show 1 + mf₂ + 1 + ma₂ + 1 = 1 + (mf₂ + (1 + (ma₂ + 1))) by omega, steps_trans]
              change steps (mf₂ + (1 + (ma₂ + 1))) (.compute (.arg ta ρ₂ :: π) ρ₂ tf) = _
              rw [steps_trans, hmf₂', steps_trans]
              change steps (ma₂ + 1)
                (.compute (.funV (.VBuiltin builtin args₂ (.more .argV remaining)) :: π) ρ₂ ta) = _
              rw [steps_trans, hma₂']; rfl⟩
    · contradiction
  | .Var _ | .Lit _ | .Error | .Lam _ _ | .Fix _ _ | .Delay _ | .Constr _ _ | .Case _ _ | .Let _ _ =>
    simp [builtinRemainder] at checked
termination_by sizeOf e

private theorem fnU_etaRel (d : Nat) (tb : Term) (htb : closedAt (d + 3) tb = true) :
    ∀ k ρ₁ ρ₂, EnvRel k d ρ₁ ρ₂ →
      EtaRel k (Moist.Verified.FixLowering.fnU ρ₁ tb)
        (Moist.Verified.FixLowering.fnU ρ₂ tb) := by
  intro k ρ₁ ρ₂ henv
  apply etaRel_lam
  intro j hj a₁ a₂ ha
  refine fundamental (d + 1) _ ?_ j (ρ₁.extend a₁) (ρ₂.extend a₂)
    (envRel_extend (envRel_mono (by omega) henv) ha)
  simp only [closedAt, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simpa [Nat.add_assoc] using htb, ?_⟩
  simp

private theorem recU_etaU_etaRel (d : Nat) (tb : Term) (htb : closedAt (d + 3) tb = true) :
    ∀ k ρ₁ ρ₂, EnvRel k d ρ₁ ρ₂ →
      EtaRel k (Moist.Verified.FixLowering.recU ρ₁ tb)
        (Moist.Verified.FixLowering.recU ρ₂ tb) ∧
      EtaRel k (Moist.Verified.FixLowering.etaU ρ₁ tb)
        (Moist.Verified.FixLowering.etaU ρ₂ tb)
  | 0, _, _, _ => by simp [Moist.Verified.FixLowering.recU, Moist.Verified.FixLowering.etaU, EtaRel]
  | k + 1, ρ₁, ρ₂, henv => by
    constructor
    · apply etaRel_lam
      intro j hj a₁ a₂ ha
      have hsub := recU_etaU_etaRel d tb htb j ρ₁ ρ₂ (envRel_mono (by omega) henv)
      have hfn := fnU_etaRel d tb htb j ρ₁ ρ₂ (envRel_mono (by omega) henv)
      exact fundamental (d + 3) tb htb j _ _
        (envRel_extend (envRel_extend (envRel_extend (envRel_mono (by omega) henv) hfn) hsub.2) ha)
    · apply etaRel_lam
      intro j hj a₁ a₂ ha i hi π₁ π₂ hπ
      refine obsRefinesK_of_steps_left (Moist.Verified.FixLowering.steps_etaU π₁ ρ₁ tb a₁) ?_
      refine obsRefinesK_of_steps_right (Moist.Verified.FixLowering.steps_etaU π₂ ρ₂ tb a₂) ?_
      have hsub := recU_etaU_etaRel d tb htb j ρ₁ ρ₂ (envRel_mono (by omega) henv)
      have hfn := fnU_etaRel d tb htb j ρ₁ ρ₂ (envRel_mono (by omega) henv)
      exact fundamental (d + 3) tb htb j _ _
        (envRel_extend (envRel_extend (envRel_extend (envRel_mono (by omega) henv) hfn) hsub.2) ha)
        i hi π₁ π₂ hπ

omit sv in
private theorem envLookupT_go_of_beq {a b : VarId} (h : (a == b) = true) :
    ∀ (env : List VarId) (n : Nat),
      Moist.MIR.envLookupT.go a env n = Moist.MIR.envLookupT.go b env n
  | [], _ => rfl
  | y :: rest, n => by
    simp only [Moist.MIR.envLookupT.go]
    cases hya : (y == a) with
    | true =>
      have hyb : (y == b) = true := Moist.MIR.VarId.beq_trans y a b hya h
      simp [hyb]
    | false =>
      have hyb : (y == b) = false := by
        cases h' : (y == b)
        · rfl
        · have hab : (b == a) = true := by
            rw [Moist.MIR.VarId.beq_true_iff] at h ⊢
            exact ⟨h.1.symm, h.2.symm⟩
          have := Moist.MIR.VarId.beq_trans y b a h' hab
          rw [this] at hya; contradiction
      simp only [hyb]
      exact envLookupT_go_of_beq h rest (n + 1)

omit sv in
private theorem list_contains_exists_beq (xs : List VarId) (v : VarId)
    (h : xs.contains v = true) : ∃ c ∈ xs, (c == v) = true := by
  induction xs with
  | nil => simp [List.contains, List.elem] at h
  | cons y ys ih =>
    simp only [List.contains, List.elem] at h
    split at h
    · rename_i hvy
      refine ⟨y, .head _, ?_⟩
      rw [Moist.MIR.VarId.beq_true_iff] at hvy ⊢
      exact ⟨hvy.1.symm, hvy.2.symm⟩
    · obtain ⟨c, hc, hcv⟩ := ih h
      exact ⟨c, .tail _ hc, hcv⟩

omit sv in
private theorem contains_callableEnv {callables env : List VarId} {d : Nat} {ρ : CekEnv}
    {v : VarId} (hcall : CallableEnv callables env d ρ) (hcon : callables.contains v = true) :
    ∃ idx val, envLookupT env v = some idx ∧
      idx + 1 ≤ d ∧ ρ.lookup (idx + 1) = some val ∧ Callable val := by
  obtain ⟨c, hc, hcv⟩ := list_contains_exists_beq callables v hcon
  obtain ⟨idx, val, hidx, hidxd, hlook, hval⟩ := hcall c hc
  refine ⟨idx, val, ?_, hidxd, hlook, hval⟩
  change Moist.MIR.envLookupT.go v env 0 = some idx
  rw [← envLookupT_go_of_beq hcv env 0]
  exact hidx

private theorem etaRel_zero_refl (v : CekValue) : EtaRel 0 v v := by
  cases v <;> simp [EtaRel]

private theorem envRel_zero_of_wellSized {d : Nat} {ρ : CekEnv} (h : WellSizedEnv d ρ) :
    EnvRel 0 d ρ ρ := by
  intro n hn hnd
  obtain ⟨v, hv⟩ := h n hn hnd
  exact ⟨v, v, hv, hv, etaRel_zero_refl v⟩

private theorem isCallableValue_etaRel (f : Expr) (env : List VarId) (F : Term) (d : Nat)
    (callable : isCallableValue f = true)
    (lowered : lowerTotalExpr env f = some F)
    (closed : closedAt d F = true)
    (k : Nat) {ρ₁ ρ₂ : CekEnv} (henv : EnvRel k d ρ₁ ρ₂) :
    ∃ v₁ v₂,
      (∀ π, ∃ m₁, steps m₁ (.compute π ρ₁ F) = .ret π v₁) ∧
      (∀ π, ∃ m₂, steps m₂ (.compute π ρ₂ F) = .ret π v₂) ∧
      EtaRel k v₁ v₂ ∧ Callable v₂ := by
  by_cases hlam : ∃ x body, f = .Lam x body
  · obtain ⟨x, body, rfl⟩ := hlam
    simp only [lowerTotalExpr, expandFix, lowerTotal, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at lowered
    obtain ⟨tb, _, heq⟩ := lowered; cases heq
    simp only [closedAt] at closed
    refine ⟨.VLam tb ρ₁, .VLam tb ρ₂, fun π => ⟨1, rfl⟩, fun π => ⟨1, rfl⟩, ?_, trivial⟩
    exact etaRel_lam fun j hj a₁ a₂ ha =>
      fundamental (d + 1) tb closed j _ _ (envRel_extend (envRel_mono (by omega) henv) ha)
  · have hrem : (builtinRemainder f).any (·.head == .argV) = true := by
      unfold isCallableValue at callable
      split at callable
      · exact absurd ⟨_, _, rfl⟩ hlam
      · exact callable
    cases hrem_eq : builtinRemainder f with
    | none => simp [hrem_eq] at hrem
    | some rem =>
      rw [hrem_eq] at hrem
      have hhead : rem.head = .argV := by
        cases h : rem.head with
        | argV => rfl
        | argQ => simp [Option.any_some, h] at hrem; exact absurd hrem (by decide)
      have hexp := BuiltinState.builtinRemainder_expandFix f rem hrem_eq
      obtain ⟨builtin, args₁, args₂, hm₁, hm₂, hargs⟩ :=
        builtinRemainder_etaRel (expandFix f) env F d rem hexp lowered closed k ρ₁ ρ₂ henv
      exact ⟨.VBuiltin builtin args₁ rem, .VBuiltin builtin args₂ rem,
        hm₁, hm₂, etaRel_builtin hargs, hhead⟩

theorem isEtaCallable_etaRel (callables env : List VarId) (d : Nat) (f : Expr) (F : Term)
    (callable : isEtaCallable callables f = true)
    (lowered : lowerTotalExpr env f = some F)
    (closed : closedAt d F = true)
    (k : Nat) {ρ₁ ρ₂ : CekEnv} (henv : EnvRel k d ρ₁ ρ₂) (hcall : CallableEnv callables env d ρ₂) :
    ∃ v₁ v₂,
      (∀ π, ∃ m₁, steps m₁ (.compute π ρ₁ F) = .ret π v₁) ∧
      (∀ π, ∃ m₂, steps m₂ (.compute π ρ₂ F) = .ret π v₂) ∧
      EtaRel k v₁ v₂ ∧ Callable v₂ := by
  cases f with
  | Fix g body =>
    cases body with
    | Lam p inner =>
      rw [Moist.MIR.lowerTotalExpr_fix_lam_canonical] at lowered
      obtain ⟨tb, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      have htb : closedAt (d + 3) tb = true := by
        simpa [Moist.MIR.fixLamWrapUplc, closedAt, Bool.and_eq_true] using closed
      exact ⟨Moist.Verified.FixLowering.recU ρ₁ tb, Moist.Verified.FixLowering.recU ρ₂ tb,
        fun π => ⟨16, Moist.Verified.FixLowering.steps_fixLamWrapUplc π ρ₁ tb⟩,
        fun π => ⟨16, Moist.Verified.FixLowering.steps_fixLamWrapUplc π ρ₂ tb⟩,
        (recU_etaU_etaRel d tb htb k ρ₁ ρ₂ henv).1, trivial⟩
    | _ => simp [isEtaCallable, isCallableValue, builtinRemainder] at callable
  | Var v =>
    simp only [isEtaCallable] at callable
    obtain ⟨idx, val, hidx, hidxd, hlook, hval⟩ := contains_callableEnv hcall callable
    simp only [lowerTotalExpr, expandFix, lowerTotal, hidx] at lowered
    cases lowered
    obtain ⟨v₁, v₂, hl₁, hl₂, hv⟩ := henv (idx + 1) (by omega) hidxd
    rw [hlook] at hl₂; cases hl₂
    exact ⟨v₁, val, fun π => ⟨1, by simp [steps, step, hl₁]⟩,
      fun π => ⟨1, by simp [steps, step, hlook]⟩, hv, hval⟩
  | Lam _ _ | Lit _ | Builtin _ | Error | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ =>
    simp only [isEtaCallable] at callable
    exact isCallableValue_etaRel _ env F d callable lowered closed k henv

theorem isEtaCallable_returns (callables env : List VarId) (d : Nat) (f : Expr) (F : Term)
    (callable : isEtaCallable callables f = true)
    (lowered : lowerTotalExpr env f = some F)
    (closed : closedAt d F = true)
    (ρ : CekEnv) (sized : WellSizedEnv d ρ) (hcall : CallableEnv callables env d ρ) :
    ∃ value, Callable value ∧
      ∀ π, ∃ fuel, steps fuel (.compute π ρ F) = .ret π value := by
  obtain ⟨_, v₂, _, hm₂, _, hval⟩ :=
    isEtaCallable_etaRel callables env d f F callable lowered closed 0
      (envRel_zero_of_wellSized sized) hcall
  exact ⟨v₂, hval, hm₂⟩

end Moist.Verified.EtaReduce
