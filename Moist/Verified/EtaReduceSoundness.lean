import Moist.Verified.EtaReduce.Rule
import Moist.Verified.AdvancedTraversal
import Moist.MIR.Optimize.EtaReduce

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of MIR eta reduction

`etaReduce` rewrites `λx. f x` to `f` bottom-up when `x` is not free in `f`
and `f` is a callable value (`isEtaCallable`): a lambda, a `Fix` over a lambda,
an unsaturated value-argument builtin state, or a `let`-bound variable known
to evaluate to a callable value. The mandatory lambda under `Fix` is never
rewritten.
-/

namespace Moist.Verified.MIR

open Moist.CEK
open Moist.Plutus.Term (Term)
open Moist.MIR (Expr VarId etaReduce etaReduceFuel etaReduceEnvFuel etaReduceEnvBinds
  etaRule etaRuleWith isEtaCallable isCallableValue freeVars expandFix lowerTotal
  lowerTotalExpr envLookupT maxUidExpr)
open Moist.Verified (closedAt closedAtList renameTerm shiftRename)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual
open Moist.Verified.EtaReduce
  (EtaRel Eval EnvRel StackRel etaRel_mono envRel_mono etaRel_lam etaRel_delay etaRel_constr
   etaRel_vcon etaRel_builtin stackRel_mono eval_mono eval_of_step ret_obs
   obsRefinesK_left_budget obsRefinesK_right_unsteps arg_stackRel force_stackRel
   constrField_stackRel case_stackRel altsRel_of_listRel rename_eval rename_evalList
   fundamental ctxRefines_of_openRel CallableEnv envRel_extend eta_openRel_callable
   isEtaCallable_returns isEtaCallable_etaRel eta_mirCtxRefines eta_fix_mirCtxRefines)

/-! ## Local eta rules -/

theorem etaRuleWith_refines {expression reduced : Expr}
    (fired : etaRuleWith [] expression = some reduced) :
    MIRCtxRefines expression reduced := by
  unfold etaRuleWith at fired
  split at fired
  · split at fired
    · rename_i parameter _ argument checked
      cases fired
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at checked
      obtain ⟨⟨hsame, hunused⟩, hcall⟩ := checked
      cases reduced with
      | Fix g body =>
        cases body with
        | Lam p inner => exact eta_fix_mirCtxRefines hsame hunused
        | _ =>
          simp only [isEtaCallable, isCallableValue, Moist.MIR.builtinRemainder] at hcall
          cases hcall
      | Var v =>
        simp [isEtaCallable] at hcall
      | Lam _ _ | Lit _ | Builtin _ | Error | App _ _ | Force _ | Delay _
      | Constr _ _ | Case _ _ | Let _ _ =>
        simp only [isEtaCallable] at hcall
        exact eta_mirCtxRefines hsame hunused hcall
    · cases fired
  · cases fired

theorem etaRule_refines {expression reduced : Expr} (fired : etaRule expression = some reduced) :
    MIRCtxRefines expression reduced :=
  etaRuleWith_refines fired

/-! ## Contexts and available callables -/

private def fixContext : Context :=
  .AppRight (.Lam 0 (.Apply (.Var 1) (.Var 1)))
    (.Lam 0 (.AppLeft (.Lam 0 (.Lam 0 .Hole)) (.Lam 0 (.Apply (.Apply (.Var 2) (.Var 2)) (.Var 1)))))

omit sv in
private theorem fixContext_binders : fixContext.binders = 3 := by
  simp [fixContext, Context.binders]

omit sv in
private theorem fill_fixContext (t : Term) : fill fixContext t = Moist.MIR.fixLamWrapUplc t := rfl

omit sv in
private theorem context_compose_hole (C : Context) : C.compose .Hole = C := by
  induction C with
  | Hole => rfl
  | Lam x C ih => simp [Context.compose, ih]
  | AppLeft C e ih => simp [Context.compose, ih]
  | AppRight e C ih => simp [Context.compose, ih]
  | Delay C ih => simp [Context.compose, ih]
  | Force C ih => simp [Context.compose, ih]
  | Constr tag lefts C rights ih => simp [Context.compose, ih]
  | Case C alts ih => simp [Context.compose, ih]
  | CaseAlt scrut lefts C rights ih => simp [Context.compose, ih]

omit sv in
private theorem context_compose_assoc (A B D : Context) :
    (A.compose B).compose D = A.compose (B.compose D) := by
  induction A with
  | Hole => rfl
  | Lam x C ih => simp [Context.compose, ih]
  | AppLeft C e ih => simp [Context.compose, ih]
  | AppRight e C ih => simp [Context.compose, ih]
  | Delay C ih => simp [Context.compose, ih]
  | Force C ih => simp [Context.compose, ih]
  | Constr tag lefts C rights ih => simp [Context.compose, ih]
  | Case C alts ih => simp [Context.compose, ih]
  | CaseAlt scrut lefts C rights ih => simp [Context.compose, ih]

omit sv in
private theorem context_binders_compose (A D : Context) :
    (A.compose D).binders = A.binders + D.binders := by
  induction A with
  | Hole => simp [Context.compose, Context.binders]
  | Lam x C ih => simp [Context.compose, Context.binders, ih]; omega
  | AppLeft C e ih => simp [Context.compose, Context.binders, ih]
  | AppRight e C ih => simp [Context.compose, Context.binders, ih]
  | Delay C ih => simp [Context.compose, Context.binders, ih]
  | Force C ih => simp [Context.compose, Context.binders, ih]
  | Constr tag lefts C rights ih => simp [Context.compose, Context.binders, ih]
  | Case C alts ih => simp [Context.compose, Context.binders, ih]
  | CaseAlt scrut lefts C rights ih => simp [Context.compose, Context.binders, ih]

omit sv in
private theorem context_closedAt_compose (A D : Context) (d : Nat) :
    Context.closedAt d (A.compose D) = true ↔
      Context.closedAt d A = true ∧ Context.closedAt (d + A.binders) D = true := by
  have hc := fill_closedAt_iff (A.compose D) (.Constant (.Unit, .AtomicType .TypeUnit)) d
  have h1 := fill_closedAt_iff A (fill D (.Constant (.Unit, .AtomicType .TypeUnit))) d
  have h2 := fill_closedAt_iff D (.Constant (.Unit, .AtomicType .TypeUnit)) (d + A.binders)
  rw [fill_compose] at hc
  simp only [closedAt, and_true] at hc h1 h2
  rw [← hc, h1, h2]

inductive AvailInner (env₀ : List VarId) : Context → List VarId → List VarId → Prop where
  | hole : AvailInner env₀ .Hole env₀ []
  | compose_flat {D D₀ : Context} {env callables : List VarId} :
      D₀.binders = 0 →
      AvailInner env₀ D env callables →
      AvailInner env₀ (D.compose D₀) env callables
  | lam {D : Context} {env callables : List VarId} (x : VarId) :
      AvailInner env₀ D env callables →
      AvailInner env₀ (D.compose (.Lam 0 .Hole)) (x :: env) (callables.filter (· != x))
  | fix {D : Context} {env callables : List VarId} (f p s : VarId) :
      (∀ c ∈ callables, (s == c) = false) →
      AvailInner env₀ D env callables →
      AvailInner env₀ (D.compose fixContext) (p :: f :: s :: env)
        (callables.filter (fun v => v != f && v != p))
  | let_drop {D : Context} {env callables : List VarId} (v : VarId) (t_rhs : Term) :
      AvailInner env₀ D env callables →
      AvailInner env₀ (D.compose (.AppLeft (.Lam 0 .Hole) t_rhs)) (v :: env)
        (callables.filter (· != v))
  | let_keep {D : Context} {env callables : List VarId} (v : VarId)
      (rhs : Expr) (t_rhs : Term) :
      isEtaCallable callables rhs = true →
      lowerTotalExpr env rhs = some t_rhs →
      AvailInner env₀ D env callables →
      AvailInner env₀ (D.compose (.AppLeft (.Lam 0 .Hole) t_rhs)) (v :: env)
        (v :: callables)

def Avail (C : Context) (env callables : List VarId) : Prop :=
  ∃ (C₀ : Context) (env₀ : List VarId) (D : Context),
    C = C₀.compose D ∧ AvailInner env₀ D env callables

omit sv in
theorem avail_empty (C : Context) (env : List VarId) : Avail C env [] :=
  ⟨C, env, .Hole, (context_compose_hole C).symm, .hole⟩

omit sv in
theorem avail_compose_flat {C D₀ : Context} {env callables : List VarId}
    (hD : D₀.binders = 0) (hC : Avail C env callables) :
    Avail (C.compose D₀) env callables := by
  obtain ⟨C₀, env₀, D, hCeq, hD'⟩ := hC
  subst hCeq
  exact ⟨C₀, env₀, D.compose D₀, context_compose_assoc C₀ D D₀, .compose_flat hD hD'⟩

omit sv in
theorem avail_lam {C : Context} {env callables : List VarId} (x : VarId)
    (hC : Avail C env callables) :
    Avail (C.compose (.Lam 0 .Hole)) (x :: env) (callables.filter (· != x)) := by
  obtain ⟨C₀, env₀, D, hCeq, hD'⟩ := hC
  subst hCeq
  exact ⟨C₀, env₀, D.compose (.Lam 0 .Hole), context_compose_assoc C₀ D _, .lam x hD'⟩

omit sv in
theorem avail_fix {C : Context} {env callables : List VarId} (f p s : VarId)
    (hs : ∀ c ∈ callables, (s == c) = false) (hC : Avail C env callables) :
    Avail (C.compose fixContext) (p :: f :: s :: env)
      (callables.filter (fun v => v != f && v != p)) := by
  obtain ⟨C₀, env₀, D, hCeq, hD'⟩ := hC
  subst hCeq
  exact ⟨C₀, env₀, D.compose fixContext, context_compose_assoc C₀ D _, .fix f p s hs hD'⟩

omit sv in
theorem avail_let_drop {C : Context} {env callables : List VarId} (v : VarId) (t_rhs : Term)
    (hC : Avail C env callables) :
    Avail (C.compose (.AppLeft (.Lam 0 .Hole) t_rhs)) (v :: env) (callables.filter (· != v)) := by
  obtain ⟨C₀, env₀, D, hCeq, hD'⟩ := hC
  subst hCeq
  exact ⟨C₀, env₀, D.compose (.AppLeft (.Lam 0 .Hole) t_rhs),
    context_compose_assoc C₀ D _, .let_drop v t_rhs hD'⟩

omit sv in
theorem avail_let_keep {C : Context} {env callables : List VarId} (v : VarId)
    (rhs : Expr) (t_rhs : Term) (hcall : isEtaCallable callables rhs = true)
    (hlow : lowerTotalExpr env rhs = some t_rhs) (hC : Avail C env callables) :
    Avail (C.compose (.AppLeft (.Lam 0 .Hole) t_rhs)) (v :: env) (v :: callables) := by
  obtain ⟨C₀, env₀, D, hCeq, hD'⟩ := hC
  subst hCeq
  exact ⟨C₀, env₀, D.compose (.AppLeft (.Lam 0 .Hole) t_rhs),
    context_compose_assoc C₀ D _, .let_keep v rhs t_rhs hcall hlow hD'⟩

/-! ## Open evaluation under `AvailInner` -/

def OpenRelCallables (env : List VarId) (d : Nat) (callables : List VarId)
    (t₁ t₂ : Term) : Prop :=
  ∀ k ρ₁ ρ₂, EnvRel k d ρ₁ ρ₂ → CallableEnv callables env d ρ₂ → Eval k ρ₁ ρ₂ t₁ t₂

private theorem eval_apply {k : Nat} {ρ₁ ρ₂ : CekEnv} {f₁ f₂ a₁ a₂ : Term}
    (hf : Eval k ρ₁ ρ₂ f₁ f₂) (ha : Eval k ρ₁ ρ₂ a₁ a₂) :
    Eval k ρ₁ ρ₂ (.Apply f₁ a₁) (.Apply f₂ a₂) :=
  eval_of_step fun j hj _ _ hπ =>
    eval_mono (Nat.le_of_lt hj) hf j (Nat.le_refl _) _ _
      (arg_stackRel (eval_mono (Nat.le_of_lt hj) ha) hπ)

private theorem eval_force {k : Nat} {ρ₁ ρ₂ : CekEnv} {e₁ e₂ : Term}
    (he : Eval k ρ₁ ρ₂ e₁ e₂) :
    Eval k ρ₁ ρ₂ (.Force e₁) (.Force e₂) :=
  eval_of_step fun j hj _ _ hπ =>
    eval_mono (Nat.le_of_lt hj) he j (Nat.le_refl _) _ _ (force_stackRel hπ)

private theorem eval_delay {k : Nat} {ρ₁ ρ₂ : CekEnv} {e₁ e₂ : Term}
    (he : ∀ j < k, Eval j ρ₁ ρ₂ e₁ e₂) :
    Eval k ρ₁ ρ₂ (.Delay e₁) (.Delay e₂) :=
  eval_of_step fun j hj _ _ hπ =>
    ret_obs (etaRel_delay fun j' hj' => he j' (by omega)) hπ

private theorem eval_constr {k tag : Nat} {ρ₁ ρ₂ : CekEnv} :
    ∀ {ms₁ ms₂ : List Term}, ListRel (Eval k ρ₁ ρ₂) ms₁ ms₂ →
      Eval k ρ₁ ρ₂ (.Constr tag ms₁) (.Constr tag ms₂)
  | [], [], _ => eval_of_step fun j _ _ _ hπ => ret_obs (etaRel_constr (k := j) trivial) hπ
  | [], _ :: _, h | _ :: _, [], h => absurd h id
  | _ :: _, _ :: _, h =>
    eval_of_step fun j hj _ _ hπ =>
      eval_mono (Nat.le_of_lt hj) h.1 j (Nat.le_refl _) _ _
        (constrField_stackRel (listRel_mono (fun _ _ e => eval_mono (Nat.le_of_lt hj) e) h.2)
          trivial hπ)

private theorem eval_case {k : Nat} {ρ₁ ρ₂ : CekEnv} {s₁ s₂ : Term} {as₁ as₂ : List Term}
    (hs : Eval k ρ₁ ρ₂ s₁ s₂) (has : ListRel (Eval k ρ₁ ρ₂) as₁ as₂) :
    Eval k ρ₁ ρ₂ (.Case s₁ as₁) (.Case s₂ as₂) :=
  eval_of_step fun j hj _ _ hπ =>
    eval_mono (Nat.le_of_lt hj) hs j (Nat.le_refl _) _ _
      (case_stackRel (altsRel_of_listRel
        (listRel_mono (fun _ _ e => eval_mono (Nat.le_of_lt hj) e) has)) hπ)

private theorem eval_lam {k : Nat} {ρ₁ ρ₂ : CekEnv} {x : Nat} {b₁ b₂ : Term}
    (hb : ∀ j < k, ∀ a₁ a₂, EtaRel j a₁ a₂ → Eval j (ρ₁.extend a₁) (ρ₂.extend a₂) b₁ b₂) :
    Eval k ρ₁ ρ₂ (.Lam x b₁) (.Lam x b₂) :=
  eval_of_step fun j hj _ _ hπ =>
    ret_obs (etaRel_lam fun j' hj' a₁ a₂ ha => hb j' (by omega) a₁ a₂ ha) hπ

private theorem eval_refl_list {k d : Nat} {ρ₁ ρ₂ : CekEnv} {ts : List Term}
    (hts : closedAtList d ts = true) (henv : EnvRel k d ρ₁ ρ₂) :
    ListRel (Eval k ρ₁ ρ₂) ts ts := by
  have h := rename_evalList id id Moist.Verified.FundamentalRefines.is0preserving_id
    Moist.Verified.FundamentalRefines.is0preserving_id d ts hts k
    (Moist.Verified.FundamentalRefines.renameEnvRef2_id henv)
  rwa [Moist.Verified.renameTermList_id] at h

omit sv in
private theorem listRel_around {R : Term → Term → Prop} :
    ∀ (pre post : List Term) {a b : Term}, ListRel R pre pre → R a b → ListRel R post post →
      ListRel R (pre ++ [a] ++ post) (pre ++ [b] ++ post)
  | [], _, _, _, _, hab, hpost => ⟨hab, hpost⟩
  | _ :: pre, post, _, _, hpre, hab, hpost => ⟨hpre.1, listRel_around pre post hpre.2 hab hpost⟩

private theorem eval_fill_flat (env : List VarId) (d : Nat) (callables : List VarId)
    (D₀ : Context) (hflat : D₀.binders = 0) (hD₀ : Context.closedAt d D₀ = true)
    {t₁ t₂ : Term} (h : OpenRelCallables env d callables t₁ t₂) :
    OpenRelCallables env d callables (fill D₀ t₁) (fill D₀ t₂) := by
  induction D₀ with
  | Hole => exact h
  | Lam x D ih => simp [Context.binders] at hflat
  | AppLeft D e ih =>
    simp only [Context.binders] at hflat
    simp only [Context.closedAt, Bool.and_eq_true] at hD₀
    intro k ρ₁ ρ₂ henv hcall
    exact eval_apply (ih hflat hD₀.1 k ρ₁ ρ₂ henv hcall)
      (fundamental d e hD₀.2 k ρ₁ ρ₂ henv)
  | AppRight e D ih =>
    simp only [Context.binders] at hflat
    simp only [Context.closedAt, Bool.and_eq_true] at hD₀
    intro k ρ₁ ρ₂ henv hcall
    exact eval_apply (fundamental d e hD₀.1 k ρ₁ ρ₂ henv)
      (ih hflat hD₀.2 k ρ₁ ρ₂ henv hcall)
  | Delay D ih =>
    simp only [Context.binders] at hflat
    simp only [Context.closedAt] at hD₀
    intro k ρ₁ ρ₂ henv hcall
    exact eval_delay fun j hj => ih hflat hD₀ j ρ₁ ρ₂ (Moist.Verified.EtaReduce.envRel_mono (by omega) henv) hcall
  | Force D ih =>
    simp only [Context.binders] at hflat
    simp only [Context.closedAt] at hD₀
    intro k ρ₁ ρ₂ henv hcall
    exact eval_force (ih hflat hD₀ k ρ₁ ρ₂ henv hcall)
  | Constr tag lefts D rights ih =>
    simp only [Context.binders] at hflat
    simp only [Context.closedAt, Bool.and_eq_true] at hD₀
    intro k ρ₁ ρ₂ henv hcall
    simp only [fill]
    exact eval_constr (listRel_around lefts rights (eval_refl_list hD₀.1.1 henv)
      (ih hflat hD₀.1.2 k ρ₁ ρ₂ henv hcall) (eval_refl_list hD₀.2 henv))
  | Case D alts ih =>
    simp only [Context.binders] at hflat
    simp only [Context.closedAt, Bool.and_eq_true] at hD₀
    intro k ρ₁ ρ₂ henv hcall
    exact eval_case (ih hflat hD₀.1 k ρ₁ ρ₂ henv hcall) (eval_refl_list hD₀.2 henv)
  | CaseAlt scrut lefts D rights ih =>
    simp only [Context.binders] at hflat
    simp only [Context.closedAt, Bool.and_eq_true] at hD₀
    intro k ρ₁ ρ₂ henv hcall
    simp only [fill]
    exact eval_case (fundamental d scrut hD₀.1.1.1 k ρ₁ ρ₂ henv)
      (listRel_around lefts rights (eval_refl_list hD₀.1.1.2 henv)
        (ih hflat hD₀.1.2 k ρ₁ ρ₂ henv hcall) (eval_refl_list hD₀.2 henv))

omit sv in
private theorem beq_comm' {a b : VarId} : (a == b) = (b == a) := by
  cases h : (a == b)
  · cases h' : (b == a)
    · rfl
    · rw [Moist.MIR.VarId.beq_true_iff] at h'
      have : (a == b) = true := by rw [Moist.MIR.VarId.beq_true_iff]; exact ⟨h'.1.symm, h'.2.symm⟩
      rw [this] at h; contradiction
  · rw [Moist.MIR.VarId.beq_true_iff] at h
    have : (b == a) = true := by rw [Moist.MIR.VarId.beq_true_iff]; exact ⟨h.1.symm, h.2.symm⟩
    exact this.symm

omit sv in
private theorem callableEnv_filter_cons {callables env : List VarId} {d : Nat} {ρ : CekEnv}
    (x : VarId) (a : CekValue) (hcall : CallableEnv callables env d ρ) :
    CallableEnv (callables.filter (· != x)) (x :: env) (d + 1) (ρ.extend a) := by
  intro c hc
  simp only [List.mem_filter] at hc
  have hcx : (x == c) = false := by
    cases h : (x == c)
    · rfl
    · have : (c == x) = true := by rw [beq_comm']; exact h
      simp [bne, this] at hc
  obtain ⟨idx, val, hidx, hidxd, hlook, hval⟩ := hcall c hc.1
  refine ⟨idx + 1, val, ?_, by omega, ?_, hval⟩
  · rw [Moist.MIR.envLookupT_cons_neq x c env hcx, hidx]; rfl
  · exact hlook

omit sv in
private theorem callableEnv_keep_cons {callables env : List VarId} {d : Nat} {ρ : CekEnv}
    {v : VarId} {val : CekValue} (hval : BuiltinState.Callable val)
    (hcall : CallableEnv callables env d ρ) :
    CallableEnv (v :: callables) (v :: env) (d + 1) (ρ.extend val) := by
  intro c hc
  cases hc with
  | head =>
    exact ⟨0, val, Moist.MIR.envLookupT_cons_self v env, by omega, rfl, hval⟩
  | tail _ hc =>
    cases hvc : (v == c) with
    | true =>
      refine ⟨0, val, ?_, by omega, rfl, hval⟩
      simp [Moist.MIR.envLookupT, Moist.MIR.envLookupT.go, hvc]
    | false =>
      obtain ⟨idx, w, hidx, hidxd, hlook, hw⟩ := hcall c hc
      refine ⟨idx + 1, w, ?_, by omega, ?_, hw⟩
      · rw [Moist.MIR.envLookupT_cons_neq v c env hvc, hidx]; rfl
      · exact hlook

omit sv in
private theorem callableEnv_fix_cons {callables env : List VarId} {d : Nat} {ρ : CekEnv}
    (f p s : VarId) (vs vf vp : CekValue)
    (hs : ∀ c ∈ callables, (s == c) = false) (hcall : CallableEnv callables env d ρ) :
    CallableEnv (callables.filter (fun v => v != f && v != p)) (p :: f :: s :: env) (d + 3)
      (((ρ.extend vs).extend vf).extend vp) := by
  intro c hc
  simp only [List.mem_filter, Bool.and_eq_true, bne] at hc
  have hcf : (f == c) = false := by
    cases h : (f == c)
    · rfl
    · have : (c == f) = true := by rw [beq_comm']; exact h
      simp [this] at hc
  have hcp : (p == c) = false := by
    cases h : (p == c)
    · rfl
    · have : (c == p) = true := by rw [beq_comm']; exact h
      simp [this] at hc
  have hcs : (s == c) = false := hs c hc.1
  obtain ⟨idx, val, hidx, hidxd, hlook, hval⟩ := hcall c hc.1
  refine ⟨idx + 3, val, ?_, by omega, ?_, hval⟩
  · rw [Moist.MIR.envLookupT_cons_neq p c _ hcp,
      Moist.MIR.envLookupT_cons_neq f c _ hcf,
      Moist.MIR.envLookupT_cons_neq s c _ hcs, hidx]
    rfl
  · exact hlook

private theorem availInner_eval {env₀ : List VarId} {D : Context} {env callables : List VarId}
    (hD : AvailInner env₀ D env callables) :
    ∀ (d₀ : Nat) {t₁ t₂ : Term},
      Context.closedAt d₀ D = true →
      OpenRelCallables env (d₀ + D.binders) callables t₁ t₂ →
      OpenRelCallables env₀ d₀ [] (fill D t₁) (fill D t₂) := by
  induction hD with
  | hole =>
    intro d₀ t₁ t₂ _ h
    simpa [Context.binders] using h
  | compose_flat hflat hD ih =>
    intro d₀ t₁ t₂ hcl h
    rw [context_closedAt_compose] at hcl
    rw [context_binders_compose, hflat, Nat.add_zero] at h
    rw [fill_compose, fill_compose]
    exact ih d₀ hcl.1 (eval_fill_flat _ _ _ _ hflat hcl.2 h)
  | lam x hD ih =>
    intro d₀ t₁ t₂ hcl h
    rw [context_closedAt_compose] at hcl
    rw [context_binders_compose] at h
    simp only [Context.binders] at h
    rw [fill_compose, fill_compose]
    refine ih d₀ hcl.1 ?_
    intro k ρ₁ ρ₂ henv hcall
    simp only [fill]
    refine eval_lam fun j hj a₁ a₂ ha => ?_
    exact h j _ _ (envRel_extend (envRel_mono (by omega) henv) ha)
      (callableEnv_filter_cons x a₂ hcall)
  | fix f p s hs hD ih =>
    intro d₀ t₁ t₂ hcl h
    rw [context_closedAt_compose] at hcl
    rw [context_binders_compose, fixContext_binders] at h
    rw [fill_compose, fill_compose]
    refine ih d₀ hcl.1 ?_
    intro k ρ₁ ρ₂ henv hcall
    rw [fill_fixContext, fill_fixContext]
    simp only [Moist.MIR.fixLamWrapUplc]
    refine eval_apply ?_ ?_
    · refine fundamental _ _ (by simp [closedAt]) k ρ₁ ρ₂ henv
    · refine eval_lam fun j₁ hj₁ vs₁ vs₂ hvs => ?_
      refine eval_apply ?_ ?_
      · refine eval_lam fun j₂ hj₂ vf₁ vf₂ hvf => ?_
        refine eval_lam fun j₃ hj₃ vp₁ vp₂ hvp => ?_
        exact h j₃ _ _
          (envRel_extend (envRel_extend (envRel_extend
            (envRel_mono (by omega) henv)
            (etaRel_mono (by omega) hvs))
            (etaRel_mono (by omega) hvf))
            hvp)
          (callableEnv_fix_cons f p s vs₂ vf₂ vp₂ hs hcall)
      · refine fundamental _ _ (by simp [closedAt]) j₁ _ _
          (envRel_extend (envRel_mono (by omega) henv) hvs)
  | let_drop v t_rhs hD ih =>
    intro d₀ t₁ t₂ hcl h
    rw [context_closedAt_compose] at hcl
    rw [context_binders_compose] at h
    simp only [Context.binders] at h
    obtain ⟨hcl1, hcl2⟩ := hcl
    simp only [Context.closedAt] at hcl2
    rw [fill_compose, fill_compose]
    refine ih d₀ hcl1 ?_
    intro k ρ₁ ρ₂ henv hcall
    simp only [fill]
    refine eval_apply ?_ (fundamental _ t_rhs hcl2 k ρ₁ ρ₂ henv)
    refine eval_lam fun j hj a₁ a₂ ha => ?_
    exact h j _ _ (envRel_extend (envRel_mono (by omega) henv) ha)
      (callableEnv_filter_cons v a₂ hcall)
  | let_keep v rhs t_rhs hcall_rhs hlow_rhs hD ih =>
    intro d₀ t₁ t₂ hcl h
    rw [context_closedAt_compose] at hcl
    rw [context_binders_compose] at h
    simp only [Context.binders] at h
    obtain ⟨hcl1, hcl2⟩ := hcl
    simp only [Context.closedAt] at hcl2
    rw [fill_compose, fill_compose]
    refine ih d₀ hcl1 ?_
    intro k ρ₁ ρ₂ henv hcall j hj π₁ π₂ hπ
    simp only [fill]
    obtain ⟨v₁, v₂, hm₁, hm₂, hv, hv₂⟩ :=
      isEtaCallable_etaRel _ _ _ rhs t_rhs hcall_rhs hlow_rhs hcl2
        j (envRel_mono hj henv) hcall
    obtain ⟨m₁, hm₁'⟩ := hm₁ (.funV (.VLam t₁ ρ₁) :: π₁)
    obtain ⟨m₂, hm₂'⟩ := hm₂ (.funV (.VLam t₂ ρ₂) :: π₂)
    have hL : steps (3 + m₁ + 1) (.compute π₁ ρ₁ (.Apply (.Lam 0 t₁) t_rhs)) =
        .compute π₁ (ρ₁.extend v₁) t₁ := by
      rw [show 3 + m₁ + 1 = 3 + (m₁ + 1) by omega, steps_trans]
      change steps (m₁ + 1) (.compute (.funV (.VLam t₁ ρ₁) :: π₁) ρ₁ t_rhs) = _
      rw [steps_trans, hm₁']; rfl
    have hR : steps (3 + m₂ + 1) (.compute π₂ ρ₂ (.Apply (.Lam 0 t₂) t_rhs)) =
        .compute π₂ (ρ₂.extend v₂) t₂ := by
      rw [show 3 + m₂ + 1 = 3 + (m₂ + 1) by omega, steps_trans]
      change steps (m₂ + 1) (.compute (.funV (.VLam t₂ ρ₂) :: π₂) ρ₂ t_rhs) = _
      rw [steps_trans, hm₂']; rfl
    refine obsRefinesK_left_budget hL (fun _ h => by cases h) (fun h => by cases h) ?_
    refine obsRefinesK_right_unsteps (n := 3 + m₂ + 1) ?_
    rw [hR]
    exact h (j - (3 + m₁ + 1)) (ρ₁.extend v₁) (ρ₂.extend v₂)
      (envRel_extend (envRel_mono (by omega) henv) (etaRel_mono (by omega) hv))
      (callableEnv_keep_cons hv₂ hcall)
      (j - (3 + m₁ + 1)) (Nat.le_refl _) π₁ π₂ (stackRel_mono (by omega) hπ)

/-! ## Observational refinement under available callables -/

def ObsUnder (callables env : List VarId) (t₁ t₂ : Term) : Prop :=
  ∀ C, Avail C env callables → closedAt 0 (fill C t₁) = true →
    closedAt 0 (fill C t₂) = true ∧
      ObsRefines (.compute [] .nil (fill C t₁)) (.compute [] .nil (fill C t₂))

def EtaObs (callables env : List VarId) (m₁ m₂ : Expr) : Prop :=
  ∀ t₁, lowerTotalExpr env m₁ = some t₁ →
    ∃ t₂, lowerTotalExpr env m₂ = some t₂ ∧ ObsUnder callables env t₁ t₂

theorem obsRefines_trans {s₁ s₂ s₃ : State} (h₁ : ObsRefines s₁ s₂) (h₂ : ObsRefines s₂ s₃) :
    ObsRefines s₁ s₃ :=
  ⟨fun h => h₂.halt (h₁.halt h), fun h => h₂.error (h₁.error h)⟩

theorem ObsUnder.refl {callables env : List VarId} (t : Term) : ObsUnder callables env t t :=
  fun _ _ h => ⟨h, ⟨id, id⟩⟩

theorem ObsUnder.trans {callables env : List VarId} {t₁ t₂ t₃ : Term}
    (h₁ : ObsUnder callables env t₁ t₂) (h₂ : ObsUnder callables env t₂ t₃) :
    ObsUnder callables env t₁ t₃ := by
  intro C hC hc
  obtain ⟨hc₂, ho₁⟩ := h₁ C hC hc
  obtain ⟨hc₃, ho₂⟩ := h₂ C hC hc₂
  exact ⟨hc₃, obsRefines_trans ho₁ ho₂⟩

theorem obsUnder_fill {callables env callables' env' : List VarId} (D : Context)
    (transport : ∀ C, Avail C env callables → Avail (C.compose D) env' callables')
    {t₁ t₂ : Term} (h : ObsUnder callables' env' t₁ t₂) :
    ObsUnder callables env (fill D t₁) (fill D t₂) := by
  intro C hC hc
  rw [← fill_compose] at hc ⊢
  rw [← fill_compose]
  exact h (C.compose D) (transport C hC) hc

theorem EtaObs.refl {callables env : List VarId} (m : Expr) : EtaObs callables env m m :=
  fun t ht => ⟨t, ht, ObsUnder.refl t⟩

theorem EtaObs.trans {callables env : List VarId} {m₁ m₂ m₃ : Expr}
    (h₁ : EtaObs callables env m₁ m₂) (h₂ : EtaObs callables env m₂ m₃) :
    EtaObs callables env m₁ m₃ := by
  intro t₁ ht₁
  obtain ⟨t₂, ht₂, ho₁⟩ := h₁ t₁ ht₁
  obtain ⟨t₃, ht₃, ho₂⟩ := h₂ t₂ ht₂
  exact ⟨t₃, ht₃, ho₁.trans ho₂⟩

omit sv in
private theorem closedAt_fill_pres {D : Context} {t₁ t₂ : Term}
    (hpres : ∀ d, closedAt d t₁ = true → closedAt d t₂ = true) :
    ∀ d, closedAt d (fill D t₁) = true → closedAt d (fill D t₂) = true := by
  intro d h
  obtain ⟨hD, ht⟩ := (fill_closedAt_iff D t₁ d).mp h
  exact (fill_closedAt_iff D t₂ d).mpr ⟨hD, hpres _ ht⟩

theorem etaRuleWith_etaObs (callables env : List VarId) {expression reduced : Expr}
    (fired : etaRuleWith callables expression = some reduced) :
    EtaObs callables env expression reduced := by
  unfold etaRuleWith at fired
  split at fired
  · split at fired
    · rename_i x _ y checked
      cases fired
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at checked
      obtain ⟨⟨hsame, hunused⟩, hcall⟩ := checked
      intro t₁ ht₁
      have unused' := Moist.MIR.expandFix_freeVars_not_contains reduced x hunused
      rw [Moist.Verified.EtaReduce.lowerTotalExpr_eta env hsame] at ht₁
      cases lowered : lowerTotalExpr env reduced with
      | none =>
        have none' := Moist.MIR.lowerTotal_prepend_unused_none env x _ unused' lowered
        rw [none'] at ht₁; simp at ht₁
      | some F =>
        have shifted := Moist.MIR.lowerTotal_prepend_unused env x _ unused' F lowered
        rw [shifted] at ht₁
        simp only [Option.map_some, Option.some.injEq] at ht₁
        subst ht₁
        refine ⟨F, rfl, ?_⟩
        intro C hC hc
        obtain ⟨C₀, env₀, D, hCeq, hD⟩ := hC
        subst hCeq
        have hcl₀ := (fill_closedAt_iff C₀ _ 0).mp (by rw [fill_compose] at hc; exact hc)
        have hDcl : Context.closedAt C₀.binders D = true := by
          have := ((fill_closedAt_iff D _ (0 + C₀.binders)).mp hcl₀.2).1
          simpa using this
        have hcl_lam : closedAt (C₀.binders + D.binders)
            (.Lam 0 (.Apply (renameTerm (shiftRename 1) F) (.Var 1))) = true := by
          have := ((fill_closedAt_iff D _ (0 + C₀.binders)).mp hcl₀.2).2
          simpa [Nat.add_assoc] using this
        have hpres : ∀ d, closedAt d (.Lam 0 (.Apply (renameTerm (shiftRename 1) F) (.Var 1))) = true →
            closedAt d F = true := by
          intro d hd
          simp only [closedAt, Bool.and_eq_true] at hd
          exact Moist.Verified.closedAt_renameTerm_shiftRename_inv F d 1 (by omega) (by omega) hd.1
        have hF_cl : closedAt (C₀.binders + D.binders) F = true := hpres _ hcl_lam
        have hopen : OpenRelCallables env (C₀.binders + D.binders) callables
            (.Lam 0 (.Apply (renameTerm (shiftRename 1) F) (.Var 1))) F :=
          eta_openRel_callable callables env (C₀.binders + D.binders) F hF_cl
            (fun ρ hρ hcall_env =>
              isEtaCallable_returns callables env (C₀.binders + D.binders) reduced F hcall lowered
                hF_cl ρ hρ hcall_env)
        have hopenD : Moist.Verified.EtaReduce.OpenRel C₀.binders
            (fill D (.Lam 0 (.Apply (renameTerm (shiftRename 1) F) (.Var 1))))
            (fill D F) := by
          intro k ρ₁ ρ₂ henv
          exact availInner_eval hD C₀.binders hDcl hopen k ρ₁ ρ₂ henv (fun _ h => nomatch h)
        have hctx : CtxRefines
            (fill D (.Lam 0 (.Apply (renameTerm (shiftRename 1) F) (.Var 1))))
            (fill D F) :=
          ctxRefines_of_openRel hopenD fun C' hC' =>
            closedAt_fill_pres (D := C') (closedAt_fill_pres hpres) 0 hC'
        rw [fill_compose, fill_compose]
        rw [fill_compose] at hc
        exact hctx C₀ hc
    · cases fired
  · cases fired

/-! ## MIR congruences for `EtaObs` -/

open Moist.Verified.MIR (lowerTotalExprList lowerTotalExprList_nil lowerTotalExprList_cons
  lowerTotalExpr_lam lowerTotalExpr_app lowerTotalExpr_force lowerTotalExpr_delay
  lowerTotalExpr_constr_of_list lowerTotalExpr_case_of_list lowerTotalExpr_let_nil_eq)

omit sv in
private theorem lowerTotalExpr_let_cons_eq (env : List VarId) (v : VarId) (rhs : Expr) (er : Bool)
    (rest : List (VarId × Expr × Bool)) (body : Expr) :
    lowerTotalExpr env (.Let ((v, rhs, er) :: rest) body) =
      (do let r ← lowerTotalExpr env rhs
          let b ← lowerTotalExpr (v :: env) (.Let rest body)
          some (.Apply (.Lam 0 b) r)) := by
  simp only [lowerTotalExpr, expandFix, Moist.MIR.expandFixBinds, lowerTotal,
    Moist.MIR.lowerTotalLet]

private theorem etaObs_lam {callables env : List VarId} {x : VarId} {body₁ body₂ : Expr}
    (h : EtaObs (callables.filter (· != x)) (x :: env) body₁ body₂) :
    EtaObs callables env (.Lam x body₁) (.Lam x body₂) := by
  intro t ht
  rw [lowerTotalExpr_lam] at ht
  obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨tb', htb', ho⟩ := h tb htb
  refine ⟨.Lam 0 tb', by rw [lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact obsUnder_fill (.Lam 0 .Hole) (fun _ hC => avail_lam x hC) ho

private def callablesBound : List VarId → Nat
  | [] => 0
  | v :: rest => v.uid + 1 + callablesBound rest

omit sv in
private theorem callablesBound_mem {callables : List VarId} {c : VarId} (h : c ∈ callables) :
    c.uid < callablesBound callables := by
  induction callables with
  | nil => cases h
  | cons v rest ih =>
    simp only [callablesBound]
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega

private theorem etaObs_fix_lam {callables env : List VarId} {f p : VarId} {inner₁ inner₂ : Expr}
    (h : EtaObs (callables.filter (fun v => v != f && v != p)) (p :: f ::
      ⟨maxUidExpr (expandFix inner₁) + maxUidExpr (expandFix inner₂) +
        callablesBound callables + 1, .gen, "s"⟩ :: env) inner₁ inner₂) :
    EtaObs callables env (.Fix f (.Lam p inner₁)) (.Fix f (.Lam p inner₂)) := by
  intro t ht
  let s : VarId := ⟨maxUidExpr (expandFix inner₁) + maxUidExpr (expandFix inner₂) +
    callablesBound callables + 1, .gen, "s"⟩
  have sFresh₁ : maxUidExpr (expandFix inner₁) < s.uid := by simp only [s]; omega
  have sFresh₂ : maxUidExpr (expandFix inner₂) < s.uid := by simp only [s]; omega
  have hs : ∀ c ∈ callables, (s == c) = false := fun c hc =>
    (Moist.MIR.VarId.beq_false_iff s c).mpr (Or.inr (by have := callablesBound_mem hc; simp only [s]; omega))
  rw [Moist.MIR.lowerTotalExpr_fix_lam_with_fresh env f p inner₁ s
    (Moist.MIR.maxUidExpr_fresh _ s sFresh₁)] at ht
  obtain ⟨ti, hti, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨ti', hti', ho⟩ := h ti hti
  refine ⟨Moist.MIR.fixLamWrapUplc ti',
    by rw [Moist.MIR.lowerTotalExpr_fix_lam_with_fresh env f p inner₂ s
      (Moist.MIR.maxUidExpr_fresh _ s sFresh₂)]; exact congrArg (Option.map _) hti', ?_⟩
  exact obsUnder_fill fixContext (fun _ hC => avail_fix f p s hs hC) ho

private theorem etaObs_force {callables env : List VarId} {a₁ a₂ : Expr}
    (h : EtaObs callables env a₁ a₂) :
    EtaObs callables env (.Force a₁) (.Force a₂) := by
  intro t ht
  rw [lowerTotalExpr_force] at ht
  obtain ⟨ta, hta, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨ta', hta', ho⟩ := h ta hta
  refine ⟨.Force ta', by rw [lowerTotalExpr_force, hta']; rfl, ?_⟩
  exact obsUnder_fill (.Force .Hole) (fun _ hC => avail_compose_flat rfl hC) ho

private theorem etaObs_delay {callables env : List VarId} {a₁ a₂ : Expr}
    (h : EtaObs callables env a₁ a₂) :
    EtaObs callables env (.Delay a₁) (.Delay a₂) := by
  intro t ht
  rw [lowerTotalExpr_delay] at ht
  obtain ⟨ta, hta, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨ta', hta', ho⟩ := h ta hta
  refine ⟨.Delay ta', by rw [lowerTotalExpr_delay, hta']; rfl, ?_⟩
  exact obsUnder_fill (.Delay .Hole) (fun _ hC => avail_compose_flat rfl hC) ho

private theorem etaObs_app {callables env : List VarId} {f₁ f₂ a₁ a₂ : Expr}
    (hf : EtaObs callables env f₁ f₂) (ha : EtaObs callables env a₁ a₂) :
    EtaObs callables env (.App f₁ a₁) (.App f₂ a₂) := by
  intro t ht
  rw [lowerTotalExpr_app] at ht
  cases hf0 : lowerTotalExpr env f₁ with
  | none => simp [hf0] at ht
  | some tf =>
    cases ha0 : lowerTotalExpr env a₁ with
    | none => simp [hf0, ha0] at ht
    | some ta =>
      simp [hf0, ha0] at ht
      subst ht
      obtain ⟨tf', htf', hof⟩ := hf tf hf0
      obtain ⟨ta', hta', hoa⟩ := ha ta ha0
      refine ⟨.Apply tf' ta', by rw [lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
      exact (obsUnder_fill (.AppLeft .Hole ta) (fun _ hC => avail_compose_flat rfl hC) hof).trans
        (obsUnder_fill (.AppRight tf' .Hole) (fun _ hC => avail_compose_flat rfl hC) hoa)

private theorem obsUnder_constr_aux {callables env : List VarId} (tag : Nat) :
    ∀ (pre ts ts' : List Term), ListRel (ObsUnder callables env) ts ts' →
      ObsUnder callables env (.Constr tag (pre ++ ts)) (.Constr tag (pre ++ ts'))
  | _, [], [], _ => ObsUnder.refl _
  | _, [], _ :: _, h | _, _ :: _, [], h => absurd h id
  | pre, a :: as, b :: bs, h => by
    have step : ObsUnder callables env (.Constr tag (pre ++ [a] ++ as)) (.Constr tag (pre ++ [b] ++ as)) :=
      obsUnder_fill (.Constr tag pre .Hole as) (fun _ hC => avail_compose_flat rfl hC) h.1
    have rest := obsUnder_constr_aux tag (pre ++ [b]) as bs h.2
    simp only [List.append_assoc, List.singleton_append] at step rest
    exact step.trans rest

private theorem obsUnder_caseAlts_aux {callables env : List VarId} (scrut : Term) :
    ∀ (pre ts ts' : List Term), ListRel (ObsUnder callables env) ts ts' →
      ObsUnder callables env (.Case scrut (pre ++ ts)) (.Case scrut (pre ++ ts'))
  | _, [], [], _ => ObsUnder.refl _
  | _, [], _ :: _, h | _, _ :: _, [], h => absurd h id
  | pre, a :: as, b :: bs, h => by
    have step : ObsUnder callables env (.Case scrut (pre ++ [a] ++ as)) (.Case scrut (pre ++ [b] ++ as)) :=
      obsUnder_fill (.CaseAlt scrut pre .Hole as) (fun _ hC => avail_compose_flat rfl hC) h.1
    have rest := obsUnder_caseAlts_aux scrut (pre ++ [b]) as bs h.2
    simp only [List.append_assoc, List.singleton_append] at step rest
    exact step.trans rest

private def EtaObsList (callables env : List VarId) (ms ms' : List Expr) : Prop :=
  ∀ ts, lowerTotalExprList env ms = some ts →
    ∃ ts', lowerTotalExprList env ms' = some ts' ∧ ListRel (ObsUnder callables env) ts ts'

private theorem etaObsList_nil {callables env : List VarId} :
    EtaObsList callables env [] [] := by
  intro ts hts
  rw [lowerTotalExprList_nil] at hts; cases hts
  exact ⟨[], lowerTotalExprList_nil env, trivial⟩

private theorem etaObsList_cons {callables env : List VarId} {a a' : Expr} {as as' : List Expr}
    (ha : EtaObs callables env a a') (has : EtaObsList callables env as as') :
    EtaObsList callables env (a :: as) (a' :: as') := by
  intro ts hts
  rw [lowerTotalExprList_cons] at hts
  cases h0 : lowerTotalExpr env a with
  | none => simp [h0] at hts
  | some t =>
    cases h1 : lowerTotalExprList env as with
    | none => simp [h0, h1] at hts
    | some rest =>
      simp [h0, h1] at hts; subst hts
      obtain ⟨t', ht', ho⟩ := ha t h0
      obtain ⟨rest', hrest', hos⟩ := has rest h1
      exact ⟨t' :: rest', by rw [lowerTotalExprList_cons, ht', hrest']; rfl, ho, hos⟩

private theorem etaObs_constr {callables env : List VarId} {tag : Nat} {args args' : List Expr}
    (h : EtaObsList callables env args args') :
    EtaObs callables env (.Constr tag args) (.Constr tag args') := by
  intro t ht
  rw [lowerTotalExpr_constr_of_list] at ht
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨ts', hts', ho⟩ := h ts hts
  refine ⟨.Constr tag ts', by rw [lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
  exact obsUnder_constr_aux tag [] ts ts' ho

private theorem etaObs_case {callables env : List VarId} {s s' : Expr} {alts alts' : List Expr}
    (hs : EtaObs callables env s s') (ha : EtaObsList callables env alts alts') :
    EtaObs callables env (.Case s alts) (.Case s' alts') := by
  intro t ht
  rw [lowerTotalExpr_case_of_list] at ht
  cases h0 : lowerTotalExpr env s with
  | none => simp [h0] at ht
  | some ts =>
    cases h1 : lowerTotalExprList env alts with
    | none => simp [h0, h1] at ht
    | some tas =>
      simp [h0, h1] at ht; subst ht
      obtain ⟨ts', hts', hos⟩ := hs ts h0
      obtain ⟨tas', htas', hoa⟩ := ha tas h1
      refine ⟨.Case ts' tas', by rw [lowerTotalExpr_case_of_list, hts', htas']; rfl, ?_⟩
      exact (obsUnder_fill (.Case .Hole tas) (fun _ hC => avail_compose_flat rfl hC) hos).trans
        (obsUnder_caseAlts_aux ts' [] tas tas' hoa)

omit sv in
private theorem lowerTotalExpr_let_cons_some {env : List VarId} {v : VarId} {rhs : Expr} {er : Bool}
    {rest : List (VarId × Expr × Bool)} {body : Expr} {t : Term}
    (h : lowerTotalExpr env (.Let ((v, rhs, er) :: rest) body) = some t) :
    ∃ r b, lowerTotalExpr env rhs = some r ∧ lowerTotalExpr (v :: env) (.Let rest body) = some b ∧
      t = .Apply (.Lam 0 b) r := by
  rw [lowerTotalExpr_let_cons_eq] at h
  cases h0 : lowerTotalExpr env rhs with
  | none => simp [h0] at h
  | some r =>
    cases h1 : lowerTotalExpr (v :: env) (.Let rest body) with
    | none => simp [h0, h1] at h
    | some b =>
      simp [h0, h1] at h
      exact ⟨r, b, rfl, rfl, h.symm⟩

omit sv in
private theorem lowerTotalExpr_let_cons_of {env : List VarId} {v : VarId} {rhs : Expr} {er : Bool}
    {rest : List (VarId × Expr × Bool)} {body : Expr} {r b : Term}
    (hr : lowerTotalExpr env rhs = some r) (hb : lowerTotalExpr (v :: env) (.Let rest body) = some b) :
    lowerTotalExpr env (.Let ((v, rhs, er) :: rest) body) = some (.Apply (.Lam 0 b) r) := by
  rw [lowerTotalExpr_let_cons_eq, hr, hb]; rfl

private theorem etaObs_let_rhs {callables env : List VarId} {v : VarId}
    {rhs rhs' : Expr} {er : Bool} {rest : List (VarId × Expr × Bool)} {body : Expr}
    (h : EtaObs callables env rhs rhs') :
    EtaObs callables env (.Let ((v, rhs, er) :: rest) body)
      (.Let ((v, rhs', er) :: rest) body) := by
  intro t ht
  obtain ⟨r, b, hr, hb, rfl⟩ := lowerTotalExpr_let_cons_some ht
  obtain ⟨r', hr', ho⟩ := h r hr
  exact ⟨_, lowerTotalExpr_let_cons_of hr' hb,
    obsUnder_fill (.AppRight (.Lam 0 b) .Hole) (fun _ hC => avail_compose_flat rfl hC) ho⟩

private theorem etaObs_let_body_keep {callables env : List VarId} {v : VarId}
    {rhs : Expr} {er : Bool} {rest rest' : List (VarId × Expr × Bool)} {body body' : Expr}
    (hcall : isEtaCallable callables rhs = true)
    (h : EtaObs (v :: callables) (v :: env) (.Let rest body) (.Let rest' body')) :
    EtaObs callables env (.Let ((v, rhs, er) :: rest) body)
      (.Let ((v, rhs, er) :: rest') body') := by
  intro t ht
  obtain ⟨r, b, hr, hb, rfl⟩ := lowerTotalExpr_let_cons_some ht
  obtain ⟨b', hb', ho⟩ := h b hb
  exact ⟨_, lowerTotalExpr_let_cons_of hr hb',
    obsUnder_fill (.AppLeft (.Lam 0 .Hole) r) (fun _ hC => avail_let_keep v rhs r hcall hr hC) ho⟩

private theorem etaObs_let_body_drop {callables env : List VarId} {v : VarId}
    {rhs : Expr} {er : Bool} {rest rest' : List (VarId × Expr × Bool)} {body body' : Expr}
    (h : EtaObs (callables.filter (· != v)) (v :: env) (.Let rest body) (.Let rest' body')) :
    EtaObs callables env (.Let ((v, rhs, er) :: rest) body)
      (.Let ((v, rhs, er) :: rest') body') := by
  intro t ht
  obtain ⟨r, b, hr, hb, rfl⟩ := lowerTotalExpr_let_cons_some ht
  obtain ⟨b', hb', ho⟩ := h b hb
  exact ⟨_, lowerTotalExpr_let_cons_of hr hb',
    obsUnder_fill (.AppLeft (.Lam 0 .Hole) r) (fun _ hC => avail_let_drop v r hC) ho⟩

/-! ## Traversal soundness -/

theorem etaReduceEnvFuel_etaObs (fuel : Nat) (callables : List VarId) (expression : Expr) :
    ∀ env, EtaObs callables env expression (etaReduceEnvFuel callables fuel expression).1 := by
  induction fuel using Nat.strongRecOn generalizing callables expression with
  | ind fuel ih =>
    cases fuel with
    | zero => intro env; exact EtaObs.refl _
    | succ fuel =>
      have listObs : ∀ (cs : List VarId) (env : List VarId) (es : List Expr),
          EtaObsList cs env es (List.map Prod.fst (es.map (etaReduceEnvFuel cs fuel))) := by
        intro cs env es
        induction es with
        | nil => simp only [List.map_nil]; exact etaObsList_nil
        | cons e rest ihList =>
          simp only [List.map_cons]
          exact etaObsList_cons (ih fuel (by omega) cs e env) ihList
      intro env
      cases expression with
      | Var _ | Lit _ | Builtin _ | Error => exact EtaObs.refl _
      | Lam x body =>
        have inner := etaObs_lam (ih fuel (by omega) (callables.filter (· != x)) body (x :: env))
        rcases reducedBody : etaReduceEnvFuel (callables.filter (· != x)) fuel body with ⟨body', changed⟩
        rw [reducedBody] at inner
        simp only [etaReduceEnvFuel, reducedBody]
        split
        · exact inner
        · rename_i reduced fired
          split
          · exact inner
          · exact inner.trans ((etaRuleWith_etaObs callables env fired).trans
              (ih fuel (by omega) callables reduced env))
      | Fix f body =>
        cases body with
        | Lam parameter inner =>
          simp only [etaReduceEnvFuel]
          exact etaObs_fix_lam (ih fuel (by omega) _ inner _ )
        | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
        | Constr _ _ | Case _ _ | Let _ _ =>
          intro t ht
          rw [lowerTotalExpr_fix_nonlam_none env f _ (fun _ _ h => by cases h)] at ht
          cases ht
      | App function argument =>
        simp only [etaReduceEnvFuel]
        exact etaObs_app (ih fuel (by omega) callables function env)
          (ih fuel (by omega) callables argument env)
      | Force inner =>
        simp only [etaReduceEnvFuel]
        exact etaObs_force (ih fuel (by omega) callables inner env)
      | Delay inner =>
        simp only [etaReduceEnvFuel]
        exact etaObs_delay (ih fuel (by omega) callables inner env)
      | Constr tag fields =>
        simp only [etaReduceEnvFuel]
        exact etaObs_constr (listObs callables env fields)
      | Case scrutinee alternatives =>
        simp only [etaReduceEnvFuel]
        exact etaObs_case (ih fuel (by omega) callables scrutinee env)
          (listObs callables env alternatives)
      | Let bindings body =>
        simp only [etaReduceEnvFuel]
        clear listObs
        induction bindings generalizing callables env with
        | nil =>
          simp only [etaReduceEnvBinds]
          intro t ht
          rw [lowerTotalExpr_let_nil_eq] at ht
          obtain ⟨t', ht', ho⟩ := ih fuel (by omega) callables body env t ht
          exact ⟨t', by rw [lowerTotalExpr_let_nil_eq]; exact ht', ho⟩
        | cons binding rest ihBinds =>
          obtain ⟨v, rhs, er⟩ := binding
          simp only [etaReduceEnvBinds]
          have hrhs := etaObs_let_rhs (v := v) (er := er) (rest := rest) (body := body)
            (ih fuel (by omega) callables rhs env)
          rcases hred : etaReduceEnvFuel callables fuel rhs with ⟨rhs', c1⟩
          rw [hred] at hrhs
          dsimp only at hrhs ⊢
          split
          · rename_i hcall
            have hrest := ihBinds (v :: callables) (v :: env)
            exact hrhs.trans (etaObs_let_body_keep hcall hrest)
          · have hrest := ihBinds (callables.filter (· != v)) (v :: env)
            exact hrhs.trans (etaObs_let_body_drop hrest)

theorem etaReduceFuel_refines (fuel : Nat) (expression : Expr) :
    MIRCtxRefines expression (etaReduceFuel fuel expression).1 := by
  intro env
  have h := etaReduceEnvFuel_etaObs fuel [] expression env
  simp only [etaReduceFuel]
  constructor
  · intro hs
    obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨t₂, ht₂, _⟩ := h t₁ ht₁
    rw [ht₂]; rfl
  · cases ht₁ : lowerTotalExpr env expression with
    | none => trivial
    | some t₁ =>
      obtain ⟨t₂, ht₂, ho⟩ := h t₁ ht₁
      rw [ht₂]
      exact fun C hc => ho C (avail_empty C env) hc

/-- **Eta reduction is sound**: the result contextually refines the input. -/
theorem etaReduce_refines (e : Expr) : MIRCtxRefines e (etaReduce e).1 :=
  etaReduceFuel_refines _ e

/-! ## Fuel

Every recursive call of `etaReduceEnvFuel` is on a strictly smaller expression,
so any fuel of at least `exprSize e` computes the same result as `etaReduce`. -/

open Moist.MIR (exprSize exprSizeList exprSizeBinds)

omit sv in
theorem etaRuleWith_smaller {callables : List VarId} {expression reduced : Expr}
    (fired : etaRuleWith callables expression = some reduced) :
    exprSize reduced < exprSize expression := by
  unfold etaRuleWith at fired
  split at fired
  · split at fired
    · cases fired; simp [exprSize]; omega
    · cases fired
  · cases fired

omit sv in
theorem etaRule_smaller {expression reduced : Expr} (fired : etaRule expression = some reduced) :
    exprSize reduced < exprSize expression :=
  etaRuleWith_smaller fired

omit sv in
private theorem sizeList_map_le (transform : Expr → Expr)
    (smaller : ∀ expression, exprSize (transform expression) ≤ exprSize expression) :
    ∀ expressions : List Expr,
      exprSizeList (expressions.map transform) ≤ exprSizeList expressions
  | [] => by simp [exprSizeList]
  | expression :: rest => by
    have head := smaller expression
    have tail := sizeList_map_le transform smaller rest
    simp only [List.map_cons, exprSizeList]
    omega

omit sv in
private theorem sizeBinds_etaReduceEnvBinds
    (step : List VarId → Expr → Expr × Bool)
    (smaller : ∀ cs expression, exprSize (step cs expression).1 ≤ exprSize expression) :
    ∀ (cs : List VarId) (bindings : List (VarId × Expr × Bool)),
      exprSizeBinds (etaReduceEnvBinds step cs bindings).1 ≤ exprSizeBinds bindings
  | _, [] => by simp [etaReduceEnvBinds, exprSizeBinds]
  | cs, (v, rhs, er) :: rest => by
    have head := smaller cs rhs
    have tail := sizeBinds_etaReduceEnvBinds step smaller
      (if isEtaCallable cs (step cs rhs).1 then v :: cs else cs.filter (· != v)) rest
    simp only [etaReduceEnvBinds, exprSizeBinds] at tail ⊢
    omega

omit sv in
theorem etaReduceEnvFuel_size (callables : List VarId) (fuel : Nat) (expression : Expr) :
    exprSize (etaReduceEnvFuel callables fuel expression).1 ≤ exprSize expression := by
  induction fuel generalizing callables expression with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    have list : ∀ expressions : List Expr,
        exprSizeList (List.map Prod.fst (expressions.map (etaReduceEnvFuel callables fuel))) ≤
          exprSizeList expressions := by
      intro expressions
      rw [List.map_map]
      exact sizeList_map_le _ (ih callables) expressions
    cases expression with
    | Var _ | Lit _ | Builtin _ | Error => exact Nat.le_refl _
    | Lam x body =>
      have inner := ih (callables.filter (· != x)) body
      rcases reducedBody : etaReduceEnvFuel (callables.filter (· != x)) fuel body with ⟨body', changed⟩
      rw [reducedBody] at inner
      simp only at inner
      simp only [etaReduceEnvFuel, reducedBody]
      split
      · simp [exprSize]; omega
      · rename_i reduced fired
        have smaller := etaRuleWith_smaller fired
        split
        · simp [exprSize]; omega
        · have again := ih callables reduced
          simp only [exprSize] at smaller ⊢
          omega
    | Fix f body =>
      have whole := ih (callables.filter (· != f)) body
      cases body
      case Lam parameter inner =>
        have := ih (callables.filter (fun v => v != f && v != parameter)) inner
        simp only [etaReduceEnvFuel, exprSize]
        omega
      all_goals (simp only [etaReduceEnvFuel, exprSize] at whole ⊢; omega)
    | App function argument =>
      have := ih callables function
      have := ih callables argument
      simp only [etaReduceEnvFuel, exprSize]
      omega
    | Force inner =>
      have := ih callables inner
      simp only [etaReduceEnvFuel, exprSize]
      omega
    | Delay inner =>
      have := ih callables inner
      simp only [etaReduceEnvFuel, exprSize]
      omega
    | Constr tag fields =>
      have := list fields
      simp only [etaReduceEnvFuel, exprSize]
      omega
    | Case scrutinee alternatives =>
      have := ih callables scrutinee
      have := list alternatives
      simp only [etaReduceEnvFuel, exprSize]
      omega
    | Let bindings body =>
      have hbinds := sizeBinds_etaReduceEnvBinds (fun cs e => etaReduceEnvFuel cs fuel e)
        (fun cs rhs => ih cs rhs) callables bindings
      simp only [etaReduceEnvFuel]
      rcases hres : etaReduceEnvBinds (fun cs e => etaReduceEnvFuel cs fuel e) callables bindings with
        ⟨binds', c1, cs'⟩
      rw [hres] at hbinds
      have hbody := ih cs' body
      dsimp only at hbinds ⊢
      simp only [exprSize]
      omega

omit sv in
theorem etaReduceFuel_size (fuel : Nat) (expression : Expr) :
    exprSize (etaReduceFuel fuel expression).1 ≤ exprSize expression :=
  etaReduceEnvFuel_size [] fuel expression

omit sv in
private theorem exprSize_binding_le {binding : VarId × Expr × Bool}
    {bindings : List (VarId × Expr × Bool)} (member : binding ∈ bindings) :
    exprSize binding.2.1 ≤ exprSizeBinds bindings := by
  induction bindings with
  | nil => cases member
  | cons head tail ih =>
    obtain ⟨binder, rhs, erased⟩ := head
    simp only [List.mem_cons] at member
    cases member with
    | inl equal => subst binding; simp [exprSizeBinds]
    | inr member => have bound := ih member; simp only [exprSizeBinds]; omega

omit sv in
private theorem etaReduceEnvBinds_congr
    (step₁ step₂ : List VarId → Expr → Expr × Bool) :
    ∀ (cs : List VarId) (bindings : List (VarId × Expr × Bool)),
      (∀ cs' b, b ∈ bindings → step₁ cs' b.2.1 = step₂ cs' b.2.1) →
      etaReduceEnvBinds step₁ cs bindings = etaReduceEnvBinds step₂ cs bindings
  | _, [], _ => rfl
  | cs, (v, rhs, er) :: rest, h => by
    have hhead : step₁ cs rhs = step₂ cs rhs := h cs (v, rhs, er) (.head _)
    simp only [etaReduceEnvBinds, hhead]
    have htail := etaReduceEnvBinds_congr step₁ step₂
      (if isEtaCallable cs (step₂ cs rhs).1 then v :: cs else cs.filter (· != v))
      rest (fun cs' b hb => h cs' b (.tail _ hb))
    rw [htail]

omit sv in
/-- Fuel beyond the expression size does not change the result. -/
theorem etaReduceEnvFuel_irrel (callables : List VarId) (left right : Nat) (expression : Expr)
    (leftBound : exprSize expression ≤ left) (rightBound : exprSize expression ≤ right) :
    etaReduceEnvFuel callables left expression = etaReduceEnvFuel callables right expression := by
  induction left generalizing callables right expression with
  | zero => have := exprSize_positive expression; omega
  | succ left ih =>
    cases right with
    | zero => have := exprSize_positive expression; omega
    | succ right =>
      have child : ∀ cs inner, exprSize inner < exprSize expression →
          etaReduceEnvFuel cs left inner = etaReduceEnvFuel cs right inner :=
        fun cs inner smaller => ih cs right inner (by omega) (by omega)
      have list : ∀ cs (expressions : List Expr), exprSizeList expressions < exprSize expression →
          expressions.map (etaReduceEnvFuel cs left) = expressions.map (etaReduceEnvFuel cs right) := by
        intro cs expressions bound
        apply List.map_congr_left
        intro inner member
        exact child cs inner (by have := exprSize_member_le member; omega)
      cases expression with
      | Var _ | Lit _ | Builtin _ | Error => rfl
      | Lam x body =>
        have bodyEqual := child (callables.filter (· != x)) body (by simp [exprSize])
        have inner := etaReduceEnvFuel_size (callables.filter (· != x)) right body
        simp only [etaReduceEnvFuel, bodyEqual]
        rcases reducedBody : etaReduceEnvFuel (callables.filter (· != x)) right body with ⟨body', changed⟩
        rw [reducedBody] at inner
        simp only at inner
        simp only
        cases fired : etaRuleWith callables (.Lam x body') with
        | none => rfl
        | some reduced =>
          have smaller := etaRuleWith_smaller fired
          simp only [exprSize] at smaller
          simp only
          split
          · rfl
          · rw [child callables reduced (by simp only [exprSize]; omega)]
      | Fix f body =>
        cases body
        case Lam parameter inner =>
          simp only [etaReduceEnvFuel,
            child (callables.filter (fun v => v != f && v != parameter)) inner (by simp [exprSize]; omega)]
        all_goals
          simp only [etaReduceEnvFuel]
          rw [child (callables.filter (· != f)) _ (by simp [exprSize])]
      | App function argument =>
        simp only [etaReduceEnvFuel, child callables function (by simp [exprSize]; omega),
          child callables argument (by simp [exprSize]; omega)]
      | Force inner =>
        simp only [etaReduceEnvFuel, child callables inner (by simp [exprSize])]
      | Delay inner =>
        simp only [etaReduceEnvFuel, child callables inner (by simp [exprSize])]
      | Constr tag fields =>
        simp only [etaReduceEnvFuel, list callables fields (by simp [exprSize])]
      | Case scrutinee alternatives =>
        simp only [etaReduceEnvFuel, child callables scrutinee (by simp [exprSize]; omega),
          list callables alternatives (by simp [exprSize]; omega)]
      | Let bindings body =>
        have bindsEqual :
            etaReduceEnvBinds (fun cs e => etaReduceEnvFuel cs left e) callables bindings =
            etaReduceEnvBinds (fun cs e => etaReduceEnvFuel cs right e) callables bindings := by
          apply etaReduceEnvBinds_congr
          intro cs b member
          have bound := exprSize_binding_le member
          exact child cs b.2.1 (by simp only [exprSize]; omega)
        simp only [etaReduceEnvFuel, bindsEqual,
          child (etaReduceEnvBinds (fun cs e => etaReduceEnvFuel cs right e) callables bindings).2.2
            body (by simp [exprSize]; omega)]

omit sv in
theorem etaReduceFuel_irrel (left right : Nat) (expression : Expr)
    (leftBound : exprSize expression ≤ left) (rightBound : exprSize expression ≤ right) :
    etaReduceFuel left expression = etaReduceFuel right expression :=
  etaReduceEnvFuel_irrel [] left right expression leftBound rightBound

omit sv in
/-- `etaReduce` runs `etaReduceFuel` with enough fuel: any larger fuel agrees. -/
theorem etaReduce_eq_fuel (expression : Expr) (fuel : Nat)
    (bound : exprSize expression ≤ fuel) :
    etaReduce expression = etaReduceFuel fuel expression :=
  etaReduceFuel_irrel _ _ expression (Nat.le_refl _) bound

end Moist.Verified.MIR
