import Lean
import Moist.MIR.Optimize.Advanced.EtaArity
import Moist.Verified.EtaReduce.Rule
import Moist.Verified.FixLowering
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.ConstrPairReuseSoundness
import Moist.Verified.HygieneSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Arity-Aware Eta Reduction (`etaReduceArity`)

Proves `Moist.Verified.EtaArity.etaReduceArity_refines`:
`MIRCtxRefines e (Moist.MIR.Advanced.etaReduceArity e)` for every `SemVariant`
(`.C` and `.E`), with zero `sorry`, zero `partial def`, and zero custom axioms:

1. `EtaRel` reflexivity for `ValueWellFormed`, `EnvWellFormed`, and
   `StackWellFormed`, yielding `eta_factRefines` (`FactRefines d F (Lam 0 (Apply (shift F) 1)) F`).
2. `CallableArity k v` predicate and soundness of `lamChainArity` and
   `callableArity` under dominating `FactsHold PF Γ env ρ` and
   `ArityFactsHold A env ρ`.
3. `EtaArityRel` congruence combinators (clearing shadowed binders from both `Γ`
   and `arityMap` across `.Lam`, `.Fix`, `.Let`, and `Case` lambdas, and
   preserving the mandatory outer `.Lam` directly under `.Fix`).
4. Freshness preservation (`etaArityWalk_fresh`), `EtaArityRel` for
   `etaArityWalk`, and top-level `etaReduceArity_refines`.
-/

namespace Moist.Verified.ShapeFacts.EtaArity

open Moist.CEK Moist.Plutus.Term
open Moist.MIR
open Moist.MIR.Advanced (totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)
open Moist.MIR.Advanced.EtaArity
open Moist.Verified (closedAt closedAtList renameTerm shiftRename)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ConstrPairReuse
  (varId_beq_false_symm envLookupT_extend_neq isNone_of_cons_isNone
   KeysBound.cons_env dropEnvFact_bound)

/-! ## Small environment & `EtaRel` reflexivity helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem wellSizedEnv_extend {d : Nat} {ρ : CekEnv} (a : CekValue)
    (h : Semantics.WellSizedEnv d ρ) :
    Semantics.WellSizedEnv (d + 1) (ρ.extend a) := by
  intro n hn hle
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact ⟨a, rfl⟩
    | succ m' => exact h (m' + 1) (by omega) (by omega)

private theorem eta_envRel_extend {k d : Nat} {ρ : CekEnv} {a₁ a₂ : CekValue}
    (hρ : EnvWellFormed d ρ) (ha : EtaReduce.EtaRel k a₁ a₂)
    (refl : ∀ v, ValueWellFormed v → EtaReduce.EtaRel k v v) :
    EtaReduce.EnvRel k (d + 1) (ρ.extend a₁) (ρ.extend a₂) := by
  intro n hn hnd
  match n with
  | 0 => omega
  | 1 => exact ⟨a₁, a₂, rfl, rfl, ha⟩
  | m + 2 =>
    obtain ⟨v, hl, hv⟩ := envWellFormed_lookup d hρ (n := m + 1) (by omega) (by omega)
    exact ⟨v, v, by rw [extend_lookup_succ _ _ _ (by omega)]; exact hl,
      by rw [extend_lookup_succ _ _ _ (by omega)]; exact hl, refl v hv⟩

private theorem eta_envRel_refl_of {k d : Nat} {ρ : CekEnv} (hρ : EnvWellFormed d ρ)
    (refl : ∀ v, ValueWellFormed v → EtaReduce.EtaRel k v v) :
    EtaReduce.EnvRel k d ρ ρ := by
  intro n hn hnd
  obtain ⟨v, hl, hv⟩ := envWellFormed_lookup d hρ hn hnd
  exact ⟨v, v, hl, hl, refl v hv⟩

private theorem eta_valueList_refl_of {k : Nat}
    (refl : ∀ v, ValueWellFormed v → EtaReduce.EtaRel k v v) :
    ∀ {vs : List CekValue}, ValueListWellFormed vs → ListRel (EtaReduce.EtaRel k) vs vs
  | [], _ => trivial
  | _ :: _, .cons hv hvs => ⟨refl _ hv, eta_valueList_refl_of refl hvs⟩

private theorem etaRel_refl_of_wf :
    ∀ (k : Nat) (v : CekValue), ValueWellFormed v → EtaReduce.EtaRel k v v := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hv
    cases hv with
    | vcon c => exact EtaReduce.etaRel_vcon k c
    | @vlam body ρ m henv _ hclosed =>
      refine EtaReduce.etaRel_lam fun j hj a₁ a₂ ha => ?_
      exact EtaReduce.fundamental (m + 1) body hclosed j _ _
        (eta_envRel_extend henv ha (ih j hj))
    | @vdelay body ρ m henv _ hclosed =>
      refine EtaReduce.etaRel_delay fun j hj => ?_
      exact EtaReduce.fundamental m body hclosed j ρ ρ
        (eta_envRel_refl_of henv (ih j hj))
    | vconstr tag hfs =>
      cases k with
      | zero => simp only [EtaReduce.EtaRel]
      | succ k' =>
        simp only [EtaReduce.EtaRel]
        exact ⟨trivial, eta_valueList_refl_of (ih k' (by omega)) hfs⟩
    | vbuiltin b ea hargs =>
      cases k with
      | zero => simp only [EtaReduce.EtaRel]; exact ⟨trivial, trivial⟩
      | succ k' =>
        simp only [EtaReduce.EtaRel]
        exact ⟨trivial, trivial, eta_valueList_refl_of (ih k' (by omega)) hargs⟩

private theorem eta_envRel_refl {k d : Nat} {ρ : CekEnv} (hρ : EnvWellFormed d ρ) :
    EtaReduce.EnvRel k d ρ ρ :=
  eta_envRel_refl_of hρ (etaRel_refl_of_wf k)

private theorem eta_eval_refl {k d : Nat} {ρ : CekEnv} {t : Term} (hclosed : closedAt d t = true)
    (hρ : EnvWellFormed d ρ) : EtaReduce.Eval k ρ ρ t t :=
  EtaReduce.fundamental d t hclosed k ρ ρ (eta_envRel_refl hρ)

private theorem eta_evalList_refl {k d : Nat} {ρ : CekEnv} (hρ : EnvWellFormed d ρ) :
    ∀ {ts : List Term}, closedAtList d ts = true → ListRel (EtaReduce.Eval k ρ ρ) ts ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [closedAtList, Bool.and_eq_true] at h
    exact ⟨eta_eval_refl h.1 hρ, eta_evalList_refl hρ h.2⟩

private theorem eta_stackRel_refl (k : Nat) :
    ∀ {π : Stack}, StackWellFormed π → EtaReduce.StackRel k π π
  | [], _ => EtaReduce.stackRel_nil k
  | f :: π, hs => by
    cases hs with
    | cons hf hπ =>
      have ih := eta_stackRel_refl k hπ
      cases hf with
      | force => exact EtaReduce.force_stackRel ih
      | @arg t ρ m henv _ hclosed =>
        exact EtaReduce.arg_stackRel (eta_eval_refl hclosed henv) ih
      | funV hv =>
        exact EtaReduce.funV_stackRel (etaRel_refl_of_wf k _ hv) ih
      | applyArg hv =>
        exact EtaReduce.applyArgs_stackRel (fs₁ := [_]) (fs₂ := [_])
          ⟨etaRel_refl_of_wf k _ hv, trivial⟩ ih
      | constrField tag hdone henv _ hclosed =>
        exact EtaReduce.constrField_stackRel (eta_evalList_refl henv hclosed)
          (eta_valueList_refl_of (etaRel_refl_of_wf k) hdone) ih
      | caseScrutinee henv _ hclosed =>
        exact EtaReduce.case_stackRel (EtaReduce.altsRel_of_listRel (eta_evalList_refl henv hclosed)) ih

/-- Pointwise eta rule under arbitrary `F : CekEnv → Prop`: if in every `ρ`
    satisfying `F ρ`, `f` evaluates cleanly on every stack to a `Callable` value,
    then `FactRefines d F (.Lam 0 (.Apply (renameTerm (shiftRename 1) f) (.Var 1))) f`. -/
theorem eta_factRefines {d : Nat} {F : CekEnv → Prop} {f : Term}
    (closed : closedAt d f = true)
    (returns : ∀ ρ, EnvWellFormed d ρ → d ≤ ρ.length → F ρ →
      ∃ value, BuiltinState.Callable value ∧
        ∀ π, ∃ fuel, steps fuel (.compute π ρ f) = .ret π value) :
    FactRefines d F (.Lam 0 (.Apply (renameTerm (shiftRename 1) f) (.Var 1))) f := by
  intro ρ π henv hlen hπ hF
  obtain ⟨value, callable, hret⟩ := returns ρ henv hlen hF
  refine obsRefines_of_forall_k fun k => ?_
  have hstk := eta_stackRel_refl k hπ
  have henvRel := eta_envRel_refl (k := k) henv
  obtain ⟨fuel, returned⟩ := hret π
  apply EtaReduce.obsRefinesK_right_unsteps (n := fuel)
  rw [returned]
  refine EtaReduce.obsRefinesK_left_budget (n := 1) rfl (fun _ h => by cases h) (fun h => by cases h) ?_
  refine EtaReduce.ret_obs (EtaReduce.etaRel_closure callable ?_) (EtaReduce.stackRel_mono (by omega) hstk)
  intro j' hj' a₁ a₂ ha i hi σ₁ σ₂ hσ
  obtain ⟨fuel', returned'⟩ := hret (.arg (.Var 1) (ρ.extend a₂) :: σ₂)
  have target : steps (fuel' + 2) (.compute (.arg (.Var 1) (ρ.extend a₂) :: σ₂) ρ f) =
      .ret (.funV value :: σ₂) a₂ := by
    rw [steps_trans, returned']; rfl
  rw [← target]
  apply EtaReduce.obsRefinesK_right_steps
  match i with
  | 0 => exact obsRefinesK_zero_compute
  | i + 1 =>
    refine EtaReduce.obsRefinesK_left_budget (n := 1) rfl (fun _ h => by cases h) (fun h => by cases h) ?_
    simp only [Nat.add_sub_cancel]
    have shifted := EtaReduce.rename_eval (shiftRename 1) id
      (FundamentalRefines.is0preserving_shiftRename (by omega))
      FundamentalRefines.is0preserving_id d f closed i
      (EtaReduce.envRel_shift a₁ (EtaReduce.envRel_mono (show i ≤ k by omega) henvRel))
    rw [Moist.Verified.renameTerm_id] at shifted
    have argument : EtaReduce.Eval i (ρ.extend a₁) (ρ.extend a₂) (.Var 1) (.Var 1) :=
      EtaReduce.fundamental 1 (.Var 1) (by simp [closedAt]) i _ _
        (fun n hn hnd => by
          have : n = 1 := by omega
          subst this
          exact ⟨a₁, a₂, rfl, rfl, EtaReduce.etaRel_mono (by omega) ha⟩)
    exact shifted i (Nat.le_refl _) _ _
      (EtaReduce.arg_stackRel argument (EtaReduce.stackRel_mono (by omega) hσ))

private theorem factRefines_let_wf {d : Nat} {F G : CekEnv → Prop} {r b b' : Term} (n n' : Nat)
    (closedR : closedAt d r = true)
    (hG : ∀ ρ v, EnvWellFormed d ρ → d ≤ ρ.length → F ρ → Halts ρ r v → G (ρ.extend v))
    (hb : FactRefines (d + 1) G b b') :
    FactRefines d F (.Apply (.Lam n b) r) (.Apply (.Lam n' b') r) := by
  intro ρ π henv hlen hπ hF
  apply obsRefines_of_steps 3 3
  apply obsRefines_of_continuation
  intro v hv
  apply obsRefines_of_step
  have hvwf := halts_wellFormed henv hlen closedR hv
  exact hb (ρ.extend v) π (envWellFormed_extend d henv hlen hvwf)
    (by simp [CekEnv.extend, CekEnv.length]; omega) hπ (hG ρ v henv hlen hF hv)

/-! ## `CallableArity` and Soundness of `lamChainArity` / `callableArity` -/

/-- A runtime value `v` accepts at least `k` value arguments cleanly (never
    failing or diverging on intermediate partial applications). -/
def CallableArity : Nat → CekValue → Prop
  | 0, _ => True
  | 1, v => BuiltinState.Callable v
  | k + 2, .VLam body ρ =>
    ∀ (a : CekValue), ∃ w,
      (∀ π, ∃ fuel, steps fuel (.compute π (ρ.extend a) body) = .ret π w) ∧
      CallableArity (k + 1) w
  | k + 2, .VBuiltin _ _ ea => k + 2 ≤ seqVArity ea
  | _ + 2, _ => False

theorem callableArity_to_callable :
    ∀ {k : Nat} {v : CekValue}, k ≥ 1 → CallableArity k v → BuiltinState.Callable v
  | 0, _, hk, _ => by omega
  | 1, _, _, h => h
  | _ + 2, .VLam _ _, _, _ => trivial
  | k + 2, .VBuiltin _ _ ea, _, h => by
    change ea.head = .argV
    cases ea with
    | one kind =>
      cases kind with
      | argV => rfl
      | argQ => unfold CallableArity seqVArity at h; omega
    | more kind rest =>
      cases kind with
      | argV => rfl
      | argQ => unfold CallableArity seqVArity at h; omega
  | _ + 2, .VCon _, _, h => False.elim h
  | _ + 2, .VDelay _ _, _, h => False.elim h
  | _ + 2, .VConstr _ _, _, h => False.elim h

theorem callableArity_vbuiltin_of_seqVArity :
    ∀ {b : BuiltinFun} {args : List CekValue} {ea : ExpectedArgs},
      seqVArity ea ≥ 1 → CallableArity (seqVArity ea) (.VBuiltin b args ea)
  | b, args, ea, h => by
    cases hseq : seqVArity ea with
    | zero => rw [hseq] at h; omega
    | succ m =>
      cases m with
      | zero =>
        change ea.head = .argV
        cases ea with
        | one kind =>
          cases kind with
          | argV => rfl
          | argQ => simp [seqVArity] at hseq
        | more kind rest =>
          cases kind with
          | argV => rfl
          | argQ => simp [seqVArity] at hseq
      | succ m' =>
        simp only [CallableArity, hseq, Nat.le_refl]

theorem callableArity_apply :
    ∀ {k : Nat} {wf wa : CekValue},
      k ≥ 2 → CallableArity k wf →
      ∃ w, (∀ π, ∃ fuel, steps fuel (.ret (.funV wf :: π) wa) = .ret π w) ∧
        CallableArity (k - 1) w
  | 0, _, _, hk, _ => by omega
  | 1, _, _, hk, _ => by omega
  | k + 2, wf, wa, _, hwf => by
    cases wf with
    | VLam body ρ₀ =>
      obtain ⟨w, hret, hca⟩ := hwf wa
      refine ⟨w, fun π => ?_, hca⟩
      obtain ⟨fuel, hfuel⟩ := hret π
      exact ⟨1 + fuel, by rw [steps_trans]; exact hfuel⟩
    | VBuiltin b args ea =>
      have hseq : k + 2 ≤ seqVArity ea := hwf
      cases ea with
      | one kind =>
        cases kind <;> simp [seqVArity] at hseq
      | more kind rest =>
        cases kind with
        | argQ => simp [seqVArity] at hseq
        | argV =>
          simp only [seqVArity] at hseq
          have hrest : k + 1 ≤ seqVArity rest := by omega
          refine ⟨.VBuiltin b (wa :: args) rest, fun π => ⟨1, rfl⟩, ?_⟩
          cases k with
          | zero =>
            simp only [Nat.zero_add]
            exact callableArity_to_callable (by omega)
              (callableArity_vbuiltin_of_seqVArity (by omega) :
                CallableArity (seqVArity rest) (.VBuiltin b (wa :: args) rest))
          | succ k' => exact hrest
    | VCon _ | VDelay _ _ | VConstr _ _ => exact False.elim hwf

theorem lamChainArity_returns :
    ∀ (e : Expr) (env : List VarId) (t : Term) (ρ : CekEnv),
      Semantics.WellSizedEnv env.length ρ →
      lowerTotalExpr env e = some t →
      lamChainArity e ≥ 1 →
      ∃ v, (∀ π, ∃ fuel, steps fuel (.compute π ρ t) = .ret π v) ∧
        CallableArity (lamChainArity e) v
  | .Lam x body, env, t, ρ, hws, hlow, _ => by
    rw [MIR.lowerTotalExpr_lam] at hlow
    obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hlow
    simp only [lamChainArity]
    cases hsub : lamChainArity body with
    | zero =>
      exact ⟨.VLam tb ρ, fun π => ⟨1, rfl⟩, trivial⟩
    | succ m =>
      rw [show 1 + (m + 1) = m + 2 by omega]
      refine ⟨.VLam tb ρ, fun π => ⟨1, rfl⟩, fun a => ?_⟩
      obtain ⟨w, hret, hca⟩ := lamChainArity_returns body (x :: env) tb (ρ.extend a)
        (wellSizedEnv_extend a hws) htb (by omega)
      rw [hsub] at hca
      exact ⟨w, hret, hca⟩
  | .Fix r body, env, t, ρ, hws, hlow, hne => by
    cases body with
    | Lam x inner =>
      rw [MIR.lowerTotalExpr_fix_lam_canonical] at hlow
      obtain ⟨ti, hti, rfl⟩ := Option.map_eq_some_iff.mp hlow
      let s : VarId := ⟨maxUidExpr (expandFix inner) + 1, .gen, "s"⟩
      have hti' : lowerTotalExpr (x :: r :: s :: env) inner = some ti := hti
      simp only [lamChainArity]
      cases hsub : lamChainArity inner with
      | zero =>
        exact ⟨FixLowering.recU ρ ti, fun π => ⟨16, FixLowering.steps_fixLamWrapUplc π ρ ti⟩, trivial⟩
      | succ m =>
        rw [show 1 + (m + 1) = m + 2 by omega]
        refine ⟨FixLowering.recU ρ ti, fun π => ⟨16, FixLowering.steps_fixLamWrapUplc π ρ ti⟩, fun a => ?_⟩
        have hws3 : Semantics.WellSizedEnv (x :: r :: s :: env).length
            (((ρ.extend (FixLowering.fnU ρ ti)).extend (FixLowering.etaU ρ ti)).extend a) :=
          wellSizedEnv_extend a (wellSizedEnv_extend _ (wellSizedEnv_extend _ hws))
        obtain ⟨w, hret, hca⟩ := lamChainArity_returns inner (x :: r :: s :: env) ti
          (((ρ.extend (FixLowering.fnU ρ ti)).extend (FixLowering.etaU ρ ti)).extend a)
          hws3 hti' (by omega)
        rw [hsub] at hca
        exact ⟨w, hret, hca⟩
    | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env r _ (fun _ _ h => by cases h)] at hlow
      cases hlow
  | .Builtin b, env, t, ρ, hws, hlow, hne => by
    simp only [lamChainArity, builtinSeqVArity] at hne ⊢
    cases hrem : builtinRemainder (.Builtin b) with
    | none => rw [hrem] at hne; simp at hne
    | some rem =>
      rw [hrem] at hne
      obtain ⟨builtin, args, hret⟩ := BuiltinState.builtinRemainder_returns
        (expandFix (.Builtin b)) env t rem
        (BuiltinState.builtinRemainder_expandFix (.Builtin b) rem hrem) hlow ρ hws
      exact ⟨.VBuiltin builtin args rem, hret, callableArity_vbuiltin_of_seqVArity hne⟩
  | .Force inner, env, t, ρ, hws, hlow, hne => by
    simp only [lamChainArity, builtinSeqVArity] at hne ⊢
    cases hrem : builtinRemainder (.Force inner) with
    | none => rw [hrem] at hne; simp at hne
    | some rem =>
      rw [hrem] at hne
      obtain ⟨builtin, args, hret⟩ := BuiltinState.builtinRemainder_returns
        (expandFix (.Force inner)) env t rem
        (BuiltinState.builtinRemainder_expandFix (.Force inner) rem hrem) hlow ρ hws
      exact ⟨.VBuiltin builtin args rem, hret, callableArity_vbuiltin_of_seqVArity hne⟩
  | .App fn arg, env, t, ρ, hws, hlow, hne => by
    simp only [lamChainArity, builtinSeqVArity] at hne ⊢
    cases hrem : builtinRemainder (.App fn arg) with
    | none => rw [hrem] at hne; simp at hne
    | some rem =>
      rw [hrem] at hne
      obtain ⟨builtin, args, hret⟩ := BuiltinState.builtinRemainder_returns
        (expandFix (.App fn arg)) env t rem
        (BuiltinState.builtinRemainder_expandFix (.App fn arg) rem hrem) hlow ρ hws
      exact ⟨.VBuiltin builtin args rem, hret, callableArity_vbuiltin_of_seqVArity hne⟩
  | .Var _, _, _, _, _, _, hne => by simp [lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Lit _, _, _, _, _, _, hne => by simp [lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Error, _, _, _, _, _, hne => by simp [lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Delay _, _, _, _, _, _, hne => by simp [lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Constr _ _, _, _, _, _, _, hne => by simp [lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Case _ _, _, _, _, _, _, hne => by simp [lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Let _ _, _, _, _, _, _, hne => by simp [lamChainArity, builtinSeqVArity, builtinRemainder] at hne

/-! ## `ArityFactsBound`, `ArityFactsHold`, and `EtaArityRel` -/

def ArityFactsBound (A : List (VarId × Nat)) (env : List VarId) : Prop :=
  ∀ entry ∈ A, (envLookupT env entry.1).isSome = true

def ArityFactHolds (entry : VarId × Nat) (env : List VarId) (ρ : CekEnv) : Prop :=
  entry.2 ≥ 1 →
    ∃ i val, envLookupT env entry.1 = some i ∧ ρ.lookup (i + 1) = some val ∧
      CallableArity entry.2 val

def ArityFactsHold (A : List (VarId × Nat)) (env : List VarId) (ρ : CekEnv) : Prop :=
  ∀ entry ∈ A, ArityFactHolds entry env ρ

def EtaArityFacts (Γ : List (VarId × Expr)) (A : List (VarId × Nat))
    (env : List VarId) (ρ : CekEnv) : Prop :=
  FactsHold PF Γ env ρ ∧ ArityFactsHold A env ρ

def EtaArityRel (Γ : List (VarId × Expr)) (A : List (VarId × Nat)) (e e' : Expr) : Prop :=
  ∀ env t, EnvDistinct env → freshIn env e = true → KeysBound Γ env → FactsScoped Γ env →
    ArityFactsBound A env → lowerTotalExpr env e = some t →
    ∃ t', lowerTotalExpr env e' = some t' ∧ FactRefines env.length (EtaArityFacts Γ A env) t t'

omit sv in
theorem ArityFactsBound.nil (env : List VarId) : ArityFactsBound [] env := by
  intro _ h; cases h

theorem ArityFactsHold.nil (env : List VarId) (ρ : CekEnv) : ArityFactsHold [] env ρ := by
  intro _ h; cases h

omit sv in
theorem ArityFactsBound.cons_env {A : List (VarId × Nat)} {env : List VarId}
    (h : ArityFactsBound A env) (y : VarId) : ArityFactsBound A (y :: env) := by
  intro entry hmem
  have := h entry hmem
  rw [envLookupT_cons]; split <;> simp_all [Option.isSome_map]

omit sv in
theorem ArityFactsBound.add {A : List (VarId × Nat)} {env : List VarId} {v : VarId} {a : Nat}
    (h : ArityFactsBound A env) (hv : (envLookupT env v).isSome = true) :
    ArityFactsBound ((v, a) :: A) env := by
  intro entry hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hv
  · exact h entry hmem

omit sv in
theorem dropArity_bound {A : List (VarId × Nat)} {env : List VarId} {y : VarId}
    (hA : ArityFactsBound A env) (hy : (envLookupT env y).isNone = true) :
    dropArity y A = A := by
  unfold dropArity
  induction A with
  | nil => rfl
  | cons entry rest ih =>
    have hmem := hA entry (.head _)
    have hneq := envLookupT_extend_neq hmem hy
    rw [List.filter_cons_of_pos (by simp [hneq]), ih (fun e he => hA e (.tail _ he))]

theorem ArityFactHolds.extend {entry : VarId × Nat} {env : List VarId} {ρ : CekEnv} {y : VarId}
    (w : CekValue) (h : ArityFactHolds entry env ρ)
    (hb : (envLookupT env entry.1).isSome = true) (hy : (envLookupT env y).isNone = true) :
    ArityFactHolds entry (y :: env) (ρ.extend w) := by
  intro ha
  obtain ⟨i, val, hi, hlook, hca⟩ := h ha
  have hne := envLookupT_extend_neq hb hy
  refine ⟨i + 1, val, ?_, hlook, hca⟩
  rw [envLookupT_cons_neq y entry.1 env (varId_beq_false_symm hne), hi]; rfl

theorem ArityFactsHold.extend {A : List (VarId × Nat)} {env : List VarId} {ρ : CekEnv}
    {y : VarId} (w : CekValue) (h : ArityFactsHold A env ρ)
    (hA : ArityFactsBound A env) (hy : (envLookupT env y).isNone = true) :
    ArityFactsHold A (y :: env) (ρ.extend w) :=
  fun entry hmem => (h entry hmem).extend w (hA entry hmem) hy

theorem ArityFactsHold.add {A : List (VarId × Nat)} {env : List VarId} {ρ : CekEnv}
    {v : VarId} {a : Nat} (h : ArityFactsHold A env ρ)
    (hv : ArityFactHolds (v, a) env ρ) : ArityFactsHold ((v, a) :: A) env ρ := by
  intro entry hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hv
  · exact h entry hmem

theorem EtaArityFacts.extend {Γ : List (VarId × Expr)} {A : List (VarId × Nat)}
    {env : List VarId} {ρ : CekEnv} {y : VarId} (w : CekValue)
    (h : EtaArityFacts Γ A env ρ) (hA : ArityFactsBound A env)
    (hy : (envLookupT env y).isNone = true) (hnone : Γ.find? (fun e => e.1 == y) = none) :
    EtaArityFacts Γ A (y :: env) (ρ.extend w) :=
  ⟨FactsHold.extend w h.1 hnone, h.2.extend w hA hy⟩

theorem callableArity_returns :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (A : List (VarId × Nat))
      (env : List VarId) (t : Term) (ρ : CekEnv),
      EnvDistinct env → freshIn env e = true →
      EnvWellFormed env.length ρ → env.length ≤ ρ.length →
      EtaArityFacts Γ A env ρ →
      lowerTotalExpr env e = some t →
      callableArity Γ A e ≥ 1 →
      ∃ v, (∀ π, ∃ fuel, steps fuel (.compute π ρ t) = .ret π v) ∧
        CallableArity (callableArity Γ A e) v
  | .Var v, Γ, A, env, t, ρ, _, _, _, _, hF, hlow, hne => by
    simp only [callableArity] at hne ⊢
    cases hf : A.find? (·.1 == v) with
    | none => rw [hf] at hne; simp at hne
    | some entry =>
      rw [hf] at hne
      simp only [Option.map_some, Option.getD_some] at hne ⊢
      have hmem := List.mem_of_find?_eq_some hf
      have hbeq : (entry.1 == v) = true := by simpa using List.find?_some hf
      obtain ⟨i, val, hi, hlook, hca⟩ := hF.2 entry hmem hne
      rw [envLookupT_congr hbeq env] at hi
      rw [lowerTotalExpr_var, hi] at hlow
      cases hlow
      exact ⟨val, fun π => ⟨1, by simp [steps, step, hlook]⟩, hca⟩
  | .App fn arg, Γ, A, env, t, ρ, hd, hfresh, henv, hlen, hF, hlow, hne => by
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
    simp only [callableArity] at hne ⊢
    split at hne
    · rename_i hsafe
      rw [if_pos hsafe]
      have hfn_ge : callableArity Γ A fn ≥ 2 := by omega
      obtain ⟨wf, hret_f, hca_f⟩ :=
        callableArity_returns fn Γ A env tf ρ hd hfresh.1 henv hlen hF htf (by omega)
      obtain ⟨wa, hwa⟩ : ∃ wa, Halts ρ ta wa := by
        rcases Bool.or_eq_true_iff.mp hsafe with hpure | htf'
        · exact Purity.isPure_halts (expandFix arg) ta env ρ
            (Purity.isPure_expandFix arg hpure) hta (wellSized_of_wellFormed henv)
        · exact totalWithFacts_sound PF_hP 64 Γ arg (Bool.and_eq_true_iff.mp htf').1
            hF.1 hd hfresh.2 (wellSized_of_wellFormed henv) hta
      obtain ⟨w, hret_app, hca_w⟩ := callableArity_apply (wa := wa) hfn_ge hca_f
      refine ⟨w, fun π => ?_, hca_w⟩
      obtain ⟨ff, hff⟩ := hret_f (.arg ta ρ :: π)
      obtain ⟨fa, hfa⟩ := Purity.compute_to_ret_from_halt ρ ta wa (.funV wf :: π) hwa
      obtain ⟨fb, hfb⟩ := hret_app π
      refine ⟨1 + ff + 1 + fa + fb, ?_⟩
      rw [show 1 + ff + 1 + fa + fb = 1 + (ff + (1 + (fa + fb))) by omega, steps_trans]
      change steps (ff + (1 + (fa + fb))) (.compute (.arg ta ρ :: π) ρ tf) = _
      rw [steps_trans, hff, steps_trans]
      change steps (fa + fb) (.compute (.funV wf :: π) ρ ta) = _
      rw [steps_trans, hfa]
      exact hfb
    · omega
  | .Lam x body, Γ, A, env, t, ρ, _, _, henv, _, _, hlow, hne =>
    lamChainArity_returns (.Lam x body) env t ρ (wellSized_of_wellFormed henv) hlow hne
  | .Fix r body, Γ, A, env, t, ρ, _, _, henv, _, _, hlow, hne =>
    lamChainArity_returns (.Fix r body) env t ρ (wellSized_of_wellFormed henv) hlow hne
  | .Builtin b, Γ, A, env, t, ρ, _, _, henv, _, _, hlow, hne =>
    lamChainArity_returns (.Builtin b) env t ρ (wellSized_of_wellFormed henv) hlow hne
  | .Force inner, Γ, A, env, t, ρ, _, _, henv, _, _, hlow, hne =>
    lamChainArity_returns (.Force inner) env t ρ (wellSized_of_wellFormed henv) hlow hne
  | .Lit _, _, _, _, _, _, _, _, _, _, _, _, hne => by
    simp [callableArity, lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Error, _, _, _, _, _, _, _, _, _, _, _, hne => by
    simp [callableArity, lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Delay _, _, _, _, _, _, _, _, _, _, _, _, hne => by
    simp [callableArity, lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Constr _ _, _, _, _, _, _, _, _, _, _, _, _, hne => by
    simp [callableArity, lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Case _ _, _, _, _, _, _, _, _, _, _, _, _, hne => by
    simp [callableArity, lamChainArity, builtinSeqVArity, builtinRemainder] at hne
  | .Let _ _, _, _, _, _, _, _, _, _, _, _, _, hne => by
    simp [callableArity, lamChainArity, builtinSeqVArity, builtinRemainder] at hne

/-! ## `EtaArityRel` Combinators -/

theorem EtaArityRel.refl (Γ : List (VarId × Expr)) (A : List (VarId × Nat)) (e : Expr) :
    EtaArityRel Γ A e e :=
  fun _ t _ _ _ _ _ h => ⟨t, h, FactRefines.refl _ _ _⟩

theorem EtaArityRel.to_factRel {Γ : List (VarId × Expr)} {e e' : Expr} (h : EtaArityRel Γ [] e e') :
    FactRel (fun _ => True) PF Γ e e' := by
  intro env t _ hd hf hk hs hlow
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs (ArityFactsBound.nil env) hlow
  exact ⟨t', ht', hr.mono fun ρ hF => ⟨hF, ArityFactsHold.nil env ρ⟩⟩

theorem EtaArityRel.trans {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {a b c : Expr}
    (h₁ : EtaArityRel Γ A a b) (h₂ : EtaArityRel Γ A b c)
    (hfr : ∀ env, freshIn env a = true → freshIn env b = true) :
    EtaArityRel Γ A a c := by
  intro env t hd hf hk hs hA hlow
  obtain ⟨t', ht', r₁⟩ := h₁ env t hd hf hk hs hA hlow
  obtain ⟨t'', ht'', r₂⟩ := h₂ env t' hd (hfr env hf) hk hs hA ht'
  exact ⟨t'', ht'', r₁.trans r₂⟩

theorem EtaArityRel.congr_left {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {e₀ e e' : Expr}
    (h : EtaArityRel Γ A e₀ e')
    (hlow : ∀ env, lowerTotalExpr env e = lowerTotalExpr env e₀)
    (hfresh : ∀ avoid, freshIn avoid e = freshIn avoid e₀) : EtaArityRel Γ A e e' := by
  intro env t hd hf hk hs hA ht
  rw [hfresh] at hf; rw [hlow] at ht
  exact h env t hd hf hk hs hA ht

theorem EtaArityRel.congr_right {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {e e₀ e' : Expr}
    (h : EtaArityRel Γ A e e₀)
    (hlow : ∀ env, lowerTotalExpr env e' = lowerTotalExpr env e₀) : EtaArityRel Γ A e e' := by
  intro env t hd hf hk hs hA ht
  obtain ⟨t', ht', hr⟩ := h env t hd hf hk hs hA ht
  exact ⟨t', by rw [hlow]; exact ht', hr⟩

theorem EtaArityRel.lam_drop {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {x : VarId}
    {b b' : Expr} (h : EtaArityRel (dropEnvFact x Γ) (dropArity x A) b b') :
    EtaArityRel Γ A (.Lam x b) (.Lam x b') := by
  intro env t hd hfresh hk hs hA hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hd', hk', hs', hnone⟩ := enter_binder hd hk hs hfresh.1
  have hk_eq := dropEnvFact_bound hk hfresh.1
  have hA_eq := dropArity_bound hA hfresh.1
  have hA' := hA.cons_env x
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_lam_some hlow
  obtain ⟨tb', htb', hr⟩ := h (x :: env) tb hd' hfresh.2 (by rw [hk_eq]; exact hk')
    (by rw [hk_eq]; exact hs') (by rw [hA_eq]; exact hA') htb
  rw [hk_eq, hA_eq] at hr
  refine ⟨.Lam 0 tb', by rw [MIR.lowerTotalExpr_lam, htb']; rfl, ?_⟩
  exact factRefines_lam 0 0 (by simpa using MIR.lowerTotalExpr_closedAt htb)
    (by simpa using MIR.lowerTotalExpr_closedAt htb')
    (fun ρ v hF => EtaArityFacts.extend v hF hA hfresh.1 hnone) (by simpa using hr)

theorem EtaArityRel.fix_lam_drop {Γ : List (VarId × Expr)} {A : List (VarId × Nat)}
    {r x : VarId} {b b' : Expr}
    (h : EtaArityRel (dropEnvFact x (dropEnvFact r Γ)) (dropArity x (dropArity r A)) b b') :
    EtaArityRel Γ A (.Fix r (.Lam x b)) (.Fix r (.Lam x b')) := by
  intro env t hd hfresh hk hsc hA hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨hf, hx, hb⟩ := hfresh
  have hfx_none : (envLookupT env x).isNone = true := isNone_of_cons_isNone hx
  have hk_eq : dropEnvFact x (dropEnvFact r Γ) = Γ := by
    rw [dropEnvFact_bound hk hf, dropEnvFact_bound hk hfx_none]
  have hA_eq : dropArity x (dropArity r A) = A := by
    rw [dropArity_bound hA hf, dropArity_bound hA hfx_none]
  rw [hk_eq, hA_eq] at h
  let s : VarId := ⟨envMax env + maxUidExpr b + maxUidExpr (expandFix b) +
    maxUidExpr (expandFix b') + r.uid + x.uid + 1, .source, "s"⟩
  have hs_env : envLookupT env s = none := envLookupT_none_of_gt env s (by simp [s]; omega)
  have hs_b : (freeVars (expandFix b)).contains s = false := maxUidExpr_fresh _ _ (by simp [s]; omega)
  have hs_b' : (freeVars (expandFix b')).contains s = false := maxUidExpr_fresh _ _ (by simp [s]; omega)
  rw [lowerTotalExpr_fix_lam_with_fresh env r x b s hs_b] at hlow
  cases htb : lowerTotal (x :: r :: s :: env) (expandFix b) with
  | none => rw [htb] at hlow; cases hlow
  | some tb =>
    rw [htb] at hlow; cases hlow
    have hfs : (r == s) = false := by rw [VarId.beq_false_iff]; right; simp [s]; omega
    have hxs : (x == s) = false := by rw [VarId.beq_false_iff]; right; simp [s]; omega
    have hf' : (envLookupT (s :: env) r).isNone = true := by
      rw [envLookupT_cons]
      have : (s == r) = false := varId_beq_false_symm hfs
      simp only [this, Bool.false_eq_true, if_false]; simpa using hf
    have hx' : (envLookupT (r :: s :: env) x).isNone = true := by
      have hsx : (s == x) = false := varId_beq_false_symm hxs
      have hx2 := hx
      rw [envLookupT_cons] at hx2 ⊢
      split
      · rename_i hfx; simp [hfx] at hx2
      · rename_i hfx
        simp only [hfx, Bool.false_eq_true, if_false, Option.isNone_map] at hx2 ⊢
        rw [envLookupT_cons]
        simp only [hsx, Bool.false_eq_true, if_false, Option.isNone_map]; exact hx2
    obtain ⟨hd₁, hk₁, hs₁, hn₁⟩ := enter_binder (x := s) hd hk hsc (by simp [hs_env])
    obtain ⟨hd₂, hk₂, hs₂, hn₂⟩ := enter_binder hd₁ hk₁ hs₁ hf'
    obtain ⟨hd₃, hk₃, hs₃, hn₃⟩ := enter_binder hd₂ hk₂ hs₂ hx'
    have hA₁ := hA.cons_env s
    have hA₂ := hA₁.cons_env r
    have hA₃ := hA₂.cons_env x
    have hfresh₃ : freshIn (x :: r :: s :: env) b = true := by
      refine freshIn_avoids b hb ?_
      intro y hy
      rw [envLookupT_cons] at hy ⊢
      split
      · simp
      · rename_i hxy
        simp only [hxy, Bool.false_eq_true, if_false, Option.isSome_map] at hy ⊢
        rw [envLookupT_cons] at hy ⊢
        split
        · simp
        · rename_i hfy
          simp only [hfy, Bool.false_eq_true, if_false, Option.isSome_map] at hy ⊢
          rw [envLookupT_cons] at hy
          split at hy
          · rename_i hsy
            right
            have := (VarId.beq_true_iff s y).mp hsy
            simp [s] at this; omega
          · left; simpa using hy
    obtain ⟨tb', htb', hr⟩ := h (x :: r :: s :: env) tb hd₃ hfresh₃ hk₃ hs₃ hA₃ htb
    refine ⟨fixLamWrapUplc tb', ?_, ?_⟩
    · rw [lowerTotalExpr_fix_lam_with_fresh env r x b' s hs_b']
      change (lowerTotalExpr (x :: r :: s :: env) b').map fixLamWrapUplc = _
      rw [htb']; rfl
    · have cb := MIR.lowerTotalExpr_closedAt htb
      have cb' := MIR.lowerTotalExpr_closedAt htb'
      simp only [List.length_cons] at cb cb'
      apply fixLamWrapUplc_factRefines (by simpa [Nat.add_assoc] using cb)
        (by simpa [Nat.add_assoc] using cb')
      simp only [List.length_cons] at hr
      apply hr.mono
      rintro ρ ⟨ρ₀, v₁, v₂, v₃, hF, rfl⟩
      exact EtaArityFacts.extend v₃
        (EtaArityFacts.extend v₂
          (EtaArityFacts.extend v₁ hF hA (by simp [hs_env]) hn₁) hA₁ hf' hn₂) hA₂ hx' hn₃

theorem EtaArityRel.force {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {b b' : Expr}
    (h : EtaArityRel Γ A b b') : EtaArityRel Γ A (.Force b) (.Force b') := by
  intro env t hd hfresh hk hs hA hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hA htb
  exact ⟨.Force tb', by rw [MIR.lowerTotalExpr_force, htb']; rfl, factRefines_force hr⟩

theorem EtaArityRel.delay {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {b b' : Expr}
    (h : EtaArityRel Γ A b b') : EtaArityRel Γ A (.Delay b) (.Delay b') := by
  intro env t hd hfresh hk hs hA hlow
  simp only [freshIn] at hfresh
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_delay_some hlow
  obtain ⟨tb', htb', hr⟩ := h env tb hd hfresh hk hs hA htb
  refine ⟨.Delay tb', by rw [MIR.lowerTotalExpr_delay, htb']; rfl, ?_⟩
  exact factRefines_delay (MIR.lowerTotalExpr_closedAt htb) (MIR.lowerTotalExpr_closedAt htb') hr

theorem EtaArityRel.app {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {f f' a a' : Expr}
    (hf : EtaArityRel Γ A f f') (ha : EtaArityRel Γ A a a') :
    EtaArityRel Γ A (.App f a) (.App f' a') := by
  intro env t hd hfresh hk hs hA hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tf', htf', hrf⟩ := hf env tf hd hfresh.1 hk hs hA htf
  obtain ⟨ta', hta', hra⟩ := ha env ta hd hfresh.2 hk hs hA hta
  refine ⟨.Apply tf' ta', by rw [MIR.lowerTotalExpr_app, htf', hta']; rfl, ?_⟩
  exact factRefines_apply hrf hra (MIR.lowerTotalExpr_closedAt htf') (MIR.lowerTotalExpr_closedAt hta)

theorem EtaArityRel.list {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} :
    ∀ {es es' : List Expr}, ListRel (EtaArityRel Γ A) es es' →
      ∀ env ts, EnvDistinct env → freshInList env es = true → KeysBound Γ env →
        FactsScoped Γ env → ArityFactsBound A env →
        MIR.lowerTotalExprList env es = some ts →
        ∃ ts', MIR.lowerTotalExprList env es' = some ts' ∧
          ListRel (FactRefines env.length (EtaArityFacts Γ A env)) ts ts'
  | [], [], _, env, ts, _, _, _, _, _, h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => absurd h id
  | e :: es, e' :: es', h, env, ts, hd, hfresh, hk, hs, hA, hlow => by
    simp only [freshInList, Bool.and_eq_true] at hfresh
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases he : lowerTotalExpr env e with
    | none => rw [he] at hlow; cases hlow
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at hlow; cases hlow
      | some tes =>
        rw [he, hes] at hlow; cases hlow
        obtain ⟨te', hte', hr⟩ := h.1 env te hd hfresh.1 hk hs hA he
        obtain ⟨tes', htes', hrs⟩ := EtaArityRel.list h.2 env tes hd hfresh.2 hk hs hA hes
        refine ⟨te' :: tes', by rw [MIR.lowerTotalExprList_cons, hte', htes']; rfl, hr, hrs⟩

theorem EtaArityRel.constr {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {tag : Nat}
    {es es' : List Expr} (h : ListRel (EtaArityRel Γ A) es es') :
    EtaArityRel Γ A (.Constr tag es) (.Constr tag es') := by
  intro env t hd hfresh hk hs hA hlow
  simp only [freshIn] at hfresh
  rw [MIR.lowerTotalExpr_constr_of_list] at hlow
  cases hes : MIR.lowerTotalExprList env es with
  | none => rw [hes] at hlow; cases hlow
  | some ts =>
    rw [hes] at hlow; cases hlow
    obtain ⟨ts', hts', hr⟩ := EtaArityRel.list h env ts hd hfresh hk hs hA hes
    refine ⟨.Constr tag ts', by rw [MIR.lowerTotalExpr_constr_of_list, hts']; rfl, ?_⟩
    exact factRefines_constr hr (lowerTotalExprList_closedAtList hes)
      (lowerTotalExprList_closedAtList hts')

theorem EtaArityRel.case {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {s s' : Expr}
    {alts alts' : List Expr} (hs : EtaArityRel Γ A s s')
    (halts : ListRel (EtaArityRel Γ A) alts alts') :
    EtaArityRel Γ A (.Case s alts) (.Case s' alts') := by
  intro env t hd hfresh hk hsc hA hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
  obtain ⟨ts', hts', hr⟩ := hs env ts hd hfresh.1 hk hsc hA hts
  obtain ⟨talts', htalts', hra⟩ := EtaArityRel.list halts env talts hd hfresh.2 hk hsc hA htalts
  refine ⟨.Case ts' talts', by rw [MIR.lowerTotalExpr_case_of_list, hts', htalts']; rfl, ?_⟩
  exact factRefines_case hr hra (MIR.lowerTotalExpr_closedAt hts')
    (lowerTotalExprList_closedAtList htalts)

theorem EtaArityRel.let_single {Γ : List (VarId × Expr)} {A : List (VarId × Nat)} {x : VarId}
    {er : Bool} {r r' body body' : Expr}
    (hr : EtaArityRel Γ A r r')
    (hfr' : ∀ env, freshIn env r = true → freshIn env r' = true)
    (hbody : EtaArityRel ((x, r') :: dropEnvFact x Γ)
      (if callableArity Γ A r' ≥ 1 then (x, callableArity Γ A r') :: dropArity x A
       else dropArity x A)
      body body') :
    EtaArityRel Γ A (.Let [(x, r, er)] body) (.Let [(x, r', er)] body') := by
  intro env t hd hfresh hk hsc hA hlow
  rw [freshIn_let_single] at hfresh
  simp only [Bool.and_eq_true] at hfresh
  obtain ⟨⟨hfr, hx⟩, hfb⟩ := hfresh
  obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
  obtain ⟨tr', htr', hrr⟩ := hr env tr hd hfr hk hsc hA htr
  have hk_eq := dropEnvFact_bound hk hx
  have hA_eq := dropArity_bound hA hx
  have hk' : KeysBound ((x, r') :: Γ) (x :: env) := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [envLookupT_cons, varId_beq_self]
    · exact hk.cons x entry hmem
  have hs' : FactsScoped ((x, r') :: Γ) (x :: env) := hsc.push (by simp [htr'])
  have hk'' : KeysBound ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hk'
  have hs'' : FactsScoped ((x, r') :: dropEnvFact x Γ) (x :: env) := by rw [hk_eq]; exact hs'
  have hA_cons := hA.cons_env x
  have hA' : ArityFactsBound
      (if callableArity Γ A r' ≥ 1 then (x, callableArity Γ A r') :: dropArity x A
       else dropArity x A) (x :: env) := by
    rw [hA_eq]
    split
    · exact hA_cons.add (by simp [envLookupT_cons, varId_beq_self])
    · exact hA_cons
  obtain ⟨tb', htb', hrb⟩ := hbody (x :: env) tb (hd.cons hx) hfb hk'' hs'' hA' htb
  rw [hk_eq, hA_eq] at hrb
  refine ⟨.Apply (.Lam 0 tb') tr', by rw [lowerTotalExpr_let_single, htr', htb']; rfl, ?_⟩
  have closedTr := MIR.lowerTotalExpr_closedAt htr
  have closedTr' := MIR.lowerTotalExpr_closedAt htr'
  have closedTb := MIR.lowerTotalExpr_closedAt htb
  simp only [List.length_cons] at closedTb hrb
  have hrhs : FactRefines env.length (EtaArityFacts Γ A env) (.Apply (.Lam 0 tb) tr) (.Apply (.Lam 0 tb) tr') :=
    factRefines_apply (FactRefines.refl _ _ _) hrr (by simp [closedAt, closedTb]) closedTr
  have hbd : FactRefines env.length (EtaArityFacts Γ A env) (.Apply (.Lam 0 tb) tr') (.Apply (.Lam 0 tb') tr') := by
    by_cases hca : callableArity Γ A r' ≥ 1
    · rw [if_pos hca] at hrb
      refine factRefines_let_wf 0 0 closedTr' ?_ hrb
      intro ρ v henv hlen hF hv
      have hF' : FactsHold PF ((x, r') :: Γ) (x :: env) (ρ.extend v) :=
        FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩
      refine ⟨hF', (hF.2.extend v hA hx).add ?_⟩
      intro _
      obtain ⟨w, hret, hca_w⟩ :=
        callableArity_returns r' Γ A env tr' ρ hd (hfr' env hfr) henv hlen hF htr' hca
      obtain ⟨fuel, hfuel⟩ := hret []
      have hw : Halts ρ tr' w := ⟨fuel + 1, by rw [steps_trans, hfuel]; rfl⟩
      have hveq : v = w := halts_unique hv hw
      subst hveq
      exact ⟨0, v, by simp [envLookupT_cons, varId_beq_self], rfl, hca_w⟩
    · rw [if_neg hca] at hrb
      refine factRefines_let_wf 0 0 closedTr' ?_ hrb
      intro ρ v _ _ hF hv
      exact ⟨FactsHold.push hF.1 ⟨⟨tr', htr', hv⟩, hfr' env hfr⟩, hF.2.extend v hA hx⟩
  exact hrhs.trans hbd

/-! ## Local Rule Soundness (`etaRule_etaArityRel`) -/

theorem etaRule_etaArityRel (Γ : List (VarId × Expr)) (A : List (VarId × Nat))
    {x y : VarId} {fn : Expr}
    (hsame : (x == y) = true)
    (hunused : (freeVars fn).contains x = false)
    (hca : callableArity Γ A fn ≥ 1) :
    EtaArityRel Γ A (.Lam x (.App fn (.Var y))) fn := by
  intro env t hd hfresh _ _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfn_fresh : freshIn env fn = true :=
    freshIn_avoids fn hfresh.2.1 (avoids_drop_head x env _)
  have unused' := Moist.MIR.expandFix_freeVars_not_contains fn x hunused
  rw [Moist.Verified.EtaReduce.lowerTotalExpr_eta env hsame] at hlow
  cases lowered : lowerTotalExpr env fn with
  | none =>
    have none' := Moist.MIR.lowerTotal_prepend_unused_none env x _ unused' lowered
    rw [none'] at hlow; simp at hlow
  | some F =>
    have shifted := Moist.MIR.lowerTotal_prepend_unused env x _ unused' F lowered
    rw [shifted] at hlow
    simp only [Option.map_some, Option.some.injEq] at hlow
    subst hlow
    refine ⟨F, rfl, ?_⟩
    refine eta_factRefines (MIR.lowerTotalExpr_closedAt lowered) ?_
    intro ρ henv hlen hF
    obtain ⟨val, hret, hca_val⟩ :=
      callableArity_returns fn Γ A env F ρ hd hfn_fresh henv hlen hF lowered hca
    exact ⟨val, callableArity_to_callable hca hca_val, hret⟩

/-! ## Freshness Preservation -/

omit sv in
private theorem listRel_attach_map (xs : List Expr) (f : Expr → Expr) (R : Expr → Expr → Prop)
    (h : ∀ x ∈ xs, R x (f x)) :
    ListRel R xs (xs.attach.map fun ⟨x, _⟩ => f x) := by
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact ⟨h x (.head _), ih (fun y hy => h y (.tail _ hy))⟩

theorem etaArityWalk_fresh :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (A : List (VarId × Nat)) (env : List VarId),
      freshIn env e = true → freshIn env (etaArityWalk Γ A e) = true
  | .Var _, _, _, _, hf => by rw [etaArityWalk.eq_10]; exact hf
  | .Lit _, _, _, _, hf => by rw [etaArityWalk.eq_11]; exact hf
  | .Builtin _, _, _, _, hf => by rw [etaArityWalk.eq_12]; exact hf
  | .Error, _, _, _, hf => by rw [etaArityWalk.eq_13]; exact hf
  | .Lam x body, Γ, A, env, hf => by
    rw [etaArityWalk.eq_1]
    simp only [freshIn, Bool.and_eq_true] at hf
    have ih := etaArityWalk_fresh body (dropEnvFact x Γ) (dropArity x A) (x :: env) hf.2
    split
    · rename_i fn y heq
      split
      · rw [heq] at ih
        simp only [freshIn, Bool.and_eq_true] at ih
        exact freshIn_avoids fn ih.1 (avoids_drop_head x env _)
      · simp only [freshIn, Bool.and_eq_true]
        exact ⟨hf.1, ih⟩
    · simp only [freshIn, Bool.and_eq_true]
      exact ⟨hf.1, ih⟩
  | .Fix r body, Γ, A, env, hf => by
    have hfr : (envLookupT env r).isNone = true ∧ freshIn (r :: env) body = true := by
      simpa [freshIn] using hf
    cases body with
    | Lam x inner =>
      rw [etaArityWalk.eq_2]
      have hfi : (envLookupT (r :: env) x).isNone = true ∧ freshIn (x :: r :: env) inner = true := by
        simpa [freshIn] using hfr.2
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨hfr.1, hfi.1,
        etaArityWalk_fresh inner (dropEnvFact x (dropEnvFact r Γ)) (dropArity x (dropArity r A))
          (x :: r :: env) hfi.2⟩
    | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ =>
      rw [etaArityWalk.eq_3]
      · simp only [freshIn, Bool.and_eq_true]
        exact ⟨hfr.1, etaArityWalk_fresh _ (dropEnvFact r Γ) (dropArity r A) (r :: env) hfr.2⟩
      · intro x' b' h; cases h
  | .App fn arg, Γ, A, env, hf => by
    rw [etaArityWalk.eq_4]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨etaArityWalk_fresh fn Γ A env hf.1, etaArityWalk_fresh arg Γ A env hf.2⟩
  | .Force inner, Γ, A, env, hf => by
    rw [etaArityWalk.eq_5]
    simp only [freshIn] at hf ⊢
    exact etaArityWalk_fresh inner Γ A env hf
  | .Delay inner, Γ, A, env, hf => by
    rw [etaArityWalk.eq_6]
    simp only [freshIn] at hf ⊢
    exact etaArityWalk_fresh inner Γ A env hf
  | .Constr tag fields, Γ, A, env, hf => by
    rw [etaArityWalk.eq_7]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact etaArityWalk_fresh c Γ A env (hf c hc)
  | .Case scrut alts, Γ, A, env, hf => by
    rw [etaArityWalk.eq_8]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨etaArityWalk_fresh scrut Γ A env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact etaArityWalk_fresh c Γ A env (hf2 c hc)
  | .Let bindings body, Γ, A, env, hf => by
    rw [etaArityWalk.eq_9]
    have hbinds : ∀ (bs : List (VarId × Expr × Bool))
        (hbr : ∀ b ∈ bs, ∀ Γ' A' env', freshIn env' b.2.1 = true →
          freshIn env' (etaArityWalk Γ' A' b.2.1) = true)
        (Γ' : List (VarId × Expr)) (A' : List (VarId × Nat)) (env' : List VarId),
        freshIn env' (.Let bs body) = true →
        freshIn env' (.Let (etaArityBindings Γ' A' bs).1
          (etaArityWalk (etaArityBindings Γ' A' bs).2.1 (etaArityBindings Γ' A' bs).2.2 body)) = true := by
      intro bs
      induction bs with
      | nil =>
        intro _ Γ' A' env' hfl
        rw [etaArityBindings.eq_1]
        rw [freshIn_let_nil] at hfl ⊢
        exact etaArityWalk_fresh body Γ' A' env' hfl
      | cons binding rest ihB =>
        obtain ⟨v, rhs, er⟩ := binding
        intro hbr Γ' A' env' hfl
        rw [etaArityBindings.eq_2]
        dsimp only
        rw [freshIn_let_cons, freshIn_let_single] at hfl ⊢
        simp only [Bool.and_eq_true] at hfl ⊢
        let rhs' := etaArityWalk Γ' A' rhs
        let Γ'' := (v, rhs') :: dropEnvFact v Γ'
        let a := callableArity Γ' A' rhs'
        let A'' := if a ≥ 1 then (v, a) :: dropArity v A' else dropArity v A'
        exact ⟨⟨hbr (v, rhs, er) (.head _) Γ' A' env' hfl.1.1, hfl.1.2⟩,
          ihB (fun b hb => hbr b (.tail _ hb)) Γ'' A'' (v :: env') hfl.2⟩
    have hb := hbinds bindings
      (fun b hb Γ' A' env' hf' => etaArityWalk_fresh b.2.1 Γ' A' env' hf') Γ A env hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hb
      exact hb
    · exact hb
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `EtaArityRel` and Top-Level `etaReduceArity_refines` -/

theorem etaArityBindings_etaArityRel (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (A : List (VarId × Nat)),
      EtaArityRel Γ A body (etaArityWalk Γ A body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (A : List (VarId × Nat)),
        EtaArityRel Γ A b.2.1 (etaArityWalk Γ A b.2.1)) →
      ∀ (Γ : List (VarId × Expr)) (A : List (VarId × Nat)),
        EtaArityRel Γ A (.Let bindings body)
          (.Let (etaArityBindings Γ A bindings).1
            (etaArityWalk (etaArityBindings Γ A bindings).2.1 (etaArityBindings Γ A bindings).2.2 body))
  | [], _, Γ, A => by
    rw [etaArityBindings.eq_1]
    exact ((hb Γ A).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (v, rhs, er) :: rest, hr, Γ, A => by
    rw [etaArityBindings.eq_2]
    dsimp only
    let rhs' := etaArityWalk Γ A rhs
    let Γ' := (v, rhs') :: dropEnvFact v Γ
    let a := callableArity Γ A rhs'
    let A' := if a ≥ 1 then (v, a) :: dropArity v A else dropArity v A
    have ih := etaArityBindings_etaArityRel body hb rest (fun b hb' => hr b (.tail _ hb')) Γ' A'
    exact (EtaArityRel.let_single (er := er) (hr _ (.head _) Γ A)
      (fun env hf => etaArityWalk_fresh rhs Γ A env hf) ih).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem etaArityWalk_etaArityRel :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (A : List (VarId × Nat)),
      EtaArityRel Γ A e (etaArityWalk Γ A e)
  | .Var _, Γ, A => by rw [etaArityWalk.eq_10]; exact EtaArityRel.refl _ _ _
  | .Lit _, Γ, A => by rw [etaArityWalk.eq_11]; exact EtaArityRel.refl _ _ _
  | .Builtin _, Γ, A => by rw [etaArityWalk.eq_12]; exact EtaArityRel.refl _ _ _
  | .Error, Γ, A => by rw [etaArityWalk.eq_13]; exact EtaArityRel.refl _ _ _
  | .Lam x body, Γ, A => by
    rw [etaArityWalk.eq_1]
    have hlam := EtaArityRel.lam_drop (etaArityWalk_etaArityRel body (dropEnvFact x Γ) (dropArity x A))
    split
    · rename_i fn y heq
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', ge_iff_le, decide_eq_true_eq] at hcond
        obtain ⟨⟨hsame, hunused⟩, hca⟩ := hcond
        have hrule := etaRule_etaArityRel Γ A hsame hunused hca
        rw [← heq] at hrule
        refine hlam.trans hrule ?_
        intro env hf
        simp only [freshIn, Bool.and_eq_true] at hf ⊢
        exact ⟨hf.1, etaArityWalk_fresh body (dropEnvFact x Γ) (dropArity x A) (x :: env) hf.2⟩
      · exact hlam
    · exact hlam
  | .Fix r body, Γ, A => by
    cases body with
    | Lam x inner =>
      rw [etaArityWalk.eq_2]
      exact EtaArityRel.fix_lam_drop
        (etaArityWalk_etaArityRel inner (dropEnvFact x (dropEnvFact r Γ)) (dropArity x (dropArity r A)))
    | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env r _ (fun _ _ h => by cases h)] at hlow
      cases hlow
  | .App fn arg, Γ, A => by
    rw [etaArityWalk.eq_4]
    exact EtaArityRel.app (etaArityWalk_etaArityRel fn Γ A) (etaArityWalk_etaArityRel arg Γ A)
  | .Force inner, Γ, A => by
    rw [etaArityWalk.eq_5]
    exact EtaArityRel.force (etaArityWalk_etaArityRel inner Γ A)
  | .Delay inner, Γ, A => by
    rw [etaArityWalk.eq_6]
    exact EtaArityRel.delay (etaArityWalk_etaArityRel inner Γ A)
  | .Constr tag fields, Γ, A => by
    rw [etaArityWalk.eq_7]
    exact EtaArityRel.constr (listRel_attach_map fields _ _ fun c _ => etaArityWalk_etaArityRel c Γ A)
  | .Case scrut alts, Γ, A => by
    rw [etaArityWalk.eq_8]
    exact EtaArityRel.case (etaArityWalk_etaArityRel scrut Γ A)
      (listRel_attach_map alts _ _ fun c _ => etaArityWalk_etaArityRel c Γ A)
  | .Let bindings body, Γ, A => by
    rw [etaArityWalk.eq_9]
    have hbinds := etaArityBindings_etaArityRel body
      (fun Γ' A' => etaArityWalk_etaArityRel body Γ' A')
      bindings (fun b _ Γ' A' => etaArityWalk_etaArityRel b.2.1 Γ' A') Γ A
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.EtaArity

namespace Moist.Verified.EtaArity

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.EtaArity

/-- Pass W2-M32 (`etaReduceArity`) refines its input under every semantics
    variant (`C` and `E`). -/
theorem etaReduceArity_refines (e : Expr) : MIRCtxRefines e (etaReduceArity e) := by
  unfold etaReduceArity
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e) ?_
    exact mirCtxRefines_of_factRel hws
      (fun _ _ => trivial) (fun _ _ => trivial)
      (EtaArityRel.to_factRel (etaArityWalk_etaArityRel _ [] []))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.EtaArity
