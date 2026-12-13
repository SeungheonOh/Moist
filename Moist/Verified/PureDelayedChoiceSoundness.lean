import Moist.MIR.Optimize.Advanced.PureDelayedChoice
import Moist.Verified.CheckedBranchesSoundness.Lowering
import Moist.Verified.ShapesSoundness.Rewrites

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Pure & Var-Bound Delayed Choice Lowering (`lowerPureDelayedChoices`)

Proves `lowerPureDelayedChoices_refines : MIRCtxRefines e (lowerPureDelayedChoices e)`
under every `SemVariant`.

1. `Force (ChooseList scrut emptyArg nonemptyArg)` with pure arguments becomes
   `Case (NullList scrut) [unwrapForce nonemptyArg, unwrapForce emptyArg]`.
   Both arms are pure so they halt in `ρ` without error or side-effects; the
   selected arm's result is forced identically on both sides.
2. `Force (IfThenElse cond thenArg elseArg)` with a known-Boolean `cond` and
   pure arguments becomes `Case cond [unwrapForce elseArg, unwrapForce thenArg]`.
3. `Force (Case scrut alts)` where `scrut` is a known Boolean or known Integer
   (both 0-field constant cases) becomes `Case scrut (alts.map ...)`, pushing
   the force (or preserving `.Error`) into each alternative.
-/

namespace Moist.Verified.ShapeFacts

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines

/-! ## Freshness -/

omit sv in
theorem unwrapForce_fresh (env : List VarId) (e : Expr) :
    freshIn env (unwrapForce e) = freshIn env e := by
  cases e <;> simp [unwrapForce, freshIn]

omit sv in
theorem isAtomicScrut_fresh (env : List VarId) {e : Expr} (h : isAtomicScrut e = true) :
    freshIn env e = true := by
  cases e <;> simp_all [isAtomicScrut, freshIn]

omit sv in
theorem pureDelayedRewrite_fresh (Γ : List (VarId × Expr)) (e : Expr) (env : List VarId)
    (hf : freshIn env e = true) : freshIn env (pureDelayedRewrite Γ e) = true := by
  unfold pureDelayedRewrite
  split
  · rename_i fn arg1 arg2
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨hffn, hfa1⟩, hfa2⟩ := hf
    split
    · rename_i sel scrut
      simp only [freshIn, Bool.and_eq_true] at hffn
      obtain ⟨hfsel, hfs⟩ := hffn
      split
      · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
        exact ⟨⟨trivial, hfs⟩, unwrapForce_fresh env arg2 ▸ hfa2, unwrapForce_fresh env arg1 ▸ hfa1⟩
      · split
        · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
          exact ⟨hfs, unwrapForce_fresh env arg2 ▸ hfa2, unwrapForce_fresh env arg1 ▸ hfa1⟩
        · simp only [freshIn, Bool.and_eq_true]
          exact ⟨⟨⟨hfsel, hfs⟩, hfa1⟩, hfa2⟩
    · split
      · rename_i sel scrut _
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have hfs := isAtomicScrut_fresh env hcond.1.1.1
          split
          · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
            exact ⟨⟨trivial, hfs⟩, unwrapForce_fresh env arg2 ▸ hfa2, unwrapForce_fresh env arg1 ▸ hfa1⟩
          · split
            · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
              exact ⟨hfs, unwrapForce_fresh env arg2 ▸ hfa2, unwrapForce_fresh env arg1 ▸ hfa1⟩
            · simp only [freshIn, Bool.and_eq_true]
              exact ⟨⟨trivial, hfa1⟩, hfa2⟩
        · simp only [freshIn, Bool.and_eq_true]
          exact ⟨⟨trivial, hfa1⟩, hfa2⟩
      · simp only [freshIn, Bool.and_eq_true]
        exact ⟨⟨trivial, hfa1⟩, hfa2⟩
    · simp only [freshIn, Bool.and_eq_true]
      exact ⟨⟨hffn, hfa1⟩, hfa2⟩
  · rename_i scrut alts
    split
    · simp only [freshIn, Bool.and_eq_true] at hf ⊢
      refine ⟨hf.1, ?_⟩
      have hfalts := hf.2
      rw [freshInList_iff] at hfalts ⊢
      intro a' ha'
      simp only [List.mem_map] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      split
      · simp [freshIn]
      · rw [unwrapForce_fresh]; exact hfalts a ha
    · exact hf
  · exact hf

omit sv in
theorem lowerPureDelayedChoicesWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId)
    (hf : freshIn env e = true) :
    freshIn env (lowerPureDelayedChoicesWalk Γ e) = true := by
  match e with
  | .Force body =>
    rw [lowerPureDelayedChoicesWalk]
    apply pureDelayedRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact lowerPureDelayedChoicesWalk_fresh body Γ env hf
  | .Let [] body =>
    rw [lowerPureDelayedChoicesWalk]
    rw [freshIn_let_nil] at hf
    exact lowerPureDelayedChoicesWalk_fresh body Γ env hf
  | .Let ((x, r, er) :: rest) body =>
    rw [lowerPureDelayedChoicesWalk]
    rw [freshIn_let_cons, freshIn_let_single] at hf
    simp only [Bool.and_eq_true] at hf
    rw [freshIn_let_single]
    simp only [Bool.and_eq_true]
    exact ⟨⟨lowerPureDelayedChoicesWalk_fresh r Γ env hf.1.1, hf.1.2⟩,
      lowerPureDelayedChoicesWalk_fresh (.Let rest body) _ (x :: env) hf.2⟩
  | .Lam x b =>
    rw [lowerPureDelayedChoicesWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, lowerPureDelayedChoicesWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b =>
    rw [lowerPureDelayedChoicesWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, lowerPureDelayedChoicesWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a =>
    rw [lowerPureDelayedChoicesWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨lowerPureDelayedChoicesWalk_fresh f Γ env hf.1,
      lowerPureDelayedChoicesWalk_fresh a Γ env hf.2⟩
  | .Delay b =>
    rw [lowerPureDelayedChoicesWalk]
    simp only [freshIn] at hf ⊢
    exact lowerPureDelayedChoicesWalk_fresh b Γ env hf
  | .Constr tag fields =>
    rw [lowerPureDelayedChoicesWalk]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact lowerPureDelayedChoicesWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts =>
    rw [lowerPureDelayedChoicesWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨lowerPureDelayedChoicesWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact lowerPureDelayedChoicesWalk_fresh c Γ env (hf2 c hc)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [lowerPureDelayedChoicesWalk]; exact hf
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

/-! ## `unwrapForce` lowering and CEK refinement -/

theorem unwrapForce_lower_compute {env : List VarId} {e : Expr} {t : Term}
    (hlow : lowerTotalExpr env e = some t) :
    ∃ t', lowerTotalExpr env (unwrapForce e) = some t' ∧
      ∀ ρ π, ObsRefines (.compute (.force :: π) ρ t) (.compute π ρ t') := by
  cases e with
  | Delay body =>
    obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_delay_some hlow
    exact ⟨tbody, htbody, fun ρ π =>
      obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_refl _) (obsRefines_refl _)⟩
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Constr _ _
  | Case _ _ | Let _ _ =>
    refine ⟨.Force t, ?_, fun ρ π =>
      obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 1 rfl) (obsRefines_refl _)⟩
    simp only [unwrapForce, MIR.lowerTotalExpr_force, hlow, Option.map_some]

theorem unwrapForce_lower_val {env : List VarId} {e : Expr} {t : Term}
    (hlow : lowerTotalExpr env e = some t) :
    ∃ t', lowerTotalExpr env (unwrapForce e) = some t' ∧
      ∀ ρ π v, Halts ρ t v → ObsRefines (.ret (.force :: π) v) (.compute π ρ t') := by
  cases e with
  | Delay body =>
    obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_delay_some hlow
    refine ⟨tbody, htbody, fun ρ π v hv => ?_⟩
    obtain rfl := halts_delay hv
    exact obsRefines_of_reaches (reaches_of_steps 1 rfl) (reaches_refl _) (obsRefines_refl _)
  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Constr _ _
  | Case _ _ | Let _ _ =>
    refine ⟨.Force t, ?_, fun ρ π v hv => ?_⟩
    · simp only [unwrapForce, MIR.lowerTotalExpr_force, hlow, Option.map_some]
    · exact obsRefines_of_reaches (reaches_refl _)
        (reaches_trans (reaches_of_steps 1 rfl) (halts_on_stack hv (.force :: π)))
        (obsRefines_refl _)

/-! ## Builtin & boolean decidability helpers -/

omit sv in
theorem beq_ifThenElse {x : Expr} (h : (x == Expr.Force (.Builtin .IfThenElse)) = true) :
    x = .Force (.Builtin .IfThenElse) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b' =>
      have : (b' == BuiltinFun.IfThenElse) = true := h
      cases b' <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
theorem beq_error {x : Expr} (h : (x == Expr.Error) = true) : x = .Error := by
  cases x <;> first | rfl | cases h

theorem evalBuiltinConst_chooseList (cs : List Const) :
    evalBuiltinConst .ChooseList cs = none := by
  cases cs with
  | nil => rfl
  | cons a rest => rfl

theorem chooseList_eval_not_list (consCase nilCase : CekValue) (c : Const)
    (h : evalBuiltinPassThrough .ChooseList [consCase, nilCase, .VCon c] = none) :
    evalBuiltin .ChooseList [consCase, nilCase, .VCon c] = none := by
  unfold evalBuiltin
  rw [h]
  cases extractConsts [consCase, nilCase, .VCon c] with
  | none => rfl
  | some cs => simp [evalBuiltinConst_chooseList]

omit sv in
theorem extractConsts_last_nonVCon (a b v : CekValue) (hv : ∀ c, v ≠ .VCon c) :
    extractConsts [a, b, v] = none := by
  cases a <;> cases b <;> cases v <;> simp_all [extractConsts]

theorem chooseList_eval_any (consCase nilCase vl : CekValue) :
    evalBuiltin .ChooseList [consCase, nilCase, vl] = chooseResult consCase nilCase vl := by
  cases vl with
  | VCon c =>
    cases c <;>
      first
      | rfl
      | exact chooseList_eval_not_list consCase nilCase _ rfl
  | VDelay _ _ | VLam _ _ | VConstr _ _ | VBuiltin _ _ _ =>
    simp only [evalBuiltin, evalBuiltinPassThrough, chooseResult]
    rw [extractConsts_last_nonVCon _ _ _ (by simp)]

/-! ## Rule 1: `Force (ChooseList scrut emptyArg nonemptyArg)` -/

theorem pureDelayed_chooseList_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel scrut emptyArg nonemptyArg : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (hpe : isPure emptyArg = true) (hpne : isPure nonemptyArg = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.App sel scrut) emptyArg) nonemptyArg))
      (.Case (.App (.Force (.Builtin .NullList)) scrut)
        [unwrapForce nonemptyArg, unwrapForce emptyArg]) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ta, tne, hta, htne, rfl⟩ := lowerTotalExpr_app_some htx
  obtain ⟨tb, tem, htb, htem, rfl⟩ := lowerTotalExpr_app_some hta
  obtain ⟨ts, ti, hts, hti, rfl⟩ := lowerTotalExpr_app_some htb
  obtain ⟨tem', htem', hobs_em⟩ := unwrapForce_lower_val htem
  obtain ⟨tne', htne', hobs_ne⟩ := unwrapForce_lower_val htne
  refine ⟨_, lowerTotalExpr_nullCase hti htne' htem', ?_⟩
  intro ρ π henv hlen hπ hF
  have hws := wellSized_of_wellFormed henv
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd hts
  obtain ⟨vem, hvem⟩ := Purity.isPure_halts (expandFix emptyArg) tem env ρ
    (Purity.isPure_expandFix emptyArg hpe) htem hws
  obtain ⟨vne, hvne⟩ := Purity.isPure_halts (expandFix nonemptyArg) tne env ρ
    (Purity.isPure_expandFix nonemptyArg hpne) htne hws
  refine obsRefines_of_reaches
    (s₁' := .compute (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
      .arg tem ρ :: .arg tne ρ :: .force :: π) ρ ti)
    (s₂' := .compute (.funV (.VBuiltin .NullList [] (.one .argV)) ::
      .caseScrutinee [tne', tem'] ρ :: π) ρ ti)
    ?_ ?_ ?_
  · exact reaches_trans (reaches_of_steps 4 rfl)
      (reaches_trans (halts_on_stack hsel_halts _) (reaches_of_steps 1 rfl))
  · exact reaches_trans (reaches_of_steps 2 rfl)
      (reaches_trans (halts_on_stack (forced_builtin_halts ρ .NullList rfl) _) (reaches_of_steps 1 rfl))
  · apply obsRefines_of_continuation
    intro v _
    have hc := chooseList_eval_any vne vem v
    have hn := nullList_eval v
    cases hnull : nullResult v with
    | none =>
      rw [hnull] at hn
      rw [chooseResult_none hnull] at hc
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg tem ρ :: .arg tne ρ :: .force :: π) v) .error := by
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hvem _) ?_
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hvne _) ?_
        exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hc]⟩
      exact obsRefines_of_errors hsrc ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hn]⟩
    | some b =>
      rw [hnull] at hn
      rw [chooseResult_of_null hnull] at hc
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg tem ρ :: .arg tne ρ :: .force :: π) v)
          (.ret (.force :: π) (if b then vem else vne)) := by
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hvem _) ?_
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hvne _) ?_
        exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hc]⟩
      cases b with
      | true =>
        have htgt : Reaches
            (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: .caseScrutinee [tne', tem'] ρ :: π) v)
            (.compute π ρ tem') :=
          ⟨2, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hn, constToTagAndFields]⟩
        exact obsRefines_of_reaches hsrc htgt (hobs_em ρ π vem hvem)
      | false =>
        have htgt : Reaches
            (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: .caseScrutinee [tne', tem'] ρ :: π) v)
            (.compute π ρ tne') :=
          ⟨2, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hn, constToTagAndFields]⟩
        exact obsRefines_of_reaches hsrc htgt (hobs_ne ρ π vne hvne)

/-! ## Rule 2: `Force (IfThenElse cond thenArg elseArg)` -/

theorem pureDelayed_ite_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel cond thenArg elseArg : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (hknown : knownBoolean 64 Γ cond = true)
    (hpt : isPure thenArg = true) (hpf : isPure elseArg = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.App sel cond) thenArg) elseArg))
      (.Case cond [unwrapForce elseArg, unwrapForce thenArg]) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨⟨_, hfc⟩, _⟩, _⟩ := hfresh
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ta, ttf, hta, httf, rfl⟩ := lowerTotalExpr_app_some htx
  obtain ⟨tb, ttt, htb, httt, rfl⟩ := lowerTotalExpr_app_some hta
  obtain ⟨ts, ttc, hts, httc, rfl⟩ := lowerTotalExpr_app_some htb
  obtain ⟨ttt', httt', hobs_t⟩ := unwrapForce_lower_val httt
  obtain ⟨ttf', httf', hobs_f⟩ := unwrapForce_lower_val httf
  refine ⟨.Case ttc [ttf', ttt'], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, httc]
    simp [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, httf', httt']
  · intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd hts
    obtain ⟨vt, hvt⟩ := Purity.isPure_halts (expandFix thenArg) ttt env ρ
      (Purity.isPure_expandFix thenArg hpt) httt hws
    obtain ⟨vf, hvf⟩ := Purity.isPure_halts (expandFix elseArg) ttf env ρ
      (Purity.isPure_expandFix elseArg hpf) httf hws
    refine obsRefines_of_reaches
      (s₁' := .compute (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
        .arg ttt ρ :: .arg ttf ρ :: .force :: π) ρ ttc)
      (s₂' := .compute (.caseScrutinee [ttf', ttt'] ρ :: π) ρ ttc)
      ?_ (reaches_of_steps 1 rfl) ?_
    · exact reaches_trans (reaches_of_steps 4 rfl)
        (reaches_trans (halts_on_stack hsel_halts _) (reaches_of_steps 1 rfl))
    · refine obsRefines_of_continuation ?_
      intro v hv
      obtain ⟨c, rfl⟩ := knownBoolean_sound PF_hP 64 Γ cond hknown hF hd hfc httc hv
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg ttt ρ :: .arg ttf ρ :: .force :: π) (.VCon (.Bool c)))
          (.ret (.force :: π) (if c then vt else vf)) := by
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hvt _) ?_
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hvf _) ?_
        refine ⟨1, ?_⟩
        cases c <;> rfl
      cases c with
      | true =>
        exact obsRefines_of_reaches hsrc (reaches_of_steps 1 rfl) (hobs_t ρ π vt hvt)
      | false =>
        exact obsRefines_of_reaches hsrc (reaches_of_steps 1 rfl) (hobs_f ρ π vf hvf)

/-! ## Partial application resolution for `Force (App (App (.Var p) arg1) arg2)` -/

omit sv in
theorem atomicScrut_lower {Γ : List (VarId × Expr)} {p : VarId} {sel scrut : Expr}
    {env : List VarId} (hres : resolveHead 64 Γ (.Var p) = .App sel scrut)
    (hatom : isAtomicScrut scrut = true) (hs : FactsScoped Γ env) (hd : EnvDistinct env)
    (hlow : (lowerTotalExpr env (.Var p)).isSome = true) :
    ∃ ti, lowerTotalExpr env scrut = some ti := by
  cases scrut with
  | Var x =>
    have hb := resolveHead_app_var_bound 64 Γ (.Var p) hres hs hd hlow
    obtain ⟨ix, hix⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨.Var (ix + 1), by rw [lowerTotalExpr_var, hix]; rfl⟩
  | Lit c =>
    exact ⟨.Constant c, lowerTotalExpr_lit env c.1 c.2⟩
  | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _ | Constr _ _
  | Case _ _ | Let _ _ => simp [isAtomicScrut] at hatom

theorem resolveHead_partial_app_atom {Γ : List (VarId × Expr)} {p : VarId} {sel scrut : Expr}
    {b : BuiltinFun} {env : List VarId} {ρ : CekEnv} {tp ti : Term}
    (hres : resolveHead 64 Γ (.Var p) = .App sel scrut)
    (hfb : forcedBuiltin sel = some (b, .more .argV (.more .argV (.one .argV))))
    (hatom : isAtomicScrut scrut = true)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (htp : lowerTotalExpr env (.Var p) = some tp) (hti : lowerTotalExpr env scrut = some ti)
    (henv : EnvWellFormed env.length ρ) :
    ∃ (ip : Nat) (wa : CekValue), tp = .Var (ip + 1) ∧
      ρ.lookup (ip + 1) = some (.VBuiltin b [wa] (.more .argV (.one .argV))) ∧
      Halts ρ ti wa := by
  obtain ⟨ip, hip, rfl⟩ := lowerTotalExpr_var_some htp
  have hip_lt := envLookupT_bound env p ip hip
  obtain ⟨wf, hwf_lk, _⟩ := envWellFormed_lookup env.length henv (n := ip + 1) (by omega) (by omega)
  have hwf : Halts ρ (.Var (ip + 1)) wf := halts_var_of_lookup hwf_lk
  obtain ⟨k, m, e₁, t₁, ta, wf₀, wa, hk, _, hres₁, ht₁, hta, hwf₀, hwa, happ, _, _,
      hfacts', hd'⟩ :=
    resolveHead_app_unfold PF_hP 64 Γ (.Var p) hres hF hd (by simp [freshIn]) htp hwf
  have hb₁ := resolveHead_forced_halts m Γ e₁ hres₁ hfb (hfacts'.mono PF_produces) hd' ht₁
  obtain rfl := halts_unique hwf₀ hb₁
  have hwf_eq := apply_partial (rest := .more .argV (.one .argV)) rfl happ
  subst hwf_eq
  refine ⟨ip, wa, rfl, hwf_lk, ?_⟩
  cases scrut with
  | Var x =>
    obtain ⟨j, hj, rfl⟩ := lowerTotalExpr_var_some hta
    have hx := hd.drop_lookup k hj
    have hti' : lowerTotalExpr env (.Var x) = some (.Var (j + k + 1)) := by
      rw [lowerTotalExpr_var, hx]; rfl
    rw [hti'] at hti; cases hti
    have hwa_lk : (dropEnv k ρ).lookup (j + 1) = some wa := halts_var hwa
    rw [dropEnv_lookup k ρ (j + 1) (by omega), show j + 1 + k = j + k + 1 by omega] at hwa_lk
    exact halts_var_of_lookup hwa_lk
  | Lit c =>
    rw [lowerTotalExpr_lit] at hta; cases hta
    rw [lowerTotalExpr_lit] at hti; cases hti
    obtain rfl := halts_constant hwa
    exact halts_constant_of _ _
  | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _ | Constr _ _
  | Case _ _ | Let _ _ => simp [isAtomicScrut] at hatom

theorem pureDelayed_partialChooseList_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {p : VarId} {scrut emptyArg nonemptyArg : Expr}
    (hres : resolveHead 64 Γ (.Var p) = .App (.Force (.Force (.Builtin .ChooseList))) scrut)
    (hatom : isAtomicScrut scrut = true)
    (hpe : isPure emptyArg = true) (hpne : isPure nonemptyArg = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.Var p) emptyArg) nonemptyArg))
      (.Case (.App (.Force (.Builtin .NullList)) scrut)
        [unwrapForce nonemptyArg, unwrapForce emptyArg]) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ta, tne, hta, htne, rfl⟩ := lowerTotalExpr_app_some htx
  obtain ⟨tp, tem, htp, htem, rfl⟩ := lowerTotalExpr_app_some hta
  obtain ⟨ti, hti⟩ := atomicScrut_lower hres hatom hsc hd (by simp [htp])
  obtain ⟨tem', htem', hobs_em⟩ := unwrapForce_lower_val htem
  obtain ⟨tne', htne', hobs_ne⟩ := unwrapForce_lower_val htne
  refine ⟨_, lowerTotalExpr_nullCase hti htne' htem', ?_⟩
  intro ρ π henv hlen hπ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨ip, wa, rfl, hwf_lk, hwa⟩ :=
    resolveHead_partial_app_atom hres rfl hatom hF hd htp hti henv
  obtain ⟨vem, hvem⟩ := Purity.isPure_halts (expandFix emptyArg) tem env ρ
    (Purity.isPure_expandFix emptyArg hpe) htem hws
  obtain ⟨vne, hvne⟩ := Purity.isPure_halts (expandFix nonemptyArg) tne env ρ
    (Purity.isPure_expandFix nonemptyArg hpne) htne hws
  have hc := chooseList_eval_any vne vem wa
  have hn := nullList_eval wa
  have htgt_pre : Reaches (.compute π ρ (.Case (.Apply (.Force (.Builtin .NullList)) ti) [tne', tem']))
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: .caseScrutinee [tne', tem'] ρ :: π) wa) :=
    reaches_trans (reaches_of_steps 2 rfl)
      (reaches_trans (halts_on_stack (forced_builtin_halts ρ .NullList rfl) _)
        (reaches_trans (reaches_of_steps 1 rfl) (halts_on_stack hwa _)))
  cases hnull : nullResult wa with
  | none =>
    rw [hnull] at hn
    rw [chooseResult_none hnull] at hc
    have hsrc : Reaches
        (.compute π ρ (.Force (.Apply (.Apply (.Var (ip + 1)) tem) tne))) .error := by
      refine reaches_trans (reaches_of_steps 3 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_var_of_lookup hwf_lk) _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hvem _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hvne _) ?_
      exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hc]⟩
    have htgt : Reaches
        (.compute π ρ (.Case (.Apply (.Force (.Builtin .NullList)) ti) [tne', tem'])) .error :=
      reaches_trans htgt_pre ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hn]⟩
    exact obsRefines_of_errors hsrc htgt
  | some b =>
    rw [hnull] at hn
    rw [chooseResult_of_null hnull] at hc
    have hsrc : Reaches
        (.compute π ρ (.Force (.Apply (.Apply (.Var (ip + 1)) tem) tne)))
        (.ret (.force :: π) (if b then vem else vne)) := by
      refine reaches_trans (reaches_of_steps 3 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_var_of_lookup hwf_lk) _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hvem _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hvne _) ?_
      exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hc]⟩
    cases b with
    | true =>
      have htgt : Reaches
          (.compute π ρ (.Case (.Apply (.Force (.Builtin .NullList)) ti) [tne', tem']))
          (.compute π ρ tem') :=
        reaches_trans htgt_pre
          ⟨2, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hn, constToTagAndFields]⟩
      exact obsRefines_of_reaches hsrc htgt (hobs_em ρ π vem hvem)
    | false =>
      have htgt : Reaches
          (.compute π ρ (.Case (.Apply (.Force (.Builtin .NullList)) ti) [tne', tem']))
          (.compute π ρ tne') :=
        reaches_trans htgt_pre
          ⟨2, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hn, constToTagAndFields]⟩
      exact obsRefines_of_reaches hsrc htgt (hobs_ne ρ π vne hvne)

theorem pureDelayed_partialIte_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {p : VarId} {scrut thenArg elseArg : Expr}
    (hres : resolveHead 64 Γ (.Var p) = .App (.Force (.Builtin .IfThenElse)) scrut)
    (hatom : isAtomicScrut scrut = true)
    (hknown : knownBoolean 64 Γ scrut = true)
    (hpt : isPure thenArg = true) (hpf : isPure elseArg = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.Var p) thenArg) elseArg))
      (.Case scrut [unwrapForce elseArg, unwrapForce thenArg]) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ta, ttf, hta, httf, rfl⟩ := lowerTotalExpr_app_some htx
  obtain ⟨tp, ttt, htp, httt, rfl⟩ := lowerTotalExpr_app_some hta
  obtain ⟨ti, hti⟩ := atomicScrut_lower hres hatom hsc hd (by simp [htp])
  obtain ⟨ttt', httt', hobs_t⟩ := unwrapForce_lower_val httt
  obtain ⟨ttf', httf', hobs_f⟩ := unwrapForce_lower_val httf
  refine ⟨.Case ti [ttf', ttt'], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, hti]
    simp [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, httf', httt']
  · intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    obtain ⟨ip, wa, rfl, hwf_lk, hwa⟩ :=
      resolveHead_partial_app_atom hres rfl hatom hF hd htp hti henv
    obtain ⟨c, rfl⟩ := knownBoolean_sound PF_hP 64 Γ scrut hknown hF hd
      (isAtomicScrut_fresh env hatom) hti hwa
    obtain ⟨vt, hvt⟩ := Purity.isPure_halts (expandFix thenArg) ttt env ρ
      (Purity.isPure_expandFix thenArg hpt) httt hws
    obtain ⟨vf, hvf⟩ := Purity.isPure_halts (expandFix elseArg) ttf env ρ
      (Purity.isPure_expandFix elseArg hpf) httf hws
    have hsrc : Reaches
        (.compute π ρ (.Force (.Apply (.Apply (.Var (ip + 1)) ttt) ttf)))
        (.ret (.force :: π) (if c then vt else vf)) := by
      refine reaches_trans (reaches_of_steps 3 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_var_of_lookup hwf_lk) _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack hvt _) ?_
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hvf _) ?_
      refine ⟨1, ?_⟩
      cases c <;> rfl
    have htgt : Reaches (.compute π ρ (.Case ti [ttf', ttt']))
        (.compute π ρ (if c then ttt' else ttf')) :=
      reaches_trans (reaches_of_steps 1 rfl)
        (reaches_trans (halts_on_stack hwa _) ⟨1, by cases c <;> rfl⟩)
    cases c with
    | true => exact obsRefines_of_reaches hsrc htgt (hobs_t ρ π vt hvt)
    | false => exact obsRefines_of_reaches hsrc htgt (hobs_f ρ π vf hvf)

/-! ## Rule 3: `Force (Case scrut alts)` for 0-field constants -/

theorem lowerTotalExprList_unwrapForce (env : List VarId) :
    ∀ (alts : List Expr) (talts : List Term),
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env
          (alts.map fun a => if a == .Error then .Error else unwrapForce a) = some talts' ∧
        talts'.length = talts.length ∧
        ∀ (i : Nat) (ta ta' : Term), talts[i]? = some ta → talts'[i]? = some ta' →
          ∀ ρ π, ObsRefines (.compute (.force :: π) ρ ta) (.compute π ρ ta')
  | [], [], h => by
    rw [MIR.lowerTotalExprList_nil] at h; cases h
    exact ⟨[], MIR.lowerTotalExprList_nil env, rfl, fun i _ _ h0 => by simp at h0⟩
  | [], _ :: _, h => by rw [MIR.lowerTotalExprList_nil] at h; cases h
  | a :: as, [], h => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at h; cases h
    | some _ =>
      rw [ha] at h
      cases has : MIR.lowerTotalExprList env as with
      | none => rw [has] at h; cases h
      | some _ => rw [has] at h; cases h
  | a :: as, ta :: tas, h => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at h; cases h
    | some ta0 =>
      cases has : MIR.lowerTotalExprList env as with
      | none => rw [ha, has] at h; cases h
      | some tas0 =>
        rw [ha, has] at h; cases h
        obtain ⟨tas', htas', hlen, hobs⟩ := lowerTotalExprList_unwrapForce env as tas has
        by_cases herr : (a == .Error) = true
        · have haeq := beq_error herr; subst haeq
          rw [lowerTotalExpr_error] at ha; cases ha
          refine ⟨.Error :: tas', ?_, ?_, ?_⟩
          · rw [List.map_cons, if_pos herr, MIR.lowerTotalExprList_cons, lowerTotalExpr_error, htas']; rfl
          · simp [hlen]
          · intro i ta1 ta1' h1 h2 ρ π
            cases i with
            | zero =>
              simp at h1 h2; subst h1 h2
              exact obsRefines_of_errors ⟨1, rfl⟩ ⟨1, rfl⟩
            | succ j => exact hobs j ta1 ta1' h1 h2 ρ π
        · have herr' : (a == .Error) = false := by simpa using herr
          obtain ⟨ta', hta', hobsa⟩ := unwrapForce_lower_compute ha
          refine ⟨ta' :: tas', ?_, ?_, ?_⟩
          · simp only [List.map_cons, herr', Bool.false_eq_true, ↓reduceIte,
              MIR.lowerTotalExprList_cons, hta', htas']; rfl
          · simp [hlen]
          · intro i ta1 ta1' h1 h2 ρ π
            cases i with
            | zero =>
              simp at h1 h2; subst h1 h2
              exact hobsa ρ π
            | succ j => exact hobs j ta1 ta1' h1 h2 ρ π

theorem zeroField_case_force_obsRefines {ρ : CekEnv} {π : Stack} {talts talts' : List Term}
    {c : Const}
    (hzero : ∀ tag numCtors fields, constToTagAndFields c = some (tag, numCtors, fields) → fields = [])
    (hlen : talts'.length = talts.length)
    (hobs : ∀ (i : Nat) (ta ta' : Term), talts[i]? = some ta → talts'[i]? = some ta' →
      ObsRefines (.compute (.force :: π) ρ ta) (.compute π ρ ta')) :
    ObsRefines (.ret (.caseScrutinee talts ρ :: .force :: π) (.VCon c))
      (.ret (.caseScrutinee talts' ρ :: π) (.VCon c)) := by
  cases hc : constToTagAndFields c with
  | none =>
    exact obsRefines_of_errors
      ⟨1, by simp [steps, step, hc]⟩
      ⟨1, by simp [steps, step, hc]⟩
  | some triple =>
    obtain ⟨tag, numCtors, fields⟩ := triple
    obtain rfl := hzero tag numCtors fields hc
    by_cases hbad : numCtors > 0 ∧ talts.length > numCtors
    · have hbad' : numCtors > 0 ∧ talts'.length > numCtors := by omega
      exact obsRefines_of_errors
        ⟨1, by simp [steps, step, hc, hbad.1, hbad.2]⟩
        ⟨1, by simp [steps, step, hc, hbad'.1, hbad'.2]⟩
    · have hbad' : ¬ (numCtors > 0 ∧ talts'.length > numCtors) := by omega
      cases hget : talts[tag]? with
      | none =>
        have hlt : talts.length ≤ tag := List.getElem?_eq_none_iff.mp hget
        have hget' : talts'[tag]? = none := List.getElem?_eq_none_iff.mpr (by omega)
        exact obsRefines_of_errors
          ⟨1, by simp [steps, step, hc, hbad, hget]⟩
          ⟨1, by simp [steps, step, hc, hbad', hget']⟩
      | some ta =>
        have hlt : tag < talts.length := (List.getElem?_eq_some_iff.mp hget).1
        have hlt' : tag < talts'.length := by omega
        have hget' : talts'[tag]? = some talts'[tag] := List.getElem?_eq_some_iff.mpr ⟨hlt', rfl⟩
        exact obsRefines_of_reaches
          ⟨1, by simp [steps, step, hc, hbad, hget]⟩
          ⟨1, by simp [steps, step, hc, hbad', hget']⟩
          (hobs tag ta talts'[tag] hget hget')

theorem pureDelayed_forceCase_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {scrut : Expr} {alts : List Expr}
    (hknown : knownBoolean 64 Γ scrut = true ∨ knownInteger 64 Γ scrut = true) :
    FactRel G PF Γ
      (.Force (.Case scrut alts))
      (.Case scrut (alts.map fun a => if a == .Error then .Error else unwrapForce a)) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨tc, htc, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htc
  obtain ⟨talts', htalts', hlen, hobs⟩ :=
    lowerTotalExprList_unwrapForce env alts talts htalts
  refine ⟨.Case ts talts', ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl
  · intro ρ π henv hlenρ hπ hF
    refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro v hv
    rcases hknown with hb | hi
    · obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ scrut hb hF hd hfresh.1 hts hv
      exact zeroField_case_force_obsRefines
        (fun tag numCtors fields h => by cases b <;> (simp [constToTagAndFields] at h; exact h.2.2))
        hlen (fun i ta ta' h1 h2 => hobs i ta ta' h1 h2 ρ π)
    · obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ scrut hi hF hd hts hv
      exact zeroField_case_force_obsRefines
        (fun tag numCtors fields h => by
          simp only [constToTagAndFields] at h
          split at h
          · cases h; rfl
          · cases h)
        hlen (fun i ta ta' h1 h2 => hobs i ta ta' h1 h2 ρ π)

/-! ## Rewrite & walk soundness -/

theorem pureDelayedRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (pureDelayedRewrite Γ e) := by
  unfold pureDelayedRewrite
  split
  · rename_i fn arg1 arg2
    split
    · rename_i sel scrut
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact pureDelayed_chooseList_factRel (beq_chooseList hcond.1.1.1) hcond.1.1.2 hcond.1.2
      · split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact pureDelayed_ite_factRel (beq_ifThenElse hcond.1.1.1.1) hcond.1.1.1.2
            hcond.1.1.2 hcond.1.2
        · exact FactRel.refl _ _ _ _
    · rename_i p
      split
      · rename_i sel scrut hres
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          split
          · rename_i hsel
            rw [beq_chooseList hsel] at hres
            exact pureDelayed_partialChooseList_factRel hres hcond.1.1.1 hcond.1.1.2 hcond.1.2
          · split
            · rename_i hcond2
              simp only [Bool.and_eq_true] at hcond2
              rw [beq_ifThenElse hcond2.1] at hres
              exact pureDelayed_partialIte_factRel hres hcond.1.1.1 hcond2.2 hcond.1.1.2 hcond.1.2
            · exact FactRel.refl _ _ _ _
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · rename_i scrut alts
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
      exact pureDelayed_forceCase_factRel hcond.1.1.1
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem lowerPureDelayedChoicesWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) PF Γ e (lowerPureDelayedChoicesWalk Γ e) := by
  match e with
  | .Force body =>
    rw [lowerPureDelayedChoicesWalk]
    refine (lowerPureDelayedChoicesWalk_factRel body Γ).force.trans
      (pureDelayedRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn] at hf ⊢
    exact lowerPureDelayedChoicesWalk_fresh body Γ env hf
  | .Let [] body =>
    rw [lowerPureDelayedChoicesWalk]
    exact (lowerPureDelayedChoicesWalk_factRel body Γ).congr_left
      (fun env => lowerTotalExpr_let_nil env body) (fun avoid => freshIn_let_nil avoid body)
  | .Let ((x, r, er) :: rest) body =>
    rw [lowerPureDelayedChoicesWalk]
    exact (FactRel.let_single (lowerPureDelayedChoicesWalk Γ r) trivial (.inr rfl)
      (lowerPureDelayedChoicesWalk_factRel r Γ)
      (lowerPureDelayedChoicesWalk_factRel (.Let rest body) _)
      (fun env ρ v _ _ hfr hp => ⟨hp, lowerPureDelayedChoicesWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)
  | .Lam x b =>
    rw [lowerPureDelayedChoicesWalk]
    exact (lowerPureDelayedChoicesWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [lowerPureDelayedChoicesWalk]
    cases b with
    | Lam x inner =>
      rw [lowerPureDelayedChoicesWalk]
      exact (lowerPureDelayedChoicesWalk_factRel inner Γ).fix_lam trivial trivial
        (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [lowerPureDelayedChoicesWalk]
    exact (lowerPureDelayedChoicesWalk_factRel f Γ).app
      (lowerPureDelayedChoicesWalk_factRel a Γ)
  | .Delay b =>
    rw [lowerPureDelayedChoicesWalk]
    exact (lowerPureDelayedChoicesWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [lowerPureDelayedChoicesWalk]
    exact FactRel.constr
      (listRel_attach_map fields _ fun c _ => lowerPureDelayedChoicesWalk_factRel c Γ)
  | .Case scrutinee alternatives =>
    rw [lowerPureDelayedChoicesWalk]
    exact FactRel.case (lowerPureDelayedChoicesWalk_factRel scrutinee Γ)
      (listRel_attach_map alternatives _ fun c _ => lowerPureDelayedChoicesWalk_factRel c Γ)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [lowerPureDelayedChoicesWalk]
    exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

end Moist.Verified.ShapeFacts

namespace Moist.Verified.MIR

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts

/-- Lowering pure and variable-bound delayed choices (`lowerPureDelayedChoices`)
    refines its input under every `SemVariant`. -/
theorem lowerPureDelayedChoices_refines (e : Expr) :
    MIRCtxRefines e (lowerPureDelayedChoices e) := by
  unfold lowerPureDelayedChoices
  simp only
  split
  · rename_i hws
    exact mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
        (lowerPureDelayedChoicesWalk_factRel _ []))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.MIR
