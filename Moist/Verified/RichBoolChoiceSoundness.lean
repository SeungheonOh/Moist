import Moist.MIR.Optimize.Advanced.RichBoolChoice
import Moist.Verified.CheckedBranchesSoundness.Lowering
import Moist.Verified.ShapesSoundness.Rewrites

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Rich Boolean Choice Lowering (`lowerRichBoolChoices`)

Proves `Moist.Verified.RichBoolChoice.lowerRichBoolChoices_refines : MIRCtxRefines e (lowerRichBoolChoices e)`
under every `SemVariant`.

1. `knownBoolRich_sound`: any expression accepted by `knownBoolRich` returns a
   Boolean constant `.VCon (.Bool _)` whenever it halts cleanly.
2. Rule 1 (`richBool_ite_factRel`): `Force (IfThenElse cond arg1 arg2)` with
   `knownBoolRich` condition and pure arms (at least one `Delay` / `Delay`-var)
   refines to `Case cond [unwrapForce arg2, unwrapForce arg1]`.
3. Rule 2 (`richBool_idCase_factRel`): `Case cond [False, True]` with
   `knownBoolRich` condition refines to `cond`, preserving errors and traces.
4. Rule 3 (`richBool_constCase_factRel`): `Case cond [b, b]` with pure
   `knownBoolRich` condition refines to `Lit (.Bool b, .AtomicType .TypeBool)`.
-/

namespace Moist.Verified.RichBoolChoice

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.RichBoolChoice
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines Moist.Verified.ShapeFacts Moist.Verified.MIR

/-! ## Freshness -/

omit sv in
theorem unwrapForce_fresh (env : List VarId) (e : Expr) :
    freshIn env (unwrapForce e) = freshIn env e := by
  cases e <;> simp [unwrapForce, freshIn]

omit sv in
theorem richBoolRewrite_fresh (Γ : List (VarId × Expr)) (e : Expr) (env : List VarId)
    (hf : freshIn env e = true) : freshIn env (richBoolRewrite Γ e) = true := by
  unfold richBoolRewrite
  split
  · rename_i sel cond arg1 arg2
    simp only [freshIn, Bool.and_eq_true] at hf
    obtain ⟨⟨⟨hfsel, hfc⟩, hfa1⟩, hfa2⟩ := hf
    split
    · simp only [freshIn, freshInList, Bool.and_eq_true, Bool.and_true]
      exact ⟨hfc, unwrapForce_fresh env arg2 ▸ hfa2, unwrapForce_fresh env arg1 ▸ hfa1⟩
    · simp only [freshIn, Bool.and_eq_true]
      exact ⟨⟨⟨hfsel, hfc⟩, hfa1⟩, hfa2⟩
  · rename_i cond
    simp only [freshIn, freshInList, Bool.and_eq_true] at hf
    split
    · exact hf.1
    · simpa [freshIn, freshInList] using hf
  · rename_i cond b b'
    simp only [freshIn, freshInList, Bool.and_eq_true] at hf
    split
    · simp [freshIn]
    · simpa [freshIn, freshInList] using hf
  · exact hf

omit sv in
theorem lowerRichBoolChoicesWalk_fresh (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId)
    (hf : freshIn env e = true) :
    freshIn env (lowerRichBoolChoicesWalk Γ e) = true := by
  match e with
  | .Force body =>
    rw [lowerRichBoolChoicesWalk]
    apply richBoolRewrite_fresh
    apply richBoolRewrite_fresh
    simp only [freshIn] at hf ⊢
    exact lowerRichBoolChoicesWalk_fresh body Γ env hf
  | .Let [] body =>
    rw [lowerRichBoolChoicesWalk]
    rw [freshIn_let_nil] at hf
    exact lowerRichBoolChoicesWalk_fresh body Γ env hf
  | .Let ((x, r, er) :: rest) body =>
    rw [lowerRichBoolChoicesWalk]
    rw [freshIn_let_cons, freshIn_let_single] at hf
    simp only [Bool.and_eq_true] at hf
    rw [freshIn_let_single]
    simp only [Bool.and_eq_true]
    exact ⟨⟨lowerRichBoolChoicesWalk_fresh r Γ env hf.1.1, hf.1.2⟩,
      lowerRichBoolChoicesWalk_fresh (.Let rest body) _ (x :: env) hf.2⟩
  | .Lam x b =>
    rw [lowerRichBoolChoicesWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, lowerRichBoolChoicesWalk_fresh b Γ (x :: env) hf.2⟩
  | .Fix x b =>
    rw [lowerRichBoolChoicesWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, lowerRichBoolChoicesWalk_fresh b Γ (x :: env) hf.2⟩
  | .App f a =>
    rw [lowerRichBoolChoicesWalk]
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨lowerRichBoolChoicesWalk_fresh f Γ env hf.1,
      lowerRichBoolChoicesWalk_fresh a Γ env hf.2⟩
  | .Delay b =>
    rw [lowerRichBoolChoicesWalk]
    simp only [freshIn] at hf ⊢
    exact lowerRichBoolChoicesWalk_fresh b Γ env hf
  | .Constr tag fields =>
    rw [lowerRichBoolChoicesWalk]
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact lowerRichBoolChoicesWalk_fresh c Γ env (hf c hc)
  | .Case scrut alts =>
    rw [lowerRichBoolChoicesWalk]
    apply richBoolRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨lowerRichBoolChoicesWalk_fresh scrut Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact lowerRichBoolChoicesWalk_fresh c Γ env (hf2 c hc)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [lowerRichBoolChoicesWalk]; exact hf
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

/-! ## `unwrapForce` lowering and CEK refinement -/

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

/-! ## Decidability & Environment Helpers -/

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
theorem beq_chooseData {x : Expr} (h : (x == Expr.Force (.Builtin .ChooseData)) = true) :
    x = .Force (.Builtin .ChooseData) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b' =>
      have : (b' == BuiltinFun.ChooseData) = true := h
      cases b' <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
theorem beq_chooseUnit {x : Expr} (h : (x == Expr.Force (.Builtin .ChooseUnit)) = true) :
    x = .Force (.Builtin .ChooseUnit) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b' =>
      have : (b' == BuiltinFun.ChooseUnit) = true := h
      cases b' <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
theorem beq_trace {x : Expr} (h : (x == Expr.Force (.Builtin .Trace)) = true) :
    x = .Force (.Builtin .Trace) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b' =>
      have : (b' == BuiltinFun.Trace) = true := h
      cases b' <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

theorem evalBuiltin_chooseData {wb wi wl wm wc wd v : CekValue}
    (h : evalBuiltin .ChooseData [wb, wi, wl, wm, wc, wd] = some v) :
    v = wc ∨ v = wm ∨ v = wl ∨ v = wi ∨ v = wb := by
  have hconst : ∀ cs, evalBuiltinConst .ChooseData cs = none := by
    intro cs
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | _⟩⟩⟩⟩⟩ <;> rfl
  unfold evalBuiltin at h
  cases hp : evalBuiltinPassThrough .ChooseData [wb, wi, wl, wm, wc, wd] with
  | none =>
    rw [hp] at h
    cases he : extractConsts [wb, wi, wl, wm, wc, wd] with
    | none => rw [he] at h; cases h
    | some cs => rw [he] at h; simp only [hconst cs] at h; cases h
  | some r =>
    rw [hp] at h; cases h
    cases wd with
    | VCon k =>
      cases k with
      | Data d =>
        cases d <;> simp [evalBuiltinPassThrough] at hp <;> subst hp <;> simp
      | _ => simp [evalBuiltinPassThrough] at hp
    | _ => simp [evalBuiltinPassThrough] at hp

theorem evalBuiltin_ternarySelect {fn : BuiltinFun} {wf wt wcond v : CekValue}
    (hfn : fn = .IfThenElse ∨ fn = .ChooseList)
    (h : evalBuiltin fn [wf, wt, wcond] = some v) :
    v = wt ∨ v = wf := by
  have hconst : ∀ cs, evalBuiltinConst fn cs = none := by
    intro cs
    rcases hfn with rfl | rfl <;>
      rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> rfl
  unfold evalBuiltin at h
  cases hp : evalBuiltinPassThrough fn [wf, wt, wcond] with
  | none =>
    rw [hp] at h
    cases he : extractConsts [wf, wt, wcond] with
    | none => rw [he] at h; cases h
    | some cs => rw [he] at h; simp only [hconst cs] at h; cases h
  | some r =>
    rw [hp] at h; cases h
    rcases hfn with rfl | rfl
    · cases wcond with
      | VCon k =>
        cases k with
        | Bool cond =>
          simp only [evalBuiltinPassThrough, Option.some.injEq] at hp
          subst hp; cases cond <;> simp
        | _ => simp [evalBuiltinPassThrough] at hp
      | _ => simp [evalBuiltinPassThrough] at hp
    · cases wcond with
      | VCon k =>
        cases k with
        | ConstList _ xs =>
          simp only [evalBuiltinPassThrough, Option.some.injEq] at hp
          subst hp; cases xs.isEmpty <;> simp
        | _ => simp [evalBuiltinPassThrough] at hp
      | _ => simp [evalBuiltinPassThrough] at hp

theorem evalBuiltin_binaryPassthrough {fn : BuiltinFun} {wb w0 v : CekValue}
    (hfn : fn = .ChooseUnit ∨ fn = .Trace)
    (h : evalBuiltin fn [wb, w0] = some v) :
    v = wb := by
  have hconst : ∀ cs, evalBuiltinConst fn cs = none := by
    intro cs
    rcases hfn with rfl | rfl <;>
      rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> rfl
  unfold evalBuiltin at h
  cases hp : evalBuiltinPassThrough fn [wb, w0] with
  | none =>
    rw [hp] at h
    cases he : extractConsts [wb, w0] with
    | none => rw [he] at h; cases h
    | some cs => rw [he] at h; simp only [hconst cs] at h; cases h
  | some r =>
    rw [hp] at h; cases h
    rcases hfn with rfl | rfl
    · cases w0 with
      | VCon k =>
        cases k <;> simp [evalBuiltinPassThrough] at hp
        exact hp.symm
      | _ => simp [evalBuiltinPassThrough] at hp
    · cases w0 with
      | VCon k =>
        cases k <;> simp [evalBuiltinPassThrough] at hp
        exact hp.symm
      | _ => simp [evalBuiltinPassThrough] at hp

omit sv in
theorem find?_envClearedFor_none {ps : List VarId} {Γ : List (VarId × Expr)} {x : VarId}
    (hx : x ∈ ps) :
    (envClearedFor ps Γ).find? (fun entry => entry.1 == x) = none := by
  rw [List.find?_eq_none]
  intro entry hmem hbeq
  simp only [envClearedFor, List.mem_filter, Bool.not_eq_true'] at hmem
  have hcon : ps.contains entry.1 = true := List.contains_iff_exists_mem_beq.mpr ⟨x, hx, hbeq⟩
  rw [hmem.2] at hcon
  cases hcon

omit sv in
theorem factsHold_envClearedFor {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {ps : List VarId} {Γ : List (VarId × Expr)} {env : List VarId} {ρ : CekEnv}
    (h : FactsHold P Γ env ρ) :
    FactsHold P (envClearedFor ps Γ) env ρ :=
  h.filter (fun x => !ps.contains x) (fun x y hxy => by simp only [contains_congr hxy])

theorem halts_let {ρ : CekEnv} {tr tb : Term} {v : CekValue}
    (h : Halts ρ (.Apply (.Lam 0 tb) tr) v) :
    ∃ w, Halts ρ tr w ∧ Halts (ρ.extend w) tb v := by
  obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply h
  obtain rfl := halts_lam hwf
  rcases apply_reaches rest with ⟨_, _, heq, hbody⟩ | ⟨_, _, _, heq, _⟩
  · cases heq; exact ⟨wa, hwa, hbody⟩
  · cases heq

theorem halts_case_lam2 {ρ : CekEnv} {tbody : Term} {f₀ f₁ : CekValue} {v : CekValue}
    (h : Reaches (.compute ([f₀, f₁].map Frame.applyArg) ρ (.Lam 0 (.Lam 0 tbody))) (.halt v)) :
    Halts ((ρ.extend f₀).extend f₁) tbody v := by
  have h4 : steps 4 (.compute ([f₀, f₁].map Frame.applyArg) ρ (.Lam 0 (.Lam 0 tbody))) =
      .compute [] ((ρ.extend f₀).extend f₁) tbody := rfl
  obtain ⟨m, hm⟩ := h
  by_cases hm4 : m < 4
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [steps, step] at hm
  · rw [show m = 4 + (m - 4) by omega, steps_trans, h4] at hm
    exact ⟨m - 4, hm⟩

omit sv in
theorem lowerTotalExpr_case1_lam2 {env : List VarId} {a b : VarId} {scrut body : Expr} {t : Term}
    (h : lowerTotalExpr env (.Case scrut [.Lam a (.Lam b body)]) = some t) :
    ∃ ts tbody, lowerTotalExpr env scrut = some ts ∧
      lowerTotalExpr (b :: a :: env) body = some tbody ∧
      t = .Case ts [.Lam 0 (.Lam 0 tbody)] := by
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some h
  rw [MIR.lowerTotalExprList_cons] at htalts
  cases ha : lowerTotalExpr env (.Lam a (.Lam b body)) with
  | none => rw [ha] at htalts; cases htalts
  | some tlam =>
    rw [ha, MIR.lowerTotalExprList_nil] at htalts
    cases htalts
    obtain ⟨tlam', htlam', rfl⟩ := lowerTotalExpr_lam_some ha
    obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_lam_some htlam'
    exact ⟨ts, tbody, hts, htbody, rfl⟩

omit sv in
theorem lowerTotalExpr_case2_lam2 {env : List VarId} {h_var t_var : VarId} {scrut body nilAlt : Expr} {t : Term}
    (h : lowerTotalExpr env (.Case scrut [.Lam h_var (.Lam t_var body), nilAlt]) = some t) :
    ∃ ts tbody tnil, lowerTotalExpr env scrut = some ts ∧
      lowerTotalExpr (t_var :: h_var :: env) body = some tbody ∧
      lowerTotalExpr env nilAlt = some tnil ∧
      t = .Case ts [.Lam 0 (.Lam 0 tbody), tnil] := by
  obtain ⟨ts, tcons, tnil, hts, htcons, htnil, rfl⟩ := lowerTotalExpr_case2_some h
  obtain ⟨tlam', htlam', rfl⟩ := lowerTotalExpr_lam_some htcons
  obtain ⟨tbody, htbody, rfl⟩ := lowerTotalExpr_lam_some htlam'
  exact ⟨ts, tbody, tnil, hts, htbody, htnil, rfl⟩

/-! ## Soundness of `knownBoolRich` -/

theorem knownBoolRich_sound :
    ∀ (fuel : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownBoolRich fuel Γ e = true → FactsHold PF Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      BoolValue v := by
  intro fuel
  induction fuel with
  | zero =>
    intro Γ e env ρ t v h
    simp [knownBoolRich] at h
  | succ fuel ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    simp only [knownBoolRich, Bool.or_eq_true] at h
    rcases h with hcore | hkb
    · cases e with
      | Lit lit =>
        obtain ⟨c, ty⟩ := lit
        rw [lowerTotalExpr_lit] at hlow; cases hlow
        rw [halts_constant hv]
        cases c <;> simp at hcore
        cases ty with
        | AtomicType aty =>
          cases aty <;> simp at hcore
          exact ⟨_, rfl⟩
        | TypeOperator _ => simp at hcore
      | Error =>
        rw [lowerTotalExpr_error] at hlow; cases hlow
        exact absurd hv not_halts_error
      | Var x =>
        simp only at hcore
        cases hf : Γ.find? (fun entry => entry.1 == x) with
        | none => rw [hf] at hcore; cases hcore
        | some entry =>
          rw [hf] at hcore
          obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
          obtain ⟨⟨t', ht', hv'⟩, hfr'⟩ := hp
          exact ih Γ entry.2 (by simpa using hcore) hfacts' hd' hfr' ht' hv'
      | App f b =>
        simp only [Bool.or_eq_true] at hcore
        rcases hcore with ((hcd | htern) | hbin) | hbuiltin
        · cases f with
          | App f1 i =>
            cases f1 with
            | App f2 l =>
              cases f2 with
              | App f3 m =>
                cases f3 with
                | App f4 c =>
                  cases f4 with
                  | App sel d =>
                    simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hcd
                    obtain ⟨hsel, hc, hm, hl, hi, hb⟩ := hcd
                    simp only [freshIn, Bool.and_eq_true] at hfresh
                    obtain ⟨⟨⟨⟨⟨⟨hfsel, _⟩, hfc⟩, hfm⟩, hfl⟩, hfi⟩, hfb⟩ := hfresh
                    obtain ⟨tf, tb, htf, htb, rfl⟩ := lowerTotalExpr_app_some hlow
                    obtain ⟨tf1, ti, htf1, hti, rfl⟩ := lowerTotalExpr_app_some htf
                    obtain ⟨tf2, tl, htf2, htl, rfl⟩ := lowerTotalExpr_app_some htf1
                    obtain ⟨tf3, tm, htf3, htm, rfl⟩ := lowerTotalExpr_app_some htf2
                    obtain ⟨tf4, tc, htf4, htc, rfl⟩ := lowerTotalExpr_app_some htf3
                    obtain ⟨tsel, td, htsel, _, rfl⟩ := lowerTotalExpr_app_some htf4
                    obtain ⟨wf, wb, hwf, hwb, happ5⟩ := halts_apply hv
                    obtain ⟨wf1, wi, hwf1, hwi, happ4⟩ := halts_apply hwf
                    obtain ⟨wf2, wl, hwf2, hwl, happ3⟩ := halts_apply hwf1
                    obtain ⟨wf3, wm, hwf3, hwm, happ2⟩ := halts_apply hwf2
                    obtain ⟨wf4, wc, hwf4, hwc, happ1⟩ := halts_apply hwf3
                    obtain ⟨wsel, wd, hwsel, _, happ0⟩ := halts_apply hwf4
                    have hsel_halts := resolveHead_forced_halts fuel Γ sel (beq_chooseData hsel) rfl
                      (hfacts.mono PF_produces) hd htsel
                    obtain rfl := halts_unique hwsel hsel_halts
                    have h4 := apply_partial rfl happ0; subst h4
                    have h3 := apply_partial rfl happ1; subst h3
                    have h2 := apply_partial rfl happ2; subst h2
                    have h1 := apply_partial rfl happ3; subst h1
                    have h0 := apply_partial rfl happ4; subst h0
                    have hev := apply_final rfl happ5
                    rcases evalBuiltin_chooseData hev with rfl | rfl | rfl | rfl | rfl
                    · exact ih Γ c hc hfacts hd hfc htc hwc
                    · exact ih Γ m hm hfacts hd hfm htm hwm
                    · exact ih Γ l hl hfacts hd hfl htl hwl
                    · exact ih Γ i hi hfacts hd hfi hti hwi
                    · exact ih Γ b hb hfacts hd hfb htb hwb
                  | _ => simp at hcd
                | _ => simp at hcd
              | _ => simp at hcd
            | _ => simp at hcd
          | _ => simp at hcd
        · cases f with
          | App f1 t =>
            cases f1 with
            | App sel cond =>
              simp only [Bool.and_eq_true, Bool.or_eq_true] at htern
              obtain ⟨⟨hsel, ht_rich⟩, hb_rich⟩ := htern
              simp only [freshIn, Bool.and_eq_true] at hfresh
              obtain ⟨⟨⟨hfsel, _⟩, hft⟩, hfb⟩ := hfresh
              obtain ⟨tf, tb, htf, htb, rfl⟩ := lowerTotalExpr_app_some hlow
              obtain ⟨tf1, tt, htf1, htt, rfl⟩ := lowerTotalExpr_app_some htf
              obtain ⟨tsel, tc, htsel, _, rfl⟩ := lowerTotalExpr_app_some htf1
              obtain ⟨wf, wb, hwf, hwb, happ2⟩ := halts_apply hv
              obtain ⟨wf1, wt, hwf1, hwt, happ1⟩ := halts_apply hwf
              obtain ⟨wsel, wcond, hwsel, _, happ0⟩ := halts_apply hwf1
              rcases hsel with hite | hcl
              · have hsel_halts := resolveHead_forced_halts fuel Γ sel (beq_ifThenElse hite) rfl
                  (hfacts.mono PF_produces) hd htsel
                obtain rfl := halts_unique hwsel hsel_halts
                have h1 := apply_partial rfl happ0; subst h1
                have h0 := apply_partial rfl happ1; subst h0
                have hev := apply_final rfl happ2
                rcases evalBuiltin_ternarySelect (.inl rfl) hev with rfl | rfl
                · exact ih Γ t ht_rich hfacts hd hft htt hwt
                · exact ih Γ b hb_rich hfacts hd hfb htb hwb
              · have hsel_halts := resolveHead_forced_halts fuel Γ sel (beq_chooseList hcl) rfl
                  (hfacts.mono PF_produces) hd htsel
                obtain rfl := halts_unique hwsel hsel_halts
                have h1 := apply_partial rfl happ0; subst h1
                have h0 := apply_partial rfl happ1; subst h0
                have hev := apply_final rfl happ2
                rcases evalBuiltin_ternarySelect (.inr rfl) hev with rfl | rfl
                · exact ih Γ t ht_rich hfacts hd hft htt hwt
                · exact ih Γ b hb_rich hfacts hd hfb htb hwb
            | _ => simp at htern
          | _ => simp at htern
        · cases f with
          | App sel arg0 =>
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hbin
            obtain ⟨hsel, hb_rich⟩ := hbin
            simp only [freshIn, Bool.and_eq_true] at hfresh
            obtain ⟨⟨hfsel, _⟩, hfb⟩ := hfresh
            obtain ⟨tf, tb, htf, htb, rfl⟩ := lowerTotalExpr_app_some hlow
            obtain ⟨tsel, t0, htsel, _, rfl⟩ := lowerTotalExpr_app_some htf
            obtain ⟨wf, wb, hwf, hwb, happ1⟩ := halts_apply hv
            obtain ⟨wsel, w0, hwsel, _, happ0⟩ := halts_apply hwf
            rcases hsel with hcu | htr
            · have hsel_halts := resolveHead_forced_halts fuel Γ sel (beq_chooseUnit hcu) rfl
                (hfacts.mono PF_produces) hd htsel
              obtain rfl := halts_unique hwsel hsel_halts
              have h0 := apply_partial rfl happ0; subst h0
              have hev := apply_final rfl happ1
              obtain rfl := evalBuiltin_binaryPassthrough (.inl rfl) hev
              exact ih Γ b hb_rich hfacts hd hfb htb hwb
            · have hsel_halts := resolveHead_forced_halts fuel Γ sel (beq_trace htr) rfl
                (hfacts.mono PF_produces) hd htsel
              obtain rfl := halts_unique hwsel hsel_halts
              have h0 := apply_partial rfl happ0; subst h0
              have hev := apply_final rfl happ1
              obtain rfl := evalBuiltin_binaryPassthrough (.inr rfl) hev
              exact ih Γ b hb_rich hfacts hd hfb htb hwb
          | _ => simp at hbin
        · obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
          obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
          cases hp : builtinProtocolAfterSuccess (resolveHead fuel Γ f) with
          | none => rw [hp] at hbuiltin; cases hbuiltin
          | some pr =>
            obtain ⟨fn, rem⟩ := pr
            rw [hp] at hbuiltin
            simp only [Option.any_some, Bool.and_eq_true] at hbuiltin
            obtain ⟨⟨hhead, hfinal⟩, hfn⟩ := hbuiltin
            have hrem : rem = .one .argV := by
              cases rem with
              | one k =>
                simp only [ExpectedArgs.head] at hhead
                cases k
                · rfl
                · exact absurd hhead (by decide)
              | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
            subst hrem
            have hstate := resolveHead_protocol PF_produces fuel Γ f hp hfacts hd htf hwf
            obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
            exact booleanBuiltin_result hfn hlen heval
      | Let bs body =>
        cases bs with
        | nil =>
          simp only at hcore
          rw [freshIn_let_nil] at hfresh
          rw [lowerTotalExpr_let_nil] at hlow
          exact ih Γ body hcore hfacts hd hfresh hlow hv
        | cons b rest =>
          obtain ⟨x, rhs, er⟩ := b
          simp only at hcore
          rw [freshIn_let_cons] at hfresh
          simp only [freshIn, freshInLet, Bool.and_eq_true] at hfresh
          obtain ⟨⟨hfr, hx⟩, hrest⟩ := hfresh
          rw [lowerTotalExpr_let_cons] at hlow
          obtain ⟨tr, tb, htr, htb, rfl⟩ := lowerTotalExpr_let_single_some hlow
          obtain ⟨w, hw, hbody⟩ := halts_let hv
          exact ih ((x, rhs) :: Γ) (.Let rest body) hcore
            (hfacts.push ⟨⟨tr, htr, hw⟩, hfr⟩) (hd.cons hx)
            (by simpa [freshIn] using hrest) htb hbody
      | Case scrut alts =>
        simp only at hcore
        split at hcore
        · cases hcore
        · split at hcore
          · rename_i _ hall
            rw [List.all_eq_true] at hall
            obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
            simp only [freshIn, Bool.and_eq_true] at hfresh
            refine case_result BoolValue hv ?_
            intro alt hmem w hw
            obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
            obtain ⟨c, rfl⟩ := ih Γ a (hall a ha) hfacts hd
              (freshInList_iff.mp hfresh.2 a ha) hlowa hw
            exact ⟨_, rfl, c, rfl⟩
          · split at hcore
            · rename_i _ _ hcp
              simp only [Bool.and_eq_true] at hcp
              cases alts with
              | nil => simp at hcore
              | cons alt0 rest_alts =>
                cases rest_alts with
                | cons _ _ => simp at hcore
                | nil =>
                  cases alt0 with
                  | Lam a inner =>
                    cases inner with
                    | Lam b body =>
                      simp only at hcore
                      obtain ⟨ts, tbody, hts, htbody, rfl⟩ := lowerTotalExpr_case1_lam2 hlow
                      simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
                      obtain ⟨_, ⟨ha_fresh, hb_fresh, hbody_fresh⟩, _⟩ := hfresh
                      obtain ⟨w, hw, rest⟩ := halts_case hv
                      obtain ⟨i, fs, rfl⟩ :=
                        constructorPair_sound PF_produces fuel Γ scrut hcp.1 hfacts hd hts hw
                      have r := reaches_halt_of_step (by simp) rest
                      simp [step, constToTagAndFields] at r
                      have hr : Halts ((ρ.extend (.VCon (.Integer i))).extend (.VCon (.dataList fs))) tbody v :=
                        halts_case_lam2 r
                      have hd' : EnvDistinct (b :: a :: env) := (hd.cons ha_fresh).cons hb_fresh
                      have hfacts' : FactsHold PF (envClearedFor [a, b] Γ) (b :: a :: env)
                          ((ρ.extend (.VCon (.Integer i))).extend (.VCon (.dataList fs))) :=
                        ((factsHold_envClearedFor hfacts).extend (.VCon (.Integer i))
                          (find?_envClearedFor_none (by simp))).extend (.VCon (.dataList fs))
                          (find?_envClearedFor_none (by simp))
                      exact ih (envClearedFor [a, b] Γ) body hcore hfacts' hd' hbody_fresh htbody hr
                    | _ => simp at hcore
                  | _ => simp at hcore
            · split at hcore
              · rename_i _ _ _ hkl
                simp only [Bool.and_eq_true] at hkl
                cases alts with
                | nil => simp at hcore
                | cons alt0 rest_alts =>
                  cases rest_alts with
                  | nil => simp at hcore
                  | cons nilAlt rest2 =>
                    cases rest2 with
                    | cons _ _ => simp at hcore
                    | nil =>
                      cases alt0 with
                      | Lam h_var inner =>
                        cases inner with
                        | Lam t_var body =>
                          simp only [Bool.and_eq_true] at hcore
                          obtain ⟨hbody_rich, hnil_rich⟩ := hcore
                          obtain ⟨ts, tbody, tnil, hts, htbody, htnil, rfl⟩ := lowerTotalExpr_case2_lam2 hlow
                          simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
                          obtain ⟨_, ⟨hh_fresh, ht_fresh, hbody_fresh⟩, hnil_fresh, _⟩ := hfresh
                          obtain ⟨w, hw, rest⟩ := halts_case hv
                          have hlist := knownList_sound PF_produces fuel Γ scrut hkl.1 hfacts hd hts hw
                          cases w with
                          | VCon c =>
                            cases c with
                            | ConstList ty xs =>
                              cases xs with
                              | nil =>
                                have r := reaches_halt_of_step (by simp) rest
                                simp [step, constToTagAndFields] at r
                                exact ih Γ nilAlt hnil_rich hfacts hd hnil_fresh htnil r
                              | cons hd_val tl_val =>
                                have r := reaches_halt_of_step (by simp) rest
                                simp [step, constToTagAndFields] at r
                                have hr : Halts ((ρ.extend (.VCon hd_val)).extend (.VCon (.ConstList ty tl_val)))
                                    tbody v := halts_case_lam2 r
                                have hd' : EnvDistinct (t_var :: h_var :: env) := (hd.cons hh_fresh).cons ht_fresh
                                have hfacts' : FactsHold PF (envClearedFor [h_var, t_var] Γ) (t_var :: h_var :: env)
                                    ((ρ.extend (.VCon hd_val)).extend (.VCon (.ConstList ty tl_val))) :=
                                  ((factsHold_envClearedFor hfacts).extend (.VCon hd_val)
                                    (find?_envClearedFor_none (by simp))).extend (.VCon (.ConstList ty tl_val))
                                    (find?_envClearedFor_none (by simp))
                                exact ih (envClearedFor [h_var, t_var] Γ) body hbody_rich hfacts' hd'
                                  hbody_fresh htbody hr
                            | _ => simp [ListValue] at hlist
                          | _ => simp [ListValue] at hlist
                        | _ => simp at hcore
                      | _ => simp at hcore
              · cases hcore
      | Force body =>
        cases body with
        | App b1 arg2 =>
          cases b1 with
          | App b2 arg1 =>
            cases b2 with
            | App selector cond =>
              simp only at hcore
              split at hcore
              · rename_i hsel
                cases hr1 : resolveHead 64 Γ arg1 with
                | Delay d1 =>
                  cases hr2 : resolveHead 64 Γ arg2 with
                  | Delay d2 =>
                    rw [hr1, hr2] at hcore
                    simp only [Bool.and_eq_true] at hcore
                    obtain ⟨hd1_rich, hd2_rich⟩ := hcore
                    simp only [freshIn, Bool.and_eq_true] at hfresh
                    obtain ⟨⟨⟨hfsel, _⟩, hfa1⟩, hfa2⟩ := hfresh
                    obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some hlow
                    obtain ⟨tf2, ta2, htf2, hta2, rfl⟩ := lowerTotalExpr_app_some htb
                    obtain ⟨tf1, ta1, htf1, hta1, rfl⟩ := lowerTotalExpr_app_some htf2
                    obtain ⟨tsel, tcond, htsel, htcond, rfl⟩ := lowerTotalExpr_app_some htf1
                    obtain ⟨w, hw, rest⟩ := halts_force hv
                    obtain ⟨wf2, wa2, hwf2, hwa2, happ2⟩ := halts_apply hw
                    obtain ⟨wf1, wa1, hwf1, hwa1, happ1⟩ := halts_apply hwf2
                    obtain ⟨wsel, wcond, hwsel, hwcond, happ0⟩ := halts_apply hwf1
                    have hsusp1 := resolveHead_delay PF_hP 64 Γ arg1 hr1 hfacts hd hfa1 hta1 hwa1
                    have hsusp2 := resolveHead_delay PF_hP 64 Γ arg2 hr2 hfacts hd hfa2 hta2 hwa2
                    obtain ⟨k1, dt1, _, hdt1, rfl, hfd1, hfacts1, hd1⟩ := hsusp1
                    obtain ⟨k2, dt2, _, hdt2, rfl, hfd2, hfacts2, hd2⟩ := hsusp2
                    rcases hsel with hsel' | hsel'
                    · have hsel_halts := resolveHead_forced_halts fuel Γ selector (beq_ifThenElse hsel') rfl
                        (hfacts.mono PF_produces) hd htsel
                      obtain rfl := halts_unique hwsel hsel_halts
                      have h2 := apply_partial rfl happ0; subst h2
                      have h1 := apply_partial rfl happ1; subst h1
                      have hev := apply_final rfl happ2
                      rcases evalBuiltin_select (.inl rfl) hev with hEq | hEq
                      · rw [hEq] at rest
                        have hdt : Halts (dropEnv k2 ρ) dt2 v := reaches_halt_of_step (by simp) rest
                        exact ih Γ d2 hd2_rich hfacts2 hd2 hfd2 hdt2 hdt
                      · rw [hEq] at rest
                        have hdt : Halts (dropEnv k1 ρ) dt1 v := reaches_halt_of_step (by simp) rest
                        exact ih Γ d1 hd1_rich hfacts1 hd1 hfd1 hdt1 hdt
                    · have hsel_halts := resolveHead_forced_halts fuel Γ selector (beq_chooseList hsel') rfl
                        (hfacts.mono PF_produces) hd htsel
                      obtain rfl := halts_unique hwsel hsel_halts
                      have h2 := apply_partial rfl happ0; subst h2
                      have h1 := apply_partial rfl happ1; subst h1
                      have hev := apply_final rfl happ2
                      rcases evalBuiltin_select (.inr rfl) hev with hEq | hEq
                      · rw [hEq] at rest
                        have hdt : Halts (dropEnv k2 ρ) dt2 v := reaches_halt_of_step (by simp) rest
                        exact ih Γ d2 hd2_rich hfacts2 hd2 hfd2 hdt2 hdt
                      · rw [hEq] at rest
                        have hdt : Halts (dropEnv k1 ρ) dt1 v := reaches_halt_of_step (by simp) rest
                        exact ih Γ d1 hd1_rich hfacts1 hd1 hfd1 hdt1 hdt
                  | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _
                  | Force _ | Constr _ _ | Case _ _ | Let _ _ =>
                    rw [hr1, hr2] at hcore; cases hcore
                | Var _ | Lit _ | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _
                | Force _ | Constr _ _ | Case _ _ | Let _ _ =>
                  rw [hr1] at hcore; cases hcore
              · cases hcore
            | _ => simp at hcore
          | _ => simp at hcore
        | _ => simp at hcore
      | Lam _ _ | Fix _ _ | Builtin _ | Delay _ | Constr _ _ => simp at hcore
    · exact knownBoolean_sound PF_hP (fuel + 1) Γ e hkb hfacts hd hfresh hlow hv

/-! ## Rule 1: `Force (IfThenElse cond arg1 arg2)` over rich Bool -/

theorem richBool_ite_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel cond arg1 arg2 : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .IfThenElse))
    (hknown : knownBoolRich 64 Γ cond = true)
    (hp1 : isPure arg1 = true) (hp2 : isPure arg2 = true) :
    FactRel G PF Γ
      (.Force (.App (.App (.App sel cond) arg1) arg2))
      (.Case cond [unwrapForce arg2, unwrapForce arg1]) := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  obtain ⟨⟨⟨_, hfc⟩, _⟩, _⟩ := hfresh
  obtain ⟨tx, htx, rfl⟩ := lowerTotalExpr_force_some hlow
  obtain ⟨ta, t2, hta, ht2, rfl⟩ := lowerTotalExpr_app_some htx
  obtain ⟨tb, t1, htb, ht1, rfl⟩ := lowerTotalExpr_app_some hta
  obtain ⟨ts, tc, hts, htc, rfl⟩ := lowerTotalExpr_app_some htb
  obtain ⟨t1', ht1', hobs1⟩ := unwrapForce_lower_val ht1
  obtain ⟨t2', ht2', hobs2⟩ := unwrapForce_lower_val ht2
  refine ⟨.Case tc [t2', t1'], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, htc]
    simp [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, ht2', ht1']
  · intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd hts
    obtain ⟨v1, hv1⟩ := Purity.isPure_halts (expandFix arg1) t1 env ρ
      (Purity.isPure_expandFix arg1 hp1) ht1 hws
    obtain ⟨v2, hv2⟩ := Purity.isPure_halts (expandFix arg2) t2 env ρ
      (Purity.isPure_expandFix arg2 hp2) ht2 hws
    refine obsRefines_of_reaches
      (s₁' := .compute (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
        .arg t1 ρ :: .arg t2 ρ :: .force :: π) ρ tc)
      (s₂' := .compute (.caseScrutinee [t2', t1'] ρ :: π) ρ tc)
      ?_ (reaches_of_steps 1 rfl) ?_
    · exact reaches_trans (reaches_of_steps 4 rfl)
        (reaches_trans (halts_on_stack hsel_halts _) (reaches_of_steps 1 rfl))
    · refine obsRefines_of_continuation ?_
      intro v hv
      obtain ⟨c, rfl⟩ := knownBoolRich_sound 64 Γ cond hknown hF hd hfc htc hv
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .IfThenElse [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg t1 ρ :: .arg t2 ρ :: .force :: π) (.VCon (.Bool c)))
          (.ret (.force :: π) (if c then v1 else v2)) := by
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hv1 _) ?_
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hv2 _) ?_
        refine ⟨1, ?_⟩
        cases c <;> rfl
      cases c with
      | true =>
        exact obsRefines_of_reaches hsrc (reaches_of_steps 1 rfl) (hobs1 ρ π v1 hv1)
      | false =>
        exact obsRefines_of_reaches hsrc (reaches_of_steps 1 rfl) (hobs2 ρ π v2 hv2)

/-! ## Rule 2: Identity Bool Case `Case cond [False, True] ⟶ cond` -/

theorem richBool_idCase_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {cond : Expr}
    (hknown : knownBoolRich 64 Γ cond = true) :
    FactRel G PF Γ
      (.Case cond [.Lit (.Bool false, .AtomicType .TypeBool), .Lit (.Bool true, .AtomicType .TypeBool)])
      cond := by
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨hfc, _⟩ := hfresh
  obtain ⟨tc, t0, t1, htc, ht0, ht1, rfl⟩ := lowerTotalExpr_case2_some hlow
  rw [lowerTotalExpr_lit] at ht0 ht1
  cases ht0; cases ht1
  refine ⟨tc, htc, ?_⟩
  intro ρ π henv hlen hπ hF
  refine obsRefines_of_reaches (reaches_of_steps 1 rfl) (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro v hv
  obtain ⟨c, rfl⟩ := knownBoolRich_sound 64 Γ cond hknown hF hd hfc htc hv
  cases c with
  | false =>
    exact obsRefines_of_reaches
      ⟨2, by simp [steps, step, constToTagAndFields]⟩
      (reaches_refl _) (obsRefines_refl _)
  | true =>
    exact obsRefines_of_reaches
      ⟨2, by simp [steps, step, constToTagAndFields]⟩
      (reaches_refl _) (obsRefines_refl _)

/-! ## Rule 3: Constant Pure Bool Case `Case cond [b, b] ⟶ b` -/

theorem richBool_constCase_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {cond : Expr} {b b' : Bool}
    (hbb : (b == b') = true) (hpure : isPure cond = true)
    (hknown : knownBoolRich 64 Γ cond = true) :
    FactRel G PF Γ
      (.Case cond [.Lit (.Bool b, .AtomicType .TypeBool), .Lit (.Bool b', .AtomicType .TypeBool)])
      (.Lit (.Bool b, .AtomicType .TypeBool)) := by
  have heq : b = b' := beq_iff_eq.mp hbb
  subst heq
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, freshInList, Bool.and_eq_true] at hfresh
  obtain ⟨hfc, _⟩ := hfresh
  obtain ⟨tc, t0, t1, htc, ht0, ht1, rfl⟩ := lowerTotalExpr_case2_some hlow
  rw [lowerTotalExpr_lit] at ht0 ht1
  cases ht0; cases ht1
  refine ⟨.Constant (.Bool b, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv hlen hπ hF
  obtain ⟨v, hv⟩ := Purity.isPure_halts (expandFix cond) tc env ρ
    (Purity.isPure_expandFix cond hpure) htc (wellSized_of_wellFormed henv)
  obtain ⟨c, rfl⟩ := knownBoolRich_sound 64 Γ cond hknown hF hd hfc htc hv
  refine obsRefines_of_reaches ?_ (reaches_refl _) (obsRefines_refl _)
  exact reaches_trans (reaches_of_steps 1 rfl)
    (reaches_trans (halts_on_stack hv _) (reaches_of_steps 1 (bool_case_same c)))

/-! ## Rewrite & walk soundness -/

theorem richBoolRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (richBoolRewrite Γ e) := by
  unfold richBoolRewrite
  split
  · rename_i sel cond arg1 arg2
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact richBool_ite_factRel (beq_ifThenElse hcond.1.1.1.1) hcond.1.1.1.2
        hcond.1.1.2 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · rename_i cond
    split
    · rename_i hknown
      exact richBool_idCase_factRel hknown
    · exact FactRel.refl _ _ _ _
  · rename_i cond b b'
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact richBool_constCase_factRel hcond.1.1 hcond.1.2 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem lowerRichBoolChoicesWalk_factRel (e : Expr) (Γ : List (VarId × Expr)) :
    FactRel (fun _ => True) PF Γ e (lowerRichBoolChoicesWalk Γ e) := by
  match e with
  | .Force body =>
    rw [lowerRichBoolChoicesWalk]
    refine ((lowerRichBoolChoicesWalk_factRel body Γ).force.trans
      (richBoolRewrite_factRel Γ _) ?_).trans (richBoolRewrite_factRel Γ _) ?_
    · intro env _ hf
      simp only [freshIn] at hf ⊢
      exact lowerRichBoolChoicesWalk_fresh body Γ env hf
    · intro env _ hf
      apply richBoolRewrite_fresh
      simp only [freshIn] at hf ⊢
      exact lowerRichBoolChoicesWalk_fresh body Γ env hf
  | .Let [] body =>
    rw [lowerRichBoolChoicesWalk]
    exact (lowerRichBoolChoicesWalk_factRel body Γ).congr_left
      (fun env => lowerTotalExpr_let_nil env body) (fun avoid => freshIn_let_nil avoid body)
  | .Let ((x, r, er) :: rest) body =>
    rw [lowerRichBoolChoicesWalk]
    exact (FactRel.let_single (lowerRichBoolChoicesWalk Γ r) trivial (.inr rfl)
      (lowerRichBoolChoicesWalk_factRel r Γ)
      (lowerRichBoolChoicesWalk_factRel (.Let rest body) _)
      (fun env ρ v _ _ hfr hp => ⟨hp, lowerRichBoolChoicesWalk_fresh r Γ env hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)
  | .Lam x b =>
    rw [lowerRichBoolChoicesWalk]
    exact (lowerRichBoolChoicesWalk_factRel b Γ).lam trivial
  | .Fix f b =>
    rw [lowerRichBoolChoicesWalk]
    cases b with
    | Lam x inner =>
      rw [lowerRichBoolChoicesWalk]
      exact (lowerRichBoolChoicesWalk_factRel inner Γ).fix_lam trivial trivial
        (fun _ _ => trivial)
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a =>
    rw [lowerRichBoolChoicesWalk]
    exact (lowerRichBoolChoicesWalk_factRel f Γ).app
      (lowerRichBoolChoicesWalk_factRel a Γ)
  | .Delay b =>
    rw [lowerRichBoolChoicesWalk]
    exact (lowerRichBoolChoicesWalk_factRel b Γ).delay
  | .Constr tag fields =>
    rw [lowerRichBoolChoicesWalk]
    exact FactRel.constr
      (listRel_attach_map fields _ fun c _ => lowerRichBoolChoicesWalk_factRel c Γ)
  | .Case scrutinee alternatives =>
    rw [lowerRichBoolChoicesWalk]
    refine (FactRel.case (lowerRichBoolChoicesWalk_factRel scrutinee Γ)
      (listRel_attach_map alternatives _ fun c _ => lowerRichBoolChoicesWalk_factRel c Γ)).trans
      (richBoolRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨lowerRichBoolChoicesWalk_fresh scrutinee Γ env hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro x hx
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact lowerRichBoolChoicesWalk_fresh c Γ env (hf2 c hc)
  | .Var _ | .Lit _ | .Builtin _ | .Error =>
    rw [lowerRichBoolChoicesWalk]
    exact FactRel.refl _ _ _ _
termination_by exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize, exprSizeBinds]; omega)
    | (simp only [exprSize, exprSizeBinds]; have := exprSize_pos r; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

/-- Lowering `IfThenElse` over rich Booleans and simplifying identity/constant
    Boolean cases (`lowerRichBoolChoices`) refines its input under every `SemVariant`. -/
theorem lowerRichBoolChoices_refines (e : Expr) :
    MIRCtxRefines e (lowerRichBoolChoices e) := by
  unfold lowerRichBoolChoices
  simp only
  split
  · rename_i hws
    exact mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
        (lowerRichBoolChoicesWalk_factRel _ []))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.RichBoolChoice
