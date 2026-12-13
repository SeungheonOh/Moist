import Moist.MIR.Optimize.Advanced.CaseWrapperFactor
import Moist.Verified.RecordsSoundness
import Moist.Verified.EqualArmsAlgebraSoundness

/-! # Soundness of Case Wrapper Factoring (`factorCaseWrappers`)

Proves `Moist.Verified.CaseWrapperFactor.factorCaseWrappers_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.factorCaseWrappers e)`
for every `SemVariant` (`.C` and `.E`).
-/

namespace Moist.Verified.ShapeFacts.CaseWrapperFactor

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.CaseWrapperFactor
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra (ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.EqualArmsAlgebra (UnitValue knownUnit_sound beq_error)

section Soundness

variable [sv : Moist.CEK.SemVariant]

/-! ## Environment clearing and `FactRel` helpers -/

omit sv in
private theorem envCleared_congr (binder : VarId) :
    ∀ x y : VarId, (x == y) = true → (!(x == binder)) = (!(y == binder)) := by
  intro x y hxy
  have h1 := (VarId.beq_true_iff x y).mp hxy
  show (!(x.origin == binder.origin && x.uid == binder.uid)) =
       (!(y.origin == binder.origin && y.uid == binder.uid))
  rw [h1.1, h1.2]

private theorem factRel_filter_env {G : VarId → Prop}
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {binder : VarId} {e e' : Expr}
    (h : FactRel G P (envCleared binder Γ) e e') : FactRel G P Γ e e' := by
  intro env t hG hd hfresh hk hsc hlow
  have hk' : KeysBound (envCleared binder Γ) env := fun entry hmem =>
    hk entry (List.mem_filter.mp hmem).1
  have hsc' : FactsScoped (envCleared binder Γ) env := fun x entry i hf hl =>
    hsc x entry i (find?_filter_key (fun k => !(k == binder)) (envCleared_congr binder) x Γ hf) hl
  obtain ⟨t', ht', hr⟩ := h env t hG hd hfresh hk' hsc' hlow
  refine ⟨t', ht', hr.mono fun ρ hF => ?_⟩
  exact hF.filter (fun k => !(k == binder)) (envCleared_congr binder)

omit sv in
private theorem find?_cons_envCleared (binder : VarId) (rhs : Expr) (Γ : List (VarId × Expr))
    (x : VarId) :
    ((binder, rhs) :: envCleared binder Γ).find? (fun entry => entry.1 == x) =
      ((binder, rhs) :: Γ).find? (fun entry => entry.1 == x) := by
  by_cases hbx : (binder == x) = true
  · simp only [List.find?_cons, hbx]
  · have hbx' : (binder == x) = false := by simpa using hbx
    simp only [List.find?_cons, hbx']
    cases hf : (envCleared binder Γ).find? (fun entry => entry.1 == x) with
    | some entry =>
      exact (find?_filter_key (fun k => !(k == binder)) (envCleared_congr binder) x Γ hf).symm
    | none =>
      cases hg : Γ.find? (fun entry => entry.1 == x) with
      | none => rfl
      | some entry =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hg
        have hkey : (entry.1 == x) = true := by simpa using List.find?_some hg
        have hnot : (!(entry.1 == binder)) = true := by
          cases heb : (entry.1 == binder)
          · rfl
          · have : (binder == x) = true := by
              have h1 := (VarId.beq_true_iff entry.1 binder).mp heb
              have h2 := (VarId.beq_true_iff entry.1 x).mp hkey
              exact (VarId.beq_true_iff binder x).mpr ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
            rw [this] at hbx'; cases hbx'
        have hmem_filt : entry ∈ envCleared binder Γ := List.mem_filter.mpr ⟨hmem, hnot⟩
        have := List.find?_eq_none.mp hf entry hmem_filt
        simp [hkey] at this

private theorem factRel_cons_envCleared {G : VarId → Prop}
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    {Γ : List (VarId × Expr)} {binder : VarId} {rhs : Expr} {e e' : Expr}
    (h : FactRel G P ((binder, rhs) :: envCleared binder Γ) e e') :
    FactRel G P ((binder, rhs) :: Γ) e e' := by
  intro env t hG hd hfresh hk hsc hlow
  have hk' : KeysBound ((binder, rhs) :: envCleared binder Γ) env := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hk (binder, rhs) (.head _)
    · exact hk entry (.tail _ (List.mem_filter.mp hmem).1)
  have hsc' : FactsScoped ((binder, rhs) :: envCleared binder Γ) env := by
    intro x entry i hf hl
    rw [find?_cons_envCleared] at hf
    exact hsc x entry i hf hl
  obtain ⟨t', ht', hr⟩ := h env t hG hd hfresh hk' hsc' hlow
  refine ⟨t', ht', hr.mono fun ρ hF => ?_⟩
  intro x entry i hf hl
  rw [find?_cons_envCleared] at hf
  exact hF x entry i hf hl

/-! ## Equality, direct builtin, and pure atom evaluation helpers -/

omit sv in
private theorem lowerTotalExpr_constr_single {env : List VarId} {tag : Nat} {a : Expr} {t : Term}
    (h : lowerTotalExpr env (.Constr tag [a]) = some t) :
    ∃ ta, lowerTotalExpr env a = some ta ∧ t = .Constr tag [ta] := by
  rw [MIR.lowerTotalExpr_constr_of_list, MIR.lowerTotalExprList_cons] at h
  cases ha : lowerTotalExpr env a with
  | none => rw [ha] at h; cases h
  | some ta =>
    rw [ha, MIR.lowerTotalExprList_nil] at h
    cases h
    exact ⟨ta, rfl, rfl⟩

omit sv in
private theorem lowerTotalExpr_constr_single_eq {env : List VarId} {tag : Nat} {a : Expr} {ta : Term}
    (h : lowerTotalExpr env a = some ta) :
    lowerTotalExpr env (.Constr tag [a]) = some (.Constr tag [ta]) := by
  rw [MIR.lowerTotalExpr_constr_of_list, MIR.lowerTotalExprList_cons, h,
    MIR.lowerTotalExprList_nil]
  rfl

omit sv in
private theorem lowerTotalExprList_length {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term},
      MIR.lowerTotalExprList env es = some ts → ts.length = es.length
  | [], ts, h => by rw [MIR.lowerTotalExprList_nil] at h; cases h; rfl
  | e :: es, ts, h => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases he : lowerTotalExpr env e with
    | none => rw [he] at h; cases h
    | some te =>
      cases hes : MIR.lowerTotalExprList env es with
      | none => rw [he, hes] at h; cases h
      | some tes =>
        rw [he, hes] at h; cases h
        simp [lowerTotalExprList_length hes]

omit sv in
private theorem expr_beq_directBuiltin {fn fn' : Expr} {b : BuiltinFun}
    (hdir : directBuiltinFun? fn = some b) (hbeq : (fn' == fn) = true) : fn' = fn := by
  cases fn with
  | Builtin b0 =>
    simp only [directBuiltinFun?, Option.some.injEq] at hdir; subst hdir
    cases fn' with
    | Builtin b1 =>
      have hb : (b1 == b0) = true := hbeq
      rw [MIR.builtinFun_eq_of_beq hb]
    | _ => cases hbeq
  | Force e =>
    cases e with
    | Builtin b0 =>
      simp only [directBuiltinFun?, Option.some.injEq] at hdir; subst hdir
      cases fn' with
      | Force e' =>
        cases e' with
        | Builtin b1 =>
          have hb : (b1 == b0) = true := hbeq
          rw [MIR.builtinFun_eq_of_beq hb]
        | _ => cases hbeq
      | _ => cases hbeq
    | Force e2 =>
      cases e2 with
      | Builtin b0 =>
        simp only [directBuiltinFun?, Option.some.injEq] at hdir; subst hdir
        cases fn' with
        | Force e' =>
          cases e' with
          | Force e2' =>
            cases e2' with
            | Builtin b1 =>
              have hb : (b1 == b0) = true := hbeq
              rw [MIR.builtinFun_eq_of_beq hb]
            | _ => cases hbeq
          | _ => cases hbeq
        | _ => cases hbeq
      | _ => simp [directBuiltinFun?] at hdir
    | _ => simp [directBuiltinFun?] at hdir
  | _ => simp [directBuiltinFun?] at hdir

omit sv in
private theorem directBuiltin_fresh {fn : Expr} {b : BuiltinFun} {env : List VarId}
    (hdir : directBuiltinFun? fn = some b) : freshIn env fn = true := by
  cases fn with
  | Builtin _ => simp [freshIn]
  | Force e =>
    cases e with
    | Builtin _ => simp [freshIn]
    | Force e2 =>
      cases e2 with
      | Builtin _ => simp [freshIn]
      | _ => simp [directBuiltinFun?] at hdir
    | _ => simp [directBuiltinFun?] at hdir
  | _ => simp [directBuiltinFun?] at hdir

omit sv in
private theorem directBuiltin_lowerTotalExpr {fn : Expr} {b : BuiltinFun}
    (hdir : directBuiltinFun? fn = some b) (env : List VarId) :
    ∃ tfn, lowerTotalExpr env fn = some tfn := by
  cases fn with
  | Builtin b0 => exact ⟨.Builtin b0, lowerTotalExpr_builtin env b0⟩
  | Force e =>
    cases e with
    | Builtin b0 =>
      exact ⟨.Force (.Builtin b0), by rw [MIR.lowerTotalExpr_force, lowerTotalExpr_builtin]; rfl⟩
    | Force e2 =>
      cases e2 with
      | Builtin b0 =>
        exact ⟨.Force (.Force (.Builtin b0)), by
          rw [MIR.lowerTotalExpr_force, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin]; rfl⟩
      | _ => simp [directBuiltinFun?] at hdir
    | _ => simp [directBuiltinFun?] at hdir
  | _ => simp [directBuiltinFun?] at hdir

private theorem directBuiltin_halts {fn : Expr} {b b' : BuiltinFun} {rem : ExpectedArgs}
    {env : List VarId} {tfn : Term}
    (hdir : directBuiltinFun? fn = some b)
    (hbp : builtinProtocolAfterSuccess fn = some (b', rem))
    (hlow : lowerTotalExpr env fn = some tfn) :
    b' = b ∧ ∀ (π : Stack) (ρ : CekEnv),
      Reaches (.compute π ρ tfn) (.ret π (.VBuiltin b [] rem)) := by
  cases fn with
  | Builtin b0 =>
    simp only [directBuiltinFun?, Option.some.injEq] at hdir; subst hdir
    simp only [builtinProtocolAfterSuccess, Option.some.injEq, Prod.mk.injEq] at hbp
    obtain ⟨rfl, rfl⟩ := hbp
    rw [lowerTotalExpr_builtin] at hlow; cases hlow
    exact ⟨rfl, fun π ρ => ⟨1, rfl⟩⟩
  | Force e =>
    cases e with
    | Builtin b0 =>
      simp only [directBuiltinFun?, Option.some.injEq] at hdir; subst hdir
      obtain ⟨rem', hp, hhead, htail⟩ := protocol_force hbp
      simp only [builtinProtocolAfterSuccess, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [MIR.lowerTotalExpr_force, lowerTotalExpr_builtin] at hlow; cases hlow
      refine ⟨rfl, fun π ρ => ⟨3, ?_⟩⟩
      simp only [steps, step, hhead, htail]
    | Force e2 =>
      cases e2 with
      | Builtin b0 =>
        simp only [directBuiltinFun?, Option.some.injEq] at hdir; subst hdir
        obtain ⟨rem1, hp1, hhead1, htail1⟩ := protocol_force hbp
        obtain ⟨rem0, hp0, hhead0, htail0⟩ := protocol_force hp1
        simp only [builtinProtocolAfterSuccess, Option.some.injEq, Prod.mk.injEq] at hp0
        obtain ⟨rfl, rfl⟩ := hp0
        rw [MIR.lowerTotalExpr_force, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin] at hlow
        cases hlow
        refine ⟨rfl, fun π ρ => ⟨5, ?_⟩⟩
        simp only [steps, step, hhead0, htail0, hhead1, htail1]
      | _ => simp [directBuiltinFun?] at hdir
    | _ => simp [directBuiltinFun?] at hdir
  | _ => simp [directBuiltinFun?] at hdir

omit sv in
private theorem nonPassthroughFinalBuiltin_spec {fn : Expr}
    (h : nonPassthroughFinalBuiltin fn = true) :
    ∃ (b : BuiltinFun),
      directBuiltinFun? fn = some b ∧
      builtinProtocolAfterSuccess fn = some (b, .one .argV) := by
  unfold nonPassthroughFinalBuiltin at h
  cases hdir : directBuiltinFun? fn with
  | none => rw [hdir] at h; cases h
  | some b =>
    rw [hdir] at h
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨_, ⟨b', rem⟩, hbp, hcond⟩ := h
    simp only at hcond
    obtain ⟨⟨hb, hhead⟩, hfin⟩ := hcond
    have hb' : b' = b := MIR.builtinFun_eq_of_beq hb
    subst hb'
    have hrem : rem = .one .argV := by
      cases rem with
      | one k =>
        cases k with
        | argQ => cases hhead
        | argV => rfl
      | more _ _ => simp [ExpectedArgs.isFinal] at hfin
    subst hrem
    exact ⟨b', rfl, hbp⟩

omit sv in
private theorem nonPassthroughBinaryBuiltin_spec {fn : Expr}
    (h : nonPassthroughBinaryBuiltin fn = true) :
    ∃ (b : BuiltinFun),
      directBuiltinFun? fn = some b ∧
      builtinProtocolAfterSuccess fn = some (b, .more .argV (.one .argV)) := by
  unfold nonPassthroughBinaryBuiltin at h
  cases hdir : directBuiltinFun? fn with
  | none => rw [hdir] at h; cases h
  | some b =>
    rw [hdir] at h
    simp only [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨_, ⟨b', rem⟩, hbp, hcond⟩ := h
    simp only at hcond
    obtain ⟨hb, hrem⟩ := hcond
    have hb' : b' = b := MIR.builtinFun_eq_of_beq hb
    subst hb'
    have hrem_eq : rem = .more .argV (.one .argV) := by
      cases rem with
      | one _ => simp at hrem
      | more k rest =>
        cases k with
        | argQ => simp at hrem
        | argV =>
          cases rest with
          | more _ _ => simp at hrem
          | one k2 => cases k2 <;> simp at hrem; rfl
    subst hrem_eq
    exact ⟨b', rfl, hbp⟩

private theorem pureAtom_halts_on_stack {fixed : Expr} {env : List VarId} {tfixed : Term}
    {ρ : CekEnv} (hatom : isPureAtom fixed = true)
    (hlow : lowerTotalExpr env fixed = some tfixed)
    (henv : EnvWellFormed env.length ρ) :
    ∃ vfixed, ∀ π', Reaches (.compute π' ρ tfixed) (.ret π' vfixed) := by
  cases fixed with
  | Lit l =>
    obtain ⟨c, ty⟩ := l
    rw [lowerTotalExpr_lit] at hlow; cases hlow
    exact ⟨.VCon c, fun π' => ⟨1, rfl⟩⟩
  | Var x =>
    obtain ⟨idx, hlook, rfl⟩ := lowerTotalExpr_var_some hlow
    have hbound : idx < env.length := MIR.envLookupT_bound env x idx hlook
    obtain ⟨v, hv, _⟩ := envWellFormed_lookup env.length henv (Nat.succ_pos idx) hbound
    exact ⟨v, fun π' => ⟨1, by simp [steps, step, hv]⟩⟩
  | Builtin _ | Error | Lam _ _ | Fix _ _ | App _ _ | Force _ | Delay _
  | Constr _ _ | Case _ _ | Let _ _ => simp [isPureAtom] at hatom

omit sv in
private theorem pureAtom_fresh {fixed : Expr} {env : List VarId} (hatom : isPureAtom fixed = true) :
    freshIn env fixed = true := by
  cases fixed <;> simp [isPureAtom, freshIn] at hatom ⊢

/-! ## Unwrapping lemmas (freshness and lowering) -/

omit sv in
private theorem unwrapUnaryAppAlts_fresh {fn : Expr} {env : List VarId} :
    ∀ {alts unwrapped : List Expr},
      unwrapUnaryAppAlts fn alts = some unwrapped →
      freshInList env alts = true →
      freshInList env unwrapped = true
  | [], unwrapped, h, _ => by simp [unwrapUnaryAppAlts] at h; subst h; simp [freshInList]
  | a :: rest, unwrapped, h, hfr => by
    simp only [freshInList, Bool.and_eq_true] at hfr
    unfold unwrapUnaryAppAlts at h
    split at h
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [freshInList, Bool.and_eq_true]
      exact ⟨by simp [freshIn], unwrapUnaryAppAlts_fresh hu hfr.2⟩
    · cases a with
      | App fn' arg =>
        dsimp only at h
        split at h
        · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
          have hfa := hfr.1
          simp only [freshIn, Bool.and_eq_true] at hfa
          simp only [freshInList, Bool.and_eq_true]
          exact ⟨hfa.2, unwrapUnaryAppAlts_fresh hu hfr.2⟩
        · cases h
      | _ => cases h

omit sv in
private theorem unwrapUnaryConstrAlts_fresh {tag : Nat} {env : List VarId} :
    ∀ {alts unwrapped : List Expr},
      unwrapUnaryConstrAlts tag alts = some unwrapped →
      freshInList env alts = true →
      freshInList env unwrapped = true
  | [], unwrapped, h, _ => by simp [unwrapUnaryConstrAlts] at h; subst h; simp [freshInList]
  | a :: rest, unwrapped, h, hfr => by
    simp only [freshInList, Bool.and_eq_true] at hfr
    unfold unwrapUnaryConstrAlts at h
    split at h
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [freshInList, Bool.and_eq_true]
      exact ⟨by simp [freshIn], unwrapUnaryConstrAlts_fresh hu hfr.2⟩
    · cases a with
      | Constr tag' fields =>
        cases fields with
        | cons arg nilField =>
          cases nilField with
          | nil =>
            dsimp only at h
            split at h
            · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
              have hfa := hfr.1
              simp only [freshIn, freshInList, Bool.and_eq_true] at hfa
              simp only [freshInList, Bool.and_eq_true]
              exact ⟨hfa.1, unwrapUnaryConstrAlts_fresh hu hfr.2⟩
            · cases h
          | cons _ _ => cases h
        | nil => cases h
      | _ => cases h

omit sv in
private theorem unwrapBinaryLeftAlts_fresh {fn fixed : Expr} {env : List VarId} :
    ∀ {alts unwrapped : List Expr},
      unwrapBinaryLeftAlts fn fixed alts = some unwrapped →
      freshInList env alts = true →
      freshInList env unwrapped = true
  | [], unwrapped, h, _ => by simp [unwrapBinaryLeftAlts] at h; subst h; simp [freshInList]
  | a :: rest, unwrapped, h, hfr => by
    simp only [freshInList, Bool.and_eq_true] at hfr
    unfold unwrapBinaryLeftAlts at h
    split at h
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [freshInList, Bool.and_eq_true]
      exact ⟨by simp [freshIn], unwrapBinaryLeftAlts_fresh hu hfr.2⟩
    · cases a with
      | App f1 arg =>
        cases f1 with
        | App fn' fixed' =>
          dsimp only at h
          split at h
          · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
            have hfa := hfr.1
            simp only [freshIn, Bool.and_eq_true] at hfa
            simp only [freshInList, Bool.and_eq_true]
            exact ⟨hfa.2, unwrapBinaryLeftAlts_fresh hu hfr.2⟩
          · cases h
        | _ => cases h
      | _ => cases h

omit sv in
private theorem unwrapBinaryRightAlts_fresh {fn fixed : Expr} {env : List VarId} :
    ∀ {alts unwrapped : List Expr},
      unwrapBinaryRightAlts fn fixed alts = some unwrapped →
      freshInList env alts = true →
      freshInList env unwrapped = true
  | [], unwrapped, h, _ => by simp [unwrapBinaryRightAlts] at h; subst h; simp [freshInList]
  | a :: rest, unwrapped, h, hfr => by
    simp only [freshInList, Bool.and_eq_true] at hfr
    unfold unwrapBinaryRightAlts at h
    split at h
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [freshInList, Bool.and_eq_true]
      exact ⟨by simp [freshIn], unwrapBinaryRightAlts_fresh hu hfr.2⟩
    · cases a with
      | App f1 fixed' =>
        cases f1 with
        | App fn' arg =>
          dsimp only at h
          split at h
          · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
            have hfa := hfr.1
            simp only [freshIn, Bool.and_eq_true] at hfa
            simp only [freshInList, Bool.and_eq_true]
            exact ⟨hfa.1.2, unwrapBinaryRightAlts_fresh hu hfr.2⟩
          · cases h
        | _ => cases h
      | _ => cases h

private theorem unwrapBinaryLeftAlts_lower_fixed {fn fixed : Expr} {env : List VarId} :
    ∀ {alts unwrapped : List Expr} {talts : List Term},
      alts.any (· != .Error) = true →
      unwrapBinaryLeftAlts fn fixed alts = some unwrapped →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ tfixed, lowerTotalExpr env fixed = some tfixed
  | [], _, _, hany, _, _ => by simp at hany
  | a :: rest, unwrapped, talts, hany, hu, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        unfold unwrapBinaryLeftAlts at hu
        split at hu
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          simp only [List.any_cons] at hany
          obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
          exact unwrapBinaryLeftAlts_lower_fixed hany hu' hrest
        · cases a with
          | App f1 arg =>
            cases f1 with
            | App fn' fixed' =>
              dsimp only at hu
              split at hu
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨tf1, _, htf1, _, _⟩ := lowerTotalExpr_app_some ha
                obtain ⟨_, tfixed', _, htfixed', _⟩ := lowerTotalExpr_app_some htf1
                rw [MIR.alphaEq_lowerTotalExpr_eq hcond.2 env] at htfixed'
                exact ⟨tfixed', htfixed'⟩
              · cases hu
            | _ => cases hu
          | _ => cases hu

private theorem unwrapBinaryRightAlts_lower_fixed {fn fixed : Expr} {env : List VarId} :
    ∀ {alts unwrapped : List Expr} {talts : List Term},
      alts.any (· != .Error) = true →
      unwrapBinaryRightAlts fn fixed alts = some unwrapped →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ tfixed, lowerTotalExpr env fixed = some tfixed
  | [], _, _, hany, _, _ => by simp at hany
  | a :: rest, unwrapped, talts, hany, hu, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        unfold unwrapBinaryRightAlts at hu
        split at hu
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          simp only [List.any_cons] at hany
          obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
          exact unwrapBinaryRightAlts_lower_fixed hany hu' hrest
        · cases a with
          | App f1 fixed' =>
            cases f1 with
            | App fn' arg =>
              dsimp only at hu
              split at hu
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨_, tfixed', _, htfixed', _⟩ := lowerTotalExpr_app_some ha
                rw [MIR.alphaEq_lowerTotalExpr_eq hcond.2 env] at htfixed'
                exact ⟨tfixed', htfixed'⟩
              · cases hu
            | _ => cases hu
          | _ => cases hu

omit sv in
private theorem unwrapUnaryAppAlts_lower {fn : Expr} {b : BuiltinFun}
    (hdir : directBuiltinFun? fn = some b) {env : List VarId} {tfn : Term}
    (htfn : lowerTotalExpr env fn = some tfn) :
    ∀ {alts unwrapped : List Expr} {talts : List Term},
      unwrapUnaryAppAlts fn alts = some unwrapped →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env unwrapped = some talts' ∧
        ListRel (fun ta ta' => (ta = .Error ∧ ta' = .Error) ∨ ta = .Apply tfn ta') talts talts'
  | [], unwrapped, talts, hu, hlow => by
    simp [unwrapUnaryAppAlts] at hu; subst hu
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | a :: rest, unwrapped, talts, hu, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        unfold unwrapUnaryAppAlts at hu
        split at hu
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          rw [lowerTotalExpr_error] at ha; cases ha
          obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
          obtain ⟨trest', htrest', hrel⟩ := unwrapUnaryAppAlts_lower hdir htfn hu' hrest
          refine ⟨.Error :: trest', by rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_error, htrest']; rfl, ?_⟩
          exact ⟨.inl ⟨rfl, rfl⟩, hrel⟩
        · cases a with
          | App fn' arg =>
            dsimp only at hu
            split at hu
            · rename_i hbeq
              obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
              obtain rfl := expr_beq_directBuiltin hdir hbeq
              obtain ⟨tf', targ, htf', htarg, rfl⟩ := lowerTotalExpr_app_some ha
              rw [htfn] at htf'; cases htf'
              obtain ⟨trest', htrest', hrel⟩ := unwrapUnaryAppAlts_lower hdir htfn hu' hrest
              refine ⟨targ :: trest', by rw [MIR.lowerTotalExprList_cons, htarg, htrest']; rfl, ?_⟩
              exact ⟨.inr rfl, hrel⟩
            · cases hu
          | _ => cases hu

omit sv in
private theorem unwrapUnaryConstrAlts_lower {tag : Nat} {env : List VarId} :
    ∀ {alts unwrapped : List Expr} {talts : List Term},
      unwrapUnaryConstrAlts tag alts = some unwrapped →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env unwrapped = some talts' ∧
        ListRel (fun ta ta' => (ta = .Error ∧ ta' = .Error) ∨ ta = .Constr tag [ta']) talts talts'
  | [], unwrapped, talts, hu, hlow => by
    simp [unwrapUnaryConstrAlts] at hu; subst hu
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | a :: rest, unwrapped, talts, hu, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        unfold unwrapUnaryConstrAlts at hu
        split at hu
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          rw [lowerTotalExpr_error] at ha; cases ha
          obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
          obtain ⟨trest', htrest', hrel⟩ := unwrapUnaryConstrAlts_lower hu' hrest
          refine ⟨.Error :: trest', by rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_error, htrest']; rfl, ?_⟩
          exact ⟨.inl ⟨rfl, rfl⟩, hrel⟩
        · cases a with
          | Constr tag' fields =>
            cases fields with
            | cons arg nilField =>
              cases nilField with
              | nil =>
                dsimp only at hu
                split at hu
                · rename_i hbeq
                  have htag : tag' = tag := by simpa using hbeq
                  subst htag
                  obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
                  obtain ⟨targ, htarg, rfl⟩ := lowerTotalExpr_constr_single ha
                  obtain ⟨trest', htrest', hrel⟩ := unwrapUnaryConstrAlts_lower hu' hrest
                  refine ⟨targ :: trest', by rw [MIR.lowerTotalExprList_cons, htarg, htrest']; rfl, ?_⟩
                  exact ⟨.inr rfl, hrel⟩
                · cases hu
              | cons _ _ => cases hu
            | nil => cases hu
          | _ => cases hu

private theorem unwrapBinaryLeftAlts_lower {fn fixed : Expr} {b : BuiltinFun}
    (hdir : directBuiltinFun? fn = some b) {env : List VarId} {tfn tfixed : Term}
    (htfn : lowerTotalExpr env fn = some tfn)
    (htfixed : lowerTotalExpr env fixed = some tfixed) :
    ∀ {alts unwrapped : List Expr} {talts : List Term},
      unwrapBinaryLeftAlts fn fixed alts = some unwrapped →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env unwrapped = some talts' ∧
        ListRel (fun ta ta' => (ta = .Error ∧ ta' = .Error) ∨ ta = .Apply (.Apply tfn tfixed) ta')
          talts talts'
  | [], unwrapped, talts, hu, hlow => by
    simp [unwrapBinaryLeftAlts] at hu; subst hu
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | a :: rest, unwrapped, talts, hu, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        unfold unwrapBinaryLeftAlts at hu
        split at hu
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          rw [lowerTotalExpr_error] at ha; cases ha
          obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
          obtain ⟨trest', htrest', hrel⟩ := unwrapBinaryLeftAlts_lower hdir htfn htfixed hu' hrest
          refine ⟨.Error :: trest', by rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_error, htrest']; rfl, ?_⟩
          exact ⟨.inl ⟨rfl, rfl⟩, hrel⟩
        · cases a with
          | App f1 arg =>
            cases f1 with
            | App fn' fixed' =>
              dsimp only at hu
              split at hu
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨hbeq, halpha⟩ := hcond
                obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
                obtain rfl := expr_beq_directBuiltin hdir hbeq
                obtain ⟨tf1, targ, htf1, htarg, rfl⟩ := lowerTotalExpr_app_some ha
                obtain ⟨tfn', tfixed', htfn', htfixed', rfl⟩ := lowerTotalExpr_app_some htf1
                rw [htfn] at htfn'; cases htfn'
                rw [MIR.alphaEq_lowerTotalExpr_eq halpha env, htfixed] at htfixed'; cases htfixed'
                obtain ⟨trest', htrest', hrel⟩ := unwrapBinaryLeftAlts_lower hdir htfn htfixed hu' hrest
                refine ⟨targ :: trest', by rw [MIR.lowerTotalExprList_cons, htarg, htrest']; rfl, ?_⟩
                exact ⟨.inr rfl, hrel⟩
              · cases hu
            | _ => cases hu
          | _ => cases hu

private theorem unwrapBinaryRightAlts_lower {fn fixed : Expr} {b : BuiltinFun}
    (hdir : directBuiltinFun? fn = some b) {env : List VarId} {tfn tfixed : Term}
    (htfn : lowerTotalExpr env fn = some tfn)
    (htfixed : lowerTotalExpr env fixed = some tfixed) :
    ∀ {alts unwrapped : List Expr} {talts : List Term},
      unwrapBinaryRightAlts fn fixed alts = some unwrapped →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts', MIR.lowerTotalExprList env unwrapped = some talts' ∧
        ListRel (fun ta ta' => (ta = .Error ∧ ta' = .Error) ∨ ta = .Apply (.Apply tfn ta') tfixed)
          talts talts'
  | [], unwrapped, talts, hu, hlow => by
    simp [unwrapBinaryRightAlts] at hu; subst hu
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | a :: rest, unwrapped, talts, hu, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        unfold unwrapBinaryRightAlts at hu
        split at hu
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          rw [lowerTotalExpr_error] at ha; cases ha
          obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
          obtain ⟨trest', htrest', hrel⟩ := unwrapBinaryRightAlts_lower hdir htfn htfixed hu' hrest
          refine ⟨.Error :: trest', by rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_error, htrest']; rfl, ?_⟩
          exact ⟨.inl ⟨rfl, rfl⟩, hrel⟩
        · cases a with
          | App f1 fixed' =>
            cases f1 with
            | App fn' arg =>
              dsimp only at hu
              split at hu
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨hbeq, halpha⟩ := hcond
                obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.mp hu
                obtain rfl := expr_beq_directBuiltin hdir hbeq
                obtain ⟨tf1, tfixed', htf1, htfixed', rfl⟩ := lowerTotalExpr_app_some ha
                obtain ⟨tfn', targ, htfn', htarg, rfl⟩ := lowerTotalExpr_app_some htf1
                rw [htfn] at htfn'; cases htfn'
                rw [MIR.alphaEq_lowerTotalExpr_eq halpha env, htfixed] at htfixed'; cases htfixed'
                obtain ⟨trest', htrest', hrel⟩ := unwrapBinaryRightAlts_lower hdir htfn htfixed hu' hrest
                refine ⟨targ :: trest', by rw [MIR.lowerTotalExprList_cons, htarg, htrest']; rfl, ?_⟩
                exact ⟨.inr rfl, hrel⟩
              · cases hu
            | _ => cases hu
          | _ => cases hu

/-! ## Generic zero-field scrutinee dispatch -/

private theorem case_zeroField_factor_dispatch {talts talts' : List Term}
    {outerFrames : Stack} {ρ : CekEnv} {π : Stack} {c : Const} {tag numCtors : Nat}
    {R : Term → Term → Prop}
    (hrel : ListRel R talts talts')
    (hc : constToTagAndFields c = some (tag, numCtors, []))
    (hlenOk : numCtors = 0 ∨ talts.length ≤ numCtors)
    (hbranch : ∀ ta ta', R ta ta' →
      ObsRefines (.compute π ρ ta) (.compute (outerFrames ++ π) ρ ta')) :
    ObsRefines (.ret (.caseScrutinee talts ρ :: π) (.VCon c))
      (.ret (.caseScrutinee talts' ρ :: (outerFrames ++ π)) (.VCon c)) := by
  have hlen : talts.length = talts'.length := listRel_length hrel
  have hguard1 : (numCtors > 0 && talts.length > numCtors) = false := by
    rcases hlenOk with rfl | hle
    · simp
    · cases numCtors with
      | zero => simp
      | succ k => simp [Nat.not_lt.mpr hle]
  have hguard2 : (numCtors > 0 && talts'.length > numCtors) = false := by
    rw [← hlen]; exact hguard1
  apply obsRefines_of_step
  simp only [step, hc, hguard1, hguard2, Bool.false_eq_true, ↓reduceIte]
  rcases listRel_getElem? hrel tag with ⟨h1, h2⟩ | ⟨ta, ta', h1, h2, hta⟩
  · rw [h1, h2]; exact obsRefines_refl _
  · rw [h1, h2]
    simp only [List.map_nil, List.nil_append]
    exact hbranch ta ta' hta

private theorem case_zeroField_scrut_dispatch
    {Γ : List (VarId × Expr)} {scrut : Expr} {alts : List Expr}
    {env : List VarId} {ρ : CekEnv} {π : Stack}
    {ts : Term} {talts talts' : List Term} {outerFrames : Stack}
    {R : Term → Term → Prop}
    (hscrut : zeroFieldCaseScrut 64 Γ scrut alts = true)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (hfs : freshIn env scrut = true)
    (hts : lowerTotalExpr env scrut = some ts)
    (htlen : talts.length = alts.length)
    (hrel : ListRel R talts talts')
    (hbranch : ∀ ta ta', R ta ta' →
      ObsRefines (.compute π ρ ta) (.compute (outerFrames ++ π) ρ ta'))
    {w : CekValue} (hw : Halts ρ ts w) :
    ObsRefines (.ret (.caseScrutinee talts ρ :: π) w)
      (.ret (.caseScrutinee talts' ρ :: (outerFrames ++ π)) w) := by
  simp only [zeroFieldCaseScrut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hscrut
  rcases hscrut with (⟨hunit, hle1⟩ | ⟨hbool, hle2⟩) | hint
  · have hwu : UnitValue w := knownUnit_sound PF_produces 64 Γ scrut hunit hF hd hts hw
    rw [UnitValue] at hwu; subst hwu
    exact case_zeroField_factor_dispatch hrel rfl (.inr (by omega)) hbranch
  · obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ scrut hbool hF hd hfs hts hw
    cases b
    · exact case_zeroField_factor_dispatch hrel rfl (.inr (by omega)) hbranch
    · exact case_zeroField_factor_dispatch hrel rfl (.inr (by omega)) hbranch
  · obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ scrut hint hF hd hts hw
    by_cases hneg : n ≥ 0
    · exact case_zeroField_factor_dispatch (tag := n.toNat) (numCtors := 0) hrel
        (by simp [constToTagAndFields, hneg]) (.inl rfl) hbranch
    · apply obsRefines_of_step
      simp only [step, constToTagAndFields, hneg, ↓reduceIte]
      exact obsRefines_refl _

/-! ## Classification and soundness of `caseWrapperStep` -/

omit sv in
private theorem caseWrapperStep_cases {alts : List Expr} {w : WrapperKind} {unwrapped : List Expr}
    (h : caseWrapperStep alts = some (w, unwrapped)) :
    (∃ fn b, w = .unaryApp fn ∧
      directBuiltinFun? fn = some b ∧
      builtinProtocolAfterSuccess fn = some (b, .one .argV) ∧
      unwrapUnaryAppAlts fn alts = some unwrapped) ∨
    (∃ tag, w = .unaryConstr tag ∧
      unwrapUnaryConstrAlts tag alts = some unwrapped) ∨
    (∃ fn fixed b, w = .binaryLeft fn fixed ∧
      directBuiltinFun? fn = some b ∧
      builtinProtocolAfterSuccess fn = some (b, .more .argV (.one .argV)) ∧
      isPureAtom fixed = true ∧
      unwrapBinaryLeftAlts fn fixed alts = some unwrapped) ∨
    (∃ fn fixed b, w = .binaryRight fn fixed ∧
      directBuiltinFun? fn = some b ∧
      builtinProtocolAfterSuccess fn = some (b, .more .argV (.one .argV)) ∧
      isPureAtom fixed = true ∧
      unwrapBinaryRightAlts fn fixed alts = some unwrapped) := by
  unfold caseWrapperStep at h
  split at h
  · rename_i fn _ _
    split at h
    · rename_i hfin
      obtain ⟨b, hdir, hbp⟩ := nonPassthroughFinalBuiltin_spec hfin
      cases hu : unwrapUnaryAppAlts fn alts with
      | none => rw [hu] at h; cases h
      | some u =>
        rw [hu] at h; dsimp only at h
        split at h
        · cases h; exact .inl ⟨fn, b, rfl, hdir, hbp, hu⟩
        · cases h
    · split at h
      · rename_i fn2 fixed arg _
        split at h
        · rename_i hbin
          obtain ⟨b, hdir, hbp⟩ := nonPassthroughBinaryBuiltin_spec hbin
          dsimp only at h
          split at h
          · rename_i res hleft
            cases h
            split at hleft
            · rename_i hatom
              cases hu : unwrapBinaryLeftAlts fn2 fixed alts with
              | none => rw [hu] at hleft; cases hleft
              | some u =>
                rw [hu] at hleft; dsimp only at hleft
                split at hleft
                · cases hleft; exact .inr (.inr (.inl ⟨fn2, fixed, b, rfl, hdir, hbp, hatom, hu⟩))
                · cases hleft
            · cases hleft
          · split at h
            · rename_i hatom
              cases hu : unwrapBinaryRightAlts fn2 arg alts with
              | none => rw [hu] at h; cases h
              | some u =>
                rw [hu] at h; dsimp only at h
                split at h
                · cases h; exact .inr (.inr (.inr ⟨fn2, arg, b, rfl, hdir, hbp, hatom, hu⟩))
                · cases h
            · cases h
        · cases h
      · cases h
  · rename_i tag _ _
    cases hu : unwrapUnaryConstrAlts tag alts with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h; dsimp only at h
      split at h
      · cases h; exact .inr (.inl ⟨tag, rfl, hu⟩)
      · cases h
  · cases h

omit sv in
private theorem applyWrapper_fresh {w : WrapperKind} {scrut : Expr} {alts' : List Expr}
    {env : List VarId}
    (hw : (∃ fn b, w = .unaryApp fn ∧ directBuiltinFun? fn = some b) ∨
          (∃ tag, w = .unaryConstr tag) ∨
          (∃ fn fixed b, (w = .binaryLeft fn fixed ∨ w = .binaryRight fn fixed) ∧
            directBuiltinFun? fn = some b ∧ isPureAtom fixed = true))
    (hfs : freshIn env scrut = true) (hfa : freshInList env alts' = true) :
    freshIn env (applyWrapper w (.Case scrut alts')) = true := by
  rcases hw with ⟨fn, b, rfl, hdir⟩ | ⟨tag, rfl⟩ | ⟨fn, fixed, b, hw_eq, hdir, hatom⟩
  · simp only [applyWrapper, freshIn, Bool.and_eq_true]
    exact ⟨directBuiltin_fresh hdir, hfs, hfa⟩
  · simp only [applyWrapper, freshIn, freshInList, Bool.and_eq_true]
    exact ⟨⟨hfs, hfa⟩, trivial⟩
  · rcases hw_eq with rfl | rfl <;>
    · simp only [applyWrapper, freshIn, Bool.and_eq_true]
      simp [directBuiltin_fresh hdir, pureAtom_fresh hatom, hfs, hfa]

omit sv in
private theorem caseWrapperStep_fresh_props {w : WrapperKind} {alts unwrapped : List Expr}
    {env : List VarId}
    (hstep : caseWrapperStep alts = some (w, unwrapped))
    (hfalts : freshInList env alts = true) :
    freshInList env unwrapped = true ∧
      ((∃ fn b, w = .unaryApp fn ∧ directBuiltinFun? fn = some b) ∨
       (∃ tag, w = .unaryConstr tag) ∨
       (∃ fn fixed b, (w = .binaryLeft fn fixed ∨ w = .binaryRight fn fixed) ∧
         directBuiltinFun? fn = some b ∧ isPureAtom fixed = true)) := by
  rcases caseWrapperStep_cases hstep with
    ⟨fn, b, rfl, hdir, _, hu⟩ | ⟨tag, rfl, hu⟩ | ⟨fn, fixed, b, rfl, hdir, _, hatom, hu⟩ |
    ⟨fn, fixed, b, rfl, hdir, _, hatom, hu⟩
  · exact ⟨unwrapUnaryAppAlts_fresh hu hfalts, .inl ⟨fn, b, rfl, hdir⟩⟩
  · exact ⟨unwrapUnaryConstrAlts_fresh hu hfalts, .inr (.inl ⟨tag, rfl⟩)⟩
  · exact ⟨unwrapBinaryLeftAlts_fresh hu hfalts, .inr (.inr ⟨fn, fixed, b, .inl rfl, hdir, hatom⟩)⟩
  · exact ⟨unwrapBinaryRightAlts_fresh hu hfalts, .inr (.inr ⟨fn, fixed, b, .inr rfl, hdir, hatom⟩)⟩

private theorem caseWrapperStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {scrut : Expr} {alts unwrapped : List Expr} {w : WrapperKind}
    (hany : alts.any (· != .Error) = true)
    (hscrut : zeroFieldCaseScrut 64 Γ scrut alts = true)
    (hstep : caseWrapperStep alts = some (w, unwrapped)) :
    FactRel G PF Γ (.Case scrut alts) (applyWrapper w (.Case scrut unwrapped)) := by
  rcases caseWrapperStep_cases hstep with
    ⟨fn, b, rfl, hdir, hbp, hu⟩ | ⟨tag, rfl, hu⟩ | ⟨fn, fixed, b, rfl, hdir, hbp, hatom, hu⟩ |
    ⟨fn, fixed, b, rfl, hdir, hbp, hatom, hu⟩
  · -- Rule 1: unary final builtin wrapper
    intro env t hG hd hfresh hk hsc hlow
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨hfs, _⟩ := hfresh
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    obtain ⟨tfn, htfn⟩ := directBuiltin_lowerTotalExpr hdir env
    obtain ⟨_, hfn_halts⟩ := directBuiltin_halts hdir hbp htfn
    obtain ⟨talts', htalts', hrel⟩ := unwrapUnaryAppAlts_lower hdir htfn hu htalts
    refine ⟨.Apply tfn (.Case ts talts'), by
      dsimp only [applyWrapper]
      rw [MIR.lowerTotalExpr_app, htfn, MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hR : Reaches (.compute π ρ (.Apply tfn (.Case ts talts')))
        (.compute (.caseScrutinee talts' ρ :: ([.funV (.VBuiltin b [] (.one .argV))] ++ π)) ρ ts) := by
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (hfn_halts _ ρ) ?_
      exact reaches_of_steps 2 rfl
    refine obsRefines_of_reaches (reaches_of_steps 1 rfl) hR ?_
    refine obsRefines_of_continuation ?_
    intro w hw
    refine case_zeroField_scrut_dispatch hscrut hF hd hfs hts
      (lowerTotalExprList_length htalts) hrel ?_ hw
    intro ta ta' hta
    rcases hta with ⟨rfl, rfl⟩ | rfl
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · have hL : Reaches (.compute π ρ (.Apply tfn ta'))
          (.compute ([.funV (.VBuiltin b [] (.one .argV))] ++ π) ρ ta') := by
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (hfn_halts _ ρ) ?_
        exact reaches_of_steps 1 rfl
      exact obsRefines_of_reaches hL (reaches_refl _) (obsRefines_refl _)
  · -- Rule 2: unary `.Constr tag [arg]` wrapper
    intro env t hG hd hfresh hk hsc hlow
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨hfs, _⟩ := hfresh
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    obtain ⟨talts', htalts', hrel⟩ := unwrapUnaryConstrAlts_lower hu htalts
    refine ⟨.Constr tag [.Case ts talts'], by
      dsimp only [applyWrapper]
      rw [lowerTotalExpr_constr_single_eq (by rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl)], ?_⟩
    intro ρ π henv hlen hπ hF
    refine obsRefines_of_reaches (reaches_of_steps 1 rfl) (reaches_of_steps 2 rfl) ?_
    refine obsRefines_of_continuation ?_
    intro w hw
    refine case_zeroField_scrut_dispatch (outerFrames := [.constrField tag [] [] ρ])
      hscrut hF hd hfs hts (lowerTotalExprList_length htalts) hrel ?_ hw
    intro ta ta' hta
    rcases hta with ⟨rfl, rfl⟩ | rfl
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · exact obsRefines_of_reaches (reaches_of_steps 1 rfl) (reaches_refl _) (obsRefines_refl _)
  · -- Rule 3a: binary builtin wrapper with pure atom `fixed` in left slot
    intro env t hG hd hfresh hk hsc hlow
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨hfs, _⟩ := hfresh
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    obtain ⟨tfn, htfn⟩ := directBuiltin_lowerTotalExpr hdir env
    obtain ⟨_, hfn_halts⟩ := directBuiltin_halts hdir hbp htfn
    obtain ⟨tfixed, htfixed⟩ := unwrapBinaryLeftAlts_lower_fixed hany hu htalts
    obtain ⟨talts', htalts', hrel⟩ := unwrapBinaryLeftAlts_lower hdir htfn htfixed hu htalts
    refine ⟨.Apply (.Apply tfn tfixed) (.Case ts talts'), by
      dsimp only [applyWrapper]
      rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, htfn, htfixed,
        MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    obtain ⟨vfixed, hfixed_halts⟩ := pureAtom_halts_on_stack hatom htfixed henv
    have hR : Reaches (.compute π ρ (.Apply (.Apply tfn tfixed) (.Case ts talts')))
        (.compute (.caseScrutinee talts' ρ :: ([.funV (.VBuiltin b [vfixed] (.one .argV))] ++ π)) ρ ts) := by
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (hfn_halts _ ρ) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (hfixed_halts _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact reaches_of_steps 1 rfl
    refine obsRefines_of_reaches (reaches_of_steps 1 rfl) hR ?_
    refine obsRefines_of_continuation ?_
    intro w hw
    refine case_zeroField_scrut_dispatch hscrut hF hd hfs hts
      (lowerTotalExprList_length htalts) hrel ?_ hw
    intro ta ta' hta
    rcases hta with ⟨rfl, rfl⟩ | rfl
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · have hL : Reaches (.compute π ρ (.Apply (.Apply tfn tfixed) ta'))
          (.compute ([.funV (.VBuiltin b [vfixed] (.one .argV))] ++ π) ρ ta') := by
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (hfn_halts _ ρ) ?_
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (hfixed_halts _) ?_
        exact ret_builtin_partial_arg rfl rfl
      exact obsRefines_of_reaches hL (reaches_refl _) (obsRefines_refl _)
  · -- Rule 3b: binary builtin wrapper with pure atom `fixed` in right slot
    intro env t hG hd hfresh hk hsc hlow
    simp only [freshIn, Bool.and_eq_true] at hfresh
    obtain ⟨hfs, _⟩ := hfresh
    obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
    obtain ⟨tfn, htfn⟩ := directBuiltin_lowerTotalExpr hdir env
    obtain ⟨_, hfn_halts⟩ := directBuiltin_halts hdir hbp htfn
    obtain ⟨tfixed, htfixed⟩ := unwrapBinaryRightAlts_lower_fixed hany hu htalts
    obtain ⟨talts', htalts', hrel⟩ := unwrapBinaryRightAlts_lower hdir htfn htfixed hu htalts
    refine ⟨.Apply (.Apply tfn (.Case ts talts')) tfixed, by
      dsimp only [applyWrapper]
      rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, htfn,
        MIR.lowerTotalExpr_case_of_list, hts, htalts', htfixed]; rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hR : Reaches (.compute π ρ (.Apply (.Apply tfn (.Case ts talts')) tfixed))
        (.compute (.caseScrutinee talts' ρ ::
          ([.funV (.VBuiltin b [] (.more .argV (.one .argV))), .arg tfixed ρ] ++ π)) ρ ts) := by
      refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (hfn_halts _ ρ) ?_
      exact reaches_of_steps 2 rfl
    refine obsRefines_of_reaches (reaches_of_steps 1 rfl) hR ?_
    refine obsRefines_of_continuation ?_
    intro w hw
    refine case_zeroField_scrut_dispatch hscrut hF hd hfs hts
      (lowerTotalExprList_length htalts) hrel ?_ hw
    intro ta ta' hta
    rcases hta with ⟨rfl, rfl⟩ | rfl
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · have hL : Reaches (.compute π ρ (.Apply (.Apply tfn ta') tfixed))
          (.compute ([.funV (.VBuiltin b [] (.more .argV (.one .argV))), .arg tfixed ρ] ++ π) ρ ta') := by
        refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (hfn_halts _ ρ) ?_
        exact reaches_of_steps 1 rfl
      exact obsRefines_of_reaches hL (reaches_refl _) (obsRefines_refl _)

/-! ## Iterative rewrite `factorCaseLoop` / `caseWrapperRewrite` soundness & freshness -/

private theorem applyWrapper_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {w : WrapperKind} {e e' : Expr} (h : FactRel G PF Γ e e') :
    FactRel G PF Γ (applyWrapper w e) (applyWrapper w e') := by
  cases w with
  | unaryApp fn => exact (FactRel.refl G PF Γ fn).app h
  | unaryConstr tag => exact FactRel.constr ⟨h, trivial⟩
  | binaryLeft fn fixed => exact ((FactRel.refl G PF Γ fn).app (FactRel.refl G PF Γ fixed)).app h
  | binaryRight fn fixed => exact ((FactRel.refl G PF Γ fn).app h).app (FactRel.refl G PF Γ fixed)

omit sv in
theorem factorCaseLoop_fresh (Γ : List (VarId × Expr)) (scrut : Expr) :
    ∀ (fuel : Nat) (alts : List Expr) {env : List VarId},
      freshIn env scrut = true → freshInList env alts = true →
      freshIn env (factorCaseLoop Γ scrut fuel alts) = true
  | 0, alts, env, hfs, hfa => by
    simp only [factorCaseLoop, freshIn, Bool.and_eq_true]
    exact ⟨hfs, hfa⟩
  | fuel + 1, alts, env, hfs, hfa => by
    unfold factorCaseLoop
    split
    · split
      · rename_i w unwrapped hstep
        have ⟨hfu, hw⟩ := caseWrapperStep_fresh_props hstep hfa
        have ih := factorCaseLoop_fresh Γ scrut fuel unwrapped hfs hfu
        rcases hw with ⟨fn, b, rfl, hdir⟩ | ⟨tag, rfl⟩ | ⟨fn, fixed, b, hw_eq, hdir, hatom⟩
        · simp only [applyWrapper, freshIn, Bool.and_eq_true]
          exact ⟨directBuiltin_fresh hdir, ih⟩
        · simp only [applyWrapper, freshIn, freshInList, Bool.and_eq_true]
          exact ⟨ih, trivial⟩
        · rcases hw_eq with rfl | rfl <;>
          · simp only [applyWrapper, freshIn, Bool.and_eq_true]
            simp [directBuiltin_fresh hdir, pureAtom_fresh hatom, ih]
      · simp only [freshIn, Bool.and_eq_true]; exact ⟨hfs, hfa⟩
    · simp only [freshIn, Bool.and_eq_true]; exact ⟨hfs, hfa⟩

omit sv in
theorem caseWrapperRewrite_fresh (Γ : List (VarId × Expr)) {e : Expr} {env : List VarId}
    (he : freshIn env e = true) :
    freshIn env (caseWrapperRewrite Γ e) = true := by
  cases e with
  | Case scrut alts =>
    simp only [freshIn, Bool.and_eq_true] at he
    exact factorCaseLoop_fresh Γ scrut (exprSizeList alts) alts he.1 he.2
  | _ => exact he

theorem factorCaseLoop_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (scrut : Expr) :
    ∀ (fuel : Nat) (alts : List Expr),
      FactRel G PF Γ (.Case scrut alts) (factorCaseLoop Γ scrut fuel alts)
  | 0, alts => FactRel.refl G PF Γ (.Case scrut alts)
  | fuel + 1, alts => by
    unfold factorCaseLoop
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨_, hany⟩, hscrut⟩ := hcond
      split
      · rename_i w unwrapped hstep
        have h1 := caseWrapperStep_factRel (G := G) hany hscrut hstep
        have ih := factorCaseLoop_factRel (G := G) Γ scrut fuel unwrapped
        have h2 : FactRel G PF Γ (applyWrapper w (.Case scrut unwrapped))
            (applyWrapper w (factorCaseLoop Γ scrut fuel unwrapped)) :=
          applyWrapper_factRel ih
        refine h1.trans h2 ?_
        intro env _ hfr
        simp only [freshIn, Bool.and_eq_true] at hfr
        have ⟨hfu, hw⟩ := caseWrapperStep_fresh_props hstep hfr.2
        exact applyWrapper_fresh hw hfr.1 hfu
      · exact FactRel.refl G PF Γ (.Case scrut alts)
    · exact FactRel.refl G PF Γ (.Case scrut alts)

theorem caseWrapperRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (caseWrapperRewrite Γ e) := by
  cases e with
  | Case scrut alts => exact factorCaseLoop_factRel Γ scrut (exprSizeList alts) alts
  | _ => exact FactRel.refl G PF Γ _

/-! ## Walk freshness and `FactRel` soundness -/

omit sv in
private theorem caseWrapperFactorBinds_fresh_aux (body : Expr)
    (hb : ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
      freshIn env' body = true → freshIn env' (caseWrapperFactorWalk Γ' body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
        freshIn env' b.2.1 = true → freshIn env' (caseWrapperFactorWalk Γ' b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (caseWrapperFactorBinds Γ bindings).1
          (caseWrapperFactorWalk (caseWrapperFactorBinds Γ bindings).2 body)) = true
  | [], _, Γ, env, h => by
    rw [caseWrapperFactorBinds.eq_1]
    rw [freshIn_let_nil] at h ⊢
    exact hb Γ env h
  | (binder, rhs, erased) :: rest, hr, Γ, env, h => by
    rw [caseWrapperFactorBinds.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hfr, hxb⟩, hrest⟩ := h
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxb⟩,
      caseWrapperFactorBinds_fresh_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, caseWrapperFactorWalk Γ rhs) :: envCleared binder Γ) (binder :: env) hrest⟩

omit sv in
theorem caseWrapperFactorWalk_fresh :
    ∀ (expr : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env expr = true → freshIn env (caseWrapperFactorWalk Γ expr) = true
  | .Var _, _, _, h => by rw [caseWrapperFactorWalk.eq_1]; exact h
  | .Lit _, _, _, h => by rw [caseWrapperFactorWalk.eq_2]; exact h
  | .Builtin _, _, _, h => by rw [caseWrapperFactorWalk.eq_3]; exact h
  | .Error, _, _, h => by rw [caseWrapperFactorWalk.eq_4]; exact h
  | .Lam binder body, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_5]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, caseWrapperFactorWalk_fresh body (envCleared binder Γ) (binder :: env) h.2⟩
  | .Fix binder body, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_6]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, caseWrapperFactorWalk_fresh body (envCleared binder Γ) (binder :: env) h.2⟩
  | .App f a, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_7]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨caseWrapperFactorWalk_fresh f Γ env h.1, caseWrapperFactorWalk_fresh a Γ env h.2⟩
  | .Force body, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_8]
    simp only [freshIn] at h ⊢
    exact caseWrapperFactorWalk_fresh body Γ env h
  | .Delay body, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_9]
    simp only [freshIn] at h ⊢
    exact caseWrapperFactorWalk_fresh body Γ env h
  | .Constr tag fields, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_10]
    simp only [freshIn] at h ⊢
    rw [freshInList_iff] at h ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact caseWrapperFactorWalk_fresh c Γ env (h c hc)
  | .Let bindings body, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_11]
    exact caseWrapperFactorBinds_fresh_aux body
      (fun Γ' env' hf' => caseWrapperFactorWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => caseWrapperFactorWalk_fresh b.2.1 Γ' env' hf')
      Γ env h
  | .Case scrutinee alternatives, Γ, env, h => by
    rw [caseWrapperFactorWalk.eq_12]
    apply caseWrapperRewrite_fresh Γ
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    refine ⟨caseWrapperFactorWalk_fresh scrutinee Γ env h.1, ?_⟩
    rw [freshInList_iff] at h ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact caseWrapperFactorWalk_fresh a Γ env (h.2 a ha)
termination_by expr => exprSize expr
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

private theorem caseWrapperFactorBinds_factRel_aux (body : Expr)
    (hb : ∀ Γ' : List (VarId × Expr), FactRel (fun _ => True) PF Γ' body (caseWrapperFactorWalk Γ' body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ' : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ' b.2.1 (caseWrapperFactorWalk Γ' b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (caseWrapperFactorBinds Γ bindings).1
            (caseWrapperFactorWalk (caseWrapperFactorBinds Γ bindings).2 body))
  | [], _, Γ => by
    rw [caseWrapperFactorBinds.eq_1]
    exact ((hb Γ).congr_left
      (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (binder, rhs, erased) :: rest, hr, Γ => by
    rw [caseWrapperFactorBinds.eq_2]
    simp only []
    have ih := factRel_cons_envCleared
      (caseWrapperFactorBinds_factRel_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, caseWrapperFactorWalk Γ rhs) :: envCleared binder Γ))
    have hkeep := FactRel.let_single (er := erased) (caseWrapperFactorWalk Γ rhs) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, caseWrapperFactorWalk_fresh rhs Γ env hfr⟩)
    exact (hkeep.congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem caseWrapperFactorWalk_factRel :
    ∀ (expr : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ expr (caseWrapperFactorWalk Γ expr)
  | .Var _, _ => by rw [caseWrapperFactorWalk.eq_1]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [caseWrapperFactorWalk.eq_2]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [caseWrapperFactorWalk.eq_3]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [caseWrapperFactorWalk.eq_4]; exact FactRel.refl _ _ _ _
  | .Lam binder body, Γ => by
    rw [caseWrapperFactorWalk.eq_5]
    exact (factRel_filter_env (caseWrapperFactorWalk_factRel body (envCleared binder Γ))).lam trivial
  | .Fix binder body, Γ => by
    rw [caseWrapperFactorWalk.eq_6]
    cases body with
    | Lam x inner =>
      rw [caseWrapperFactorWalk.eq_5]
      have hinner := factRel_filter_env (factRel_filter_env
        (caseWrapperFactorWalk_factRel inner (envCleared x (envCleared binder Γ))))
      exact hinner.fix_lam trivial trivial (fun _ _ => trivial)
    | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env binder _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [caseWrapperFactorWalk.eq_7]
    exact (caseWrapperFactorWalk_factRel f Γ).app (caseWrapperFactorWalk_factRel a Γ)
  | .Force body, Γ => by
    rw [caseWrapperFactorWalk.eq_8]
    exact (caseWrapperFactorWalk_factRel body Γ).force
  | .Delay body, Γ => by
    rw [caseWrapperFactorWalk.eq_9]
    exact (caseWrapperFactorWalk_factRel body Γ).delay
  | .Constr tag fields, Γ => by
    rw [caseWrapperFactorWalk.eq_10]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => caseWrapperFactorWalk_factRel c Γ)
  | .Let bindings body, Γ => by
    rw [caseWrapperFactorWalk.eq_11]
    exact caseWrapperFactorBinds_factRel_aux body (fun Γ' => caseWrapperFactorWalk_factRel body Γ')
      bindings (fun b _ Γ' => caseWrapperFactorWalk_factRel b.2.1 Γ') Γ
  | .Case scrutinee alternatives, Γ => by
    rw [caseWrapperFactorWalk.eq_12]
    have hs := caseWrapperFactorWalk_factRel scrutinee Γ
    have halts := listRel_attach_map alternatives _ fun a _ => caseWrapperFactorWalk_factRel a Γ
    refine (FactRel.case hs halts).trans (caseWrapperRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨caseWrapperFactorWalk_fresh scrutinee Γ env hf.1, ?_⟩
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact caseWrapperFactorWalk_fresh a Γ env (hf.2 a ha)
termination_by expr => exprSize expr
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Soundness

end Moist.Verified.ShapeFacts.CaseWrapperFactor

namespace Moist.Verified.CaseWrapperFactor

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts Moist.Verified.ShapeFacts.CaseWrapperFactor
open Moist.Verified.MIR

/-- **Pass W2-M24 (`factorCaseWrappers`) refines its input under every `SemVariant`.** -/
theorem factorCaseWrappers_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (factorCaseWrappers e) := by
  unfold factorCaseWrappers
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (caseWrapperFactorWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.CaseWrapperFactor
