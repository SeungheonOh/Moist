import Moist.MIR.Optimize.Advanced.BuiltinIntoCase
import Moist.Verified.EqualArmsAlgebraSoundness

/-! # Soundness of Builtin Into Case (`pushBuiltinIntoCase`)

Proves `Moist.Verified.BuiltinIntoCase.pushBuiltinIntoCase_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Moist.MIR.Expr),
    Moist.Verified.MIR.MIRCtxRefines e (Moist.MIR.Advanced.pushBuiltinIntoCase e)`
for every `SemVariant` (`.C` and `.E`).
-/

namespace Moist.Verified.ShapeFacts.BuiltinIntoCase

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced Moist.MIR.Advanced.BuiltinIntoCase
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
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

/-! ## Builtin classification, non-passthrough, and evaluation helpers -/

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
private theorem isUnaryFinalBuiltin_spec {fn : Expr} {b : BuiltinFun}
    (hdir : directBuiltinFun? fn = some b)
    (hun : isUnaryFinalBuiltin fn b = true) :
    isUnaryIntoCaseBuiltin b = true ∧
      builtinProtocolAfterSuccess fn = some (b, .one .argV) := by
  unfold isUnaryFinalBuiltin at hun
  simp only [Bool.and_eq_true, Option.any_eq_true] at hun
  obtain ⟨hb_un, ⟨b', rem⟩, hbp, hcond⟩ := hun
  obtain ⟨⟨hb_eq, hhead⟩, hfin⟩ := hcond
  obtain rfl := MIR.builtinFun_eq_of_beq hb_eq
  have hrem : rem = .one .argV := by
    cases rem with
    | one k => cases k with
      | argV => rfl
      | argQ => cases hhead
    | more _ _ => simp [ExpectedArgs.isFinal] at hfin
  subst hrem
  exact ⟨hb_un, hbp⟩

omit sv in
private theorem isUnaryIntoCaseBuiltin_not_passthrough {b : BuiltinFun}
    (h : isUnaryIntoCaseBuiltin b = true) :
    b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
  cases b <;> simp [isUnaryIntoCaseBuiltin] at h <;> decide

omit sv in
private theorem isBinaryIntoCaseBuiltin_not_passthrough {b : BuiltinFun}
    (h : isBinaryIntoCaseBuiltin b = true) :
    b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons := by
  cases b <;> simp [isBinaryIntoCaseBuiltin] at h <;> decide

omit sv in
private theorem isBinaryIntoCaseBuiltin_expectedArgs {b : BuiltinFun}
    (h : isBinaryIntoCaseBuiltin b = true) :
    expectedArgs b = .more .argV (.one .argV) := by
  cases b <;> simp [isBinaryIntoCaseBuiltin] at h <;> rfl

private theorem evalBuiltin_returns_vcon {b : BuiltinFun} {args : List CekValue} {v : CekValue}
    (hnp : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
      b ≠ .ChooseList ∧ b ≠ .MkCons)
    (heval : evalBuiltin b args = some v) : ∃ c, v = .VCon c := by
  unfold evalBuiltin at heval
  rw [evalBuiltinPassThrough_none_of_not_passthrough b args hnp] at heval
  dsimp only at heval
  cases hex : extractConsts args with
  | none => rw [hex] at heval; cases heval
  | some consts =>
    rw [hex] at heval
    dsimp only at heval
    cases hev : evalBuiltinConst b consts with
    | none => rw [hev] at heval; cases heval
    | some c => rw [hev] at heval; cases heval; exact ⟨c, rfl⟩

/-! ## Alternative mapping, freshness, and lowering lemmas -/

omit sv in
private theorem isLitOrError_elim {a : Expr} (h : isLitOrError a = true)
    (hne : a ≠ .Error) : ∃ l, a = .Lit l := by
  cases a with
  | Lit l => exact ⟨l, rfl⟩
  | Error => exact absurd rfl hne
  | _ =>
    simp only [isLitOrError, Bool.or_false] at h
    exact absurd (beq_error h) hne

omit sv in
private theorem freshInList_map_into {wrap : Expr → Expr} {env : List VarId}
    (hwrap : ∀ a, freshIn env a = true → freshIn env (wrap a) = true) :
    ∀ {alts : List Expr}, freshInList env alts = true →
      freshInList env (alts.map fun a => if a == .Error then .Error else wrap a) = true
  | [], _ => by simp [freshInList]
  | a :: rest, h => by
    simp only [freshInList, Bool.and_eq_true, List.map_cons] at h ⊢
    refine ⟨?_, freshInList_map_into hwrap h.2⟩
    split
    · simp [freshIn]
    · exact hwrap a h.1

private def AltTermRel (allLit : Bool) (t_wrap : Term → Term) (ta ta' : Term) : Prop :=
  (ta = .Error ∧ ta' = .Error) ∨
  (ta' = t_wrap ta ∧ (allLit = true → ∃ l, ta = .Constant l))

omit sv in
private theorem lowerTotalExprList_map_into {env : List VarId}
    {wrap : Expr → Expr} {t_wrap : Term → Term} (allLit : Bool)
    (hwrap : ∀ a ta, lowerTotalExpr env a = some ta → lowerTotalExpr env (wrap a) = some (t_wrap ta)) :
    ∀ {alts : List Expr} {talts : List Term},
      (allLit = true → alts.all isLitOrError = true) →
      MIR.lowerTotalExprList env alts = some talts →
      ∃ talts',
        MIR.lowerTotalExprList env (alts.map fun a => if a == .Error then .Error else wrap a) =
          some talts' ∧
        ListRel (AltTermRel allLit t_wrap) talts talts'
  | [], talts, _, hlow => by
    rw [MIR.lowerTotalExprList_nil] at hlow; cases hlow
    exact ⟨[], MIR.lowerTotalExprList_nil env, trivial⟩
  | a :: rest, talts, hall, hlow => by
    rw [MIR.lowerTotalExprList_cons] at hlow
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at hlow; cases hlow
    | some ta =>
      cases hrest : MIR.lowerTotalExprList env rest with
      | none => rw [ha, hrest] at hlow; cases hlow
      | some trest =>
        rw [ha, hrest] at hlow; cases hlow
        have hall_rest : allLit = true → rest.all isLitOrError = true := fun h => by
          have := hall h
          simp only [List.all_cons, Bool.and_eq_true] at this
          exact this.2
        obtain ⟨trest', htrest', hrel⟩ := lowerTotalExprList_map_into allLit hwrap hall_rest hrest
        simp only [List.map_cons, MIR.lowerTotalExprList_cons]
        split
        · rename_i herr
          have ha_eq : a = .Error := beq_error herr
          subst ha_eq
          rw [lowerTotalExpr_error] at ha; cases ha
          refine ⟨.Error :: trest', by rw [lowerTotalExpr_error, htrest']; rfl, ?_⟩
          exact ⟨.inl ⟨rfl, rfl⟩, hrel⟩
        · rename_i hnot_err
          have ha_ne : a ≠ .Error := fun heq => by
            subst heq
            exact absurd (show (Expr.Error == Expr.Error) = true from rfl) (by simp [hnot_err])
          have hwrap_a : lowerTotalExpr env (wrap a) = some (t_wrap ta) := hwrap a ta ha
          refine ⟨t_wrap ta :: trest', by rw [hwrap_a, htrest']; rfl, ?_⟩
          refine ⟨.inr ⟨rfl, fun hlit => ?_⟩, hrel⟩
          have hall0 := hall hlit
          simp only [List.all_cons, Bool.and_eq_true] at hall0
          obtain ⟨l, rfl⟩ := isLitOrError_elim hall0.1 ha_ne
          rw [lowerTotalExpr_lit] at ha; cases ha
          exact ⟨l, rfl⟩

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

/-! ## Generic `Case` dispatch for `BuiltinIntoCase` -/

private theorem obsRefines_of_errors {s₁ s₂ : State}
    (h₁ : Reaches s₁ .error) (h₂ : Reaches s₂ .error) : ObsRefines s₁ s₂ :=
  obsRefines_of_reaches h₁ h₂ (obsRefines_refl .error)

private theorem dispatch_pair_refines {allLit : Bool} {t_wrap : Term → Term}
    {talts talts' : List Term} {tag : Nat} {fields : List CekValue}
    {outer π : Stack} {ρ : CekEnv}
    (hrel : ListRel (AltTermRel allLit t_wrap) talts talts')
    (hfields : fields = [] ∨ allLit = true)
    (hzero : ∀ ta ta', AltTermRel allLit t_wrap ta ta' →
      ObsRefines (.compute outer ρ ta) (.compute π ρ ta'))
    (hcons : ∀ ta ta' (f0 : CekValue) (fs : List CekValue),
      allLit = true → AltTermRel allLit t_wrap ta ta' →
      ObsRefines (.compute ((f0 :: fs).map Frame.applyArg ++ outer) ρ ta)
        (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ ta')) :
    ObsRefines
      (match talts[tag]? with
       | some alt => .compute (fields.map Frame.applyArg ++ outer) ρ alt
       | none => .error)
      (match talts'[tag]? with
       | some alt => .compute (fields.map Frame.applyArg ++ π) ρ alt
       | none => .error) := by
  rcases listRel_getElem? hrel tag with ⟨h1, h2⟩ | ⟨ta, ta', h1, h2, hta⟩
  · rw [h1, h2]; exact obsRefines_refl _
  · rw [h1, h2]
    cases fields with
    | nil =>
      simp only [List.map_nil, List.nil_append]
      exact hzero ta ta' hta
    | cons f0 fs =>
      rcases hfields with hnil | rfl
      · cases hnil
      · exact hcons ta ta' f0 fs rfl hta

private theorem case_into_scrut_dispatch {allLit : Bool} {t_wrap : Term → Term}
    {Γ : List (VarId × Expr)} {scrut : Expr} {alts : List Expr}
    {env : List VarId} {ρ : CekEnv} {outer π : Stack}
    {ts : Term} {talts talts' : List Term}
    (hscrut : zeroFieldCaseScrut 64 Γ scrut alts = true ∨ allLit = true)
    (hF : FactsHold PF Γ env ρ) (hd : EnvDistinct env)
    (hfs : freshIn env scrut = true)
    (hts : lowerTotalExpr env scrut = some ts)
    (htlen : talts.length = alts.length)
    (hrel : ListRel (AltTermRel allLit t_wrap) talts talts')
    (hzero : ∀ ta ta', AltTermRel allLit t_wrap ta ta' →
      ObsRefines (.compute outer ρ ta) (.compute π ρ ta'))
    (hcons : ∀ ta ta' (f0 : CekValue) (fs : List CekValue),
      allLit = true → AltTermRel allLit t_wrap ta ta' →
      ObsRefines (.compute ((f0 :: fs).map Frame.applyArg ++ outer) ρ ta)
        (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ ta'))
    {w : CekValue} (hw : Halts ρ ts w) :
    ObsRefines (.ret (.caseScrutinee talts ρ :: outer) w)
      (.ret (.caseScrutinee talts' ρ :: π) w) := by
  have hlen : talts.length = talts'.length := listRel_length hrel
  rcases hscrut with hzf | rfl
  · simp only [zeroFieldCaseScrut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hzf
    rcases hzf with (⟨hbool, hle2⟩ | ⟨hunit, heq1⟩) | hint
    · obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ scrut hbool hF hd hfs hts hw
      have hguard1 : (2 > 0 && talts.length > 2) = false := by
        simp [Nat.not_lt.mpr (by omega : talts.length ≤ 2)]
      have hguard2 : (2 > 0 && talts'.length > 2) = false := by rw [← hlen]; exact hguard1
      cases b <;> apply obsRefines_of_step <;>
        simp only [step, constToTagAndFields, hguard1, hguard2, Bool.false_eq_true, ↓reduceIte] <;>
        exact dispatch_pair_refines hrel (.inl rfl) hzero hcons
    · have hwu : UnitValue w := knownUnit_sound PF_produces 64 Γ scrut hunit hF hd hts hw
      rw [UnitValue] at hwu; subst hwu
      have hguard1 : (1 > 0 && talts.length > 1) = false := by
        simp [Nat.not_lt.mpr (by omega : talts.length ≤ 1)]
      have hguard2 : (1 > 0 && talts'.length > 1) = false := by rw [← hlen]; exact hguard1
      apply obsRefines_of_step
      simp only [step, constToTagAndFields, hguard1, hguard2, Bool.false_eq_true, ↓reduceIte]
      exact dispatch_pair_refines hrel (.inl rfl) hzero hcons
    · obtain ⟨n, rfl⟩ := knownInteger_sound PF_produces 64 Γ scrut hint hF hd hts hw
      by_cases hneg : n ≥ 0
      · apply obsRefines_of_step
        simp only [step, constToTagAndFields, hneg, ↓reduceIte]
        exact dispatch_pair_refines hrel (.inl rfl) hzero hcons
      · apply obsRefines_of_step
        simp only [step, constToTagAndFields, hneg, ↓reduceIte]
        exact obsRefines_refl _
  · cases w with
    | VConstr tag fields =>
      apply obsRefines_of_step
      simp only [step]
      exact dispatch_pair_refines hrel (.inr rfl) hzero hcons
    | VCon c =>
      apply obsRefines_of_step
      simp only [step]
      cases hc : constToTagAndFields c with
      | none => exact obsRefines_refl _
      | some val =>
        rcases val with ⟨tag, numCtors, fields⟩
        dsimp only
        rw [← hlen]
        split
        · exact obsRefines_refl _
        · exact dispatch_pair_refines hrel (.inr rfl) hzero hcons
    | VLam _ _ | VDelay _ _ | VBuiltin _ _ _ =>
      apply obsRefines_of_step
      simp only [step]
      exact obsRefines_refl _

/-! ## Rules 1, 2, 3 soundness -/

private theorem rule1_unary_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {fn scrut : Expr} {alts : List Expr} {b : BuiltinFun}
    (hdir : directBuiltinFun? fn = some b)
    (hun : isUnaryFinalBuiltin fn b = true)
    (hguard : caseIntoArmsOk Γ scrut alts (unaryAltOk b) = true) :
    FactRel G PF Γ (.App fn (.Case scrut alts))
      (.Case scrut (alts.map fun a => if a == .Error then .Error else .App fn a)) := by
  obtain ⟨hb_un, hbp⟩ := isUnaryFinalBuiltin_spec hdir hun
  have hnp := isUnaryIntoCaseBuiltin_not_passthrough hb_un
  unfold caseIntoArmsOk at hguard
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hguard
  obtain ⟨⟨⟨_, _⟩, _⟩, hscrut⟩ := hguard
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfs : freshIn env scrut = true := hfresh.2.1
  obtain ⟨tfn, tc, htfn, htc, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htc
  obtain ⟨_, hfn_halts⟩ := directBuiltin_halts hdir hbp htfn
  let allLit := alts.all isLitOrError
  have hscrut' : zeroFieldCaseScrut 64 Γ scrut alts = true ∨ allLit = true := by
    rcases hscrut with hzf | hallLit
    · exact .inl hzf
    · exact .inr hallLit
  obtain ⟨talts', htalts', hrel⟩ :=
    lowerTotalExprList_map_into (env := env) (wrap := fun a => .App fn a)
      (t_wrap := fun ta => .Apply tfn ta) allLit
      (fun a ta hta => by rw [MIR.lowerTotalExpr_app, htfn, hta]; rfl)
      (fun h => h) htalts
  refine ⟨.Case ts talts', by rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  have hL : Reaches (.compute π ρ (.Apply tfn (.Case ts talts)))
      (.compute (.caseScrutinee talts ρ :: .funV (.VBuiltin b [] (.one .argV)) :: π) ρ ts) := by
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (hfn_halts _ ρ) ?_
    exact reaches_of_steps 2 rfl
  refine obsRefines_of_reaches hL (reaches_of_steps 1 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro w hw
  refine case_into_scrut_dispatch hscrut' hF hd hfs hts
    (lowerTotalExprList_length htalts) hrel ?_ ?_ hw
  · intro ta ta' hta
    rcases hta with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · have hR : Reaches (.compute π ρ (.Apply tfn ta))
          (.compute (.funV (.VBuiltin b [] (.one .argV)) :: π) ρ ta) := by
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (hfn_halts _ ρ) ?_
        exact reaches_of_steps 1 rfl
      exact obsRefines_of_reaches (reaches_refl _) hR (obsRefines_refl _)
  · intro ta ta' f0 fs hlit hta
    rcases hta with ⟨rfl, rfl⟩ | ⟨rfl, hconst⟩
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · obtain ⟨l, rfl⟩ := hconst hlit
      have hsrc : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++
            .funV (.VBuiltin b [] (.one .argV)) :: π) ρ (.Constant l)) .error :=
        ⟨2, rfl⟩
      have hpre : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ (.Apply tfn (.Constant l)))
          (.ret (.funV (.VBuiltin b [] (.one .argV)) ::
            (f0 :: fs).map Frame.applyArg ++ π) (.VCon l.1)) := by
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (hfn_halts _ ρ) ?_
        exact reaches_of_steps 2 rfl
      have htgt : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ (.Apply tfn (.Constant l))) .error := by
        refine reaches_trans hpre ?_
        cases hev : evalBuiltin b [.VCon l.1] with
        | none =>
          exact ⟨1, by simp [steps, step, hev, ExpectedArgs.head, ExpectedArgs.tail]⟩
        | some v =>
          obtain ⟨c, rfl⟩ := evalBuiltin_returns_vcon hnp hev
          exact ⟨2, by simp [steps, step, hev, ExpectedArgs.head, ExpectedArgs.tail]⟩
      exact obsRefines_of_errors hsrc htgt

private theorem rule2_binary_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {scrut : Expr} {alts : List Expr} {c : Const × BuiltinType}
    (hb : isBinaryIntoCaseBuiltin b = true)
    (hguard : caseIntoArmsOk Γ scrut alts (binaryAltOk b) = true) :
    FactRel G PF Γ (.App (.App (.Builtin b) (.Case scrut alts)) (.Lit c))
      (.Case scrut (alts.map fun a => if a == .Error then .Error else .App (.App (.Builtin b) a) (.Lit c))) := by
  have hnp := isBinaryIntoCaseBuiltin_not_passthrough hb
  have hexp := isBinaryIntoCaseBuiltin_expectedArgs hb
  unfold caseIntoArmsOk at hguard
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hguard
  obtain ⟨⟨⟨_, _⟩, _⟩, hscrut⟩ := hguard
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfs : freshIn env scrut = true := hfresh.1.2.1
  obtain ⟨tf1, tc, htf1, htc, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tb, tcase, htb, htcase, rfl⟩ := lowerTotalExpr_app_some htf1
  rw [lowerTotalExpr_builtin] at htb; cases htb
  rw [lowerTotalExpr_lit] at htc; cases htc
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htcase
  let allLit := alts.all isLitOrError
  have hscrut' : zeroFieldCaseScrut 64 Γ scrut alts = true ∨ allLit = true := by
    rcases hscrut with hzf | hallLit
    · exact .inl hzf
    · exact .inr hallLit
  obtain ⟨talts', htalts', hrel⟩ :=
    lowerTotalExprList_map_into (env := env)
      (wrap := fun a => .App (.App (.Builtin b) a) (.Lit c))
      (t_wrap := fun ta => .Apply (.Apply (.Builtin b) ta) (.Constant c)) allLit
      (fun a ta hta => by
        rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, hta,
          lowerTotalExpr_lit]
        rfl)
      (fun h => h) htalts
  refine ⟨.Case ts talts', by rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  have hL : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Case ts talts)) (.Constant c)))
      (.compute (.caseScrutinee talts ρ :: .funV (.VBuiltin b [] (.more .argV (.one .argV))) ::
        .arg (.Constant c) ρ :: π) ρ ts) :=
    ⟨5, by simp [steps, step, hexp]⟩
  refine obsRefines_of_reaches hL (reaches_of_steps 1 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro w hw
  refine case_into_scrut_dispatch hscrut' hF hd hfs hts
    (lowerTotalExprList_length htalts) hrel ?_ ?_ hw
  · intro ta ta' hta
    rcases hta with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · have hR : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) ta) (.Constant c)))
          (.compute (.funV (.VBuiltin b [] (.more .argV (.one .argV))) ::
            .arg (.Constant c) ρ :: π) ρ ta) :=
        ⟨4, by simp [steps, step, hexp]⟩
      exact obsRefines_of_reaches (reaches_refl _) hR (obsRefines_refl _)
  · intro ta ta' f0 fs hlit hta
    rcases hta with ⟨rfl, rfl⟩ | ⟨rfl, hconst⟩
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · obtain ⟨l, rfl⟩ := hconst hlit
      have hsrc : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++
            .funV (.VBuiltin b [] (.more .argV (.one .argV))) ::
            .arg (.Constant c) ρ :: π) ρ (.Constant l)) .error :=
        ⟨2, rfl⟩
      have hpre : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ
            (.Apply (.Apply (.Builtin b) (.Constant l)) (.Constant c)))
          (.ret (.funV (.VBuiltin b [.VCon l.1] (.one .argV)) ::
            (f0 :: fs).map Frame.applyArg ++ π) (.VCon c.1)) :=
        ⟨8, by simp [steps, step, hexp, ExpectedArgs.head, ExpectedArgs.tail]⟩
      have htgt : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ
            (.Apply (.Apply (.Builtin b) (.Constant l)) (.Constant c))) .error := by
        refine reaches_trans hpre ?_
        cases hev : evalBuiltin b [.VCon c.1, .VCon l.1] with
        | none =>
          exact ⟨1, by simp [steps, step, hev, ExpectedArgs.head, ExpectedArgs.tail]⟩
        | some v =>
          obtain ⟨c', rfl⟩ := evalBuiltin_returns_vcon hnp hev
          exact ⟨2, by simp [steps, step, hev, ExpectedArgs.head, ExpectedArgs.tail]⟩
      exact obsRefines_of_errors hsrc htgt

private theorem rule3_binary_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {b : BuiltinFun} {c : Const × BuiltinType} {scrut : Expr} {alts : List Expr}
    (hb : isBinaryIntoCaseBuiltin b = true)
    (hguard : caseIntoArmsOk Γ scrut alts (binaryAltOk b) = true) :
    FactRel G PF Γ (.App (.App (.Builtin b) (.Lit c)) (.Case scrut alts))
      (.Case scrut (alts.map fun a => if a == .Error then .Error else .App (.App (.Builtin b) (.Lit c)) a)) := by
  have hnp := isBinaryIntoCaseBuiltin_not_passthrough hb
  have hexp := isBinaryIntoCaseBuiltin_expectedArgs hb
  unfold caseIntoArmsOk at hguard
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hguard
  obtain ⟨⟨⟨_, _⟩, _⟩, hscrut⟩ := hguard
  intro env t hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfs : freshIn env scrut = true := hfresh.2.1
  obtain ⟨tf1, tcase, htf1, htcase, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨tb, tc, htb, htc, rfl⟩ := lowerTotalExpr_app_some htf1
  rw [lowerTotalExpr_builtin] at htb; cases htb
  rw [lowerTotalExpr_lit] at htc; cases htc
  obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some htcase
  let allLit := alts.all isLitOrError
  have hscrut' : zeroFieldCaseScrut 64 Γ scrut alts = true ∨ allLit = true := by
    rcases hscrut with hzf | hallLit
    · exact .inl hzf
    · exact .inr hallLit
  obtain ⟨talts', htalts', hrel⟩ :=
    lowerTotalExprList_map_into (env := env)
      (wrap := fun a => .App (.App (.Builtin b) (.Lit c)) a)
      (t_wrap := fun ta => .Apply (.Apply (.Builtin b) (.Constant c)) ta) allLit
      (fun a ta hta => by
        rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, lowerTotalExpr_builtin,
          lowerTotalExpr_lit, hta]
        rfl)
      (fun h => h) htalts
  refine ⟨.Case ts talts', by rw [MIR.lowerTotalExpr_case_of_list, hts, htalts']; rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  have hL : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant c)) (.Case ts talts)))
      (.compute (.caseScrutinee talts ρ :: .funV (.VBuiltin b [.VCon c.1] (.one .argV)) :: π) ρ ts) :=
    ⟨8, by simp [steps, step, hexp, ExpectedArgs.head, ExpectedArgs.tail]⟩
  refine obsRefines_of_reaches hL (reaches_of_steps 1 rfl) ?_
  refine obsRefines_of_continuation ?_
  intro w hw
  refine case_into_scrut_dispatch hscrut' hF hd hfs hts
    (lowerTotalExprList_length htalts) hrel ?_ ?_ hw
  · intro ta ta' hta
    rcases hta with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · have hR : Reaches (.compute π ρ (.Apply (.Apply (.Builtin b) (.Constant c)) ta))
          (.compute (.funV (.VBuiltin b [.VCon c.1] (.one .argV)) :: π) ρ ta) :=
        ⟨7, by simp [steps, step, hexp, ExpectedArgs.head, ExpectedArgs.tail]⟩
      exact obsRefines_of_reaches (reaches_refl _) hR (obsRefines_refl _)
  · intro ta ta' f0 fs hlit hta
    rcases hta with ⟨rfl, rfl⟩ | ⟨rfl, hconst⟩
    · exact obsRefines_of_steps 1 1 (obsRefines_refl _)
    · obtain ⟨l, rfl⟩ := hconst hlit
      have hsrc : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++
            .funV (.VBuiltin b [.VCon c.1] (.one .argV)) :: π) ρ (.Constant l)) .error :=
        ⟨2, rfl⟩
      have hpre : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ
            (.Apply (.Apply (.Builtin b) (.Constant c)) (.Constant l)))
          (.ret (.funV (.VBuiltin b [.VCon c.1] (.one .argV)) ::
            (f0 :: fs).map Frame.applyArg ++ π) (.VCon l.1)) :=
        ⟨8, by simp [steps, step, hexp, ExpectedArgs.head, ExpectedArgs.tail]⟩
      have htgt : Reaches
          (.compute ((f0 :: fs).map Frame.applyArg ++ π) ρ
            (.Apply (.Apply (.Builtin b) (.Constant c)) (.Constant l))) .error := by
        refine reaches_trans hpre ?_
        cases hev : evalBuiltin b [.VCon l.1, .VCon c.1] with
        | none =>
          exact ⟨1, by simp [steps, step, hev, ExpectedArgs.head, ExpectedArgs.tail]⟩
        | some v =>
          obtain ⟨c', rfl⟩ := evalBuiltin_returns_vcon hnp hev
          exact ⟨2, by simp [steps, step, hev, ExpectedArgs.head, ExpectedArgs.tail]⟩
      exact obsRefines_of_errors hsrc htgt

/-! ## Rewrite and walk freshness & `FactRel` soundness -/

omit sv in
theorem builtinIntoCaseRewrite_fresh (Γ : List (VarId × Expr)) {e : Expr} {env : List VarId}
    (he : freshIn env e = true) :
    freshIn env (builtinIntoCaseRewrite Γ e) = true := by
  unfold builtinIntoCaseRewrite
  split
  · rename_i b scrut alts c
    split
    · simp only [freshIn, Bool.and_eq_true] at he ⊢
      refine ⟨he.1.2.1, freshInList_map_into ?_ he.1.2.2⟩
      intro a ha
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨⟨trivial, ha⟩, trivial⟩
    · exact he
  · rename_i b c scrut alts
    split
    · simp only [freshIn, Bool.and_eq_true] at he ⊢
      refine ⟨he.2.1, freshInList_map_into ?_ he.2.2⟩
      intro a ha
      simp only [freshIn, Bool.and_eq_true]
      exact ⟨⟨trivial, trivial⟩, ha⟩
    · exact he
  · rename_i fn scrut alts
    split
    · split
      · simp only [freshIn, Bool.and_eq_true] at he ⊢
        refine ⟨he.2.1, freshInList_map_into ?_ he.2.2⟩
        intro a ha
        simp only [freshIn, Bool.and_eq_true]
        exact ⟨he.1, ha⟩
      · exact he
    · exact he
  · exact he

theorem builtinIntoCaseRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (builtinIntoCaseRewrite Γ e) := by
  unfold builtinIntoCaseRewrite
  split
  · rename_i b scrut alts c
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact rule2_binary_right_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · rename_i b c scrut alts
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact rule3_binary_left_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · rename_i fn scrut alts
    split
    · rename_i b hdir
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact rule1_unary_factRel hdir hcond.1 hcond.2
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

omit sv in
private theorem builtinIntoCaseBinds_fresh_aux (body : Expr)
    (hb : ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
      freshIn env' body = true → freshIn env' (builtinIntoCaseWalk Γ' body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ (Γ' : List (VarId × Expr)) (env' : List VarId),
        freshIn env' b.2.1 = true → freshIn env' (builtinIntoCaseWalk Γ' b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId),
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (builtinIntoCaseBinds Γ bindings).1
          (builtinIntoCaseWalk (builtinIntoCaseBinds Γ bindings).2 body)) = true
  | [], _, Γ, env, h => by
    rw [builtinIntoCaseBinds.eq_1]
    rw [freshIn_let_nil] at h ⊢
    exact hb Γ env h
  | (binder, rhs, erased) :: rest, hr, Γ, env, h => by
    rw [builtinIntoCaseBinds.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hfr, hxb⟩, hrest⟩ := h
    exact ⟨⟨hr _ (.head _) Γ env hfr, hxb⟩,
      builtinIntoCaseBinds_fresh_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, builtinIntoCaseWalk Γ rhs) :: envCleared binder Γ) (binder :: env) hrest⟩

omit sv in
theorem builtinIntoCaseWalk_fresh :
    ∀ (expr : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      freshIn env expr = true → freshIn env (builtinIntoCaseWalk Γ expr) = true
  | .Var _, _, _, h => by rw [builtinIntoCaseWalk.eq_1]; exact h
  | .Lit _, _, _, h => by rw [builtinIntoCaseWalk.eq_2]; exact h
  | .Builtin _, _, _, h => by rw [builtinIntoCaseWalk.eq_3]; exact h
  | .Error, _, _, h => by rw [builtinIntoCaseWalk.eq_4]; exact h
  | .Lam binder body, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_5]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, builtinIntoCaseWalk_fresh body (envCleared binder Γ) (binder :: env) h.2⟩
  | .Fix binder body, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_6]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, builtinIntoCaseWalk_fresh body (envCleared binder Γ) (binder :: env) h.2⟩
  | .App f a, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_7]
    apply builtinIntoCaseRewrite_fresh Γ
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    exact ⟨builtinIntoCaseWalk_fresh f Γ env h.1, builtinIntoCaseWalk_fresh a Γ env h.2⟩
  | .Force body, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_8]
    simp only [freshIn] at h ⊢
    exact builtinIntoCaseWalk_fresh body Γ env h
  | .Delay body, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_9]
    simp only [freshIn] at h ⊢
    exact builtinIntoCaseWalk_fresh body Γ env h
  | .Constr tag fields, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_10]
    simp only [freshIn] at h ⊢
    rw [freshInList_iff] at h ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact builtinIntoCaseWalk_fresh c Γ env (h c hc)
  | .Let bindings body, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_11]
    exact builtinIntoCaseBinds_fresh_aux body
      (fun Γ' env' hf' => builtinIntoCaseWalk_fresh body Γ' env' hf')
      bindings (fun b _ Γ' env' hf' => builtinIntoCaseWalk_fresh b.2.1 Γ' env' hf')
      Γ env h
  | .Case scrutinee alternatives, Γ, env, h => by
    rw [builtinIntoCaseWalk.eq_12]
    simp only [freshIn, Bool.and_eq_true] at h ⊢
    refine ⟨builtinIntoCaseWalk_fresh scrutinee Γ env h.1, ?_⟩
    rw [freshInList_iff] at h ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact builtinIntoCaseWalk_fresh a Γ env (h.2 a ha)
termination_by expr => exprSize expr
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

private theorem builtinIntoCaseBinds_factRel_aux (body : Expr)
    (hb : ∀ Γ' : List (VarId × Expr), FactRel (fun _ => True) PF Γ' body (builtinIntoCaseWalk Γ' body)) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, ∀ Γ' : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ' b.2.1 (builtinIntoCaseWalk Γ' b.2.1)) →
      ∀ Γ : List (VarId × Expr),
        FactRel (fun _ => True) PF Γ (.Let bindings body)
          (.Let (builtinIntoCaseBinds Γ bindings).1
            (builtinIntoCaseWalk (builtinIntoCaseBinds Γ bindings).2 body))
  | [], _, Γ => by
    rw [builtinIntoCaseBinds.eq_1]
    exact ((hb Γ).congr_left
      (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (binder, rhs, erased) :: rest, hr, Γ => by
    rw [builtinIntoCaseBinds.eq_2]
    simp only []
    have ih := factRel_cons_envCleared
      (builtinIntoCaseBinds_factRel_aux body hb rest (fun b hb' => hr b (.tail _ hb'))
        ((binder, builtinIntoCaseWalk Γ rhs) :: envCleared binder Γ))
    have hkeep := FactRel.let_single (er := erased) (builtinIntoCaseWalk Γ rhs) trivial (.inr rfl)
      (hr _ (.head _) Γ) ih
      (fun env ρ v _ _ hfr hp => ⟨hp, builtinIntoCaseWalk_fresh rhs Γ env hfr⟩)
    exact (hkeep.congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _)
      (fun avoid => freshIn_let_cons avoid _ _ _)).congr_right
      (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem builtinIntoCaseWalk_factRel :
    ∀ (expr : Expr) (Γ : List (VarId × Expr)),
      FactRel (fun _ => True) PF Γ expr (builtinIntoCaseWalk Γ expr)
  | .Var _, _ => by rw [builtinIntoCaseWalk.eq_1]; exact FactRel.refl _ _ _ _
  | .Lit _, _ => by rw [builtinIntoCaseWalk.eq_2]; exact FactRel.refl _ _ _ _
  | .Builtin _, _ => by rw [builtinIntoCaseWalk.eq_3]; exact FactRel.refl _ _ _ _
  | .Error, _ => by rw [builtinIntoCaseWalk.eq_4]; exact FactRel.refl _ _ _ _
  | .Lam binder body, Γ => by
    rw [builtinIntoCaseWalk.eq_5]
    exact (factRel_filter_env (builtinIntoCaseWalk_factRel body (envCleared binder Γ))).lam trivial
  | .Fix binder body, Γ => by
    rw [builtinIntoCaseWalk.eq_6]
    cases body with
    | Lam x inner =>
      rw [builtinIntoCaseWalk.eq_5]
      have hinner := factRel_filter_env (factRel_filter_env
        (builtinIntoCaseWalk_factRel inner (envCleared x (envCleared binder Γ))))
      exact hinner.fix_lam trivial trivial (fun _ _ => trivial)
    | Var _ | Lit _ | Builtin _ | Error | Fix _ _ | App _ _ | Force _ | Delay _
    | Constr _ _ | Case _ _ | Let _ _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env binder _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ => by
    rw [builtinIntoCaseWalk.eq_7]
    refine ((builtinIntoCaseWalk_factRel f Γ).app (builtinIntoCaseWalk_factRel a Γ)).trans
      (builtinIntoCaseRewrite_factRel Γ _) ?_
    intro env _ hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨builtinIntoCaseWalk_fresh f Γ env hf.1, builtinIntoCaseWalk_fresh a Γ env hf.2⟩
  | .Force body, Γ => by
    rw [builtinIntoCaseWalk.eq_8]
    exact (builtinIntoCaseWalk_factRel body Γ).force
  | .Delay body, Γ => by
    rw [builtinIntoCaseWalk.eq_9]
    exact (builtinIntoCaseWalk_factRel body Γ).delay
  | .Constr tag fields, Γ => by
    rw [builtinIntoCaseWalk.eq_10]
    exact FactRel.constr (listRel_attach_map fields _ fun c _ => builtinIntoCaseWalk_factRel c Γ)
  | .Let bindings body, Γ => by
    rw [builtinIntoCaseWalk.eq_11]
    exact builtinIntoCaseBinds_factRel_aux body (fun Γ' => builtinIntoCaseWalk_factRel body Γ')
      bindings (fun b _ Γ' => builtinIntoCaseWalk_factRel b.2.1 Γ') Γ
  | .Case scrutinee alternatives, Γ => by
    rw [builtinIntoCaseWalk.eq_12]
    have hs := builtinIntoCaseWalk_factRel scrutinee Γ
    have halts := listRel_attach_map alternatives _ fun a _ => builtinIntoCaseWalk_factRel a Γ
    exact FactRel.case hs halts
termination_by expr => exprSize expr
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Soundness

end Moist.Verified.ShapeFacts.BuiltinIntoCase

namespace Moist.Verified.BuiltinIntoCase

open Moist.MIR Moist.MIR.Advanced Moist.Verified.ShapeFacts Moist.Verified.ShapeFacts.BuiltinIntoCase
open Moist.Verified.MIR

/-- **Pass W2-M25 (`pushBuiltinIntoCase`) refines its input under every `SemVariant`.** -/
theorem pushBuiltinIntoCase_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (pushBuiltinIntoCase e) := by
  unfold pushBuiltinIntoCase
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws (fun _ _ => trivial) (fun _ _ => trivial)
      (builtinIntoCaseWalk_factRel _ [])
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.BuiltinIntoCase
