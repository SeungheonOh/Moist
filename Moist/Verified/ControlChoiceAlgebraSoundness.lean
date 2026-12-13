import Lean
import Moist.MIR.Optimize.Advanced.ControlChoiceAlgebra
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.BitwiseArrayValueSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Control & Choice Algebraic Simplifications (`simplifyControlChoice`)

Proves `Moist.Verified.ControlChoiceAlgebra.simplifyControlChoice_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyControlChoice e)`
for every `SemVariant` (`C` and `E`):

1. Soundness of `knownWellFormedValueLocal` (`ValueValue`) and `ValueData` map result.
2. `FactRel` soundness for all 5 rules:
   - Rule 1 (`chooseListRewrite_factRel`): unforced pure `ChooseList` for literals,
     `MkCons`, `MkNilData`/`MkNilPairData`, and general `knownList`.
   - Rule 2 (`chooseDataRewrite_factRel`): unforced pure `ChooseData` for `Data`
     literals and `ValueData v` with `knownWellFormedValueLocal`.
   - Rule 3 (`chooseUnitRewrite_factRel`): `ChooseUnit u () ⟶ u` (no purity on `u`).
   - Rule 4 & 5 (`caseChoiceRewrite_factRel`): `Case u [()] ⟶ u` (no purity on `u`)
     and invalid constructor-count `Case scrut alts ⟶ .Error`.
3. Freshness preservation (`controlChoiceWalk_fresh`), `controlChoiceWalk_factRel`,
   and top-level `simplifyControlChoice_refines`.
-/

namespace Moist.Verified.ShapeFacts.ControlChoiceAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ControlChoiceAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess constructorPair
  knownBoolean totalWithFacts exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree
  mkConsCompatible)
open Moist.MIR.Advanced.BitwiseArrayValue (knownUnit)

local notation "knownList" => Moist.MIR.Advanced.ByteListAlgebra.knownList
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (mkCons_compat_sound mkCons_compat_eval retainEvalTraceFree_fresh
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)

/-! ## Small helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

private theorem obsRefines_of_errors {s₁ s₂ : State}
    (h₁ : Reaches s₁ .error) (h₂ : Reaches s₂ .error) : ObsRefines s₁ s₂ :=
  obsRefines_of_reaches h₁ h₂ (obsRefines_refl .error)

omit sv in
private theorem beq_force_force_chooseList {x : Expr}
    (h : (x == Expr.Force (.Force (.Builtin .ChooseList))) = true) :
    x = .Force (.Force (.Builtin .ChooseList)) := by
  cases x with
  | Force e1 =>
    cases e1 with
    | Force e2 =>
      cases e2 with
      | Builtin b =>
        have : (b == BuiltinFun.ChooseList) = true := h
        cases b <;> first | rfl | cases this
      | _ => cases h
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_force_chooseData {x : Expr}
    (h : (x == Expr.Force (.Builtin .ChooseData)) = true) :
    x = .Force (.Builtin .ChooseData) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.ChooseData) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_force_chooseUnit {x : Expr}
    (h : (x == Expr.Force (.Builtin .ChooseUnit)) = true) :
    x = .Force (.Builtin .ChooseUnit) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.ChooseUnit) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_force_mkCons {x : Expr}
    (h : (x == Expr.Force (.Builtin .MkCons)) = true) :
    x = .Force (.Builtin .MkCons) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.MkCons) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

omit sv in
private theorem beq_mkNilData {x : Expr}
    (h : (x == Expr.Builtin .MkNilData) = true) :
    x = .Builtin .MkNilData := by
  cases x with
  | Builtin b =>
    have : (b == BuiltinFun.MkNilData) = true := h
    cases b <;> first | rfl | cases this
  | _ => cases h

omit sv in
private theorem beq_mkNilPairData {x : Expr}
    (h : (x == Expr.Builtin .MkNilPairData) = true) :
    x = .Builtin .MkNilPairData := by
  cases x with
  | Builtin b =>
    have : (b == BuiltinFun.MkNilPairData) = true := h
    cases b <;> first | rfl | cases this
  | _ => cases h

omit sv in
private theorem beq_valueData {x : Expr}
    (h : (x == Expr.Builtin .ValueData) = true) :
    x = .Builtin .ValueData := by
  cases x with
  | Builtin b =>
    have : (b == BuiltinFun.ValueData) = true := h
    cases b <;> first | rfl | cases this
  | _ => cases h

omit sv in
private theorem lowerTotalExprList_length {env : List VarId} :
    ∀ {alts : List Expr} {talts : List Term},
      MIR.lowerTotalExprList env alts = some talts → talts.length = alts.length
  | [], _, h => by rw [MIR.lowerTotalExprList_nil] at h; cases h; rfl
  | a :: as, _, h => by
    rw [MIR.lowerTotalExprList_cons] at h
    cases ha : lowerTotalExpr env a with
    | none => rw [ha] at h; cases h
    | some ta =>
      cases has : MIR.lowerTotalExprList env as with
      | none => rw [ha, has] at h; cases h
      | some tas =>
        rw [ha, has] at h; cases h
        simp [lowerTotalExprList_length has]

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

/-! ## `knownWellFormedValueLocal` and `ValueData` soundness -/

def ValueValue (v : CekValue) : Prop :=
  ∃ entries, v = .VCon (.Value entries)

omit sv in
private theorem rem_one_argV_of {rem : ExpectedArgs}
    (hhead : rem.head = .argV) (hfinal : rem.isFinal = true) :
    rem = .one .argV := by
  cases rem with
  | one k =>
    cases k
    · rfl
    · exact absurd hhead (by decide)
  | more _ _ => simp [ExpectedArgs.isFinal] at hfinal

theorem knownWellFormedValueLocal_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownWellFormedValueLocal n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → ValueValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownWellFormedValueLocal] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [knownWellFormedValueLocal] at h
      exact ⟨_, rfl⟩
    | Var x =>
      simp only [knownWellFormedValueLocal] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Case _ alts =>
      simp only [knownWellFormedValueLocal, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ValueValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨entries, rfl⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨entries, rfl⟩⟩
    | App f a =>
      simp only [knownWellFormedValueLocal] at h
      obtain ⟨tf, ta, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, _, rest⟩ := halts_apply hv
      cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
      | none => rw [hp] at h; cases h
      | some pr =>
        obtain ⟨b, rem⟩ := pr
        rw [hp] at h
        have hhead_eq : ∀ {k : ArgKind}, (k == .argV) = true → k = .argV := by
          intro k hk; cases k <;> first | rfl | exact absurd hk (by decide)
        have hrem : rem.head = .argV ∧ rem.isFinal = true ∧
            (b = .UnValueData ∨ b = .InsertCoin ∨ b = .ScaleValue ∨ b = .UnionValue) := by
          cases b <;> (dsimp at h; try exact absurd h (by decide))
          · simp only [Bool.and_eq_true] at h
            exact ⟨hhead_eq h.1.1, h.1.2, .inr (.inl rfl)⟩
          · simp only [Bool.and_eq_true] at h
            exact ⟨hhead_eq h.1.1, h.1.2, .inr (.inr (.inl rfl))⟩
          · split at h
            · rename_i hcf
              simp only [Bool.and_eq_true] at hcf
              exact ⟨hhead_eq hcf.1, hcf.2, .inr (.inr (.inr rfl))⟩
            · cases h
          · simp only [Bool.and_eq_true] at h
            exact ⟨hhead_eq h.1, h.2, .inl rfl⟩
        obtain ⟨hhead, hfinal, hb⟩ := hrem
        have hrem' := rem_one_argV_of hhead hfinal
        subst hrem'
        have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        have np : b ≠ .IfThenElse ∧ b ≠ .ChooseUnit ∧ b ≠ .Trace ∧ b ≠ .ChooseData ∧
            b ≠ .ChooseList ∧ b ≠ .MkCons := by
          rcases hb with rfl | rfl | rfl | rfl <;> decide
        obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const np heval
        rw [← hcs] at hlen
        rcases hb with rfl | rfl | rfl | rfl
        · rw [show valueArity (expectedArgs .UnValueData) = 1 from rfl] at hlen
          rcases cs with _ | ⟨x, _ | _⟩ <;> simp at hlen
          cases x <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          obtain ⟨entries, _, rfl⟩ := Option.map_eq_some_iff.mp hc
          exact ⟨entries, rfl⟩
        · rw [show valueArity (expectedArgs .InsertCoin) = 4 from rfl] at hlen
          rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩ <;> simp at hlen
          cases c1 <;> (try cases hc) <;> cases c2 <;> (try cases hc) <;>
            cases c3 <;> (try cases hc) <;> cases c4 <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          obtain ⟨entries, _, rfl⟩ := Option.map_eq_some_iff.mp hc
          exact ⟨entries, rfl⟩
        · rw [show valueArity (expectedArgs .ScaleValue) = 2 from rfl] at hlen
          rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at hlen
          cases c1 <;> (try cases hc) <;> cases c2 <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          obtain ⟨entries, _, rfl⟩ := Option.map_eq_some_iff.mp hc
          exact ⟨entries, rfl⟩
        · rw [show valueArity (expectedArgs .UnionValue) = 2 from rfl] at hlen
          rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at hlen
          cases c1 <;> (try cases hc) <;> cases c2 <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          obtain ⟨entries, _, rfl⟩ := Option.map_eq_some_iff.mp hc
          exact ⟨entries, rfl⟩
    | _ => simp [knownWellFormedValueLocal] at h

theorem evalBuiltin_valueData_map {entries : Moist.Plutus.Value.Entries} {wd : CekValue}
    (h : evalBuiltin .ValueData [.VCon (.Value entries)] = some wd) :
    ∃ m, wd = .VCon (.Data (.Map m)) := by
  rw [show [CekValue.VCon (.Value entries)] = [Const.Value entries].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl] at h
  dsimp [evalBuiltinConst] at h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  dsimp [Moist.Plutus.Value.valueData] at hd
  split at hd
  · cases hd; exact ⟨_, rfl⟩
  · cases hd

/-! ## Rule 1: Unforced pure `ChooseList` -/

theorem chooseList_lit_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel : Expr} {elemTy : BuiltinType} {l : List Const} {listTy : BuiltinType} {e n : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (hpe : isPure e = true) (hpn : isPure n = true) :
    FactRel G PF Γ
      (.App (.App (.App sel (.Lit (.ConstList elemTy l, listTy))) e) n)
      (if l.isEmpty then e else n) := by
  intro env t hG hd hfresh hk hsc hlow
  obtain ⟨t1, tn, ht1, htn, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, te, ht2, hte, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tl, htsel, htl, rfl⟩ := lowerTotalExpr_app_some ht2
  rw [lowerTotalExpr_lit] at htl; cases htl
  have hrhs : lowerTotalExpr env (if l.isEmpty then e else n) =
      some (if l.isEmpty then te else tn) := by
    cases l <;> simp [hte, htn]
  rw [hrhs]
  refine ⟨_, rfl, ?_⟩
  intro ρ π henv hlen hπ hF
  have hws := wellSized_of_wellFormed henv
  have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
  obtain ⟨ve, hve⟩ := Purity.isPure_halts (expandFix e) te env ρ
    (Purity.isPure_expandFix e hpe) hte hws
  obtain ⟨vn, hvn⟩ := Purity.isPure_halts (expandFix n) tn env ρ
    (Purity.isPure_expandFix n hpn) htn hws
  have hpre : Reaches
      (.compute π ρ (.Apply (.Apply (.Apply tsel (.Constant (.ConstList elemTy l, listTy))) te) tn))
      (.ret π (if l.isEmpty then ve else vn)) := by
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    refine reaches_trans (reaches_of_steps 1 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hve _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hvn _) ?_
    cases l
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
  have htgt : Reaches (.compute π ρ (if l.isEmpty then te else tn))
      (.ret π (if l.isEmpty then ve else vn)) := by
    cases l
    · exact Purity.compute_to_ret_from_halt ρ te ve π hve
    · exact Purity.compute_to_ret_from_halt ρ tn vn π hvn
  exact obsRefines_of_reaches hpre htgt (obsRefines_refl _)

private theorem chooseList_mkCons_tail_spec {Γ : List (VarId × Expr)}
    (base : Nat) {h t n : Expr} (hcompat : mkConsCompatible Γ h t = true)
    {env : List VarId} (hd : EnvDistinct env) (hfh : freshIn env h = true)
    (hft : freshIn env t = true)
    {th tt te tn : Term} (hth : lowerTotalExpr env h = some th)
    (htt : lowerTotalExpr env t = some tt) (htn : lowerTotalExpr env n = some tn) :
    ∃ t_inner,
      lowerTotalExpr env (retainEvalTraceFree base Γ t n) = some t_inner ∧
      ∀ (ρ : CekEnv) (π : Stack) (vh ve vn : CekValue),
        EnvWellFormed env.length ρ → env.length ≤ ρ.length → StackWellFormed π →
        FactsHold PF Γ env ρ → Halts ρ th vh → Halts ρ te ve → Halts ρ tn vn →
        ObsRefines
          (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
            .funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg te ρ :: .arg tn ρ :: π) ρ tt)
          (.compute π ρ t_inner) := by
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tn, htn, ?_⟩
    intro ρ π vh ve vn henv hlen hπ hF hvh hve hvn
    obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t htotal.1 hF hd hft
      (wellSized_of_wellFormed henv) htt
    obtain ⟨ty, x, xs, hcons, _, _⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
    have hsrc : Reaches
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
          .arg te ρ :: .arg tn ρ :: π) ρ tt)
        (.ret π vn) := by
      refine reaches_trans (halts_on_stack hvt _) ?_
      refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hve _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvn _) ?_
      exact ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ tn vn π hvn)
      (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr t) (maxUidExpr n) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_n : (freeVars n).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htn' : lowerTotalExpr (unused :: env) n = some (renameTerm (shiftRename 1) tn) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused n hunused_n, htn]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tn)) tt, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htt, htn']; rfl
    · intro ρ π vh ve vn henv hlen hπ hF hvh hve hvn
      have hclosedN := MIR.lowerTotalExpr_closedAt htn
      refine obsRefines_of_reaches (reaches_refl _) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vt hvt
      obtain ⟨ty, x, xs, hcons, _, _⟩ :=
        mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
            .funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg te ρ :: .arg tn ρ :: π) vt)
          (.ret π vn) := by
        refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (halts_on_stack hve _) ?_
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (halts_on_stack hvn _) ?_
        exact ⟨1, rfl⟩
      have htgt : Reaches
          (.ret (.funV (.VLam (renameTerm (shiftRename 1) tn) ρ) :: π) vt)
          (.compute π (ρ.extend vt) (renameTerm (shiftRename 1) tn)) :=
        ⟨1, rfl⟩
      refine obsRefines_of_reaches hsrc htgt ?_
      exact obsRefines_trans
        (obsRefines_of_reaches (reaches_refl _)
          (Purity.compute_to_ret_from_halt ρ tn vn π hvn) (obsRefines_refl _))
        (obsEq_shift vt henv hπ hclosedN).1

theorem chooseList_mkCons_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {sel mkCons h t e n : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (hmk : resolveHead 64 Γ mkCons = .Force (.Builtin .MkCons))
    (hcompat : mkConsCompatible Γ h t = true)
    (hpe : isPure e = true) (hpn : isPure n = true) :
    FactRel G PF Γ
      (.App (.App (.App sel (.App (.App mkCons h) t)) e) n)
      (retainEvalTraceFree base Γ h (retainEvalTraceFree base Γ t n)) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.1.1.2.1.2
  have hft : freshIn env t = true := hfresh.1.1.2.2
  have hfn : freshIn env n = true := hfresh.2
  obtain ⟨t1, tn, ht1, htn, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, te, ht2, hte, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tcons, htsel, htcons, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t3, tt, ht3, htt, rfl⟩ := lowerTotalExpr_app_some htcons
  obtain ⟨tmk, th, htmk, hth, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t_inner, ht_inner, hspec⟩ :=
    chooseList_mkCons_tail_spec (te := te) base hcompat hd hfh hft hth htt htn
  have hpre : ∀ (π : Stack) (ρ : CekEnv),
      FactsHold PF Γ env ρ →
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply tsel (.Apply (.Apply tmk th) tt)) te) tn))
        (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
          .arg tt ρ ::
          .funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
          .arg te ρ :: .arg tn ρ :: π) ρ th) := by
    intro π ρ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    have hmk_halts := resolveHead_forced_halts 64 Γ mkCons hmk rfl (hF.mono PF_produces) hd htmk
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hmk_halts _) ?_
    exact reaches_of_steps 1 rfl
  conv => rhs; unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨t_inner, ht_inner, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h htotal.1 hF hd hfh hws hth
    obtain ⟨ve, hve⟩ := Purity.isPure_halts (expandFix e) te env ρ
      (Purity.isPure_expandFix e hpe) hte hws
    obtain ⟨vn, hvn⟩ := Purity.isPure_halts (expandFix n) tn env ρ
      (Purity.isPure_expandFix n hpn) htn hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply tsel (.Apply (.Apply tmk th) tt)) te) tn))
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
          .arg te ρ :: .arg tn ρ :: π) ρ tt) :=
      reaches_trans (hpre π ρ hF) (reaches_trans (halts_on_stack hvh _) (reaches_of_steps 2 rfl))
    exact obsRefines_of_reaches hsrc (reaches_refl _) (hspec ρ π vh ve vn henv hlen hπ hF hvh hve hvn)
  · let inner := retainEvalTraceFree base Γ t n
    let unused : VarId := {
      uid := max base (max (maxUidExpr h) (maxUidExpr inner) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_inner : (freeVars inner).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have hinner' : lowerTotalExpr (unused :: env) inner = some (renameTerm (shiftRename 1) t_inner) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused inner hunused_inner, ht_inner]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) t_inner)) th, ?_, ?_⟩
    · change lowerTotalExpr env (.Let [(unused, h, false)] inner) = some _
      rw [lowerTotalExpr_let_single, hth, hinner']; rfl
    · intro ρ π henv hlen hπ hF
      have hws := wellSized_of_wellFormed henv
      obtain ⟨ve, hve⟩ := Purity.isPure_halts (expandFix e) te env ρ
        (Purity.isPure_expandFix e hpe) hte hws
      obtain ⟨vn, hvn⟩ := Purity.isPure_halts (expandFix n) tn env ρ
        (Purity.isPure_expandFix n hpn) htn hws
      have hclosedInner := MIR.lowerTotalExpr_closedAt ht_inner
      refine obsRefines_of_reaches (hpre π ρ hF) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vh hvh
      refine obsRefines_of_reaches (reaches_of_steps 2 rfl) (reaches_of_steps 1 rfl) ?_
      exact obsRefines_trans (hspec ρ π vh ve vn henv hlen hπ hF hvh hve hvn)
        (obsEq_shift vh henv hπ hclosedInner).1

theorem chooseList_mkNil_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {sel mkNil u e n : Expr} {b : BuiltinFun}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (hmk : resolveHead 64 Γ mkNil = .Builtin b)
    (hb : b = .MkNilData ∨ b = .MkNilPairData)
    (hunit : knownUnit 64 Γ u = true)
    (hpe : isPure e = true) (hpn : isPure n = true) :
    FactRel G PF Γ
      (.App (.App (.App sel (.App mkNil u)) e) n)
      (retainEvalTraceFree base Γ u e) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfu : freshIn env u = true := hfresh.1.1.2.2
  have hfe : freshIn env e = true := hfresh.1.2
  obtain ⟨t1, tn, ht1, htn, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, te, ht2, hte, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, tnil, htsel, htnil, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨tmk, tu, htmk, htu, rfl⟩ := lowerTotalExpr_app_some htnil
  have heval_nil : ∀ (ty : BuiltinType),
      (b = .MkNilData → evalBuiltin b [.VCon .Unit] = some (.VCon (.dataList []))) ∧
      (b = .MkNilPairData → evalBuiltin b [.VCon .Unit] = some (.VCon (.pairDataList []))) := by
    intro ty
    constructor <;> (intro h; subst h; rfl)
  have hmk_nil_eval : ∀ vu, vu = .VCon .Unit →
      ∃ ty, evalBuiltin b [vu] = some (.VCon (.ConstList ty [])) := by
    rintro vu rfl
    rcases hb with rfl | rfl
    · exact ⟨dataType, rfl⟩
    · exact ⟨pairDataType, rfl⟩
  have hrem_mk : forcedBuiltin (.Builtin b) = some (b, .one .argV) := by
    rcases hb with rfl | rfl <;> rfl
  have hpre : ∀ (π : Stack) (ρ : CekEnv),
      FactsHold PF Γ env ρ →
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply tsel (.Apply tmk tu)) te) tn))
        (.compute (.funV (.VBuiltin b [] (.one .argV)) ::
          .funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
          .arg te ρ :: .arg tn ρ :: π) ρ tu) := by
    intro π ρ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    have hmk_halts := resolveHead_forced_halts 64 Γ mkNil hmk hrem_mk (hF.mono PF_produces) hd htmk
    refine reaches_trans (reaches_of_steps 3 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hmk_halts _) ?_
    exact reaches_of_steps 1 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨te, hte, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF hd hfu hws htu
    have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
      PF_produces 64 Γ u hunit hF hd htu hvu
    obtain ⟨ty, hnil_ev⟩ := hmk_nil_eval vu hu_unit
    obtain ⟨ve, hve⟩ := Purity.isPure_halts (expandFix e) te env ρ
      (Purity.isPure_expandFix e hpe) hte hws
    obtain ⟨vn, hvn⟩ := Purity.isPure_halts (expandFix n) tn env ρ
      (Purity.isPure_expandFix n hpn) htn hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply tsel (.Apply tmk tu)) te) tn))
        (.ret π ve) := by
      refine reaches_trans (hpre π ρ hF) ?_
      refine reaches_trans (halts_on_stack hvu _) ?_
      refine reaches_trans (ret_builtin_final rfl rfl hnil_ev) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hve _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvn _) ?_
      exact ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ te ve π hve)
      (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr u) (maxUidExpr e) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_e : (freeVars e).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have hte' : lowerTotalExpr (unused :: env) e = some (renameTerm (shiftRename 1) te) := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused e hunused_e, hte]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) te)) tu, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htu, hte']; rfl
    · intro ρ π henv hlen hπ hF
      have hws := wellSized_of_wellFormed henv
      obtain ⟨ve, hve⟩ := Purity.isPure_halts (expandFix e) te env ρ
        (Purity.isPure_expandFix e hpe) hte hws
      obtain ⟨vn, hvn⟩ := Purity.isPure_halts (expandFix n) tn env ρ
        (Purity.isPure_expandFix n hpn) htn hws
      have hclosedE := MIR.lowerTotalExpr_closedAt hte
      refine obsRefines_of_reaches (hpre π ρ hF) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vu hvu
      have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
        PF_produces 64 Γ u hunit hF hd htu hvu
      obtain ⟨ty, hnil_ev⟩ := hmk_nil_eval vu hu_unit
      have hsrc : Reaches
          (.ret (.funV (.VBuiltin b [] (.one .argV)) ::
            .funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
            .arg te ρ :: .arg tn ρ :: π) vu)
          (.ret π ve) := by
        refine reaches_trans (ret_builtin_final rfl rfl hnil_ev) ?_
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (halts_on_stack hve _) ?_
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (halts_on_stack hvn _) ?_
        exact ⟨1, rfl⟩
      have htgt : Reaches
          (.ret (.funV (.VLam (renameTerm (shiftRename 1) te) ρ) :: π) vu)
          (.compute π (ρ.extend vu) (renameTerm (shiftRename 1) te)) :=
        ⟨1, rfl⟩
      refine obsRefines_of_reaches hsrc htgt ?_
      exact obsRefines_trans
        (obsRefines_of_reaches (reaches_refl _)
          (Purity.compute_to_ret_from_halt ρ te ve π hve) (obsRefines_refl _))
        (obsEq_shift vu henv hπ hclosedE).1

theorem chooseList_known_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel xs e n : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Force (.Builtin .ChooseList)))
    (hlist : knownList 64 Γ xs = true)
    (hpe : isPure e = true) (hpn : isPure n = true) :
    FactRel G PF Γ
      (.App (.App (.App sel xs) e) n)
      (.Case (.App (.Force (.Builtin .NullList)) xs) [n, e]) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfxs : freshIn env xs = true := hfresh.1.1.2
  obtain ⟨t1, tn, ht1, htn, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, te, ht2, hte, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨tsel, txs, htsel, htxs, rfl⟩ := lowerTotalExpr_app_some ht2
  refine ⟨.Case (.Apply (.Force (.Builtin .NullList)) txs) [tn, te], ?_, ?_⟩
  · rw [MIR.lowerTotalExpr_case_of_list, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force,
      lowerTotalExpr_builtin, htxs]
    simp [MIR.lowerTotalExprList_cons, MIR.lowerTotalExprList_nil, htn, hte]
  · intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    obtain ⟨ve, hve⟩ := Purity.isPure_halts (expandFix e) te env ρ
      (Purity.isPure_expandFix e hpe) hte hws
    obtain ⟨vn, hvn⟩ := Purity.isPure_halts (expandFix n) tn env ρ
      (Purity.isPure_expandFix n hpn) htn hws
    have hnull_halts : Halts ρ (.Force (.Builtin .NullList)) (.VBuiltin .NullList [] (.one .argV)) :=
      ⟨4, rfl⟩
    refine obsRefines_of_reaches
      (s₁' := .compute (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
        .arg te ρ :: .arg tn ρ :: π) ρ txs)
      (s₂' := .compute (.funV (.VBuiltin .NullList [] (.one .argV)) ::
        .caseScrutinee [tn, te] ρ :: π) ρ txs)
      ?_ ?_ ?_
    · refine reaches_trans (reaches_of_steps 3 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      exact reaches_of_steps 1 rfl
    · refine reaches_trans (reaches_of_steps 2 rfl) ?_
      refine reaches_trans (halts_on_stack hnull_halts _) ?_
      exact reaches_of_steps 1 rfl
    · refine obsRefines_of_continuation ?_
      intro vxs hvxs
      have hkl := ByteListAlgebra.knownList_sound PF_hP 64 Γ xs hlist hF hd hfxs htxs hvxs
      cases vxs with
      | VCon c =>
        cases c with
        | ConstList ty l =>
          cases l with
          | nil =>
            have hsrc : Reaches
                (.ret (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg te ρ :: .arg tn ρ :: π) (.VCon (.ConstList ty [])))
                (.ret π ve) := by
              refine reaches_trans (reaches_of_steps 2 rfl) ?_
              refine reaches_trans (halts_on_stack hve _) ?_
              refine reaches_trans (reaches_of_steps 2 rfl) ?_
              refine reaches_trans (halts_on_stack hvn _) ?_
              exact ⟨1, rfl⟩
            have htgt : Reaches
                (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) ::
                  .caseScrutinee [tn, te] ρ :: π) (.VCon (.ConstList ty [])))
                (.ret π ve) := by
              refine reaches_trans ⟨2, rfl⟩ (Purity.compute_to_ret_from_halt ρ te ve π hve)
            exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
          | cons hd_c tl_c =>
            have hsrc : Reaches
                (.ret (.funV (.VBuiltin .ChooseList [] (.more .argV (.more .argV (.one .argV)))) ::
                  .arg te ρ :: .arg tn ρ :: π) (.VCon (.ConstList ty (hd_c :: tl_c))))
                (.ret π vn) := by
              refine reaches_trans (reaches_of_steps 2 rfl) ?_
              refine reaches_trans (halts_on_stack hve _) ?_
              refine reaches_trans (reaches_of_steps 2 rfl) ?_
              refine reaches_trans (halts_on_stack hvn _) ?_
              exact ⟨1, rfl⟩
            have htgt : Reaches
                (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) ::
                  .caseScrutinee [tn, te] ρ :: π) (.VCon (.ConstList ty (hd_c :: tl_c))))
                (.ret π vn) := by
              refine reaches_trans ⟨2, rfl⟩ (Purity.compute_to_ret_from_halt ρ tn vn π hvn)
            exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
        | _ => simp [ListValue] at hkl
      | _ => simp [ListValue] at hkl

theorem chooseListRewrite_factRel (base : Nat) {G : VarId → Prop}
    (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (chooseListRewrite base Γ e) := by
  unfold chooseListRewrite
  split
  · rename_i sel xs e0 n
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨hsel, hpe⟩, hpn⟩, _⟩ := hcond
      have hsel' := beq_force_force_chooseList hsel
      split
      · exact chooseList_lit_factRel hsel' hpe hpn
      · rename_i mkCons h t
        split
        · rename_i hcond2
          simp only [Bool.and_eq_true] at hcond2
          exact chooseList_mkCons_factRel base hsel' (beq_force_mkCons hcond2.1) hcond2.2 hpe hpn
        · split
          · rename_i hkl
            exact chooseList_known_factRel hsel' hkl hpe hpn
          · exact FactRel.refl _ _ _ _
      · rename_i mkNil u
        split
        · rename_i hcond2
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond2
          rcases hcond2.1 with hnd | hnpd
          · exact chooseList_mkNil_factRel base hsel' (beq_mkNilData hnd) (.inl rfl) hcond2.2 hpe hpn
          · exact chooseList_mkNil_factRel base hsel' (beq_mkNilPairData hnpd) (.inr rfl) hcond2.2 hpe hpn
        · split
          · rename_i hkl
            exact chooseList_known_factRel hsel' hkl hpe hpn
          · exact FactRel.refl _ _ _ _
      · split
        · rename_i hkl
          exact chooseList_known_factRel hsel' hkl hpe hpn
        · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 2: Unforced pure `ChooseData` -/

theorem chooseData_lit_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {sel : Expr} {datum : Moist.Plutus.Data} {ty : BuiltinType} {c m l i b : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseData))
    (hpc : isPure c = true) (hpm : isPure m = true) (hpl : isPure l = true)
    (hpi : isPure i = true) (hpb : isPure b = true) :
    FactRel G PF Γ
      (.App (.App (.App (.App (.App (.App sel (.Lit (.Data datum, ty))) c) m) l) i) b)
      (match datum with | .Constr _ _ => c | .Map _ => m | .List _ => l | .I _ => i | .B _ => b) := by
  intro env tm hG hd hfresh hk hsc hlow
  obtain ⟨t1, tb, ht1, htb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, ti, ht2, hti, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tl, ht3, htl, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tm', ht4, htm, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tc, ht5, htc, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨tsel, td, htsel, htd, rfl⟩ := lowerTotalExpr_app_some ht5
  rw [lowerTotalExpr_lit] at htd; cases htd
  cases datum with
  | Constr ck cds =>
    rw [htc]; refine ⟨tc, rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
    obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm' env ρ (Purity.isPure_expandFix m hpm) htm hws
    obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
    obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
    obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel
          (.Constant (.Data (.Constr ck cds), ty))) tc) tm') tl) ti) tb))
        (.ret π vc) := by
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvc _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvm _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvl _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvi _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvb _) ?_
      exact ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ tc vc π hvc) (obsRefines_refl _)
  | Map cps =>
    rw [htm]; refine ⟨tm', rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
    obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm' env ρ (Purity.isPure_expandFix m hpm) htm hws
    obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
    obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
    obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel
          (.Constant (.Data (.Map cps), ty))) tc) tm') tl) ti) tb))
        (.ret π vm) := by
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvc _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvm _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvl _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvi _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvb _) ?_
      exact ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ tm' vm π hvm) (obsRefines_refl _)
  | List cds =>
    rw [htl]; refine ⟨tl, rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
    obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm' env ρ (Purity.isPure_expandFix m hpm) htm hws
    obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
    obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
    obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel
          (.Constant (.Data (.List cds), ty))) tc) tm') tl) ti) tb))
        (.ret π vl) := by
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvc _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvm _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvl _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvi _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvb _) ?_
      exact ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ tl vl π hvl) (obsRefines_refl _)
  | I ck =>
    rw [hti]; refine ⟨ti, rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
    obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm' env ρ (Purity.isPure_expandFix m hpm) htm hws
    obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
    obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
    obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel
          (.Constant (.Data (.I ck), ty))) tc) tm') tl) ti) tb))
        (.ret π vi) := by
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvc _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvm _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvl _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvi _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvb _) ?_
      exact ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ ti vi π hvi) (obsRefines_refl _)
  | B cbs =>
    rw [htb]; refine ⟨tb, rfl, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
    obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm' env ρ (Purity.isPure_expandFix m hpm) htm hws
    obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
    obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
    obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel
          (.Constant (.Data (.B cbs), ty))) tc) tm') tl) ti) tb))
        (.ret π vb) := by
      refine reaches_trans (reaches_of_steps 6 rfl) ?_
      refine reaches_trans (halts_on_stack hsel_halts _) ?_
      refine reaches_trans (reaches_of_steps 1 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvc _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvm _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvl _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvi _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack hvb _) ?_
      exact ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ tb vb π hvb) (obsRefines_refl _)

theorem chooseData_valueData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {sel valueDataFn v c m l i b : Expr}
    (hsel : resolveHead 64 Γ sel = .Force (.Builtin .ChooseData))
    (hvd : resolveHead 64 Γ valueDataFn = .Builtin .ValueData)
    (hwf : knownWellFormedValueLocal 64 Γ v = true)
    (hpc : isPure c = true) (hpm : isPure m = true) (hpl : isPure l = true)
    (hpi : isPure i = true) (hpb : isPure b = true) :
    FactRel G PF Γ
      (.App (.App (.App (.App (.App (.App sel (.App valueDataFn v)) c) m) l) i) b)
      (retainEvalTraceFree base Γ (.App valueDataFn v) m) := by
  intro env tm hG hd hfresh hk hsc hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfm : freshIn env m = true := hfresh.1.1.1.2
  have hfd : freshIn env (.App valueDataFn v) = true := by
    simpa [freshIn] using hfresh.1.1.1.1.1.2
  obtain ⟨t1, tb, ht1, htb, rfl⟩ := lowerTotalExpr_app_some hlow
  obtain ⟨t2, ti, ht2, hti, rfl⟩ := lowerTotalExpr_app_some ht1
  obtain ⟨t3, tl, ht3, htl, rfl⟩ := lowerTotalExpr_app_some ht2
  obtain ⟨t4, tm', ht4, htm, rfl⟩ := lowerTotalExpr_app_some ht3
  obtain ⟨t5, tc, ht5, htc, rfl⟩ := lowerTotalExpr_app_some ht4
  obtain ⟨tsel, td, htsel, htd, rfl⟩ := lowerTotalExpr_app_some ht5
  obtain ⟨tvd, tv, htvd, htv, htd_eq⟩ := lowerTotalExpr_app_some htd
  have htd_cp := htd
  rw [htd_eq] at htd
  have hpre : ∀ (π : Stack) (ρ : CekEnv),
      FactsHold PF Γ env ρ →
      Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel td) tc) tm') tl) ti) tb))
        (.compute (.funV (.VBuiltin .ChooseData []
          (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
          .arg tc ρ :: .arg tm' ρ :: .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) ρ td) := by
    intro π ρ hF
    have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
    refine reaches_trans (reaches_of_steps 6 rfl) ?_
    refine reaches_trans (halts_on_stack hsel_halts _) ?_
    exact reaches_of_steps 1 rfl
  have hval_is_map : ∀ {ρ wd}, FactsHold PF Γ env ρ → Halts ρ td wd →
      ∃ mp, wd = .VCon (.Data (.Map mp)) := by
    intro ρ wd hF hwd
    rw [htd_eq] at hwd
    obtain ⟨wvd, wv, hwvd, hwv, rest⟩ := halts_apply hwd
    have hwvd' := resolveHead_forced_halts 64 Γ valueDataFn hvd rfl (hF.mono PF_produces) hd htvd
    obtain rfl := halts_unique hwvd hwvd'
    obtain ⟨entries, rfl⟩ :=
      knownWellFormedValueLocal_sound PF_produces 64 Γ v hwf hF hd htv hwv
    rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres⟩
    · cases imp
    · cases heq
      rcases hres with ⟨_, ht, _⟩ | ⟨_, heval⟩
      · cases ht
      · exact evalBuiltin_valueData_map heval
  have hafter : ∀ {ρ π vc vm vl vi vb wd},
      Halts ρ tc vc → Halts ρ tm' vm → Halts ρ tl vl → Halts ρ ti vi → Halts ρ tb vb →
      (∃ mp, wd = .VCon (.Data (.Map mp))) →
      Reaches
        (.ret (.funV (.VBuiltin .ChooseData []
          (.more .argV (.more .argV (.more .argV (.more .argV (.more .argV (.one .argV))))))) ::
          .arg tc ρ :: .arg tm' ρ :: .arg tl ρ :: .arg ti ρ :: .arg tb ρ :: π) wd)
        (.ret π vm) := by
    rintro ρ π vc vm vl vi vb wd hvc hvm hvl hvi hvb ⟨mp, rfl⟩
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvc _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hvm _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hvl _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hvi _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack hvb _) ?_
    exact ⟨1, rfl⟩
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨tm', htm, ?_⟩
    intro ρ π henv hlen hπ hF
    have hws := wellSized_of_wellFormed henv
    obtain ⟨wd, hwd⟩ := totalWithFacts_sound PF_hP 64 Γ (.App valueDataFn v) htotal.1 hF hd
      hfd hws htd_cp
    obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
    obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm' env ρ (Purity.isPure_expandFix m hpm) htm hws
    obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
    obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
    obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Apply (.Apply (.Apply (.Apply tsel td) tc) tm') tl) ti) tb))
        (.ret π vm) :=
      reaches_trans (hpre π ρ hF)
        (reaches_trans (halts_on_stack hwd _)
          (hafter hvc hvm hvl hvi hvb (hval_is_map hF hwd)))
    exact obsRefines_of_reaches hsrc (Purity.compute_to_ret_from_halt ρ tm' vm π hvm)
      (obsRefines_refl _)
  · let unused : VarId := {
      uid := max base (max (maxUidExpr (.App valueDataFn v)) (maxUidExpr m) + 1)
      origin := .gen
      hint := "evaluated" }
    have hunused_m : (freeVars m).contains unused = false := by
      apply maxUidExpr_fresh; simp [unused]; omega
    have htm_shift : lowerTotalExpr (unused :: env) m = some (renameTerm (shiftRename 1) tm') := by
      rw [MIR.lowerTotalExpr_prepend_unused env unused m hunused_m, htm]; rfl
    refine ⟨.Apply (.Lam 0 (renameTerm (shiftRename 1) tm')) td, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htd_cp, htm_shift]; rfl
    · intro ρ π henv hlen hπ hF
      have hws := wellSized_of_wellFormed henv
      obtain ⟨vc, hvc⟩ := Purity.isPure_halts (expandFix c) tc env ρ (Purity.isPure_expandFix c hpc) htc hws
      obtain ⟨vm, hvm⟩ := Purity.isPure_halts (expandFix m) tm' env ρ (Purity.isPure_expandFix m hpm) htm hws
      obtain ⟨vl, hvl⟩ := Purity.isPure_halts (expandFix l) tl env ρ (Purity.isPure_expandFix l hpl) htl hws
      obtain ⟨vi, hvi⟩ := Purity.isPure_halts (expandFix i) ti env ρ (Purity.isPure_expandFix i hpi) hti hws
      obtain ⟨vb, hvb⟩ := Purity.isPure_halts (expandFix b) tb env ρ (Purity.isPure_expandFix b hpb) htb hws
      have hclosedM := MIR.lowerTotalExpr_closedAt htm
      refine obsRefines_of_reaches (hpre π ρ hF) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro wd hwd
      have hsrc := hafter (π := π) hvc hvm hvl hvi hvb (hval_is_map hF hwd)
      have htgt : Reaches (.ret (.funV (.VLam (renameTerm (shiftRename 1) tm') ρ) :: π) wd)
          (.compute π (ρ.extend wd) (renameTerm (shiftRename 1) tm')) := ⟨1, rfl⟩
      refine obsRefines_of_reaches hsrc htgt ?_
      exact obsRefines_trans
        (obsRefines_of_reaches (reaches_refl _)
          (Purity.compute_to_ret_from_halt ρ tm' vm π hvm) (obsRefines_refl _))
        (obsEq_shift wd henv hπ hclosedM).1

theorem chooseDataRewrite_factRel (base : Nat) {G : VarId → Prop}
    (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (chooseDataRewrite base Γ e) := by
  unfold chooseDataRewrite
  split
  · rename_i sel d c m l i b
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hcond
      obtain ⟨⟨hsel, hpc, hpm, hpl, hpi, hpb⟩, _⟩ := hcond
      have hsel' := beq_force_chooseData hsel
      split
      · exact chooseData_lit_factRel hsel' hpc hpm hpl hpi hpb
      · rename_i vdFn v
        split
        · rename_i hcond2
          simp only [Bool.and_eq_true] at hcond2
          exact chooseData_valueData_factRel base hsel' (beq_valueData hcond2.1) hcond2.2
            hpc hpm hpl hpi hpb
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rule 3: `ChooseUnit u () ⟶ u` -/

theorem chooseUnitRewrite_factRel {G : VarId → Prop}
    (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (chooseUnitRewrite Γ e) := by
  unfold chooseUnitRewrite
  split
  · rename_i sel u
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hsel := beq_force_chooseUnit hcond.1
      have hunit := hcond.2
      intro env t hG hd hfresh hk hsc hlow
      obtain ⟨t1, tunit, ht1, htunit, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨tsel, tu, htsel, htu, rfl⟩ := lowerTotalExpr_app_some ht1
      rw [lowerTotalExpr_lit] at htunit; cases htunit
      refine ⟨tu, htu, ?_⟩
      intro ρ π henv hlen hπ hF
      have hsel_halts := resolveHead_forced_halts 64 Γ sel hsel rfl (hF.mono PF_produces) hd htsel
      refine obsRefines_of_reaches
        (s₁' := .compute (.funV (.VBuiltin .ChooseUnit [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Unit, .AtomicType .TypeUnit)) ρ :: π) ρ tu)
        (s₂' := .compute π ρ tu)
        ?_ (reaches_refl _) ?_
      · refine reaches_trans (reaches_of_steps 2 rfl) ?_
        refine reaches_trans (halts_on_stack hsel_halts _) ?_
        exact reaches_of_steps 1 rfl
      · refine obsRefines_of_continuation ?_
        intro vu hvu
        have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
          PF_produces 64 Γ u hunit hF hd htu hvu
        subst hu_unit
        exact obsRefines_of_reaches ⟨4, rfl⟩ (reaches_refl _) (obsRefines_refl _)
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Rules 4 & 5: `Case u [()] ⟶ u` and invalid constructor-count `Case` -/

theorem caseChoiceRewrite_factRel {G : VarId → Prop}
    (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel G PF Γ e (caseChoiceRewrite Γ e) := by
  unfold caseChoiceRewrite
  split
  · rename_i u
    split
    · rename_i hunit
      intro env t hG hd hfresh hk hsc hlow
      obtain ⟨tu, talts, htu, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      rw [MIR.lowerTotalExprList_cons, lowerTotalExpr_lit, MIR.lowerTotalExprList_nil] at htalts
      cases htalts
      refine ⟨tu, htu, ?_⟩
      intro ρ π henv hlen hπ hF
      refine obsRefines_of_reaches (reaches_of_steps 1 rfl) (reaches_refl _) ?_
      refine obsRefines_of_continuation ?_
      intro vu hvu
      have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
        PF_produces 64 Γ u hunit hF hd htu hvu
      subst hu_unit
      exact obsRefines_of_reaches ⟨2, by simp [steps, step, constToTagAndFields]⟩
        (reaches_refl _) (obsRefines_refl _)
    · exact FactRel.refl _ _ _ _
  · next scrut alts _ =>
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨htotal, _⟩, hk_cond⟩ := hcond
      intro env t hG hd hfresh hk hsc hlow
      simp only [freshIn, Bool.and_eq_true] at hfresh
      obtain ⟨ts, talts, hts, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      have hlen_alts := lowerTotalExprList_length htalts
      refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
      intro ρ π henv hlenρ hπ hF
      have hws := wellSized_of_wellFormed henv
      obtain ⟨v, hv⟩ := totalWithFacts_sound PF_hP 64 Γ scrut htotal hF hd hfresh.1 hws hts
      have hsrc : Reaches (.compute π ρ (.Case ts talts)) .error := by
        refine reaches_trans (reaches_of_steps 1 rfl) ?_
        refine reaches_trans (halts_on_stack hv _) ?_
        rcases hk_cond with (⟨hb, hgt⟩ | ⟨hu, hgt⟩) | ⟨hp, hgt⟩
        · obtain ⟨b, rfl⟩ := knownBoolean_sound PF_hP 64 Γ scrut hb hF hd hfresh.1 hts hv
          refine ⟨1, ?_⟩
          cases b <;> simp [steps, step, constToTagAndFields, hlen_alts, hgt]
        · have hu_unit := Moist.Verified.ShapeFacts.BitwiseArrayValue.knownUnit_sound
            PF_produces 64 Γ scrut hu hF hd hts hv
          subst hu_unit
          exact ⟨1, by simp [steps, step, constToTagAndFields, hlen_alts, hgt]⟩
        · obtain ⟨i, fs, rfl⟩ := constructorPair_sound PF_produces 64 Γ scrut hp hF hd hts hv
          exact ⟨1, by simp [steps, step, constToTagAndFields, hlen_alts, hgt]⟩
      exact obsRefines_of_errors hsrc ⟨1, rfl⟩
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

/-! ## Freshness preservation -/

theorem chooseListRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (chooseListRewrite base Γ x) = true := by
  unfold chooseListRewrite
  split
  · split
    · have hx' := hx
      simp only [freshIn, Bool.and_eq_true] at hx'
      obtain ⟨⟨⟨_, hfxs⟩, hfe⟩, hfn⟩ := hx'
      split
      · cases ‹List Const› <;> simp_all
      · split
        · exact retainEvalTraceFree_fresh hG
            (by simp only [freshIn, Bool.and_eq_true] at hfxs; exact hfxs.1.2)
            (retainEvalTraceFree_fresh hG
              (by simp only [freshIn, Bool.and_eq_true] at hfxs; exact hfxs.2) hfn)
        · split
          · rw [freshIn, freshIn, freshInList, freshInList, freshInList]
            simp [hfxs, hfn, hfe, freshIn]
          · exact hx
      · split
        · exact retainEvalTraceFree_fresh hG
            (by simp only [freshIn, Bool.and_eq_true] at hfxs; exact hfxs.2) hfe
        · split
          · rw [freshIn, freshIn, freshInList, freshInList, freshInList]
            simp [hfxs, hfn, hfe, freshIn]
          · exact hx
      · split
        · rw [freshIn, freshIn, freshInList, freshInList, freshInList]
          simp [hfxs, hfn, hfe, freshIn]
        · exact hx
    · exact hx
  · exact hx

theorem chooseDataRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (chooseDataRewrite base Γ x) = true := by
  unfold chooseDataRewrite
  split
  · split
    · have hx' := hx
      simp only [freshIn, Bool.and_eq_true] at hx'
      obtain ⟨⟨⟨⟨⟨⟨_, hfd⟩, hfc⟩, hfm⟩, hfl⟩, hfi⟩, hfb⟩ := hx'
      split
      · rename_i datum _
        cases datum <;> assumption
      · split
        · exact retainEvalTraceFree_fresh hG hfd hfm
        · exact hx
      · exact hx
    · exact hx
  · exact hx

omit sv in
theorem chooseUnitRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hx : freshIn env x = true) :
    freshIn env (chooseUnitRewrite Γ x) = true := by
  unfold chooseUnitRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1.2
    · exact hx
  · exact hx

omit sv in
theorem caseChoiceRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hx : freshIn env x = true) :
    freshIn env (caseChoiceRewrite Γ x) = true := by
  unfold caseChoiceRewrite
  split
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx; exact hx.1
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · exact hx

theorem controlChoiceAppRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (controlChoiceAppRewrite base Γ x) = true :=
  chooseUnitRewrite_fresh (chooseDataRewrite_fresh hG (chooseListRewrite_fresh hG hx))

theorem controlChoiceAppRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (e : Expr) :
    FactRel (GenSafe base) PF Γ e (controlChoiceAppRewrite base Γ e) := by
  unfold controlChoiceAppRewrite
  exact ((chooseListRewrite_factRel base Γ e).trans
    (chooseDataRewrite_factRel base Γ _) (fun _ hG hf => chooseListRewrite_fresh hG hf)).trans
    (chooseUnitRewrite_factRel Γ _)
    (fun _ hG hf => chooseDataRewrite_fresh hG (chooseListRewrite_fresh hG hf))

omit sv in
theorem controlChoiceBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (controlChoiceWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (controlChoiceWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (controlChoiceBindings base Γ bindings).1
          (controlChoiceWalk base (controlChoiceBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [controlChoiceBindings]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [controlChoiceBindings]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      controlChoiceBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, controlChoiceWalk base Γ r) :: Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩
termination_by bindings => exprSizeBinds bindings + 1
decreasing_by
  all_goals first
    | (simp only [exprSizeBinds]; omega)
    | (simp only [exprSizeBinds]; have := exprSize_pos r; omega)

theorem controlChoiceWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId),
      (∀ y ∈ env, GenSafe base y) → maxUidExpr e < base →
      freshIn env e = true → freshIn env (controlChoiceWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    have hbinds := controlChoiceBindings_fresh base body
      (fun Γ' env' hG' hf' => controlChoiceWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => controlChoiceWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, controlChoiceWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, controlChoiceWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    apply controlChoiceAppRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨controlChoiceWalk_fresh base f Γ env hG (by omega) hf.1,
      controlChoiceWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact controlChoiceWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact controlChoiceWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact controlChoiceWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    apply caseChoiceRewrite_fresh
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨controlChoiceWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact controlChoiceWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [controlChoiceWalk]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [controlChoiceWalk]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [controlChoiceWalk]; exact hf
  | .Error, _, _, _, _, hf => by rw [controlChoiceWalk]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `FactRel` soundness -/

theorem controlChoiceBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (controlChoiceWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (controlChoiceWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (controlChoiceWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (controlChoiceWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (controlChoiceBindings base Γ bindings).1
            (controlChoiceWalk base (controlChoiceBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [controlChoiceBindings]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [controlChoiceBindings]
    simp only []
    have ih := controlChoiceBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, controlChoiceWalk base Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (controlChoiceWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem controlChoiceWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (controlChoiceWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    have hbinds := controlChoiceBindings_factRel base body
      (fun Γ' => controlChoiceWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => controlChoiceWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => controlChoiceWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => controlChoiceWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    intro env t hG hd hfresh hk hs hlow
    rw [controlChoiceWalk]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    simp only [maxUidExpr] at hmax
    exact (controlChoiceWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
      env t hG hd hfresh hk hs hlow
  | .Fix f b, Γ, hmax => by
    intro env t hG hd hfresh hk hs hlow
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [controlChoiceWalk]
      have hfresh' := hfresh
      simp only [freshIn, Bool.and_eq_true] at hfresh'
      have hf_none := find?_none_of_unbound hk hfresh'.1
      have hx_env : (envLookupT env x).isNone = true := by
        have hfx := hfresh'.2.1
        rw [envLookupT_cons] at hfx
        split at hfx
        · cases hfx
        · simpa using hfx
      have hx_none := find?_none_of_unbound hk hx_env
      rw [envCleared_eq_of_find?_none hf_none, envCleared_eq_of_find?_none hx_none]
      simp only [maxUidExpr] at hmax
      exact (controlChoiceWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp)) env t hG hd hfresh hk hs hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    refine ((controlChoiceWalk_factRel base f Γ (by omega)).app
      (controlChoiceWalk_factRel base a Γ (by omega))).trans
      (controlChoiceAppRewrite_factRel base Γ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨controlChoiceWalk_fresh base f Γ env hG (by omega) hf.1,
      controlChoiceWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    exact (controlChoiceWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    exact (controlChoiceWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      controlChoiceWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [controlChoiceWalk]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (controlChoiceWalk base Γ c) :=
      fun c hc => controlChoiceWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    refine (FactRel.case (controlChoiceWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)).trans (caseChoiceRewrite_factRel Γ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨controlChoiceWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact controlChoiceWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _ => by rw [controlChoiceWalk]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [controlChoiceWalk]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [controlChoiceWalk]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [controlChoiceWalk]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (subst_vars; have := exprSize_lt_of_mem ‹_›; simp only [exprSize]; omega)
    | (subst_vars; have := exprSizeBinds_mem_lt ‹_›; simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ControlChoiceAlgebra

namespace Moist.Verified.ControlChoiceAlgebra

open Moist.MIR Moist.MIR.Advanced Moist.Verified Moist.Verified.ShapeFacts
open Moist.Verified.MIR (MIRCtxRefines mirCtxRefines_trans)
open Moist.Verified.ShapeFacts.ControlChoiceAlgebra

/-- W2-M11 (`simplifyControlChoice`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyControlChoice_refines (e : Expr) :
    MIRCtxRefines e (simplifyControlChoice e) := by
  unfold simplifyControlChoice
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (controlChoiceWalk_factRel _ _ [] (by omega))
  · exact Moist.Verified.MIR.Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ControlChoiceAlgebra
