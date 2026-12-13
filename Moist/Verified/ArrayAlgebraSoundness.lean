import Lean
import Moist.MIR.Optimize.Advanced.ArrayAlgebra
import Moist.Verified.ByteListAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Array & `ListToArray` Algebraic Simplifications (`simplifyArrayAlgebra`)

Proves `Moist.Verified.ArrayAlgebra.simplifyArrayAlgebra_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyArrayAlgebra e)`
for every `SemVariant` (`C` and `E`):

1. Soundness of local shape and length-bound predicates (`knownUnit`, `knownArray`,
   `knownBoundedList`, `knownBoundedArray`).
2. `FactRel` soundness for all 7 algebraic rewrites (`LengthOfArray` on `ConstArray`,
   `IndexArray` on `ConstArray`, `LengthOfArray (ListToArray (MkCons h t))`,
   `LengthOfArray (ListToArray (MkNilData/MkNilPairData u))`,
   `IndexArray (ListToArray (MkCons h t)) 0`, `IndexArray (ListToArray (MkCons h t)) k`,
   and `LessThanInteger (LengthOfArray arr) 0` / `LessThanEqualsInteger 0 (LengthOfArray arr)`).
3. Freshness preservation (`arrayAlgebraWalk_fresh`), `FactRel` for `arrayAlgebraWalk`,
   and top-level `simplifyArrayAlgebra_refines`.
-/

namespace Moist.Verified.ShapeFacts.ArrayAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ArrayAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree mkConsCompatible)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (mkCons_compat_sound mkCons_compat_eval retainEvalTraceFree_fresh
   ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)

/-! ## Small helpers -/

omit sv in
private theorem maxArrayBound_eq : maxArrayBound = 2 ^ 64 := by
  unfold maxArrayBound; rfl

omit sv in
private theorem maxArrayTailBound_eq : maxArrayTailBound = 2 ^ 64 - 2 := by
  unfold maxArrayTailBound; rfl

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
private theorem lowerTotalExpr_unary_builtin {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Builtin b) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Builtin b) te := by
  obtain ⟨tb, te, htb, hte, rfl⟩ := lowerTotalExpr_app_some h
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
private theorem lowerTotalExpr_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Builtin b) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Builtin b) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, t₁, htb, ht₁, rfl⟩ := lowerTotalExpr_app_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem lowerTotalExpr_forced1_unary {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Builtin b)) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Force (.Builtin b)) te := by
  obtain ⟨tf, te, htf, hte, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
private theorem lowerTotalExpr_forced1_binary {env : List VarId} {b : BuiltinFun}
    {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Force (.Builtin b)) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Force (.Builtin b)) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, ht₁, rfl⟩ := lowerTotalExpr_forced1_unary htf
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem beq_listToArray {x : Expr} (h : (x == Expr.Force (.Builtin .ListToArray)) = true) :
    x = .Force (.Builtin .ListToArray) := by
  cases x with
  | Force e =>
    cases e with
    | Builtin b =>
      have : (b == BuiltinFun.ListToArray) = true := h
      cases b <;> first | rfl | cases this
    | _ => cases h
  | _ => cases h

/-! ## Value predicates and predicate soundness -/

def UnitValue (v : CekValue) : Prop := v = .VCon .Unit

def ArrayValue (v : CekValue) : Prop :=
  ∃ elemTy items, v = .VCon (.ConstArray elemTy items)

def BoundedListValue (maxLen : Nat) (v : CekValue) : Prop :=
  ∃ elemTy items, v = .VCon (.ConstList elemTy items) ∧ items.length < maxLen

def BoundedArrayValue (maxLen : Nat) (v : CekValue) : Prop :=
  ∃ elemTy items, v = .VCon (.ConstArray elemTy items) ∧ items.length < maxLen

theorem knownUnit_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownUnit n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → UnitValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownUnit] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownUnit] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [knownUnit] at h
      rfl
    | Case _ alts =>
      simp only [knownUnit, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result UnitValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hwu := ih Γ a (hall a ha) hfacts hd hlowa hw
      rw [UnitValue] at hwu; subst hwu
      exact ⟨.Unit, rfl, rfl⟩
    | _ => simp [knownUnit] at h

theorem knownArray_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownArray n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → ArrayValue v := by
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [knownArray] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownArray] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> (try cases ty) <;> simp [knownArray] at h
      rename_i op; cases op <;> simp at h
      exact ⟨_, _, rfl⟩
    | App f _ =>
      simp only [knownArray] at h
      have hres := beq_listToArray h
      obtain ⟨tf, _, htf, _, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, _, hwf, _, rest⟩ := halts_apply hv
      have hp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.ListToArray, .one .argV) := by
        rw [hres]; rfl
      have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
      obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
      obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
      rw [show valueArity (expectedArgs .ListToArray) = 1 from rfl] at hlen
      rw [← hcs] at hlen
      rcases cs with _ | ⟨x, _ | rest'⟩ <;> simp at hlen
      cases x with
      | ConstList _ _ => cases hc; exact ⟨_, _, rfl⟩
      | _ => cases hc
    | Case _ alts =>
      simp only [knownArray, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result ArrayValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨ty, items, rfl⟩ := ih Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨ty, items, rfl⟩⟩
    | _ => simp [knownArray] at h

theorem knownBoundedList_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n maxLen : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownBoundedList n maxLen Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedListValue maxLen v := by
  intro n
  induction n with
  | zero => intro maxLen Γ e env ρ t v h; simp [knownBoundedList] at h
  | succ n ih =>
    intro maxLen Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownBoundedList] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih maxLen Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [knownBoundedList] at h
      exact ⟨_, _, rfl, h⟩
    | App f a =>
      simp only [knownBoundedList] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      cases hres : resolveHead n Γ f with
      | Builtin b =>
        rw [hres] at h
        have hnil : b = .MkNilData ∨ b = .MkNilPairData := by
          cases b <;> first | exact .inl rfl | exact .inr rfl | cases h
        rcases hnil with rfl | rfl
        · have hmax : 0 < maxLen := by simpa using h
          have hp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.MkNilData, .one .argV) := by
            rw [hres]; rfl
          have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [show valueArity (expectedArgs .MkNilData) = 1 from rfl] at hlen
          rw [← hcs] at hlen
          rcases cs with _ | ⟨x, _ | rest'⟩ <;> simp at hlen
          cases x with
          | Unit => cases hc; exact ⟨_, [], rfl, hmax⟩
          | _ => cases hc
        · have hmax : 0 < maxLen := by simpa using h
          have hp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.MkNilPairData, .one .argV) := by
            rw [hres]; rfl
          have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [show valueArity (expectedArgs .MkNilPairData) = 1 from rfl] at hlen
          rw [← hcs] at hlen
          rcases cs with _ | ⟨x, _ | rest'⟩ <;> simp at hlen
          cases x with
          | Unit => cases hc; exact ⟨_, [], rfl, hmax⟩
          | _ => cases hc
      | App f1 a1 =>
        rw [hres] at h
        cases f1 with
        | Force f2 =>
          cases f2 with
          | Builtin b =>
            have hb : b = .MkCons := by cases b <;> first | rfl | cases h
            subst hb
            dsimp only at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hmax, ht⟩ := h
            have hp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.MkCons, .one .argV) := by
              rw [hres]; rfl
            have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
            obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
            obtain ⟨ty_a, items, rfl, hlen_a⟩ := ih (maxLen - 1) Γ a ht hfacts hd hta hwa
            cases harg : args with
            | nil =>
              rw [show valueArity (expectedArgs .MkCons) = 2 from rfl, harg] at hlen
              simp at hlen
            | cons wh rest' =>
              cases rest' with
              | cons _ _ =>
                rw [show valueArity (expectedArgs .MkCons) = 2 from rfl, harg] at hlen
                simp at hlen
              | nil =>
                rw [harg] at heval
                cases wh with
                | VCon ch =>
                  rw [show [CekValue.VCon (.ConstList ty_a items), CekValue.VCon ch] =
                      [Const.ConstList ty_a items, ch].map CekValue.VCon from rfl,
                    evalBuiltin_consts _ _ rfl] at heval
                  dsimp [evalBuiltinConst] at heval
                  split at heval
                  · cases heval
                    exact ⟨ty_a, ch :: items, rfl, by simp; omega⟩
                  · cases heval
                | VLam _ _ | VDelay _ _ | VConstr _ _ | VBuiltin _ _ _ =>
                  simp [evalBuiltin, evalBuiltinPassThrough, extractConsts] at heval
          | _ => simp at h
        | _ => simp at h
      | _ => rw [hres] at h; simp at h
    | Case _ alts =>
      simp only [knownBoundedList, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedListValue maxLen) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨ty, items, rfl, hlen⟩ := ih maxLen Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨ty, items, rfl, hlen⟩⟩
    | _ => simp [knownBoundedList] at h

theorem knownBoundedArray_sound {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v) :
    ∀ (n maxLen : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      knownBoundedArray n maxLen Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v → BoundedArrayValue maxLen v := by
  intro n
  induction n with
  | zero => intro maxLen Γ e env ρ t v h; simp [knownBoundedArray] at h
  | succ n ih =>
    intro maxLen Γ e env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [knownBoundedArray] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := hP _ _ _ _ hp
        exact ih maxLen Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> (try cases ty) <;> simp [knownBoundedArray] at h
      rename_i op; cases op <;> simp at h
      exact ⟨_, _, rfl, h⟩
    | App f a =>
      simp only [knownBoundedArray, Bool.and_eq_true] at h
      obtain ⟨hf, ha⟩ := h
      have hres := beq_listToArray hf
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      have hp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.ListToArray, .one .argV) := by
        rw [hres]; rfl
      have hstate := resolveHead_protocol hP n Γ f hp hfacts hd htf hwf
      obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
      obtain ⟨ty, items, rfl, hlen_a⟩ := knownBoundedList_sound hP n maxLen Γ a ha hfacts hd hta hwa
      cases harg : args with
      | cons _ _ =>
        rw [show valueArity (expectedArgs .ListToArray) = 1 from rfl, harg] at hlen
        simp at hlen
      | nil =>
        rw [harg] at heval
        rw [show [CekValue.VCon (.ConstList ty items)] = [Const.ConstList ty items].map CekValue.VCon from rfl,
          evalBuiltin_consts _ _ rfl] at heval
        dsimp [evalBuiltinConst] at heval
        cases heval
        exact ⟨ty, items, rfl, hlen_a⟩
    | Case _ alts =>
      simp only [knownBoundedArray, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨_, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result (BoundedArrayValue maxLen) hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      obtain ⟨ty, items, rfl, hlen⟩ := ih maxLen Γ a (hall a ha) hfacts hd hlowa hw
      exact ⟨_, rfl, ⟨ty, items, rfl, hlen⟩⟩
    | _ => simp [knownBoundedArray] at h

/-! ## Builtin evaluation lemmas -/

theorem eval_listToArray (ty : BuiltinType) (l : List Const) :
    evalBuiltin .ListToArray [.VCon (.ConstList ty l)] = some (.VCon (.ConstArray ty l)) := by
  rw [show [CekValue.VCon (.ConstList ty l)] = [Const.ConstList ty l].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_lengthOfArray (ty : BuiltinType) (l : List Const) :
    evalBuiltin .LengthOfArray [.VCon (.ConstArray ty l)] =
      some (.VCon (.Integer (Int.ofNat l.length))) := by
  rw [show [CekValue.VCon (.ConstArray ty l)] = [Const.ConstArray ty l].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem eval_indexArray_some (ty : BuiltinType) (l : List Const) (i : Int) (c : Const)
    (hi0 : 0 ≤ i) (hi64 : int64Ok i = true) (hget : l[i.toNat]? = some c) :
    evalBuiltin .IndexArray [.VCon (.Integer i), .VCon (.ConstArray ty l)] = some (.VCon c) := by
  rw [show [CekValue.VCon (.Integer i), .VCon (.ConstArray ty l)] =
      [Const.Integer i, .ConstArray ty l].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  rw [if_pos (by simp [hi64, hi0]), hget]
  rfl

theorem eval_indexArray_none (ty : BuiltinType) (l : List Const) (i : Int)
    (hget : l[i.toNat]? = none) :
    evalBuiltin .IndexArray [.VCon (.Integer i), .VCon (.ConstArray ty l)] = none := by
  rw [show [CekValue.VCon (.Integer i), .VCon (.ConstArray ty l)] =
      [Const.Integer i, .ConstArray ty l].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  split <;> simp [hget]

theorem eval_addInteger_one (n : Nat) (hn : n < 2 ^ 64) :
    evalBuiltin .AddInteger [.VCon (.Integer (Int.ofNat n)), .VCon (.Integer 1)] =
      some (.VCon (.Integer (Int.ofNat (n + 1)))) := by
  rw [show [CekValue.VCon (.Integer (Int.ofNat n)), .VCon (.Integer 1)] =
      [Const.Integer (Int.ofNat n), .Integer 1].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have h1 : cIntegerOk sv 1 = true := cIntegerOk_of_natAbs_lt sv 1 (by decide)
  have hn_ok : cIntegerOk sv (Int.ofNat n) = true :=
    cIntegerOk_of_natAbs_lt sv (Int.ofNat n) (by rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact hn)
  rw [Int.ofNat_eq_natCast] at hn_ok
  rw [if_pos (by simp [h1, hn_ok])]
  simp [Int.add_comm]

theorem eval_lessThan_nonneg_zero {k : Nat} (hk : k < 2 ^ 64) :
    evalBuiltin .LessThanInteger [.VCon (.Integer 0), .VCon (.Integer (Int.ofNat k))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer 0), .VCon (.Integer (Int.ofNat k))] =
      [Const.Integer 0, .Integer (Int.ofNat k)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hk_ok : cIntegerOk sv (Int.ofNat k) = true :=
    cIntegerOk_of_natAbs_lt sv (Int.ofNat k) (by rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact hk)
  rw [Int.ofNat_eq_natCast] at hk_ok
  rw [if_pos (by simp [hk_ok, h0])]
  have hnotlt : ¬ ((k : Int) < 0) := by omega
  simp [hnotlt]

theorem eval_lessThanEquals_zero_nonneg {k : Nat} (hk : k < 2 ^ 64) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer (Int.ofNat k)), .VCon (.Integer 0)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Integer (Int.ofNat k)), .VCon (.Integer 0)] =
      [Const.Integer (Int.ofNat k), .Integer 0].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have h0 : cIntegerOk sv 0 = true := cIntegerOk_of_natAbs_lt sv 0 (by decide)
  have hk_ok : cIntegerOk sv (Int.ofNat k) = true :=
    cIntegerOk_of_natAbs_lt sv (Int.ofNat k) (by rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact hk)
  rw [Int.ofNat_eq_natCast] at hk_ok
  rw [if_pos (by simp [hk_ok, h0])]
  have hle : (0 : Int) ≤ (k : Int) := by omega
  simp [hle]

/-! ## `FactRel` soundness for all 7 algebraic rules -/

/-- Rule 1: `LengthOfArray (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy')))`
    ⟶ `.Lit (.Integer items.length, .AtomicType .TypeInteger)`. -/
theorem lengthOfArray_constArray_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (elemTy elemTy' : BuiltinType) (items : List Const) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .LengthOfArray))
        (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy'))))
      (.Lit (.Integer (Int.ofNat items.length), .AtomicType .TypeInteger)) := by
  intro env tm _ _ _ _ _ hlow
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  rw [lowerTotalExpr_lit] at hta; cases hta
  refine ⟨.Constant (.Integer (Int.ofNat items.length), .AtomicType .TypeInteger),
    lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ _
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .LengthOfArray))
        (.Constant (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy')))))
      (.ret π (.VCon (.Integer (Int.ofNat items.length)))) :=
    reaches_trans (reaches_of_steps 5 rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
        (ret_builtin_final rfl rfl (eval_lengthOfArray elemTy items)))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 2: `IndexArray (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy'))) (.Lit (.Integer i, .AtomicType .TypeInteger))`
    ⟶ `.Lit (c, elemTy)` when `int64Ok i && 0 ≤ i` and `items[i.toNat]? = some c`. -/
theorem indexArray_constArray_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (elemTy elemTy' : BuiltinType) (items : List Const) (i : Int) (c : Const)
    (hi64 : int64Ok i = true) (hi0 : 0 ≤ i) (hget : items[i.toNat]? = some c) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .IndexArray))
        (.Lit (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy'))))
        (.Lit (.Integer i, .AtomicType .TypeInteger)))
      (.Lit (c, elemTy)) := by
  intro env tm _ _ _ _ _ hlow
  obtain ⟨ta, ti, hta, hti, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at hta hti
  cases hta; cases hti
  refine ⟨.Constant (c, elemTy), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ _
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .IndexArray))
        (.Constant (.ConstArray elemTy items, .TypeOperator (.TypeArray elemTy'))))
        (.Constant (.Integer i, .AtomicType .TypeInteger))))
      (.ret π (.VCon c)) :=
    reaches_trans (reaches_of_steps 6 rfl)
      (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
        (reaches_trans (ret_builtin_partial_arg rfl rfl)
          (reaches_trans (halts_on_stack (halts_constant_of _ _) _)
            (ret_builtin_final rfl rfl (eval_indexArray_some elemTy items i c hi0 hi64 hget)))))
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3: `LengthOfArray (ListToArray (MkCons h t))`
    ⟶ `AddInteger 1 (LengthOfArray (ListToArray t))`
    when `mkConsCompatible Γ h t`, `knownBoundedList 64 maxArrayTailBound Γ t`, and `totalWithFacts 64 Γ h`. -/
theorem lengthOfArray_listToArray_mkCons_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {h t : Expr} (hcompat : mkConsCompatible Γ h t = true)
    (hbound : knownBoundedList 64 maxArrayTailBound Γ t = true)
    (htotal : totalWithFacts 64 Γ h = true) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .LengthOfArray))
        (.App (.Force (.Builtin .ListToArray))
          (.App (.App (.Force (.Builtin .MkCons)) h) t)))
      (.App (.App (.Builtin .AddInteger) (.Lit (.Integer 1, .AtomicType .TypeInteger)))
        (.App (.Force (.Builtin .LengthOfArray))
          (.App (.Force (.Builtin .ListToArray)) t))) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.2.2.1.2
  have hft : freshIn env t = true := hfresh.2.2.2
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  obtain ⟨tcons, htcons, rfl⟩ := lowerTotalExpr_forced1_unary htarr
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  let rhsTerm : Term :=
    .Apply (.Apply (.Builtin .AddInteger) (.Constant (.Integer 1, .AtomicType .TypeInteger)))
      (.Apply (.Force (.Builtin .LengthOfArray)) (.Apply (.Force (.Builtin .ListToArray)) tt))
  refine ⟨rhsTerm, ?_, ?_⟩
  · simp [rhsTerm, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
      lowerTotalExpr_lit, htt]
  · intro ρ π henv _ _ hF
    obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h htotal hF hd hfh
      (wellSized_of_wellFormed henv) hth
    have hL : Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .LengthOfArray))
          (.Apply (.Force (.Builtin .ListToArray))
            (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt))))
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfArray [] (.one .argV)) :: π) ρ tt) := by
      refine reaches_trans (reaches_of_steps 16 rfl) ?_
      refine reaches_trans (halts_on_stack hvh _) ?_
      exact reaches_of_steps 2 rfl
    have hR : Reaches (.compute π ρ rhsTerm)
        (.compute (.funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfArray [] (.one .argV)) ::
          .funV (.VBuiltin .AddInteger [.VCon (.Integer 1)] (.one .argV)) :: π) ρ tt) := by
      refine reaches_trans (reaches_of_steps 4 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact reaches_of_steps 10 rfl
    refine obsRefines_of_reaches hL hR ?_
    refine obsRefines_of_continuation ?_
    intro vt hvt
    obtain ⟨tyb, items, hvt_eq, hlen_items⟩ :=
      knownBoundedList_sound PF_produces 64 maxArrayTailBound Γ t hbound hF hd htt hvt
    obtain ⟨ty, x, xs, hcons, _, hxs⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
    have hitems_eq : xs = items ∧ ty = tyb := by
      rw [hvt_eq] at hxs; cases hxs; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hitems_eq
    have hxs_lt : xs.length < 2 ^ 64 := by
      rw [maxArrayTailBound_eq] at hlen_items; omega
    have hfinL : Reaches
        (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfArray [] (.one .argV)) :: π) vt)
        (.ret π (.VCon (.Integer (Int.ofNat (xs.length + 1))))) := by
      refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
      refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray ty (x :: xs))) ?_
      exact ret_builtin_final rfl rfl (eval_lengthOfArray ty (x :: xs))
    have hfinR : Reaches
        (.ret (.funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .LengthOfArray [] (.one .argV)) ::
          .funV (.VBuiltin .AddInteger [.VCon (.Integer 1)] (.one .argV)) :: π) vt)
        (.ret π (.VCon (.Integer (Int.ofNat (xs.length + 1))))) := by
      rw [hvt_eq]
      refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray ty xs)) ?_
      refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfArray ty xs)) ?_
      exact ret_builtin_final rfl rfl (eval_addInteger_one xs.length hxs_lt)
    exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)

/-- Rule 4: `LengthOfArray (ListToArray (MkNilData u))` / `MkNilPairData u`
    ⟶ `retainEvalTraceFree base Γ u (.Lit (.Integer 0, .AtomicType .TypeInteger))`
    when `knownUnit 64 Γ u`. -/
theorem lengthOfArray_listToArray_mkNil_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {nilB : BuiltinFun} (hnil : nilB = .MkNilData ∨ nilB = .MkNilPairData) {u : Expr}
    (hku : knownUnit 64 Γ u = true) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .LengthOfArray))
        (.App (.Force (.Builtin .ListToArray)) (.App (.Builtin nilB) u)))
      (retainEvalTraceFree base Γ u (.Lit (.Integer 0, .AtomicType .TypeInteger))) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfu : freshIn env u = true := hfresh.2.2.2
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  obtain ⟨tnil, htnil, rfl⟩ := lowerTotalExpr_forced1_unary htarr
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htnil
  have hdone : ∀ π,
      Reaches (.ret (.funV (.VBuiltin nilB [] (expectedArgs nilB)) ::
        .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
        .funV (.VBuiltin .LengthOfArray [] (.one .argV)) :: π) (.VCon .Unit))
        (.ret π (.VCon (.Integer 0))) := by
    intro π
    rcases hnil with rfl | rfl
    · refine reaches_trans (ret_builtin_final rfl rfl rfl) ?_
      refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray dataType [])) ?_
      exact ret_builtin_final rfl rfl (eval_lengthOfArray dataType [])
    · refine reaches_trans (ret_builtin_final rfl rfl rfl) ?_
      refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray pairDataType [])) ?_
      exact ret_builtin_final rfl rfl (eval_lengthOfArray pairDataType [])
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Integer 0, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv _ _ hF
    obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotal.1 hF hd hfu
      (wellSized_of_wellFormed henv) htu
    have hunit := knownUnit_sound PF_produces 64 Γ u hku hF hd htu hvu
    rw [UnitValue] at hunit; rw [hunit] at hvu
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Force (.Builtin .LengthOfArray))
          (.Apply (.Force (.Builtin .ListToArray)) (.Apply (.Builtin nilB) tu))))
        (.ret π (.VCon (.Integer 0))) := by
      refine reaches_trans (reaches_of_steps 13 rfl) ?_
      refine reaches_trans (halts_on_stack hvu _) (hdone π)
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Integer 0, .AtomicType .TypeInteger))) tu, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htu, lowerTotalExpr_lit]; rfl
    · intro ρ π _ _ _ hF
      refine obsRefines_of_reaches (reaches_of_steps 13 rfl) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vu hvu
      have hunit := knownUnit_sound PF_produces 64 Γ u hku hF hd htu hvu
      rw [UnitValue] at hunit; rw [hunit]
      exact obsRefines_of_reaches (hdone π) (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- Rule 5: `IndexArray (ListToArray (MkCons h t)) (.Lit (.Integer 0, ty0))` ⟶ `h`
    when `mkConsCompatible Γ h t` and `totalWithFacts 64 Γ t`. -/
theorem indexArray_listToArray_mkCons_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {h t : Expr} {ty0 : BuiltinType}
    (hcompat : mkConsCompatible Γ h t = true) (htotal : totalWithFacts 64 Γ t = true) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .IndexArray))
        (.App (.Force (.Builtin .ListToArray))
          (.App (.App (.Force (.Builtin .MkCons)) h) t)))
        (.Lit (.Integer 0, ty0))) h := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.1.2.2.1.2
  have hft : freshIn env t = true := hfresh.1.2.2.2
  obtain ⟨tarr, t0, htarr, ht0, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  obtain ⟨tcons, htcons, rfl⟩ := lowerTotalExpr_forced1_unary htarr
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  refine ⟨th, hth, ?_⟩
  intro ρ π henv _ _ hF
  have hL : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .IndexArray))
        (.Apply (.Force (.Builtin .ListToArray))
          (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
        (.Constant (.Integer 0, ty0))))
      (.compute (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
        .arg tt ρ ::
        .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
        .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer 0, ty0)) ρ :: π) ρ th) :=
    reaches_of_steps 17 rfl
  refine obsRefines_of_reaches hL (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vh hvh
  obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t htotal hF hd hft
    (wellSized_of_wellFormed henv) htt
  obtain ⟨ty, x, xs, hcons, hx, _⟩ :=
    mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .MkCons [] (.more .argV (.one .argV))) ::
        .arg tt ρ ::
        .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
        .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer 0, ty0)) ρ :: π) vh)
      (.ret π vh) := by
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvt _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray ty (x :: xs))) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    rw [← hx]
    exact ret_builtin_final rfl rfl
      (eval_indexArray_some ty (x :: xs) 0 x (by decide) (by decide) rfl)
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- Rule 6: `IndexArray (ListToArray (MkCons h t)) (.Lit (.Integer k, tyk))`
    ⟶ `IndexArray (ListToArray t) (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))`
    when `0 < k`, `int64Ok k`, `mkConsCompatible Γ h t`, and `totalWithFacts 64 Γ h`. -/
theorem indexArray_listToArray_mkCons_succ_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {h t : Expr} {k : Int} {tyk : BuiltinType}
    (hkpos : 0 < k) (hk64 : int64Ok k = true)
    (hcompat : mkConsCompatible Γ h t = true) (htotal : totalWithFacts 64 Γ h = true) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .IndexArray))
        (.App (.Force (.Builtin .ListToArray))
          (.App (.App (.Force (.Builtin .MkCons)) h) t)))
        (.Lit (.Integer k, tyk)))
      (.App (.App (.Force (.Builtin .IndexArray))
        (.App (.Force (.Builtin .ListToArray)) t))
        (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfh : freshIn env h = true := hfresh.1.2.2.1.2
  have hft : freshIn env t = true := hfresh.1.2.2.2
  obtain ⟨tarr, tk, htarr, htk, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at htk; cases htk
  obtain ⟨tcons, htcons, rfl⟩ := lowerTotalExpr_forced1_unary htarr
  obtain ⟨th, tt, hth, htt, rfl⟩ := lowerTotalExpr_forced1_binary htcons
  let rhsTerm : Term :=
    .Apply (.Apply (.Force (.Builtin .IndexArray)) (.Apply (.Force (.Builtin .ListToArray)) tt))
      (.Constant (.Integer (k - 1), .AtomicType .TypeInteger))
  refine ⟨rhsTerm, ?_, ?_⟩
  · simp [rhsTerm, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
      lowerTotalExpr_lit, htt]
  · intro ρ π henv _ _ hF
    obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h htotal hF hd hfh
      (wellSized_of_wellFormed henv) hth
    have hL : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .IndexArray))
          (.Apply (.Force (.Builtin .ListToArray))
            (.Apply (.Apply (.Force (.Builtin .MkCons)) th) tt)))
          (.Constant (.Integer k, tyk))))
        (.compute (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer k, tyk)) ρ :: π) ρ tt) := by
      refine reaches_trans (reaches_of_steps 17 rfl) ?_
      refine reaches_trans (halts_on_stack hvh _) ?_
      exact reaches_of_steps 2 rfl
    have hR : Reaches (.compute π ρ rhsTerm)
        (.compute (.funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer (k - 1), .AtomicType .TypeInteger)) ρ :: π) ρ tt) :=
      reaches_of_steps 11 rfl
    refine obsRefines_of_reaches hL hR ?_
    refine obsRefines_of_continuation ?_
    intro vt hvt
    obtain ⟨ty, x, xs, hcons, _, hxs⟩ :=
      mkCons_compat_eval (mkCons_compat_sound hcompat hF hd hfh hft hth htt hvh hvt)
    have hk0 : 0 ≤ k := by omega
    have hk1_0 : 0 ≤ k - 1 := by omega
    have hk1_64 : int64Ok (k - 1) = true := by
      simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hk64 ⊢
      omega
    have hidx : k.toNat = (k - 1).toNat + 1 := by omega
    have hLmid : Reaches
        (.ret (.funV (.VBuiltin .MkCons [vh] (.one .argV)) ::
          .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer k, tyk)) ρ :: π) vt)
        (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty (x :: xs))] (.one .argV)) :: π)
          (.VCon (.Integer k))) := by
      refine reaches_trans (ret_builtin_final rfl rfl hcons) ?_
      refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray ty (x :: xs))) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact halts_on_stack (halts_constant_of _ _) _
    have hRmid : Reaches
        (.ret (.funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer (k - 1), .AtomicType .TypeInteger)) ρ :: π) vt)
        (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty xs)] (.one .argV)) :: π)
          (.VCon (.Integer (k - 1)))) := by
      rw [← hxs]
      refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray ty xs)) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      exact halts_on_stack (halts_constant_of _ _) _
    cases hget : xs[(k - 1).toNat]? with
    | some elem =>
      have hget' : (x :: xs)[k.toNat]? = some elem := by rw [hidx]; simpa using hget
      have hfinL := reaches_trans hLmid
        (ret_builtin_final rfl rfl (eval_indexArray_some ty (x :: xs) k elem hk0 hk64 hget'))
      have hfinR := reaches_trans hRmid
        (ret_builtin_final rfl rfl (eval_indexArray_some ty xs (k - 1) elem hk1_0 hk1_64 hget))
      exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
    | none =>
      have hget' : (x :: xs)[k.toNat]? = none := by rw [hidx]; simpa using hget
      have herrL : Reaches
          (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty (x :: xs))] (.one .argV)) :: π)
            (.VCon (.Integer k))) .error :=
        ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail,
          eval_indexArray_none ty (x :: xs) k hget']⟩
      have herrR : Reaches
          (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty xs)] (.one .argV)) :: π)
            (.VCon (.Integer (k - 1)))) .error :=
        ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail,
          eval_indexArray_none ty xs (k - 1) hget]⟩
      exact obsRefines_of_errors (reaches_trans hLmid herrL) (reaches_trans hRmid herrR)

/-- Rule 7a: `LessThanInteger (LengthOfArray arr) 0` ⟶ `False`
    when `knownBoundedArray 64 maxArrayBound Γ arr` and `totalWithFacts 64 Γ arr`. -/
theorem lessThan_lengthOfArray_zero_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {arr : Expr} (hbound : knownBoundedArray 64 maxArrayBound Γ arr = true)
    (htotal : totalWithFacts 64 Γ arr = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanInteger) (.App (.Force (.Builtin .LengthOfArray)) arr))
        (.Lit (.Integer 0, .AtomicType .TypeInteger)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfarr : freshIn env arr = true := hfresh.1.2.2
  obtain ⟨tlen, t0, htlen, ht0, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary htlen
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨varr, hvarr⟩ := totalWithFacts_sound PF_hP 64 Γ arr htotal hF hd hfarr
    (wellSized_of_wellFormed henv) htarr
  obtain ⟨ty, items, rfl, hlen⟩ :=
    knownBoundedArray_sound PF_produces 64 maxArrayBound Γ arr hbound hF hd htarr hvarr
  rw [maxArrayBound_eq] at hlen
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanInteger)
        (.Apply (.Force (.Builtin .LengthOfArray)) tarr))
        (.Constant (.Integer 0, .AtomicType .TypeInteger))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 9 rfl) ?_
    refine reaches_trans (halts_on_stack hvarr _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfArray ty items)) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_lessThan_nonneg_zero hlen)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 7b: `LessThanEqualsInteger 0 (LengthOfArray arr)` ⟶ `True`
    when `knownBoundedArray 64 maxArrayBound Γ arr` and `totalWithFacts 64 Γ arr`. -/
theorem lessThanEquals_zero_lengthOfArray_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {arr : Expr} (hbound : knownBoundedArray 64 maxArrayBound Γ arr = true)
    (htotal : totalWithFacts 64 Γ arr = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanEqualsInteger) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
        (.App (.Force (.Builtin .LengthOfArray)) arr))
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfarr : freshIn env arr = true := hfresh.2.2
  obtain ⟨t0, tlen, ht0, htlen, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at ht0; cases ht0
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary htlen
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨varr, hvarr⟩ := totalWithFacts_sound PF_hP 64 Γ arr htotal hF hd hfarr
    (wellSized_of_wellFormed henv) htarr
  obtain ⟨ty, items, rfl, hlen⟩ :=
    knownBoundedArray_sound PF_produces 64 maxArrayBound Γ arr hbound hF hd htarr hvarr
  rw [maxArrayBound_eq] at hlen
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanEqualsInteger)
        (.Constant (.Integer 0, .AtomicType .TypeInteger)))
        (.Apply (.Force (.Builtin .LengthOfArray)) tarr)))
      (.ret π (.VCon (.Bool true))) := by
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 5 rfl) ?_
    refine reaches_trans (halts_on_stack hvarr _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfArray ty items)) ?_
    exact ret_builtin_final rfl rfl (eval_lessThanEquals_zero_nonneg hlen)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Rewrite, freshness, and walk soundness -/

theorem arrayLengthRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (arrayLengthRewrite base Γ x) = true := by
  unfold arrayLengthRewrite
  split
  · split
    · simp [freshIn]
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, hx.2.2.2⟩⟩⟩
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2.2.2 (by simp [freshIn])
    · exact hx
  · split
    · simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.2.2.2 (by simp [freshIn])
    · exact hx
  · exact hx

omit sv in
theorem arrayIndexRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (arrayIndexRewrite Γ x) = true := by
  unfold arrayIndexRewrite
  split
  · split
    · split
      · split
        · simp [freshIn]
        · exact hx
      · exact hx
    · exact hx
  · split
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx
        exact hx.1.2.2.1.2
      · exact hx
    · split
      · split
        · simp only [freshIn, Bool.and_eq_true] at hx ⊢
          exact ⟨⟨trivial, ⟨trivial, hx.1.2.2.2⟩⟩, trivial⟩
        · exact hx
      · exact hx
  · exact hx

omit sv in
theorem arrayCmpRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (arrayCmpRewrite Γ x) = true := by
  unfold arrayCmpRewrite
  split
  · split
    · simp [freshIn]
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · exact hx

theorem arrayAlgebraRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (arrayAlgebraRewrite base Γ x) = true :=
  arrayCmpRewrite_fresh (arrayIndexRewrite_fresh (arrayLengthRewrite_fresh hG hx))

theorem arrayLengthRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (arrayLengthRewrite base Γ x) := by
  unfold arrayLengthRewrite
  split
  · rename_i elemTy items elemTy'
    split
    · exact lengthOfArray_constArray_factRel elemTy elemTy' items
    · exact FactRel.refl _ _ _ _
  · rename_i h t
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lengthOfArray_listToArray_mkCons_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · rename_i u
    split
    · rename_i hku
      exact lengthOfArray_listToArray_mkNil_factRel base (.inl rfl) hku
    · exact FactRel.refl _ _ _ _
  · rename_i u
    split
    · rename_i hku
      exact lengthOfArray_listToArray_mkNil_factRel base (.inr rfl) hku
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem arrayIndexRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (arrayIndexRewrite Γ x) := by
  unfold arrayIndexRewrite
  split
  · rename_i elemTy items elemTy' i
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split
      · rename_i c hget
        split
        · exact indexArray_constArray_factRel elemTy elemTy' items i c hcond.1.2 hcond.2 hget
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · rename_i h t k tyk
    split
    · rename_i hk0
      have hk_eq : k = 0 := by simpa using hk0
      subst hk_eq
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact indexArray_listToArray_mkCons_zero_factRel hcond.1.1 hcond.1.2
      · exact FactRel.refl _ _ _ _
    · split
      · rename_i hkcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkcond
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact indexArray_listToArray_mkCons_succ_factRel hkcond.1 hkcond.2 hcond.1.1 hcond.1.2
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem arrayCmpRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (arrayCmpRewrite Γ x) := by
  unfold arrayCmpRewrite
  split
  · rename_i arr
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lessThan_lengthOfArray_zero_factRel hcond.1.1 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · rename_i arr
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact lessThanEquals_zero_lengthOfArray_factRel hcond.1.1 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem arrayAlgebraRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (arrayAlgebraRewrite base Γ x) :=
  ((arrayLengthRewrite_factRel base Γ x).trans (arrayIndexRewrite_factRel base Γ _)
    (fun _ hG hx => arrayLengthRewrite_fresh hG hx)).trans
    (arrayCmpRewrite_factRel base Γ _)
    (fun _ hG hx => arrayIndexRewrite_fresh (arrayLengthRewrite_fresh hG hx))

omit sv in
theorem arrayAlgebraBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (arrayAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (arrayAlgebraWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (arrayAlgebraBindings base Γ bindings).1
          (arrayAlgebraWalk base (arrayAlgebraBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [arrayAlgebraBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [arrayAlgebraBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      arrayAlgebraBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, arrayAlgebraWalk base Γ r) :: Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem arrayAlgebraWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (arrayAlgebraWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := arrayAlgebraBindings_fresh base body
      (fun Γ' env' hG' hf' => arrayAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => arrayAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, arrayAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, arrayAlgebraWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply arrayAlgebraRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨arrayAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      arrayAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact arrayAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact arrayAlgebraWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact arrayAlgebraWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [arrayAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨arrayAlgebraWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact arrayAlgebraWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [arrayAlgebraWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [arrayAlgebraWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [arrayAlgebraWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [arrayAlgebraWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem arrayAlgebraBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (arrayAlgebraWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (arrayAlgebraWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (arrayAlgebraWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (arrayAlgebraWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (arrayAlgebraBindings base Γ bindings).1
            (arrayAlgebraWalk base (arrayAlgebraBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [arrayAlgebraBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [arrayAlgebraBindings.eq_2]
    simp only []
    have ih := arrayAlgebraBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, arrayAlgebraWalk base Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (arrayAlgebraWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem arrayAlgebraWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (arrayAlgebraWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := arrayAlgebraBindings_factRel base body
      (fun Γ' => arrayAlgebraWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => arrayAlgebraWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => arrayAlgebraWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => arrayAlgebraWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_2]
    simp only [maxUidExpr] at hmax
    exact (arrayAlgebraWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
  | .Fix f b, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [arrayAlgebraWalk.eq_2]
      simp only [maxUidExpr] at hmax
      exact (arrayAlgebraWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((arrayAlgebraWalk_factRel base f Γ (by omega)).app
      (arrayAlgebraWalk_factRel base a Γ (by omega))).trans (arrayAlgebraRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨arrayAlgebraWalk_fresh base f Γ env hG (by omega) hf.1,
      arrayAlgebraWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (arrayAlgebraWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (arrayAlgebraWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      arrayAlgebraWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [arrayAlgebraWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (arrayAlgebraWalk base Γ c) :=
      fun c hc => arrayAlgebraWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (arrayAlgebraWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [arrayAlgebraWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [arrayAlgebraWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [arrayAlgebraWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [arrayAlgebraWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ArrayAlgebra

namespace Moist.Verified.ArrayAlgebra

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ArrayAlgebra

/-- Pass W2-M2 (`simplifyArrayAlgebra`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyArrayAlgebra_refines (e : Expr) :
    MIRCtxRefines e (simplifyArrayAlgebra e) := by
  unfold simplifyArrayAlgebra
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (arrayAlgebraWalk_factRel (maxUidExpr (uniqueOptimizationBinders e) + 1) _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ArrayAlgebra
