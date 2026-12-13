import Moist.MIR.Optimize.Advanced.IntSwitchCase
import Moist.Verified.AdvancedTraversal
import Moist.Verified.MIR.Hoist

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of `intSwitchCase`

Proves `Moist.Verified.IntSwitchCase.intSwitchCase_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (intSwitchCase e)`
for every `SemVariant` (`C` and `E`), with zero `sorry`, zero `partial def`, and
standard Lean axioms only.
-/

namespace Moist.Verified.IntSwitchCase

open Moist.CEK
open Moist.Plutus.Term
open Moist.MIR
open Moist.MIR.Advanced.IntSwitchCase
open Moist.Verified (closedAt closedAtList)
open Moist.Verified.Equivalence
open Moist.Verified.Contextual
open Moist.Verified.Contextual.SoundnessRefines
open Moist.Verified.Contextual.Guarded
open Moist.Verified.FundamentalRefines
open Moist.Verified.MIR

/-! ## Local helper lemmas -/

omit sv in
private theorem envLookupT_eq_of_beq {a b : VarId} (hab : (a == b) = true) :
    ∀ env : List VarId, envLookupT env a = envLookupT env b := by
  intro env
  simp only [envLookupT]
  suffices hgo : ∀ (k : Nat) (xs : List VarId), envLookupT.go a xs k = envLookupT.go b xs k from
    hgo 0 env
  intro k xs
  induction xs generalizing k with
  | nil => rfl
  | cons y ys ih =>
    simp only [envLookupT.go]
    have hy : (y == a) = (y == b) := by
      apply Bool.eq_iff_iff.mpr
      rw [VarId.beq_true_iff] at hab
      simp only [VarId.beq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans hab.1, h2.trans hab.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.trans hab.1.symm, h2.trans hab.2.symm⟩
    rw [hy]
    cases (y == b)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (k + 1)
    · simp only [↓reduceIte]

omit sv in
private theorem steps_add [sv' : SemVariant] (a b : Nat) (st : State) :
    @steps sv' (a + b) st = @steps sv' b (@steps sv' a st) := by
  induction a generalizing st with
  | zero => simp [steps]
  | succ a ih => rw [Nat.succ_add, steps, steps, ih]

omit sv in
private theorem lowerTotalExprList_length {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term},
      lowerTotalExprList env es = some ts → ts.length = es.length
  | [], _, h => by rw [lowerTotalExprList_nil] at h; cases h; rfl
  | _ :: _, _, h => by
    rw [lowerTotalExprList_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, hrest, rfl⟩ := h
    simp [lowerTotalExprList_length hrest]

omit sv in
private theorem lowerTotalExprList_closedAt {env : List VarId} :
    ∀ {es : List Expr} {ts : List Term},
      lowerTotalExprList env es = some ts → closedAtList env.length ts = true
  | [], _, h => by rw [lowerTotalExprList_nil] at h; cases h; simp [closedAtList]
  | _ :: _, _, h => by
    rw [lowerTotalExprList_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, ht, _, hrest, rfl⟩ := h
    simp [closedAtList, lowerTotalExpr_closedAt ht, lowerTotalExprList_closedAt hrest]

omit sv in
private theorem closedAtList_getElem {k : Nat} :
    ∀ {ts : List Term} {i : Nat} (hi : i < ts.length),
      closedAtList k ts = true → closedAt k (ts[i]) = true
  | _ :: _, 0, _, h => by
    simp only [closedAtList, Bool.and_eq_true] at h
    exact h.1
  | _ :: ts, i + 1, hi, h => by
    simp only [closedAtList, Bool.and_eq_true] at h
    exact closedAtList_getElem (ts := ts) (by simp at hi; omega) h.2

private theorem cIntegerOk_int {k : Int} (hk : k.natAbs < 2 ^ 64) :
    cIntegerOk sv k = true :=
  Moist.CEK.cIntegerOk_of_natAbs_lt sv k hk

private theorem cIntegerOk_nat_le_33 {k : Nat} (hk : k ≤ 33) :
    cIntegerOk sv (Int.ofNat k) = true :=
  cIntegerOk_int (by change k < 2 ^ 64; omega)

private theorem valueRel_vcon_eq {k : Nat} {v₁ v₂ : CekValue}
    (hv : ValueRel Guard.trivial k v₁ v₂) :
    (∃ c : Const, v₁ = .VCon c ∧ v₂ = .VCon c) ∨
      ((∀ c, v₁ ≠ .VCon c) ∧ (∀ c, v₂ ≠ .VCon c)) := by
  cases v₁ with
  | VCon c₁ =>
    cases v₂ with
    | VCon c₂ =>
      have h : c₁ = c₂ := by cases k <;> simp only [ValueRel] at hv <;> exact hv
      subst h; exact .inl ⟨c₁, rfl, rfl⟩
    | _ => exfalso; cases k <;> simp only [ValueRel] at hv
  | _ =>
    refine .inr ⟨(fun _ h => by cases h), fun c h => ?_⟩
    subst h; cases k <;> simp only [ValueRel] at hv

private theorem evalBuiltin_two_vcon {b : BuiltinFun}
    (hp : ∀ args, evalBuiltinPassThrough b args = none) (x y : Const) :
    evalBuiltin b [.VCon x, .VCon y] = (evalBuiltinConst b [x, y]).map .VCon := by
  simp only [evalBuiltin, hp]
  change (match evalBuiltinConst b [x, y] with
    | some c => some (CekValue.VCon c) | none => none) = _
  cases evalBuiltinConst b [x, y] <;> rfl

private theorem evalBuiltin_none_of_not_vcon {b : BuiltinFun}
    (hp : ∀ args, evalBuiltinPassThrough b args = none)
    {v₁ v₂ : CekValue} (hn : ∀ d, v₁ ≠ .VCon d) :
    evalBuiltin b [v₁, v₂] = none := by
  unfold evalBuiltin
  rw [hp]
  cases v₁ <;> cases v₂ <;> simp [extractConsts] at *

private theorem evalBuiltin_none_of_not_vcon_right {b : BuiltinFun}
    (hp : ∀ args, evalBuiltinPassThrough b args = none)
    {v₁ v₂ : CekValue} (hn : ∀ d, v₂ ≠ .VCon d) :
    evalBuiltin b [v₁, v₂] = none := by
  unfold evalBuiltin
  rw [hp]
  cases v₁ <;> cases v₂ <;> simp [extractConsts] at *

/-! ## Chain structural facts -/

omit sv in
private theorem matchEqIntVarConst_spec {scrut : Expr} {x : VarId} {k : Int}
    (hm : matchEqIntVarConst scrut = some (x, k)) :
    scrut = .App (.App (.Builtin .EqualsInteger) (.Var x)) (intLitExpr k) ∨
    scrut = .App (.App (.Builtin .EqualsInteger) (intLitExpr k)) (.Var x) := by
  unfold matchEqIntVarConst at hm
  split at hm <;> cases hm
  · exact .inl rfl
  · exact .inr rfl

omit sv in
private theorem collectIntChain_lower :
    ∀ (env : List VarId) (x : VarId) (start : Nat) (e : Expr)
      (arms : List Expr) (fb : Expr) (te : Term),
      collectIntChain x start e = (arms, fb) →
      lowerTotalExpr env e = some te →
      (arms ≠ [] → (lowerTotalExpr env (.Var x)).isSome) ∧
        (lowerTotalExprList env arms).isSome ∧ (lowerTotalExpr env fb).isSome
  | env, x, start, .Case scrut [falseArm, trueArm], arms, fb, te, hcol, hlow => by
    rw [lowerTotalExpr_case_of_list] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨ts, hts, tas, htas, rfl⟩ := hlow
    rw [lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at htas
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htas
    obtain ⟨tfa, htfa, rest_opt, hrest_opt, rfl⟩ := htas
    obtain ⟨tta, htta, rest2, hrest2, rfl⟩ := hrest_opt
    cases hrest2
    unfold collectIntChain at hcol
    split at hcol
    · next y k hm =>
      split at hcol
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hyx, rfl⟩
        cases hr : collectIntChain x (start + 1) falseArm with
        | mk restArms fb' =>
          rw [hr] at hcol
          simp only [Prod.mk.injEq] at hcol
          obtain ⟨rfl, rfl⟩ := hcol
          have ih := collectIntChain_lower env x (start + 1) falseArm restArms fb' tfa hr htfa
          have hx_some : (lowerTotalExpr env (.Var x)).isSome := by
            have hy_some : (lowerTotalExpr env (.Var y)).isSome := by
              rcases matchEqIntVarConst_spec hm with rfl | rfl
              · rw [lowerTotalExpr_app, lowerTotalExpr_app] at hts
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hts
                obtain ⟨tf, htf, _⟩ := hts
                obtain ⟨_, _, _, hx, _⟩ := htf
                simp [hx]
              · rw [lowerTotalExpr_app, lowerTotalExpr_app] at hts
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hts
                obtain ⟨_, _, _, hta, _⟩ := hts
                simp [hta]
            simp only [lowerTotalExpr, expandFix, lowerTotal] at hy_some ⊢
            rw [← envLookupT_eq_of_beq hyx env]
            exact hy_some
          refine ⟨fun _ => hx_some, ?_, ih.2.2⟩
          rw [lowerTotalExprList_cons, htta]
          cases hrl : lowerTotalExprList env restArms with
          | none => have h1 := ih.2.1; simp [hrl] at h1
          | some _ => simp
      · simp only [Prod.mk.injEq] at hcol
        obtain ⟨rfl, rfl⟩ := hcol
        refine ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], ?_⟩
        rw [lowerTotalExpr_case_of_list, hts, lowerTotalExprList_cons, htfa,
          lowerTotalExprList_cons, htta, lowerTotalExprList_nil]
        simp
    · simp only [Prod.mk.injEq] at hcol
      obtain ⟨rfl, rfl⟩ := hcol
      refine ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], ?_⟩
      rw [lowerTotalExpr_case_of_list, hts, lowerTotalExprList_cons, htfa,
        lowerTotalExprList_cons, htta, lowerTotalExprList_nil]
      simp
  | _, _, _, .Case _ [], _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Case _ [_], _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Case _ (_ :: _ :: _ :: _), _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Var _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Lit _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Builtin _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Error, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Lam _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Fix _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Force _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Delay _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .App _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Constr _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Let _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  termination_by _ _ _ e _ _ _ => sizeOf e

omit sv in
private theorem collectIntChain_closedAt :
    ∀ (env : List VarId) (x : VarId) (start : Nat) (e : Expr)
      (arms : List Expr) (fb : Expr) (te tfb : Term) (tarms : List Term) (k : Nat),
      collectIntChain x start e = (arms, fb) →
      lowerTotalExpr env e = some te →
      lowerTotalExprList env arms = some tarms →
      lowerTotalExpr env fb = some tfb →
      closedAt k te = true →
      closedAtList k tarms = true ∧ closedAt k tfb = true
  | env, x, start, .Case scrut [falseArm, trueArm], arms, fb, te, tfb, tarms, k,
      hcol, hte, htarms, htfb, hcl => by
    unfold collectIntChain at hcol
    split at hcol
    · next y kc hm =>
      split at hcol
      · cases hr : collectIntChain x (start + 1) falseArm with
        | mk restArms fb' =>
          rw [hr] at hcol
          simp only [Prod.mk.injEq] at hcol
          obtain ⟨rfl, rfl⟩ := hcol
          rw [lowerTotalExpr_case_of_list] at hte
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hte
          obtain ⟨ts, _, tas, htas, rfl⟩ := hte
          rw [lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at htas
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htas
          obtain ⟨tfa, htfa, rest_opt, hrest_opt, rfl⟩ := htas
          obtain ⟨tta, htta, rest2, hrest2, rfl⟩ := hrest_opt
          cases hrest2
          rw [lowerTotalExprList_cons] at htarms
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htarms
          obtain ⟨tta', htta', trestArms, htrest, rfl⟩ := htarms
          rw [htta] at htta'; cases htta'
          simp only [closedAt, closedAtList, Bool.and_eq_true, Bool.and_true] at hcl
          have ih := collectIntChain_closedAt env x (start + 1) falseArm restArms fb'
            tfa tfb trestArms k hr htfa htrest htfb hcl.2.1
          exact ⟨by simp [closedAtList, hcl.2.2, ih.1], ih.2⟩
      · simp only [Prod.mk.injEq] at hcol
        obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
        rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
    · simp only [Prod.mk.injEq] at hcol
      obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
      rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Case _ [], _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Case _ [_], _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Case _ (_ :: _ :: _ :: _), _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Var _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Lit _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Builtin _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Error, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Lam _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Fix _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Force _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Delay _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .App _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Constr _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Let _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  termination_by _ _ _ e _ _ _ _ _ _ => sizeOf e

/-! ## CEK step lemmas -/

private theorem steps_case_bin_left {b : BuiltinFun} (hb : expectedArgs b = .more .argV (.one .argV))
    {idx : Nat} {k : Int} {tfa tta : Term} {ρ : CekEnv} {σ : Stack} {v : CekValue}
    (hlu : ρ.lookup (idx + 1) = some v) :
    steps 10 (.compute σ ρ
      (.Case (.Apply (.Apply (.Builtin b) (.Var (idx + 1)))
          (.Constant (.Integer k, .AtomicType .TypeInteger))) [tfa, tta])) =
    (match evalBuiltin b [.VCon (.Integer k), v] with
     | some r => .ret (.caseScrutinee [tfa, tta] ρ :: σ) r
     | none => .error) := by
  have hea : ExpectedArgs.more ArgKind.argV (.one ArgKind.argV) = expectedArgs b := hb.symm
  simp [steps, step, ← hea, ExpectedArgs.head, ExpectedArgs.tail, hlu]; rfl

private theorem steps_case_bin_right {b : BuiltinFun} (hb : expectedArgs b = .more .argV (.one .argV))
    {idx : Nat} {k : Int} {tfa tta : Term} {ρ : CekEnv} {σ : Stack} {v : CekValue}
    (hlu : ρ.lookup (idx + 1) = some v) :
    steps 10 (.compute σ ρ
      (.Case (.Apply (.Apply (.Builtin b)
          (.Constant (.Integer k, .AtomicType .TypeInteger))) (.Var (idx + 1))) [tfa, tta])) =
    (match evalBuiltin b [v, .VCon (.Integer k)] with
     | some r => .ret (.caseScrutinee [tfa, tta] ρ :: σ) r
     | none => .error) := by
  have hea : ExpectedArgs.more ArgKind.argV (.one ArgKind.argV) = expectedArgs b := hb.symm
  simp [steps, step, ← hea, ExpectedArgs.head, ExpectedArgs.tail, hlu]; rfl

private theorem eval_eqInt_on_int (k a : Int) :
    evalBuiltin .EqualsInteger [.VCon (.Integer k), .VCon (.Integer a)] =
      some (.VCon (.Bool (decide (a = k)))) ∧
    evalBuiltin .EqualsInteger [.VCon (.Integer a), .VCon (.Integer k)] =
      some (.VCon (.Bool (decide (k = a)))) := by
  constructor
  · rw [evalBuiltin_two_vcon (fun _ => rfl)]
    change Option.map CekValue.VCon (some (Const.Bool (a == k))) = _
    by_cases h : a = k <;> simp [h]
  · rw [evalBuiltin_two_vcon (fun _ => rfl)]
    change Option.map CekValue.VCon (some (Const.Bool (k == a))) = _
    by_cases h : k = a <;> simp [h]

private theorem eval_ltInt_on_int (rhs lhs : Int) (hl : cIntegerOk sv lhs = true)
    (hr : cIntegerOk sv rhs = true) :
    evalBuiltin .LessThanInteger [.VCon (.Integer rhs), .VCon (.Integer lhs)] =
      some (.VCon (.Bool (decide (lhs < rhs)))) := by
  rw [evalBuiltin_two_vcon (fun _ => rfl)]
  change Option.map CekValue.VCon
    (if cIntegerOk sv lhs && cIntegerOk sv rhs then some (Const.Bool (decide (lhs < rhs))) else none) = _
  simp [hl, hr]

private theorem eval_leInt_on_int (rhs lhs : Int) (hl : cIntegerOk sv lhs = true)
    (hr : cIntegerOk sv rhs = true) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer rhs), .VCon (.Integer lhs)] =
      some (.VCon (.Bool (decide (lhs ≤ rhs)))) := by
  rw [evalBuiltin_two_vcon (fun _ => rfl)]
  change Option.map CekValue.VCon
    (if cIntegerOk sv lhs && cIntegerOk sv rhs then some (Const.Bool (decide (lhs ≤ rhs))) else none) = _
  simp [hl, hr]

private theorem steps_chain_dispatch
    {env : List VarId} {x : VarId} {idx : Nat} (hx : envLookupT env x = some idx)
    {ρ : CekEnv} {σ : Stack} {a : Int}
    (hlu : ρ.lookup (idx + 1) = some (.VCon (.Integer a))) :
    ∀ (start : Nat) (e : Expr) (arms : List Expr) (fb : Expr)
      (te tfb : Term) (tarms : List Term),
      start + arms.length ≤ 33 →
      collectIntChain x start e = (arms, fb) →
      lowerTotalExpr env e = some te →
      lowerTotalExprList env arms = some tarms →
      lowerTotalExpr env fb = some tfb →
      ∃ n, steps n (.compute σ ρ te) =
        .compute σ ρ (if Int.ofNat start ≤ a ∧ a < Int.ofNat (start + arms.length) then
          tarms[(a - Int.ofNat start).toNat]!
          else tfb)
  | start, .Case scrut [falseArm, trueArm], arms, fb, te, tfb, tarms,
      hbound, hcol, hte, htarms, htfb => by
    have htarms_len : tarms.length = arms.length := lowerTotalExprList_length htarms
    unfold collectIntChain at hcol
    cases hm : matchEqIntVarConst scrut with
    | none =>
      simp only [hm, Prod.mk.injEq] at hcol
      obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
      refine ⟨0, ?_⟩
      by_cases h : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + ([] : List Expr).length)
      · simp only [Int.ofNat_eq_natCast, List.length_nil] at h; omega
      · rw [if_neg h]; rfl
    | some p =>
      rcases p with ⟨y, k⟩
      simp only [hm] at hcol
      by_cases hcond : (y == x && k == Int.ofNat start) = true
      · simp only [hcond, ↓reduceIte] at hcol
        cases hr : collectIntChain x (start + 1) falseArm with
        | mk restArms fb' =>
          rw [hr] at hcol
          simp only [Prod.mk.injEq] at hcol
          obtain ⟨rfl, rfl⟩ := hcol
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨hyx, rfl⟩
          have hy_lookup : envLookupT env y = some idx := by
            rw [envLookupT_eq_of_beq hyx env, hx]
          rw [lowerTotalExpr_case_of_list] at hte
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hte
          obtain ⟨ts, hts, tas, htas, rfl⟩ := hte
          rw [lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at htas
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htas
          obtain ⟨tfa, htfa, rest_opt, hrest_opt, rfl⟩ := htas
          obtain ⟨tta, htta, rest2, hrest2, rfl⟩ := hrest_opt
          cases hrest2
          rw [lowerTotalExprList_cons] at htarms
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htarms
          obtain ⟨tta', htta', trestArms, htrest, rfl⟩ := htarms
          rw [htta] at htta'; cases htta'
          have heval := eval_eqInt_on_int (Int.ofNat start) a
          have hstep_branch : ∃ m, steps m (.compute σ ρ (.Case ts [tfa, tta])) =
              .compute σ ρ (if a = Int.ofNat start then tta else tfa) := by
            rcases matchEqIntVarConst_spec hm with rfl | rfl
            · rw [lowerTotalExpr_app, lowerTotalExpr_app] at hts
              simp only [lowerTotalExpr, expandFix, lowerTotal, intLitExpr, Option.bind_eq_bind,
                Option.bind_some, Option.some.injEq, hy_lookup] at hts
              subst hts
              refine ⟨11, ?_⟩
              rw [show 11 = 10 + 1 by omega, steps_add, steps_case_bin_left rfl hlu, heval.1]
              by_cases heq : a = Int.ofNat start
              · subst heq; simp [steps, step, constToTagAndFields]
              · have hdec : decide (a = Int.ofNat start) = false := decide_eq_false heq
                rw [hdec, if_neg heq]; simp [steps, step, constToTagAndFields]
            · rw [lowerTotalExpr_app, lowerTotalExpr_app] at hts
              simp only [lowerTotalExpr, expandFix, lowerTotal, intLitExpr, Option.bind_eq_bind,
                Option.bind_some, Option.some.injEq, hy_lookup] at hts
              subst hts
              refine ⟨11, ?_⟩
              rw [show 11 = 10 + 1 by omega, steps_add, steps_case_bin_right rfl hlu, heval.2]
              by_cases heq : a = Int.ofNat start
              · subst heq; simp [steps, step, constToTagAndFields]
              · have hdec : decide (Int.ofNat start = a) = false := decide_eq_false (Ne.symm heq)
                rw [hdec, if_neg heq]; simp [steps, step, constToTagAndFields]
          obtain ⟨m, hm_steps⟩ := hstep_branch
          by_cases heq : a = Int.ofNat start
          · refine ⟨m, ?_⟩
            rw [hm_steps, if_pos heq]
            have h_in : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + (trueArm :: restArms).length) := by
              subst heq; simp only [Int.ofNat_eq_natCast, List.length_cons]; omega
            rw [if_pos h_in]
            subst heq
            simp
          · have ih := steps_chain_dispatch (σ := σ) hx hlu (start + 1) falseArm restArms fb' tfa tfb trestArms
              (by simp only [List.length_cons] at hbound; omega) hr htfa htrest htfb
            obtain ⟨n_rest, hn_rest⟩ := ih
            refine ⟨m + n_rest, ?_⟩
            rw [steps_add, hm_steps, if_neg heq, hn_rest]
            by_cases h_in : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + (trueArm :: restArms).length)
            · have heq' : a ≠ (start : Int) := by simpa [Int.ofNat_eq_natCast] using heq
              have h_in_rest : Int.ofNat (start + 1) ≤ a ∧ a < Int.ofNat (start + 1 + restArms.length) := by
                simp only [Int.ofNat_eq_natCast, List.length_cons] at h_in ⊢; omega
              rw [if_pos h_in, if_pos h_in_rest]
              congr 1
              have hsucc : (a - Int.ofNat start).toNat = (a - Int.ofNat (start + 1)).toNat + 1 := by
                simp only [Int.ofNat_eq_natCast] at h_in ⊢; omega
              rw [hsucc]; rfl
            · have h_out_rest : ¬ (Int.ofNat (start + 1) ≤ a ∧ a < Int.ofNat (start + 1 + restArms.length)) := by
                simp only [Int.ofNat_eq_natCast, List.length_cons] at h_in ⊢; omega
              rw [if_neg h_in, if_neg h_out_rest]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hcol
        obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
        refine ⟨0, ?_⟩
        by_cases h : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + ([] : List Expr).length)
        · simp only [Int.ofNat_eq_natCast, List.length_nil] at h; omega
        · rw [if_neg h]; rfl
  | start, .Case _ [], _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Case _ [_], _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Case _ (_ :: _ :: _ :: _), _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Var _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Lit _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Builtin _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Error, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Lam _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Fix _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Force _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Delay _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .App _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Constr _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Let _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChain, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl

/-! ## Lower-zero guard step characterization -/

omit sv in
private theorem matchLowerZeroGuard_lower {env : List VarId} {scrut : Expr}
    {x : VarId} {flag : Bool} {ts : Term}
    (hm : matchLowerZeroGuard scrut = some (x, flag))
    (hts : lowerTotalExpr env scrut = some ts) :
    ∃ idx, envLookupT env x = some idx ∧ closedAt env.length (.Var (idx + 1)) = true ∧
      ((flag = true ∧
        (ts = .Apply (.Apply (.Builtin .LessThanInteger) (.Var (idx + 1))) (.Constant (.Integer 0, .AtomicType .TypeInteger)) ∨
         ts = .Apply (.Apply (.Builtin .LessThanEqualsInteger) (.Var (idx + 1))) (.Constant (.Integer (-1), .AtomicType .TypeInteger)))) ∨
       (flag = false ∧
        (ts = .Apply (.Apply (.Builtin .LessThanEqualsInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) (.Var (idx + 1)) ∨
         ts = .Apply (.Apply (.Builtin .LessThanInteger) (.Constant (.Integer (-1), .AtomicType .TypeInteger))) (.Var (idx + 1))))) := by
  unfold matchLowerZeroGuard at hm
  split at hm <;> cases hm <;>
  · cases hidx : envLookupT env x with
    | none =>
      simp [lowerTotalExpr, expandFix, lowerTotal, hidx] at hts
    | some idx =>
      have hidx' : envLookupT env x = some idx := hidx
      simp only [lowerTotalExpr, expandFix, lowerTotal, hidx, Option.bind_eq_bind,
        Option.bind_some, Option.some.injEq] at hts
      rcases hts with rfl
      have hlt := envLookupT_bound env x idx hidx'
      refine ⟨idx, rfl, by simp [closedAt, decide_eq_true_eq]; omega, ?_⟩
      first
      | exact .inl ⟨rfl, .inl rfl⟩
      | exact .inl ⟨rfl, .inr rfl⟩
      | exact .inr ⟨rfl, .inl rfl⟩
      | exact .inr ⟨rfl, .inr rfl⟩

private theorem steps_lowerZeroGuard_dispatch
    {idx : Nat} {flag : Bool} {ts tfa tta : Term} {ρ : CekEnv} {σ : Stack} {v : CekValue}
    (hspec :
      (flag = true ∧
        (ts = .Apply (.Apply (.Builtin .LessThanInteger) (.Var (idx + 1))) (.Constant (.Integer 0, .AtomicType .TypeInteger)) ∨
         ts = .Apply (.Apply (.Builtin .LessThanEqualsInteger) (.Var (idx + 1))) (.Constant (.Integer (-1), .AtomicType .TypeInteger)))) ∨
       (flag = false ∧
        (ts = .Apply (.Apply (.Builtin .LessThanEqualsInteger) (.Constant (.Integer 0, .AtomicType .TypeInteger))) (.Var (idx + 1)) ∨
         ts = .Apply (.Apply (.Builtin .LessThanInteger) (.Constant (.Integer (-1), .AtomicType .TypeInteger))) (.Var (idx + 1)))))
    (hlu : ρ.lookup (idx + 1) = some v) :
    (∀ a : Int, v = .VCon (.Integer a) → cIntegerOk sv a = true →
      steps 11 (.compute σ ρ (.Case ts [tfa, tta])) =
        .compute σ ρ (if a < 0 then (if flag then tta else tfa) else (if flag then tfa else tta))) ∧
    ((∃ a : Int, v = .VCon (.Integer a) ∧ cIntegerOk sv a = false) ∨
      (∃ c : Const, (∀ a : Int, c ≠ .Integer a) ∧ v = .VCon c) ∨
      (∀ c : Const, v ≠ .VCon c) →
      steps 10 (.compute σ ρ (.Case ts [tfa, tta])) = .error) := by
  have h0_ok : cIntegerOk sv 0 = true := cIntegerOk_int (by change 0 < 2 ^ 64; omega)
  have hm1_ok : cIntegerOk sv (-1) = true := cIntegerOk_int (by change 1 < 2 ^ 64; omega)
  rcases hspec with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · refine ⟨fun a ha hok => ?_, fun herr => ?_⟩
    · subst ha
      rw [show 11 = 10 + 1 by omega, steps_add, steps_case_bin_left rfl hlu,
        eval_ltInt_on_int 0 a hok h0_ok]
      by_cases hneg : a < 0
      · simp [hneg, steps, step, constToTagAndFields]
      · simp [hneg, steps, step, constToTagAndFields]
    · rw [steps_case_bin_left rfl hlu]
      rcases herr with ⟨a, rfl, hok_f⟩ | ⟨c, hnc, rfl⟩ | hn
      · have : evalBuiltin .LessThanInteger [.VCon (.Integer 0), .VCon (.Integer a)] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          change Option.map CekValue.VCon (if cIntegerOk sv a && cIntegerOk sv 0 then some _ else none) = none
          simp [hok_f]
        rw [this]
      · have : evalBuiltin .LessThanInteger [.VCon (.Integer 0), .VCon c] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          cases c with
          | Integer a => exact absurd rfl (hnc a)
          | _ => rfl
        rw [this]
      · rw [evalBuiltin_none_of_not_vcon_right (fun _ => rfl) hn]
  · refine ⟨fun a ha hok => ?_, fun herr => ?_⟩
    · subst ha
      rw [show 11 = 10 + 1 by omega, steps_add, steps_case_bin_left rfl hlu,
        eval_leInt_on_int (-1) a hok hm1_ok]
      by_cases hneg : a < 0
      · have hle : a ≤ -1 := by omega
        simp [hneg, hle, steps, step, constToTagAndFields]
      · have hnle : ¬ a ≤ -1 := by omega
        simp [hneg, hnle, steps, step, constToTagAndFields]
    · rw [steps_case_bin_left rfl hlu]
      rcases herr with ⟨a, rfl, hok_f⟩ | ⟨c, hnc, rfl⟩ | hn
      · have : evalBuiltin .LessThanEqualsInteger [.VCon (.Integer (-1)), .VCon (.Integer a)] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          change Option.map CekValue.VCon (if cIntegerOk sv a && cIntegerOk sv (-1) then some _ else none) = none
          simp [hok_f]
        rw [this]
      · have : evalBuiltin .LessThanEqualsInteger [.VCon (.Integer (-1)), .VCon c] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          cases c with
          | Integer a => exact absurd rfl (hnc a)
          | _ => rfl
        rw [this]
      · rw [evalBuiltin_none_of_not_vcon_right (fun _ => rfl) hn]
  · refine ⟨fun a ha hok => ?_, fun herr => ?_⟩
    · subst ha
      rw [show 11 = 10 + 1 by omega, steps_add, steps_case_bin_right rfl hlu,
        eval_leInt_on_int a 0 h0_ok hok]
      by_cases hneg : a < 0
      · have hle : ¬ 0 ≤ a := by omega
        simp [hneg, hle, steps, step, constToTagAndFields]
      · have hle : 0 ≤ a := by omega
        simp [hneg, hle, steps, step, constToTagAndFields]
    · rw [steps_case_bin_right rfl hlu]
      rcases herr with ⟨a, rfl, hok_f⟩ | ⟨c, hnc, rfl⟩ | hn
      · have : evalBuiltin .LessThanEqualsInteger [.VCon (.Integer a), .VCon (.Integer 0)] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          change Option.map CekValue.VCon (if cIntegerOk sv 0 && cIntegerOk sv a then some _ else none) = none
          simp [hok_f]
        rw [this]
      · have : evalBuiltin .LessThanEqualsInteger [.VCon c, .VCon (.Integer 0)] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          cases c with
          | Integer a => exact absurd rfl (hnc a)
          | _ => rfl
        rw [this]
      · rw [evalBuiltin_none_of_not_vcon (fun _ => rfl) hn]
  · refine ⟨fun a ha hok => ?_, fun herr => ?_⟩
    · subst ha
      rw [show 11 = 10 + 1 by omega, steps_add, steps_case_bin_right rfl hlu,
        eval_ltInt_on_int a (-1) hm1_ok hok]
      by_cases hneg : a < 0
      · have hlt : ¬ (-1 < a) := by omega
        simp [hneg, hlt, steps, step, constToTagAndFields]
      · have hlt : -1 < a := by omega
        simp [hneg, hlt, steps, step, constToTagAndFields]
    · rw [steps_case_bin_right rfl hlu]
      rcases herr with ⟨a, rfl, hok_f⟩ | ⟨c, hnc, rfl⟩ | hn
      · have : evalBuiltin .LessThanInteger [.VCon (.Integer a), .VCon (.Integer (-1))] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          change Option.map CekValue.VCon (if cIntegerOk sv (-1) && cIntegerOk sv a then some _ else none) = none
          simp [hok_f]
        rw [this]
      · have : evalBuiltin .LessThanInteger [.VCon c, .VCon (.Integer (-1))] = none := by
          rw [evalBuiltin_two_vcon (fun _ => rfl)]
          cases c with
          | Integer a => exact absurd rfl (hnc a)
          | _ => rfl
        rw [this]
      · rw [evalBuiltin_none_of_not_vcon (fun _ => rfl) hn]

/-! ## Hoisted `let eq = EqualsInteger x` chain lemmas -/

omit sv in
private theorem matchEqVarConst_spec {eq : VarId} {scrut : Expr} {k : Int}
    (h : matchEqVarConst eq scrut = some k) :
    ∃ eq', (eq' == eq) = true ∧ scrut = .App (.Var eq') (intLitExpr k) := by
  unfold matchEqVarConst at h
  split at h
  · split at h
    · cases h; exact ⟨_, ‹_›, rfl⟩
    · cases h
  · cases h

omit sv in
private theorem collectIntChainViaVar_lower :
    ∀ (env : List VarId) (eq : VarId) (start : Nat) (e : Expr)
      (arms : List Expr) (fb : Expr) (te : Term),
      collectIntChainViaVar eq start e = (arms, fb) →
      lowerTotalExpr env e = some te →
      (arms ≠ [] → (lowerTotalExpr env (.Var eq)).isSome) ∧
        (lowerTotalExprList env arms).isSome ∧ (lowerTotalExpr env fb).isSome
  | env, eq, start, .Case scrut [falseArm, trueArm], arms, fb, te, hcol, hlow => by
    rw [lowerTotalExpr_case_of_list] at hlow
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hlow
    obtain ⟨ts, hts, tas, htas, rfl⟩ := hlow
    rw [lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at htas
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htas
    obtain ⟨tfa, htfa, rest_opt, hrest_opt, rfl⟩ := htas
    obtain ⟨tta, htta, rest2, hrest2, rfl⟩ := hrest_opt
    cases hrest2
    unfold collectIntChainViaVar at hcol
    split at hcol
    · next k hm =>
      split at hcol
      · next hcond =>
        simp only [beq_iff_eq] at hcond
        subst hcond
        cases hr : collectIntChainViaVar eq (start + 1) falseArm with
        | mk restArms fb' =>
          rw [hr] at hcol
          simp only [Prod.mk.injEq] at hcol
          obtain ⟨rfl, rfl⟩ := hcol
          have ih := collectIntChainViaVar_lower env eq (start + 1) falseArm restArms fb' tfa hr htfa
          obtain ⟨eq', heq', rfl⟩ := matchEqVarConst_spec hm
          have heq_some : (lowerTotalExpr env (.Var eq)).isSome := by
            rw [lowerTotalExpr_app] at hts
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hts
            obtain ⟨tf, htf, _⟩ := hts
            simp only [lowerTotalExpr, expandFix, lowerTotal] at htf ⊢
            rw [← envLookupT_eq_of_beq heq' env]
            simp [htf]
          refine ⟨fun _ => heq_some, ?_, ih.2.2⟩
          rw [lowerTotalExprList_cons, htta]
          cases hrl : lowerTotalExprList env restArms with
          | none => have h1 := ih.2.1; simp [hrl] at h1
          | some _ => simp
      · simp only [Prod.mk.injEq] at hcol
        obtain ⟨rfl, rfl⟩ := hcol
        refine ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], ?_⟩
        rw [lowerTotalExpr_case_of_list, hts, lowerTotalExprList_cons, htfa,
          lowerTotalExprList_cons, htta, lowerTotalExprList_nil]
        simp
    · simp only [Prod.mk.injEq] at hcol
      obtain ⟨rfl, rfl⟩ := hcol
      refine ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], ?_⟩
      rw [lowerTotalExpr_case_of_list, hts, lowerTotalExprList_cons, htfa,
        lowerTotalExprList_cons, htta, lowerTotalExprList_nil]
      simp
  | _, _, _, .Case _ [], _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Case _ [_], _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Case _ (_ :: _ :: _ :: _), _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Var _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Lit _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Builtin _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Error, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Lam _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Fix _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Force _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Delay _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .App _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Constr _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  | _, _, _, .Let _ _, _, _, _, hcol, hlow => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    exact ⟨fun h => absurd rfl h, by simp [lowerTotalExprList_nil], by simp [hlow]⟩
  termination_by _ _ _ e _ _ _ => sizeOf e

private theorem steps_chainViaVar_dispatch
    {env : List VarId} {eq : VarId} {eqIdx : Nat} (heq : envLookupT env eq = some eqIdx)
    {ρ : CekEnv} {σ : Stack} {a : Int}
    (hlu : ρ.lookup (eqIdx + 1) = some (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV))) :
    ∀ (start : Nat) (e : Expr) (arms : List Expr) (fb : Expr)
      (te tfb : Term) (tarms : List Term),
      start + arms.length ≤ 33 →
      collectIntChainViaVar eq start e = (arms, fb) →
      lowerTotalExpr env e = some te →
      lowerTotalExprList env arms = some tarms →
      lowerTotalExpr env fb = some tfb →
      ∃ n, steps n (.compute σ ρ te) =
        .compute σ ρ (if Int.ofNat start ≤ a ∧ a < Int.ofNat (start + arms.length) then
          tarms[(a - Int.ofNat start).toNat]!
          else tfb)
  | start, .Case scrut [falseArm, trueArm], arms, fb, te, tfb, tarms,
      hbound, hcol, hte, htarms, htfb => by
    have htarms_len : tarms.length = arms.length := lowerTotalExprList_length htarms
    unfold collectIntChainViaVar at hcol
    cases hm : matchEqVarConst eq scrut with
    | none =>
      simp only [hm, Prod.mk.injEq] at hcol
      obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
      refine ⟨0, ?_⟩
      by_cases h : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + ([] : List Expr).length)
      · simp only [Int.ofNat_eq_natCast, List.length_nil] at h; omega
      · rw [if_neg h]; rfl
    | some k =>
      simp only [hm] at hcol
      by_cases hcond : (k == Int.ofNat start) = true
      · simp only [hcond, ↓reduceIte] at hcol
        cases hr : collectIntChainViaVar eq (start + 1) falseArm with
        | mk restArms fb' =>
          rw [hr] at hcol
          simp only [Prod.mk.injEq] at hcol
          obtain ⟨rfl, rfl⟩ := hcol
          simp only [beq_iff_eq] at hcond
          subst hcond
          obtain ⟨eq', heq', rfl⟩ := matchEqVarConst_spec hm
          have heq_lookup : envLookupT env eq' = some eqIdx := by
            rw [envLookupT_eq_of_beq heq' env, heq]
          rw [lowerTotalExpr_case_of_list] at hte
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hte
          obtain ⟨ts, hts, tas, htas, rfl⟩ := hte
          rw [lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at htas
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htas
          obtain ⟨tfa, htfa, rest_opt, hrest_opt, rfl⟩ := htas
          obtain ⟨tta, htta, rest2, hrest2, rfl⟩ := hrest_opt
          cases hrest2
          rw [lowerTotalExprList_cons] at htarms
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htarms
          obtain ⟨tta', htta', trestArms, htrest, rfl⟩ := htarms
          rw [htta] at htta'; cases htta'
          have heval := (eval_eqInt_on_int (Int.ofNat start) a).1
          rw [lowerTotalExpr_app] at hts
          simp only [lowerTotalExpr, expandFix, lowerTotal, intLitExpr, Option.bind_eq_bind,
            Option.bind_some, Option.some.injEq, heq_lookup] at hts
          subst hts
          have hstep_branch : steps 7 (.compute σ ρ
              (.Case (.Apply (.Var (eqIdx + 1))
                  (.Constant (.Integer (Int.ofNat start), .AtomicType .TypeInteger))) [tfa, tta])) =
              .compute σ ρ (if a = Int.ofNat start then tta else tfa) := by
            have h6 : steps 6 (.compute σ ρ (.Case (.Apply (.Var (eqIdx + 1))
                (.Constant (.Integer (Int.ofNat start), .AtomicType .TypeInteger))) [tfa, tta])) =
                .ret (.caseScrutinee [tfa, tta] ρ :: σ)
                  (.VCon (.Bool (decide (a = Int.ofNat start)))) := by
              have hstep5 : steps 5 (.compute σ ρ (.Case (.Apply (.Var (eqIdx + 1))
                  (.Constant (.Integer (Int.ofNat start), .AtomicType .TypeInteger))) [tfa, tta])) =
                  .ret (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV)) ::
                      .caseScrutinee [tfa, tta] ρ :: σ)
                    (.VCon (.Integer (Int.ofNat start))) := by
                simp [steps, step, hlu]
              rw [show (6 : Nat) = 5 + 1 by omega, steps_add 5 1, hstep5]
              have heval' : evalBuiltin .EqualsInteger [.VCon (.Integer (start : Int)), .VCon (.Integer a)] =
                  some (.VCon (.Bool (decide (a = (start : Int))))) := by
                simpa [Int.ofNat_eq_natCast] using heval
              simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail]
              rw [heval']
            rw [show (7 : Nat) = 6 + 1 by omega, steps_add 6 1, h6]
            by_cases heq_a : a = Int.ofNat start
            · subst heq_a; simp [steps, step, constToTagAndFields]
            · have hdec : decide (a = Int.ofNat start) = false := decide_eq_false heq_a
              rw [hdec, if_neg heq_a]; simp [steps, step, constToTagAndFields]
          by_cases heq_a : a = Int.ofNat start
          · refine ⟨7, ?_⟩
            rw [hstep_branch, if_pos heq_a]
            have h_in : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + (trueArm :: restArms).length) := by
              subst heq_a; simp only [Int.ofNat_eq_natCast, List.length_cons]; omega
            rw [if_pos h_in]
            subst heq_a; simp
          · have ih := steps_chainViaVar_dispatch (σ := σ) heq hlu (start + 1) falseArm restArms fb' tfa tfb trestArms
              (by simp only [List.length_cons] at hbound; omega) hr htfa htrest htfb
            obtain ⟨n_rest, hn_rest⟩ := ih
            refine ⟨7 + n_rest, ?_⟩
            rw [steps_add 7 n_rest, hstep_branch, if_neg heq_a, hn_rest]
            by_cases h_in : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + (trueArm :: restArms).length)
            · have heq' : a ≠ (start : Int) := by simpa [Int.ofNat_eq_natCast] using heq_a
              have h_in_rest : Int.ofNat (start + 1) ≤ a ∧ a < Int.ofNat (start + 1 + restArms.length) := by
                simp only [Int.ofNat_eq_natCast, List.length_cons] at h_in ⊢; omega
              rw [if_pos h_in, if_pos h_in_rest]
              congr 1
              have hsucc : (a - Int.ofNat start).toNat = (a - Int.ofNat (start + 1)).toNat + 1 := by
                simp only [Int.ofNat_eq_natCast] at h_in ⊢; omega
              rw [hsucc]; rfl
            · have h_out_rest : ¬ (Int.ofNat (start + 1) ≤ a ∧ a < Int.ofNat (start + 1 + restArms.length)) := by
                simp only [Int.ofNat_eq_natCast, List.length_cons] at h_in ⊢; omega
              rw [if_neg h_in, if_neg h_out_rest]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hcol
        obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
        refine ⟨0, ?_⟩
        by_cases h : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + ([] : List Expr).length)
        · simp only [Int.ofNat_eq_natCast, List.length_nil] at h; omega
        · rw [if_neg h]; rfl
  | start, .Case _ [], _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    by_cases h : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + ([] : List Expr).length)
    · simp only [Int.ofNat_eq_natCast, List.length_nil] at h; omega
    · rw [if_neg h]; rfl
  | start, .Case _ [_], _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    by_cases h : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + ([] : List Expr).length)
    · simp only [Int.ofNat_eq_natCast, List.length_nil] at h; omega
    · rw [if_neg h]; rfl
  | start, .Case _ (_ :: _ :: _ :: _), _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩
    by_cases h : Int.ofNat start ≤ a ∧ a < Int.ofNat (start + ([] : List Expr).length)
    · simp only [Int.ofNat_eq_natCast, List.length_nil] at h; omega
    · rw [if_neg h]; rfl
  | start, .Var _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Lit _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Builtin _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Error, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Lam _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Fix _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Force _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Delay _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .App _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Constr _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl
  | start, .Let _ _, _, _, _, tfb, _, _, hcol, hte, _, htfb => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol
    obtain ⟨rfl, rfl⟩ := hcol; rw [hte] at htfb; cases htfb
    refine ⟨0, ?_⟩; rw [if_neg (by simp only [Int.ofNat_eq_natCast, List.length_nil]; omega)]; rfl

private theorem steps_let_partial_eqInt {idx : Nat} {tbody : Term} {ρ : CekEnv} {σ : Stack}
    {a : Int} (hlu : ρ.lookup (idx + 1) = some (.VCon (.Integer a))) :
    steps 9 (.compute σ ρ (.Apply (.Lam 0 tbody) (.Apply (.Builtin .EqualsInteger) (.Var (idx + 1))))) =
      .compute σ (ρ.extend (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV))) tbody := by
  have hea : expectedArgs .EqualsInteger = .more .argV (.one .argV) := rfl
  simp [steps, step, hlu, hea, ExpectedArgs.head, ExpectedArgs.tail]

omit sv in
private theorem renameTermList_length (r : Nat → Nat) :
    ∀ (ts : List Term), (renameTermList r ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [renameTermList, renameTermList_length r ts]

omit sv in
private theorem renameTermList_getElem {r : Nat → Nat} :
    ∀ (ts : List Term) (i : Nat), i < ts.length →
      (renameTermList r ts)[i]! = renameTerm r (ts[i]!)
  | _ :: _, 0, _ => rfl
  | _ :: ts, i + 1, hi => by
    have hi' : i < ts.length := by simp only [List.length_cons] at hi; omega
    exact renameTermList_getElem ts i hi'

omit sv in
private def shiftAt (m n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ m then n else n + 1

omit sv in
private theorem shiftAt_zero : shiftAt 0 = Moist.Verified.shiftRename 1 := by
  funext n; cases n <;> simp [shiftAt, Moist.Verified.shiftRename]

omit sv in
private theorem liftRename_shiftAt (m : Nat) :
    Moist.Verified.liftRename (shiftAt m) = shiftAt (m + 1) := by
  funext n
  cases n with
  | zero => simp [Moist.Verified.liftRename, shiftAt]
  | succ k =>
    cases k with
    | zero => simp [Moist.Verified.liftRename, shiftAt]
    | succ j =>
      simp only [Moist.Verified.liftRename, shiftAt]
      by_cases hm : j + 1 ≤ m
      · have hm2 : j + 2 ≤ m + 1 := by omega
        simp [hm, hm2]
      · have hm2 : ¬ (j + 2 ≤ m + 1) := by omega
        simp [hm, hm2]

omit sv in
private theorem shiftAt_closedAt_fwd :
    ∀ (t : Term) (k m : Nat),
      closedAt (k + m + 1) (renameTerm (shiftAt m) t) = true → closedAt (k + m) t = true
  | .Var n, k, m, h => by
    simp only [renameTerm, closedAt, decide_eq_true_eq, shiftAt] at h ⊢
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases hm : n ≤ m
      · simp [h0, hm] at h ⊢; omega
      · simp [h0, hm] at h ⊢; omega
  | .Constant _, _, _, _ => by simp [closedAt]
  | .Builtin _, _, _, _ => by simp [closedAt]
  | .Error, _, _, _ => by simp [closedAt]
  | .Lam _ b, k, m, h => by
    simp only [renameTerm, closedAt, liftRename_shiftAt] at h ⊢
    exact shiftAt_closedAt_fwd b k (m + 1) (by simpa [Nat.add_assoc] using h)
  | .Force b, k, m, h => by
    simp only [renameTerm, closedAt] at h ⊢
    exact shiftAt_closedAt_fwd b k m h
  | .Delay b, k, m, h => by
    simp only [renameTerm, closedAt] at h ⊢
    exact shiftAt_closedAt_fwd b k m h
  | .Apply f a, k, m, h => by
    simp only [renameTerm, closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨shiftAt_closedAt_fwd f k m h.1, shiftAt_closedAt_fwd a k m h.2⟩
  | .Constr _ es, k, m, h => by
    simp only [renameTerm, closedAt] at h ⊢
    exact shiftAtList_closedAt_fwd es k m h
  | .Case s alts, k, m, h => by
    simp only [renameTerm, closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨shiftAt_closedAt_fwd s k m h.1, shiftAtList_closedAt_fwd alts k m h.2⟩
where
  shiftAtList_closedAt_fwd :
      ∀ (ts : List Term) (k m : Nat),
        closedAtList (k + m + 1) (renameTermList (shiftAt m) ts) = true →
        closedAtList (k + m) ts = true
    | [], _, _, _ => by simp [closedAtList]
    | t :: ts, k, m, h => by
      simp only [renameTermList, closedAtList, Bool.and_eq_true] at h ⊢
      exact ⟨shiftAt_closedAt_fwd t k m h.1, shiftAtList_closedAt_fwd ts k m h.2⟩

omit sv in
private theorem closedAt_of_renameTerm_shift1 (k : Nat) (t : Term)
    (h : closedAt (k + 1) (renameTerm (Moist.Verified.shiftRename 1) t) = true) :
    closedAt k t = true := by
  rw [← shiftAt_zero] at h
  exact shiftAt_closedAt_fwd t k 0 h

omit sv in
private theorem closedAtList_of_renameTermList_shift1 :
    ∀ (k : Nat) (ts : List Term),
      closedAtList (k + 1) (renameTermList (Moist.Verified.shiftRename 1) ts) = true →
      closedAtList k ts = true
  | _, [], _ => by simp [closedAtList]
  | k, t :: ts, h => by
    simp only [renameTermList, closedAtList, Bool.and_eq_true] at h ⊢
    exact ⟨closedAt_of_renameTerm_shift1 k t h.1, closedAtList_of_renameTermList_shift1 k ts h.2⟩

omit sv in
private theorem collectIntChainViaVar_closedAt :
    ∀ (env : List VarId) (eq : VarId) (start : Nat) (e : Expr)
      (arms : List Expr) (fb : Expr) (te tfb : Term) (tarms : List Term) (k : Nat),
      collectIntChainViaVar eq start e = (arms, fb) →
      lowerTotalExpr env e = some te →
      lowerTotalExprList env arms = some tarms →
      lowerTotalExpr env fb = some tfb →
      closedAt k te = true →
      closedAtList k tarms = true ∧ closedAt k tfb = true
  | env, eq, start, .Case scrut [falseArm, trueArm], arms, fb, te, tfb, tarms, k,
      hcol, hte, htarms, htfb, hcl => by
    rw [lowerTotalExpr_case_of_list] at hte
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hte
    obtain ⟨ts, hts, tas, htas, rfl⟩ := hte
    rw [lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil] at htas
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htas
    obtain ⟨tfa, htfa, rest_opt, hrest_opt, rfl⟩ := htas
    obtain ⟨tta, htta, rest2, hrest2, rfl⟩ := hrest_opt
    cases hrest2
    simp only [closedAt, closedAtList, Bool.and_eq_true, Bool.and_true] at hcl
    unfold collectIntChainViaVar at hcol
    split at hcol
    · next k' hm =>
      split at hcol
      · next hcond =>
        cases hr : collectIntChainViaVar eq (start + 1) falseArm with
        | mk restArms fb' =>
          rw [hr] at hcol
          simp only [Prod.mk.injEq] at hcol
          obtain ⟨rfl, rfl⟩ := hcol
          rw [lowerTotalExprList_cons] at htarms
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at htarms
          obtain ⟨tta', htta', trestArms, htrest, rfl⟩ := htarms
          rw [htta] at htta'; cases htta'
          obtain ⟨hcl_rest, hcl_fb⟩ := collectIntChainViaVar_closedAt env eq (start + 1) falseArm
            restArms fb' tfa tfb trestArms k hr htfa htrest htfb hcl.2.1
          exact ⟨by simp [closedAtList, hcl.2.2, hcl_rest], hcl_fb⟩
      · simp only [Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
        rw [lowerTotalExprList_nil] at htarms; cases htarms
        rw [lowerTotalExpr_case_of_list, hts, lowerTotalExprList_cons, htfa,
          lowerTotalExprList_cons, htta, lowerTotalExprList_nil] at htfb
        cases htfb; exact ⟨by simp [closedAtList], by simp [closedAt, closedAtList, hcl]⟩
    · simp only [Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
      rw [lowerTotalExprList_nil] at htarms; cases htarms
      rw [lowerTotalExpr_case_of_list, hts, lowerTotalExprList_cons, htfa,
        lowerTotalExprList_cons, htta, lowerTotalExprList_nil] at htfb
      cases htfb; exact ⟨by simp [closedAtList], by simp [closedAt, closedAtList, hcl]⟩
  | _, _, _, .Case _ [], _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Case _ [_], _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Case _ (_ :: _ :: _ :: _), _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Var _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Lit _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Builtin _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Error, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Lam _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Fix _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Force _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Delay _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .App _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Constr _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  | _, _, _, .Let _ _, _, _, _, _, _, _, hcol, hte, htarms, htfb, hcl => by
    simp only [collectIntChainViaVar, Prod.mk.injEq] at hcol; obtain ⟨rfl, rfl⟩ := hcol
    rw [hte] at htfb; cases htfb; rw [lowerTotalExprList_nil] at htarms; cases htarms; exact ⟨by simp [closedAtList], hcl⟩
  termination_by _ _ _ e _ _ _ _ _ _ => sizeOf e

/-! ## Lowering & execution of `rewriteNonNegChain` -/

omit sv in
private def isErrorExpr : Expr → Bool
  | .Error => true
  | _ => false

private theorem rewriteNonNegChain_rhs_spec {env : List VarId} {x : VarId} {idx : Nat}
    {posArm : Expr} {arms : List Expr} {fb : Expr} {eqCheck : Bool} {tarms : List Term} {tfb : Term}
    (hidx : envLookupT env x = some idx)
    (hextr : extractChain x posArm = (arms, fb, eqCheck))
    (hlen_lo : 3 ≤ arms.length) (hlen_hi : arms.length ≤ 33) (heq_ok : eqCheck = true)
    (htarms : lowerTotalExprList env arms = some tarms)
    (htfb : lowerTotalExpr env fb = some tfb)
    (htarms_len : tarms.length = arms.length) :
    ∃ tpos_new : Term,
      lowerTotalExpr env (rewriteNonNegChain x posArm) = some tpos_new ∧
      (∀ k, closedAt k (.Var (idx + 1)) = true → closedAtList k tarms = true →
        closedAt k tfb = true → closedAt k tpos_new = true) ∧
      (∀ (ρ : CekEnv) (σ : Stack) (a : Int),
        ρ.lookup (idx + 1) = some (.VCon (.Integer a)) →
        cIntegerOk sv a = true → 0 ≤ a →
        ∃ m, steps m (.compute σ ρ tpos_new) =
          if a < Int.ofNat arms.length then .compute σ ρ (tarms[a.toNat]!)
          else if isErrorExpr fb then .error else .compute σ ρ tfb) := by
  have htx : lowerTotalExpr env (.Var x) = some (.Var (idx + 1)) := by
    simp [lowerTotalExpr, expandFix, lowerTotal, hidx]
  have hcond_len : (3 ≤ arms.length && arms.length ≤ 33 && eqCheck) = true := by
    simp [hlen_lo, hlen_hi, heq_ok]
  by_cases hfb_err : fb = .Error
  · subst hfb_err
    have hrew : rewriteNonNegChain x posArm = .Case (.Var x) arms := by
      unfold rewriteNonNegChain; rw [hextr]; dsimp only; rw [if_pos hcond_len]
    simp only [lowerTotalExpr, expandFix, lowerTotal] at htfb
    cases htfb
    have hlow_new : lowerTotalExpr env (rewriteNonNegChain x posArm) =
        some (.Case (.Var (idx + 1)) tarms) := by
      rw [hrew, lowerTotalExpr_case_of_list, htx, htarms]; rfl
    refine ⟨.Case (.Var (idx + 1)) tarms, hlow_new, ?_, ?_⟩
    · intro k hclx hcl_arms _
      simp [closedAt, hclx, hcl_arms]
    · intro ρ σ a hlu _ ha_ge
      refine ⟨3, ?_⟩
      by_cases hlt : a < Int.ofNat arms.length
      · have ha_lt : a.toNat < tarms.length := by simp only [Int.ofNat_eq_natCast] at hlt; omega
        have h_get : tarms[a.toNat]? = some (tarms[a.toNat]) := List.getElem?_eq_getElem ha_lt
        rw [if_pos hlt, getElem!_pos tarms a.toNat ha_lt]
        simp [steps, step, hlu, constToTagAndFields, ha_ge, h_get]
      · have ha_ge_len : tarms.length ≤ a.toNat := by simp only [Int.ofNat_eq_natCast] at hlt; omega
        have h_get : tarms[a.toNat]? = none := List.getElem?_eq_none ha_ge_len
        rw [if_neg hlt]; simp only [isErrorExpr, ↓reduceIte]
        simp [steps, step, hlu, constToTagAndFields, ha_ge, h_get]
  · have hrew_eq : rewriteNonNegChain x posArm =
        .Case (ltIntExpr (intLitExpr (Int.ofNat (arms.length - 1))) (.Var x))
          [.Case (.Var x) arms, fb] := by
      unfold rewriteNonNegChain; rw [hextr]; dsimp only; rw [if_pos hcond_len]
      cases fb with
      | Error => exact absurd rfl hfb_err
      | _ => rfl
    let tpos_new := Term.Case (.Apply (.Apply (.Builtin .LessThanInteger)
        (.Constant (.Integer (Int.ofNat (arms.length - 1)), .AtomicType .TypeInteger))) (.Var (idx + 1)))
      [Term.Case (.Var (idx + 1)) tarms, tfb]
    have hlow_new : lowerTotalExpr env (rewriteNonNegChain x posArm) = some tpos_new := by
      rw [hrew_eq]
      unfold ltIntExpr intLitExpr
      rw [lowerTotalExpr_case_of_list, lowerTotalExpr_app, lowerTotalExpr_app]
      simp only [lowerTotalExpr, expandFix, lowerTotal, Option.bind_eq_bind, Option.bind_some, hidx]
      rw [lowerTotalExprList_cons, lowerTotalExprList_cons, lowerTotalExprList_nil]
      have h_arm : lowerTotalExpr env (Expr.Case (Expr.Var x) arms) =
          some (Term.Case (Term.Var (idx + 1)) tarms) := by
        rw [lowerTotalExpr_case_of_list, htx, htarms]; rfl
      rw [h_arm, htfb]; rfl
    refine ⟨tpos_new, hlow_new, ?_, ?_⟩
    · intro k hclx hcl_arms hcl_fb
      simp only [closedAt, decide_eq_true_eq] at hclx
      simp only [tpos_new, closedAt, closedAtList, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]
      exact ⟨⟨trivial, hclx⟩, ⟨hclx, hcl_arms⟩, hcl_fb⟩
    · intro ρ σ a hlu ha_ok ha_ge
      have hn_ok : cIntegerOk sv (Int.ofNat (arms.length - 1)) = true := cIntegerOk_nat_le_33 (by omega)
      have hgt := eval_ltInt_on_int a (Int.ofNat (arms.length - 1)) hn_ok ha_ok
      by_cases hlt : a < Int.ofNat arms.length
      · have hnlt : ¬ (Int.ofNat (arms.length - 1) < a) := by
          simp only [Int.ofNat_eq_natCast] at hlt ⊢; omega
        have ha_lt : a.toNat < tarms.length := by simp only [Int.ofNat_eq_natCast] at hlt; omega
        have h_get : tarms[a.toNat]? = some (tarms[a.toNat]) := List.getElem?_eq_getElem ha_lt
        refine ⟨14, ?_⟩
        rw [if_pos hlt, getElem!_pos tarms a.toNat ha_lt]
        dsimp only [tpos_new]
        rw [show (14 : Nat) = (10 + 1) + 3 by omega, steps_add (10 + 1) 3, steps_add 10 1,
          steps_case_bin_right (b := .LessThanInteger) rfl hlu, hgt]
        have h_case_true : steps 1 (.ret (.caseScrutinee [Term.Case (.Var (idx + 1)) tarms, tfb] ρ :: σ)
            (.VCon (.Bool (decide (Int.ofNat (arms.length - 1) < a))))) =
            .compute σ ρ (.Case (.Var (idx + 1)) tarms) := by
          rw [decide_eq_false hnlt]; simp [steps, step, constToTagAndFields]
        rw [h_case_true]
        simp [steps, step, hlu, constToTagAndFields, ha_ge, h_get]
      · have hgt_true : Int.ofNat (arms.length - 1) < a := by
          simp only [Int.ofNat_eq_natCast] at hlt ⊢; omega
        refine ⟨11, ?_⟩
        rw [if_neg hlt, if_neg (by cases fb with | Error => exact absurd rfl hfb_err | _ => simp [isErrorExpr])]
        dsimp only [tpos_new]
        rw [show (11 : Nat) = 10 + 1 by omega, steps_add 10 1,
          steps_case_bin_right (b := .LessThanInteger) rfl hlu, hgt]
        rw [decide_eq_true hgt_true]
        simp [steps, step, constToTagAndFields]

private theorem rewriteNonNegChain_spec {env : List VarId} {x : VarId} {idx : Nat}
    {posArm : Expr} {tpos : Term} {arms : List Expr} {fb : Expr} {eqCheck : Bool}
    (hidx : envLookupT env x = some idx)
    (hextr : extractChain x posArm = (arms, fb, eqCheck))
    (hlen_lo : 3 ≤ arms.length) (hlen_hi : arms.length ≤ 33) (heq_ok : eqCheck = true)
    (hpos : lowerTotalExpr env posArm = some tpos) :
    ∃ (isShift : Bool) (tarms : List Term) (tfb tpos_new : Term),
      lowerTotalExprList env arms = some tarms ∧
      lowerTotalExpr env fb = some tfb ∧
      lowerTotalExpr env (rewriteNonNegChain x posArm) = some tpos_new ∧
      tarms.length = arms.length ∧
      (∀ k, closedAt k (.Var (idx + 1)) = true → closedAt k tpos = true → closedAt k tpos_new = true) ∧
      (∀ (ρ : CekEnv) (σ : Stack) (a : Int),
        ρ.lookup (idx + 1) = some (.VCon (.Integer a)) →
        cIntegerOk sv a = true → 0 ≤ a →
        (∃ n, steps n (.compute σ ρ tpos) =
          if isShift then
            let ρ' := ρ.extend (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV))
            .compute σ ρ' (renameTerm (Moist.Verified.shiftRename 1)
              (if a < Int.ofNat arms.length then tarms[a.toNat]! else tfb))
          else
            .compute σ ρ (if a < Int.ofNat arms.length then tarms[a.toNat]! else tfb)) ∧
        (∃ m, steps m (.compute σ ρ tpos_new) =
          if a < Int.ofNat arms.length then .compute σ ρ (tarms[a.toNat]!)
          else if isErrorExpr fb then .error else .compute σ ρ tfb)) := by
  have fallback : collectIntChain x 0 posArm = (arms, fb) →
      ∃ (isShift : Bool) (tarms : List Term) (tfb tpos_new : Term),
        lowerTotalExprList env arms = some tarms ∧
        lowerTotalExpr env fb = some tfb ∧
        lowerTotalExpr env (rewriteNonNegChain x posArm) = some tpos_new ∧
        tarms.length = arms.length ∧
        (∀ k, closedAt k (.Var (idx + 1)) = true → closedAt k tpos = true → closedAt k tpos_new = true) ∧
        (∀ (ρ : CekEnv) (σ : Stack) (a : Int),
          ρ.lookup (idx + 1) = some (.VCon (.Integer a)) →
          cIntegerOk sv a = true → 0 ≤ a →
          (∃ n, steps n (.compute σ ρ tpos) =
            if isShift then
              let ρ' := ρ.extend (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV))
              .compute σ ρ' (renameTerm (Moist.Verified.shiftRename 1)
                (if a < Int.ofNat arms.length then tarms[a.toNat]! else tfb))
            else
              .compute σ ρ (if a < Int.ofNat arms.length then tarms[a.toNat]! else tfb)) ∧
          (∃ m, steps m (.compute σ ρ tpos_new) =
            if a < Int.ofNat arms.length then .compute σ ρ (tarms[a.toNat]!)
            else if isErrorExpr fb then .error else .compute σ ρ tfb)) := by
    intro hcol
    have hcol_low := collectIntChain_lower env x 0 posArm arms fb tpos hcol hpos
    obtain ⟨tarms, htarms⟩ := Option.isSome_iff_exists.mp hcol_low.2.1
    obtain ⟨tfb, htfb⟩ := Option.isSome_iff_exists.mp hcol_low.2.2
    have htarms_len : tarms.length = arms.length := lowerTotalExprList_length htarms
    obtain ⟨tpos_new, hlow_new, hcl_new, h_rhs⟩ :=
      rewriteNonNegChain_rhs_spec hidx hextr hlen_lo hlen_hi heq_ok htarms htfb htarms_len
    refine ⟨false, tarms, tfb, tpos_new, htarms, htfb, hlow_new, htarms_len, ?_, ?_⟩
    · intro k hclx hkt
      obtain ⟨hcl_arms, hcl_fb⟩ := collectIntChain_closedAt env x 0 posArm arms fb tpos tfb tarms k
        hcol hpos htarms htfb hkt
      exact hcl_new k hclx hcl_arms hcl_fb
    · intro ρ σ a hlu ha_ok ha_ge
      refine ⟨?_, h_rhs ρ σ a hlu ha_ok ha_ge⟩
      obtain ⟨n, hn⟩ := steps_chain_dispatch hidx hlu 0 posArm arms fb tpos tfb tarms
        (by omega) hcol hpos htarms htfb
      refine ⟨n, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hn]
      by_cases hlt : a < Int.ofNat arms.length
      · have h_in : Int.ofNat 0 ≤ a ∧ a < Int.ofNat (0 + arms.length) := by
          rw [Nat.zero_add]; simp only [Int.ofNat_eq_natCast] at hlt ⊢; omega
        have hsub : (a - Int.ofNat 0).toNat = a.toNat := by simp
        rw [if_pos h_in, if_pos hlt, hsub]
      · have h_out : ¬ (Int.ofNat 0 ≤ a ∧ a < Int.ofNat (0 + arms.length)) := by
          rw [Nat.zero_add]; simp only [Int.ofNat_eq_natCast] at hlt ⊢; omega
        rw [if_neg h_out, if_neg hlt]
  by_cases hlet : ∃ eq y er body, posArm = .Let [(eq, .App (.Builtin .EqualsInteger) (.Var y), er)] body ∧
      (y == x) = true ∧ (eq == x) = false
  · obtain ⟨eq, y, er, body, rfl, hyx, heqx⟩ := hlet
    have hextr' : extractChain x (.Let [(eq, .App (.Builtin .EqualsInteger) (.Var y), er)] body) =
        (arms, fb, eqCheck) := hextr
    cases hcol_p : collectIntChainViaVar eq 0 body with
    | mk arms' fb' =>
      unfold extractChain at hextr'
      dsimp only at hextr'
      rw [hyx, heqx] at hextr'
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, hcol_p, Prod.mk.injEq] at hextr'
      rcases hextr' with ⟨h_a, h_f, h_eqFree⟩
      have hcol : collectIntChainViaVar eq 0 body = (arms, fb) := by rw [hcol_p, h_a, h_f]
      rw [h_a, h_f, heq_ok] at h_eqFree
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h_eqFree
      rcases h_eqFree with ⟨harms_free, hfb_free⟩
      rw [lowerTotalExpr_let_single] at hpos
      have hy_eq : envLookupT env y = some idx := by
        rw [envLookupT_eq_of_beq hyx env, hidx]
      have h_rhs_low : lowerTotalExpr env (.App (.Builtin .EqualsInteger) (.Var y)) =
          some (.Apply (.Builtin .EqualsInteger) (.Var (idx + 1))) := by
        rw [lowerTotalExpr_app]
        simp [lowerTotalExpr, expandFix, lowerTotal, hy_eq]
      rw [h_rhs_low] at hpos
      simp only [Option.bind_some, Option.map_eq_some_iff] at hpos
      obtain ⟨tbody, hbody, rfl⟩ := hpos
      have hcol_low := collectIntChainViaVar_lower (eq :: env) eq 0 body arms fb tbody hcol hbody
      obtain ⟨tarms_eq, htarms_eq⟩ := Option.isSome_iff_exists.mp hcol_low.2.1
      obtain ⟨tfb_eq, htfb_eq⟩ := Option.isSome_iff_exists.mp hcol_low.2.2
      have harms_nf : ∀ a ∈ arms, (freeVars a).contains eq = false := by
        intro a ha
        cases hfc : (freeVars a).contains eq with
        | false => rfl
        | true =>
          have : arms.any (fun a => (freeVars a).contains eq) = true :=
            List.any_eq_true.mpr ⟨a, ha, hfc⟩
          simp [this] at harms_free
      have hpre_arms := lowerTotalExprList_prepend_unused env eq arms harms_nf
      rw [htarms_eq] at hpre_arms
      cases htarms_opt : lowerTotalExprList env arms with
      | none => simp [htarms_opt] at hpre_arms
      | some tarms =>
        rw [htarms_opt] at hpre_arms
        simp only [Option.map_some, Option.some.injEq] at hpre_arms
        have hpre_fb := lowerTotalExpr_prepend_unused env eq fb hfb_free
        rw [htfb_eq] at hpre_fb
        cases htfb_opt : lowerTotalExpr env fb with
        | none => simp [htfb_opt] at hpre_fb
        | some tfb =>
          rw [htfb_opt] at hpre_fb
          simp only [Option.map_some, Option.some.injEq] at hpre_fb
          have htarms_len : tarms.length = arms.length := lowerTotalExprList_length htarms_opt
          obtain ⟨tpos_new, hlow_new, hcl_new, h_rhs⟩ :=
            rewriteNonNegChain_rhs_spec hidx hextr hlen_lo hlen_hi heq_ok htarms_opt htfb_opt htarms_len
          refine ⟨true, tarms, tfb, tpos_new, rfl, rfl, hlow_new, htarms_len, ?_, ?_⟩
          · intro k hclx hkt
            simp only [closedAt, Bool.and_eq_true] at hkt
            obtain ⟨hcl_arms_eq, hcl_fb_eq⟩ := collectIntChainViaVar_closedAt (eq :: env) eq 0 body arms fb
              tbody tfb_eq tarms_eq (k + 1) hcol hbody htarms_eq htfb_eq hkt.1
            rw [hpre_arms] at hcl_arms_eq
            rw [hpre_fb] at hcl_fb_eq
            exact hcl_new k hclx
              (closedAtList_of_renameTermList_shift1 k tarms hcl_arms_eq)
              (closedAt_of_renameTerm_shift1 k tfb hcl_fb_eq)
          · intro ρ σ a hlu ha_ok ha_ge
            refine ⟨?_, h_rhs ρ σ a hlu ha_ok ha_ge⟩
            let vEq : CekValue := .VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV)
            have hlu_eq : (ρ.extend vEq).lookup (0 + 1) = some vEq := rfl
            have heq_refl : (eq == eq) = true := by rw [VarId.beq_true_iff]; exact ⟨rfl, rfl⟩
            have heq_lookup : envLookupT (eq :: env) eq = some 0 := by
              simp [envLookupT, envLookupT.go, heq_refl]
            obtain ⟨n, hn⟩ := steps_chainViaVar_dispatch heq_lookup hlu_eq 0 body arms fb tbody tfb_eq tarms_eq
              (by omega) hcol hbody htarms_eq htfb_eq
            refine ⟨9 + n, ?_⟩
            rw [steps_add 9 n, steps_let_partial_eqInt hlu, hn]
            simp only [↓reduceIte]
            subst hpre_arms hpre_fb
            by_cases hlt : a < Int.ofNat arms.length
            · have h_in : Int.ofNat 0 ≤ a ∧ a < Int.ofNat (0 + arms.length) := by
                rw [Nat.zero_add]; simp only [Int.ofNat_eq_natCast] at hlt ⊢; omega
              have hsub : (a - Int.ofNat 0).toNat = a.toNat := by simp
              have ha_lt : a.toNat < tarms.length := by simp only [Int.ofNat_eq_natCast] at hlt; omega
              rw [if_pos h_in, if_pos hlt, hsub, renameTermList_getElem tarms a.toNat ha_lt]
            · have h_out : ¬ (Int.ofNat 0 ≤ a ∧ a < Int.ofNat (0 + arms.length)) := by
                rw [Nat.zero_add]; simp only [Int.ofNat_eq_natCast] at hlt ⊢; omega
              rw [if_neg h_out, if_neg hlt]
  · refine fallback ?_
    unfold extractChain at hextr
    split at hextr
    · next eq y er body =>
      split at hextr
      · next hc =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact absurd ⟨eq, y, er, body, rfl, hc.1, hc.2⟩ hlet
      · simp only [Prod.mk.injEq] at hextr
        exact Prod.ext hextr.1 hextr.2.1
    · simp only [Prod.mk.injEq] at hextr
      exact Prod.ext hextr.1 hextr.2.1

/-! ## Soundness of guarded integer switch rewrite -/

theorem guarded_intSwitch_refines (scrut negArm posArm : Expr) (x : VarId) (flag : Bool)
    (hm : matchLowerZeroGuard scrut = some (x, flag)) :
    MIRCtxRefines
      (.Case scrut (if flag then [posArm, negArm] else [negArm, posArm]))
      (.Case scrut (if flag then [rewriteNonNegChain x posArm, negArm]
                    else [negArm, rewriteNonNegChain x posArm])) := by
  intro env
  have hextr_ref : ∃ arms fb eqCheck, extractChain x posArm = (arms, fb, eqCheck) := ⟨_, _, _, rfl⟩
  obtain ⟨arms, fb, eqCheck, hextr⟩ := hextr_ref
  by_cases hlen : (3 ≤ arms.length && arms.length ≤ 33 && eqCheck) = true
  · have hlen' : (3 ≤ arms.length ∧ arms.length ≤ 33) ∧ eqCheck = true := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hlen
    cases hs : lowerTotalExpr env scrut with
    | none =>
      cases flag <;>
      · simp only [lowerTotalExpr_case_of_list, hs]
        exact ⟨fun h => absurd h (by simp), trivial⟩
    | some ts =>
      obtain ⟨idx, hidx, _, hspec⟩ := matchLowerZeroGuard_lower hm hs
      have hid_lt : idx < env.length := envLookupT_bound env x idx hidx
      cases hneg : lowerTotalExpr env negArm with
      | none =>
        cases flag <;>
        · cases h1 : lowerTotalExpr env posArm <;>
          cases h2 : lowerTotalExpr env (rewriteNonNegChain x posArm) <;>
          simp [lowerTotalExpr_case_of_list, lowerTotalExprList_cons, lowerTotalExprList_nil,
            hs, hneg, h1, h2]
      | some tneg =>
        cases hpos : lowerTotalExpr env posArm with
        | none =>
          cases flag <;>
          · cases h2 : lowerTotalExpr env (rewriteNonNegChain x posArm) <;>
            simp [lowerTotalExpr_case_of_list, lowerTotalExprList_cons, lowerTotalExprList_nil,
              hs, hneg, hpos, h2]
        | some tpos =>
          obtain ⟨isShift, tarms, tfb, tpos_new, htarms, htfb, hpos_new, htarms_len, hcl_pos_new, hrun⟩ :=
            rewriteNonNegChain_spec hidx hextr hlen'.1.1 hlen'.1.2 hlen'.2 hpos
          have hcl_s := lowerTotalExpr_closedAt hs
          have hcl_neg := lowerTotalExpr_closedAt hneg
          have hcl_fb := lowerTotalExpr_closedAt htfb
          have hcl_arms := lowerTotalExprList_closedAt htarms
          have hfb_err_term : fb = .Error → tfb = .Error := by
            intro h; subst h; simp [lowerTotalExpr, expandFix, lowerTotal] at htfb; exact htfb.symm
          have h_var_closed : ∀ k, closedAt k ts = true → closedAt k (.Var (idx + 1)) = true := by
            intro k hkts
            rcases hspec with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;>
              simp only [closedAt, Bool.and_eq_true] at hkts
            · simpa [closedAt] using hkts.1.2
            · simpa [closedAt] using hkts.1.2
            · simpa [closedAt] using hkts.2
            · simpa [closedAt] using hkts.2
          have h_open : ∀ (tfa₁ tta₁ tfa₂ tta₂ : Term),
              ((flag = true ∧ tfa₁ = tpos ∧ tta₁ = tneg ∧ tfa₂ = tpos_new ∧ tta₂ = tneg) ∨
               (flag = false ∧ tfa₁ = tneg ∧ tta₁ = tpos ∧ tfa₂ = tneg ∧ tta₂ = tpos_new)) →
              OpenRefines env.length (.Case ts [tfa₁, tta₁]) (.Case ts [tfa₂, tta₂]) := by
            intro tfa₁ tta₁ tfa₂ tta₂ hcfg k j hkj ρ₁ ρ₂ henv i hi σ₁ σ₂ hσ
            cases i with
            | zero => exact obsRefinesK_zero_compute
            | succ i' =>
              obtain ⟨v₁, v₂, hv₁, hv₂, hv⟩ := henv (idx + 1) (Nat.succ_pos _) (by omega)
              have hd₁ := steps_lowerZeroGuard_dispatch (tfa := tfa₁) (tta := tta₁) (σ := σ₁) hspec hv₁
              have hd₂ := steps_lowerZeroGuard_dispatch (tfa := tfa₂) (tta := tta₂) (σ := σ₂) hspec hv₂
              have hv_rel : ValueRel Guard.trivial j v₁ v₂ := (valueRel_trivial j v₁ v₂).mpr hv
              rcases valueRel_vcon_eq hv_rel with ⟨c, rfl, rfl⟩ | ⟨hn₁, hn₂⟩
              · cases c with
                | Integer a =>
                  change Int at a
                  by_cases ha_ok : cIntegerOk sv a = true
                  · have h1 := hd₁.1 a rfl ha_ok
                    have h2 := hd₂.1 a rfl ha_ok
                    by_cases hneg_a : a < 0
                    · simp only [if_pos hneg_a] at h1 h2
                      have h_eq : (if flag then tta₁ else tfa₁) = tneg ∧
                          (if flag then tta₂ else tfa₂) = tneg := by
                        rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
                          exact ⟨rfl, rfl⟩
                      rw [h_eq.1] at h1; rw [h_eq.2] at h2
                      exact obsRefinesK_of_steps_left h1 (obsRefinesK_of_steps_right h2
                        (ftlr env.length tneg hcl_neg j j (Nat.le_refl _) ρ₁ ρ₂ henv (i' + 1) hi σ₁ σ₂ hσ))
                    · simp only [if_neg hneg_a] at h1 h2
                      have h_eq : (if flag then tfa₁ else tta₁) = tpos ∧
                          (if flag then tfa₂ else tta₂) = tpos_new := by
                        rcases hcfg with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
                          exact ⟨rfl, rfl⟩
                      rw [h_eq.1] at h1; rw [h_eq.2] at h2
                      obtain ⟨⟨n_arm, hn_arm⟩, ⟨m_arm, hm_arm⟩⟩ := hrun ρ₁ σ₁ a hv₁ ha_ok (by omega)
                      obtain ⟨_, ⟨m_arm2, hm_arm2⟩⟩ := hrun ρ₂ σ₂ a hv₂ ha_ok (by omega)
                      by_cases hlt_len : a < Int.ofNat arms.length
                      · simp only [if_pos hlt_len] at hn_arm hm_arm2
                        have ha_lt : a.toNat < tarms.length := by
                          simp only [Int.ofNat_eq_natCast] at hlt_len; omega
                        rw [getElem!_pos tarms a.toNat ha_lt] at hn_arm hm_arm2
                        have hcl_arm : closedAt env.length (tarms[a.toNat]) = true :=
                          closedAtList_getElem ha_lt hcl_arms
                        have h_rhs : steps (11 + m_arm2) (.compute σ₂ ρ₂ (.Case ts [tfa₂, tta₂])) =
                            .compute σ₂ ρ₂ (tarms[a.toNat]) := by rw [steps_add, h2, hm_arm2]
                        cases isShift
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hn_arm
                          have h_lhs : steps (11 + n_arm) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                              .compute σ₁ ρ₁ (tarms[a.toNat]) := by rw [steps_add, h1, hn_arm]
                          exact obsRefinesK_of_steps_left h_lhs (obsRefinesK_of_steps_right h_rhs
                            (ftlr env.length (tarms[a.toNat]) hcl_arm j j (Nat.le_refl _) ρ₁ ρ₂ henv
                              (i' + 1) hi σ₁ σ₂ hσ))
                        · simp only [↓reduceIte] at hn_arm
                          have h_lhs : steps (11 + n_arm) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                              .compute σ₁ (ρ₁.extend (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV)))
                                (renameTerm (Moist.Verified.shiftRename 1) (tarms[a.toNat])) := by
                            rw [steps_add, h1, hn_arm]
                          exact obsRefinesK_of_steps_left h_lhs (obsRefinesK_of_steps_right h_rhs
                            (renameRefines (Moist.Verified.shiftRename 1)
                              (is0preserving_shiftRename (Nat.le_refl 1)) env.length (tarms[a.toNat]) hcl_arm
                              j j (Nat.le_refl _) _ _ (envRefinesK_to_renameEnvRef_shift henv)
                              (i' + 1) hi σ₁ σ₂ hσ))
                      · simp only [if_neg hlt_len] at hn_arm hm_arm2
                        have h_rhs : steps (11 + m_arm2) (.compute σ₂ ρ₂ (.Case ts [tfa₂, tta₂])) =
                            if isErrorExpr fb then .error else .compute σ₂ ρ₂ tfb := by
                          rw [steps_add, h2, hm_arm2]
                        by_cases hfb_e : fb = .Error
                        · have htfb_e := hfb_err_term hfb_e
                          rw [if_pos (by subst hfb_e; rfl)] at h_rhs
                          cases isShift
                          · simp only [Bool.false_eq_true, ↓reduceIte] at hn_arm
                            have h_lhs : steps (11 + n_arm) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                                .compute σ₁ ρ₁ tfb := by rw [steps_add, h1, hn_arm]
                            have h_lhs_err : steps (11 + n_arm + 1) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                                .error := by rw [steps_add, h_lhs, htfb_e]; rfl
                            exact obsRefinesK_of_steps_left h_lhs_err
                              (obsRefinesK_of_steps_right h_rhs (obsRefinesK_error (i' + 1)))
                          · simp only [↓reduceIte] at hn_arm
                            have h_lhs : steps (11 + n_arm) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                                .compute σ₁ (ρ₁.extend (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV)))
                                  (renameTerm (Moist.Verified.shiftRename 1) tfb) := by
                              rw [steps_add, h1, hn_arm]
                            have h_lhs_err : steps (11 + n_arm + 1) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                                .error := by rw [steps_add, h_lhs, htfb_e]; rfl
                            exact obsRefinesK_of_steps_left h_lhs_err
                              (obsRefinesK_of_steps_right h_rhs (obsRefinesK_error (i' + 1)))
                        · rw [if_neg (by cases fb with | Error => exact absurd rfl hfb_e | _ => simp [isErrorExpr])] at h_rhs
                          cases isShift
                          · simp only [Bool.false_eq_true, ↓reduceIte] at hn_arm
                            have h_lhs : steps (11 + n_arm) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                                .compute σ₁ ρ₁ tfb := by rw [steps_add, h1, hn_arm]
                            exact obsRefinesK_of_steps_left h_lhs (obsRefinesK_of_steps_right h_rhs
                              (ftlr env.length tfb hcl_fb j j (Nat.le_refl _) ρ₁ ρ₂ henv
                                (i' + 1) hi σ₁ σ₂ hσ))
                          · simp only [↓reduceIte] at hn_arm
                            have h_lhs : steps (11 + n_arm) (.compute σ₁ ρ₁ (.Case ts [tfa₁, tta₁])) =
                                .compute σ₁ (ρ₁.extend (.VBuiltin .EqualsInteger [.VCon (.Integer a)] (.one .argV)))
                                  (renameTerm (Moist.Verified.shiftRename 1) tfb) := by
                              rw [steps_add, h1, hn_arm]
                            exact obsRefinesK_of_steps_left h_lhs (obsRefinesK_of_steps_right h_rhs
                              (renameRefines (Moist.Verified.shiftRename 1)
                                (is0preserving_shiftRename (Nat.le_refl 1)) env.length tfb hcl_fb
                                j j (Nat.le_refl _) _ _ (envRefinesK_to_renameEnvRef_shift henv)
                                (i' + 1) hi σ₁ σ₂ hσ))
                  · have ha_f : cIntegerOk sv a = false := Bool.eq_false_iff.mpr ha_ok
                    exact obsRefinesK_of_steps_left (hd₁.2 (.inl ⟨a, rfl, ha_f⟩))
                      (obsRefinesK_of_steps_right (hd₂.2 (.inl ⟨a, rfl, ha_f⟩)) (obsRefinesK_error (i' + 1)))
                | Bool _ | ByteString _ | String _ | Unit | ConstList _ _ | ConstArray _ _ | Pair _
                | Data _ | Bls12_381_G1_element _ | Bls12_381_G2_element _ | Bls12_381_MlResult _ | Value _ =>
                  exact obsRefinesK_of_steps_left (hd₁.2 (.inr (.inl ⟨_, (fun _ h => by cases h), rfl⟩)))
                    (obsRefinesK_of_steps_right (hd₂.2 (.inr (.inl ⟨_, (fun _ h => by cases h), rfl⟩)))
                      (obsRefinesK_error (i' + 1)))
              · exact obsRefinesK_of_steps_left (hd₁.2 (.inr (.inr hn₁)))
                  (obsRefinesK_of_steps_right (hd₂.2 (.inr (.inr hn₂))) (obsRefinesK_error (i' + 1)))
          cases flag
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hlhs : lowerTotalExpr env (.Case scrut [negArm, posArm]) =
                some (.Case ts [tneg, tpos]) := by
              rw [lowerTotalExpr_case_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons,
                lowerTotalExprList_nil, hs, hneg, hpos]; rfl
            have hrhs : lowerTotalExpr env (.Case scrut [negArm, rewriteNonNegChain x posArm]) =
                some (.Case ts [tneg, tpos_new]) := by
              rw [lowerTotalExpr_case_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons,
                lowerTotalExprList_nil, hs, hneg, hpos_new]; rfl
            rw [hlhs, hrhs]; simp only [Option.isSome_some]
            refine ⟨fun _ => trivial, ctxRefines_of_openRefines (d := env.length) (fun k hk => ?_)
              (h_open tneg tpos tneg tpos_new (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))⟩
            simp only [closedAt, closedAtList, Bool.and_eq_true, Bool.and_true] at hk ⊢
            exact ⟨hk.1, hk.2.1, hcl_pos_new k (h_var_closed k hk.1) hk.2.2⟩
          · simp only [↓reduceIte]
            have hlhs : lowerTotalExpr env (.Case scrut [posArm, negArm]) =
                some (.Case ts [tpos, tneg]) := by
              rw [lowerTotalExpr_case_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons,
                lowerTotalExprList_nil, hs, hpos, hneg]; rfl
            have hrhs : lowerTotalExpr env (.Case scrut [rewriteNonNegChain x posArm, negArm]) =
                some (.Case ts [tpos_new, tneg]) := by
              rw [lowerTotalExpr_case_of_list, lowerTotalExprList_cons, lowerTotalExprList_cons,
                lowerTotalExprList_nil, hs, hpos_new, hneg]; rfl
            rw [hlhs, hrhs]; simp only [Option.isSome_some]
            refine ⟨fun _ => trivial, ctxRefines_of_openRefines (d := env.length) (fun k hk => ?_)
              (h_open tpos tneg tpos_new tneg (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))⟩
            simp only [closedAt, closedAtList, Bool.and_eq_true, Bool.and_true] at hk ⊢
            exact ⟨hk.1, hcl_pos_new k (h_var_closed k hk.1) hk.2.1, hk.2.2⟩
  · have hrew_eq : rewriteNonNegChain x posArm = posArm := by
      unfold rewriteNonNegChain
      rw [hextr]; dsimp only
      rw [if_neg hlen]
    rw [hrew_eq]
    exact mirCtxRefines_refl _ env

/-! ## Root and bottom-up pass soundness -/

theorem intSwitchCaseRoot_refines (e : Expr) : MIRCtxRefines e (intSwitchCaseRoot e) := by
  unfold intSwitchCaseRoot
  split
  · next scrut falseArm trueArm =>
    cases hm : matchLowerZeroGuard scrut with
    | none => exact mirCtxRefines_refl _
    | some p =>
      rcases p with ⟨x, flag⟩
      cases flag
      · exact guarded_intSwitch_refines scrut falseArm trueArm x false hm
      · exact guarded_intSwitch_refines scrut trueArm falseArm x true hm
  · exact mirCtxRefines_refl _

theorem intSwitchCase_refines (e : Expr) : MIRCtxRefines e (intSwitchCase e) := by
  unfold intSwitchCase
  exact rewriteBottomUp_refines intSwitchCaseRoot intSwitchCaseRoot_refines (fun _ _ => rfl) _ e

end Moist.Verified.IntSwitchCase
