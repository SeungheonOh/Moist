import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra
import Moist.MIR.Optimize.Advanced.ConstrPairReuse

namespace Moist.MIR.Advanced.ListConstructAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra
  (semanticTraceFree retainEvalTraceFree mkConsCompatible knownData knownDataList knownPairDataList)
open Moist.MIR.Advanced.EqualArmsAlgebra (knownUnit)
open Moist.MIR.Advanced.ConstrPairReuse (emptyDataListLit emptyPairDataListLit dropEnvFact)

/-! # Pass W2-M10: List & Pair Constructor Algebra (`simplifyListConstruct`)

Bottom-up and context-aware rewrites under dominating `Γ : List (VarId × Expr)` and
enclosing `Case`-cons facts `consFacts : List (VarId × VarId × VarId)` preserving
evaluation order, errors, divergence, traces, and Variant E bounds (`int64Ok`):

1. `DropList (.Lit (.Integer 1, _)) (MkCons h t)` when `mkConsCompatible Γ h t`
   ⟶ `retainEvalTraceFree base Γ h t`.
2. `DropList (.Lit (.Integer k, _)) (MkCons h t)` when
   `1 < k && k < 2 ^ 63 && mkConsCompatible Γ h t && totalWithFacts 64 Γ h && semanticTraceFree h`
   ⟶ `DropList (.Lit (.Integer (k - 1), .AtomicType .TypeInteger)) t`.
3. `DropList (.Lit (.Integer k, _)) (MkNilData u)` / `MkNilPairData u` when
   `int64Ok k && knownUnit 64 Γ u`
   ⟶ `retainEvalTraceFree base Γ u (emptyDataListLit / emptyPairDataListLit)`.
4. `Case (MkCons h t) (consAlt :: rest)` when `rest.length ≤ 1 && mkConsCompatible Γ h t`
   ⟶ `.Let [(vh, h, false), (vt, t, false)] (.App (.App consAlt (.Var vh)) (.Var vt))`
   with `vh, vt` distinct and strictly above `base` and `maxUidExpr` of the whole `Case` node.
5. `Case (MkPairData a b) [pairAlt]` when `knownData 64 Γ a && knownData 64 Γ b`
   ⟶ `.Let [(va, a, false), (vb, b, false)] (.App (.App pairAlt (.Var va)) (.Var vb))`
   with `va, vb` distinct and strictly above `base` and `maxUidExpr` of the whole `Case` node.
6. `Case (MkNilData u) [consAlt, nilAlt]` / `Case (MkNilPairData u) [consAlt, nilAlt]` when
   `knownUnit 64 Γ u` ⟶ `retainEvalTraceFree base Γ u nilAlt`.
7. Inside `.Lam h (.Lam t body)` of `Case (.Var xs) (.Lam h (.Lam t body) :: rest)`
   (`rest.length ≤ 1`) when `knownDataList 64 Γ (.Var xs) || knownPairDataList 64 Γ (.Var xs)`:
   record `(h, t, xs)` in `consFacts` only when `h != t && h != xs && t != xs`, and drop
   any shadowed `consFacts` entry whenever entering `.Lam`, `.Fix`, `.Let`, or `Case`
   lambda binders; under active `(h, t, xs)`, `MkCons (.Var h') (.Var t')` (`h' == h && t' == t`)
   ⟶ `.Var xs`.
-/

/-- Drop any `consFacts` entry `(h, t, xs)` shadowed by binder `y`. -/
def dropConsFacts (y : VarId) (cf : List (VarId × VarId × VarId)) :
    List (VarId × VarId × VarId) :=
  cf.filter fun (h, t, xs) => !(h == y || t == y || xs == y)

/-- Look up an active `(h, t, xs)` fact matching `MkCons (.Var h') (.Var t')`. -/
def lookupConsFact (cf : List (VarId × VarId × VarId)) (h t : VarId) : Option VarId :=
  cf.findSome? fun (ch, ct, cxs) =>
    if h == ch && t == ct then some cxs else none

/-- Rules 1–3: single local rewrite step on `DropList` over `MkCons`, `MkNilData`,
    and `MkNilPairData` under dominating `Γ`. -/
def dropListRewriteStep (base : Nat) (Γ : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer k, _)))
      (.App (.App (.Force (.Builtin .MkCons)) h) t) =>
    if k == 1 then
      if mkConsCompatible Γ h t then
        some (retainEvalTraceFree base Γ h t)
      else none
    else if 1 < k && k < ((2 ^ 63 : Nat) : Int) then
      if mkConsCompatible Γ h t && totalWithFacts 64 Γ h && semanticTraceFree h then
        some (.App (.App (.Force (.Builtin .DropList))
          (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))) t)
      else none
    else none
  | .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer k, _)))
      (.App (.Builtin .MkNilData) u) =>
    if Moist.CEK.int64Ok k && knownUnit 64 Γ u then
      some (retainEvalTraceFree base Γ u emptyDataListLit)
    else none
  | .App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer k, _)))
      (.App (.Builtin .MkNilPairData) u) =>
    if Moist.CEK.int64Ok k && knownUnit 64 Γ u then
      some (retainEvalTraceFree base Γ u emptyPairDataListLit)
    else none
  | _ => none

/-- Rule 7: single local rewrite step for `MkCons (.Var h') (.Var t')` under `consFacts`. -/
def consFactRewriteStep (cf : List (VarId × VarId × VarId)) : Expr → Option Expr
  | .App (.App (.Force (.Builtin .MkCons)) (.Var h')) (.Var t') =>
    (lookupConsFact cf h' t').map Expr.Var
  | _ => none

/-- Combined single local `.App` rewrite step under `Γ` and `consFacts`. -/
def appRewriteStep (base : Nat) (Γ : List (VarId × Expr))
    (cf : List (VarId × VarId × VarId)) (expression : Expr) : Option Expr :=
  dropListRewriteStep base Γ expression <|> consFactRewriteStep cf expression

private theorem retainEvalTraceFree_exprSize_le (base : Nat) (Γ : List (VarId × Expr))
    (e res : Expr) : exprSize (retainEvalTraceFree base Γ e res) ≤ exprSize e + exprSize res + 2 := by
  unfold retainEvalTraceFree
  split
  · omega
  · simp only [exprSize, exprSizeBinds]; omega

theorem dropListRewriteStep_decreases {base : Nat} {Γ : List (VarId × Expr)}
    {expression next : Expr} (h : dropListRewriteStep base Γ expression = some next) :
    exprSize next < exprSize expression := by
  unfold dropListRewriteStep at h
  split at h
  · rename_i k h_e t
    split at h
    · split at h
      · cases h
        have := retainEvalTraceFree_exprSize_le base Γ h_e t
        simp only [exprSize] at *; omega
      · cases h
    · split at h
      · split at h
        · cases h
          have := exprSize_pos h_e
          simp only [exprSize] at *; omega
        · cases h
      · cases h
  · rename_i k u
    split at h
    · cases h
      have := retainEvalTraceFree_exprSize_le base Γ u emptyDataListLit
      simp only [exprSize, emptyDataListLit] at *; omega
    · cases h
  · rename_i k u
    split at h
    · cases h
      have := retainEvalTraceFree_exprSize_le base Γ u emptyPairDataListLit
      simp only [exprSize, emptyPairDataListLit] at *; omega
    · cases h
  · cases h

theorem consFactRewriteStep_decreases {cf : List (VarId × VarId × VarId)}
    {expression next : Expr} (h : consFactRewriteStep cf expression = some next) :
    exprSize next < exprSize expression := by
  unfold consFactRewriteStep at h
  split at h
  · rename_i h' t'
    cases hlook : lookupConsFact cf h' t' with
    | none => simp [hlook] at h
    | some xs =>
      simp [hlook] at h; subst h
      simp only [exprSize]; omega
  · cases h

theorem appRewriteStep_decreases {base : Nat} {Γ : List (VarId × Expr)}
    {cf : List (VarId × VarId × VarId)} {expression next : Expr}
    (h : appRewriteStep base Γ cf expression = some next) :
    exprSize next < exprSize expression := by
  unfold appRewriteStep at h
  cases hd : dropListRewriteStep base Γ expression with
  | some r =>
    rw [hd] at h; cases h
    exact dropListRewriteStep_decreases hd
  | none =>
    rw [hd] at h
    exact consFactRewriteStep_decreases (by simpa [Option.orElse] using h)

/-- Iteratively apply `appRewriteStep` at the root until fixpoint. -/
def appRewrite (base : Nat) (Γ : List (VarId × Expr))
    (cf : List (VarId × VarId × VarId)) (expression : Expr) : Expr :=
  if h : (appRewriteStep base Γ cf expression).isSome then
    appRewrite base Γ cf ((appRewriteStep base Γ cf expression).get h)
  else expression
termination_by exprSize expression
decreasing_by
  exact appRewriteStep_decreases (Option.get_mem h)

/-- Rules 4–6: local `Case` elimination over `MkCons`, `MkPairData`, `MkNilData`, and
    `MkNilPairData` under dominating `Γ`. -/
def caseRewrite (base : Nat) (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Case (.App (.App (.Force (.Builtin .MkCons)) h) t) (consAlt :: rest) =>
    if rest.length ≤ 1 && mkConsCompatible Γ h t then
      let m := max (base + 1) (maxUidExpr expression + 1)
      let vh : VarId := { uid := m, origin := .gen, hint := "head" }
      let vt : VarId := { uid := m + 1, origin := .gen, hint := "tail" }
      .Let [(vh, h, false), (vt, t, false)] (.App (.App consAlt (.Var vh)) (.Var vt))
    else expression
  | .Case (.App (.App (.Builtin .MkPairData) a) b) [pairAlt] =>
    if knownData 64 Γ a && knownData 64 Γ b then
      let m := max (base + 1) (maxUidExpr expression + 1)
      let va : VarId := { uid := m, origin := .gen, hint := "fst" }
      let vb : VarId := { uid := m + 1, origin := .gen, hint := "snd" }
      .Let [(va, a, false), (vb, b, false)] (.App (.App pairAlt (.Var va)) (.Var vb))
    else expression
  | .Case (.App (.Builtin .MkNilData) u) [_, nilAlt] =>
    if knownUnit 64 Γ u then
      retainEvalTraceFree base Γ u nilAlt
    else expression
  | .Case (.App (.Builtin .MkNilPairData) u) [_, nilAlt] =>
    if knownUnit 64 Γ u then
      retainEvalTraceFree base Γ u nilAlt
    else expression
  | _ => expression

set_option linter.unusedVariables false in
mutual
  /-- Bottom-up & context-aware List/Pair constructor algebra walk tracking
      dominating `Γ` and active `Case`-cons facts `cf`. -/
  def walk (base : Nat) (Γ : List (VarId × Expr)) (cf : List (VarId × VarId × VarId))
      (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (walk base (dropEnvFact binder Γ) (dropConsFacts binder cf) body)
    | .Fix binder body =>
      .Fix binder (walk base (dropEnvFact binder Γ) (dropConsFacts binder cf) body)
    | .App function argument =>
      appRewrite base Γ cf (.App (walk base Γ cf function) (walk base Γ cf argument))
    | .Force body => .Force (walk base Γ cf body)
    | .Delay body => .Delay (walk base Γ cf body)
    | .Constr tag fields => .Constr tag (walkList base Γ cf fields)
    | .Let bindings body =>
      let (bindings', Γ', cf') := walkBindings base Γ cf bindings
      let body' := walk base Γ' cf' body
      if bindings'.isEmpty then body' else .Let bindings' body'
    | .Case scrutinee alternatives =>
      let scrut' := walk base Γ cf scrutinee
      have _hscrut := exprSize_pos scrutinee
      match scrut', halts : alternatives with
      | .Var xs, .Lam h (.Lam t body) :: rest =>
        if rest.length ≤ 1 &&
            (ByteListAlgebra.knownDataList 64 Γ (.Var xs) ||
             ByteListAlgebra.knownPairDataList 64 Γ (.Var xs)) &&
            h != t && h != xs && t != xs then
          let Γ' := dropEnvFact t (dropEnvFact h Γ)
          let cf' := (h, t, xs) :: dropConsFacts t (dropConsFacts h cf)
          let body' := walk base Γ' cf' body
          let rest' := walkList base Γ cf rest
          .Case scrut' (.Lam h (.Lam t body') :: rest')
        else
          caseRewrite base Γ (.Case scrut' (walkList base Γ cf alternatives))
      | _, _ =>
        caseRewrite base Γ (.Case scrut' (walkList base Γ cf alternatives))
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)

  def walkList (base : Nat) (Γ : List (VarId × Expr)) (cf : List (VarId × VarId × VarId)) :
      List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      walk base Γ cf alt :: walkList base Γ cf rest
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def walkBindings (base : Nat) (Γ : List (VarId × Expr))
      (cf : List (VarId × VarId × VarId)) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) × List (VarId × VarId × VarId)
    | [] => ([], Γ, cf)
    | (binder, rhs, erased) :: rest =>
      let rhs' := walk base Γ cf rhs
      let Γ' := (binder, rhs') :: dropEnvFact binder Γ
      let cf' := dropConsFacts binder cf
      let (rest', Γ'', cf'') := walkBindings base Γ' cf' rest
      ((binder, rhs', erased) :: rest', Γ'', cf'')
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ListConstructAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M10: List and Pair constructor algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyListConstruct (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders
      (ListConstructAlgebra.walk (maxUidExpr unique + 1) [] [] unique)
  else unique

end Moist.MIR.Advanced
