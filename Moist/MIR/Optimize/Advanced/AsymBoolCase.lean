import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced.AsymBoolCase

open Moist.Plutus.Term
open Moist.MIR.Advanced (knownBoolean exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)

/-! # Pass W2-M37: Asymmetric Boolean Case-of-Case (`simplifyAsymBoolCase`)

Eliminates surviving `Case (Case c [i0, i1]) [altFalse, altTrue]` chains where
`knownBoolean 64 Γ c` holds, one inner arm is a Boolean literal, and the
duplicated outer arm satisfies `smallConstAlt`:

- `smallConstAlt : Expr → Bool` (zero free variables, disjoint from
  `BranchFacts`'s `.Var` / `.Unit` / `.Bool` / `.Error` handling):
  accepts `.Constr _ []`, `.Lit (.Integer k, .AtomicType .TypeInteger)`
  (`k.natAbs < 2^64`), `.Lit (.ByteString bs, .AtomicType .TypeByteString)`
  (`bs.size ≤ 64`), and `.Lit (.String s, .AtomicType .TypeString)`
  (`s.utf8ByteSize ≤ 64`).

Rewrites under dominating `Γ`:
1. `i0 = Bool false` and `smallConstAlt altFalse`
   ⟶ `.Case c [altFalse, .Case i1 [altFalse, altTrue]]`
2. `i1 = Bool true` and `smallConstAlt altTrue`
   ⟶ `.Case c [.Case i0 [altFalse, altTrue], altTrue]`
3. `i1 = Bool false` and `smallConstAlt altFalse`
   ⟶ `.Case c [.Case i0 [altFalse, altTrue], altFalse]`
4. `i0 = Bool true` and `smallConstAlt altTrue`
   ⟶ `.Case c [altTrue, .Case i1 [altFalse, altTrue]]`

Recurses on the newly created inner `Case` and outer `Case` (strictly
decreasing scrutinee `exprSize`) so chained `&&`/`||` flatten in one pass and
the pass is idempotent (`pass (pass e) == pass e`).
-/

/-- Small closed constant or nullary-constructor alternative safe to duplicate
    across an asymmetric Boolean `Case`. Disjoint from `BranchFacts`'s
    `.Var`/`.Unit`/`.Bool`/`.Error` handling. -/
def smallConstAlt : Expr → Bool
  | .Constr _ [] => true
  | .Lit (.Integer k, .AtomicType .TypeInteger) => decide (k.natAbs < 2 ^ 64)
  | .Lit (.ByteString bs, .AtomicType .TypeByteString) => decide (bs.size ≤ 64)
  | .Lit (.String s, .AtomicType .TypeString) => decide (s.utf8ByteSize ≤ 64)
  | _ => false

/-- Check whether an expression is an exact Boolean literal. -/
def isBoolLit (expected : Bool) : Expr → Bool
  | .Lit (.Bool actual, .AtomicType .TypeBool) => actual == expected
  | _ => false

/-- Clear shadowed entries for `binder` from the dominating binding map `Γ`. -/
def dropEnvFact (binder : VarId) (Γ : List (VarId × Expr)) : List (VarId × Expr) :=
  Γ.filter (fun entry => !(entry.1 == binder))

/-- Core asymmetric Boolean `Case`-of-`Case` rewriter on `.Case scrut [altFalse, altTrue]`,
    recursing on both the newly formed inner `Case` and outer `Case` (strictly
    decreasing `exprSize scrut`) so chained `&&`/`||` flatten in a single
    pass and the rewrite is idempotent. -/
def asymBoolRewriteCase (Γ : List (VarId × Expr)) (scrut altFalse altTrue : Expr) : Expr :=
  match scrut with
  | .Case c [i0, i1] =>
    if knownBoolean 64 Γ c then
      if isBoolLit false i0 && smallConstAlt altFalse then
        let inner' := asymBoolRewriteCase Γ i1 altFalse altTrue
        asymBoolRewriteCase Γ c altFalse inner'
      else if isBoolLit true i1 && smallConstAlt altTrue then
        let inner' := asymBoolRewriteCase Γ i0 altFalse altTrue
        asymBoolRewriteCase Γ c inner' altTrue
      else if isBoolLit false i1 && smallConstAlt altFalse then
        let inner' := asymBoolRewriteCase Γ i0 altFalse altTrue
        asymBoolRewriteCase Γ c inner' altFalse
      else if isBoolLit true i0 && smallConstAlt altTrue then
        let inner' := asymBoolRewriteCase Γ i1 altFalse altTrue
        asymBoolRewriteCase Γ c altTrue inner'
      else
        .Case scrut [altFalse, altTrue]
    else
      .Case scrut [altFalse, altTrue]
  | _ => .Case scrut [altFalse, altTrue]
termination_by exprSize scrut
decreasing_by
  all_goals (simp only [exprSize, exprSizeList]; omega)

/-- Rewrite asymmetric Boolean `Case`-of-`Case` nodes under dominating `Γ`. -/
def asymBoolRewrite (Γ : List (VarId × Expr)) : Expr → Expr
  | .Case scrut [altFalse, altTrue] => asymBoolRewriteCase Γ scrut altFalse altTrue
  | expression => expression

mutual
  /-- Bottom-up walk tracking dominating `let` bindings in `Γ` and clearing
      shadowed entries on `.Lam`, `.Fix`, `.Let`, and `Case` lambda binders. -/
  def asymBoolWalk (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (asymBoolWalk (dropEnvFact binder Γ) body)
    | .Fix binder body =>
      .Fix binder (asymBoolWalk (dropEnvFact binder Γ) body)
    | .App function argument =>
      .App (asymBoolWalk Γ function) (asymBoolWalk Γ argument)
    | .Force body =>
      .Force (asymBoolWalk Γ body)
    | .Delay body =>
      .Delay (asymBoolWalk Γ body)
    | .Constr tag fields =>
      .Constr tag (asymBoolList Γ fields)
    | .Let bindings body =>
      let processed := asymBoolBindings Γ bindings
      if processed.1.isEmpty then asymBoolWalk processed.2 body
      else .Let processed.1 (asymBoolWalk processed.2 body)
    | .Case scrutinee alternatives =>
      let scrut' := asymBoolWalk Γ scrutinee
      let alts' := asymBoolList Γ alternatives
      asymBoolRewrite Γ (.Case scrut' alts')
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)
      | (apply Prod.Lex.right; simp only [exprSize]; omega)

  def asymBoolList (Γ : List (VarId × Expr)) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      asymBoolWalk Γ alt :: asymBoolList Γ rest
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def asymBoolBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := asymBoolWalk available rhs
      let available' := (binder, rhs') :: dropEnvFact binder available
      let processed := asymBoolBindings available' rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.AsymBoolCase

namespace Moist.MIR.Advanced

/-- Pass W2-M37: Asymmetric Boolean case-of-case over small constant/nullary
    constructor alternatives (`smallConstAlt`).
    Establishes unique lexical binders and skips the rewrite if not well-scoped. -/
def simplifyAsymBoolCase (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (AsymBoolCase.asymBoolWalk [] unique)
  else unique

end Moist.MIR.Advanced
