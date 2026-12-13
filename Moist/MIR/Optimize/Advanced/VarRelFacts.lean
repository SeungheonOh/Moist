import Moist.MIR.Optimize.Advanced.BranchBounds

namespace Moist.MIR.Advanced.VarRelFacts

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (boundedByteString)
open Moist.MIR.Advanced.BranchBounds (boundedIntVal)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)

/-! # Pass W2-M35: Variable-vs-Variable Relational Fact Propagation (`simplifyVarRelFacts`)

Tracks dominating `Γ : List (VarId × Expr)` and `relFacts : List RelFact`
recording proven variable-vs-variable relations `(kind, lhs, rhs)` with
`lhs != rhs`, clearing shadowed binders whenever entering `.Lam`, `.Fix`,
`.Let`, or `Case` lambda binders:

- Refinement rule: entering `falseAlt` (`0`) or `trueAlt` (`1`) of
  `Case (.App (.App cmp (.Var x)) (.Var y)) alts` (`alts.length ≤ 2`, `x != y`)
  records the exact `RelFact` for `cmp ∈ {EqualsInteger, LessThanInteger,
  LessThanEqualsInteger, EqualsByteString, LessThanByteString,
  LessThanEqualsByteString, EqualsString, EqualsData}` (via `resolveHead 64 Γ cmp`).
- Rewrite rule: at `.App (.App cmp (.Var a)) (.Var b)` with `a != b`, folds to
  `.Lit (.Bool res, .AtomicType .TypeBool)` whenever implied by `relFacts`
  (in either `(a, b)` or `(b, a)` order), enforcing `boundedIntVal` for `intEq`
  used in `<`/`<=` and `boundedByteString` for `bsEq`/`bsNeq`.
-/

inductive RelFactKind where
  | intEq
  | intNeq
  | intLt
  | intLe
  | bsEq
  | bsNeq
  | bsLt
  | bsLe
  | strEq
  | strNeq
  | dataEq
  | dataNeq
  deriving DecidableEq, BEq, Repr

structure RelFact where
  kind : RelFactKind
  lhs  : VarId
  rhs  : VarId
  deriving BEq, Repr

def dropRelFacts (y : VarId) (rf : List RelFact) : List RelFact :=
  rf.filter fun f => !(f.lhs == y || f.rhs == y)

def boolLit (b : Bool) : Expr :=
  .Lit (.Bool b, .AtomicType .TypeBool)

/-- Check if a single `RelFact` implies the result of comparing `(.Var a)` and
    `(.Var b)` (where `a != b`) using builtin `cmp`, respecting Variant E bounds. -/
def relFactImplies (Γ : List (VarId × Expr)) (cmp : BuiltinFun) (a b : VarId)
    (f : RelFact) : Option Bool :=
  let sameOrder := f.lhs == a && f.rhs == b
  let flipOrder := f.lhs == b && f.rhs == a
  if !sameOrder && !flipOrder then none
  else
    match cmp with
    | .EqualsInteger =>
      match f.kind with
      | .intEq => some true
      | .intNeq | .intLt => some false
      | _ => none
    | .LessThanInteger =>
      match f.kind with
      | .intLt => some sameOrder
      | .intLe => if flipOrder then some false else none
      | .intEq =>
        if boundedIntVal 64 Γ (.Var a) && boundedIntVal 64 Γ (.Var b) then some false
        else none
      | _ => none
    | .LessThanEqualsInteger =>
      match f.kind with
      | .intLt => some sameOrder
      | .intLe => if sameOrder then some true else none
      | .intEq =>
        if boundedIntVal 64 Γ (.Var a) && boundedIntVal 64 Γ (.Var b) then some true
        else none
      | _ => none
    | .EqualsByteString =>
      match f.kind with
      | .bsLt => some false
      | .bsEq =>
        if boundedByteString 64 Γ (.Var a) && boundedByteString 64 Γ (.Var b) then some true
        else none
      | .bsNeq =>
        if boundedByteString 64 Γ (.Var a) && boundedByteString 64 Γ (.Var b) then some false
        else none
      | _ => none
    | .LessThanByteString =>
      match f.kind with
      | .bsLt => some sameOrder
      | .bsLe => if flipOrder then some false else none
      | .bsEq =>
        if boundedByteString 64 Γ (.Var a) && boundedByteString 64 Γ (.Var b) then some false
        else none
      | _ => none
    | .LessThanEqualsByteString =>
      match f.kind with
      | .bsLt => some sameOrder
      | .bsLe => if sameOrder then some true else none
      | .bsEq =>
        if boundedByteString 64 Γ (.Var a) && boundedByteString 64 Γ (.Var b) then some true
        else none
      | _ => none
    | .EqualsString =>
      match f.kind with
      | .strEq => some true
      | .strNeq => some false
      | _ => none
    | .EqualsData =>
      match f.kind with
      | .dataEq => some true
      | .dataNeq => some false
      | _ => none
    | _ => none

/-- Rewrite rule at `.App (.App cmp (.Var a)) (.Var b)` with `a != b`. -/
def simplifyVarCmp (Γ : List (VarId × Expr)) (rf : List RelFact)
    (cmp left right : Expr) : Option Expr :=
  match left, right with
  | .Var a, .Var b =>
    if a != b then
      match resolveHead 64 Γ cmp with
      | .Builtin builtin =>
        (rf.findSome? (relFactImplies Γ builtin a b)).map boolLit
      | _ => none
    else none
  | _, _ => none

def rewriteApp (Γ : List (VarId × Expr)) (rf : List RelFact) (expr : Expr) : Expr :=
  match expr with
  | .App (.App cmp left) right =>
    (simplifyVarCmp Γ rf cmp left right).getD expr
  | _ => expr

/-- Extract `(falseFact, trueFact)` from `Case (.App (.App cmp (.Var x)) (.Var y))`
    when `x != y` and `cmp` resolves to a supported comparison builtin. -/
def matchCaseScrutinee (Γ : List (VarId × Expr)) (scrut : Expr) :
    Option (RelFact × RelFact) :=
  match scrut with
  | .App (.App cmp (.Var x)) (.Var y) =>
    if x != y then
      match resolveHead 64 Γ cmp with
      | .Builtin .EqualsInteger =>
        some ({ kind := .intNeq, lhs := x, rhs := y }, { kind := .intEq, lhs := x, rhs := y })
      | .Builtin .LessThanInteger =>
        some ({ kind := .intLe, lhs := y, rhs := x }, { kind := .intLt, lhs := x, rhs := y })
      | .Builtin .LessThanEqualsInteger =>
        some ({ kind := .intLt, lhs := y, rhs := x }, { kind := .intLe, lhs := x, rhs := y })
      | .Builtin .EqualsByteString =>
        some ({ kind := .bsNeq, lhs := x, rhs := y }, { kind := .bsEq, lhs := x, rhs := y })
      | .Builtin .LessThanByteString =>
        some ({ kind := .bsLe, lhs := y, rhs := x }, { kind := .bsLt, lhs := x, rhs := y })
      | .Builtin .LessThanEqualsByteString =>
        some ({ kind := .bsLt, lhs := y, rhs := x }, { kind := .bsLe, lhs := x, rhs := y })
      | .Builtin .EqualsString =>
        some ({ kind := .strNeq, lhs := x, rhs := y }, { kind := .strEq, lhs := x, rhs := y })
      | .Builtin .EqualsData =>
        some ({ kind := .dataNeq, lhs := x, rhs := y }, { kind := .dataEq, lhs := x, rhs := y })
      | _ => none
    else none
  | _ => none

set_option linter.unusedVariables false in
mutual
  /-- Walk MIR AST propagating `Γ` and `relFacts` into `Case` branches,
      clearing shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambdas. -/
  def walk (Γ : List (VarId × Expr)) (rf : List RelFact) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (walk (dropEnvFact binder Γ) (dropRelFacts binder rf) body)
    | .Fix binder body =>
      .Fix binder (walk (dropEnvFact binder Γ) (dropRelFacts binder rf) body)
    | .App function argument =>
      rewriteApp Γ rf (.App (walk Γ rf function) (walk Γ rf argument))
    | .Force body => .Force (walk Γ rf body)
    | .Delay body => .Delay (walk Γ rf body)
    | .Constr tag fields => .Constr tag (walkList Γ rf fields)
    | .Let bindings body =>
      let (bindings', Γ', rf') := walkBindings Γ rf bindings
      let body' := walk Γ' rf' body
      if bindings'.isEmpty then body' else .Let bindings' body'
    | .Case scrutinee alternatives =>
      let scrut' := walk Γ rf scrutinee
      have _hscrut := exprSize_pos scrutinee
      match halts : alternatives with
      | [falseAlt] =>
        match matchCaseScrutinee Γ scrut' with
        | some (falseFact, _) =>
          .Case scrut' [walk Γ (falseFact :: rf) falseAlt]
        | none =>
          .Case scrut' [walk Γ rf falseAlt]
      | [falseAlt, trueAlt] =>
        match matchCaseScrutinee Γ scrut' with
        | some (falseFact, trueFact) =>
          .Case scrut'
            [walk Γ (falseFact :: rf) falseAlt,
             walk Γ (trueFact :: rf) trueAlt]
        | none =>
          .Case scrut' [walk Γ rf falseAlt, walk Γ rf trueAlt]
      | _ =>
        .Case scrut' (walkList Γ rf alternatives)
  termination_by (exprSize expression, 0)
  decreasing_by
    all_goals first
      | (subst_vars; apply Prod.Lex.left; simp only [exprSize, exprSizeList]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos body; omega)
      | (apply Prod.Lex.left; simp only [exprSize]; have := exprSize_pos scrutinee; omega)

  def walkList (Γ : List (VarId × Expr)) (rf : List RelFact) : List Expr → List Expr
    | [] => []
    | alt :: rest =>
      have hsize : exprSize alt ≤ exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; omega
      have hrest : exprSizeList rest < exprSizeList (alt :: rest) := by
        simp only [exprSizeList]; have := exprSize_pos alt; omega
      walk Γ rf alt :: walkList Γ rf rest
  termination_by alts => (exprSizeList alts, 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ hrest
      | (rcases Nat.lt_or_eq_of_le hsize with h | h
         · exact Prod.Lex.left _ _ h
         · rw [h]; exact Prod.Lex.right _ (by omega))

  def walkBindings (Γ : List (VarId × Expr)) (rf : List RelFact) :
      List (VarId × Expr × Bool) →
        List (VarId × Expr × Bool) × List (VarId × Expr) × List RelFact
    | [] => ([], Γ, rf)
    | (binder, rhs, erased) :: rest =>
      let rhs' := walk Γ rf rhs
      let Γ' := (binder, rhs') :: dropEnvFact binder Γ
      let rf' := dropRelFacts binder rf
      let (rest', Γ'', rf'') := walkBindings Γ' rf' rest
      ((binder, rhs', erased) :: rest', Γ'', rf'')
  termination_by bindings => (exprSizeBinds bindings + 1, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; omega)
      | (apply Prod.Lex.left; simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.VarRelFacts

namespace Moist.MIR.Advanced

/-- Pass W2-M35: Variable-vs-variable relational fact propagation.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyVarRelFacts (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    VarRelFacts.walk [] [] unique
  else unique

end Moist.MIR.Advanced
