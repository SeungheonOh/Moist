import Moist.MIR.Optimize.Purity
import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced.StructuralClean

open Moist.MIR

/-- `true` when `e` is an atomic expression eligible for `substMap` propagation. -/
def isAtomicSubst : Expr → Bool
  | .Var _ | .Lit _ | .Builtin _ => true
  | _ => false

/-- `true` when `e` is a literal or builtin (zero free variables). -/
def isLitOrBuiltin : Expr → Bool
  | .Lit _ | .Builtin _ => true
  | _ => false

/-- Look up `x` in `substMap`, returning `.Var x` if absent. -/
def lookupSubst (substMap : List (VarId × Expr)) (x : VarId) : Expr :=
  match substMap.find? (fun entry => entry.1 == x) with
  | some (_, repl) => repl
  | none => .Var x

/-- Drop any mapping for `x` from `substMap` when entering a binder for `x`. -/
def dropSubst (x : VarId) (substMap : List (VarId × Expr)) : List (VarId × Expr) :=
  substMap.filter (fun entry => !(entry.1 == x))

/-- `true` when `binder` has a free occurrence in `.Let rest body`. -/
def usedIn (binder : VarId) (rest : List (VarId × Expr × Bool)) (body : Expr) : Bool :=
  (freeVars (.Let rest body)).contains binder

/-- Scope expression of a binding's tail for occurrence counting. -/
def scopeExpr (rest : List (VarId × Expr × Bool)) (body : Expr) : Expr :=
  if rest.isEmpty then body else .Let rest body

/-- Rebuild a `.Let` while dropping empty binding lists and flattening nested `.Let` bodies. -/
def mkLet (bindings : List (VarId × Expr × Bool)) (body : Expr) : Expr :=
  match bindings with
  | [] => body
  | _ =>
    match body with
    | .Let more suffix => .Let (bindings ++ more) suffix
    | _ => .Let bindings body

mutual
  /-- Capture-free replacement of free occurrences of `target` by `repl` in an
      expression whose binders do not capture `freeVars repl`. -/
  def replaceVar (target : VarId) (repl : Expr) : Expr → Expr
    | .Var x => if x == target then repl else .Var x
    | .Lit c => .Lit c
    | .Builtin b => .Builtin b
    | .Error => .Error
    | .Lam x body =>
      if x == target then .Lam x body
      else .Lam x (replaceVar target repl body)
    | .Fix f body =>
      if f == target then .Fix f body
      else .Fix f (replaceVar target repl body)
    | .App fn arg => .App (replaceVar target repl fn) (replaceVar target repl arg)
    | .Force inner => .Force (replaceVar target repl inner)
    | .Delay inner => .Delay (replaceVar target repl inner)
    | .Constr tag args => .Constr tag (replaceVarList target repl args)
    | .Case scrut alts => .Case (replaceVar target repl scrut) (replaceVarList target repl alts)
    | .Let bindings body =>
      let (bindings', body') := replaceVarLet target repl bindings body
      .Let bindings' body'
  termination_by e => sizeOf e

  def replaceVarList (target : VarId) (repl : Expr) : List Expr → List Expr
    | [] => []
    | e :: rest => replaceVar target repl e :: replaceVarList target repl rest
  termination_by es => sizeOf es

  def replaceVarLet (target : VarId) (repl : Expr) :
      List (VarId × Expr × Bool) → Expr → List (VarId × Expr × Bool) × Expr
    | [], body => ([], replaceVar target repl body)
    | (x, rhs, er) :: rest, body =>
      let rhs' := replaceVar target repl rhs
      if x == target then ((x, rhs', er) :: rest, body)
      else
        let (rest', body') := replaceVarLet target repl rest body
        ((x, rhs', er) :: rest', body')
  termination_by binds body => sizeOf binds + sizeOf body
end

theorem exprSize_pos (expression : Expr) : 0 < exprSize expression := by
  cases expression <;> simp [exprSize] <;> omega

theorem exprSizeBinds_append (a b : List (VarId × Expr × Bool)) :
    exprSizeBinds (a ++ b) = exprSizeBinds a + exprSizeBinds b := by
  induction a with
  | nil => simp [exprSizeBinds]
  | cons hd tl ih =>
    obtain ⟨v, rhs, er⟩ := hd
    simp only [List.cons_append, exprSizeBinds, ih]
    omega

theorem exprSize_flattenBindings : ∀ (bindings : List (VarId × Expr × Bool)) (body : Expr),
    exprSizeBinds (flattenBindings bindings body).1 + exprSize (flattenBindings bindings body).2 ≤
      exprSizeBinds bindings + exprSize body
  | bindings, body => by
    cases body with
    | Let more suffix =>
      rw [flattenBindings]
      have ih := exprSize_flattenBindings (bindings ++ more) suffix
      simp only [exprSizeBinds_append] at ih
      simp only [exprSize]
      omega
    | _ =>
      simp [flattenBindings]
termination_by _ body => exprSize body
decreasing_by simp [exprSize]; omega

mutual
  /-- Single-pass structural cleanup with atomic substitution propagation:
      1. `Force (.Delay body)` ⟶ `body`
      2. `.Let` flattening, copy propagation, dead pure binding elimination,
         and single-use `Lit`/`Builtin` inlining
      3. Atomic beta contraction `.App (.Lam x body) arg` for `.Var` and ≤1-use `.Lit`/`.Builtin`. -/
  def cleanWalk (substMap : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Var x => lookupSubst substMap x
    | .Lit c => .Lit c
    | .Builtin b => .Builtin b
    | .Error => .Error
    | .Lam x body =>
      .Lam x (cleanWalk (dropSubst x substMap) body)
    | .Fix f body =>
      .Fix f (cleanWalk (dropSubst f substMap) body)
    | .App fn arg =>
      let fn' := cleanWalk substMap fn
      let arg' := cleanWalk substMap arg
      match fn' with
      | .Lam x body' =>
        let canBeta :=
          match arg' with
          | .Var _ => true
          | .Lit _ | .Builtin _ => countOccurrences x body' ≤ 1
          | _ => false
        if canBeta then replaceVar x arg' body' else .App fn' arg'
      | _ => .App fn' arg'
    | .Force inner =>
      match cleanWalk substMap inner with
      | .Delay body' => body'
      | inner' => .Force inner'
    | .Delay inner => .Delay (cleanWalk substMap inner)
    | .Constr tag args => .Constr tag (cleanList substMap args)
    | .Case scrut alts => .Case (cleanWalk substMap scrut) (cleanList substMap alts)
    | .Let bindings body =>
      let flat := flattenBindings bindings body
      let (bindings', body') := cleanBinds substMap flat.1 flat.2
      mkLet bindings' body'
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos scrut; omega)
      | (have hflat := exprSize_flattenBindings bindings body; simp only [exprSize]; omega)

  def cleanList (substMap : List (VarId × Expr)) (expressions : List Expr) : List Expr :=
    match expressions with
    | [] => []
    | e :: rest => cleanWalk substMap e :: cleanList substMap rest
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_pos e; omega)

  def cleanBinds (substMap : List (VarId × Expr))
      (bindings : List (VarId × Expr × Bool)) (body : Expr) :
      List (VarId × Expr × Bool) × Expr :=
    match bindings with
    | [] => ([], cleanWalk substMap body)
    | (binder, rhs, erased) :: rest =>
      let rhs' := cleanWalk substMap rhs
      match rhs' with
      | .Var target =>
        if target == binder then
          let (rest', body') := cleanBinds (dropSubst binder substMap) rest body
          ((binder, rhs', erased) :: rest', body')
        else
          cleanBinds ((binder, .Var target) :: substMap) rest body
      | _ =>
        if !usedIn binder rest body && isPure rhs' then
          cleanBinds substMap rest body
        else if countOccurrences binder (scopeExpr rest body) == 1 && isLitOrBuiltin rhs' then
          cleanBinds ((binder, rhs') :: substMap) rest body
        else
          let (rest', body') := cleanBinds (dropSubst binder substMap) rest body
          if !usedIn binder rest' body' && isPure rhs' then
            (rest', body')
          else
            ((binder, rhs', erased) :: rest', body')
  termination_by 2 * (exprSizeBinds bindings + exprSize body) + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos body; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Pass M29 (`StructuralClean`): post-structural atomic cleanup pass.
    Freshens binders once at the root when needed and verifies `wellScoped`
    before running `cleanWalk`. -/
def structuralClean (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    cleanWalk [] unique
  else
    unique

end Moist.MIR.Advanced.StructuralClean

namespace Moist.MIR.Advanced

/-- Pass M29 (`StructuralClean`): post-structural atomic cleanup pass. -/
def structuralClean (expression : Expr) : Expr :=
  StructuralClean.structuralClean expression

end Moist.MIR.Advanced
