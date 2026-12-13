import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

/-! # Repeated Non-Value `Case` Alternative Thunk Sharing

Contracts such as `Certifying` (`Deleg` and `RegDeleg`) frequently emit
identical *effectful / non-value* `Case` alternatives (for example,
`.Case (unConstrData ...) [...]`). Unlike pure values (`.Lam`, `.Delay`,
`.Fix _ (.Lam _ _)`), non-value alternatives cannot be hoisted eagerly as
plain `Let` bindings without changing evaluation order, error behavior,
divergence, or `Trace` output.

`shareThunkBranches` walks an expression bottom-up (after ensuring unique
binders), and at each `.Case scrut alts` shares repeated identical non-value
alternatives (`isThunkShareable minSize alt = true`, occurring at least twice
according to `alphaEq`) behind `.Delay` bindings:

```
case scrut [alt₀, alt₁, ..., altₙ]
  ⟹
let thunk_k = delay rep in case scrut [..., force thunk_k, ...]
```

Because `.Delay rep` is a syntactic value that halts unconditionally without
evaluating `rep`, `rep` is only evaluated when the selected branch executes
`Force (.Var thunk_k)`, preserving exact lazy evaluation order, errors,
divergence, and traces.
-/

def isThunkShareable (minSize : Nat) (expression : Expr) : Bool :=
  exprSize expression ≥ minSize &&
    !expression.isAtom &&
    expression != .Error &&
    !(expression matches .Lam _ _ | .Delay _ | .Fix _ (.Lam _ _))

def collectShareableThunks (minSize : Nat) (alternatives : List Expr) : List Expr :=
  alternatives.foldl (init := []) fun acc alternative =>
    if isThunkShareable minSize alternative &&
       alternatives.countP (fun other => alphaEq other alternative) ≥ 2 &&
       !acc.any (fun rep => alphaEq rep alternative)
    then acc ++ [alternative]
    else acc

def replaceThunkBranch (representative : Expr) (thunkVar : VarId)
    (alternatives : List Expr) : List Expr :=
  alternatives.map fun alternative =>
    if alphaEq alternative representative then .Force (.Var thunkVar) else alternative

def applyThunkShares (nextUid : Nat) (scrutinee : Expr) (alternatives : List Expr) :
    List Expr → List (VarId × Expr × Bool) → Expr × Nat
  | [], acc =>
    let body := Expr.Case scrutinee alternatives
    (if acc.isEmpty then body else .Let acc body, nextUid)
  | representative :: rest, acc =>
    if alternatives.any (fun alternative => alphaEq alternative representative) then
      let thunkVar : VarId := { uid := nextUid, origin := .gen, hint := "thunk" }
      let alternatives' := replaceThunkBranch representative thunkVar alternatives
      applyThunkShares (nextUid + 1) scrutinee alternatives' rest
        (acc ++ [(thunkVar, .Delay representative, false)])
    else
      applyThunkShares nextUid scrutinee alternatives rest acc

private theorem exprSize_pos (expression : Expr) : 0 < exprSize expression := by
  cases expression <;> simp [exprSize] <;> omega

mutual
  def shareThunkBranchesWalk (minSize : Nat) (nextUid : Nat) (expression : Expr) : Expr × Nat :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => (expression, nextUid)
    | .Lam binder body =>
      let (body', nextUid') := shareThunkBranchesWalk minSize nextUid body
      (.Lam binder body', nextUid')
    | .Fix binder body =>
      let (body', nextUid') := shareThunkBranchesWalk minSize nextUid body
      (.Fix binder body', nextUid')
    | .App function argument =>
      let (function', nextUid1) := shareThunkBranchesWalk minSize nextUid function
      let (argument', nextUid2) := shareThunkBranchesWalk minSize nextUid1 argument
      (.App function' argument', nextUid2)
    | .Force body =>
      let (body', nextUid') := shareThunkBranchesWalk minSize nextUid body
      (.Force body', nextUid')
    | .Delay body =>
      let (body', nextUid') := shareThunkBranchesWalk minSize nextUid body
      (.Delay body', nextUid')
    | .Constr tag fields =>
      let (fields', nextUid') := shareThunkBranchesWalkList minSize nextUid fields
      (.Constr tag fields', nextUid')
    | .Case scrutinee alternatives =>
      let (scrutinee', nextUid1) := shareThunkBranchesWalk minSize nextUid scrutinee
      let (alternatives', nextUid2) := shareThunkBranchesWalkList minSize nextUid1 alternatives
      let representatives := collectShareableThunks minSize alternatives'
      applyThunkShares nextUid2 scrutinee' alternatives' representatives []
    | .Let bindings body =>
      let (bindings', nextUid1) := shareThunkBranchesWalkBinds minSize nextUid bindings
      let (body', nextUid2) := shareThunkBranchesWalk minSize nextUid1 body
      (.Let bindings' body', nextUid2)
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)

  def shareThunkBranchesWalkList (minSize : Nat) (nextUid : Nat) (expressions : List Expr) :
      List Expr × Nat :=
    match expressions with
    | [] => ([], nextUid)
    | expression :: rest =>
      let (expression', nextUid1) := shareThunkBranchesWalk minSize nextUid expression
      let (rest', nextUid2) := shareThunkBranchesWalkList minSize nextUid1 rest
      (expression' :: rest', nextUid2)
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_pos expression; omega)

  def shareThunkBranchesWalkBinds (minSize : Nat) (nextUid : Nat)
      (bindings : List (VarId × Expr × Bool)) : List (VarId × Expr × Bool) × Nat :=
    match bindings with
    | [] => ([], nextUid)
    | (binder, rhs, erased) :: rest =>
      let (rhs', nextUid1) := shareThunkBranchesWalk minSize nextUid rhs
      let (rest', nextUid2) := shareThunkBranchesWalkBinds minSize nextUid1 rest
      ((binder, rhs', erased) :: rest', nextUid2)
  termination_by 2 * exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Share repeated identical non-value `Case` alternatives (with `exprSize ≥ minSize`,
    excluding atoms, `.Error`, `.Lam`, `.Delay`, and `.Fix _ (.Lam _ _)`) as
    `.Delay` bindings around the `Case` and `.Force (.Var thunk)` at each site. -/
def shareThunkBranches (minSize : Nat := 16) (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then (shareThunkBranchesWalk minSize (maxUidExpr unique + 1) unique).1
  else unique

end Moist.MIR.Advanced
