import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

/-! # Identical Pure-Value `Case` Alternative Sharing

In real validators and SOP matches, multiple `Case` branches frequently have
identical open `.Lam`, `.Delay`, or `.Fix _ (.Lam _ _)` handlers (for example,
identical field-extracting continuations referencing outer bindings).

`shareCaseBranches` walks an expression bottom-up (after ensuring unique
binders), and at each `.Case scrut alts` shares repeated identical pure-value
alternatives (`isShareableBranchValue alt = true`, appearing at least twice
according to `alphaEq`) into outer `Let` bindings:

```
case scrut [alt₀, alt₁, ..., altₙ]
  ⟹
let branch_k = rep in case scrut [..., branch_k, ...]
```

Because `.Lam`, `.Delay`, and `.Fix _ (.Lam _ _)` are syntactic values that
halt cleanly without side effects or errors, hoisting them into a `Let`
binding immediately before the `Case` preserves exact evaluation order, traces,
and contextual semantics.
-/

def isShareableBranchValue (expression : Expr) : Bool :=
  exprSize expression ≥ 8 &&
    match expression with
    | .Lam _ _ | .Delay _ | .Fix _ (.Lam _ _) => true
    | _ => false

def findShareableBranch (alternatives : List Expr) : Option Expr :=
  alternatives.find? fun alternative =>
    isShareableBranchValue alternative &&
      alternatives.countP (fun other => alphaEq other alternative) ≥ 2

def replaceBranch (representative : Expr) (branchVar : VarId)
    (alternatives : List Expr) : List Expr :=
  alternatives.map fun alternative =>
    if alphaEq alternative representative then .Var branchVar else alternative

def shareAltsGo : Nat → Nat → Expr → List Expr → List (VarId × Expr × Bool) → Expr × Nat
  | 0, nextUid, scrutinee, alternatives, acc =>
    let body := Expr.Case scrutinee alternatives
    (if acc.isEmpty then body else .Let acc body, nextUid)
  | fuel + 1, nextUid, scrutinee, alternatives, acc =>
    match findShareableBranch alternatives with
    | none =>
      let body := Expr.Case scrutinee alternatives
      (if acc.isEmpty then body else .Let acc body, nextUid)
    | some representative =>
      let branchVar : VarId := { uid := nextUid, origin := .gen, hint := "branch" }
      let alternatives' := replaceBranch representative branchVar alternatives
      shareAltsGo fuel (nextUid + 1) scrutinee alternatives'
        (acc ++ [(branchVar, representative, false)])

private theorem exprSize_pos (expression : Expr) : 0 < exprSize expression := by
  cases expression <;> simp [exprSize] <;> omega

mutual
  def shareCaseBranchesWalk (nextUid : Nat) (expression : Expr) : Expr × Nat :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => (expression, nextUid)
    | .Lam binder body =>
      let (body', nextUid') := shareCaseBranchesWalk nextUid body
      (.Lam binder body', nextUid')
    | .Fix binder body =>
      let (body', nextUid') := shareCaseBranchesWalk nextUid body
      (.Fix binder body', nextUid')
    | .App function argument =>
      let (function', nextUid1) := shareCaseBranchesWalk nextUid function
      let (argument', nextUid2) := shareCaseBranchesWalk nextUid1 argument
      (.App function' argument', nextUid2)
    | .Force body =>
      let (body', nextUid') := shareCaseBranchesWalk nextUid body
      (.Force body', nextUid')
    | .Delay body =>
      let (body', nextUid') := shareCaseBranchesWalk nextUid body
      (.Delay body', nextUid')
    | .Constr tag fields =>
      let (fields', nextUid') := shareCaseBranchesWalkList nextUid fields
      (.Constr tag fields', nextUid')
    | .Case scrutinee alternatives =>
      let (scrutinee', nextUid1) := shareCaseBranchesWalk nextUid scrutinee
      let (alternatives', nextUid2) := shareCaseBranchesWalkList nextUid1 alternatives
      shareAltsGo alternatives'.length nextUid2 scrutinee' alternatives' []
    | .Let bindings body =>
      let (bindings', nextUid1) := shareCaseBranchesWalkBinds nextUid bindings
      let (body', nextUid2) := shareCaseBranchesWalk nextUid1 body
      (.Let bindings' body', nextUid2)
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)

  def shareCaseBranchesWalkList (nextUid : Nat) (expressions : List Expr) : List Expr × Nat :=
    match expressions with
    | [] => ([], nextUid)
    | expression :: rest =>
      let (expression', nextUid1) := shareCaseBranchesWalk nextUid expression
      let (rest', nextUid2) := shareCaseBranchesWalkList nextUid1 rest
      (expression' :: rest', nextUid2)
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := exprSize_pos expression; omega)

  def shareCaseBranchesWalkBinds (nextUid : Nat) (bindings : List (VarId × Expr × Bool)) :
      List (VarId × Expr × Bool) × Nat :=
    match bindings with
    | [] => ([], nextUid)
    | (binder, rhs, erased) :: rest =>
      let (rhs', nextUid1) := shareCaseBranchesWalk nextUid rhs
      let (rest', nextUid2) := shareCaseBranchesWalkBinds nextUid1 rest
      ((binder, rhs', erased) :: rest', nextUid2)
  termination_by 2 * exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Share repeated identical pure-value `Case` alternatives (`Lam`, `Delay`,
    or `Fix _ (Lam _ _)` with `exprSize ≥ 8`) into `Let` bindings directly
    around the `Case`. -/
def shareCaseBranches (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then (shareCaseBranchesWalk (maxUidExpr unique + 1) unique).1
  else unique

end Moist.MIR.Advanced
