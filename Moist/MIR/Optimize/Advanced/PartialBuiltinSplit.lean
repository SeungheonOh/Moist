import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

/-! Partial builtin argument splitting for tag and branch exposure.

When a `let` binds a partially applied comparison builtin whose first argument
is non-atomic, e.g.

```
let eq = equalsInteger (fstPair p)
in case (eq 0) [case (eq 1) [error, ()], error]
```

`caseTagChains` cannot resolve `eq` through `resolvedTagTest` because the tag
expression inside `eq` is not an atom (`Var`). Splitting the non-atomic argument
into its own `let` binding immediately before `eq` exposes `eq = equalsInteger
argVar` while preserving exact evaluation order (the argument is evaluated once
when `eq` was defined, before `eq` is applied to its second argument in the
`Case` scrutinees):

```
let arg_k = fstPair p
let eq = equalsInteger arg_k
in case (eq 0) [case (eq 1) [error, ()], error]
```
-/

open Moist.Plutus.Term

def isSplitBuiltin : BuiltinFun → Bool
  | .EqualsInteger | .LessThanInteger | .LessThanEqualsInteger
  | .EqualsByteString | .EqualsData => true
  | _ => false

def splitCandidate? : Expr → Option (BuiltinFun × Expr)
  | .App (.Builtin builtin) arg =>
    if isSplitBuiltin builtin && !arg.isAtom then some (builtin, arg) else none
  | _ => none

theorem splitCandidate?_some {rhs : Expr} {builtin : BuiltinFun} {arg : Expr}
    (h : splitCandidate? rhs = some (builtin, arg)) :
    rhs = .App (.Builtin builtin) arg ∧ isSplitBuiltin builtin = true ∧ arg.isAtom = false := by
  cases rhs with
  | App fn a =>
    cases fn with
    | Builtin b =>
      simp only [splitCandidate?] at h
      split at h
      · cases h; rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨rfl, hc.1, hc.2⟩
      · cases h
    | _ => simp [splitCandidate?] at h
  | _ => simp [splitCandidate?] at h

mutual
  /-- Whether `binder` appears as the function in a `.Case (.App (.Var binder) _) _`
      scrutinee anywhere in the expression (respecting shadowing). -/
  def usesAppliedInCase (binder : VarId) : Expr → Bool
    | .Case scrutinee alternatives =>
      let hit := match scrutinee with
        | .App (.Var fn) _ => fn == binder
        | _ => false
      hit || usesAppliedInCase binder scrutinee || usesAppliedInCaseList binder alternatives
    | .Lam x body | .Fix x body =>
      if x == binder then false else usesAppliedInCase binder body
    | .App function argument =>
      usesAppliedInCase binder function || usesAppliedInCase binder argument
    | .Force body | .Delay body => usesAppliedInCase binder body
    | .Constr _ fields => usesAppliedInCaseList binder fields
    | .Let bindings body => usesAppliedInCaseBinds binder bindings body
    | .Var _ | .Lit _ | .Builtin _ | .Error => false
  termination_by expression => sizeOf expression

  def usesAppliedInCaseList (binder : VarId) : List Expr → Bool
    | [] => false
    | expression :: rest =>
      usesAppliedInCase binder expression || usesAppliedInCaseList binder rest
  termination_by expressions => sizeOf expressions

  def usesAppliedInCaseBinds (binder : VarId) : List (VarId × Expr × Bool) → Expr → Bool
    | [], body => usesAppliedInCase binder body
    | (other, rhs, _) :: rest, body =>
      usesAppliedInCase binder rhs ||
        if other == binder then false else usesAppliedInCaseBinds binder rest body
  termination_by bindings body => sizeOf bindings + sizeOf body
end

private theorem splitExprSize_pos (expression : Expr) : 0 < exprSize expression := by
  cases expression <;> simp [exprSize] <;> omega

set_option linter.unusedVariables false in
mutual
  def splitWalk (nextUid : Nat) (expression : Expr) : Expr × Nat :=
    match expression with
    | .Let [] body => splitWalk nextUid body
    | .Let ((binder, rhs, erased) :: rest) body =>
      match hcand : splitCandidate? rhs with
      | some (builtin, arg) =>
        if usesAppliedInCase binder (.Let rest body) then
          let argVar : VarId := { uid := nextUid, origin := .gen, hint := "arg" }
          let (arg', nextUid1) := splitWalk (nextUid + 1) arg
          let (restBody', nextUid2) := splitWalk nextUid1 (.Let rest body)
          (.Let [(argVar, arg', false), (binder, .App (.Builtin builtin) (.Var argVar), erased)]
            restBody', nextUid2)
        else
          let (rhs', nextUid1) := splitWalk nextUid rhs
          let (restBody', nextUid2) := splitWalk nextUid1 (.Let rest body)
          (.Let [(binder, rhs', erased)] restBody', nextUid2)
      | none =>
        let (rhs', nextUid1) := splitWalk nextUid rhs
        let (restBody', nextUid2) := splitWalk nextUid1 (.Let rest body)
        (.Let [(binder, rhs', erased)] restBody', nextUid2)
    | .Lam binder body =>
      let (body', nextUid') := splitWalk nextUid body
      (.Lam binder body', nextUid')
    | .Fix binder body =>
      let (body', nextUid') := splitWalk nextUid body
      (.Fix binder body', nextUid')
    | .App function argument =>
      let (function', nextUid1) := splitWalk nextUid function
      let (argument', nextUid2) := splitWalk nextUid1 argument
      (.App function' argument', nextUid2)
    | .Force body =>
      let (body', nextUid') := splitWalk nextUid body
      (.Force body', nextUid')
    | .Delay body =>
      let (body', nextUid') := splitWalk nextUid body
      (.Delay body', nextUid')
    | .Constr tag fields =>
      let (fields', nextUid') := splitWalkList nextUid fields
      (.Constr tag fields', nextUid')
    | .Case scrutinee alternatives =>
      let (scrutinee', nextUid1) := splitWalk nextUid scrutinee
      let (alternatives', nextUid2) := splitWalkList nextUid1 alternatives
      (.Case scrutinee' alternatives', nextUid2)
    | .Var _ | .Lit _ | .Builtin _ | .Error => (expression, nextUid)
  termination_by 2 * exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize, exprSizeBinds]; omega)
      | (have ⟨hrhs, _⟩ := splitCandidate?_some hcand; subst hrhs
         simp only [exprSize, exprSizeBinds]; omega)
      | (simp only [exprSize, exprSizeBinds]; have := splitExprSize_pos rhs; omega)
      | (simp only [exprSize]; omega)

  def splitWalkList (nextUid : Nat) (expressions : List Expr) : List Expr × Nat :=
    match expressions with
    | [] => ([], nextUid)
    | expression :: rest =>
      let (expression', nextUid1) := splitWalk nextUid expression
      let (rest', nextUid2) := splitWalkList nextUid1 rest
      (expression' :: rest', nextUid2)
  termination_by 2 * exprSizeList expressions + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeList]; omega)
      | (simp only [exprSizeList]; have := splitExprSize_pos expression; omega)
end

/-- Split non-atomic first arguments of partially applied comparison builtins
    (`equalsInteger`, `lessThanInteger`, `lessThanEqualsInteger`,
    `equalsByteString`, `equalsData`) when the bound partial application is used
    as `Case (App (Var binder) _) _`. -/
def splitPartialBuiltins (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then (splitWalk (maxUidExpr unique + 1) unique).1
  else unique

end Moist.MIR.Advanced
