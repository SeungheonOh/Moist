import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

/-! Non-leading static argument transformation for call-by-value Fix expressions.

For a 2+ argument recursive worker `.Fix r (.Lam p0 (.Lam p1 body))` whose
second parameter `p1` is invariant across every recursive call — i.e.,
`r, p0, p1` are pairwise distinct, `r` is free in `body`, neither `r`, `p0`,
nor `p1` is rebound inside `body`, and every occurrence of `r` in `body`
has the form `.App (.App (.Var r) arg0) (.Var p1)` (allowing nested invariant
recursive calls inside `arg0`) — lift `p1` outside the `Fix` while preserving
the outer two-argument calling convention:

  `.Lam p0 (.Lam p1 (.App (.Fix r (.Lam p0 (removeSecondArg r body))) (.Var p0)))`

Notice that `.Fix r (.Lam p0 body')` retains its mandatory outer `.Lam p0`,
and because both `.Lam p0` and `.Lam p1` remain outside the `Fix`, partial
applications such as `let g = f a0 in (g a1, g a1')` preserve exact CBV
semantics even when `g` is invoked with multiple distinct `p1` values.
-/

mutual
  /-- Every occurrence of `recursive` in `expression` is `.App (.App (.Var recursive) arg0) (.Var param1)`
      with `invariantSecondUses recursive param0 param1 arg0`, and neither `recursive`, `param0`,
      nor `param1` is rebound inside `expression`. -/
  def invariantSecondUses (recursive param0 param1 : VarId) : Expr → Bool
    | .Var binder => binder != recursive
    | .Lit _ | .Builtin _ | .Error => true
    | .Lam binder body | .Fix binder body =>
      binder != recursive && binder != param0 && binder != param1 &&
        invariantSecondUses recursive param0 param1 body
    | .App (.App (.Var binder) arg0) (.Var arg1) =>
      if binder == recursive then
        arg1 == param1 && invariantSecondUses recursive param0 param1 arg0
      else
        arg1 != recursive && invariantSecondUses recursive param0 param1 arg0
    | .App function argument =>
      invariantSecondUses recursive param0 param1 function &&
        invariantSecondUses recursive param0 param1 argument
    | .Force body | .Delay body => invariantSecondUses recursive param0 param1 body
    | .Constr _ arguments => invariantSecondUsesList recursive param0 param1 arguments
    | .Case scrutinee alternatives =>
      invariantSecondUses recursive param0 param1 scrutinee &&
        invariantSecondUsesList recursive param0 param1 alternatives
    | .Let bindings body => invariantSecondUsesLet recursive param0 param1 bindings body
  termination_by expression => sizeOf expression

  def invariantSecondUsesList (recursive param0 param1 : VarId) : List Expr → Bool
    | [] => true
    | expression :: rest =>
      invariantSecondUses recursive param0 param1 expression &&
        invariantSecondUsesList recursive param0 param1 rest
  termination_by expressions => sizeOf expressions

  def invariantSecondUsesLet (recursive param0 param1 : VarId) :
      List (VarId × Expr × Bool) → Expr → Bool
    | [], body => invariantSecondUses recursive param0 param1 body
    | (binder, rhs, _) :: rest, body =>
      binder != recursive && binder != param0 && binder != param1 &&
        invariantSecondUses recursive param0 param1 rhs &&
        invariantSecondUsesLet recursive param0 param1 rest body
  termination_by bindings body => sizeOf bindings + sizeOf body
end

mutual
  /-- Drop the second argument of every recursive call `.App (.App (.Var recursive) arg0) (.Var _)`. -/
  def removeSecondArg (recursive : VarId) : Expr → Expr
    | .App (.App (.Var binder) arg0) (.Var arg1) =>
      if binder == recursive then
        .App (.Var binder) (removeSecondArg recursive arg0)
      else
        .App (.App (.Var binder) (removeSecondArg recursive arg0)) (.Var arg1)
    | .App function argument =>
      .App (removeSecondArg recursive function) (removeSecondArg recursive argument)
    | .Lam binder body => .Lam binder (removeSecondArg recursive body)
    | .Fix binder body => .Fix binder (removeSecondArg recursive body)
    | .Force body => .Force (removeSecondArg recursive body)
    | .Delay body => .Delay (removeSecondArg recursive body)
    | .Constr tag arguments => .Constr tag (removeSecondArgList recursive arguments)
    | .Case scrutinee alternatives =>
      .Case (removeSecondArg recursive scrutinee) (removeSecondArgList recursive alternatives)
    | .Let bindings body =>
      .Let (removeSecondArgBinds recursive bindings) (removeSecondArg recursive body)
    | expression => expression
  termination_by expression => sizeOf expression

  def removeSecondArgList (recursive : VarId) : List Expr → List Expr
    | [] => []
    | expression :: rest =>
      removeSecondArg recursive expression :: removeSecondArgList recursive rest
  termination_by expressions => sizeOf expressions

  def removeSecondArgBinds (recursive : VarId) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool)
    | [] => []
    | (binder, rhs, erased) :: rest =>
      (binder, removeSecondArg recursive rhs, erased) :: removeSecondArgBinds recursive rest
  termination_by bindings => sizeOf bindings
end

/-- Root rewrite with bounded fuel for lifting multiple consecutive invariant
    non-leading parameters (e.g. `p1`, then `p2`, ...). Preserves `.Lam` nodes. -/
def staticArgumentsSecondRoot (fuel : Nat) : Expr → Expr
  | .Fix recursive (.Lam param0 (.Lam param1 body)) =>
    match fuel with
    | 0 => .Fix recursive (.Lam param0 (.Lam param1 body))
    | fuel + 1 =>
      if param0 != recursive && param1 != recursive && param1 != param0 &&
          (freeVars body).contains recursive &&
          invariantSecondUses recursive param0 param1 body then
        .Lam param0 (.Lam param1
          (.App (staticArgumentsSecondRoot fuel
            (.Fix recursive (.Lam param0 (removeSecondArg recursive body))))
            (.Var param0)))
      else .Fix recursive (.Lam param0 (.Lam param1 body))
  | expression => expression

/-- Bottom-up traversal bounded by `exprSize`; at each already-normalized node,
    `staticArgumentsSecondRoot (exprSize e) e` lifts any invariant second (and
    subsequent) parameters without re-traversing the expanded outer lambdas. -/
def staticArgumentsSecondCore (expression : Expr) : Expr :=
  rewriteBottomUp (fun e => staticArgumentsSecondRoot (exprSize e) e)
    (exprSize expression) expression

/-- Non-leading static argument transformation with binder hygiene. -/
def staticArgumentsSecond (expression : Expr) : Expr :=
  staticArgumentsSecondCore (uniqueOptimizationBinders expression)

/-- Alias for the pass entry point `staticArgumentsExt`. -/
def staticArgumentsExt (expression : Expr) : Expr :=
  staticArgumentsSecond expression

end Moist.MIR.Advanced
