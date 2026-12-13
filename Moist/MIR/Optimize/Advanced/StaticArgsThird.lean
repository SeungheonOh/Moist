import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

/-! Non-leading static argument transformation for the third parameter of
    call-by-value `Fix` expressions.

For a 3+ argument recursive worker `.Fix r (.Lam p0 (.Lam p1 (.Lam p2 body)))`
whose third parameter `p2` is invariant across every recursive call — i.e.,
`r, p0, p1, p2` are pairwise distinct, `r` is free in `body`, none of `r, p0, p1, p2`
is rebound inside `body`, and every occurrence of `r` in `body` has the form
`.App (.App (.App (.Var r) arg0) arg1) (.Var p2)` (allowing nested invariant
recursive calls inside `arg0` and `arg1`) — lift `p2` outside the `Fix` while
preserving the outer three-argument calling convention:

  `.Lam p0 (.Lam p1 (.Lam p2 (.App (.App (.Fix r (.Lam p0 (.Lam p1 (removeThirdArg r body)))) (.Var p0)) (.Var p1))))`

Notice that `.Fix r (.Lam p0 (.Lam p1 body'))` retains its mandatory outer `.Lam p0`,
and because `.Lam p0`, `.Lam p1`, and `.Lam p2` remain outside the `Fix`, partial
applications such as `let g = f a0 a1 in (g a2, g a2')` preserve exact CBV
semantics even when `g` is invoked with multiple distinct `p2` values.
-/

mutual
  /-- Every occurrence of `recursive` in `expression` is
      `.App (.App (.App (.Var recursive) arg0) arg1) (.Var param2)` with
      `invariantThirdUses recursive param0 param1 param2 arg0` and
      `invariantThirdUses recursive param0 param1 param2 arg1`, and none of
      `recursive`, `param0`, `param1`, `param2` is rebound inside `expression`. -/
  def invariantThirdUses (recursive param0 param1 param2 : VarId) : Expr → Bool
    | .Var binder => binder != recursive
    | .Lit _ | .Builtin _ | .Error => true
    | .Lam binder body | .Fix binder body =>
      binder != recursive && binder != param0 && binder != param1 && binder != param2 &&
        invariantThirdUses recursive param0 param1 param2 body
    | .App (.App (.App (.Var binder) arg0) arg1) (.Var arg2) =>
      if binder == recursive then
        arg2 == param2 &&
          invariantThirdUses recursive param0 param1 param2 arg0 &&
          invariantThirdUses recursive param0 param1 param2 arg1
      else
        arg2 != recursive &&
          invariantThirdUses recursive param0 param1 param2 arg0 &&
          invariantThirdUses recursive param0 param1 param2 arg1
    | .App function argument =>
      invariantThirdUses recursive param0 param1 param2 function &&
        invariantThirdUses recursive param0 param1 param2 argument
    | .Force body | .Delay body => invariantThirdUses recursive param0 param1 param2 body
    | .Constr _ arguments => invariantThirdUsesList recursive param0 param1 param2 arguments
    | .Case scrutinee alternatives =>
      invariantThirdUses recursive param0 param1 param2 scrutinee &&
        invariantThirdUsesList recursive param0 param1 param2 alternatives
    | .Let bindings body => invariantThirdUsesLet recursive param0 param1 param2 bindings body
  termination_by expression => sizeOf expression

  def invariantThirdUsesList (recursive param0 param1 param2 : VarId) : List Expr → Bool
    | [] => true
    | expression :: rest =>
      invariantThirdUses recursive param0 param1 param2 expression &&
        invariantThirdUsesList recursive param0 param1 param2 rest
  termination_by expressions => sizeOf expressions

  def invariantThirdUsesLet (recursive param0 param1 param2 : VarId) :
      List (VarId × Expr × Bool) → Expr → Bool
    | [], body => invariantThirdUses recursive param0 param1 param2 body
    | (binder, rhs, _) :: rest, body =>
      binder != recursive && binder != param0 && binder != param1 && binder != param2 &&
        invariantThirdUses recursive param0 param1 param2 rhs &&
        invariantThirdUsesLet recursive param0 param1 param2 rest body
  termination_by bindings body => sizeOf bindings + sizeOf body
end

mutual
  /-- Drop the third argument of every recursive call
      `.App (.App (.App (.Var recursive) arg0) arg1) (.Var _)`. -/
  def removeThirdArg (recursive : VarId) : Expr → Expr
    | .App (.App (.App (.Var binder) arg0) arg1) (.Var arg2) =>
      if binder == recursive then
        .App (.App (.Var binder) (removeThirdArg recursive arg0)) (removeThirdArg recursive arg1)
      else
        .App (.App (.App (.Var binder) (removeThirdArg recursive arg0))
          (removeThirdArg recursive arg1)) (.Var arg2)
    | .App function argument =>
      .App (removeThirdArg recursive function) (removeThirdArg recursive argument)
    | .Lam binder body => .Lam binder (removeThirdArg recursive body)
    | .Fix binder body => .Fix binder (removeThirdArg recursive body)
    | .Force body => .Force (removeThirdArg recursive body)
    | .Delay body => .Delay (removeThirdArg recursive body)
    | .Constr tag arguments => .Constr tag (removeThirdArgList recursive arguments)
    | .Case scrutinee alternatives =>
      .Case (removeThirdArg recursive scrutinee) (removeThirdArgList recursive alternatives)
    | .Let bindings body =>
      .Let (removeThirdArgBinds recursive bindings) (removeThirdArg recursive body)
    | expression => expression
  termination_by expression => sizeOf expression

  def removeThirdArgList (recursive : VarId) : List Expr → List Expr
    | [] => []
    | expression :: rest =>
      removeThirdArg recursive expression :: removeThirdArgList recursive rest
  termination_by expressions => sizeOf expressions

  def removeThirdArgBinds (recursive : VarId) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool)
    | [] => []
    | (binder, rhs, erased) :: rest =>
      (binder, removeThirdArg recursive rhs, erased) :: removeThirdArgBinds recursive rest
  termination_by bindings => sizeOf bindings
end

/-- Root rewrite with bounded fuel for lifting multiple consecutive invariant
    3rd+ parameters (e.g. `p2`, then `p3`, ...). Preserves `.Lam` nodes. -/
def staticArgumentsThirdRoot (fuel : Nat) : Expr → Expr
  | .Fix recursive (.Lam param0 (.Lam param1 (.Lam param2 body))) =>
    match fuel with
    | 0 => .Fix recursive (.Lam param0 (.Lam param1 (.Lam param2 body)))
    | fuel + 1 =>
      if param0 != recursive && param1 != recursive && param2 != recursive &&
          param1 != param0 && param2 != param0 && param2 != param1 &&
          (freeVars body).contains recursive &&
          invariantThirdUses recursive param0 param1 param2 body then
        .Lam param0 (.Lam param1 (.Lam param2
          (.App (.App (staticArgumentsThirdRoot fuel
            (.Fix recursive (.Lam param0 (.Lam param1 (removeThirdArg recursive body)))))
            (.Var param0)) (.Var param1))))
      else .Fix recursive (.Lam param0 (.Lam param1 (.Lam param2 body)))
  | expression => expression

/-- Bottom-up traversal bounded by `exprSize`; at each already-normalized node,
    `staticArgumentsThirdRoot (exprSize e) e` lifts any invariant third (and
    subsequent) parameters without re-traversing the expanded outer lambdas. -/
def staticArgumentsThirdCore (expression : Expr) : Expr :=
  rewriteBottomUp (fun e => staticArgumentsThirdRoot (exprSize e) e)
    (exprSize expression) expression

/-- Third-parameter static argument transformation with binder hygiene. -/
def staticArgumentsThird (expression : Expr) : Expr :=
  staticArgumentsThirdCore (uniqueOptimizationBinders expression)

end Moist.MIR.Advanced
