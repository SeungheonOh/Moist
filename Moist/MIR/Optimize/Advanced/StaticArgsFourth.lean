import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

/-! Non-leading static argument transformation for the fourth parameter of
    call-by-value `Fix` expressions.

For a 4+ argument recursive worker `.Fix r (.Lam p0 (.Lam p1 (.Lam p2 (.Lam p3 body))))`
whose fourth parameter `p3` is invariant across every recursive call — i.e.,
`r, p0, p1, p2, p3` are pairwise distinct, `r` is free in `body`, none of
`r, p0, p1, p2, p3` is rebound inside `body`, and every occurrence of `r` in `body`
has the form `.App (.App (.App (.App (.Var r) arg0) arg1) arg2) (.Var p3)`
(allowing nested invariant recursive calls inside `arg0`, `arg1`, and `arg2`) —
lift `p3` outside the `Fix` while preserving the outer four-argument calling convention:

  `.Lam p0 (.Lam p1 (.Lam p2 (.Lam p3 (.App (.App (.App (.Fix r (.Lam p0 (.Lam p1 (.Lam p2 (removeFourthArg r body))))) (.Var p0)) (.Var p1)) (.Var p2)))))`

Notice that `.Fix r (.Lam p0 (.Lam p1 (.Lam p2 body')))` retains its mandatory
outer `.Lam p0`, and because `.Lam p0`, `.Lam p1`, `.Lam p2`, and `.Lam p3`
remain outside the `Fix`, partial applications preserve exact CBV semantics
even when invoked with multiple distinct `p3` values.
-/

mutual
  /-- Every occurrence of `recursive` in `expression` is
      `.App (.App (.App (.App (.Var recursive) arg0) arg1) arg2) (.Var param3)` with
      `invariantFourthUses` holding on `arg0`, `arg1`, `arg2`, and none of
      `recursive`, `param0`, `param1`, `param2`, `param3` is rebound inside `expression`. -/
  def invariantFourthUses (recursive param0 param1 param2 param3 : VarId) : Expr → Bool
    | .Var binder => binder != recursive
    | .Lit _ | .Builtin _ | .Error => true
    | .Lam binder body | .Fix binder body =>
      binder != recursive && binder != param0 && binder != param1 &&
        binder != param2 && binder != param3 &&
        invariantFourthUses recursive param0 param1 param2 param3 body
    | .App (.App (.App (.App (.Var binder) arg0) arg1) arg2) (.Var arg3) =>
      if binder == recursive then
        arg3 == param3 &&
          invariantFourthUses recursive param0 param1 param2 param3 arg0 &&
          invariantFourthUses recursive param0 param1 param2 param3 arg1 &&
          invariantFourthUses recursive param0 param1 param2 param3 arg2
      else
        arg3 != recursive &&
          invariantFourthUses recursive param0 param1 param2 param3 arg0 &&
          invariantFourthUses recursive param0 param1 param2 param3 arg1 &&
          invariantFourthUses recursive param0 param1 param2 param3 arg2
    | .App function argument =>
      invariantFourthUses recursive param0 param1 param2 param3 function &&
        invariantFourthUses recursive param0 param1 param2 param3 argument
    | .Force body | .Delay body =>
      invariantFourthUses recursive param0 param1 param2 param3 body
    | .Constr _ arguments =>
      invariantFourthUsesList recursive param0 param1 param2 param3 arguments
    | .Case scrutinee alternatives =>
      invariantFourthUses recursive param0 param1 param2 param3 scrutinee &&
        invariantFourthUsesList recursive param0 param1 param2 param3 alternatives
    | .Let bindings body =>
      invariantFourthUsesLet recursive param0 param1 param2 param3 bindings body
  termination_by expression => sizeOf expression

  def invariantFourthUsesList (recursive param0 param1 param2 param3 : VarId) : List Expr → Bool
    | [] => true
    | expression :: rest =>
      invariantFourthUses recursive param0 param1 param2 param3 expression &&
        invariantFourthUsesList recursive param0 param1 param2 param3 rest
  termination_by expressions => sizeOf expressions

  def invariantFourthUsesLet (recursive param0 param1 param2 param3 : VarId) :
      List (VarId × Expr × Bool) → Expr → Bool
    | [], body => invariantFourthUses recursive param0 param1 param2 param3 body
    | (binder, rhs, _) :: rest, body =>
      binder != recursive && binder != param0 && binder != param1 &&
        binder != param2 && binder != param3 &&
        invariantFourthUses recursive param0 param1 param2 param3 rhs &&
        invariantFourthUsesLet recursive param0 param1 param2 param3 rest body
  termination_by bindings body => sizeOf bindings + sizeOf body
end

mutual
  /-- Drop the fourth argument of every recursive call
      `.App (.App (.App (.App (.Var recursive) arg0) arg1) arg2) (.Var _)`. -/
  def removeFourthArg (recursive : VarId) : Expr → Expr
    | .App (.App (.App (.App (.Var binder) arg0) arg1) arg2) (.Var arg3) =>
      if binder == recursive then
        .App (.App (.App (.Var binder) (removeFourthArg recursive arg0))
          (removeFourthArg recursive arg1)) (removeFourthArg recursive arg2)
      else
        .App (.App (.App (.App (.Var binder) (removeFourthArg recursive arg0))
          (removeFourthArg recursive arg1)) (removeFourthArg recursive arg2)) (.Var arg3)
    | .App function argument =>
      .App (removeFourthArg recursive function) (removeFourthArg recursive argument)
    | .Lam binder body => .Lam binder (removeFourthArg recursive body)
    | .Fix binder body => .Fix binder (removeFourthArg recursive body)
    | .Force body => .Force (removeFourthArg recursive body)
    | .Delay body => .Delay (removeFourthArg recursive body)
    | .Constr tag arguments => .Constr tag (removeFourthArgList recursive arguments)
    | .Case scrutinee alternatives =>
      .Case (removeFourthArg recursive scrutinee) (removeFourthArgList recursive alternatives)
    | .Let bindings body =>
      .Let (removeFourthArgBinds recursive bindings) (removeFourthArg recursive body)
    | expression => expression
  termination_by expression => sizeOf expression

  def removeFourthArgList (recursive : VarId) : List Expr → List Expr
    | [] => []
    | expression :: rest =>
      removeFourthArg recursive expression :: removeFourthArgList recursive rest
  termination_by expressions => sizeOf expressions

  def removeFourthArgBinds (recursive : VarId) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool)
    | [] => []
    | (binder, rhs, erased) :: rest =>
      (binder, removeFourthArg recursive rhs, erased) :: removeFourthArgBinds recursive rest
  termination_by bindings => sizeOf bindings
end

/-- Root rewrite with bounded fuel for lifting multiple consecutive invariant
    4th+ parameters (e.g. `p3`, then `p4`, ...). Preserves `.Lam` nodes. -/
def staticArgumentsFourthRoot (fuel : Nat) : Expr → Expr
  | .Fix recursive (.Lam param0 (.Lam param1 (.Lam param2 (.Lam param3 body)))) =>
    match fuel with
    | 0 => .Fix recursive (.Lam param0 (.Lam param1 (.Lam param2 (.Lam param3 body))))
    | fuel + 1 =>
      if param0 != recursive && param1 != recursive && param2 != recursive && param3 != recursive &&
          param1 != param0 && param2 != param0 && param3 != param0 &&
          param2 != param1 && param3 != param1 && param3 != param2 &&
          (freeVars body).contains recursive &&
          invariantFourthUses recursive param0 param1 param2 param3 body then
        .Lam param0 (.Lam param1 (.Lam param2 (.Lam param3
          (.App (.App (.App (staticArgumentsFourthRoot fuel
            (.Fix recursive (.Lam param0 (.Lam param1 (.Lam param2 (removeFourthArg recursive body))))))
            (.Var param0)) (.Var param1)) (.Var param2)))))
      else .Fix recursive (.Lam param0 (.Lam param1 (.Lam param2 (.Lam param3 body))))
  | expression => expression

/-- Bottom-up traversal bounded by `exprSize`; at each already-normalized node,
    `staticArgumentsFourthRoot (exprSize e) e` lifts any invariant fourth (and
    subsequent) parameters without re-traversing the expanded outer lambdas. -/
def staticArgumentsFourthCore (expression : Expr) : Expr :=
  rewriteBottomUp (fun e => staticArgumentsFourthRoot (exprSize e) e)
    (exprSize expression) expression

/-- Fourth-parameter static argument transformation with binder hygiene. -/
def staticArgumentsFourth (expression : Expr) : Expr :=
  staticArgumentsFourthCore (uniqueOptimizationBinders expression)

end Moist.MIR.Advanced
