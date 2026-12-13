import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-- Builtins whose 2-argument saturated application is semantically symmetric on all
    values under every semantics variant (`C` and `E`): commutative arithmetic and
    symmetric equality checks. -/
def isCommutativeBuiltin : BuiltinFun → Bool
  | .AddInteger | .MultiplyInteger
  | .EqualsInteger | .EqualsByteString | .EqualsString | .EqualsData => true
  | _ => false

private def varLt (a b : VarId) : Bool :=
  a.origin.ctorIdx < b.origin.ctorIdx ||
  (a.origin.ctorIdx == b.origin.ctorIdx && a.uid < b.uid)

/-- Canonical swap predicate for two atomic arguments (`Var`, `Builtin`, `Lit`):
    places `.Lit _` on the right when paired with a non-literal atom, places
    `.Var _` before `.Builtin _`, and orders `.Var a` vs `.Var c` by
    `(origin.ctorIdx, uid)`. -/
def shouldSwapAtoms : Expr → Expr → Bool
  | .Lit _, .Var _ => true
  | .Lit _, .Builtin _ => true
  | .Builtin _, .Var _ => true
  | .Var a, .Var c => varLt c a
  | _, _ => false

/-- Local root rewrite for commutative builtin canonicalization. -/
def commutativeRoot : Expr → Expr
  | .App (.App (.Builtin builtin) left) right =>
    if isCommutativeBuiltin builtin && left.isAtom && right.isAtom &&
        shouldSwapAtoms left right then
      .App (.App (.Builtin builtin) right) left
    else
      .App (.App (.Builtin builtin) left) right
  | expression => expression

/-- Canonicalize operand order on saturated commutative builtin applications
    whose operands are both atomic. -/
def canonicalizeCommutative (expression : Expr) : Expr :=
  rewriteBottomUp commutativeRoot (exprSize expression) expression

end Moist.MIR.Advanced
