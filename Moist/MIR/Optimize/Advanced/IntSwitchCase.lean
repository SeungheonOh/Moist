import Moist.MIR.Optimize.Advanced.Traversal

namespace Moist.MIR.Advanced.IntSwitchCase

open Moist.Plutus.Term
open Moist.MIR
open Moist.MIR.Advanced (rewriteBottomUp)

/-! # Pass: Guarded Contiguous Integer Equality Chain → Integer `Case` (`intSwitchCase`)

When an integer variable `x` is already guarded on entry as `0 ≤ x` by a
dominating comparison (`x < 0`, `x ≤ -1`, `0 ≤ x`, or `-1 < x`), rewrites a
nested `EqualsInteger` chain covering `0, 1, ..., n` (`2 ≤ n ≤ 32`):

```
Case (EqualsInteger x 0) [
  Case (EqualsInteger x 1) [
    ...
      Case (EqualsInteger x n) [fb, en],
    ...
    e1],
  e0]
```

into an integer `Case`:
- if `fb = .Error`: `.Case (.Var x) [e0, ..., en]` (out-of-range tags fail directly);
- otherwise: `.Case (LessThanInteger n (.Var x)) [.Case (.Var x) [e0, ..., en], fb]`.

Because the outer `<` / `≤` guard already verified both that `x` is an
`Integer` value and that `cIntegerOk sv x = true` (`0 ≤ x`) under both
Variants C and E, no `.VConstr`/non-integer mismatch or `Variant E` integer
bound mismatch can occur.
-/

def matchEqIntVarConst (scrut : Expr) : Option (VarId × Int) :=
  match scrut with
  | .App (.App (.Builtin .EqualsInteger) (.Var x))
      (.Lit (.Integer k, .AtomicType .TypeInteger)) =>
    some (x, k)
  | .App (.App (.Builtin .EqualsInteger)
      (.Lit (.Integer k, .AtomicType .TypeInteger))) (.Var x) =>
    some (x, k)
  | _ => none

def collectIntChain (x : VarId) (nextK : Nat) : Expr → List Expr × Expr
  | .Case scrut [falseArm, trueArm] =>
    match matchEqIntVarConst scrut with
    | some (y, k) =>
      if y == x && k == Int.ofNat nextK then
        let (restArms, fb) := collectIntChain x (nextK + 1) falseArm
        (trueArm :: restArms, fb)
      else
        ([], .Case scrut [falseArm, trueArm])
    | none => ([], .Case scrut [falseArm, trueArm])
  | other => ([], other)

def matchEqVarConst (eq : VarId) (scrut : Expr) : Option Int :=
  match scrut with
  | .App (.Var eq') (.Lit (.Integer k, .AtomicType .TypeInteger)) =>
    if eq' == eq then some k else none
  | _ => none

def collectIntChainViaVar (eq : VarId) (nextK : Nat) : Expr → List Expr × Expr
  | .Case scrut [falseArm, trueArm] =>
    match matchEqVarConst eq scrut with
    | some k =>
      if k == Int.ofNat nextK then
        let (restArms, fb) := collectIntChainViaVar eq (nextK + 1) falseArm
        (trueArm :: restArms, fb)
      else
        ([], .Case scrut [falseArm, trueArm])
    | none => ([], .Case scrut [falseArm, trueArm])
  | other => ([], other)

def ltIntExpr (lhs rhs : Expr) : Expr :=
  .App (.App (.Builtin .LessThanInteger) lhs) rhs

def intLitExpr (k : Int) : Expr :=
  .Lit (.Integer k, .AtomicType .TypeInteger)

/-- Match a lower-bound comparison guard ensuring `0 ≤ x` on either the false
    (`falseIsNonNeg = true`) or true (`falseIsNonNeg = false`) arm. -/
def matchLowerZeroGuard (scrut : Expr) : Option (VarId × Bool) :=
  match scrut with
  | .App (.App (.Builtin .LessThanInteger) (.Var x))
      (.Lit (.Integer 0, .AtomicType .TypeInteger)) =>
    some (x, true)
  | .App (.App (.Builtin .LessThanEqualsInteger) (.Var x))
      (.Lit (.Integer (-1), .AtomicType .TypeInteger)) =>
    some (x, true)
  | .App (.App (.Builtin .LessThanEqualsInteger)
      (.Lit (.Integer 0, .AtomicType .TypeInteger))) (.Var x) =>
    some (x, false)
  | .App (.App (.Builtin .LessThanInteger)
      (.Lit (.Integer (-1), .AtomicType .TypeInteger))) (.Var x) =>
    some (x, false)
  | _ => none

def extractChain (x : VarId) (arm : Expr) : List Expr × Expr × Bool :=
  match arm with
  | .Let [(eq, .App (.Builtin .EqualsInteger) (.Var y), _)] body =>
    if (y == x) && !(eq == x) then
      let (arms, fb) := collectIntChainViaVar eq 0 body
      (arms, fb, !arms.any (fun a => (freeVars a).contains eq) && !(freeVars fb).contains eq)
    else
      let (arms, fb) := collectIntChain x 0 arm
      (arms, fb, true)
  | _ =>
    let (arms, fb) := collectIntChain x 0 arm
    (arms, fb, true)

def rewriteNonNegChain (x : VarId) (arm : Expr) : Expr :=
  let (arms, fb, eqCheck) := extractChain x arm
  if 3 ≤ arms.length && arms.length ≤ 33 && eqCheck then
    match fb with
    | .Error => .Case (.Var x) arms
    | _ =>
      .Case (ltIntExpr (intLitExpr (Int.ofNat (arms.length - 1))) (.Var x))
        [.Case (.Var x) arms, fb]
  else
    arm

def intSwitchCaseRoot (root : Expr) : Expr :=
  match root with
  | .Case scrut [falseArm, trueArm] =>
    match matchLowerZeroGuard scrut with
    | some (x, true) => .Case scrut [rewriteNonNegChain x falseArm, trueArm]
    | some (x, false) => .Case scrut [falseArm, rewriteNonNegChain x trueArm]
    | none => root
  | _ => root

def intSwitchCase (e : Expr) : Expr :=
  rewriteBottomUp intSwitchCaseRoot (exprSize e) e

end Moist.MIR.Advanced.IntSwitchCase
