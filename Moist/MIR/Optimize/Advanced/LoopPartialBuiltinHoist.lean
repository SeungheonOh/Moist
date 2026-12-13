import Moist.MIR.Optimize.Advanced.Traversal
import Moist.Plutus.DecidableEq

namespace Moist.MIR.Advanced.LoopPartialBuiltinHoist

open Moist.MIR
open Moist.Plutus.Term
open Moist.MIR.Advanced (rewriteBottomUp)

/-! # Loop Arithmetic Canonicalization & Partial Builtin Hoisting

1. Inside `.Fix` bodies, `canonicalizeLoopArith` puts integer constants on the
   left side of binary arithmetic/comparison builtins (`AddInteger`,
   `MultiplyInteger`, `EqualsInteger`, and `SubtractInteger x c → AddInteger (-c) x`
   when `c.natAbs < 2^60`) and flips `Case (LessThanEqualsInteger x c) [f, t]`
   / `Case (LessThanInteger x c) [f, t]` to constant-first form with swapped arms.
2. `hoistFixPartialBuiltins` hoists closed value-first unary partial builtin
   applications `.App (.Builtin b) (.Lit l)` out of `.Fix` bodies into enclosing
   `.Let` bindings so each iteration invokes the pre-applied builtin closure.
-/

def maxArithCanonAbs : Nat := 2 ^ 60

/-- Root arithmetic/comparison canonicalization step for `App` nodes. -/
def canonAppRoot (fn arg : Expr) : Expr :=
  match fn, arg with
  | .App (.Builtin b) x, .Lit (.Integer c, ty) =>
    match b with
    | .SubtractInteger =>
      if c.natAbs < maxArithCanonAbs then
        .App (.App (.Builtin .AddInteger) (.Lit (.Integer (-c), ty))) x
      else .App fn arg
    | .EqualsInteger => .App (.App (.Builtin .EqualsInteger) (.Lit (.Integer c, ty))) x
    | .AddInteger => .App (.App (.Builtin .AddInteger) (.Lit (.Integer c, ty))) x
    | .MultiplyInteger => .App (.App (.Builtin .MultiplyInteger) (.Lit (.Integer c, ty))) x
    | _ => .App fn arg
  | _, _ => .App fn arg

/-- Root comparison-flipping canonicalization step for `Case` nodes. -/
def canonCaseRoot (scrut : Expr) (alts : List Expr) : Expr :=
  match scrut, alts with
  | .App (.App (.Builtin b) x) (.Lit (.Integer c, ty)), [falseArm, trueArm] =>
    match b with
    | .LessThanEqualsInteger =>
      .Case (.App (.App (.Builtin .LessThanInteger) (.Lit (.Integer c, ty))) x)
        [trueArm, falseArm]
    | .LessThanInteger =>
      .Case (.App (.App (.Builtin .LessThanEqualsInteger) (.Lit (.Integer c, ty))) x)
        [trueArm, falseArm]
    | _ => .Case scrut alts
  | _, _ => .Case scrut alts

/-- Root arithmetic/comparison canonicalization step for loop bodies. -/
def canonArithRoot : Expr → Expr
  | .App fn arg => canonAppRoot fn arg
  | .Case scrut alts => canonCaseRoot scrut alts
  | other => other

def canonicalizeLoopArithRoot : Expr → Expr
  | .Fix f body => .Fix f (rewriteBottomUp canonArithRoot (exprSize body) body)
  | other => other

def canonicalizeLoopArith (expression : Expr) : Expr :=
  rewriteBottomUp canonicalizeLoopArithRoot (exprSize expression) expression

/-- Builtins whose `expectedArgs` begins with `.more .argV _` (at least two
    value arguments, no leading force). Applying one literal value produces a
    pure total partial builtin closure in 5 CEK steps. -/
def isHoistablePartialBuiltin : BuiltinFun → Bool
  | .AddInteger | .SubtractInteger | .MultiplyInteger
  | .DivideInteger | .QuotientInteger | .RemainderInteger | .ModInteger
  | .EqualsInteger | .LessThanInteger | .LessThanEqualsInteger
  | .AppendByteString | .EqualsByteString
  | .LessThanByteString | .LessThanEqualsByteString
  | .ConsByteString | .IndexByteString | .SliceByteString
  | .AppendString | .EqualsString
  | .EqualsData | .MkPairData
  | .AndByteString | .OrByteString | .XorByteString
  | .ReadBit | .WriteBits | .ReplicateByte | .ShiftByteString | .RotateByteString
  | .IntegerToByteString | .ByteStringToInteger | .ExpModInteger
  | .VerifyEd25519Signature | .VerifyEcdsaSecp256k1Signature | .VerifySchnorrSecp256k1Signature
  | .LookupCoin | .InsertCoin | .ScaleValue | .UnionValue | .ValueContains => true
  | _ => false

mutual
  def collectPartialBuiltins (f : VarId) : Expr → List (BuiltinFun × Const × BuiltinType)
    | .App (.Builtin b) (.Lit l) =>
      if isHoistablePartialBuiltin b then [(b, l.1, l.2)] else []
    | .Var _ | .Lit _ | .Builtin _ | .Error => []
    | .Lam _ b | .Fix _ b | .Force b | .Delay b => collectPartialBuiltins f b
    | .App fn arg => collectPartialBuiltins f fn ++ collectPartialBuiltins f arg
    | .Constr _ es => collectPartialBuiltinsList f es
    | .Case scrut alts => collectPartialBuiltins f scrut ++ collectPartialBuiltinsRecAlts f alts
    | .Let binds body => collectPartialBuiltinsBinds f binds ++ collectPartialBuiltins f body
  termination_by e => sizeOf e

  def collectPartialBuiltinsList (f : VarId) : List Expr → List (BuiltinFun × Const × BuiltinType)
    | [] => []
    | e :: es => collectPartialBuiltins f e ++ collectPartialBuiltinsList f es
  termination_by es => sizeOf es

  def collectPartialBuiltinsRecAlts (f : VarId) : List Expr → List (BuiltinFun × Const × BuiltinType)
    | [] => []
    | e :: es =>
      (if (freeVars e).contains f then collectPartialBuiltins f e else []) ++
        collectPartialBuiltinsRecAlts f es
  termination_by es => sizeOf es

  def collectPartialBuiltinsBinds (f : VarId) :
      List (VarId × Expr × Bool) → List (BuiltinFun × Const × BuiltinType)
    | [] => []
    | (_, rhs, _) :: rest => collectPartialBuiltins f rhs ++ collectPartialBuiltinsBinds f rest
  termination_by bs => sizeOf bs
end

def dedupPartialBuiltins :
    List (BuiltinFun × Const × BuiltinType) → List (BuiltinFun × Const × BuiltinType)
  | [] => []
  | (b, c, ty) :: xs =>
    let rest := dedupPartialBuiltins xs
    if rest.any (fun (b', c', ty') => decide (b' = b ∧ c' = c ∧ ty' = ty)) then rest
    else (b, c, ty) :: rest

mutual
  def replacePartialBuiltin (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId) :
      Expr → Expr
    | .App (.Builtin b') (.Lit (c', ty')) =>
      if b' = b ∧ c' = c ∧ ty' = ty then .Var v
      else .App (.Builtin b') (.Lit (c', ty'))
    | .Var x => .Var x
    | .Lit l => .Lit l
    | .Builtin b' => .Builtin b'
    | .Error => .Error
    | .Lam x body => .Lam x (replacePartialBuiltin b c ty v body)
    | .Fix f body => .Fix f (replacePartialBuiltin b c ty v body)
    | .Force e => .Force (replacePartialBuiltin b c ty v e)
    | .Delay e => .Delay (replacePartialBuiltin b c ty v e)
    | .App fn arg =>
      .App (replacePartialBuiltin b c ty v fn) (replacePartialBuiltin b c ty v arg)
    | .Constr tag es => .Constr tag (replacePartialBuiltinList b c ty v es)
    | .Case scrut alts =>
      .Case (replacePartialBuiltin b c ty v scrut) (replacePartialBuiltinList b c ty v alts)
    | .Let binds body =>
      .Let (replacePartialBuiltinBinds b c ty v binds) (replacePartialBuiltin b c ty v body)
  termination_by e => sizeOf e

  def replacePartialBuiltinList (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId) :
      List Expr → List Expr
    | [] => []
    | e :: es => replacePartialBuiltin b c ty v e :: replacePartialBuiltinList b c ty v es
  termination_by es => sizeOf es

  def replacePartialBuiltinBinds (b : BuiltinFun) (c : Const) (ty : BuiltinType) (v : VarId) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool)
    | [] => []
    | (x, rhs, er) :: rest =>
      (x, replacePartialBuiltin b c ty v rhs, er) :: replacePartialBuiltinBinds b c ty v rest
  termination_by bs => sizeOf bs
end

def hoistPartialList : List (BuiltinFun × Const × BuiltinType) → Expr → Expr
  | [], cur => cur
  | (b, c, ty) :: rest, cur =>
    if isHoistablePartialBuiltin b then
      let v : VarId := ⟨maxUidExpr cur + 1, .gen, "pb"⟩
      hoistPartialList rest
        (.Let [(v, .App (.Builtin b) (.Lit (c, ty)), false)] (replacePartialBuiltin b c ty v cur))
    else
      hoistPartialList rest cur

def hoistFixPartialRoot : Expr → Expr
  | .Fix f body =>
    hoistPartialList (dedupPartialBuiltins (collectPartialBuiltins f body)).reverse (.Fix f body)
  | other => other

def hoistFixPartialBuiltins (expression : Expr) : Expr :=
  rewriteBottomUp hoistFixPartialRoot (exprSize expression) expression

/-- Top-level pass: arithmetic canonicalization inside `Fix` followed by hoisting
    closed unary partial builtin applications out of `Fix` bodies. -/
def hoistLoopPartialBuiltins (expression : Expr) : Expr :=
  hoistFixPartialBuiltins (canonicalizeLoopArith (uniqueOptimizationBinders expression))

end Moist.MIR.Advanced.LoopPartialBuiltinHoist
