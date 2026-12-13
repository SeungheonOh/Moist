import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-- Integers known to lie within `(-2^64, 2^64)` after successful evaluation:
    bounded integer literals, `IndexByteString` results (`0 ≤ r < 256`), and
    let-bound variables whose right-hand sides satisfy the same property. -/
def boundedIntAlg : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => decide (value.natAbs < 2 ^ 64)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedIntAlg fuel environment entry.2)
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && builtin == .IndexByteString
    | _ => false

/-- Extract an integer literal strictly below `2^64` in magnitude with exact `TypeInteger` annotation. -/
def asBoundedIntLit : Expr → Option Int
  | .Lit (.Integer value, .AtomicType .TypeInteger) =>
    if value.natAbs < 2 ^ 64 then some value else none
  | _ => none

/-- Construct an integer literal if its magnitude is strictly below `2^64`. -/
def boundedIntConst (value : Int) : Option Expr :=
  if value.natAbs < 2 ^ 64 then some (.Lit (.Integer value, .AtomicType .TypeInteger)) else none

/-- Whether an expression is an atomic variable or well-typed integer literal (pure, total, trace-free). -/
def isVarOrIntLit : Expr → Bool
  | .Var _ => true
  | .Lit (.Integer _, .AtomicType .TypeInteger) => true
  | _ => false

/-- Whether a builtin is an integer comparison (`=`, `<`, `<=`). -/
def isIntComparison : BuiltinFun → Bool
  | .EqualsInteger | .LessThanInteger | .LessThanEqualsInteger => true
  | _ => false

/-- Binary builtin application helper. -/
def intBinApp (builtin : BuiltinFun) (left right : Expr) : Expr :=
  .App (.App (.Builtin builtin) left) right

/-- Extract `x` and `c1` from `addInteger x c1` or `addInteger c1 x` where `c1` is a bounded integer literal. -/
def matchAddConst (environment : List (VarId × Expr)) : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .AddInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some c1 =>
      if boundedIntAlg 64 environment a1 then some (a1, c1) else none
    | none =>
      match asBoundedIntLit a1 with
      | some c1 =>
        if boundedIntAlg 64 environment a2 then some (a2, c1) else none
      | none => none
  | _ => none

/-- Extract `x` and `c1` from `multiplyInteger x c1` or `multiplyInteger c1 x` where `c1` is a bounded integer literal. -/
def matchMulConst (environment : List (VarId × Expr)) : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .MultiplyInteger) a1) a2 =>
    match asBoundedIntLit a2 with
    | some c1 =>
      if boundedIntAlg 64 environment a1 then some (a1, c1) else none
    | none =>
      match asBoundedIntLit a1 with
      | some c1 =>
        if boundedIntAlg 64 environment a2 then some (a2, c1) else none
      | none => none
  | _ => none

/-- Extract `x` and `c1` from `subtractInteger x c1` where `c1` is a bounded integer literal. -/
def matchSubConst (environment : List (VarId × Expr)) : Expr → Option (Expr × Int)
  | .App (.App (.Builtin .SubtractInteger) x) l1 =>
    match asBoundedIntLit l1 with
    | some c1 =>
      if boundedIntAlg 64 environment x then some (x, c1) else none
    | none => none
  | _ => none

/-- Extract `y` from `subtractInteger 0 y`. -/
def matchZeroNeg : Expr → Option Expr
  | .App (.App (.Builtin .SubtractInteger) (.Lit (.Integer 0, .AtomicType .TypeInteger))) y => some y
  | _ => none

/-- Sound local integer algebraic and comparison-normalization rewrites under dominating facts. -/
def integerAlgebraRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin builtin) left) right =>
    match builtin with
    | .SubtractInteger =>
      match matchZeroNeg right with
      | some inner =>
        -- 1a: subtractInteger 0 (subtractInteger 0 x) ⟶ x
        if isIntegerLiteral left 0 then
          if boundedIntAlg 64 environment inner then inner else expression
        -- 1c: subtractInteger x (subtractInteger 0 y) ⟶ addInteger x y (x, y atomic)
        else if isVarOrIntLit left && isVarOrIntLit inner &&
            boundedIntAlg 64 environment left && boundedIntAlg 64 environment inner then
          intBinApp .AddInteger left inner
        else expression
      | none =>
        match asBoundedIntLit right with
        | some c2 =>
          -- 2b: subtractInteger (addInteger x c1) c2 ⟶ addInteger x (c1 - c2)
          match matchAddConst environment left with
          | some (x, c1) =>
            match boundedIntConst (c1 - c2) with
            | some c' => intBinApp .AddInteger x c'
            | none => expression
          | none =>
            -- 2d: subtractInteger (subtractInteger x c1) c2 ⟶ subtractInteger x (c1 + c2)
            match matchSubConst environment left with
            | some (x, c1) =>
              match boundedIntConst (c1 + c2) with
              | some c' => intBinApp .SubtractInteger x c'
              | none => expression
            | none => expression
        | none => expression
    | .AddInteger =>
      -- 1b1: addInteger x (subtractInteger 0 y) ⟶ subtractInteger x y
      match matchZeroNeg right with
      | some y =>
        if boundedIntAlg 64 environment left && boundedIntAlg 64 environment y then
          intBinApp .SubtractInteger left y
        else expression
      | none =>
        -- 1b2: addInteger (subtractInteger 0 y) x ⟶ subtractInteger x y (x, y atomic)
        match matchZeroNeg left with
        | some y =>
          if isVarOrIntLit right && isVarOrIntLit y &&
              boundedIntAlg 64 environment right && boundedIntAlg 64 environment y then
            intBinApp .SubtractInteger right y
          else expression
        | none =>
          -- 2a & 2c: constant reassociation
          match asBoundedIntLit right with
          | some c2 =>
            match matchAddConst environment left with
            | some (x, c1) =>
              match boundedIntConst (c1 + c2) with
              | some c' => intBinApp .AddInteger x c'
              | none => expression
            | none =>
              match matchSubConst environment left with
              | some (x, c1) =>
                match boundedIntConst (c2 - c1) with
                | some c' => intBinApp .AddInteger x c'
                | none => expression
              | none => expression
          | none =>
            match asBoundedIntLit left with
            | some c2 =>
              match matchAddConst environment right with
              | some (x, c1) =>
                match boundedIntConst (c1 + c2) with
                | some c' => intBinApp .AddInteger x c'
                | none => expression
              | none =>
                match matchSubConst environment right with
                | some (x, c1) =>
                  match boundedIntConst (c2 - c1) with
                  | some c' => intBinApp .AddInteger x c'
                  | none => expression
                | none => expression
            | none => expression
    | .MultiplyInteger =>
      -- 2e: multiplyInteger (multiplyInteger x c1) c2 ⟶ multiplyInteger x (c1 * c2)
      match asBoundedIntLit right with
      | some c2 =>
        match matchMulConst environment left with
        | some (x, c1) =>
          match boundedIntConst (c1 * c2) with
          | some c' => intBinApp .MultiplyInteger x c'
          | none => expression
        | none => expression
      | none =>
        match asBoundedIntLit left with
        | some c2 =>
          match matchMulConst environment right with
          | some (x, c1) =>
            match boundedIntConst (c1 * c2) with
            | some c' => intBinApp .MultiplyInteger x c'
            | none => expression
          | none => expression
        | none => expression
    | .EqualsInteger | .LessThanInteger | .LessThanEqualsInteger =>
      -- 3a, 3b, 3c: comparison normalization
      match asBoundedIntLit right with
      | some c2 =>
        match matchAddConst environment left with
        | some (x, c1) =>
          match boundedIntConst (c2 - c1) with
          | some c' => intBinApp builtin x c'
          | none => expression
        | none =>
          match matchSubConst environment left with
          | some (x, c1) =>
            match boundedIntConst (c2 + c1) with
            | some c' => intBinApp builtin x c'
            | none => expression
          | none =>
            if c2 == 0 then
              match left with
              | .App (.App (.Builtin .SubtractInteger) x) y =>
                if boundedIntAlg 64 environment x && boundedIntAlg 64 environment y then
                  intBinApp builtin x y
                else expression
              | _ => expression
            else expression
      | none =>
        match asBoundedIntLit left with
        | some c2 =>
          match matchAddConst environment right with
          | some (x, c1) =>
            match boundedIntConst (c2 - c1) with
            | some c' => intBinApp builtin c' x
            | none => expression
          | none =>
            match matchSubConst environment right with
            | some (x, c1) =>
              match boundedIntConst (c2 + c1) with
              | some c' => intBinApp builtin c' x
              | none => expression
            | none =>
              if c2 == 0 then
                match right with
                | .App (.App (.Builtin .SubtractInteger) x) y =>
                  if isVarOrIntLit x && isVarOrIntLit y &&
                      boundedIntAlg 64 environment x && boundedIntAlg 64 environment y then
                    intBinApp builtin y x
                  else expression
                | _ => expression
              else expression
        | none => expression
    | _ => expression
  | _ => expression

mutual
  /-- Bottom-up integer algebraic simplification carrying dominating binding facts. -/
  def integerAlgebraWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := integerAlgebraBindings environment bindings
      let body' := integerAlgebraWalk processed.2 body
      .Let processed.1 body'
    | .Lam binder body => .Lam binder (integerAlgebraWalk environment body)
    | .Fix binder body => .Fix binder (integerAlgebraWalk environment body)
    | .App function argument =>
      integerAlgebraRewrite environment
        (.App (integerAlgebraWalk environment function) (integerAlgebraWalk environment argument))
    | .Force body => .Force (integerAlgebraWalk environment body)
    | .Delay body => .Delay (integerAlgebraWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => integerAlgebraWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (integerAlgebraWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => integerAlgebraWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def integerAlgebraBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := integerAlgebraWalk available rhs
      let processed := integerAlgebraBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

/-- Extended integer algebra and comparison normalization pass (Pass 6).
    Establishes unique binders and verifies well-scopedness before rewriting. -/
def integerAlgebra (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then integerAlgebraWalk [] unique else unique

end Moist.MIR.Advanced
