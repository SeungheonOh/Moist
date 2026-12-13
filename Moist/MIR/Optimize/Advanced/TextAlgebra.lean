import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Pass 7: ByteString & String Algebraic Simplifications (`textAlgebra`)

Eliminates empty `AppendString` / `AppendByteString` identities and
reflexive `EqualsString`, `EqualsByteString`, `LessThanByteString`,
`LessThanEqualsByteString` comparisons on variables with proven shapes.

Under Variant E, ByteString operations check `cByteStringOk` (`size ≤ 65536`),
so ByteString rewrites require `boundedByteString` (size proven `≤ 65536`),
never merely `knownByteString` (`UnBData` can exceed 65536 bytes).
-/

def stringBuiltin : BuiltinFun → Bool
  | .AppendString | .DecodeUtf8 => true
  | _ => false

def knownString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.String _, _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownString fuel environment entry.2)
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && stringBuiltin builtin
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownString fuel environment)
    | _ => false

def byteStringBuiltin : BuiltinFun → Bool
  | .AppendByteString | .SliceByteString | .ConsByteString
  | .EncodeUtf8 | .UnBData | .SerializeData | .IntegerToByteString
  | .AndByteString | .OrByteString | .XorByteString | .ComplementByteString
  | .WriteBits | .ReplicateByte | .ShiftByteString | .RotateByteString
  | .Sha2_256 | .Sha3_256 | .Blake2b_224 | .Blake2b_256 | .Keccak_256 | .Ripemd_160
  | .Bls12_381_G1_compress | .Bls12_381_G2_compress => true
  | _ => false

def knownByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString _, _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownByteString fuel environment entry.2)
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && byteStringBuiltin builtin
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownByteString fuel environment)
    | _ => false

def boundedString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.String s, _) => decide (s.utf8ByteSize ≤ Moist.CEK.maxBoundByteString)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedString fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedString fuel environment)
    | _ => false

/-- ByteStrings proven to satisfy `size ≤ 65536` (`maxBoundByteString`) in every
    semantics variant. `UnBData` is intentionally excluded because it can
    produce ByteStrings exceeding 65536 bytes under Variant E. -/
def boundedByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) => decide (bs.size ≤ Moist.CEK.maxBoundByteString)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedByteString fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      (match head with
       | .Builtin .EncodeUtf8 => boundedString fuel environment argument
       | _ => false) ||
      ((builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        (builtin == .ReplicateByte || builtin == .SliceByteString))
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedByteString fuel environment)
    | _ => false

def isEmptyStringLiteral : Expr → Bool
  | .Lit (.String s, .AtomicType .TypeString) => s.isEmpty
  | _ => false

def isEmptyByteStringLiteral : Expr → Bool
  | .Lit (.ByteString bs, .AtomicType .TypeByteString) => bs.isEmpty
  | _ => false

def textIdentity (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.Builtin .DecodeUtf8) inner =>
    match inner with
    | .App encFn s =>
      match resolveHead 64 environment encFn with
      | .Builtin .EncodeUtf8 =>
        if boundedString 64 environment s then some s else none
      | _ => none
    | .Var bs =>
      match resolveHead 64 environment (.Var bs) with
      | .App (.Builtin .EncodeUtf8) (.Var original) =>
        if boundedString 64 environment (.Var original) then some (.Var original) else none
      | .App (.Builtin .EncodeUtf8) (.Lit (.String str, ty)) =>
        if boundedString 64 environment (.Lit (.String str, ty)) then
          some (.Lit (.String str, ty))
        else none
      | _ => none
    | _ => none
  | .App (.App (.Builtin builtin) first) second =>
    match builtin with
    | .AppendString =>
      if isEmptyStringLiteral first && knownString 64 environment second then some second
      else if isEmptyStringLiteral second && knownString 64 environment first then some first
      else none
    | .EqualsString =>
      match first, second with
      | .Var left, .Var right =>
        if left == right && knownString 64 environment (.Var left) then
          some (.Lit (.Bool true, .AtomicType .TypeBool))
        else none
      | _, _ => none
    | .AppendByteString =>
      if isEmptyByteStringLiteral first && boundedByteString 64 environment second then some second
      else if isEmptyByteStringLiteral second && boundedByteString 64 environment first then some first
      else none
    | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString =>
      match first, second with
      | .Var left, .Var right =>
        if left == right && boundedByteString 64 environment (.Var left) then
          some (.Lit (.Bool (builtin != .LessThanByteString), .AtomicType .TypeBool))
        else none
      | _, _ => none
    | _ => none
  | _ => none

def textRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (textIdentity environment expression).getD expression

mutual
  def textWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := textWalkBindings environment bindings
      let body' := textWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (textWalk environment body)
    | .Fix binder body => .Fix binder (textWalk environment body)
    | .App function argument =>
      textRewrite environment (.App (textWalk environment function) (textWalk environment argument))
    | .Force body => textRewrite environment (.Force (textWalk environment body))
    | .Delay body => textRewrite environment (.Delay (textWalk environment body))
    | .Constr tag fields =>
      textRewrite environment
        (.Constr tag (fields.attach.map fun ⟨field, _⟩ => textWalk environment field))
    | .Case scrutinee alternatives =>
      textRewrite environment
        (.Case (textWalk environment scrutinee)
          (alternatives.attach.map fun ⟨alternative, _⟩ => textWalk environment alternative))
    | .Var _ | .Lit _ | .Builtin _ | .Error => textRewrite environment expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  def textWalkBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := textWalk available rhs
      let processed := textWalkBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

def textAlgebra (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then textWalk [] unique else unique

end Moist.MIR.Advanced
