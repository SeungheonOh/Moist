import Moist.MIR.Optimize.Advanced.Constants
import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced.BitwiseArrayValue

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt checkSmallData)

/-! # Pass M28: Bitwise, Array, Value Constant Folding & Algebraic Simplifications (`simplifyBitwiseArrayValue`)

Combines:
1. Bounded closed agreed constant folding via `Moist.CEK.evalBuiltinAgreed` for Batch 5–7
   builtins not covered by `Constants.lean`:
   `.IndexArray`, `.LengthOfArray`, `.ListToArray`, `.WriteBits`, `.ExpModInteger`,
   `.InsertCoin`, `.LookupCoin`, `.UnionValue`, `.ValueContains`, `.ValueData`,
   `.UnValueData`, `.ScaleValue`.
2. Symbolic ByteString / Unit / Slice algebraic identities under dominating facts `Γ`
   respecting Variant E bounds (`boundedByteString`, `knownUnit`, `isPure`).
-/

/-- Batch 5–7 builtins folded by this pass (disjoint from `Constants.lean`). -/
def extendedFoldableBuiltin : BuiltinFun → Bool
  | .IndexArray | .LengthOfArray | .ListToArray | .WriteBits | .ExpModInteger
  | .InsertCoin | .LookupCoin | .UnionValue | .ValueContains | .ValueData
  | .UnValueData | .ScaleValue => true
  | _ => false

mutual
  /-- Bounded size and depth check for constants across `.Integer`, `.ByteString`,
      `.String`, `.Bool`, `.Unit`, `.Data`, `.ConstList`, `.ConstArray`, `.Pair`,
      and `.Value`, ensuring agreement between Variants C/E and flat encoding. -/
  def smallConstAt : Nat → Const → Bool
    | 0, _ => false
    | _ + 1, .Integer number => number.natAbs < 2 ^ 256
    | _ + 1, .ByteString bytes => bytes.size <= 1024
    | _ + 1, .String string => string.utf8ByteSize <= 1024
    | _ + 1, .Bool _ => true
    | _ + 1, .Unit => true
    | _ + 1, .Data datum =>
      (checkSmallData 1024 datum).isSome &&
      (Moist.Plutus.Encode.encode_program
        (.Program (.Version 1 1 0) (.Constant (.Data datum, .AtomicType .TypeData)))).toByteList.length <= 1024
    | depth + 1, .ConstList elemTy items =>
      items.length <= 256 && smallConstList depth elemTy items
    | depth + 1, .ConstArray elemTy items =>
      items.length <= 256 && smallConstList depth elemTy items
    | depth + 1, .Pair (first, second) =>
      smallConstAt depth first && smallConstAt depth second
    | _ + 1, .Value entries =>
      (Moist.Plutus.Value.build? entries).isSome &&
      entries.length <= 256 &&
      Moist.Plutus.Value.totalSize entries <= 256
    | _, _ => false

  def smallConstList : Nat → BuiltinType → List Const → Bool
    | _, _, [] => true
    | depth, elemTy, item :: rest =>
      constType item == elemTy && smallConstAt depth item && smallConstList depth elemTy rest
end

def smallConst (constant : Const) : Bool :=
  smallConstAt 32 constant

/-- Evaluate closed constant expressions over `extendedFoldableBuiltin` using
    `Moist.CEK.evalBuiltinAgreed` (agreed across Variants C and E). -/
def constantValue : Expr → Option Moist.CEK.CekValue
  | .Lit (constant, annotation) =>
    if smallConst constant && annotation == constType constant then some (.VCon constant) else none
  | .Builtin builtin =>
    if extendedFoldableBuiltin builtin then
      some (.VBuiltin builtin [] (Moist.CEK.expectedArgs builtin))
    else none
  | .Force expression => do
    let .VBuiltin builtin arguments remaining ← constantValue expression | none
    if remaining.head != .argQ then none
    else return .VBuiltin builtin arguments (← remaining.tail)
  | .App function argument => do
    let .VBuiltin builtin arguments remaining ← constantValue function | none
    let value ← constantValue argument
    if remaining.head != .argV then none
    else match remaining.tail with
      | some rest => some (.VBuiltin builtin (value :: arguments) rest)
      | none => do
        let constant ← Moist.CEK.evalBuiltinAgreed builtin (value :: arguments)
        if smallConst constant then some (.VCon constant) else none
  | _ => none

def foldConstant (expression : Expr) : Expr :=
  if expression.isAtom then expression else
  match constantValue expression with
  | some (.VCon constant) =>
    if smallConst constant then .Lit (constant, constType constant) else expression
  | _ => expression

/-- Strings whose UTF-8 byte length is at most `65536` (`maxBoundByteString`). -/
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
    semantics variant (and `< 2^63` in Variant C). `UnBData` is excluded because
    it can produce ByteStrings exceeding `65536` bytes under Variant E. -/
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
       | .Builtin .ComplementByteString => boundedByteString fuel environment argument
       | _ => false) ||
      ((builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        (builtin == .ReplicateByte || builtin == .SliceByteString))
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedByteString fuel environment)
    | _ => false

/-- Values known to evaluate (when halting) to `Unit`. -/
def knownUnit : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Unit, _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownUnit fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownUnit fuel environment)
    | _ => false

def isEmptyByteStringLiteral : Expr → Bool
  | .Lit (.ByteString bs, .AtomicType .TypeByteString) => bs.isEmpty
  | _ => false

/-- Symbolic ByteString / Unit / Slice algebraic rewrites under dominating `Γ`. -/
def algebraRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .AppendByteString) first) second =>
    if isEmptyByteStringLiteral second && boundedByteString 64 environment first then first
    else if isEmptyByteStringLiteral first && boundedByteString 64 environment second then second
    else expression
  | .App (.Builtin .ComplementByteString) (.App (.Builtin .ComplementByteString) inner) =>
    if boundedByteString 64 environment inner then inner else expression
  | .App (.Builtin .LengthOfByteString) (.App (.Builtin .ComplementByteString) inner) =>
    if boundedByteString 64 environment inner then
      .App (.Builtin .LengthOfByteString) inner
    else expression
  | .App (.App (.Force (.Builtin .ChooseUnit)) u) body =>
    if isPure u && knownUnit 64 environment u then body else expression
  | .App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer 0, .AtomicType .TypeInteger)))
      (.App (.Builtin .LengthOfByteString) (.Var x))) (.Var y) =>
    if x == y && boundedByteString 64 environment (.Var x) then .Var x else expression
  | _ => expression

/-- Combined local rewrite: extended constant folding followed by algebraic simplification. -/
def bitwiseArrayValueRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  algebraRewrite environment (foldConstant expression)

mutual
  /-- Bottom-up walk tracking dominating `let` bindings in `environment`. -/
  def bitwiseArrayValueWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := bitwiseArrayValueBindings environment bindings
      let body' := bitwiseArrayValueWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (bitwiseArrayValueWalk environment body)
    | .Fix binder body => .Fix binder (bitwiseArrayValueWalk environment body)
    | .App function argument =>
      bitwiseArrayValueRewrite environment
        (.App (bitwiseArrayValueWalk environment function)
          (bitwiseArrayValueWalk environment argument))
    | .Force body => .Force (bitwiseArrayValueWalk environment body)
    | .Delay body => .Delay (bitwiseArrayValueWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => bitwiseArrayValueWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (bitwiseArrayValueWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => bitwiseArrayValueWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`. -/
  def bitwiseArrayValueBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := bitwiseArrayValueWalk available rhs
      let processed := bitwiseArrayValueBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.BitwiseArrayValue

namespace Moist.MIR.Advanced

/-- Pass M28: Extended Batch 5–7 constant folding and ByteString / Unit / Slice
    algebraic simplifications. Establishes unique lexical binders and verifies
    well-scopedness before rewriting. -/
def simplifyBitwiseArrayValue (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    BitwiseArrayValue.bitwiseArrayValueWalk [] unique
  else unique

end Moist.MIR.Advanced
