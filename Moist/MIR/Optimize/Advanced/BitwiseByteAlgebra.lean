import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.BitwiseByteAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos exprSize_lt_of_mem
  exprSizeBinds_mem_lt knownBoolean totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString boundedString
  boundedByteString retainEvalTraceFree asInt64Lit asWord8Lit asReplicateCountLit)

/-! # Pass W2-M5: Bitwise & ByteString Algebraic Simplifications (`simplifyBitwiseByte`)

Simplifies bitwise and ByteString algebraic identities under dominating shape facts `Γ`,
preserving evaluation order, errors, divergence, traces, and Variant E bounds:

1. `AndByteString pad (.Var x) (.Var y)` / `OrByteString pad (.Var x) (.Var y)`
   (`x == y`, `knownBoolean`, `totalWithFacts`, `semanticTraceFree` on `pad`, `boundedByteString` on `x`) ⟶ `.Var x`.
2. `AndByteString false #"" x` / `AndByteString false x #""` /
   `OrByteString false #"" x` / `OrByteString false x #""` /
   `XorByteString false #"" x` / `XorByteString false x #""`
   (`boundedByteString`, `totalWithFacts`, `semanticTraceFree` on `x`) ⟶ `#""`.
3. `OrByteString true #"" x` / `OrByteString true x #""` /
   `XorByteString true #"" x` / `XorByteString true x #""`
   (`boundedByteString` on `x`) ⟶ `x`.
4. `XorByteString false (ComplementByteString a) (ComplementByteString b)`
   (`boundedByteString` on `a` and `b`) ⟶ `XorByteString false a b`.
5. `ComplementByteString (ReplicateByte n b)` (`0 ≤ n ≤ 8192`, `word8Ok b`)
   ⟶ `ReplicateByte n (255 - b)`.
6. `LengthOfByteString (ShiftByteString bs n)` / `LengthOfByteString (RotateByteString bs n)`
   (`int64Ok n`, `knownByteString bs`) ⟶ `LengthOfByteString bs`.
7. `RotateByteString (RotateByteString bs n) m`
   (`int64Ok n`, `int64Ok m`, `int64Ok (n + m)`, `knownByteString bs`)
   ⟶ `if n + m == 0 then bs else RotateByteString bs (n + m)`.
8. `ShiftByteString (ShiftByteString bs n) m`
   (`int64Ok n`, `int64Ok m`, same sign, `int64Ok (n + m)`, `knownByteString bs`)
   ⟶ `ShiftByteString bs (n + m)`.
9. `CountSetBits (ReplicateByte n 0)` (`0 ≤ n ≤ 8192`) ⟶ `0`;
   `FindFirstSetBit (ReplicateByte n 0)` (`0 ≤ n ≤ 8192`) ⟶ `-1`.
10. `WriteBits bs [] val`
    (`smallSizeByteString bs`, `knownBoolean val`, `totalWithFacts val`, `semanticTraceFree val`) ⟶ `bs`.
11. `ByteStringToInteger (.Lit (.Bool e1, _)) (IntegerToByteString (.Lit (.Bool e2, _)) (.Lit (.Integer 0, _)) x)`
    (`e1 == e2`, `nonNegBoundedInt64 x`) ⟶ `x`.
-/

def isEmptyByteStringLiteral : Expr → Bool
  | .Lit (.ByteString bs, .AtomicType .TypeByteString) => bs.isEmpty
  | _ => false

def isEmptyIntListLiteral : Expr → Bool
  | .Lit (.ConstList (.AtomicType .TypeInteger) [],
      .TypeOperator (.TypeList (.AtomicType .TypeInteger))) => true
  | _ => false

def asBoolLit : Expr → Option Bool
  | .Lit (.Bool b, .AtomicType .TypeBool) => some b
  | _ => none

def asIntLitAny : Expr → Option Int
  | .Lit (.Integer value, _) => some value
  | _ => none

def asInt64LitAny : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if Moist.CEK.int64Ok value then some value else none
  | _ => none

def asWord8LitAny : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if Moist.CEK.word8Ok value then some value else none
  | _ => none

def asReplicateCountLitAny : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if 0 ≤ value && value ≤ 8192 then some value else none
  | _ => none

def asPosWidth4096Lit : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if 1 ≤ value && value ≤ 4096 then some value else none
  | _ => none

def asNonNegWord64Lit : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if Moist.CEK.word64Ok value then some value else none
  | _ => none

/-- ByteStrings proven to satisfy `size ≤ 65536` (`maxBoundByteString`) in **every**
    semantics variant (both `.C` and `.E`), unlike `ByteListAlgebra.boundedByteString`
    on `SliceByteString` with unbounded `UnBData` under `.C`. -/
def universalBoundedByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) => decide (bs.size ≤ Moist.CEK.maxBoundByteString)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => universalBoundedByteString fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (universalBoundedByteString fuel environment)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match head with
      | .Builtin .EncodeUtf8 => boundedString fuel environment argument
      | .Builtin .ComplementByteString => universalBoundedByteString fuel environment argument
      | .App (.Builtin .ReplicateByte) _ => true
      | .App (.App (.Builtin .SliceByteString) _) lenLit =>
        (match asInt64LitAny lenLit with
         | some len => decide (len ≤ Int.ofNat Moist.CEK.maxBoundByteString)
         | none => false) ||
        universalBoundedByteString fuel environment argument
      | _ => false
    | _ => false

/-- Variant-universal non-negative bounded 64-bit integers (`0 ≤ x < 2^64` in both `.C` and `.E`). -/
def nonNegBoundedInt64 : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, _) => Moist.CEK.word64Ok value
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => nonNegBoundedInt64 fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (nonNegBoundedInt64 fuel environment)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match head with
      | .Builtin .LengthOfByteString => universalBoundedByteString fuel environment argument
      | .Builtin .CountSetBits => universalBoundedByteString fuel environment argument
      | _ =>
        (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
          remaining.head == .argV && remaining.isFinal && builtin == .IndexByteString
    | _ => false

/-- ByteStrings proven to have size at most `maxSize` (≤ 4096) in every semantics variant,
    required for `WriteBits` under Variant E (`bs.size ≤ 4096`).
    Note: hash builtins (`Sha2_256`, etc.) are excluded because `Moist.CEK.Opaque.hash`
    is uninterpreted in the kernel. -/
def boundedSizeByteString (maxSize : Nat) : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) => decide (bs.size ≤ maxSize)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedSizeByteString maxSize fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedSizeByteString maxSize fuel environment)
    | .App function argument =>
      match resolveHead fuel environment function with
      | .App (.Builtin .ReplicateByte) countLit =>
        match asReplicateCountLitAny countLit with
        | some n => decide (n.toNat ≤ maxSize)
        | none => false
      | .App (.App (.Builtin .SliceByteString) _) lenLit =>
        match asInt64LitAny lenLit with
        | some len => decide (0 ≤ len && len ≤ Int.ofNat maxSize)
        | none => false
      | .App (.Builtin .ConsByteString) _ =>
        if maxSize == 0 then false
        else boundedSizeByteString (maxSize - 1) fuel environment argument
      | .App (.App (.Builtin .IntegerToByteString) _) widthLit =>
        match asIntLitAny widthLit with
        | some w =>
          if w == 0 then
            decide (8 ≤ maxSize) && nonNegBoundedInt64 fuel environment argument
          else
            decide (1 ≤ w && w ≤ 4096 && w.toNat ≤ maxSize)
        | none => false
      | _ => false
    | _ => false

/-- ByteStrings proven to satisfy `bs.size ≤ 4096` (Variant E `WriteBits` bound). -/
def smallSizeByteString (fuel : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Bool :=
  boundedSizeByteString 4096 fuel environment expression

/-- Local bitwise & ByteString algebraic rewrites under dominating facts `Γ`. -/
def bitwiseByteRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  -- Rule 1: AndByteString / OrByteString pad (.Var x) (.Var y) -> .Var x
  | .App (.App (.App (.Builtin .AndByteString) pad) (.Var x)) (.Var y) =>
    if x == y && knownBoolean 64 environment pad && totalWithFacts 64 environment pad &&
        semanticTraceFree pad && boundedByteString 64 environment (.Var x) then
      .Var x
    else expression
  | .App (.App (.App (.Builtin .OrByteString) pad) (.Var x)) (.Var y) =>
    if x == y && knownBoolean 64 environment pad && totalWithFacts 64 environment pad &&
        semanticTraceFree pad && boundedByteString 64 environment (.Var x) then
      .Var x
    else expression

  -- Rule 2 (general): AndByteString false #"" x / AndByteString false x #"" -> #""
  | .App (.App (.App (.Builtin .AndByteString) padLit) a) b =>
    match asBoolLit padLit with
    | some false =>
      if isEmptyByteStringLiteral a && boundedByteString 64 environment b &&
          totalWithFacts 64 environment b && semanticTraceFree b then
        .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
      else if isEmptyByteStringLiteral b && boundedByteString 64 environment a &&
          totalWithFacts 64 environment a && semanticTraceFree a then
        .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
      else expression
    | _ => expression

  -- Rule 2 & 3 (general): OrByteString false/true with #""
  | .App (.App (.App (.Builtin .OrByteString) padLit) a) b =>
    match asBoolLit padLit with
    | some false =>
      if isEmptyByteStringLiteral a && boundedByteString 64 environment b &&
          totalWithFacts 64 environment b && semanticTraceFree b then
        .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
      else if isEmptyByteStringLiteral b && boundedByteString 64 environment a &&
          totalWithFacts 64 environment a && semanticTraceFree a then
        .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
      else expression
    | some true =>
      if isEmptyByteStringLiteral a && boundedByteString 64 environment b then b
      else if isEmptyByteStringLiteral b && boundedByteString 64 environment a then a
      else expression
    | none => expression

  -- Rule 2, 3, 4: XorByteString false/true with #"" and XorByteString false (comp a) (comp b)
  | .App (.App (.App (.Builtin .XorByteString) padLit) a) b =>
    match asBoolLit padLit with
    | some false =>
      if isEmptyByteStringLiteral a && boundedByteString 64 environment b &&
          totalWithFacts 64 environment b && semanticTraceFree b then
        .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
      else if isEmptyByteStringLiteral b && boundedByteString 64 environment a &&
          totalWithFacts 64 environment a && semanticTraceFree a then
        .Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)
      else
        match a, b with
        | .App (.Builtin .ComplementByteString) a', .App (.Builtin .ComplementByteString) b' =>
          if boundedByteString 64 environment a' && boundedByteString 64 environment b' then
            .App (.App (.App (.Builtin .XorByteString)
              (.Lit (.Bool false, .AtomicType .TypeBool))) a') b'
          else expression
        | _, _ => expression
    | some true =>
      if isEmptyByteStringLiteral a && boundedByteString 64 environment b then b
      else if isEmptyByteStringLiteral b && boundedByteString 64 environment a then a
      else expression
    | none => expression

  -- Rule 5: ComplementByteString (ReplicateByte n b) -> ReplicateByte n (255 - b)
  | .App (.Builtin .ComplementByteString)
      (.App (.App (.Builtin .ReplicateByte) nLit) bLit) =>
    match asReplicateCountLitAny nLit, asWord8LitAny bLit with
    | some n, some b =>
      .App (.App (.Builtin .ReplicateByte)
        (.Lit (.Integer n, .AtomicType .TypeInteger)))
        (.Lit (.Integer (255 - b), .AtomicType .TypeInteger))
    | _, _ => expression

  -- Rule 6: LengthOfByteString (ShiftByteString/RotateByteString bs n) -> LengthOfByteString bs
  | .App (.Builtin .LengthOfByteString)
      (.App (.App (.Builtin .ShiftByteString) bs) nLit) =>
    if (asInt64LitAny nLit).isSome && knownByteString 64 environment bs then
      .App (.Builtin .LengthOfByteString) bs
    else expression
  | .App (.Builtin .LengthOfByteString)
      (.App (.App (.Builtin .RotateByteString) bs) nLit) =>
    if (asInt64LitAny nLit).isSome && knownByteString 64 environment bs then
      .App (.Builtin .LengthOfByteString) bs
    else expression

  -- Rule 7: RotateByteString (RotateByteString bs n) m -> bs or RotateByteString bs (n + m)
  | .App (.App (.Builtin .RotateByteString)
      (.App (.App (.Builtin .RotateByteString) bs) nLit)) mLit =>
    match asInt64LitAny nLit, asInt64LitAny mLit with
    | some n, some m =>
      if Moist.CEK.int64Ok (n + m) && knownByteString 64 environment bs then
        if n + m == 0 then bs
        else .App (.App (.Builtin .RotateByteString) bs)
          (.Lit (.Integer (n + m), .AtomicType .TypeInteger))
      else expression
    | _, _ => expression

  -- Rule 8: ShiftByteString (ShiftByteString bs n) m -> ShiftByteString bs (n + m) (same sign)
  | .App (.App (.Builtin .ShiftByteString)
      (.App (.App (.Builtin .ShiftByteString) bs) nLit)) mLit =>
    match asInt64LitAny nLit, asInt64LitAny mLit with
    | some n, some m =>
      if ((0 ≤ n && 0 ≤ m) || (n ≤ 0 && m ≤ 0)) &&
          Moist.CEK.int64Ok (n + m) && knownByteString 64 environment bs then
        .App (.App (.Builtin .ShiftByteString) bs)
          (.Lit (.Integer (n + m), .AtomicType .TypeInteger))
      else expression
    | _, _ => expression

  -- Rule 9: CountSetBits / FindFirstSetBit (ReplicateByte n 0) -> 0 / -1
  | .App (.Builtin .CountSetBits)
      (.App (.App (.Builtin .ReplicateByte) nLit) bLit) =>
    match asReplicateCountLitAny nLit, asIntLitAny bLit with
    | some _, some 0 => .Lit (.Integer 0, .AtomicType .TypeInteger)
    | _, _ => expression
  | .App (.Builtin .FindFirstSetBit)
      (.App (.App (.Builtin .ReplicateByte) nLit) bLit) =>
    match asReplicateCountLitAny nLit, asIntLitAny bLit with
    | some _, some 0 => .Lit (.Integer (-1), .AtomicType .TypeInteger)
    | _, _ => expression

  -- Rule 10: WriteBits bs [] val -> bs
  | .App (.App (.App (.Builtin .WriteBits) bs) idxs) val =>
    if isEmptyIntListLiteral idxs && smallSizeByteString 64 environment bs &&
        knownBoolean 64 environment val && totalWithFacts 64 environment val &&
        semanticTraceFree val then
      bs
    else expression

  -- Rule 11: ByteStringToInteger e1 (IntegerToByteString e2 0 x) -> x
  | .App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, _)))
      (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, _)))
        (.Lit (.Integer 0, _))) x) =>
    if e1 == e2 && nonNegBoundedInt64 64 environment x then x else expression

  | _ => expression

mutual
  /-- Bottom-up bitwise & ByteString algebraic simplification tracking dominating bindings. -/
  def bitwiseByteWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := bitwiseByteBindings environment bindings
      let body' := bitwiseByteWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (bitwiseByteWalk environment body)
    | .Fix binder body => .Fix binder (bitwiseByteWalk environment body)
    | .App function argument =>
      bitwiseByteRewrite environment
        (.App (bitwiseByteWalk environment function)
          (bitwiseByteWalk environment argument))
    | .Force body => .Force (bitwiseByteWalk environment body)
    | .Delay body => .Delay (bitwiseByteWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => bitwiseByteWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (bitwiseByteWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => bitwiseByteWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`. -/
  def bitwiseByteBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := bitwiseByteWalk available rhs
      let processed := bitwiseByteBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.BitwiseByteAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M5: Bitwise & ByteString algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyBitwiseByte (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    BitwiseByteAlgebra.bitwiseByteWalk [] unique
  else unique

end Moist.MIR.Advanced
