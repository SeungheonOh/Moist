import Moist.MIR.Optimize.Advanced.TextAlgebra

namespace Moist.MIR.Advanced.StringByteCoalesce

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess knownString boundedString
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)

/-! # Pass W2-M8: String & ByteString Coalescing (`simplifyStringByteCoalesce`)

Coalesces adjacent `AppendByteString`, `AppendString`, `ConsByteString`, and
`EncodeUtf8` operations under dominating facts `Γ`, preserving evaluation order,
errors, divergence, traces, and Variant E bounds (`cByteStringOk`, `word8Ok`):

1. `AppendByteString (.Lit (.ByteString b1, _)) (AppendByteString (.Lit (.ByteString b2, _)) x)`
   when `b1.size ≤ 65536 && b2.size ≤ 65536 && b1.size + b2.size ≤ 1024 && boundedByteString 64 Γ x`
   AND either (`b2.size == 0`) or (`maxByteStringSize 64 Γ x = some mx && b1.size + b2.size + mx ≤ 65536`)
   ⟶ `AppendByteString (.Lit (.ByteString (b1 ++ b2), .AtomicType .TypeByteString)) x`.
2. `AppendByteString (AppendByteString x (.Lit (.ByteString b1, _))) (.Lit (.ByteString b2, _))`
   when `b1.size ≤ 65536 && b2.size ≤ 65536 && b1.size + b2.size ≤ 1024 && boundedByteString 64 Γ x`
   AND either (`b1.size == 0`) or (`maxByteStringSize 64 Γ x = some mx && mx + b1.size + b2.size ≤ 65536`)
   ⟶ `AppendByteString x (.Lit (.ByteString (b1 ++ b2), .AtomicType .TypeByteString))`.
3. `AppendString (.Lit (.String s1, _)) (AppendString (.Lit (.String s2, _)) x)`
   when `s1.utf8ByteSize + s2.utf8ByteSize ≤ 1024 && knownString 64 Γ x`
   ⟶ `AppendString (.Lit (.String (s1 ++ s2), .AtomicType .TypeString)) x`.
4. `AppendString (AppendString x (.Lit (.String s1, _))) (.Lit (.String s2, _))`
   when `s1.utf8ByteSize + s2.utf8ByteSize ≤ 1024 && knownString 64 Γ x`
   ⟶ `AppendString x (.Lit (.String (s1 ++ s2), .AtomicType .TypeString))`.
5. `ConsByteString (.Lit (.Integer w, _)) (AppendByteString (.Lit (.ByteString b, _)) x)`
   when `word8Ok w && b.size ≤ 65536 && b.size + 1 ≤ 1024 && boundedByteString 64 Γ x`
   AND either (`b.size == 0`) or (`maxByteStringSize 64 Γ x = some mx && 1 + b.size + mx ≤ 65536`)
   ⟶ `AppendByteString (.Lit (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ b), .AtomicType .TypeByteString)) x`.
6. `AppendByteString (EncodeUtf8 s1) (EncodeUtf8 s2)`
   when `boundedString 64 Γ s1 && boundedString 64 Γ s2`
   ⟶ `EncodeUtf8 (AppendString s1 s2)`.
-/

def asInt64Lit : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if Moist.CEK.int64Ok value then some value else none
  | _ => none

def asReplicateCountLit : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if 0 ≤ value && value ≤ 8192 then some value else none
  | _ => none

/-- Compute the maximum size over a non-empty list of `Case` alternatives. -/
def maxSizeAlts (fn : Expr → Option Nat) : List Expr → Option Nat
  | [] => none
  | [alt] => fn alt
  | alt :: rest =>
    match fn alt, maxSizeAlts fn rest with
    | some m1, some m2 => some (max m1 m2)
    | _, _ => none

/-- Conservative upper bound on the byte length (`≤ 65536`) of a ByteString expression
    under dominating facts `Γ`. Hash builtins are excluded because `Moist.CEK.Opaque.hash`
    is uninterpreted in the kernel. -/
def maxByteStringSize : Nat → List (VarId × Expr) → Expr → Option Nat
  | 0, _, _ => none
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ByteString bs, _) =>
      if bs.size ≤ Moist.CEK.maxBoundByteString then some bs.size else none
    | .Var binder =>
      match environment.find? (fun entry => entry.1 == binder) with
      | some entry => maxByteStringSize fuel environment entry.2
      | none => none
    | .Case _ alternatives =>
      maxSizeAlts (maxByteStringSize fuel environment) alternatives
    | .App function argument =>
      match resolveHead fuel environment function with
      | .App (.Builtin .ReplicateByte) countLit =>
        match asReplicateCountLit countLit with
        | some n => some n.toNat
        | none => none
      | .App (.App (.Builtin .SliceByteString) _) lenLit =>
        match asInt64Lit lenLit with
        | some len =>
          if len ≤ Int.ofNat Moist.CEK.maxBoundByteString then some len.toNat else none
        | none => none
      | .App (.Builtin .ConsByteString) _ =>
        match maxByteStringSize fuel environment argument with
        | some k =>
          if k + 1 ≤ Moist.CEK.maxBoundByteString then some (k + 1) else none
        | none => none
      | .App (.Builtin .AppendByteString) left =>
        match maxByteStringSize fuel environment left, maxByteStringSize fuel environment argument with
        | some k1, some k2 =>
          if k1 + k2 ≤ Moist.CEK.maxBoundByteString then some (k1 + k2) else none
        | _, _ => none
      | _ => none
    | _ => none

/-- ByteStrings proven to satisfy `size ≤ 65536` (`cByteStringOk sv bs = true` in both
    Variant C and Variant E). `UnBData` is excluded because it can exceed `65536` bytes. -/
def boundedByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    (maxByteStringSize (fuel + 1) environment expression).isSome ||
    match expression with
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

/-- Check whether coalescing a `ByteString` expression `x` with static prefix/suffix
    literals of sizes `emptyOk` (whether the intermediate-exposed literal has size `0`)
    and total literal byte length `totalLitSize` satisfies Variant E bounds. -/
def canCoalesceByteString (environment : List (VarId × Expr))
    (emptyOk : Bool) (totalLitSize : Nat) (x : Expr) : Bool :=
  boundedByteString 64 environment x &&
  (emptyOk ||
    match maxByteStringSize 64 environment x with
    | some mx => totalLitSize + mx ≤ Moist.CEK.maxBoundByteString
    | none => false)

/-- Rule 1: `AppendByteString b1 (AppendByteString b2 x) ⟶ AppendByteString (b1 ++ b2) x`. -/
def coalesceAppendByteLeft (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b1, _)))
      (.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b2, _))) x) =>
    if b1.size ≤ Moist.CEK.maxBoundByteString &&
        b2.size ≤ Moist.CEK.maxBoundByteString &&
        b1.size + b2.size ≤ 1024 &&
        canCoalesceByteString environment (b2.size == 0) (b1.size + b2.size) x then
      some (.App (.App (.Builtin .AppendByteString)
        (.Lit (.ByteString (b1 ++ b2), .AtomicType .TypeByteString))) x)
    else none
  | _ => none

/-- Rule 2: `AppendByteString (AppendByteString x b1) b2 ⟶ AppendByteString x (b1 ++ b2)`. -/
def coalesceAppendByteRight (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .AppendByteString)
      (.App (.App (.Builtin .AppendByteString) x) (.Lit (.ByteString b1, _))))
      (.Lit (.ByteString b2, _)) =>
    if b1.size ≤ Moist.CEK.maxBoundByteString &&
        b2.size ≤ Moist.CEK.maxBoundByteString &&
        b1.size + b2.size ≤ 1024 &&
        canCoalesceByteString environment (b1.size == 0) (b1.size + b2.size) x then
      some (.App (.App (.Builtin .AppendByteString) x)
        (.Lit (.ByteString (b1 ++ b2), .AtomicType .TypeByteString)))
    else none
  | _ => none

/-- Rule 3: `AppendString s1 (AppendString s2 x) ⟶ AppendString (s1 ++ s2) x`. -/
def coalesceAppendStringLeft (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .AppendString) (.Lit (.String s1, _)))
      (.App (.App (.Builtin .AppendString) (.Lit (.String s2, _))) x) =>
    if s1.utf8ByteSize + s2.utf8ByteSize ≤ 1024 && knownString 64 environment x then
      some (.App (.App (.Builtin .AppendString)
        (.Lit (.String (s1 ++ s2), .AtomicType .TypeString))) x)
    else none
  | _ => none

/-- Rule 4: `AppendString (AppendString x s1) s2 ⟶ AppendString x (s1 ++ s2)`. -/
def coalesceAppendStringRight (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .AppendString)
      (.App (.App (.Builtin .AppendString) x) (.Lit (.String s1, _))))
      (.Lit (.String s2, _)) =>
    if s1.utf8ByteSize + s2.utf8ByteSize ≤ 1024 && knownString 64 environment x then
      some (.App (.App (.Builtin .AppendString) x)
        (.Lit (.String (s1 ++ s2), .AtomicType .TypeString)))
    else none
  | _ => none

/-- Rule 5: `ConsByteString w (AppendByteString b x) ⟶ AppendByteString ([w] ++ b) x`. -/
def coalesceConsAppendByte (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, _)))
      (.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString b, _))) x) =>
    if Moist.CEK.word8Ok w &&
        b.size ≤ Moist.CEK.maxBoundByteString &&
        b.size + 1 ≤ 1024 &&
        canCoalesceByteString environment (b.size == 0) (1 + b.size) x then
      some (.App (.App (.Builtin .AppendByteString)
        (.Lit (.ByteString (ByteArray.mk #[w.toNat.toUInt8] ++ b), .AtomicType .TypeByteString))) x)
    else none
  | _ => none

/-- Rule 6: `AppendByteString (EncodeUtf8 s1) (EncodeUtf8 s2) ⟶ EncodeUtf8 (AppendString s1 s2)`. -/
def coalesceEncodeUtf8 (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .AppendByteString) (.App enc1 s1)) (.App enc2 s2) =>
    match resolveHead 64 environment enc1, resolveHead 64 environment enc2 with
    | .Builtin .EncodeUtf8, .Builtin .EncodeUtf8 =>
      if boundedString 64 environment s1 && boundedString 64 environment s2 then
        some (.App (.Builtin .EncodeUtf8) (.App (.App (.Builtin .AppendString) s1) s2))
      else none
    | _, _ => none
  | _ => none

/-- Local rewrite rules (1-6) under dominating facts `Γ`. -/
def stringByteCoalesceStep (environment : List (VarId × Expr)) (expression : Expr) : Option Expr :=
  coalesceAppendByteLeft environment expression
  <|> coalesceAppendByteRight environment expression
  <|> coalesceAppendStringLeft environment expression
  <|> coalesceAppendStringRight environment expression
  <|> coalesceConsAppendByte environment expression
  <|> coalesceEncodeUtf8 environment expression

def stringByteCoalesceRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (stringByteCoalesceStep environment expression).getD expression

mutual
  /-- Bottom-up String & ByteString coalescing walk tracking dominating `let` bindings. -/
  def stringByteCoalesceWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := stringByteCoalesceBindings environment bindings
      let body' := stringByteCoalesceWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (stringByteCoalesceWalk environment body)
    | .Fix binder body => .Fix binder (stringByteCoalesceWalk environment body)
    | .App function argument =>
      stringByteCoalesceRewrite environment
        (.App (stringByteCoalesceWalk environment function)
          (stringByteCoalesceWalk environment argument))
    | .Force body => .Force (stringByteCoalesceWalk environment body)
    | .Delay body => .Delay (stringByteCoalesceWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => stringByteCoalesceWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (stringByteCoalesceWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => stringByteCoalesceWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`. -/
  def stringByteCoalesceBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := stringByteCoalesceWalk available rhs
      let processed := stringByteCoalesceBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.StringByteCoalesce

namespace Moist.MIR.Advanced

/-- Pass W2-M8: String & ByteString coalescing simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyStringByteCoalesce (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    StringByteCoalesce.stringByteCoalesceWalk [] unique
  else unique

end Moist.MIR.Advanced
