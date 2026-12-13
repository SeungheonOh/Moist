import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.ByteStringCmpAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedString)

/-! # Pass W2-M7: ByteString Comparison Algebraic Simplifications (`simplifyByteCmp`)

Bottom-up rewrites under dominating shape facts `Γ : List (VarId × Expr)` preserving
evaluation order, errors, divergence, traces, and Variant E bounds (`cByteStringOk`,
`word8Ok`):

1. `LessThanByteString bs #""`
   (`boundedByteString bs`, `totalWithFacts bs`, `semanticTraceFree bs`) ⟶ `False`.
2. `LessThanEqualsByteString #"" bs`
   (`boundedByteString bs`, `totalWithFacts bs`, `semanticTraceFree bs`) ⟶ `True`.
3. `LessThanEqualsByteString bs #""`
   (`boundedByteString bs`) ⟶ `EqualsByteString bs #""`.
4. `EqualsByteString (ConsByteString w a) #""` and `EqualsByteString #"" (ConsByteString w a)`
   (`knownWord8 w`, `totalWithFacts w`, `semanticTraceFree w`,
    `strictlyBoundedByteString a`, `totalWithFacts a`, `semanticTraceFree a`) ⟶ `False`.
5. `EqualsByteString (ConsByteString (.Lit (.Integer w1, _)) a) (ConsByteString (.Lit (.Integer w2, _)) b)`
   (`word8Ok w1`, `word8Ok w2`, `w1 != w2`,
    `strictlyBoundedByteString a`, `totalWithFacts a`, `semanticTraceFree a`,
    `strictlyBoundedByteString b`, `totalWithFacts b`, `semanticTraceFree b`) ⟶ `False`.
6. `EqualsByteString (ConsByteString (.Lit (.Integer w, _)) a) (.Lit (.ByteString bs, _))` (and symmetric)
   (`word8Ok w`, `bs.size ≤ 65536`, `bs.size > 0`, `w.toNat != (bs.get! 0).toNat`,
    `strictlyBoundedByteString a`, `totalWithFacts a`, `semanticTraceFree a`) ⟶ `False`.
7. `EqualsByteString (ReplicateByte (.Lit (.Integer n, _)) (.Lit (.Integer b, _))) #""` (and symmetric)
   (`0 < n && n ≤ 8192`, `word8Ok b`) ⟶ `False`.
8. `EqualsByteString (EncodeUtf8 s1) (EncodeUtf8 s2)`
   (`boundedString s1`, `boundedString s2`) ⟶ `EqualsString s1 s2`.
-/

def isEmptyByteStringLiteral : Expr → Bool
  | .Lit (.ByteString bs, .AtomicType .TypeByteString) => bs.isEmpty
  | _ => false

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

/-- ByteStrings proven to satisfy `size ≤ 65535` (so `ConsByteString _ e` stays `≤ 65536`). -/
def strictlyBoundedByteString (fuel : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Bool :=
  match maxByteStringSize fuel environment expression with
  | some n => decide (n ≤ 65535)
  | none => false

/-- ByteStrings proven to satisfy `size ≤ 65536` (`cByteStringOk sv bs = true` in both
    Variant C and Variant E). Hash builtins are excluded because `Opaque.hash` has no
    kernel size bound, and `UnBData` is excluded because it can exceed `65536` bytes. -/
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

/-- Values known to evaluate (when halting) to a `Word8` integer (`0 ≤ v < 256`). -/
def knownWord8 : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, _) => Moist.CEK.word8Ok value
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownWord8 fuel environment entry.2)
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && builtin == .IndexByteString
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownWord8 fuel environment)
    | _ => false

/-- Ordering comparisons against `#""` (Rules 1, 2, 3). -/
def lessThanStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .LessThanByteString) bs) emptyLit =>
    if isEmptyByteStringLiteral emptyLit && boundedByteString 64 environment bs &&
        totalWithFacts 64 environment bs && semanticTraceFree bs then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | .App (.App (.Builtin .LessThanEqualsByteString) first) second =>
    if isEmptyByteStringLiteral first && boundedByteString 64 environment second &&
        totalWithFacts 64 environment second && semanticTraceFree second then
      some (.Lit (.Bool true, .AtomicType .TypeBool))
    else if isEmptyByteStringLiteral second && boundedByteString 64 environment first then
      some (.App (.App (.Builtin .EqualsByteString) first) second)
    else none
  | _ => none

/-- Rule 4a: `EqualsByteString (ConsByteString w a) #""`. -/
def equalsConsEmptyLeftStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString)
      (.App (.App (.Builtin .ConsByteString) w) a)) emptyLit =>
    if isEmptyByteStringLiteral emptyLit &&
        knownWord8 64 environment w && totalWithFacts 64 environment w &&
        semanticTraceFree w && strictlyBoundedByteString 64 environment a &&
        totalWithFacts 64 environment a && semanticTraceFree a then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 4b: `EqualsByteString #"" (ConsByteString w a)`. -/
def equalsConsEmptyRightStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString) emptyLit)
      (.App (.App (.Builtin .ConsByteString) w) a) =>
    if isEmptyByteStringLiteral emptyLit &&
        knownWord8 64 environment w && totalWithFacts 64 environment w &&
        semanticTraceFree w && strictlyBoundedByteString 64 environment a &&
        totalWithFacts 64 environment a && semanticTraceFree a then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 5: `EqualsByteString (ConsByteString w1 a) (ConsByteString w2 b)` with `w1 != w2`. -/
def equalsConsConsStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString)
      (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w1, _))) a))
      (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w2, _))) b) =>
    if Moist.CEK.word8Ok w1 && Moist.CEK.word8Ok w2 && w1 != w2 &&
        strictlyBoundedByteString 64 environment a &&
        totalWithFacts 64 environment a && semanticTraceFree a &&
        strictlyBoundedByteString 64 environment b &&
        totalWithFacts 64 environment b && semanticTraceFree b then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 6a: `EqualsByteString (ConsByteString w a) (.Lit (.ByteString bs, _))`. -/
def equalsConsLitLeftStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString)
      (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, _))) a))
      (.Lit (.ByteString bs, _)) =>
    if Moist.CEK.word8Ok w && bs.size ≤ Moist.CEK.maxBoundByteString &&
        bs.size > 0 && w.toNat != (bs.get! 0).toNat &&
        strictlyBoundedByteString 64 environment a &&
        totalWithFacts 64 environment a && semanticTraceFree a then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 6b: `EqualsByteString (.Lit (.ByteString bs, _)) (ConsByteString w a)`. -/
def equalsConsLitRightStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString) (.Lit (.ByteString bs, _)))
      (.App (.App (.Builtin .ConsByteString) (.Lit (.Integer w, _))) a) =>
    if Moist.CEK.word8Ok w && bs.size ≤ Moist.CEK.maxBoundByteString &&
        bs.size > 0 && w.toNat != (bs.get! 0).toNat &&
        strictlyBoundedByteString 64 environment a &&
        totalWithFacts 64 environment a && semanticTraceFree a then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 7a: `EqualsByteString (ReplicateByte n b) #""` (`0 < n ≤ 8192`). -/
def equalsReplicateEmptyLeftStep : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString)
      (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, _))) (.Lit (.Integer b, _))))
      emptyLit =>
    if isEmptyByteStringLiteral emptyLit &&
        0 < n && n ≤ 8192 && Moist.CEK.word8Ok b then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 7b: `EqualsByteString #"" (ReplicateByte n b)` (`0 < n ≤ 8192`). -/
def equalsReplicateEmptyRightStep : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString) emptyLit)
      (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, _))) (.Lit (.Integer b, _))) =>
    if isEmptyByteStringLiteral emptyLit &&
        0 < n && n ≤ 8192 && Moist.CEK.word8Ok b then
      some (.Lit (.Bool false, .AtomicType .TypeBool))
    else none
  | _ => none

/-- Rule 8: `EqualsByteString (EncodeUtf8 s1) (EncodeUtf8 s2)` ⟶ `EqualsString s1 s2`. -/
def equalsEncodeUtf8Step (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .EqualsByteString)
      (.App (.Builtin .EncodeUtf8) s1))
      (.App (.Builtin .EncodeUtf8) s2) =>
    if boundedString 64 environment s1 && boundedString 64 environment s2 then
      some (.App (.App (.Builtin .EqualsString) s1) s2)
    else none
  | _ => none

/-- Equality rewrites on ByteString constructors and `EncodeUtf8` (Rules 4–8). -/
def equalsByteStep (environment : List (VarId × Expr)) (expression : Expr) : Option Expr :=
  equalsConsEmptyLeftStep environment expression
  <|> equalsConsEmptyRightStep environment expression
  <|> equalsConsConsStep environment expression
  <|> equalsConsLitLeftStep environment expression
  <|> equalsConsLitRightStep environment expression
  <|> equalsReplicateEmptyLeftStep expression
  <|> equalsReplicateEmptyRightStep expression
  <|> equalsEncodeUtf8Step environment expression

def lessThanRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (lessThanStep environment expression).getD expression

def equalsByteRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  (equalsByteStep environment expression).getD expression

/-- Combined local ByteString comparison rewrite: Rule 3 (`LessThanEqualsByteString bs #""`
    ⟶ `EqualsByteString bs #""`) runs before equality rewrites so that `ConsByteString` and
    `ReplicateByte` operands simplify to `False` in a single idempotent pass. -/
def byteCmpRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  equalsByteRewrite environment (lessThanRewrite environment expression)

mutual
  /-- Bottom-up ByteString comparison simplification tracking dominating `let` bindings. -/
  def byteCmpWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := byteCmpBindings environment bindings
      let body' := byteCmpWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (byteCmpWalk environment body)
    | .Fix binder body => .Fix binder (byteCmpWalk environment body)
    | .App function argument =>
      byteCmpRewrite environment
        (.App (byteCmpWalk environment function)
          (byteCmpWalk environment argument))
    | .Force body => .Force (byteCmpWalk environment body)
    | .Delay body => .Delay (byteCmpWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => byteCmpWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (byteCmpWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => byteCmpWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`. -/
  def byteCmpBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := byteCmpWalk available rhs
      let processed := byteCmpBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ByteStringCmpAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M7: ByteString comparison algebraic simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyByteCmp (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    ByteStringCmpAlgebra.byteCmpWalk [] unique
  else unique

end Moist.MIR.Advanced
