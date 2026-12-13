import Moist.MIR.Optimize.Advanced.BitwiseByteAlgebra
import Moist.MIR.Optimize.Advanced.ByteStringSliceIndex

namespace Moist.MIR.Advanced.BitwiseMaskShiftAlgebra

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt knownBoolean totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)
open Moist.MIR.Advanced.BitwiseByteAlgebra (universalBoundedByteString nonNegBoundedInt64)
open Moist.MIR.Advanced.ByteStringSliceIndex (knownWord8)

/-! # Pass W2-M40: Bitwise Mask, Conversion & Slice-Replicate Algebra (`simplifyBitwiseMaskShift`)

Bottom-up rewrites under dominating shape facts `Γ : List (VarId × Expr)` clearing
shadowed binders on `.Lam`, `.Fix`, `.Let`, and `Case` lambda arms, preserving
evaluation order, errors, divergence, traces, and Variant E bounds (`cByteStringOk`,
`cIntegerOk`, `int64Ok`, `word8Ok`):

1. Nonzero-width `ByteStringToInteger (.Lit (.Bool e1, _)) (IntegerToByteString (.Lit (.Bool e2, _)) (.Lit (.Integer w, _)) x)`
   (`e1 == e2 && 8 ≤ w && w ≤ 8192 && nonNegBoundedInt64 64 Γ x`) ⟶ `x`.
2. `LengthOfByteString (IntegerToByteString endian (.Lit (.Integer w, _)) x)`
   (`8 ≤ w && w ≤ 8192 && knownBoolean 64 Γ endian && totalWithFacts 64 Γ endian && semanticTraceFree endian &&
     nonNegBoundedInt64 64 Γ x && totalWithFacts 64 Γ x && semanticTraceFree x`)
   ⟶ `.Lit (.Integer w, .AtomicType .TypeInteger)`.
3. Bitwise absorption (`AndByteString` / `OrByteString`, both `pad = false` and `pad = true`):
   When `pad == pad' && y == y' && knownBoolean 64 Γ pad && totalWithFacts 64 Γ pad && semanticTraceFree pad &&
     boundedByteString 64 Γ x && boundedByteString 64 Γ (.Var y)`:
   - `op pad (op pad' x (.Var y)) (.Var y')`
   - `op pad (op pad' (.Var y) x) (.Var y')`
   - `op pad (.Var y') (op pad' x (.Var y))`
   - `op pad (.Var y') (op pad' (.Var y) x)`
   ⟶ `op pad x (.Var y)`.
4. `SliceByteString (.Lit (.Integer s, _)) (.Lit (.Integer len, _)) (ReplicateByte (.Lit (.Integer n, _)) b)`
   (`0 ≤ n ≤ 8192 && int64Ok s && int64Ok len && knownWord8 64 Γ b`):
   `outLen := (min (startN + lenN) n.toNat) - startN` (where `startN := if s < 0 then 0 else min s.toNat n.toNat`,
   `lenN := if len < 0 then 0 else len.toNat`)
   ⟶ `retainEvalTraceFree base Γ b (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString))` if `outLen == 0`,
   else `.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer (Int.ofNat outLen), .AtomicType .TypeInteger))) b`.
-/

/-- Clear a single shadowed binder from the dominating fact environment `Γ`. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- ByteStrings proven to satisfy `cByteStringOk sv bs = true` (`size ≤ 65536` under
    Variant E) in every semantics variant. Hash builtins (`Opaque.hash`) and
    `UnBData` are excluded. -/
def boundedByteString : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    ByteStringSliceIndex.boundedByteString (fuel + 1) environment expression ||
    match expression with
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => boundedByteString fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (boundedByteString fuel environment)
    | .App function argument =>
      match resolveHead fuel environment function with
      | .Builtin .ComplementByteString => boundedByteString fuel environment argument
      | .App (.Builtin .ShiftByteString) bs
      | .App (.Builtin .RotateByteString) bs =>
        boundedByteString fuel environment bs
      | .App (.App (.Builtin .AndByteString) _) a1
      | .App (.App (.Builtin .OrByteString) _) a1
      | .App (.App (.Builtin .XorByteString) _) a1 =>
        boundedByteString fuel environment a1 && boundedByteString fuel environment argument
      | .App (.App (.Builtin .IntegerToByteString) _) _ => true
      | _ => false
    | _ => false

/-- Check whether a builtin is `AndByteString` or `OrByteString`. -/
def isAndOrBuiltin : BuiltinFun → Bool
  | .AndByteString | .OrByteString => true
  | _ => false

/-- Match `op' pad' x (.Var y)` when `op == op' && alphaEq pad pad' && y == y'`. -/
def matchInnerRight (op : BuiltinFun) (pad : Expr) (y' : VarId) : Expr → Option (Expr × VarId)
  | .App (.App (.App (.Builtin op') pad') x) (.Var y) =>
    if op == op' && alphaEq pad pad' && y == y' then some (x, y) else none
  | _ => none

/-- Match `op' pad' (.Var y) x` when `op == op' && alphaEq pad pad' && y == y'`. -/
def matchInnerLeft (op : BuiltinFun) (pad : Expr) (y' : VarId) : Expr → Option (Expr × VarId)
  | .App (.App (.App (.Builtin op') pad') (.Var y)) x =>
    if op == op' && alphaEq pad pad' && y == y' then some (x, y) else none
  | _ => none

theorem matchInnerRight_size {op : BuiltinFun} {pad : Expr} {y' y : VarId} {e x : Expr}
    (h : matchInnerRight op pad y' e = some (x, y)) : exprSize x + 5 < exprSize e := by
  unfold matchInnerRight at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; have := exprSize_pos ‹Expr›; omega
    · cases h
  · cases h

theorem matchInnerLeft_size {op : BuiltinFun} {pad : Expr} {y' y : VarId} {e x : Expr}
    (h : matchInnerLeft op pad y' e = some (x, y)) : exprSize x + 5 < exprSize e := by
  unfold matchInnerLeft at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; have := exprSize_pos ‹Expr›; omega
    · cases h
  · cases h

/-- Match any of the 4 bitwise absorption nesting/operand forms on `op pad a b`. -/
def extractAbsorbOperands (op : BuiltinFun) (pad a b : Expr) : Option (Expr × VarId) :=
  match b with
  | .Var y' => matchInnerRight op pad y' a <|> matchInnerLeft op pad y' a
  | _ =>
    match a with
    | .Var y' => matchInnerRight op pad y' b <|> matchInnerLeft op pad y' b
    | _ => none

theorem extractAbsorbOperands_size {op : BuiltinFun} {pad a b x : Expr} {y : VarId}
    (h : extractAbsorbOperands op pad a b = some (x, y)) :
    exprSize x + 7 < exprSize a + exprSize b + 1 := by
  unfold extractAbsorbOperands at h
  cases b with
  | Var y' =>
    dsimp only at h
    have hvy : exprSize (.Var y') = 1 := by simp [exprSize]
    cases h1 : matchInnerRight op pad y' a with
    | some p =>
      rw [h1] at h; cases h
      have hs := matchInnerRight_size h1
      omega
    | none =>
      rw [h1] at h
      have hs := matchInnerLeft_size (by simpa [Option.orElse] using h)
      omega
  | _ =>
    dsimp only at h
    cases a with
    | Var y' =>
      dsimp only at h
      have hvy : exprSize (.Var y') = 1 := by simp [exprSize]
      cases h1 : matchInnerRight op pad y' _ with
      | some p =>
        rw [h1] at h; cases h
        have hs := matchInnerRight_size h1
        omega
      | none =>
        rw [h1] at h
        have hs := matchInnerLeft_size (by simpa [Option.orElse] using h)
        omega
    | _ => cases h

/-- Rule 1: Nonzero-width `ByteStringToInteger (.Lit (.Bool e1, _)) (IntegerToByteString (.Lit (.Bool e2, _)) (.Lit (.Integer w, _)) x)` ⟶ `x`. -/
def btiItbNonZeroStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .ByteStringToInteger) (.Lit (.Bool e1, _)))
      (.App (.App (.App (.Builtin .IntegerToByteString) (.Lit (.Bool e2, _)))
        (.Lit (.Integer w, _))) x) =>
    if e1 == e2 && 8 ≤ w && w ≤ 8192 && nonNegBoundedInt64 64 environment x then
      some x
    else none
  | _ => none

/-- Rule 2: `LengthOfByteString (IntegerToByteString endian (.Lit (.Integer w, _)) x)` ⟶ `w`. -/
def lenItbStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.Builtin .LengthOfByteString)
      (.App (.App (.App (.Builtin .IntegerToByteString) endian) (.Lit (.Integer w, _))) x) =>
    if 8 ≤ w && w ≤ 8192 &&
        knownBoolean 64 environment endian && totalWithFacts 64 environment endian &&
        semanticTraceFree endian &&
        nonNegBoundedInt64 64 environment x && totalWithFacts 64 environment x &&
        semanticTraceFree x then
      some (.Lit (.Integer w, .AtomicType .TypeInteger))
    else none
  | _ => none

/-- Rule 3: `AndByteString`/`OrByteString` bitwise absorption across all 4 nesting/operand forms. -/
def bitwiseAbsorbStep (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.App (.Builtin op) pad) a) b =>
    if isAndOrBuiltin op &&
        knownBoolean 64 environment pad && totalWithFacts 64 environment pad &&
        semanticTraceFree pad then
      match extractAbsorbOperands op pad a b with
      | some (x, y) =>
        if boundedByteString 64 environment x && boundedByteString 64 environment (.Var y) then
          some (.App (.App (.App (.Builtin op) pad) x) (.Var y))
        else none
      | none => none
    else none
  | _ => none

/-- Rule 4: `SliceByteString s len (ReplicateByte n b)` ⟶ `#""` (with `retainEvalTraceFree`) or `ReplicateByte outLen b`. -/
def sliceReplicateStep (base : Nat) (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s, _))) (.Lit (.Integer len, _)))
      (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, _))) b) =>
    if 0 ≤ n && n ≤ 8192 && Moist.CEK.int64Ok s && Moist.CEK.int64Ok len &&
        knownWord8 64 environment b then
      let startN := if s < 0 then 0 else min s.toNat n.toNat
      let lenN := if len < 0 then 0 else len.toNat
      let outLen := (min (startN + lenN) n.toNat) - startN
      if outLen == 0 then
        some (retainEvalTraceFree base environment b
          (.Lit (.ByteString ByteArray.empty, .AtomicType .TypeByteString)))
      else
        some (.App (.App (.Builtin .ReplicateByte)
          (.Lit (.Integer (Int.ofNat outLen), .AtomicType .TypeInteger))) b)
    else none
  | _ => none

/-- Single size-decreasing rewrite step under dominating facts `Γ`. -/
def bitwiseMaskShiftRewriteStep (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Option Expr :=
  btiItbNonZeroStep environment expression
  <|> lenItbStep environment expression
  <|> bitwiseAbsorbStep environment expression
  <|> sliceReplicateStep base environment expression

theorem btiItbNonZeroStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : btiItbNonZeroStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold btiItbNonZeroStep at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; omega
    · cases h
  · cases h

theorem lenItbStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : lenItbStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold lenItbStep at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; have := exprSize_pos ‹Expr›; omega
    · cases h
  · cases h

theorem bitwiseAbsorbStep_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : bitwiseAbsorbStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold bitwiseAbsorbStep at h
  split at h
  · rename_i op pad a b
    split at h
    · cases he : extractAbsorbOperands op pad a b with
      | none => rw [he] at h; cases h
      | some p =>
        obtain ⟨x, y⟩ := p
        rw [he] at h
        dsimp only at h
        split at h
        · cases h
          have hs := extractAbsorbOperands_size he
          simp only [exprSize]
          omega
        · cases h
    · cases h
  · cases h

theorem sliceReplicateStep_decreases {base : Nat} {environment : List (VarId × Expr)}
    {expression next : Expr} (h : sliceReplicateStep base environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold sliceReplicateStep at h
  split at h
  · rename_i s _ len _ n _ b
    split at h
    · dsimp only at h
      let startN := if s < 0 then 0 else min s.toNat n.toNat
      let lenN := if len < 0 then 0 else len.toNat
      let outLen := (min (startN + lenN) n.toNat) - startN
      change (if outLen == 0 then _ else _) = some next at h
      by_cases hout : outLen == 0
      · rw [if_pos hout] at h; cases h
        unfold retainEvalTraceFree
        split
        · simp only [exprSize]; have := exprSize_pos b; omega
        · simp only [exprSize, exprSizeBinds]; omega
      · rw [if_neg hout] at h; cases h; simp only [exprSize]; omega
    · cases h
  · cases h

theorem bitwiseMaskShiftRewriteStep_decreases {base : Nat} {environment : List (VarId × Expr)}
    {expression next : Expr} (h : bitwiseMaskShiftRewriteStep base environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold bitwiseMaskShiftRewriteStep at h
  rcases h1 : btiItbNonZeroStep environment expression with _ | r1
  · rw [h1] at h
    rcases h2 : lenItbStep environment expression with _ | r2
    · rw [h2] at h
      rcases h3 : bitwiseAbsorbStep environment expression with _ | r3
      · rw [h3] at h
        exact sliceReplicateStep_decreases (by simpa [Option.orElse] using h)
      · rw [h3] at h; cases h; exact bitwiseAbsorbStep_decreases h3
    · rw [h2] at h; cases h; exact lenItbStep_decreases h2
  · rw [h1] at h; cases h; exact btiItbNonZeroStep_decreases h1

/-- Iteratively apply `bitwiseMaskShiftRewriteStep` at the root until fixpoint. -/
def bitwiseMaskShiftRewrite (base : Nat) (environment : List (VarId × Expr))
    (expression : Expr) : Expr :=
  if h : (bitwiseMaskShiftRewriteStep base environment expression).isSome then
    bitwiseMaskShiftRewrite base environment
      ((bitwiseMaskShiftRewriteStep base environment expression).get h)
  else expression
termination_by exprSize expression
decreasing_by
  exact bitwiseMaskShiftRewriteStep_decreases (Option.get_mem h)

mutual
  /-- Bottom-up bitwise mask/shift/conversion/slice-replicate simplification tracking
      dominating `let` bindings and clearing shadowed binders on `.Lam`, `.Fix`, `.Let`,
      and `Case` lambda arms. -/
  def bitwiseMaskShiftWalk (base : Nat) (environment : List (VarId × Expr))
      (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := bitwiseMaskShiftBindings base environment bindings
      let body' := bitwiseMaskShiftWalk base processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body =>
      .Lam binder (bitwiseMaskShiftWalk base (envCleared binder environment) body)
    | .Fix binder body =>
      .Fix binder (bitwiseMaskShiftWalk base (envCleared binder environment) body)
    | .App function argument =>
      bitwiseMaskShiftRewrite base environment
        (.App (bitwiseMaskShiftWalk base environment function)
          (bitwiseMaskShiftWalk base environment argument))
    | .Force body => .Force (bitwiseMaskShiftWalk base environment body)
    | .Delay body => .Delay (bitwiseMaskShiftWalk base environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => bitwiseMaskShiftWalk base environment field)
    | .Case scrutinee alternatives =>
      .Case (bitwiseMaskShiftWalk base environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => bitwiseMaskShiftWalk base environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available` while
      clearing any shadowed entries for each binder. -/
  def bitwiseMaskShiftBindings (base : Nat) (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := bitwiseMaskShiftWalk base available rhs
      let processed := bitwiseMaskShiftBindings base ((binder, rhs') :: envCleared binder available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.BitwiseMaskShiftAlgebra

namespace Moist.MIR.Advanced

/-- Pass W2-M40: Bitwise mask, integer-bytestring conversion, and slice-replicate simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyBitwiseMaskShift (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    BitwiseMaskShiftAlgebra.bitwiseMaskShiftWalk (maxUidExpr unique + 1) [] unique
  else unique

end Moist.MIR.Advanced
