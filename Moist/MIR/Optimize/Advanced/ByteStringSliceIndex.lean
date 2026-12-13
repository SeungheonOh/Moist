import Moist.MIR.Optimize.Advanced.ByteListAlgebra

namespace Moist.MIR.Advanced.ByteStringSliceIndex

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree boundedString)

/-! # Pass W2-M6: ByteString Slice & Index Simplifications (`simplifyByteSliceIndex`)

Bottom-up rewrites under dominating `Γ : List (VarId × Expr)` preserving evaluation
order, errors, divergence, traces, and Variant E bounds (`cByteStringOk`, `int64Ok`,
`word8Ok`):

1. `IndexByteString (ConsByteString w bs) (.Lit (.Integer 0, _))`
   (`knownWord8 w`, `strictlyBoundedByteString bs`, `totalWithFacts bs`, `semanticTraceFree bs`)
   ⟶ `w`.
2. `IndexByteString (ConsByteString w bs) (.Lit (.Integer k, _))`
   (`0 < k`, `int64Ok k`, `knownWord8 w`, `totalWithFacts w`, `semanticTraceFree w`,
    `strictlyBoundedByteString bs`)
   ⟶ `IndexByteString bs (.Lit (.Integer (k - 1), .AtomicType .TypeInteger))`.
3. `IndexByteString (ReplicateByte (.Lit (.Integer n, _)) b) (.Lit (.Integer idx, _))`
   (`0 ≤ n ≤ 8192`, `0 ≤ idx < n`, `knownWord8 b`)
   ⟶ `b`.
4. `SliceByteString (.Lit (.Integer s1, _)) (.Lit (.Integer l1, _))
     (SliceByteString (.Lit (.Integer s2, _)) (.Lit (.Integer l2, _)) bs)`
   (`0 ≤ s1, l1, s2, l2`, `int64Ok` on all four and `s2 + s1`, `boundedByteString bs`)
   ⟶ `SliceByteString (.Lit (.Integer (s2 + s1), _)) (.Lit (.Integer (min l1 (max 0 (l2 - s1))), _)) bs`.
5. `SliceByteString (.Lit (.Integer s, _)) (.Lit (.Integer len, _)) (ConsByteString w bs)`
   (`1 ≤ s`, `int64Ok s`, `int64Ok len`, `knownWord8 w`, `totalWithFacts w`, `semanticTraceFree w`,
    `strictlyBoundedByteString bs`)
   ⟶ `SliceByteString (.Lit (.Integer (s - 1), _)) (.Lit (.Integer len, _)) bs`.
6. `SliceByteString (.Lit (.Integer 0, _)) (.Lit (.Integer len, _))
     (AppendByteString (.Lit (.ByteString a, _)) b)`
   (`0 ≤ len`, `int64Ok len`, `len ≤ Int.ofNat a.size`, `maxByteStringSize b = some mb`,
    `a.size + mb ≤ 65536`, `totalWithFacts b`, `semanticTraceFree b`)
   ⟶ `.Lit (.ByteString (a.extract 0 len.toNat), .AtomicType .TypeByteString)`.
-/

def asInt64Lit : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if Moist.CEK.int64Ok value then some value else none
  | _ => none

def asReplicateCountLit : Expr → Option Int
  | .Lit (.Integer value, _) =>
    if 0 ≤ value && value ≤ 8192 then some value else none
  | _ => none

def asByteStringLit : Expr → Option ByteArray
  | .Lit (.ByteString bs, _) => some bs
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
    Variant C and Variant E). -/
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
    | .App function argument =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        (builtin == .IndexByteString ||
         (builtin == .Trace && knownWord8 fuel environment argument))
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownWord8 fuel environment)
    | _ => false

/-- Single local rewrite for `IndexByteString (ConsByteString w bs) k` (Rules 1 & 2). -/
def indexConsRewrite (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .IndexByteString)
      (.App (.App (.Builtin .ConsByteString) w) bs)) (.Lit (.Integer k, _)) =>
    if k == 0 then
      if knownWord8 64 environment w && strictlyBoundedByteString 64 environment bs &&
          totalWithFacts 64 environment bs && semanticTraceFree bs then
        some w
      else none
    else if 0 < k && Moist.CEK.int64Ok k then
      if knownWord8 64 environment w && totalWithFacts 64 environment w &&
          semanticTraceFree w && strictlyBoundedByteString 64 environment bs then
        some (.App (.App (.Builtin .IndexByteString) bs)
          (.Lit (.Integer (k - 1), .AtomicType .TypeInteger)))
      else none
    else none
  | _ => none

/-- Single local rewrite for `IndexByteString (ReplicateByte n b) idx` (Rule 3). -/
def indexReplicateRewrite (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.Builtin .IndexByteString)
      (.App (.App (.Builtin .ReplicateByte) (.Lit (.Integer n, _))) b))
      (.Lit (.Integer idx, _)) =>
    if 0 ≤ n && n ≤ 8192 && 0 ≤ idx && idx < n && knownWord8 64 environment b then
      some b
    else none
  | _ => none

/-- Single local rewrite for `SliceByteString s1 l1 (SliceByteString s2 l2 bs)` (Rule 4). -/
def sliceSliceRewrite (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s1, _))) (.Lit (.Integer l1, _)))
      (.App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s2, _))) (.Lit (.Integer l2, _))) bs) =>
    if 0 ≤ s1 && 0 ≤ l1 && 0 ≤ s2 && 0 ≤ l2 &&
        Moist.CEK.int64Ok s1 && Moist.CEK.int64Ok l1 &&
        Moist.CEK.int64Ok s2 && Moist.CEK.int64Ok l2 &&
        Moist.CEK.int64Ok (s2 + s1) && boundedByteString 64 environment bs then
      some (.App (.App (.App (.Builtin .SliceByteString)
        (.Lit (.Integer (s2 + s1), .AtomicType .TypeInteger)))
        (.Lit (.Integer (min l1 (max 0 (l2 - s1))), .AtomicType .TypeInteger))) bs)
    else none
  | _ => none

/-- Single local rewrite for `SliceByteString s len (ConsByteString w bs)` (Rule 5). -/
def sliceConsRewrite (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer s, _))) (.Lit (.Integer len, _)))
      (.App (.App (.Builtin .ConsByteString) w) bs) =>
    if 1 ≤ s && Moist.CEK.int64Ok s && Moist.CEK.int64Ok len &&
        knownWord8 64 environment w && totalWithFacts 64 environment w &&
        semanticTraceFree w && strictlyBoundedByteString 64 environment bs then
      some (.App (.App (.App (.Builtin .SliceByteString)
        (.Lit (.Integer (s - 1), .AtomicType .TypeInteger)))
        (.Lit (.Integer len, .AtomicType .TypeInteger))) bs)
    else none
  | _ => none

/-- Single local rewrite for `SliceByteString 0 len (AppendByteString (.Lit (.ByteString a, _)) b)` (Rule 6). -/
def sliceAppendRewrite (environment : List (VarId × Expr)) : Expr → Option Expr
  | .App (.App (.App (.Builtin .SliceByteString) (.Lit (.Integer 0, _))) (.Lit (.Integer len, _)))
      (.App (.App (.Builtin .AppendByteString) (.Lit (.ByteString a, _))) b) =>
    if 0 ≤ len && Moist.CEK.int64Ok len && len ≤ Int.ofNat a.size then
      match maxByteStringSize 64 environment b with
      | some mb =>
        if a.size + mb ≤ Moist.CEK.maxBoundByteString &&
            totalWithFacts 64 environment b && semanticTraceFree b then
          some (.Lit (.ByteString (a.extract 0 len.toNat), .AtomicType .TypeByteString))
        else none
      | none => none
    else none
  | _ => none

/-- Single local ByteString slice/index rewrite step under dominating facts `Γ`.
    Every rewrite strictly decreases `exprSize`. -/
def byteSliceIndexRewriteStep (environment : List (VarId × Expr))
    (expression : Expr) : Option Expr :=
  indexConsRewrite environment expression
  <|> indexReplicateRewrite environment expression
  <|> sliceSliceRewrite environment expression
  <|> sliceConsRewrite environment expression
  <|> sliceAppendRewrite environment expression

theorem indexConsRewrite_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : indexConsRewrite environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold indexConsRewrite at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [exprSize]; omega
      · cases h
    · split at h
      · split at h
        · cases h; simp only [exprSize]; have := exprSize_pos ‹Expr›; omega
        · cases h
      · cases h
  · cases h

theorem indexReplicateRewrite_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : indexReplicateRewrite environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold indexReplicateRewrite at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; omega
    · cases h
  · cases h

theorem sliceSliceRewrite_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : sliceSliceRewrite environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold sliceSliceRewrite at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; omega
    · cases h
  · cases h

theorem sliceConsRewrite_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : sliceConsRewrite environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold sliceConsRewrite at h
  split at h
  · split at h
    · cases h; simp only [exprSize]; have := exprSize_pos ‹Expr›; omega
    · cases h
  · cases h

theorem sliceAppendRewrite_decreases {environment : List (VarId × Expr)} {expression next : Expr}
    (h : sliceAppendRewrite environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold sliceAppendRewrite at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; simp only [exprSize]; have := exprSize_pos ‹Expr›; omega
        · cases h
      · cases h
    · cases h
  · cases h

theorem byteSliceIndexRewriteStep_decreases {environment : List (VarId × Expr)}
    {expression next : Expr}
    (h : byteSliceIndexRewriteStep environment expression = some next) :
    exprSize next < exprSize expression := by
  unfold byteSliceIndexRewriteStep at h
  rcases h1 : indexConsRewrite environment expression with _ | r1
  · rw [h1] at h
    rcases h2 : indexReplicateRewrite environment expression with _ | r2
    · rw [h2] at h
      rcases h3 : sliceSliceRewrite environment expression with _ | r3
      · rw [h3] at h
        rcases h4 : sliceConsRewrite environment expression with _ | r4
        · rw [h4] at h
          exact sliceAppendRewrite_decreases (by simpa [Option.orElse] using h)
        · rw [h4] at h; cases h; exact sliceConsRewrite_decreases h4
      · rw [h3] at h; cases h; exact sliceSliceRewrite_decreases h3
    · rw [h2] at h; cases h; exact indexReplicateRewrite_decreases h2
  · rw [h1] at h; cases h; exact indexConsRewrite_decreases h1

/-- Iteratively apply `byteSliceIndexRewriteStep` at the root until fixpoint. -/
def byteSliceIndexRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  if h : (byteSliceIndexRewriteStep environment expression).isSome then
    byteSliceIndexRewrite environment ((byteSliceIndexRewriteStep environment expression).get h)
  else expression
termination_by exprSize expression
decreasing_by
  exact byteSliceIndexRewriteStep_decreases (Option.get_mem h)

mutual
  /-- Bottom-up ByteString slice/index simplification tracking dominating `let` bindings. -/
  def byteSliceIndexWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := byteSliceIndexBindings environment bindings
      let body' := byteSliceIndexWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (byteSliceIndexWalk environment body)
    | .Fix binder body => .Fix binder (byteSliceIndexWalk environment body)
    | .App function argument =>
      byteSliceIndexRewrite environment
        (.App (byteSliceIndexWalk environment function)
          (byteSliceIndexWalk environment argument))
    | .Force body => .Force (byteSliceIndexWalk environment body)
    | .Delay body => .Delay (byteSliceIndexWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => byteSliceIndexWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (byteSliceIndexWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => byteSliceIndexWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending `available`. -/
  def byteSliceIndexBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := byteSliceIndexWalk available rhs
      let processed := byteSliceIndexBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.ByteStringSliceIndex

namespace Moist.MIR.Advanced

/-- Pass W2-M6: ByteString slice and index simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyByteSliceIndex (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    ByteStringSliceIndex.byteSliceIndexWalk [] unique
  else unique

end Moist.MIR.Advanced
