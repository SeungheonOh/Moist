import Moist.MIR.Optimize.Advanced.Shapes
import Moist.MIR.Optimize.Advanced.ByteListAlgebra
import Moist.MIR.Optimize.Advanced.DataIdentity
import Moist.MIR.Optimize.Advanced.IntegerMulDiv
import Moist.MIR.Optimize.Advanced.BitwiseArrayValue

namespace Moist.MIR.Advanced.RichTotalDCE

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess constructorPair
  knownInteger knownBoolean exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownByteString knownData
  knownDataPair knownDataList knownPairDataList knownList mkConsCompatible)
open Moist.MIR.Advanced.DataIdentity (knownString boundedByteString)
open Moist.MIR.Advanced.IntegerMulDiv (boundedIntVal)
open Moist.MIR.Advanced.BitwiseArrayValue (knownUnit)

/-! # Pass W2-M15: Rich Totality Dead Code Elimination (`eliminateRichDeadLets`)

Extends `Shapes.totalWithFacts` with rich totality analysis (`richTotal`) over
total builtins, constructors, `Case` expressions with exact scrutinee/arity
guards, `Let`, `Force`, and partial builtin applications, enforcing:

1. **Recursive subexpression check**: every accepted builtin / constructor /
   `Case` / `IfThenElse` / `ChooseList` / `ChooseUnit` / `ChooseData` / `Let` /
   `Force` recursively satisfies `richTotal` on all evaluated subexpressions.
2. **Exact preconditions per builtin** (covering both `SemVariant.C` and `.E`):
   - `IData` (`knownInteger`), `BData` (`knownByteString`), `ListData` (`knownDataList`),
     `MapData` (`knownPairDataList`), `ConstrData` (`knownWord64`, `knownDataList`),
     `MkPairData` (`knownData`, `knownData`), `MkNilData`/`MkNilPairData` (`knownUnit`),
     `MkCons` (`mkConsCompatible`), `LengthOfByteString` (`knownByteString`),
     `NullList` (`knownList`), `DropList` (`knownInt64`, `knownList`),
     `EncodeUtf8` (`knownString`), `EqualsString`/`AppendString` (`knownString`),
     `EqualsByteString`/`LessThanByteString`/`LessThanEqualsByteString`/`AppendByteString`/
     `ComplementByteString`/`CountSetBits`/`FindFirstSetBit` (`boundedByteString`),
     `ByteStringToInteger` (`knownBoolean`, `boundedByteString`),
     `AndByteString`/`OrByteString`/`XorByteString` (`knownBoolean`, `boundedByteString`, `boundedByteString`),
     `ShiftByteString`/`RotateByteString` (`knownByteString`, `knownInt64`),
     `SliceByteString` (`knownInt64`, `knownInt64`, `boundedByteString`),
     `ReplicateByte` (`knownReplicateCount`, `knownWord8`),
     `EqualsData`/`SerializeData` (`knownData`),
     `ListToArray` (`knownList`), `LengthOfArray` (`knownArray`),
     `FstPair`/`SndPair` (`constructorPair || knownDataPair`),
     `LookupCoin` (`knownByteString`, `knownByteString`, `knownValue`),
     `ScaleValue` (`knownZeroInt`, `knownValue`),
     `EqualsInteger` (`knownInteger`),
     `LessThanInteger`/`LessThanEqualsInteger`/`AddInteger`/`SubtractInteger`/`MultiplyInteger` (`boundedIntVal`),
     `DivideInteger`/`QuotientInteger`/`RemainderInteger`/`ModInteger` (`boundedIntVal`, `knownNonZeroBoundedInt`),
     `IfThenElse` (`knownBoolean`), `ChooseList` (`knownList`), `ChooseUnit` (`knownUnit`),
     `ChooseData` (`knownData`).
   - `Opaque.hash` builtins are excluded from `boundedByteString`.
3. **Total `Case`** with exact scrutinee type, branch-count, and field-arity
   guards, clearing shadowed binders from `Γ` on all `Lam`/`Fix`/`Let`/`Case` lambdas.
4. **Rewrite rules** (after `uniqueOptimizationBinders` + `wellScoped`):
   - Drop unused `Let` bindings `(x, rhs, _)` where
     `!(freeVars (.Let rest' body')).contains x && richTotal 64 Γ rhs && semanticTraceFree rhs`.
   - Drop unused `.App (.Lam x body) arg` where
     `!(freeVars body).contains x && richTotal 64 Γ arg && semanticTraceFree arg` ⟶ `body`.
-/

/-- Clear a single shadowed binder from the dominating fact environment. -/
def envCleared (binder : VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !(entry.1 == binder))

/-- Clear a list of shadowed binders from the dominating fact environment. -/
def clearBinders (binders : List VarId) (environment : List (VarId × Expr)) : List (VarId × Expr) :=
  environment.filter (fun entry => !binders.contains entry.1)

/-- Peel `k` leading `.Lam` binders from an expression, returning `(params, body)`. -/
def stripLams : Nat → Expr → Option (List VarId × Expr)
  | 0, expression => some ([], expression)
  | k + 1, .Lam binder body => do
    let (binders, inner) ← stripLams k body
    some (binder :: binders, inner)
  | _, _ => none

/-- Integers known (when halting) to satisfy `word64Ok` (`0 ≤ n < 2^64`) under Variant E
    (and valid for `ConstrData` in every `SemVariant`). -/
def knownWord64 : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => Moist.CEK.word64Ok value
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownWord64 fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal &&
        match builtin with
        | .IndexByteString | .CountSetBits => true
        | .LengthOfByteString => ByteListAlgebra.boundedByteString fuel environment argument
        | _ => false
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownWord64 fuel environment)
    | _ => false

/-- Integers known (when halting) to satisfy `int64Ok` (`-2^63 ≤ n < 2^63`). -/
def knownInt64 : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => Moist.CEK.int64Ok value
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownInt64 fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownInt64 fuel environment)
    | _ => false

/-- Integers known (when halting) to satisfy `0 ≤ n ≤ 8192` (`ReplicateByte` count). -/
def knownReplicateCount : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => decide (0 ≤ value && value ≤ 8192)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownReplicateCount fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownReplicateCount fuel environment)
    | _ => false

/-- Integers known (when halting) to satisfy `word8Ok` (`0 ≤ n < 256`). -/
def knownWord8 : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => Moist.CEK.word8Ok value
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownWord8 fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownWord8 fuel environment)
    | _ => false

/-- Integers known (when halting) to be nonzero and satisfy `n.natAbs < 2^64`
    (hence `n ≠ 0` and `cIntegerOk sv n = true` in every `SemVariant`). -/
def knownNonZeroBoundedInt : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) =>
      value != 0 && decide (value.natAbs < 2 ^ 64)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownNonZeroBoundedInt fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownNonZeroBoundedInt fuel environment)
    | _ => false

/-- Values known (when halting) to be `ConstArray` constants. -/
def knownArray : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.ConstArray _ _, .TypeOperator (.TypeArray _)) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownArray fuel environment entry.2)
    | .App function _ =>
      resolveHead fuel environment function == .Force (.Builtin .ListToArray)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownArray fuel environment)
    | _ => false

/-- Builtins whose successful result is always a `Value` constant. -/
def valueBuiltin : BuiltinFun → Bool
  | .InsertCoin | .UnionValue | .ScaleValue | .UnValueData => true
  | _ => false

/-- Values known (when halting) to be `Value` constants. -/
def knownValue : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Value _, .AtomicType .TypeValue) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownValue fuel environment entry.2)
    | .App function _ =>
      let head := resolveHead fuel environment function
      (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
        remaining.head == .argV && remaining.isFinal && valueBuiltin builtin
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownValue fuel environment)
    | _ => false

/-- Integers known (when halting) to satisfy `0 ≤ n` and `n.toNat < bound`. -/
def knownNatLt (bound : Nat) : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) =>
      decide (0 ≤ value) && decide (value < Int.ofNat bound)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownNatLt bound fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownNatLt bound fuel environment)
    | _ => false

/-- Integers known (when halting) to be `0`. -/
def knownZeroInt : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Integer value, .AtomicType .TypeInteger) => value == 0
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownZeroInt fuel environment entry.2)
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownZeroInt fuel environment)
    | _ => false

/-- Check builtin-specific argument shape preconditions for a saturated application
    where `builtinProtocolAfterSuccess head = some (builtin, .one .argV)` and
    the final argument is `argument`. -/
def richTotalBuiltinArgs (fuel : Nat) (environment : List (VarId × Expr))
    (builtin : BuiltinFun) (head argument : Expr) : Bool :=
  match builtin with
  -- 1-argument builtins
  | .IData => knownInteger fuel environment argument
  | .BData => knownByteString fuel environment argument
  | .ListData => ByteListAlgebra.knownDataList fuel environment argument
  | .MapData => ByteListAlgebra.knownPairDataList fuel environment argument
  | .MkNilData | .MkNilPairData => knownUnit fuel environment argument
  | .LengthOfByteString => knownByteString fuel environment argument
  | .NullList => ByteListAlgebra.knownList fuel environment argument
  | .EncodeUtf8 => knownString fuel environment argument
  | .ComplementByteString | .CountSetBits | .FindFirstSetBit =>
    boundedByteString fuel environment argument
  | .SerializeData => knownData fuel environment argument
  | .ListToArray => ByteListAlgebra.knownList fuel environment argument
  | .LengthOfArray => knownArray fuel environment argument
  | .FstPair | .SndPair =>
    constructorPair fuel environment argument || knownDataPair fuel environment argument
  -- 2-argument builtins
  | .ConstrData =>
    match head with
    | .App _ tag => knownWord64 fuel environment tag && ByteListAlgebra.knownDataList fuel environment argument
    | _ => false
  | .MkPairData =>
    match head with
    | .App _ a0 => knownData fuel environment a0 && knownData fuel environment argument
    | _ => false
  | .MkCons =>
    match head with
    | .App _ h => mkConsCompatible environment h argument
    | _ => false
  | .DropList =>
    match head with
    | .App _ n => knownInt64 fuel environment n && ByteListAlgebra.knownList fuel environment argument
    | _ => false
  | .EqualsString | .AppendString =>
    match head with
    | .App _ a0 => knownString fuel environment a0 && knownString fuel environment argument
    | _ => false
  | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString | .AppendByteString =>
    match head with
    | .App _ a0 =>
      boundedByteString fuel environment a0 && boundedByteString fuel environment argument
    | _ => false
  | .ByteStringToInteger =>
    match head with
    | .App _ endian =>
      knownBoolean fuel environment endian && boundedByteString fuel environment argument
    | _ => false
  | .ShiftByteString | .RotateByteString =>
    match head with
    | .App _ bs =>
      knownByteString fuel environment bs && knownInt64 fuel environment argument
    | _ => false
  | .ReplicateByte =>
    match head with
    | .App _ count =>
      knownReplicateCount fuel environment count && knownWord8 fuel environment argument
    | _ => false
  | .EqualsData =>
    match head with
    | .App _ a0 => knownData fuel environment a0 && knownData fuel environment argument
    | _ => false
  | .EqualsInteger =>
    match head with
    | .App _ a0 => knownInteger fuel environment a0 && knownInteger fuel environment argument
    | _ => false
  | .LessThanInteger | .LessThanEqualsInteger
  | .AddInteger | .SubtractInteger | .MultiplyInteger =>
    match head with
    | .App _ a0 =>
      boundedIntVal fuel environment a0 && boundedIntVal fuel environment argument
    | _ => false
  | .DivideInteger | .QuotientInteger | .RemainderInteger | .ModInteger =>
    match head with
    | .App _ a0 =>
      boundedIntVal fuel environment a0 && knownNonZeroBoundedInt fuel environment argument
    | _ => false
  | .ChooseUnit =>
    match head with
    | .App _ u => knownUnit fuel environment u
    | _ => false
  | .ScaleValue =>
    match head with
    | .App _ factor =>
      knownZeroInt fuel environment factor && knownValue fuel environment argument
    | _ => false
  -- 3-argument builtins
  | .SliceByteString =>
    match head with
    | .App (.App _ start) len =>
      knownInt64 fuel environment start && knownInt64 fuel environment len &&
        boundedByteString fuel environment argument
    | _ => false
  | .AndByteString | .OrByteString | .XorByteString =>
    match head with
    | .App (.App _ pad) a0 =>
      knownBoolean fuel environment pad &&
        boundedByteString fuel environment a0 && boundedByteString fuel environment argument
    | _ => false
  | .LookupCoin =>
    match head with
    | .App (.App _ c) t =>
      knownByteString fuel environment c && knownByteString fuel environment t &&
        knownValue fuel environment argument
    | _ => false
  | .IfThenElse =>
    match head with
    | .App (.App _ cond) _ => knownBoolean fuel environment cond
    | _ => false
  | .ChooseList =>
    match head with
    | .App (.App _ xs) _ => ByteListAlgebra.knownList fuel environment xs
    | _ => false
  -- 6-argument builtin
  | .ChooseData =>
    match head with
    | .App (.App (.App (.App (.App _ d) _) _) _) _ => knownData fuel environment d
    | _ => false
  | _ => false

theorem exprSize_stripLams_le {k : Nat} {expression : Expr} {binders : List VarId} {body : Expr}
    (h : stripLams k expression = some (binders, body)) :
    exprSize body ≤ exprSize expression := by
  induction k generalizing expression binders with
  | zero =>
    simp only [stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact Nat.le_refl _
  | succ k ih =>
    cases expression with
    | Lam x inner =>
      simp only [stripLams, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, hst, hp⟩ := h
      cases p with
      | mk bs b =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨_, rfl⟩ := hp
        have := ih hst
        simp only [exprSize]
        omega
    | _ => simp [stripLams] at h

theorem exprSize_lt_getElem? {xs : List Expr} {i : Nat} {x : Expr}
    (h : xs[i]? = some x) : exprSize x < exprSizeList xs + 1 :=
  exprSize_lt_of_mem (List.mem_of_getElem? h)

end Moist.MIR.Advanced.RichTotalDCE

namespace Moist.MIR.Advanced

open Moist.Plutus.Term
open Moist.MIR.Advanced.RichTotalDCE
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree knownList knownDataPair)
open Moist.MIR.Advanced.BitwiseArrayValue (knownUnit)

set_option linter.unusedVariables false in
mutual
  /-- Rich totality analysis under dominating shape facts `environment`:
      recognizes expressions guaranteed to halt without error in every
      `SemVariant` (`.C` and `.E`) whenever `environment` holds, while
      recursively verifying totality on all evaluated subexpressions. -/
  def richTotal (fuel : Nat) (environment : List (VarId × Expr)) (expression : Expr) : Bool :=
    if fuel == 0 then isPure expression
    else
      isPure expression ||
        match expression with
        | .Lam _ _ | .Delay _ | .Var _ | .Lit _ | .Builtin _ => true
        | .Force (.Delay body) => richTotal fuel environment body
        | .Force body => isForceable body && richTotal fuel environment body
        | .Constr _ fields =>
          fields.attach.all fun ⟨field, _⟩ => richTotal fuel environment field
        | .Let bindings body => richTotalBinds fuel environment bindings body
        | .Case scrutinee alternatives =>
          richTotal fuel environment scrutinee &&
            if knownBoolean fuel environment scrutinee then
              alternatives.length == 2 &&
                alternatives.attach.all fun ⟨alt, _⟩ => richTotal fuel environment alt
            else if knownUnit fuel environment scrutinee then
              alternatives.length == 1 &&
                alternatives.attach.all fun ⟨alt, _⟩ => richTotal fuel environment alt
            else if ByteListAlgebra.knownList fuel environment scrutinee then
              match alternatives with
              | [consAlt, nilAlt] =>
                (match hst : stripLams 2 consAlt with
                 | some (ps, body) =>
                   richTotal fuel (clearBinders ps environment) body
                 | none => false) &&
                richTotal fuel environment nilAlt
              | _ => false
            else if constructorPair fuel environment scrutinee ||
                    knownDataPair fuel environment scrutinee then
              match alternatives with
              | [pairAlt] =>
                match hst : stripLams 2 pairAlt with
                 | some (ps, body) => richTotal fuel (clearBinders ps environment) body
                 | none => false
              | _ => false
            else if knownNatLt alternatives.length fuel environment scrutinee then
              alternatives.attach.all fun ⟨alt, _⟩ => richTotal fuel environment alt
            else
              match scrutinee with
              | .Constr tag fields =>
                match hget : alternatives[tag]? with
                | some alt =>
                  match hst : stripLams fields.length alt with
                  | some (ps, body) => richTotal fuel (clearBinders ps environment) body
                  | none => false
                | none => false
              | _ => false
        | .App function argument =>
          richTotal fuel environment function && richTotal fuel environment argument &&
            let head := resolveHead fuel environment function
            match builtinProtocolAfterSuccess head with
            | some (builtin, remaining) =>
              remaining.head == .argV &&
                (if remaining.isFinal then
                   richTotalBuiltinArgs fuel environment builtin head argument
                 else true)
            | none => false
        | _ => false
  termination_by (exprSize expression, 1)
  decreasing_by
    all_goals first
      | (simp only [exprSize]; exact Prod.Lex.left _ _ (by omega))
      | (simp only [exprSize]; exact Prod.Lex.right _ (by omega))
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; exact Prod.Lex.left _ _ (by omega))
      | (have := exprSize_stripLams_le hst; simp only [exprSize, exprSizeList]; exact Prod.Lex.left _ _ (by omega))
      | (have := exprSize_stripLams_le hst; have := exprSize_lt_getElem? hget
         simp only [exprSize]; exact Prod.Lex.left _ _ (by omega))
      | (simp only [exprSize, exprSizeList]; exact Prod.Lex.left _ _ (by omega))

  /-- Helper for sequential `Let` bindings in `richTotal`, extending `environment`
      with each binding as it is verified. -/
  def richTotalBinds (fuel : Nat) (environment : List (VarId × Expr))
      (bindings : List (VarId × Expr × Bool)) (body : Expr) : Bool :=
    match bindings with
    | [] => richTotal fuel environment body
    | (binder, rhs, _) :: rest =>
      richTotal fuel environment rhs &&
        richTotalBinds fuel ((binder, rhs) :: environment) rest body
  termination_by (1 + exprSizeBinds bindings + exprSize body, 0)
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; exact Prod.Lex.left _ _ (by omega))
      | (simp only [exprSizeBinds]; exact Prod.Lex.left _ _ (by have := exprSize_pos body; omega))
      | (simp only [exprSizeBinds]; exact Prod.Lex.left _ _ (by have := exprSize_pos rhs; omega))
end

end Moist.MIR.Advanced

namespace Moist.MIR.Advanced.RichTotalDCE

open Moist.Plutus.Term
open Moist.MIR.Advanced (richTotal exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree)

/-- Retain bindings in reverse dependency order, dropping any binding whose
    variable does not appear free in the surviving suffix + body AND whose RHS
    satisfies `richTotal 64 Γ rhs' && semanticTraceFree rhs'`. -/
def retainRichBindings (body : Expr) :
    List ((VarId × Expr × Bool) × Bool) → List (VarId × Expr × Bool)
  | [] => []
  | (binding, droppable) :: rest =>
    let suffix := retainRichBindings body rest
    if droppable && !(freeVars (.Let suffix body)).contains binding.1 then suffix
    else binding :: suffix

mutual
  /-- Bottom-up rich totality DCE walk carrying dominating binding facts `environment`.
      Clears shadowed binders on `.Lam` and `.Fix` (which covers `Case` lambdas too)
      and shadows earlier entries in `environment` on `.Let`. -/
  def richTotalDCEWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := richTotalDCEBindings environment bindings
      let body' := richTotalDCEWalk processed.2 body
      let retained := retainRichBindings body' processed.1
      if retained.isEmpty then body' else .Let retained body'
    | .Lam binder body =>
      .Lam binder (richTotalDCEWalk (envCleared binder environment) body)
    | .Fix binder body =>
      .Fix binder (richTotalDCEWalk (envCleared binder environment) body)
    | .App function argument =>
      let function' := richTotalDCEWalk environment function
      let argument' := richTotalDCEWalk environment argument
      match function' with
      | .Lam binder body =>
        if !(freeVars body).contains binder &&
            richTotal 64 environment argument' &&
            semanticTraceFree argument' then
          body
        else .App function' argument'
      | _ => .App function' argument'
    | .Force body => .Force (richTotalDCEWalk environment body)
    | .Delay body => .Delay (richTotalDCEWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => richTotalDCEWalk environment field)
    | .Case scrutinee alternatives =>
      .Case (richTotalDCEWalk environment scrutinee)
        (alternatives.attach.map fun ⟨alternative, _⟩ => richTotalDCEWalk environment alternative)
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify `Let` bindings left-to-right, computing `(binding, droppable)` under
      the prefix environment `available` and extending `available` with `(binder, rhs')`. -/
  def richTotalDCEBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List ((VarId × Expr × Bool) × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := richTotalDCEWalk available rhs
      let droppable := richTotal 64 available rhs' && semanticTraceFree rhs'
      let processed := richTotalDCEBindings ((binder, rhs') :: available) rest
      (((binder, rhs', erased), droppable) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.RichTotalDCE

namespace Moist.MIR.Advanced

/-- Pass W2-M15 (`RichTotalDCE`): eliminate unused `Let` bindings and unused
    `App (Lam x body) arg` beta redexes whose RHS/argument is proven total under
    dominating shape facts (`richTotal 64 Γ`) and semantically trace-free
    (`semanticTraceFree`). Establishes unique binders and verifies well-scopedness
    before rewriting. -/
def eliminateRichDeadLets (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    RichTotalDCE.richTotalDCEWalk [] unique
  else unique

end Moist.MIR.Advanced
