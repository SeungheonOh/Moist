import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra

namespace Moist.MIR.Advanced.BuiltinIntoCase

open Moist.Plutus.Term
open Moist.MIR.Advanced (builtinProtocolAfterSuccess knownBoolean knownInteger
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.EqualArmsAlgebra (knownUnit)

/-! # Pass W2-M25: Builtin Into Case (`pushBuiltinIntoCase`)

Pushes unary eliminators and binary literal-operand builtins into `Case`
alternatives under dominating shape facts `Γ` (after `uniqueOptimizationBinders` +
`wellScoped`):

At `.Case scrut alts` with `!alts.isEmpty && alts.length ≤ 4 && alts.any (· != .Error)`
and either `zeroFieldCaseScrut 64 Γ scrut alts` (`knownBoolean` with `alts.length ≤ 2`,
`knownUnit` with `alts.length == 1`, or `knownInteger`) or every non-`.Error` arm is
`.Lit _`:

1. **Unary eliminator into `.Lit` / inverse-constructor arms**:
   `.App fn (.Case scrut alts)` where `fn` is `.Builtin b` / `.Force (.Builtin b)` /
   `.Force (.Force (.Builtin b))` with `(builtinProtocolAfterSuccess fn).any (fun (b', rem) =>
   b' == b && rem.head == .argV && rem.isFinal)`, `b` is one of the 18 unary eliminators,
   and every non-`.Error` alt is `.Lit _` or a matching saturated constructor for `b`
   ⟶ `.Case scrut (alts.map fun a => if a == .Error then .Error else .App fn a)`.

2. **Binary comparison/arithmetic with `.Lit` on right**:
   `.App (.App (.Builtin b) (.Case scrut alts)) (.Lit c)` where `b` is one of the 15
   binary comparison/arithmetic/`EqualsData` builtins and every non-`.Error` alt is
   `.Lit _` (or `IData`/`BData`/`ListData`/`MapData`/`ConstrData` when `b == .EqualsData`)
   ⟶ `.Case scrut (alts.map fun a => if a == .Error then .Error else .App (.App (.Builtin b) a) (.Lit c))`.

3. **Binary comparison/arithmetic with `.Lit` on left**:
   `.App (.App (.Builtin b) (.Lit c)) (.Case scrut alts)` under the same conditions
   ⟶ `.Case scrut (alts.map fun a => if a == .Error then .Error else .App (.App (.Builtin b) (.Lit c)) a)`.
-/

/-- Remove shadowed entries for `binder` from `Γ`. -/
def envCleared (binder : VarId) (Γ : List (VarId × Expr)) : List (VarId × Expr) :=
  Γ.filter fun entry => !(entry.1 == binder)

/-- Zero-field scrutinee guard ensuring `Case` never pushes `fields.map Frame.applyArg`
    onto the CEK stack and respects constructor branch-count limits. -/
def zeroFieldCaseScrut (fuel : Nat) (Γ : List (VarId × Expr)) (scrut : Expr)
    (alts : List Expr) : Bool :=
  (knownBoolean fuel Γ scrut && alts.length ≤ 2) ||
  (knownUnit fuel Γ scrut && alts.length == 1) ||
  knownInteger fuel Γ scrut

/-- Extract `BuiltinFun` from direct `.Builtin`, `.Force (.Builtin _)`, or
    `.Force (.Force (.Builtin _))` nodes. -/
def directBuiltinFun? : Expr → Option BuiltinFun
  | .Builtin b => some b
  | .Force (.Builtin b) => some b
  | .Force (.Force (.Builtin b)) => some b
  | _ => none

/-- The 18 unary eliminator builtins eligible for Rule 1. -/
def isUnaryIntoCaseBuiltin : BuiltinFun → Bool
  | .UnIData | .UnBData | .UnListData | .UnMapData | .UnConstrData
  | .LengthOfByteString | .LengthOfArray
  | .NullList | .HeadList | .TailList
  | .FstPair | .SndPair
  | .ComplementByteString | .CountSetBits | .FindFirstSetBit
  | .DecodeUtf8 | .SerializeData | .UnValueData => true
  | _ => false

/-- Direct unary eliminator whose protocol expects a single final `.argV` (rejecting
    unforced or over-forced builtins). -/
def isUnaryFinalBuiltin (fn : Expr) (b : BuiltinFun) : Bool :=
  isUnaryIntoCaseBuiltin b &&
    (builtinProtocolAfterSuccess fn).any fun (b', rem) =>
      b' == b && rem.head == .argV && rem.isFinal

/-- The 15 binary comparison/arithmetic/`EqualsData` builtins eligible for Rules 2 & 3. -/
def isBinaryIntoCaseBuiltin : BuiltinFun → Bool
  | .EqualsInteger | .LessThanInteger | .LessThanEqualsInteger
  | .AddInteger | .SubtractInteger | .MultiplyInteger
  | .DivideInteger | .QuotientInteger | .RemainderInteger | .ModInteger
  | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString
  | .EqualsString | .EqualsData => true
  | _ => false

def isIDataApp : Expr → Bool
  | .App (.Builtin .IData) _ => true
  | _ => false

def isBDataApp : Expr → Bool
  | .App (.Builtin .BData) _ => true
  | _ => false

def isListDataApp : Expr → Bool
  | .App (.Builtin .ListData) _ => true
  | _ => false

def isMapDataApp : Expr → Bool
  | .App (.Builtin .MapData) _ => true
  | _ => false

def isConstrDataApp : Expr → Bool
  | .App (.App (.Builtin .ConstrData) _) _ => true
  | _ => false

def isDataCtorApp (a : Expr) : Bool :=
  isIDataApp a || isBDataApp a || isListDataApp a || isMapDataApp a || isConstrDataApp a

def isMkConsApp : Expr → Bool
  | .App (.App (.Force (.Builtin .MkCons)) _) _ => true
  | _ => false

def isMkNilDataApp : Expr → Bool
  | .App (.Builtin .MkNilData) _ => true
  | _ => false

def isMkNilPairDataApp : Expr → Bool
  | .App (.Builtin .MkNilPairData) _ => true
  | _ => false

def isListCtorApp (a : Expr) : Bool :=
  isMkConsApp a || isMkNilDataApp a || isMkNilPairDataApp a

def isMkPairDataApp : Expr → Bool
  | .App (.App (.Builtin .MkPairData) _) _ => true
  | _ => false

def isReplicateByteApp : Expr → Bool
  | .App (.App (.Builtin .ReplicateByte) _) _ => true
  | _ => false

def isEncodeUtf8App : Expr → Bool
  | .App (.Builtin .EncodeUtf8) _ => true
  | _ => false

def isListToArrayApp : Expr → Bool
  | .App (.Force (.Builtin .ListToArray)) _ => true
  | _ => false

def isValueDataApp : Expr → Bool
  | .App (.Builtin .ValueData) _ => true
  | _ => false

/-- Saturated inverse/Data constructors matching each Rule 1 builtin. -/
def isMatchingCtorForBuiltin (b : BuiltinFun) (a : Expr) : Bool :=
  match b with
  | .UnIData => isIDataApp a
  | .UnBData => isBDataApp a
  | .UnListData => isListDataApp a
  | .UnMapData => isMapDataApp a
  | .UnConstrData => isConstrDataApp a
  | .LengthOfByteString | .ComplementByteString
  | .CountSetBits | .FindFirstSetBit | .DecodeUtf8 =>
    isReplicateByteApp a || isEncodeUtf8App a
  | .LengthOfArray => isListToArrayApp a
  | .NullList | .HeadList | .TailList => isListCtorApp a
  | .FstPair | .SndPair => isMkPairDataApp a
  | .SerializeData => isDataCtorApp a || isValueDataApp a
  | .UnValueData => isValueDataApp a
  | _ => false

/-- Check whether an alternative is `.Error` or `.Lit _`. -/
def isLitOrError (a : Expr) : Bool :=
  a == .Error || a matches .Lit _

/-- Rule 1 alternative admissibility: `.Error`, `.Lit _`, or matching saturated constructor. -/
def unaryAltOk (b : BuiltinFun) (a : Expr) : Bool :=
  isLitOrError a || isMatchingCtorForBuiltin b a

/-- Rules 2 & 3 alternative admissibility: `.Error`, `.Lit _`, or Data constructor for `EqualsData`. -/
def binaryAltOk (b : BuiltinFun) (a : Expr) : Bool :=
  isLitOrError a || (b == .EqualsData && isDataCtorApp a)

/-- Combined `Case` branch and scrutinee guard. Non-`.Lit` constructor arms require
    a 0-field scrutinee (`zeroFieldCaseScrut`), whereas all-`.Lit`/`.Error` arms are
    sound even on multi-field scrutinees. -/
def caseIntoArmsOk (Γ : List (VarId × Expr)) (scrut : Expr) (alts : List Expr)
    (altPred : Expr → Bool) : Bool :=
  !alts.isEmpty && alts.length ≤ 4 && alts.any (· != .Error) &&
  alts.all altPred &&
  (zeroFieldCaseScrut 64 Γ scrut alts || alts.all isLitOrError)

/-- Local rewrite pushing eligible unary or literal-operand binary builtins into `Case`. -/
def builtinIntoCaseRewrite (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin b) (.Case scrut alts)) (.Lit c) =>
    if isBinaryIntoCaseBuiltin b && caseIntoArmsOk Γ scrut alts (binaryAltOk b) then
      .Case scrut (alts.map fun a =>
        if a == .Error then .Error else .App (.App (.Builtin b) a) (.Lit c))
    else expression
  | .App (.App (.Builtin b) (.Lit c)) (.Case scrut alts) =>
    if isBinaryIntoCaseBuiltin b && caseIntoArmsOk Γ scrut alts (binaryAltOk b) then
      .Case scrut (alts.map fun a =>
        if a == .Error then .Error else .App (.App (.Builtin b) (.Lit c)) a)
    else expression
  | .App fn (.Case scrut alts) =>
    match directBuiltinFun? fn with
    | some b =>
      if isUnaryFinalBuiltin fn b && caseIntoArmsOk Γ scrut alts (unaryAltOk b) then
        .Case scrut (alts.map fun a => if a == .Error then .Error else .App fn a)
      else expression
    | none => expression
  | _ => expression

set_option linter.unusedVariables false in
mutual
  /-- Bottom-up `BuiltinIntoCase` walk tracking dominating `Γ` and clearing shadowed
      binders on every `.Lam`, `.Fix`, and `.Let` binder. -/
  def builtinIntoCaseWalk (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (builtinIntoCaseWalk (envCleared binder Γ) body)
    | .Fix binder body =>
      .Fix binder (builtinIntoCaseWalk (envCleared binder Γ) body)
    | .App function argument =>
      builtinIntoCaseRewrite Γ
        (.App (builtinIntoCaseWalk Γ function) (builtinIntoCaseWalk Γ argument))
    | .Force body => .Force (builtinIntoCaseWalk Γ body)
    | .Delay body => .Delay (builtinIntoCaseWalk Γ body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => builtinIntoCaseWalk Γ field)
    | .Let bindings body =>
      let (bindings', Γ') := builtinIntoCaseBinds Γ bindings
      .Let bindings' (builtinIntoCaseWalk Γ' body)
    | .Case scrutinee alternatives =>
      let scrutinee' := builtinIntoCaseWalk Γ scrutinee
      let alternatives' := alternatives.attach.map fun ⟨alt, _⟩ => builtinIntoCaseWalk Γ alt
      .Case scrutinee' alternatives'
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)

  def builtinIntoCaseBinds (Γ : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], Γ)
    | (binder, rhs, erased) :: rest =>
      let rhs' := builtinIntoCaseWalk Γ rhs
      let (rest', Γ') := builtinIntoCaseBinds ((binder, rhs') :: envCleared binder Γ) rest
      ((binder, rhs', erased) :: rest', Γ')
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.BuiltinIntoCase

namespace Moist.MIR.Advanced

/-- Core `BuiltinIntoCase` walk without initial binder freshening.
    Protected by explicit `envCleared` shadowing guards. -/
def pushBuiltinIntoCaseCore (expression : Expr) : Expr :=
  BuiltinIntoCase.builtinIntoCaseWalk [] expression

/-- Pass W2-M25: Push unary eliminators and literal-operand binary builtins into `Case`.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def pushBuiltinIntoCase (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (BuiltinIntoCase.builtinIntoCaseWalk [] unique)
  else unique

end Moist.MIR.Advanced
