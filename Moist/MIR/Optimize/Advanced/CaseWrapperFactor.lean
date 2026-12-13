import Moist.MIR.Optimize.Advanced.EqualArmsAlgebra

namespace Moist.MIR.Advanced.CaseWrapperFactor

open Moist.Plutus.Term
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess knownBoolean knownInteger
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.EqualArmsAlgebra (knownUnit)

/-! # Pass W2-M24: Case Wrapper Factoring (`factorCaseWrappers`)

Factors identical outer wrappers out of `Case` alternatives on zero-field
scrutinees (`knownUnit`, `knownBoolean`, `knownInteger`) under dominating `Γ`
(after `uniqueOptimizationBinders` + `wellScoped`):

1. **Unary final builtin wrapper**:
   Every non-`.Error` alt is `.App fn arg_i` with identical `fn`
   (`nonPassthroughFinalBuiltin fn`) and `noIntoCasePingPong fn unwrappedArgs`
   ⟶ `.App fn (.Case scrut unwrappedAlts)`.

2. **Unary `.Constr` wrapper**:
   Every non-`.Error` alt is `.Constr tag [arg_i]` with identical `tag` and
   arity `1`, and `notAllLits unwrappedArgs`
   ⟶ `.Constr tag [.Case scrut unwrappedAlts]`.

3. **Binary builtin wrapper with identical pure atom arg**:
   Every non-`.Error` alt is `.App (.App fn fixed) arg_i` (or
   `.App (.App fn arg_i) fixed`) with identical `fn`
   (`nonPassthroughBinaryBuiltin fn`), identical pure atom `fixed`
   (`.Lit _` or `.Var _`), and `noIntoCasePingPong fn unwrappedArgs`
   ⟶ `.App (.App fn fixed) (.Case scrut unwrappedAlts)` (or
   `.App (.App fn (.Case scrut unwrappedAlts)) fixed`).
-/

/-- Remove shadowed entries for `binder` from `Γ`. -/
def envCleared (binder : VarId) (Γ : List (VarId × Expr)) : List (VarId × Expr) :=
  Γ.filter fun entry => !(entry.1 == binder)

/-- Zero-field scrutinee guard ensuring `Case` never pushes `fields.map Frame.applyArg`
    onto the CEK stack and respects constructor branch-count limits. -/
def zeroFieldCaseScrut (fuel : Nat) (Γ : List (VarId × Expr)) (scrut : Expr)
    (alts : List Expr) : Bool :=
  (knownUnit fuel Γ scrut && alts.length ≤ 1) ||
  (knownBoolean fuel Γ scrut && alts.length ≤ 2) ||
  knownInteger fuel Γ scrut

/-- Builtins that pass values through or emit traces are never factored out of `Case`. -/
def isPassthroughOrTraceBuiltin : BuiltinFun → Bool
  | .IfThenElse | .ChooseList | .ChooseData | .ChooseUnit | .Trace => true
  | _ => false

/-- Extract `BuiltinFun` from direct `.Builtin`, `.Force (.Builtin _)`, or
    `.Force (.Force (.Builtin _))` nodes (no arbitrary expressions). -/
def directBuiltinFun? : Expr → Option BuiltinFun
  | .Builtin b => some b
  | .Force (.Builtin b) => some b
  | .Force (.Force (.Builtin b)) => some b
  | _ => none

/-- Direct builtin head expecting a single final `.argV` (non-passthrough, non-trace). -/
def nonPassthroughFinalBuiltin (fn : Expr) : Bool :=
  match directBuiltinFun? fn with
  | some b =>
    !isPassthroughOrTraceBuiltin b &&
      (builtinProtocolAfterSuccess fn).any fun (b', rem) =>
        b' == b && rem.head == .argV && rem.isFinal
  | none => false

/-- Direct builtin head expecting two `.argV`s (non-passthrough, non-trace). -/
def nonPassthroughBinaryBuiltin (fn : Expr) : Bool :=
  match directBuiltinFun? fn with
  | some b =>
    !isPassthroughOrTraceBuiltin b &&
      (builtinProtocolAfterSuccess fn).any fun (b', rem) =>
        b' == b && match rem with
        | .more .argV (.one .argV) => true
        | _ => false
  | none => false

/-- Pure atom (`.Lit _` or `.Var _`), safe to evaluate before `scrut` since `Case`
    peels 0 binders on zero-field scrutinees. -/
def isPureAtom : Expr → Bool
  | .Lit _ | .Var _ => true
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

/-- Exact inverse/Data constructor cases handled by `W2-M25` (`BuiltinIntoCase`),
    so `W2-M24` and `W2-M25` never oscillate in `preLower`'s `go 4` loop. -/
def isMatchingCtorFor (fn a : Expr) : Bool :=
  match directBuiltinFun? fn with
  | some .UnIData => isIDataApp a
  | some .UnBData => isBDataApp a
  | some .UnListData => isListDataApp a
  | some .UnMapData => isMapDataApp a
  | some .UnConstrData => isConstrDataApp a
  | some .EqualsData => isDataCtorApp a
  | some .LengthOfByteString | some .ComplementByteString
  | some .CountSetBits | some .FindFirstSetBit | some .DecodeUtf8 =>
    isReplicateByteApp a || isEncodeUtf8App a
  | some .LengthOfArray => isListToArrayApp a
  | some .NullList | some .HeadList | some .TailList => isListCtorApp a
  | some .FstPair | some .SndPair => isMkPairDataApp a
  | some .SerializeData => isDataCtorApp a || isValueDataApp a
  | some .UnValueData => isValueDataApp a
  | _ => false

/-- Forbid factoring when every non-`.Error` unwrapped alt is `.Lit _` or a
    matching inverse/Data constructor handled by `BuiltinIntoCase`. -/
def noIntoCasePingPong (fn : Expr) (unwrappedAlts : List Expr) : Bool :=
  unwrappedAlts.any fun a =>
    !(a matches .Error || a matches .Lit _ || isMatchingCtorFor fn a)

/-- Forbid factoring when every non-`.Error` unwrapped alt is `.Lit _`. -/
def notAllLits (unwrappedAlts : List Expr) : Bool :=
  unwrappedAlts.any fun a => !(a matches .Error || a matches .Lit _)

/-- First non-`.Error` alternative in a `Case` arm list. -/
def findFirstNonError : List Expr → Option Expr
  | [] => none
  | a :: rest => if a == .Error then findFirstNonError rest else some a

/-- Unwrap `.App fn arg` from every non-`.Error` arm when `fn' == fn`. -/
def unwrapUnaryAppAlts (fn : Expr) : List Expr → Option (List Expr)
  | [] => some []
  | a :: rest =>
    if a == .Error then
      (unwrapUnaryAppAlts fn rest).map (.Error :: ·)
    else
      match a with
      | .App fn' arg =>
        if fn' == fn then
          (unwrapUnaryAppAlts fn rest).map (arg :: ·)
        else none
      | _ => none

/-- Unwrap `.Constr tag [arg]` from every non-`.Error` arm when `tag' == tag`. -/
def unwrapUnaryConstrAlts (tag : Nat) : List Expr → Option (List Expr)
  | [] => some []
  | a :: rest =>
    if a == .Error then
      (unwrapUnaryConstrAlts tag rest).map (.Error :: ·)
    else
      match a with
      | .Constr tag' [arg] =>
        if tag' == tag then
          (unwrapUnaryConstrAlts tag rest).map (arg :: ·)
        else none
      | _ => none

/-- Unwrap `.App (.App fn fixed) arg` from every non-`.Error` arm. -/
def unwrapBinaryLeftAlts (fn fixed : Expr) : List Expr → Option (List Expr)
  | [] => some []
  | a :: rest =>
    if a == .Error then
      (unwrapBinaryLeftAlts fn fixed rest).map (.Error :: ·)
    else
      match a with
      | .App (.App fn' fixed') arg =>
        if fn' == fn && alphaEq fixed' fixed then
          (unwrapBinaryLeftAlts fn fixed rest).map (arg :: ·)
        else none
      | _ => none

/-- Unwrap `.App (.App fn arg) fixed` from every non-`.Error` arm. -/
def unwrapBinaryRightAlts (fn fixed : Expr) : List Expr → Option (List Expr)
  | [] => some []
  | a :: rest =>
    if a == .Error then
      (unwrapBinaryRightAlts fn fixed rest).map (.Error :: ·)
    else
      match a with
      | .App (.App fn' arg) fixed' =>
        if fn' == fn && alphaEq fixed' fixed then
          (unwrapBinaryRightAlts fn fixed rest).map (arg :: ·)
        else none
      | _ => none

/-- Factored outer wrapper shape around an inner `.Case scrut alts'`. -/
inductive WrapperKind where
  | unaryApp (fn : Expr)
  | unaryConstr (tag : Nat)
  | binaryLeft (fn fixed : Expr)
  | binaryRight (fn fixed : Expr)

def applyWrapper (w : WrapperKind) (inner : Expr) : Expr :=
  match w with
  | .unaryApp fn => .App fn inner
  | .unaryConstr tag => .Constr tag [inner]
  | .binaryLeft fn fixed => .App (.App fn fixed) inner
  | .binaryRight fn fixed => .App (.App fn inner) fixed

/-- Try one step of wrapper factoring on `.Case scrut alts` (caller ensures guards). -/
def caseWrapperStep (alts : List Expr) : Option (WrapperKind × List Expr) :=
  match findFirstNonError alts with
  | some (.App fn _) =>
    if nonPassthroughFinalBuiltin fn then
      match unwrapUnaryAppAlts fn alts with
      | some unwrapped =>
        if noIntoCasePingPong fn unwrapped then
          some (.unaryApp fn, unwrapped)
        else none
      | none => none
    else
      match findFirstNonError alts with
      | some (.App (.App fn fixed) arg) =>
        if nonPassthroughBinaryBuiltin fn then
          let leftTry :=
            if isPureAtom fixed then
              match unwrapBinaryLeftAlts fn fixed alts with
              | some unwrapped =>
                if noIntoCasePingPong fn unwrapped then
                  some (.binaryLeft fn fixed, unwrapped)
                else none
              | none => none
            else none
          match leftTry with
          | some res => some res
          | none =>
            if isPureAtom arg then
              match unwrapBinaryRightAlts fn arg alts with
              | some unwrapped =>
                if noIntoCasePingPong fn unwrapped then
                  some (.binaryRight fn arg, unwrapped)
                else none
              | none => none
            else none
        else none
      | _ => none
  | some (.Constr tag [_]) =>
    match unwrapUnaryConstrAlts tag alts with
    | some unwrapped =>
      if notAllLits unwrapped then
        some (.unaryConstr tag, unwrapped)
      else none
    | none => none
  | _ => none

/-- Iteratively factor outer wrappers from `Case` alternatives up to `fuel` layers. -/
def factorCaseLoop (Γ : List (VarId × Expr)) (scrut : Expr) :
    Nat → List Expr → Expr
  | 0, alts => .Case scrut alts
  | fuel + 1, alts =>
    if alts.length ≥ 2 && alts.any (· != .Error) && zeroFieldCaseScrut 64 Γ scrut alts then
      match caseWrapperStep alts with
      | some (w, unwrapped) =>
        applyWrapper w (factorCaseLoop Γ scrut fuel unwrapped)
      | none => .Case scrut alts
    else .Case scrut alts

/-- Local rewrite on `.Case scrut alts`. -/
def caseWrapperRewrite (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Case scrut alts => factorCaseLoop Γ scrut (exprSizeList alts) alts
  | _ => expression

set_option linter.unusedVariables false in
mutual
  /-- Bottom-up `Case` wrapper factoring tracking dominating `Γ` and clearing shadowed
      binders on every `.Lam`, `.Fix`, and `.Let` binder. -/
  def caseWrapperFactorWalk (Γ : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
    | .Lam binder body =>
      .Lam binder (caseWrapperFactorWalk (envCleared binder Γ) body)
    | .Fix binder body =>
      .Fix binder (caseWrapperFactorWalk (envCleared binder Γ) body)
    | .App function argument =>
      .App (caseWrapperFactorWalk Γ function) (caseWrapperFactorWalk Γ argument)
    | .Force body => .Force (caseWrapperFactorWalk Γ body)
    | .Delay body => .Delay (caseWrapperFactorWalk Γ body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => caseWrapperFactorWalk Γ field)
    | .Let bindings body =>
      let (bindings', Γ') := caseWrapperFactorBinds Γ bindings
      .Let bindings' (caseWrapperFactorWalk Γ' body)
    | .Case scrutinee alternatives =>
      let scrutinee' := caseWrapperFactorWalk Γ scrutinee
      let alternatives' := alternatives.attach.map fun ⟨alt, _⟩ => caseWrapperFactorWalk Γ alt
      caseWrapperRewrite Γ (.Case scrutinee' alternatives')
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)

  def caseWrapperFactorBinds (Γ : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], Γ)
    | (binder, rhs, erased) :: rest =>
      let rhs' := caseWrapperFactorWalk Γ rhs
      let (rest', Γ') := caseWrapperFactorBinds ((binder, rhs') :: envCleared binder Γ) rest
      ((binder, rhs', erased) :: rest', Γ')
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.CaseWrapperFactor

namespace Moist.MIR.Advanced

/-- Core `Case` wrapper factoring walk without initial binder freshening.
    Protected by explicit `envCleared` shadowing guards. -/
def factorCaseWrappersCore (expression : Expr) : Expr :=
  CaseWrapperFactor.caseWrapperFactorWalk [] expression

/-- Pass W2-M24: Case Wrapper Factoring (`factorCaseWrappers`).
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def factorCaseWrappers (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (CaseWrapperFactor.caseWrapperFactorWalk [] unique)
  else unique

end Moist.MIR.Advanced
