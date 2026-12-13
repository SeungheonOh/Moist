import Moist.MIR.Optimize.Advanced.Shapes

namespace Moist.MIR.Advanced.DataIdentity

open Moist.Plutus.Term

/-! # Pass M26: Data & Identity Simplifications (`simplifyDataIdentity`)

Bottom-up algebraic and identity simplifications on `Data`, `ByteString`, `String`,
and empty Data-list constructors under dominating shape facts `Γ`:

1. `equalsData (bData a) (bData b) ⟶ equalsByteString a b` when both `a` and `b`
   satisfy `boundedByteString 64 Γ` (`size ≤ 65536` under Variant E).
2. `equalsData a b ⟶ false` when `pureDataKind Γ a = some ka`,
   `pureDataKind Γ b = some kb`, and `ka != kb`.
3. Reflexive `.Var` comparisons (`x == y`) for `equalsData` (`knownData`),
   `equalsByteString`/`lessThanByteString`/`lessThanEqualsByteString`
   (`boundedByteString`), and `equalsString` (`knownString`).
4. `Case (UnConstrData (ConstrData (Lit Integer k) fields)) [.Lam t (.Lam f body)]`
   (and when the argument to `UnConstrData` is `.Var v` bound in `Γ` to such a
   `ConstrData` with literal or variable `fields`) ⟶
   `.Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false), (f, fields, false)] body`
   when `word64Ok k`, `fields` is pure/known `Data` list, and `t` is not captured.
5. `MkNilData u` / `MkNilPairData u` ⟶ empty `ConstList` literal when
   `isPure u && knownUnit 64 Γ u`.
-/

abbrev knownInteger := Moist.MIR.Advanced.knownInteger
abbrev knownDataList := Moist.MIR.Advanced.knownDataList
abbrev knownPairDataList := Moist.MIR.Advanced.knownPairDataList
abbrev isDataConst := Moist.MIR.Advanced.isDataConst
abbrev isPairDataConst := Moist.MIR.Advanced.isPairDataConst

/-- Builtins whose successful result is always a `String`. -/
def stringBuiltin : BuiltinFun → Bool
  | .AppendString | .DecodeUtf8 => true
  | _ => false

/-- Values known to evaluate (when halting) to a `String` constant. -/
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

/-- Builtins whose successful result is always a `ByteString`. -/
def byteStringBuiltin : BuiltinFun → Bool
  | .AppendByteString | .SliceByteString | .ConsByteString | .EncodeUtf8
  | .UnBData | .SerializeData | .IntegerToByteString
  | .AndByteString | .OrByteString | .XorByteString | .ComplementByteString
  | .WriteBits | .ReplicateByte | .ShiftByteString | .RotateByteString
  | .Sha2_256 | .Sha3_256 | .Blake2b_224 | .Blake2b_256 | .Keccak_256 | .Ripemd_160
  | .Bls12_381_G1_compress | .Bls12_381_G2_compress => true
  | _ => false

/-- Values known to evaluate (when halting) to a `ByteString` constant. -/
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

/-- Builtins whose successful result is provably a `ByteString` with size
    `≤ 65536` (`maxBoundByteString`) in every semantics variant. -/
def boundedByteStringBuiltin : BuiltinFun → Bool
  | .ReplicateByte | .SliceByteString
  | .AndByteString | .OrByteString | .XorByteString | .ComplementByteString => true
  | _ => false

/-- ByteStrings proven to satisfy `size ≤ 65536` (`maxBoundByteString`) in every
    semantics variant. `UnBData` and uninterpreted opaque crypto builtins are
    intentionally excluded so `cByteStringOk` in Variant E is never violated. -/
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
        remaining.head == .argV && remaining.isFinal && boundedByteStringBuiltin builtin)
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
    | _ => false

/-- Builtins whose successful result is always a `Data` constant. -/
def dataBuiltin : BuiltinFun → Bool
  | .ConstrData | .IData | .BData | .ListData | .MapData | .ValueData => true
  | _ => false

/-- Values known to evaluate (when halting) to a `Pair (Data, Data)` constant. -/
def knownDataPair : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Pair (.Data _, .Data _), _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownDataPair fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match head with
      | .Force (.Builtin .HeadList) => knownPairDataList fuel environment argument
      | _ =>
        (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
          remaining.head == .argV && remaining.isFinal && builtin == .MkPairData
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownDataPair fuel environment)
    | _ => false

/-- Values known to evaluate (when halting) to a `Data` constant. -/
def knownData : Nat → List (VarId × Expr) → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Data _, _) => true
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).any
        (fun entry => knownData fuel environment entry.2)
    | .App function argument =>
      let head := resolveHead fuel environment function
      match head with
      | .Force (.Force (.Builtin .FstPair))
      | .Force (.Force (.Builtin .SndPair)) => knownDataPair fuel environment argument
      | .Force (.Builtin .HeadList) => knownDataList fuel environment argument
      | _ =>
        (builtinProtocolAfterSuccess head).any fun (builtin, remaining) =>
          remaining.head == .argV && remaining.isFinal && dataBuiltin builtin
    | .Case _ alternatives =>
      !alternatives.isEmpty && alternatives.all (knownData fuel environment)
    | _ => false

/-- Classification of top-level `Data` constructors. -/
inductive DataKind where
  | i
  | b
  | list
  | map
  | constr (tag : Int)
deriving DecidableEq, BEq, Repr

/-- Extract the `DataKind` of a `Data` constant. -/
def dataTagKind : Moist.Plutus.Data → DataKind
  | .I _ => .i
  | .B _ => .b
  | .List _ => .list
  | .Map _ => .map
  | .Constr tag _ => .constr tag

/-- Post-success `DataKind` classification, looking through `.Var` bindings in `Γ`. -/
def dataKind : Nat → List (VarId × Expr) → Expr → Option DataKind
  | 0, _, _ => none
  | fuel + 1, environment, expression =>
    match expression with
    | .Lit (.Data d, .AtomicType .TypeData) => some (dataTagKind d)
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).bind fun entry =>
        dataKind fuel environment entry.2
    | .App (.Builtin .IData) _ => some .i
    | .App (.Builtin .BData) _ => some .b
    | .App (.Builtin .ListData) _ => some .list
    | .App (.Builtin .MapData) _ => some .map
    | .App (.App (.Builtin .ConstrData) (.Lit (.Integer tag, .AtomicType .TypeInteger))) _ =>
      if Moist.CEK.word64Ok tag then some (.constr tag) else none
    | _ => none

/-- Pure, halting, trace-free `DataKind` classification under `Γ`. -/
def pureDataKind (environment : List (VarId × Expr)) : Expr → Option DataKind
  | .Lit (.Data d, .AtomicType .TypeData) => some (dataTagKind d)
  | .Var binder => dataKind 64 environment (.Var binder)
  | .App (.Builtin .IData) x =>
    if isPure x && knownInteger 64 environment x then some .i else none
  | .App (.Builtin .BData) x =>
    if isPure x && knownByteString 64 environment x then some .b else none
  | .App (.Builtin .ListData) xs =>
    if isPure xs && knownDataList 64 environment xs then some .list else none
  | .App (.Builtin .MapData) ps =>
    if isPure ps && knownPairDataList 64 environment ps then some .map else none
  | .App (.App (.Builtin .ConstrData) (.Lit (.Integer tag, .AtomicType .TypeInteger))) fs =>
    if Moist.CEK.word64Ok tag && isPure fs && knownDataList 64 environment fs then
      some (.constr tag)
    else none
  | _ => none

mutual
  /-- Conservative check that an expression contains no binder matching `x`. -/
  def avoidsBinder (x : VarId) : Expr → Bool
    | .Var _ | .Lit _ | .Builtin _ | .Error => true
    | .Lam y b | .Fix y b => !(y == x) && avoidsBinder x b
    | .App f a => avoidsBinder x f && avoidsBinder x a
    | .Force e | .Delay e => avoidsBinder x e
    | .Constr _ es => avoidsBinderList x es
    | .Case s alts => avoidsBinder x s && avoidsBinderList x alts
    | .Let bs body => avoidsBinderBinds x bs && avoidsBinder x body
  termination_by e => sizeOf e

  def avoidsBinderList (x : VarId) : List Expr → Bool
    | [] => true
    | e :: rest => avoidsBinder x e && avoidsBinderList x rest
  termination_by es => sizeOf es

  def avoidsBinderBinds (x : VarId) : List (VarId × Expr × Bool) → Bool
    | [] => true
    | (y, rhs, _) :: rest => !(y == x) && avoidsBinder x rhs && avoidsBinderBinds x rest
  termination_by bs => sizeOf bs
end

/-- Resolve a `.Var` through `Γ` to a `ConstrData` application with an integer literal tag. -/
def resolveConstrArg : Nat → List (VarId × Expr) → Expr → Option (Int × Expr)
  | 0, _, _ => none
  | fuel + 1, environment, expression =>
    match expression with
    | .Var binder =>
      (environment.find? (fun entry => entry.1 == binder)).bind fun entry =>
        resolveConstrArg fuel environment entry.2
    | .App (.App (.Builtin .ConstrData) (.Lit (.Integer k, .AtomicType .TypeInteger))) fields =>
      some (k, fields)
    | _ => none

/-- Literals of type `list data` or variables (atoms safe in scope). -/
def isPureAtomOrDataLit : Expr → Bool
  | .Var _ => true
  | .Lit (.ConstList elementType items, _) =>
    decide (elementType = dataType) && items.all isDataConst
  | _ => false

/-- Rules 1 & 2: `equalsData (bData a) (bData b) ⟶ equalsByteString a b` on bounded
    ByteStrings, and disjoint `pureDataKind` operands in `equalsData a b ⟶ false`. -/
def equalsDataRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin .EqualsData) (.App (.Builtin .BData) a)) (.App (.Builtin .BData) b) =>
    if boundedByteString 64 environment a && boundedByteString 64 environment b then
      .App (.App (.Builtin .EqualsByteString) a) b
    else expression
  | .App (.App (.Builtin .EqualsData) a) b =>
    match pureDataKind environment a, pureDataKind environment b with
    | some ka, some kb =>
      if ka != kb then .Lit (.Bool false, .AtomicType .TypeBool) else expression
    | _, _ => expression
  | _ => expression

/-- Rule 3: Reflexive `.Var` comparisons (`x == y`) for `EqualsData`,
    `EqualsByteString`, `LessThanByteString`, `LessThanEqualsByteString`, and
    `EqualsString`. -/
def reflexiveVarRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.App (.Builtin builtin) (.Var left)) (.Var right) =>
    if left == right then
      match builtin with
      | .EqualsData =>
        if knownData 64 environment (.Var left) then
          .Lit (.Bool true, .AtomicType .TypeBool)
        else expression
      | .EqualsByteString | .LessThanByteString | .LessThanEqualsByteString =>
        if boundedByteString 64 environment (.Var left) then
          .Lit (.Bool (builtin != .LessThanByteString), .AtomicType .TypeBool)
        else expression
      | .EqualsString =>
        if knownString 64 environment (.Var left) then
          .Lit (.Bool true, .AtomicType .TypeBool)
        else expression
      | _ => expression
    else expression
  | _ => expression

/-- Rule 4: `Case (UnConstrData (ConstrData k fields)) [.Lam t (.Lam f body)]`
    ⟶ `.Let [(t, k, false), (f, fields, false)] body`, for direct `ConstrData`
    or a `.Var` bound in `Γ` to `ConstrData` with an atom/literal `fields`. -/
def unConstrCaseRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .Case (.App (.Builtin .UnConstrData) arg) [.Lam t (.Lam f body)] =>
    match arg with
    | .App (.App (.Builtin .ConstrData) (.Lit (.Integer k, .AtomicType .TypeInteger))) fields =>
      if Moist.CEK.word64Ok k && isPure fields && knownDataList 64 environment fields &&
          !(freeVars fields).contains t && avoidsBinder t fields then
        .Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false), (f, fields, false)] body
      else expression
    | .Var _ =>
      match resolveConstrArg 64 environment arg with
      | some (k, fields) =>
        if Moist.CEK.word64Ok k && isPureAtomOrDataLit fields &&
            !(freeVars fields).contains t && avoidsBinder t fields then
          .Let [(t, .Lit (.Integer k, .AtomicType .TypeInteger), false), (f, fields, false)] body
        else expression
      | none => expression
    | _ => expression
  | _ => expression

/-- Rule 5: `MkNilData u` / `MkNilPairData u` ⟶ empty `ConstList` literal when
    `isPure u && knownUnit 64 Γ u`. -/
def mkNilRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  match expression with
  | .App (.Builtin .MkNilData) u =>
    if isPure u && knownUnit 64 environment u then
      .Lit (.ConstList (.AtomicType .TypeData) [], .TypeOperator (.TypeList (.AtomicType .TypeData)))
    else expression
  | .App (.Builtin .MkNilPairData) u =>
    if isPure u && knownUnit 64 environment u then
      .Lit
        (.ConstList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData))) [],
         .TypeOperator (.TypeList (.TypeOperator (.TypePair (.AtomicType .TypeData) (.AtomicType .TypeData)))))
    else expression
  | _ => expression

/-- Combined local Data & Identity rewrite applied bottom-up under `Γ`. -/
def dataIdentityRewrite (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
  mkNilRewrite environment
    (unConstrCaseRewrite environment
      (reflexiveVarRewrite environment
        (equalsDataRewrite environment expression)))

mutual
  /-- Bottom-up Data & Identity simplification tracking dominating bindings. -/
  def dataIdentityWalk (environment : List (VarId × Expr)) (expression : Expr) : Expr :=
    match expression with
    | .Let bindings body =>
      let processed := dataIdentityBindings environment bindings
      let body' := dataIdentityWalk processed.2 body
      if processed.1.isEmpty then body' else .Let processed.1 body'
    | .Lam binder body => .Lam binder (dataIdentityWalk environment body)
    | .Fix binder body => .Fix binder (dataIdentityWalk environment body)
    | .App function argument =>
      dataIdentityRewrite environment
        (.App (dataIdentityWalk environment function) (dataIdentityWalk environment argument))
    | .Force body => .Force (dataIdentityWalk environment body)
    | .Delay body => .Delay (dataIdentityWalk environment body)
    | .Constr tag fields =>
      .Constr tag (fields.attach.map fun ⟨field, _⟩ => dataIdentityWalk environment field)
    | .Case scrutinee alternatives =>
      dataIdentityRewrite environment
        (.Case (dataIdentityWalk environment scrutinee)
          (alternatives.attach.map fun ⟨alternative, _⟩ => dataIdentityWalk environment alternative))
    | .Var _ | .Lit _ | .Builtin _ | .Error => expression
  termination_by exprSize expression
  decreasing_by
    all_goals first
      | (simp only [exprSize]; omega)
      | (simp only [exprSize]; have := exprSize_pos body; omega)
      | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)

  /-- Simplify a telescope of `let` bindings left-to-right, extending the fact environment. -/
  def dataIdentityBindings (available : List (VarId × Expr)) :
      List (VarId × Expr × Bool) → List (VarId × Expr × Bool) × List (VarId × Expr)
    | [] => ([], available)
    | (binder, rhs, erased) :: rest =>
      let rhs' := dataIdentityWalk available rhs
      let processed := dataIdentityBindings ((binder, rhs') :: available) rest
      ((binder, rhs', erased) :: processed.1, processed.2)
  termination_by bindings => exprSizeBinds bindings + 1
  decreasing_by
    all_goals first
      | (simp only [exprSizeBinds]; omega)
      | (simp only [exprSizeBinds]; have := exprSize_pos rhs; omega)
end

end Moist.MIR.Advanced.DataIdentity

namespace Moist.MIR.Advanced

/-- Pass M26: Data & identity simplifications.
    Establishes unique lexical binders and verifies well-scopedness before rewriting. -/
def simplifyDataIdentity (expression : Expr) : Expr :=
  let unique := uniqueOptimizationBinders expression
  if wellScoped unique then
    uniqueOptimizationBinders (DataIdentity.dataIdentityWalk [] unique)
  else unique

end Moist.MIR.Advanced
