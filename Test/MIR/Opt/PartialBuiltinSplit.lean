import Test.MIR.Opt.Soundness
import Moist.MIR.Compile
import Moist.MIR.Optimize.Advanced.PartialBuiltinSplit
import Moist.MIR.Optimize.Advanced.TagChains

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.PartialBuiltinSplit

open Moist.MIR Moist.Plutus.Term Test.MIR Test.Framework

private def datum := sourceVar 950
private def pair := sourceVar 951
private def eq := sourceVar 952
private def eqInner := sourceVar 953
private def probe := sourceVar 954

private def trace (message : String) (body : Expr) : Expr :=
  .App (.App (.Force (.Builtin .Trace)) (.Lit (.String message, .AtomicType .TypeString))) body

private def unitLit : Expr := .Lit (.Unit, .AtomicType .TypeUnit)

private def fstPair (e : Expr) : Expr :=
  .App (.Force (.Force (.Builtin .FstPair))) e

private def unConstrData (e : Expr) : Expr :=
  .App (.Builtin .UnConstrData) e

private def unIData (e : Expr) : Expr :=
  .App (.Builtin .UnIData) e

private def unBData (e : Expr) : Expr :=
  .App (.Builtin .UnBData) e

private def requireTerm (result : Except String Term) : IO Term :=
  match result with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def nativeObserve (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def compareWithInputs (label : String) (script : Expr) (inputs : List Expr) : IO Unit := do
  let rawTerm ← requireTerm (lowerExpr script)
  let splitExpr := Advanced.splitPartialBuiltins script
  let splitTerm ← requireTerm (lowerExpr splitExpr)
  let chainExpr := Advanced.caseTagChains splitExpr
  let chainTerm ← requireTerm (lowerExpr chainExpr)
  for (input, index) in inputs.zipIdx do
    let inputTerm ← requireTerm (lowerExpr input)
    let origApplied := Term.Apply rawTerm inputTerm
    let expectedNative ← nativeObserve origApplied
    let expectedTrace ← Soundness.tracedObservation (liftUPLC origApplied)
    for (name, candidate) in [("split", splitTerm), ("split+tagChains", chainTerm)] do
      let candApplied := Term.Apply candidate inputTerm
      checkEq s!"{label}/{index}/{name}/native" (← nativeObserve candApplied) expectedNative
      check s!"{label}/{index}/{name}/trace"
        ((← Soundness.tracedObservation (liftUPLC candApplied)) == expectedTrace)

private def compareClosed (label : String) (expression : Expr) : IO Unit := do
  let rawTerm ← requireTerm (lowerExpr expression)
  let splitExpr := Advanced.splitPartialBuiltins expression
  let splitTerm ← requireTerm (lowerExpr splitExpr)
  let expectedNative ← nativeObserve rawTerm
  let expectedTrace ← Soundness.tracedObservation expression
  checkEq s!"{label}/native" (← nativeObserve splitTerm) expectedNative
  check s!"{label}/trace" ((← Soundness.tracedObservation splitExpr) == expectedTrace)

private partial def hasBuiltin (target : BuiltinFun) : Expr → Bool
  | .Builtin b => b == target
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => hasBuiltin target body
  | .App fn arg => hasBuiltin target fn || hasBuiltin target arg
  | .Constr _ fields => fields.any (hasBuiltin target)
  | .Case scrut alts => hasBuiltin target scrut || alts.any (hasBuiltin target)
  | .Let binds body => binds.any (fun (_, rhs, _) => hasBuiltin target rhs) || hasBuiltin target body
  | _ => false

private partial def countCases : Expr → Nat
  | .Case scrut alts =>
    1 + countCases scrut + alts.foldl (fun acc alt => acc + countCases alt) 0
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countCases body
  | .App fn arg => countCases fn + countCases arg
  | .Constr _ fields => fields.foldl (fun acc f => acc + countCases f) 0
  | .Let binds body => binds.foldl (fun acc (_, rhs, _) => acc + countCases rhs) (countCases body)
  | _ => 0

private partial def countLets : Expr → Nat
  | .Let binds body =>
    binds.length + binds.foldl (fun acc (_, rhs, _) => acc + countLets rhs) (countLets body)
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countLets body
  | .App fn arg => countLets fn + countLets arg
  | .Constr _ fields => fields.foldl (fun acc f => acc + countLets f) 0
  | .Case scrut alts =>
    alts.foldl (fun acc alt => acc + countLets alt) (countLets scrut)
  | _ => 0

private def constructors : List Expr :=
  [ .Lit (.Data (.Constr 0 []), .AtomicType .TypeData),
    .Lit (.Data (.Constr 1 [.I 42]), .AtomicType .TypeData),
    .Lit (.Data (.Constr 2 [.B ⟨#[1, 2]⟩]), .AtomicType .TypeData),
    .Lit (.Data (.I 7), .AtomicType .TypeData) ]

private def integers : List Expr :=
  [ .Lit (.Data (.I (-1)), .AtomicType .TypeData),
    .Lit (.Data (.I 0), .AtomicType .TypeData),
    .Lit (.Data (.I 1), .AtomicType .TypeData),
    .Lit (.Data (.I 5), .AtomicType .TypeData),
    .Lit (.Data (.Constr 0 []), .AtomicType .TypeData) ]

def tests : TestTree := suite "partial-builtin-split" do
  test "certifying_style_split_and_tag_chain_collapse" do
    -- Direct non-atomic tag inside `eq = equalsInteger (fstPair (unConstrData datum))`
    let certifyingDirect : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsInteger) (fstPair (unConstrData (.Var datum))), false)]
        (.Case (.App (.Var eq) (intLit 0))
          [.Case (.App (.Var eq) (intLit 1)) [.Error, unitLit], .Error]))
    let splitDirect := Advanced.splitPartialBuiltins certifyingDirect
    check "direct certifying splits out arg binding" (countLets splitDirect == 2)
    check "direct certifying split stays wellScoped" (wellScoped splitDirect)
    let collapsedDirect := Advanced.caseTagChains splitDirect
    check "direct certifying + caseTagChains eliminates equalsInteger"
      (!hasBuiltin .EqualsInteger collapsedDirect)
    checkEq "direct certifying + caseTagChains collapses to single Case"
      (countCases collapsedDirect) 1
    compareWithInputs "certifying_direct" certifyingDirect constructors

    -- Let-bound pair: `let pair = unConstrData datum in let eq = equalsInteger (fstPair pair) in ...`
    let certifyingLetPair : Expr := .Lam datum
      (.Let [(pair, unConstrData (.Var datum), false),
             (eq, .App (.Builtin .EqualsInteger) (fstPair (.Var pair)), false)]
        (.Case (.App (.Var eq) (intLit 0))
          [.Case (.App (.Var eq) (intLit 1))
            [.Error, trace "tag1" (intLit 10)], trace "tag0" (intLit 0)]))
    let splitPair := Advanced.splitPartialBuiltins certifyingLetPair
    check "let-pair certifying splits out arg binding" (countLets splitPair == 3)
    check "let-pair certifying split stays wellScoped" (wellScoped splitPair)
    let collapsedPair := Advanced.caseTagChains splitPair
    check "let-pair certifying + caseTagChains eliminates equalsInteger"
      (!hasBuiltin .EqualsInteger collapsedPair)
    checkEq "let-pair certifying + caseTagChains collapses to single Case"
      (countCases collapsedPair) 1
    compareWithInputs "certifying_let_pair" certifyingLetPair constructors

  test "supported_comparison_builtins_split_and_preserve_semantics" do
    let ltScript : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .LessThanInteger) (unIData (.Var datum)), false)]
        (.Case (.App (.Var eq) (intLit 1))
          [trace "ge1" (intLit 20), trace "lt1" (intLit 10)]))
    check "lessThanInteger splits" (countLets (Advanced.splitPartialBuiltins ltScript) == 2)
    compareWithInputs "less_than_integer" ltScript integers

    let leScript : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .LessThanEqualsInteger) (unIData (.Var datum)), false)]
        (.Case (.App (.Var eq) (intLit 0))
          [trace "gt0" (intLit 21), trace "le0" (intLit 11)]))
    check "lessThanEqualsInteger splits" (countLets (Advanced.splitPartialBuiltins leScript) == 2)
    compareWithInputs "less_than_equals_integer" leScript integers

    let eqBytesScript : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsByteString) (unBData (.Var datum)), false)]
        (.Case (.App (.Var eq) (.Lit (.ByteString ⟨#[1, 2]⟩, .AtomicType .TypeByteString)))
          [trace "miss" (intLit 0), trace "hit" (intLit 1)]))
    check "equalsByteString splits" (countLets (Advanced.splitPartialBuiltins eqBytesScript) == 2)
    compareWithInputs "equals_bytestring" eqBytesScript
      [ .Lit (.Data (.B ⟨#[1, 2]⟩), .AtomicType .TypeData),
        .Lit (.Data (.B ⟨#[3]⟩), .AtomicType .TypeData),
        .Lit (.Data (.I 1), .AtomicType .TypeData) ]

    let eqDataScript : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsData) (.App (.Builtin .IData) (unIData (.Var datum))), false)]
        (.Case (.App (.Var eq) (.Lit (.Data (.I 5), .AtomicType .TypeData)))
          [trace "not5" (intLit 0), trace "is5" (intLit 1)]))
    check "equalsData splits" (countLets (Advanced.splitPartialBuiltins eqDataScript) == 2)
    compareWithInputs "equals_data" eqDataScript integers

  test "negative_guards_do_not_split" do
    -- 1. Already-atomic argument (Var or Lit) is NOT split
    let atomicVar : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsInteger) (.Var datum), false)]
        (.Case (.App (.Var eq) (intLit 0)) [.Error, unitLit]))
    checkAlphaEq "atomic var arg not split"
      (Advanced.splitPartialBuiltins atomicVar) atomicVar

    let atomicLit : Expr :=
      .Let [(eq, .App (.Builtin .EqualsInteger) (intLit 1), false)]
        (.Case (.App (.Var eq) (intLit 1)) [.Error, unitLit])
    checkAlphaEq "atomic lit arg not split"
      (Advanced.splitPartialBuiltins atomicLit) atomicLit

    -- 2. Binder NOT used as a Case scrutinee is NOT split
    let notInCaseApp : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsInteger) (unIData (.Var datum)), false)]
        (.App (.Var eq) (intLit 0)))
    checkAlphaEq "binder applied outside Case not split"
      (Advanced.splitPartialBuiltins notInCaseApp) notInCaseApp

    let boundProbeNotDirectCase : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsInteger) (unIData (.Var datum)), false)]
        (.Let [(probe, .App (.Var eq) (intLit 0), false)]
          (.Case (.Var probe) [.Error, unitLit])))
    checkAlphaEq "binder not directly applied in Case scrutinee not split"
      (Advanced.splitPartialBuiltins boundProbeNotDirectCase) boundProbeNotDirectCase

    -- 3. Non-matching builtins (AddInteger, Trace) are NOT split
    let addPartial : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .AddInteger) (unIData (.Var datum)), false)]
        (.Case (.App (.Var eq) (intLit 1)) [intLit 0, intLit 1]))
    checkAlphaEq "addInteger partial not split"
      (Advanced.splitPartialBuiltins addPartial) addPartial

    let tracePartial : Expr := .Lam datum
      (.Let [(eq, .App (.Force (.Builtin .Trace))
               (.App (.Builtin .DecodeUtf8) (unBData (.Var datum))), false)]
        (.Case (.App (.Var eq) unitLit) [unitLit]))
    checkAlphaEq "trace partial not split"
      (Advanced.splitPartialBuiltins tracePartial) tracePartial

  test "evaluation_order_and_trace_preservation" do
    let tracedArg : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsInteger)
               (trace "eval-arg" (unIData (.Var datum))), false)]
        (.Case (.App (.Var eq) (intLit 0))
          [.Case (.App (.Var eq) (intLit 1))
            [trace "other" (intLit 9), trace "one" (intLit 1)],
           trace "zero" (intLit 0)]))
    compareWithInputs "traced_arg" tracedArg integers

    -- Effectful arg with non-Case use later: still preserves trace order
    let unusedCaseBranch : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsInteger)
               (trace "must-run-first" (unIData (.Var datum))), false)]
        (.Case (trace "scrut-second" (boolLit true))
          [.Case (.App (.Var eq) (intLit 0)) [intLit 0, intLit 1],
           trace "branch-third" (intLit 2)]))
    compareWithInputs "effect_order" unusedCaseBranch integers

  test "shadowing_freshness_and_nested_splitting" do
    -- Existing `.gen` binder with hint `"arg"` at a high uid, plus non-wellScoped shadowing
    let existingGenArg : VarId := { uid := 500, origin := .gen, hint := "arg" }
    let shadowed : Expr := .Let
      [(existingGenArg, .Lit (.Data (.I 1), .AtomicType .TypeData), false),
       (eq, .App (.Builtin .EqualsInteger) (unIData (.Var existingGenArg)), false),
       (eq, .App (.Builtin .EqualsInteger)
         (.App (.App (.Builtin .AddInteger) (unIData (.Var existingGenArg))) (intLit 2)), false)]
      (.Case (.App (.Var eq) (intLit 3)) [trace "no" (intLit 0), trace "yes" (intLit 1)])
    let splitShadowed := Advanced.splitPartialBuiltins shadowed
    check "shadowed expression split stays wellScoped" (wellScoped splitShadowed)
    compareClosed "shadowed_gen_collision" shadowed

    -- Nested splittable partial builtin inside the non-atomic argument
    let nested : Expr := .Lam datum
      (.Let [(eq, .App (.Builtin .EqualsInteger)
               (.Let [(eqInner, .App (.Builtin .EqualsInteger) (unIData (.Var datum)), false)]
                 (.Case (.App (.Var eqInner) (intLit 0)) [intLit 1, intLit 2])), false)]
        (.Case (.App (.Var eq) (intLit 2)) [trace "not2" (intLit 0), trace "is2" (intLit 1)]))
    let splitNested := Advanced.splitPartialBuiltins nested
    check "nested splittable splits both levels" (countLets splitNested == 4)
    check "nested split stays wellScoped" (wellScoped splitNested)
    compareWithInputs "nested_split" nested integers

end Test.MIR.Opt.PartialBuiltinSplit
