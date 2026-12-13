import Test.MIR.Opt.Soundness
import Moist.MIR.Optimize.Advanced.ConstrPairReuse
import Moist.MIR.Compile

/-- Tests evaluate under semantics variant E (the conformance-suite variant). -/
private local instance testSemVariant : Moist.CEK.SemVariant := .E

namespace Test.MIR.Opt.ConstrPairReuse

open Moist.MIR Moist.Plutus Moist.Plutus.Term Test.MIR Test.Framework

private def d := sourceVar 2001
private def p := sourceVar 2002
private def tag := sourceVar 2003
private def fields := sourceVar 2004
private def t2 := sourceVar 2005
private def f2 := sourceVar 2006
private def hd := sourceVar 2007
private def tl := sourceVar 2008
private def fnVar := sourceVar 2009
private def unFn := sourceVar 2010
private def fstFn := sourceVar 2011
private def sndFn := sourceVar 2012
private def chFn := sourceVar 2013
private def nlFn := sourceVar 2014
private def inp := sourceVar 2015

private def dataLit (dt : Moist.Plutus.Data) : Expr :=
  .Lit (.Data dt, .AtomicType .TypeData)

private def unConstrDataE (e : Expr) : Expr := .App (.Builtin .UnConstrData) e
private def unListDataE (e : Expr) : Expr := .App (.Builtin .UnListData) e
private def unMapDataE (e : Expr) : Expr := .App (.Builtin .UnMapData) e
private def fstPairE (e : Expr) : Expr := .App (.Force (.Force (.Builtin .FstPair))) e
private def sndPairE (e : Expr) : Expr := .App (.Force (.Force (.Builtin .SndPair))) e
private def nullListE (e : Expr) : Expr := .App (.Force (.Builtin .NullList)) e
private def headListE (e : Expr) : Expr := .App (.Force (.Builtin .HeadList)) e
private def addIntE (a b : Expr) : Expr := .App (.App (.Builtin .AddInteger) a) b
private def unIDataE (e : Expr) : Expr := .App (.Builtin .UnIData) e

private def chooseDataDelayed (sel arg c m l i b : Expr) : Expr :=
  .Force (.App (.App (.App (.App (.App (.App sel arg)
    (.Delay c)) (.Delay m)) (.Delay l)) (.Delay i)) (.Delay b))

private def chooseDataDirect (sel arg c m l i b : Expr) : Expr :=
  .App (.App (.App (.App (.App (.App sel arg) c) m) l) i) b

private def lowerChecked (expression : Expr) : IO Term :=
  match lowerExpr expression with
  | .ok term => pure term
  | .error message => throw (IO.userError message)

private def nativeObservation (term : Term) : IO String := do
  match ← Moist.Plutus.Eval.evalTerm term
      Moist.Plutus.Eval.defaultCpuBudget Moist.Plutus.Eval.defaultMemBudget with
  | .ok result => return Moist.Plutus.Pretty.prettyTerm result.term
  | .error (kind, _, message) =>
    match kind with
    | .outOfBudget | .outOfMemory | .decodeError | .encodeError | .unboundVariable =>
      throw (IO.userError s!"Invalid observation: {kind}: {message}")
    | _ => return "failure"

private def compare (label : String) (expression : Expr) : IO Unit := do
  let optimized := Advanced.reuseConstrPairs expression
  let baseline ← nativeObservation (← lowerChecked expression)
  let optNative ← nativeObservation (← lowerChecked optimized)
  checkEq s!"{label}/native" optNative baseline
  let baselineTrace ← Soundness.tracedObservation expression
  let optTrace ← Soundness.tracedObservation optimized
  check s!"{label}/trace" (optTrace == baselineTrace)

private partial def countCases : Expr → Nat
  | .Case scrut alts => alts.foldl (fun n alt => n + countCases alt) (1 + countCases scrut)
  | .Let bindings body => bindings.foldl (fun n (_, rhs, _) => n + countCases rhs) (countCases body)
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countCases body
  | .App fn arg => countCases fn + countCases arg
  | .Constr _ fields => fields.foldl (fun n fld => n + countCases fld) 0
  | _ => 0

private partial def letBody : Expr → Expr
  | .Let _ body => letBody body
  | e => e

private partial def countApps : Expr → Nat
  | .App fn arg => 1 + countApps fn + countApps arg
  | .Let bindings body => bindings.foldl (fun n (_, rhs, _) => n + countApps rhs) (countApps body)
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => countApps body
  | .Constr _ fields => fields.foldl (fun n fld => n + countApps fld) 0
  | .Case scrut alts => alts.foldl (fun n alt => n + countApps alt) (countApps scrut)
  | _ => 0

private partial def hasError : Expr → Bool
  | .Error => true
  | .Let bindings body => hasError body || bindings.any (fun (_, rhs, _) => hasError rhs)
  | .Lam _ body | .Fix _ body | .Force body | .Delay body => hasError body
  | .App fn arg => hasError fn || hasError arg
  | .Constr _ fields => fields.any hasError
  | .Case scrut alts => hasError scrut || alts.any hasError
  | _ => false

private partial def containsBuiltin : BuiltinFun → Expr → Bool
  | target, .Builtin b => b == target
  | target, .Let bindings body =>
    containsBuiltin target body || bindings.any (fun (_, rhs, _) => containsBuiltin target rhs)
  | target, .Lam _ body | target, .Fix _ body | target, .Force body | target, .Delay body =>
    containsBuiltin target body
  | target, .App fn arg => containsBuiltin target fn || containsBuiltin target arg
  | target, .Constr _ fields => fields.any (containsBuiltin target)
  | target, .Case scrut alts =>
    containsBuiltin target scrut || alts.any (containsBuiltin target)
  | _, _ => false

def tests : TestTree := suite "constr pair reuse" do
  test "constitution_style_fstPair_sndPair_unConstrData" do
    let payload := dataLit (.Constr 3 [.I 10, .I 20])
    let prog : Expr :=
      .Let [(d, payload, false),
            (fstFn, .Force (.Force (.Builtin .FstPair)), false),
            (sndFn, .Force (.Force (.Builtin .SndPair)), false),
            (unFn, .Builtin .UnConstrData, false)]
        (.Case (.App (.Var unFn) (.Var d))
          [.Lam tag (.Lam fields
            (addIntE
              (addIntE (.App (.Var fstFn) (.App (.Var unFn) (.Var d))) (.Var tag))
              (unIDataE (headListE (.App (.Var sndFn) (unConstrDataE (.Var d)))))))])
    let opt := Advanced.reuseConstrPairs prog
    check "UnConstrData eliminated in body" (!containsBuiltin .UnConstrData (letBody opt))
    check "FstPair/SndPair calls reduced in body" (countApps (letBody opt) < countApps (letBody prog))
    compare "constitution_style_fst_snd" prog

  test "anf_let_pair_fst_snd_and_nested_case" do
    let payload := dataLit (.Constr 5 [.I 77, .I 88])
    let prog : Expr :=
      .Let [(d, payload, false),
            (p, unConstrDataE (.Var d), false)]
        (.Case (.Var p)
          [.Lam tag (.Lam fields
            (addIntE
              (addIntE (fstPairE (.Var p)) (unIDataE (headListE (sndPairE (.Var p)))))
              (.Case (.Var p)
                [.Lam t2 (.Lam f2
                  (addIntE (.Var t2)
                    (.Case (unConstrDataE (.Var d))
                      [.Lam t2 (.Lam f2 (unIDataE (headListE (.Var f2))))])))])))])
    let opt := Advanced.reuseConstrPairs prog
    checkEq "only outer Case remains" (countCases opt) 1
    check "FstPair eliminated" (!containsBuiltin .FstPair opt)
    check "SndPair eliminated" (!containsBuiltin .SndPair opt)
    compare "anf_pair_and_nested_cases" prog

  test "chooseData_under_constrFacts" do
    let payload := dataLit (.Constr 2 [.I 11])
    let prog : Expr :=
      .Let [(d, payload, false),
            (chFn, .Force (.Builtin .ChooseData), false)]
        (.Case (unConstrDataE (.Var d))
          [.Lam tag (.Lam fields
            (addIntE
              (chooseDataDelayed (.Var chFn) (.Var d)
                (.Var tag) .Error .Error .Error .Error)
              (chooseDataDirect (.Force (.Builtin .ChooseData)) (.Var d)
                (intLit 100) (intLit 200) (intLit 300) (intLit 400) (intLit 500))))])
    let opt := Advanced.reuseConstrPairs prog
    check "ChooseData eliminated under constrFacts" (!containsBuiltin .ChooseData (letBody opt))
    check "Error arms eliminated under constrFacts" (!hasError opt)
    compare "chooseData_constr" prog

  test "dataListFacts_unListData_branches" do
    let mkProg (xs : List Moist.Plutus.Data) : Expr :=
      .Let [(d, dataLit (.List xs), false),
            (nlFn, .Force (.Builtin .NullList), false),
            (unFn, .Builtin .UnListData, false),
            (chFn, .Force (.Builtin .ChooseData), false)]
        (.Case (.App (.Var unFn) (.Var d))
          [.Lam hd (.Lam tl
            (addIntE
              (chooseDataDelayed (.Var chFn) (.Var d)
                .Error .Error (unIDataE (.Var hd)) .Error .Error)
              (.Case (.App (.Var nlFn) (.App (.Var unFn) (.Var d)))
                [intLit 10, intLit 99]))),
           addIntE
             (chooseDataDirect (.Var chFn) (.Var d)
               (intLit 1) (intLit 2) (intLit 3) (intLit 4) (intLit 5))
             (.Case (nullListE (unListDataE (.Var d)))
               [intLit 99,
                .Case (unListDataE (.Var d))
                  [.Lam hd (.Lam tl (intLit 99)), intLit 40]])])
    let opt := Advanced.reuseConstrPairs (mkProg [.I 7, .I 8])
    check "ChooseData eliminated in UnListData branches" (!containsBuiltin .ChooseData (letBody opt))
    check "NullList eliminated in UnListData branches" (!containsBuiltin .NullList (letBody opt))
    check "Error arms eliminated in UnListData nonEmpty branch" (!hasError opt)
    check "Calls reduced in UnListData branches" (countApps (letBody opt) < countApps (letBody (mkProg [.I 7, .I 8])))
    compare "unListData_nonEmpty" (mkProg [.I 7, .I 8])
    compare "unListData_empty" (mkProg [])

  test "dataListFacts_unMapData_branches_and_one_alt" do
    let mkProg (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) : Expr :=
      .Let [(d, dataLit (.Map ps), false)]
        (.Case (unMapDataE (.Var d))
          [.Lam hd (.Lam tl
            (addIntE
              (chooseDataDelayed (.Force (.Builtin .ChooseData)) (.Var d)
                .Error (intLit 50) .Error .Error .Error)
              (.Case (nullListE (unMapDataE (.Var d)))
                [intLit 5, intLit 99]))),
           .Case (nullListE (unMapDataE (.Var d)))
             [intLit 99,
              .Case (unMapDataE (.Var d))
                [.Lam hd (.Lam tl (intLit 99)), intLit 77]]])
    let opt := Advanced.reuseConstrPairs (mkProg [(.I 1, .I 2)])
    check "ChooseData eliminated in UnMapData branches" (!containsBuiltin .ChooseData opt)
    check "NullList eliminated in UnMapData branches" (!containsBuiltin .NullList opt)
    compare "unMapData_nonEmpty" (mkProg [(.I 1, .I 2)])
    compare "unMapData_empty" (mkProg [])

    -- Single-alternative [nonEmpty] Case on UnListData
    let oneAltProg : Expr :=
      .Let [(d, dataLit (.List [.I 12]), false)]
        (.Case (unListDataE (.Var d))
          [.Lam hd (.Lam tl
            (.Case (nullListE (unListDataE (.Var d)))
              [unIDataE (.Var hd), intLit 0]))])
    let oneAltOpt := Advanced.reuseConstrPairs oneAltProg
    check "NullList eliminated in single-alt UnListData" (!containsBuiltin .NullList oneAltOpt)
    compare "unListData_one_alt" oneAltProg

  test "negative_shadowing_and_impure_guards" do
    -- Unknown scrutinee NOT rewritten
    let outside : Expr :=
      .Lam inp (addIntE (fstPairE (unConstrDataE (.Var inp))) (sndPairE (unConstrDataE (.Var inp)) |> headListE |> unIDataE))
    let optOutside := Advanced.reuseConstrPairs outside
    check "FstPair preserved outside Case" (containsBuiltin .FstPair optOutside)
    check "SndPair preserved outside Case" (containsBuiltin .SndPair optOutside)

    -- Unforced ChooseData with impure arm NOT rewritten
    let impureChoose : Expr :=
      .Let [(d, dataLit (.Constr 0 []), false)]
        (.Case (unConstrDataE (.Var d))
          [.Lam tag (.Lam fields
            (chooseDataDirect (.Force (.Builtin .ChooseData)) (.Var d)
              (intLit 1) .Error (intLit 3) (intLit 4) (intLit 5)))])
    let optImpure := Advanced.reuseConstrPairs impureChoose
    check "impure unforced ChooseData preserved" (containsBuiltin .ChooseData optImpure)
    compare "impure_unforced_chooseData" impureChoose

    -- Shadowing `d` in Lam drops constrFact in raw walk; uniqueOptimizationBinders preserves meaning
    let shadowD : Expr :=
      .Let [(d, dataLit (.Constr 1 [.I 5]), false)]
        (.Case (unConstrDataE (.Var d))
          [.Lam tag (.Lam fields
            (.Lam d (fstPairE (unConstrDataE (.Var d)))))])
    check "raw walk drops constrFact when d shadowed by Lam"
      (containsBuiltin .FstPair (Advanced.ConstrPairReuse.walk [] [] [] shadowD))
    compare "shadow_d_lam" (.App shadowD (dataLit (.Constr 99 [])))

    -- Shadowing `tag` in Let drops constrFact in raw walk
    let shadowTagLet : Expr :=
      .Let [(d, dataLit (.Constr 2 [.I 5]), false)]
        (.Case (unConstrDataE (.Var d))
          [.Lam tag (.Lam fields
            (.Let [(tag, intLit 999, false)]
              (addIntE (.Var tag) (fstPairE (unConstrDataE (.Var d))))))])
    check "raw walk drops constrFact when tag shadowed by Let"
      (containsBuiltin .FstPair (Advanced.ConstrPairReuse.walk [] [] [] shadowTagLet))
    compare "shadow_tag_let" shadowTagLet

    -- Shadowing `d` by nonEmpty alt binder `hd` drops dataListFact in raw walk
    let shadowHdData : Expr :=
      .Let [(d, dataLit (.List [.I 1]), false)]
        (.Case (unListDataE (.Var d))
          [.Lam d (.Lam tl (nullListE (unListDataE (.Var d)))),
           intLit 0])
    check "raw walk drops dataListFact when nonEmpty binder shadows d"
      (containsBuiltin .NullList (Advanced.ConstrPairReuse.walk [] [] [] shadowHdData))
    compare "shadow_hd_dataList" shadowHdData

    -- Shadowing `d` in Fix drops constrFact in raw walk
    let shadowFix : Expr :=
      .Let [(d, dataLit (.Constr 3 []), false)]
        (.Case (unConstrDataE (.Var d))
          [.Lam tag (.Lam fields
            (.Fix fnVar (.Lam d (fstPairE (unConstrDataE (.Var d))))))])
    check "raw walk drops constrFact when d shadowed by Fix Lam"
      (containsBuiltin .FstPair (Advanced.ConstrPairReuse.walk [] [] [] shadowFix))

    -- Duplicate binder `tag == fields` in Case (UnConstrData d) does NOT record fact
    let dupBinders : Expr :=
      .Let [(d, dataLit (.Constr 4 [.I 1]), false)]
        (.Case (unConstrDataE (.Var d))
          [.Lam tag (.Lam tag (fstPairE (unConstrDataE (.Var d))))])
    check "tag == fields does not record constrFact"
      (containsBuiltin .FstPair (Advanced.ConstrPairReuse.walk [] [] [] dupBinders))
    compare "dup_binders_case" dupBinders

    -- Mismatched UnMapData inside UnListData branch NOT rewritten
    let mismatchMapInList : Expr :=
      .Let [(d, dataLit (.List []), false)]
        (.Case (unListDataE (.Var d))
          [.Lam hd (.Lam tl (intLit 1)),
           nullListE (unMapDataE (.Var d))])
    check "UnMapData inside UnListData branch not rewritten"
      (containsBuiltin .UnMapData (Advanced.reuseConstrPairs mismatchMapInList))
    compare "mismatch_map_in_list" mismatchMapInList

    -- 3-alt Case on UnListData does NOT record dataListFacts
    let threeAlts : Expr :=
      .Let [(d, dataLit (.List [.I 1]), false)]
        (.Case (unListDataE (.Var d))
          [.Lam hd (.Lam tl (nullListE (unListDataE (.Var d)))),
           intLit 0,
           intLit 1])
    check "3-alt Case (UnListData d) does not record dataListFacts"
      (containsBuiltin .NullList (Advanced.reuseConstrPairs threeAlts))
    compare "three_alts_unListData" threeAlts

end Test.MIR.Opt.ConstrPairReuse
