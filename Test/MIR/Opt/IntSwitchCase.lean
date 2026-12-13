import Test.Framework
import Moist.MIR.Optimize.Advanced.IntSwitchCase
import Moist.Verified.IntSwitchCaseSoundness
import Test.MIR.Opt.Soundness

namespace Test.MIR.Opt.IntSwitchCase

open Test.Framework
open Moist.MIR
open Moist.MIR.Advanced.IntSwitchCase
open Moist.Plutus.Term

private def mkV (uid : Nat) (h : String := "") : VarId := ⟨uid, .source, h⟩
private def intLit (n : Int) : Expr := .Lit (.Integer n, .AtomicType .TypeInteger)
private def binApp (b : BuiltinFun) (l r : Expr) : Expr := .App (.App (.Builtin b) l) r

private def mkSwitchChain (x : VarId) (k : Nat) (arms : List Expr) (fb : Expr) : Expr :=
  match arms with
  | [] => fb
  | arm :: rest =>
    .Case (binApp .EqualsInteger (.Var x) (intLit (Int.ofNat k)))
      [mkSwitchChain x (k + 1) rest fb, arm]

def tests : TestTree := suite "int switch case" do
  test "rewrites_guarded_error_fallback_chain" do
    let x := mkV 1 "x"
    let chain := mkSwitchChain x 0 [intLit 10, intLit 20, intLit 30] .Error
    let expr := .Lam x (.Case (binApp .LessThanInteger (.Var x) (intLit 0)) [chain, .Error])
    let out := intSwitchCase expr
    check "transformed" (!alphaEq expr out)
    match out with
    | .Lam _ (.Case _ [.Case (.Var _) arms, .Error]) =>
      check "3_arms" (arms.length == 3)
    | _ => throw (IO.userError s!"Expected direct Case (.Var x), got: {repr out}")
    for arg in [-5, -1, 0, 1, 2, 3, 100] do
      let a ← Soundness.tracedObservation (.App expr (intLit arg))
      let b ← Soundness.tracedObservation (.App out (intLit arg))
      check s!"err_fb/{arg}" (a == b)

  test "rewrites_guarded_nonerror_fallback_across_all_guard_shapes" do
    let x := mkV 1 "x"
    let fb := binApp .AddInteger (.Var x) (intLit 99)
    let chain := mkSwitchChain x 0 [intLit 100, intLit 200, intLit 300, intLit 400] fb
    let guards : List (String × Expr) := [
      ("lt_0", .Lam x (.Case (binApp .LessThanInteger (.Var x) (intLit 0)) [chain, .Var x])),
      ("le_m1", .Lam x (.Case (binApp .LessThanEqualsInteger (.Var x) (intLit (-1))) [chain, .Var x])),
      ("ge_0", .Lam x (.Case (binApp .LessThanEqualsInteger (intLit 0) (.Var x)) [.Var x, chain])),
      ("gt_m1", .Lam x (.Case (binApp .LessThanInteger (intLit (-1)) (.Var x)) [.Var x, chain]))
    ]
    for (label, g) in guards do
      let out := intSwitchCase g
      check s!"{label}/transformed" (!alphaEq g out)
      for arg in [-3, -1, 0, 1, 2, 3, 4, 10] do
        let a ← Soundness.tracedObservation (.App g (intLit arg))
        let b ← Soundness.tracedObservation (.App out (intLit arg))
        check s!"{label}/{arg}" (a == b)

  test "rewrites_hoisted_partial_equals_let_chain" do
    let x := mkV 1 "x"
    let eqV := mkV 2 "eq"
    let rec mkLetChain (k : Nat) (arms : List Expr) (fb : Expr) : Expr :=
      match arms with
      | [] => fb
      | arm :: rest =>
        .Case (.App (.Var eqV) (intLit (Int.ofNat k)))
          [mkLetChain (k + 1) rest fb, arm]
    let inner := mkLetChain 0 [intLit 10, intLit 20, intLit 30, intLit 40] (binApp .AddInteger (.Var x) (intLit 99))
    let hoisted := .Lam x (.Case (binApp .LessThanInteger (.Var x) (intLit 0))
      [.Let [(eqV, .App (.Builtin .EqualsInteger) (.Var x), false)] inner, .Var x])
    let out := intSwitchCase hoisted
    check "hoisted_transformed" (!alphaEq hoisted out)
    for arg in [-2, -1, 0, 1, 2, 3, 4, 9] do
      let a ← Soundness.tracedObservation (.App hoisted (intLit arg))
      let b ← Soundness.tracedObservation (.App out (intLit arg))
      check s!"hoisted/{arg}" (a == b)

  test "ignores_unguarded_short_or_gapped_chains" do
    let x := mkV 1 "x"
    let unguarded := .Lam x (mkSwitchChain x 0 [intLit 10, intLit 20, intLit 30] .Error)
    check "unguarded_unchanged" (alphaEq unguarded (intSwitchCase unguarded))
    let short2 := .Case (binApp .LessThanInteger (.Var x) (intLit 0))
      [mkSwitchChain x 0 [intLit 10, intLit 20] .Error, .Error]
    check "short2_unchanged" (alphaEq short2 (intSwitchCase short2))
    let gap := .Case (binApp .LessThanInteger (.Var x) (intLit 0))
      [.Case (binApp .EqualsInteger (intLit 0) (.Var x))
         [.Case (binApp .EqualsInteger (.Var x) (intLit 2)) [intLit 99, intLit 20], intLit 10],
       .Error]
    check "gap_unchanged" (alphaEq gap (intSwitchCase gap))

end Test.MIR.Opt.IntSwitchCase
