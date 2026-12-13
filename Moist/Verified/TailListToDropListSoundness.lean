import Moist.MIR.Optimize.Advanced.TailListToDropList
import Moist.Verified.AdvancedTraversal
import Moist.Verified.AdvancedRefinement
import Moist.Verified.ShapeFacts.Decompose

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of `simplifyTailListToDropList` (`W2-M41`)

Proves `Moist.Verified.TailListToDropList.simplifyTailListToDropList_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyTailListToDropList e)`
for every `SemVariant` (`C` and `E`), with zero `sorry`, zero `partial def`, and
standard Lean axioms only.
-/

namespace Moist.Verified.TailListToDropList

open Moist.CEK Moist.Plutus.Term Moist.MIR Moist.MIR.Advanced
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual Moist.Verified.MIR
open Moist.Verified.AdvancedRefinement
open Moist.Verified.ShapeFacts

/-! ## Builtin Evaluation Helpers -/

theorem evalBuiltin_headList_cons (ty : BuiltinType) (x : Const) (xs : List Const) :
    evalBuiltin .HeadList [.VCon (.ConstList ty (x :: xs))] = some (.VCon x) := by
  rw [show [CekValue.VCon (.ConstList ty (x :: xs))] =
      [Const.ConstList ty (x :: xs)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem evalBuiltin_headList_nil (ty : BuiltinType) :
    evalBuiltin .HeadList [.VCon (.ConstList ty [])] = none := by
  rw [show [CekValue.VCon (.ConstList ty [])] =
      [Const.ConstList ty []].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem evalBuiltin_tailList_cons (ty : BuiltinType) (x : Const) (xs : List Const) :
    evalBuiltin .TailList [.VCon (.ConstList ty (x :: xs))] =
      some (.VCon (.ConstList ty xs)) := by
  rw [show [CekValue.VCon (.ConstList ty (x :: xs))] =
      [Const.ConstList ty (x :: xs)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem evalBuiltin_tailList_nil (ty : BuiltinType) :
    evalBuiltin .TailList [.VCon (.ConstList ty [])] = none := by
  rw [show [CekValue.VCon (.ConstList ty [])] =
      [Const.ConstList ty []].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

theorem evalBuiltin_dropList_nonneg {n : Int} (hn0 : 0 ≤ n)
    (hnMax : n < ((2 ^ 63 : Nat) : Int)) (ty : BuiltinType) (l : List Const) :
    evalBuiltin .DropList [.VCon (.ConstList ty l), .VCon (.Integer n)] =
      some (.VCon (.ConstList ty (l.drop n.toNat))) := by
  rw [show [CekValue.VCon (.ConstList ty l), .VCon (.Integer n)] =
      [Const.ConstList ty l, .Integer n].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hn_neg : ¬(n < 0) := by omega
  have hnMax' : n < 9223372036854775808 := by simpa using hnMax
  rw [if_neg hn_neg, if_pos hnMax']
  rfl

theorem evalBuiltin_tailList_nonlist {v : CekValue}
    (hv : ∀ ty l, v ≠ .VCon (.ConstList ty l)) :
    evalBuiltin .TailList [v] = none := by
  cases v with
  | VCon c =>
    cases c with
    | ConstList ty l => exact absurd rfl (hv ty l)
    | _ =>
      rw [show [CekValue.VCon _] = [_].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
  | _ => rfl

theorem evalBuiltin_dropList_nonlist (n : Int) {v : CekValue}
    (hv : ∀ ty l, v ≠ .VCon (.ConstList ty l)) :
    evalBuiltin .DropList [v, .VCon (.Integer n)] = none := by
  cases v with
  | VCon c =>
    cases c with
    | ConstList ty l => exact absurd rfl (hv ty l)
    | _ =>
      rw [show [CekValue.VCon _, CekValue.VCon (.Integer n)] =
          [_, Const.Integer n].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
  | _ => rfl

/-! ## Stack Frame & Multi-step Helpers -/

private def tailFrame : Frame := .funV (.VBuiltin .TailList [] (.one .argV))
private def headOrTailFrame (op : BuiltinFun) : Frame := .funV (.VBuiltin op [] (.one .argV))
private def dropFrame (n : Int) : Frame := .funV (.VBuiltin .DropList [.VCon (.Integer n)] (.one .argV))

private def tailFrames (k : Nat) : Stack := List.replicate k tailFrame

omit sv in
private theorem tailFrames_append_singleton (k : Nat) (π : Stack) :
    tailFrames k ++ (tailFrame :: π) = tailFrames (k + 1) ++ π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tailFrame :: (tailFrames k ++ (tailFrame :: π)) = tailFrame :: (tailFrames (k + 1) ++ π)
    rw [ih]

private def applyTailListTerm : Nat → Term → Term
  | 0, t => t
  | k + 1, t => .Apply (.Force (.Builtin .TailList)) (applyTailListTerm k t)

omit sv in
private theorem closedAt_applyTailListTerm (d k : Nat) (t : Term) :
    closedAt d (applyTailListTerm k t) = closedAt d t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [applyTailListTerm, closedAt, ih, Bool.true_and]

private theorem step_tailFrame_cons (ty : BuiltinType) (x : Const) (xs : List Const) (π : Stack) :
    step (.ret (tailFrame :: π) (.VCon (.ConstList ty (x :: xs)))) =
      .ret π (.VCon (.ConstList ty xs)) := by
  show (match evalBuiltin .TailList [.VCon (.ConstList ty (x :: xs))] with
    | some v => State.ret π v | none => State.error) = .ret π (.VCon (.ConstList ty xs))
  rw [evalBuiltin_tailList_cons]

private theorem step_tailFrame_nil (ty : BuiltinType) (π : Stack) :
    step (.ret (tailFrame :: π) (.VCon (.ConstList ty []))) = .error := by
  show (match evalBuiltin .TailList [.VCon (.ConstList ty [])] with
    | some v => State.ret π v | none => State.error) = .error
  rw [evalBuiltin_tailList_nil]

private theorem step_opFrame_nil {op : BuiltinFun} (hop : op = .HeadList ∨ op = .TailList)
    (ty : BuiltinType) (π : Stack) :
    step (.ret (headOrTailFrame op :: π) (.VCon (.ConstList ty []))) = .error := by
  rcases hop with rfl | rfl
  · show (match evalBuiltin .HeadList [.VCon (.ConstList ty [])] with
      | some v => State.ret π v | none => State.error) = .error
    rw [evalBuiltin_headList_nil]
  · show (match evalBuiltin .TailList [.VCon (.ConstList ty [])] with
      | some v => State.ret π v | none => State.error) = .error
    rw [evalBuiltin_tailList_nil]

private theorem step_dropFrame {n : Int} (hn0 : 0 ≤ n)
    (hnMax : n < ((2 ^ 63 : Nat) : Int)) (ty : BuiltinType) (l : List Const) (π : Stack) :
    step (.ret (dropFrame n :: π) (.VCon (.ConstList ty l))) =
      .ret π (.VCon (.ConstList ty (l.drop n.toNat))) := by
  show (match evalBuiltin .DropList [.VCon (.ConstList ty l), .VCon (.Integer n)] with
    | some v => State.ret π v | none => State.error) = .ret π (.VCon (.ConstList ty (l.drop n.toNat)))
  rw [evalBuiltin_dropList_nonneg hn0 hnMax]

private theorem step_tailFrame_nonlist {v : CekValue}
    (hv : ∀ ty l, v ≠ .VCon (.ConstList ty l)) (π : Stack) :
    step (.ret (tailFrame :: π) v) = .error := by
  show (match evalBuiltin .TailList [v] with
    | some v => State.ret π v | none => State.error) = .error
  rw [evalBuiltin_tailList_nonlist hv]

private theorem step_dropFrame_nonlist (n : Int) {v : CekValue}
    (hv : ∀ ty l, v ≠ .VCon (.ConstList ty l)) (π : Stack) :
    step (.ret (dropFrame n :: π) v) = .error := by
  show (match evalBuiltin .DropList [v, .VCon (.Integer n)] with
    | some v => State.ret π v | none => State.error) = .error
  rw [evalBuiltin_dropList_nonlist n hv]

private theorem reaches_applyTailListTerm (k : Nat) (π : Stack) (ρ : CekEnv) (t : Term) :
    Reaches (.compute π ρ (applyTailListTerm k t)) (.compute (tailFrames k ++ π) ρ t) := by
  induction k generalizing π with
  | zero => exact reaches_refl _
  | succ k ih =>
    have h5 : Reaches (.compute π ρ (.Apply (.Force (.Builtin .TailList)) (applyTailListTerm k t)))
        (.compute (tailFrame :: π) ρ (applyTailListTerm k t)) :=
      reaches_of_steps 5 rfl
    have ih' := ih (tailFrame :: π)
    rw [tailFrames_append_singleton] at ih'
    exact reaches_trans h5 ih'

private theorem reaches_tailFrames_le (k : Nat) (ty : BuiltinType) (l : List Const) (π : Stack)
    (hk : k ≤ l.length) :
    Reaches (.ret (tailFrames k ++ π) (.VCon (.ConstList ty l)))
      (.ret π (.VCon (.ConstList ty (l.drop k)))) := by
  induction k generalizing l with
  | zero =>
    simp only [tailFrames, List.replicate_zero, List.nil_append, List.drop_zero]
    exact reaches_refl _
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons x xs =>
      change Reaches (.ret (tailFrame :: (tailFrames k ++ π)) (.VCon (.ConstList ty (x :: xs)))) _
      have h1 : Reaches (.ret (tailFrame :: (tailFrames k ++ π)) (.VCon (.ConstList ty (x :: xs))))
          (.ret (tailFrames k ++ π) (.VCon (.ConstList ty xs))) :=
        reaches_of_steps 1 (step_tailFrame_cons ty x xs _)
      have ih' := ih xs (by simp at hk; omega)
      simpa only [List.drop_succ_cons] using reaches_trans h1 ih'

private theorem reaches_tailFrames_gt (k : Nat) (ty : BuiltinType) (l : List Const) (π : Stack)
    (hk : l.length < k) :
    Reaches (.ret (tailFrames k ++ π) (.VCon (.ConstList ty l))) .error := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil =>
      exact reaches_of_steps 1 (step_tailFrame_nil ty (tailFrames k ++ π))
    | cons x xs =>
      change Reaches (.ret (tailFrame :: (tailFrames k ++ π)) (.VCon (.ConstList ty (x :: xs)))) .error
      have h1 : Reaches (.ret (tailFrame :: (tailFrames k ++ π)) (.VCon (.ConstList ty (x :: xs))))
          (.ret (tailFrames k ++ π) (.VCon (.ConstList ty xs))) :=
        reaches_of_steps 1 (step_tailFrame_cons ty x xs _)
      exact reaches_trans h1 (ih xs (by simp at hk; omega))

private theorem reaches_tailFrames_nonlist {k : Nat} (hk : 1 ≤ k)
    {v : CekValue} (hv : ∀ ty l, v ≠ .VCon (.ConstList ty l)) (π : Stack) :
    Reaches (.ret (tailFrames k ++ π) v) .error := by
  cases k with
  | zero => omega
  | succ k =>
    exact reaches_of_steps 1 (step_tailFrame_nonlist hv _)

/-! ## Lowering Helpers -/

omit sv in
private theorem lowerTotalExpr_op_some {env : List VarId} {op : BuiltinFun}
    {inner : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Builtin op)) inner) = some t) :
    ∃ ti, lowerTotalExpr env inner = some ti ∧ t = .Apply (.Force (.Builtin op)) ti := by
  obtain ⟨tf, ti, htf, hti, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨ti, hti, rfl⟩

omit sv in
private theorem lowerTotalExpr_dropList_some {env : List VarId} {n : Int} {ty : BuiltinType}
    {xs : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, ty))) xs) =
      some t) :
    ∃ txs, lowerTotalExpr env xs = some txs ∧
      t = .Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, ty))) txs := by
  obtain ⟨tf, txs, htf, htxs, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨td, tn, htd, htn, rfl⟩ := lowerTotalExpr_app_some htf
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htd
  rw [lowerTotalExpr_builtin] at htb; cases htb
  rw [lowerTotalExpr_lit] at htn; cases htn
  exact ⟨txs, htxs, rfl⟩

omit sv in
private theorem lowerTotalExpr_applyTailList (env : List VarId) (k : Nat) (xs : Expr) :
    lowerTotalExpr env (applyTailList k xs) =
      (lowerTotalExpr env xs).map (applyTailListTerm k) := by
  induction k with
  | zero => simp [applyTailList, applyTailListTerm]
  | succ k ih =>
    rw [applyTailList, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force,
      lowerTotalExpr_builtin, ih]
    cases lowerTotalExpr env xs <;> rfl

omit sv in
private theorem lowerTotalExpr_mkDropList (env : List VarId) (n : Int) (xs : Expr) :
    lowerTotalExpr env (mkDropList n xs) =
      (lowerTotalExpr env xs).map fun txs =>
        .Apply (.Apply (.Force (.Builtin .DropList))
          (.Constant (.Integer n, .AtomicType .TypeInteger))) txs := by
  rw [mkDropList, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force,
    lowerTotalExpr_builtin, lowerTotalExpr_lit]
  cases lowerTotalExpr env xs <;> rfl

/-! ## Local Rule Soundness -/

theorem op_applyTailList_refines (op : BuiltinFun) (hop : op = .HeadList ∨ op = .TailList)
    (k : Nat) (hk1 : 1 ≤ k) (hkMax : k < 2 ^ 63) (xs : Expr) :
    MIRCtxRefines
      (.App (.Force (.Builtin op)) (applyTailList k xs))
      (.App (.Force (.Builtin op)) (mkDropList (Int.ofNat k) xs)) := by
  intro env
  cases hlow : lowerTotalExpr env (.App (.Force (.Builtin op)) (applyTailList k xs)) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨ti, hti, rfl⟩ := lowerTotalExpr_op_some hlow
    rw [lowerTotalExpr_applyTailList] at hti
    cases hxs : lowerTotalExpr env xs with
    | none => rw [hxs] at hti; cases hti
    | some txs =>
      rw [hxs] at hti; cases hti
      have hrhs : lowerTotalExpr env (.App (.Force (.Builtin op)) (mkDropList (Int.ofNat k) xs)) =
          some (.Apply (.Force (.Builtin op))
            (.Apply (.Apply (.Force (.Builtin .DropList))
              (.Constant (.Integer (Int.ofNat k), .AtomicType .TypeInteger))) txs)) := by
        rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
          lowerTotalExpr_mkDropList, hxs]
        rfl
      rw [hrhs]
      refine ⟨fun _ => rfl, ?_⟩
      apply contextual_of_uniform_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
      · intro d hd
        simpa only [closedAt, closedAt_applyTailListTerm, Bool.and_true] using hd
      · intro ρ π
        have hstepL : Reaches
            (.compute π ρ (.Apply (.Force (.Builtin op)) (applyTailListTerm k txs)))
            (.compute (tailFrames k ++ headOrTailFrame op :: π) ρ txs) := by
          have h5 : Reaches
              (.compute π ρ (.Apply (.Force (.Builtin op)) (applyTailListTerm k txs)))
              (.compute (headOrTailFrame op :: π) ρ (applyTailListTerm k txs)) :=
            reaches_of_steps 5 (by rcases hop with rfl | rfl <;> rfl)
          exact reaches_trans h5 (reaches_applyTailListTerm k (headOrTailFrame op :: π) ρ txs)
        have hstepR : Reaches
            (.compute π ρ (.Apply (.Force (.Builtin op))
              (.Apply (.Apply (.Force (.Builtin .DropList))
                (.Constant (.Integer (Int.ofNat k), .AtomicType .TypeInteger))) txs)))
            (.compute (dropFrame (Int.ofNat k) :: headOrTailFrame op :: π) ρ txs) :=
          reaches_of_steps (5 + 9) (by
            rw [Equivalence.steps_trans]
            have h5 : steps 5 (.compute π ρ (.Apply (.Force (.Builtin op))
                (.Apply (.Apply (.Force (.Builtin .DropList))
                  (.Constant (.Integer (Int.ofNat k), .AtomicType .TypeInteger))) txs))) =
                .compute (headOrTailFrame op :: π) ρ
                  (.Apply (.Apply (.Force (.Builtin .DropList))
                    (.Constant (.Integer (Int.ofNat k), .AtomicType .TypeInteger))) txs) := by
              rcases hop with rfl | rfl <;> rfl
            rw [h5]
            rfl)
        refine obsRefines_of_reaches hstepL hstepR ?_
        refine obsRefines_of_continuation ?_
        intro v _
        have hn0 : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
        have hnMax : (Int.ofNat k : Int) < ((2 ^ 63 : Nat) : Int) := Int.ofNat_lt.mpr hkMax
        by_cases hlist : ∃ ty l, v = .VCon (.ConstList ty l)
        · obtain ⟨ty, l, rfl⟩ := hlist
          have hdropR : Reaches
              (.ret (dropFrame (Int.ofNat k) :: headOrTailFrame op :: π) (.VCon (.ConstList ty l)))
              (.ret (headOrTailFrame op :: π) (.VCon (.ConstList ty (l.drop k)))) :=
            reaches_of_steps 1 (by simpa using step_dropFrame hn0 hnMax ty l (headOrTailFrame op :: π))
          by_cases hlen : k ≤ l.length
          · have htailL := reaches_tailFrames_le k ty l (headOrTailFrame op :: π) hlen
            exact obsRefines_of_reaches htailL hdropR (obsRefines_refl _)
          · have hlt : l.length < k := by omega
            have htailL := reaches_tailFrames_gt k ty l (headOrTailFrame op :: π) hlt
            have hdrop_nil : l.drop k = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdrop_nil] at hdropR
            have herrR := reaches_trans hdropR (reaches_of_steps 1 (step_opFrame_nil hop ty π))
            exact obsRefines_of_reaches htailL herrR (obsRefines_refl _)
        · have hv : ∀ ty l, v ≠ .VCon (.ConstList ty l) := fun ty l heq => hlist ⟨ty, l, heq⟩
          exact obsRefines_of_reaches
            (reaches_tailFrames_nonlist hk1 hv (headOrTailFrame op :: π))
            (reaches_of_steps 1 (step_dropFrame_nonlist (Int.ofNat k) hv (headOrTailFrame op :: π)))
            (obsRefines_refl _)

theorem op_tailList_dropList_refines (op : BuiltinFun) (hop : op = .HeadList ∨ op = .TailList)
    (n : Int) (ty : BuiltinType) (hn0 : 0 ≤ n) (hnMax : n < ((2 ^ 63 : Nat) : Int) - 1) (xs : Expr) :
    MIRCtxRefines
      (.App (.Force (.Builtin op))
        (.App (.Force (.Builtin .TailList))
          (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, ty))) xs)))
      (.App (.Force (.Builtin op)) (mkDropList (n + 1) xs)) := by
  intro env
  cases hlow : lowerTotalExpr env
      (.App (.Force (.Builtin op))
        (.App (.Force (.Builtin .TailList))
          (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, ty))) xs))) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_op_some hlow
    obtain ⟨t2, ht2, rfl⟩ := lowerTotalExpr_op_some ht1
    obtain ⟨txs, htxs, rfl⟩ := lowerTotalExpr_dropList_some ht2
    have hrhs : lowerTotalExpr env (.App (.Force (.Builtin op)) (mkDropList (n + 1) xs)) =
        some (.Apply (.Force (.Builtin op))
          (.Apply (.Apply (.Force (.Builtin .DropList))
            (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs)) := by
      rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
        lowerTotalExpr_mkDropList, htxs]
      rfl
    rw [hrhs]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intro d hd
      simpa only [closedAt, Bool.and_true] using hd
    · intro ρ π
      have hstepL : Reaches
          (.compute π ρ (.Apply (.Force (.Builtin op))
            (.Apply (.Force (.Builtin .TailList))
              (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, ty))) txs))))
          (.compute (dropFrame n :: tailFrame :: headOrTailFrame op :: π) ρ txs) :=
        reaches_of_steps (5 + 5 + 9) (by
          rw [Equivalence.steps_trans, Equivalence.steps_trans]
          have h5a : steps 5 (.compute π ρ (.Apply (.Force (.Builtin op))
              (.Apply (.Force (.Builtin .TailList))
                (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, ty))) txs)))) =
              .compute (headOrTailFrame op :: π) ρ
                (.Apply (.Force (.Builtin .TailList))
                  (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, ty))) txs)) := by
            rcases hop with rfl | rfl <;> rfl
          rw [h5a]
          rfl)
      have hstepR : Reaches
          (.compute π ρ (.Apply (.Force (.Builtin op))
            (.Apply (.Apply (.Force (.Builtin .DropList))
              (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs)))
          (.compute (dropFrame (n + 1) :: headOrTailFrame op :: π) ρ txs) :=
        reaches_of_steps (5 + 9) (by
          rw [Equivalence.steps_trans]
          have h5 : steps 5 (.compute π ρ (.Apply (.Force (.Builtin op))
              (.Apply (.Apply (.Force (.Builtin .DropList))
                (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs))) =
              .compute (headOrTailFrame op :: π) ρ
                (.Apply (.Apply (.Force (.Builtin .DropList))
                  (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs) := by
            rcases hop with rfl | rfl <;> rfl
          rw [h5]
          rfl)
      refine obsRefines_of_reaches hstepL hstepR ?_
      refine obsRefines_of_continuation ?_
      intro v _
      have hnMaxN : n < ((2 ^ 63 : Nat) : Int) := by omega
      have hn1_0 : 0 ≤ n + 1 := by omega
      have hn1_Max : n + 1 < ((2 ^ 63 : Nat) : Int) := by omega
      have htoNat : (n + 1).toNat = n.toNat + 1 := by omega
      by_cases hlist : ∃ lty l, v = .VCon (.ConstList lty l)
      · obtain ⟨lty, l, rfl⟩ := hlist
        have hdropL : Reaches
            (.ret (dropFrame n :: tailFrame :: headOrTailFrame op :: π) (.VCon (.ConstList lty l)))
            (.ret (tailFrame :: headOrTailFrame op :: π) (.VCon (.ConstList lty (l.drop n.toNat)))) :=
          reaches_of_steps 1 (step_dropFrame hn0 hnMaxN lty l _)
        have hdropR : Reaches
            (.ret (dropFrame (n + 1) :: headOrTailFrame op :: π) (.VCon (.ConstList lty l)))
            (.ret (headOrTailFrame op :: π) (.VCon (.ConstList lty (l.drop (n.toNat + 1))))) := by
          rw [← htoNat]
          exact reaches_of_steps 1 (step_dropFrame hn1_0 hn1_Max lty l _)
        cases hrem : l.drop n.toNat with
        | nil =>
          rw [hrem] at hdropL
          have herrL := reaches_trans hdropL
            (reaches_of_steps 1 (step_tailFrame_nil lty (headOrTailFrame op :: π)))
          have hle : l.length ≤ n.toNat := List.drop_eq_nil_iff.mp hrem
          have hnilR : l.drop (n.toNat + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnilR] at hdropR
          have herrR := reaches_trans hdropR (reaches_of_steps 1 (step_opFrame_nil hop lty π))
          exact obsRefines_of_reaches herrL herrR (obsRefines_refl _)
        | cons x rest =>
          rw [hrem] at hdropL
          have htailL := reaches_trans hdropL (reaches_of_steps 1 (step_tailFrame_cons lty x rest _))
          have hrest : l.drop (n.toNat + 1) = rest := by
            rw [← List.drop_drop, hrem]; rfl
          rw [hrest] at hdropR
          exact obsRefines_of_reaches htailL hdropR (obsRefines_refl _)
      · have hv : ∀ lty l, v ≠ .VCon (.ConstList lty l) := fun lty l heq => hlist ⟨lty, l, heq⟩
        exact obsRefines_of_reaches
          (reaches_of_steps 1 (step_dropFrame_nonlist n hv _))
          (reaches_of_steps 1 (step_dropFrame_nonlist (n + 1) hv _))
          (obsRefines_refl _)

theorem op_dropList_tailList_refines (op : BuiltinFun) (hop : op = .HeadList ∨ op = .TailList)
    (n : Int) (ty : BuiltinType) (hn0 : 0 ≤ n) (hnMax : n < ((2 ^ 63 : Nat) : Int) - 1) (xs : Expr) :
    MIRCtxRefines
      (.App (.Force (.Builtin op))
        (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, ty)))
          (.App (.Force (.Builtin .TailList)) xs)))
      (.App (.Force (.Builtin op)) (mkDropList (n + 1) xs)) := by
  intro env
  cases hlow : lowerTotalExpr env
      (.App (.Force (.Builtin op))
        (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, ty)))
          (.App (.Force (.Builtin .TailList)) xs))) with
  | none => exact ⟨by simp, trivial⟩
  | some term =>
    obtain ⟨t1, ht1, rfl⟩ := lowerTotalExpr_op_some hlow
    obtain ⟨t2, ht2, rfl⟩ := lowerTotalExpr_dropList_some ht1
    obtain ⟨txs, htxs, rfl⟩ := lowerTotalExpr_op_some ht2
    have hrhs : lowerTotalExpr env (.App (.Force (.Builtin op)) (mkDropList (n + 1) xs)) =
        some (.Apply (.Force (.Builtin op))
          (.Apply (.Apply (.Force (.Builtin .DropList))
            (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs)) := by
      rw [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
        lowerTotalExpr_mkDropList, htxs]
      rfl
    rw [hrhs]
    refine ⟨fun _ => rfl, ?_⟩
    apply contextual_of_uniform_refinement (depth := env.length) (lowerTotalExpr_closedAt hlow)
    · intro d hd
      simpa only [closedAt, Bool.and_true] using hd
    · intro ρ π
      have hstepL : Reaches
          (.compute π ρ (.Apply (.Force (.Builtin op))
            (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, ty)))
              (.Apply (.Force (.Builtin .TailList)) txs))))
          (.compute (tailFrame :: dropFrame n :: headOrTailFrame op :: π) ρ txs) :=
        reaches_of_steps (5 + 9 + 5) (by
          rw [Equivalence.steps_trans, Equivalence.steps_trans]
          have h5a : steps 5 (.compute π ρ (.Apply (.Force (.Builtin op))
              (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, ty)))
                (.Apply (.Force (.Builtin .TailList)) txs)))) =
              .compute (headOrTailFrame op :: π) ρ
                (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, ty)))
                  (.Apply (.Force (.Builtin .TailList)) txs)) := by
            rcases hop with rfl | rfl <;> rfl
          rw [h5a]
          rfl)
      have hstepR : Reaches
          (.compute π ρ (.Apply (.Force (.Builtin op))
            (.Apply (.Apply (.Force (.Builtin .DropList))
              (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs)))
          (.compute (dropFrame (n + 1) :: headOrTailFrame op :: π) ρ txs) :=
        reaches_of_steps (5 + 9) (by
          rw [Equivalence.steps_trans]
          have h5 : steps 5 (.compute π ρ (.Apply (.Force (.Builtin op))
              (.Apply (.Apply (.Force (.Builtin .DropList))
                (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs))) =
              .compute (headOrTailFrame op :: π) ρ
                (.Apply (.Apply (.Force (.Builtin .DropList))
                  (.Constant (.Integer (n + 1), .AtomicType .TypeInteger))) txs) := by
            rcases hop with rfl | rfl <;> rfl
          rw [h5]
          rfl)
      refine obsRefines_of_reaches hstepL hstepR ?_
      refine obsRefines_of_continuation ?_
      intro v _
      have hnMaxN : n < ((2 ^ 63 : Nat) : Int) := by omega
      have hn1_0 : 0 ≤ n + 1 := by omega
      have hn1_Max : n + 1 < ((2 ^ 63 : Nat) : Int) := by omega
      have htoNat : (n + 1).toNat = 1 + n.toNat := by omega
      by_cases hlist : ∃ lty l, v = .VCon (.ConstList lty l)
      · obtain ⟨lty, l, rfl⟩ := hlist
        cases l with
        | nil =>
          have herrL : Reaches
              (.ret (tailFrame :: dropFrame n :: headOrTailFrame op :: π) (.VCon (.ConstList lty [])))
              .error := ⟨1, step_tailFrame_nil lty (dropFrame n :: headOrTailFrame op :: π)⟩
          have hdropR : Reaches
              (.ret (dropFrame (n + 1) :: headOrTailFrame op :: π) (.VCon (.ConstList lty [])))
              (.ret (headOrTailFrame op :: π) (.VCon (.ConstList lty ([].drop (n + 1).toNat)))) :=
            ⟨1, step_dropFrame hn1_0 hn1_Max lty [] (headOrTailFrame op :: π)⟩
          simp only [List.drop_nil] at hdropR
          have herrR := reaches_trans hdropR (reaches_of_steps 1 (step_opFrame_nil hop lty π))
          exact obsRefines_of_reaches herrL herrR (obsRefines_refl _)
        | cons x xs' =>
          have htailL : Reaches
              (.ret (tailFrame :: dropFrame n :: headOrTailFrame op :: π) (.VCon (.ConstList lty (x :: xs'))))
              (.ret (dropFrame n :: headOrTailFrame op :: π) (.VCon (.ConstList lty xs'))) :=
            ⟨1, step_tailFrame_cons lty x xs' (dropFrame n :: headOrTailFrame op :: π)⟩
          have hdropL := reaches_trans htailL (reaches_of_steps 1 (step_dropFrame hn0 hnMaxN lty xs' _))
          have hdropR : Reaches
              (.ret (dropFrame (n + 1) :: headOrTailFrame op :: π) (.VCon (.ConstList lty (x :: xs'))))
              (.ret (headOrTailFrame op :: π) (.VCon (.ConstList lty (xs'.drop n.toNat)))) := by
            rw [← List.drop_succ_cons, Nat.add_comm n.toNat 1, ← htoNat]
            exact reaches_of_steps 1 (step_dropFrame hn1_0 hn1_Max lty (x :: xs') _)
          exact obsRefines_of_reaches hdropL hdropR (obsRefines_refl _)
      · have hv : ∀ lty l, v ≠ .VCon (.ConstList lty l) := fun lty l heq => hlist ⟨lty, l, heq⟩
        exact obsRefines_of_reaches
          (reaches_of_steps 1 (step_tailFrame_nonlist hv _))
          (reaches_of_steps 1 (step_dropFrame_nonlist (n + 1) hv _))
          (obsRefines_refl _)

/-! ## Root and Bottom-Up Pass Soundness -/

theorem tailDropRootStep_refines {e next : Expr} (h : tailDropRootStep e = some next) :
    MIRCtxRefines e next := by
  unfold tailDropRootStep at h
  split at h
  · rename_i inner
    split at h
    · rename_i n ty xs
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact op_tailList_dropList_refines .HeadList (.inl rfl) n ty hcond.1 hcond.2 xs
      · cases h
    · rename_i n ty xs
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact op_dropList_tailList_refines .HeadList (.inl rfl) n ty hcond.1 hcond.2 xs
      · cases h
    · dsimp only at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hgoal := op_applyTailList_refines .HeadList (.inl rfl) (stripTailList inner).1
          (by omega) hcond.2 (stripTailList inner).2
        rwa [stripTailList_eq inner] at hgoal
      · cases h
  · rename_i inner
    split at h
    · rename_i n ty xs
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact op_tailList_dropList_refines .TailList (.inr rfl) n ty hcond.1 hcond.2 xs
      · cases h
    · rename_i n ty xs
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact op_dropList_tailList_refines .TailList (.inr rfl) n ty hcond.1 hcond.2 xs
      · cases h
    · dsimp only at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hgoal := op_applyTailList_refines .TailList (.inr rfl) (stripTailList inner).1
          (by omega) hcond.2 (stripTailList inner).2
        rwa [stripTailList_eq inner] at hgoal
      · cases h
  · cases h

theorem tailDropRoot_refines (e : Expr) : MIRCtxRefines e (tailDropRoot e) := by
  unfold tailDropRoot
  split
  · rename_i hsome
    have hmem := Option.get_mem hsome
    have _dec := tailDropRootStep_decreases hmem
    exact mirCtxRefines_trans (tailDropRootStep_refines hmem) (tailDropRoot_refines _)
  · exact mirCtxRefines_refl e
termination_by exprSize e

theorem simplifyTailListToDropList_refines (e : Expr) :
    MIRCtxRefines e (simplifyTailListToDropList e) := by
  unfold simplifyTailListToDropList
  apply rewriteBottomUp_refines tailDropRoot tailDropRoot_refines
  intro binder body
  unfold tailDropRoot
  simp [tailDropRootStep]

end Moist.Verified.TailListToDropList
