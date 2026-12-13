import Lean
import Moist.MIR.Optimize.Advanced.ArrayDeepAlgebra
import Moist.Verified.ArrayAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Deep Array & `ListToArray`/`DropList` Algebraic Simplifications (`simplifyArrayDeep`)

Proves `Moist.Verified.ArrayDeepAlgebra.simplifyArrayDeep_refines :
  ∀ [sv : Moist.CEK.SemVariant] (e : Expr), MIRCtxRefines e (simplifyArrayDeep e)`
for every `SemVariant` (`C` and `E`):

1. Builtin evaluation lemmas for `DropList` (non-negative `int64Ok`), `IndexArray` on
   negative indices, and `LessThanInteger` / `LessThanEqualsInteger` / `EqualsInteger`
   comparing non-negative bounded lengths against strict negative integers (`k < 0`,
   `k.natAbs < 2^64`).
2. `FactRel` soundness for all 5 rewrite rules:
   - `LengthOfArray (ListToArray (.Lit (.ConstList elemTy items, ...)))`
   - `IndexArray (ListToArray (.Lit (.ConstList elemTy items, ...))) (.Lit (.Integer i, ...))`
   - `IndexArray (ListToArray (DropList (.Lit (.Integer n, _)) xs)) (.Lit (.Integer i, _))`
   - `IndexArray arr (.Lit (.Integer i, _))` (`i < 0 && knownArray 64 Γ arr`)
   - Strict negative literal bounds on `LengthOfArray arr` (`<`, `<=`, `==` in both orientations).
3. Freshness preservation (`arrayDeepLoop_fresh`, `arrayDeepWalk_fresh`), `FactRel`
   for `arrayDeepLoop` and `arrayDeepWalk` (clearing shadowed `Γ` entries via `envCleared`),
   and top-level `simplifyArrayDeep_refines`.
-/

namespace Moist.Verified.ShapeFacts.ArrayDeepAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.ArrayDeepAlgebra
open Moist.MIR.Advanced (exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)
open Moist.MIR.Advanced.ArrayAlgebra (knownArray knownBoundedArray maxArrayBound)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (retainEvalTraceFree_fresh ret_builtin_final ret_builtin_partial ret_builtin_partial_arg)
open Moist.Verified.ShapeFacts.ArrayAlgebra
  (ArrayValue BoundedArrayValue knownArray_sound knownBoundedArray_sound
   eval_listToArray eval_lengthOfArray eval_indexArray_some eval_indexArray_none)

/-! ## Small helpers -/

omit sv in
private theorem maxArrayBound_eq : maxArrayBound = 2 ^ 64 := by
  unfold maxArrayBound; rfl

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

private theorem obsRefines_of_errors {s₁ s₂ : State}
    (h₁ : Reaches s₁ .error) (h₂ : Reaches s₂ .error) : ObsRefines s₁ s₂ :=
  obsRefines_of_reaches h₁ h₂ (obsRefines_refl .error)

omit sv in
private theorem lowerTotalExpr_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Builtin b) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Builtin b) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, t₁, htb, ht₁, rfl⟩ := lowerTotalExpr_app_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem lowerTotalExpr_forced1_unary {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Builtin b)) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Force (.Builtin b)) te := by
  obtain ⟨tf, te, htf, hte, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
private theorem lowerTotalExpr_forced1_binary {env : List VarId} {b : BuiltinFun}
    {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Force (.Builtin b)) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Force (.Builtin b)) t₁) t₂ := by
  obtain ⟨tf, t₂, htf, ht₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨t₁, ht₁, rfl⟩ := lowerTotalExpr_forced1_unary htf
  exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩

omit sv in
private theorem envCleared_eq_of_find?_none {x : VarId} {Γ : List (VarId × Expr)}
    (h : Γ.find? (fun entry => entry.1 == x) = none) :
    envCleared x Γ = Γ := by
  rw [envCleared, List.filter_eq_self]
  intro entry hmem
  have hne := List.find?_eq_none.mp h entry hmem
  simpa using hne

/-! ## Builtin evaluation lemmas -/

theorem eval_dropList_nonneg {n : Int} (hn0 : 0 ≤ n) (hn64 : int64Ok n = true)
    (ty : BuiltinType) (l : List Const) :
    evalBuiltin .DropList [.VCon (.ConstList ty l), .VCon (.Integer n)] =
      some (.VCon (.ConstList ty (l.drop n.toNat))) := by
  rw [show [CekValue.VCon (.ConstList ty l), CekValue.VCon (.Integer n)] =
      [Const.ConstList ty l, .Integer n].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  simp only [int64Ok, Bool.and_eq_true, decide_eq_true_eq] at hn64
  have hnotlt : ¬ n < 0 := by omega
  have hlt63 : n < 9223372036854775808 := by
    have h2 := hn64.2
    have hpow : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
    omega
  rw [if_neg hnotlt, if_pos hlt63]
  rfl

theorem eval_indexArray_neg (ty : BuiltinType) (l : List Const) {i : Int} (hi : i < 0) :
    evalBuiltin .IndexArray [.VCon (.Integer i), .VCon (.ConstArray ty l)] = none := by
  rw [show [CekValue.VCon (.Integer i), CekValue.VCon (.ConstArray ty l)] =
      [Const.Integer i, .ConstArray ty l].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hnot0 : ¬ (0 ≤ i) := by omega
  have hcond : (int64Ok i && decide (0 ≤ i)) = false := by
    simp only [decide_eq_false hnot0, Bool.and_false]
  rw [if_neg (by simp [hcond])]
  rfl

theorem eval_lessThan_neg_nonneg {k : Int} (hkneg : k < 0) (hkabs : k.natAbs < 2 ^ 64)
    {len : Nat} (hlen : len < 2 ^ 64) :
    evalBuiltin .LessThanInteger [.VCon (.Integer (Int.ofNat len)), .VCon (.Integer k)] =
      some (.VCon (.Bool true)) := by
  rw [show [CekValue.VCon (.Integer (Int.ofNat len)), CekValue.VCon (.Integer k)] =
      [Const.Integer (Int.ofNat len), .Integer k].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hkok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hkabs
  have hlenok : cIntegerOk sv (Int.ofNat len) = true :=
    cIntegerOk_of_natAbs_lt sv (Int.ofNat len) (by rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact hlen)
  rw [Int.ofNat_eq_natCast] at hlenok
  rw [if_pos (by simp [hkok, hlenok])]
  have hlt : k < (len : Int) := by omega
  simp [hlt]

theorem eval_lessThanEquals_nonneg_neg {k : Int} (hkneg : k < 0) (hkabs : k.natAbs < 2 ^ 64)
    {len : Nat} (hlen : len < 2 ^ 64) :
    evalBuiltin .LessThanEqualsInteger [.VCon (.Integer k), .VCon (.Integer (Int.ofNat len))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer k), CekValue.VCon (.Integer (Int.ofNat len))] =
      [Const.Integer k, .Integer (Int.ofNat len)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hkok : cIntegerOk sv k = true := cIntegerOk_of_natAbs_lt sv k hkabs
  have hlenok : cIntegerOk sv (Int.ofNat len) = true :=
    cIntegerOk_of_natAbs_lt sv (Int.ofNat len) (by rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact hlen)
  rw [Int.ofNat_eq_natCast] at hlenok
  rw [if_pos (by simp [hkok, hlenok])]
  have hnotle : ¬ ((len : Int) ≤ k) := by omega
  simp [hnotle]

theorem eval_equals_nonneg_neg {k : Int} (hkneg : k < 0) (len : Nat) :
    evalBuiltin .EqualsInteger [.VCon (.Integer k), .VCon (.Integer (Int.ofNat len))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer k), CekValue.VCon (.Integer (Int.ofNat len))] =
      [Const.Integer k, .Integer (Int.ofNat len)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hne : ((len : Int) == k) = false := by
    by_cases h : ((len : Int) == k) = true
    · have heq : (len : Int) = k := by simpa using h
      omega
    · simpa using h
  simp [hne]

theorem eval_equals_neg_nonneg {k : Int} (hkneg : k < 0) (len : Nat) :
    evalBuiltin .EqualsInteger [.VCon (.Integer (Int.ofNat len)), .VCon (.Integer k)] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Integer (Int.ofNat len)), CekValue.VCon (.Integer k)] =
      [Const.Integer (Int.ofNat len), .Integer k].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  dsimp [evalBuiltinConst]
  have hne : (k == (len : Int)) = false := by
    by_cases h : (k == (len : Int)) = true
    · have heq : k = (len : Int) := by simpa using h
      omega
    · simpa using h
  simp [hne]

/-! ## `FactRel` soundness for all 5 deep algebraic rules -/

/-- Rule 1: `LengthOfArray (ListToArray (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy'))))`
    ⟶ `.Lit (.Integer items.length, .AtomicType .TypeInteger)`. -/
theorem lengthOfArray_listToArray_constList_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (elemTy elemTy' : BuiltinType) (items : List Const) :
    FactRel G PF Γ
      (.App (.Force (.Builtin .LengthOfArray))
        (.App (.Force (.Builtin .ListToArray))
          (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy')))))
      (.Lit (.Integer (Int.ofNat items.length), .AtomicType .TypeInteger)) := by
  intro env tm _ _ _ _ _ hlow
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary hlow
  obtain ⟨tlist, htlist, rfl⟩ := lowerTotalExpr_forced1_unary htarr
  rw [lowerTotalExpr_lit] at htlist; cases htlist
  refine ⟨.Constant (.Integer (Int.ofNat items.length), .AtomicType .TypeInteger),
    lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ _
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .LengthOfArray))
        (.Apply (.Force (.Builtin .ListToArray))
          (.Constant (.ConstList elemTy items, .TypeOperator (.TypeList elemTy'))))))
      (.ret π (.VCon (.Integer (Int.ofNat items.length)))) := by
    refine reaches_trans (reaches_of_steps 10 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray elemTy items)) ?_
    exact ret_builtin_final rfl rfl (eval_lengthOfArray elemTy items)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 2: `IndexArray (ListToArray (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy')))) (.Lit (.Integer i, .AtomicType .TypeInteger))`
    ⟶ `.Lit (c, elemTy)` when `int64Ok i`, `0 ≤ i`, and `items[i.toNat]? = some c`. -/
theorem indexArray_listToArray_constList_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (elemTy elemTy' : BuiltinType) (items : List Const) (i : Int) (c : Const)
    (hi64 : int64Ok i = true) (hi0 : 0 ≤ i) (hget : items[i.toNat]? = some c) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .IndexArray))
        (.App (.Force (.Builtin .ListToArray))
          (.Lit (.ConstList elemTy items, .TypeOperator (.TypeList elemTy')))))
        (.Lit (.Integer i, .AtomicType .TypeInteger)))
      (.Lit (c, elemTy)) := by
  intro env tm _ _ _ _ _ hlow
  obtain ⟨tarr, ti, htarr, hti, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at hti; cases hti
  obtain ⟨tlist, htlist, rfl⟩ := lowerTotalExpr_forced1_unary htarr
  rw [lowerTotalExpr_lit] at htlist; cases htlist
  refine ⟨.Constant (c, elemTy), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π _ _ _ _
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Force (.Builtin .IndexArray))
        (.Apply (.Force (.Builtin .ListToArray))
          (.Constant (.ConstList elemTy items, .TypeOperator (.TypeList elemTy')))))
        (.Constant (.Integer i, .AtomicType .TypeInteger))))
      (.ret π (.VCon c)) := by
    refine reaches_trans (reaches_of_steps 11 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray elemTy items)) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_indexArray_some elemTy items i c hi0 hi64 hget)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 3: `IndexArray (ListToArray (DropList (.Lit (.Integer n, _)) xs)) (.Lit (.Integer i, _))`
    ⟶ `IndexArray (ListToArray xs) (.Lit (.Integer (n + i), .AtomicType .TypeInteger))`
    when `0 ≤ n`, `0 ≤ i`, `int64Ok n`, `int64Ok i`, `int64Ok (n + i)`, and `knownList 64 Γ xs`. -/
theorem indexArray_listToArray_dropList_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {n i : Int} {tyn tyi : BuiltinType} {xs : Expr}
    (hn0 : 0 ≤ n) (hi0 : 0 ≤ i)
    (hn64 : int64Ok n = true) (hi64 : int64Ok i = true) (hni64 : int64Ok (n + i) = true)
    (hxs : Moist.MIR.Advanced.ByteListAlgebra.knownList 64 Γ xs = true) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .IndexArray))
        (.App (.Force (.Builtin .ListToArray))
          (.App (.App (.Force (.Builtin .DropList)) (.Lit (.Integer n, tyn))) xs)))
        (.Lit (.Integer i, tyi)))
      (.App (.App (.Force (.Builtin .IndexArray))
        (.App (.Force (.Builtin .ListToArray)) xs))
        (.Lit (.Integer (n + i), .AtomicType .TypeInteger))) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfxs : freshIn env xs = true := hfresh.1.2.2.2
  obtain ⟨tarr, ti, htarr, hti, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at hti; cases hti
  obtain ⟨tdrop, htdrop, rfl⟩ := lowerTotalExpr_forced1_unary htarr
  obtain ⟨tn, txs, htn, htxs, rfl⟩ := lowerTotalExpr_forced1_binary htdrop
  rw [lowerTotalExpr_lit] at htn; cases htn
  let rhsTerm : Term :=
    .Apply (.Apply (.Force (.Builtin .IndexArray)) (.Apply (.Force (.Builtin .ListToArray)) txs))
      (.Constant (.Integer (n + i), .AtomicType .TypeInteger))
  refine ⟨rhsTerm, ?_, ?_⟩
  · simp [rhsTerm, MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin,
      lowerTotalExpr_lit, htxs]
  · intro ρ π _ _ _ hF
    have hL : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .IndexArray))
          (.Apply (.Force (.Builtin .ListToArray))
            (.Apply (.Apply (.Force (.Builtin .DropList)) (.Constant (.Integer n, tyn))) txs)))
          (.Constant (.Integer i, tyi))))
        (.compute (.funV (.VBuiltin .DropList [.VCon (.Integer n)] (.one .argV)) ::
          .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer i, tyi)) ρ :: π) ρ txs) := by
      refine reaches_trans (reaches_of_steps 17 rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact reaches_of_steps 2 rfl
    have hR : Reaches (.compute π ρ rhsTerm)
        (.compute (.funV (.VBuiltin .ListToArray [] (.one .argV)) ::
          .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer (n + i), .AtomicType .TypeInteger)) ρ :: π) ρ txs) :=
      reaches_of_steps 11 rfl
    refine obsRefines_of_reaches hL hR ?_
    refine obsRefines_of_continuation ?_
    intro vxs hvxs
    have hlist := Moist.Verified.ShapeFacts.ByteListAlgebra.knownList_sound
      PF_hP 64 Γ xs hxs hF hd hfxs htxs hvxs
    cases vxs with
    | VCon c =>
      cases c with
      | ConstList ty items =>
        have hLmid : Reaches
            (.ret (.funV (.VBuiltin .DropList [.VCon (.Integer n)] (.one .argV)) ::
              .funV (.VBuiltin .ListToArray [] (.one .argV)) ::
              .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.Integer i, tyi)) ρ :: π) (.VCon (.ConstList ty items)))
            (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty (items.drop n.toNat))] (.one .argV)) :: π)
              (.VCon (.Integer i))) := by
          refine reaches_trans (ret_builtin_final rfl rfl (eval_dropList_nonneg hn0 hn64 ty items)) ?_
          refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray ty (items.drop n.toNat))) ?_
          refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
          exact halts_on_stack (halts_constant_of _ _) _
        have hRmid : Reaches
            (.ret (.funV (.VBuiltin .ListToArray [] (.one .argV)) ::
              .funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
              .arg (.Constant (.Integer (n + i), .AtomicType .TypeInteger)) ρ :: π)
              (.VCon (.ConstList ty items)))
            (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty items)] (.one .argV)) :: π)
              (.VCon (.Integer (n + i)))) := by
          refine reaches_trans (ret_builtin_final rfl rfl (eval_listToArray ty items)) ?_
          refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
          exact halts_on_stack (halts_constant_of _ _) _
        have hni0 : 0 ≤ n + i := by omega
        have hidx : (n + i).toNat = n.toNat + i.toNat := by omega
        cases hget : (items.drop n.toNat)[i.toNat]? with
        | some elem =>
          have hget' : items[(n + i).toNat]? = some elem := by
            rw [hidx, ← List.getElem?_drop]; exact hget
          have hfinL := reaches_trans hLmid
            (ret_builtin_final rfl rfl (eval_indexArray_some ty (items.drop n.toNat) i elem hi0 hi64 hget))
          have hfinR := reaches_trans hRmid
            (ret_builtin_final rfl rfl (eval_indexArray_some ty items (n + i) elem hni0 hni64 hget'))
          exact obsRefines_of_reaches hfinL hfinR (obsRefines_refl _)
        | none =>
          have hget' : items[(n + i).toNat]? = none := by
            rw [hidx, ← List.getElem?_drop]; exact hget
          have herrL : Reaches
              (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty (items.drop n.toNat))] (.one .argV)) :: π)
                (.VCon (.Integer i))) .error :=
            ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail,
              eval_indexArray_none ty (items.drop n.toNat) i hget]⟩
          have herrR : Reaches
              (.ret (.funV (.VBuiltin .IndexArray [.VCon (.ConstArray ty items)] (.one .argV)) :: π)
                (.VCon (.Integer (n + i)))) .error :=
            ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail,
              eval_indexArray_none ty items (n + i) hget']⟩
          exact obsRefines_of_errors (reaches_trans hLmid herrL) (reaches_trans hRmid herrR)
      | _ => simp [ListValue] at hlist
    | _ => simp [ListValue] at hlist

/-- Rule 4: `IndexArray arr (.Lit (.Integer i, tyi))` when `i < 0` and `knownArray 64 Γ arr`
    ⟶ `retainEvalTraceFree base Γ arr .Error`. -/
theorem indexArray_neg_factRel {G : VarId → Prop} (base : Nat) {Γ : List (VarId × Expr)}
    {arr : Expr} {i : Int} {tyi : BuiltinType}
    (hineg : i < 0) (hkarr : knownArray 64 Γ arr = true) :
    FactRel G PF Γ
      (.App (.App (.Force (.Builtin .IndexArray)) arr) (.Lit (.Integer i, tyi)))
      (retainEvalTraceFree base Γ arr .Error) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfarr : freshIn env arr = true := hfresh.1.2
  obtain ⟨tarr, ti, htarr, hti, rfl⟩ := lowerTotalExpr_forced1_binary hlow
  rw [lowerTotalExpr_lit] at hti; cases hti
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches (.compute π ρ (.Apply (.Apply (.Force (.Builtin .IndexArray)) tarr)
        (.Constant (.Integer i, tyi))))
        (.compute (.funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
          .arg (.Constant (.Integer i, tyi)) ρ :: π) ρ tarr) := fun π ρ =>
    reaches_of_steps 6 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
    intro ρ π henv _ _ hF
    obtain ⟨varr, hvarr⟩ := totalWithFacts_sound PF_hP 64 Γ arr htotal.1 hF hd hfarr
      (wellSized_of_wellFormed henv) htarr
    obtain ⟨ty, items, rfl⟩ := knownArray_sound PF_produces 64 Γ arr hkarr hF hd htarr hvarr
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Apply (.Force (.Builtin .IndexArray)) tarr)
          (.Constant (.Integer i, tyi))))
        .error := by
      refine reaches_trans (hhead π ρ) ?_
      refine reaches_trans (halts_on_stack hvarr _) ?_
      refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
      refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
      exact ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail,
        eval_indexArray_neg ty items hineg]⟩
    have htgt : Reaches (.compute π ρ .Error) .error := ⟨1, rfl⟩
    exact obsRefines_of_errors hsrc htgt
  · refine ⟨.Apply (.Lam 0 .Error) tarr, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htarr, lowerTotalExpr_error]; rfl
    · intro ρ π _ _ _ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro varr hvarr
      obtain ⟨ty, items, rfl⟩ := knownArray_sound PF_produces 64 Γ arr hkarr hF hd htarr hvarr
      have herrL : Reaches
          (.ret (.funV (.VBuiltin .IndexArray [] (.more .argV (.one .argV))) ::
            .arg (.Constant (.Integer i, tyi)) ρ :: π) (.VCon (.ConstArray ty items)))
          .error := by
        refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
        refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
        exact ⟨1, by dsimp [steps]; simp [step, ExpectedArgs.head, ExpectedArgs.tail,
          eval_indexArray_neg ty items hineg]⟩
      have herrR : Reaches
          (.ret (.funV (.VLam .Error ρ) :: π) (.VCon (.ConstArray ty items))) .error :=
        ⟨2, rfl⟩
      exact obsRefines_of_errors herrL herrR

/-- Rule 5a: `LessThanInteger (.Lit (.Integer k, tyk)) (LengthOfArray arr)` ⟶ `True`
    when `k < 0`, `k.natAbs < 2^64`, `knownBoundedArray 64 maxArrayBound Γ arr`, and
    `totalWithFacts 64 Γ arr`. -/
theorem lessThan_neg_lengthOfArray_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k : Int} {tyk : BuiltinType} {arr : Expr}
    (hkneg : k < 0) (hkabs : k.natAbs < 2 ^ 64)
    (hbound : knownBoundedArray 64 maxArrayBound Γ arr = true)
    (htotal : totalWithFacts 64 Γ arr = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanInteger) (.Lit (.Integer k, tyk)))
        (.App (.Force (.Builtin .LengthOfArray)) arr))
      (.Lit (.Bool true, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfarr : freshIn env arr = true := hfresh.2.2
  obtain ⟨tk, tlen, htk, htlen, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htk; cases htk
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary htlen
  refine ⟨.Constant (.Bool true, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨varr, hvarr⟩ := totalWithFacts_sound PF_hP 64 Γ arr htotal hF hd hfarr
    (wellSized_of_wellFormed henv) htarr
  obtain ⟨ty, items, rfl, hlen⟩ :=
    knownBoundedArray_sound PF_produces 64 maxArrayBound Γ arr hbound hF hd htarr hvarr
  rw [maxArrayBound_eq] at hlen
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanInteger) (.Constant (.Integer k, tyk)))
        (.Apply (.Force (.Builtin .LengthOfArray)) tarr)))
      (.ret π (.VCon (.Bool true))) := by
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 5 rfl) ?_
    refine reaches_trans (halts_on_stack hvarr _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfArray ty items)) ?_
    exact ret_builtin_final rfl rfl (eval_lessThan_neg_nonneg hkneg hkabs hlen)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 5b: `LessThanEqualsInteger (LengthOfArray arr) (.Lit (.Integer k, tyk))` ⟶ `False`. -/
theorem lessThanEquals_lengthOfArray_neg_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {arr : Expr} {k : Int} {tyk : BuiltinType}
    (hkneg : k < 0) (hkabs : k.natAbs < 2 ^ 64)
    (hbound : knownBoundedArray 64 maxArrayBound Γ arr = true)
    (htotal : totalWithFacts 64 Γ arr = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .LessThanEqualsInteger) (.App (.Force (.Builtin .LengthOfArray)) arr))
        (.Lit (.Integer k, tyk)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfarr : freshIn env arr = true := hfresh.1.2.2
  obtain ⟨tlen, tk, htlen, htk, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary htlen
  rw [lowerTotalExpr_lit] at htk; cases htk
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨varr, hvarr⟩ := totalWithFacts_sound PF_hP 64 Γ arr htotal hF hd hfarr
    (wellSized_of_wellFormed henv) htarr
  obtain ⟨ty, items, rfl, hlen⟩ :=
    knownBoundedArray_sound PF_produces 64 maxArrayBound Γ arr hbound hF hd htarr hvarr
  rw [maxArrayBound_eq] at hlen
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .LessThanEqualsInteger)
        (.Apply (.Force (.Builtin .LengthOfArray)) tarr))
        (.Constant (.Integer k, tyk))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 9 rfl) ?_
    refine reaches_trans (halts_on_stack hvarr _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfArray ty items)) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_lessThanEquals_nonneg_neg hkneg hkabs hlen)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 5c: `EqualsInteger (LengthOfArray arr) (.Lit (.Integer k, tyk))` ⟶ `False`. -/
theorem equals_lengthOfArray_neg_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {arr : Expr} {k : Int} {tyk : BuiltinType}
    (hkneg : k < 0)
    (hbound : knownBoundedArray 64 maxArrayBound Γ arr = true)
    (htotal : totalWithFacts 64 Γ arr = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsInteger) (.App (.Force (.Builtin .LengthOfArray)) arr))
        (.Lit (.Integer k, tyk)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfarr : freshIn env arr = true := hfresh.1.2.2
  obtain ⟨tlen, tk, htlen, htk, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary htlen
  rw [lowerTotalExpr_lit] at htk; cases htk
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨varr, hvarr⟩ := totalWithFacts_sound PF_hP 64 Γ arr htotal hF hd hfarr
    (wellSized_of_wellFormed henv) htarr
  obtain ⟨ty, items, rfl, _⟩ :=
    knownBoundedArray_sound PF_produces 64 maxArrayBound Γ arr hbound hF hd htarr hvarr
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger)
        (.Apply (.Force (.Builtin .LengthOfArray)) tarr))
        (.Constant (.Integer k, tyk))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 9 rfl) ?_
    refine reaches_trans (halts_on_stack hvarr _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfArray ty items)) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    exact ret_builtin_final rfl rfl (eval_equals_nonneg_neg hkneg items.length)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 5d: `EqualsInteger (.Lit (.Integer k, tyk)) (LengthOfArray arr)` ⟶ `False`. -/
theorem equals_neg_lengthOfArray_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k : Int} {tyk : BuiltinType} {arr : Expr}
    (hkneg : k < 0)
    (hbound : knownBoundedArray 64 maxArrayBound Γ arr = true)
    (htotal : totalWithFacts 64 Γ arr = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsInteger) (.Lit (.Integer k, tyk)))
        (.App (.Force (.Builtin .LengthOfArray)) arr))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfarr : freshIn env arr = true := hfresh.2.2
  obtain ⟨tk, tlen, htk, htlen, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htk; cases htk
  obtain ⟨tarr, htarr, rfl⟩ := lowerTotalExpr_forced1_unary htlen
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨varr, hvarr⟩ := totalWithFacts_sound PF_hP 64 Γ arr htotal hF hd hfarr
    (wellSized_of_wellFormed henv) htarr
  obtain ⟨ty, items, rfl, _⟩ :=
    knownBoundedArray_sound PF_produces 64 maxArrayBound Γ arr hbound hF hd htarr hvarr
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger) (.Constant (.Integer k, tyk)))
        (.Apply (.Force (.Builtin .LengthOfArray)) tarr)))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 4 rfl) ?_
    refine reaches_trans (halts_on_stack (halts_constant_of _ _) _) ?_
    refine reaches_trans (ret_builtin_partial_arg rfl rfl) ?_
    refine reaches_trans (reaches_of_steps 5 rfl) ?_
    refine reaches_trans (halts_on_stack hvarr _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_lengthOfArray ty items)) ?_
    exact ret_builtin_final rfl rfl (eval_equals_neg_nonneg hkneg items.length)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-! ## Step freshness, step `FactRel`, loop, and walk soundness -/

omit sv in
theorem arrayDeepLengthStep_fresh {x next : Expr} {env : List VarId}
    (h : arrayDeepLengthStep x = some next) : freshIn env next = true := by
  unfold arrayDeepLengthStep at h
  split at h
  · split at h
    · cases h; simp [freshIn]
    · cases h
  · cases h

omit sv in
theorem arrayDeepConstIndexStep_fresh {x next : Expr} {env : List VarId}
    (h : arrayDeepConstIndexStep x = some next) : freshIn env next = true := by
  unfold arrayDeepConstIndexStep at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; simp [freshIn]
        · cases h
      · cases h
    · cases h
  · cases h

omit sv in
theorem arrayDeepDropIndexStep_fresh {Γ : List (VarId × Expr)} {x next : Expr}
    {env : List VarId} (hx : freshIn env x = true)
    (h : arrayDeepDropIndexStep Γ x = some next) : freshIn env next = true := by
  unfold arrayDeepDropIndexStep at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, ⟨trivial, hx.1.2.2.2⟩⟩, trivial⟩
    · cases h
  · cases h

theorem arrayDeepNegIndexStep_fresh {base : Nat} {Γ : List (VarId × Expr)} {x next : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true)
    (h : arrayDeepNegIndexStep base Γ x = some next) : freshIn env next = true := by
  unfold arrayDeepNegIndexStep at h
  split at h
  · split at h
    · cases h
      simp only [freshIn, Bool.and_eq_true] at hx
      exact retainEvalTraceFree_fresh hG hx.1.2 (by simp [freshIn])
    · cases h
  · cases h

omit sv in
theorem arrayDeepNegBoundStep_fresh {Γ : List (VarId × Expr)} {x next : Expr}
    {env : List VarId} (h : arrayDeepNegBoundStep Γ x = some next) :
    freshIn env next = true := by
  unfold arrayDeepNegBoundStep at h
  split at h <;> first
    | cases h
    | (split at h
       · cases h; simp [freshIn]
       · cases h)

theorem arrayDeepDecreasingStep_fresh {base : Nat} {Γ : List (VarId × Expr)} {x next : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true)
    (h : arrayDeepDecreasingStep base Γ x = some next) : freshIn env next = true := by
  unfold arrayDeepDecreasingStep at h
  rcases h1 : arrayDeepLengthStep x with _ | r1
  · rw [h1] at h
    rcases h2 : arrayDeepConstIndexStep x with _ | r2
    · rw [h2] at h
      rcases h3 : arrayDeepDropIndexStep Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : arrayDeepNegIndexStep base Γ x with _ | r4
        · rw [h4] at h
          exact arrayDeepNegBoundStep_fresh (by simpa [Option.orElse] using h)
        · rw [h4] at h; cases h; exact arrayDeepNegIndexStep_fresh hG hx h4
      · rw [h3] at h; cases h; exact arrayDeepDropIndexStep_fresh hx h3
    · rw [h2] at h; cases h; exact arrayDeepConstIndexStep_fresh h2
  · rw [h1] at h; cases h; exact arrayDeepLengthStep_fresh h1

theorem arrayDeepLoop_fresh (base : Nat) (Γ : List (VarId × Expr)) :
    ∀ (x : Expr) {env : List VarId}, (∀ y ∈ env, GenSafe base y) →
      freshIn env x = true → freshIn env (arrayDeepLoop base Γ x) = true
  | x, env, hG, hx => by
    rw [arrayDeepLoop]
    split
    · next hsome =>
      have hmem := Option.get_mem hsome
      exact arrayDeepLoop_fresh base Γ _ hG (arrayDeepDecreasingStep_fresh hG hx hmem)
    · exact hx
termination_by x => exprSize x
decreasing_by
  exact arrayDeepDecreasingStep_decreases (Option.get_mem (by assumption))

theorem arrayDeepLengthStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x next : Expr}
    (h : arrayDeepLengthStep x = some next) : FactRel G PF Γ x next := by
  unfold arrayDeepLengthStep at h
  split at h
  · rename_i elemTy items elemTy'
    split at h
    · cases h
      exact lengthOfArray_listToArray_constList_factRel elemTy elemTy' items
    · cases h
  · cases h

theorem arrayDeepConstIndexStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x next : Expr}
    (h : arrayDeepConstIndexStep x = some next) : FactRel G PF Γ x next := by
  unfold arrayDeepConstIndexStep at h
  split at h
  · rename_i elemTy items elemTy' i
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      split at h
      · rename_i c hget
        split at h
        · cases h
          exact indexArray_listToArray_constList_factRel elemTy elemTy' items i c
            hcond.1.2 hcond.2 hget
        · cases h
      · cases h
    · cases h
  · cases h

theorem arrayDeepDropIndexStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x next : Expr}
    (h : arrayDeepDropIndexStep Γ x = some next) : FactRel G PF Γ x next := by
  unfold arrayDeepDropIndexStep at h
  split at h
  · rename_i n tyn xs i tyi
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact indexArray_listToArray_dropList_factRel hcond.1.1.1.1.1 hcond.1.1.1.1.2
        hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2
    · cases h
  · cases h

theorem arrayDeepNegIndexStep_factRel {G : VarId → Prop} (base : Nat) {Γ : List (VarId × Expr)}
    {x next : Expr} (h : arrayDeepNegIndexStep base Γ x = some next) : FactRel G PF Γ x next := by
  unfold arrayDeepNegIndexStep at h
  split at h
  · rename_i arr i tyi
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact indexArray_neg_factRel base hcond.1 hcond.2
    · cases h
  · cases h

theorem arrayDeepNegBoundStep_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)} {x next : Expr}
    (h : arrayDeepNegBoundStep Γ x = some next) : FactRel G PF Γ x next := by
  unfold arrayDeepNegBoundStep at h
  split at h
  · rename_i k tyk arr
    split at h
    · rename_i hcond
      cases h
      simp only [isNegLengthBound, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact lessThan_neg_lengthOfArray_factRel hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2
    · cases h
  · rename_i arr k tyk
    split at h
    · rename_i hcond
      cases h
      simp only [isNegLengthBound, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact lessThanEquals_lengthOfArray_neg_factRel hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2 hcond.1.2
    · cases h
  · rename_i arr k tyk
    split at h
    · rename_i hcond
      cases h
      simp only [isNegLengthBound, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact equals_lengthOfArray_neg_factRel hcond.1.1.1.1 hcond.1.1.2 hcond.1.2
    · cases h
  · rename_i k tyk arr
    split at h
    · rename_i hcond
      cases h
      simp only [isNegLengthBound, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact equals_neg_lengthOfArray_factRel hcond.1.1.1.1 hcond.1.1.2 hcond.1.2
    · cases h
  · cases h

theorem arrayDeepDecreasingStep_factRel {G : VarId → Prop} (base : Nat) {Γ : List (VarId × Expr)}
    {x next : Expr} (h : arrayDeepDecreasingStep base Γ x = some next) : FactRel G PF Γ x next := by
  unfold arrayDeepDecreasingStep at h
  rcases h1 : arrayDeepLengthStep x with _ | r1
  · rw [h1] at h
    rcases h2 : arrayDeepConstIndexStep x with _ | r2
    · rw [h2] at h
      rcases h3 : arrayDeepDropIndexStep Γ x with _ | r3
      · rw [h3] at h
        rcases h4 : arrayDeepNegIndexStep base Γ x with _ | r4
        · rw [h4] at h
          exact arrayDeepNegBoundStep_factRel (by simpa [Option.orElse] using h)
        · rw [h4] at h; cases h; exact arrayDeepNegIndexStep_factRel base h4
      · rw [h3] at h; cases h; exact arrayDeepDropIndexStep_factRel h3
    · rw [h2] at h; cases h; exact arrayDeepConstIndexStep_factRel h2
  · rw [h1] at h; cases h; exact arrayDeepLengthStep_factRel h1

theorem arrayDeepLoop_factRel (base : Nat) (Γ : List (VarId × Expr)) :
    ∀ (x : Expr), FactRel (GenSafe base) PF Γ x (arrayDeepLoop base Γ x)
  | x => by
    rw [arrayDeepLoop]
    split
    · next hsome =>
      have hmem := Option.get_mem hsome
      exact (arrayDeepDecreasingStep_factRel base hmem).trans
        (arrayDeepLoop_factRel base Γ _)
        (fun _ hG hx => arrayDeepDecreasingStep_fresh hG hx hmem)
    · exact FactRel.refl _ _ _ _
termination_by x => exprSize x
decreasing_by
  exact arrayDeepDecreasingStep_decreases (Option.get_mem (by assumption))

omit sv in
theorem arrayDeepBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (arrayDeepWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (arrayDeepWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (arrayDeepBindings base Γ bindings).1
          (arrayDeepWalk base (arrayDeepBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [arrayDeepBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [arrayDeepBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      arrayDeepBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, arrayDeepWalk base Γ r) :: envCleared x Γ)
        (x :: env) (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem arrayDeepWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (arrayDeepWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := arrayDeepBindings_fresh base body
      (fun Γ' env' hG' hf' => arrayDeepWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => arrayDeepWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, arrayDeepWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, arrayDeepWalk_fresh base b (envCleared x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply arrayDeepLoop_fresh base Γ _ hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨arrayDeepWalk_fresh base f Γ env hG (by omega) hf.1,
      arrayDeepWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact arrayDeepWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact arrayDeepWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact arrayDeepWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [arrayDeepWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨arrayDeepWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact arrayDeepWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [arrayDeepWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [arrayDeepWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [arrayDeepWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [arrayDeepWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

theorem arrayDeepBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (arrayDeepWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (arrayDeepWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (arrayDeepWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (arrayDeepWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (arrayDeepBindings base Γ bindings).1
            (arrayDeepWalk base (arrayDeepBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [arrayDeepBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    intro env t hG hd hfresh hk hsc hlow
    rw [arrayDeepBindings.eq_2]
    simp only []
    have hfr' := hfresh
    rw [freshIn_let_cons, freshIn_let_single] at hfr'
    simp only [Bool.and_eq_true] at hfr'
    have hclear : envCleared x Γ = Γ := envCleared_eq_of_find?_none (find?_none_of_unbound hk hfr'.1.2)
    rw [hclear]
    have ih := arrayDeepBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, arrayDeepWalk base Γ r) :: Γ)
    have hstep := (FactRel.let_single (er := er) (arrayDeepWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)
    exact hstep env t hG hd hfresh hk hsc hlow

theorem arrayDeepWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (arrayDeepWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [arrayDeepWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := arrayDeepBindings_factRel base body
      (fun Γ' => arrayDeepWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => arrayDeepWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => arrayDeepWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => arrayDeepWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    intro env t hG hd hfresh hk hsc hlow
    rw [arrayDeepWalk.eq_2]
    have hfresh' := hfresh
    simp only [freshIn, Bool.and_eq_true] at hfresh'
    rw [envCleared_eq_of_find?_none (find?_none_of_unbound hk hfresh'.1)]
    simp only [maxUidExpr] at hmax
    exact (arrayDeepWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
      env t hG hd hfresh hk hsc hlow
  | .Fix f b, Γ, hmax => by
    intro env t hG hd hfresh hk hsc hlow
    rw [arrayDeepWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [arrayDeepWalk.eq_2]
      have hfresh' := hfresh
      simp only [freshIn, Bool.and_eq_true] at hfresh'
      have hf_none := find?_none_of_unbound hk hfresh'.1
      have hx_env : (envLookupT env x).isNone = true := by
        have hfx := hfresh'.2.1
        rw [envLookupT_cons] at hfx
        split at hfx
        · cases hfx
        · simpa using hfx
      have hx_none := find?_none_of_unbound hk hx_env
      rw [envCleared_eq_of_find?_none hf_none, envCleared_eq_of_find?_none hx_none]
      simp only [maxUidExpr] at hmax
      exact (arrayDeepWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
        env t hG hd hfresh hk hsc hlow
    | _ =>
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [arrayDeepWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((arrayDeepWalk_factRel base f Γ (by omega)).app
      (arrayDeepWalk_factRel base a Γ (by omega))).trans (arrayDeepLoop_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨arrayDeepWalk_fresh base f Γ env hG (by omega) hf.1,
      arrayDeepWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [arrayDeepWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (arrayDeepWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [arrayDeepWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (arrayDeepWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [arrayDeepWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      arrayDeepWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [arrayDeepWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (arrayDeepWalk base Γ c) :=
      fun c hc => arrayDeepWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (arrayDeepWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [arrayDeepWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [arrayDeepWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [arrayDeepWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [arrayDeepWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.ArrayDeepAlgebra

namespace Moist.Verified.ArrayDeepAlgebra

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.ArrayDeepAlgebra

/-- Pass W2-M29 (`simplifyArrayDeep`) refines its input under every `SemVariant` (`C` and `E`). -/
theorem simplifyArrayDeep_refines (e : Expr) :
    MIRCtxRefines e (simplifyArrayDeep e) := by
  unfold simplifyArrayDeep
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (arrayDeepWalk_factRel (maxUidExpr (uniqueOptimizationBinders e) + 1) _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.ArrayDeepAlgebra
