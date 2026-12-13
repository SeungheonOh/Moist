import Lean
import Moist.MIR.Optimize.Advanced.DataEqualityAlgebra
import Moist.Verified.DataIdentitySoundness
import Moist.Verified.ByteListAlgebraSoundness

variable [sv : Moist.CEK.SemVariant]

/-! # Soundness of Data Equality & Pair/UnConstr Algebraic Simplifications (`simplifyDataEquality`)

Proves `Moist.Verified.DataEqualityAlgebra.simplifyDataEquality_refines :
  MIRCtxRefines e (simplifyDataEquality e)` for every `SemVariant` (`C` and `E`):

1. `resolveConstrArg_sound` and `resolveConstrArg_scoped` for wildcard-annotated
   integer constructor tags under `FactsHold PF`.
2. `FactRel` soundness for all 7 algebraic rewrite rules (covering both symmetric
   operand orders for `EqualsData` Rules 1–4, direct and `.Var d` forms for
   `FstPair`/`SndPair (UnConstrData ...)` Rules 5–6, and `MkPairData` eta Rule 7).
3. Freshness preservation (`dataEqualityWalk_fresh`), `FactRel` for `dataEqualityWalk`,
   and top-level `simplifyDataEquality_refines`.
-/

namespace Moist.Verified.ShapeFacts.DataEqualityAlgebra

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.DataEqualityAlgebra
open Moist.MIR.Advanced (knownInteger knownDataList knownPairDataList totalWithFacts
  exprSize_pos exprSize_lt_of_mem exprSizeBinds_mem_lt)
open Moist.MIR.Advanced.DataIdentity (boundedByteString knownDataPair isPureAtomOrDataLit)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.DataIdentity
  (boundedByteString_sound knownDataPair_sound isPureAtomOrDataLit_fresh cByteStringOk_of_size_le
   lowerTotalExpr_unary_builtin lowerTotalExpr_binary)
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (retainEvalTraceFree_fresh ret_builtin_final ret_builtin_partial ret_builtin_partial_arg
   lowerTotalExpr_forced1_unary)

/-! ## Local lowering and builtin helpers -/

omit sv in
private theorem lowerTotalExpr_forced2_unary {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Force (.Builtin b))) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Force (.Force (.Builtin b))) te := by
  obtain ⟨tf, te, htf, hte, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tf2, htf2, rfl⟩ := lowerTotalExpr_force_some htf
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf2
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
private theorem byteArray_beq_comm (a b : ByteArray) : (a == b) = (b == a) := by
  change a.data.isEqv b.data (fun x y => decide (x = y)) =
    b.data.isEqv a.data (fun x y => decide (x = y))
  have h1 : a.data.isEqv b.data (fun x y => decide (x = y)) = true ↔ a.data = b.data := by
    rw [Array.isEqv_iff_rel]
    constructor
    · intro ⟨hlen, hrel⟩
      exact Array.ext hlen (fun i hi₁ _ => by
        simpa [decide_eq_true_eq] using hrel i hi₁)
    · intro heq; rw [heq]; exact ⟨rfl, fun i _ => by simp⟩
  have h2 : b.data.isEqv a.data (fun x y => decide (x = y)) = true ↔ b.data = a.data := by
    rw [Array.isEqv_iff_rel]
    constructor
    · intro ⟨hlen, hrel⟩
      exact Array.ext hlen (fun i hi₁ _ => by
        simpa [decide_eq_true_eq] using hrel i hi₁)
    · intro heq; rw [heq]; exact ⟨rfl, fun i _ => by simp⟩
  cases h : a.data.isEqv b.data (fun x y => decide (x = y)) with
  | true => exact (h2.mpr (h1.mp h).symm).symm
  | false =>
    cases h' : b.data.isEqv a.data (fun x y => decide (x = y)) with
    | true => exact absurd (h1.mpr (h2.mp h').symm) (by simp [h])
    | false => rfl

private theorem evalBuiltin_constrData_some {wa : CekValue} {k : Int} {v : CekValue}
    (h : evalBuiltin .ConstrData [wa, .VCon (.Integer k)] = some v) :
    ∃ elems ds, wa = .VCon (.ConstList dataType elems) ∧
      constListToData elems = some ds ∧
      v = .VCon (.Data (.Constr k ds)) := by
  have hpt : evalBuiltinPassThrough .ConstrData [wa, .VCon (.Integer k)] = none := by
    cases wa <;> rfl
  rw [evalBuiltin, hpt] at h
  cases hwa : wa with
  | VCon cwa =>
    rw [hwa] at h
    rw [show [CekValue.VCon cwa, .VCon (.Integer k)] =
        [cwa, .Integer k].map CekValue.VCon from rfl,
      extractConsts_map] at h
    dsimp only at h
    cases hc : evalBuiltinConst .ConstrData [cwa, .Integer k] with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc] at h; cases h
      cases cwa with
      | ConstList ty elems =>
        change (if (decide (ty = dataType) && (!sv.ensurable || word64Ok k)) = true then
          (constListToData elems).bind (fun v => pure (Const.Data (.Constr k v)))
        else none) = some c' at hc
        split at hc
        · rename_i hty
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hty
          cases hds : constListToData elems with
          | none => simp [hds] at hc
          | some ds =>
            simp [hds] at hc
            cases hc
            exact ⟨elems, ds, by rw [hty.1], hds, rfl⟩
        · cases hc
      | _ => cases hc
  | _ => simp [hwa, extractConsts] at h

omit sv in
private theorem constListToData_eq_some_map :
    ∀ (elems : List Const) {ds : List Moist.Plutus.Data},
      constListToData elems = some ds → elems = ds.map Const.Data
  | [], ds, h => by simp [constListToData] at h; subst h; rfl
  | c :: cs, ds, h => by
    cases c with
    | Data d =>
      cases hcs : constListToData cs with
      | none => simp [constListToData, hcs] at h
      | some ds' =>
        simp [constListToData, hcs] at h
        subst h
        simp [constListToData_eq_some_map cs hcs]
    | _ => simp [constListToData] at h

private theorem eval_constrData_word64 (k : Int) (hw64 : word64Ok k = true)
    (ds : List Moist.Plutus.Data) :
    evalBuiltin .ConstrData [.VCon (.dataList ds), .VCon (.Integer k)] =
      some (.VCon (.Data (.Constr k ds))) := by
  rw [show [CekValue.VCon (.dataList ds), .VCon (.Integer k)] =
      [Const.dataList ds, .Integer k].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  change Option.map CekValue.VCon
    (if (decide (dataType = dataType) && (!sv.ensurable || word64Ok k)) = true then
      (constListToData (ds.map Const.Data)).bind (fun v => pure (Const.Data (.Constr k v)))
    else none) = _
  have htrue : (decide (dataType = dataType) && (!sv.ensurable || word64Ok k)) = true := by
    simp [hw64]
  rw [if_pos htrue, constListToData_map]
  rfl

private theorem eval_unConstrData (k : Int) (ds : List Moist.Plutus.Data) :
    evalBuiltin .UnConstrData [.VCon (.Data (.Constr k ds))] =
      some (.VCon (.Pair (.Integer k, .dataList ds))) := by
  rw [show [CekValue.VCon (.Data (.Constr k ds))] =
      [Const.Data (.Constr k ds)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_fstPair_constr (k : Int) (ds : List Moist.Plutus.Data) :
    evalBuiltin .FstPair [.VCon (.Pair (.Integer k, .dataList ds))] =
      some (.VCon (.Integer k)) := by
  rw [show [CekValue.VCon (.Pair (.Integer k, .dataList ds))] =
      [Const.Pair (.Integer k, .dataList ds)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_sndPair_constr (k : Int) (ds : List Moist.Plutus.Data) :
    evalBuiltin .SndPair [.VCon (.Pair (.Integer k, .dataList ds))] =
      some (.VCon (.dataList ds)) := by
  rw [show [CekValue.VCon (.Pair (.Integer k, .dataList ds))] =
      [Const.Pair (.Integer k, .dataList ds)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

/-! ## `resolveConstrArg` soundness and scoping -/

theorem resolveConstrArg_sound :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : Int} {fields : Expr}
      {env : List VarId} {ρ : CekEnv} {t : Term} {v : CekValue},
      resolveConstrArg n Γ e = some (k, fields) → FactsHold PF Γ env ρ → EnvDistinct env →
      lowerTotalExpr env e = some t → Halts ρ t v →
      ∃ j ≤ env.length, ∃ tfields wfields ds,
        lowerTotalExpr (env.drop j) fields = some tfields ∧
        Halts (dropEnv j ρ) tfields wfields ∧
        wfields = .VCon (.dataList ds) ∧
        v = .VCon (.Data (.Constr k ds)) := by
  intro n
  induction n with
  | zero => intro Γ e k fields env ρ t v h; simp [resolveConstrArg] at h
  | succ n ih =>
    intro Γ e k fields env ρ t v h hfacts hd hlow hv
    cases e with
    | Var x =>
      simp only [resolveConstrArg] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨j₁, hj₁, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨t', ht', hv'⟩ := PF_produces _ _ _ _ hp
        obtain ⟨j₂, hj₂, tfields, wfields, ds, htf, hwf, rfl, rfl⟩ :=
          ih Γ entry.2 (by simpa using h) hfacts' hd' ht' hv'
        refine ⟨j₁ + j₂, ?_, tfields, .VCon (.dataList ds), ds, ?_, ?_, rfl, rfl⟩
        · simp at hj₂; omega
        · rw [← List.drop_drop]; exact htf
        · rw [← dropEnv_add]; exact hwf
    | App f fs =>
      cases f with
      | App g tagExpr =>
        cases g with
        | Builtin b =>
          cases b <;> (try simp [resolveConstrArg] at h)
          cases tagExpr with
          | Lit lit =>
            obtain ⟨ctag, tytag⟩ := lit
            cases ctag with
            | Integer tag =>
              dsimp only [resolveConstrArg] at h
              cases h
              obtain ⟨ttag, tfs, httag, htfs, rfl⟩ := lowerTotalExpr_binary hlow
              rw [lowerTotalExpr_lit] at httag; cases httag
              obtain ⟨wf, wfs, hwf, hwfs, rest⟩ := halts_apply hv
              obtain ⟨wg, wtag, hwg, hwtag, rest1⟩ := halts_apply hwf
              rw [halts_builtin hwg] at rest1
              rw [halts_constant hwtag] at rest1
              have hwf' : wf = .VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV) := by
                rcases apply_reaches rest1 with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
                · cases imp
                · cases heq
                  rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
                  · cases ht; rfl
                  · cases ht
              subst hwf'
              have hev : evalBuiltin .ConstrData [wfs, .VCon (.Integer k)] = some v := by
                rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
                · cases imp
                · cases heq
                  rcases hres' with ⟨_, ht, _⟩ | ⟨_, hev⟩
                  · cases ht
                  · exact hev
              obtain ⟨elems, ds, hwa, hds, rfl⟩ := evalBuiltin_constrData_some hev
              subst hwa
              refine ⟨0, Nat.zero_le _, tfs, .VCon (.ConstList dataType elems), ds,
                by simpa using htfs, hwfs, ?_, rfl⟩
              rw [constListToData_eq_some_map elems hds]; rfl
            | _ => dsimp only [resolveConstrArg] at h; cases h
          | _ => dsimp only [resolveConstrArg] at h; cases h
        | _ => dsimp only [resolveConstrArg] at h; cases h
      | _ => dsimp only [resolveConstrArg] at h; cases h
    | _ => dsimp only [resolveConstrArg] at h; cases h

omit sv in
theorem resolveConstrArg_scoped :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {k : Int} {y : VarId}
      (env₀ : List VarId),
      resolveConstrArg n Γ e = some (k, .Var y) →
      FactsScoped Γ env₀ → EnvDistinct env₀ →
      (lowerTotalExpr env₀ e).isSome = true →
      ∃ j ≤ env₀.length, (lowerTotalExpr (env₀.drop j) (.Var y)).isSome = true := by
  intro n
  induction n with
  | zero => intro Γ e k y env₀ h; simp [resolveConstrArg] at h
  | succ n ih =>
    intro Γ e k y env₀ h hsc₀ hd₀ hlow₀
    cases e with
    | Var x =>
      simp only [resolveConstrArg] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        rw [lowerTotalExpr_var] at hlow₀
        cases hi₀ : envLookupT env₀ x with
        | none => rw [hi₀] at hlow₀; simp at hlow₀
        | some ix₀ =>
          obtain ⟨j₁, hj₁lt, hj₁le, hlow₁⟩ := hsc₀ x entry ix₀ hf hi₀
          obtain ⟨j₂, hj₂, hlow₂⟩ := ih Γ entry.2 (env₀.drop j₁) (by simpa using h)
            (hsc₀.drop hd₀ j₁) (hd₀.drop j₁) hlow₁
          refine ⟨j₁ + j₂, ?_, ?_⟩
          · simp at hj₂; omega
          · rw [← List.drop_drop]; exact hlow₂
    | App f fs =>
      cases f with
      | App g tagExpr =>
        cases g with
        | Builtin b =>
          cases b <;> (try simp [resolveConstrArg] at h)
          cases tagExpr with
          | Lit lit =>
            obtain ⟨ctag, tytag⟩ := lit
            cases ctag with
            | Integer _ =>
              dsimp only [resolveConstrArg] at h
              cases h
              rw [MIR.lowerTotalExpr_app] at hlow₀
              cases hfl : lowerTotalExpr env₀ _ with
              | none => rw [hfl] at hlow₀; simp at hlow₀
              | some _ =>
                rw [hfl] at hlow₀
                cases hfsl : lowerTotalExpr env₀ (.Var y) with
                | none => rw [hfsl] at hlow₀; simp at hlow₀
                | some _ => exact ⟨0, Nat.zero_le _, by simp [hfsl]⟩
            | _ => dsimp only [resolveConstrArg] at h; cases h
          | _ => dsimp only [resolveConstrArg] at h; cases h
        | _ => dsimp only [resolveConstrArg] at h; cases h
      | _ => dsimp only [resolveConstrArg] at h; cases h
    | _ => dsimp only [resolveConstrArg] at h; cases h

/-! ## `FactRel` proofs for Rules 1–4 (`EqualsData` against `Data` literals) -/

/-- Rule 1a: `EqualsData (IData a) (.Lit (.Data (.I k), ty))` ⟶ `EqualsInteger a (.Lit (.Integer k, TypeInteger))`
    when `knownInteger 64 Γ a`. -/
theorem equalsData_iData_lit_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a : Expr} {k : Int} {ty : BuiltinType} (hk : knownInteger 64 Γ a = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.App (.Builtin .IData) a)) (.Lit (.Data (.I k), ty)))
      (.App (.App (.Builtin .EqualsInteger) a) (.Lit (.Integer k, .AtomicType .TypeInteger))) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tia, tlit, htia, htlit, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin htia
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) ta) (.Constant (.Integer k, .AtomicType .TypeInteger)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .IData) ta))
        (.Constant (.Data (.I k), ty))))
      (.compute (.funV (.VBuiltin .IData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.I k), ty)) ρ :: π) ρ ta) :=
    reaches_of_steps 7 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger) ta)
        (.Constant (.Integer k, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨i, rfl⟩ := knownInteger_sound PF_produces 64 Γ a hk hF hd hta hva
  have hev_id : evalBuiltin .IData [.VCon (.Integer i)] = some (.VCon (.Data (.I i))) := rfl
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.I k)), .VCon (.Data (.I i))] =
      some (.VCon (.Bool (i == k))) := by
    rw [show [CekValue.VCon (.Data (.I k)), .VCon (.Data (.I i))] =
        [Const.Data (.I k), .Data (.I i)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have hev_ei : evalBuiltin .EqualsInteger [.VCon (.Integer k), .VCon (.Integer i)] =
      some (.VCon (.Bool (i == k))) := by
    rw [show [CekValue.VCon (.Integer k), .VCon (.Integer i)] =
        [Const.Integer k, .Integer i].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .IData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.I k), ty)) ρ :: π) (.VCon (.Integer i)))
      (.ret π (.VCon (.Bool (i == k)))) := ⟨5, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_id, hev_ed]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) (.VCon (.Integer i)))
      (.ret π (.VCon (.Bool (i == k)))) := ⟨4, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_ei]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 1b (symmetric): `EqualsData (.Lit (.Data (.I k), ty)) (IData a)` ⟶
    `EqualsInteger a (.Lit (.Integer k, TypeInteger))` when `knownInteger 64 Γ a`. -/
theorem equalsData_lit_iData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a : Expr} {k : Int} {ty : BuiltinType} (hk : knownInteger 64 Γ a = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.Lit (.Data (.I k), ty))) (.App (.Builtin .IData) a))
      (.App (.App (.Builtin .EqualsInteger) a) (.Lit (.Integer k, .AtomicType .TypeInteger))) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tlit, tia, htlit, htia, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin htia
  refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) ta) (.Constant (.Integer k, .AtomicType .TypeInteger)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Constant (.Data (.I k), ty)))
        (.Apply (.Builtin .IData) ta)))
      (.compute (.funV (.VBuiltin .IData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.I k))] (.one .argV)) :: π) ρ ta) :=
    reaches_of_steps 10 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger) ta)
        (.Constant (.Integer k, .AtomicType .TypeInteger))))
      (.compute (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨i, rfl⟩ := knownInteger_sound PF_produces 64 Γ a hk hF hd hta hva
  have hev_id : evalBuiltin .IData [.VCon (.Integer i)] = some (.VCon (.Data (.I i))) := rfl
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.I i)), .VCon (.Data (.I k))] =
      some (.VCon (.Bool (k == i))) := by
    rw [show [CekValue.VCon (.Data (.I i)), .VCon (.Data (.I k))] =
        [Const.Data (.I i), .Data (.I k)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have hev_ei : evalBuiltin .EqualsInteger [.VCon (.Integer k), .VCon (.Integer i)] =
      some (.VCon (.Bool (i == k))) := by
    rw [show [CekValue.VCon (.Integer k), .VCon (.Integer i)] =
        [Const.Integer k, .Integer i].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have hki : (k == i) = (i == k) := by
    cases h : (k == i)
    · cases h' : (i == k) with
      | false => rfl
      | true => have := beq_iff_eq.mp h'; subst this; simp at h
    · have := beq_iff_eq.mp h; subst this; simp
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .IData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.I k))] (.one .argV)) :: π) (.VCon (.Integer i)))
      (.ret π (.VCon (.Bool (i == k)))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_id, hev_ed, hki]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Integer k, .AtomicType .TypeInteger)) ρ :: π) (.VCon (.Integer i)))
      (.ret π (.VCon (.Bool (i == k)))) := ⟨4, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_ei]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 2a: `EqualsData (BData a) (.Lit (.Data (.B bs), ty))` ⟶
    `EqualsByteString a (.Lit (.ByteString bs, TypeByteString))`
    when `boundedByteString 64 Γ a` and `bs.size ≤ 65536`. -/
theorem equalsData_bData_lit_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a : Expr} {bs : ByteArray} {ty : BuiltinType}
    (hba : boundedByteString 64 Γ a = true) (hsz : bs.size ≤ maxBoundByteString) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.App (.Builtin .BData) a)) (.Lit (.Data (.B bs), ty)))
      (.App (.App (.Builtin .EqualsByteString) a)
        (.Lit (.ByteString bs, .AtomicType .TypeByteString))) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tba, tlit, htba, htlit, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin htba
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta)
      (.Constant (.ByteString bs, .AtomicType .TypeByteString)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .BData) ta))
        (.Constant (.Data (.B bs), ty))))
      (.compute (.funV (.VBuiltin .BData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.B bs), ty)) ρ :: π) ρ ta) :=
    reaches_of_steps 7 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) ta)
        (.Constant (.ByteString bs, .AtomicType .TypeByteString))))
      (.compute (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.ByteString bs, .AtomicType .TypeByteString)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨ba, rfl, hoka⟩ := boundedByteString_sound PF_produces 64 Γ a hba hF hd hta hva
  have hokb : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs hsz
  have hev_bd : evalBuiltin .BData [.VCon (.ByteString ba)] = some (.VCon (.Data (.B ba))) := rfl
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.B bs)), .VCon (.Data (.B ba))] =
      some (.VCon (.Bool (ba == bs))) := by
    rw [show [CekValue.VCon (.Data (.B bs)), .VCon (.Data (.B ba))] =
        [Const.Data (.B bs), .Data (.B ba)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    change Option.map CekValue.VCon (some (Const.Bool (Plutus.Data.B ba == Plutus.Data.B bs))) = _
    have : (Plutus.Data.B ba == Plutus.Data.B bs) = (ba == bs) := rfl
    rw [this]; rfl
  have hev_eb : evalBuiltin .EqualsByteString [.VCon (.ByteString bs), .VCon (.ByteString ba)] =
      some (.VCon (.Bool (ba == bs))) := by
    rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString ba)] =
        [Const.ByteString bs, .ByteString ba].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hoka, hokb])]
    rfl
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .BData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.B bs), ty)) ρ :: π) (.VCon (.ByteString ba)))
      (.ret π (.VCon (.Bool (ba == bs)))) := ⟨5, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_bd, hev_ed]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.ByteString bs, .AtomicType .TypeByteString)) ρ :: π)
        (.VCon (.ByteString ba)))
      (.ret π (.VCon (.Bool (ba == bs)))) := ⟨4, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_eb]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 2b (symmetric): `EqualsData (.Lit (.Data (.B bs), ty)) (BData a)` ⟶
    `EqualsByteString a (.Lit (.ByteString bs, TypeByteString))`
    when `boundedByteString 64 Γ a` and `bs.size ≤ 65536`. -/
theorem equalsData_lit_bData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {a : Expr} {bs : ByteArray} {ty : BuiltinType}
    (hba : boundedByteString 64 Γ a = true) (hsz : bs.size ≤ maxBoundByteString) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.Lit (.Data (.B bs), ty))) (.App (.Builtin .BData) a))
      (.App (.App (.Builtin .EqualsByteString) a)
        (.Lit (.ByteString bs, .AtomicType .TypeByteString))) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tlit, tba, htlit, htba, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  obtain ⟨ta, hta, rfl⟩ := lowerTotalExpr_unary_builtin htba
  refine ⟨.Apply (.Apply (.Builtin .EqualsByteString) ta)
      (.Constant (.ByteString bs, .AtomicType .TypeByteString)),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, lowerTotalExpr_lit, hta], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Constant (.Data (.B bs), ty)))
        (.Apply (.Builtin .BData) ta)))
      (.compute (.funV (.VBuiltin .BData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.B bs))] (.one .argV)) :: π) ρ ta) :=
    reaches_of_steps 10 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsByteString) ta)
        (.Constant (.ByteString bs, .AtomicType .TypeByteString))))
      (.compute (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.ByteString bs, .AtomicType .TypeByteString)) ρ :: π) ρ ta) :=
    reaches_of_steps 4 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro va hva
  obtain ⟨ba, rfl, hoka⟩ := boundedByteString_sound PF_produces 64 Γ a hba hF hd hta hva
  have hokb : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs hsz
  have hev_bd : evalBuiltin .BData [.VCon (.ByteString ba)] = some (.VCon (.Data (.B ba))) := rfl
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.B ba)), .VCon (.Data (.B bs))] =
      some (.VCon (.Bool (ba == bs))) := by
    rw [show [CekValue.VCon (.Data (.B ba)), .VCon (.Data (.B bs))] =
        [Const.Data (.B ba), .Data (.B bs)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    change Option.map CekValue.VCon (some (Const.Bool (Plutus.Data.B bs == Plutus.Data.B ba))) = _
    have : (Plutus.Data.B bs == Plutus.Data.B ba) = (bs == ba) := rfl
    rw [this, byteArray_beq_comm bs ba]; rfl
  have hev_eb : evalBuiltin .EqualsByteString [.VCon (.ByteString bs), .VCon (.ByteString ba)] =
      some (.VCon (.Bool (ba == bs))) := by
    rw [show [CekValue.VCon (.ByteString bs), .VCon (.ByteString ba)] =
        [Const.ByteString bs, .ByteString ba].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    dsimp [evalBuiltinConst]
    rw [if_pos (by simp [hoka, hokb])]
    rfl
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .BData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.B bs))] (.one .argV)) :: π) (.VCon (.ByteString ba)))
      (.ret π (.VCon (.Bool (ba == bs)))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_bd, hev_ed]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .EqualsByteString [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.ByteString bs, .AtomicType .TypeByteString)) ρ :: π)
        (.VCon (.ByteString ba)))
      (.ret π (.VCon (.Bool (ba == bs)))) := ⟨4, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_eb]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 3a: `EqualsData (ListData xs) (.Lit (.Data (.List []), ty))` ⟶ `NullList xs`
    when `knownDataList 64 Γ xs`. -/
theorem equalsData_listData_nil_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {xs : Expr} {ty : BuiltinType} (hk : knownDataList 64 Γ xs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.App (.Builtin .ListData) xs)) (.Lit (.Data (.List []), ty)))
      (.App (.Force (.Builtin .NullList)) xs) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tld, tlit, htld, htlit, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨txs, htxs, rfl⟩ := lowerTotalExpr_unary_builtin htld
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  refine ⟨.Apply (.Force (.Builtin .NullList)) txs,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htxs], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .ListData) txs))
        (.Constant (.Data (.List []), ty))))
      (.compute (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.List []), ty)) ρ :: π) ρ txs) :=
    reaches_of_steps 7 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) txs))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ txs) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro vxs hvxs
  obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ xs hk hF hd htxs hvxs
  have hev_ld := evalBuiltin_listData_dataList ds
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.List [])), .VCon (.Data (.List ds))] =
      some (.VCon (.Bool ds.isEmpty)) := by
    rw [show [CekValue.VCon (.Data (.List [])), .VCon (.Data (.List ds))] =
        [Const.Data (.List []), .Data (.List ds)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases ds <;> rfl
  have hev_nl : evalBuiltin .NullList [.VCon (.dataList ds)] =
      some (.VCon (.Bool ds.isEmpty)) := by
    rw [show [CekValue.VCon (.dataList ds)] = [Const.dataList ds].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases ds <;> rfl
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.List []), ty)) ρ :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨5, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_ld, hev_ed]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨1, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_nl]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 3b (symmetric): `EqualsData (.Lit (.Data (.List []), ty)) (ListData xs)` ⟶ `NullList xs`
    when `knownDataList 64 Γ xs`. -/
theorem equalsData_nil_listData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {xs : Expr} {ty : BuiltinType} (hk : knownDataList 64 Γ xs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.Lit (.Data (.List []), ty))) (.App (.Builtin .ListData) xs))
      (.App (.Force (.Builtin .NullList)) xs) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tlit, tld, htlit, htld, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  obtain ⟨txs, htxs, rfl⟩ := lowerTotalExpr_unary_builtin htld
  refine ⟨.Apply (.Force (.Builtin .NullList)) txs,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htxs], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Constant (.Data (.List []), ty)))
        (.Apply (.Builtin .ListData) txs)))
      (.compute (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.List []))] (.one .argV)) :: π) ρ txs) :=
    reaches_of_steps 10 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) txs))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ txs) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro vxs hvxs
  obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ xs hk hF hd htxs hvxs
  have hev_ld := evalBuiltin_listData_dataList ds
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.List ds)), .VCon (.Data (.List []))] =
      some (.VCon (.Bool ds.isEmpty)) := by
    rw [show [CekValue.VCon (.Data (.List ds)), .VCon (.Data (.List []))] =
        [Const.Data (.List ds), .Data (.List [])].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases ds <;> rfl
  have hev_nl : evalBuiltin .NullList [.VCon (.dataList ds)] =
      some (.VCon (.Bool ds.isEmpty)) := by
    rw [show [CekValue.VCon (.dataList ds)] = [Const.dataList ds].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases ds <;> rfl
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.List []))] (.one .argV)) :: π)
        (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_ld, hev_ed]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨1, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_nl]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 4a: `EqualsData (MapData ps) (.Lit (.Data (.Map []), ty))` ⟶ `NullList ps`
    when `knownPairDataList 64 Γ ps`. -/
theorem equalsData_mapData_nil_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {ps : Expr} {ty : BuiltinType} (hk : knownPairDataList 64 Γ ps = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.App (.Builtin .MapData) ps)) (.Lit (.Data (.Map []), ty)))
      (.App (.Force (.Builtin .NullList)) ps) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tmd, tlit, htmd, htlit, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tps, htps, rfl⟩ := lowerTotalExpr_unary_builtin htmd
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  refine ⟨.Apply (.Force (.Builtin .NullList)) tps,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htps], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .MapData) tps))
        (.Constant (.Data (.Map []), ty))))
      (.compute (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.Map []), ty)) ρ :: π) ρ tps) :=
    reaches_of_steps 7 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tps))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tps) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro vps hvps
  obtain ⟨pairs, rfl⟩ := knownPairDataList_sound PF_produces 64 Γ ps hk hF hd htps hvps
  have hev_md := evalBuiltin_mapData_pairDataList pairs
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.Map [])), .VCon (.Data (.Map pairs))] =
      some (.VCon (.Bool pairs.isEmpty)) := by
    rw [show [CekValue.VCon (.Data (.Map [])), .VCon (.Data (.Map pairs))] =
        [Const.Data (.Map []), .Data (.Map pairs)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases pairs <;> rfl
  have hev_nl : evalBuiltin .NullList [.VCon (.pairDataList pairs)] =
      some (.VCon (.Bool pairs.isEmpty)) := by
    rw [show [CekValue.VCon (.pairDataList pairs)] = [Const.pairDataList pairs].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases pairs <;> rfl
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.Map []), ty)) ρ :: π) (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) := ⟨5, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_md, hev_ed]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) := ⟨1, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_nl]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-- Rule 4b (symmetric): `EqualsData (.Lit (.Data (.Map []), ty)) (MapData ps)` ⟶ `NullList ps`
    when `knownPairDataList 64 Γ ps`. -/
theorem equalsData_nil_mapData_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {ps : Expr} {ty : BuiltinType} (hk : knownPairDataList 64 Γ ps = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData) (.Lit (.Data (.Map []), ty))) (.App (.Builtin .MapData) ps))
      (.App (.Force (.Builtin .NullList)) ps) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tlit, tmd, htlit, htmd, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  obtain ⟨tps, htps, rfl⟩ := lowerTotalExpr_unary_builtin htmd
  refine ⟨.Apply (.Force (.Builtin .NullList)) tps,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htps], ?_⟩
  intro ρ π _ _ _ hF
  have h1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Constant (.Data (.Map []), ty)))
        (.Apply (.Builtin .MapData) tps)))
      (.compute (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Map []))] (.one .argV)) :: π) ρ tps) :=
    reaches_of_steps 10 rfl
  have h2 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tps))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tps) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches h1 h2 ?_
  refine obsRefines_of_continuation ?_
  intro vps hvps
  obtain ⟨pairs, rfl⟩ := knownPairDataList_sound PF_produces 64 Γ ps hk hF hd htps hvps
  have hev_md := evalBuiltin_mapData_pairDataList pairs
  have hev_ed : evalBuiltin .EqualsData [.VCon (.Data (.Map pairs)), .VCon (.Data (.Map []))] =
      some (.VCon (.Bool pairs.isEmpty)) := by
    rw [show [CekValue.VCon (.Data (.Map pairs)), .VCon (.Data (.Map []))] =
        [Const.Data (.Map pairs), .Data (.Map [])].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases pairs <;> rfl
  have hev_nl : evalBuiltin .NullList [.VCon (.pairDataList pairs)] =
      some (.VCon (.Bool pairs.isEmpty)) := by
    rw [show [CekValue.VCon (.pairDataList pairs)] = [Const.pairDataList pairs].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    cases pairs <;> rfl
  have hs1 : Reaches
      (.ret (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Map []))] (.one .argV)) :: π)
        (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_md, hev_ed]⟩
  have hs2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) := ⟨1, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_nl]⟩
  exact obsRefines_of_reaches hs1 hs2 (obsRefines_refl _)

/-! ## `FactRel` proofs for Rules 5–7 (`FstPair`/`SndPair (UnConstrData ...)` and `MkPairData`) -/

/-- Rule 5a (direct): `FstPair (UnConstrData (ConstrData (Lit Integer k) fs))`
    ⟶ `retainEvalTraceFree base Γ fs (.Lit (.Integer k, TypeInteger))`
    when `word64Ok k` and `knownDataList 64 Γ fs`. -/
theorem fstPair_unConstr_direct_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    (base : Nat) {k : Int} {ty : BuiltinType} {fs : Expr}
    (hw64 : word64Ok k = true) (hkdl : knownDataList 64 Γ fs = true) :
    FactRel G PF Γ
      (.App (.Force (.Force (.Builtin .FstPair)))
        (.App (.Builtin .UnConstrData)
          (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k, ty))) fs)))
      (retainEvalTraceFree base Γ fs (.Lit (.Integer k, .AtomicType .TypeInteger))) := by
  intro env t _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hffs : freshIn env fs = true := hfresh.2.2.2
  obtain ⟨tucd, htucd, rfl⟩ := lowerTotalExpr_forced2_unary hlow
  obtain ⟨tcd, htcd, rfl⟩ := lowerTotalExpr_unary_builtin htucd
  obtain ⟨tk, tfs, htk, htfs, rfl⟩ := lowerTotalExpr_binary htcd
  rw [lowerTotalExpr_lit] at htk; cases htk
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches
        (.compute π ρ (.Apply (.Force (.Force (.Builtin .FstPair)))
          (.Apply (.Builtin .UnConstrData)
            (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k, ty))) tfs))))
        (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV)) ::
          .funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
          .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) ρ tfs) :=
    fun π ρ => reaches_of_steps 17 rfl
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Constant (.Integer k, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
    intro ρ π henv _ _ hF
    obtain ⟨vfs, hvfs⟩ := totalWithFacts_sound PF_hP 64 Γ fs htotal.1 hF hd hffs
      (wellSized_of_wellFormed henv) htfs
    obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ fs hkdl hF hd htfs hvfs
    have hfin : Reaches
        (.ret (.funV (.VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV)) ::
          .funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
          .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) (.VCon (.dataList ds)))
        (.ret π (.VCon (.Integer k))) := ⟨3, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
        eval_constrData_word64 k hw64 ds, eval_unConstrData k ds, eval_fstPair_constr k ds]⟩
    have hsrc : Reaches
        (.compute π ρ (.Apply (.Force (.Force (.Builtin .FstPair)))
          (.Apply (.Builtin .UnConstrData)
            (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k, ty))) tfs))))
        (.ret π (.VCon (.Integer k))) :=
      reaches_trans (hhead π ρ) (reaches_trans (halts_on_stack hvfs _) hfin)
    exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 (.Constant (.Integer k, .AtomicType .TypeInteger))) tfs, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htfs, lowerTotalExpr_lit]; rfl
    · intro ρ π _ _ _ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vfs hvfs
      obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ fs hkdl hF hd htfs hvfs
      have hfin : Reaches
          (.ret (.funV (.VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV)) ::
            .funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
            .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) (.VCon (.dataList ds)))
          (.ret π (.VCon (.Integer k))) := ⟨3, by
        simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
          eval_constrData_word64 k hw64 ds, eval_unConstrData k ds, eval_fstPair_constr k ds]⟩
      exact obsRefines_of_reaches hfin (reaches_of_steps 2 rfl) (obsRefines_refl _)

/-- Rule 5b (`.Var d` resolved via `Γ`): `FstPair (UnConstrData (.Var d))`
    ⟶ `.Lit (.Integer k, TypeInteger)` when `resolveConstrArg 64 Γ (.Var d) = some (k, fs)`
    and `word64Ok k`. -/
theorem fstPair_unConstr_var_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {d : VarId} {k : Int} {fs : Expr}
    (hres : resolveConstrArg 64 Γ (.Var d) = some (k, fs)) :
    FactRel G PF Γ
      (.App (.Force (.Force (.Builtin .FstPair))) (.App (.Builtin .UnConstrData) (.Var d)))
      (.Lit (.Integer k, .AtomicType .TypeInteger)) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tucd, htucd, rfl⟩ := lowerTotalExpr_forced2_unary hlow
  obtain ⟨td, htd, rfl⟩ := lowerTotalExpr_unary_builtin htucd
  obtain ⟨id, hid, rfl⟩ := lowerTotalExpr_var_some htd
  refine ⟨.Constant (.Integer k, .AtomicType .TypeInteger), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨wd, hwd, _⟩ := envWellFormed_lookup env.length henv (n := id + 1) (by omega)
    (by have := envLookupT_bound env d id hid; omega)
  obtain ⟨_, _, _, _, ds, _, _, _, rfl⟩ :=
    resolveConstrArg_sound 64 Γ (.Var d) hres hF hd
      (by rw [lowerTotalExpr_var, hid]; rfl) (halts_var_of_lookup hwd)
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Force (.Force (.Builtin .FstPair)))
        (.Apply (.Builtin .UnConstrData) (.Var (id + 1)))))
      (.ret π (.VCon (.Integer k))) := by
    have h10 : Reaches
        (.compute π ρ (.Apply (.Force (.Force (.Builtin .FstPair)))
          (.Apply (.Builtin .UnConstrData) (.Var (id + 1)))))
        (.compute (.funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
          .funV (.VBuiltin .FstPair [] (.one .argV)) :: π) ρ (.Var (id + 1))) :=
      reaches_of_steps 10 rfl
    refine reaches_trans h10 ?_
    refine reaches_trans (halts_on_stack (halts_var_of_lookup hwd) _) ?_
    exact ⟨2, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
        eval_unConstrData k ds, eval_fstPair_constr k ds]⟩
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 6a (direct): `SndPair (UnConstrData (ConstrData (Lit Integer k) fs))` ⟶ `fs`
    when `word64Ok k` and `knownDataList 64 Γ fs`. -/
theorem sndPair_unConstr_direct_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k : Int} {ty : BuiltinType} {fs : Expr}
    (hw64 : word64Ok k = true) (hkdl : knownDataList 64 Γ fs = true) :
    FactRel G PF Γ
      (.App (.Force (.Force (.Builtin .SndPair)))
        (.App (.Builtin .UnConstrData)
          (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k, ty))) fs)))
      fs := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tucd, htucd, rfl⟩ := lowerTotalExpr_forced2_unary hlow
  obtain ⟨tcd, htcd, rfl⟩ := lowerTotalExpr_unary_builtin htucd
  obtain ⟨tk, tfs, htk, htfs, rfl⟩ := lowerTotalExpr_binary htcd
  rw [lowerTotalExpr_lit] at htk; cases htk
  refine ⟨tfs, htfs, ?_⟩
  intro ρ π _ _ _ hF
  have hhead : Reaches
      (.compute π ρ (.Apply (.Force (.Force (.Builtin .SndPair)))
        (.Apply (.Builtin .UnConstrData)
          (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k, ty))) tfs))))
      (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV)) ::
        .funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
        .funV (.VBuiltin .SndPair [] (.one .argV)) :: π) ρ tfs) :=
    reaches_of_steps 17 rfl
  refine obsRefines_of_reaches hhead (reaches_refl _) ?_
  refine obsRefines_of_continuation ?_
  intro vfs hvfs
  obtain ⟨ds, rfl⟩ := knownDataList_sound PF_produces 64 Γ fs hkdl hF hd htfs hvfs
  have hfin : Reaches
      (.ret (.funV (.VBuiltin .ConstrData [.VCon (.Integer k)] (.one .argV)) ::
        .funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
        .funV (.VBuiltin .SndPair [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.dataList ds))) := ⟨3, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
      eval_constrData_word64 k hw64 ds, eval_unConstrData k ds, eval_sndPair_constr k ds]⟩
  exact obsRefines_of_reaches hfin (reaches_refl _) (obsRefines_refl _)

/-- Rule 6b (`.Var d` resolved via `Γ`): `SndPair (UnConstrData (.Var d))` ⟶ `fs`
    when `resolveConstrArg 64 Γ (.Var d) = some (k, fs)` and `isPureAtomOrDataLit fs`. -/
theorem sndPair_unConstr_var_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {d : VarId} {k : Int} {fs : Expr}
    (hres : resolveConstrArg 64 Γ (.Var d) = some (k, fs))
    (hpat : isPureAtomOrDataLit fs = true) :
    FactRel G PF Γ
      (.App (.Force (.Force (.Builtin .SndPair))) (.App (.Builtin .UnConstrData) (.Var d)))
      fs := by
  intro env t _ hd _ _ hsc hlow
  obtain ⟨tucd, htucd, rfl⟩ := lowerTotalExpr_forced2_unary hlow
  obtain ⟨td, htd, rfl⟩ := lowerTotalExpr_unary_builtin htucd
  obtain ⟨id, hid, rfl⟩ := lowerTotalExpr_var_some htd
  cases fs with
  | Var y =>
    have hscoped := resolveConstrArg_scoped 64 Γ (.Var d) env hres hsc hd
      (by simp [lowerTotalExpr_var, hid])
    obtain ⟨j₀, _, hj₀⟩ := hscoped
    rw [lowerTotalExpr_var] at hj₀
    cases hy₀ : envLookupT (env.drop j₀) y with
    | none => rw [hy₀] at hj₀; simp at hj₀
    | some iy₀ =>
      have hiy := hd.drop_lookup j₀ hy₀
      refine ⟨.Var (iy₀ + j₀ + 1), by rw [lowerTotalExpr_var, hiy]; rfl, ?_⟩
      intro ρ π henv _ _ hF
      obtain ⟨wd, hwd, _⟩ := envWellFormed_lookup env.length henv (n := id + 1) (by omega)
        (by have := envLookupT_bound env d id hid; omega)
      obtain ⟨j, _, tfields, wfields, ds, htf, hwf, rfl, rfl⟩ :=
        resolveConstrArg_sound 64 Γ (.Var d) hres hF hd
          (by rw [lowerTotalExpr_var, hid]; rfl) (halts_var_of_lookup hwd)
      obtain ⟨iy', hiy', rfl⟩ := lowerTotalExpr_var_some htf
      have hiy_eq := hd.drop_lookup j hiy'
      rw [hiy] at hiy_eq
      have h_idx : iy' + j = iy₀ + j₀ := Option.some.inj hiy_eq.symm
      have hlookup_y : ρ.lookup (iy₀ + j₀ + 1) = some (.VCon (.dataList ds)) := by
        have hvar := halts_var hwf
        rw [dropEnv_lookup j ρ (iy' + 1) (by omega),
          show iy' + 1 + j = iy₀ + j₀ + 1 by omega] at hvar
        exact hvar
      have h10 : Reaches
          (.compute π ρ (.Apply (.Force (.Force (.Builtin .SndPair)))
            (.Apply (.Builtin .UnConstrData) (.Var (id + 1)))))
          (.compute (.funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
            .funV (.VBuiltin .SndPair [] (.one .argV)) :: π) ρ (.Var (id + 1))) :=
        reaches_of_steps 10 rfl
      have hsrc : Reaches
          (.compute π ρ (.Apply (.Force (.Force (.Builtin .SndPair)))
            (.Apply (.Builtin .UnConstrData) (.Var (id + 1)))))
          (.ret π (.VCon (.dataList ds))) := by
        refine reaches_trans h10 ?_
        refine reaches_trans (halts_on_stack (halts_var_of_lookup hwd) _) ?_
        exact ⟨2, by
          simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
            eval_unConstrData k ds, eval_sndPair_constr k ds]⟩
      exact obsRefines_of_reaches hsrc (reaches_of_steps 1 (by simp [steps, step, hlookup_y]))
        (obsRefines_refl _)
  | Lit lit =>
    obtain ⟨c, litTy⟩ := lit
    cases c with
    | ConstList elemTy items =>
      refine ⟨.Constant (.ConstList elemTy items, litTy), lowerTotalExpr_lit env _ _, ?_⟩
      intro ρ π henv _ _ hF
      obtain ⟨wd, hwd, _⟩ := envWellFormed_lookup env.length henv (n := id + 1) (by omega)
        (by have := envLookupT_bound env d id hid; omega)
      obtain ⟨_, _, _, _, ds, htf, hwf, hwfields, rfl⟩ :=
        resolveConstrArg_sound 64 Γ (.Var d) hres hF hd
          (by rw [lowerTotalExpr_var, hid]; rfl) (halts_var_of_lookup hwd)
      rw [lowerTotalExpr_lit] at htf; cases htf
      rw [halts_constant hwf] at hwfields
      have h10 : Reaches
          (.compute π ρ (.Apply (.Force (.Force (.Builtin .SndPair)))
            (.Apply (.Builtin .UnConstrData) (.Var (id + 1)))))
          (.compute (.funV (.VBuiltin .UnConstrData [] (.one .argV)) ::
            .funV (.VBuiltin .SndPair [] (.one .argV)) :: π) ρ (.Var (id + 1))) :=
        reaches_of_steps 10 rfl
      have hsrc : Reaches
          (.compute π ρ (.Apply (.Force (.Force (.Builtin .SndPair)))
            (.Apply (.Builtin .UnConstrData) (.Var (id + 1)))))
          (.ret π (.VCon (.dataList ds))) := by
        refine reaches_trans h10 ?_
        refine reaches_trans (halts_on_stack (halts_var_of_lookup hwd) _) ?_
        exact ⟨2, by
          simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
            eval_unConstrData k ds, eval_sndPair_constr k ds]⟩
      exact obsRefines_of_reaches hsrc (reaches_of_steps 1 (by simp [steps, step, hwfields]))
        (obsRefines_refl _)
    | _ => simp [isPureAtomOrDataLit] at hpat
  | _ => simp [isPureAtomOrDataLit] at hpat

/-- Rule 7: `MkPairData (FstPair (.Var p)) (SndPair (.Var q))` ⟶ `.Var p`
    when `p == q` and `knownDataPair 64 Γ (.Var p)`. -/
theorem mkPairData_fst_snd_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {p q : VarId} (hpq : (p == q) = true) (hknown : knownDataPair 64 Γ (.Var p) = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .MkPairData) (.App (.Force (.Force (.Builtin .FstPair))) (.Var p)))
        (.App (.Force (.Force (.Builtin .SndPair))) (.Var q)))
      (.Var p) := by
  intro env t _ hd _ _ _ hlow
  obtain ⟨tfst, tsnd, htfst, htsnd, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tp, htp, rfl⟩ := lowerTotalExpr_forced2_unary htfst
  obtain ⟨tq, htq, rfl⟩ := lowerTotalExpr_forced2_unary htsnd
  obtain ⟨ip, hip, rfl⟩ := lowerTotalExpr_var_some htp
  rw [lowerTotalExpr_var, ← envLookupT_congr hpq, hip] at htq; cases htq
  refine ⟨.Var (ip + 1), by rw [lowerTotalExpr_var, hip]; rfl, ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨w, hw, _⟩ := envWellFormed_lookup env.length henv (n := ip + 1) (by omega)
    (by have := envLookupT_bound env p ip hip; omega)
  obtain ⟨d₁, d₂, rfl⟩ := knownDataPair_sound PF_hP 64 Γ (.Var p) hknown hF hd
    (by simp [freshIn]) htp (halts_var_of_lookup hw)
  have hev_fst : evalBuiltin .FstPair [.VCon (.Pair (.Data d₁, .Data d₂))] =
      some (.VCon (.Data d₁)) := by
    rw [show [CekValue.VCon (.Pair (.Data d₁, .Data d₂))] =
        [Const.Pair (.Data d₁, .Data d₂)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have hev_snd : evalBuiltin .SndPair [.VCon (.Pair (.Data d₁, .Data d₂))] =
      some (.VCon (.Data d₂)) := by
    rw [show [CekValue.VCon (.Pair (.Data d₁, .Data d₂))] =
        [Const.Pair (.Data d₁, .Data d₂)].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have hev_mk : evalBuiltin .MkPairData [.VCon (.Data d₂), .VCon (.Data d₁)] =
      some (.VCon (.Pair (.Data d₁, .Data d₂))) := by
    rw [show [CekValue.VCon (.Data d₂), .VCon (.Data d₁)] =
        [Const.Data d₂, .Data d₁].map CekValue.VCon from rfl,
      evalBuiltin_consts _ _ rfl]
    rfl
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .MkPairData)
        (.Apply (.Force (.Force (.Builtin .FstPair))) (.Var (ip + 1))))
        (.Apply (.Force (.Force (.Builtin .SndPair))) (.Var (ip + 1)))))
      (.ret π (.VCon (.Pair (.Data d₁, .Data d₂)))) := by
    have h11 : Reaches
        (.compute π ρ (.Apply (.Apply (.Builtin .MkPairData)
          (.Apply (.Force (.Force (.Builtin .FstPair))) (.Var (ip + 1))))
          (.Apply (.Force (.Force (.Builtin .SndPair))) (.Var (ip + 1)))))
        (.compute (.funV (.VBuiltin .FstPair [] (.one .argV)) ::
          .funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Force (.Force (.Builtin .SndPair))) (.Var (ip + 1))) ρ :: π)
          ρ (.Var (ip + 1))) :=
      reaches_of_steps 11 rfl
    have h1 : Reaches
        (.ret (.funV (.VBuiltin .FstPair [] (.one .argV)) ::
          .funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Force (.Force (.Builtin .SndPair))) (.Var (ip + 1))) ρ :: π)
          (.VCon (.Pair (.Data d₁, .Data d₂))))
        (.ret (.funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Force (.Force (.Builtin .SndPair))) (.Var (ip + 1))) ρ :: π)
          (.VCon (.Data d₁))) :=
      ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_fst]⟩
    have h9 : Reaches
        (.ret (.funV (.VBuiltin .MkPairData [] (.more .argV (.one .argV))) ::
          .arg (.Apply (.Force (.Force (.Builtin .SndPair))) (.Var (ip + 1))) ρ :: π)
          (.VCon (.Data d₁)))
        (.compute (.funV (.VBuiltin .SndPair [] (.one .argV)) ::
          .funV (.VBuiltin .MkPairData [.VCon (.Data d₁)] (.one .argV)) :: π)
          ρ (.Var (ip + 1))) :=
      reaches_of_steps 9 rfl
    refine reaches_trans h11 ?_
    refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
    refine reaches_trans h1 ?_
    refine reaches_trans h9 ?_
    refine reaches_trans (halts_on_stack (halts_var_of_lookup hw) _) ?_
    exact ⟨2, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_snd, hev_mk]⟩
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_var_of_lookup hw) _) (obsRefines_refl _)

/-! ## Freshness preservation -/

omit sv in
theorem equalsDataLitRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (equalsDataLitRewrite Γ x) = true := by
  unfold equalsDataLitRewrite
  split <;> (try exact hx)
  all_goals (split <;> first | exact hx | (simp only [freshIn, Bool.and_eq_true] at hx ⊢; simp_all))

theorem unConstrPairRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (unConstrPairRewrite base Γ x) = true := by
  unfold unConstrPairRewrite
  split
  · split
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx
        exact retainEvalTraceFree_fresh hG hx.2.2.2 (by simp [freshIn])
      · exact hx
    · split
      · split
        · simp [freshIn]
        · exact hx
      · exact hx
    · exact hx
  · split
    · split
      · simp only [freshIn, Bool.and_eq_true] at hx
        exact hx.2.2.2
      · exact hx
    · split
      · rename_i k fs _
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact isPureAtomOrDataLit_fresh fs env hcond.2
        · exact hx
      · exact hx
    · exact hx
  · split
    · simp [freshIn]
    · exact hx
  · exact hx

theorem dataEqualityRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (dataEqualityRewrite base Γ x) = true :=
  unConstrPairRewrite_fresh hG (equalsDataLitRewrite_fresh hx)

omit sv in
theorem dataEqualityBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (dataEqualityWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (dataEqualityWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (dataEqualityBindings base Γ bindings).1
          (dataEqualityWalk base (dataEqualityBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [dataEqualityBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [dataEqualityBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      dataEqualityBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb')) ((x, dataEqualityWalk base Γ r) :: Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem dataEqualityWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (dataEqualityWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := dataEqualityBindings_fresh base body
      (fun Γ' env' hG' hf' => dataEqualityWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => dataEqualityWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataEqualityWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataEqualityWalk_fresh base b Γ (x :: env) (allG_cons (.inl (by omega)) hG)
      (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply dataEqualityRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataEqualityWalk_fresh base f Γ env hG (by omega) hf.1,
      dataEqualityWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact dataEqualityWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact dataEqualityWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact dataEqualityWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [dataEqualityWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨dataEqualityWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact dataEqualityWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [dataEqualityWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [dataEqualityWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [dataEqualityWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [dataEqualityWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `FactRel` and top-level `simplifyDataEquality_refines` -/

theorem equalsDataLitRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (equalsDataLitRewrite Γ x) := by
  unfold equalsDataLitRewrite
  split
  · split
    · rename_i hki; exact equalsData_iData_lit_factRel hki
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hki; exact equalsData_lit_iData_factRel hki
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact equalsData_bData_lit_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact equalsData_lit_bData_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hkd; exact equalsData_listData_nil_factRel hkd
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hkd; exact equalsData_nil_listData_factRel hkd
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hkp; exact equalsData_mapData_nil_factRel hkp
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hkp; exact equalsData_nil_mapData_factRel hkp
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem unConstrPairRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (unConstrPairRewrite base Γ x) := by
  unfold unConstrPairRewrite
  split
  · split
    · split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact fstPair_unConstr_direct_factRel base hcond.1 hcond.2
      · exact FactRel.refl _ _ _ _
    · split
      · rename_i k fs hres
        split
        · exact fstPair_unConstr_var_factRel hres
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · split
    · split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact sndPair_unConstr_direct_factRel hcond.1 hcond.2
      · exact FactRel.refl _ _ _ _
    · split
      · rename_i k fs hres
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          exact sndPair_unConstr_var_factRel hres hcond.2
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact mkPairData_fst_snd_factRel hcond.1 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem dataEqualityRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (dataEqualityRewrite base Γ x) :=
  (equalsDataLitRewrite_factRel Γ x).trans (unConstrPairRewrite_factRel base Γ _)
    (fun _ _ hf => equalsDataLitRewrite_fresh hf)

theorem dataEqualityBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (dataEqualityWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (dataEqualityWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (dataEqualityWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (dataEqualityWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (dataEqualityBindings base Γ bindings).1
            (dataEqualityWalk base (dataEqualityBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [dataEqualityBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [dataEqualityBindings.eq_2]
    simp only []
    have ih := dataEqualityBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, dataEqualityWalk base Γ r) :: Γ)
    exact (FactRel.let_single (er := er) (dataEqualityWalk base Γ r) (.inl (hx _ (.head _)))
      (.inr rfl) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem dataEqualityWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (dataEqualityWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [dataEqualityWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := dataEqualityBindings_factRel base body
      (fun Γ' => dataEqualityWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => dataEqualityWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => dataEqualityWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => dataEqualityWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [dataEqualityWalk.eq_2]
    simp only [maxUidExpr] at hmax
    exact (dataEqualityWalk_factRel base b Γ (by omega)).lam (.inl (by omega))
  | .Fix f b, Γ, hmax => by
    rw [dataEqualityWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [dataEqualityWalk.eq_2]
      simp only [maxUidExpr] at hmax
      exact (dataEqualityWalk_factRel base inner Γ (by omega)).fix_lam (.inl (by omega))
        (.inl (by omega)) (fun y hy => .inr (by rw [hy]; simp))
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [dataEqualityWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((dataEqualityWalk_factRel base f Γ (by omega)).app
      (dataEqualityWalk_factRel base a Γ (by omega))).trans (dataEqualityRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataEqualityWalk_fresh base f Γ env hG (by omega) hf.1,
      dataEqualityWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [dataEqualityWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (dataEqualityWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [dataEqualityWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (dataEqualityWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [dataEqualityWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      dataEqualityWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [dataEqualityWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (dataEqualityWalk base Γ c) :=
      fun c hc => dataEqualityWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (dataEqualityWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [dataEqualityWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [dataEqualityWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [dataEqualityWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [dataEqualityWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end Moist.Verified.ShapeFacts.DataEqualityAlgebra

namespace Moist.Verified.DataEqualityAlgebra

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.DataEqualityAlgebra

/-- Pass W2-M9 (`simplifyDataEquality`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyDataEquality_refines (e : Expr) :
    MIRCtxRefines e (simplifyDataEquality e) := by
  unfold simplifyDataEquality
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (dataEqualityWalk_factRel (maxUidExpr (uniqueOptimizationBinders e) + 1) _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.DataEqualityAlgebra
