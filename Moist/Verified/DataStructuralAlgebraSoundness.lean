import Lean
import Moist.MIR.Optimize.Advanced.DataStructuralAlgebra
import Moist.Verified.DataIdentitySoundness
import Moist.Verified.ByteListAlgebraSoundness
import Moist.Verified.EqualArmsAlgebraSoundness
import Moist.Verified.ConstrPairReuseSoundness
import Moist.Verified.BitwiseByteAlgebraSoundness

/-! # Soundness of Data Structural & Destructor-Error Algebra (`simplifyDataStructural`)

Proves `Moist.Verified.DataStructuralAlgebra.simplifyDataStructural_refines :
  MIRCtxRefines e (simplifyDataStructural e)` for every `SemVariant` (`C` and `E`):

1. Soundness of `universalBoundedByteString` (excluding `SliceByteString`, `Opaque.hash`,
   `UnBData`) and `nonNegBoundedInt64` (`0 ≤ x < 2^64` in both `.C` and `.E`).
2. `FactRel` soundness for all 6 rewrite rules (including both symmetric orientations
   where applicable, explicit `knownData`/`knownDataList` vs `knownDataPair`/`knownPairDataList`
   guards in Rule 4, and `retainEvalTraceFree` in Rule 6).
3. Freshness preservation (`dataStructuralWalk_fresh`), `FactRel` for `dataStructuralWalk`
   with `dropEnvFact` at every binder, and top-level `simplifyDataStructural_refines`.
-/

namespace Moist.Verified.ShapeFacts.DataStructuralAlgebra

section
variable [sv : Moist.CEK.SemVariant]

open Moist.CEK Moist.Plutus.Term
open Moist.MIR Moist.MIR.Advanced.DataStructuralAlgebra
open Moist.MIR.Advanced (resolveHead builtinProtocolAfterSuccess exprSize_pos
  exprSize_lt_of_mem exprSizeBinds_mem_lt totalWithFacts)
open Moist.MIR.Advanced.DataIdentity (boundedString DataKind dataKind dataTagKind)
open Moist.MIR.Advanced.ByteListAlgebra (semanticTraceFree retainEvalTraceFree)
open Moist.MIR.Advanced.ConstrPairReuse (dropEnvFact)
open Moist.Verified Moist.Verified.Equivalence Moist.Verified.Contextual
open Moist.Verified.BetaValueRefines
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.DataIdentity
  (HasDataKind dataKind_sound boundedString_sound lowerTotalExpr_unary_builtin lowerTotalExpr_binary
   bitwiseOp_bounded cByteStringOk_of_size_le)
open Moist.Verified.ShapeFacts.ByteListAlgebra
  (DataValue DataPairValue DataListValue PairDataListValue
   retainEvalTraceFree_fresh ret_builtin_final ret_builtin_partial ret_builtin_partial_arg
   eval_mkCons_data eval_mkCons_pairData)
open Moist.Verified.ShapeFacts.BitwiseByteAlgebra
  (UniversalBoundedBSValue NonNegInt64Value
   eval_lengthOfByteString eval_countSetBits_le eval_complementBS_step)
open Moist.Verified.ConstrPairReuse
  (varId_beq_false_symm envLookupT_extend_neq isNone_of_cons_isNone
   KeysBound.cons_env dropEnvFact_bound)

/-! ## Local lowering and evaluation helpers -/

omit sv in
private theorem wellSized_of_wellFormed {d : Nat} {ρ : CekEnv} (h : EnvWellFormed d ρ) :
    Semantics.WellSizedEnv d ρ := by
  intro n hn hle
  obtain ⟨v, hv, _⟩ := envWellFormed_lookup d h hn hle
  exact ⟨v, hv⟩

omit sv in
private theorem lowerTotalExpr_forced1_unary {env : List VarId} {b : BuiltinFun} {e : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.Force (.Builtin b)) e) = some t) :
    ∃ te, lowerTotalExpr env e = some te ∧ t = .Apply (.Force (.Builtin b)) te := by
  obtain ⟨tf, te, htf, hte, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨tb, htb, rfl⟩ := lowerTotalExpr_force_some htf
  rw [lowerTotalExpr_builtin] at htb; cases htb
  exact ⟨te, hte, rfl⟩

omit sv in
private theorem lowerTotalExpr_forced1_binary {env : List VarId} {b : BuiltinFun} {e₁ e₂ : Expr} {t : Term}
    (h : lowerTotalExpr env (.App (.App (.Force (.Builtin b)) e₁) e₂) = some t) :
    ∃ t₁ t₂, lowerTotalExpr env e₁ = some t₁ ∧ lowerTotalExpr env e₂ = some t₂ ∧
      t = .Apply (.Apply (.Force (.Builtin b)) t₁) t₂ := by
  obtain ⟨tf, te₂, htf, hte₂, rfl⟩ := lowerTotalExpr_app_some h
  obtain ⟨te₁, hte₁, rfl⟩ := lowerTotalExpr_forced1_unary htf
  exact ⟨te₁, te₂, hte₁, hte₂, rfl⟩

private theorem resolveHead_app_split_builtin
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f a₁ : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App (.Builtin b) a₁)
    (hargs : expectedArgs b = .more .argV (.one .argV) ∨
      expectedArgs b = .more .argV (.more .argV (.one .argV)))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (htf : lowerTotalExpr env f = some tf) (hwf : Halts ρ tf wf) :
    ∃ (k : Nat) (ta₁ : Term) (wa₁ : CekValue) (rem : ExpectedArgs),
      k ≤ env.length ∧
      lowerTotalExpr (env.drop k) a₁ = some ta₁ ∧
      Halts (dropEnv k ρ) ta₁ wa₁ ∧
      freshIn (env.drop k) a₁ = true ∧
      FactsHold P Γ (env.drop k) (dropEnv k ρ) ∧
      EnvDistinct (env.drop k) ∧
      (expectedArgs b).tail = some rem ∧
      wf = .VBuiltin b [wa₁] rem := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  obtain ⟨k, m, e₁, t₁, ta₁, w₁, wa₁, hk, _, hres₁, ht₁, hta₁, hw₁, hwa₁, happ, _, hfa₁, hfacts', hd'⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh htf hwf
  have hw₁' := resolveHead_forced_halts m Γ e₁ hres₁ (b := b) (rem := expectedArgs b) rfl (hfacts'.mono hProd) hd' ht₁
  rw [halts_unique hw₁ hw₁'] at happ
  rcases hargs with h2 | h3
  · rw [h2] at happ ⊢
    rcases apply_reaches happ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
    · cases imp
    · cases heq
      rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht
        exact ⟨k, ta₁, wa₁, .one .argV, hk, hta₁, hwa₁, hfa₁, hfacts', hd', rfl, rfl⟩
      · cases ht
  · rw [h3] at happ ⊢
    rcases apply_reaches happ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
    · cases imp
    · cases heq
      rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
      · cases ht
        exact ⟨k, ta₁, wa₁, .more .argV (.one .argV), hk, hta₁, hwa₁, hfa₁, hfacts', hd', rfl, rfl⟩
      · cases ht

private theorem resolveHead_app2_split_builtin
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true)
    {n : Nat} {Γ : List (VarId × Expr)} {f a₁ a₂ : Expr} {b : BuiltinFun}
    {env : List VarId} {ρ : CekEnv} {tf : Term} {wf : CekValue}
    (hres : resolveHead n Γ f = .App (.App (.Builtin b) a₁) a₂)
    (h3 : expectedArgs b = .more .argV (.more .argV (.one .argV)))
    (hfacts : FactsHold P Γ env ρ) (hd : EnvDistinct env) (hfresh : freshIn env f = true)
    (htf : lowerTotalExpr env f = some tf) (hwf : Halts ρ tf wf) :
    ∃ (k₁ k₂ : Nat) (ta₂ : Term) (wa₁ wa₂ : CekValue),
      k₁ ≤ env.length ∧
      k₂ ≤ (env.drop k₁).length ∧
      lowerTotalExpr (env.drop k₁) a₂ = some ta₂ ∧
      Halts (dropEnv k₁ ρ) ta₂ wa₂ ∧
      freshIn (env.drop k₁) a₂ = true ∧
      FactsHold P Γ (env.drop k₁) (dropEnv k₁ ρ) ∧
      EnvDistinct (env.drop k₁) ∧
      wf = .VBuiltin b [wa₂, wa₁] (.one .argV) := by
  obtain ⟨k₁, m₁, e₁, t₁, ta₂, w₁, wa₂, hk₁, _, hres₁, ht₁, hta₂, hw₁, hwa₂, happ₁, hfe₁, hfa₂, hfacts₁, hd₁⟩ :=
    resolveHead_app_unfold hP n Γ f hres hfacts hd hfresh htf hwf
  obtain ⟨k₂, _, wa₁, rem, hk₂, _, _, _, _, _, htail, hw₁eq⟩ :=
    resolveHead_app_split_builtin hP hres₁ (.inr h3) hfacts₁ hd₁ hfe₁ ht₁ hw₁
  rw [h3] at htail; cases htail
  rw [hw₁eq] at happ₁
  rcases apply_reaches happ₁ with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
  · cases imp
  · cases heq
    rcases hres' with ⟨_, ht, rfl⟩ | ⟨ht, _⟩
    · cases ht
      exact ⟨k₁, k₂, ta₂, wa₁, wa₂, hk₁, hk₂, hta₂, hwa₂, hfa₂, hfacts₁, hd₁, rfl⟩
    · cases ht

private theorem bitwiseOp_universal_size_le {op : BuiltinFun}
    (hop : op = .AndByteString ∨ op = .OrByteString ∨ op = .XorByteString)
    {pad : Bool} {bs1 bs2 : ByteArray} {c : Const}
    (h1 : bs1.size ≤ maxBoundByteString) (h2 : bs2.size ≤ maxBoundByteString)
    (heval : evalBuiltinConst op [.ByteString bs2, .ByteString bs1, .Bool pad] = some c) :
    ∃ bs, c = .ByteString bs ∧ bs.size ≤ maxBoundByteString := by
  have hc1E : cByteStringOk .E bs1 = true := cByteStringOk_of_size_le .E bs1 h1
  have hc2E : cByteStringOk .E bs2 = true := cByteStringOk_of_size_le .E bs2 h2
  have hc1sv : cByteStringOk sv bs1 = true := cByteStringOk_of_size_le sv bs1 h1
  have hc2sv : cByteStringOk sv bs2 = true := cByteStringOk_of_size_le sv bs2 h2
  have hevalE : evalBuiltinConst (sv := .E) op [.ByteString bs2, .ByteString bs1, .Bool pad] = some c := by
    rcases hop with rfl | rfl | rfl
    · dsimp [evalBuiltinConst] at heval ⊢
      rw [if_pos (by simp [hc1sv, hc2sv])] at heval
      rw [if_pos (by simp [hc1E, hc2E])]
      exact heval
    · dsimp [evalBuiltinConst] at heval ⊢
      rw [if_pos (by simp [hc1sv, hc2sv])] at heval
      rw [if_pos (by simp [hc1E, hc2E])]
      exact heval
    · dsimp [evalBuiltinConst] at heval ⊢
      rw [if_pos (by simp [hc1sv, hc2sv])] at heval
      rw [if_pos (by simp [hc1E, hc2E])]
      exact heval
  obtain ⟨bs, rfl, hokE⟩ := bitwiseOp_bounded (sv := .E) hop hevalE
  exact ⟨bs, rfl, by simpa [cByteStringOk, SemVariant.ensurable] using hokE⟩

/-! ## Soundness of `universalBoundedByteString` and `nonNegBoundedInt64` -/

theorem universalBoundedByteString_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      universalBoundedByteString n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      UniversalBoundedBSValue v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [universalBoundedByteString] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [universalBoundedByteString] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hf'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' hf' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [universalBoundedByteString] at h
      exact h
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [universalBoundedByteString, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result UniversalBoundedBSValue hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      have hwa := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
      cases w with
      | VCon c =>
        cases c with
        | ByteString bs => exact ⟨_, rfl, hwa⟩
        | _ => simp [UniversalBoundedBSValue] at hwa
      | _ => simp [UniversalBoundedBSValue] at hwa
    | App f a =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [universalBoundedByteString] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead (b := .EncodeUtf8) (rem := .one .argV) rfl
          (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        obtain ⟨s, rfl, hs⟩ := boundedString_sound hProd n Γ a h hfacts hd hta hwa
        rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
        · cases imp
        · cases heq
          rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
          · cases ht
          · rw [show [CekValue.VCon (.String s)] = [Const.String s].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl] at heval
            dsimp [evalBuiltinConst] at heval
            cases heval
            change (s.toUTF8).size ≤ maxBoundByteString
            rw [String.size_toUTF8]
            exact hs
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead
          (b := .ComplementByteString) (rem := .one .argV) rfl (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        have hwa' := ih Γ a h hfacts hd hfresh.2 hta hwa
        cases wa with
        | VCon c =>
          cases c with
          | ByteString bs =>
            obtain ⟨hcomp, hsz, _⟩ := eval_complementBS_step (sv := sv) bs (cByteStringOk_of_size_le sv bs hwa')
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
            · cases imp
            · cases heq
              rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · rw [hcomp] at heval; cases heval
                change _ ≤ maxBoundByteString
                rw [hsz]; exact hwa'
          | _ => simp [UniversalBoundedBSValue] at hwa'
        | _ => simp [UniversalBoundedBSValue] at hwa'
      · rename_i arg1 hhead
        have hbp : builtinProtocolAfterSuccess (resolveHead n Γ f) = some (.ReplicateByte, .one .argV) := by
          rw [hhead]; rfl
        have hstate := resolveHead_protocol hProd n Γ f hbp hfacts hd htf hwf
        obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
        obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
        rw [← hcs, show valueArity (expectedArgs .ReplicateByte) = 2 from rfl] at hlen
        rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
        cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
        dsimp [evalBuiltinConst] at hc
        split at hc
        · cases hc
        · cases hc
          rename_i hcond
          simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Int.not_lt] at hcond
          change (ByteArray.mk (Array.replicate _ _)).size ≤ maxBoundByteString
          simp only [ByteArray.size, Array.size_replicate, maxBoundByteString]
          omega
      · rename_i padArg leftArg hhead
        simp only [Bool.and_eq_true] at h
        obtain ⟨hleft, hright⟩ := h
        obtain ⟨k₁, k₂, tleft, wpad, wleft, _, _, htleft, hwleft, hfleft, hfacts₁, hd₁, rfl⟩ :=
          resolveHead_app2_split_builtin hP hhead rfl hfacts hd hfresh.1 htf hwf
        have hwleft' := ih Γ leftArg hleft hfacts₁ hd₁ hfleft htleft hwleft
        have hwa' := ih Γ a hright hfacts hd hfresh.2 hta hwa
        cases wleft with
        | VCon cleft =>
          cases cleft with
          | ByteString bs1 =>
            cases wa with
            | VCon cright =>
              cases cright with
              | ByteString bs2 =>
                rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
                · cases imp
                · cases heq
                  rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
                  · cases ht
                  · dsimp only [evalBuiltin] at heval
                    rw [show evalBuiltinPassThrough .AndByteString
                        [.VCon (.ByteString bs2), .VCon (.ByteString bs1), wpad] = none from rfl] at heval
                    simp only at heval
                    cases wpad with
                    | VCon cc =>
                      have hex : extractConsts [.VCon (.ByteString bs2), .VCon (.ByteString bs1), .VCon cc] =
                          some [.ByteString bs2, .ByteString bs1, cc] := rfl
                      rw [hex] at heval; dsimp only at heval
                      cases cc with
                      | Bool pad =>
                        cases hres : evalBuiltinConst .AndByteString
                            [Const.ByteString bs2, Const.ByteString bs1, Const.Bool pad] with
                        | none => rw [hres] at heval; cases heval
                        | some c =>
                          rw [hres] at heval; cases heval
                          obtain ⟨bs, hbs, hsz⟩ := bitwiseOp_universal_size_le (.inl rfl) hwleft' hwa' hres
                          rw [hbs]; exact hsz
                      | _ => dsimp [evalBuiltinConst] at heval; cases heval
                    | _ => simp [extractConsts] at heval
              | _ => simp [UniversalBoundedBSValue] at hwa'
            | _ => simp [UniversalBoundedBSValue] at hwa'
          | _ => simp [UniversalBoundedBSValue] at hwleft'
        | _ => simp [UniversalBoundedBSValue] at hwleft'
      · rename_i padArg leftArg hhead
        simp only [Bool.and_eq_true] at h
        obtain ⟨hleft, hright⟩ := h
        obtain ⟨k₁, k₂, tleft, wpad, wleft, _, _, htleft, hwleft, hfleft, hfacts₁, hd₁, rfl⟩ :=
          resolveHead_app2_split_builtin hP hhead rfl hfacts hd hfresh.1 htf hwf
        have hwleft' := ih Γ leftArg hleft hfacts₁ hd₁ hfleft htleft hwleft
        have hwa' := ih Γ a hright hfacts hd hfresh.2 hta hwa
        cases wleft with
        | VCon cleft =>
          cases cleft with
          | ByteString bs1 =>
            cases wa with
            | VCon cright =>
              cases cright with
              | ByteString bs2 =>
                rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
                · cases imp
                · cases heq
                  rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
                  · cases ht
                  · dsimp only [evalBuiltin] at heval
                    rw [show evalBuiltinPassThrough .OrByteString
                        [.VCon (.ByteString bs2), .VCon (.ByteString bs1), wpad] = none from rfl] at heval
                    simp only at heval
                    cases wpad with
                    | VCon cc =>
                      have hex : extractConsts [.VCon (.ByteString bs2), .VCon (.ByteString bs1), .VCon cc] =
                          some [.ByteString bs2, .ByteString bs1, cc] := rfl
                      rw [hex] at heval; dsimp only at heval
                      cases cc with
                      | Bool pad =>
                        cases hres : evalBuiltinConst .OrByteString
                            [Const.ByteString bs2, Const.ByteString bs1, Const.Bool pad] with
                        | none => rw [hres] at heval; cases heval
                        | some c =>
                          rw [hres] at heval; cases heval
                          obtain ⟨bs, hbs, hsz⟩ :=
                            bitwiseOp_universal_size_le (.inr (.inl rfl)) hwleft' hwa' hres
                          rw [hbs]; exact hsz
                      | _ => dsimp [evalBuiltinConst] at heval; cases heval
                    | _ => simp [extractConsts] at heval
              | _ => simp [UniversalBoundedBSValue] at hwa'
            | _ => simp [UniversalBoundedBSValue] at hwa'
          | _ => simp [UniversalBoundedBSValue] at hwleft'
        | _ => simp [UniversalBoundedBSValue] at hwleft'
      · rename_i padArg leftArg hhead
        simp only [Bool.and_eq_true] at h
        obtain ⟨hleft, hright⟩ := h
        obtain ⟨k₁, k₂, tleft, wpad, wleft, _, _, htleft, hwleft, hfleft, hfacts₁, hd₁, rfl⟩ :=
          resolveHead_app2_split_builtin hP hhead rfl hfacts hd hfresh.1 htf hwf
        have hwleft' := ih Γ leftArg hleft hfacts₁ hd₁ hfleft htleft hwleft
        have hwa' := ih Γ a hright hfacts hd hfresh.2 hta hwa
        cases wleft with
        | VCon cleft =>
          cases cleft with
          | ByteString bs1 =>
            cases wa with
            | VCon cright =>
              cases cright with
              | ByteString bs2 =>
                rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, heval'⟩
                · cases imp
                · cases heq
                  rcases heval' with ⟨_, ht, _⟩ | ⟨_, heval⟩
                  · cases ht
                  · dsimp only [evalBuiltin] at heval
                    rw [show evalBuiltinPassThrough .XorByteString
                        [.VCon (.ByteString bs2), .VCon (.ByteString bs1), wpad] = none from rfl] at heval
                    simp only at heval
                    cases wpad with
                    | VCon cc =>
                      have hex : extractConsts [.VCon (.ByteString bs2), .VCon (.ByteString bs1), .VCon cc] =
                          some [.ByteString bs2, .ByteString bs1, cc] := rfl
                      rw [hex] at heval; dsimp only at heval
                      cases cc with
                      | Bool pad =>
                        cases hres : evalBuiltinConst .XorByteString
                            [Const.ByteString bs2, Const.ByteString bs1, Const.Bool pad] with
                        | none => rw [hres] at heval; cases heval
                        | some c =>
                          rw [hres] at heval; cases heval
                          obtain ⟨bs, hbs, hsz⟩ :=
                            bitwiseOp_universal_size_le (.inr (.inr rfl)) hwleft' hwa' hres
                          rw [hbs]; exact hsz
                      | _ => dsimp [evalBuiltinConst] at heval; cases heval
                    | _ => simp [extractConsts] at heval
              | _ => simp [UniversalBoundedBSValue] at hwa'
            | _ => simp [UniversalBoundedBSValue] at hwa'
          | _ => simp [UniversalBoundedBSValue] at hwleft'
        | _ => simp [UniversalBoundedBSValue] at hwleft'
      · cases h
    | _ => simp [universalBoundedByteString] at h

theorem nonNegBoundedInt64_sound
    {P : List VarId → CekEnv → Expr → CekValue → Prop}
    (hP : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v ∧ freshIn env rhs = true) :
    ∀ (n : Nat) (Γ : List (VarId × Expr)) (e : Expr) {env : List VarId} {ρ : CekEnv}
      {t : Term} {v : CekValue},
      nonNegBoundedInt64 n Γ e = true → FactsHold P Γ env ρ → EnvDistinct env →
      freshIn env e = true → lowerTotalExpr env e = some t → Halts ρ t v →
      NonNegInt64Value v := by
  have hProd : ∀ env ρ rhs v, P env ρ rhs v → Produces env ρ rhs v := fun _ _ _ _ h => (hP _ _ _ _ h).1
  intro n
  induction n with
  | zero => intro Γ e env ρ t v h; simp [nonNegBoundedInt64] at h
  | succ n ih =>
    intro Γ e env ρ t v h hfacts hd hfresh hlow hv
    cases e with
    | Var x =>
      simp only [nonNegBoundedInt64] at h
      cases hf : Γ.find? (fun entry => entry.1 == x) with
      | none => rw [hf] at h; cases h
      | some entry =>
        rw [hf] at h
        obtain ⟨k, _, hp, hfacts', hd'⟩ := fact_of_var hfacts hd hf hlow hv
        obtain ⟨⟨t', ht', hv'⟩, hf'⟩ := hP _ _ _ _ hp
        exact ih Γ entry.2 (by simpa using h) hfacts' hd' hf' ht' hv'
    | Lit lit =>
      obtain ⟨c, ty⟩ := lit
      rw [lowerTotalExpr_lit] at hlow; cases hlow
      rw [halts_constant hv]
      cases c <;> simp [nonNegBoundedInt64] at h
      exact h
    | Case s alts =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [nonNegBoundedInt64, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨_, hall⟩ := h
      obtain ⟨ts, talts, _, htalts, rfl⟩ := lowerTotalExpr_case_some hlow
      refine case_result NonNegInt64Value hv ?_
      intro alt hmem w hw
      obtain ⟨a, ha, hlowa⟩ := lowerTotalExprList_mem htalts alt hmem
      have hfa : freshIn env a = true := by
        have hfl := hfresh.2; rw [freshInList_iff] at hfl; exact hfl a ha
      have hwa := ih Γ a (hall a ha) hfacts hd hfa hlowa hw
      cases w with
      | VCon c =>
        cases c with
        | Integer m => exact ⟨_, rfl, hwa⟩
        | _ => simp [NonNegInt64Value] at hwa
      | _ => simp [NonNegInt64Value] at hwa
    | App f a =>
      simp only [freshIn, Bool.and_eq_true] at hfresh
      simp only [nonNegBoundedInt64] at h
      obtain ⟨tf, ta, htf, hta, rfl⟩ := lowerTotalExpr_app_some hlow
      obtain ⟨wf, wa, hwf, hwa, rest⟩ := halts_apply hv
      split at h
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead
          (b := .LengthOfByteString) (rem := .one .argV) rfl (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        have hwa' := universalBoundedByteString_sound hP n Γ a h hfacts hd hfresh.2 hta hwa
        cases wa with
        | VCon c =>
          cases c with
          | ByteString bs =>
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
            · cases imp
            · cases heq
              rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · rw [eval_lengthOfByteString] at heval; cases heval
                simp only [NonNegInt64Value, word64Ok, Bool.and_eq_true, decide_eq_true_eq]
                change 0 ≤ (bs.size : Int) ∧ (bs.size : Int) < ((2 ^ 64 : Nat) : Int)
                simp only [UniversalBoundedBSValue, maxBoundByteString] at hwa'
                omega
          | _ => simp [UniversalBoundedBSValue] at hwa'
        | _ => simp [UniversalBoundedBSValue] at hwa'
      · rename_i hhead
        have hwf' := resolveHead_forced_halts n Γ f hhead
          (b := .CountSetBits) (rem := .one .argV) rfl (hfacts.mono hProd) hd htf
        rw [halts_unique hwf hwf'] at rest
        have hwa' := universalBoundedByteString_sound hP n Γ a h hfacts hd hfresh.2 hta hwa
        cases wa with
        | VCon c =>
          cases c with
          | ByteString bs =>
            have hok : cByteStringOk sv bs = true := cByteStringOk_of_size_le sv bs hwa'
            obtain ⟨m, heval_cnt, hm⟩ := eval_countSetBits_le bs hok
            rcases apply_reaches rest with ⟨_, _, imp, _⟩ | ⟨_, _, _, heq, _, hres'⟩
            · cases imp
            · cases heq
              rcases hres' with ⟨_, ht, _⟩ | ⟨_, heval⟩
              · cases ht
              · rw [heval_cnt] at heval; cases heval
                simp only [NonNegInt64Value, word64Ok, Bool.and_eq_true, decide_eq_true_eq]
                simp only [UniversalBoundedBSValue, maxBoundByteString] at hwa'
                have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                change 0 ≤ (m : Int) ∧ (m : Int) < ((2 ^ 64 : Nat) : Int)
                omega
          | _ => simp [UniversalBoundedBSValue] at hwa'
        | _ => simp [UniversalBoundedBSValue] at hwa'
      · cases hp : builtinProtocolAfterSuccess (resolveHead n Γ f) with
        | none => rw [hp] at h; cases h
        | some pr =>
          obtain ⟨b, rem⟩ := pr
          rw [hp] at h
          simp only [Option.any_some, Bool.and_eq_true] at h
          obtain ⟨⟨hhead, hfinal⟩, hb⟩ := h
          have hb_eq : b = .IndexByteString := by cases b <;> first | rfl | cases hb
          subst hb_eq
          have hrem : rem = .one .argV := by
            cases rem with
            | one k =>
              simp only [ExpectedArgs.head] at hhead
              cases k
              · rfl
              · exact absurd hhead (by decide)
            | more _ _ => simp [ExpectedArgs.isFinal] at hfinal
          subst hrem
          have hstate := resolveHead_protocol hProd n Γ f hp hfacts hd htf hwf
          obtain ⟨args, hlen, heval⟩ := saturated_apply hstate rest
          obtain ⟨cs, c, hcs, hc, rfl⟩ := evalBuiltin_const (by decide) heval
          rw [← hcs, show valueArity (expectedArgs .IndexByteString) = 2 from rfl] at hlen
          rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩ <;> simp at hlen
          cases x <;> (try cases hc) <;> cases y <;> (try cases hc)
          dsimp [evalBuiltinConst] at hc
          split at hc
          · cases hc
            simp only [NonNegInt64Value, word64Ok, Bool.and_eq_true, decide_eq_true_eq]
            have hlt : ∀ u : UInt8, (u.toNat : Int) < ((2 ^ 64 : Nat) : Int) := fun u => by
              have hu := UInt8.toNat_lt u
              have hpow : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
              omega
            exact ⟨Int.natCast_nonneg _, hlt _⟩
          · cases hc
    | _ => simp [nonNegBoundedInt64] at h

/-! ## Builtin evaluation lemmas -/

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

private theorem eval_mkNilData_unit :
    evalBuiltin .MkNilData [.VCon .Unit] = some (.VCon (.dataList [])) := by
  rw [show [CekValue.VCon .Unit] = [Const.Unit].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_mkNilPairData_unit :
    evalBuiltin .MkNilPairData [.VCon .Unit] = some (.VCon (.pairDataList [])) := by
  rw [show [CekValue.VCon .Unit] = [Const.Unit].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_equalsData_constr_eq (k : Int) (ds1 ds2 : List Moist.Plutus.Data) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.Constr k ds2)), .VCon (.Data (.Constr k ds1))] =
      some (.VCon (.Bool (Moist.Plutus.Data.List ds1 == Moist.Plutus.Data.List ds2))) := by
  rw [show [CekValue.VCon (.Data (.Constr k ds2)), .VCon (.Data (.Constr k ds1))] =
      [Const.Data (.Constr k ds2), .Data (.Constr k ds1)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  change Option.map CekValue.VCon (some (Const.Bool (Moist.Plutus.eqData (.Constr k ds1) (.Constr k ds2)))) = _
  simp [Moist.Plutus.eqData]
  rfl

private theorem eval_equalsData_constr_nil_left (k : Int) (ds : List Moist.Plutus.Data) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.Constr k [])), .VCon (.Data (.Constr k ds))] =
      some (.VCon (.Bool ds.isEmpty)) := by
  rw [show [CekValue.VCon (.Data (.Constr k [])), .VCon (.Data (.Constr k ds))] =
      [Const.Data (.Constr k []), .Data (.Constr k ds)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ds
  · change Option.map CekValue.VCon (some (Const.Bool (Moist.Plutus.eqData (.Constr k []) (.Constr k [])))) = _
    simp [Moist.Plutus.eqData, Moist.Plutus.eqDataList]
  · change Option.map CekValue.VCon (some (Const.Bool (Moist.Plutus.eqData (.Constr k (_ :: _)) (.Constr k [])))) = _
    simp [Moist.Plutus.eqData, Moist.Plutus.eqDataList]

private theorem eval_equalsData_constr_nil_right (k : Int) (ds : List Moist.Plutus.Data) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.Constr k ds)), .VCon (.Data (.Constr k []))] =
      some (.VCon (.Bool ds.isEmpty)) := by
  rw [show [CekValue.VCon (.Data (.Constr k ds)), .VCon (.Data (.Constr k []))] =
      [Const.Data (.Constr k ds), .Data (.Constr k [])].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ds
  · change Option.map CekValue.VCon (some (Const.Bool (Moist.Plutus.eqData (.Constr k []) (.Constr k [])))) = _
    simp [Moist.Plutus.eqData, Moist.Plutus.eqDataList]
  · change Option.map CekValue.VCon (some (Const.Bool (Moist.Plutus.eqData (.Constr k []) (.Constr k (_ :: _))))) = _
    simp [Moist.Plutus.eqData, Moist.Plutus.eqDataList]

private theorem eval_equalsData_constr_empty_pair (k1 k2 : Int) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.Constr k2 [])), .VCon (.Data (.Constr k1 []))] =
      some (.VCon (.Bool (k1 == k2))) := by
  rw [show [CekValue.VCon (.Data (.Constr k2 [])), .VCon (.Data (.Constr k1 []))] =
      [Const.Data (.Constr k2 []), .Data (.Constr k1 [])].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  change Option.map CekValue.VCon (some (Const.Bool (Moist.Plutus.eqData (.Constr k1 []) (.Constr k2 [])))) = _
  simp [Moist.Plutus.eqData, Moist.Plutus.eqDataList]

private theorem eval_equalsData_list_cons_nil_left (d : Moist.Plutus.Data) (ds : List Moist.Plutus.Data) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.List [])), .VCon (.Data (.List (d :: ds)))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Data (.List [])), .VCon (.Data (.List (d :: ds)))] =
      [Const.Data (.List []), .Data (.List (d :: ds))].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_equalsData_list_cons_nil_right (d : Moist.Plutus.Data) (ds : List Moist.Plutus.Data) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.List (d :: ds))), .VCon (.Data (.List []))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Data (.List (d :: ds))), .VCon (.Data (.List []))] =
      [Const.Data (.List (d :: ds)), .Data (.List [])].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_equalsData_map_cons_nil_left (p : Moist.Plutus.Data × Moist.Plutus.Data)
    (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.Map [])), .VCon (.Data (.Map (p :: ps)))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Data (.Map [])), .VCon (.Data (.Map (p :: ps)))] =
      [Const.Data (.Map []), .Data (.Map (p :: ps))].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_equalsData_map_cons_nil_right (p : Moist.Plutus.Data × Moist.Plutus.Data)
    (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) :
    evalBuiltin .EqualsData
        [.VCon (.Data (.Map (p :: ps))), .VCon (.Data (.Map []))] =
      some (.VCon (.Bool false)) := by
  rw [show [CekValue.VCon (.Data (.Map (p :: ps))), .VCon (.Data (.Map []))] =
      [Const.Data (.Map (p :: ps)), .Data (.Map [])].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  rfl

private theorem eval_equalsData_list_nil_left (ds : List Moist.Plutus.Data) :
    evalBuiltin .EqualsData [.VCon (.Data (.List ds)), .VCon (.Data (.List []))] =
      some (.VCon (.Bool ds.isEmpty)) := by
  rw [show [CekValue.VCon (.Data (.List ds)), .VCon (.Data (.List []))] =
      [Const.Data (.List ds), .Data (.List [])].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ds <;> rfl

private theorem eval_equalsData_list_nil_right (ds : List Moist.Plutus.Data) :
    evalBuiltin .EqualsData [.VCon (.Data (.List [])), .VCon (.Data (.List ds))] =
      some (.VCon (.Bool ds.isEmpty)) := by
  rw [show [CekValue.VCon (.Data (.List [])), .VCon (.Data (.List ds))] =
      [Const.Data (.List []), .Data (.List ds)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ds <;> rfl

private theorem eval_equalsData_map_nil_left (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) :
    evalBuiltin .EqualsData [.VCon (.Data (.Map ps)), .VCon (.Data (.Map []))] =
      some (.VCon (.Bool ps.isEmpty)) := by
  rw [show [CekValue.VCon (.Data (.Map ps)), .VCon (.Data (.Map []))] =
      [Const.Data (.Map ps), .Data (.Map [])].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ps <;> rfl

private theorem eval_equalsData_map_nil_right (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) :
    evalBuiltin .EqualsData [.VCon (.Data (.Map [])), .VCon (.Data (.Map ps))] =
      some (.VCon (.Bool ps.isEmpty)) := by
  rw [show [CekValue.VCon (.Data (.Map [])), .VCon (.Data (.Map ps))] =
      [Const.Data (.Map []), .Data (.Map ps)].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ps <;> rfl

private theorem eval_nullList_dataList (ds : List Moist.Plutus.Data) :
    evalBuiltin .NullList [.VCon (.dataList ds)] = some (.VCon (.Bool ds.isEmpty)) := by
  rw [show [CekValue.VCon (.dataList ds)] = [Const.dataList ds].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ds <;> rfl

private theorem eval_nullList_pairDataList (ps : List (Moist.Plutus.Data × Moist.Plutus.Data)) :
    evalBuiltin .NullList [.VCon (.pairDataList ps)] = some (.VCon (.Bool ps.isEmpty)) := by
  rw [show [CekValue.VCon (.pairDataList ps)] = [Const.pairDataList ps].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ rfl]
  cases ps <;> rfl

private theorem eval_unOp_mismatch {unOp : BuiltinFun} (hun : isDataUnOp unOp = true)
    (datum : Moist.Plutus.Data) (hmis : dataKindMatchesUnOp unOp (dataTagKind datum) = false) :
    evalBuiltin unOp [.VCon (.Data datum)] = none := by
  have hpt : evalBuiltinPassThrough unOp [.VCon (.Data datum)] = none := by
    cases unOp <;> simp [isDataUnOp] at hun <;> rfl
  rw [show [CekValue.VCon (.Data datum)] = [Const.Data datum].map CekValue.VCon from rfl,
    evalBuiltin_consts _ _ hpt]
  cases unOp <;> simp [isDataUnOp] at hun <;>
    cases datum <;> simp [dataTagKind, dataKindMatchesUnOp] at hmis <;> rfl

omit sv in
private theorem expectedArgs_unOp {unOp : BuiltinFun} (hun : isDataUnOp unOp = true) :
    expectedArgs unOp = .one .argV := by
  cases unOp <;> simp [isDataUnOp] at hun <;> rfl

/-! ## `FactRel` proofs for Rules 1–6 -/

/-- Rule 1: `EqualsData (ConstrData k1 fs1) (ConstrData k2 fs2)` (equal `word64Ok` tags)
    ⟶ `EqualsData (ListData fs1) (ListData fs2)`. -/
theorem constrConstr_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k1 k2 : Int} {ty1 ty2 : BuiltinType} {fs1 fs2 : Expr}
    (heq : (k1 == k2) = true) (hw64 : word64Ok k1 = true)
    (hfs1 : knownDataList 64 Γ fs1 = true) (hfs2 : knownDataList 64 Γ fs2 = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k1, ty1))) fs1))
        (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k2, ty2))) fs2))
      (.App (.App (.Builtin .EqualsData) (.App (.Builtin .ListData) fs1))
        (.App (.Builtin .ListData) fs2)) := by
  obtain rfl : k1 = k2 := beq_iff_eq.mp heq
  intro env t _ hd hfresh _ _ hlow
  have hff1 : freshIn env fs1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2
  have hff2 : freshIn env fs2 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2
  obtain ⟨tc1, tc2, htc1, htc2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tk1, tfs1, htk1, htfs1, rfl⟩ := lowerTotalExpr_binary htc1
  obtain ⟨tk2, tfs2, htk2, htfs2, rfl⟩ := lowerTotalExpr_binary htc2
  rw [lowerTotalExpr_lit] at htk1 htk2; cases htk1; cases htk2
  refine ⟨.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .ListData) tfs1))
      (.Apply (.Builtin .ListData) tfs2),
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htfs1, htfs2], ?_⟩
  intro ρ π _ _ _ hF
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k1, ty1))) tfs1))
        (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k1, ty2))) tfs2)))
      (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k1, ty2))) tfs2) ρ :: π)
        ρ tfs1) :=
    reaches_of_steps 11 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .ListData) tfs1))
        (.Apply (.Builtin .ListData) tfs2)))
      (.compute (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Builtin .ListData) tfs2) ρ :: π)
        ρ tfs1) :=
    reaches_of_steps 7 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vfs1 hvfs1
  obtain ⟨ds1, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ fs1 hfs1 hF hd hff1 htfs1 hvfs1
  have hsrc2 : Reaches
      (.ret (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k1, ty2))) tfs2) ρ :: π)
        (.VCon (.dataList ds1)))
      (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Constr k1 ds1))] (.one .argV)) :: π)
        ρ tfs2) :=
    reaches_trans (ret_builtin_final rfl rfl (eval_constrData_word64 k1 hw64 ds1)) (reaches_of_steps 9 rfl)
  have htgt2 : Reaches
      (.ret (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Builtin .ListData) tfs2) ρ :: π)
        (.VCon (.dataList ds1)))
      (.compute (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.List ds1))] (.one .argV)) :: π)
        ρ tfs2) :=
    reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList ds1)) (reaches_of_steps 5 rfl)
  refine obsRefines_of_reaches hsrc2 htgt2 ?_
  refine obsRefines_of_continuation ?_
  intro vfs2 hvfs2
  obtain ⟨ds2, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ fs2 hfs2 hF hd hff2 htfs2 hvfs2
  have hsrc3 : Reaches
      (.ret (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Constr k1 ds1))] (.one .argV)) :: π)
        (.VCon (.dataList ds2)))
      (.ret π (.VCon (.Bool (Moist.Plutus.Data.List ds1 == Moist.Plutus.Data.List ds2)))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
      eval_constrData_word64 k1 hw64 ds2, eval_equalsData_constr_eq k1 ds1 ds2]⟩
  have htgt3 : Reaches
      (.ret (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.List ds1))] (.one .argV)) :: π)
        (.VCon (.dataList ds2)))
      (.ret π (.VCon (.Bool (Moist.Plutus.Data.List ds1 == Moist.Plutus.Data.List ds2)))) := by
    have hev_eq : evalBuiltin .EqualsData
        [.VCon (.Data (.List ds2)), .VCon (.Data (.List ds1))] =
        some (.VCon (.Bool (Moist.Plutus.Data.List ds1 == Moist.Plutus.Data.List ds2))) := by
      rw [show [CekValue.VCon (.Data (.List ds2)), .VCon (.Data (.List ds1))] =
          [Const.Data (.List ds2), .Data (.List ds1)].map CekValue.VCon from rfl,
        evalBuiltin_consts _ _ rfl]
      rfl
    exact ⟨2, by
      simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
        evalBuiltin_listData_dataList ds2, hev_eq]⟩
  exact obsRefines_of_reaches hsrc3 htgt3 (obsRefines_refl _)

/-- Rule 2a: `EqualsData (ConstrData (.Lit (.Integer k1, ty1)) fs) (.Lit (.Data (.Constr k2 []), ty2))`
    ⟶ `NullList fs`. -/
theorem constrLit_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k1 k2 : Int} {ty1 ty2 : BuiltinType} {fs : Expr}
    (heq : (k1 == k2) = true) (hw64 : word64Ok k1 = true)
    (hfs : knownDataList 64 Γ fs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k1, ty1))) fs))
        (.Lit (.Data (.Constr k2 []), ty2)))
      (.App (.Force (.Builtin .NullList)) fs) := by
  obtain rfl : k1 = k2 := beq_iff_eq.mp heq
  intro env t _ hd hfresh _ _ hlow
  have hff : freshIn env fs = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2
  obtain ⟨tc, tlit, htc, htlit, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tk, tfs, htk, htfs, rfl⟩ := lowerTotalExpr_binary htc
  rw [lowerTotalExpr_lit] at htk htlit; cases htk; cases htlit
  refine ⟨.Apply (.Force (.Builtin .NullList)) tfs,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htfs], ?_⟩
  intro ρ π _ _ _ hF
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k1, ty1))) tfs))
        (.Constant (.Data (.Constr k1 []), ty2))))
      (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.Constr k1 []), ty2)) ρ :: π) ρ tfs) :=
    reaches_of_steps 11 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tfs))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tfs) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vfs hvfs
  obtain ⟨ds, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ fs hfs hF hd hff htfs hvfs
  have hsrc2 : Reaches
      (.ret (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Constant (.Data (.Constr k1 []), ty2)) ρ :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨5, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
      eval_constrData_word64 k1 hw64 ds, eval_equalsData_constr_nil_left k1 ds]⟩
  have htgt2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨1, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, eval_nullList_dataList ds]⟩
  exact obsRefines_of_reaches hsrc2 htgt2 (obsRefines_refl _)

/-- Rule 2b (symmetric): `EqualsData (.Lit (.Data (.Constr k2 []), ty2)) (ConstrData (.Lit (.Integer k1, ty1)) fs)`
    ⟶ `NullList fs`. -/
theorem constrLit_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k1 k2 : Int} {ty1 ty2 : BuiltinType} {fs : Expr}
    (heq : (k1 == k2) = true) (hw64 : word64Ok k1 = true)
    (hfs : knownDataList 64 Γ fs = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.Lit (.Data (.Constr k2 []), ty2)))
        (.App (.App (.Builtin .ConstrData) (.Lit (.Integer k1, ty1))) fs))
      (.App (.Force (.Builtin .NullList)) fs) := by
  obtain rfl : k1 = k2 := beq_iff_eq.mp heq
  intro env t _ hd hfresh _ _ hlow
  have hff : freshIn env fs = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2
  obtain ⟨tlit, tc, htlit, htc, rfl⟩ := lowerTotalExpr_binary hlow
  rw [lowerTotalExpr_lit] at htlit; cases htlit
  obtain ⟨tk, tfs, htk, htfs, rfl⟩ := lowerTotalExpr_binary htc
  rw [lowerTotalExpr_lit] at htk; cases htk
  refine ⟨.Apply (.Force (.Builtin .NullList)) tfs,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htfs], ?_⟩
  intro ρ π _ _ _ hF
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Constant (.Data (.Constr k1 []), ty2)))
        (.Apply (.Apply (.Builtin .ConstrData) (.Constant (.Integer k1, ty1))) tfs)))
      (.compute (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Constr k1 []))] (.one .argV)) :: π) ρ tfs) :=
    reaches_of_steps 14 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tfs))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tfs) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vfs hvfs
  obtain ⟨ds, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ fs hfs hF hd hff htfs hvfs
  have hsrc2 : Reaches
      (.ret (.funV (.VBuiltin .ConstrData [.VCon (.Integer k1)] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Constr k1 []))] (.one .argV)) :: π)
        (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨2, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail,
      eval_constrData_word64 k1 hw64 ds, eval_equalsData_constr_nil_right k1 ds]⟩
  have htgt2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := ⟨1, by
    simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, eval_nullList_dataList ds]⟩
  exact obsRefines_of_reaches hsrc2 htgt2 (obsRefines_refl _)

/-- Rule 3: `EqualsData (ConstrData k1 (MkNilData u1)) (ConstrData k2 (MkNilData u2))`
    ⟶ `EqualsInteger k1 k2`. -/
theorem constrEmpty_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {k1 k2 u1 u2 : Expr}
    (hk1 : nonNegBoundedInt64 64 Γ k1 = true) (hk2 : nonNegBoundedInt64 64 Γ k2 = true)
    (hku1 : knownUnit 64 Γ u1 = true) (hku2 : knownUnit 64 Γ u2 = true)
    (htot1 : totalWithFacts 64 Γ u1 = true) (htot2 : totalWithFacts 64 Γ u2 = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.App (.Builtin .ConstrData) k1) (.App (.Builtin .MkNilData) u1)))
        (.App (.App (.Builtin .ConstrData) k2) (.App (.Builtin .MkNilData) u2)))
      (.App (.App (.Builtin .EqualsInteger) k1) k2) := by
  intro env t _ hd hfresh _ _ hlow
  have hfk1 : freshIn env k1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.1.2
  have hfu1 : freshIn env u1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.2
  have hfk2 : freshIn env k2 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.1.2
  have hfu2 : freshIn env u2 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.2
  obtain ⟨tc1, tc2, htc1, htc2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tk1, tmn1, htk1, htmn1, rfl⟩ := lowerTotalExpr_binary htc1
  obtain ⟨tk2, tmn2, htk2, htmn2, rfl⟩ := lowerTotalExpr_binary htc2
  obtain ⟨tu1, htu1, rfl⟩ := lowerTotalExpr_unary_builtin htmn1
  obtain ⟨tu2, htu2, rfl⟩ := lowerTotalExpr_unary_builtin htmn2
  refine ⟨.Apply (.Apply (.Builtin .EqualsInteger) tk1) tk2,
    by simp [MIR.lowerTotalExpr_app, lowerTotalExpr_builtin, htk1, htk2], ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vu1, hvu1⟩ := totalWithFacts_sound PF_hP 64 Γ u1 htot1 hF hd hfu1 hws htu1
  have hu1_eq : vu1 = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u1 hku1 hF hd htu1 hvu1
  subst hu1_eq
  obtain ⟨vu2, hvu2⟩ := totalWithFacts_sound PF_hP 64 Γ u2 htot2 hF hd hfu2 hws htu2
  have hu2_eq : vu2 = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u2 hku2 hF hd htu2 hvu2
  subst hu2_eq
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Apply (.Builtin .ConstrData) tk1) (.Apply (.Builtin .MkNilData) tu1)))
        (.Apply (.Apply (.Builtin .ConstrData) tk2) (.Apply (.Builtin .MkNilData) tu2))))
      (.compute (.funV (.VBuiltin .ConstrData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Builtin .MkNilData) tu1) ρ ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Apply (.Builtin .ConstrData) tk2) (.Apply (.Builtin .MkNilData) tu2)) ρ :: π)
        ρ tk1) :=
    reaches_of_steps 8 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsInteger) tk1) tk2))
      (.compute (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
        .arg tk2 ρ :: π) ρ tk1) :=
    reaches_of_steps 4 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vk1 hvk1
  have hnk1 := nonNegBoundedInt64_sound PF_hP 64 Γ k1 hk1 hF hd hfk1 htk1 hvk1
  cases vk1 with
  | VCon ck1 =>
    cases ck1 with
    | Integer n1 =>
      have hw64_1 : word64Ok n1 = true := hnk1
      have hsrc2 : Reaches
          (.ret (.funV (.VBuiltin .ConstrData [] (.more .argV (.one .argV))) ::
            .arg (.Apply (.Builtin .MkNilData) tu1) ρ ::
            .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
            .arg (.Apply (.Apply (.Builtin .ConstrData) tk2) (.Apply (.Builtin .MkNilData) tu2)) ρ :: π)
            (.VCon (.Integer n1)))
          (.compute (.funV (.VBuiltin .ConstrData [] (.more .argV (.one .argV))) ::
            .arg (.Apply (.Builtin .MkNilData) tu2) ρ ::
            .funV (.VBuiltin .EqualsData [.VCon (.Data (.Constr n1 []))] (.one .argV)) :: π)
            ρ tk2) := by
        refine reaches_trans (reaches_of_steps 5 rfl) ?_
        refine reaches_trans (halts_on_stack hvu1 _) ?_
        refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilData_unit) ?_
        refine reaches_trans (ret_builtin_final rfl rfl (eval_constrData_word64 n1 hw64_1 [])) ?_
        exact reaches_of_steps 6 rfl
      have htgt2 : Reaches
          (.ret (.funV (.VBuiltin .EqualsInteger [] (.more .argV (.one .argV))) ::
            .arg tk2 ρ :: π) (.VCon (.Integer n1)))
          (.compute (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer n1)] (.one .argV)) :: π) ρ tk2) :=
        reaches_of_steps 2 rfl
      refine obsRefines_of_reaches hsrc2 htgt2 ?_
      refine obsRefines_of_continuation ?_
      intro vk2 hvk2
      have hnk2 := nonNegBoundedInt64_sound PF_hP 64 Γ k2 hk2 hF hd hfk2 htk2 hvk2
      cases vk2 with
      | VCon ck2 =>
        cases ck2 with
        | Integer n2 =>
          have hw64_2 : word64Ok n2 = true := hnk2
          have hsrc3 : Reaches
              (.ret (.funV (.VBuiltin .ConstrData [] (.more .argV (.one .argV))) ::
                .arg (.Apply (.Builtin .MkNilData) tu2) ρ ::
                .funV (.VBuiltin .EqualsData [.VCon (.Data (.Constr n1 []))] (.one .argV)) :: π)
                (.VCon (.Integer n2)))
              (.ret π (.VCon (.Bool (n1 == n2)))) := by
            refine reaches_trans (reaches_of_steps 5 rfl) ?_
            refine reaches_trans (halts_on_stack hvu2 _) ?_
            refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilData_unit) ?_
            refine reaches_trans (ret_builtin_final rfl rfl (eval_constrData_word64 n2 hw64_2 [])) ?_
            exact ret_builtin_final rfl rfl (eval_equalsData_constr_empty_pair n1 n2)
          have hev_ei : evalBuiltin .EqualsInteger
              [.VCon (.Integer n2), .VCon (.Integer n1)] = some (.VCon (.Bool (n1 == n2))) := by
            rw [show [CekValue.VCon (.Integer n2), .VCon (.Integer n1)] =
                [Const.Integer n2, .Integer n1].map CekValue.VCon from rfl,
              evalBuiltin_consts _ _ rfl]
            rfl
          have htgt3 : Reaches
              (.ret (.funV (.VBuiltin .EqualsInteger [.VCon (.Integer n1)] (.one .argV)) :: π)
                (.VCon (.Integer n2)))
              (.ret π (.VCon (.Bool (n1 == n2)))) :=
            ret_builtin_final rfl rfl hev_ei
          exact obsRefines_of_reaches hsrc3 htgt3 (obsRefines_refl _)
        | _ => simp [NonNegInt64Value] at hnk2
      | _ => simp [NonNegInt64Value] at hnk2
    | _ => simp [NonNegInt64Value] at hnk1
  | _ => simp [NonNegInt64Value] at hnk1

/-- Rule 4a (ListData forward): `EqualsData (ListData (MkCons h1 t1)) (ListData (MkNilData u))`
    ⟶ `false`. -/
theorem listConsNil_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {h1 t1 u : Expr}
    (hh : knownData 64 Γ h1 = true) (ht : knownDataList 64 Γ t1 = true)
    (hu : knownUnit 64 Γ u = true)
    (htoth : totalWithFacts 64 Γ h1 = true) (htott : totalWithFacts 64 Γ t1 = true)
    (htotu : totalWithFacts 64 Γ u = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .ListData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)))
        (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfh : freshIn env h1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.1.2
  have hft : freshIn env t1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.2
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.2
  obtain ⟨tld1, tld2, htld1, htld2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tmc, htmc, rfl⟩ := lowerTotalExpr_unary_builtin htld1
  obtain ⟨th1, tt1, hth1, htt1, rfl⟩ := lowerTotalExpr_forced1_binary htmc
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htld2
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h1 htoth hF hd hfh hws hth1
  obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t1 htott hF hd hft hws htt1
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu hws htu
  obtain ⟨d1, rfl⟩ := ByteListAlgebra.knownData_sound PF_hP 64 Γ h1 hh hF hd hfh hth1 hvh
  obtain ⟨ds1, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ t1 ht hF hd hft htt1 hvt
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Builtin .ListData) (.Apply (.Apply (.Force (.Builtin .MkCons)) th1) tt1)))
        (.Apply (.Builtin .ListData) (.Apply (.Builtin .MkNilData) tu))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 13 rfl) ?_
    refine reaches_trans (halts_on_stack hvh _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvt _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_mkCons_data d1 ds1)) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList (d1 :: ds1))) ?_
    refine reaches_trans (reaches_of_steps 8 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList [])) ?_
    exact ret_builtin_final rfl rfl (eval_equalsData_list_cons_nil_left d1 ds1)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4b (ListData symmetric): `EqualsData (ListData (MkNilData u)) (ListData (MkCons h1 t1))`
    ⟶ `false`. -/
theorem listConsNil_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {h1 t1 u : Expr}
    (hh : knownData 64 Γ h1 = true) (ht : knownDataList 64 Γ t1 = true)
    (hu : knownUnit 64 Γ u = true)
    (htoth : totalWithFacts 64 Γ h1 = true) (htott : totalWithFacts 64 Γ t1 = true)
    (htotu : totalWithFacts 64 Γ u = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)))
        (.App (.Builtin .ListData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.2
  have hfh : freshIn env h1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.1.2
  have hft : freshIn env t1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.2
  obtain ⟨tld1, tld2, htld1, htld2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htld1
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  obtain ⟨tmc, htmc, rfl⟩ := lowerTotalExpr_unary_builtin htld2
  obtain ⟨th1, tt1, hth1, htt1, rfl⟩ := lowerTotalExpr_forced1_binary htmc
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu hws htu
  obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h1 htoth hF hd hfh hws hth1
  obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t1 htott hF hd hft hws htt1
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  obtain ⟨d1, rfl⟩ := ByteListAlgebra.knownData_sound PF_hP 64 Γ h1 hh hF hd hfh hth1 hvh
  obtain ⟨ds1, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ t1 ht hF hd hft htt1 hvt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Builtin .ListData) (.Apply (.Builtin .MkNilData) tu)))
        (.Apply (.Builtin .ListData) (.Apply (.Apply (.Force (.Builtin .MkCons)) th1) tt1))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 10 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList [])) ?_
    refine reaches_trans (reaches_of_steps 11 rfl) ?_
    refine reaches_trans (halts_on_stack hvh _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvt _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_mkCons_data d1 ds1)) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList (d1 :: ds1))) ?_
    exact ret_builtin_final rfl rfl (eval_equalsData_list_cons_nil_right d1 ds1)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4c (MapData forward): `EqualsData (MapData (MkCons h1 t1)) (MapData (MkNilPairData u))`
    ⟶ `false`. -/
theorem mapConsNil_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {h1 t1 u : Expr}
    (hh : knownDataPair 64 Γ h1 = true) (ht : knownPairDataList 64 Γ t1 = true)
    (hu : knownUnit 64 Γ u = true)
    (htoth : totalWithFacts 64 Γ h1 = true) (htott : totalWithFacts 64 Γ t1 = true)
    (htotu : totalWithFacts 64 Γ u = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .MapData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)))
        (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfh : freshIn env h1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.1.2
  have hft : freshIn env t1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.2
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.2
  obtain ⟨tmd1, tmd2, htmd1, htmd2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tmc, htmc, rfl⟩ := lowerTotalExpr_unary_builtin htmd1
  obtain ⟨th1, tt1, hth1, htt1, rfl⟩ := lowerTotalExpr_forced1_binary htmc
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htmd2
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h1 htoth hF hd hfh hws hth1
  obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t1 htott hF hd hft hws htt1
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu hws htu
  obtain ⟨d1, d2, rfl⟩ := ByteListAlgebra.knownDataPair_sound PF_hP 64 Γ h1 hh hF hd hfh hth1 hvh
  obtain ⟨ps1, rfl⟩ := ByteListAlgebra.knownPairDataList_sound PF_hP 64 Γ t1 ht hF hd hft htt1 hvt
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Builtin .MapData) (.Apply (.Apply (.Force (.Builtin .MkCons)) th1) tt1)))
        (.Apply (.Builtin .MapData) (.Apply (.Builtin .MkNilPairData) tu))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 13 rfl) ?_
    refine reaches_trans (halts_on_stack hvh _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvt _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_mkCons_pairData d1 d2 ps1)) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList ((d1, d2) :: ps1))) ?_
    refine reaches_trans (reaches_of_steps 8 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilPairData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList [])) ?_
    exact ret_builtin_final rfl rfl (eval_equalsData_map_cons_nil_left (d1, d2) ps1)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 4d (MapData symmetric): `EqualsData (MapData (MkNilPairData u)) (MapData (MkCons h1 t1))`
    ⟶ `false`. -/
theorem mapConsNil_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {h1 t1 u : Expr}
    (hh : knownDataPair 64 Γ h1 = true) (ht : knownPairDataList 64 Γ t1 = true)
    (hu : knownUnit 64 Γ u = true)
    (htoth : totalWithFacts 64 Γ h1 = true) (htott : totalWithFacts 64 Γ t1 = true)
    (htotu : totalWithFacts 64 Γ u = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)))
        (.App (.Builtin .MapData) (.App (.App (.Force (.Builtin .MkCons)) h1) t1)))
      (.Lit (.Bool false, .AtomicType .TypeBool)) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.2
  have hfh : freshIn env h1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.1.2
  have hft : freshIn env t1 = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.2
  obtain ⟨tmd1, tmd2, htmd1, htmd2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htmd1
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  obtain ⟨tmc, htmc, rfl⟩ := lowerTotalExpr_unary_builtin htmd2
  obtain ⟨th1, tt1, hth1, htt1, rfl⟩ := lowerTotalExpr_forced1_binary htmc
  refine ⟨.Constant (.Bool false, .AtomicType .TypeBool), lowerTotalExpr_lit env _ _, ?_⟩
  intro ρ π henv _ _ hF
  have hws := wellSized_of_wellFormed henv
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu hws htu
  obtain ⟨vh, hvh⟩ := totalWithFacts_sound PF_hP 64 Γ h1 htoth hF hd hfh hws hth1
  obtain ⟨vt, hvt⟩ := totalWithFacts_sound PF_hP 64 Γ t1 htott hF hd hft hws htt1
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  obtain ⟨d1, d2, rfl⟩ := ByteListAlgebra.knownDataPair_sound PF_hP 64 Γ h1 hh hF hd hfh hth1 hvh
  obtain ⟨ps1, rfl⟩ := ByteListAlgebra.knownPairDataList_sound PF_hP 64 Γ t1 ht hF hd hft htt1 hvt
  have hsrc : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Builtin .MapData) (.Apply (.Builtin .MkNilPairData) tu)))
        (.Apply (.Builtin .MapData) (.Apply (.Apply (.Force (.Builtin .MkCons)) th1) tt1))))
      (.ret π (.VCon (.Bool false))) := by
    refine reaches_trans (reaches_of_steps 10 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilPairData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList [])) ?_
    refine reaches_trans (reaches_of_steps 11 rfl) ?_
    refine reaches_trans (halts_on_stack hvh _) ?_
    refine reaches_trans (reaches_of_steps 2 rfl) ?_
    refine reaches_trans (halts_on_stack hvt _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (eval_mkCons_pairData d1 d2 ps1)) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList ((d1, d2) :: ps1))) ?_
    exact ret_builtin_final rfl rfl (eval_equalsData_map_cons_nil_right (d1, d2) ps1)
  exact obsRefines_of_reaches hsrc (halts_on_stack (halts_constant_of _ _) _) (obsRefines_refl _)

/-- Rule 5a (ListData forward): `EqualsData (ListData (MkNilData u)) (ListData ys)`
    ⟶ `NullList ys`. -/
theorem listNil_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {u ys : Expr}
    (hu : knownUnit 64 Γ u = true) (htotu : totalWithFacts 64 Γ u = true)
    (hys : knownDataList 64 Γ ys = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)))
        (.App (.Builtin .ListData) ys))
      (.App (.Force (.Builtin .NullList)) ys) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.2
  have hfys : freshIn env ys = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2
  obtain ⟨tld1, tld2, htld1, htld2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htld1
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  obtain ⟨tys, htys, rfl⟩ := lowerTotalExpr_unary_builtin htld2
  refine ⟨.Apply (.Force (.Builtin .NullList)) tys,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htys], ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu
    (wellSized_of_wellFormed henv) htu
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Builtin .ListData) (.Apply (.Builtin .MkNilData) tu)))
        (.Apply (.Builtin .ListData) tys)))
      (.compute (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.List []))] (.one .argV)) :: π) ρ tys) := by
    refine reaches_trans (reaches_of_steps 10 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList [])) ?_
    exact reaches_of_steps 5 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tys))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tys) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vys hvys
  obtain ⟨ds, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ ys hys hF hd hfys htys hvys
  have hsrc2 : Reaches
      (.ret (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.List []))] (.one .argV)) :: π)
        (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) :=
    reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList ds))
      (ret_builtin_final rfl rfl (eval_equalsData_list_nil_left ds))
  have htgt2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) :=
    ret_builtin_final rfl rfl (eval_nullList_dataList ds)
  exact obsRefines_of_reaches hsrc2 htgt2 (obsRefines_refl _)

/-- Rule 5b (ListData symmetric): `EqualsData (ListData ys) (ListData (MkNilData u))`
    ⟶ `NullList ys`. -/
theorem listNil_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {u ys : Expr}
    (hu : knownUnit 64 Γ u = true) (htotu : totalWithFacts 64 Γ u = true)
    (hys : knownDataList 64 Γ ys = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .ListData) ys))
        (.App (.Builtin .ListData) (.App (.Builtin .MkNilData) u)))
      (.App (.Force (.Builtin .NullList)) ys) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfys : freshIn env ys = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.2
  obtain ⟨tld1, tld2, htld1, htld2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tys, htys, rfl⟩ := lowerTotalExpr_unary_builtin htld1
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htld2
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  refine ⟨.Apply (.Force (.Builtin .NullList)) tys,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htys], ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu
    (wellSized_of_wellFormed henv) htu
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .ListData) tys))
        (.Apply (.Builtin .ListData) (.Apply (.Builtin .MkNilData) tu))))
      (.compute (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Builtin .ListData) (.Apply (.Builtin .MkNilData) tu)) ρ :: π) ρ tys) :=
    reaches_of_steps 7 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tys))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tys) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vys hvys
  obtain ⟨ds, rfl⟩ := ByteListAlgebra.knownDataList_sound PF_hP 64 Γ ys hys hF hd hfys htys hvys
  have hsrc2 : Reaches
      (.ret (.funV (.VBuiltin .ListData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Builtin .ListData) (.Apply (.Builtin .MkNilData) tu)) ρ :: π)
        (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) := by
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList ds)) ?_
    refine reaches_trans (reaches_of_steps 8 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_listData_dataList [])) ?_
    exact ret_builtin_final rfl rfl (eval_equalsData_list_nil_right ds)
  have htgt2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.dataList ds)))
      (.ret π (.VCon (.Bool ds.isEmpty))) :=
    ret_builtin_final rfl rfl (eval_nullList_dataList ds)
  exact obsRefines_of_reaches hsrc2 htgt2 (obsRefines_refl _)

/-- Rule 5c (MapData forward): `EqualsData (MapData (MkNilPairData u)) (MapData ps)`
    ⟶ `NullList ps`. -/
theorem mapNil_left_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {u ps : Expr}
    (hu : knownUnit 64 Γ u = true) (htotu : totalWithFacts 64 Γ u = true)
    (hps : knownPairDataList 64 Γ ps = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)))
        (.App (.Builtin .MapData) ps))
      (.App (.Force (.Builtin .NullList)) ps) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2.2
  have hfps : freshIn env ps = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2
  obtain ⟨tmd1, tmd2, htmd1, htmd2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htmd1
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  obtain ⟨tps, htps, rfl⟩ := lowerTotalExpr_unary_builtin htmd2
  refine ⟨.Apply (.Force (.Builtin .NullList)) tps,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htps], ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu
    (wellSized_of_wellFormed henv) htu
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData)
        (.Apply (.Builtin .MapData) (.Apply (.Builtin .MkNilPairData) tu)))
        (.Apply (.Builtin .MapData) tps)))
      (.compute (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Map []))] (.one .argV)) :: π) ρ tps) := by
    refine reaches_trans (reaches_of_steps 10 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilPairData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList [])) ?_
    exact reaches_of_steps 5 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tps))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tps) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vps hvps
  obtain ⟨pairs, rfl⟩ := ByteListAlgebra.knownPairDataList_sound PF_hP 64 Γ ps hps hF hd hfps htps hvps
  have hsrc2 : Reaches
      (.ret (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [.VCon (.Data (.Map []))] (.one .argV)) :: π)
        (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) :=
    reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList pairs))
      (ret_builtin_final rfl rfl (eval_equalsData_map_nil_left pairs))
  have htgt2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) :=
    ret_builtin_final rfl rfl (eval_nullList_pairDataList pairs)
  exact obsRefines_of_reaches hsrc2 htgt2 (obsRefines_refl _)

/-- Rule 5d (MapData symmetric): `EqualsData (MapData ps) (MapData (MkNilPairData u))`
    ⟶ `NullList ps`. -/
theorem mapNil_right_factRel {G : VarId → Prop} {Γ : List (VarId × Expr)}
    {u ps : Expr}
    (hu : knownUnit 64 Γ u = true) (htotu : totalWithFacts 64 Γ u = true)
    (hps : knownPairDataList 64 Γ ps = true) :
    FactRel G PF Γ
      (.App (.App (.Builtin .EqualsData)
        (.App (.Builtin .MapData) ps))
        (.App (.Builtin .MapData) (.App (.Builtin .MkNilPairData) u)))
      (.App (.Force (.Builtin .NullList)) ps) := by
  intro env tm _ hd hfresh _ _ hlow
  have hfps : freshIn env ps = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.1.2.2
  have hfu : freshIn env u = true := by
    simp only [freshIn, Bool.and_eq_true] at hfresh; exact hfresh.2.2.2
  obtain ⟨tmd1, tmd2, htmd1, htmd2, rfl⟩ := lowerTotalExpr_binary hlow
  obtain ⟨tps, htps, rfl⟩ := lowerTotalExpr_unary_builtin htmd1
  obtain ⟨tmn, htmn, rfl⟩ := lowerTotalExpr_unary_builtin htmd2
  obtain ⟨tu, htu, rfl⟩ := lowerTotalExpr_unary_builtin htmn
  refine ⟨.Apply (.Force (.Builtin .NullList)) tps,
    by simp [MIR.lowerTotalExpr_app, MIR.lowerTotalExpr_force, lowerTotalExpr_builtin, htps], ?_⟩
  intro ρ π henv _ _ hF
  obtain ⟨vu, hvu⟩ := totalWithFacts_sound PF_hP 64 Γ u htotu hF hd hfu
    (wellSized_of_wellFormed henv) htu
  have hu_eq : vu = .VCon .Unit :=
    EqualArmsAlgebra.knownUnit_sound PF_produces 64 Γ u hu hF hd htu hvu
  subst hu_eq
  have hsrc1 : Reaches
      (.compute π ρ (.Apply (.Apply (.Builtin .EqualsData) (.Apply (.Builtin .MapData) tps))
        (.Apply (.Builtin .MapData) (.Apply (.Builtin .MkNilPairData) tu))))
      (.compute (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Builtin .MapData) (.Apply (.Builtin .MkNilPairData) tu)) ρ :: π) ρ tps) :=
    reaches_of_steps 7 rfl
  have htgt1 : Reaches
      (.compute π ρ (.Apply (.Force (.Builtin .NullList)) tps))
      (.compute (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) ρ tps) :=
    reaches_of_steps 5 rfl
  refine obsRefines_of_reaches hsrc1 htgt1 ?_
  refine obsRefines_of_continuation ?_
  intro vps hvps
  obtain ⟨pairs, rfl⟩ := ByteListAlgebra.knownPairDataList_sound PF_hP 64 Γ ps hps hF hd hfps htps hvps
  have hsrc2 : Reaches
      (.ret (.funV (.VBuiltin .MapData [] (.one .argV)) ::
        .funV (.VBuiltin .EqualsData [] (.more .argV (.one .argV))) ::
        .arg (.Apply (.Builtin .MapData) (.Apply (.Builtin .MkNilPairData) tu)) ρ :: π)
        (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) := by
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList pairs)) ?_
    refine reaches_trans (reaches_of_steps 8 rfl) ?_
    refine reaches_trans (halts_on_stack hvu _) ?_
    refine reaches_trans (ret_builtin_final rfl rfl eval_mkNilPairData_unit) ?_
    refine reaches_trans (ret_builtin_final rfl rfl (evalBuiltin_mapData_pairDataList [])) ?_
    exact ret_builtin_final rfl rfl (eval_equalsData_map_nil_right pairs)
  have htgt2 : Reaches
      (.ret (.funV (.VBuiltin .NullList [] (.one .argV)) :: π) (.VCon (.pairDataList pairs)))
      (.ret π (.VCon (.Bool pairs.isEmpty))) :=
    ret_builtin_final rfl rfl (eval_nullList_pairDataList pairs)
  exact obsRefines_of_reaches hsrc2 htgt2 (obsRefines_refl _)

/-- Rule 6: Mismatched `Data` destructor-over-constructor error folding:
    `.App (.Builtin unOp) d` ⟶ `retainEvalTraceFree base Γ d .Error`. -/
theorem unDataMismatch_factRel {G : VarId → Prop} (base : Nat) {Γ : List (VarId × Expr)}
    {unOp : BuiltinFun} {d : Expr} {dk : Moist.MIR.Advanced.DataIdentity.DataKind}
    (hun : isDataUnOp unOp = true) (hdk : dataKind 64 Γ d = some dk)
    (hmis : dataKindMatchesUnOp unOp dk = false) :
    FactRel G PF Γ (.App (.Builtin unOp) d) (retainEvalTraceFree base Γ d .Error) := by
  intro env tm _ hd hfresh _ _ hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hfd : freshIn env d = true := hfresh.2
  obtain ⟨td, htd, rfl⟩ := lowerTotalExpr_unary_builtin hlow
  have hexp := expectedArgs_unOp hun
  have hhead : ∀ (π : Stack) (ρ : CekEnv),
      Reaches (.compute π ρ (.Apply (.Builtin unOp) td))
        (.compute (.funV (.VBuiltin unOp [] (.one .argV)) :: π) ρ td) := fun π ρ => by
    refine ⟨3, ?_⟩
    simp [steps, step, hexp]
  unfold retainEvalTraceFree
  split
  · rename_i htotal
    simp only [Bool.and_eq_true] at htotal
    refine ⟨.Error, lowerTotalExpr_error env, ?_⟩
    intro ρ π henv _ _ hF
    obtain ⟨vd, hvd⟩ := totalWithFacts_sound PF_hP 64 Γ d htotal.1 hF hd hfd
      (wellSized_of_wellFormed henv) htd
    obtain ⟨datum, rfl, htag⟩ := dataKind_sound PF_produces 64 Γ d hdk hF hd htd hvd
    rw [← htag] at hmis
    have hev_none := eval_unOp_mismatch hun datum hmis
    have hsrc : Reaches (.compute π ρ (.Apply (.Builtin unOp) td)) .error := by
      refine reaches_trans (hhead π ρ) ?_
      refine reaches_trans (halts_on_stack hvd _) ?_
      exact ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_none]⟩
    have htgt : Reaches (.compute π ρ .Error) .error := ⟨1, rfl⟩
    exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)
  · refine ⟨.Apply (.Lam 0 .Error) td, ?_, ?_⟩
    · rw [lowerTotalExpr_let_single, htd, lowerTotalExpr_error]; rfl
    · intro ρ π _ _ _ hF
      refine obsRefines_of_reaches (hhead π ρ) (reaches_of_steps 3 rfl) ?_
      refine obsRefines_of_continuation ?_
      intro vd hvd
      obtain ⟨datum, rfl, htag⟩ := dataKind_sound PF_produces 64 Γ d hdk hF hd htd hvd
      rw [← htag] at hmis
      have hev_none := eval_unOp_mismatch hun datum hmis
      have hsrc : Reaches (.ret (.funV (.VBuiltin unOp [] (.one .argV)) :: π) (.VCon (.Data datum))) .error :=
        ⟨1, by simp [steps, step, ExpectedArgs.head, ExpectedArgs.tail, hev_none]⟩
      have htgt : Reaches (.ret (.funV (.VLam .Error ρ) :: π) (.VCon (.Data datum))) .error :=
        ⟨2, rfl⟩
      exact obsRefines_of_reaches hsrc htgt (obsRefines_refl _)

/-! ## Freshness preservation -/

theorem unDataMismatchRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (unDataMismatchRewrite base Γ x) = true := by
  unfold unDataMismatchRewrite unDataMismatchStep
  split
  · split
    · split
      · split
        · simp only [freshIn, Bool.and_eq_true] at hx
          dsimp only [Option.getD]
          have herr : freshIn env .Error = true := by unfold freshIn; rfl
          unfold retainEvalTraceFree
          split
          · exact herr
          · rw [freshIn_let_single]
            simp only [Bool.and_eq_true]
            refine ⟨⟨hx.2, ?_⟩, ?_⟩
            · rw [lookup_none_of_not_G hG (not_genSafe (Nat.le_max_left _ _) rfl)]; rfl
            · exact freshIn_cons_of_big herr (by dsimp; omega)
        · exact hx
      · exact hx
    · exact hx
  · exact hx

omit sv in
theorem constrLitRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (constrLitRewrite Γ x) = true := by
  unfold constrLitRewrite
  have h1 : ∀ y, constrLitLeftStep Γ x = some y → freshIn env y = true := by
    intro y hy
    unfold constrLitLeftStep at hy
    split at hy
    · split at hy
      · cases hy
        simp only [freshIn, Bool.and_eq_true] at hx ⊢
        exact ⟨trivial, hx.1.2.2⟩
      · cases hy
    · cases hy
  have h2 : ∀ y, constrLitRightStep Γ x = some y → freshIn env y = true := by
    intro y hy
    unfold constrLitRightStep at hy
    split at hy
    · split at hy
      · cases hy
        simp only [freshIn, Bool.and_eq_true] at hx ⊢
        exact ⟨trivial, hx.2.2⟩
      · cases hy
    · cases hy
  cases hs1 : constrLitLeftStep Γ x with
  | some y => exact h1 y hs1
  | none =>
    cases hs2 : constrLitRightStep Γ x with
    | some y => exact h2 y hs2
    | none =>
      change freshIn env x = true
      exact hx

omit sv in
theorem constrEmptyRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (constrEmptyRewrite Γ x) = true := by
  unfold constrEmptyRewrite constrEmptyStep
  split
  · split
    · simp only [Option.getD_some, freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, hx.1.2.1.2⟩, hx.2.1.2⟩
    · exact hx
  · exact hx

omit sv in
theorem constrConstrRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (constrConstrRewrite Γ x) = true := by
  unfold constrConstrRewrite constrConstrStep
  split
  · split
    · simp only [Option.getD_some, freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨trivial, ⟨trivial, hx.1.2.2⟩⟩, ⟨trivial, hx.2.2⟩⟩
    · exact hx
  · exact hx

omit sv in
theorem listMapConsNilRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (listMapConsNilRewrite Γ x) = true := by
  unfold listMapConsNilRewrite
  have h1 : ∀ y, listMapConsNilLeftStep Γ x = some y → freshIn env y = true := by
    intro y hy
    unfold listMapConsNilLeftStep at hy
    split at hy
    · split at hy <;> cases hy; simp [freshIn]
    · split at hy <;> cases hy; simp [freshIn]
    · cases hy
  have h2 : ∀ y, listMapConsNilRightStep Γ x = some y → freshIn env y = true := by
    intro y hy
    unfold listMapConsNilRightStep at hy
    split at hy
    · split at hy <;> cases hy; simp [freshIn]
    · split at hy <;> cases hy; simp [freshIn]
    · cases hy
  cases hs1 : listMapConsNilLeftStep Γ x with
  | some y => exact h1 y hs1
  | none =>
    cases hs2 : listMapConsNilRightStep Γ x with
    | some y => exact h2 y hs2
    | none =>
      change freshIn env x = true
      exact hx

omit sv in
theorem listMapNilRewrite_fresh {Γ : List (VarId × Expr)} {x : Expr} {env : List VarId}
    (hx : freshIn env x = true) : freshIn env (listMapNilRewrite Γ x) = true := by
  unfold listMapNilRewrite
  have h1 : ∀ y, listMapNilLeftStep Γ x = some y → freshIn env y = true := by
    intro y hy
    unfold listMapNilLeftStep at hy
    split at hy
    · split at hy <;> cases hy
      simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨trivial, hx.2.2⟩
    · split at hy <;> cases hy
      simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨trivial, hx.2.2⟩
    · cases hy
  have h2 : ∀ y, listMapNilRightStep Γ x = some y → freshIn env y = true := by
    intro y hy
    unfold listMapNilRightStep at hy
    split at hy
    · split at hy <;> cases hy
      simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨trivial, hx.1.2.2⟩
    · split at hy <;> cases hy
      simp only [freshIn, Bool.and_eq_true] at hx ⊢
      exact ⟨trivial, hx.1.2.2⟩
    · cases hy
  cases hs1 : listMapNilLeftStep Γ x with
  | some y => exact h1 y hs1
  | none =>
    cases hs2 : listMapNilRightStep Γ x with
    | some y => exact h2 y hs2
    | none =>
      change freshIn env x = true
      exact hx

theorem dataStructuralRewrite_fresh {base : Nat} {Γ : List (VarId × Expr)} {x : Expr}
    {env : List VarId} (hG : ∀ y ∈ env, GenSafe base y) (hx : freshIn env x = true) :
    freshIn env (dataStructuralRewrite base Γ x) = true :=
  listMapNilRewrite_fresh
    (listMapConsNilRewrite_fresh
      (constrConstrRewrite_fresh
        (constrEmptyRewrite_fresh
          (constrLitRewrite_fresh
            (unDataMismatchRewrite_fresh hG hx)))))

omit sv in
theorem dataStructuralBindings_fresh (base : Nat) (body : Expr)
    (hb : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (dataStructuralWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (dataStructuralWalk base Γ b.2.1) = true) →
      ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env (.Let bindings body) = true →
        freshIn env (.Let (dataStructuralBindings base Γ bindings).1
          (dataStructuralWalk base (dataStructuralBindings base Γ bindings).2 body)) = true
  | [], _, _, Γ, env, hG, hf => by
    rw [dataStructuralBindings.eq_1]
    rw [freshIn_let_nil] at hf ⊢
    exact hb Γ env hG hf
  | (x, r, er) :: rest, hx, hr, Γ, env, hG, hf => by
    rw [dataStructuralBindings.eq_2]
    simp only []
    rw [freshIn_let_cons, freshIn_let_single] at hf ⊢
    simp only [Bool.and_eq_true] at hf ⊢
    obtain ⟨⟨hfr, hxe⟩, hfrest⟩ := hf
    exact ⟨⟨hr _ (.head _) Γ env hG hfr, hxe⟩,
      dataStructuralBindings_fresh base body hb rest (fun b hb' => hx b (.tail _ hb'))
        (fun b hb' => hr b (.tail _ hb'))
        ((x, dataStructuralWalk base Γ r) :: dropEnvFact x Γ) (x :: env)
        (allG_cons (.inl (hx _ (.head _))) hG) hfrest⟩

theorem dataStructuralWalk_fresh (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      maxUidExpr e < base → freshIn env e = true →
      freshIn env (dataStructuralWalk base Γ e) = true
  | .Let bindings body, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := dataStructuralBindings_fresh base body
      (fun Γ' env' hG' hf' => dataStructuralWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' env' hG' hf' => dataStructuralWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ env hG hf
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty, freshIn_let_nil] at hbinds
      exact hbinds
    · exact hbinds
  | .Lam x b, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_2]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataStructuralWalk_fresh base b (dropEnvFact x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .Fix x b, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_3]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨hf.1, dataStructuralWalk_fresh base b (dropEnvFact x Γ) (x :: env)
      (allG_cons (.inl (by omega)) hG) (by omega) hf.2⟩
  | .App f a, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_4]
    simp only [maxUidExpr] at hmax
    apply dataStructuralRewrite_fresh hG
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataStructuralWalk_fresh base f Γ env hG (by omega) hf.1,
      dataStructuralWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_5]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact dataStructuralWalk_fresh base b Γ env hG (by omega) hf
  | .Delay b, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_6]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    exact dataStructuralWalk_fresh base b Γ env hG (by omega) hf
  | .Constr tag fields, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_7]
    simp only [maxUidExpr] at hmax
    simp only [freshIn] at hf ⊢
    rw [freshInList_iff] at hf ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact dataStructuralWalk_fresh base c Γ env hG (by omega) (hf c hc)
  | .Case scrut alts, Γ, env, hG, hmax, hf => by
    rw [dataStructuralWalk.eq_8]
    simp only [maxUidExpr] at hmax
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    refine ⟨dataStructuralWalk_fresh base scrut Γ env hG (by omega) hf.1, ?_⟩
    have hf2 := hf.2
    rw [freshInList_iff] at hf2 ⊢
    intro y hy
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    have := maxUidExpr_le_maxUidExprList_of_mem hc
    exact dataStructuralWalk_fresh base c Γ env hG (by omega) (hf2 c hc)
  | .Var _, _, _, _, _, hf => by rw [dataStructuralWalk.eq_9]; exact hf
  | .Lit _, _, _, _, _, hf => by rw [dataStructuralWalk.eq_10]; exact hf
  | .Builtin _, _, _, _, _, hf => by rw [dataStructuralWalk.eq_11]; exact hf
  | .Error, _, _, _, _, hf => by rw [dataStructuralWalk.eq_12]; exact hf
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

/-! ## Walk `FactRel` and top-level `simplifyDataStructural_refines` -/

theorem unDataMismatchRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (unDataMismatchRewrite base Γ x) := by
  unfold unDataMismatchRewrite unDataMismatchStep
  split
  · split
    · rename_i hun
      split
      · rename_i dk hdk
        split
        · rename_i hmis
          simp only [Bool.not_eq_true'] at hmis
          exact unDataMismatch_factRel base hun hdk hmis
        · exact FactRel.refl _ _ _ _
      · exact FactRel.refl _ _ _ _
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem constrLitRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (constrLitRewrite Γ x) := by
  unfold constrLitRewrite
  have h1 : ∀ y, constrLitLeftStep Γ x = some y → FactRel G PF Γ x y := by
    intro y hy
    unfold constrLitLeftStep at hy
    split at hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact constrLit_left_factRel hcond.1.1 hcond.1.2 hcond.2
      · cases hy
    · cases hy
  have h2 : ∀ y, constrLitRightStep Γ x = some y → FactRel G PF Γ x y := by
    intro y hy
    unfold constrLitRightStep at hy
    split at hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact constrLit_right_factRel hcond.1.1 hcond.1.2 hcond.2
      · cases hy
    · cases hy
  cases hs1 : constrLitLeftStep Γ x with
  | some y => exact h1 y hs1
  | none =>
    cases hs2 : constrLitRightStep Γ x with
    | some y => exact h2 y hs2
    | none =>
      change FactRel G PF Γ x x
      exact FactRel.refl _ _ _ _

theorem constrEmptyRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (constrEmptyRewrite Γ x) := by
  unfold constrEmptyRewrite constrEmptyStep
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact constrEmpty_factRel hcond.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.2
        hcond.1.1.1.1.1.2 hcond.1.1.1.1.2 hcond.1.1.1.2 hcond.1.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem constrConstrRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (constrConstrRewrite Γ x) := by
  unfold constrConstrRewrite constrConstrStep
  split
  · split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact constrConstr_factRel hcond.1.1.1 hcond.1.1.2 hcond.1.2 hcond.2
    · exact FactRel.refl _ _ _ _
  · exact FactRel.refl _ _ _ _

theorem listMapConsNilRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (listMapConsNilRewrite Γ x) := by
  unfold listMapConsNilRewrite
  have h1 : ∀ y, listMapConsNilLeftStep Γ x = some y → FactRel G PF Γ x y := by
    intro y hy
    unfold listMapConsNilLeftStep at hy
    split at hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact listConsNil_left_factRel hcond.1.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.1.2
          hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.2 hcond.1.2
      · cases hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact mapConsNil_left_factRel hcond.1.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.1.2
          hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.2 hcond.1.2
      · cases hy
    · cases hy
  have h2 : ∀ y, listMapConsNilRightStep Γ x = some y → FactRel G PF Γ x y := by
    intro y hy
    unfold listMapConsNilRightStep at hy
    split at hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact listConsNil_right_factRel hcond.1.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.1.2
          hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.2 hcond.1.2
      · cases hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact mapConsNil_right_factRel hcond.1.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.1.2
          hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.2 hcond.1.2
      · cases hy
    · cases hy
  cases hs1 : listMapConsNilLeftStep Γ x with
  | some y => exact h1 y hs1
  | none =>
    cases hs2 : listMapConsNilRightStep Γ x with
    | some y => exact h2 y hs2
    | none =>
      change FactRel G PF Γ x x
      exact FactRel.refl _ _ _ _

theorem listMapNilRewrite_factRel {G : VarId → Prop} (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel G PF Γ x (listMapNilRewrite Γ x) := by
  unfold listMapNilRewrite
  have h1 : ∀ y, listMapNilLeftStep Γ x = some y → FactRel G PF Γ x y := by
    intro y hy
    unfold listMapNilLeftStep at hy
    split at hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact listNil_left_factRel hcond.1.1.1 hcond.1.1.2 hcond.2
      · cases hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact mapNil_left_factRel hcond.1.1.1 hcond.1.1.2 hcond.2
      · cases hy
    · cases hy
  have h2 : ∀ y, listMapNilRightStep Γ x = some y → FactRel G PF Γ x y := by
    intro y hy
    unfold listMapNilRightStep at hy
    split at hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact listNil_right_factRel hcond.1.1.1 hcond.1.1.2 hcond.2
      · cases hy
    · split at hy
      · rename_i hcond
        cases hy
        simp only [Bool.and_eq_true] at hcond
        exact mapNil_right_factRel hcond.1.1.1 hcond.1.1.2 hcond.2
      · cases hy
    · cases hy
  cases hs1 : listMapNilLeftStep Γ x with
  | some y => exact h1 y hs1
  | none =>
    cases hs2 : listMapNilRightStep Γ x with
    | some y => exact h2 y hs2
    | none =>
      change FactRel G PF Γ x x
      exact FactRel.refl _ _ _ _

theorem dataStructuralRewrite_factRel (base : Nat) (Γ : List (VarId × Expr)) (x : Expr) :
    FactRel (GenSafe base) PF Γ x (dataStructuralRewrite base Γ x) := by
  unfold dataStructuralRewrite
  refine (unDataMismatchRewrite_factRel base Γ x).trans
    (constrLitRewrite_factRel Γ _) (fun _ hG hx => unDataMismatchRewrite_fresh hG hx)
    |>.trans (constrEmptyRewrite_factRel Γ _)
      (fun _ hG hx => constrLitRewrite_fresh (unDataMismatchRewrite_fresh hG hx))
    |>.trans (constrConstrRewrite_factRel Γ _)
      (fun _ hG hx => constrEmptyRewrite_fresh (constrLitRewrite_fresh (unDataMismatchRewrite_fresh hG hx)))
    |>.trans (listMapConsNilRewrite_factRel Γ _)
      (fun _ hG hx => constrConstrRewrite_fresh (constrEmptyRewrite_fresh
        (constrLitRewrite_fresh (unDataMismatchRewrite_fresh hG hx))))
    |>.trans (listMapNilRewrite_factRel Γ _)
      (fun _ hG hx => listMapConsNilRewrite_fresh (constrConstrRewrite_fresh
        (constrEmptyRewrite_fresh (constrLitRewrite_fresh (unDataMismatchRewrite_fresh hG hx)))))

private theorem factRel_lam_drop {base : Nat} {Γ : List (VarId × Expr)} {x : VarId} {b b' : Expr}
    (hx : GenSafe base x) (h : FactRel (GenSafe base) PF (dropEnvFact x Γ) b b') :
    FactRel (GenSafe base) PF Γ (.Lam x b) (.Lam x b') := by
  intro env t hG hd hfresh hk hs hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hk_eq := dropEnvFact_bound hk hfresh.1
  rw [hk_eq] at h
  exact h.lam hx env t hG hd (by simp [freshIn, hfresh.1, hfresh.2]) hk hs hlow

private theorem factRel_fix_lam_drop {base : Nat} {Γ : List (VarId × Expr)} {f x : VarId} {b b' : Expr}
    (hf : GenSafe base f) (hx : GenSafe base x)
    (h : FactRel (GenSafe base) PF (dropEnvFact x (dropEnvFact f Γ)) b b') :
    FactRel (GenSafe base) PF Γ (.Fix f (.Lam x b)) (.Fix f (.Lam x b')) := by
  intro env t hG hd hfresh hk hs hlow
  simp only [freshIn, Bool.and_eq_true] at hfresh
  have hf_none := hfresh.1
  have hx_none := isNone_of_cons_isNone hfresh.2.1
  have hk_eq : dropEnvFact x (dropEnvFact f Γ) = Γ := by
    rw [dropEnvFact_bound hk hf_none, dropEnvFact_bound hk hx_none]
  rw [hk_eq] at h
  exact h.fix_lam hf hx (fun y hy => .inr (by rw [hy]; simp))
    env t hG hd (by simp [freshIn, hfresh.1, hfresh.2.1, hfresh.2.2]) hk hs hlow

private theorem factRel_let_single_drop {base : Nat} {Γ : List (VarId × Expr)} {x : VarId}
    {r r' B B' : Expr} {er : Bool}
    (hx : GenSafe base x) (hr : FactRel (GenSafe base) PF Γ r r')
    (hB : FactRel (GenSafe base) PF ((x, r') :: dropEnvFact x Γ) B B')
    (hfr : ∀ env (ρ : CekEnv) (v : CekValue), (∀ y ∈ env, GenSafe base y) →
      EnvDistinct env → freshIn env r = true → Produces env ρ r' v → PF env ρ r' v) :
    FactRel (GenSafe base) PF Γ (.Let [(x, r, er)] B) (.Let [(x, r', er)] B') := by
  intro env t hG hd hfresh hk hs hlow
  have hfx : (envLookupT env x).isNone = true := by
    rw [freshIn_let_single] at hfresh
    exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hfresh).1).2
  have hk_eq := dropEnvFact_bound hk hfx
  rw [hk_eq] at hB
  exact FactRel.let_single r' hx (.inr rfl) hr hB hfr env t hG hd hfresh hk hs hlow

theorem dataStructuralBindings_factRel (base : Nat) (body : Expr)
    (hb : ∀ Γ : List (VarId × Expr),
      FactRel (GenSafe base) PF Γ body (dataStructuralWalk base Γ body))
    (hbf : ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
      freshIn env body = true → freshIn env (dataStructuralWalk base Γ body) = true) :
    ∀ (bindings : List (VarId × Expr × Bool)),
      (∀ b ∈ bindings, b.1.uid < base) →
      (∀ b ∈ bindings, ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ b.2.1 (dataStructuralWalk base Γ b.2.1)) →
      (∀ b ∈ bindings, ∀ (Γ : List (VarId × Expr)) (env : List VarId), (∀ y ∈ env, GenSafe base y) →
        freshIn env b.2.1 = true → freshIn env (dataStructuralWalk base Γ b.2.1) = true) →
      ∀ Γ : List (VarId × Expr),
        FactRel (GenSafe base) PF Γ (.Let bindings body)
          (.Let (dataStructuralBindings base Γ bindings).1
            (dataStructuralWalk base (dataStructuralBindings base Γ bindings).2 body))
  | [], _, _, _, Γ => by
    rw [dataStructuralBindings.eq_1]
    exact ((hb Γ).congr_left (fun env => lowerTotalExpr_let_nil env body)
      (fun avoid => freshIn_let_nil avoid body)).congr_right
      (fun env => lowerTotalExpr_let_nil env _)
  | (x, r, er) :: rest, hx, hr, hrf, Γ => by
    rw [dataStructuralBindings.eq_2]
    simp only []
    have ih := dataStructuralBindings_factRel base body hb hbf rest (fun b hb' => hx b (.tail _ hb'))
      (fun b hb' => hr b (.tail _ hb')) (fun b hb' => hrf b (.tail _ hb'))
      ((x, dataStructuralWalk base Γ r) :: dropEnvFact x Γ)
    exact (factRel_let_single_drop (.inl (hx _ (.head _))) (hr _ (.head _) Γ) ih
      (fun env ρ v hG _ hfr hp => ⟨hp, hrf _ (.head _) Γ env hG hfr⟩)).congr_left
      (fun env => lowerTotalExpr_let_cons env _ _ _) (fun avoid => freshIn_let_cons avoid _ _ _)
      |>.congr_right (fun env => lowerTotalExpr_let_cons env _ _ _)

theorem dataStructuralWalk_factRel (base : Nat) :
    ∀ (e : Expr) (Γ : List (VarId × Expr)), maxUidExpr e < base →
      FactRel (GenSafe base) PF Γ e (dataStructuralWalk base Γ e)
  | .Let bindings body, Γ, hmax => by
    rw [dataStructuralWalk.eq_1]
    simp only [maxUidExpr] at hmax
    have hbinds := dataStructuralBindings_factRel base body
      (fun Γ' => dataStructuralWalk_factRel base body Γ' (by omega))
      (fun Γ' env' hG' hf' => dataStructuralWalk_fresh base body Γ' env' hG' (by omega) hf')
      bindings (fun b hb => by have := (maxUidExprBinds_mem hb).1; omega)
      (fun b hb Γ' => dataStructuralWalk_factRel base b.2.1 Γ'
        (by have := (maxUidExprBinds_mem hb).2; omega))
      (fun b hb Γ' env' hG' hf' => dataStructuralWalk_fresh base b.2.1 Γ' env' hG'
        (by have := (maxUidExprBinds_mem hb).2; omega) hf') Γ
    split
    · rename_i hempty
      simp only [List.isEmpty_iff] at hempty
      rw [hempty] at hbinds
      exact hbinds.congr_right (fun env => (lowerTotalExpr_let_nil env _).symm)
    · exact hbinds
  | .Lam x b, Γ, hmax => by
    rw [dataStructuralWalk.eq_2]
    simp only [maxUidExpr] at hmax
    exact factRel_lam_drop (.inl (by omega))
      (dataStructuralWalk_factRel base b (dropEnvFact x Γ) (by omega))
  | .Fix f b, Γ, hmax => by
    rw [dataStructuralWalk.eq_3]
    simp only [maxUidExpr] at hmax
    cases b with
    | Lam x inner =>
      rw [dataStructuralWalk.eq_2]
      simp only [maxUidExpr] at hmax
      exact factRel_fix_lam_drop (.inl (by omega)) (.inl (by omega))
        (dataStructuralWalk_factRel base inner (dropEnvFact x (dropEnvFact f Γ)) (by omega))
    | _ =>
      intro env t _ _ _ _ _ hlow
      rw [MIR.lowerTotalExpr_fix_nonlam_none env f _ (by intros; simp)] at hlow
      cases hlow
  | .App f a, Γ, hmax => by
    rw [dataStructuralWalk.eq_4]
    simp only [maxUidExpr] at hmax
    refine ((dataStructuralWalk_factRel base f Γ (by omega)).app
      (dataStructuralWalk_factRel base a Γ (by omega))).trans (dataStructuralRewrite_factRel _ _ _) ?_
    intro env hG hf
    simp only [freshIn, Bool.and_eq_true] at hf ⊢
    exact ⟨dataStructuralWalk_fresh base f Γ env hG (by omega) hf.1,
      dataStructuralWalk_fresh base a Γ env hG (by omega) hf.2⟩
  | .Force b, Γ, hmax => by
    rw [dataStructuralWalk.eq_5]
    simp only [maxUidExpr] at hmax
    exact (dataStructuralWalk_factRel base b Γ (by omega)).force
  | .Delay b, Γ, hmax => by
    rw [dataStructuralWalk.eq_6]
    simp only [maxUidExpr] at hmax
    exact (dataStructuralWalk_factRel base b Γ (by omega)).delay
  | .Constr tag fields, Γ, hmax => by
    rw [dataStructuralWalk.eq_7]
    simp only [maxUidExpr] at hmax
    exact FactRel.constr (listRel_attach_map fields _ fun c hc =>
      dataStructuralWalk_factRel base c Γ (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega))
  | .Case scrut alts, Γ, hmax => by
    rw [dataStructuralWalk.eq_8]
    simp only [maxUidExpr] at hmax
    have ihalts : ∀ c ∈ alts, FactRel (GenSafe base) PF Γ c (dataStructuralWalk base Γ c) :=
      fun c hc => dataStructuralWalk_factRel base c Γ
        (by have := maxUidExpr_le_maxUidExprList_of_mem hc; omega)
    exact FactRel.case (dataStructuralWalk_factRel base scrut Γ (by omega))
      (listRel_attach_map alts _ ihalts)
  | .Var _, _, _ => by rw [dataStructuralWalk.eq_9]; exact FactRel.refl _ _ _ _
  | .Lit _, _, _ => by rw [dataStructuralWalk.eq_10]; exact FactRel.refl _ _ _ _
  | .Builtin _, _, _ => by rw [dataStructuralWalk.eq_11]; exact FactRel.refl _ _ _ _
  | .Error, _, _ => by rw [dataStructuralWalk.eq_12]; exact FactRel.refl _ _ _ _
termination_by e => exprSize e
decreasing_by
  all_goals first
    | (subst_vars; simp only [exprSize]; omega)
    | (simp only [exprSize]; have := exprSize_pos body; omega)
    | (have := exprSize_lt_of_mem (by assumption); simp only [exprSize]; omega)
    | (have := exprSizeBinds_mem_lt (by assumption); simp only [exprSize]; have := exprSize_pos body; omega)

end

end Moist.Verified.ShapeFacts.DataStructuralAlgebra

namespace Moist.Verified.DataStructuralAlgebra

open Moist.MIR Moist.MIR.Advanced
open Moist.Verified.MIR
open Moist.Verified.ShapeFacts
open Moist.Verified.ShapeFacts.DataStructuralAlgebra

/-- Pass W2-M23 (`simplifyDataStructural`) refines its input under every semantics variant (`C` and `E`). -/
theorem simplifyDataStructural_refines [sv : Moist.CEK.SemVariant] (e : Expr) :
    MIRCtxRefines e (simplifyDataStructural e) := by
  unfold simplifyDataStructural
  simp only
  split
  · rename_i hws
    refine mirCtxRefines_trans (Hygiene.uniqueOptimizationBinders_refines e)
      (mirCtxRefines_trans ?_ (Hygiene.uniqueOptimizationBinders_refines _))
    exact mirCtxRefines_of_factRel hws
      (fun y hy => .inl (by have := freeVars_uid_lt hy; omega))
      (fun y hy => .inr (by rw [hy]; simp))
      (dataStructuralWalk_factRel (maxUidExpr (uniqueOptimizationBinders e) + 1) _ [] (by omega))
  · exact Hygiene.uniqueOptimizationBinders_refines e

end Moist.Verified.DataStructuralAlgebra
