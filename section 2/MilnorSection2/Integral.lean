import MilnorSection2.Setting
import «section 3».BoundedCompletedInputs
import «section 3».GammaGroundVFSemiringColimit
import «section 3».GammaGroundGradedMeasuredIntegral
import «section 3».GammaGroundCitedMeasuredIntegral
import «section 3».GammaMeasuredCofullRestriction
import «section 3».GammaVFIdentityJacobian
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundCitedUnmeasuredIntegral
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVGradingConsequences
import FubiniTheorems.Fubini.Completed18GroundLiftInput
import HilbertMathlib.Foundation.Grothendieck.CompletionTensor
import Section8.GammaRadiusBase

/-!
# Section 2 · Special congruences, lifting maps `𝕃`, `μ𝕃`, and Theorem 2.4 (the integrals)

Formalization of the two paragraphs following Proposition 2.3 and Theorem 2.4 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin) in the standing setting
`PaperGround M`.

## Conventions and encodings

* **Setting and parameter base**: every statement is formulated for `P : PaperGround M`, with
  Grothendieck semirings and rings taken over `P.B_Γ = P.context.base` (as in `Tensor.lean`).
  The valuation topology (`P.valued`) and characteristic zero (`P.charZero`) on `VF M` are supplied
  by `PaperGround M` itself; no extra hypotheses are added.
* **Multiplicative value group and volume forms**: the paper writes `Γ` additively (`0`, `γ + δ`,
  `v(x) > 0` for `x ∈ M`), whereas the Lean libraries write `Values.Gamma` multiplicatively (`1`,
  `γ * δ`) and Mathlib's `Valuation` `P.v` in Krull order (`P.v x < 1` for `x ∈ M`, `P.v (x - 1) < 1`
  for `x ∈ 1 + M`, and `Values.vrv t > 1` with `t ≠ rv(0)` for `t ∈ RV°°`). Likewise, constant
  additive volume form `0` ([Forey–Yin, Notation 3.19]) is the multiplicative constant form `1`
  (`gammaGroundOneForm _`).
* **`[RV°°_∞]` and `P − 1`**: as in [Forey–Yin, Notation 3.20], `RV°°_∞ = RV°° ⊔ {∞}` splits into
  its degree-1 nonzero part `RV°°` and the degree-0 point `{∞}` (`1`), so
  `[RV°°_∞] = [RV°°] + 1` in `K₊RV[≤1] ⊆ K₊RV[*]`. The paper's notation `P − 1 ∈ K₊RV[≤1]` means
  `P − 1 ∈ K RV[≤1] ⊆ K RV[*]` (since `P = [1] − [RV°°] ∈ K RV[1]` carries a minus sign), formalized
  here as `rvPrincipalP P - 1 : GammaGroundRVGrothendieckRing P.hc P.B_Γ` supported in degrees `≤ 1`.
* **Auxiliary namespace**: all helper constructions and technical lemmas are placed in
  `MotivicMilnor.Section2.Integral`; only the paper's objects and statements live in
  `MotivicMilnor.Section2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory CategoryTheory.Limits
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section8 SpecialTransformations.Section9
open DiamondIntegral.Section3
open Algebra.GrothendieckAddGroup

namespace MotivicMilnor.Section2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Auxiliary lemmas and constructions (scoped to `MotivicMilnor.Section2.Integral`) -/

namespace Integral

/-- The valuation criterion for `iRv x.1 = iRVOne`: `rv(x) = 1` iff `P.v (x - 1) < 1` (`x ∈ 1 + M`). -/
theorem iRv_eq_iRVOne_iff (P : PaperGround M) (x : DiamondIntegral.Section2.VF M) :
    iRv x.val = iRVOne ↔ P.v (x - 1) < 1 := by
  have h1ne : (1 : DiamondIntegral.Section2.VF M).val ≠ Transfer.iVFZero :=
    Ne.symm (RVCalc.vf_zero_ne_one hM)
  have hlink := allSorted_realize hM (ss := ![SortTag.vf, SortTag.vf])
    (φ := (∼(pEq &1 tVFZero) ⟹ (pEq (tRv &0) (tRv &1) ⇔
      ∼(pLe (tRv (tVFAdd &0 (tVFNeg &1))) (tRv &1)))))
    RVCalc.mem_ACVF_rvEqLink ![x.val, (1 : DiamondIntegral.Section2.VF M).val]
    (by intro i; fin_cases i <;> simp [x.property, (1 : DiamondIntegral.Section2.VF M).property])
  have hiff : iRv x.val = iRv (1 : DiamondIntegral.Section2.VF M).val ↔
      ¬ iLe (iRv (iVFAdd x.val (iVFNeg (1 : DiamondIntegral.Section2.VF M).val)))
        (iRv (1 : DiamondIntegral.Section2.VF M).val) := by
    have h3 : (1 : DiamondIntegral.Section2.VF M).val ≠ Transfer.iVFZero →
        (iRv x.val = iRv (1 : DiamondIntegral.Section2.VF M).val ↔
          ¬ (pLe (tRv (tVFAdd &0 (tVFNeg &1))) (tRv &1)).Realize default
            ![x.val, (1 : DiamondIntegral.Section2.VF M).val]) := by
      simpa [pEq, BoundedFormula.realize_bdEqual, BoundedFormula.realize_not,
        BoundedFormula.realize_iff, realize_tVFZero, realize_tRv, RVCalc.realize_var_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hlink
    have h4 := h3 h1ne
    rw [realize_pLe] at h4
    simpa [realize_tRv, realize_tVFAdd, realize_tVFNeg, RVCalc.realize_var_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h4
  have hrv1 : iRv (1 : DiamondIntegral.Section2.VF M).val = iRVOne :=
    RVCalc.rv_one hM
  have hsub : iVFAdd x.val (iVFNeg (1 : DiamondIntegral.Section2.VF M).val) = (x - 1).val := by
    change iVFAdd x.val (iVFNeg (1 : DiamondIntegral.Section2.VF M).val) =
      (x + (-1 : DiamondIntegral.Section2.VF M)).val
    rfl
  rw [← hrv1, hiff, hsub]
  have hle : iLe (iRv (x - 1).val) (iRv (1 : DiamondIntegral.Section2.VF M).val) ↔
      P.v 1 ≤ P.v (x - 1) :=
    P.hv 1 (x - 1)
  rw [hle, map_one, not_le]

/-- Equivalence between `x ∈ 1 + M` (`P.v (x - 1) < 1`) and `∃ m, P.v m < 1 ∧ x = 1 + m`. -/
theorem v_sub_one_lt_one_iff_exists (P : PaperGround M) (x : DiamondIntegral.Section2.VF M) :
    P.v (x - 1) < 1 ↔ ∃ m : DiamondIntegral.Section2.VF M, P.v m < 1 ∧ x = 1 + m := by
  constructor
  · intro h
    exact ⟨x - 1, h, by ring⟩
  · rintro ⟨m, hm, rfl⟩
    simpa only [add_sub_cancel_left] using hm

/-- The valuation criterion for `codeLt iRVOne (iRv x.val)`: `x ∈ M` (`P.v x < 1`). -/
theorem codeLt_iRVOne_iRv_iff (P : PaperGround M) (x : DiamondIntegral.Section2.VF M) :
    GammaParameters.EndpointLogic.codeLt iRVOne (iRv x.val) ↔ P.v x < 1 := by
  have hrv1 : iRv (1 : DiamondIntegral.Section2.VF M).val = iRVOne := RVCalc.rv_one hM
  have hnorm : CanonicalStructure.normalize (M := M) = sM :=
    normalize_eq_of_isCanonical P.hc
  change (@iLe M (CanonicalStructure.normalize (M := M)) iRVOne (iRv x.val) ∧
      ¬ @iLe M (CanonicalStructure.normalize (M := M)) (iRv x.val) iRVOne) ↔ P.v x < 1
  rw [hnorm, ← hrv1]
  have h1 : iLe (iRv (1 : DiamondIntegral.Section2.VF M).val) (iRv x.val) ↔ P.v x ≤ P.v 1 :=
    P.hv x 1
  have h2 : iLe (iRv x.val) (iRv (1 : DiamondIntegral.Section2.VF M).val) ↔ P.v 1 ≤ P.v x :=
    P.hv 1 x
  rw [h1, h2, map_one, lt_iff_le_not_ge]

/-- Carrier characterization of `rvOneDomain`: the singleton `{1}` in `RV^1`. -/
theorem mem_rvOneDomain_iff (P : PaperGround M) (t : Fin 1 → CanonicalRV.RVSort M) :
    t ∈ (rvOneDomain (M := M) P.B_Γ.real).carrier ↔ (t 0).val = iRVOne := by
  constructor
  · rintro ⟨u, hu⟩
    have h0 := congrArg (fun f : Fin 1 → CanonicalRV.RVSort M => (f 0).val) hu
    exact h0.symm
  · intro ht
    refine ⟨⟨Fin.elim0, Set.mem_univ _⟩, ?_⟩
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    apply Subtype.ext
    exact ht.symm

/-- Carrier characterization of `rvPositiveDomain`: `RV°° = {t ∈ RV | t ≠ 0 ∧ 1 < vrv(t)}`. -/
theorem mem_rvPositiveDomain_iff (P : PaperGround M) (t : Fin 1 → CanonicalRV.RVSort M) :
    t ∈ (rvPositiveDomain (M := M) P.hc P.B_Γ.real).carrier ↔
      (t 0).val ≠ iRVZero ∧ (1 : Values.Gamma (M := M)).val < Values.vrv (t 0) := by
  have hnorm : CanonicalStructure.normalize (M := M) = sM :=
    normalize_eq_of_isCanonical P.hc
  have hone : (1 : CanonicalRV.RVSort M).val = iRVOne := RVOperations.one_val
  change ((t 0).val ≠ iRVZero ∧
      @iLe M (CanonicalStructure.normalize (M := M)) iRVOne (t 0).val ∧
      ¬ @iLe M (CanonicalStructure.normalize (M := M)) (t 0).val iRVOne) ↔ _
  rw [hnorm, ← hone, ← Values.vrv_le_iff, ← Values.vrv_le_iff, RVOperations.vrv_one,
    ← Values.gamma_val_one, ← lt_iff_le_not_ge]

omit hM in
/-- Decoding a code in `rawVFSpace 1` recovers its 0-th coordinate. -/
theorem rawVFSpace1_decode_zero (z : Fin 1 → M) (hz : z ∈ (rawVFSpace (M := M) 1).domain) :
    (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → DiamondIntegral.Section2.VF M) 0).val = z 0 :=
  congrFun (Space.ofEmbedding_decode vfValues vfValues_injective
    (rawVFSpace (M := M) 1).domain_definable ⟨z, hz⟩) (0 : Fin 1)

/-- Real definable subset `{x : VF^1 | P.v (x 0 - 1) < 1}` (`1 + M ⊆ VF`). -/
def onePlusMaximalIdealVFSet (P : PaperGround M) :
    DefSet (rawVFSpace (M := M) 1) P.B_Γ.real where
  carrier := {x | P.v (x 0 - 1) < 1}
  definable := by
    have hrv : P.B_Γ.real.DefinableFun LRV (fun z : Fin 1 → M => iRv (z 0)) :=
      (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
        (show P.B_Γ.real.DefinableMap LRV (fun z : Fin 1 → M => ![z 0]) from
          fun j => by fin_cases j; exact Set.DefinableFun.proj LRV)
    have hone : P.B_Γ.real.DefinableFun LRV (fun _ : Fin 1 → M => iRVOne) := by
      simpa using rvConstantCode_definable (M := M) P.B_Γ.real (ι := Fin 1) true
    have heq := hrv.ofPred_eq hone
    have hd : P.B_Γ.real.Definable LRV
        ((rawVFSpace (M := M) 1).domain ∩ {z : Fin 1 → M | iRv (z 0) = iRVOne}) :=
      ((rawVFSpace (M := M) 1).definable_domain P.B_Γ.real).inter heq
    have hset :
        {z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
          P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ :
            Fin 1 → DiamondIntegral.Section2.VF M) 0 - 1) < 1} =
        ((rawVFSpace (M := M) 1).domain ∩ {z : Fin 1 → M | iRv (z 0) = iRVOne}) := by
      ext z
      constructor
      · rintro ⟨hz, hmem⟩
        refine ⟨hz, ?_⟩
        change iRv (z 0) = iRVOne
        rw [← rawVFSpace1_decode_zero z hz]
        exact (iRv_eq_iRVOne_iff P _).mpr hmem
      · rintro ⟨hz, heqz⟩
        refine ⟨hz, ?_⟩
        rw [← iRv_eq_iRVOne_iff P, rawVFSpace1_decode_zero z hz]
        exact heqz
    change P.B_Γ.real.Definable LRV
      {z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
        P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ :
          Fin 1 → DiamondIntegral.Section2.VF M) 0 - 1) < 1}
    rw [hset]
    exact hd

/-- Real definable subset `{x : VF^1 | P.v (x 0) < 1}` (`M ⊆ VF`). -/
def maximalIdealVFSet (P : PaperGround M) :
    DefSet (rawVFSpace (M := M) 1) P.B_Γ.real where
  carrier := {x | P.v (x 0) < 1}
  definable := by
    have hl := GammaParameters.EndpointLogic.codeLt_definable (M := M) P.B_Γ.real
    rw [normalize_eq_of_isCanonical P.hc] at hl
    have hF : P.B_Γ.real.DefinableMap LRV (fun z : Fin 1 → M => (![iRVOne, iRv (z 0)] : Fin 2 → M)) := by
      intro i
      fin_cases i
      · change P.B_Γ.real.DefinableFun LRV (fun _ : Fin 1 → M => iRVOne)
        simpa using rvConstantCode_definable (M := M) P.B_Γ.real (ι := Fin 1) true
      · change P.B_Γ.real.DefinableFun LRV (fun z : Fin 1 → M => iRv (z 0))
        exact (Set.DefinableFun.of_empty
          (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
          (show P.B_Γ.real.DefinableMap LRV (fun z : Fin 1 → M => ![z 0]) from
            fun j => by fin_cases j; exact Set.DefinableFun.proj LRV)
    have hlt : P.B_Γ.real.Definable LRV
        {z : Fin 1 → M | GammaParameters.EndpointLogic.codeLt iRVOne (iRv (z 0))} := by
      simpa using hl.preimage_map hF
    have hd : P.B_Γ.real.Definable LRV
        ((rawVFSpace (M := M) 1).domain ∩
          {z : Fin 1 → M | GammaParameters.EndpointLogic.codeLt iRVOne (iRv (z 0))}) :=
      ((rawVFSpace (M := M) 1).definable_domain P.B_Γ.real).inter hlt
    have hset :
        {z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
          P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ :
            Fin 1 → DiamondIntegral.Section2.VF M) 0) < 1} =
        ((rawVFSpace (M := M) 1).domain ∩
          {z : Fin 1 → M | GammaParameters.EndpointLogic.codeLt iRVOne (iRv (z 0))}) := by
      ext z
      constructor
      · rintro ⟨hz, hmem⟩
        refine ⟨hz, ?_⟩
        change GammaParameters.EndpointLogic.codeLt iRVOne (iRv (z 0))
        rw [← rawVFSpace1_decode_zero z hz]
        exact (codeLt_iRVOne_iRv_iff P _).mpr hmem
      · rintro ⟨hz, hltz⟩
        refine ⟨hz, ?_⟩
        rw [← codeLt_iRVOne_iRv_iff P, rawVFSpace1_decode_zero z hz]
        exact hltz
    change P.B_Γ.real.Definable LRV
      {z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
        P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ :
          Fin 1 → DiamondIntegral.Section2.VF M) 0) < 1}
    rw [hset]
    exact hd

/-- Real definable subset `{x : VF^1 | P.v (x 0) < 1 ∧ x 0 ≠ 0}` (`M ∖ 0 ⊆ VF`). -/
def puncturedMaximalIdealVFSet (P : PaperGround M) :
    DefSet (rawVFSpace (M := M) 1) P.B_Γ.real where
  carrier := {x | P.v (x 0) < 1 ∧ x 0 ≠ 0}
  definable := by
    have hrv : P.B_Γ.real.DefinableFun LRV (fun z : Fin 1 → M => iRv (z 0)) :=
      (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
        (show P.B_Γ.real.DefinableMap LRV (fun z : Fin 1 → M => ![z 0]) from
          fun j => by fin_cases j; exact Set.DefinableFun.proj LRV)
    have hzero : P.B_Γ.real.DefinableFun LRV (fun _ : Fin 1 → M => iRVZero) := by
      simpa using rvConstantCode_definable (M := M) P.B_Γ.real (ι := Fin 1) false
    have hnz : P.B_Γ.real.Definable LRV {z : Fin 1 → M | iRv (z 0) ≠ iRVZero} := by
      simpa only [Set.compl_ofPred] using (hrv.ofPred_eq hzero).compl
    have hMdef : P.B_Γ.real.Definable LRV
        {z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
          P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → DiamondIntegral.Section2.VF M) 0) < 1} :=
      (maximalIdealVFSet P).definable
    have hd := hMdef.inter hnz
    have hset :
        {z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
          P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → DiamondIntegral.Section2.VF M) 0) < 1 ∧
          ((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → DiamondIntegral.Section2.VF M) 0 ≠ 0} =
        ({z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
          P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → DiamondIntegral.Section2.VF M) 0) < 1} ∩
          {z : Fin 1 → M | iRv (z 0) ≠ iRVZero}) := by
      ext z
      constructor
      · rintro ⟨hz, hm, hne⟩
        refine ⟨⟨hz, hm⟩, ?_⟩
        change iRv (z 0) ≠ iRVZero
        rw [← rawVFSpace1_decode_zero z hz]
        intro h0
        exact hne ((DiamondIntegral.Section2.rv_eq_zero_iff _).mp (Subtype.ext h0))
      · rintro ⟨⟨hz, hm⟩, hne⟩
        refine ⟨hz, hm, ?_⟩
        intro h0
        apply hne
        rw [← rawVFSpace1_decode_zero z hz, h0]
        exact RVCalc.rv_zero_eq hM
    change P.B_Γ.real.Definable LRV
      {z : Fin 1 → M | ∃ hz : z ∈ (rawVFSpace (M := M) 1).domain,
        P.v (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → DiamondIntegral.Section2.VF M) 0) < 1 ∧
        ((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → DiamondIntegral.Section2.VF M) 0 ≠ 0}
    rw [hset]
    exact hd

/-- `GammaGroundDefSet` of `1 + M` inside `rawMixedSpace 1 0`. -/
def onePlusMaximalIdealDefSet (P : PaperGround M) :
    GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := M) 1 0) :=
  (GammaGroundDefSet.ofReal (onePlusMaximalIdealVFSet P)).prod
    (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := M) 0))

/-- `GammaGroundDefSet` of `M` inside `rawMixedSpace 1 0`. -/
def maximalIdealDefSet (P : PaperGround M) :
    GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := M) 1 0) :=
  (GammaGroundDefSet.ofReal (maximalIdealVFSet P)).prod
    (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := M) 0))

/-- `GammaGroundDefSet` of `M ∖ 0` inside `rawMixedSpace 1 0`. -/
def puncturedMaximalIdealDefSet (P : PaperGround M) :
    GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := M) 1 0) :=
  (GammaGroundDefSet.ofReal (puncturedMaximalIdealVFSet P)).prod
    (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := M) 0))

@[simp] theorem mem_onePlusMaximalIdealDefSet_iff (P : PaperGround M)
    (q : DiamondIntegral.Section2.Mixed M 1 0) :
    q ∈ (onePlusMaximalIdealDefSet P).carrier ↔ P.v (q.1 0 - 1) < 1 :=
  ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

@[simp] theorem mem_maximalIdealDefSet_iff (P : PaperGround M)
    (q : DiamondIntegral.Section2.Mixed M 1 0) :
    q ∈ (maximalIdealDefSet P).carrier ↔ P.v (q.1 0) < 1 :=
  ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

@[simp] theorem mem_puncturedMaximalIdealDefSet_iff (P : PaperGround M)
    (q : DiamondIntegral.Section2.Mixed M 1 0) :
    q ∈ (puncturedMaximalIdealDefSet P).carrier ↔ P.v (q.1 0) < 1 ∧ q.1 0 ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

/-- Global definable projection `rawMixedSpace 1 1 → rawMixedSpace 1 0` forgetting the `RV` coordinate. -/
def mixedForgetRV1 (S : Set M) :
    Map (DefSet.univ (rawMixedSpace (M := M) 1 1) S)
      (DefSet.univ (rawMixedSpace (M := M) 1 0) S) := by
  let constRV0 : Map (DefSet.univ (rawMixedSpace (M := M) 1 1) S)
      (DefSet.univ (rawRVSpace (M := M) 0) S) :=
    Map.ofCodes (DefSet.univ (rawMixedSpace (M := M) 1 1) S)
      (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      (fun i => i.elim0)
      (fun _ => ⟨Fin.elim0, funext (fun i => i.elim0)⟩)
      (fun _ => funext (fun i => i.elim0))
  exact ((universalProductFst (rawVFSpace (M := M) 1) (rawRVSpace (M := M) 1) S).pair constRV0).toUniv

omit hM in
@[simp] theorem mixedForgetRV1_apply (S : Set M)
    (q : DefSet.univ (rawMixedSpace (M := M) 1 1) S) :
    (mixedForgetRV1 S q).val = (q.val.1, Fin.elim0) := rfl

/-- Global definable translation `x ↦ x - 1` on `rawVFSpace 1`. -/
def vfSubOneMap (S : Set M) :
    Map (DefSet.univ (rawVFSpace (M := M) 1) S)
      (DefSet.univ (rawVFSpace (M := M) 1) S) := by
  let F : (Fin 1 → M) → (Fin 1 → M) := fun z _ => iVFAdd (z 0) (iVFNeg Transfer.iVFOne)
  have hF : S.DefinableMap LRV F := by
    intro _
    have hadd := Set.DefinableFun.of_empty (M := M) (A := S)
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfAdd)
    have hneg := Set.DefinableFun.of_empty (M := M) (A := S)
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfNeg)
    have h1 : S.DefinableFun LRV (fun _ : Fin 1 → M => Transfer.iVFOne (M := M)) :=
      (Set.DefinableFun.of_empty (M := M) (A := S)
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfOne)).comp
        (fun i : Fin 0 => i.elim0)
    have hneg1 : S.DefinableFun LRV (fun _ : Fin 1 → M => iVFNeg (Transfer.iVFOne (M := M))) :=
      hneg.comp (show S.DefinableMap LRV (fun _ : Fin 1 → M => ![Transfer.iVFOne (M := M)]) from
        fun j => by fin_cases j; exact h1)
    exact hadd.comp (show S.DefinableMap LRV
        (fun z : Fin 1 → M => ![z 0, iVFNeg (Transfer.iVFOne (M := M))]) from
      fun j => by
        fin_cases j
        · exact Set.DefinableFun.proj LRV
        · exact hneg1)
  have hdom : ∀ c : (rawVFSpace (M := M) 1).domain, F c.val ∈ (rawVFSpace (M := M) 1).domain := by
    intro c
    let cv : Fin 1 → M := c.val
    let x : Fin 1 → DiamondIntegral.Section2.VF M := (rawVFSpace (M := M) 1).decode c
    refine ⟨fun _ => x 0 - 1, ?_⟩
    funext i
    have hcode : (x 0).val = cv 0 := rawVFSpace1_decode_zero cv c.property
    change iVFAdd (x 0).val (iVFNeg (1 : DiamondIntegral.Section2.VF M).val) =
      iVFAdd (cv 0) (iVFNeg Transfer.iVFOne)
    rw [hcode]
    rfl
  exact Map.ofCodes (DefSet.univ (rawVFSpace (M := M) 1) S)
    (fun x _ => x 0 - 1) F hF hdom (fun c => by
      let cv : Fin 1 → M := c.val
      apply vfValues_injective
      funext i
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      have h1 := rawVFSpace1_decode_zero (F cv) (hdom c)
      have hcode := rawVFSpace1_decode_zero cv c.property
      change (((rawVFSpace (M := M) 1).decode ⟨F cv, hdom c⟩ :
        Fin 1 → DiamondIntegral.Section2.VF M) 0).val =
        iVFAdd (((rawVFSpace (M := M) 1).decode c :
          Fin 1 → DiamondIntegral.Section2.VF M) 0).val (iVFNeg Transfer.iVFOne)
      rw [h1, hcode])

/-- Global definable translation `(x, _) ↦ (x - 1, _)` on `rawMixedSpace 1 0`. -/
def mixedSubOneMap (S : Set M) :
    Map (DefSet.univ (rawMixedSpace (M := M) 1 0) S)
      (DefSet.univ (rawMixedSpace (M := M) 1 0) S) :=
  (((vfSubOneMap S).comp (universalProductFst (rawVFSpace (M := M) 1) (rawRVSpace (M := M) 0) S)).pair
    (universalProductSnd (rawVFSpace (M := M) 1) (rawRVSpace (M := M) 0) S)).toUniv

@[simp] theorem mixedSubOneMap_apply (S : Set M)
    (q : DefSet.univ (rawMixedSpace (M := M) 1 0) S) :
    (mixedSubOneMap S q).val = (fun _ => q.val.1 0 - 1, q.val.2) := rfl

/-- Definable bijection between `𝕃([1])` and `1 + M`. -/
def rvOneLiftBijection (P : PaperGround M) :
    GammaGroundBijection
      (gammaGroundObjectLift (GammaGroundRVObject.ofReal (hc := P.hc) (ground := P.B_Γ)
        (rvOneObject P.B_Γ.real)))
      (onePlusMaximalIdealDefSet P) where
  map := GammaGroundMap.ofGlobal _ _ (mixedForgetRV1 P.B_Γ.real) (fun q => by
    rw [mem_onePlusMaximalIdealDefSet_iff]
    obtain ⟨u, _, hvol⟩ := q.property
    let uv : Fin 1 → CanonicalRV.RVSort M := u.val
    have hu : (uv 0).val = iRVOne := (mem_rvOneDomain_iff P uv).mp u.property
    have hvol' : uv = DiamondIntegral.Section2.tupleRV M q.val.1 := hvol
    have hrv : iRv (q.val.1 0).val = iRVOne := by
      have h0 := congrArg (fun f : Fin 1 → CanonicalRV.RVSort M => (f 0).val) hvol'
      exact h0.symm.trans hu
    exact (iRv_eq_iRVOne_iff P (q.val.1 0)).mp hrv)
  bijective := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h1 : a.val.1 = b.val.1 := congrArg (fun x => x.val.1) hab
      obtain ⟨ua, hua, hvola⟩ := a.property
      obtain ⟨ub, hub, hvolb⟩ := b.property
      have h2 : a.val.2 = b.val.2 := by
        calc a.val.2 = ua.val := hua.symm
          _ = DiamondIntegral.Section2.tupleRV M a.val.1 := hvola
          _ = DiamondIntegral.Section2.tupleRV M b.val.1 := by rw [h1]
          _ = ub.val := hvolb.symm
          _ = b.val.2 := hub
      exact Prod.ext h1 h2
    · intro y
      have hrv : iRv (y.val.1 0).val = iRVOne :=
        (iRv_eq_iRVOne_iff P (y.val.1 0)).mpr ((mem_onePlusMaximalIdealDefSet_iff P y.val).mp y.property)
      let t : Fin 1 → CanonicalRV.RVSort M := DiamondIntegral.Section2.tupleRV M y.val.1
      have ht : t ∈ (rvOneDomain (M := M) P.B_Γ.real).carrier :=
        (mem_rvOneDomain_iff P t).mpr hrv
      refine ⟨⟨(y.val.1, t), ⟨⟨t, ht⟩, rfl, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl (funext fun i => i.elim0)

/-- Definable bijection between `1 + M` and `M` via translation `x ↦ x - 1`. -/
def onePlusToMaximalIdealBijection (P : PaperGround M) :
    GammaGroundBijection (onePlusMaximalIdealDefSet P) (maximalIdealDefSet P) where
  map := GammaGroundMap.ofGlobal _ _ (mixedSubOneMap P.B_Γ.real) (fun q => by
    rw [mem_maximalIdealDefSet_iff]
    exact (mem_onePlusMaximalIdealDefSet_iff P q.val).mp q.property)
  bijective := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h0 : a.val.1 0 - 1 = b.val.1 0 - 1 :=
        congrFun (congrArg (fun x => x.val.1) hab) 0
      have h1 : a.val.1 = b.val.1 := funext fun i => by
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        exact sub_left_inj.mp h0
      exact Prod.ext h1 (funext fun i => i.elim0)
    · intro y
      let x : Fin 1 → DiamondIntegral.Section2.VF M := fun _ => y.val.1 0 + 1
      have hx : (x, Fin.elim0) ∈ (onePlusMaximalIdealDefSet P).carrier := by
        rw [mem_onePlusMaximalIdealDefSet_iff]
        change P.v (y.val.1 0 + 1 - 1) < 1
        simpa only [add_sub_cancel_right] using (mem_maximalIdealDefSet_iff P y.val).mp y.property
      refine ⟨⟨(x, Fin.elim0), hx⟩, ?_⟩
      apply Subtype.ext
      refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      change y.val.1 0 + 1 - 1 = y.val.1 0
      ring

/-- Definable bijection between `𝕃([RV°°])` and `M ∖ 0`. -/
def rvPositiveLiftBijection (P : PaperGround M) :
    GammaGroundBijection
      (gammaGroundObjectLift (GammaGroundRVObject.ofReal (hc := P.hc) (ground := P.B_Γ)
        (rvPositiveObject P.hc P.B_Γ.real)))
      (puncturedMaximalIdealDefSet P) where
  map := GammaGroundMap.ofGlobal _ _ (mixedForgetRV1 P.B_Γ.real) (fun q => by
    rw [mem_puncturedMaximalIdealDefSet_iff]
    obtain ⟨u, _, hvol⟩ := q.property
    let uv : Fin 1 → CanonicalRV.RVSort M := u.val
    have hvol' : uv = DiamondIntegral.Section2.tupleRV M q.val.1 := hvol
    have h0 : (uv 0).val = iRv (q.val.1 0).val :=
      congrArg (fun f : Fin 1 → CanonicalRV.RVSort M => (f 0).val) hvol'
    have hnz : iRv (q.val.1 0).val ≠ iRVZero := h0 ▸ u.property.1
    have hlt : GammaParameters.EndpointLogic.codeLt iRVOne (iRv (q.val.1 0).val) :=
      h0 ▸ u.property.2
    refine ⟨(codeLt_iRVOne_iRv_iff P (q.val.1 0)).mp hlt, fun hz => hnz ?_⟩
    have hz' : q.val.1 0 = 0 := hz
    rw [hz']
    exact RVCalc.rv_zero_eq hM)
  bijective := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h1 : a.val.1 = b.val.1 := congrArg (fun x => x.val.1) hab
      obtain ⟨ua, hua, hvola⟩ := a.property
      obtain ⟨ub, hub, hvolb⟩ := b.property
      have h2 : a.val.2 = b.val.2 := by
        calc a.val.2 = ua.val := hua.symm
          _ = DiamondIntegral.Section2.tupleRV M a.val.1 := hvola
          _ = DiamondIntegral.Section2.tupleRV M b.val.1 := by rw [h1]
          _ = ub.val := hvolb.symm
          _ = b.val.2 := hub
      exact Prod.ext h1 h2
    · intro y
      have hy := (mem_puncturedMaximalIdealDefSet_iff P y.val).mp y.property
      let t : Fin 1 → CanonicalRV.RVSort M := DiamondIntegral.Section2.tupleRV M y.val.1
      have ht : t ∈ (rvPositiveDomain (M := M) P.hc P.B_Γ.real).carrier := by
        refine ⟨?_, (codeLt_iRVOne_iRv_iff P (y.val.1 0)).mpr hy.1⟩
        intro hz
        exact hy.2 ((DiamondIntegral.Section2.rv_eq_zero_iff (y.val.1 0)).mp (Subtype.ext hz))
      refine ⟨⟨(y.val.1, t), ⟨⟨t, ht⟩, rfl, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl (funext fun i => i.elim0)

/-- The singleton `{0}` inside `M ⊆ rawMixedSpace 1 0` is definably bijective to the unit
object `rawMixedSpace 0 0`. -/
def zeroSingletonBijectionUnit (P : PaperGround M) :
    GammaGroundBijection
      ((maximalIdealDefSet P).sdiff (puncturedMaximalIdealDefSet P))
      (GammaGroundDefSet.univ P.hc P.B_Γ (rawMixedSpace (M := M) 0 0)) where
  map := GammaGroundMap.ofGlobal _ _
    (Map.ofCodes (DefSet.univ (rawMixedSpace (M := M) 1 0) P.B_Γ.real)
      (fun _ => (Fin.elim0, Fin.elim0)) (fun _ => Sum.elim Fin.elim0 Fin.elim0)
      (fun i => by cases i with | inl j => exact j.elim0 | inr j => exact j.elim0)
      (fun _ => ⟨⟨Fin.elim0, funext (fun i => i.elim0)⟩, ⟨Fin.elim0, funext (fun i => i.elim0)⟩⟩)
      (fun _ => Prod.ext (funext (fun i => i.elim0)) (funext (fun i => i.elim0))))
    (fun _ => Set.mem_univ _)
  bijective := by
    constructor
    · intro a b _
      have ha0 : a.val.1 0 = 0 := by
        by_contra hne
        exact a.property.2 ((mem_puncturedMaximalIdealDefSet_iff P a.val).mpr
          ⟨(mem_maximalIdealDefSet_iff P a.val).mp a.property.1, hne⟩)
      have hb0 : b.val.1 0 = 0 := by
        by_contra hne
        exact b.property.2 ((mem_puncturedMaximalIdealDefSet_iff P b.val).mpr
          ⟨(mem_maximalIdealDefSet_iff P b.val).mp b.property.1, hne⟩)
      apply Subtype.ext
      refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      exact ha0.trans hb0.symm
    · intro y
      have h0 : ((fun _ : Fin 1 => (0 : DiamondIntegral.Section2.VF M)), Fin.elim0) ∈
          ((maximalIdealDefSet P).sdiff (puncturedMaximalIdealDefSet P)).carrier := by
        refine ⟨(mem_maximalIdealDefSet_iff P _).mpr ?_, fun h => ?_⟩
        · change P.v (0 : DiamondIntegral.Section2.VF M) < 1
          rw [map_zero]
          exact zero_lt_one
        · exact ((mem_puncturedMaximalIdealDefSet_iff P _).mp h).2 rfl
      refine ⟨⟨((fun _ => 0), Fin.elim0), h0⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)

/-- The translation `x ↦ x - 1` has VF-Jacobian `1` at every algebraically independent point. -/
theorem onePlusToMaximalIdeal_jacobian_one (P : PaperGround M)
    (p : onePlusMaximalIdealDefSet P)
    (hp : AlgebraicIndependent (vfParameterField P.B_Γ.real) p.val.1) :
    letI := P.valued
    letI := P.charZero
    HasMixedVFJacobianAt (onePlusToMaximalIdealBijection P).map p 1 := by
  letI := P.valued
  letI := P.charZero
  let f := (onePlusToMaximalIdealBijection P).map
  obtain ⟨L, H, ⟨ρ, hρ⟩, _⟩ :=
    gammaGround_differentiable_of_independent P.context.uncountable.le P.hs P.context.small_real P.hv f p hp
  have hchart : IsVFChartAt f p (fun x : Fin 1 → DiamondIntegral.Section2.VF M =>
      x + (fun _ => (-1 : DiamondIntegral.Section2.VF M))) := by
    refine ⟨ρ, fun x hx => ?_⟩
    obtain ⟨hmem, _⟩ := hρ x hx
    refine ⟨hmem, Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)⟩
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    change x 0 - 1 = x 0 + -1
    ring
  have hAff : HasVFDerivativeAt
      (fun x : Fin 1 → DiamondIntegral.Section2.VF M =>
        x + (fun _ => (-1 : DiamondIntegral.Section2.VF M)))
      p.val.1 LinearMap.id := by
    simpa only [LinearMap.id_apply] using
      hasVFDerivativeAt_affine (LinearMap.id : (Fin 1 → DiamondIntegral.Section2.VF M) →ₗ[DiamondIntegral.Section2.VF M]
        (Fin 1 → DiamondIntegral.Section2.VF M)) (fun _ => (-1 : DiamondIntegral.Section2.VF M)) p.val.1
  exact ⟨_, hchart, by simpa only [LinearMap.toMatrix'_id, Matrix.det_one] using hAff.hasJacobianAt⟩

/-- Evaluating `groupifiedUnmeasuredRelation` on generators (parallel to
`groupifiedMeasuredRelation_generator` in `GammaGroundGradedMeasuredIntegral.lean`). -/
theorem groupifiedUnmeasuredRelation_generator {R : Type*} [CommSemiring R] (p b a : R) :
    groupifiedUnmeasuredRelation p b
        (of ((ringConGen (fun x y => x = p ∧ y = b + 1)).mk' a)) =
      Ideal.Quotient.mk (Ideal.span ({of p - of b - 1} : Set (RingCompletion R))) (of a) :=
  eqMpr_ringEquiv_quotient_apply (unmeasured_relationIdeal p b).symm _ _ _
    (completedCongruenceEquiv_generator (fun x y => x = p ∧ y = b + 1) a)

/-- The canonical additive homomorphism `K₊RV[≤k]/isp →+ (K₊RV[*]/isp)`. -/
def rvBoundedQuotientToGlobal (P : PaperGround M) (k : ℕ) :
    (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).Quotient →+
      (gammaGroundRVSpecialCongruence P.hc P.B_Γ).Quotient :=
  (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).lift
    (gammaGroundRVBoundedSpecialHom (ground := P.B_Γ) (k := k) P.hc)
    (fun _ _ h => h)

@[simp] theorem rvBoundedQuotientToGlobal_mk (P : PaperGround M) (k : ℕ)
    (a : GammaGroundRVBoundedPositive P.hc P.B_Γ k) :
    rvBoundedQuotientToGlobal P k
      ((gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).mk' a) =
      (gammaGroundRVSpecialCongruence P.hc P.B_Γ).mk' (gammaGroundRVBoundedInclude a) := rfl

theorem rvBoundedQuotientToGlobal_transition (P : PaperGround M) {k l : ℕ} (hkl : k ≤ l) :
    (rvBoundedQuotientToGlobal P l).comp (gammaGroundRVBoundedQuotientTransition P.hc hkl) =
      rvBoundedQuotientToGlobal P k := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨a, rfl⟩ := (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).mk'_surjective q
  change (gammaGroundRVSpecialCongruence P.hc P.B_Γ).mk'
      (gammaGroundRVBoundedInclude (gammaGroundRVBoundedTransition hkl a)) =
    (gammaGroundRVSpecialCongruence P.hc P.B_Γ).mk' (gammaGroundRVBoundedInclude a)
  rw [gammaGroundRVBoundedInclude_transition]

/-- The canonical group homomorphism `K(K₊RV[≤k]/isp) →+ K RV[*]/(P − 1)`. -/
def rvBoundedQuotientGroupToRing (P : PaperGround M) (k : ℕ) :
    Algebra.GrothendieckAddGroup
        ((gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).Quotient) →+
      GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸
        Ideal.span ({gammaGroundRVPrincipalElement P.hc P.B_Γ - 1} :
          Set (GammaGroundRVGrothendieckRing P.hc P.B_Γ)) :=
  (gammaGroundRVSpecialCompletionEquiv P.hc P.B_Γ).toAddMonoidHom.comp
    (additiveCompletionMap (rvBoundedQuotientToGlobal P k))

@[simp] theorem rvBoundedQuotientGroupToRing_of_mk (P : PaperGround M) (k : ℕ)
    (a : GammaGroundRVBoundedPositive P.hc P.B_Γ k) :
    rvBoundedQuotientGroupToRing P k
        (of ((gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).mk' a)) =
      Ideal.Quotient.mk _ (of (gammaGroundRVBoundedInclude a)) := by
  change gammaGroundRVSpecialCompletionEquiv P.hc P.B_Γ
      (additiveCompletionMap (rvBoundedQuotientToGlobal P k) (of _)) = _
  rw [additiveCompletionMap_of, rvBoundedQuotientToGlobal_mk]
  exact groupifiedUnmeasuredRelation_generator _ _ (gammaGroundRVBoundedInclude a)

theorem rvBoundedQuotientGroupToRing_transition (P : PaperGround M) {k l : ℕ} (hkl : k ≤ l) :
    (rvBoundedQuotientGroupToRing P l).comp
      (additiveCompletionMap (gammaGroundRVBoundedQuotientTransition P.hc hkl)) =
      rvBoundedQuotientGroupToRing P k := by
  apply Algebra.GrothendieckAddGroup.addHom_ext
  intro q
  obtain ⟨a, rfl⟩ := (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).mk'_surjective q
  rw [AddMonoidHom.comp_apply, additiveCompletionMap_of, gammaGroundRVBoundedQuotientTransition_mk,
    rvBoundedQuotientGroupToRing_of_mk, rvBoundedQuotientGroupToRing_of_mk,
    gammaGroundRVBoundedInclude_transition]

/-- The inductive system `k ↦ K₊RV[≤k]/isp` in `AddCommMonCat`. -/
def rvBoundedQuotientPositiveDiagram (P : PaperGround M) : ℕ ⥤ AddCommMonCat where
  obj k := AddCommMonCat.of
    ((gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).Quotient)
  map f := AddCommMonCat.ofHom (gammaGroundRVBoundedQuotientTransition P.hc (leOfHom f))
  map_id k := by
    apply AddCommMonCat.hom_ext
    apply AddMonoidHom.ext
    intro q
    change (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).Quotient at q
    obtain ⟨a, rfl⟩ := (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).mk'_surjective q
    change (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).mk'
      (gammaGroundRVBoundedTransition (le_refl k) a) = _
    rw [gammaGroundRVBoundedTransition_refl]
    rfl
  map_comp {k l m} f g := by
    apply AddCommMonCat.hom_ext
    apply AddMonoidHom.ext
    intro q
    change (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).Quotient at q
    obtain ⟨a, rfl⟩ := (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc).mk'_surjective q
    change (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := m) P.hc).mk'
        (gammaGroundRVBoundedTransition ((leOfHom f).trans (leOfHom g)) a) =
      (gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := m) P.hc).mk'
        (gammaGroundRVBoundedTransition (leOfHom g) (gammaGroundRVBoundedTransition (leOfHom f) a))
    rw [← gammaGroundRVBoundedTransition_comp (leOfHom f) (leOfHom g)]
    rfl

/-- The inductive system `k ↦ K(K₊RV[≤k]/isp)` of groupifications in `AddCommGrpCat`. -/
def rvBoundedQuotientGroupDiagram (P : PaperGround M) : ℕ ⥤ AddCommGrpCat :=
  rvBoundedQuotientPositiveDiagram P ⋙ additiveCompletionFunctor

/-- The target cocone of `k ↦ K(K₊RV[≤k]/isp)` into `K RV[*]/(P − 1)`. -/
def rvBoundedQuotientGroupCocone (P : PaperGround M) :
    Cocone (rvBoundedQuotientGroupDiagram P) where
  pt := AddCommGrpCat.of
    (GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸
      Ideal.span ({gammaGroundRVPrincipalElement P.hc P.B_Γ - 1} :
        Set (GammaGroundRVGrothendieckRing P.hc P.B_Γ)))
  ι := {
    app := fun k => AddCommGrpCat.ofHom (rvBoundedQuotientGroupToRing P k)
    naturality := by
      intro k l f
      apply AddCommGrpCat.hom_ext
      change (rvBoundedQuotientGroupToRing P l).comp
          (additiveCompletionMap (gammaGroundRVBoundedQuotientTransition P.hc (leOfHom f))) =
        (AddMonoidHom.id _).comp (rvBoundedQuotientGroupToRing P k)
      rw [AddMonoidHom.id_comp]
      exact rvBoundedQuotientGroupToRing_transition P (leOfHom f) }

/-- The natural isomorphism of groupified inductive systems `K VF[k] ≅ K(K₊RV[≤k]/isp)` induced
by the bounded integrals `∫₊`. -/
def vfToRVBoundedGroupNatIso (P : PaperGround M) :
    letI := P.valued
    gammaGroundVFGroupDiagram P.hc P.B_Γ ≅ rvBoundedQuotientGroupDiagram P := by
  letI := P.valued
  refine NatIso.ofComponents (fun k => AddEquiv.toAddCommGrpIso
    (AddEquiv.ofBijective
      (additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).toAddMonoidHom)
      ⟨by
        intro x y hxy
        have h := congrArg
          (additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).symm.toAddMonoidHom)
          hxy
        have hcomp :
            (additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).symm.toAddMonoidHom).comp
              (additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).toAddMonoidHom) =
              AddMonoidHom.id _ := by
          rw [← additiveCompletionMap_comp]
          have hid :
              (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).symm.toAddMonoidHom.comp
                (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).toAddMonoidHom =
                AddMonoidHom.id _ := by
            apply AddMonoidHom.ext
            intro a
            exact (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).symm_apply_apply a
          rw [hid]
          exact additiveCompletionMap_id
        have hx := DFunLike.congr_fun hcomp x
        have hy := DFunLike.congr_fun hcomp y
        exact hx.symm.trans (h.trans hy),
      by
        intro z
        refine ⟨additiveCompletionMap
          (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).symm.toAddMonoidHom z, ?_⟩
        have hcomp :
            (additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).toAddMonoidHom).comp
              (additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).symm.toAddMonoidHom) =
              AddMonoidHom.id _ := by
          rw [← additiveCompletionMap_comp]
          have hid :
              (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).toAddMonoidHom.comp
                (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).symm.toAddMonoidHom =
                AddMonoidHom.id _ := by
            apply AddMonoidHom.ext
            intro a
            exact (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).apply_symm_apply a
          rw [hid]
          exact additiveCompletionMap_id
        exact DFunLike.congr_fun hcomp z⟩)) ?_
  intro k l f
  apply AddCommGrpCat.hom_ext
  apply Algebra.GrothendieckAddGroup.addHom_ext
  intro x
  change additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv l).toAddMonoidHom
      (additiveCompletionMap (gammaGroundVFRaiseKPlus (leOfHom f)) (of x)) =
    additiveCompletionMap (gammaGroundRVBoundedQuotientTransition P.hc (leOfHom f))
      (additiveCompletionMap (theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k).toAddMonoidHom (of x))
  rw [additiveCompletionMap_of, additiveCompletionMap_of, additiveCompletionMap_of,
    additiveCompletionMap_of]
  exact congrArg of (theorem_3_22_bounded_transition (G := P.G) P.context P.hc P.hv (leOfHom f) x)

/-- The cocone on `gammaGroundVFGroupDiagram` into `K RV[*]/(P − 1)` obtained by composing the
groupified bounded integrals `K(∫₊)` with `rvBoundedQuotientGroupCocone`. -/
def vfToRVQuotientGroupCocone (P : PaperGround M) :
    letI := P.valued
    Cocone (gammaGroundVFGroupDiagram P.hc P.B_Γ) := by
  letI := P.valued
  exact (Cocone.precompose (vfToRVBoundedGroupNatIso P).hom).obj (rvBoundedQuotientGroupCocone P)

/-- Groupification of mutually inverse additive monoid homomorphisms is an `AddEquiv`. -/
def additiveCompletionEquiv {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (g : B →+ A) (hfg : ∀ a, g (f a) = a) (hgf : ∀ b, f (g b) = b) :
    Algebra.GrothendieckAddGroup A ≃+ Algebra.GrothendieckAddGroup B where
  toFun := additiveCompletionMap f
  invFun := additiveCompletionMap g
  left_inv x := by
    have h : (additiveCompletionMap g).comp (additiveCompletionMap f) = AddMonoidHom.id _ := by
      rw [← additiveCompletionMap_comp, show g.comp f = AddMonoidHom.id _ from AddMonoidHom.ext hfg]
      exact additiveCompletionMap_id
    exact DFunLike.congr_fun h x
  right_inv y := by
    have h : (additiveCompletionMap f).comp (additiveCompletionMap g) = AddMonoidHom.id _ := by
      rw [← additiveCompletionMap_comp, show f.comp g = AddMonoidHom.id _ from AddMonoidHom.ext hgf]
      exact additiveCompletionMap_id
    exact DFunLike.congr_fun h y
  map_add' := (additiveCompletionMap f).map_add'

/-- The canonical degree-`k` homomorphism `K(K₊μRV[k]/μisp) →+ K μRV[*]/(P)`. -/
def muRVDegreeQuotientToRing (P : PaperGround M) (k : ℕ) :
    Algebra.GrothendieckAddGroup ((gammaGroundMeasuredRVFixedSpecialCongruence P.context P.hc k).Quotient) →+
      GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ ⧸
        Ideal.span ({gammaGroundMeasuredRVPrincipalElement P.hc P.B_Γ} :
          Set (GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ)) :=
  (gammaGroundMeasuredRVSpecialCompletionEquiv P.hc P.B_Γ).toAddMonoidHom.comp
    (additiveCompletionMap
      ((gammaGroundMeasuredRVFixedSpecialCongruence P.context P.hc k).lift
        (gammaGroundMeasuredRVFixedSpecialHom P.context P.hc k) (fun _ _ h => h)))

@[simp] theorem muRVDegreeQuotientToRing_of_mk (P : PaperGround M) (k : ℕ)
    (a : GammaGroundMeasuredRVKPlus P.hc P.B_Γ k) :
    muRVDegreeQuotientToRing P k
        (of ((gammaGroundMeasuredRVFixedSpecialCongruence P.context P.hc k).mk' a)) =
      Ideal.Quotient.mk _ (of (gammaGroundMeasuredRVKPlusToSemiring a)) := by
  change gammaGroundMeasuredRVSpecialCompletionEquiv P.hc P.B_Γ
      (additiveCompletionMap _ (of _)) = _
  rw [additiveCompletionMap_of]
  exact groupifiedMeasuredRelation_generator _ _ (gammaGroundMeasuredRVKPlusToSemiring a)

end Integral

/-! ### Part 1: Special congruences `isp`, `μisp`, element `P`, and ideals `(P − 1)`, `(P)` -/

/-- The degree-1 object `{1}` in `RV[1]` over `P.B_Γ`, whose class is `[1] ∈ K₊RV[1]`
([Forey–Yin, Notation 3.20]). -/
abbrev rvOneObj (P : PaperGround M) : GammaGroundRVObject P.hc P.B_Γ 1 :=
  GammaGroundRVObject.ofReal (hc := P.hc) (ground := P.B_Γ) (rvOneObject P.B_Γ.real)

/-- The degree-1 object `RV°° = {t ∈ RV | vrv(t) > 0}` in `RV[1]` over `P.B_Γ`, whose class is
`[RV°°] ∈ K₊RV[1]` ([Forey–Yin, Notation 3.20]; written multiplicatively as `t ≠ 0` and
`1 < Values.vrv t`). -/
abbrev rvPositiveObj (P : PaperGround M) : GammaGroundRVObject P.hc P.B_Γ 1 :=
  GammaGroundRVObject.ofReal (hc := P.hc) (ground := P.B_Γ) (rvPositiveObject P.hc P.B_Γ.real)

/-- The class `[1] ∈ K₊RV[*]` of the singleton `{1}` in `RV[1]` ([Forey–Yin, Notation 3.20]). -/
abbrev rvOneClass (P : PaperGround M) : GammaGroundRVPositiveSemiring P.hc P.B_Γ :=
  gammaGroundRVSemiringClass (rvOneObj P)

/-- `rvPositiveClass P` is the class `[RV°°] ∈ K₊RV[*]` of the degree-`1` object `rvPositiveObj P`
([Forey–Yin, Notation 3.20]). -/
abbrev rvPositiveClass (P : PaperGround M) : GammaGroundRVPositiveSemiring P.hc P.B_Γ :=
  gammaGroundRVSemiringClass (rvPositiveObj P)

/-- The class `[RV°°_∞] = [RV°°] + 1 ∈ K₊RV[≤1] ⊆ K₊RV[*]` ([Forey–Yin, Notation 3.20]):
`RV°°_∞ = RV°° ⊔ {∞}` splits into the degree-1 nonzero part `RV°°` and the degree-0 point `{∞}`
whose class is the multiplicative identity `1`. -/
abbrev rvPositiveInftyClass (P : PaperGround M) : GammaGroundRVPositiveSemiring P.hc P.B_Γ :=
  rvPositiveClass P + 1

/-- The inhomogeneous semiring congruence `isp` on `K₊RV[*]` ([Forey–Yin, Notation 3.20])
generated by equating `[1]` and `[RV°°_∞]`, defined as
`gammaGroundRVSpecialCongruence P.hc P.B_Γ`. -/
abbrev isp (P : PaperGround M) : RingCon (GammaGroundRVPositiveSemiring P.hc P.B_Γ) :=
  gammaGroundRVSpecialCongruence P.hc P.B_Γ

/-- Identification of `isp P` with the semiring congruence on `K₊RV[*]` generated by the pair
`([1], [RV°°_∞])` where `[RV°°_∞] = [RV°°] + 1`. -/
theorem isp_eq_ringConGen (P : PaperGround M) :
    isp P = ringConGen (fun x y => x = rvOneClass P ∧ y = rvPositiveInftyClass P) := rfl

/-- Universal characterization of `isp P`: a semiring congruence `c` on `K₊RV[*]` contains `isp P`
if and only if it identifies `[1]` with `[RV°°_∞] = [RV°°] + 1`. -/
theorem isp_le_iff (P : PaperGround M)
    (c : RingCon (GammaGroundRVPositiveSemiring P.hc P.B_Γ)) :
    isp P ≤ c ↔ c (rvOneClass P) (rvPositiveInftyClass P) := by
  rw [isp_eq_ringConGen, RingCon.ringConGen_le]
  constructor
  · intro h
    exact h (rvOneClass P) (rvPositiveInftyClass P) ⟨rfl, rfl⟩
  · rintro h x y ⟨rfl, rfl⟩
    exact h

/-- The restriction of `isp` to the bounded-degree positive monoid `K₊RV[≤k]`: two elements of
`K₊RV[≤k]` are equivalent modulo `ispBounded P k` iff their images in `K₊RV[*]` are equivalent modulo
`isp P`. -/
abbrev ispBounded (P : PaperGround M) (k : ℕ) :
    AddCon (GammaGroundRVBoundedPositive P.hc P.B_Γ k) :=
  gammaGroundRVBoundedSpecialCongruence (ground := P.B_Γ) (k := k) P.hc

/-- Characterization of the bounded-degree congruence `ispBounded P k` as the restriction of
`isp P` along `K₊RV[≤k] → K₊RV[*]`. -/
theorem ispBounded_iff (P : PaperGround M) (k : ℕ)
    (a b : GammaGroundRVBoundedPositive P.hc P.B_Γ k) :
    ispBounded P k a b ↔
      isp P (gammaGroundRVBoundedInclude a) (gammaGroundRVBoundedInclude b) :=
  (isp P).eq

/-- The element `P = [1] − [RV°°]` in degree `1` of `K RV[*]`, defined as
`gammaGroundRVPrincipalElement P.hc P.B_Γ`. -/
abbrev rvPrincipalP (P : PaperGround M) : GammaGroundRVGrothendieckRing P.hc P.B_Γ :=
  gammaGroundRVPrincipalElement P.hc P.B_Γ

/-- Explicit formula `P = [1] − [RV°°]` in `K RV[*]`. -/
theorem rvPrincipalP_eq (P : PaperGround M) :
    rvPrincipalP P = of (rvOneClass P) - of (rvPositiveClass P) := rfl

/-- Under the direct-sum grading `K RV[*] ≃+ ⊕_d K RV[d]` (`gammaGroundRVGroupDirectSumEquiv`),
the element `P = [1] − [RV°°]` lies purely in degree `1`. -/
theorem rvPrincipalP_degree_one (P : PaperGround M) :
    gammaGroundRVGroupDirectSumEquiv (rvPrincipalP P) =
      DirectSum.of (fun d => Algebra.GrothendieckAddGroup (GammaGroundRVKPlus P.hc P.B_Γ d)) 1
        (of (gammaGroundRVClass (rvOneObj P)) - of (gammaGroundRVClass (rvPositiveObj P))) := by
  rw [rvPrincipalP_eq, map_sub,
    gammaGroundRVGroupDirectSumEquiv_class, gammaGroundRVGroupDirectSumEquiv_class, ← map_sub]

/-- Every homogeneous component of `P − 1` in `K RV[*]` of degree `d > 1` is `0`, placing `P − 1`
in the degree-`≤ 1` part `K RV[≤1]` (since `P` carries a minus sign, it lies in `K RV[≤1]` rather
than `K₊RV[≤1]`). -/
theorem rvPrincipalP_sub_one_degree_le_one (P : PaperGround M) {d : ℕ} (hd : 1 < d) :
    gammaGroundRVGroupDirectSumEquiv (rvPrincipalP P - 1) d = 0 := by
  rw [map_sub, DirectSum.sub_apply, rvPrincipalP_degree_one,
    DirectSum.of_eq_of_ne _ _ _ (Nat.ne_of_gt hd)]
  have h1 : (1 : GammaGroundRVGrothendieckRing P.hc P.B_Γ) =
      of (gammaGroundRVSemiringClass (GammaGroundRVObject.unit P.hc P.B_Γ)) := by
    rw [gammaGroundRVSemiringClass_unit, Algebra.GrothendieckAddGroup.one_def]
  rw [h1, gammaGroundRVGroupDirectSumEquiv_class,
    DirectSum.of_eq_of_ne _ _ _ (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hd)), sub_self]

/-- The principal ideal `(P − 1)` of `K RV[*]` spanned by `rvPrincipalP P - 1`. -/
abbrev ispIdeal (P : PaperGround M) : Ideal (GammaGroundRVGrothendieckRing P.hc P.B_Γ) :=
  Ideal.span ({rvPrincipalP P - 1} : Set (GammaGroundRVGrothendieckRing P.hc P.B_Γ))

/-- Identification of the principal ideal `(P − 1)` with the ideal generated by the difference of
the generating pair `([1], [RV°°_∞])` of `isp`. -/
theorem ispIdeal_eq_relationIdeal (P : PaperGround M) :
    ispIdeal P = relationIdeal (fun x y => x = rvOneClass P ∧ y = rvPositiveInftyClass P) :=
  (unmeasured_relationIdeal (rvOneClass P) (rvPositiveClass P)).symm

/-- Groupification of the positive quotient `K₊RV[*]/isp` is canonically ring-isomorphic to
`K RV[*]/(P − 1)`. -/
def ispGroupificationEquiv (P : PaperGround M) :
    RingCompletion (isp P).Quotient ≃+* GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P :=
  gammaGroundRVSpecialCompletionEquiv P.hc P.B_Γ

/-- The measured degree-1 object `({1}, 0)` in `μRV[1]` over `P.B_Γ` with constant additive volume
form `0` (multiplicative `1`, [Forey–Yin, Notation 3.19]). -/
abbrev muRVOneObj (P : PaperGround M) : GammaGroundMeasuredRVObject P.hc P.B_Γ 1 :=
  gammaGroundMeasuredRVOne P.hc P.B_Γ

/-- The measured degree-1 object `(RV°°, 0)` in `μRV[1]` over `P.B_Γ` with constant additive volume
form `0` (multiplicative `1`, [Forey–Yin, Notation 3.19]). -/
abbrev muRVPositiveObj (P : PaperGround M) : GammaGroundMeasuredRVObject P.hc P.B_Γ 1 :=
  gammaGroundMeasuredRVPositive P.hc P.B_Γ

/-- The volume form on `muRVOneObj P` is constant at additive `0` (multiplicative `1`,
matching [Forey–Yin, Notation 3.19]). -/
@[simp] theorem muRVOneObj_form_zero (P : PaperGround M) (a : (muRVOneObj P).underlying.domain) :
    gammaGroundFormValue (muRVOneObj P).form a = 1 :=
  gammaGroundOneForm_value _ a

/-- The volume form on `muRVPositiveObj P` is constant at additive `0` (multiplicative `1`,
matching [Forey–Yin, Notation 3.19]). -/
@[simp] theorem muRVPositiveObj_form_zero (P : PaperGround M)
    (a : (muRVPositiveObj P).underlying.domain) :
    gammaGroundFormValue (muRVPositiveObj P).form a = 1 :=
  gammaGroundOneForm_value _ a

/-- `muRVOneClass P` is the class `[1] ∈ K₊μRV[*]` of the measured object
`muRVOneObj P = ({1}, 0)` ([Forey–Yin, Notation 3.19–3.20]). -/
abbrev muRVOneClass (P : PaperGround M) : GammaGroundMeasuredRVPositiveSemiring P.hc P.B_Γ :=
  gammaGroundMeasuredRVSemiringClass (muRVOneObj P)

/-- `muRVPositiveClass P` is the class `[RV°°] ∈ K₊μRV[*]` of the measured object
`muRVPositiveObj P = (RV°°, 0)` ([Forey–Yin, Notation 3.19–3.20]). -/
abbrev muRVPositiveClass (P : PaperGround M) : GammaGroundMeasuredRVPositiveSemiring P.hc P.B_Γ :=
  gammaGroundMeasuredRVSemiringClass (muRVPositiveObj P)

/-- The homogeneous semiring congruence `μisp` on `K₊μRV[*]` generated by equating `[1]` and
`[RV°°]`, defined as `gammaGroundMeasuredRVSpecialCongruence P.hc P.B_Γ`. -/
abbrev muIsp (P : PaperGround M) : RingCon (GammaGroundMeasuredRVPositiveSemiring P.hc P.B_Γ) :=
  gammaGroundMeasuredRVSpecialCongruence P.hc P.B_Γ

/-- Identification of `μisp P` with the semiring congruence on `K₊μRV[*]` generated by the pair
`([1], [RV°°])`. -/
theorem muIsp_eq_ringConGen (P : PaperGround M) :
    muIsp P = ringConGen (fun x y => x = muRVOneClass P ∧ y = muRVPositiveClass P) := rfl

/-- Universal characterization of `μisp P`: a semiring congruence `c` on `K₊μRV[*]` contains `μisp P`
if and only if it identifies `[1]` with `[RV°°]`. -/
theorem muIsp_le_iff (P : PaperGround M)
    (c : RingCon (GammaGroundMeasuredRVPositiveSemiring P.hc P.B_Γ)) :
    muIsp P ≤ c ↔ c (muRVOneClass P) (muRVPositiveClass P) := by
  rw [muIsp_eq_ringConGen, RingCon.ringConGen_le]
  constructor
  · intro h
    exact h (muRVOneClass P) (muRVPositiveClass P) ⟨rfl, rfl⟩
  · rintro h x y ⟨rfl, rfl⟩
    exact h

/-- The restriction of `μisp` to the degree-`k` positive monoid `K₊μRV[k]`: two elements of
`K₊μRV[k]` are equivalent modulo `muIspDegree P k` iff their images in `K₊μRV[*]` are equivalent
modulo `muIsp P`. -/
abbrev muIspDegree (P : PaperGround M) (k : ℕ) :
    AddCon (GammaGroundMeasuredRVKPlus P.hc P.B_Γ k) :=
  gammaGroundMeasuredRVFixedSpecialCongruence P.context P.hc k

/-- Characterization of `muIspDegree P k` as the restriction of `μisp` to degree `k`. -/
theorem muIspDegree_iff (P : PaperGround M) (k : ℕ)
    (a b : GammaGroundMeasuredRVKPlus P.hc P.B_Γ k) :
    muIspDegree P k a b ↔
      muIsp P (gammaGroundMeasuredRVKPlusToSemiring a) (gammaGroundMeasuredRVKPlusToSemiring b) :=
  (muIsp P).eq

/-- The element `P = [1] − [RV°°]` in degree `1` of `K μRV[*]` ([Forey–Yin, Notation 3.20]),
defined as `gammaGroundMeasuredRVPrincipalElement P.hc P.B_Γ`. -/
abbrev muRVPrincipalP (P : PaperGround M) : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ :=
  gammaGroundMeasuredRVPrincipalElement P.hc P.B_Γ

/-- Explicit formula `P = [1] − [RV°°]` in `K μRV[*]`. -/
theorem muRVPrincipalP_eq (P : PaperGround M) :
    muRVPrincipalP P = of (muRVOneClass P) - of (muRVPositiveClass P) := rfl

/-- The measured element `P = [1] − [RV°°]` is homogeneous of degree `1` in `K μRV[*]`. -/
theorem muRVPrincipalP_mem_degree_one (P : PaperGround M) :
    muRVPrincipalP P ∈ gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ 1 :=
  gammaGroundMeasuredRVPrincipalElement_mem

/-- The principal ideal `(P)` in `K μRV[*]` spanned by `P = [1] − [RV°°]`. -/
abbrev muIspIdeal (P : PaperGround M) : Ideal (GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ) :=
  Ideal.span ({muRVPrincipalP P} : Set (GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ))

/-- The principal ideal `(P)` in `K μRV[*]` is homogeneous with respect to the grading
`gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ`. -/
theorem muIspIdeal_isHomogeneous (P : PaperGround M) :
    (muIspIdeal P).IsHomogeneous (gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ) :=
  gammaGroundMeasuredRVPrincipalIdeal_homogeneous

/-- Identification of the principal ideal `(P)` with the ideal generated by the difference of the
generating pair `([1], [RV°°])` of `μisp`. -/
theorem muIspIdeal_eq_relationIdeal (P : PaperGround M) :
    muIspIdeal P = relationIdeal (fun x y => x = muRVOneClass P ∧ y = muRVPositiveClass P) :=
  (measured_relationIdeal (muRVOneClass P) (muRVPositiveClass P)).symm

/-- Groupification of the positive quotient `K₊μRV[*]/μisp` is canonically ring-isomorphic to
`K μRV[*]/(P)`. -/
def muIspGroupificationEquiv (P : PaperGround M) :
    RingCompletion (muIsp P).Quotient ≃+*
      GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ ⧸ muIspIdeal P :=
  gammaGroundMeasuredRVSpecialCompletionEquiv P.hc P.B_Γ

/-! ### Part 2: The lifting homomorphisms `𝕃`, `μ𝕃` and evaluation on `[1]`, `[RV°°]`, `P − 1`, `P` -/

/-- The unmeasured positive lifting homomorphism `𝕃 : K₊RV[*] →+* K₊VF_*` of
[Forey–Yin, Notation 3.21], obtained from `DiamondIntegral.Section5.completed18GroundLiftInput`. -/
def liftMap (P : PaperGround M) :
    GammaGroundRVPositiveSemiring P.hc P.B_Γ →+* GammaGroundVFPositiveSemiring P.hc P.B_Γ :=
  (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc).lift

/-- Action of `𝕃 : K₊RV[*] →+* K₊VF_*` on object classes: `𝕃([U]) = [𝕃 U]`. -/
@[simp] theorem liftMap_class (P : PaperGround M) {k : ℕ}
    (U : GammaGroundRVObject P.hc P.B_Γ k) :
    liftMap P (gammaGroundRVSemiringClass U) =
      gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U) :=
  (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc).lift_class U

/-- The groupification `𝕃 : K RV[*] →+* K VF_*` of the unmeasured lifting homomorphism. -/
def liftMapGroup (P : PaperGround M) :
    GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* GammaGroundVFGrothendieckRing P.hc P.B_Γ :=
  ringCompletionMap (liftMap P)

@[simp] theorem liftMapGroup_of (P : PaperGround M)
    (a : GammaGroundRVPositiveSemiring P.hc P.B_Γ) :
    liftMapGroup P (of a) = of (liftMap P a) :=
  ringCompletionMap_of (liftMap P) a

/-- The bounded-degree unmeasured lifting homomorphism `𝕃_{≤k} : K₊RV[≤k] →+ K₊VF[k]`
([Forey–Yin, Notation 3.21]). -/
def liftMapBounded (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    GammaGroundRVBoundedPositive P.hc P.B_Γ k →+ GammaGroundVFKPlus P.hc P.B_Γ k := by
  letI := P.valued
  exact (completedGammaGroundBoundedLiftInput (G := P.G) P.context P.hc P.hv).lift k

/-- Action of `𝕃_{≤k}` on object classes `U ∈ RV[i]` with `i ≤ k`. -/
@[simp] theorem liftMapBounded_class (P : PaperGround M) (k : ℕ) (i : Fin (k + 1))
    (U : GammaGroundRVObject P.hc P.B_Γ i.val) :
    letI := P.valued
    liftMapBounded P k (gammaGroundRVBoundedClass i U) =
      gammaGroundVFClass ((gammaGroundObjectLiftVF U).raise (Nat.le_of_lt_succ i.isLt)) := by
  letI := P.valued
  exact (completedGammaGroundBoundedLiftInput (G := P.G) P.context P.hc P.hv).lift_class k i U

/-- The measured positive lifting homomorphism `μ𝕃 : K₊μRV[*] →+* K₊μVF[*]` of
[Forey–Yin, Notation 3.21]. -/
def muLiftMap (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    GammaGroundMeasuredRVPositiveSemiring P.hc P.B_Γ →+*
      GammaGroundMeasuredVFPositiveSemiring P.context P.hc P.hv := by
  letI := P.valued
  letI := P.charZero
  exact (completedGammaGroundMeasuredLiftInput P.context P.hc P.hv).lift

/-- Action of `μ𝕃 : K₊μRV[*] →+* K₊μVF[*]` on object classes: `μ𝕃([U]) = [μ𝕃 U]`. -/
@[simp] theorem muLiftMap_class (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    letI := P.valued
    letI := P.charZero
    muLiftMap P (gammaGroundMeasuredRVSemiringClass U) =
      gammaGroundMeasuredVFSemiringClass P.context P.hc P.hv (gammaGroundMeasuredObjectLift U) := by
  letI := P.valued
  letI := P.charZero
  exact (completedGammaGroundMeasuredLiftInput P.context P.hc P.hv).lift_class U

/-- The groupification `μ𝕃 : K μRV[*] →+* K μVF[*]` of the measured lifting homomorphism (into the
universal cartesian presentation `GammaGroundMeasuredVFGrothendieckRing`). -/
def muLiftMapGroup (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ →+*
      GammaGroundMeasuredVFGrothendieckRing P.context P.hc P.hv := by
  letI := P.valued
  letI := P.charZero
  exact ringCompletionMap (muLiftMap P)

@[simp] theorem muLiftMapGroup_of (P : PaperGround M)
    (a : GammaGroundMeasuredRVPositiveSemiring P.hc P.B_Γ) :
    letI := P.valued
    letI := P.charZero
    muLiftMapGroup P (of a) = of (muLiftMap P a) := by
  letI := P.valued
  letI := P.charZero
  exact ringCompletionMap_of (muLiftMap P) a

/-- The fixed-degree measured lifting homomorphism `μ𝕃_k : K₊μRV[k] →+ K₊μVF[k]`
([Forey–Yin, Notation 3.21]). -/
def muLiftMapDegree (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    letI := P.charZero
    GammaGroundMeasuredRVKPlus P.hc P.B_Γ k →+
      GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
        P.context.uncountable.le P.hs P.context.small_real P.hv k := by
  letI := P.valued
  letI := P.charZero
  exact (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv).lift k

/-- Action of `μ𝕃_k` on measured `RV[k]` object classes. -/
@[simp] theorem muLiftMapDegree_class (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    letI := P.valued
    letI := P.charZero
    muLiftMapDegree P k (gammaGroundMeasuredRVClass U) =
      gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv
        (gammaGroundMeasuredObjectLift U) := by
  letI := P.valued
  letI := P.charZero
  exact (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv).lift_class U

/-- The definable VF object `1 + M = {x ∈ VF | v(x − 1) > 0}` (multiplicatively `P.v (x − 1) < 1`),
encoded as a `GammaGroundFiniteVFObject` in `VF^1 × RV^0`. -/
def onePlusMaximalIdealVF (P : PaperGround M) : GammaGroundFiniteVFObject P.hc P.B_Γ where
  vfArity := 1
  rvArity := 0
  domain := Integral.onePlusMaximalIdealDefSet P
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext fun i => i.elim0)

/-- The definable VF object `M = {x ∈ VF | v(x) > 0}` (multiplicatively `P.v x < 1`, the maximal
ideal of the valuation ring of `VF`), encoded as a `GammaGroundFiniteVFObject` in `VF^1 × RV^0`. -/
def maximalIdealVF (P : PaperGround M) : GammaGroundFiniteVFObject P.hc P.B_Γ where
  vfArity := 1
  rvArity := 0
  domain := Integral.maximalIdealDefSet P
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext fun i => i.elim0)

/-- The definable VF object `M ∖ 0 = {x ∈ VF | v(x) > 0 ∧ x ≠ 0}` (multiplicatively
`P.v x < 1 ∧ x ≠ 0`), encoded as a `GammaGroundFiniteVFObject` in `VF^1 × RV^0`. -/
def puncturedMaximalIdealVF (P : PaperGround M) : GammaGroundFiniteVFObject P.hc P.B_Γ where
  vfArity := 1
  rvArity := 0
  domain := Integral.puncturedMaximalIdealDefSet P
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext fun i => i.elim0)

/-- Carrier characterization of `onePlusMaximalIdealVF`: points `(x, ·)` with `x ∈ 1 + M`. -/
theorem mem_onePlusMaximalIdealVF_iff (P : PaperGround M)
    (q : DiamondIntegral.Section2.Mixed M 1 0) :
    q ∈ (onePlusMaximalIdealVF P).domain.carrier ↔
      ∃ m : DiamondIntegral.Section2.VF M, P.v m < 1 ∧ q.1 0 = 1 + m :=
  (Integral.mem_onePlusMaximalIdealDefSet_iff P q).trans
    (Integral.v_sub_one_lt_one_iff_exists P (q.1 0))

/-- Carrier characterization of `maximalIdealVF`: points `(x, ·)` with `x ∈ M` (`P.v x < 1`). -/
theorem mem_maximalIdealVF_iff (P : PaperGround M)
    (q : DiamondIntegral.Section2.Mixed M 1 0) :
    q ∈ (maximalIdealVF P).domain.carrier ↔ P.v (q.1 0) < 1 :=
  Integral.mem_maximalIdealDefSet_iff P q

/-- Carrier characterization of `puncturedMaximalIdealVF`: points `(x, ·)` with `x ∈ M ∖ 0`. -/
theorem mem_puncturedMaximalIdealVF_iff (P : PaperGround M)
    (q : DiamondIntegral.Section2.Mixed M 1 0) :
    q ∈ (puncturedMaximalIdealVF P).domain.carrier ↔ P.v (q.1 0) < 1 ∧ q.1 0 ≠ 0 :=
  Integral.mem_puncturedMaximalIdealDefSet_iff P q

/-- The measured VF object `(1 + M, 0)` in `μVF[1]` with constant additive volume form `0`
(multiplicatively `1`). -/
def onePlusMaximalIdealMeasuredVF (P : PaperGround M) :
    GammaGroundMeasuredVFData P.hc P.B_Γ 1 where
  arity := 0
  domain := Integral.onePlusMaximalIdealDefSet P
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext fun i => i.elim0)
  form := gammaGroundOneForm _

/-- The measured VF object `(M, 0)` in `μVF[1]` with constant additive volume form `0`
(multiplicatively `1`). -/
def maximalIdealMeasuredVF (P : PaperGround M) :
    GammaGroundMeasuredVFData P.hc P.B_Γ 1 where
  arity := 0
  domain := Integral.maximalIdealDefSet P
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext fun i => i.elim0)
  form := gammaGroundOneForm _

/-- The measured VF object `(M ∖ 0, 0)` in `μVF[1]` with constant additive volume form `0`
(multiplicatively `1`). -/
def puncturedMaximalIdealMeasuredVF (P : PaperGround M) :
    GammaGroundMeasuredVFData P.hc P.B_Γ 1 where
  arity := 0
  domain := Integral.puncturedMaximalIdealDefSet P
  finite _ := Set.Subsingleton.finite (fun _ _ _ _ => funext fun i => i.elim0)
  form := gammaGroundOneForm _

/-- In `K₊VF_*`, the unmeasured lifting homomorphism satisfies `𝕃([1]) = [1 + M]`. -/
theorem liftMap_rvOne_eq_onePlusMaximalIdeal (P : PaperGround M) :
    liftMap P (rvOneClass P) = gammaGroundVFSemiringClass (onePlusMaximalIdealVF P) := by
  rw [liftMap_class]
  exact gammaGroundVFSemiringClass_iso
    (asIso (show gammaGroundObjectLiftFinite (rvOneObj P) ⟶ onePlusMaximalIdealVF P from
      Integral.rvOneLiftBijection P))

/-- In `K₊VF_*`, `[1 + M] = [M]` (via the definable translation `x ↦ x − 1`). -/
theorem onePlusMaximalIdealVF_class_eq_maximalIdealVF (P : PaperGround M) :
    gammaGroundVFSemiringClass (onePlusMaximalIdealVF P) =
      gammaGroundVFSemiringClass (maximalIdealVF P) :=
  gammaGroundVFSemiringClass_iso
    (asIso (show onePlusMaximalIdealVF P ⟶ maximalIdealVF P from
      Integral.onePlusToMaximalIdealBijection P))

/-- In `K₊VF_*`, the unmeasured lifting homomorphism satisfies `𝕃([1]) = [M]`. -/
theorem liftMap_rvOne (P : PaperGround M) :
    liftMap P (rvOneClass P) = gammaGroundVFSemiringClass (maximalIdealVF P) :=
  (liftMap_rvOne_eq_onePlusMaximalIdeal P).trans
    (onePlusMaximalIdealVF_class_eq_maximalIdealVF P)

/-- In `K₊VF_*`, the unmeasured lifting homomorphism satisfies `𝕃([RV°°]) = [M ∖ 0]`. -/
theorem liftMap_rvPositive (P : PaperGround M) :
    liftMap P (rvPositiveClass P) = gammaGroundVFSemiringClass (puncturedMaximalIdealVF P) := by
  rw [liftMap_class]
  exact gammaGroundVFSemiringClass_iso
    (asIso (show gammaGroundObjectLiftFinite (rvPositiveObj P) ⟶ puncturedMaximalIdealVF P from
      Integral.rvPositiveLiftBijection P))

/-- Scissor decomposition `[M] = [M ∖ 0] + 1` in `K₊VF_*`, obtained by partitioning `M` into
`M ∖ 0` and the singleton `{0} ≅ 1`. -/
theorem maximalIdealVF_class_eq_punctured_add_one (P : PaperGround M) :
    gammaGroundVFSemiringClass (maximalIdealVF P) =
      gammaGroundVFSemiringClass (puncturedMaximalIdealVF P) + 1 := by
  have hsub : (Integral.puncturedMaximalIdealDefSet P).carrier ⊆
      (Integral.maximalIdealDefSet P).carrier := fun q hq =>
    (Integral.mem_maximalIdealDefSet_iff P q).mpr
      ((Integral.mem_puncturedMaximalIdealDefSet_iff P q).mp hq).1
  have hsc := gammaGroundVFSemiringClass_scissor
    (A := (maximalIdealVF P).restrict (Integral.puncturedMaximalIdealDefSet P) hsub)
    (B := (maximalIdealVF P).restrict
      ((maximalIdealVF P).domain.sdiff (Integral.puncturedMaximalIdealDefSet P))
      (fun _ h => h.1))
    (D := maximalIdealVF P)
    (E := GammaGroundFiniteVFObject.empty P.hc P.B_Γ)
    ⟨maximalIdealVF P, Integral.puncturedMaximalIdealDefSet P, hsub, rfl, rfl, rfl, rfl⟩
  rw [gammaGroundVFSemiringClass_empty, add_zero] at hsc
  have hA : (maximalIdealVF P).restrict (Integral.puncturedMaximalIdealDefSet P) hsub =
      puncturedMaximalIdealVF P := rfl
  have hB : gammaGroundVFSemiringClass
      ((maximalIdealVF P).restrict
        ((maximalIdealVF P).domain.sdiff (Integral.puncturedMaximalIdealDefSet P))
        (fun _ h => h.1)) = 1 := by
    rw [← gammaGroundVFSemiringClass_unit (hc := P.hc) (ground := P.B_Γ)]
    exact gammaGroundVFSemiringClass_iso
      (asIso (show (maximalIdealVF P).restrict _ _ ⟶ GammaGroundFiniteVFObject.unit P.hc P.B_Γ from
        Integral.zeroSingletonBijectionUnit P))
  rw [hA, hB] at hsc
  exact hsc.symm

/-- The groupified unmeasured lifting homomorphism `𝕃 : K RV[*] →+* K VF_*` sends `P − 1` to
`0`. -/
theorem liftMapGroup_rvPrincipalP_sub_one (P : PaperGround M) :
    liftMapGroup P (rvPrincipalP P - 1) = 0 := by
  rw [rvPrincipalP_eq, map_sub, map_sub, map_one, liftMapGroup_of, liftMapGroup_of,
    liftMap_rvOne, liftMap_rvPositive, maximalIdealVF_class_eq_punctured_add_one, map_add,
    ← Algebra.GrothendieckAddGroup.one_def]
  ring

/-- `(M, 0)` and `(M ∖ 0, 0)` are isomorphic in `μVF[1]` (essentially bijective), since their
complement `{0}` has `VF`-dimension strictly less than `1`. -/
theorem maximalIdeal_essentialBijection_punctured (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    Nonempty (GammaGroundMeasuredVFHom P.context.uncountable.le P.hs P.context.small_real P.hv
      (maximalIdealMeasuredVF P) (puncturedMaximalIdealMeasuredVF P)) := by
  letI := P.valued
  letI := P.charZero
  have hsub : (Integral.puncturedMaximalIdealDefSet P).carrier ⊆
      (Integral.maximalIdealDefSet P).carrier := fun q hq =>
    (Integral.mem_maximalIdealDefSet_iff P q).mpr
      ((Integral.mem_puncturedMaximalIdealDefSet_iff P q).mp hq).1
  have hsmall : DiamondIntegral.Section2.vfDimension
      ((Integral.maximalIdealDefSet P).sdiff (Integral.puncturedMaximalIdealDefSet P)).carrier <
        ((1 : ℕ) : WithBot ℕ) := by
    apply gammaGround_small_complement_of_generic _ _ P.context.uncountable.le P.hs
      P.context.small_real P.hv (by decide)
    intro p
    exact (Integral.mem_puncturedMaximalIdealDefSet_iff P p.val.val).mpr
      ⟨(Integral.mem_maximalIdealDefSet_iff P p.val.val).mp p.val.property, p.property.ne_zero 0⟩
  have hres := gammaMeasuredCofullRestrictionHom P.context.uncountable.le P.hs
    P.context.small_real P.hv
    (maximalIdealMeasuredVF P) (Integral.puncturedMaximalIdealDefSet P) hsub hsmall
  have hEq : GammaGroundMeasuredVFHom P.context.uncountable.le P.hs P.context.small_real P.hv
      ((maximalIdealMeasuredVF P).restrict (Integral.puncturedMaximalIdealDefSet P) hsub)
      (puncturedMaximalIdealMeasuredVF P) :=
    gammaMeasuredHomOfCarrierEq P.context.uncountable.le P.hs P.context.small_real P.hv rfl HEq.rfl
      (fun p q _ => congrArg Subtype.val
        ((gammaGroundOneForm_value _ _).trans (gammaGroundOneForm_value _ _).symm))
  exact ⟨(gammaGroundMeasuredVFGroupoid P.context.uncountable.le P.hs P.context.small_real P.hv 1).comp
    hres hEq⟩

/-- Measured counterpart of `𝕃([1]) = [1 + M] = [M]`: `μ𝕃([1]) = [(M, 0)]` in `K₊μVF[*]`. -/
theorem muLiftMap_rvOne (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    muLiftMap P (muRVOneClass P) =
      gammaGroundMeasuredVFSemiringClass P.context P.hc P.hv (maximalIdealMeasuredVF P) := by
  letI := P.valued
  letI := P.charZero
  rw [muLiftMap_class]
  have h1 : GammaGroundMeasuredVFHom P.context.uncountable.le P.hs P.context.small_real P.hv
      (gammaGroundMeasuredObjectLift (muRVOneObj P)) (onePlusMaximalIdealMeasuredVF P) :=
    gammaPositiveMeasuredHomOfBijection P.context.uncountable.le P.hs P.context.small_real P.hv
      (Integral.rvOneLiftBijection P) (fun p hp => by
        refine ⟨1, gammaVFFixed_jacobian_one (M := M) (hc := P.hc)
          P.context.uncountable.le P.hs P.context.small_real P.hv
          (Integral.rvOneLiftBijection P).map (fun _ => rfl) p hp, ?_⟩
        rw [map_one, mul_one]
        exact congrArg Subtype.val
          ((gammaGroundOneForm_value _ _).trans (gammaGroundOneForm_value _ _).symm))
  have h2 : GammaGroundMeasuredVFHom P.context.uncountable.le P.hs P.context.small_real P.hv
      (onePlusMaximalIdealMeasuredVF P) (maximalIdealMeasuredVF P) :=
    gammaPositiveMeasuredHomOfBijection P.context.uncountable.le P.hs P.context.small_real P.hv
      (Integral.onePlusToMaximalIdealBijection P) (fun p hp => by
        refine ⟨1, Integral.onePlusToMaximalIdeal_jacobian_one P p hp, ?_⟩
        rw [map_one, mul_one]
        exact congrArg Subtype.val
          ((gammaGroundOneForm_value _ _).trans (gammaGroundOneForm_value _ _).symm))
  exact (gammaGroundMeasuredVFSemiringClass_iso P.context P.hc P.hv h1).trans
    (gammaGroundMeasuredVFSemiringClass_iso P.context P.hc P.hv h2)

/-- Measured counterpart of `𝕃([RV°°]) = [M ∖ 0]`: `μ𝕃([RV°°]) = [(M ∖ 0, 0)]` in `K₊μVF[*]`. -/
theorem muLiftMap_rvPositive (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    muLiftMap P (muRVPositiveClass P) =
      gammaGroundMeasuredVFSemiringClass P.context P.hc P.hv (puncturedMaximalIdealMeasuredVF P) := by
  letI := P.valued
  letI := P.charZero
  rw [muLiftMap_class]
  have h1 : GammaGroundMeasuredVFHom P.context.uncountable.le P.hs P.context.small_real P.hv
      (gammaGroundMeasuredObjectLift (muRVPositiveObj P)) (puncturedMaximalIdealMeasuredVF P) :=
    gammaPositiveMeasuredHomOfBijection P.context.uncountable.le P.hs P.context.small_real P.hv
      (Integral.rvPositiveLiftBijection P) (fun p hp => by
        refine ⟨1, gammaVFFixed_jacobian_one (M := M) (hc := P.hc)
          P.context.uncountable.le P.hs P.context.small_real P.hv
          (Integral.rvPositiveLiftBijection P).map (fun _ => rfl) p hp, ?_⟩
        rw [map_one, mul_one]
        exact congrArg Subtype.val
          ((gammaGroundOneForm_value _ _).trans (gammaGroundOneForm_value _ _).symm))
  exact gammaGroundMeasuredVFSemiringClass_iso P.context P.hc P.hv h1

/-- The groupified measured lifting homomorphism `μ𝕃 : K μRV[*] →+* K μVF[*]` sends
`P = [1] − [RV°°]` to `0`, because `(M, 0)` and `(M ∖ 0, 0)` are essentially bijective. -/
theorem muLiftMapGroup_rvPrincipalP (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    muLiftMapGroup P (muRVPrincipalP P) = 0 := by
  letI := P.valued
  letI := P.charZero
  obtain ⟨hEss⟩ := maximalIdeal_essentialBijection_punctured P
  rw [muRVPrincipalP_eq, map_sub, muLiftMapGroup_of, muLiftMapGroup_of,
    muLiftMap_rvOne, muLiftMap_rvPositive,
    gammaGroundMeasuredVFSemiringClass_iso P.context P.hc P.hv hEss, sub_self]

/-! ### Part 3: Theorem 2.4 — the four integral isomorphisms -/

/-! #### 3.1. Bounded unmeasured positive integral `∫₊ : K₊VF[k] ≃+ K₊RV[≤k]/isp` -/

/-- **Theorem 2.4** (unmeasured positive integral): for each `k : ℕ`, the canonical semigroup
isomorphism `∫₊ : K₊VF[k] ≃+ K₊RV[≤k]/isp` satisfying `∫₊[A] = [U]/isp ↔ [A] = [𝕃 U]`.

Formalized via `theorem_3_22_bounded` over `P.context`, `P.hc`, `P.hv`. -/
def theorem_2_4_vfPositiveIntegral (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    GammaGroundVFKPlus P.hc P.B_Γ k ≃+ (ispBounded P k).Quotient := by
  letI := P.valued
  exact theorem_3_22_bounded (G := P.G) P.context P.hc P.hv k

/-- **Theorem 2.4** (characterization of `∫₊`): for `A ∈ VF[k]` and `U ∈ RV[i]` with `i ≤ k`,
`∫₊[A] = [U]/isp` holds if and only if `[A] = [𝕃 U]` in `K₊VF[k]`. -/
theorem theorem_2_4_vfPositiveIntegral_characterization (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    ∀ (A : GammaGroundVFObject P.hc P.B_Γ k) (i : Fin (k + 1))
      (U : GammaGroundRVObject P.hc P.B_Γ i.val),
      theorem_2_4_vfPositiveIntegral P k (gammaGroundVFClass A) =
        (ispBounded P k).mk' (gammaGroundRVBoundedClass i U) ↔
        gammaGroundVFClass A =
          gammaGroundVFClass ((gammaGroundObjectLiftVF U).raise (Nat.le_of_lt_succ i.isLt)) := by
  letI := P.valued
  exact theorem_3_22_bounded_characterization (G := P.G) P.context P.hc P.hv k

/-- Characterization of `∫₊` on arbitrary elements `a ∈ K₊VF[k]` and `u ∈ K₊RV[≤k]`:
`∫₊(a) = u / isp` if and only if `a = 𝕃_{≤k}(u)`. -/
theorem theorem_2_4_vfPositiveIntegral_iff_lift (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    ∀ (a : GammaGroundVFKPlus P.hc P.B_Γ k) (u : GammaGroundRVBoundedPositive P.hc P.B_Γ k),
      theorem_2_4_vfPositiveIntegral P k a = (ispBounded P k).mk' u ↔
        a = liftMapBounded P k u := by
  letI := P.valued
  intro a u
  let D := completedGammaGroundBoundedLiftInput (G := P.G) P.context P.hc P.hv
  exact integralFromKernel_characterization (D.lift k) (D.surjective k) (ispBounded P k) (D.kernel k) a u

/-- Canonicity (uniqueness) of `∫₊ : K₊VF[k] →+ K₊RV[≤k]/isp`: any additive homomorphism sending
`[𝕃 U]` to `[U]/isp` for every `U ∈ RV[i]` (`i ≤ k`) coincides with `theorem_2_4_vfPositiveIntegral P k`. -/
theorem theorem_2_4_vfPositiveIntegral_unique (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    ∀ (e : GammaGroundVFKPlus P.hc P.B_Γ k →+ (ispBounded P k).Quotient),
      (∀ (i : Fin (k + 1)) (U : GammaGroundRVObject P.hc P.B_Γ i.val),
        e (gammaGroundVFClass ((gammaGroundObjectLiftVF U).raise (Nat.le_of_lt_succ i.isLt))) =
          (ispBounded P k).mk' (gammaGroundRVBoundedClass i U)) →
      e = (theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom := by
  letI := P.valued
  intro e he
  let H := completedGammaGroundBoundedLiftInput (G := P.G) P.context P.hc P.hv
  have hcomp : e.comp (H.lift k) =
      (theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom.comp (H.lift k) := by
    apply DirectSum.addHom_ext
    intro i a
    have hdeg : (e.comp (H.lift k)).comp
          (DirectSum.of (fun j : Fin (k + 1) => GammaGroundRVKPlus P.hc P.B_Γ j.val) i) =
        ((theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom.comp (H.lift k)).comp
          (DirectSum.of (fun j : Fin (k + 1) => GammaGroundRVKPlus P.hc P.B_Γ j.val) i) := by
      apply PositiveAdditiveGrothendieck.hom_ext (gammaGroundRVPresentation P.hc P.B_Γ i.val)
      intro U
      change e (H.lift k (gammaGroundRVBoundedClass i U)) =
        theorem_2_4_vfPositiveIntegral P k (H.lift k (gammaGroundRVBoundedClass i U))
      rw [H.lift_class, he i U]
      exact ((theorem_2_4_vfPositiveIntegral_characterization P k _ i U).mpr rfl).symm
    exact DFunLike.congr_fun hdeg a
  apply AddMonoidHom.ext
  intro x
  obtain ⟨u, rfl⟩ := H.surjective k x
  exact DFunLike.congr_fun hcomp u

/-- Compatibility of the bounded positive integrals `∫₊` with the inductive systems
`K₊VF[k] → K₊VF[l]` and `K₊RV[≤k]/isp → K₊RV[≤l]/isp` for `k ≤ l`. -/
theorem theorem_2_4_vfPositiveIntegral_transition (P : PaperGround M) {k l : ℕ} (hkl : k ≤ l) :
    letI := P.valued
    ∀ x : GammaGroundVFKPlus P.hc P.B_Γ k,
      theorem_2_4_vfPositiveIntegral P l (gammaGroundVFRaiseKPlus hkl x) =
        gammaGroundRVBoundedQuotientTransition P.hc hkl
          (theorem_2_4_vfPositiveIntegral P k x) := by
  letI := P.valued
  exact theorem_3_22_bounded_transition (G := P.G) P.context P.hc P.hv hkl

/-! #### 3.2. Colimit ring isomorphism `∫ : K VF_* ≃+* K RV[*]/(P − 1)` -/

/-- **Theorem 2.4** (colimit ring integral): the canonical ring isomorphism
`∫ : K VF_* ≃+* K RV[*]/(P − 1)` obtained on the colimit of the groupifications.

Defined as `gammaGroundUnmeasuredRingIntegral (completed18GroundLiftInput P.context P.hc)`. -/
def theorem_2_4_vfIntegral (P : PaperGround M) :
    GammaGroundVFGrothendieckRing P.hc P.B_Γ ≃+*
      GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P :=
  gammaGroundUnmeasuredRingIntegral
    (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc)

/-- Action of `∫ : K VF_* ≃+* K RV[*]/(P − 1)` on lifted classes: `∫([𝕃 U]) = [U] mod (P − 1)`. -/
@[simp] theorem theorem_2_4_vfIntegral_lift_class (P : PaperGround M) {k : ℕ}
    (U : GammaGroundRVObject P.hc P.B_Γ k) :
    theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U))) =
      Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass U)) := by
  change gammaGroundRVSpecialCompletionEquiv P.hc P.B_Γ
      (ringCompletionCongr
        (gammaGroundUnmeasuredPositiveIntegral
          (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc))
        (of (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U)))) = _
  rw [ringCompletionCongr_of, gammaGroundUnmeasuredPositiveIntegral_lift_class]
  exact Integral.groupifiedUnmeasuredRelation_generator _ _ (gammaGroundRVSemiringClass U)

/-- `∫ ∘ 𝕃 = quotient projection` on Grothendieck rings `K RV[*] → K VF_* → K RV[*]/(P − 1)`. -/
theorem theorem_2_4_vfIntegral_comp_liftMapGroup (P : PaperGround M) :
    (theorem_2_4_vfIntegral P).toRingHom.comp (liftMapGroup P) =
      Ideal.Quotient.mk (ispIdeal P) := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro a
  have h : (((theorem_2_4_vfIntegral P).toRingHom.comp (liftMapGroup P)).comp ofRingHom) =
      (Ideal.Quotient.mk (ispIdeal P)).comp ofRingHom := by
    apply positivePresentationHom_ext (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
    rintro ⟨k, U⟩
    change theorem_2_4_vfIntegral P (liftMapGroup P (of (gammaGroundRVSemiringClass U))) =
      Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass U))
    rw [liftMapGroup_of, liftMap_class, theorem_2_4_vfIntegral_lift_class]
  exact RingHom.congr_fun h a

/-- Colimit presentation of `K VF_*` as `colim_k K VF[k]` in `AddCommGrpCat`:
`gammaGroundVFRingColimitCocone` is a colimit cocone, discharged by `completed18GroundLiftInput`
and `completedGammaGroundBoundedLiftInput`. -/
def theorem_2_4_vfRingIsColimit (P : PaperGround M) :
    letI := P.valued
    IsColimit (gammaGroundVFRingColimitCocone (C := P.context) (hc := P.hc)) := by
  letI := P.valued
  exact gammaGroundVFRingIsColimit
    (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc)
    (completedGammaGroundBoundedLiftInput (G := P.G) P.context P.hc P.hv)

/-- Degreewise compatibility of `∫ : K VF_* ≃+* K RV[*]/(P − 1)` with the groupifications of the
bounded positive integrals `∫₊ : K₊VF[k] ≃+ K₊RV[≤k]/isp` on each stage `k` of the inductive
system. -/
theorem theorem_2_4_vfIntegral_colimit_compat (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    (theorem_2_4_vfIntegral P).toAddMonoidHom.comp
        (((gammaGroundVFRingColimitCocone (C := P.context) (hc := P.hc)).ι.app k).hom) =
      (Integral.rvBoundedQuotientGroupToRing P k).comp
        (additiveCompletionMap (theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom) := by
  letI := P.valued
  apply Algebra.GrothendieckAddGroup.addHom_ext
  intro a
  let D := completedGammaGroundBoundedLiftInput (G := P.G) P.context P.hc P.hv
  let H := DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc
  obtain ⟨u, rfl⟩ := D.surjective k a
  change theorem_2_4_vfIntegral P
      (additiveCompletionMap gammaGroundVFKPlusToSemiring (of (D.lift k u))) =
    Integral.rvBoundedQuotientGroupToRing P k
      (additiveCompletionMap (theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom (of (D.lift k u)))
  rw [additiveCompletionMap_of, additiveCompletionMap_of]
  have hL : gammaGroundVFKPlusToSemiring (D.lift k u) =
      H.lift (gammaGroundRVBoundedInclude u) :=
    (DFunLike.congr_fun (gammaGroundBoundedLift_global_compat H D k) u).symm
  have hI : (theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom (D.lift k u) =
      (ispBounded P k).mk' u :=
    gammaGroundBoundedUnmeasuredIntegral_lift D k u
  rw [hL, hI, Integral.rvBoundedQuotientGroupToRing_of_mk]
  change theorem_2_4_vfIntegral P (of (liftMap P (gammaGroundRVBoundedInclude u))) = _
  rw [← liftMapGroup_of]
  exact RingHom.congr_fun (theorem_2_4_vfIntegral_comp_liftMapGroup P) _

/-- **Theorem 2.4** (colimit characterization of `∫`): the ring isomorphism
`∫ : K VF_* ≃+* K RV[*]/(P − 1)` equals the unique colimit map out of `K VF_* = colim_k K VF[k]`
induced by the groupified bounded integrals `K(∫₊) : K VF[k] ≃+ K(K₊RV[≤k]/isp)`. -/
theorem theorem_2_4_vfIntegral_eq_colimit_desc (P : PaperGround M) :
    letI := P.valued
    (theorem_2_4_vfRingIsColimit P).desc (Integral.vfToRVQuotientGroupCocone P) =
      AddCommGrpCat.ofHom (theorem_2_4_vfIntegral P).toAddMonoidHom := by
  letI := P.valued
  symm
  apply (theorem_2_4_vfRingIsColimit P).uniq (Integral.vfToRVQuotientGroupCocone P)
  intro k
  apply AddCommGrpCat.hom_ext
  exact theorem_2_4_vfIntegral_colimit_compat P k

/-- The target `K RV[*]/(P − 1)` is likewise the colimit in `AddCommGrpCat` of the groupified
bounded quotient system `k ↦ K(K₊RV[≤k]/isp)`. -/
def theorem_2_4_rvQuotientRingIsColimit (P : PaperGround M) :
    IsColimit (Integral.rvBoundedQuotientGroupCocone P) := by
  letI := P.valued
  have hIso : (Integral.vfToRVQuotientGroupCocone P) ≅
      gammaGroundVFRingColimitCocone (C := P.context) (hc := P.hc) :=
    Cocone.ext (AddEquiv.toAddCommGrpIso (theorem_2_4_vfIntegral P).toAddEquiv.symm) (fun k => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      let x' : Algebra.GrothendieckAddGroup (GammaGroundVFKPlus P.hc P.B_Γ k) := x
      have hc := DFunLike.congr_fun (theorem_2_4_vfIntegral_colimit_compat P k) x'
      exact (congrArg (theorem_2_4_vfIntegral P).symm hc.symm).trans
        ((theorem_2_4_vfIntegral P).symm_apply_apply _))
  have hcol : IsColimit (Integral.vfToRVQuotientGroupCocone P) :=
    IsColimit.ofIsoColimit (theorem_2_4_vfRingIsColimit P) hIso.symm
  exact (IsColimit.precomposeHomEquiv (Integral.vfToRVBoundedGroupNatIso P)
    (Integral.rvBoundedQuotientGroupCocone P)) hcol

/-! #### 3.3. Fixed-degree measured positive integral `∫₊^μ : K₊μVF[k] ≃+ K₊μRV[k]/μisp` -/

/-- **Theorem 2.4** (measured positive integral): for each `k : ℕ`, the canonical semigroup
isomorphism `∫₊^μ : K₊μVF[k] ≃+ K₊μRV[k]/μisp` satisfying `∫₊^μ[A] = [U]/μisp ↔ [A] = [μ𝕃 U]`.

Formalized via `gammaGroundDegreeMeasuredIntegral` discharged by
`completedGammaGroundDegreeMeasuredLiftInput`. -/
def theorem_2_4_muVFPositiveIntegral (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    letI := P.charZero
    GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
        P.context.uncountable.le P.hs P.context.small_real P.hv k ≃+
      (muIspDegree P k).Quotient := by
  letI := P.valued
  letI := P.charZero
  exact gammaGroundDegreeMeasuredIntegral
    (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv) k

/-- **Theorem 2.4** (characterization of `∫₊^μ`): for `A ∈ μVF[k]` and `U ∈ μRV[k]`,
`∫₊^μ[A] = [U]/μisp` holds if and only if `[A] = [μ𝕃 U]` in `K₊μVF[k]`. -/
theorem theorem_2_4_muVFPositiveIntegral_characterization (P : PaperGround M) {k : ℕ} :
    letI := P.valued
    letI := P.charZero
    ∀ (A : GammaGroundMeasuredVFData P.hc P.B_Γ k) (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k),
      theorem_2_4_muVFPositiveIntegral P k
          (gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv A) =
        (muIspDegree P k).mk' (gammaGroundMeasuredRVClass U) ↔
        gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv A =
          gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv
            (gammaGroundMeasuredObjectLift U) := by
  letI := P.valued
  letI := P.charZero
  exact gammaGroundDegreeMeasuredIntegral_characterization
    (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv)

/-- Characterization of `∫₊^μ` on arbitrary elements `a ∈ K₊μVF[k]` and `u ∈ K₊μRV[k]`:
`∫₊^μ(a) = u / μisp` if and only if `a = μ𝕃_k(u)`. -/
theorem theorem_2_4_muVFPositiveIntegral_iff_lift (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    letI := P.charZero
    ∀ (a : GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
          P.context.uncountable.le P.hs P.context.small_real P.hv k)
      (u : GammaGroundMeasuredRVKPlus P.hc P.B_Γ k),
      theorem_2_4_muVFPositiveIntegral P k a = (muIspDegree P k).mk' u ↔
        a = muLiftMapDegree P k u := by
  letI := P.valued
  letI := P.charZero
  intro a u
  let D := completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv
  exact integralFromKernel_characterization (D.lift k) (D.surjective k) (muIspDegree P k) (D.kernel k) a u

/-- Canonicity (uniqueness) of `∫₊^μ : K₊μVF[k] →+ K₊μRV[k]/μisp`: any additive homomorphism
sending `[μ𝕃 U]` to `[U]/μisp` for every `U ∈ μRV[k]` coincides with
`theorem_2_4_muVFPositiveIntegral P k`. -/
theorem theorem_2_4_muVFPositiveIntegral_unique (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    letI := P.charZero
    ∀ (e : GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
          P.context.uncountable.le P.hs P.context.small_real P.hv k →+ (muIspDegree P k).Quotient),
      (∀ U : GammaGroundMeasuredRVObject P.hc P.B_Γ k,
        e (gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv
            (gammaGroundMeasuredObjectLift U)) =
          (muIspDegree P k).mk' (gammaGroundMeasuredRVClass U)) →
      e = (theorem_2_4_muVFPositiveIntegral P k).toAddMonoidHom := by
  letI := P.valued
  letI := P.charZero
  exact gammaGroundDegreeMeasuredIntegral_unique
    (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv) k

/-! #### 3.4. Graded ring isomorphism `∫^μ : K μVF[*] → K μRV[*]/(P)` -/

/-- The commutative semiring structure on `K₊μVF[*] = ⊕_k K₊μVF[k]` (`GammaGroundMeasuredVFDirectSum`)
induced by cartesian products via the proved measured lift records. -/
@[instance_reducible] def theorem_2_4_muVFSemiring (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    CommSemiring (GammaGroundMeasuredVFDirectSum P.context P.hc P.hv) := by
  letI := P.valued
  letI := P.charZero
  exact gammaGroundMeasuredVFDirectSumCommSemiring
    (completedGammaGroundMeasuredLiftInput P.context P.hc P.hv)
    (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv)

/-- The `ℕ`-graded ring structure on `K μVF[*] = ⊕_k K μVF[k]` (`RingCompletion` of
`GammaGroundMeasuredVFDirectSum`). -/
@[instance_reducible] def theorem_2_4_muVFGradedRing (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    GradedRing (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv) := by
  letI := P.valued
  letI := P.charZero
  exact theorem_3_22_measured_source_gradedRing P.context P.hc P.hv

/-- **Theorem 2.4** (measured graded ring isomorphism): the canonical ring isomorphism
`∫^μ : K μVF[*] ≃+* K μRV[*]/(P)` on the direct sum of groupifications (see
`theorem_2_4_muVFGradedIntegral` and `theorem_2_4_muVFGradedIntegralInverse` for the graded ring
homomorphism structure in both directions). -/
def theorem_2_4_muVFIntegral (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    RingCompletion (GammaGroundMeasuredVFDirectSum P.context P.hc P.hv) ≃+*
      GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ ⧸ muIspIdeal P := by
  letI := P.valued
  letI := P.charZero
  exact gammaGroundMeasuredGradedRingIntegral
    (completedGammaGroundMeasuredLiftInput P.context P.hc P.hv)
    (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv)

/-- **Theorem 2.4** (measured graded integral): the canonical graded ring homomorphism
`∫^μ : K μVF[*] → K μRV[*]/(P)` (`theorem_3_22_measured_graded`), induced on the direct sum of
groupifications. -/
def theorem_2_4_muVFGradedIntegral (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    GradedRingHom (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv)
      (gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ) := by
  letI := P.valued
  letI := P.charZero
  exact theorem_3_22_measured_graded P.context P.hc P.hv

/-- The inverse graded ring homomorphism `(∫^μ)⁻¹ : K μRV[*]/(P) → K μVF[*]`
(`theorem_3_22_measured_graded_inverse`). -/
def theorem_2_4_muVFGradedIntegralInverse (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    GradedRingHom (gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ)
      (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv) := by
  letI := P.valued
  letI := P.charZero
  exact theorem_3_22_measured_graded_inverse P.context P.hc P.hv

/-- Left inverse identity `(∫^μ)⁻¹ ∘ ∫^μ = id` as graded ring homomorphisms. -/
theorem theorem_2_4_muVFGradedIntegral_inverse_comp (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    (theorem_2_4_muVFGradedIntegralInverse P).comp (theorem_2_4_muVFGradedIntegral P) =
      GradedRingHom.id (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv) := by
  letI := P.valued
  letI := P.charZero
  exact theorem_3_22_measured_graded_inverse_comp P.context P.hc P.hv

/-- Right inverse identity `∫^μ ∘ (∫^μ)⁻¹ = id` as graded ring homomorphisms. -/
theorem theorem_2_4_muVFGradedIntegral_comp_inverse (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    (theorem_2_4_muVFGradedIntegral P).comp (theorem_2_4_muVFGradedIntegralInverse P) =
      GradedRingHom.id (gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ) := by
  letI := P.valued
  letI := P.charZero
  exact theorem_3_22_measured_graded_comp_inverse P.context P.hc P.hv

/-- Homogeneous pieces correspond under `∫^μ`: `∫^μ(K μVF[k]) = (K μRV[*]/(P))_k`. -/
theorem theorem_2_4_muVFGradedIntegral_piece (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv k).map
        (theorem_2_4_muVFIntegral P).toAddMonoidHom =
      gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ k := by
  letI := P.valued
  letI := P.charZero
  exact theorem_3_22_measured_graded_piece P.context P.hc P.hv k

/-- Action of `∫^μ` on lifted classes in degree `k`: `∫^μ([μ𝕃 U]) = [U] mod (P)`. -/
theorem theorem_2_4_muVFGradedIntegral_lift_class (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    theorem_2_4_muVFGradedIntegral P
        (of (gammaGroundMeasuredVFDirectSumClass (hv := P.hv) (gammaGroundMeasuredObjectLift U))) =
      Ideal.Quotient.mk (muIspIdeal P) (of (gammaGroundMeasuredRVSemiringClass U)) := by
  letI := P.valued
  letI := P.charZero
  exact theorem_3_22_measured_graded_lift_class P.context P.hc P.hv U

/-- Compatibility of `∫^μ` with taking homogeneous components in the graded rings `K μVF[*]` and
`K μRV[*]/(P)`. -/
theorem theorem_2_4_muVFIntegral_decompose (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    letI := theorem_2_4_muVFGradedRing P
    ∀ (x : RingCompletion (GammaGroundMeasuredVFDirectSum P.context P.hc P.hv)) (k : ℕ),
      theorem_2_4_muVFIntegral P
          (DirectSum.decompose (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv) x k :
            RingCompletion (GammaGroundMeasuredVFDirectSum P.context P.hc P.hv)) =
        (DirectSum.decompose (gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ)
          (theorem_2_4_muVFIntegral P x) k :
          GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ ⧸ muIspIdeal P) := by
  letI := P.valued
  letI := P.charZero
  exact gammaGroundMeasuredGradedRingIntegral_decompose
    (completedGammaGroundMeasuredLiftInput P.context P.hc P.hv)
    (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv)

/-- The groupified measured lifting homomorphism `μ𝕃 : K μRV[*] →+* K μVF[*]` into the graded
direct-sum Grothendieck ring `RingCompletion (GammaGroundMeasuredVFDirectSum ...)`. -/
def muLiftMapGradedGroup (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ →+*
      RingCompletion (GammaGroundMeasuredVFDirectSum P.context P.hc P.hv) := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  exact (gammaGroundMeasuredVFGradedRingEquiv
      (completedGammaGroundMeasuredLiftInput P.context P.hc P.hv)
      (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv)).symm.toRingHom.comp
    (muLiftMapGroup P)

/-- In the graded direct-sum Grothendieck ring `K μVF[*]`, `muLiftMapGradedGroup P` sends
`P = [1] − [RV°°]` to `0`, because `(M, 0)` and `(M ∖ 0, 0)` are essentially bijective. -/
theorem muLiftMapGradedGroup_rvPrincipalP (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    muLiftMapGradedGroup P (muRVPrincipalP P) = 0 := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  change (gammaGroundMeasuredVFGradedRingEquiv _ _).symm (muLiftMapGroup P (muRVPrincipalP P)) = 0
  rw [muLiftMapGroup_rvPrincipalP, map_zero]

/-- Degreewise compatibility of `∫^μ` with the groupifications of `∫₊^μ : K₊μVF[k] ≃+ K₊μRV[k]/μisp`:
on each summand `K μVF[k]`, `∫^μ` agrees with `K(∫₊^μ_k)` followed by the canonical degree-`k`
inclusion `K(K₊μRV[k]/μisp) →+ K μRV[*]/(P)`. -/
theorem theorem_2_4_muVFIntegral_directSum_compat (P : PaperGround M) (k : ℕ) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    (theorem_2_4_muVFIntegral P).toAddMonoidHom.comp
        (gammaGroundMeasuredVFGroupInclusion (C := P.context) (hc := P.hc) (hv := P.hv) k) =
      (Integral.muRVDegreeQuotientToRing P k).comp
        (additiveCompletionMap (theorem_2_4_muVFPositiveIntegral P k).toAddMonoidHom) := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  let H := completedGammaGroundMeasuredLiftInput P.context P.hc P.hv
  let D := completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv
  apply Algebra.GrothendieckAddGroup.addHom_ext
  intro a
  obtain ⟨u, rfl⟩ := D.surjective k a
  change theorem_2_4_muVFIntegral P
      (gammaGroundMeasuredVFGroupInclusion k (of (D.lift k u))) =
    Integral.muRVDegreeQuotientToRing P k
      (additiveCompletionMap (theorem_2_4_muVFPositiveIntegral P k).toAddMonoidHom (of (D.lift k u)))
  rw [additiveCompletionMap_of]
  have hI : (theorem_2_4_muVFPositiveIntegral P k).toAddMonoidHom (D.lift k u) =
      (muIspDegree P k).mk' u :=
    (integralFromKernel_characterization (D.lift k) (D.surjective k) (muIspDegree P k) (D.kernel k)
      (D.lift k u) u).mpr rfl
  rw [hI, Integral.muRVDegreeQuotientToRing_of_mk]
  change gammaGroundMeasuredGradedRingIntegral H D
      (gammaGroundMeasuredVFGroupInclusion k (of (D.lift k u))) = _
  simpa only [gammaGroundMeasuredRVGroupInclusion_of] using
    gammaGroundMeasuredGradedRingIntegral_inclusion H D u

/-- **Theorem 2.4** (direct-sum description): under `completionDirectSumEquiv`, which identifies
`K μVF[*]` additively with `⊕_k K μVF[k]`, the graded ring isomorphism `∫^μ : K μVF[*] ≃+*
K μRV[*]/(P)` agrees with the direct sum of the groupified degree-`k` maps `K(∫₊^μ_k)`. -/
theorem theorem_2_4_muVFIntegral_eq_directSum (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    (theorem_2_4_muVFIntegral P).toAddMonoidHom.comp
        (completionDirectSumEquiv
          (GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
            P.context.uncountable.le P.hs P.context.small_real P.hv)).symm.toAddMonoidHom =
      DirectSum.toAddMonoid fun k =>
        (Integral.muRVDegreeQuotientToRing P k).comp
          (additiveCompletionMap (theorem_2_4_muVFPositiveIntegral P k).toAddMonoidHom) := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  apply DirectSum.addHom_ext
  intro k g
  rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
  have hsymm :
      (completionDirectSumEquiv
        (GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
          P.context.uncountable.le P.hs P.context.small_real P.hv)).symm
        (DirectSum.of _ k g) =
      gammaGroundMeasuredVFGroupInclusion (C := P.context) (hc := P.hc) (hv := P.hv) k g :=
    (completionDirectSumEquiv _).symm_apply_eq.mpr
      (completionDirectSumEquiv_gammaGroundMeasuredVFGroupInclusion g).symm
  change theorem_2_4_muVFIntegral P ((completionDirectSumEquiv _).symm (DirectSum.of _ k g)) = _
  rw [hsymm]
  exact DFunLike.congr_fun (theorem_2_4_muVFIntegral_directSum_compat P k) g

/-- The target `K μRV[*]/(P)` is canonically additively isomorphic to the direct sum
`⊕_k K(K₊μRV[k]/μisp)` of the groupifications of the fixed-degree quotients. -/
def theorem_2_4_muRVQuotientDirectSumEquiv (P : PaperGround M) :
    DirectSum ℕ (fun k => Algebra.GrothendieckAddGroup ((muIspDegree P k).Quotient)) ≃+
      GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ ⧸ muIspIdeal P := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  let degIso (k : ℕ) :
      Algebra.GrothendieckAddGroup
          (GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
            P.context.uncountable.le P.hs P.context.small_real P.hv k) ≃+
        Algebra.GrothendieckAddGroup ((muIspDegree P k).Quotient) := by
    let e := theorem_2_4_muVFPositiveIntegral P k
    let f : GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
        P.context.uncountable.le P.hs P.context.small_real P.hv k →+
        (muIspDegree P k).Quotient := e.toAddMonoidHom
    let g : (muIspDegree P k).Quotient →+
        GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
        P.context.uncountable.le P.hs P.context.small_real P.hv k := e.symm.toAddMonoidHom
    exact Integral.additiveCompletionEquiv f g
      (fun a => e.symm_apply_apply a) (fun b => e.apply_symm_apply b)
  let fwd := DirectSum.map (fun k => (degIso k).toAddMonoidHom)
  let bwd := DirectSum.map (fun k => (degIso k).symm.toAddMonoidHom)
  let degEquiv :
      DirectSum ℕ (fun k => Algebra.GrothendieckAddGroup
          (GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
            P.context.uncountable.le P.hs P.context.small_real P.hv k)) ≃+
        DirectSum ℕ (fun k => Algebra.GrothendieckAddGroup ((muIspDegree P k).Quotient)) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => DFunLike.congr_fun (by
        apply DirectSum.addHom_ext
        intro k g
        rw [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.map_of]
        exact congrArg (DirectSum.of _ k) ((degIso k).symm_apply_apply g) :
          bwd.comp fwd = AddMonoidHom.id _) x
      right_inv := fun y => DFunLike.congr_fun (by
        apply DirectSum.addHom_ext
        intro k g
        rw [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.map_of]
        exact congrArg (DirectSum.of _ k) ((degIso k).apply_symm_apply g) :
          fwd.comp bwd = AddMonoidHom.id _) y
      map_add' := fwd.map_add' }
  let targetEquiv :
      DirectSum ℕ (fun k => Algebra.GrothendieckAddGroup
          (GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
            P.context.uncountable.le P.hs P.context.small_real P.hv k)) ≃+
        GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ ⧸ muIspIdeal P :=
    (completionDirectSumEquiv
        (GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
          P.context.uncountable.le P.hs P.context.small_real P.hv)).symm.trans
      (theorem_2_4_muVFIntegral P).toAddEquiv
  have hcomp :
      (DirectSum.toAddMonoid (Integral.muRVDegreeQuotientToRing P)).comp degEquiv.toAddMonoidHom =
        targetEquiv.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro k g
    rw [AddMonoidHom.comp_apply]
    change DirectSum.toAddMonoid (Integral.muRVDegreeQuotientToRing P)
        (fwd (DirectSum.of _ k g)) = targetEquiv.toAddMonoidHom (DirectSum.of _ k g)
    rw [DirectSum.map_of, DirectSum.toAddMonoid_of]
    have heq := DFunLike.congr_fun (theorem_2_4_muVFIntegral_eq_directSum P) (DirectSum.of _ k g)
    rw [DirectSum.toAddMonoid_of] at heq
    exact heq.symm
  refine AddEquiv.ofBijective (DirectSum.toAddMonoid (Integral.muRVDegreeQuotientToRing P)) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := degEquiv.surjective x
    obtain ⟨b, rfl⟩ := degEquiv.surjective y
    have ha := DFunLike.congr_fun hcomp a
    have hb := DFunLike.congr_fun hcomp b
    exact congrArg degEquiv (targetEquiv.injective (ha.symm.trans (hxy.trans hb)))
  · intro q
    obtain ⟨a, ha⟩ := targetEquiv.surjective q
    exact ⟨degEquiv a, (DFunLike.congr_fun hcomp a).trans ha⟩

end MotivicMilnor.Section2
