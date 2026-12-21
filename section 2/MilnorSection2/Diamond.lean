import MilnorSection2.Setting
import MilnorSection2.Integral
import MilnorSection2.Bounded
import MilnorSection2.Radius
import «section 4».RelativeAnnularQuotient
import «section 4».RelativeAnnularConverse
import «section 7».Theorem726
import «section 7».Corollary727
import «section 7».Corollary727Rings

/-!
# Section 2 · Theorem 2.6 and diagram (2.4)

Formalization of Theorem 2.6 and diagram (2.4) of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin) in the standing setting `P : PaperGround M` (`MilnorSection2/Setting.lean`).

## Conventions and encodings

* **Setting and reuse of existing Section 2 objects**: every statement is formulated for
  `P : PaperGround M`, reusing:
  - `DiamondVFRing P` (definitionally equal to `DiamondKVFRing P` of `Bounded.lean`), its grading
    `diamondVFGradedPiece P` (`GradedRing`), `MeasuredBoundedRVRing P`, `measuredBoundedRVGradedPiece P`,
    `relativeAnnularIdeal P = J_var`, `muBoundedLiftRing P = μ𝕃`, `forgetBoundedToOrdinaryRV P`,
    and `forgetBoundedToMeasuredRV P` from `MilnorSection2/Radius.lean`;
  - `DiamondVFObject P`, `diamondKVFClass P`, `diamondToMuVF P`, and the top-left forgetful map
    `forgetDiamondToVF P : K μVF^◇[*] →+* K VF_*` from `MilnorSection2/Bounded.lean`;
  - `ispIdeal P = (P − 1)`, `muIspIdeal P = (P)`, `theorem_2_4_vfIntegral P = ∫`,
    `theorem_2_4_muVFSemiring P`, `theorem_2_4_muVFIntegral P = ∫^μ`, and
    `theorem_2_4_muVFGradedIntegral P` from `MilnorSection2/Integral.lean`.
* **Grading on the target `K μRV^db[*] / J_var`**: since `J_var = relativeAnnularIdeal P` is
  homogeneous (`relativeAnnularIdeal_homogeneous P`), the quotient ring
  `MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P` inherits the `ℕ`-grading
  `measuredBoundedRVQuotientPiece P` (defined via `QuotientGrading.piece`, mirroring
  `gammaGroundMeasuredRVQuotientPiece` in `Integral.lean`). We prove that this grading coincides
  with both the polynomial-coaction quotient grading (`measuredBoundedRVQuotientPiece_eq_coactionPiece`)
  and `diamond_integral` Section 4's `RelativeAnnularQuotient.piece` under `Ideal.quotEquivOfEq`
  (`mem_measuredBoundedRVQuotientPiece_iff_relativeAnnularQuotient`).
* **Graded ring isomorphism**: Mathlib bundles graded ring homomorphisms as `GradedRingHom` without
  a separate `GradedRingEquiv` structure. Following `Integral.lean` (for `∫^μ`), we formalize `∫^◇`
  both as a ring isomorphism `theorem_2_6_diamondIntegral P : DiamondVFRing P ≃+* MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P`
  (inverse to `muBoundedLiftQuotient P`, the map induced by `μ𝕃`) and as mutually inverse graded ring
  homomorphisms `theorem_2_6_diamondGradedIntegral P` and `theorem_2_6_diamondGradedIntegralInverse P`,
  together with degree-preservation on pieces and object classes, compatibility with
  `DirectSum.decompose`, and uniqueness (`theorem_2_6_diamondIntegral_unique`).
* **Bottom maps and diagram (2.4)**: the left and right bottom maps `diamondRVQuotientToOrdinary P`
  and `diamondRVQuotientToMeasured P` are induced by `forgetBoundedToOrdinaryRV P` and
  `forgetBoundedToMeasuredRV P`, well defined because the images of `J_var` lie in `(P − 1)` (in fact
  `0` in `K RV[*]`) and `(P)` respectively (`relativeAnnularIdeal_map_le_ispIdeal`,
  `relativeAnnularIdeal_map_le_muIspIdeal`). Both squares of diagram (2.4) are proved as equalities
  of ring homomorphisms (`theorem_2_6_diagram_left`, `theorem_2_6_diagram_right`,
  `theorem_2_6_diagram`), and the right square is additionally upgraded to an equality of graded ring
  homomorphisms (`theorem_2_6_diagram_right_graded`).
* **Auxiliary namespace**: all helper constructions and comparison lemmas are placed in
  `MotivicMilnor.Section2.Diamond`; only the paper's objects and statements live in
  `MotivicMilnor.Section2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section6 DiamondIntegral.Section7
open Algebra.GrothendieckAddGroup

namespace MotivicMilnor.Section2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Auxiliary constructions and bridge lemmas (`MotivicMilnor.Section2.Diamond`) -/

namespace Diamond

/-! #### A. Polynomial coaction grading on `K μRV^db[*] / J_var` and comparison with `QuotientGrading` -/

/-- The homogeneous ideal `J_var = relativeAnnularIdeal P` is closed under taking polynomial
coaction coefficients in `K μRV^db[*]`. -/
theorem quotientIdealCoefficients (P : PaperGround M) :
    ∀ n x, x ∈ relativeAnnularIdeal P →
      (RVBoundedGrading.coaction P.BT x).coeff n ∈ relativeAnnularIdeal P :=
  (RVBoundedGrading.gradingCoaction P.BT).homogeneous_ideal_coefficients (relativeAnnularIdeal P)
    (relativeAnnularIdeal_homogeneous P)

/-- The polynomial coaction grading on `MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P`
descended from `RVBoundedGrading.gradingCoaction P.BT`. -/
def quotientCoaction (P : PaperGround M) :
    PolynomialCoactionGrading.Coaction (MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P) :=
  (RVBoundedGrading.gradingCoaction P.BT).quotient (relativeAnnularIdeal P)
    (quotientIdealCoefficients P)

/-- Canonical ring isomorphism between `MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P`
(generated by the manuscript generators of Notation 4.17) and Section 4's
`RelativeAnnularQuotient.Ring P.BT` (generated by the implemented functional-aperture ideal). -/
def quotientEquivRelativeAnnular (P : PaperGround M) :
    (MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P) ≃+*
      RelativeAnnularQuotient.Ring P.BT :=
  Ideal.quotEquivOfEq (RelativeAnnularConverse.ideal_eq_manuscriptIdeal (B := P.BT)).symm

theorem quotientEquivRelativeAnnular_mk (P : PaperGround M) (x : MeasuredBoundedRVRing P) :
    quotientEquivRelativeAnnular P (Ideal.Quotient.mk (relativeAnnularIdeal P) x) =
      RelativeAnnularQuotient.quotient P.BT x :=
  rfl

/-- `quotientEquivRelativeAnnular P` intertwines the quotient coactions. -/
theorem quotientEquivRelativeAnnular_coaction (P : PaperGround M) :
    (Polynomial.mapRingHom (quotientEquivRelativeAnnular P).toRingHom).comp
        (quotientCoaction P).map =
      (RelativeAnnularQuotient.coaction P.BT).map.comp
        (quotientEquivRelativeAnnular P).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change ((RVBoundedGrading.coaction P.BT x).map (Ideal.Quotient.mk (relativeAnnularIdeal P))).map
      (quotientEquivRelativeAnnular P).toRingHom =
    (RVBoundedGrading.coaction P.BT x).map (RelativeAnnularQuotient.quotient P.BT)
  rw [Polynomial.map_map]
  rfl

/-! #### B. Degree preservation of `forgetBoundedToMeasuredRV P` -/

/-- `Radius.measuredChartBTToBGamma P` intertwines the polynomial coactions on `RVChartRing`. -/
theorem measuredChartBTToBGamma_coaction (P : PaperGround M) :
    (Polynomial.mapRingHom (Radius.measuredChartBTToBGamma P)).comp (RVGrading.coaction P.BT) =
      (RVGrading.coaction P.B_Γ).comp (Radius.measuredChartBTToBGamma P) := by
  apply RVGrading.hom_ext P.BT
  intro k a
  change (RVGrading.coaction P.BT (RVChartRing.objectClass a)).map
      (Radius.measuredChartBTToBGamma P) =
    RVGrading.coaction P.B_Γ (Radius.measuredChartBTToBGamma P (RVChartRing.objectClass a))
  rw [RVGrading.coaction_class, Polynomial.map_monomial,
    Radius.measuredChartBTToBGamma_objectClass, RVGrading.coaction_class]

/-- `Radius.measuredChartBTToBGamma P` preserves degrees in `RVChartRing`. -/
theorem measuredChartBTToBGamma_mem (P : PaperGround M) {k : ℕ} {x : RVChartRing.Ring P.BT}
    (hx : x ∈ RVGrading.gradedPiece P.BT k) :
    Radius.measuredChartBTToBGamma P x ∈ RVGrading.gradedPiece P.B_Γ k := by
  change RVGrading.coaction P.BT x = Polynomial.monomial k x at hx
  change RVGrading.coaction P.B_Γ (Radius.measuredChartBTToBGamma P x) =
    Polynomial.monomial k (Radius.measuredChartBTToBGamma P x)
  have hco : RVGrading.coaction P.B_Γ (Radius.measuredChartBTToBGamma P x) =
      (RVGrading.coaction P.BT x).map (Radius.measuredChartBTToBGamma P) :=
    (RingHom.congr_fun (measuredChartBTToBGamma_coaction P) x).symm
  rw [hco, hx, Polynomial.map_monomial]

/-- `(Section3RVRingEquivalences.measured P.hc P.B_Γ).symm` sends degree-`k` classes in
`K μRV[*]` into `RVGrading.gradedPiece P.B_Γ k`. -/
theorem measuredEquiv_symm_mem (P : PaperGround M) {k : ℕ}
    {z : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ}
    (hz : z ∈ gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ k) :
    (Section3RVRingEquivalences.measured P.hc P.B_Γ).symm z ∈ RVGrading.gradedPiece P.B_Γ k := by
  obtain ⟨U, V, rfl⟩ := mem_gammaGroundMeasuredRVGradedPiece_iff.mp hz
  rw [map_sub]
  refine (RVGrading.gradedPiece P.B_Γ k).sub_mem ?_ ?_
  · change (Section3RVRingEquivalences.measured P.hc P.B_Γ).symm
        (Section3RVClassCuts.measuredClass U) ∈ RVGrading.gradedPiece P.B_Γ k
    rw [Section3RVRingEquivalences.measured_symm_class]
    exact RVGrading.class_mem P.B_Γ _
  · change (Section3RVRingEquivalences.measured P.hc P.B_Γ).symm
        (Section3RVClassCuts.measuredClass V) ∈ RVGrading.gradedPiece P.B_Γ k
    rw [Section3RVRingEquivalences.measured_symm_class]
    exact RVGrading.class_mem P.B_Γ _

/-- `Section3RVRingEquivalences.measured P.hc P.B_Γ` sends degree-`k` classes in
`RVGrading.gradedPiece P.B_Γ k` into `gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ k`. -/
theorem measuredEquiv_mem (P : PaperGround M) {k : ℕ} {y : RVChartRing.Ring P.B_Γ}
    (hy : y ∈ RVGrading.gradedPiece P.B_Γ k) :
    Section3RVRingEquivalences.measured P.hc P.B_Γ y ∈
      gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ k := by
  let z := Section3RVRingEquivalences.measured P.hc P.B_Γ y
  let d := DirectSum.decompose (gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ) z
  have hz_sum :
      ∑ n ∈ d.support, (d n : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ) = z :=
    DirectSum.sum_support_decompose (gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ) z
  have hy_sum :
      ∑ n ∈ d.support,
          (Section3RVRingEquivalences.measured P.hc P.B_Γ).symm
            (d n : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ) = y := by
    rw [← map_sum, hz_sum]
    exact (Section3RVRingEquivalences.measured P.hc P.B_Γ).symm_apply_apply y
  have hco :
      RVGrading.coaction P.B_Γ y =
        ∑ n ∈ d.support,
          Polynomial.monomial n
            ((Section3RVRingEquivalences.measured P.hc P.B_Γ).symm
              (d n : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ)) := by
    rw [← hy_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact measuredEquiv_symm_mem P (d n).property
  have hcoeff : (RVGrading.coaction P.B_Γ y).coeff k = y := by
    have h : RVGrading.coaction P.B_Γ y = Polynomial.monomial k y := hy
    rw [h, Polynomial.coeff_monomial_same]
  have hcoeff' :
      (RVGrading.coaction P.B_Γ y).coeff k =
        (Section3RVRingEquivalences.measured P.hc P.B_Γ).symm
          (d k : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ) := by
    rw [hco, Polynomial.finsetSum_coeff]
    by_cases hk : k ∈ d.support
    · rw [Finset.sum_eq_single k]
      · exact Polynomial.coeff_monomial_same k _
      · intro n _ hnk
        exact Polynomial.coeff_monomial_of_ne _ hnk.symm
      · intro hnk
        exact absurd hk hnk
    · have hdk : (d k : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ) = 0 := by
        have h0 : d k = 0 := DFinsupp.notMem_support_iff.mp hk
        simp [h0]
      rw [hdk, map_zero]
      apply Finset.sum_eq_zero
      intro n hn
      have hnk : k ≠ n := fun h => hk (h ▸ hn)
      exact Polynomial.coeff_monomial_of_ne _ hnk
  have hy_eq :
      y = (Section3RVRingEquivalences.measured P.hc P.B_Γ).symm
        (d k : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ) :=
    hcoeff.symm.trans hcoeff'
  have hz_eq :
      Section3RVRingEquivalences.measured P.hc P.B_Γ y =
        (d k : GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ) := by
    rw [hy_eq, RingEquiv.apply_symm_apply]
  rw [hz_eq]
  exact (d k).property

/-! #### C. Identification of chart and native presentations in diagram (2.4) -/

/-- The chart promotion `Radius.chartBTToBGamma P` agrees with `BaseExtension.chartExt` along
`Corollary727.transfer P.context`. -/
theorem chartBTToBGamma_eq_chartExt (P : PaperGround M) {k : ℕ}
    (a : RVMeasuredCharts.Chart P.BT k) :
    Radius.chartBTToBGamma P a = BaseExtension.chartExt (Corollary727.transfer P.context) a :=
  rfl

/-- `Section3RVRingEquivalences.ordinary P.hc P.B_Γ` sends Section 4's ordinary chart class
`P = [pt] − [RV°°]` to `rvPrincipalP P` in `GammaGroundRVGrothendieckRing P.hc P.B_Γ`. -/
theorem ordinaryEquiv_pClass (P : PaperGround M) :
    Section3RVRingEquivalences.ordinary P.hc P.B_Γ (RVOrdinaryPNormalization.pClass P.B_Γ) =
      rvPrincipalP P := by
  apply (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.injective
  rw [RingEquiv.symm_apply_apply]
  exact (nativePrincipal_chart_class P.hc P.B_Γ).symm

/-- Canonical ring isomorphism between Section 4's normalized ordinary chart quotient
`RVOrdinaryPNormalization.Ring P.B_Γ` and the native quotient `K RV[*] / (P − 1)`
(`GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P`) of `Integral.lean`. -/
def ordinaryPQuotientEquiv (P : PaperGround M) :
    RVOrdinaryPNormalization.Ring P.B_Γ ≃+*
      GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P :=
  Ideal.quotientEquiv (RVOrdinaryPNormalization.pIdeal P.B_Γ) (ispIdeal P)
    (Section3RVRingEquivalences.ordinary P.hc P.B_Γ) (by
      rw [RVOrdinaryPNormalization.pIdeal, Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x => Ideal.span ({x} : Set (GammaGroundRVGrothendieckRing P.hc P.B_Γ)))
        (by
          change rvPrincipalP P - 1 =
            Section3RVRingEquivalences.ordinary P.hc P.B_Γ
              (RVOrdinaryPNormalization.pClass P.B_Γ - 1)
          rw [map_sub, map_one, ordinaryEquiv_pClass]))

theorem ordinaryPQuotientEquiv_quotient (P : PaperGround M) (x : RVOrdinaryRing.Ring P.B_Γ) :
    ordinaryPQuotientEquiv P (RVOrdinaryPNormalization.quotient P.B_Γ x) =
      Ideal.Quotient.mk (ispIdeal P) (Section3RVRingEquivalences.ordinary P.hc P.B_Γ x) :=
  rfl

/-- Under `ordinaryPQuotientEquiv P`, `diamond_integral` Section 5's `nativeVFChartIntegral`
(used in `Corollary727Rings`) coincides with `theorem_2_4_vfIntegral P` of `Integral.lean`. -/
theorem ordinaryPQuotientEquiv_comp_nativeVFChartIntegral (P : PaperGround M) :
    (ordinaryPQuotientEquiv P).toRingHom.comp
        (nativeVFChartIntegral (completed18GroundLiftInput P.context P.hc)) =
      (theorem_2_4_vfIntegral P).toRingHom := by
  let H := completed18GroundLiftInput P.context P.hc
  have hLift :
      (((ordinaryPQuotientEquiv P).toRingHom.comp (nativeVFChartIntegral H)).comp
          ofRingHom).comp H.lift =
        (((theorem_2_4_vfIntegral P).toRingHom.comp ofRingHom).comp H.lift) := by
    apply positivePresentationHom_ext (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
    rintro ⟨k, U⟩
    change ordinaryPQuotientEquiv P
        (nativeVFChartIntegral H (of (H.lift (gammaGroundRVSemiringClass U)))) =
      theorem_2_4_vfIntegral P (of (H.lift (gammaGroundRVSemiringClass U)))
    rw [H.lift_class U, nativeVFChartIntegral_lift_class H U, ordinaryPQuotientEquiv_quotient,
      theorem_2_4_vfIntegral_lift_class P U, ← Section3RVRingEquivalences.ordinary_symm_class,
      RingEquiv.apply_symm_apply]
    rfl
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro a
  obtain ⟨u, rfl⟩ := H.surjective a
  exact RingHom.congr_fun hLift u

/-- Action of `Radius.ordinaryChartBTToBGamma P` on ordinary chart classes. -/
theorem ordinaryChartBTToBGamma_objectClass (P : PaperGround M) {k : ℕ}
    (a : RVMeasuredCharts.Chart P.BT k) :
    Radius.ordinaryChartBTToBGamma P (RVOrdinaryRing.objectClass a) =
      RVOrdinaryRing.objectClass (Radius.chartBTToBGamma P a) :=
  RVOrdinaryRing.lift_objectClass P.BT _ a

end Diamond

/-! ### Part 1: Target grading on `K μRV^db[*] / J_var` and the graded ring isomorphism `∫^◇` -/

/-- The degree-`k` homogeneous piece of `K μRV^db[*] / J_var`, defined as the image of
`K μRV^db[k]` (`measuredBoundedRVGradedPiece P k`) under the quotient projection
`K μRV^db[*] ↠ K μRV^db[*] / J_var`. -/
def measuredBoundedRVQuotientPiece (P : PaperGround M) (k : ℕ) :
    AddSubgroup (MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P) :=
  QuotientGrading.piece (measuredBoundedRVGradedPiece P) (relativeAnnularIdeal P) k

/-- Since `J_var = relativeAnnularIdeal P` is homogeneous (`relativeAnnularIdeal_homogeneous P`),
the quotient ring `K μRV^db[*] / J_var` is an `ℕ`-graded ring. -/
instance measuredBoundedRVQuotientGradedRing (P : PaperGround M) :
    GradedRing (measuredBoundedRVQuotientPiece P) :=
  QuotientGrading.gradedRing (relativeAnnularIdeal_homogeneous P)

/-- The quotient projection `K μRV^db[*] →+* K μRV^db[*] / J_var` sends degree-`k` classes to
degree-`k` classes. -/
theorem measuredBoundedRVQuotient_mk_mem (P : PaperGround M) {k : ℕ}
    {x : MeasuredBoundedRVRing P} (hx : x ∈ measuredBoundedRVGradedPiece P k) :
    Ideal.Quotient.mk (relativeAnnularIdeal P) x ∈ measuredBoundedRVQuotientPiece P k :=
  QuotientGrading.mk_mem hx

/-- Bundled graded quotient projection `K μRV^db[*] →+*ᵍ K μRV^db[*] / J_var`. -/
def measuredBoundedRVQuotientGradedMap (P : PaperGround M) :
    GradedRingHom (measuredBoundedRVGradedPiece P) (measuredBoundedRVQuotientPiece P) :=
  QuotientGrading.mkGraded (𝒜 := measuredBoundedRVGradedPiece P) (I := relativeAnnularIdeal P)

/-- Identification of the quotient grading `measuredBoundedRVQuotientPiece P` with the
polynomial-coaction quotient grading `Diamond.quotientCoaction P`. -/
theorem measuredBoundedRVQuotientPiece_eq_coactionPiece (P : PaperGround M) (k : ℕ) :
    measuredBoundedRVQuotientPiece P k = (Diamond.quotientCoaction P).piece k := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (RVBoundedGrading.gradingCoaction P.BT).quotient_mem (relativeAnnularIdeal P)
      (Diamond.quotientIdealCoefficients P) hx
  · intro hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨(RVBoundedGrading.coaction P.BT x).coeff k,
      (RVBoundedGrading.gradingCoaction P.BT).coefficient_mem x k, ?_⟩
    have hco : ((Diamond.quotientCoaction P).map
        (Ideal.Quotient.mk (relativeAnnularIdeal P) x)).coeff k =
        (Polynomial.monomial k (Ideal.Quotient.mk (relativeAnnularIdeal P) x)).coeff k :=
      congrArg (fun p => p.coeff k) hq
    rw [Polynomial.coeff_monomial_same] at hco
    have hmk : ((Diamond.quotientCoaction P).map
        (Ideal.Quotient.mk (relativeAnnularIdeal P) x)).coeff k =
        Ideal.Quotient.mk (relativeAnnularIdeal P) ((RVBoundedGrading.coaction P.BT x).coeff k) := by
      change ((RVBoundedGrading.coaction P.BT x).map
        (Ideal.Quotient.mk (relativeAnnularIdeal P))).coeff k = _
      exact Polynomial.coeff_map _ k
    exact hmk.symm.trans hco

/-- Identification of `measuredBoundedRVQuotientPiece P k` with `diamond_integral` Section 4's
`RelativeAnnularQuotient.piece P.BT k` under `Diamond.quotientEquivRelativeAnnular P`. -/
theorem mem_measuredBoundedRVQuotientPiece_iff_relativeAnnularQuotient (P : PaperGround M) {k : ℕ}
    {q : MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P} :
    q ∈ measuredBoundedRVQuotientPiece P k ↔
      Diamond.quotientEquivRelativeAnnular P q ∈ RelativeAnnularQuotient.piece P.BT k := by
  rw [measuredBoundedRVQuotientPiece_eq_coactionPiece P k]
  change (Diamond.quotientCoaction P).map q = Polynomial.monomial k q ↔
    (RelativeAnnularQuotient.coaction P.BT).map (Diamond.quotientEquivRelativeAnnular P q) =
      Polynomial.monomial k (Diamond.quotientEquivRelativeAnnular P q)
  have hco := RingHom.congr_fun (Diamond.quotientEquivRelativeAnnular_coaction P) q
  change ((Diamond.quotientCoaction P).map q).map (Diamond.quotientEquivRelativeAnnular P).toRingHom =
    (RelativeAnnularQuotient.coaction P.BT).map (Diamond.quotientEquivRelativeAnnular P q) at hco
  rw [← hco]
  constructor
  · intro h
    rw [h, Polynomial.map_monomial]
    rfl
  · intro h
    apply Polynomial.ext
    intro n
    apply (Diamond.quotientEquivRelativeAnnular P).injective
    have hc := congrArg (fun p => p.coeff n) h
    rw [Polynomial.coeff_map, Polynomial.coeff_monomial] at hc
    rw [Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn
      simpa using hc
    · simp [hkn] at hc ⊢
      exact hc

/-- The ring homomorphism `K μRV^db[*] / J_var →+* K μVF^◇[*]` induced by the lifting map
`μ𝕃 = muBoundedLiftRing P`, well defined because `ker(μ𝕃) = J_var`
(`muBoundedLiftRing_ker_eq_relativeAnnularIdeal P`). -/
def muBoundedLiftQuotient (P : PaperGround M) :
    MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P →+* DiamondVFRing P :=
  Ideal.Quotient.lift (relativeAnnularIdeal P) (muBoundedLiftRing P)
    (fun _ hx => RingHom.mem_ker.mp ((muBoundedLiftRing_ker_eq_relativeAnnularIdeal P).symm ▸ hx))

@[simp] theorem muBoundedLiftQuotient_mk (P : PaperGround M) (x : MeasuredBoundedRVRing P) :
    muBoundedLiftQuotient P (Ideal.Quotient.mk (relativeAnnularIdeal P) x) =
      muBoundedLiftRing P x :=
  rfl

/-- The induced lifting homomorphism `μ𝕃̄ : K μRV^db[*] / J_var →+* K μVF^◇[*]` preserves degrees. -/
theorem muBoundedLiftQuotient_maps_degree (P : PaperGround M) {k : ℕ}
    {q : MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P}
    (hq : q ∈ measuredBoundedRVQuotientPiece P k) :
    muBoundedLiftQuotient P q ∈ diamondVFGradedPiece P k := by
  rcases hq with ⟨x, hx, rfl⟩
  exact muBoundedLiftRing_maps_degree P hx

/-- Bundled graded ring homomorphism `μ𝕃̄ : K μRV^db[*] / J_var →+*ᵍ K μVF^◇[*]`. -/
def muBoundedLiftQuotientGradedHom (P : PaperGround M) :
    GradedRingHom (measuredBoundedRVQuotientPiece P) (diamondVFGradedPiece P) where
  toRingHom := muBoundedLiftQuotient P
  map_mem := fun hq => muBoundedLiftQuotient_maps_degree P hq

/-- **Theorem 2.6 ([Forey–Yin, Theorem 7.26])**.

The underlying ring isomorphism `K μVF^◇[*] ≃+* K μRV^db[*] / J_var`, inverse to the homomorphism
`muBoundedLiftQuotient P` induced by `μ𝕃 = muBoundedLiftRing P` (`Theorem726.theorem_7_26`). See
`theorem_2_6_diamondGradedIntegral` and `theorem_2_6_diamondGradedIntegralInverse` for the graded
ring homomorphism structure in both directions. -/
def theorem_2_6_diamondIntegral (P : PaperGround M) :
    DiamondVFRing P ≃+* MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P :=
  letI := P.valued
  Theorem726.theorem_7_26 P.G P.h00 P.hc P.hκ P.hs P.hv P.S P.hsmall P.hΓ P.B₀ P.hntB

/-- The inverse of `∫^◇` is literally the ring homomorphism `muBoundedLiftQuotient P` induced by
`μ𝕃 = muBoundedLiftRing P`. -/
theorem theorem_2_6_diamondIntegral_symm_eq_muBoundedLiftQuotient (P : PaperGround M) :
    (theorem_2_6_diamondIntegral P).symm.toRingHom = muBoundedLiftQuotient P :=
  rfl

/-- Right-inverse identity `∫^◇ ∘ μ𝕃̄ = id` on `K μRV^db[*] / J_var`. -/
theorem theorem_2_6_diamondIntegral_comp_muBoundedLiftQuotient (P : PaperGround M) :
    (theorem_2_6_diamondIntegral P).toRingHom.comp (muBoundedLiftQuotient P) =
      RingHom.id (MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P) := by
  ext q
  exact (theorem_2_6_diamondIntegral P).apply_symm_apply q

/-- Left-inverse identity `μ𝕃̄ ∘ ∫^◇ = id` on `K μVF^◇[*]`. -/
theorem theorem_2_6_muBoundedLiftQuotient_comp_diamondIntegral (P : PaperGround M) :
    (muBoundedLiftQuotient P).comp (theorem_2_6_diamondIntegral P).toRingHom =
      RingHom.id (DiamondVFRing P) := by
  ext y
  exact (theorem_2_6_diamondIntegral P).symm_apply_apply y

/-- Compatibility of `∫^◇` with `μ𝕃`: `∫^◇ ∘ μ𝕃 = quotient projection` on `K μRV^db[*]`. -/
theorem theorem_2_6_diamondIntegral_comp_muBoundedLiftRing (P : PaperGround M) :
    (theorem_2_6_diamondIntegral P).toRingHom.comp (muBoundedLiftRing P) =
      Ideal.Quotient.mk (relativeAnnularIdeal P) := by
  ext x
  exact (theorem_2_6_diamondIntegral P).apply_symm_apply
    (Ideal.Quotient.mk (relativeAnnularIdeal P) x)

/-- Pointwise evaluation of `∫^◇` on lifts: `∫^◇(μ𝕃 x) = x mod J_var`. -/
@[simp] theorem theorem_2_6_diamondIntegral_lift (P : PaperGround M)
    (x : MeasuredBoundedRVRing P) :
    theorem_2_6_diamondIntegral P (muBoundedLiftRing P x) =
      Ideal.Quotient.mk (relativeAnnularIdeal P) x :=
  RingHom.congr_fun (theorem_2_6_diamondIntegral_comp_muBoundedLiftRing P) x

/-- **Canonicity of `∫^◇`** (Theorem 2.6).

`∫^◇` is the unique ring homomorphism `K μVF^◇[*] →+* K μRV^db[*] / J_var` satisfying
`f ∘ μ𝕃 = Ideal.Quotient.mk J_var`. -/
theorem theorem_2_6_diamondIntegral_unique (P : PaperGround M)
    (f : DiamondVFRing P →+* MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P)
    (hf : f.comp (muBoundedLiftRing P) = Ideal.Quotient.mk (relativeAnnularIdeal P)) :
    f = (theorem_2_6_diamondIntegral P).toRingHom := by
  ext y
  obtain ⟨x, rfl⟩ := muBoundedLiftRing_surjective P y
  exact (RingHom.congr_fun hf x).trans (theorem_2_6_diamondIntegral_lift P x).symm

/-- **Gradedness of `∫^◇`** (Theorem 2.6).

For every degree `k`, `∫^◇` maps the degree-`k` piece `K μVF^◇[k]` into the degree-`k` piece
`(K μRV^db[*] / J_var)_k`. -/
theorem theorem_2_6_diamondIntegral_maps_degree (P : PaperGround M) {k : ℕ}
    {y : DiamondVFRing P} (hy : y ∈ diamondVFGradedPiece P k) :
    theorem_2_6_diamondIntegral P y ∈ measuredBoundedRVQuotientPiece P k := by
  obtain ⟨x, hx, rfl⟩ := muBoundedLiftRing_surjective_in_degree P k hy
  rw [theorem_2_6_diamondIntegral_lift]
  exact measuredBoundedRVQuotient_mk_mem P hx

/-- Every object `A ∈ μVF^◇[k]` has integral `∫^◇[A]` in the degree-`k` piece
`(K μRV^db[*] / J_var)_k`. -/
theorem theorem_2_6_diamondIntegral_class_mem_degree (P : PaperGround M) {k : ℕ}
    (A : DiamondVFObject P k) :
    theorem_2_6_diamondIntegral P (diamondKVFClass P A) ∈ measuredBoundedRVQuotientPiece P k :=
  theorem_2_6_diamondIntegral_maps_degree P (diamondVFRingClass_mem_gradedPiece P A)

/-- **Theorem 2.6** (bundled graded ring homomorphism).

Bundles `theorem_2_6_diamondIntegral P` with `theorem_2_6_diamondIntegral_maps_degree P` as a
`GradedRingHom` from `diamondVFGradedPiece P` to `measuredBoundedRVQuotientPiece P`. -/
def theorem_2_6_diamondGradedIntegral (P : PaperGround M) :
    GradedRingHom (diamondVFGradedPiece P) (measuredBoundedRVQuotientPiece P) where
  toRingHom := (theorem_2_6_diamondIntegral P).toRingHom
  map_mem := fun hy => theorem_2_6_diamondIntegral_maps_degree P hy

/-- The graded inverse `(∫^◇)⁻¹ = μ𝕃̄ : K μRV^db[*] / J_var →+*ᵍ K μVF^◇[*]`. -/
def theorem_2_6_diamondGradedIntegralInverse (P : PaperGround M) :
    GradedRingHom (measuredBoundedRVQuotientPiece P) (diamondVFGradedPiece P) :=
  muBoundedLiftQuotientGradedHom P

/-- Left-inverse identity `(∫^◇)⁻¹ ∘ ∫^◇ = id` as graded ring homomorphisms. -/
theorem theorem_2_6_diamondGradedIntegral_inverse_comp (P : PaperGround M) :
    (theorem_2_6_diamondGradedIntegralInverse P).comp (theorem_2_6_diamondGradedIntegral P) =
      GradedRingHom.id (diamondVFGradedPiece P) :=
  GradedRingHom.toRingHom_injective (theorem_2_6_muBoundedLiftQuotient_comp_diamondIntegral P)

/-- Right-inverse identity `∫^◇ ∘ (∫^◇)⁻¹ = id` as graded ring homomorphisms. -/
theorem theorem_2_6_diamondGradedIntegral_comp_inverse (P : PaperGround M) :
    (theorem_2_6_diamondGradedIntegral P).comp (theorem_2_6_diamondGradedIntegralInverse P) =
      GradedRingHom.id (measuredBoundedRVQuotientPiece P) :=
  GradedRingHom.toRingHom_injective (theorem_2_6_diamondIntegral_comp_muBoundedLiftQuotient P)

/-- Homogeneous pieces correspond bijectively under `∫^◇`:
`∫^◇(K μVF^◇[k]) = (K μRV^db[*] / J_var)_k`. -/
theorem theorem_2_6_diamondIntegral_map_piece (P : PaperGround M) (k : ℕ) :
    (diamondVFGradedPiece P k).map (theorem_2_6_diamondIntegral P).toAddMonoidHom =
      measuredBoundedRVQuotientPiece P k := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact theorem_2_6_diamondIntegral_maps_degree P hy
  · intro hq
    refine ⟨muBoundedLiftQuotient P q, muBoundedLiftQuotient_maps_degree P hq, ?_⟩
    exact (theorem_2_6_diamondIntegral P).apply_symm_apply q

/-- Exact degree preservation: `∫^◇(y)` has degree `k` iff `y` has degree `k`. -/
theorem theorem_2_6_diamondIntegral_mem_iff (P : PaperGround M) {k : ℕ} {y : DiamondVFRing P} :
    theorem_2_6_diamondIntegral P y ∈ measuredBoundedRVQuotientPiece P k ↔
      y ∈ diamondVFGradedPiece P k := by
  refine ⟨fun hy => ?_, theorem_2_6_diamondIntegral_maps_degree P⟩
  have h := muBoundedLiftQuotient_maps_degree P hy
  change (theorem_2_6_diamondIntegral P).symm (theorem_2_6_diamondIntegral P y) ∈ _ at h
  rwa [RingEquiv.symm_apply_apply] at h

/-- Compatibility of `∫^◇` with taking degree-`k` homogeneous components (`DirectSum.decompose`). -/
theorem theorem_2_6_diamondIntegral_decompose (P : PaperGround M) (y : DiamondVFRing P) (k : ℕ) :
    theorem_2_6_diamondIntegral P
        (DirectSum.decompose (diamondVFGradedPiece P) y k : DiamondVFRing P) =
      (DirectSum.decompose (measuredBoundedRVQuotientPiece P)
        (theorem_2_6_diamondIntegral P y) k :
        MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P) :=
  GradedRingHom.map_directSumDecompose (diamondVFGradedPiece P)
    (measuredBoundedRVQuotientPiece P) (theorem_2_6_diamondGradedIntegral P)

/-- Identification of `theorem_2_6_diamondIntegral P` with `Theorem726.theorem_7_26_graded` via the
ideal-equality isomorphism `Diamond.quotientEquivRelativeAnnular P`. -/
theorem theorem_2_6_diamondIntegral_trans_quotientEquiv (P : PaperGround M) :
    letI := P.valued
    (theorem_2_6_diamondIntegral P).trans (Diamond.quotientEquivRelativeAnnular P) =
      Theorem726.theorem_7_26_graded P.G P.h00 P.hc P.hκ P.hs P.hv P.S P.hsmall P.hΓ P.B₀ P.hntB :=
  rfl

/-! ### Part 2: Images of `J_var` in `(P − 1)` and `(P)`, and the bottom maps of diagram (2.4) -/

/-- The unmeasured forgetful homomorphism `forgetBoundedToOrdinaryRV P : K μRV^db[*] →+* K RV[*]`
kills `J_var = relativeAnnularIdeal P` (`RelativeAnnularGenerators.manuscriptIdeal_le_forget_kernel`). -/
theorem relativeAnnularIdeal_le_ker_forgetBoundedToOrdinaryRV (P : PaperGround M) :
    relativeAnnularIdeal P ≤ RingHom.ker (forgetBoundedToOrdinaryRV P) := by
  intro x hx
  have h0 : RVOrdinaryMaps.boundedForget P.BT x = 0 :=
    RelativeAnnularGenerators.manuscriptIdeal_le_forget_kernel hx
  change Section3RVRingEquivalences.ordinary P.hc P.B_Γ
      (Radius.ordinaryChartBTToBGamma P (RVOrdinaryMaps.boundedForget P.BT x)) = 0
  rw [h0, map_zero, map_zero]

/-- **Well-definedness of the bottom-left arrow of diagram (2.4)**:
the image of `J_var = relativeAnnularIdeal P` under the forgetful homomorphism
`forgetBoundedToOrdinaryRV P : K μRV^db[*] →+* K RV[*]` lies in `(P − 1) = ispIdeal P`
(in fact it is `0`, by `relativeAnnularIdeal_le_ker_forgetBoundedToOrdinaryRV`). -/
theorem relativeAnnularIdeal_map_le_ispIdeal (P : PaperGround M) :
    Ideal.map (forgetBoundedToOrdinaryRV P) (relativeAnnularIdeal P) ≤ ispIdeal P := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change forgetBoundedToOrdinaryRV P x ∈ ispIdeal P
  rw [relativeAnnularIdeal_le_ker_forgetBoundedToOrdinaryRV P hx]
  exact Submodule.zero_mem _

/-- **Well-definedness of the bottom-right arrow of diagram (2.4)** ([Forey–Yin, Lemma 4.18],
`RelativeAnnularGenerators.manuscriptIdeal_maps_into_p`):
the image of `J_var = relativeAnnularIdeal P` under the forgetful homomorphism
`forgetBoundedToMeasuredRV P : K μRV^db[*] →+* K μRV[*]` lies in `(P) = muIspIdeal P`. -/
theorem relativeAnnularIdeal_map_le_muIspIdeal (P : PaperGround M) :
    Ideal.map (forgetBoundedToMeasuredRV P) (relativeAnnularIdeal P) ≤ muIspIdeal P := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hmem : RVBoundedMaps.forget P.BT x ∈
      Ideal.span ({RVMeasuredSpecialClasses.pClass P.BT} : Set (RVChartRing.Ring P.BT)) :=
    RelativeAnnularGenerators.manuscriptIdeal_maps_into_p hx
  let ψ : RVChartRing.Ring P.BT →+* GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ :=
    (Section3RVRingEquivalences.measured P.hc P.B_Γ).toRingHom.comp (Radius.measuredChartBTToBGamma P)
  have himg : ψ (RVBoundedMaps.forget P.BT x) ∈
      Ideal.map ψ (Ideal.span ({RVMeasuredSpecialClasses.pClass P.BT} : Set (RVChartRing.Ring P.BT))) :=
    Ideal.mem_map_of_mem ψ hmem
  rw [Ideal.map_span, Set.image_singleton] at himg
  have hp : ψ (RVMeasuredSpecialClasses.pClass P.BT) = muRVPrincipalP P := by
    change Section3RVRingEquivalences.measured P.hc P.B_Γ
        (Radius.measuredChartBTToBGamma P (RVMeasuredSpecialClasses.pClass P.BT)) = muRVPrincipalP P
    rw [Radius.measuredChartBTToBGamma_pClass, Radius.measuredEquiv_pClass]
  rwa [hp] at himg

/-- **Bottom-left arrow of diagram (2.4)**:
the induced ring homomorphism `K μRV^db[*] / J_var →+* K RV[*] / (P − 1)` obtained from
`forgetBoundedToOrdinaryRV P`, well defined by `relativeAnnularIdeal_map_le_ispIdeal`. -/
def diamondRVQuotientToOrdinary (P : PaperGround M) :
    MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P →+*
      GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P :=
  Ideal.Quotient.lift (relativeAnnularIdeal P)
    ((Ideal.Quotient.mk (ispIdeal P)).comp (forgetBoundedToOrdinaryRV P))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (relativeAnnularIdeal_map_le_ispIdeal P (Ideal.mem_map_of_mem _ hx)))

@[simp] theorem diamondRVQuotientToOrdinary_mk (P : PaperGround M) (x : MeasuredBoundedRVRing P) :
    diamondRVQuotientToOrdinary P (Ideal.Quotient.mk (relativeAnnularIdeal P) x) =
      Ideal.Quotient.mk (ispIdeal P) (forgetBoundedToOrdinaryRV P x) :=
  rfl

/-- **Bottom-right arrow of diagram (2.4)**:
the induced ring homomorphism `K μRV^db[*] / J_var →+* K μRV[*] / (P)` obtained from
`forgetBoundedToMeasuredRV P`, well defined by `relativeAnnularIdeal_map_le_muIspIdeal`. -/
def diamondRVQuotientToMeasured (P : PaperGround M) :
    MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P →+*
      GammaGroundMeasuredRVGrothendieckRing P.hc P.B_Γ ⧸ muIspIdeal P :=
  Ideal.Quotient.lift (relativeAnnularIdeal P)
    ((Ideal.Quotient.mk (muIspIdeal P)).comp (forgetBoundedToMeasuredRV P))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (relativeAnnularIdeal_map_le_muIspIdeal P (Ideal.mem_map_of_mem _ hx)))

@[simp] theorem diamondRVQuotientToMeasured_mk (P : PaperGround M) (x : MeasuredBoundedRVRing P) :
    diamondRVQuotientToMeasured P (Ideal.Quotient.mk (relativeAnnularIdeal P) x) =
      Ideal.Quotient.mk (muIspIdeal P) (forgetBoundedToMeasuredRV P x) :=
  rfl

/-- `forgetBoundedToMeasuredRV P : K μRV^db[*] →+* K μRV[*]` preserves degrees. -/
theorem forgetBoundedToMeasuredRV_maps_degree (P : PaperGround M) {k : ℕ}
    {x : MeasuredBoundedRVRing P} (hx : x ∈ measuredBoundedRVGradedPiece P k) :
    forgetBoundedToMeasuredRV P x ∈ gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ k :=
  Diamond.measuredEquiv_mem P
    (Diamond.measuredChartBTToBGamma_mem P (RVBoundedMaps.forget_mem P.BT hx))

/-- The bottom-right arrow `K μRV^db[*] / J_var →+* K μRV[*] / (P)` of diagram (2.4) preserves
degrees. -/
theorem diamondRVQuotientToMeasured_maps_degree (P : PaperGround M) {k : ℕ}
    {q : MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P}
    (hq : q ∈ measuredBoundedRVQuotientPiece P k) :
    diamondRVQuotientToMeasured P q ∈ gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ k := by
  rcases hq with ⟨x, hx, rfl⟩
  exact QuotientGrading.mk_mem (forgetBoundedToMeasuredRV_maps_degree P hx)

/-- The bottom-right arrow `K μRV^db[*] / J_var →+*ᵍ K μRV[*] / (P)` as a graded ring homomorphism. -/
def diamondRVQuotientToMeasuredGraded (P : PaperGround M) :
    GradedRingHom (measuredBoundedRVQuotientPiece P)
      (gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ) where
  toRingHom := diamondRVQuotientToMeasured P
  map_mem := fun hq => diamondRVQuotientToMeasured_maps_degree P hq

namespace Diamond

/-- Identification of the bottom-left arrow `diamondRVQuotientToOrdinary P` with
`Corollary727.bottomLeft P.context` under `ordinaryPQuotientEquiv P`. -/
theorem ordinaryPQuotientEquiv_comp_bottomLeft (P : PaperGround M) :
    (ordinaryPQuotientEquiv P).toRingHom.comp (Corollary727.bottomLeft P.context) =
      diamondRVQuotientToOrdinary P := by
  apply Ideal.Quotient.ringHom_ext
  apply RVBoundedGrading.hom_ext P.BT
  intro k a
  change ordinaryPQuotientEquiv P
      (Corollary727.bottomLeft P.context
        (Ideal.Quotient.mk (RelativeAnnularGenerators.manuscriptIdeal (LiftClasses.BT P.context.real))
          (RVBoundedRing.objectClass a))) =
    diamondRVQuotientToOrdinary P
      (Ideal.Quotient.mk (relativeAnnularIdeal P) (RVBoundedRing.objectClass a))
  rw [Corollary727.bottomLeft_mk, ordinaryPQuotientEquiv_quotient, diamondRVQuotientToOrdinary_mk]
  change Ideal.Quotient.mk (ispIdeal P)
      (Section3RVRingEquivalences.ordinary P.hc P.B_Γ
        (RVOrdinaryRing.objectClass (BaseExtension.chartExt (Corollary727.transfer P.context) a.toChart))) =
    Ideal.Quotient.mk (ispIdeal P)
      (Section3RVRingEquivalences.ordinary P.hc P.B_Γ
        (Radius.ordinaryChartBTToBGamma P (RVOrdinaryMaps.boundedForget P.BT (RVBoundedRing.objectClass a))))
  rw [RVOrdinaryMaps.boundedForget_class, ordinaryChartBTToBGamma_objectClass,
    chartBTToBGamma_eq_chartExt]

/-- Identification of the bottom-right arrow `diamondRVQuotientToMeasured P` with
`Corollary727.bottomRight P.context P.hc`. -/
theorem diamondRVQuotientToMeasured_eq_bottomRight (P : PaperGround M) :
    diamondRVQuotientToMeasured P = Corollary727.bottomRight P.context P.hc := by
  apply Ideal.Quotient.ringHom_ext
  apply RVBoundedGrading.hom_ext P.BT
  intro k a
  change diamondRVQuotientToMeasured P
      (Ideal.Quotient.mk (relativeAnnularIdeal P) (RVBoundedRing.objectClass a)) =
    Corollary727.bottomRight P.context P.hc
      (Ideal.Quotient.mk (RelativeAnnularGenerators.manuscriptIdeal (LiftClasses.BT P.context.real))
        (RVBoundedRing.objectClass a))
  rw [diamondRVQuotientToMeasured_mk, Corollary727.bottomRight_mk]
  change Ideal.Quotient.mk (muIspIdeal P)
      (Section3RVRingEquivalences.measured P.hc P.B_Γ
        (Radius.measuredChartBTToBGamma P (RVBoundedMaps.forget P.BT (RVBoundedRing.objectClass a)))) =
    Ideal.Quotient.mk (muIspIdeal P)
      (Section3RVClassCuts.measuredClass
        (Section3MeasuredRVChartBridge.native P.hc
          (BaseExtension.chartExt (Corollary727.transfer P.context) a.toChart)))
  rw [RVBoundedMaps.forget_class, Radius.measuredChartBTToBGamma_objectClass,
    Section3RVRingEquivalences.measured_class, chartBTToBGamma_eq_chartExt]

end Diamond

/-! ### Part 3: Top-right arrow `K μVF^◇[*] → K μVF[*]` and commutativity of diagram (2.4) -/

/-- **Top-right arrow of diagram (2.4)**:
the ring homomorphism `K μVF^◇[*] →+* K μVF[*]` (`Corollary727Rings.topRight`) induced by the
subcategory inclusion `μVF^◇ ⊆ μVF` (`diamondToMuVF`). -/
def forgetDiamondToMuVF (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    DiamondVFRing P →+* RingCompletion (GammaGroundMeasuredVFDirectSum P.context P.hc P.hv) := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  exact Corollary727Rings.topRight P.G P.context P.hc P.hv P.hΓ P.B₀ P.hntB

/-- Action of `forgetDiamondToMuVF P : K μVF^◇[*] →+* K μVF[*]` on object classes:
sends `[A]` to `[diamondToMuVF P A]`. -/
theorem forgetDiamondToMuVF_class (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    forgetDiamondToMuVF P (diamondKVFClass P A) =
      of (gammaGroundMeasuredVFDirectSumClass (hv := P.hv) (diamondToMuVF P A)) := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  exact Corollary727Rings.topRight_ringClass P.G P.context P.hc P.hv P.hΓ P.B₀ P.hntB A

/-- **Theorem 2.6, left square of diagram (2.4) ([Forey–Yin, Corollary 7.27])**.

Left square as an equality of ring homomorphisms `K μVF^◇[*] →+* K RV[*] / (P − 1)`:
`∫ ∘ forgetDiamondToVF = diamondRVQuotientToOrdinary ∘ ∫^◇`. -/
theorem theorem_2_6_diagram_left (P : PaperGround M) :
    (theorem_2_4_vfIntegral P).toRingHom.comp (forgetDiamondToVF P) =
      (diamondRVQuotientToOrdinary P).comp (theorem_2_6_diamondIntegral P).toRingHom := by
  letI := P.valued
  have h727 := Corollary727Rings.corollary_7_27_left_ring P.G P.context P.hc P.hv P.hΓ P.B₀ P.hntB
    (completed18GroundLiftInput P.context P.hc)
  have hcomp := congrArg (fun φ => (Diamond.ordinaryPQuotientEquiv P).toRingHom.comp φ) h727
  simp only [← RingHom.comp_assoc] at hcomp
  rw [Diamond.ordinaryPQuotientEquiv_comp_nativeVFChartIntegral P,
    Diamond.ordinaryPQuotientEquiv_comp_bottomLeft P] at hcomp
  exact hcomp

/-- **Theorem 2.6, right square of diagram (2.4) ([Forey–Yin, Corollary 7.27])**.

Right square as an equality of ring homomorphisms `K μVF^◇[*] →+* K μRV[*] / (P)`:
`∫^μ ∘ forgetDiamondToMuVF = diamondRVQuotientToMeasured ∘ ∫^◇`. -/
theorem theorem_2_6_diagram_right (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    (theorem_2_4_muVFIntegral P).toRingHom.comp (forgetDiamondToMuVF P) =
      (diamondRVQuotientToMeasured P).comp (theorem_2_6_diamondIntegral P).toRingHom := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  rw [Diamond.diamondRVQuotientToMeasured_eq_bottomRight P]
  exact Corollary727Rings.corollary_7_27_right_ring P.G P.context P.hc P.hv P.hΓ P.B₀ P.hntB

/-- **Theorem 2.6, diagram (2.4) ([Forey–Yin, Corollary 7.27])**.

Both squares of diagram (2.4) commute as equalities of ring homomorphisms. -/
theorem theorem_2_6_diagram (P : PaperGround M) :
    (theorem_2_4_vfIntegral P).toRingHom.comp (forgetDiamondToVF P) =
        (diamondRVQuotientToOrdinary P).comp (theorem_2_6_diamondIntegral P).toRingHom ∧
      (letI := P.valued
       letI := P.charZero
       letI := theorem_2_4_muVFSemiring P
       (theorem_2_4_muVFIntegral P).toRingHom.comp (forgetDiamondToMuVF P) =
        (diamondRVQuotientToMeasured P).comp (theorem_2_6_diamondIntegral P).toRingHom) :=
  ⟨theorem_2_6_diagram_left P, theorem_2_6_diagram_right P⟩

/-- The top-right arrow `forgetDiamondToMuVF P : K μVF^◇[*] →+* K μVF[*]` preserves degrees. -/
theorem forgetDiamondToMuVF_maps_degree (P : PaperGround M) {k : ℕ} {y : DiamondVFRing P}
    (hy : y ∈ diamondVFGradedPiece P k) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    forgetDiamondToMuVF P y ∈ gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv k := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  rw [← gammaGroundMeasuredGradedRingIntegral_mem_iff
    (completedGammaGroundMeasuredLiftInput P.context P.hc P.hv)
    (completedGammaGroundDegreeMeasuredLiftInput P.context P.hc P.hv)]
  have hsq := RingHom.congr_fun (theorem_2_6_diagram_right P) y
  change theorem_2_4_muVFIntegral P (forgetDiamondToMuVF P y) =
    diamondRVQuotientToMeasured P (theorem_2_6_diamondIntegral P y) at hsq
  change theorem_2_4_muVFIntegral P (forgetDiamondToMuVF P y) ∈ _
  rw [hsq]
  exact diamondRVQuotientToMeasured_maps_degree P (theorem_2_6_diamondIntegral_maps_degree P hy)

/-- The top-right arrow `K μVF^◇[*] →+*ᵍ K μVF[*]` as a graded ring homomorphism. -/
def forgetDiamondToMuVFGraded (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    GradedRingHom (diamondVFGradedPiece P)
      (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv) := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  exact
    { toRingHom := forgetDiamondToMuVF P
      map_mem := fun hy => forgetDiamondToMuVF_maps_degree P hy }

/-- **Theorem 2.6, right square of diagram (2.4) in graded form**:
the right square commutes as an equality of graded ring homomorphisms
`K μVF^◇[*] →+*ᵍ K μRV[*] / (P)`. -/
theorem theorem_2_6_diagram_right_graded (P : PaperGround M) :
    letI := P.valued
    letI := P.charZero
    letI := theorem_2_4_muVFSemiring P
    (theorem_2_4_muVFGradedIntegral P).comp (forgetDiamondToMuVFGraded P) =
      (diamondRVQuotientToMeasuredGraded P).comp (theorem_2_6_diamondGradedIntegral P) := by
  letI := P.valued
  letI := P.charZero
  letI := theorem_2_4_muVFSemiring P
  exact GradedRingHom.toRingHom_injective (theorem_2_6_diagram_right P)

end MotivicMilnor.Section2
