import MilnorSection4.HLComparison
import MilnorSection4.Remark49Maps
import MilnorSection3.Theta.Volumes

/-! The residue arrow of equation (4.1) computes the Euler characteristic of the
real Kummer image, also after inverting the affine-line class. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

open ComplexResidue Semialgebraic

private abbrev O := realPuiseuxValuationRing

private theorem realRVToAmbient_realResiduePoint (x : ℝ) :
    realRVToAmbient (realResiduePoint x) =
      ResiduePurity.residueRV (ambientRealResidueHom remark49Ambient x) := by
  have hrv : realResiduePoint x = rv O (realToRealPuiseux x) := by
    change residueRV O (realPuiseuxResidueEquiv.symm x) = _
    by_cases hx : x = 0
    · subst x
      simp
    rw [realPuiseuxResidueEquiv_symm_eq_residue, residueRV_residue_of_ne_zero]
    rw [← realPuiseuxResidueEquiv_symm_eq_residue]
    exact (map_ne_zero realPuiseuxResidueEquiv.symm).mpr hx
  rw [hrv, realRVToAmbient_rv]
  change CanonicalRV.encodedRv (realVFToAmbient (realToRealPuiseux x)) =
    ResiduePurity.residueRV (ambientComplexResidueHom remark49Ambient (Complex.ofRealHom x))
  rw [residueRV_ambientComplexResidueHom]
  change CanonicalRV.encodedRv (ambientComplexPuiseuxHom remark49Ambient
    (realPuiseuxToComplexPuiseux (puiseuxConstant (k := ℝ) x))) = _
  rw [realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_constant]
  rfl

private def kummerScale (N : ℕ+) (j : ℤ) : RealPuiseuxRV0 :=
  rv O (puiseuxRoot (k := ℝ) N ^ j)

private theorem kummerScale_ne_zero (N : ℕ+) (j : ℤ) : kummerScale N j ≠ 0 :=
  (rv_eq_zero_iff O).not.mpr (zpow_ne_zero _ (puiseuxRoot_ne_zero N))

private theorem realRVToAmbient_kummerScale (N : ℕ+) (j : ℤ) :
    realRVToAmbient (kummerScale N j) = (realPosKummerRoot N).val ^ j := by
  rw [kummerScale, realRVToAmbient_rv]
  change RVOperations.rvHom (realVFToAmbient (puiseuxRoot (k := ℝ) N ^ j)) = _
  rw [map_zpow₀, map_zpow₀]
  rfl

private theorem kummerTrace_div_image {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : Set (Fin n → CanonicalRV.RVSort remark49Ambient.N))
    (hD : D ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    (fun s => s / (kummerScale N ∘ a)) '' realTraceRVSet D =
      realResidueCarrier (kummerCoordRealImage N a D) := by
  have hscale (x : Fin n → ℝ) (i : Fin n) :
      realRVToAmbient (kummerScale N (a i) * realResiduePoint (x i)) =
        ((kummerCoordPuREquivReal N a).symm x).val i := by
    rw [realRVToAmbient_mul, realRVToAmbient_kummerScale, realRVToAmbient_realResiduePoint,
      kummerCoordPuREquivReal_symm_apply]
  have hdivide (x : ℝ) (i : Fin n) :
      kummerScale N (a i) * realResiduePoint x / kummerScale N (a i) = realResiduePoint x :=
    (div_eq_iff (G₀ := RealPuiseuxRV0) (kummerScale_ne_zero N (a i))).mpr
      (mul_comm (kummerScale N (a i)) (realResiduePoint x))
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    let u : puRPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
      ⟨realRVToAmbient ∘ r, hD hr, (mem_realPuiseuxRVPoints_iff _).mpr ⟨r, rfl⟩⟩
    let x := kummerCoordPuREquivReal N a u
    refine ⟨x, ?_, ?_⟩
    · rw [kummerCoordRealImage_eq_image_puR]
      exact ⟨u, hr, rfl⟩
    · funext i
      have he : kummerScale N (a i) * realResiduePoint (x i) = r i := by
        apply realRVToAmbient_injective
        rw [hscale, show x = kummerCoordPuREquivReal N a u from rfl,
          Equiv.symm_apply_apply]
        rfl
      change realResiduePoint (x i) = r i / kummerScale N (a i)
      rw [← he, hdivide]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => kummerScale N (a i) * realResiduePoint (x i), ?_, ?_⟩
    · change (fun i => realRVToAmbient (kummerScale N (a i) * realResiduePoint (x i))) ∈ D
      simp only [hscale, kummerCoordPuREquivReal_symm_apply]
      exact (mem_kummerCoordRealImage_iff N a D x).mp hx
    · funext i
      exact hdivide (x i) i

private theorem traceClass_eq_realResidueInclusion {k : ℕ}
    (U : GammaGroundRESObject remark49Ground.hc remark49Ground.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hU : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    Lemma422Tubes.ungradedClass (traceRESObjToTRES (M₀.resTraceObj U)).obj
      (traceRESObjToTRES (M₀.resTraceObj U)).isResidue =
      realResidueInclusion (KDef.clsSet (kummerCoordRealImage N a U.obj.domain.carrier)
        (IsSemialgebraic.of_isAlgConstructible
          (kummerCoordRealImage_isAlgConstructible N a U.obj.domain))) := by
  let T := traceRESObjToTRES (M₀.resTraceObj U)
  have hcarrier : T.obj.carrier = realTraceRVSet U.obj.domain.carrier := by
    ext s
    change (realRVToAmbient ∘ s ∈ M₀.toTraceSubstructure.rvTrace U.obj.domain.carrier) ↔
      realRVToAmbient ∘ s ∈ U.obj.domain.carrier
    exact ⟨fun h => h.1, fun h => ⟨h, (mem_realPuiseuxRVPoints_iff _).mpr ⟨s, rfl⟩⟩⟩
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ : LinearOrder (Residue O) :=
    residueLinearOrder O realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue O) := standardStructure (Residue O)
  have he := divide_fiber_equivalent (J := orderedFieldLanguage) O
    realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase
    T.obj.carrier T.obj.definable (kummerScale N ∘ a) (fun _ => Set.mem_univ _)
    (fun i => kummerScale_ne_zero N (a i))
  have himage : (fun s => s / (kummerScale N ∘ a)) '' T.obj.carrier =
      realResidueCarrier (kummerCoordRealImage N a U.obj.domain.carrier) := by
    rw [hcarrier]
    exact kummerTrace_div_image N a _ hU
  have htransport := congrArg (RVDefinablyEquivalent realPuiseuxTCVFStructure
    realPuiseuxOrdFullBase.carrier T.obj.carrier) himage
  rw [realResidueInclusion_clsSet, Lemma422Tubes.ungradedClass_eq_single]
  exact realResidueClass_eq T.obj.definable _ T.isResidue _ (htransport.mp he)

private theorem euler_trace_frame (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (eK : KTRES ≃+* ℤ) {k : ℕ}
    (U : GammaGroundRESObject remark49Ground.hc remark49Ground.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hU : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    let x := reducedRESTraceQuotient M₀ (reducedRESClass remark49Ground U)
    kRVarEuler hcell heuler (ThetaPuR x) = eK (reducedRESTraceToTRES x) := by
  have htrace := RingHom.congr_fun reducedRESToTRES_comp_resToReducedRES
    (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass U))
  change reducedRESToTRES (reducedRESClass remark49Ground U) =
    forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀ _)) at htrace
  rw [resTraceRingHom_of, resTraceHom_class, traceRESToTRES_class] at htrace
  change kRVarEuler hcell heuler
      (ThetaPuR (reducedRESTraceQuotient M₀ (reducedRESClass remark49Ground U))) =
    eK (reducedRESToTRES (reducedRESClass remark49Ground U))
  rw [(ThetaPuR_frame U N a hU).1, kRVarEuler_realConstructibleClass, htrace]
  change _ = eK (Lemma422Tubes.ungradedClass (traceRESObjToTRES (M₀.resTraceObj U)).obj
    (traceRESObjToTRES (M₀.resTraceObj U)).isResidue)
  rw [traceClass_eq_realResidueInclusion U N a hU]
  exact (RingHom.congr_fun
    (ominimalEuler_unique hcell heuler ℝ (eK.toRingHom.comp realResidueInclusion)) _).symm

/-- Taking the real-point Euler characteristic after trace realization gives the residue arrow
of equation (4.1) under the identification of the target residue ring with the integers. -/
theorem kRVarEuler_comp_ThetaPuR (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (eK : KTRES ≃+* ℤ) :
    (kRVarEuler hcell heuler).comp ThetaPuR = eK.toRingHom.comp reducedRESTraceToTRES := by
  apply Ideal.Quotient.ringHom_ext (I := reducedRESTraceIdeal M₀)
  let q := reducedRESTraceQuotient M₀
  let f := ((kRVarEuler hcell heuler).comp ThetaPuR).comp q
  let g := (eK.toRingHom.comp reducedRESTraceToTRES).comp q
  change f = g
  apply reducedRESRing_hom_ext remark49Ground.B_Γ
  intro k C
  let U := Section3RVChartBridge.nativeRES remark49Ground.hc C
  have hC : reducedRESClass remark49Ground U = nativeRESChartClass C := by
    rw [reducedRESClass_eq_chart]
    change RESDimensionFreeReduction.quotient _ (nativeUngradedClass _ U) = _
    rw [nativeUngradedClass_nativeRES]
    rfl
  change f (nativeRESChartClass C) = g (nativeRESChartClass C)
  rw [← hC]
  obtain ⟨I, hfinI, N, a, pieces, hval, hdisj, hcov⟩ :=
    res_finite_disjoint_union_valueLineProducts_commonLevel closedRealLaurentKummerGround U
  let _ := hfinI
  have hdom (i : I) : (pieces i).carrier ⊆ U.obj.domain.carrier := fun u hu => by
    rw [hcov]
    exact Set.mem_iUnion.mpr ⟨i, hu⟩
  rw [Theta.ThetaPuR.reducedRESClass_finite_partition remark49Ground U pieces hdom hdisj
    (fun u => by rw [hcov, Set.mem_iUnion]), map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => euler_trace_frame hcell heuler eK _ N (a i) (hval i)

/-- The two localizations of the real variety ring at its affine-line class are canonically
identified by the identity on real variety classes. -/
def krVarAffineLocEquiv : KRVarAffineLoc ≃+* RealAffineLocalization :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers krVarAffineClass)
    (T := Submonoid.powers realAffineClass) KRVarAffineLoc RealAffineLocalization
    (RingEquiv.refl KRVar) (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers Xi_dihedralAffineClass)

/-- After inverting the affine-line class, trace realization followed by Euler characteristic
still agrees with the residue arrow of equation (4.1). -/
theorem kRVarEulerLoc_comp_ThetaPuRAffineLoc (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (eK : KTRES ≃+* ℤ) :
    (kRVarEulerLoc hcell heuler).comp (krVarAffineLocEquiv.toRingHom.comp ThetaPuRAffineLoc) =
      eK.toRingHom.comp reducedRESTraceAffineLocToTRES := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (reducedRESTraceAffineClass M₀))
  apply RingHom.ext
  intro x
  change kRVarEulerLoc hcell heuler (krVarAffineLocEquiv (ThetaPuRAffineLoc
      (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀) x))) =
    eK (reducedRESTraceAffineLocToTRES (algebraMap _ _ x))
  have hTheta : ThetaPuRAffineLoc
      (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀) x) =
      algebraMap KRVar KRVarAffineLoc (ThetaPuR x) :=
    ThetaPuRAffineLocAmbient_algebraMap remark49Ambient x
  rw [hTheta, krVarAffineLocEquiv, IsLocalization.ringEquivOfRingEquiv_eq, kRVarEulerLoc_algebraMap,
    reducedRESTraceAffineLocToTRES_algebraMap]
  exact RingHom.congr_fun (kRVarEuler_comp_ThetaPuR hcell heuler eK) x

/-- The localized Euler map agrees with the residue arrow on original trace classes and sends
the inverse affine-line class to `-1`. -/
theorem kRVarEulerLoc_comp_ThetaPuRAffineLoc_on_classes (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (eK : KTRES ≃+* ℤ) :
    let f := (kRVarEulerLoc hcell heuler).comp
      (krVarAffineLocEquiv.toRingHom.comp ThetaPuRAffineLoc)
    f.comp (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀)) =
      eK.toRingHom.comp reducedRESTraceToTRES ∧ f (reducedRESTraceAffineInv M₀) = -1 := by
  dsimp only
  rw [kRVarEulerLoc_comp_ThetaPuRAffineLoc hcell heuler eK]
  constructor
  · apply RingHom.ext
    intro x
    exact congrArg eK (reducedRESTraceAffineLocToTRES_algebraMap x)
  · change eK.toRingHom (reducedRESTraceAffineLocToTRES (reducedRESTraceAffineInv M₀)) = -1
    rw [reducedRESTraceAffineLocToTRES_inv, RingHom.map_neg eK.toRingHom,
      RingHom.map_one eK.toRingHom]

end MotivicMilnor.Section4
