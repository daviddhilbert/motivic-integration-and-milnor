import MilnorSection4.ComplexResidue
import MilnorSection4.Lemma422Generators
import MilnorSection4.Lemma422ResidueComparison
import MilnorSection4.Lemma422Polar

/-! The complex Euler characteristic and its comparison on lift generators. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open DiamondIntegral.Section3
open MotivicMilnor.Section2
open Algebra.GrothendieckAddGroup
open scoped TensorProduct

namespace MotivicMilnor.Section4

open Lemma422

private abbrev P := closedPuiseuxPaperGround

/-- The complex Euler characteristic obtained from integration and the bounded residue retraction. -/
def chiComplex (eK : KTRES ≃+* ℤ) : ComplexVF →+* ℤ :=
  eK.toRingHom.comp (D_RES.comp
    ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom))

namespace Lemma422

/-- The geometric residue retraction followed by the localized complex residue characteristic. -/
def chiComplexGeometric (eK : KTRES ≃+* ℤ) : ComplexVF →+* ℤ :=
  (D_RES_affineLoc eK).comp
    ((retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom)

private abbrev residueClass {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) :=
  Retraction.resToReducedRES P (of (gammaGroundRESDirectSumClass A))

private theorem affine_inverse (eK : KTRES ≃+* ℤ) :
    D_RES_affineLoc eK (Retraction.reducedRESAffineInv P) = 1 := by
  have h := congrArg (D_RES_affineLoc eK) (Retraction.reducedRESAffineClass_mul_inv P)
  rw [map_mul, map_one, D_RES_affineLoc_algebraMap, D_RES_affine, one_mul] at h
  exact h

/-- A positive-degree value-group factor makes both residue retractions vanish after
taking the complex residue Euler characteristic. In degree zero the point contributes the
residue characteristic and the empty piece contributes zero. -/
theorem complexRetractions_lift {k l : ℕ} (eK : KTRES ≃+* ℤ)
    (A : GammaGroundRESObject P.hc P.B_Γ k) (D : GammaGroundGammaPiece P.hc P.B_Γ l) :
    let x := liftClass (A.obj.product (GammaGroundGammaObject.single D).rvLift)
    let z := if l = 0 ∧ D.carrier.Nonempty then eK (D_RES (residueClass A)) else 0
    chiComplex eK x = z ∧ chiComplexGeometric eK x = z := by
  dsimp only
  let G := GammaGroundGammaObject.single D
  have hint : theorem_2_4_vfIntegral P (liftClass (A.obj.product G.rvLift)) =
      Ideal.Quotient.mk (ispIdeal P) (psiGroup P
        (of (gammaGroundRESDirectSumClass A) ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
          of (gammaGroundGammaSemiringClass G))) := by
    rw [psiGroup_apply_generators]
    exact theorem_2_4_vfIntegral_lift_class P _
  have hb : chiComplex eK (liftClass (A.obj.product G.rvLift)) =
      chiB P (of (gammaGroundGammaSemiringClass G)) *
        eK (D_RES (residueClass A)) * (0 : ℤ) ^ l := by
    change eK (D_RES (retractionBOnQuotient P
      (theorem_2_4_vfIntegral P (liftClass (A.obj.product G.rvLift))))) = _
    rw [hint, retractionBOnQuotient_mk, Retraction.retractionB_psiGroup_objects]
    simp only [map_mul, map_pow, map_intCast, Int.cast_id, D_RES_torus]
  have hg : chiComplexGeometric eK (liftClass (A.obj.product G.rvLift)) =
      chiG P (of (gammaGroundGammaSemiringClass G)) *
        eK (D_RES (residueClass A)) * (0 : ℤ) ^ l := by
    change D_RES_affineLoc eK (retractionGOnQuotient P
      (theorem_2_4_vfIntegral P (liftClass (A.obj.product G.rvLift)))) = _
    rw [hint, retractionGOnQuotient_mk, Retraction.retractionG_psiGroup_objects]
    simp only [map_mul, map_pow, map_intCast, Int.cast_id, Retraction.resToReducedRESAffineLoc,
      RingHom.comp_apply, D_RES_affineLoc_algebraMap, D_RES_torus, affine_inverse,
      one_pow, mul_one, residueClass]
  change chiComplex eK (liftClass (A.obj.product G.rvLift)) = _ ∧
    chiComplexGeometric eK (liftClass (A.obj.product G.rvLift)) = _
  rw [hb, hg]
  cases l with
  | zero =>
    by_cases h : D.carrier.Nonempty
    · have hG : gammaGroundGammaSemiringClass G = 1 := by
        simpa only [ite_eq_left h] using gammaZero_class D
      have hclass : (of (gammaGroundGammaSemiringClass G) :
          GammaGroundGammaGrothendieckRing P.hc P.B_Γ) = 1 := by
        rw [hG]
        exact ofRingHom.map_one
      simp only [hclass, map_one, one_mul, pow_zero, mul_one, h, ite_true, and_self]
    · have hG : gammaGroundGammaSemiringClass G = 0 := by
        simpa only [ite_eq_right h] using gammaZero_class D
      have hclass : (of (gammaGroundGammaSemiringClass G) :
          GammaGroundGammaGrothendieckRing P.hc P.B_Γ) = 0 := by
        rw [hG]
        exact ofRingHom.map_zero
      simp only [hclass, map_zero, zero_mul, h, and_false, ite_false, and_self]
  | succ l =>
    simp only [pow_succ, mul_zero, Nat.succ_ne_zero, false_and, ite_false, and_self]

end Lemma422

/-- The bounded and geometric residue retractions give the same complex Euler characteristic. -/
theorem chiComplexGeometric_eq (eK : KTRES ≃+* ℤ) : chiComplexGeometric eK = chiComplex eK := by
  apply ringHom_ext_lift
  intro k l A D
  have h := complexRetractions_lift eK A D
  exact h.2.trans h.1.symm


private def interpretedChi (f : KTVFStar →+* KTRES) (eK : KTRES ≃+* ℤ) :
    ComplexVF →+* ℤ :=
  eK.toRingHom.comp (f.comp closedD_VF)

private theorem interpretedChi_eq (f : KTVFStar →+* KTRES) (eK : KTRES ≃+* ℤ)
    (hres : ∀ {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k),
      f (closedD_VF (liftClass A.obj)) = ComplexResidue.classOf
        (complexRESObject DiamondIntegral.Section8.Closed.ambient A)) :
    interpretedChi f eK = chiComplex eK := by
  apply ringHom_ext_lift
  intro k l A D
  have h := (complexRetractions_lift eK A D).1
  let G := GammaGroundGammaObject.single D
  change interpretedChi f eK (liftClass (A.obj.product G.rvLift)) =
    chiComplex eK (liftClass (A.obj.product G.rvLift))
  rw [h, liftClass_product, (interpretedChi f eK).map_mul]
  cases l with
  | zero =>
    by_cases hD : D.carrier.Nonempty
    · have hG : liftClass G.rvLift = 1 := by
        simpa only [Nat.cast_one] using liftClass_gamma_of_class G 1
          (by simpa only [Nat.cast_one, ite_eq_left hD] using gammaZero_class D)
      simp only [hG, map_one, mul_one, true_and, hD, ite_true]
      change eK (f (closedD_VF (liftClass A.obj))) = _
      rw [hres, D_RES_class]
    · have hG : liftClass G.rvLift = 0 := by
        simpa only [Nat.cast_zero] using liftClass_gamma_of_class G 0
          (by simpa only [Nat.cast_zero, ite_eq_right hD] using gammaZero_class D)
      simp only [hG, map_zero, mul_zero, hD, and_false, ite_false]
  | succ l =>
    have hG : closedD_VF (liftClass G.rvLift) = 0 :=
      ComplexPolar.closedD_VF_gammaSingleLift_eq_zero D (Nat.succ_pos l)
    change eK (f (closedD_VF (liftClass A.obj))) *
        eK (f (closedD_VF (liftClass G.rvLift))) = _
    simp only [hG, map_zero, mul_zero, Nat.succ_ne_zero, false_and, ite_false]

/-- The two real Euler characteristics of complex sets agree with both complex residue
retractions after integration. -/
theorem lemma_4_22 (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) (eK : KTRES ≃+* ℤ) :
    let b := eK.toRingHom.comp ((chiTb I T).comp closedD_VF)
    let g := eK.toRingHom.comp ((chiTg I T).comp closedD_VF)
    let B := eK.toRingHom.comp (D_RES.comp
      ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom))
    let G := (D_RES_affineLoc eK).comp
      ((retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom)
    b = g ∧ g = B ∧ B = G := by
  change interpretedChi (chiTb I T) eK = interpretedChi (chiTg I T) eK ∧
    interpretedChi (chiTg I T) eK = chiComplex eK ∧ chiComplex eK = chiComplexGeometric eK
  have hb := interpretedChi_eq (chiTb I T) eK (fun A => (chiT_complexResidueLift I T A).1)
  have hg := interpretedChi_eq (chiTg I T) eK (fun A => (chiT_complexResidueLift I T A).2)
  exact ⟨hb.trans hg.symm, hg, (chiComplexGeometric_eq eK).symm⟩

/-- Each of the four descriptions of the complex Euler characteristic gives `chiComplex`. -/
theorem chiComplex_eq (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) (eK : KTRES ≃+* ℤ) :
    eK.toRingHom.comp ((chiTb I T).comp closedD_VF) = chiComplex eK ∧
    eK.toRingHom.comp ((chiTg I T).comp closedD_VF) = chiComplex eK ∧
    eK.toRingHom.comp (D_RES.comp
      ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom)) = chiComplex eK ∧
    (D_RES_affineLoc eK).comp
      ((retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom) = chiComplex eK := by
  obtain ⟨hbg, hg, hBG⟩ := lemma_4_22 I T eK
  exact ⟨hbg.trans hg, hg, rfl, hBG.symm⟩

end MotivicMilnor.Section4
