import MilnorSection4.ComplexResidueMap
import MilnorSection4.ComplexResidueEuler

/-!
# Euler characteristic of complex residue classes

The complex torus and affine line have Euler characteristics zero and one, respectively.
Thus real interpretation followed by Euler characteristic extends to affine-line localization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MotivicMilnor.Section2

namespace MotivicMilnor.Section4

open ComplexResidue

/-- The complex multiplicative torus has real Euler characteristic zero. -/
theorem D_RES_torus (eK : KTRES ≃+* ℤ) :
    eK (D_RES (Retraction.reducedRESTorusClass closedPuiseuxPaperGround)) = 0 := by
  rw [D_RES_torus_class realResidueTorus rfl realResidueTorus_definable realResidueTorus_finite]
  rw [eK.map_add, eK.map_add, eK.map_pow, realResidueTorus_euler]
  norm_num

/-- The complex affine line has real Euler characteristic one. -/
theorem D_RES_affine (eK : KTRES ≃+* ℤ) :
    eK (D_RES (Retraction.reducedRESAffineClass closedPuiseuxPaperGround)) = 1 := by
  let g := eK.toRingHom.comp D_RES
  change g (Retraction.reducedRESAffineClass closedPuiseuxPaperGround) = 1
  rw [Retraction.reducedRESAffineClass_eq, g.map_add, g.map_one]
  change eK (D_RES (Retraction.reducedRESTorusClass closedPuiseuxPaperGround)) + 1 = 1
  rw [D_RES_torus, zero_add]

/-- Euler characteristic after real interpretation, extended to invert the affine line. -/
def D_RES_affineLoc (eK : KTRES ≃+* ℤ) :
    ReducedRESAffineLoc closedPuiseuxPaperGround →+* ℤ :=
  IsLocalization.Away.lift (Retraction.reducedRESAffineClass closedPuiseuxPaperGround)
    (g := eK.toRingHom.comp D_RES) (by
      change IsUnit (eK (D_RES (Retraction.reducedRESAffineClass closedPuiseuxPaperGround)))
      rw [D_RES_affine]
      exact isUnit_one)

/-- The localized map agrees with real interpretation followed by Euler characteristic on
classes from the reduced residue ring. -/
theorem D_RES_affineLoc_algebraMap (eK : KTRES ≃+* ℤ)
    (x : ReducedRESRing closedPuiseuxPaperGround) :
    D_RES_affineLoc eK (algebraMap _ (ReducedRESAffineLoc closedPuiseuxPaperGround) x) =
      eK (D_RES x) :=
  IsLocalization.Away.lift_eq _ _ x

/-- The image of the affine line in the localized residue ring evaluates to one. -/
theorem D_RES_affineLoc_affine (eK : KTRES ≃+* ℤ) :
    D_RES_affineLoc eK (algebraMap _ (ReducedRESAffineLoc closedPuiseuxPaperGround)
      (Retraction.reducedRESAffineClass closedPuiseuxPaperGround)) = 1 :=
  (D_RES_affineLoc_algebraMap eK _).trans (D_RES_affine eK)

end MotivicMilnor.Section4
