import MilnorSection3.Milnor.MilnorFiber
import MilnorSection3.Theta.Theta
import MilnorSection3.Variety.DihedralForgetful
import MilnorSection3.Zeta.RealTheorem319

/-!
# Section 3.4 · The real motivic Milnor class in `K RVar`

The ordinary bounded volume and the diamond volume give the same real class of the
nonarchimedean Milnor fiber before inverting the affine line. The equality follows from
diagram (2.7) and the left square of diagram (2.4) of the paper.
-/

set_option autoImplicit false

noncomputable section

open DiamondIntegral.Section3
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround

namespace MilnorClassComparison

/-- Diagram (2.7) on the annular quotient of the bounded RV ring. -/
theorem eulerOnQuotient_eq_bounded :
    RealTheorem319.eulerOnQuotient =
      (retractionBOnQuotient P).comp (diamondRVQuotientToOrdinary P) := by
  apply Ideal.Quotient.ringHom_ext
  exact diagram_2_7 P

end MilnorClassComparison

/-- Remark 3.13 defines the real motivic volume `Vol^ℝ` by composing ordinary integration
with bounded retraction, the realization `Θ`, and real points. Lean uses the fixed ambient
with parameter ground `ℝ((t))`, the bounded retraction descended to the ordinary RV
quotient, and the presentation of `K RVar` by classes of varieties modulo the classes
with empty real locus. -/
def realMotivicVolume : GammaGroundVFGrothendieckRing (P).hc (P).B_Γ →+* KRVar :=
  Xi.comp (Theta.toRingHom.comp
    ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom))

/-- The equality in the paragraph after Theorem 3.19 holds for every diamond VF class.
To apply the ordinary integral to such a class, Lean explicitly forgets the volume form.
Both composites have values in the unlocalized ring `K RVar`. -/
theorem realMotivicVolume_eq_diamond (x : DiamondKVFRing P) :
    realMotivicVolume (forgetDiamondToVF P x) =
      Xi (Theta (RealTheorem319.eulerOnQuotient (theorem_2_6_diamondIntegral P x))) := by
  have h := RingHom.congr_fun (theorem_2_6_diagram_left P) x
  change theorem_2_4_vfIntegral P (forgetDiamondToVF P x) = _ at h
  change Xi (Theta (retractionBOnQuotient P
    (theorem_2_4_vfIntegral P (forgetDiamondToVF P x)))) = _
  rw [h, MilnorClassComparison.eulerOnQuotient_eq_bounded]
  rfl

/-- The paragraph after Theorem 3.19 constructs a real motivic Milnor class `𝒮¹` in `K RVar`
by taking the ordinary bounded volume of the nonarchimedean Milnor fiber. The fiber is
represented here in an étale chart, and its constant volume form is forgotten for the
ordinary integral. -/
def positiveMotivicMilnorClass (C : GermChart) (hC : C.EtaleAtOrigin) : KRVar :=
  realMotivicVolume (forgetDiamondToVF P
    (diamondKVFClass P (milnorVFObject DiamondIntegral.Section8.Closed.ambient C hC)))

/-- The paragraph after Theorem 3.19 identifies the ordinary and diamond constructions of
`𝒮¹` in `K RVar`. In the chart presentation, their common argument is the nonarchimedean
Milnor fiber, with the diamond integral computed using its constant zero volume form. -/
theorem positiveMotivicMilnorClass_eq_diamond (C : GermChart) (hC : C.EtaleAtOrigin) :
    positiveMotivicMilnorClass C hC =
      Xi (Theta (RealTheorem319.eulerOnQuotient (milnorDiamondIntegral C hC))) :=
  realMotivicVolume_eq_diamond _

end MotivicMilnor.Section3
