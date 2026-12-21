import MilnorSection3.Poincare.SmoothProjectiveConstruction

/-!
# Corollary 3.27 · Virtual Poincaré polynomials of constant varieties

The smooth projective volume computation identifies the constant Puiseux
volume with the original real-point class on a set of additive generators.
The scalar-extension comparison identifies the two virtual Poincaré
polynomial realizations on these constant classes.
-/

set_option autoImplicit false

noncomputable section

open MotivicMilnor.Section3.ConstantPuiseuxPoints MotivicMilnor.Section3.ConstantPuiseuxBaseChange
open MotivicMilnor.Section3.RealPuiseuxClosed

namespace MotivicMilnor.Section3

open Corollary327

namespace Corollary327Unconditional

/-- The constant Puiseux volume is the identity on real-point classes, using
the smooth projective computation of Lemma 3.26 and additive generation. -/
theorem volume_puiseuxPoints (hQE : RealClosedQuantifierElimination)
    (hgen : SmoothProjectiveRealPointGeneration) :
    (VolPuR.comp PuiseuxVariety.vfTraceHom).comp (puiseuxPoints hQE) = RingHom.id KRVar :=
  SmoothProjectiveVolume.volume_puiseuxPoints hQE hgen fun X => ⟨smoothProjectiveVolumePresentation X⟩

end Corollary327Unconditional

/-- **Corollary 3.27**, on real-point classes. The limit virtual Poincaré polynomial
of the constant Puiseux extension and its virtual Poincaré polynomial over the
real Puiseux field both equal the original real polynomial. Lean uses the
real-point quotient and keeps the named hypotheses for additive generation,
the virtual Betti realizations, and the scalar-extension comparison. -/
theorem corollary_3_27_class' (hQE : RealClosedQuantifierElimination)
    (hgen : SmoothProjectiveRealPointGeneration)
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux)
    (h : McCroryParusinskiTheorem) (hReal : Theorem323Hypothesis ℝ)
    (hPuR : Theorem323Hypothesis RealPuiseux)
    (hCmp : RealSemialgebraicHomologyComparison)
    (hbetti : SemialgebraicBettiBaseChange ℝ RealPuiseux)
    (hgenCompact : ClosedBoundedNonsingularGeneration ℝ)
    (X : Variety.Object ℝ) :
    betaLim h (puiseuxPoints hQE (RealVariety.cls X)) = beta h (RealVariety.cls X) ∧
      beta h (RealVariety.cls X) =
        betaPuR hpoints hPuR (puiseuxPoints hQE (RealVariety.cls X)) := by
  constructor
  · change beta h (((VolPuR.comp PuiseuxVariety.vfTraceHom).comp (puiseuxPoints hQE))
      (RealVariety.cls X)) = _
    rw [Corollary327Unconditional.volume_puiseuxPoints hQE hgen]
    rfl
  · exact (DFunLike.congr_fun
      (betaPuR_puiseuxPoints hQE hpoints h hReal hPuR hCmp hbetti hgenCompact)
      (RealVariety.cls X)).symm

/-- **Corollary 3.27**, on a polynomial presentation of the real-point class.
The constant Laurent coefficients extend that presentation to the real Puiseux
field. Its two virtual Poincaré polynomials equal the original real polynomial.
The formula hypothesis specifies the input presentation, and the other named
hypotheses provide generation and the comparison of polynomial realizations. -/
theorem corollary_3_27_formula' (hQE : RealClosedQuantifierElimination)
    (hgen : SmoothProjectiveRealPointGeneration)
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux)
    (h : McCroryParusinskiTheorem) (hReal : Theorem323Hypothesis ℝ)
    (hPuR : Theorem323Hypothesis RealPuiseux)
    (hCmp : RealSemialgebraicHomologyComparison)
    (hbetti : SemialgebraicBettiBaseChange ℝ RealPuiseux)
    (hgenCompact : ClosedBoundedNonsingularGeneration ℝ)
    (X : Variety.Object ℝ) {n : ℕ} (φ : RealConstructible.AlgFormula ℝ n)
    (hφ : RealVariety.pointsBCRQuotGen ℝ (RealVariety.cls X) =
      RealConstructible.cls (ConstantPuiseuxPoints.realObject φ)) :
    betaLim h (PuiseuxVariety.cls (constantObject φ)) = beta h (RealVariety.cls X) ∧
      beta h (RealVariety.cls X) = betaPuR hpoints hPuR (PuiseuxVariety.cls (constantObject φ)) := by
  have he : puiseuxPoints hQE (RealVariety.cls X) = PuiseuxVariety.cls (constantObject φ) :=
    (congrArg (constantHom hQE) hφ).trans (constantHom_formula hQE φ)
  rw [← he]
  exact corollary_3_27_class' hQE hgen hpoints h hReal hPuR hCmp
    hbetti hgenCompact X

/-- **Corollary 3.27**, on the real Puiseux point object of a real algebraic
variety. Lean obtains the object by interpreting a finite affine stratification
over the real Puiseux field. The named generation and realization hypotheses
give equality of the limit, real, and Puiseux virtual Poincaré polynomials. -/
theorem corollary_3_27' (hQE : RealClosedQuantifierElimination)
    (hgen : SmoothProjectiveRealPointGeneration)
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux)
    (h : McCroryParusinskiTheorem) (hReal : Theorem323Hypothesis ℝ)
    (hPuR : Theorem323Hypothesis RealPuiseux)
    (hCmp : RealSemialgebraicHomologyComparison)
    (hbetti : SemialgebraicBettiBaseChange ℝ RealPuiseux)
    (hgenCompact : ClosedBoundedNonsingularGeneration ℝ)
    (X : Variety.Object ℝ) :
    betaLim h (PuiseuxVariety.cls (puiseuxObject X)) = beta h (RealVariety.cls X) ∧
      beta h (RealVariety.cls X) = betaPuR hpoints hPuR (PuiseuxVariety.cls (puiseuxObject X)) := by
  rw [← puiseuxPoints_cls hQE]
  exact corollary_3_27_class' hQE hgen hpoints h hReal hPuR hCmp
    hbetti hgenCompact X

end MotivicMilnor.Section3
