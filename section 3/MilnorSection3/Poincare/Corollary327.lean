import MilnorSection3.Poincare.Lemma326
import MilnorSection3.Poincare.AffineChartPoints
import MilnorSection3.Poincare.ConstantPuiseuxBaseChange
import MilnorSection3.Poincare.LimitPoincare

/-!
# Corollary 3.27 · Virtual Poincaré polynomials of constant Puiseux varieties

Smooth projective real-point classes generate the real Grothendieck ring by resolution
of singularities. Lemma 3.26 computes the volume on those generators. Remark 3.24
identifies the real and Puiseux virtual Poincaré polynomials after extension of scalars.
-/

set_option autoImplicit false

noncomputable section

open MotivicMilnor.Section3.ConstantPuiseuxPoints MotivicMilnor.Section3.ConstantPuiseuxBaseChange
open MotivicMilnor.Section3.RealPuiseuxClosed

namespace MotivicMilnor.Section3

namespace Corollary327

/-- The constant Puiseux class of a real-point class, using the real constructible presentation. -/
def puiseuxPoints (hQE : RealClosedQuantifierElimination) : KRVar →+* PuiseuxVariety.KPuiseux :=
  (constantHom hQE).comp (RealVariety.pointsBCRQuotGen ℝ)

/-- The real Puiseux points as an object over the real Laurent field, using a finite
affine stratification of the original real variety. -/
def puiseuxObject (X : Variety.Object ℝ) : PuiseuxVariety.PuiseuxObject :=
  constantObject (AffineChartPoints.defaultModel X).pointFormula

/-- Interpreting the constant Laurent formula gives the real Puiseux scheme points. -/
def puiseuxObjectEquiv (X : Variety.Object ℝ) :
    (puiseuxObject X).domain ≃ Variety.FieldPoint X RealPuiseux :=
  (Equiv.subtypeEquivRight (constantObject_mem_iff (AffineChartPoints.defaultModel X).pointFormula)).trans
    ((AffineChartPoints.defaultModel X).pointEquiv RealPuiseux)

/-- The class induced by constant scalar extension is represented by the real Puiseux point object. -/
theorem puiseuxPoints_cls (hQE : RealClosedQuantifierElimination) (X : Variety.Object ℝ) :
    puiseuxPoints hQE (RealVariety.cls X) = PuiseuxVariety.cls (puiseuxObject X) := by
  rw [puiseuxPoints, RingHom.comp_apply, (AffineChartPoints.defaultModel X).real_points_class]
  exact constantHom_formula hQE _

/-- Real-point classes of smooth projective varieties over the real numbers. -/
def smoothProjectiveClasses : Set KRVar :=
  Set.range fun X : SmoothProjectiveRealVariety => RealVariety.cls X.X

end Corollary327

/-- The resolution-of-singularities input to **Corollary 3.27**. The classes of real
points of smooth projective real varieties additively generate the real-point quotient
Grothendieck ring. This follows from the generation by smooth projective classes
in Bittner’s characteristic-zero presentation of the variety Grothendieck ring. -/
def SmoothProjectiveRealPointGeneration : Prop :=
  AddSubgroup.closure Corollary327.smoothProjectiveClasses = ⊤

namespace Corollary327

theorem volume_puiseuxPoints (hQE : RealClosedQuantifierElimination)
    (hcharts : SmoothProjectiveChartPresentations)
    (hgen : SmoothProjectiveRealPointGeneration) :
    (VolPuR.comp PuiseuxVariety.vfTraceHom).comp (puiseuxPoints hQE) = RingHom.id KRVar := by
  let F : KRVar →+* KRVar := (VolPuR.comp PuiseuxVariety.vfTraceHom).comp (puiseuxPoints hQE)
  change F = RingHom.id KRVar
  apply RingHom.ext
  intro z
  change F z = z
  have hz : z ∈ AddSubgroup.closure smoothProjectiveClasses := by
    change AddSubgroup.closure smoothProjectiveClasses = ⊤ at hgen
    rw [hgen]
    exact AddSubgroup.mem_top z
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨X, rfl⟩ := hz
    obtain ⟨p⟩ := hcharts X
    change VolPuR (PuiseuxVariety.vfTraceHom (puiseuxPoints hQE (RealVariety.cls X.X))) = _
    rw [puiseuxPoints, RingHom.comp_apply, p.real_points_class, constantHom_formula]
    exact lemma_3_26_real_points X p
  | zero => exact F.map_zero
  | add x y _ _ hx hy => exact (F.map_add x y).trans (congrArg₂ (· + ·) hx hy)
  | neg x _ hx => exact (F.map_neg x).trans (congrArg Neg.neg hx)

theorem betaPuR_puiseuxPoints (hQE : RealClosedQuantifierElimination)
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux)
    (h : McCroryParusinskiTheorem) (hReal : Theorem323Hypothesis ℝ)
    (hPuR : Theorem323Hypothesis RealPuiseux)
    (hCmp : RealSemialgebraicHomologyComparison)
    (hbetti : SemialgebraicBettiBaseChange ℝ RealPuiseux)
    (hgen : ClosedBoundedNonsingularGeneration ℝ) :
    (betaPuR hpoints hPuR).comp (puiseuxPoints hQE) = beta h := by
  let := hQE.realClosedFieldTransfer ℝ RealPuiseux
  change (betaR hPuR).comp ((PuiseuxVariety.forget hpoints).comp _) = beta h
  rw [puiseuxPoints, forget_constantHom hQE hpoints, remark_3_24 hReal hPuR hbetti hgen]
  exact betaR_real_eq_beta hReal h hCmp

end Corollary327

open Corollary327

/-- **Corollary 3.27**. For a real algebraic variety, the limit virtual Poincaré polynomial
of its constant Puiseux extension and the virtual Poincaré polynomial over the real
Puiseux field both recover the original real polynomial. Lean passes from a variety
over the reals to its real-point quotient class and then to its Laurent-defined
Puiseux class. Resolution supplies additive generation, Lemma 3.26 computes volume
on the generators, and Remark 3.24 compares the virtual Betti realizations under
real closed field extension. -/
theorem corollary_3_27_class (hQE : RealClosedQuantifierElimination)
    (hcharts : SmoothProjectiveChartPresentations)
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
    rw [volume_puiseuxPoints hQE hcharts hgen]
    rfl
  · exact (DFunLike.congr_fun
      (betaPuR_puiseuxPoints hQE hpoints h hReal hPuR hCmp hbetti hgenCompact)
      (RealVariety.cls X)).symm

/-- **Corollary 3.27** in object form. If a Boolean polynomial formula presents the
real-point class of a real variety, it presents its scalar extension as an object
over the Laurent field. Both virtual Poincaré polynomials of this object recover
the polynomial of the original real variety. -/
theorem corollary_3_27_formula (hQE : RealClosedQuantifierElimination)
    (hcharts : SmoothProjectiveChartPresentations)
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
  exact corollary_3_27_class hQE hcharts hgen hpoints h hReal hPuR hCmp hbetti hgenCompact X

/-- **Corollary 3.27** for the real Puiseux point object of any real algebraic
variety. Lean realizes the extension as the constant Laurent formula of a finite
affine stratification. Its class has the same virtual Poincaré polynomial under
the limit realization and the Puiseux-field realization as the original real
variety has under the real realization. The chart-presentation and projective
generation hypotheses give the volume comparison, and the remaining named
hypotheses provide the polynomial realizations and their scalar-extension
comparison from Remark 3.24. -/
theorem corollary_3_27 (hQE : RealClosedQuantifierElimination)
    (hcharts : SmoothProjectiveChartPresentations)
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
  exact corollary_3_27_class hQE hcharts hgen hpoints h hReal hPuR hCmp hbetti hgenCompact X

end MotivicMilnor.Section3
