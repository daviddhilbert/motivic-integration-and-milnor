import MilnorSection3.Poincare.SmoothProjectiveEtaleCover
import MilnorSection3.Poincare.SmoothProjectiveLocalVolume
import MilnorSection3.Poincare.SmoothProjectiveVolume
import MilnorSection3.Poincare.AffineChartMaps

/-!
# Smooth projective chart construction and Lemma 3.26

Choose the first affine étale neighbourhood of each residue point. Refine
its locus by the vanishing of the chart coordinates and translate the
coordinates that vanish by one. Properness identifies the generic points
with valuation-ring points. The affine coordinate models describe the
resulting tubes and their comparison with a common formula.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace SmoothProjectiveConstruction

open Variety.RealPointComparison
open SmoothProjectiveEtaleCover
open SmoothProjectiveAffineTube
open SmoothProjectiveLocalVolume
open SmoothProjectiveGeometry
open AffineChartMaps

local notation "A" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
private abbrev FieldSort := VF DiamondIntegral.Section8.Closed.ambient.N
private abbrev Residue := ambientResidueField DiamondIntegral.Section8.Closed.ambient

attribute [local instance] coordinateAlgebra ambientResidueFieldAlgebra
local instance : Algebra ℝ FieldSort := (EtaleChart.ambientRealFieldHom A).toAlgebra

variable {X : SmoothProjectiveRealVariety} (C : Cover X.X)

private def chart (a : C.Index) : Variety.AffineObject ℝ :=
  ⟨C.chartObject a.1, Variety.openObject_isAffine X.X _ (C.isAffine a.1)⟩

private def coords (a : C.Index) : AffineCoordPresentation (chart C a) :=
  defaultAffineCoordPresentation _

private abbrev openInclusion (a : C.Index) : Variety.Morphism (chart C a).val X.X :=
  Variety.openInclusion X.X (C.opens a.1)

private def q (a : C.Index) : Variety.Morphism (chart C a).val (affineSpace ℝ (C.dim a.1)) :=
  (affineTranslation (fun j => if a.2 j then 1 else 0)).comp (C.chart a.1)

private theorem q_etale (a : C.Index) : Etale (q C a).hom :=
  translatedChart_etale _ (C.etale a.1) _

private theorem q_finite (a : C.Index) (y : Fin (C.dim a.1) → Residue) :
    {x : ResidueFieldPoint A (chart C a).val | residueChartCoordinates A (q C a) x = y}.Finite := by
  let := (chart C a).property
  let := affineSpace_isAffine ℝ (C.dim a.1)
  let e : Variety.FieldPoint (affineSpace ℝ (C.dim a.1)) Residue ≃
      (Fin (C.dim a.1) → Residue) := affineCoordinates (C.dim a.1)
  apply (finite_fieldPoint_fiber (q C a) (q_etale C a) Residue (e.symm y)).subset
  intro x hx
  exact e.eq_symm_apply.mpr hx

private theorem q_nonzero (a : C.Index) (x : ResidueFieldPoint A (chart C a).val)
    (hx : x.val (default : PrimeSpectrum Residue) ∈ Set.range (C.refinedInChart a).hom)
    (j : Fin (C.dim a.1)) : residueChartCoordinates A (q C a) x j ≠ 0 := by
  let := C.refinedInChart_immersion a
  let e := Variety.fieldPointImmersionEquiv (C.refinedInChart a) Residue
  let z := e.symm ⟨x, hx⟩
  have hz : Variety.fieldPointMap (C.refinedInChart a) z = x :=
    congrArg Subtype.val (e.apply_symm_apply _)
  rw [← hz]
  have hzero := C.refined_zeros a Residue z j
  change residueChartCoordinates A (C.chart a.1) (Variety.fieldPointMap (C.refinedInChart a) z) j =
    0 ↔ a.2 j = true at hzero
  have hshift : residueChartCoordinates A (q C a) (Variety.fieldPointMap (C.refinedInChart a) z) j =
      residueChartCoordinates A (C.chart a.1) (Variety.fieldPointMap (C.refinedInChart a) z) j +
        algebraMap ℝ Residue (if a.2 j then 1 else 0) :=
    residueTranslatedChart_eq (W := chart C a) (C.chart a.1) _
      (Variety.fieldPointMap (C.refinedInChart a) z) j
  rw [hshift]
  by_cases h : a.2 j = true
  · rw [hzero.mpr h]
    simp [h]
  · simpa [h] using (mt hzero.mp h)

private def strata : Variety.ImmersedPresentation X.X Set.univ where
  index := C.Index
  finite := inferInstance
  piece := C.refinedPiece
  inclusion := C.refinedInclusion
  immersion := C.refinedInclusion_immersion
  contained := fun _ => Set.subset_univ _
  partition := fun x => iff_of_true (Set.mem_univ x) (C.refined_partition x)

private instance (a : C.Index) : IsImmersion (C.refinedInChart a).hom :=
  C.refinedInChart_immersion a

private def residue (a : C.Index) :=
  residueData (coords C a) (C.refinedInChart a) (q C a) (q_finite C a) (q_nonzero C a)

private def tubes (a : C.Index) : GammaGroundFiniteVFObject (P).hc (P).B_Γ :=
  tube (coords C a) (residue C a)

private def point (a : C.Index) :
    (tubes C a).domain ≃ {x : ValuationRingPoint A X.X //
      (reductionMap A X.X x).val (default : PrimeSpectrum Residue) ∈
        Set.range (C.refinedInclusion a).hom} :=
  valuationPoints (coords C a) (C.refinedInChart a) (q C a) (q_finite C a) (q_nonzero C a)
    (openInclusion C a) (Variety.openInclusion_isOpenImmersion X.X _)

private theorem point_bijective :
    Function.Bijective (fun x : Σ a, (tubes C a).domain => (point C x.1 x.2).val) := by
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    change (point C a x).val = (point C b y).val at h
    have hb := (point C b y).property
    rw [← h] at hb
    have hab := (C.refined_partition ((reductionMap A X.X (point C a x).val).val
      (default : PrimeSpectrum Residue))).unique (point C a x).property hb
    subst b
    exact congrArg (Sigma.mk a) ((point C a).injective (Subtype.ext h))
  · intro x
    obtain ⟨a, ha, _⟩ := C.refined_partition
      ((reductionMap A X.X x).val (default : PrimeSpectrum Residue))
    exact ⟨⟨a, (point C a).symm ⟨x, ha⟩⟩, congrArg Subtype.val ((point C a).apply_symm_apply _)⟩

private def model (X : SmoothProjectiveRealVariety) : AffineChartPoints.PolynomialModel X.X :=
  AffineChartPoints.defaultModel X.X

private def chartMap (a : C.Index) :
    GammaGroundMap (nativeObject (AffineChartPoints.formula (coords C a))).domain
      (nativeObject (model X).pointFormula).domain :=
  Classical.choose (exists_modelMap (model X) (coords C a) (openInclusion C a))

private def tubeMap (a : C.Index) :
    GammaGroundMap (tubes C a).domain (nativeObject (model X).pointFormula).domain :=
  (chartMap C a).comp (GammaGroundMap.inclusion (fun _ h => h.1))

private theorem tubeMap_eq (a : C.Index) (x : (tubes C a).domain) :
    tubeMap C a x = nativeModelPointEquiv (model X) (ambientPointEquiv X A (point C a x).val) := by
  let z := ((tubePoints (coords C a) (residue C a)) x).val
  have hz : nativePointEquiv (coords C a) (genericPoint (K := FieldSort)
       (ambientRealToValuationRing A) z) = ⟨x.val, x.property.1⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact tubePoints_generic (coords C a) (residue C a) x
    · funext j
      exact Fin.elim0 j
  have h := Classical.choose_spec (exists_modelMap (model X) (coords C a) (openInclusion C a))
    (genericPoint (K := FieldSort) (ambientRealToValuationRing A) z)
  rw [hz] at h
  change chartMap C a ⟨x.val, x.property.1⟩ = _
  refine h.trans (congrArg (nativeModelPointEquiv (model X)) ?_)
  exact (genericPoint_map (openInclusion C a) z).symm

private def presentation : SmoothProjectiveVolumePresentation X where
  model := model X
  strata := strata C
  degree a := C.dim a.1
  tube := tubes C
  residue a := (residue C a).object
  lift a := stratumLift (coords C a) (C.refinedInChart a) (q C a) (q_finite C a) (q_nonzero C a)
    (q_etale C a)
  residue_class a := stratum_class (coords C a) (C.refinedInChart a) (q C a) (q_finite C a)
    (q_nonzero C a)
  tagged := by
    letI := (strata C).finite
    let e := (Fintype.equivFin (strata C).index).symm
    apply SmoothProjectiveVolume.taggedOfTubeMaps (fun a => tubeMap C (e a))
    have h := ((nativeModelPointEquiv (model X)).bijective.comp (ambientPointEquiv X A).bijective).comp
      ((point_bijective C).comp (Equiv.sigmaCongrLeft e).bijective)
    convert h using 1
    funext a
    exact tubeMap_eq C (e a.1) a.2

end SmoothProjectiveConstruction

/-- The chart presentation used to prove **Lemma 3.26** exists for every
smooth projective real variety. The strata are locally closed in the original
variety and the tube over each has the relative dimension of its chosen chart.
Projectivity is needed for the original variety, which supplies the common
valued-field point model by properness. -/
def smoothProjectiveVolumePresentation (X : SmoothProjectiveRealVariety) :
    SmoothProjectiveVolumePresentation X :=
  SmoothProjectiveConstruction.presentation (SmoothProjectiveEtaleCover.cover X.X X.smooth)

/-- **Lemma 3.26**. The bounded equivariant volume of the complex Puiseux points
is the complexification with its real structure and trivial rotation. The
bounded volume of the real Puiseux points is the real-point class. Lean uses
the ambient interpretation of the common point formula and its real trace. -/
theorem lemma_3_26' (X : SmoothProjectiveRealVariety) :
    VolDelta (nativeVFClass (PuiseuxVarietyTrace.formulaObject
      (Corollary327.puiseuxObject X.X).formula)) =
        DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X.X)) ∧
      VolPuR (vfTraceRingHom closedRealPuiseuxHenselianSubstructure
        (nativeVFClass (PuiseuxVarietyTrace.formulaObject (Corollary327.puiseuxObject X.X).formula))) =
          RealVariety.cls X.X :=
  lemma_3_26_of_volumePresentation X (smoothProjectiveVolumePresentation X)

/-- The real volume identity of **Lemma 3.26** on the Laurent-defined point
object, the form used by **Corollary 3.27**. -/
theorem lemma_3_26_real_points' (X : SmoothProjectiveRealVariety) :
    VolPuR (PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls (Corollary327.puiseuxObject X.X))) =
      RealVariety.cls X.X :=
  lemma_3_26_real_points_of_volumePresentation X (smoothProjectiveVolumePresentation X)

end MotivicMilnor.Section3
