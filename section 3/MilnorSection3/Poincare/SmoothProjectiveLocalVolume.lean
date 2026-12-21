import MilnorSection3.Poincare.AffineChartFormula
import MilnorSection3.Poincare.SmoothProjectiveResidueChart
import MilnorSection3.Poincare.SmoothProjectiveAffineTube

/-!
# Affine residue strata in Lemma 3.26

A locally closed stratum inside an affine étale chart determines a residue
object and a definable affine tube. The polynomial code of the stratum is
derived from its immersion into the chart's coordinate space.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory Topology
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.SmoothProjectiveLocalVolume

open Variety.RealPointComparison
open SmoothProjectiveGeometry SmoothProjectiveAffineTube
open RealConstructible (AlgFormula)

local notation "A" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround

private abbrev Residue := ambientResidueField DiamondIntegral.Section8.Closed.ambient
local notation "κ" => Residue

attribute [local instance] ambientResidueFieldAlgebra
attribute [local instance] coordinateAlgebra
attribute [local instance] Variety.RealPointComparison.affineSpace_isAffine

variable {W : Variety.AffineObject ℝ} {Z : Variety.Object ℝ} {n : ℕ}
  (p : AffineCoordPresentation W) (i : Variety.Morphism Z W.val) [IsImmersion i.hom]

private def embeddedStratum : Variety.Morphism Z (affineSpace ℝ p.arity) :=
  (AffineChartFormula.embedding p).comp i

private instance : IsImmersion (embeddedStratum p i).hom := by
  change IsImmersion (i.hom ≫ (AffineChartFormula.embedding p).hom)
  infer_instance

private theorem embeddedStratum_constructible : IsConstructible (Set.range (embeddedStratum p i).hom) := by
  let := (affineSpace ℝ p.arity).noetherian
  exact locallyClosed_constructible_of_noetherian (embeddedStratum p i).hom.isLocallyClosed_range

/-- A polynomial formula describing the affine codes of an immersed stratum. -/
def stratumFormula : AlgFormula ℝ p.arity :=
  Classical.choose (AffineChartFormula.exists_formula (embeddedStratum_constructible p i))

private theorem stratumFormula_locus :
    (stratumFormula p i).spectrumLocus = Set.range (embeddedStratum p i).hom :=
  Classical.choose_spec (AffineChartFormula.exists_formula (embeddedStratum_constructible p i))

/-- Field points in the chart satisfy the stratum formula exactly when their
image is in the immersed stratum. -/
theorem mem_stratumFormula {K : Type} [Field K] [Algebra ℝ K] (x : Variety.FieldPoint W.val K) :
    (stratumFormula p i).holdsIn (AffineChartPoints.schemePointEquiv p K x).val ↔
      x.val (default : PrimeSpectrum K) ∈ Set.range i.hom := by
  rw [AffineChartFormula.holdsIn_iff_mem, stratumFormula_locus, ← AffineChartFormula.embedding_point]
  change ((AffineChartFormula.embedding p).hom (x.val (default : PrimeSpectrum K))) ∈
    Set.range ((AffineChartFormula.embedding p).hom ∘ i.hom) ↔ _
  rw [Set.range_comp, (AffineChartFormula.embedding p).hom.isEmbedding.injective.mem_set_image]

private def tuplePoint {K : Type} [Field K] [Algebra ℝ K] (x : Fin p.arity → K) :
    Variety.FieldPoint (affineSpace ℝ p.arity) K :=
  ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom), by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℝ (MvPolynomial (Fin p.arity) ℝ))) = _
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact (MvPolynomial.aeval x).commutes r⟩

private theorem lift_code {K : Type} [Field K] [Algebra ℝ K] (x : Fin p.arity → K)
    (hx : (stratumFormula p i).holdsIn x) :
    ∃ z : Variety.FieldPoint Z K,
      (AffineChartPoints.schemePointEquiv p K (Variety.fieldPointMap i z)).val = x := by
  have hr : (tuplePoint p x).val (default : PrimeSpectrum K) ∈ Set.range (embeddedStratum p i).hom :=
    (stratumFormula_locus p i) ▸ (AffineChartFormula.holdsIn_iff_mem _ _).mp hx
  let e := Variety.fieldPointImmersionEquiv (embeddedStratum p i) K
  let z := e.symm ⟨tuplePoint p x, hr⟩
  refine ⟨z, ?_⟩
  have hz := congrArg (fun z => z.val.val) (e.apply_symm_apply ⟨tuplePoint p x, hr⟩)
  change (z.val ≫ i.hom) ≫ (AffineChartFormula.embedding p).hom = (tuplePoint p x).val at hz
  change (Variety.fieldPointMap i z).val ≫ (AffineChartFormula.embedding p).hom = _ at hz
  rw [AffineChartFormula.embedding_point] at hz
  apply funext
  intro j
  have h := Spec.map_inj.mp hz
  exact (MvPolynomial.aeval_X _ _).symm.trans <|
    (congrArg (fun f : CommRingCat.of (MvPolynomial (Fin p.arity) ℝ) ⟶ CommRingCat.of K =>
      f (MvPolynomial.X j)) h).trans (MvPolynomial.aeval_X _ _)

private theorem domain_holds (r : SmoothProjectiveResidueChart.domain (stratumFormula p i)) :
    (AffineChartPoints.formula p).holdsIn r.val := by
  obtain ⟨x, hx⟩ := lift_code p i r.val
    ((SmoothProjectiveResidueChart.mem_domain _ _).mp r.property)
  rw [← hx]
  exact (AffineChartPoints.schemePointEquiv p κ (Variety.fieldPointMap i x)).property

variable (q : Variety.Morphism W.val (affineSpace ℝ n))

/-- The chart point corresponding to a polynomial residue code on the stratum. -/
def residuePoint (r : SmoothProjectiveResidueChart.domain (stratumFormula p i)) :
    ResidueFieldPoint A W.val :=
  (AffineChartPoints.schemePointEquiv p κ).symm ⟨r.val, domain_holds p i r⟩

private theorem residuePoint_coords (r : SmoothProjectiveResidueChart.domain (stratumFormula p i)) :
    (AffineChartPoints.schemePointEquiv p κ (residuePoint p i r)).val = r.val :=
  congrArg Subtype.val (Equiv.apply_symm_apply (AffineChartPoints.schemePointEquiv p κ) _)

theorem residuePoint_mem (r : SmoothProjectiveResidueChart.domain (stratumFormula p i)) :
    (residuePoint p i r).val (default : PrimeSpectrum κ) ∈ Set.range i.hom := by
  apply (mem_stratumFormula p i _).mp
  rw [residuePoint_coords]
  exact (SmoothProjectiveResidueChart.mem_domain _ _).mp r.property

private theorem label_eq (r : SmoothProjectiveResidueChart.domain (stratumFormula p i)) :
    (fun j => MvPolynomial.aeval r.val (chartPolynomials p q j)) =
      residueChartCoordinates A q (residuePoint p i r) := by
  funext j
  have h := chartPolynomials_eval p q (residuePoint p i r) j
  rw [residuePoint_coords] at h
  exact h

/-- The labeled residue object in **Lemma 3.26** for one stratum, given the
finite-fiber and torus-value properties of its chosen translated chart. -/
def residueData
    (hfinite : ∀ y, {x : ResidueFieldPoint A W.val | residueChartCoordinates A q x = y}.Finite)
    (hnz : ∀ x : ResidueFieldPoint A W.val,
      x.val (default : PrimeSpectrum κ) ∈ Set.range i.hom →
      ∀ j, residueChartCoordinates A q x j ≠ 0) :
    SmoothProjectiveResidue.Data p.arity n :=
  SmoothProjectiveResidueChart.data (stratumFormula p i) (chartPolynomials p q)
    (fun y => (hfinite y).of_injOn (f := residuePoint p i)
      (fun r hr => (label_eq p i q r).symm.trans hr) (fun r _ s _ h => by
        apply Subtype.ext
        rw [← residuePoint_coords p i r, ← residuePoint_coords p i s, h]))
    (fun r j => by
      change (fun k => MvPolynomial.aeval r.val (chartPolynomials p q k)) j ≠ 0
      rw [label_eq p i q r]
      exact hnz _ (residuePoint_mem p i r) j)

variable
    (hfinite : ∀ y, {x : ResidueFieldPoint A W.val | residueChartCoordinates A q x = y}.Finite)
    (hnz : ∀ x : ResidueFieldPoint A W.val,
      x.val (default : PrimeSpectrum κ) ∈ Set.range i.hom →
      ∀ j, residueChartCoordinates A q x j ≠ 0)

/-- The étale chart on the tube gives the definable lift over a single
residue stratum in **Lemma 3.26**. -/
def stratumLift (hq : Etale q.hom) :
    SmoothProjectiveIntegral.ChartLift P (tube p (residueData p i q hfinite hnz))
      (residueData p i q hfinite hnz).object :=
  chartLift p _ q hq (domain_holds p i) (fun r => (label_eq p i q r).symm)

/-- The residue contribution of the stratum in **Lemma 3.26** has the
induced real structure and trivial rotation. -/
theorem stratum_class :
    Theta (retractionBOnQuotient P
      (Ideal.Quotient.mk (ispIdeal P)
        (of (gammaGroundRVSemiringClass (residueData p i q hfinite hnz).object.obj)))) =
      DihedralVariety.clsK (DihedralVariety.trivialAction (complexify Z)) :=
  SmoothProjectiveResidueChart.theta_of_immersion _ _ rfl (embeddedStratum p i)
    (stratumFormula_locus p i).symm

/-- A tube over a stratum in an open chart is the set of valuation-ring points
of the original variety whose reduction lies in that stratum. -/
def valuationPoints {X : Variety.Object ℝ} (j : Variety.Morphism W.val X)
    (hj : IsOpenImmersion j.hom) :
    (tube p (residueData p i q hfinite hnz)).domain ≃
      {x : ValuationRingPoint A X //
        (reductionMap A X x).val (default : PrimeSpectrum κ) ∈ Set.range (j.comp i).hom} := by
  let D := residueData p i q hfinite hnz
  let E := tubePoints p D
  let F (x : (tube p D).domain) : {x : ValuationRingPoint A X //
      (reductionMap A X x).val (default : PrimeSpectrum κ) ∈ Set.range (j.comp i).hom} :=
    ⟨valuationRingPointMap A j (E x).val, by
      rw [reductionMap_map]
      have hx := (mem_stratumFormula p i (reductionMap A W.val (E x).val)).mp <|
        (SmoothProjectiveResidueChart.mem_domain _ _).mp (E x).property
      obtain ⟨z, hz⟩ := hx
      exact ⟨z, congrArg j.hom hz⟩⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    apply E.injective
    apply Subtype.ext
    apply Subtype.ext
    let := hj
    exact (cancel_mono j.hom).mp (congrArg (fun u => u.val.val) h)
  · intro x
    let := hj
    let : IsImmersion (j.comp i).hom := by
      change IsImmersion (i.hom ≫ j.hom)
      infer_instance
    let d := Variety.fieldPointImmersionEquiv (j.comp i) κ
    let z := d.symm ⟨reductionMap A X x.val, x.property⟩
    let α := Variety.fieldPointMap i z
    have hz : Variety.fieldPointMap (j.comp i) z = reductionMap A X x.val :=
      congrArg Subtype.val (d.apply_symm_apply _)
    have hα : reductionMap A X x.val = residuePointMap A j α := by
      rw [← hz]
      exact Subtype.ext (Category.assoc _ _ _).symm
    let e := reductionFiberEquivOfOpenImmersion A j hj α
    let y := e.symm ⟨x.val, hα⟩
    have hy : (AffineChartPoints.schemePointEquiv p κ (reductionMap A W.val y.val)).val ∈ D.domain := by
      rw [y.property]
      apply (SmoothProjectiveResidueChart.mem_domain _ _).mpr
      exact (mem_stratumFormula p i α).mpr ⟨z.val (default : PrimeSpectrum κ), rfl⟩
    refine ⟨E.symm ⟨y.val, hy⟩, Subtype.ext ?_⟩
    change valuationRingPointMap A j (E (E.symm ⟨y.val, hy⟩)).val = x.val
    rw [E.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x.val, hα⟩)

@[simp]
theorem valuationPoints_apply {X : Variety.Object ℝ} (j : Variety.Morphism W.val X)
    (hj : IsOpenImmersion j.hom) (x : (tube p (residueData p i q hfinite hnz)).domain) :
    (valuationPoints p i q hfinite hnz j hj x).val =
      valuationRingPointMap A j ((tubePoints p (residueData p i q hfinite hnz)) x).val := rfl

end MotivicMilnor.Section3.SmoothProjectiveLocalVolume
