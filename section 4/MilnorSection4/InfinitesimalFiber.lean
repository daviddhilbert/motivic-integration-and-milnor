import MilnorSection4.TopologicalMilnor
import MilnorSection3.Poincare.OMinimality
import MilnorSection4.QEComparison

/-!
# The infinitesimal Milnor fibre of a coordinate projection

For the first coordinate on the affine plane, the infinitesimal fibre is a slice
whose free coordinate ranges over the maximal ideal of the Puiseux valuation ring.
This ideal obstructs semialgebraicity and, by o-minimality, definability with parameters
in each of the ordered-ring, ordered-field, and universal real closed field languages.
The infinitesimal fibre is the intersection of the open or closed fibres over positive
valuation units, and each individual fibre at a fixed radius is semialgebraic.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section4

open FirstOrder FirstOrder.Language MotivicMilnor.Section3
open GeneralizedEuler.Section2 (IsOMinimal IsUnaryCell)
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
  (orderedFieldLanguage standardStructure terms interprets_standardStructure)

/-- The affine plane chart with first coordinate function and identity coordinate map. -/
def coordinateChart : GermChart where
  ambient := 2
  dim := 2
  equations := 0
  F := Fin.elim0
  f := MvPolynomial.X 0
  q := MvPolynomial.X
  origin_F := fun j => j.elim0
  origin_f := MvPolynomial.constantCoeff_X ℝ (0 : Fin 2)
  origin_q := MvPolynomial.constantCoeff_X ℝ

/-- The affine plane chart with the identity coordinate map is étale at the origin. -/
theorem coordinateChart_etaleAtOrigin : coordinateChart.EtaleAtOrigin where
  dim_eq := rfl
  det_ne_zero := by
    have hmat : coordinateChart.squareJacobian rfl = 1 := by
      ext i j
      change Fin 2 at i j
      simp only [GermChart.squareJacobian, GermChart.jacobianAtOrigin, GermChart.combined,
        coordinateChart, Fin.elim0_append, Function.comp_apply]
      change MvPolynomial.constantCoeff (MvPolynomial.pderiv j
        (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      by_cases hij : i = j
      · subst j
        rw [MvPolynomial.pderiv_X_self, map_one, Matrix.one_apply_eq]
      · rw [MvPolynomial.pderiv_X_of_ne hij, map_zero, Matrix.one_apply_ne hij]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero

/-- In the infinitesimal fibre of the first coordinate, the first entry is the uniformizer
and the second entry belongs to the maximal ideal. -/
theorem infinitesimalMilnorFiber_coordinateChart :
    infinitesimalMilnorFiber coordinateChart =
      {x : Fin 2 → RealPuiseux | x 0 = puiseuxUniformizer ∧
        x 1 ∈ realPuiseuxValuationRing.nonunits} := by
  ext x
  change Fin 2 → RealPuiseux at x
  change ((∀ _j : Fin 0, _) ∧ (∀ i : Fin 2, x i ∈ realPuiseuxValuationRing.nonunits) ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)) = puiseuxUniformizer) ↔
    x 0 = puiseuxUniformizer ∧ x 1 ∈ realPuiseuxValuationRing.nonunits
  simp [Fin.forall_fin_two]
  exact ⟨fun h => ⟨h.2, h.1.2⟩,
    fun ⟨h₀, h₁⟩ => ⟨⟨h₀.symm ▸ puiseuxUniformizer_mem_nonunits, h₁⟩, h₀⟩⟩

private theorem puiseuxNonunits_not_isFiniteUnionOfIntervals :
    ¬ IsFiniteUnionOfIntervals (realPuiseuxValuationRing.nonunits : Set RealPuiseux) :=
  nonunits_not_isFiniteUnionOfIntervals realPuiseuxValuationRing
    (fun _ _ hx hxy hy =>
      realPuiseuxValuationRing_isOrderConvex.out realPuiseuxValuationRing.zero_mem hy ⟨hx, hxy⟩)
    ⟨puiseuxUniformizer, puiseuxUniformizer_mem_nonunits, puiseuxUniformizer_pos.ne'⟩

/-- The infinitesimal fibre of the first coordinate on the affine plane is not semialgebraic. -/
theorem infinitesimalMilnorFiber_coordinateChart_not_isSemialgebraic :
    ¬ Semialgebraic.IsSemialgebraic (infinitesimalMilnorFiber coordinateChart) := by
  intro h
  rw [infinitesimalMilnorFiber_coordinateChart] at h
  have hslice : Semialgebraic.IsSemialgebraic
      {x : Fin 1 → RealPuiseux | x 0 ∈ realPuiseuxValuationRing.nonunits} := by
    convert h.preimage_polynomial
      (![MvPolynomial.C puiseuxUniformizer, MvPolynomial.X 0] :
        Fin 2 → MvPolynomial (Fin 1) RealPuiseux) using 1
    ext x
    change x 0 ∈ realPuiseuxValuationRing.nonunits ↔
      MvPolynomial.eval x (MvPolynomial.C puiseuxUniformizer) = puiseuxUniformizer ∧
        MvPolynomial.eval x (MvPolynomial.X 0) ∈ realPuiseuxValuationRing.nonunits
    simp
  apply puiseuxNonunits_not_isFiniteUnionOfIntervals
  simpa using isFiniteUnionOfIntervals_of_isSemialgebraic hslice

private theorem definable_nonunits_of_definable_coordinateFiber
    {L : Language} [L.Structure RealPuiseux]
    (h : (Set.univ : Set RealPuiseux).Definable L (infinitesimalMilnorFiber coordinateChart)) :
    (Set.univ : Set RealPuiseux).Definable₁ L
      (realPuiseuxValuationRing.nonunits : Set RealPuiseux) := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp h
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let P := ↥(Set.univ : Set RealPuiseux)
  change L.Formula (P ⊕ Fin 2) at φ
  let σ : P ⊕ Fin 2 → P ⊕ Fin 1 :=
    Sum.elim Sum.inl ![Sum.inl ⟨puiseuxUniformizer, Set.mem_univ _⟩, Sum.inr 0]
  refine ⟨φ.relabel σ, Set.ext fun x => ?_⟩
  have hv : Sum.elim Subtype.val x ∘ σ =
      Sum.elim Subtype.val ![puiseuxUniformizer, x 0] := by
    funext i
    rcases i with p | i
    · rfl
    · fin_cases i <;> rfl
  change x 0 ∈ realPuiseuxValuationRing.nonunits ↔ (φ.relabel σ).Realize _
  rw [Formula.realize_relabel, hv]
  calc
    _ ↔ (![puiseuxUniformizer, x 0] : Fin 2 → RealPuiseux) ∈
        infinitesimalMilnorFiber coordinateChart := by
      rw [infinitesimalMilnorFiber_coordinateChart]
      change x 0 ∈ realPuiseuxValuationRing.nonunits ↔
        puiseuxUniformizer = puiseuxUniformizer ∧ x 0 ∈ realPuiseuxValuationRing.nonunits
      simp
    _ ↔ _ := Set.ext_iff.mp hφ _

/-- Under real closed field quantifier elimination, the infinitesimal fibre is not definable
with Puiseux parameters in the ordered-ring language. -/
theorem infinitesimalMilnorFiber_coordinateChart_not_definable_orderedRing
    (hQE : RealClosedQuantifierElimination) :
    ¬ (Set.univ : Set RealPuiseux).Definable orderedRingLanguage
      (infinitesimalMilnorFiber coordinateChart) := by
  intro h
  exact puiseuxNonunits_not_isFiniteUnionOfIntervals
    (realPuiseux_isOMinimal hQE _ (definable_nonunits_of_definable_coordinateFiber h))

private theorem coordinateFiber_not_definable_of_isOMinimal
    (L : Language) [L.Structure RealPuiseux] (hOMin : IsOMinimal (K := RealPuiseux) L) :
    ¬ (Set.univ : Set RealPuiseux).Definable L (infinitesimalMilnorFiber coordinateChart) := by
  intro h
  obtain ⟨cells, hcells, hUnion⟩ := hOMin _ (definable_nonunits_of_definable_coordinateFiber h)
  apply puiseuxNonunits_not_isFiniteUnionOfIntervals
  refine ⟨↑cells, cells.finite_toSet, ?_, ?_⟩
  · intro c hc
    simpa only [IsUnaryCell, IsPointOrOpenInterval, or_comm, or_left_comm, or_assoc] using hcells c hc
  · simpa only [Set.sUnion_eq_biUnion, Finset.mem_coe] using hUnion

/-- Under real closed field quantifier elimination, the infinitesimal fibre is not definable
with Puiseux parameters in the ordered-field language. -/
theorem infinitesimalMilnorFiber_coordinateChart_not_definable_orderedField
    (hQE : RealClosedQuantifierElimination) :
    letI := standardStructure RealPuiseux
    ¬ (Set.univ : Set RealPuiseux).Definable orderedFieldLanguage
      (infinitesimalMilnorFiber coordinateChart) := by
  let _ := standardStructure RealPuiseux
  let _ : RealPuiseux ⊨ rcfTheory := realPuiseux_models_rcfTheory
  exact coordinateFiber_not_definable_of_isOMinimal orderedFieldLanguage
    (isOMinimalFieldTheory_rcfTheory_of_qe (eliminatesQuantifiers_rcfTheory_of_realClosedQE hQE)
      RealPuiseux terms (interprets_standardStructure RealPuiseux))

/-- Under real closed field quantifier elimination, the infinitesimal fibre is not definable
with Puiseux parameters in the universal real closed field language. -/
theorem infinitesimalMilnorFiber_coordinateChart_not_definable_rcfUniv
    (hQE : RealClosedQuantifierElimination) :
    letI := rcfUnivStandardStructure RealPuiseux
    ¬ (Set.univ : Set RealPuiseux).Definable rcfUnivLanguage
      (infinitesimalMilnorFiber coordinateChart) := by
  let _ := rcfUnivStandardStructure RealPuiseux
  let _ : RealPuiseux ⊨ rcfUnivTheory := models_rcfUnivTheory_of_isRealClosed RealPuiseux
  exact coordinateFiber_not_definable_of_isOMinimal rcfUnivLanguage
    (isOMinimalFieldTheory_rcfUnivTheory (eliminatesQuantifiers_rcfTheory_of_realClosedQE hQE)
      RealPuiseux rcfUnivTerms (interprets_rcfUnivStandardStructure RealPuiseux))

/-- Every closed Puiseux fibre at a fixed radius differs from the infinitesimal fibre. -/
theorem closedPuiseuxMilnorFiber_coordinateChart_ne_infinitesimalMilnorFiber :
    ∀ r, closedPuiseuxMilnorFiber coordinateChart r ≠ infinitesimalMilnorFiber coordinateChart := by
  intro r h
  exact infinitesimalMilnorFiber_coordinateChart_not_isSemialgebraic
    (h ▸ isSemialgebraic_closedPuiseuxMilnorFiber coordinateChart r)

/-- Every open Puiseux fibre at a fixed radius differs from the infinitesimal fibre. -/
theorem openPuiseuxMilnorFiber_coordinateChart_ne_infinitesimalMilnorFiber :
    ∀ r, openPuiseuxMilnorFiber coordinateChart r ≠ infinitesimalMilnorFiber coordinateChart := by
  intro r h
  exact infinitesimalMilnorFiber_coordinateChart_not_isSemialgebraic
    (h ▸ isSemialgebraic_openPuiseuxMilnorFiber coordinateChart r)

end MotivicMilnor.Section4
