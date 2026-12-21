import MilnorSection3.Poincare.AffineChartPoints
import MilnorSection3.Theta.RealPoints
import MilnorSection3.Milnor.Germ

/-!
# Boolean formulas for affine chart loci

An immersed affine chart locus is described by polynomial equations and
inequations. The same formula tests membership for scheme points over any
field extension, as needed for the chart partition in Lemma 3.26.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory Topology
open MotivicMilnor.Section3.Variety.RealPointComparison

namespace MotivicMilnor.Section3.AffineChartFormula

open RealConstructible (AlgFormula)

variable {m : ℕ}

private theorem spectrumLocus_conjList (l : List (AlgFormula ℝ m)) :
    (AlgFormula.conjList l).spectrumLocus = {z | ∀ φ ∈ l, z ∈ φ.spectrumLocus} := by
  induction l with
  | nil => ext z; simp [AlgFormula.conjList, AlgFormula.top, PrimeSpectrum.zeroLocus]
  | cons φ l ih => ext z; simp [AlgFormula.conjList, ih]

private theorem spectrumLocus_disjList (l : List (AlgFormula ℝ m)) :
    (AlgFormula.disjList l).spectrumLocus = {z | ∃ φ ∈ l, z ∈ φ.spectrumLocus} := by
  induction l with
  | nil =>
    ext z
    change z ∈ PrimeSpectrum.zeroLocus ({1} : Set (MvPolynomial (Fin m) ℝ)) ↔ _
    simp
  | cons φ l ih =>
    ext z
    simp [AlgFormula.disjList, AlgFormula.or, ih, imp_iff_not_or]

/-- Every constructible set of the real affine spectrum is the locus of a
Boolean polynomial formula. -/
theorem exists_formula {S : Set (affineSpace ℝ m).scheme} (hS : IsConstructible S) :
    ∃ φ : AlgFormula ℝ m, φ.spectrumLocus = S := by
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  let clause (d : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m) ℝ)) :=
    (AlgFormula.conjList (List.ofFn fun j => AlgFormula.zero (d.g j))).and
      (.neg (.zero d.f))
  have hc (d : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m) ℝ)) :
      (clause d).spectrumLocus = d.toSet := by
    ext z
    change (z ∈ (AlgFormula.conjList (List.ofFn fun j => AlgFormula.zero (d.g j))).spectrumLocus ∧
      z ∉ PrimeSpectrum.zeroLocus {d.f}) ↔
      (z ∈ PrimeSpectrum.zeroLocus (Set.range d.g) ∧ z ∉ PrimeSpectrum.zeroLocus {d.f})
    rw [spectrumLocus_conjList]
    refine and_congr_left fun _ => ?_
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      AlgFormula.spectrumLocus_zero]
    change (∀ a, ({d.g a} : Set (MvPolynomial (Fin m) ℝ)) ⊆
      (z : PrimeSpectrum (MvPolynomial (Fin m) ℝ)).asIdeal) ↔
      Set.range d.g ⊆ (z : PrimeSpectrum (MvPolynomial (Fin m) ℝ)).asIdeal
    simp only [Set.singleton_subset_iff, Set.range_subset_iff]
  refine ⟨AlgFormula.disjList (D.toList.map clause), ?_⟩
  ext z
  simp [spectrumLocus_disjList, hc, PrimeSpectrum.ConstructibleSetData.toSet]

/-- The field point defined by a tuple satisfies the polynomial formula
exactly when its image in the affine scheme belongs to the spectrum locus. -/
theorem holdsIn_iff_mem {K : Type} [Field K] [Algebra ℝ K] (φ : AlgFormula ℝ m)
    (x : Fin m → K) :
    φ.holdsIn x ↔
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom))
        (default : PrimeSpectrum K) ∈ φ.spectrumLocus := by
  induction φ with
  | zero p =>
    rw [AlgFormula.holdsIn_zero, AlgFormula.spectrumLocus_zero]
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change _ ↔ p ∈ ((default : PrimeSpectrum K).asIdeal.comap
      (MvPolynomial.aeval x).toRingHom)
    rw [Ideal.eq_bot_of_prime (default : PrimeSpectrum K).asIdeal]
    rfl
  | and φ ψ ihφ ihψ =>
    rw [AlgFormula.holdsIn_and, AlgFormula.spectrumLocus_and, Set.mem_inter_iff, ihφ, ihψ]
  | neg φ ih =>
    rw [AlgFormula.holdsIn_neg, AlgFormula.spectrumLocus_neg, Set.mem_compl_iff, ih]

attribute [local instance] coordinateAlgebra

/-- A finite polynomial presentation embeds its chart as a closed subscheme
of the affine coordinate space. -/
def embedding {W : Variety.AffineObject ℝ} (p : AffineCoordPresentation W) :
    Variety.Morphism W.val (affineSpace ℝ p.arity) :=
  letI := W.property
  Germ.morphismToAffineSpace p.quotient

instance embedding_isClosedImmersion {W : Variety.AffineObject ℝ}
    (p : AffineCoordPresentation W) : IsClosedImmersion (embedding p).hom := by
  let := W.property
  change IsClosedImmersion
    (W.val.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom p.quotient.toRingHom))
  let := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom p.quotient.toRingHom) p.surjective
  infer_instance

/-- The closed embedding evaluates at the coordinates of the point model. -/
theorem embedding_point {W : Variety.AffineObject ℝ}
    (p : AffineCoordPresentation W) {K : Type} [Field K] [Algebra ℝ K]
    (x : Variety.FieldPoint W.val K) :
    x.val ≫ (embedding p).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
        (AffineChartPoints.schemePointEquiv p K x).val).toRingHom) := by
  let := W.property
  let f := affineRingPointEquiv W.val K x
  have hx : x.val ≫ W.val.scheme.isoSpec.hom = Spec.map (CommRingCat.ofHom f.toRingHom) := by
    change x.val ≫ W.val.scheme.isoSpec.hom =
      Spec.map (x.val.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom, Scheme.isoSpec_hom_naturality]
  change x.val ≫ W.val.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom p.quotient.toRingHom) = _
  rw [← Category.assoc, hx, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (f.comp p.quotient).toRingHom) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (AffineChartPoints.coords p f)).toRingHom)
  rw [AffineChartPoints.aeval_coords]

end MotivicMilnor.Section3.AffineChartFormula
