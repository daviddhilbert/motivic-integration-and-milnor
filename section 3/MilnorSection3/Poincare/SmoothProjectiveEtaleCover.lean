import MilnorSection3.Poincare.SmoothProjectiveGeometry
import MilnorSection3.Variety.AffinePresentation
import HilbertMathlib.Foundation.AlgebraicGeometry.UnramifiedUniqueness

/-!
# Lemma 3.26 · Finite affine étale covers

Smoothness supplies a standard smooth affine neighbourhood at each scheme
point. Quasi-compactness gives a finite subcover. The first member of the
cover containing a point determines a locally closed affine piece.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace
open DiamondIntegral.Section5 SpecialTransformations.Section4
open scoped TensorProduct

namespace MotivicMilnor.Section3.SmoothProjectiveEtaleCover

open Variety.RealPointComparison

attribute [local instance] Variety.RealPointComparison.coordinateAlgebra

/-- The finite affine étale cover used in **Lemma 3.26**. -/
abbrev Cover := SmoothProjectiveGeometry.EtaleOpenCover

/-- Choose the finite affine étale cover of a smooth real variety used in **Lemma 3.26**. -/
def cover (X : Variety.Object ℝ) (hX : Smooth X.toBase) : Cover X :=
  Classical.choice (exists_etaleOpenCover X hX)

namespace Cover

variable {X : Variety.Object ℝ} (C : Cover X)

/-- The number of charts in the finite cover. -/
abbrev count : ℕ := C.size

/-- The underlying open sets of the charts. -/
abbrev opens (i : Fin C.count) : X.scheme.Opens := C.U i

/-- The chart domains are affine open subvarieties of the given variety. -/
abbrev chartObject (i : Fin C.count) : Variety.Object ℝ := Variety.openObject X (C.opens i)

/-- The first chart containing a point defines a closed subset in that chart. -/
def pieceClosed (i : Fin C.count) : Closeds (C.chartObject i).scheme :=
  ⟨{x : C.opens i | x.val ∈ orderedOpenPiece C.opens i}, orderedOpenPiece_closed C.opens i⟩

/-- Realize the piece of the first containing chart as a reduced subvariety. -/
abbrev piece (i : Fin C.count) : Variety.Object ℝ := Variety.closedObject _ (C.pieceClosed i)

/-- Each piece is closed in the domain of the étale chart used on it. -/
abbrev pieceInChart (i : Fin C.count) : Variety.Morphism (C.piece i) (C.chartObject i) :=
  Variety.closedInclusion _ (C.pieceClosed i)

/-- Each piece inherits affineness from its chart domain. -/
theorem piece_affine (i : Fin C.count) : IsAffine (C.piece i).scheme := by
  let : IsAffine (C.chartObject i).scheme := Variety.openObject_isAffine X _ (C.isAffine i)
  exact Variety.closedObject_isAffine _ _

/-- The locally closed inclusion of a piece in the original variety. -/
def pieceInclusion (i : Fin C.count) : Variety.Morphism (C.piece i) X :=
  (Variety.openInclusion X (C.opens i)).comp (C.pieceInChart i)

/-- The range of the immersion is exactly the locus assigned to its chart. -/
theorem pieceInclusion_range (i : Fin C.count) :
    Set.range (C.pieceInclusion i).hom = orderedOpenPiece C.opens i := by
  change Set.range ((C.opens i).ι ∘ (C.pieceInChart i).hom) = orderedOpenPiece C.opens i
  rw [Set.range_comp, Variety.closedInclusion_range]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hx.1⟩, hx, rfl⟩

/-- The disjoint affine partition used in **Lemma 3.26**. Its pieces are
closed in their respective chart domains and locally closed in the variety. -/
def affinePresentation : Variety.AffinePresentation X where
  presentation :=
    { index := Fin C.count
      finite := inferInstance
      piece := C.piece
      inclusion := C.pieceInclusion
      immersion := fun i => by
        let := Variety.closedInclusion_isClosedImmersion (C.chartObject i) (C.pieceClosed i)
        change IsImmersion ((C.pieceInChart i).hom ≫ (C.opens i).ι)
        infer_instance
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simpa only [C.pieceInclusion_range, Set.mem_univ, true_iff] using
          orderedOpenPiece_unique C.opens C.covers x }
  affine := C.piece_affine

end Cover

/-- The étale charts of **Lemma 3.26** have finite fibers on points over
any field extension of the reals. The fiber algebra over the given point is
étale over a field, hence is finite-dimensional. -/
theorem finite_fieldPoint_fiber {X Y : Variety.Object ℝ} [IsAffine X.scheme] [IsAffine Y.scheme]
    (f : Variety.Morphism X Y) (hf : Etale f.hom) (K : Type) [Field K] [Algebra ℝ K]
    (y : Variety.FieldPoint Y K) : {x : Variety.FieldPoint X K | Variety.fieldPointMap f x = y}.Finite := by
  let R := Γ(Y.scheme, ⊤)
  let S := Γ(X.scheme, ⊤)
  let q : R →+* S := (affineAlgebraMap f).toRingHom
  let yRing : R →+* K := (affineRingPointEquiv Y K y).toRingHom
  let : Algebra R S := q.toAlgebra
  let : Algebra R K := yRing.toAlgebra
  have hq : q.Etale := by
    let : Etale f.hom := hf
    have h := f.hom.etale_appLE (isAffineOpen_top Y.scheme) (isAffineOpen_top X.scheme)
      (by simp : (⊤ : X.scheme.Opens) ≤ f.hom ⁻¹ᵁ (⊤ : Y.scheme.Opens))
    change ((f.hom.appTop ≫ X.scheme.presheaf.map (𝟙 _)).hom).Etale at h
    have he := X.scheme.presheaf.map_id (Opposite.op (⊤ : X.scheme.Opens))
    rw [he, Category.comp_id] at h
    exact h
  let : Algebra.Etale R S := hq.toAlgebra
  let : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free _ _
  let F := {x : Variety.FieldPoint X K | Variety.fieldPointMap f x = y}
  let coord (x : F) : S →ₐ[R] K :=
    { toRingHom := (affineRingPointEquiv X K x.val).toRingHom
      commutes' := fun r => by
        have h := affineRingPointEquiv_map K f x.val
        change affineRingPointEquiv Y K (Variety.fieldPointMap f x.val) = _ at h
        rw [x.property] at h
        exact (AlgHom.congr_fun h r).symm }
  let e := Algebra.TensorProduct.liftEquivRight R K S K
  have hc : Function.Injective coord := by
    intro a b h
    apply Subtype.ext
    apply (affineRingPointEquiv X K).injective
    ext r
    exact AlgHom.congr_fun h r
  exact Set.finite_coe_iff.mp (Finite.of_injective (e ∘ coord) (e.injective.comp hc))

/-- A global section vanishes at a field-valued point exactly when the
underlying scheme point lies outside the section's basic open. -/
theorem mem_basicOpen_fieldPoint {W : Variety.Object ℝ} [IsAffine W.scheme]
    (K : Type) [Field K] [Algebra ℝ K] (x : Variety.FieldPoint W K) (s : Γ(W.scheme, ⊤)) :
    x.val (default : PrimeSpectrum K) ∈ W.scheme.basicOpen s ↔
      affineRingPointEquiv W K x s ≠ 0 := by
  change (default : PrimeSpectrum K) ∈ x.val ⁻¹ᵁ W.scheme.basicOpen s ↔ _
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  change (Scheme.ΓSpecIso (.of K)).hom (x.val.appTop s) ∉ (default : PrimeSpectrum K).asIdeal ↔ _
  have h : (default : PrimeSpectrum K).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [h, Ideal.mem_bot]
  rfl

section ZeroPatterns

variable (W : Variety.Object ℝ) {n : ℕ} (s : Fin n → Γ(W.scheme, ⊤))

/-- The locus in an affine chart with the indicated vanishing coordinates.
A `true` entry is a coordinate to be translated by one in **Lemma 3.26**. -/
def zeroPatternLocus (mask : Fin n → Bool) : Set W.scheme :=
  {x | ∀ j, x ∉ W.scheme.basicOpen (s j) ↔ mask j = true}

private def nonzeroOpen (mask : Fin n → Bool) : W.scheme.Opens :=
  W.scheme.basicOpen (∏ j ∈ Finset.univ.filter (fun j => mask j = false), s j)

private theorem mem_nonzeroOpen (mask : Fin n → Bool) (x : W.scheme) :
    x ∈ nonzeroOpen W s mask ↔ ∀ j, mask j = false → x ∈ W.scheme.basicOpen (s j) := by
  simp only [nonzeroOpen, Scheme.mem_basicOpen_top, map_prod, IsUnit.prod_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]

private theorem zeroPattern_subset (mask : Fin n → Bool) :
    zeroPatternLocus W s mask ⊆ nonzeroOpen W s mask := by
  intro x hx
  apply (mem_nonzeroOpen W s mask x).mpr
  intro j hj
  by_contra hn
  have h := (hx j).mp hn
  simp [hj] at h

private theorem zeroPattern_closed (mask : Fin n → Bool) :
    IsClosed {x : nonzeroOpen W s mask | x.val ∈ zeroPatternLocus W s mask} := by
  have he : {x : nonzeroOpen W s mask | x.val ∈ zeroPatternLocus W s mask} =
      ⋂ j : Fin n, ⋂ (_ : mask j = true),
        {x : nonzeroOpen W s mask | x.val ∉ W.scheme.basicOpen (s j)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, zeroPatternLocus]
    constructor
    · exact fun h j hj => (h j).mpr hj
    · intro h j
      refine ⟨fun hn => ?_, h j⟩
      cases hj : mask j
      · exact False.elim (hn ((mem_nonzeroOpen W s mask x.val).mp x.property j hj))
      · rfl
  rw [he]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    ((W.scheme.basicOpen (s j)).isOpen.preimage continuous_subtype_val).isClosed_compl

/-- A reduced affine subvariety of the zero-pattern locus for the translations
of **Lemma 3.26**. The locus is closed in the basic open where the prescribed
nonzero coordinates are simultaneously nonzero. -/
theorem exists_zeroPatternPiece [IsAffine W.scheme] (mask : Fin n → Bool) :
    ∃ (Y : Variety.Object ℝ) (i : Variety.Morphism Y W),
      IsImmersion i.hom ∧ IsAffine Y.scheme ∧ Set.range i.hom = zeroPatternLocus W s mask :=
  Variety.AffinePresentation.affine_closed_piece W (nonzeroOpen W s mask)
    ((isAffineOpen_top W.scheme).basicOpen _) _ (zeroPattern_subset W s mask)
    (zeroPattern_closed W s mask)

/-- Every point of the original affine piece belongs to exactly one pattern. -/
theorem zeroPattern_unique (x : W.scheme) : ∃! mask, x ∈ zeroPatternLocus W s mask := by
  classical
  let mask (j : Fin n) : Bool := decide (x ∉ W.scheme.basicOpen (s j))
  refine ⟨mask, fun j => by simp [mask], fun b hb => ?_⟩
  funext j
  have hj := hb j
  by_cases h : x ∈ W.scheme.basicOpen (s j) <;> simp_all [mask]

end ZeroPatterns

namespace Cover

open SmoothProjectiveGeometry (affineCoordinates)

variable {X : Variety.Object ℝ} (C : Cover X)

/-- The indices specify the first containing chart and its zero-coordinate pattern. -/
abbrev Index := Σ i : Fin C.count, Fin (C.dim i) → Bool

private def sections (i : Fin C.count) (j : Fin (C.dim i)) : Γ((C.piece i).scheme, ⊤) :=
  affineAlgebraMap ((C.chart i).comp (C.pieceInChart i))
    (affineSpaceCoordEquiv ℝ (C.dim i) (MvPolynomial.X j))

private theorem exists_refinedPiece (a : C.Index) :
    ∃ (Y : Variety.Object ℝ) (i : Variety.Morphism Y (C.piece a.1)),
      IsImmersion i.hom ∧ IsAffine Y.scheme ∧
        Set.range i.hom = zeroPatternLocus (C.piece a.1) (C.sections a.1) a.2 := by
  let := C.piece_affine a.1
  exact exists_zeroPatternPiece _ _ a.2

/-- The affine locally closed piece for a chart and a zero pattern in **Lemma 3.26**. -/
def refinedPiece (a : C.Index) : Variety.Object ℝ := (C.exists_refinedPiece a).choose

private def refinedInPiece (a : C.Index) : Variety.Morphism (C.refinedPiece a) (C.piece a.1) :=
  (C.exists_refinedPiece a).choose_spec.choose

private theorem refinedInPiece_immersion (a : C.Index) : IsImmersion (C.refinedInPiece a).hom :=
  (C.exists_refinedPiece a).choose_spec.choose_spec.1

private theorem refinedInPiece_range (a : C.Index) :
    Set.range (C.refinedInPiece a).hom = zeroPatternLocus (C.piece a.1) (C.sections a.1) a.2 :=
  (C.exists_refinedPiece a).choose_spec.choose_spec.2.2

/-- The refined piece is affine. -/
theorem refinedPiece_affine (a : C.Index) : IsAffine (C.refinedPiece a).scheme :=
  (C.exists_refinedPiece a).choose_spec.choose_spec.2.1

/-- The inclusion of the refined piece in the domain of its étale chart. -/
def refinedInChart (a : C.Index) : Variety.Morphism (C.refinedPiece a) (C.chartObject a.1) :=
  (C.pieceInChart a.1).comp (C.refinedInPiece a)

/-- Each refined piece is immersed in the domain of its chart. -/
theorem refinedInChart_immersion (a : C.Index) : IsImmersion (C.refinedInChart a).hom := by
  let := C.refinedInPiece_immersion a
  let := Variety.closedInclusion_isClosedImmersion (C.chartObject a.1) (C.pieceClosed a.1)
  change IsImmersion ((C.refinedInPiece a).hom ≫ (C.pieceInChart a.1).hom)
  infer_instance

/-- The refined immersion into the smooth variety factors through its open chart. -/
def refinedInclusion (a : C.Index) : Variety.Morphism (C.refinedPiece a) X :=
  (Variety.openInclusion X (C.opens a.1)).comp (C.refinedInChart a)

/-- The finite refinement in **Lemma 3.26** consists of locally closed immersions. -/
theorem refinedInclusion_immersion (a : C.Index) : IsImmersion (C.refinedInclusion a).hom := by
  let := C.refinedInChart_immersion a
  let := Variety.openInclusion_isOpenImmersion X (C.opens a.1)
  change IsImmersion ((C.refinedInChart a).hom ≫ (Variety.openInclusion X (C.opens a.1)).hom)
  infer_instance

private theorem refinedInclusion_apply (a : C.Index) (z : (C.refinedPiece a).scheme) :
    (C.refinedInclusion a).hom z = (C.pieceInclusion a.1).hom ((C.refinedInPiece a).hom z) := rfl

/-- Refine the ordered chart partition in **Lemma 3.26** by the zero patterns.
Each point belongs to one affine immersed piece and uses the accompanying chart. -/
theorem refined_partition (x : X.scheme) :
    ∃! a : C.Index, x ∈ Set.range (C.refinedInclusion a).hom := by
  have hc (i : Fin C.count) : IsImmersion (C.pieceInclusion i).hom :=
    C.affinePresentation.presentation.immersion i
  have hpart : ∃! i : Fin C.count, x ∈ Set.range (C.pieceInclusion i).hom := by
    simpa only [C.pieceInclusion_range] using orderedOpenPiece_unique C.opens C.covers x
  obtain ⟨i, ⟨z, rfl⟩, hi⟩ := hpart
  obtain ⟨mask, hmask, hm⟩ := zeroPattern_unique (C.piece i) (C.sections i) z
  have hz : z ∈ Set.range (C.refinedInPiece ⟨i, mask⟩).hom := by
    rw [C.refinedInPiece_range]
    exact hmask
  refine ⟨⟨i, mask⟩, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hz
    exact ⟨w, (C.refinedInclusion_apply ⟨i, mask⟩ w).trans (congrArg (C.pieceInclusion i).hom hw)⟩
  · rintro ⟨j, b⟩ ⟨w, hw⟩
    rw [C.refinedInclusion_apply] at hw
    have he := hi j ⟨(C.refinedInPiece ⟨j, b⟩).hom w, hw⟩
    subst j
    let := hc i
    have hw' : (C.refinedInPiece ⟨i, b⟩).hom w = z :=
      (C.pieceInclusion i).hom.isEmbedding.injective hw
    have hz' : z ∈ Set.range (C.refinedInPiece ⟨i, b⟩).hom := ⟨w, hw'⟩
    rw [C.refinedInPiece_range] at hz'
    exact Sigma.ext rfl (heq_of_eq (hm b hz'))

attribute [local instance] Variety.RealPointComparison.affineSpace_isAffine

/-- A point of a refined piece has precisely the indicated zero coordinates
under its unshifted étale chart, over any field extension of the reals. -/
theorem refined_zeros (a : C.Index) (K : Type) [Field K] [Algebra ℝ K]
    (x : Variety.FieldPoint (C.refinedPiece a) K) (j : Fin (C.dim a.1)) :
    affineCoordinates (C.dim a.1)
      (Variety.fieldPointMap (C.chart a.1) (Variety.fieldPointMap (C.refinedInChart a) x)) j = 0 ↔
        a.2 j = true := by
  let := C.piece_affine a.1
  let y := Variety.fieldPointMap (C.refinedInPiece a) x
  have hy : y.val (default : PrimeSpectrum K) ∈ Set.range (C.refinedInPiece a).hom :=
    ⟨x.val (default : PrimeSpectrum K), rfl⟩
  rw [C.refinedInPiece_range] at hy
  have hz := (not_congr (mem_basicOpen_fieldPoint K y (C.sections a.1 j))).symm.trans (hy j)
  rw [not_ne_iff] at hz
  have he : Variety.fieldPointMap (C.chart a.1) (Variety.fieldPointMap (C.refinedInChart a) x) =
      Variety.fieldPointMap ((C.chart a.1).comp (C.pieceInChart a.1)) y := by
    simp only [refinedInChart, Variety.fieldPointMap_comp, y]
  rw [he]
  have h := AlgHom.congr_fun (affineRingPointEquiv_map K
    ((C.chart a.1).comp (C.pieceInChart a.1)) y)
      (affineSpaceCoordEquiv ℝ (C.dim a.1) (MvPolynomial.X j))
  change affineCoordinates (C.dim a.1)
      (Variety.fieldPointMap ((C.chart a.1).comp (C.pieceInChart a.1)) y) j =
    affineRingPointEquiv (C.piece a.1) K y (C.sections a.1 j) at h
  rw [h]
  exact hz

end Cover

end MotivicMilnor.Section3.SmoothProjectiveEtaleCover
