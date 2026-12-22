import MilnorSection3.Poincare.RealModels
import MilnorSection3.Poincare.NonsingularModels
import MilnorSection3.Poincare.Theorem323

/-!
# Section 3.5 · The real points of a smooth projective variety

Let `X` be a connected smooth projective variety over a real closed field `R`. A bounded affine
model of its real points, when nonempty, is a closed bounded nonsingular algebraic set of the
dimension of `X`. The real points outside a proper closed subvariety are dense, and when `X` has
real points, those inside the subvariety form a set of smaller dimension.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3.SmoothProjectiveModels

open AlgebraicSets NonsingularModels

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

/-- The ideal of a model of a connected smooth projective variety with real points is prime. -/
theorem isPrime_ideal {X : SmoothProjective R} (M : RealModel X.X)
    (hX : Nonempty (Variety.Point X.X)) : M.ideal.IsPrime := by
  have := X.irreducible
  have := X.X.reduced
  have := isIntegral_of_irreducibleSpace_of_isReduced X.X.scheme
  have := M.openImmersion
  obtain ⟨p⟩ := hX
  obtain ⟨q, _⟩ := M.surjective_points p
  have : Nonempty (affineVariety M.ideal M.radical).scheme :=
    ⟨q.val (default : PrimeSpectrum R)⟩
  have h := isIntegral_of_isOpenImmersion M.inclusion.hom
  exact (Ideal.Quotient.isDomain_iff_prime M.ideal).mp ((affine_isIntegral_iff _).mp h)

/-- The common zeros of the ideal of a model are the points of its carrier. -/
theorem zeros_ideal {X : Variety.Object R} (M : RealModel X) : zeros M.ideal = M.carrier := by
  rfl

/-- A model of a smooth variety is smooth at each of its real points. -/
theorem smoothAt {X : SmoothProjective R} (M : RealModel X.X) (p : Fin M.arity → R)
    (hp : p ∈ zeros M.ideal) : SmoothAt M.ideal p hp := by
  let A := MvPolynomial (Fin M.arity) R ⧸ M.ideal
  have := M.openImmersion
  have hm : Smooth (Spec.algebraMap R A) := by
    change Smooth (affineVariety M.ideal M.radical).toBase
    rw [← M.inclusion.overBase]
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @Smooth)
      M.inclusion.hom X.X.toBase X.smooth
  have : Algebra.Smooth R A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hm)
  dsimp only [SmoothAt, Algebra.IsSmoothAt]
  infer_instance

/-- The bounded models of a connected smooth projective variety with real points are closed bounded
nonsingular algebraic sets. -/
theorem isClosedBoundedNonsingular {X : SmoothProjective R} (M : RealModel X.X)
    (hM : IsCoordinateBounded M.carrier) (hX : Nonempty (Variety.Point X.X)) :
    IsClosedBoundedNonsingularAlgebraicSet M.carrier := by
  have := isPrime_ideal M hX
  obtain ⟨x⟩ := hX
  have hne : M.carrier.Nonempty := ⟨_, (M.pointEquiv.symm x).property⟩
  rw [← zeros_ideal M] at hne hM ⊢
  exact (isClosedBoundedNonsingular_zeros M.ideal hne hM (smoothAt M)).1

private def modelPrime {X : Variety.Object R} (M : RealModel X) (x : M.carrier) :
    PrimeSpectrum (MvPolynomial (Fin M.arity) R ⧸ M.ideal) :=
  ⟨RingHom.ker (RealPointDensity.evalQuotient M.ideal x.val x.property), RingHom.ker_isPrime _⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [TopologicalSpace R]
  [OrderTopology R] in
private theorem pointEquiv_schemePoint {X : Variety.Object R} (M : RealModel X)
    (x : M.carrier) :
    (M.pointEquiv x).val (default : PrimeSpectrum R) = M.inclusion.hom (modelPrime M x) := by
  let f := RealPointDensity.evalQuotient M.ideal x.val x.property
  let j : Spec (.of (MvPolynomial (Fin M.arity) R ⧸ M.ideal)) ⟶ X.scheme := M.inclusion.hom
  change j (Spec.map (CommRingCat.ofHom f.toRingHom) (default : PrimeSpectrum R)) =
    j (modelPrime M x)
  congr 1
  apply PrimeSpectrum.ext
  change Ideal.comap f.toRingHom (default : PrimeSpectrum R).asIdeal = RingHom.ker f
  rw [show (default : PrimeSpectrum R) = ⊥ from Subsingleton.elim _ _, PrimeSpectrum.asIdeal_bot]
  rfl

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [TopologicalSpace R]
  [OrderTopology R] in
private theorem exists_closed_equations {X : SmoothProjective R} (M : RealModel X.X)
    {Z : Variety.Object R} (i : Variety.Morphism Z X.X) [IsClosedImmersion i.hom]
    (hi : Set.range i.hom ≠ Set.univ) (hX : Nonempty (Variety.Point X.X)) :
    ∃ K : Ideal (MvPolynomial (Fin M.arity) R), ¬ K ≤ M.ideal ∧
      ∀ q ∈ K, ∀ x ∈ (M.closed i).carrier, MvPolynomial.eval x q = 0 := by
  let A := MvPolynomial (Fin M.arity) R ⧸ M.ideal
  let j : Spec (.of A) ⟶ X.X.scheme := M.inclusion.hom
  have : IsOpenImmersion j := M.openImmersion
  have := X.irreducible
  have hne : (Set.range j).Nonempty := by
    obtain ⟨p⟩ := hX
    obtain ⟨q, _⟩ := M.surjective_points p
    exact ⟨_, q.val (default : PrimeSpectrum R), rfl⟩
  have hd := j.isOpenEmbedding.isOpen_range.dense hne
  have hclosed := i.hom.isClosedEmbedding.isClosed_range
  have hproper : j ⁻¹' Set.range i.hom ≠ Set.univ := by
    intro h
    have hsub : Set.range j ⊆ Set.range i.hom := by
      rintro _ ⟨y, rfl⟩
      exact (show y ∈ j ⁻¹' Set.range i.hom by
        rw [h]
        exact Set.mem_univ y)
    have hc := closure_minimal hsub hclosed
    rw [hd.closure_eq] at hc
    exact hi (Set.eq_univ_of_univ_subset hc)
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (j ⁻¹' Set.range i.hom)).mp
    (hclosed.preimage j.continuous)
  refine ⟨I.comap (Ideal.Quotient.mk M.ideal), ?_, ?_⟩
  · intro h
    have hbot : I = ⊥ := by
      apply le_antisymm _ bot_le
      intro a ha
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)
    exact hproper (hI.trans (hbot ▸ PrimeSpectrum.zeroLocus_bot))
  · intro q hq x hx
    let y : M.carrier := ⟨x, M.carrier_closed_subset i hx⟩
    have hrange : M.pointEquiv y ∈ Set.range (Variety.pointMap i) :=
      ⟨_, M.closed_pointEquiv i ⟨x, hx⟩⟩
    have hmem := (Variety.mem_range_pointMap_of_immersion_iff i _).mp hrange
    rw [pointEquiv_schemePoint] at hmem
    have hpre : modelPrime M y ∈ j ⁻¹' Set.range i.hom := hmem
    have hp : modelPrime M y ∈ PrimeSpectrum.zeroLocus (I : Set A) := hI ▸ hpre
    exact RingHom.mem_ker.mp (hp hq)

/-- The real points outside a proper closed subvariety are dense. -/
theorem subset_closure_diff {X : SmoothProjective R} (M : RealModel X.X) {Z : Variety.Object R}
    (i : Variety.Morphism Z X.X) [IsClosedImmersion i.hom] (hi : Set.range i.hom ≠ Set.univ) :
    M.carrier ⊆ closure (M.carrier \ (M.closed i).carrier) := by
  by_cases hX : Nonempty (Variety.Point X.X)
  · have := isPrime_ideal M hX
    obtain ⟨K, hK, hvan⟩ := exists_closed_equations M i hi hX
    have hd := dense_nonvanishing M.ideal (smoothAt M) K hK
    rw [zeros_ideal] at hd
    refine hd.trans (closure_mono ?_)
    rintro x ⟨hx, q, hq, hqnx⟩
    exact ⟨hx, fun hxc => hqnx (hvan q hq x hxc)⟩
  · intro x hx
    exact (hX ⟨M.pointEquiv ⟨x, hx⟩⟩).elim

/-- The real points of a proper closed subvariety form a set of smaller dimension. -/
theorem dim_closed_lt {X : SmoothProjective R} (M : RealModel X.X) {Z : Variety.Object R}
    (i : Variety.Morphism Z X.X) [IsClosedImmersion i.hom] (hi : Set.range i.hom ≠ Set.univ)
    (hX : Nonempty (Variety.Point X.X)) : dim (M.closed i).carrier < dim M.carrier := by
  have := isPrime_ideal M hX
  obtain ⟨K, hK, hvan⟩ := exists_closed_equations M i hi hX
  obtain ⟨p⟩ := hX
  let x := M.pointEquiv.symm p
  have hx : x.val ∈ zeros M.ideal := x.property
  rw [← zeros_ideal M]
  exact dim_lt M.ideal x.val hx (smoothAt M x.val hx) K hK (M.carrier_closed_subset i) hvan

/-- If a nonempty open subset of a connected smooth projective variety has no real points, then neither
has the variety. -/
theorem isEmpty_point_of_openObject (X : SmoothProjective R) (U : X.X.scheme.Opens)
    (hU : (U : Set X.X.scheme).Nonempty)
    (h : IsEmpty (Variety.Point (Variety.openObject X.X U))) : IsEmpty (Variety.Point X.X) := by
  let Z : TopologicalSpace.Closeds X.X.scheme := ⟨(U : Set X.X.scheme)ᶜ, U.isOpen.isClosed_compl⟩
  let i := Variety.closedInclusion X.X Z
  have : IsClosedImmersion i.hom := Variety.closedInclusion_isClosedImmersion X.X Z
  have hi : Set.range i.hom = (U : Set X.X.scheme)ᶜ := Variety.closedInclusion_range X.X Z
  obtain ⟨u, hu⟩ := hU
  have hproper : Set.range i.hom ≠ Set.univ := by
    rw [hi]
    intro he
    have hu' : u ∈ (U : Set X.X.scheme)ᶜ := he.symm ▸ Set.mem_univ u
    exact hu' hu
  let M := (exists_closedBounded_model X.X X.projective).choose
  have hsub : M.carrier ⊆ (M.closed i).carrier := by
    intro x hx
    rw [M.carrier_closed i]
    refine ⟨hx, (Variety.mem_range_pointMap_of_immersion_iff i _).2 ?_⟩
    rw [hi]
    intro hxU
    have := Variety.openInclusion_isOpenImmersion X.X U
    exact h.false ((Variety.pointImmersionEquiv (Variety.openInclusion X.X U)).symm
      ⟨M.pointEquiv ⟨x, hx⟩, Variety.openInclusion_range X.X U ▸ hxU⟩)
  have hdense := subset_closure_diff M i hproper
  rw [Set.sdiff_eq_empty.mpr hsub, closure_empty] at hdense
  exact ⟨fun p => hdense (M.pointEquiv.symm p).property⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [TopologicalSpace R]
  [OrderTopology R] in
private theorem ringKrullDim_stalk_pointMap {S T : Variety.Object R}
    (f : Variety.Morphism S T) [IsOpenImmersion f.hom] (p : Variety.Point S) :
    ringKrullDim (T.scheme.presheaf.stalk ((Variety.pointMap f p).val (default : PrimeSpectrum R))) =
      ringKrullDim (S.scheme.presheaf.stalk (p.val (default : PrimeSpectrum R))) := by
  change ringKrullDim (T.scheme.presheaf.stalk (f.hom (p.val (default : PrimeSpectrum R)))) = _
  exact ringKrullDim_eq_of_ringEquiv
    (asIso (f.hom.stalkMap (p.val (default : PrimeSpectrum R)))).commRingCatIsoToRingEquiv

private theorem dim_carrier_eq_stalk {X : SmoothProjective R} (M : RealModel X.X)
    (p : Variety.Point X.X) :
    dim M.carrier = ringKrullDim (X.X.scheme.presheaf.stalk (p.val (default : PrimeSpectrum R))) := by
  have := isPrime_ideal M ⟨p⟩
  obtain ⟨x, rfl⟩ := M.pointEquiv.surjective p
  have hx : x.val ∈ zeros M.ideal := x.property
  have hsm := smoothAt M x.val hx
  obtain ⟨d, hd⟩ := exists_dim M.ideal
  have hM : dim M.carrier = d := by
    rw [← zeros_ideal M, dim]
    change ringKrullDim (MvPolynomial (Fin M.arity) R ⧸ vanishingIdeal (zeros M.ideal)) = _
    rw [vanishingIdeal_zeros M.ideal x.val hx hsm, hd]
  let A := MvPolynomial (Fin M.arity) R ⧸ M.ideal
  let a := modelPrime M x
  let i : Spec (.of A) ⟶ X.X.scheme := M.inclusion.hom
  have hi : IsOpenImmersion i := M.openImmersion
  have : IsIso (i.stalkMap a) := (IsOpenImmersion.iff_isIso_stalkMap.mp hi).2 a
  let e := asIso (i.stalkMap a) ≪≫ Spec.stalkIso (.of A) a
  have hloc : ringKrullDim (Localization.AtPrime a.asIdeal) = d :=
    ringKrullDim_localization M.ideal x.val hx hsm hd
  rw [pointEquiv_schemePoint, hM]
  exact hloc.symm.trans (ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv).symm

/-- Two connected smooth projective varieties with isomorphic nonempty open subvarieties have real point
sets of the same dimension, when the first has a real point; then the second has one as well. -/
theorem dim_eq_of_iso_open {X Y : SmoothProjective R} (M : RealModel X.X) (N : RealModel Y.X)
    (hX : Nonempty (Variety.Point X.X)) (U : X.X.scheme.Opens) (V : Y.X.scheme.Opens)
    (hU : (U : Set X.X.scheme).Nonempty)
    (e : Variety.Iso (Variety.openObject X.X U) (Variety.openObject Y.X V)) :
    Nonempty (Variety.Point Y.X) ∧ dim M.carrier = dim N.carrier := by
  have hOpen : Nonempty (Variety.Point (Variety.openObject X.X U)) := by
    by_contra h
    exact (isEmpty_point_of_openObject X U hU (not_nonempty_iff.mp h)).false hX.some
  let p := hOpen.some
  let q := Variety.pointMap e.toMorphism p
  let i := Variety.openInclusion X.X U
  let j := Variety.openInclusion Y.X V
  have : IsOpenImmersion i.hom := Variety.openInclusion_isOpenImmersion X.X U
  have : IsOpenImmersion j.hom := Variety.openInclusion_isOpenImmersion Y.X V
  have : IsOpenImmersion e.toMorphism.hom := inferInstanceAs (IsOpenImmersion e.iso.hom)
  refine ⟨⟨Variety.pointMap j q⟩, ?_⟩
  rw [dim_carrier_eq_stalk M (Variety.pointMap i p),
    dim_carrier_eq_stalk N (Variety.pointMap j q),
    ringKrullDim_stalk_pointMap i p, ringKrullDim_stalk_pointMap j q]
  exact (ringKrullDim_stalk_pointMap e.toMorphism p).symm

/-- A closed bounded model of the real points of a smooth projective variety. -/
def model (X : SmoothProjective R) : RealModel X.X :=
  (exists_closedBounded_model X.X X.projective).choose

/-- The chosen model is closed and bounded. -/
theorem model_isClosedBounded (X : SmoothProjective R) :
    (model X).object.IsClosedBounded :=
  ⟨(exists_closedBounded_model X.X X.projective).choose_spec.1,
    (exists_closedBounded_model X.X X.projective).choose_spec.2⟩

/-- The Poincaré polynomial of the real points of a smooth projective variety. -/
def polynomial (X : SmoothProjective R) : Polynomial ℤ :=
  Theorem323.poincareF2 (model X).object

end MotivicMilnor.Section3.SmoothProjectiveModels
