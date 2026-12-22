import MilnorSection3.Poincare.SmoothProjectiveModels
import MilnorSection3.Poincare.AlgebraicSetUnions

/-!
# Poincaré polynomials of modification squares

The Poincaré polynomial of the real points of a smooth projective variety is invariant under
isomorphism and vanishes when there are no real points. In a modification square the projection
of real models is surjective and restricts to a bijection between the complements of the
exceptional locus and the centre. The Betti number identity for the resulting pairs gives the
polynomial relation.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3.SmoothProjectiveModels

open AlgebraicSets Semialgebraic SemialgebraicHomology

private def restrictIso {k : Type} [Field k] {X Y : Variety.Object k}
    (f : Variety.Morphism Y X) (U : X.scheme.Opens) [IsIso (f.hom ∣_ U)] :
    Variety.Iso (Variety.openObject Y (f.hom ⁻¹ᵁ U)) (Variety.openObject X U) where
  iso := show (f.hom ⁻¹ᵁ U).toScheme ≅ U.toScheme from asIso (f.hom ∣_ U)
  overBase := by
    change (f.hom ∣_ U) ≫ U.ι ≫ X.toBase = (f.hom ⁻¹ᵁ U).ι ≫ Y.toBase
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, f.overBase]

private theorem restrictIso_pointMap {k : Type} [Field k] {X Y : Variety.Object k}
    (f : Variety.Morphism Y X) (U : X.scheme.Opens) [IsIso (f.hom ∣_ U)]
    (p : Variety.Point (Variety.openObject Y (f.hom ⁻¹ᵁ U))) :
    (Variety.pointOpenEquiv X U (Variety.pointIsoEquiv (restrictIso f U) p)).val =
      Variety.pointMap f (Variety.pointOpenEquiv Y (f.hom ⁻¹ᵁ U) p).val := by
  apply Subtype.ext
  let q : Spec (.of k) ⟶ (f.hom ⁻¹ᵁ U).toScheme := p.val
  change (q ≫ (f.hom ∣_ U)) ≫ U.ι = (q ≫ (f.hom ⁻¹ᵁ U).ι) ≫ f.hom
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc]

private theorem pointMap_bijOn_of_restrictIso {k : Type} [Field k] {X Y : Variety.Object k}
    (f : Variety.Morphism Y X) (U : X.scheme.Opens) [IsIso (f.hom ∣_ U)] :
    Set.BijOn (Variety.pointMap f)
      {p : Variety.Point Y | p.val (default : PrimeSpectrum k) ∈ f.hom ⁻¹ᵁ U}
      {p : Variety.Point X | p.val (default : PrimeSpectrum k) ∈ U} := by
  let V := f.hom ⁻¹ᵁ U
  let eY := Variety.pointOpenEquiv Y V
  let eX := Variety.pointOpenEquiv X U
  let e := Variety.pointIsoEquiv (restrictIso f U)
  have comm (p : Variety.Point (Variety.openObject Y V)) :
      (eX (e p)).val = Variety.pointMap f (eY p).val :=
    restrictIso_pointMap f U p
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    let r := eY.symm ⟨p, hp⟩
    have hr : (eY r).val = p := congrArg Subtype.val (eY.apply_symm_apply ⟨p, hp⟩)
    rw [← hr, ← comm]
    exact (eX (e r)).property
  · intro p hp q hq hpq
    let r := eY.symm ⟨p, hp⟩
    let s := eY.symm ⟨q, hq⟩
    have hr : (eY r).val = p := congrArg Subtype.val (eY.apply_symm_apply ⟨p, hp⟩)
    have hs : (eY s).val = q := congrArg Subtype.val (eY.apply_symm_apply ⟨q, hq⟩)
    have hrs : r = s := e.injective (eX.injective (Subtype.ext (by rw [comm, comm, hr, hs, hpq])))
    rw [← hr, ← hs, hrs]
  · intro q hq
    let r := e.symm (eX.symm ⟨q, hq⟩)
    refine ⟨(eY r).val, (eY r).property, ?_⟩
    rw [← comm]
    exact congrArg Subtype.val (show eX (e r) = ⟨q, hq⟩ by simp [r])

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

omit [IsRealClosed R] in
private theorem closed_isClosedBounded {X Z : Variety.Object R} (M : RealModel X)
    (i : Variety.Morphism Z X) [IsClosedImmersion i.hom] (hM : M.object.IsClosedBounded) :
    (M.closed i).object.IsClosedBounded := by
  refine ⟨(M.closed i).isAlgebraicSet.isClosed, ?_⟩
  obtain ⟨b, hb, hbound⟩ := hM.isBounded
  exact ⟨b, hb, fun x hx => hbound x (M.carrier_closed_subset i hx)⟩

omit [IsStrictOrderedRing R] [IsRealClosed R] [TopologicalSpace R] [OrderTopology R] in
private theorem mem_closed_carrier_iff {X Z : Variety.Object R} (M : RealModel X)
    (i : Variety.Morphism Z X) [IsClosedImmersion i.hom] (x : M.object) :
    x.val ∈ (M.closed i).carrier ↔
      (M.pointEquiv x).val (default : PrimeSpectrum R) ∈ Set.range i.hom := by
  rw [M.carrier_closed i, ← Variety.mem_range_pointMap_of_immersion_iff i]
  change (∃ hx : x.val ∈ M.carrier,
    M.pointEquiv ⟨x.val, hx⟩ ∈ Set.range (Variety.pointMap i)) ↔ _
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.property, h⟩⟩

omit [IsStrictOrderedRing R] [IsRealClosed R] [OrderTopology R] in
private theorem map_mem_centre_iff (S : ModificationSquare R)
    [IsClosedImmersion S.centre.hom] [IsClosedImmersion S.exceptional.hom]
    (M : RealModel S.X.X) (N : RealModel S.Y.X) (f : Semialgebraic.ContinuousMap N.object M.object)
    (hf : ∀ x, M.pointEquiv (f x) = Variety.pointMap S.projection (N.pointEquiv x))
    (x : N.object) : (f x).val ∈ (M.closed S.centre).carrier ↔
      x.val ∈ (N.closed S.exceptional).carrier := by
  rw [mem_closed_carrier_iff, mem_closed_carrier_iff, hf x]
  change (N.pointEquiv x).val (default : PrimeSpectrum R) ∈
    S.projection.hom ⁻¹' Set.range S.centre.hom ↔ _
  rw [S.preimage_centre]

private theorem surjective_of_dense_complement (hI : ClosedBoundedImages R)
    {X : SmoothProjective R} {Y Z : Variety.Object R} (M : RealModel X.X) (N : RealModel Y)
    (i : Variety.Morphism Z X.X) [IsClosedImmersion i.hom] (hi : Set.range i.hom ≠ Set.univ)
    (hN : N.object.IsClosedBounded) (f : Semialgebraic.ContinuousMap N.object M.object)
    (hAway : ∀ y : M.object, y.val ∉ (M.closed i).carrier → ∃ x : N.object, f x = y) :
    Function.Surjective f := by
  have hRange : M.carrier \ (M.closed i).carrier ⊆ Set.range (fun x => (f x).val) := by
    rintro y ⟨hy, hyOutside⟩
    obtain ⟨x, hx⟩ := hAway ⟨y, hy⟩ hyOutside
    exact ⟨x, congrArg Subtype.val hx⟩
  have hClosed := (hI N.object M.object f hN).1
  have hCover := (subset_closure_diff M i hi).trans (closure_minimal hRange hClosed)
  intro y
  obtain ⟨x, hx⟩ := hCover y.property
  exact ⟨x, Subtype.ext hx⟩

variable [TarskiSeidenberg R]

private theorem coeff_poincareF2 (H : HomologyTheorems R) (X : Object R)
    (hX : X.IsClosedBounded) (i : ℕ) :
    (Theorem323.poincareF2 X).coeff i = (bettiF2 X i : ℤ) := by
  rw [Theorem323.coeff_poincareF2]
  split_ifs with hi
  · rfl
  · let := H.vanishesAboveAmbient X hX i (Nat.lt_of_not_ge hi)
    simp [bettiF2, Module.finrank_zero_of_subsingleton]

/-- Isomorphic smooth projective varieties have equal Poincaré polynomials. -/
theorem polynomial_eq_of_iso (H : HomologyTheorems R) {X Y : SmoothProjective R}
    (h : Nonempty (Variety.Iso X.X Y.X)) : polynomial X = polynomial Y := by
  obtain ⟨e⟩ := h
  exact AlgebraicSetUnions.poincareF2_eq_of_homeomorph H
    (model_isClosedBounded X) (model_isClosedBounded Y) ((model X).homeomorph (model Y) e)

omit [IsRealClosed R] [TarskiSeidenberg R] in
/-- The Poincaré polynomial of a smooth projective variety without real points is zero. -/
theorem polynomial_eq_zero (X : SmoothProjective R) (h : IsEmpty (Variety.Point X.X)) :
    polynomial X = 0 := by
  have hempty : (model X).object.domain = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun x hx => h.false ((model X).pointEquiv ⟨x, hx⟩)
  ext i
  rw [polynomial, Theorem323.coeff_poincareF2, bettiF2_eq_zero_of_isEmpty _ hempty]
  simp

/-- A modification preserves the difference between the Poincaré polynomials of the ambient
variety and the distinguished closed subvariety. -/
theorem polynomial_modification (H : HomologyTheorems R) (hI : ClosedBoundedImages R)
    (S : ModificationSquare R) :
    polynomial S.Y - polynomial S.E = polynomial S.X - polynomial S.Z := by
  by_cases hEmpty : IsEmpty (Variety.Point S.X.X)
  · have hY : IsEmpty (Variety.Point S.Y.X) :=
      ⟨fun y => hEmpty.false (Variety.pointMap S.projection y)⟩
    have hZ : IsEmpty (Variety.Point S.Z.X) :=
      ⟨fun z => hEmpty.false (Variety.pointMap S.centre z)⟩
    have hE : IsEmpty (Variety.Point S.E.X) :=
      ⟨fun e => hY.false (Variety.pointMap S.exceptional e)⟩
    rw [polynomial_eq_zero S.Y hY, polynomial_eq_zero S.E hE,
      polynomial_eq_zero S.X hEmpty, polynomial_eq_zero S.Z hZ]
  have hX := not_isEmpty_iff.mp hEmpty
  let := S.isClosedImmersion_centre
  let := S.isClosedImmersion_exceptional
  let U := Variety.complementOpen S.centre
  let V := S.projection.hom ⁻¹ᵁ U
  let := S.isIso_away U rfl
  let e := restrictIso S.projection U
  have hU : (U : Set S.X.X.scheme).Nonempty := Set.nonempty_compl.mpr S.centre_ne_univ
  have hV : (V : Set S.Y.X.scheme) = (Set.range S.exceptional.hom)ᶜ := by
    change S.projection.hom ⁻¹' (Set.range S.centre.hom)ᶜ = _
    rw [Set.preimage_compl, S.preimage_centre]
  have hExceptional : Set.range S.exceptional.hom ≠ Set.univ := by
    obtain ⟨x, hx⟩ := hU
    let y := e.iso.inv (⟨x, hx⟩ : U.toScheme)
    have hy : V.ι y ∈ (V : Set S.Y.X.scheme) :=
      Scheme.Opens.range_ι V ▸ Set.mem_range_self y
    exact Set.nonempty_compl.mp (hV ▸ ⟨V.ι y, hy⟩)

  let M := model S.X
  let N := model S.Y
  let A := N.closed S.exceptional
  let B := M.closed S.centre
  obtain ⟨hY, hdim⟩ := dim_eq_of_iso_open M N hX U V hU e.symm
  have hM := model_isClosedBounded S.X
  have hN := model_isClosedBounded S.Y
  have hA := closed_isClosedBounded N S.exceptional hN
  have hB := closed_isClosedBounded M S.centre hM
  have hNns := isClosedBoundedNonsingular N hN.isBounded hY
  have hMns := isClosedBoundedNonsingular M hM.isBounded hX
  obtain ⟨d, hNd, _⟩ := hNns.pureDim
  have hMd : dim M.carrier = d := hdim.trans hNd
  have hAdim := dim_closed_lt N S.exceptional hExceptional hY
  have hBdim := dim_closed_lt M S.centre S.centre_ne_univ hX
  have hA0 (j : ℕ) (hj : d ≤ j) : Subsingleton (homologyF2 A.object j) :=
    H.vanishesAboveDim A.arity A.carrier A.isAlgebraicSet hA.isBounded j
      (hAdim.trans_le (hNd ▸ by exact_mod_cast hj))
  have hB0 (j : ℕ) (hj : d ≤ j) : Subsingleton (homologyF2 B.object j) :=
    H.vanishesAboveDim B.arity B.carrier B.isAlgebraicSet hB.isBounded j
      (hBdim.trans_le (hMd ▸ by exact_mod_cast hj))

  obtain ⟨f, hf⟩ := N.exists_map M S.projection
  have hPreimage := map_mem_centre_iff S M N f hf
  have hAway := pointMap_bijOn_of_restrictIso S.projection U
  have hOutsideY (x : N.object) :
      (N.pointEquiv x).val (default : PrimeSpectrum R) ∈ (V : Set S.Y.X.scheme) ↔
        x.val ∉ A.carrier := by
    rw [hV]
    exact not_congr (mem_closed_carrier_iff N S.exceptional x).symm
  have hOutsideX (y : M.object) :
      (M.pointEquiv y).val (default : PrimeSpectrum R) ∈ U ↔ y.val ∉ B.carrier :=
    not_congr (mem_closed_carrier_iff M S.centre y).symm
  have hOffInj (x y : N.object) (hx : x.val ∉ A.carrier) (hy : y.val ∉ A.carrier)
      (hxy : f x = f y) : x = y := by
    apply N.pointEquiv.injective
    apply hAway.injOn ((hOutsideY x).mpr hx) ((hOutsideY y).mpr hy)
    rw [← hf x, ← hf y, hxy]
  have hOffSurj (y : M.object) (hy : y.val ∉ B.carrier) : ∃ x : N.object, f x = y := by
    obtain ⟨p, _, hp⟩ := hAway.surjOn ((hOutsideX y).mpr hy)
    let x : N.object := N.pointEquiv.symm p
    have hx : N.pointEquiv x = p := N.pointEquiv.apply_symm_apply p
    exact ⟨x, M.pointEquiv.injective ((hf x).trans ((congrArg _ hx).trans hp))⟩
  have hSurj := surjective_of_dense_complement hI M N S.centre S.centre_ne_univ hN f hOffSurj
  let P : Pair R := ⟨N.object, A.carrier, A.isAlgebraicSet.isSemialgebraic,
    N.carrier_closed_subset S.exceptional⟩
  let Q : Pair R := ⟨M.object, B.carrier, B.isAlgebraicSet.isSemialgebraic,
    M.carrier_closed_subset S.centre⟩
  let g : Pair.Map P Q := ⟨f, fun x hx => (hPreimage x).mpr hx⟩
  have hRelative : g.IsRelativeHomeomorphism := ⟨hN, hA, hM, hB, hPreimage, hOffInj, hOffSurj⟩

  have hEPoly : polynomial S.E = Theorem323.poincareF2 A.object :=
    AlgebraicSetUnions.poincareF2_eq_of_homeomorph H (model_isClosedBounded S.E) hA
      ((model S.E).homeomorph A (Variety.Iso.refl _))
  have hZPoly : polynomial S.Z = Theorem323.poincareF2 B.object :=
    AlgebraicSetUnions.poincareF2_eq_of_homeomorph H (model_isClosedBounded S.Z) hB
      ((model S.Z).homeomorph B (Variety.Iso.refl _))
  rw [hEPoly, hZPoly]
  ext j
  change (Theorem323.poincareF2 N.object - Theorem323.poincareF2 A.object).coeff j =
    (Theorem323.poincareF2 M.object - Theorem323.poincareF2 B.object).coeff j
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_poincareF2 H _ hN,
    coeff_poincareF2 H _ hA, coeff_poincareF2 H _ hM, coeff_poincareF2 H _ hB]
  have hBetti := bettiF2_modification H hNns hMns d hNd hMd
    A.carrier A.isAlgebraicSet.isSemialgebraic (N.carrier_closed_subset S.exceptional)
    B.carrier B.isAlgebraicSet.isSemialgebraic (M.carrier_closed_subset S.centre)
    g hRelative hSurj hA0 hB0 j
  change bettiF2 N.object j + bettiF2 B.object j = bettiF2 M.object j + bettiF2 A.object j at hBetti
  exact sub_eq_sub_iff_add_eq_add.mpr (by exact_mod_cast hBetti)

end MotivicMilnor.Section3.SmoothProjectiveModels
