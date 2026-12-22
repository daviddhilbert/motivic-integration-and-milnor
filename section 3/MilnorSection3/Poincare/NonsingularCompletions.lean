import MilnorSection3.Poincare.SmoothProjectiveModels
import MilnorSection3.Poincare.AlgebraicSetUnions

/-!
# Smooth projective completions of nonsingular algebraic sets

An irreducible closed bounded algebraic set whose coordinate ring is smooth at each real
point has the same real Grothendieck class and Poincaré polynomial as a smooth projective
variety. Additivity over disjoint real components gives normalization on all closed bounded
nonsingular algebraic sets.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3.SmoothProjectiveModels

open AlgebraicSets AlgebraicSetUnions NonsingularModels Semialgebraic SemialgebraicHomology

private theorem surjective_openInclusion_of_smoothAt {R : Type} [Field R]
    {n : ℕ} {V : Set (Fin n → R)} (hV : IsAlgebraicSet V)
    (hSmooth : ∀ (x : Fin n → R) (hx : x ∈ V),
      SmoothAt (vanishingIdeal V) x (fun q hq => by
        simpa only [MvPolynomial.aeval_eq_eval] using
          MvPolynomial.mem_vanishingIdeal_iff.mp hq x hx))
    (U : (algebraicSetVariety V).scheme.Opens)
    (hU : ∀ W : (algebraicSetVariety V).scheme.Opens,
      Smooth (W.ι ≫ (algebraicSetVariety V).toBase) → W ≤ U) :
    Function.Surjective (Variety.pointMap (Variety.openInclusion (algebraicSetVariety V) U)) := by
  let A := coordinateRing V
  let T := algebraicSetVariety V
  let i := Variety.openInclusion T U
  let : IsOpenImmersion i.hom := Variety.openInclusion_isOpenImmersion T U
  let M := RealModel.ofAlgebraicSet hV
  intro p
  -- Express the rational point as evaluation on the coordinate ring.
  obtain ⟨x, rfl⟩ := M.pointEquiv.surjective p
  let y : Fin n → R := x.val
  have hxz : y ∈ MvPolynomial.zeroLocus R (vanishingIdeal V) := x.property
  let hz : y ∈ zeros (vanishingIdeal V) := fun q hq => by
    simpa only [MvPolynomial.aeval_eq_eval] using (MvPolynomial.mem_zeroLocus_iff.mp hxz) q hq
  let f := RealPointDensity.evalQuotient (vanishingIdeal V) y hz
  have hx : y ∈ V := hV ▸ hxz
  let : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let : Algebra.IsSmoothAt R (RingHom.ker f) := hSmooth y hx
  apply (Variety.mem_range_pointMap_of_immersion_iff i (M.pointEquiv x)).mpr
  rw [show Set.range i.hom = (U : Set T.scheme) from Variety.openInclusion_range T U]
  let : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  -- Smoothness at the evaluation prime gives a smooth basic open containing the point.
  obtain ⟨g, hg, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R (RingHom.ker f)
  let W : T.scheme.Opens := PrimeSpectrum.basicOpen g
  have hW : Smooth (W.ι ≫ T.toBase) := by
    change Smooth (Scheme.Opens.ι (X := Spec (.of A)) (PrimeSpectrum.basicOpen g) ≫
      Spec.algebraMap R A)
    rw [← basicOpenIsoSpecAway_hom_SpecMap (R := .of A) g, Category.assoc]
    change Smooth ((basicOpenIsoSpecAway (R := .of A) g).hom ≫
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ Spec.algebraMap R A))
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫
        Spec.algebraMap R A = Spec.algebraMap R (Localization.Away g) := by
      rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
      rfl
    rw [hcomp]
    have : Smooth (Spec.algebraMap R (Localization.Away g)) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hs)
    infer_instance
  apply hU W hW
  have hf : (M.pointEquiv x).val = Spec.map (CommRingCat.ofHom f.toRingHom) := by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ 𝟙 T.scheme = _
    exact Category.comp_id _
  change (M.pointEquiv x).val (default : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen g
  rw [hf]
  change f g ∉ (default : PrimeSpectrum R).asIdeal
  rw [Ideal.eq_bot_of_prime (I := (default : PrimeSpectrum R).asIdeal)]
  exact hg

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

private theorem isClosedBounded_of_homeomorph (hI : ClosedBoundedImages R)
    {A B : Semialgebraic.Object R} (hA : A.IsClosedBounded) (e : Semialgebraic.Homeomorph A B) :
    B.IsClosedBounded := by
  have hRange : Set.range (fun x => (e.hom x).val) = B.domain := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e.hom x).property
    · intro hy
      let z : B := ⟨y, hy⟩
      exact ⟨e.inv z, congrArg Subtype.val (e.right_inv z)⟩
  obtain ⟨hClosed, hBounded⟩ := hI A B e.hom hA
  rw [hRange] at hClosed hBounded
  exact ⟨hClosed, hBounded⟩

private theorem surjective_points_of_closed_image
    (hI : ClosedBoundedImages R) {A : Variety.Object R} {X : SmoothProjective R}
    (j : Variety.Morphism A X.X) [IsOpenImmersion j.hom]
    (hj : (Set.range j.hom).Nonempty) (M : RealModel A) (N : RealModel X.X)
    (hM : M.object.IsClosedBounded) :
    Function.Surjective (Variety.pointMap j) := by
  obtain ⟨f, hf⟩ := M.exists_map N j
  let C : TopologicalSpace.Closeds X.X.scheme :=
    ⟨(Set.range j.hom)ᶜ, j.hom.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let i := Variety.closedInclusion X.X C
  let : IsClosedImmersion i.hom := Variety.closedInclusion_isClosedImmersion X.X C
  have hi : Set.range i.hom = (Set.range j.hom)ᶜ := Variety.closedInclusion_range X.X C
  have hiProper : Set.range i.hom ≠ Set.univ := by
    obtain ⟨p, hp⟩ := hj
    intro h
    have hmem : p ∈ Set.range i.hom := h.symm ▸ Set.mem_univ p
    rw [hi] at hmem
    exact hmem hp
  have hdiff : N.carrier \ (N.closed i).carrier ⊆ Set.range (fun x => (f x).val) := by
    rintro y ⟨hy, hyi⟩
    let y' : N.carrier := ⟨y, hy⟩
    have hp : N.pointEquiv y' ∈ Set.range (Variety.pointMap j) := by
      apply (Variety.mem_range_pointMap_of_immersion_iff j _).2
      by_contra hn
      apply hyi
      rw [N.carrier_closed i]
      refine ⟨hy, (Variety.mem_range_pointMap_of_immersion_iff i _).2 ?_⟩
      rw [hi]
      exact hn
    obtain ⟨p, hp⟩ := hp
    refine ⟨M.pointEquiv.symm p, ?_⟩
    change (f (M.pointEquiv.symm p)).val = y'.val
    apply congrArg Subtype.val
    apply N.pointEquiv.injective
    rw [hf (M.pointEquiv.symm p), Equiv.apply_symm_apply]
    exact hp
  have hclosed : IsClosed (Set.range (fun x => (f x).val)) := (hI M.object N.object f hM).1
  -- The closed image contains the dense complement of the boundary on real points.
  have hsub : N.carrier ⊆ Set.range (fun x => (f x).val) :=
    (subset_closure_diff N i hiProper).trans (closure_minimal hdiff hclosed)
  intro p
  obtain ⟨x, hx⟩ := hsub (N.pointEquiv.symm p).property
  refine ⟨M.pointEquiv x, ?_⟩
  rw [← hf x, show f x = N.pointEquiv.symm p from Subtype.ext hx, Equiv.apply_symm_apply]

variable [TarskiSeidenberg R]

/-- A closed bounded nonsingular algebraic set with prime vanishing ideal and smooth real
points has the same real Grothendieck class and Poincaré polynomial as a smooth projective
variety. -/
theorem exists_smoothProjective (H : HomologyTheorems R) (hI : ClosedBoundedImages R)
    (hC : SmoothCompactification R) {n : ℕ} {V : Set (Fin n → R)}
    (hV : IsClosedBoundedNonsingularAlgebraicSet V) (hPrime : (vanishingIdeal V).IsPrime)
    (hSmooth : ∀ (x : Fin n → R) (hx : x ∈ V),
      SmoothAt (vanishingIdeal V) x (fun q hq => by
        simpa only [MvPolynomial.aeval_eq_eval] using
          MvPolynomial.mem_vanishingIdeal_iff.mp hq x hx)) :
    ∃ X : SmoothProjective R, RealVariety.cls X.X = algebraicSetClass V ∧
      polynomial X = Theorem323.poincareF2 hV.algebraic.toSemialgebraic := by
  let T := algebraicSetVariety V
  have hAffine : IsAffine T.scheme := by
    change IsAffine (Spec (.of (coordinateRing V)))
    infer_instance
  have hIntegral : IsIntegral T.scheme := by
    let : (vanishingIdeal V).IsPrime := hPrime
    change IsIntegral (Spec (.of (coordinateRing V)))
    infer_instance
  obtain ⟨U, X, j, hj, hU⟩ := hC T hAffine hIntegral
  have hInclusion := surjective_openInclusion_of_smoothAt hV.algebraic hSmooth U hU
  obtain ⟨M_U⟩ := exists_model_openObject hV.algebraic U hInclusion
  let : IsOpenImmersion (Variety.openInclusion T U).hom :=
    Variety.openInclusion_isOpenImmersion T U
  let M_T := RealModel.ofOpen (Variety.openInclusion T U) hInclusion M_U
  let A := RealModel.ofAlgebraicSet hV.algebraic
  have hAObj : A.object = hV.algebraic.toSemialgebraic := by
    change (⟨n, A.carrier, A.isAlgebraicSet.isSemialgebraic⟩ : Semialgebraic.Object R) = _
    congr 1
    exact RealModel.carrier_ofAlgebraicSet hV.algebraic
  have hA : A.object.IsClosedBounded := by
    rw [hAObj]
    exact ⟨hV.isClosed, hV.isBounded⟩
  let e := A.homeomorph M_T (Variety.Iso.refl T)
  have hM_U : M_U.object.IsClosedBounded := isClosedBounded_of_homeomorph hI hA e
  have hNonempty : V.Nonempty := by
    by_contra h
    have hEmpty := Set.not_nonempty_iff_eq_empty.mp h
    apply hPrime.ne_top
    change MvPolynomial.vanishingIdeal R V = ⊤
    rw [hEmpty, MvPolynomial.vanishingIdeal_empty]
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨p, _⟩ := hInclusion ((algebraicSetPointEquiv hV.algebraic).symm ⟨x, hx⟩)
  have hjNonempty : (Set.range j.hom).Nonempty :=
    ⟨_, Set.mem_range_self (p.val (default : PrimeSpectrum R))⟩
  have hSurjective := surjective_points_of_closed_image hI j hjNonempty M_U (model X) hM_U
  let M_X := RealModel.ofOpen j hSurjective M_U
  refine ⟨X, M_X.cls_eq.trans M_T.cls_eq.symm, ?_⟩
  calc
    polynomial X = Theorem323.poincareF2 M_X.object :=
      poincareF2_eq_of_homeomorph H (model_isClosedBounded X) hM_U
        ((model X).homeomorph M_X (Variety.Iso.refl X.X))
    _ = Theorem323.poincareF2 M_T.object := rfl
    _ = Theorem323.poincareF2 A.object := (poincareF2_eq_of_homeomorph H hA hM_U e).symm
    _ = Theorem323.poincareF2 hV.algebraic.toSemialgebraic := congrArg Theorem323.poincareF2 hAObj

/-- An additive map normalized on smooth projective varieties gives the Poincaré polynomial
on every closed bounded nonsingular algebraic set. -/
theorem mem_and_poincare (H : HomologyTheorems R) (hI : ClosedBoundedImages R)
    (hC : SmoothCompactification R) (β : RealVariety.K R →+ Polynomial ℤ)
    (hβ : ∀ X : SmoothProjective R, β (RealVariety.cls X.X) = polynomial X)
    {n : ℕ} {V : Set (Fin n → R)} (hV : IsClosedBoundedNonsingularAlgebraicSet V) :
    β (algebraicSetClass V) = Theorem323.poincareF2 hV.algebraic.toSemialgebraic := by
  classical
  obtain ⟨d, hd, _⟩ := hV.pureDim
  obtain ⟨s, C, hdisjoint, hUnion, hComponents⟩ := components hV hd
  have hNonsingular (j : Fin s) := (hComponents j).2.1
  have hAlgebraic (j : Fin s) := (hNonsingular j).algebraic
  have hBounded (j : Fin s) := (hNonsingular j).isBounded
  have hComponent (j : Fin s) :
      β (algebraicSetClass (C j)) = Theorem323.poincareF2 (hAlgebraic j).toSemialgebraic := by
    obtain ⟨_, _, _, hPrime, hSmooth⟩ := hComponents j
    obtain ⟨X, hClass, hPoly⟩ := exists_smoothProjective H hI hC (hNonsingular j) hPrime hSmooth
    rw [← hClass, hβ X, hPoly]
  rw [algebraicSetClass_iUnion C hV.algebraic hAlgebraic hdisjoint hUnion,
    map_sum, poincareF2_iUnion H C hV.algebraic hAlgebraic hdisjoint hUnion hV.isBounded hBounded]
  exact Finset.sum_congr rfl fun j _ => hComponent j

end MotivicMilnor.Section3.SmoothProjectiveModels
