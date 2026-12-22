import MilnorSection3.Poincare.RealModels
import MilnorSection3.Poincare.HomologyModification
import MilnorSection3.Poincare.Theorem323

/-!
# Disjoint unions and open models of algebraic sets

Classes in the real-point Grothendieck ring and semialgebraic Poincaré polynomials are additive
on finite disjoint unions of algebraic sets. Open subvarieties containing every rational point
of an affine algebraic set have affine real models.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3.AlgebraicSetUnions

open AlgebraicSets

section Classes

variable {R : Type} [Field R] {n : ℕ}

private theorem algebraic_empty : IsAlgebraicSet (∅ : Set (Fin n → R)) := by
  simp [IsAlgebraicSet, MvPolynomial.vanishingIdeal_empty]

private theorem algebraic_union {A B : Set (Fin n → R)} (hA : IsAlgebraicSet A)
    (hB : IsAlgebraicSet B) : IsAlgebraicSet (A ∪ B) := by
  apply le_antisymm _ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  intro x hx
  by_contra h
  have hxA : x ∉ MvPolynomial.zeroLocus R (vanishingIdeal A) := by
    rw [hA]
    exact fun hxA => h (Or.inl hxA)
  have hxB : x ∉ MvPolynomial.zeroLocus R (vanishingIdeal B) := by
    rw [hB]
    exact fun hxB => h (Or.inr hxB)
  simp only [MvPolynomial.mem_zeroLocus_iff, not_forall] at hxA hxB
  obtain ⟨p, hp, hpx⟩ := hxA
  obtain ⟨q, hq, hqx⟩ := hxB
  have hpq : p * q ∈ vanishingIdeal (A ∪ B) := by
    intro y hy
    rcases hy with hy | hy
    · rw [map_mul, hp y hy, zero_mul]
    · rw [map_mul, hq y hy, mul_zero]
  exact (mul_ne_zero hpx hqx) (by simpa only [map_mul] using hx _ hpq)

private def subsetInclusion {A V : Set (Fin n → R)} (h : A ⊆ V) :
    Variety.Morphism (algebraicSetVariety A) (algebraicSetVariety V) where
  hom := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
    (MvPolynomial.vanishingIdeal_anti_mono h)))
  overBase := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl

private theorem subsetInclusion_closed {A V : Set (Fin n → R)} (h : A ⊆ V) :
    IsClosedImmersion (subsetInclusion h).hom :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective
    (MvPolynomial.vanishingIdeal_anti_mono h))

private theorem subsetInclusion_range {A V : Set (Fin n → R)} (h : A ⊆ V)
    (x : PrimeSpectrum (coordinateRing V)) :
    x ∈ Set.range (subsetInclusion h).hom ↔
      vanishingIdeal A ≤ (PrimeSpectrum.comap (Ideal.Quotient.mk (vanishingIdeal V)) x).asIdeal := by
  let f := Ideal.Quotient.factor (MvPolynomial.vanishingIdeal_anti_mono (k := R) h)
  change x ∈ Set.range (PrimeSpectrum.comap f) ↔ _
  rw [range_comap_of_surjective _ _ (Ideal.Quotient.factor_surjective _)]
  change RingHom.ker f ≤ x.asIdeal ↔ _
  constructor
  · intro hx p hp
    exact hx (show f (Ideal.Quotient.mk _ p) = 0 from
      (Ideal.Quotient.eq_zero_iff_mem).mpr hp)
  · intro hx z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hx ((Ideal.Quotient.eq_zero_iff_mem).mp hz)

private theorem vanishingIdeal_union (A B : Set (Fin n → R)) :
    vanishingIdeal (A ∪ B) = vanishingIdeal A ⊓ vanishingIdeal B := by
  ext p
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun ⟨hA, hB⟩ x hx => hx.elim (hA x) (hB x)⟩

private theorem subsetInclusion_ranges_cover (A B : Set (Fin n → R))
    (x : PrimeSpectrum (coordinateRing (A ∪ B))) :
    x ∈ Set.range (subsetInclusion (Set.subset_union_left (s := A) (t := B))).hom ∨
    x ∈ Set.range (subsetInclusion (Set.subset_union_right (s := A) (t := B))).hom := by
  let P := PrimeSpectrum.comap (Ideal.Quotient.mk (vanishingIdeal (A ∪ B))) x
  rw [subsetInclusion_range, subsetInclusion_range]
  apply P.isPrime.inf_le.mp
  rw [← vanishingIdeal_union]
  intro q hq
  change Ideal.Quotient.mk (vanishingIdeal (A ∪ B)) q ∈ x.asIdeal
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hq]
  exact x.asIdeal.zero_mem

private theorem subsetInclusion_disjoint_points {A B V : Set (Fin n → R)}
    (hA : IsAlgebraicSet A) (hB : IsAlgebraicSet B) (h : Disjoint A B)
    (ha : A ⊆ V) (hb : B ⊆ V) (p : Variety.Point (algebraicSetVariety V))
    (hpa : p.val (default : PrimeSpectrum R) ∈ Set.range (subsetInclusion ha).hom)
    (hpb : p.val (default : PrimeSpectrum R) ∈ Set.range (subsetInclusion hb).hom) : False := by
  have hk : Spec.algebraMap R R = 𝟙 _ :=
    Spec.map_eq_id.mpr (congrArg CommRingCat.ofHom Algebra.algebraMap_self)
  let p' : {f : Spec (.of R) ⟶ Spec (.of (coordinateRing V)) //
      f ≫ Spec.algebraMap R (coordinateRing V) = Spec.algebraMap R R} :=
    ⟨p.val, hk.symm ▸ p.property⟩
  let f := Spec.homEquivAlgHom p'
  have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = p.val :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply p')
  let g := f.comp (Ideal.Quotient.mkₐ R (vanishingIdeal V))
  let x := fun j : Fin n => g (MvPolynomial.X j)
  have hx : MvPolynomial.aeval x = g := (MvPolynomial.aeval_unique g).symm
  have hzero {C : Set (Fin n → R)} (hc : C ⊆ V)
      (hp : p.val (default : PrimeSpectrum R) ∈ Set.range (subsetInclusion hc).hom) :
      x ∈ MvPolynomial.zeroLocus R (vanishingIdeal C) := by
    intro q hq
    have hmem := (subsetInclusion_range hc _).mp hp hq
    rw [← hf] at hmem
    change g q ∈ (default : PrimeSpectrum R).asIdeal at hmem
    rw [Ideal.eq_bot_of_prime (I := (default : PrimeSpectrum R).asIdeal)] at hmem
    rw [hx]
    exact Ideal.mem_bot.mp hmem
  exact Set.disjoint_left.mp h (hA ▸ hzero ha hpa) (hB ▸ hzero hb hpb)

/-- The real Grothendieck class of the union of two disjoint algebraic sets is the sum of
their classes. -/
theorem algebraicSetClass_union {V V₁ V₂ : Set (Fin n → R)}
    (_hV : IsAlgebraicSet V) (h₁ : IsAlgebraicSet V₁) (h₂ : IsAlgebraicSet V₂)
    (hUnion : V = V₁ ∪ V₂) (hdisj : Disjoint V₁ V₂) :
    algebraicSetClass V = algebraicSetClass V₁ + algebraicSetClass V₂ := by
  subst V
  let T := algebraicSetVariety (V₁ ∪ V₂)
  let T₂ := algebraicSetVariety V₂
  let i₁ := subsetInclusion (Set.subset_union_left (s := V₁) (t := V₂))
  let i₂ := subsetInclusion (Set.subset_union_right (s := V₁) (t := V₂))
  let : IsClosedImmersion i₁.hom := subsetInclusion_closed _
  let : IsClosedImmersion i₂.hom := subsetInclusion_closed _
  let U : T.scheme.Opens := Variety.complementOpen i₁
  -- The restriction of the second closed subscheme to the complement of the first
  -- covers the complement on scheme points.
  let W : T₂.scheme.Opens := i₂.hom ⁻¹ᵁ U
  let j : Variety.Morphism (Variety.openObject T₂ W) (Variety.openObject T U) :=
    { hom := i₂.hom ∣_ U
      overBase := by
        change (i₂.hom ∣_ U) ≫ U.ι ≫ T.toBase = W.ι ≫ T₂.toBase
        rw [← Category.assoc, morphismRestrict_ι, Category.assoc, i₂.overBase] }
  let : IsClosedImmersion j.hom := inferInstanceAs (IsClosedImmersion (i₂.hom ∣_ U))
  have hj : Function.Surjective j.hom := by
    intro x
    have hx : x.val ∉ Set.range i₁.hom := x.property
    obtain ⟨y, hy⟩ := (subsetInclusion_ranges_cover V₁ V₂ x.val).resolve_left hx
    have hyW : y ∈ W := show i₂.hom y ∈ U from hy.symm ▸ x.property
    exact ⟨⟨y, hyW⟩, Subtype.ext ((morphismRestrict_base_coe i₂.hom U ⟨y, hyW⟩).trans hy)⟩
  have hclosed : RealVariety.cls (Variety.openObject T U) =
      RealVariety.cls (Variety.openObject T₂ W) := by
    apply RealVariety.cls_eq_of_closedOpen_isEmpty_right (Variety.closedOpen_of_closedImmersion j)
    let l := Variety.complementInclusion j
    exact ⟨fun p => (show l.hom (p.val (default : PrimeSpectrum R)) ∈ (Set.range j.hom)ᶜ from
      Variety.complementInclusion_range j ▸ Set.mem_range_self _)
        (hj (l.hom (p.val (default : PrimeSpectrum R))))⟩
  -- The part of the second subscheme removed by this restriction has no rational points.
  let Z : TopologicalSpace.Closeds T₂.scheme := ⟨(W : Set T₂.scheme)ᶜ, W.isOpen.isClosed_compl⟩
  let z := Variety.closedInclusion T₂ Z
  have hopen : RealVariety.cls T₂ = RealVariety.cls (Variety.openObject T₂ W) := by
    have hcomp : Variety.ClosedOpen T₂ (Variety.closedObject T₂ Z) (Variety.openObject T₂ W) := by
      refine ⟨z, Variety.openInclusion T₂ W, Variety.closedInclusion_isClosedImmersion T₂ Z,
        Variety.openInclusion_isOpenImmersion T₂ W, ?_⟩
      rw [Variety.openInclusion_range, show Set.range z.hom = (Z : Set T₂.scheme) from
        Variety.closedInclusion_range T₂ Z]
      exact (compl_compl (W : Set T₂.scheme)).symm
    apply RealVariety.cls_eq_of_closedOpen_isEmpty_left hcomp
    constructor
    intro p
    let y := z.hom (p.val (default : PrimeSpectrum R))
    have hy : y ∉ W := show y ∈ (Z : Set T₂.scheme) from
      Variety.closedInclusion_range T₂ Z ▸ Set.mem_range_self _
    have hy₁ : i₂.hom y ∈ Set.range i₁.hom := by
      by_contra h
      exact hy h
    exact subsetInclusion_disjoint_points h₁ h₂ hdisj Set.subset_union_left Set.subset_union_right
      (Variety.pointMap i₂ (Variety.pointMap z p)) hy₁ (Set.mem_range_self (f := i₂.hom) y)
  calc
    algebraicSetClass (V₁ ∪ V₂) =
        algebraicSetClass V₁ + RealVariety.cls (Variety.openObject T U) :=
      RealVariety.cls_scissor (Variety.closedOpen_of_closedImmersion i₁)
    _ = algebraicSetClass V₁ + algebraicSetClass V₂ :=
      congrArg (algebraicSetClass V₁ + ·) (hclosed.trans hopen.symm)

private theorem algebraicSetClass_empty : algebraicSetClass (∅ : Set (Fin n → R)) = 0 :=
  RealVariety.cls_eq_zero_of_isEmpty_point _ ⟨fun p => (algebraicSetPointEquiv algebraic_empty p).property⟩

/-- The real Grothendieck class of a finite pairwise disjoint union of algebraic sets is
the sum of the classes of its pieces. -/
theorem algebraicSetClass_iUnion {s : ℕ} {V : Set (Fin n → R)}
    (C : Fin s → Set (Fin n → R)) (_hV : IsAlgebraicSet V)
    (hC : ∀ j, IsAlgebraicSet (C j))
    (hdisj : Pairwise (fun j k => Disjoint (C j) (C k)))
    (hUnion : (⋃ j, C j) = V) :
    algebraicSetClass V = ∑ j, algebraicSetClass (C j) := by
  classical
  have hPartial (I : Finset (Fin s)) : IsAlgebraicSet (⋃ j ∈ I, C j) ∧
      algebraicSetClass (⋃ j ∈ I, C j) = ∑ j ∈ I, algebraicSetClass (C j) := by
    induction I using Finset.induction_on with
    | empty =>
        simpa using And.intro (algebraic_empty (R := R) (n := n)) algebraicSetClass_empty
    | insert j I hj ih =>
        have hU : (⋃ k ∈ insert j I, C k) = C j ∪ (⋃ k ∈ I, C k) :=
          Finset.set_biUnion_insert j I C
        have hAlg := algebraic_union (hC j) ih.1
        have hd : Disjoint (C j) (⋃ k ∈ I, C k) := by
          simp only [Set.disjoint_iUnion_right]
          exact fun k hk => hdisj (fun h => hj (h ▸ hk))
        rw [hU, Finset.sum_insert hj, algebraicSetClass_union hAlg (hC j) ih.1 rfl hd, ih.2]
        exact ⟨hAlg, rfl⟩
  rw [← hUnion]
  simpa using (hPartial Finset.univ).2

end Classes

section Homology

open Semialgebraic SemialgebraicHomology

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [TopologicalSpace R] [OrderTopology R] [TarskiSeidenberg R]

private theorem coeff_poincareF2_of_isClosedBounded (H : HomologyTheorems R)
    (X : Object R) (hX : X.IsClosedBounded) (i : ℕ) :
    (Theorem323.poincareF2 X).coeff i = (bettiF2 X i : ℤ) := by
  rw [Theorem323.coeff_poincareF2]
  split_ifs with hi
  · rfl
  · let := H.vanishesAboveAmbient X hX i (Nat.lt_of_not_ge hi)
    simp [bettiF2, Module.finrank_zero_of_subsingleton]

/-- Semialgebraically homeomorphic closed bounded sets have the same Poincaré polynomial. -/
theorem poincareF2_eq_of_homeomorph (H : HomologyTheorems R) {X Y : Object R}
    (hX : X.IsClosedBounded) (hY : Y.IsClosedBounded) (e : Semialgebraic.Homeomorph X Y) :
    Theorem323.poincareF2 X = Theorem323.poincareF2 Y := by
  ext i
  rw [coeff_poincareF2_of_isClosedBounded H X hX,
    coeff_poincareF2_of_isClosedBounded H Y hY, bettiF2_eq_of_homeomorph e]

/-- The Poincaré polynomial of a finite pairwise disjoint union of bounded algebraic sets
is the sum of the Poincaré polynomials of the pieces. -/
theorem poincareF2_iUnion (H : HomologyTheorems R) {n s : ℕ}
    {V : Set (Fin n → R)} (C : Fin s → Set (Fin n → R))
    (hV : IsAlgebraicSet V) (hC : ∀ j, IsAlgebraicSet (C j))
    (hdisj : Pairwise (fun j k => Disjoint (C j) (C k)))
    (hUnion : (⋃ j, C j) = V) (hVb : IsCoordinateBounded V)
    (hCb : ∀ j, IsCoordinateBounded (C j)) :
    Theorem323.poincareF2 hV.toSemialgebraic = ∑ j, Theorem323.poincareF2 (hC j).toSemialgebraic := by
  classical
  have hSemi (I : Finset (Fin s)) : IsSemialgebraic (⋃ j ∈ I, C j) := by
    simpa only [Set.compl_iInter, compl_compl] using
      (isSemialgebraic_biInter I (fun j => (C j)ᶜ) (fun j _ => (hC j).isSemialgebraic.compl)).compl
  let piece (I : Finset (Fin s)) : Object R := ⟨n, ⋃ j ∈ I, C j, hSemi I⟩
  have hPiece (I : Finset (Fin s)) : (piece I).IsClosedBounded := by
    refine ⟨isClosed_biUnion_finset (fun j _ => (hC j).isClosed), ?_⟩
    obtain ⟨B, hB, hbound⟩ := hVb
    refine ⟨B, hB, fun x hx => hbound x ?_⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨j, _, hj⟩
    rw [← hUnion]
    exact Set.mem_iUnion_of_mem j hj
  have hBetti (I : Finset (Fin s)) (i : ℕ) :
      bettiF2 (piece I) i = ∑ j ∈ I, bettiF2 (hC j).toSemialgebraic i := by
    induction I using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, bettiF2_eq_zero_of_isEmpty]
        simp [piece]
    | insert j I hj ih =>
        have hd : Disjoint (C j) (⋃ k ∈ I, C k) := by
          simp only [Set.disjoint_iUnion_right]
          exact fun k hk => hdisj (fun h => hj (h ▸ hk))
        have hu : (piece (insert j I)).domain = C j ∪ (piece I).domain :=
          Finset.set_biUnion_insert j I C
        rw [Finset.sum_insert hj, ← ih]
        exact bettiF2_union H (piece (insert j I)) (C j) (piece I).domain
          (hC j).isSemialgebraic (hSemi I) ⟨(hC j).isClosed, hCb j⟩ (hPiece I) hd hu i
  have hAll : hV.toSemialgebraic = piece Finset.univ := by
    change (⟨n, V, hV.isSemialgebraic⟩ : Object R) = ⟨n, ⋃ j ∈ Finset.univ, C j, hSemi _⟩
    congr 1
    simpa using hUnion.symm
  ext i
  rw [hAll, Polynomial.finsetSum_coeff, coeff_poincareF2_of_isClosedBounded H _ (hPiece _)]
  simp_rw [fun j => coeff_poincareF2_of_isClosedBounded H (hC j).toSemialgebraic
    ⟨(hC j).isClosed, hCb j⟩]
  rw [hBetti, Nat.cast_sum]

end Homology

private theorem exists_basicOpen_containing_fieldPoints
    {R A : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [CommRing A] [IsNoetherianRing A] (U : (Spec (.of A)).Opens) :
    ∃ q : A, PrimeSpectrum.basicOpen q ≤ U ∧
      ∀ p : Spec (.of R) ⟶ Spec (.of A),
        p (default : PrimeSpectrum R) ∈ U → p (default : PrimeSpectrum R) ∈
          PrimeSpectrum.basicOpen q := by
  classical
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    (↑U : Set (Spec (.of A)))ᶜ).mp U.2.isClosed_compl
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  rw [← hs, PrimeSpectrum.zeroLocus_span] at hI
  -- The generators vanish wherever the sum of squares vanishes at a point over an ordered field.
  let q : A := ∑ a ∈ s, a ^ 2
  refine ⟨q, ?_, ?_⟩
  · intro x hx
    by_contra h
    have hz : x ∈ PrimeSpectrum.zeroLocus (s : Set A) := hI ▸ h
    exact hx (Ideal.sum_mem _ fun a ha => Ideal.pow_mem_of_mem _ (hz ha) 2 (by decide))
  · intro p hp
    obtain ⟨f, rfl⟩ := Spec.map_surjective p
    change f.hom q ∉ (default : PrimeSpectrum R).asIdeal
    intro hq
    have heq : f.hom q = 0 := by
      have hdefault : (default : PrimeSpectrum R) = ⊥ := Subsingleton.elim _ _
      simpa only [hdefault, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] using hq
    have hsum : ∑ a ∈ s, (f.hom a) ^ 2 = 0 := by
      simpa only [q, map_sum, map_pow] using heq
    have hz : Spec.map f (default : PrimeSpectrum R) ∈
        PrimeSpectrum.zeroLocus (s : Set A) := by
      intro a ha
      change f.hom a ∈ (default : PrimeSpectrum R).asIdeal
      rw [(Finset.sum_sq_eq_zero_iff s fun a : A => f.hom a).mp hsum a ha]
      exact Ideal.zero_mem _
    exact (hI ▸ hz) hp

private theorem exists_model_spec {R A : Type} [Field R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] [IsReduced A] :
    Nonempty (RealModel (specVarietyOfAlgebra (k := R) A)) := by
  obtain ⟨m, f, hf⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType R A)
  let J := RingHom.ker f
  have hJ : J.IsRadical :=
    (RingHom.ker_isRadical_iff_reduced_of_surjective hf).mpr inferInstance
  let e := (Ideal.quotientKerAlgEquivOfSurjective hf).symm
  let i : Variety.Iso (affineVariety J hJ) (specVarietyOfAlgebra (k := R) A) :=
    { iso := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
      overBase := by
        change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.algebraMap R A =
          Spec.algebraMap R (MvPolynomial (Fin m) R ⧸ J)
        rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
        congr 1
        exact CommRingCat.hom_ext (RingHom.ext e.commutes) }
  exact ⟨⟨m, J, hJ, i.toMorphism, IsOpenImmersion.of_isIso i.iso.hom,
    (Variety.pointIsoEquiv i).surjective⟩⟩

/-- An open subvariety containing all rational points of an algebraic set has a real model. -/
theorem exists_model_openObject {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {V : Set (Fin n → R)} (_hV : IsAlgebraicSet V)
    (U : (algebraicSetVariety V).scheme.Opens)
    (hU : Function.Surjective (Variety.pointMap (Variety.openInclusion (algebraicSetVariety V) U))) :
    Nonempty (RealModel (Variety.openObject (algebraicSetVariety V) U)) := by
  let T := algebraicSetVariety V
  let A := coordinateRing V
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨q, hqU, hq⟩ := exists_basicOpen_containing_fieldPoints (R := R) (A := A) U
  let B := Localization.Away q
  let L := specVarietyOfAlgebra (k := R) B
  let l : Variety.Morphism L T :=
    { hom := Spec.map (CommRingCat.ofHom (algebraMap A B))
      overBase := by
        change Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ Spec.algebraMap R A =
          Spec.algebraMap R B
        rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
        rfl }
  have : IsOpenImmersion l.hom :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A) q
  have hl : Set.range l.hom = (PrimeSpectrum.basicOpen q : Set (PrimeSpectrum A)) :=
    congrArg SetLike.coe (Scheme.Hom.opensRange_localizationAway (R := .of A) q)
  let j := Variety.openInclusion T U
  have : IsOpenImmersion j.hom := Variety.openInclusion_isOpenImmersion T U
  have hj : Set.range j.hom = (U : Set T.scheme) := Variety.openInclusion_range T U
  have hsub : Set.range l.hom ⊆ Set.range j.hom := by
    rw [hl, hj]
    exact hqU
  let i := Variety.immersionLift j l hsub
  have hi : j.comp i = l := Variety.immersionLift_fac j l hsub
  have : IsOpenImmersion i.hom := by
    have : IsOpenImmersion (i.hom ≫ j.hom) := by
      rw [← Variety.Morphism.comp_hom, hi]
      infer_instance
    exact IsOpenImmersion.of_comp i.hom j.hom
  have hlPoints : Function.Surjective (Variety.pointMap l) := by
    intro p
    have hp : p.val (default : PrimeSpectrum R) ∈ U := by
      exact Eq.mp (congrArg (fun S : Set T.scheme => p.val (default : PrimeSpectrum R) ∈ S) hj)
        ((Variety.mem_range_pointMap_of_immersion_iff j p).mp (hU p))
    apply (Variety.mem_range_pointMap_of_immersion_iff l p).mpr
    rw [hl]
    exact hq p.val hp
  have hiPoints : Function.Surjective (Variety.pointMap i) := by
    intro p
    obtain ⟨r, hr⟩ := hlPoints (Variety.pointMap j p)
    refine ⟨r, Variety.pointMap_injective_of_immersion j ?_⟩
    rw [← Variety.pointMap_comp, hi]
    exact hr
  obtain ⟨M⟩ := exists_model_spec (R := R) (A := B)
  exact ⟨RealModel.ofOpen i hiPoints M⟩

end MotivicMilnor.Section3.AlgebraicSetUnions
