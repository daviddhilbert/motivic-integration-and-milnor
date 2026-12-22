import MilnorSection3.Poincare.PresentationInputs

/-!
# Affine models of real points

An affine model is an open subvariety containing all rational points, presented as the spectrum
of a polynomial quotient. Evaluation identifies its rational points with the common zero set
of the ideal. Morphisms act by continuous semialgebraic maps on these zero sets.

Closed immersions restrict models in the same coordinates. For a projective variety, the chart
where the sum of the squares of the homogeneous coordinates is nonzero gives a bounded model.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3

variable {R : Type} [Field R] {n : ℕ}

/-- The affine variety obtained from the quotient of a polynomial ring by a radical ideal. -/
def affineVariety (I : Ideal (MvPolynomial (Fin n) R)) (hI : I.IsRadical) : Variety.Object R :=
  letI := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  letI : Algebra.FiniteType R (MvPolynomial (Fin n) R ⧸ I) :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) R) inferInstance inferInstance
  AlgebraicSets.specVarietyOfAlgebra (MvPolynomial (Fin n) R ⧸ I)

/-- An affine algebraic model of the real points of a variety. -/
structure RealModel (X : Variety.Object R) where
  /-- The number of affine coordinates. -/
  arity : ℕ
  /-- The ideal of equations of the affine open subvariety. -/
  ideal : Ideal (MvPolynomial (Fin arity) R)
  /-- The ideal is radical, so its quotient ring is reduced. -/
  radical : ideal.IsRadical
  /-- The morphism from the affine subvariety to the original variety. -/
  inclusion : Variety.Morphism (affineVariety ideal radical) X
  /-- The morphism identifies its source with an open subvariety. -/
  openImmersion : IsOpenImmersion inclusion.hom
  /-- Every rational point comes from the affine open subvariety. -/
  surjective_points : Function.Surjective (Variety.pointMap inclusion)

namespace RealModel

variable {X Y Z U : Variety.Object R}

/-- The real zero set of the equations of an affine model. -/
def carrier (M : RealModel X) : Set (Fin M.arity → R) := MvPolynomial.zeroLocus R M.ideal

/-- The real carrier of an affine model is an algebraic set. -/
theorem isAlgebraicSet (M : RealModel X) : AlgebraicSets.IsAlgebraicSet M.carrier :=
  le_antisymm (MvPolynomial.zeroLocus_anti_mono
    (MvPolynomial.le_vanishingIdeal_zeroLocus M.ideal))
    (MvPolynomial.zeroLocus_vanishingIdeal_le M.carrier)

/-- The real carrier of an affine model with its semialgebraic structure. -/
def object [LinearOrder R] (M : RealModel X) : Semialgebraic.Object R :=
  M.isAlgebraicSet.toSemialgebraic

/-- Evaluation at a zero of an ideal, as a homomorphism on the quotient. -/
private def evalQuotient (I : Ideal (MvPolynomial (Fin n) R))
    (x : MvPolynomial.zeroLocus R I) : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] R :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval x.val) fun p hp => x.property p hp

private theorem evalQuotient_mk (I : Ideal (MvPolynomial (Fin n) R))
    (x : MvPolynomial.zeroLocus R I) (p : MvPolynomial (Fin n) R) :
    evalQuotient I x (Ideal.Quotient.mk I p) = MvPolynomial.aeval x.val p := rfl

private def affinePointAlgEquiv (I : Ideal (MvPolynomial (Fin n) R)) (hI : I.IsRadical) :
    Variety.Point (affineVariety I hI) ≃ ((MvPolynomial (Fin n) R ⧸ I) →ₐ[R] R) := by
  change {f : Spec (.of R) ⟶ Spec (.of (MvPolynomial (Fin n) R ⧸ I)) //
    f ≫ Spec.algebraMap R (MvPolynomial (Fin n) R ⧸ I) = 𝟙 _} ≃ _
  have h : Spec.algebraMap R R = 𝟙 _ :=
    Spec.map_eq_id.mpr (congrArg CommRingCat.ofHom Algebra.algebraMap_self)
  exact (Equiv.subtypeEquivRight fun _ => by rw [h]).trans Spec.homEquivAlgHom

private theorem affinePointAlgEquiv_symm_val (I : Ideal (MvPolynomial (Fin n) R))
    (hI : I.IsRadical) (f : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] R) :
    ((affinePointAlgEquiv I hI).symm f).val = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

private def zeroLocusAlgEquiv (I : Ideal (MvPolynomial (Fin n) R)) :
    MvPolynomial.zeroLocus R I ≃ ((MvPolynomial (Fin n) R ⧸ I) →ₐ[R] R) := by
  let q := Ideal.Quotient.mkₐ R I
  let coord (f : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] R) :=
    fun j : Fin n => f (q (MvPolynomial.X j))
  have eval_eq (f : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] R) :
      MvPolynomial.aeval (coord f) = f.comp q := (MvPolynomial.aeval_unique (f.comp q)).symm
  refine ⟨evalQuotient I, fun f => ⟨coord f, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.mem_zeroLocus_iff, eval_eq]
    intro p hp
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
      map_zero]
  · intro x
    apply Subtype.ext
    funext j
    exact MvPolynomial.aeval_X _ _
  · intro f
    apply Ideal.Quotient.algHom_ext
    exact (Ideal.Quotient.liftₐ_comp _ _ _).trans (eval_eq f)

private def affinePointEquiv (I : Ideal (MvPolynomial (Fin n) R)) (hI : I.IsRadical) :
    MvPolynomial.zeroLocus R I ≃ Variety.Point (affineVariety I hI) :=
  (zeroLocusAlgEquiv I).trans (affinePointAlgEquiv I hI).symm

private theorem affinePointEquiv_apply_val (I : Ideal (MvPolynomial (Fin n) R))
    (hI : I.IsRadical) (x : MvPolynomial.zeroLocus R I) :
    (affinePointEquiv I hI x).val = Spec.map (CommRingCat.ofHom (evalQuotient I x).toRingHom) :=
  affinePointAlgEquiv_symm_val I hI _

/-- Evaluation followed by the inclusion identifies the carrier with the rational points. -/
def pointEquiv (M : RealModel X) : M.carrier ≃ Variety.Point X :=
  letI := M.openImmersion
  (affinePointEquiv M.ideal M.radical).trans
    (Equiv.ofBijective (Variety.pointMap M.inclusion)
      ⟨Variety.pointMap_injective_of_immersion M.inclusion, M.surjective_points⟩)

private theorem pointEquiv_apply (M : RealModel X) (x : M.carrier) :
    M.pointEquiv x = Variety.pointMap M.inclusion (affinePointEquiv M.ideal M.radical x) := rfl

private def affineQuotientMorphism {I J : Ideal (MvPolynomial (Fin n) R)}
    (hI : I.IsRadical) (hJ : J.IsRadical) (h : I ≤ J) :
    Variety.Morphism (affineVariety J hJ) (affineVariety I hI) where
  hom := Spec.map (CommRingCat.ofHom (Ideal.quotientMapₐ J (AlgHom.id R _) h).toRingHom)
  overBase := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1

private theorem affineQuotientMorphism_closed {I J : Ideal (MvPolynomial (Fin n) R)}
    (hI : I.IsRadical) (hJ : J.IsRadical) (h : I ≤ J) :
    IsClosedImmersion (affineQuotientMorphism hI hJ h).hom := by
  apply IsClosedImmersion.spec_of_surjective
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk I p, rfl⟩

private theorem affineQuotientMorphism_point {I J : Ideal (MvPolynomial (Fin n) R)}
    (hI : I.IsRadical) (hJ : J.IsRadical) (h : I ≤ J) (x : MvPolynomial.zeroLocus R J) :
    Variety.pointMap (affineQuotientMorphism hI hJ h) (affinePointEquiv J hJ x) =
      affinePointEquiv I hI ⟨x.val, MvPolynomial.zeroLocus_anti_mono h x.property⟩ := by
  apply Subtype.ext
  rw [Variety.pointMap_val, affinePointEquiv_apply_val, affinePointEquiv_apply_val]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

private theorem cls_eq_of_surjective_open {A B : Variety.Object R} (f : Variety.Morphism A B)
    [IsOpenImmersion f.hom] (hf : Function.Surjective (Variety.pointMap f)) :
    RealVariety.cls B = RealVariety.cls A := by
  let C : TopologicalSpace.Closeds B.scheme :=
    ⟨(Set.range f.hom)ᶜ, f.hom.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let g := Variety.closedInclusion B C
  have : IsClosedImmersion g.hom := Variety.closedInclusion_isClosedImmersion B C
  have hg : Set.range g.hom = (Set.range f.hom)ᶜ := Variety.closedInclusion_range B C
  apply RealVariety.cls_eq_of_closedOpen_isEmpty_left
    ⟨g, f, inferInstance, inferInstance, by rw [hg, compl_compl]⟩
  constructor
  intro p
  have hp := (Variety.mem_range_pointMap_of_immersion_iff g (Variety.pointMap g p)).mp ⟨p, rfl⟩
  rw [hg] at hp
  exact hp ((Variety.mem_range_pointMap_of_immersion_iff f _).mp (hf _))

private theorem cls_eq_of_surjective_closed {A B : Variety.Object R} (f : Variety.Morphism A B)
    [IsClosedImmersion f.hom] (hf : Function.Surjective (Variety.pointMap f)) :
    RealVariety.cls B = RealVariety.cls A := by
  apply RealVariety.cls_eq_of_closedOpen_isEmpty_right (Variety.closedOpen_of_closedImmersion f)
  let g := Variety.complementInclusion f
  have : IsOpenImmersion g.hom := Variety.complementInclusion_isOpenImmersion f
  constructor
  intro p
  have hp := (Variety.mem_range_pointMap_of_immersion_iff g (Variety.pointMap g p)).mp ⟨p, rfl⟩
  rw [show Set.range g.hom = (Set.range f.hom)ᶜ from Variety.complementInclusion_range f] at hp
  exact hp ((Variety.mem_range_pointMap_of_immersion_iff f _).mp (hf _))

/-- A variety and the algebraic set of its model have the same real Grothendieck class. -/
theorem cls_eq (M : RealModel X) :
    RealVariety.cls X = AlgebraicSets.algebraicSetClass M.carrier := by
  have := M.openImmersion
  let J := AlgebraicSets.vanishingIdeal M.carrier
  let hJ := AlgebraicSets.vanishingIdeal_isRadical M.carrier
  have h : M.ideal ≤ J := MvPolynomial.le_vanishingIdeal_zeroLocus M.ideal
  let f := affineQuotientMorphism M.radical hJ h
  have : IsClosedImmersion f.hom := affineQuotientMorphism_closed M.radical hJ h
  have hf : Function.Surjective (Variety.pointMap f) := by
    intro p
    obtain ⟨x, rfl⟩ := (affinePointEquiv M.ideal M.radical).surjective p
    have hx : x.val ∈ MvPolynomial.zeroLocus R J := M.isAlgebraicSet.symm ▸ x.property
    exact ⟨affinePointEquiv J hJ ⟨x.val, hx⟩,
      affineQuotientMorphism_point M.radical hJ h ⟨x.val, hx⟩⟩
  exact (cls_eq_of_surjective_open M.inclusion M.surjective_points).trans
    (@cls_eq_of_surjective_closed _ _ _ _ f ‹IsClosedImmersion f.hom› hf)

/-- An algebraic set gives a model of the affine variety of its vanishing ideal. -/
def ofAlgebraicSet {V : Set (Fin n → R)} (_hV : AlgebraicSets.IsAlgebraicSet V) :
    RealModel (AlgebraicSets.algebraicSetVariety V) where
  arity := n
  ideal := AlgebraicSets.vanishingIdeal V
  radical := AlgebraicSets.vanishingIdeal_isRadical V
  inclusion := Variety.Morphism.id _
  openImmersion := by
    rw [Variety.Morphism.id_hom]
    exact @IsOpenImmersion.of_isIso _ _ _ (IsIso.id _)
  surjective_points p := ⟨p, Variety.pointMap_id _ p⟩

/-- The carrier of the model associated to an algebraic set is the given set. -/
@[simp]
theorem carrier_ofAlgebraicSet {V : Set (Fin n → R)} (hV : AlgebraicSets.IsAlgebraicSet V) :
    (ofAlgebraicSet hV).carrier = V := hV

/-- A model of an open subvariety containing every rational point is a model of the whole variety. -/
def ofOpen (j : Variety.Morphism U X) [IsOpenImmersion j.hom]
    (hj : Function.Surjective (Variety.pointMap j)) (M : RealModel U) : RealModel X where
  arity := M.arity
  ideal := M.ideal
  radical := M.radical
  inclusion := j.comp M.inclusion
  openImmersion := by
    have := M.openImmersion
    exact inferInstanceAs (IsOpenImmersion (M.inclusion.hom ≫ j.hom))
  surjective_points := by
    intro p
    obtain ⟨q, rfl⟩ := hj p
    obtain ⟨r, rfl⟩ := M.surjective_points q
    exact ⟨r, Variety.pointMap_comp j M.inclusion r⟩

section Map

/-- An open set containing all rational points contains a principal open with the same property. -/
private theorem exists_principal_open [LinearOrder R] [IsStrictOrderedRing R]
    {A : Type} [CommRing A] [Algebra R A] [IsNoetherianRing A] (U : (Spec (.of A)).Opens)
    (hU : ∀ α : A →ₐ[R] R,
      PrimeSpectrum.comap α.toRingHom (default : PrimeSpectrum R) ∈ U) :
    ∃ d : A, PrimeSpectrum.basicOpen d ≤ U ∧ ∀ α : A →ₐ[R] R, α d ≠ 0 := by
  classical
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    (↑U : Set (Spec (.of A)))ᶜ).mp U.2.isClosed_compl
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  change Ideal.span (s : Set A) = I at hs
  rw [← hs, PrimeSpectrum.zeroLocus_span] at hI
  let d : A := ∑ a ∈ s, a ^ 2
  refine ⟨d, ?_, ?_⟩
  · intro p hp
    by_contra h
    have hz : p ∈ PrimeSpectrum.zeroLocus (s : Set A) := hI ▸ h
    apply hp
    exact Ideal.sum_mem _ fun a ha => Ideal.pow_mem_of_mem _ (hz ha) 2 (by decide)
  · intro α h
    have hz : PrimeSpectrum.comap α.toRingHom (default : PrimeSpectrum R) ∈
        PrimeSpectrum.zeroLocus (s : Set A) := by
      intro a ha
      change α a ∈ (default : PrimeSpectrum R).asIdeal
      have hsquares : ∑ a ∈ s, (α a) ^ 2 = 0 := by
        simpa only [d, map_sum, map_pow] using h
      rw [((Finset.sum_sq_eq_zero_iff s fun a : A => α a).mp hsquares) a ha]
      exact Ideal.zero_mem _
    have hn : (PrimeSpectrum.comap α.toRingHom (default : PrimeSpectrum R) :
        Spec (.of A)) ∈ (↑U : Set (Spec (.of A)))ᶜ :=
      Eq.mpr (congrArg (fun T : Set (Spec (.of A)) =>
        (PrimeSpectrum.comap α.toRingHom (default : PrimeSpectrum R) : Spec (.of A)) ∈ T) hI) hz
    exact hn (hU α)

private def specAlgMap {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (α : A →ₐ[R] B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom α.toRingHom)

private theorem specAlgMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (β : B →ₐ[R] C) (α : A →ₐ[R] B) :
    specAlgMap β ≫ specAlgMap α = specAlgMap (β.comp α) := by
  rw [specAlgMap, specAlgMap, ← Spec.map_comp]
  rfl

private theorem exists_algHom_of_specMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (g : Spec (.of B) ⟶ Spec (.of A))
    (hg : g ≫ Spec.algebraMap R A = Spec.algebraMap R B) :
    ∃ α : A →ₐ[R] B, specAlgMap α = g := by
  let e := Spec.homEquivAlgHom (R := R) (A := A) (B := B)
  exact ⟨e ⟨g, hg⟩, congrArg Subtype.val (e.symm_apply_apply ⟨g, hg⟩)⟩

private def localizedEvaluation {A : Type} [CommRing A] [Algebra R A]
    (d : A) (α : A →ₐ[R] R) (h : α d ≠ 0) :
    Localization.Away d →ₐ[R] R :=
  IsLocalization.Away.liftAlgHom d (isUnit_iff_ne_zero.mpr h)

private theorem localizedEvaluation_apply {A : Type} [CommRing A] [Algebra R A]
    (d : A) (α : A →ₐ[R] R) (h : α d ≠ 0) (a : A) :
    localizedEvaluation d α h (algebraMap A (Localization.Away d) a) = α a :=
  IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr h) a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem exists_localizedAlgHom
    {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {X : Scheme.{0}} (g : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (b : X ⟶ Spec (.of R))
    (hg : g ≫ b = Spec.algebraMap R A) (hj : j ≫ b = Spec.algebraMap R B)
    (d : A) (hd : PrimeSpectrum.basicOpen d ≤ g ⁻¹ᵁ j.opensRange) :
    ∃ α : B →ₐ[R] Localization.Away d, specAlgMap α ≫ j =
      specAlgMap (IsScalarTower.toAlgHom R A (Localization.Away d)) ≫ g := by
  let a : A →ₐ[R] Localization.Away d := IsScalarTower.toAlgHom R A (Localization.Away d)
  let l := specAlgMap a
  have hlOpen : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A) d
  have hl : l.opensRange = PrimeSpectrum.basicOpen d := Scheme.Hom.opensRange_localizationAway (R := .of A) d
  have hsub : Set.range (l ≫ g) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact hd (hl ▸ (show l x ∈ l.opensRange from ⟨x, rfl⟩))
  let t := IsOpenImmersion.lift j (l ≫ g) hsub
  have ht : t ≫ Spec.algebraMap R B = Spec.algebraMap R (Localization.Away d) := by
    dsimp only [t]
    rw [← hj, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hg]
    change specAlgMap a ≫ specAlgMap (Algebra.ofId R A) =
      specAlgMap (Algebra.ofId R (Localization.Away d))
    rw [specAlgMap_comp, Subsingleton.elim (a.comp (Algebra.ofId R A))]
  obtain ⟨α, hα⟩ := exists_algHom_of_specMap t ht
  exact ⟨α, by rw [hα]; exact IsOpenImmersion.lift_fac j (l ≫ g) hsub⟩

variable [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R]

private def mapOfFractions (S T : Semialgebraic.Object R)
    (p d : Fin T.arity → MvPolynomial (Fin S.arity) R)
    (hd : ∀ (x : S) j, MvPolynomial.eval x.val (d j) ≠ 0)
    (hm : ∀ x : S, (fun j => MvPolynomial.eval x.val (p j) /
      MvPolynomial.eval x.val (d j)) ∈ T.domain) :
    Semialgebraic.ContinuousMap S T where
  toFun x := ⟨_, hm x⟩
  continuous_toFun :=
    (continuous_pi fun j =>
      ((p j).continuous_eval.comp continuous_subtype_val).div
        ((d j).continuous_eval.comp continuous_subtype_val) (fun x => hd x j)).subtype_mk hm
  semialgebraic_graph := by
    let eqn (j : Fin T.arity) : Set (Fin (S.arity + T.arity) → R) :=
      {z | MvPolynomial.eval z
        (MvPolynomial.rename (Fin.castAdd T.arity) (p j) -
          MvPolynomial.X (Fin.natAdd S.arity j) *
          MvPolynomial.rename (Fin.castAdd T.arity) (d j)) = 0}
    have hgraph : Semialgebraic.graph (fun x : S => (⟨_, hm x⟩ : T)) =
        ((fun z => z ∘ Fin.castAdd T.arity) ⁻¹' S.domain) ∩ ⋂ j, eqn j := by
      ext z
      simp only [Semialgebraic.graph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter, eqn, map_sub, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X,
        sub_eq_zero, funext_iff]
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun j => ?_⟩
        have hne := hd ⟨_, hx⟩ j
        change MvPolynomial.eval (z ∘ Fin.castAdd T.arity) (d j) ≠ 0 at hne
        exact (div_eq_iff hne).mp (h j)
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun j => ?_⟩
        have hne := hd ⟨_, hx⟩ j
        change MvPolynomial.eval (z ∘ Fin.castAdd T.arity) (d j) ≠ 0 at hne
        exact (div_eq_iff hne).mpr (h j)
    rw [hgraph]
    exact (S.semialgebraic.preimage_coordinates _).inter
      (Semialgebraic.isSemialgebraic_iInter fun j => Semialgebraic.isSemialgebraic_eq_zero _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A morphism of varieties induces a continuous semialgebraic map in affine coordinates. -/
theorem exists_map (M : RealModel Y) (N : RealModel X)
    (f : Variety.Morphism Y X) :
    ∃ φ : Semialgebraic.ContinuousMap M.object N.object,
      ∀ x, N.pointEquiv (φ x) = Variety.pointMap f (M.pointEquiv x) := by
  classical
  let A := MvPolynomial (Fin M.arity) R ⧸ M.ideal
  let B := MvPolynomial (Fin N.arity) R ⧸ N.ideal
  let g : Spec (.of A) ⟶ X.scheme := M.inclusion.hom ≫ f.hom
  let j : Spec (.of B) ⟶ X.scheme := N.inclusion.hom
  have hjOpen : IsOpenImmersion j := N.openImmersion
  have hg : g ≫ X.toBase = Spec.algebraMap R A := by
    dsimp only [g]
    rw [Category.assoc, f.overBase, M.inclusion.overBase]
    rfl
  have hj : j ≫ X.toBase = Spec.algebraMap R B := N.inclusion.overBase
  let U : (Spec (.of A)).Opens := g ⁻¹ᵁ j.opensRange
  have hU (a : A →ₐ[R] R) :
      PrimeSpectrum.comap a.toRingHom (default : PrimeSpectrum R) ∈ U := by
    let x := (zeroLocusAlgEquiv M.ideal).symm a
    have hx : evalQuotient M.ideal x = a := (zeroLocusAlgEquiv M.ideal).apply_symm_apply a
    obtain ⟨y, hy⟩ := N.surjective_points (Variety.pointMap f (M.pointEquiv x))
    have hh := congrArg Subtype.val hy
    rw [pointEquiv_apply, Variety.pointMap_val, Variety.pointMap_val, Variety.pointMap_val,
      Category.assoc, affinePointEquiv_apply_val, hx] at hh
    exact ⟨y.val (default : PrimeSpectrum R),
      congrArg (fun e : Spec (.of R) ⟶ X.scheme => e (default : PrimeSpectrum R)) hh⟩
  obtain ⟨d, hdU, hdne⟩ := exists_principal_open U hU
  obtain ⟨α, hα⟩ := exists_localizedAlgHom g j X.toBase hg hj d hdU
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective d
  have hfrac (i : Fin N.arity) :
      ∃ (k : ℕ) (p : MvPolynomial (Fin M.arity) R),
        α (Ideal.Quotient.mk N.ideal (MvPolynomial.X i)) *
            (algebraMap A (Localization.Away d) d) ^ k =
          algebraMap A (Localization.Away d) (Ideal.Quotient.mk M.ideal p) := by
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj d
      (α (Ideal.Quotient.mk N.ideal (MvPolynomial.X i)))
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨k, p, ha⟩
  choose k p hp using hfrac
  let F (x : M.carrier) : N.carrier := N.pointEquiv.symm (Variety.pointMap f (M.pointEquiv x))
  have hF (x : M.carrier) :
      specAlgMap (evalQuotient N.ideal (F x)) ≫ j = specAlgMap (evalQuotient M.ideal x) ≫ g := by
    have h := congrArg Subtype.val
      (N.pointEquiv.apply_symm_apply (Variety.pointMap f (M.pointEquiv x)))
    change (N.pointEquiv (F x)).val = (Variety.pointMap f (M.pointEquiv x)).val at h
    simpa only [pointEquiv_apply, Variety.pointMap_val, Category.assoc,
      affinePointEquiv_apply_val, specAlgMap, j, g] using h
  have hden (x : M.carrier) (i : Fin N.arity) : MvPolynomial.eval x.val (h ^ k i) ≠ 0 := by
    rw [map_pow]
    apply pow_ne_zero
    have hd := hdne (evalQuotient M.ideal x)
    rw [← hh, evalQuotient_mk, MvPolynomial.aeval_eq_eval] at hd
    exact hd
  have hcoords (x : M.carrier) (i : Fin N.arity) :
      (F x).val i = MvPolynomial.eval x.val (p i) / MvPolynomial.eval x.val (h ^ k i) := by
    let a := evalQuotient M.ideal x
    let e := localizedEvaluation d a (hdne a)
    have he : evalQuotient N.ideal (F x) = e.comp α := by
      apply AlgHom.toRingHom_injective
      apply congrArg CommRingCat.Hom.hom (Spec.map_injective (R := .of _) (S := .of _) ?_)
      change specAlgMap (evalQuotient N.ideal (F x)) = specAlgMap (e.comp α)
      rw [← cancel_mono j]
      have hu : e.comp (IsScalarTower.toAlgHom R A (Localization.Away d)) = a :=
        AlgHom.ext fun a' => localizedEvaluation_apply d a (hdne a) a'
      calc
        _ = specAlgMap (evalQuotient M.ideal x) ≫ g := hF x
        _ = (specAlgMap e ≫ specAlgMap (IsScalarTower.toAlgHom R A
            (Localization.Away d))) ≫ g := by rw [specAlgMap_comp, hu]
        _ = specAlgMap (e.comp α) ≫ j := by
          rw [Category.assoc, ← hα, ← Category.assoc, specAlgMap_comp]
    have hi : e (α (Ideal.Quotient.mk N.ideal (MvPolynomial.X i))) = (F x).val i := by
      rw [← AlgHom.comp_apply, ← he, evalQuotient_mk, MvPolynomial.aeval_X]
    apply (eq_div_iff_mul_eq (hden x i)).mpr
    have hv := congrArg e (hp i)
    change e (_ * _) = e _ at hv
    rw [map_mul, map_pow, hi] at hv
    simp only [e, localizedEvaluation_apply] at hv
    change (F x).val i * a d ^ k i = a (Ideal.Quotient.mk M.ideal (p i)) at hv
    rw [← hh] at hv
    change (F x).val i * evalQuotient M.ideal x (Ideal.Quotient.mk M.ideal h) ^ k i =
      evalQuotient M.ideal x (Ideal.Quotient.mk M.ideal (p i)) at hv
    simp only [evalQuotient_mk, MvPolynomial.aeval_eq_eval] at hv
    simpa only [map_pow] using hv
  have heq (x : M.object) :
      (fun i => MvPolynomial.eval x.val (p i) / MvPolynomial.eval x.val (h ^ k i)) =
        (F x).val := funext fun i => (hcoords x i).symm
  have hmem (x : M.object) :
      (fun i => MvPolynomial.eval x.val (p i) / MvPolynomial.eval x.val (h ^ k i)) ∈
        N.object.domain := by
    rw [heq]
    exact (F x).property
  refine ⟨mapOfFractions M.object N.object p (fun i => h ^ k i) hden hmem, fun x => ?_⟩
  have hφ : mapOfFractions M.object N.object p (fun i => h ^ k i) hden hmem x = F x :=
    Subtype.ext (heq x)
  rw [hφ]
  exact N.pointEquiv.apply_symm_apply _

end Map

section Homeomorph

variable [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R]

/-- An isomorphism of varieties induces a semialgebraic homeomorphism between their model carriers. -/
def homeomorph (M : RealModel X) (N : RealModel Y) (e : Variety.Iso X Y) :
    Semialgebraic.Homeomorph M.object N.object := by
  let f := (M.exists_map N e.toMorphism).choose
  let g := (N.exists_map M e.invMorphism).choose
  have hf := (M.exists_map N e.toMorphism).choose_spec
  have hg := (N.exists_map M e.invMorphism).choose_spec
  refine ⟨f, g, fun x => M.pointEquiv.injective ?_, fun y => N.pointEquiv.injective ?_⟩
  · rw [hg, hf, ← Variety.pointMap_comp, e.invMorphism_comp_toMorphism, Variety.pointMap_id]
  · rw [hf, hg, ← Variety.pointMap_comp, e.toMorphism_comp_invMorphism, Variety.pointMap_id]

/-- The model homeomorphism induces the original isomorphism on rational points. -/
theorem homeomorph_pointEquiv (M : RealModel X) (N : RealModel Y) (e : Variety.Iso X Y)
    (x : M.carrier) :
    N.pointEquiv ((M.homeomorph N e).hom x) = Variety.pointMap e.toMorphism (M.pointEquiv x) :=
  (M.exists_map N e.toMorphism).choose_spec x

end Homeomorph

section ClosedPresentation

variable {R : Type} [Field R] {n : ℕ} {W : Variety.Object R}
  {A : Type} [CommRing A] [Algebra R A]

private structure ClosedPresentation (F : MvPolynomial (Fin n) R →ₐ[R] A)
    (j : W.scheme ⟶ Spec (.of A)) where
  ideal : Ideal (MvPolynomial (Fin n) R)
  radical : ideal.IsRadical
  iso : Variety.Iso (affineVariety ideal radical) W
  fac : iso.iso.hom ≫ j ≫ Spec.map (CommRingCat.ofHom F.toRingHom) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ideal))

private def closedPresentation (F : MvPolynomial (Fin n) R →ₐ[R] A)
    (hF : Function.Surjective F) (j : W.scheme ⟶ Spec (.of A)) [IsClosedImmersion j]
    (hj : j ≫ Spec.algebraMap R A = W.toBase) : ClosedPresentation F j := by
  classical
  let f := Spec.map (CommRingCat.ofHom F.toRingHom)
  haveI : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hF
  let h := (IsClosedImmersion.Spec_iff (f := j ≫ f)).mp inferInstance
  let I := h.choose
  let e := h.choose_spec.choose
  have he : j ≫ f = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
    h.choose_spec.choose_spec
  letI : AlgebraicGeometry.IsReduced W.scheme := W.reduced
  have hI : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).mpr <|
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion e.inv)
  have hfac : e.inv ≫ j ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    calc
      _ = e.inv ≫ e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
        congrArg (e.inv ≫ ·) he
      _ = _ := e.inv_hom_id_assoc _
  have hf : f ≫ Spec.algebraMap R (MvPolynomial (Fin n) R) = Spec.algebraMap R A := by
    unfold f Spec.algebraMap
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext F.commutes
  refine ⟨I, hI, ⟨e.symm, ?_⟩, hfac⟩
  change e.inv ≫ W.toBase = Spec.algebraMap R (MvPolynomial (Fin n) R ⧸ I)
  calc
    _ = (e.inv ≫ j ≫ f) ≫ Spec.algebraMap R (MvPolynomial (Fin n) R) := by
      simp only [Category.assoc, hf, hj]
    _ = _ := by
      rw [hfac, ← Spec.map_comp]
      rfl

private theorem ClosedPresentation.ker_le {F : MvPolynomial (Fin n) R →ₐ[R] A}
    {j : W.scheme ⟶ Spec (.of A)} (D : ClosedPresentation F j) :
    RingHom.ker F.toRingHom ≤ D.ideal := by
  let u : Spec (.of (MvPolynomial (Fin n) R ⧸ D.ideal)) ⟶ Spec (.of A) :=
    D.iso.iso.hom ≫ j
  have hcomp : CommRingCat.ofHom F.toRingHom ≫ Spec.preimage u =
      CommRingCat.ofHom (Ideal.Quotient.mk D.ideal) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact (Category.assoc D.iso.iso.hom j (Spec.map (CommRingCat.ofHom F.toRingHom))).trans D.fac
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  calc
    _ = (Spec.preimage u).hom (F p) := congr(($hcomp).hom p).symm
    _ = 0 := by rw [show F p = 0 from hp, map_zero]

end ClosedPresentation

private def ofAffineIso {I : Ideal (MvPolynomial (Fin n) R)} {hI : I.IsRadical}
    (e : Variety.Iso (affineVariety I hI) X) : RealModel X where
  arity := n
  ideal := I
  radical := hI
  inclusion := e.toMorphism
  openImmersion := IsOpenImmersion.of_isIso e.iso.hom
  surjective_points := (Variety.pointIsoEquiv e).surjective

section Closed

open CategoryTheory.Limits

variable (M : RealModel X) (i : Variety.Morphism Z X) [IsClosedImmersion i.hom]

private def closedPatch : Variety.Object R := by
  letI := M.openImmersion
  letI : AlgebraicGeometry.IsReduced Z.scheme := Z.reduced
  letI := isReduced_of_isOpenImmersion (pullback.snd M.inclusion.hom i.hom)
  exact Variety.immersedObject Z (pullback.snd M.inclusion.hom i.hom)

private def closedPatchInclusion : Variety.Morphism (closedPatch M i) Z := by
  letI := M.openImmersion
  letI : AlgebraicGeometry.IsReduced Z.scheme := Z.reduced
  letI := isReduced_of_isOpenImmersion (pullback.snd M.inclusion.hom i.hom)
  exact Variety.immersedInclusion Z (pullback.snd M.inclusion.hom i.hom)

private instance closedPatchInclusion_open : IsOpenImmersion (closedPatchInclusion M i).hom := by
  have := M.openImmersion
  exact inferInstanceAs (IsOpenImmersion (pullback.snd M.inclusion.hom i.hom))

omit [IsClosedImmersion i.hom] in
private theorem closedPatchInclusion_surjective :
    Function.Surjective (Variety.pointMap (closedPatchInclusion M i)) := by
  intro p
  have := M.openImmersion
  apply (Variety.mem_range_pointMap_of_immersion_iff (closedPatchInclusion M i) p).mpr
  change p.val (default : PrimeSpectrum R) ∈ Set.range (pullback.snd M.inclusion.hom i.hom)
  rw [IsOpenImmersion.range_pullbackSnd]
  change (Variety.pointMap i p).val (default : PrimeSpectrum R) ∈ Set.range M.inclusion.hom
  exact (Variety.mem_range_pointMap_of_immersion_iff M.inclusion _).mp (M.surjective_points _)

private def closedPatchFst :
    (closedPatch M i).scheme ⟶ Spec (.of (MvPolynomial (Fin M.arity) R ⧸ M.ideal)) :=
  pullback.fst M.inclusion.hom i.hom

private instance closedPatchFst_closed : IsClosedImmersion (closedPatchFst M i) := by
  change IsClosedImmersion (pullback.fst M.inclusion.hom i.hom)
  exact IsClosedImmersion.isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback M.inclusion.hom i.hom).flip ‹IsClosedImmersion i.hom›

omit [IsClosedImmersion i.hom] in
private theorem closedPatchFst_overBase :
    closedPatchFst M i ≫ Spec.algebraMap R (MvPolynomial (Fin M.arity) R ⧸ M.ideal) =
      (closedPatch M i).toBase := by
  change pullback.fst M.inclusion.hom i.hom ≫ (affineVariety M.ideal M.radical).toBase =
    pullback.snd M.inclusion.hom i.hom ≫ Z.toBase
  rw [← M.inclusion.overBase, ← i.overBase, pullback.condition_assoc]

private def closedPatchPresentation :=
  closedPresentation (Ideal.Quotient.mkₐ R M.ideal) Ideal.Quotient.mk_surjective
    (closedPatchFst M i) (closedPatchFst_overBase M i)

/-- A closed subvariety inherits a model in the same ambient affine coordinates. -/
def closed : RealModel Z :=
  ofOpen (closedPatchInclusion M i) (closedPatchInclusion_surjective M i)
    (ofAffineIso (closedPatchPresentation M i).iso)

/-- Restricting a model to a closed subvariety preserves the number of coordinates. -/
@[simp]
theorem closed_arity : (M.closed i).arity = M.arity := rfl

private theorem closed_ideal_le : M.ideal ≤ (M.closed i).ideal := by
  intro p hp
  exact (closedPatchPresentation M i).ker_le (Ideal.Quotient.eq_zero_iff_mem.mpr hp)

/-- Every point in the restricted carrier belongs to the original carrier in the same coordinates. -/
theorem carrier_closed_subset : (M.closed i).carrier ⊆ M.carrier :=
  MvPolynomial.zeroLocus_anti_mono (closed_ideal_le M i)

set_option backward.isDefEq.respectTransparency false in
private theorem closed_comp_inclusion :
    i.comp (M.closed i).inclusion =
      M.inclusion.comp (affineQuotientMorphism M.radical (M.closed i).radical
        (closed_ideal_le M i)) := by
  let P := closedPatchPresentation M i
  let q := affineQuotientMorphism M.radical (M.closed i).radical (closed_ideal_le M i)
  have hq : P.iso.iso.hom ≫ closedPatchFst M i = q.hom := by
    let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk M.ideal))
    have : Mono π := by
      have : IsClosedImmersion π := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
      infer_instance
    apply (cancel_mono π).mp
    rw [Category.assoc, ← show Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mkₐ R M.ideal).toRingHom) = π from rfl, P.fac]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl
  apply Variety.Morphism.ext
  change (P.iso.iso.hom ≫ pullback.snd M.inclusion.hom i.hom) ≫ i.hom = q.hom ≫ M.inclusion.hom
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  exact congrArg (fun g => g ≫ M.inclusion.hom) hq

set_option backward.isDefEq.respectTransparency false in
/-- The closed inclusion sends a point of the restricted model to the point with the same coordinates. -/
theorem closed_pointEquiv (x : (M.closed i).carrier) :
    Variety.pointMap i ((M.closed i).pointEquiv x) =
      M.pointEquiv ⟨x.val, M.carrier_closed_subset i x.property⟩ := by
  rw [pointEquiv_apply, pointEquiv_apply, ← Variety.pointMap_comp, closed_comp_inclusion,
    Variety.pointMap_comp, affineQuotientMorphism_point]

/-- The restricted carrier consists exactly of the points mapping into the closed subvariety. -/
theorem carrier_closed : (M.closed i).carrier =
    {x | ∃ hx : x ∈ M.carrier, M.pointEquiv ⟨x, hx⟩ ∈ Set.range (Variety.pointMap i)} := by
  ext x
  constructor
  · intro hx
    exact ⟨M.carrier_closed_subset i hx, (M.closed i).pointEquiv ⟨x, hx⟩,
      M.closed_pointEquiv i ⟨x, hx⟩⟩
  · rintro ⟨hx, p, hp⟩
    let y := (M.closed i).pointEquiv.symm p
    have hy : M.pointEquiv ⟨y.val, M.carrier_closed_subset i y.property⟩ =
        M.pointEquiv ⟨x, hx⟩ := by
      rw [← M.closed_pointEquiv i y, show (M.closed i).pointEquiv y = p from
        (M.closed i).pointEquiv.apply_symm_apply p, hp]
    have hxy : y.val = x := congrArg Subtype.val (M.pointEquiv.injective hy)
    rw [← hxy]
    exact y.property

end Closed

end RealModel

attribute [local instance] MvPolynomial.gradedAlgebra

namespace RealModels

section QuadricChart

open HomogeneousLocalization

private def quadric (R : Type) [Field R] (n : ℕ) : MvPolynomial (Fin (n + 1)) R :=
  ∑ i, MvPolynomial.X i ^ 2

private theorem quadric_homogeneous (R : Type) [Field R] (n : ℕ) :
    quadric R n ∈ ProjectiveVariety.grading R n 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i 2

private abbrev QuadricChart (R : Type) [Field R] (n : ℕ) :=
  Away (ProjectiveVariety.grading R n) (quadric R n)

variable (R : Type) [Field R] (n : ℕ)

private theorem adjoin_variables_eq_top :
    Algebra.adjoin (ProjectiveVariety.grading R n 0)
      (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)) = ⊤ := by
  apply top_unique
  intro p _
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ (ProjectiveVariety.constants R n c)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p j hp => exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self j))

private instance : Algebra R (QuadricChart R n) :=
  ((fromZeroRingHom (ProjectiveVariety.grading R n) (Submonoid.powers (quadric R n))).comp
    (ProjectiveVariety.constants R n)).toAlgebra

private theorem quadricAway_toBase :
    Proj.awayι (ProjectiveVariety.grading R n) (quadric R n) (quadric_homogeneous R n)
        (by decide) ≫ ProjectiveVariety.spaceToBase R n =
      Spec.algebraMap R (QuadricChart R n) := by
  rw [ProjectiveVariety.spaceToBase, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private def quadricCoordinate (i j : Fin (n + 1)) : QuadricChart R n :=
  Away.mk (ProjectiveVariety.grading R n) (quadric_homogeneous R n) 1
    (MvPolynomial.X i * MvPolynomial.X j)
    ((MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R j))

private def quadricPresentation :
    MvPolynomial (Fin ((n + 1) * (n + 1))) R →ₐ[R] QuadricChart R n :=
  MvPolynomial.aeval fun i => quadricCoordinate R n
    (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem quadricCoordinate_mem_range (i j : Fin (n + 1)) :
    quadricCoordinate R n i j ∈ (quadricPresentation R n).range := by
  refine ⟨MvPolynomial.X (finProdFinEquiv (i, j)), ?_⟩
  change quadricPresentation R n (MvPolynomial.X _) = _
  unfold quadricPresentation
  rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply]

private theorem multiset_X_homogeneous (s : Multiset (Fin (n + 1))) :
    ((s.map (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)).prod).IsHomogeneous
      s.card := by
  induction s using Multiset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (n + 1)) R
  | cons i s ih =>
    simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X R i).mul ih

/-- A monomial of degree `2a` over `q^a` is a product of `a` quadratic fractions. -/
private theorem paired_monomial_mem (a : ℕ) (s : Multiset (Fin (n + 1)))
    (hs : s.card = a • (2 : ℕ)) :
    Away.mk (ProjectiveVariety.grading R n) (quadric_homogeneous R n) a
      (s.map MvPolynomial.X).prod (hs ▸ multiset_X_homogeneous R n s) ∈
        (quadricPresentation R n).range := by
  induction a generalizing s with
  | zero =>
    have h : s = 0 := Multiset.card_eq_zero.mp (by simpa using hs)
    subst s
    have heq : Away.mk (ProjectiveVariety.grading R n) (quadric_homogeneous R n) 0
        ((Multiset.map MvPolynomial.X 0).prod) (hs ▸ multiset_X_homogeneous R n 0) = 1 := by
      apply HomogeneousLocalization.val_injective
      simp
    rw [heq]
    exact (quadricPresentation R n).range.one_mem
  | succ a ih =>
    rename_i s
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by
      simp [hs])
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hi
    obtain ⟨j, hj⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by
      simp only [Multiset.card_cons, nsmul_eq_mul, Nat.cast_id] at hs
      omega)
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hj
    have hs' : s.card = a • (2 : ℕ) := by
      simp only [Multiset.card_cons, nsmul_eq_mul, Nat.cast_id] at hs ⊢
      omega
    have heq : Away.mk (ProjectiveVariety.grading R n) (quadric_homogeneous R n) (a + 1)
        ((i ::ₘ j ::ₘ s).map MvPolynomial.X).prod
        (hs ▸ multiset_X_homogeneous R n _) =
      quadricCoordinate R n i j *
        Away.mk (ProjectiveVariety.grading R n) (quadric_homogeneous R n) a
          (s.map MvPolynomial.X).prod (hs' ▸ multiset_X_homogeneous R n s) := by
      apply HomogeneousLocalization.val_injective
      simp only [Away.val_mk, HomogeneousLocalization.val_mul, quadricCoordinate,
        Multiset.map_cons, Multiset.prod_cons]
      congr 1
      · exact (mul_assoc _ _ _).symm
      · ext
        simp [pow_succ', mul_comm]
    rw [heq]
    exact (quadricPresentation R n).range.mul_mem (quadricCoordinate_mem_range R n i j) (ih s hs')

private theorem quadricPresentation_surjective : Function.Surjective (quadricPresentation R n) := by
  classical
  let 𝒜 := ProjectiveVariety.grading R n
  let S := (quadricPresentation R n).range
  let S₀ : Submodule (𝒜 0) (QuadricChart R n) :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := by
        intro r x hx
        have hr : ∃ c, ProjectiveVariety.constants R n c = r := by
          have hp : (r : MvPolynomial (Fin (n + 1)) R).totalDegree = 0 :=
            (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).2 r.property
          exact ⟨_, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp).symm⟩
        obtain ⟨c, hc⟩ := hr
        change (algebraMap (𝒜 0) (QuadricChart R n) r) * x ∈ S
        rw [← hc]
        exact S.mul_mem (S.algebraMap_mem c) hx }
  have htop := Away.span_mk_prod_pow_eq_top (quadric_homogeneous R n)
    (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    (adjoin_variables_eq_top R n) (fun _ => 1) (fun i => MvPolynomial.isHomogeneous_X R i)
  have hle : ⊤ ≤ S₀ := by
    rw [← htop, Submodule.span_le]
    rintro _ ⟨a, ai, hai, rfl⟩
    let s : Multiset (Fin (n + 1)) := ∑ i, Multiset.replicate (ai i) i
    have hs : s.card = a • (2 : ℕ) := by
      simpa [s, Multiset.card_sum] using hai
    have heq : (s.map (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)).prod =
        ∏ i, MvPolynomial.X i ^ ai i := by
      change (((Multiset.mapAddMonoidHom MvPolynomial.X) _ : Multiset _)).prod = _
      simp only [s, map_sum, Multiset.mapAddMonoidHom_apply, Multiset.map_replicate,
        Multiset.prod_sum, Multiset.prod_replicate]
    change _ ∈ S
    have h := paired_monomial_mem R n a s hs
    convert h using 1
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, heq]
  intro x
  exact hle (show x ∈ (⊤ : Submodule (𝒜 0) (QuadricChart R n)) from trivial)

private def quadricRelation : MvPolynomial (Fin ((n + 1) * (n + 1))) R :=
  (∑ i, MvPolynomial.X i ^ 2) - 1

private theorem quadricPresentation_relation :
    quadricPresentation R n (quadricRelation R n) = 0 := by
  classical
  unfold quadricRelation quadricPresentation
  rw [map_sub, map_one, sub_eq_zero, map_sum]
  simp only [map_pow, MvPolynomial.aeval_X]
  rw [← Fintype.sum_equiv finProdFinEquiv _ _
    (fun ij => by rw [Equiv.symm_apply_apply])]
  apply HomogeneousLocalization.val_injective
  let valMap := algebraMap (QuadricChart R n) (Localization.Away (quadric R n))
  change valMap (∑ ij : Fin (n + 1) × Fin (n + 1), (quadricCoordinate R n ij.1 ij.2) ^ 2) =
    valMap 1
  simp only [map_one, map_sum, map_pow]
  change (∑ ij : Fin (n + 1) × Fin (n + 1),
    (Localization.mk (MvPolynomial.X (R := R) ij.1 * MvPolynomial.X ij.2)
      (⟨quadric R n ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (quadric R n))) ^ 2) = 1
  simp only [Localization.mk_pow]
  let d : Submonoid.powers (quadric R n) := ⟨(quadric R n) ^ 2, ⟨2, rfl⟩⟩
  have hd : (⟨quadric R n ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (quadric R n)) ^ 2 = d := by
    ext
    simp [d]
  rw [hd, ← Localization.mk_sum]
  have hsum : (∑ ij : Fin (n + 1) × Fin (n + 1),
      (MvPolynomial.X (R := R) ij.1 * MvPolynomial.X ij.2) ^ 2) =
      (d : MvPolynomial (Fin (n + 1)) R) := by
    rw [Fintype.sum_prod_type]
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    change _ = (quadric R n) ^ 2
    rw [quadric, pow_two]
  rw [hsum]
  exact Localization.mk_self d

private theorem quadric_zeroLocus_bounded [LinearOrder R] [IsStrictOrderedRing R]
    (J : Ideal (MvPolynomial (Fin ((n + 1) * (n + 1))) R))
    (hJ : quadricRelation R n ∈ J) :
    AlgebraicSets.IsCoordinateBounded (MvPolynomial.zeroLocus R J) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro x hx j
  have hs := MvPolynomial.mem_zeroLocus_iff.mp hx (quadricRelation R n) hJ
  have heq : ∑ i, x i ^ 2 = 1 := by
    simpa [quadricRelation, map_sub, map_sum, map_pow, sub_eq_zero] using hs
  apply (sq_le_one_iff_abs_le_one _).mp
  rw [← heq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)

end QuadricChart

open HomogeneousLocalization

private theorem variable_basicOpens_cover (R : Type) [Field R] (n : ℕ) :
    ⨆ i : Fin (n + 1), Proj.basicOpen (ProjectiveVariety.grading R n) (MvPolynomial.X i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · exact fun i => ⟨1, MvPolynomial.isHomogeneous_X R i⟩
  · exact adjoin_variables_eq_top R n

private abbrev VariableChart (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :=
  Away (ProjectiveVariety.grading R n) (MvPolynomial.X i)

private def variableRatio (R : Type) [Field R] (n : ℕ) (i j : Fin (n + 1)) :
    VariableChart R n i :=
  Away.mk (ProjectiveVariety.grading R n) (MvPolynomial.isHomogeneous_X R i) 1
    (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j)

private def quadricRatio (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :
    VariableChart R n i :=
  Away.mk (ProjectiveVariety.grading R n) (MvPolynomial.isHomogeneous_X R i) 2
    (quadric R n) (quadric_homogeneous R n)

private theorem variableRatio_self (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :
    variableRatio R n i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [variableRatio, HomogeneousLocalization.val_one]
  change Localization.mk (MvPolynomial.X i) (⟨MvPolynomial.X i ^ 1, ⟨1, rfl⟩⟩ :
    Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) = 1
  simpa only [pow_one] using
    (Localization.mk_self (⟨MvPolynomial.X i ^ 1, ⟨1, rfl⟩⟩ :
      Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)))

private theorem quadricRatio_eq_sum (R : Type) [Field R] (n : ℕ) (i : Fin (n + 1)) :
    quadricRatio R n i = ∑ j, variableRatio R n i j ^ 2 := by
  apply HomogeneousLocalization.val_injective
  change _ = algebraMap (VariableChart R n i)
    (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
      (∑ j, variableRatio R n i j ^ 2)
  simp only [map_sum, map_pow, HomogeneousLocalization.algebraMap_apply, quadricRatio,
    variableRatio]
  let d (k : ℕ) : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) :=
    ⟨MvPolynomial.X i ^ k, ⟨k, rfl⟩⟩
  change Localization.mk (quadric R n) (d 2) =
    ∑ j, (Localization.mk (MvPolynomial.X j) (d 1)) ^ 2
  have hd : d 1 ^ 2 = d 2 := by
    apply Subtype.ext
    simp [d]
  simp only [Localization.mk_pow, hd, quadric, Localization.mk_sum]

private theorem quadricRatio_pos (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) (i : Fin (n + 1)) (a : VariableChart R n i →+* R) :
    0 < a (quadricRatio R n i) := by
  rw [quadricRatio_eq_sum, map_sum]
  apply Finset.sum_pos' (fun j _ => by rw [map_pow]; exact sq_nonneg _)
  exact ⟨i, Finset.mem_univ i, by simp [variableRatio_self]⟩

private theorem range_subset_quadricChart (R : Type) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) (p : Spec (.of R) ⟶ Proj (ProjectiveVariety.grading R n)) :
    Set.range p ⊆ Proj.basicOpen (ProjectiveVariety.grading R n) (quadric R n) := by
  rw [Variety.Immersions.range_fieldSpec_subset_iff]
  let x : Spec (.of R) := (default : PrimeSpectrum R)
  change p x ∈ _
  have hx : p x ∈ ⨆ i : Fin (n + 1),
      Proj.basicOpen (ProjectiveVariety.grading R n) (MvPolynomial.X i) := by
    rw [variable_basicOpens_cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let G := ProjectiveVariety.grading R n
  let W := Proj.basicOpen G (MvPolynomial.X i)
  have hp : Set.range p ⊆ Set.range W.ι := by
    have h : Set.range p ⊆ (W : Set (Proj G)) :=
      (Variety.Immersions.range_fieldSpec_subset_iff _ _).mpr hi
    simpa only [← Scheme.Hom.coe_opensRange, W.opensRange_ι] using h
  let pW := IsOpenImmersion.lift W.ι p hp
  let φ := pW ≫ Proj.basicOpenToSpec G (MvPolynomial.X i)
  obtain ⟨a, ha⟩ := Spec.map_surjective φ
  have hy : (pW x).1 = p x :=
    congrArg (fun f : Spec (.of R) ⟶ Proj G => f x) (IsOpenImmersion.lift_fac W.ι p hp)
  change p x ∈ Proj.basicOpen G (quadric R n)
  rw [Proj.mem_basicOpen, ← hy]
  intro hz
  let z : NumDenSameDeg G (Submonoid.powers (MvPolynomial.X i)) :=
    ⟨2, ⟨quadric R n, quadric_homogeneous R n⟩,
      ⟨MvPolynomial.X i ^ 2, MvPolynomial.isHomogeneous_X_pow i 2⟩, ⟨2, rfl⟩⟩
  have hz' := (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply G (pW x) z).mpr hz
  change quadricRatio R n i ∈ (φ x).asIdeal at hz'
  rw [← ha] at hz'
  change a.hom (quadricRatio R n i) ∈ x.asIdeal at hz'
  have hx' : x = ((⊥ : PrimeSpectrum R) : Spec (.of R)) := Subsingleton.elim _ _
  rw [hx', PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hz'
  exact (ne_of_gt (quadricRatio_pos R n i a.hom)) hz'

private theorem exists_open_in_quadricChart (R : Type) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (X : Variety.Object R) (n : ℕ)
    (i : X.scheme ⟶ Proj (ProjectiveVariety.grading R n)) [IsClosedImmersion i]
    (hiBase : i ≫ ProjectiveVariety.spaceToBase R n = X.toBase) :
    ∃ (U : X.scheme.Opens) (j : (Variety.openObject X U).scheme ⟶ Spec (.of (QuadricChart R n))),
      IsClosedImmersion j ∧
      j ≫ Spec.algebraMap R (QuadricChart R n) = (Variety.openObject X U).toBase ∧
      Function.Surjective (Variety.pointMap (Variety.openInclusion X U)) := by
  let W := Proj.basicOpen (ProjectiveVariety.grading R n) (quadric R n)
  let U := i ⁻¹ᵁ W
  let e : W.toScheme ≅ Spec (.of (QuadricChart R n)) :=
    Proj.basicOpenIsoSpec (ProjectiveVariety.grading R n) (quadric R n)
      (quadric_homogeneous R n) (by decide)
  let j : (Variety.openObject X U).scheme ⟶ Spec (.of (QuadricChart R n)) :=
    (i ∣_ W) ≫ e.hom
  refine ⟨U, j, ?_, ?_, ?_⟩
  · exact IsClosedImmersion.comp (i ∣_ W) e.hom
  · rw [← quadricAway_toBase]
    change ((i ∣_ W) ≫ e.hom) ≫ (e.inv ≫ W.ι) ≫
      ProjectiveVariety.spaceToBase R n = (i ⁻¹ᵁ W).ι ≫ X.toBase
    simp [hiBase]
  · have := Variety.openInclusion_isOpenImmersion X U
    intro p
    apply (Variety.mem_range_pointMap_of_immersion_iff (Variety.openInclusion X U) p).mpr
    rw [Variety.openInclusion_range]
    exact range_subset_quadricChart R n (p.val ≫ i) ⟨(default : PrimeSpectrum R), rfl⟩

end RealModels

open RealModels in
/-- A projective variety over an ordered field has a model with closed, coordinate-bounded carrier. -/
theorem exists_closedBounded_model [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [OrderTopology R] (X : Variety.Object R)
    (hX : ProjectiveVariety.IsProjective X) :
    ∃ M : RealModel X, IsClosed M.carrier ∧ AlgebraicSets.IsCoordinateBounded M.carrier := by
  obtain ⟨n, i, hi, hiBase⟩ := hX
  obtain ⟨U, j, hj, hjBase, hU⟩ := exists_open_in_quadricChart R X n i hiBase
  let P := RealModel.closedPresentation (quadricPresentation R n)
    (quadricPresentation_surjective R n) j hjBase
  have := Variety.openInclusion_isOpenImmersion X U
  let M := RealModel.ofOpen (Variety.openInclusion X U) hU (RealModel.ofAffineIso P.iso)
  refine ⟨M, M.isAlgebraicSet.isClosed, quadric_zeroLocus_bounded R n P.ideal ?_⟩
  exact P.ker_le (quadricPresentation_relation R n)

end MotivicMilnor.Section3
