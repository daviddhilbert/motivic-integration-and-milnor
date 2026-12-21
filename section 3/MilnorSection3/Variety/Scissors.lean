import MilnorSection3.Variety.Products
import MilnorSection3.Variety.Immersions
import HilbertMathlib.Foundation.Grothendieck.PositivePresentation
import HilbertMathlib.Foundation.Grothendieck.PositiveCompletion
import FubiniTheorems.Decomposition.LocallyClosedScissorAdditivity

/-!
# Section 3 · The Grothendieck semiring and ring `K Var_k` of algebraic varieties over `k`

Formalization of the Grothendieck semiring `Variety.KPlus k` and Grothendieck ring
`Variety.K k` (`KVar k`, specializing to `KVarR` and `KVarC`) of algebraic varieties over a
field `k`, used in Section 3.2 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* `Variety.ClosedOpen X Y Z`: a decomposition of `X` into a closed subvariety `Y` and its
  complementary open subvariety `Z`;
* `Variety.presentation k`: a `PositiveGrothendieck.Presentation (Variety.Object k)` encoding
  isomorphisms, empty variety, unit (`Spec k`), reduced products, and closed-open scissors
  `[X] = [Y] + [Z]`;
* `Variety.KPlus k` and `Variety.K k`: the positive Grothendieck semiring and its groupification,
  with class maps `Variety.clsPlus` and `Variety.cls`, all defining class identities, and the
  universal properties (`Variety.Invariant`, `Variety.liftPlus`, `Variety.lift`,
  `Variety.universalEquivPlus`, `Variety.universalEquiv`, `Variety.homPlus_ext`,
  `Variety.hom_ext`);
* `Variety.subsetClass` and `Variety.scissorFunction`: applying
  `finite_locallyClosed_scissor_partition` to obtain additivity for every finite disjoint
  partition into locally closed pieces (`Variety.cls_finite_locallyClosed_partition`,
  `Variety.cls_finite_immersed_partition`);
* `Variety.commonImmersionObject` and `Variety.ImmersedPresentation`: common refinements of
  immersions (preserving affineness via separatedness of the ambient variety), independence of
  the class of an immersed presentation, refinement, pullback, and point-set partition bijections;
* paper-level abbreviations `KVar`, `KVarR`, and `KVarC` in `MotivicMilnor.Section3`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Variety.Scissors`.
* Variety Grothendieck ring constructions live in `MotivicMilnor.Section3.Variety`.
* Paper-level ring abbreviations `KVar`, `KVarR`, `KVarC` live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open DiamondIntegral.Section5 SpecialTransformations.Section4

namespace MotivicMilnor.Section3

namespace Variety

namespace Scissors

variable {k : Type} [Field k]

/-- The first projection of a reduced pullback along an immersion is an immersion. -/
theorem reducedPullbackFst_immersion {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] :
    IsImmersion (reducedPullbackFst f.hom g.hom) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f.hom g.hom)) :=
    schemeReductionMap_isClosedImmersion _
  unfold reducedPullbackFst
  infer_instance

/-- The second projection of a reduced pullback along an immersion is an immersion. -/
theorem reducedPullbackSnd_immersion {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion f.hom] :
    IsImmersion (reducedPullbackSnd f.hom g.hom) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f.hom g.hom)) :=
    schemeReductionMap_isClosedImmersion _
  unfold reducedPullbackSnd
  infer_instance

/-- Any morphism from an affine variety into a variety over `k` is an affine morphism, because
the target is separated over `Spec k`. -/
theorem isAffineHom_of_isAffine_source {X Y : Object k} [IsAffine Y.scheme] (f : Morphism Y X) :
    IsAffineHom f.hom := by
  have : IsSeparated X.toBase := X.separated
  have : IsAffineHom (f.hom ≫ X.toBase) := by
    rw [f.overBase]
    exact (HasAffineProperty.iff_of_isAffine (P := @IsAffineHom)).mpr inferInstance
  exact IsAffineHom.of_comp f.hom X.toBase

/-- The reduced fibre product of two affine varieties over any variety `X` is affine. -/
theorem reducedPullback_isAffine_over_variety {X Y Z : Object k}
    [IsAffine Y.scheme] [IsAffine Z.scheme] (f : Morphism Y X) (g : Morphism Z X) :
    IsAffine (reducedPullback f.hom g.hom) := by
  have : IsAffineHom g.hom := isAffineHom_of_isAffine_source g
  have : IsAffineHom (pullback.fst f.hom g.hom) :=
    MorphismProperty.pullback_fst f.hom g.hom inferInstance
  have : IsAffine (pullback f.hom g.hom) := isAffine_of_isAffineHom (pullback.fst f.hom g.hom)
  have : IsClosedImmersion (schemeReductionMap (pullback f.hom g.hom)) :=
    schemeReductionMap_isClosedImmersion _
  exact isAffine_of_isAffineHom (schemeReductionMap (pullback f.hom g.hom))

end Scissors

section GrothendieckRing

variable {k : Type} [Field k]

attribute [local instance] Object.reduced

/-! ### Closed-open scissor decompositions -/

/-- A closed-open decomposition of a variety `X` over `k`: a closed immersion `i : Y ⟶ X` and an
open immersion `j : Z ⟶ X` with complementary images. -/
def ClosedOpen (X Y Z : Object k) : Prop :=
  ∃ (i : Morphism Y X) (j : Morphism Z X),
    IsClosedImmersion i.hom ∧
    IsOpenImmersion j.hom ∧
    Set.range j.hom = (Set.range i.hom)ᶜ

/-- Every closed subset `Z` of `X` yields a `ClosedOpen` decomposition of `X` into
`closedObject X Z` and `closedComplementObject X Z`. -/
theorem closedOpen_of_closeds (X : Object k) (Z : Closeds X.scheme) :
    ClosedOpen X (closedObject X Z) (closedComplementObject X Z) :=
  ⟨closedInclusion X Z, closedComplementInclusion X Z,
    closedInclusion_isClosedImmersion X Z,
    closedComplementInclusion_isOpenImmersion X Z,
    closedComplementInclusion_range_compl X Z⟩

/-- Every closed immersion `i : Z ⟶ X` yields a `ClosedOpen` decomposition of `X` into `Z` and
`complementObject i`. -/
theorem closedOpen_of_closedImmersion {X Z : Object k}
    (i : Morphism Z X) [IsClosedImmersion i.hom] :
    ClosedOpen X Z (complementObject i) :=
  ⟨i, complementInclusion i, inferInstance, complementInclusion_isOpenImmersion i,
    complementInclusion_range i⟩

/-- `ClosedOpen` is stable under isomorphisms of all three varieties. -/
theorem ClosedOpen.of_iso {X X' Y Y' Z Z' : Object k}
    (h : ClosedOpen X Y Z) (eX : Iso X X') (eY : Iso Y Y') (eZ : Iso Z Z') :
    ClosedOpen X' Y' Z' := by
  obtain ⟨i, j, hi, hj, hcomp⟩ := h
  refine ⟨eX.toMorphism.comp (i.comp eY.invMorphism),
    eX.toMorphism.comp (j.comp eZ.invMorphism), ?_, ?_, ?_⟩
  · change IsClosedImmersion (eY.iso.inv ≫ i.hom ≫ eX.iso.hom)
    infer_instance
  · change IsOpenImmersion (eZ.iso.inv ≫ j.hom ≫ eX.iso.hom)
    infer_instance
  · have hY : Function.Surjective eY.iso.inv := (Scheme.homeoOfIso eY.iso.symm).surjective
    have hZ : Function.Surjective eZ.iso.inv := (Scheme.homeoOfIso eZ.iso.symm).surjective
    have hX : Function.Bijective eX.iso.hom := (Scheme.homeoOfIso eX.iso).bijective
    have hrange_i : Set.range (eX.toMorphism.comp (i.comp eY.invMorphism)).hom =
        eX.iso.hom '' Set.range i.hom := by
      change Set.range (eX.iso.hom ∘ (i.hom ∘ eY.iso.inv)) = _
      rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hY, Set.image_univ]
    have hrange_j : Set.range (eX.toMorphism.comp (j.comp eZ.invMorphism)).hom =
        eX.iso.hom '' Set.range j.hom := by
      change Set.range (eX.iso.hom ∘ (j.hom ∘ eZ.iso.inv)) = _
      rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hZ, Set.image_univ]
    rw [hrange_j, hrange_i, hcomp, Set.image_compl_eq hX]

/-- In a closed-open decomposition `ClosedOpen X Y Z`, `X` has no `k`-points if and only if
neither `Y` nor `Z` has `k`-points. -/
theorem ClosedOpen.isEmpty_point_iff {X Y Z : Object k} (h : ClosedOpen X Y Z) :
    IsEmpty (Point X) ↔ IsEmpty (Point Y) ∧ IsEmpty (Point Z) := by
  obtain ⟨i, j, hi, hj, hcomp⟩ := h
  let e := pointClosedOpenEquiv i j hcomp
  constructor
  · intro hX
    exact ⟨⟨fun p => hX.false (e (Sum.inl p))⟩, ⟨fun q => hX.false (e (Sum.inr q))⟩⟩
  · rintro ⟨hY, hZ⟩
    refine ⟨fun p => ?_⟩
    rcases e.symm p with q | r
    · exact hY.false q
    · exact hZ.false r

/-! ### Positive presentation, Grothendieck semiring `KPlus k`, and Grothendieck ring `K k` -/

/-- The positive scissor presentation of algebraic varieties over `k`: isomorphisms, empty
variety, unit `Spec k`, reduced products, and closed-open scissors `[X] = [Y] + [Z]`. -/
def presentation (k : Type) [Field k] : PositiveGrothendieck.Presentation (Object k) where
  iso X Y := Nonempty (Iso X Y)
  empty := emptyObject k
  unit := pointObject k
  product := product
  scissor Y Z X E := ClosedOpen X Y Z ∧ E = emptyObject k

/-- The positive Grothendieck semiring `K_+ Var_k` of algebraic varieties over `k`. -/
abbrev KPlus (k : Type) [Field k] := PositiveGrothendieck.KPlus (presentation k)

/-- The Grothendieck ring `K Var_k` of algebraic varieties over `k`, obtained by groupifying
the positive presentation `Variety.presentation k`. -/
abbrev K (k : Type) [Field k] := PositiveGrothendieck.KRing (presentation k)

/-- The class `[X]_+` of a variety `X` over `k` in the positive Grothendieck semiring `KPlus k`. -/
def clsPlus (X : Object k) : KPlus k :=
  PositiveGrothendieck.of (presentation k) X

/-- The class `[X]` of a variety `X` over `k` in the Grothendieck ring `K k`. -/
def cls (X : Object k) : K k :=
  PositiveGrothendieck.ringOf (presentation k) X

/-- The canonical group-completion semiring homomorphism `KPlus k →+* K k`. -/
def completionHom (k : Type) [Field k] : KPlus k →+* K k :=
  PositiveGrothendieck.completionHom (presentation k)

@[simp]
theorem completionHom_clsPlus (X : Object k) : completionHom k (clsPlus X) = cls X := rfl

/-! ### Defining class relations in `KPlus k` and `K k` -/

theorem clsPlus_iso {X Y : Object k} (e : Iso X Y) : clsPlus X = clsPlus Y :=
  PositiveGrothendieck.of_iso (presentation k) ⟨e⟩

@[simp]
theorem clsPlus_emptyObject (k : Type) [Field k] : clsPlus (emptyObject k) = 0 :=
  PositiveGrothendieck.of_empty (presentation k)

theorem clsPlus_empty (X : Object k) (h : IsEmpty X.scheme) : clsPlus X = 0 :=
  (clsPlus_iso (isoEmptyOfIsEmpty X h)).trans (clsPlus_emptyObject k)

@[simp]
theorem clsPlus_pointObject (k : Type) [Field k] : clsPlus (pointObject k) = 1 :=
  PositiveGrothendieck.of_unit (presentation k)

theorem clsPlus_unit (X : Object k) [IsIso X.toBase] : clsPlus X = 1 :=
  (clsPlus_iso (isoPointOfIsIso X)).trans (clsPlus_pointObject k)

theorem clsPlus_product (X Y : Object k) : clsPlus (product X Y) = clsPlus X * clsPlus Y :=
  PositiveGrothendieck.of_product (presentation k) X Y

theorem clsPlus_productPresentation {P X Y : Object k} (p : ProductPresentation P X Y) :
    clsPlus P = clsPlus X * clsPlus Y :=
  (clsPlus_iso p.toProductIso).trans (clsPlus_product X Y)

theorem clsPlus_scissor {X Y Z : Object k} (h : ClosedOpen X Y Z) :
    clsPlus X = clsPlus Y + clsPlus Z := by
  have hs := PositiveGrothendieck.of_scissor (presentation k)
    (show (presentation k).scissor Y Z X (emptyObject k) from ⟨h, rfl⟩)
  change clsPlus Y + clsPlus Z = clsPlus X + clsPlus (emptyObject k) at hs
  rw [clsPlus_emptyObject, add_zero] at hs
  exact hs.symm

theorem clsPlus_closeds (X : Object k) (Z : Closeds X.scheme) :
    clsPlus X = clsPlus (closedObject X Z) + clsPlus (closedComplementObject X Z) :=
  clsPlus_scissor (closedOpen_of_closeds X Z)

theorem clsPlus_immersed_eq {X Y Z : Object k} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    clsPlus Y = clsPlus Z :=
  clsPlus_iso (immersionIso f g h)

theorem cls_iso {X Y : Object k} (e : Iso X Y) : cls X = cls Y :=
  congrArg (completionHom k) (clsPlus_iso e)

@[simp]
theorem cls_emptyObject (k : Type) [Field k] : cls (emptyObject k) = 0 := by
  rw [← completionHom_clsPlus, clsPlus_emptyObject, map_zero]

theorem cls_empty (X : Object k) (h : IsEmpty X.scheme) : cls X = 0 :=
  (cls_iso (isoEmptyOfIsEmpty X h)).trans (cls_emptyObject k)

@[simp]
theorem cls_pointObject (k : Type) [Field k] : cls (pointObject k) = 1 := by
  rw [← completionHom_clsPlus, clsPlus_pointObject, map_one]

theorem cls_unit (X : Object k) [IsIso X.toBase] : cls X = 1 :=
  (cls_iso (isoPointOfIsIso X)).trans (cls_pointObject k)

theorem cls_product (X Y : Object k) : cls (product X Y) = cls X * cls Y := by
  rw [← completionHom_clsPlus, clsPlus_product, map_mul]
  rfl

theorem cls_productPresentation {P X Y : Object k} (p : ProductPresentation P X Y) :
    cls P = cls X * cls Y :=
  (cls_iso p.toProductIso).trans (cls_product X Y)

theorem cls_scissor {X Y Z : Object k} (h : ClosedOpen X Y Z) :
    cls X = cls Y + cls Z := by
  rw [← completionHom_clsPlus, clsPlus_scissor h, map_add]
  rfl

theorem cls_closeds (X : Object k) (Z : Closeds X.scheme) :
    cls X = cls (closedObject X Z) + cls (closedComplementObject X Z) :=
  cls_scissor (closedOpen_of_closeds X Z)

theorem cls_immersed_eq {X Y Z : Object k} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    cls Y = cls Z :=
  cls_iso (immersionIso f g h)

/-! ### Universal property of `KPlus k` and `K k` -/

/-- A scissor-multiplicative invariant of algebraic varieties over `k` valued in a commutative
semiring `R`. -/
structure Invariant (k : Type) [Field k] (R : Type*) [CommSemiring R] where
  /-- The value assigned to each variety over `k`. -/
  toFun : Object k → R
  /-- Invariance under isomorphisms of varieties over `k`. -/
  iso : ∀ {X Y : Object k}, Iso X Y → toFun X = toFun Y
  /-- The empty variety maps to `0`. -/
  empty : toFun (emptyObject k) = 0
  /-- The point variety `Spec k` maps to `1`. -/
  unit : toFun (pointObject k) = 1
  /-- Reduced products map to products in `R`. -/
  product : ∀ X Y : Object k, toFun (product X Y) = toFun X * toFun Y
  /-- Closed-open scissors map to addition in `R`. -/
  scissor : ∀ {X Y Z : Object k}, ClosedOpen X Y Z → toFun X = toFun Y + toFun Z

namespace Invariant

@[ext]
theorem ext {R : Type*} [CommSemiring R] {I J : Invariant k R}
    (h : ∀ X, I.toFun X = J.toFun X) : I = J := by
  cases I
  cases J
  congr
  exact funext h

/-- Convert a `Variety.Invariant` into a `PositiveGrothendieck.Invariant` for `presentation k`. -/
def toPositive {R : Type*} [CommSemiring R] (I : Invariant k R) :
    PositiveGrothendieck.Invariant (presentation k) (R := R) where
  toFun := I.toFun
  iso h := h.elim I.iso
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor h := by
    rcases h with ⟨hco, rfl⟩
    rw [I.empty, add_zero]
    exact (I.scissor hco).symm

/-- Convert a `PositiveGrothendieck.Invariant` for `presentation k` into a `Variety.Invariant`. -/
def ofPositive {R : Type*} [CommSemiring R]
    (I : PositiveGrothendieck.Invariant (presentation k) (R := R)) : Invariant k R where
  toFun := I.toFun
  iso e := I.iso ⟨e⟩
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor hco := by
    have hs := I.scissor (show (presentation k).scissor _ _ _ (emptyObject k) from ⟨hco, rfl⟩)
    have hemp : I.toFun (emptyObject k) = 0 := I.empty
    rw [hemp, add_zero] at hs
    exact hs.symm

end Invariant

/-- Lift a scissor invariant valued in a commutative semiring `R` to a semiring homomorphism
`KPlus k →+* R`. -/
def liftPlus {R : Type*} [CommSemiring R] (I : Invariant k R) : KPlus k →+* R :=
  PositiveGrothendieck.lift (presentation k) I.toPositive

@[simp]
theorem liftPlus_clsPlus {R : Type*} [CommSemiring R] (I : Invariant k R) (X : Object k) :
    liftPlus I (clsPlus X) = I.toFun X :=
  PositiveGrothendieck.lift_of (presentation k) I.toPositive X

/-- Two semiring homomorphisms out of `KPlus k` agree as soon as they agree on all variety
classes `clsPlus X`. -/
theorem homPlus_ext {R : Type*} [CommSemiring R] {F G : KPlus k →+* R}
    (h : ∀ X : Object k, F (clsPlus X) = G (clsPlus X)) : F = G :=
  PositiveGrothendieck.hom_ext (presentation k) h

/-- Universal property of the positive Grothendieck semiring `KPlus k`. -/
def universalEquivPlus {R : Type*} [CommSemiring R] : Invariant k R ≃ (KPlus k →+* R) where
  toFun := liftPlus
  invFun F :=
    { toFun := fun X => F (clsPlus X)
      iso := fun e => congrArg F (clsPlus_iso e)
      empty := by rw [clsPlus_emptyObject, map_zero]
      unit := by rw [clsPlus_pointObject, map_one]
      product := fun X Y => by rw [clsPlus_product, map_mul]
      scissor := fun h => by rw [clsPlus_scissor h, map_add] }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact liftPlus_clsPlus I X
  right_inv F := by
    apply homPlus_ext
    intro X
    exact liftPlus_clsPlus _ X

/-- Lift a scissor invariant valued in a commutative ring `R` to a ring homomorphism
`K k →+* R`. -/
def lift {R : Type*} [CommRing R] (I : Invariant k R) : K k →+* R :=
  PositiveGrothendieck.ringUniversalEquiv (presentation k) I.toPositive

@[simp]
theorem lift_cls {R : Type*} [CommRing R] (I : Invariant k R) (X : Object k) :
    lift I (cls X) = I.toFun X :=
  PositiveGrothendieck.ringUniversalEquiv_of (presentation k) I.toPositive X

/-- Two ring homomorphisms out of `K k` agree as soon as they agree on all variety classes
`cls X`. -/
theorem hom_ext {R : Type*} [CommRing R] {F G : K k →+* R}
    (h : ∀ X : Object k, F (cls X) = G (cls X)) : F = G := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro x
  have hplus : F.comp (completionHom k) = G.comp (completionHom k) :=
    homPlus_ext h
  exact DFunLike.congr_fun hplus x

/-- Universal property of the Grothendieck ring `K k`: ring homomorphisms `K k →+* R` correspond
bijectively to scissor-multiplicative invariants of varieties over `k` valued in `R`. -/
def universalEquiv {R : Type*} [CommRing R] : Invariant k R ≃ (K k →+* R) where
  toFun := lift
  invFun F :=
    { toFun := fun X => F (cls X)
      iso := fun e => congrArg F (cls_iso e)
      empty := by rw [cls_emptyObject, map_zero]
      unit := by rw [cls_pointObject, map_one]
      product := fun X Y => by rw [cls_product, map_mul]
      scissor := fun h => by rw [cls_scissor h, map_add] }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact lift_cls I X
  right_inv F := by
    apply hom_ext
    intro X
    exact lift_cls _ X

/-! ### Locally closed subset classes and finite locally closed partitions -/

/-- The class in `K k` of a locally closed subset `S ⊆ X.scheme` (and `0` if `S` is not locally
closed). -/
def subsetClass (X : Object k) (S : Set X.scheme) : K k :=
  if h : IsLocallyClosed S then cls (locallyClosedObject X S h) else 0

theorem subsetClass_of_locallyClosed (X : Object k) (S : Set X.scheme) (hS : IsLocallyClosed S) :
    subsetClass X S = cls (locallyClosedObject X S hS) := by
  simp only [subsetClass, hS, ↓reduceDIte]

theorem subsetClass_empty (X : Object k) : subsetClass X ∅ = 0 := by
  rw [subsetClass_of_locallyClosed X ∅ isClosed_empty.isLocallyClosed]
  apply cls_empty
  exact ⟨fun x =>
    (locallyClosedInclusion_range X ∅ isClosed_empty.isLocallyClosed).subset ⟨x, rfl⟩⟩

theorem subsetClass_univ (X : Object k) : subsetClass X Set.univ = cls X := by
  rw [subsetClass_of_locallyClosed X Set.univ isClosed_univ.isLocallyClosed]
  have := locallyClosedInclusion_isImmersion X Set.univ isClosed_univ.isLocallyClosed
  have : IsImmersion (Morphism.id X).hom := inferInstanceAs (IsImmersion (𝟙 X.scheme))
  exact cls_immersed_eq (locallyClosedInclusion X Set.univ isClosed_univ.isLocallyClosed)
    (Morphism.id X) (by rw [locallyClosedInclusion_range]; exact Set.range_id.symm)

theorem subsetClass_split (X : Object k) (S Z : Set X.scheme)
    (hS : IsLocallyClosed S) (hZ : IsClosed Z) :
    subsetClass X S = subsetClass X (S ∩ Z) + subsetClass X (S \ Z) := by
  have hC : IsLocallyClosed (S ∩ Z) := hS.inter hZ.isLocallyClosed
  have hU : IsLocallyClosed (S \ Z) := hS.inter hZ.isOpen_compl.isLocallyClosed
  let i := locallyClosedMorphism X hC hS Set.inter_subset_left
  let j := locallyClosedMorphism X hU hS Set.sdiff_subset
  let b := (locallyClosedInclusion X S hS).hom
  have := locallyClosedMorphism_isImmersion X hC hS Set.inter_subset_left
  have := locallyClosedMorphism_isImmersion X hU hS Set.sdiff_subset
  have hrC : Set.range i.hom = b ⁻¹' Z := by
    rw [locallyClosedMorphism_range]
    ext x
    have hx : b x ∈ S := (locallyClosedInclusion_range X S hS).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hrU : Set.range j.hom = b ⁻¹' Zᶜ := by
    rw [locallyClosedMorphism_range]
    ext x
    have hx : b x ∈ S := (locallyClosedInclusion_range X S hS).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hc : IsClosedImmersion i.hom :=
    immersion_closed_of_range i (by rw [hrC]; exact hZ.preimage b.continuous)
  have hu : IsOpenImmersion j.hom :=
    immersion_open_of_range j (by rw [hrU]; exact hZ.isOpen_compl.preimage b.continuous)
  rw [subsetClass_of_locallyClosed X S hS,
    subsetClass_of_locallyClosed X (S ∩ Z) hC,
    subsetClass_of_locallyClosed X (S \ Z) hU]
  exact cls_scissor ⟨i, j, hc, hu, by rw [hrC, hrU]; rfl⟩

/-- The `LocallyClosedScissorFunction` associated to `Variety.subsetClass X`. -/
def scissorFunction (X : Object k) : LocallyClosedScissorFunction X.scheme (K k) where
  admissible _ := True
  empty_admissible := trivial
  inter_admissible _ _ := trivial
  sdiff_admissible _ _ := trivial
  closure_admissible _ := trivial
  value := subsetClass X
  empty := subsetClass_empty X
  split S Z hS _ hZ _ := subsetClass_split X S Z hS hZ

/-- Additivity of `subsetClass X` over any finite disjoint partition of a locally closed subset
`S ⊆ X.scheme` into locally closed pieces. -/
theorem subsetClass_finite_partition (X : Object k) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (S : Set X.scheme) (D : ι → Set X.scheme)
    (hS : IsLocallyClosed S) (hD : ∀ i ∈ s, IsLocallyClosed (D i))
    (hsub : ∀ i ∈ s, D i ⊆ S)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j))
    (hcov : ∀ x ∈ S, ∃ i ∈ s, x ∈ D i) :
    subsetClass X S = ∑ i ∈ s, subsetClass X (D i) :=
  finite_locallyClosed_scissor_partition (scissorFunction X) s S D
    hS trivial hD (fun _ _ => trivial) hsub hdisj hcov

/-- The class of a variety `X` equals the sum of the classes of any finite disjoint partition of
`X` into locally closed subsets. -/
theorem cls_finite_locallyClosed_partition (X : Object k) {ι : Type*} [Fintype ι]
    (D : ι → Set X.scheme) (hD : ∀ i, IsLocallyClosed (D i))
    (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcov : ∀ x : X.scheme, ∃ i, x ∈ D i) :
    cls X = ∑ i, subsetClass X (D i) := by
  rw [← subsetClass_univ X]
  exact subsetClass_finite_partition X Finset.univ Set.univ D
    isClosed_univ.isLocallyClosed (fun i _ => hD i) (fun _ _ => Set.subset_univ _)
    (fun i _ j _ hne => hdisj hne)
    (fun x _ => let ⟨i, hi⟩ := hcov x; ⟨i, Finset.mem_univ i, hi⟩)

/-- The class of any immersed subvariety `f : Y ⟶ X` equals `subsetClass X (Set.range f.hom)`. -/
theorem cls_eq_subsetClass {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom] :
    cls Y = subsetClass X (Set.range f.hom) := by
  have hS : IsLocallyClosed (Set.range f.hom) := f.hom.isLocallyClosed_range
  rw [subsetClass_of_locallyClosed X (Set.range f.hom) hS]
  have := locallyClosedInclusion_isImmersion X (Set.range f.hom) hS
  exact cls_immersed_eq f (locallyClosedInclusion X (Set.range f.hom) hS)
    (locallyClosedInclusion_range X (Set.range f.hom) hS).symm

/-- The class of a variety `X` equals the sum of the classes of any finite family of immersed
subvarieties partitioning `X`. -/
theorem cls_finite_immersed_partition (X : Object k) {ι : Type*} [Fintype ι]
    (Y : ι → Object k) (f : ∀ i, Morphism (Y i) X) [∀ i, IsImmersion (f i).hom]
    (hpart : ∀ x : X.scheme, ∃! i, x ∈ Set.range (f i).hom) :
    cls X = ∑ i, cls (Y i) := by
  have hp := cls_finite_locallyClosed_partition X (fun i => Set.range (f i).hom)
    (fun i => (f i).hom.isLocallyClosed_range)
    (by
      intro i j hne
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨l, _, huniq⟩ := hpart x
      exact hne ((huniq i hxi).trans (huniq j hxj).symm))
    (fun x => let ⟨i, hi, _⟩ := hpart x; ⟨i, hi⟩)
  rw [hp]
  apply Finset.sum_congr rfl
  intro i _
  exact (cls_eq_subsetClass (f i)).symm

/-! ### Common immersion refinements and `ImmersedPresentation` -/

/-- The reduced fibre product `Y ×_X Z` of a morphism `f : Y ⟶ X` and an immersion `g : Z ⟶ X`,
viewed as a reduced immersed subvariety of `Y`. -/
def commonImmersionObject {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] : Object k :=
  letI := reducedPullback_isReduced f.hom g.hom
  letI := Scissors.reducedPullbackFst_immersion f g
  immersedObject Y (reducedPullbackFst f.hom g.hom)

/-- The first projection `Y ×_X Z ⟶ Y` (an immersion whenever `g` is an immersion). -/
def commonImmersionLeft {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] :
    Morphism (commonImmersionObject f g) Y :=
  letI := reducedPullback_isReduced f.hom g.hom
  letI := Scissors.reducedPullbackFst_immersion f g
  immersedInclusion Y (reducedPullbackFst f.hom g.hom)

/-- The second projection `Y ×_X Z ⟶ Z`. -/
def commonImmersionRight {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] :
    Morphism (commonImmersionObject f g) Z where
  hom := reducedPullbackSnd f.hom g.hom
  overBase := by
    change reducedPullbackSnd f.hom g.hom ≫ Z.toBase =
      reducedPullbackFst f.hom g.hom ≫ Y.toBase
    rw [← g.overBase, ← f.overBase, ← Category.assoc, ← Category.assoc,
      reducedPullback_condition]

theorem commonImmersionLeft_isImmersion {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] :
    IsImmersion (commonImmersionLeft f g).hom :=
  Scissors.reducedPullbackFst_immersion f g

theorem commonImmersionRight_isImmersion {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion f.hom] [IsImmersion g.hom] :
    IsImmersion (commonImmersionRight f g).hom :=
  Scissors.reducedPullbackSnd_immersion f g

theorem commonImmersionLeft_range {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] :
    Set.range (commonImmersionLeft f g).hom = f.hom ⁻¹' Set.range g.hom :=
  reducedPullbackFst_range f.hom g.hom

theorem commonImmersionRight_range {X Y Z : Object k}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] :
    Set.range (commonImmersionRight f g).hom = g.hom ⁻¹' Set.range f.hom :=
  reducedPullbackSnd_range f.hom g.hom

/-- The common refinement of two affine varieties over `X` is affine (using separatedness of `X`). -/
theorem commonImmersionObject_isAffine {X Y Z : Object k}
    [IsAffine Y.scheme] [IsAffine Z.scheme]
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom] :
    IsAffine (commonImmersionObject f g).scheme :=
  Scissors.reducedPullback_isAffine_over_variety f g

/-- A finite disjoint partition of a subset `D ⊆ X.scheme` into reduced immersed subvarieties. -/
structure ImmersedPresentation (X : Object k) (D : Set X.scheme) where
  /-- Index type of the pieces. -/
  index : Type
  /-- Finiteness of the index type. -/
  finite : Fintype index
  /-- The pieces of the partition. -/
  piece : index → Object k
  /-- The inclusion morphism of each piece into `X`. -/
  inclusion : ∀ i, Morphism (piece i) X
  /-- Each inclusion is an immersion. -/
  immersion : ∀ i, IsImmersion (inclusion i).hom
  /-- Each piece lands inside `D`. -/
  contained : ∀ i, Set.range (inclusion i).hom ⊆ D
  /-- Every point of `D` lies in the range of a unique piece. -/
  partition : ∀ x, x ∈ D ↔ ∃! i, x ∈ Set.range (inclusion i).hom

namespace ImmersedPresentation

/-- The sum of the Grothendieck ring classes of the pieces of an `ImmersedPresentation`. -/
def value {X : Object k} {D : Set X.scheme} (c : ImmersedPresentation X D) : K k :=
  letI := c.finite
  ∑ i, cls (c.piece i)

/-- The value of an immersed presentation of the whole variety `X` equals `cls X`. -/
theorem value_eq_cls {X : Object k} (c : ImmersedPresentation X Set.univ) :
    c.value = cls X := by
  let _ := c.finite
  have := c.immersion
  exact (cls_finite_immersed_partition X c.piece c.inclusion
    (fun x => (c.partition x).mp (Set.mem_univ x))).symm

/-- The value of an immersed presentation of a locally closed subset `D ⊆ X` equals
`subsetClass X D`. -/
theorem value_eq_subsetClass {X : Object k} {D : Set X.scheme} (hD : IsLocallyClosed D)
    (c : ImmersedPresentation X D) : c.value = subsetClass X D := by
  let _ := c.finite
  have := c.immersion
  have hsum : subsetClass X D = ∑ i : c.index, subsetClass X (Set.range (c.inclusion i).hom) :=
    subsetClass_finite_partition X Finset.univ D (fun i => Set.range (c.inclusion i).hom)
      hD (fun i _ => (c.inclusion i).hom.isLocallyClosed_range)
      (fun i _ => c.contained i)
      (by
        intro i _ j _ hne
        apply Set.disjoint_left.mpr
        intro x hxi hxj
        obtain ⟨l, _, huniq⟩ := (c.partition x).mp (c.contained i hxi)
        exact hne ((huniq i hxi).trans (huniq j hxj).symm))
      (fun x hx => let ⟨i, hi, _⟩ := (c.partition x).mp hx; ⟨i, Finset.mem_univ i, hi⟩)
  rw [hsum]
  change ∑ i, cls (c.piece i) = _
  apply Finset.sum_congr rfl
  intro i _
  exact cls_eq_subsetClass (c.inclusion i)

/-- Any two immersed presentations of the same subset `D ⊆ X.scheme` (not necessarily locally
closed) have the same class in `K k`. -/
theorem value_independent {X : Object k} {D : Set X.scheme}
    (c d : ImmersedPresentation X D) : c.value = d.value := by
  let _ := c.finite
  let _ := d.finite
  have := c.immersion
  have := d.immersion
  let P := fun i j => commonImmersionObject (c.inclusion i) (d.inclusion j)
  have hc (i : c.index) : cls (c.piece i) = ∑ j, cls (P i j) := by
    have : ∀ j, IsImmersion (commonImmersionLeft (c.inclusion i) (d.inclusion j)).hom :=
      fun j => commonImmersionLeft_isImmersion _ _
    apply cls_finite_immersed_partition (c.piece i) (P i)
      (fun j => commonImmersionLeft (c.inclusion i) (d.inclusion j))
    intro x
    have hxD : (c.inclusion i).hom x ∈ D := c.contained i (Set.mem_range_self x)
    obtain ⟨j, hj, huniq⟩ := (d.partition ((c.inclusion i).hom x)).mp hxD
    have he (l : d.index) :
        x ∈ Set.range (commonImmersionLeft (c.inclusion i) (d.inclusion l)).hom ↔
          (c.inclusion i).hom x ∈ Set.range (d.inclusion l).hom := by
      rw [commonImmersionLeft_range]
      rfl
    exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩
  have hd (j : d.index) : cls (d.piece j) = ∑ i, cls (P i j) := by
    have : ∀ i, IsImmersion (commonImmersionRight (c.inclusion i) (d.inclusion j)).hom :=
      fun i => commonImmersionRight_isImmersion _ _
    apply cls_finite_immersed_partition (d.piece j) (fun i => P i j)
      (fun i => commonImmersionRight (c.inclusion i) (d.inclusion j))
    intro y
    have hyD : (d.inclusion j).hom y ∈ D := d.contained j (Set.mem_range_self y)
    obtain ⟨i, hi, huniq⟩ := (c.partition ((d.inclusion j).hom y)).mp hyD
    have he (l : c.index) :
        y ∈ Set.range (commonImmersionRight (c.inclusion l) (d.inclusion j)).hom ↔
          (d.inclusion j).hom y ∈ Set.range (c.inclusion l).hom := by
      rw [commonImmersionRight_range]
      rfl
    exact ⟨i, (he i).mpr hi, fun l hl => huniq l ((he l).mp hl)⟩
  change (∑ i, cls (c.piece i)) = ∑ j, cls (d.piece j)
  simp_rw [hc, hd]
  exact Finset.sum_comm

/-- Refine an immersed presentation of `X` by immersed presentations of each piece. -/
def refine {X : Object k} (c : ImmersedPresentation X Set.univ)
    (d : ∀ i, ImmersedPresentation (c.piece i) Set.univ) :
    ImmersedPresentation X Set.univ := by
  letI := c.finite
  letI (i : c.index) := (d i).finite
  have := c.immersion
  have := fun i => (d i).immersion
  exact
    { index := Σ i, (d i).index
      finite := inferInstance
      piece := fun a => (d a.1).piece a.2
      inclusion := fun a => (c.inclusion a.1).comp ((d a.1).inclusion a.2)
      immersion := fun a => by
        change IsImmersion (((d a.1).inclusion a.2).hom ≫ (c.inclusion a.1).hom)
        infer_instance
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simp only [Set.mem_univ, true_iff]
        obtain ⟨i, ⟨y, hy⟩, hi⟩ := (c.partition x).mp (Set.mem_univ _)
        obtain ⟨j, ⟨z, hz⟩, hj⟩ := ((d i).partition y).mp (Set.mem_univ _)
        refine ⟨⟨i, j⟩, ⟨z, ?_⟩, ?_⟩
        · change (c.inclusion i).hom (((d i).inclusion j).hom z) = x
          rw [hz, hy]
        · rintro ⟨l, m⟩ ⟨w, hw⟩
          have hli : l = i := hi l ⟨((d l).inclusion m).hom w, hw⟩
          cases hli
          have hmy : ((d i).inclusion m).hom w = y :=
            (c.inclusion i).hom.isEmbedding.injective (hw.trans hy.symm)
          have hmj : m = j := hj m ⟨w, hmy⟩
          exact congrArg (fun j => (⟨i, j⟩ : Σ i, (d i).index)) hmj }

/-- Pull back an immersed presentation of `Y` along any morphism `f : X ⟶ Y`. -/
def pullback {X Y : Object k} (d : ImmersedPresentation Y Set.univ) (f : Morphism X Y) :
    ImmersedPresentation X Set.univ := by
  have := d.immersion
  exact
    { index := d.index
      finite := d.finite
      piece := fun j => commonImmersionObject f (d.inclusion j)
      inclusion := fun j => commonImmersionLeft f (d.inclusion j)
      immersion := fun j => commonImmersionLeft_isImmersion f (d.inclusion j)
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simp only [Set.mem_univ, true_iff]
        have he (j : d.index) :
            x ∈ Set.range (commonImmersionLeft f (d.inclusion j)).hom ↔
              f.hom x ∈ Set.range (d.inclusion j).hom := by
          rw [commonImmersionLeft_range]
          rfl
        obtain ⟨j, hj, huniq⟩ := (d.partition (f.hom x)).mp (Set.mem_univ _)
        exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩ }

/-- Every `k`-point of `X` factors uniquely through a unique piece of an immersed presentation of
`X`. -/
theorem point_factor {X : Object k} (c : ImmersedPresentation X Set.univ) (p : Point X) :
    ∃! i, ∃ q : Point (c.piece i), pointMap (c.inclusion i) q = p := by
  obtain ⟨i, hi, huniq⟩ := (c.partition (p.val (default : PrimeSpectrum k))).mp (Set.mem_univ _)
  have := c.immersion
  obtain ⟨q, hq⟩ := (mem_range_pointMap_of_immersion_iff (c.inclusion i) p).mpr hi
  refine ⟨i, ⟨q, hq⟩, ?_⟩
  rintro j ⟨r, hr⟩
  apply huniq j
  exact (mem_range_pointMap_of_immersion_iff (c.inclusion j) p).mp ⟨r, hr⟩

/-- An immersed presentation of `X` partitions the `k`-points `X(k)` into a disjoint union. -/
def pointEquiv {X : Object k} (c : ImmersedPresentation X Set.univ) :
    (Σ i : c.index, Point (c.piece i)) ≃ Point X :=
  Equiv.ofBijective (fun q => pointMap (c.inclusion q.1) q.2) (by
    constructor
    · rintro ⟨i, p⟩ ⟨j, q⟩ hpq
      obtain ⟨l, _, huniq⟩ := c.point_factor (pointMap (c.inclusion i) p)
      have hi : i = l := huniq i ⟨p, rfl⟩
      have hj : j = l := huniq j ⟨q, hpq.symm⟩
      cases hi.trans hj.symm
      have := c.immersion i
      have heq : p = q := pointMap_injective_of_immersion (c.inclusion i) hpq
      cases heq
      rfl
    · intro p
      obtain ⟨i, ⟨q, hq⟩, _⟩ := c.point_factor p
      exact ⟨⟨i, q⟩, hq⟩)

/-- Every `K`-valued point of `X` factors uniquely through a unique piece of an immersed
presentation of `X`. -/
theorem fieldPoint_factor {X : Object k} (c : ImmersedPresentation X Set.univ)
    {K : Type} [Field K] [Algebra k K] (p : FieldPoint X K) :
    ∃! i, ∃ q : FieldPoint (c.piece i) K, fieldPointMap (c.inclusion i) q = p := by
  obtain ⟨i, hi, huniq⟩ := (c.partition (p.val (default : PrimeSpectrum K))).mp (Set.mem_univ _)
  have := c.immersion
  obtain ⟨q, hq⟩ := (mem_range_fieldPointMap_of_immersion_iff (c.inclusion i) K p).mpr hi
  refine ⟨i, ⟨q, hq⟩, ?_⟩
  rintro j ⟨r, hr⟩
  apply huniq j
  exact (mem_range_fieldPointMap_of_immersion_iff (c.inclusion j) K p).mp ⟨r, hr⟩

/-- An immersed presentation of `X` partitions the `K`-valued points `X(K)` into a disjoint
union. -/
def fieldPointEquiv {X : Object k} (c : ImmersedPresentation X Set.univ)
    (K : Type) [Field K] [Algebra k K] :
    (Σ i : c.index, FieldPoint (c.piece i) K) ≃ FieldPoint X K :=
  Equiv.ofBijective (fun q => fieldPointMap (c.inclusion q.1) q.2) (by
    constructor
    · rintro ⟨i, p⟩ ⟨j, q⟩ hpq
      obtain ⟨l, _, huniq⟩ := c.fieldPoint_factor (fieldPointMap (c.inclusion i) p)
      have hi : i = l := huniq i ⟨p, rfl⟩
      have hj : j = l := huniq j ⟨q, hpq.symm⟩
      cases hi.trans hj.symm
      have := c.immersion i
      have heq : p = q := fieldPointMap_injective_of_immersion (c.inclusion i) K hpq
      cases heq
      rfl
    · intro p
      obtain ⟨i, ⟨q, hq⟩, _⟩ := c.fieldPoint_factor p
      exact ⟨⟨i, q⟩, hq⟩)

end ImmersedPresentation

end GrothendieckRing

end Variety

/-! ### Paper-level Grothendieck ring abbreviations -/

/-- The Grothendieck ring `K Var_k` of algebraic varieties over a field `k`.

Formalizes the Grothendieck ring of algebraic varieties over a field `k` (in particular
`K Var_ℝ` and `K Var_ℂ` in Section 3.2 of *Motivic integration and Milnor fiber*). -/
abbrev KVar (k : Type) [Field k] := Variety.K k

/-- The Grothendieck ring `K Var_ℝ` of algebraic varieties over `ℝ`.

Formalizes `K Var_ℝ` in Section 3.2 of *Motivic integration and Milnor fiber*. -/
abbrev KVarR := Variety.K ℝ

/-- The Grothendieck ring `K Var_ℂ` of algebraic varieties over `ℂ`. -/
abbrev KVarC := Variety.K ℂ

end MotivicMilnor.Section3
