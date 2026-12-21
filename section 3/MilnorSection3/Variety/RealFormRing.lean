import MilnorSection3.Variety.RealFormOperations
import MilnorSection3.Variety.Scissors
import MilnorSection3.Variety.AffinePresentation

/-!
# Section 3 · The Grothendieck ring `K^c Var_ℂ` of real forms and its invariant affine presentation

Formalization of the Grothendieck semiring `RealForm.KPlus` and Grothendieck ring `RealForm.K`
(`KcVarC`) of complexified varieties over `ℝ` (complex varieties equipped with an algebraic real
structure and affine-orbit neighborhoods), together with its invariant affine presentation
`RealForm.AffineK ≃+* RealForm.K`, corresponding to Section 3.2 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* `RealForm.ClosedOpen X Y Z`: an equivariant closed-open decomposition of a real form `X` into a
  conjugation-invariant closed subvariety `Y` and its complementary open subvariety `Z`;
* `RealForm.presentation`: a `PositiveGrothendieck.Presentation RealForm.Object` encoding
  isomorphisms commuting with `σ`, the empty real form, the point `(Spec ℂ, specConj)`, reduced
  real products, and equivariant closed-open scissors `[X] = [Y] + [Z]`;
* `RealForm.KPlus` and `RealForm.K` (`KcVarC`), with class maps `RealForm.clsPlus` and
  `RealForm.cls`, all defining class identities, and the universal properties
  (`RealForm.Invariant`, `RealForm.liftPlus`, `RealForm.lift`, `RealForm.universalEquivPlus`,
  `RealForm.universalEquiv`, `RealForm.homPlus_ext`, `RealForm.hom_ext`);
* `RealForm.subsetClass`, `RealForm.scissorFunction` (with `admissible := RealForm.IsInvariant X`),
  finite conjugation-invariant locally closed and immersed partitions, common equivariant
  immersion refinements (`RealForm.commonImmersionObject`), and `RealForm.ImmersedPresentation`;
* `RealForm.AffineObject`, `RealForm.AffinePresentation`,
  `RealForm.finite_invariant_affine_presentation` (reusing `orderedOpenPiece` and
  `orderedOpenPiece_invariant` on a finite invariant affine open cover), generation of `KPlus` and
  `K` by affine real forms (`homPlus_ext_affine`, `hom_ext_affine`), and the affine-generator
  presentation `RealForm.affineRingEquiv : RealForm.AffineK ≃+* RealForm.K`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.RealForm.RealFormRing`.
* Real-form Grothendieck ring constructions live in `MotivicMilnor.Section3.RealForm`.
* The paper-level ring abbreviation `KcVarC` lives in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open DiamondIntegral.Section5 SpecialTransformations.Section4

namespace MotivicMilnor.Section3

namespace RealForm

/-! ### Closed-open equivariant scissor decompositions -/

section GrothendieckRing

attribute [local instance] ComplexVariety.reduced

/-- An equivariant closed-open decomposition of a real form `X`: an equivariant closed immersion
`i : Y ⟶ X` and an equivariant open immersion `j : Z ⟶ X` with complementary images. -/
def ClosedOpen (X Y Z : Object) : Prop :=
  ∃ (i : Morphism Y X) (j : Morphism Z X),
    IsClosedImmersion i.hom.hom ∧
    IsOpenImmersion j.hom.hom ∧
    Set.range j.hom.hom = (Set.range i.hom.hom)ᶜ

/-- Every conjugation-invariant closed subset `Z` of a real form `X` yields a `ClosedOpen`
decomposition of `X` into `closedObject X Z hInv` and `closedComplementObject X Z hInv`. -/
theorem closedOpen_of_closeds (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    ClosedOpen X (closedObject X Z hInv) (closedComplementObject X Z hInv) :=
  ⟨closedInclusion X Z hInv, closedComplementInclusion X Z hInv,
    closedInclusion_isClosedImmersion X Z hInv,
    closedComplementInclusion_isOpenImmersion X Z hInv,
    closedComplementInclusion_range_compl X Z hInv⟩

/-- Every equivariant closed immersion `i : Z ⟶ X` yields a `ClosedOpen` decomposition of `X`
into `Z` and `complementObject i`. -/
theorem closedOpen_of_closedImmersion {X Z : Object}
    (i : Morphism Z X) [IsClosedImmersion i.hom.hom] :
    ClosedOpen X Z (complementObject i) :=
  ⟨i, complementInclusion i, inferInstance, complementInclusion_isOpenImmersion i,
    complementInclusion_range i⟩

/-- `RealForm.ClosedOpen` is stable under isomorphisms of all three real forms. -/
theorem ClosedOpen.of_iso {X X' Y Y' Z Z' : Object}
    (h : ClosedOpen X Y Z) (eX : Iso X X') (eY : Iso Y Y') (eZ : Iso Z Z') :
    ClosedOpen X' Y' Z' := by
  obtain ⟨i, j, hi, hj, hcomp⟩ := h
  refine ⟨eX.toMorphism.comp (i.comp eY.invMorphism),
    eX.toMorphism.comp (j.comp eZ.invMorphism), ?_, ?_, ?_⟩
  · change IsClosedImmersion (eY.iso.inv ≫ i.hom.hom ≫ eX.iso.hom)
    infer_instance
  · change IsOpenImmersion (eZ.iso.inv ≫ j.hom.hom ≫ eX.iso.hom)
    infer_instance
  · have hY : Function.Surjective eY.iso.inv := (Scheme.homeoOfIso eY.iso.symm).surjective
    have hZ : Function.Surjective eZ.iso.inv := (Scheme.homeoOfIso eZ.iso.symm).surjective
    have hX : Function.Bijective eX.iso.hom := (Scheme.homeoOfIso eX.iso).bijective
    have hrange_i : Set.range (eX.toMorphism.comp (i.comp eY.invMorphism)).hom.hom =
        eX.iso.hom '' Set.range i.hom.hom := by
      change Set.range (eX.iso.hom ∘ (i.hom.hom ∘ eY.iso.inv)) = _
      rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hY, Set.image_univ]
    have hrange_j : Set.range (eX.toMorphism.comp (j.comp eZ.invMorphism)).hom.hom =
        eX.iso.hom '' Set.range j.hom.hom := by
      change Set.range (eX.iso.hom ∘ (j.hom.hom ∘ eZ.iso.inv)) = _
      rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hZ, Set.image_univ]
    rw [hrange_j, hrange_i, hcomp, Set.image_compl_eq hX]

/-- In a closed-open decomposition `ClosedOpen X Y Z` of real forms, `X` has no real points if and
only if neither `Y` nor `Z` has real points. -/
theorem ClosedOpen.isEmpty_point_iff {X Y Z : Object} (h : ClosedOpen X Y Z) :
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

/-! ### Positive presentation, Grothendieck semiring `RealForm.KPlus`, and ring `RealForm.K` -/

/-- The positive scissor presentation of real forms (complex varieties endowed with an algebraic
real structure and affine-orbit neighborhoods): isomorphisms commuting with `σ`, the empty real
form, the point `(Spec ℂ, specConj)`, reduced real products, and equivariant closed-open scissors
`[X] = [Y] + [Z]`. -/
def presentation : PositiveGrothendieck.Presentation Object where
  iso X Y := Nonempty (Iso X Y)
  empty := emptyObject
  unit := pointObject
  product := product
  scissor Y Z X E := ClosedOpen X Y Z ∧ E = emptyObject

/-- The positive Grothendieck semiring `K_+^c Var_ℂ` of real forms. -/
abbrev KPlus := PositiveGrothendieck.KPlus presentation

/-- The Grothendieck ring `K^c Var_ℂ` of `RealForm.Object` (real forms), obtained by groupifying
the positive presentation `RealForm.presentation`, matching `K^c Var_ℂ` in Section 3.2. -/
abbrev K := PositiveGrothendieck.KRing presentation

/-- The class `[X]_+` of a real form `X` in `RealForm.KPlus`. -/
def clsPlus (X : Object) : KPlus :=
  PositiveGrothendieck.of presentation X

/-- The class `[X]` of a real form `X` in `RealForm.K` (`K^c Var_ℂ`). -/
def cls (X : Object) : K :=
  PositiveGrothendieck.ringOf presentation X

/-- The canonical group-completion semiring homomorphism `KPlus →+* K`. -/
def completionHom : KPlus →+* K :=
  PositiveGrothendieck.completionHom presentation

@[simp]
theorem completionHom_clsPlus (X : Object) : completionHom (clsPlus X) = cls X := rfl

/-! ### Defining class relations in `KPlus` and `K` -/

theorem clsPlus_iso {X Y : Object} (e : Iso X Y) : clsPlus X = clsPlus Y :=
  PositiveGrothendieck.of_iso presentation ⟨e⟩

@[simp]
theorem clsPlus_emptyObject : clsPlus emptyObject = 0 :=
  PositiveGrothendieck.of_empty presentation

theorem clsPlus_empty (X : Object) (h : IsEmpty X.X.scheme) : clsPlus X = 0 :=
  (clsPlus_iso (isoEmptyOfIsEmpty X h)).trans clsPlus_emptyObject

@[simp]
theorem clsPlus_pointObject : clsPlus pointObject = 1 :=
  PositiveGrothendieck.of_unit presentation

theorem clsPlus_unit (X : Object) [IsIso X.X.toC] : clsPlus X = 1 :=
  (clsPlus_iso (isoPointOfIsIso X)).trans clsPlus_pointObject

theorem clsPlus_product (X Y : Object) : clsPlus (product X Y) = clsPlus X * clsPlus Y :=
  PositiveGrothendieck.of_product presentation X Y

theorem clsPlus_productPresentation {P X Y : Object} (p : ProductPresentation P X Y) :
    clsPlus P = clsPlus X * clsPlus Y :=
  (clsPlus_iso p.toProductIso).trans (clsPlus_product X Y)

theorem clsPlus_scissor {X Y Z : Object} (h : ClosedOpen X Y Z) :
    clsPlus X = clsPlus Y + clsPlus Z := by
  have hs := PositiveGrothendieck.of_scissor presentation
    (show presentation.scissor Y Z X emptyObject from ⟨h, rfl⟩)
  change clsPlus Y + clsPlus Z = clsPlus X + clsPlus emptyObject at hs
  rw [clsPlus_emptyObject, add_zero] at hs
  exact hs.symm

theorem clsPlus_closeds (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    clsPlus X = clsPlus (closedObject X Z hInv) + clsPlus (closedComplementObject X Z hInv) :=
  clsPlus_scissor (closedOpen_of_closeds X Z hInv)

theorem clsPlus_immersed_eq {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] (h : Set.range f.hom.hom = Set.range g.hom.hom) :
    clsPlus Y = clsPlus Z :=
  clsPlus_iso (immersionIso f g h)

theorem cls_iso {X Y : Object} (e : Iso X Y) : cls X = cls Y :=
  congrArg completionHom (clsPlus_iso e)

@[simp]
theorem cls_emptyObject : cls emptyObject = 0 := by
  rw [← completionHom_clsPlus, clsPlus_emptyObject, map_zero]

theorem cls_empty (X : Object) (h : IsEmpty X.X.scheme) : cls X = 0 :=
  (cls_iso (isoEmptyOfIsEmpty X h)).trans cls_emptyObject

@[simp]
theorem cls_pointObject : cls pointObject = 1 := by
  rw [← completionHom_clsPlus, clsPlus_pointObject, map_one]

theorem cls_unit (X : Object) [IsIso X.X.toC] : cls X = 1 :=
  (cls_iso (isoPointOfIsIso X)).trans cls_pointObject

theorem cls_product (X Y : Object) : cls (product X Y) = cls X * cls Y := by
  rw [← completionHom_clsPlus, clsPlus_product, map_mul]
  rfl

theorem cls_productPresentation {P X Y : Object} (p : ProductPresentation P X Y) :
    cls P = cls X * cls Y :=
  (cls_iso p.toProductIso).trans (cls_product X Y)

theorem cls_scissor {X Y Z : Object} (h : ClosedOpen X Y Z) :
    cls X = cls Y + cls Z := by
  rw [← completionHom_clsPlus, clsPlus_scissor h, map_add]
  rfl

theorem cls_closeds (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    cls X = cls (closedObject X Z hInv) + cls (closedComplementObject X Z hInv) :=
  cls_scissor (closedOpen_of_closeds X Z hInv)

theorem cls_immersed_eq {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] (h : Set.range f.hom.hom = Set.range g.hom.hom) :
    cls Y = cls Z :=
  cls_iso (immersionIso f g h)

/-! ### Universal property of `RealForm.KPlus` and `RealForm.K` -/

/-- A scissor-multiplicative invariant of real forms valued in a commutative semiring `R`. -/
structure Invariant (R : Type*) [CommSemiring R] where
  /-- The value assigned to each real form. -/
  toFun : Object → R
  /-- Invariance under isomorphisms of real forms (commuting with `σ`). -/
  iso : ∀ {X Y : Object}, Iso X Y → toFun X = toFun Y
  /-- The empty real form maps to `0`. -/
  empty : toFun emptyObject = 0
  /-- The point real form `(Spec ℂ, specConj)` maps to `1`. -/
  unit : toFun pointObject = 1
  /-- Reduced real products map to products in `R`. -/
  product : ∀ X Y : Object, toFun (product X Y) = toFun X * toFun Y
  /-- Equivariant closed-open scissors map to addition in `R`. -/
  scissor : ∀ {X Y Z : Object}, ClosedOpen X Y Z → toFun X = toFun Y + toFun Z

namespace Invariant

@[ext]
theorem ext {R : Type*} [CommSemiring R] {I J : Invariant R}
    (h : ∀ X, I.toFun X = J.toFun X) : I = J := by
  cases I
  cases J
  congr
  exact funext h

/-- Convert a `RealForm.Invariant` into a `PositiveGrothendieck.Invariant` for `presentation`. -/
def toPositive {R : Type*} [CommSemiring R] (I : Invariant R) :
    PositiveGrothendieck.Invariant presentation (R := R) where
  toFun := I.toFun
  iso h := h.elim I.iso
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor h := by
    rcases h with ⟨hco, rfl⟩
    rw [I.empty, add_zero]
    exact (I.scissor hco).symm

/-- Convert a `PositiveGrothendieck.Invariant` for `presentation` into a `RealForm.Invariant`. -/
def ofPositive {R : Type*} [CommSemiring R]
    (I : PositiveGrothendieck.Invariant presentation (R := R)) : Invariant R where
  toFun := I.toFun
  iso e := I.iso ⟨e⟩
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor hco := by
    have hs := I.scissor (show presentation.scissor _ _ _ emptyObject from ⟨hco, rfl⟩)
    have hemp : I.toFun emptyObject = 0 := I.empty
    rw [hemp, add_zero] at hs
    exact hs.symm

end Invariant

/-- Lift a real-form scissor invariant valued in a commutative semiring `R` to a semiring
homomorphism `RealForm.KPlus →+* R`. -/
def liftPlus {R : Type*} [CommSemiring R] (I : Invariant R) : KPlus →+* R :=
  PositiveGrothendieck.lift presentation I.toPositive

@[simp]
theorem liftPlus_clsPlus {R : Type*} [CommSemiring R] (I : Invariant R) (X : Object) :
    liftPlus I (clsPlus X) = I.toFun X :=
  PositiveGrothendieck.lift_of presentation I.toPositive X

/-- Two semiring homomorphisms out of `RealForm.KPlus` agree as soon as they agree on all real
form classes `clsPlus X`. -/
theorem homPlus_ext {R : Type*} [CommSemiring R] {F G : KPlus →+* R}
    (h : ∀ X : Object, F (clsPlus X) = G (clsPlus X)) : F = G :=
  PositiveGrothendieck.hom_ext presentation h

/-- Universal property of the positive Grothendieck semiring `RealForm.KPlus`. -/
def universalEquivPlus {R : Type*} [CommSemiring R] : Invariant R ≃ (KPlus →+* R) where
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

/-- Lift a real-form scissor invariant valued in a commutative ring `R` to a ring homomorphism
`RealForm.K →+* R`. -/
def lift {R : Type*} [CommRing R] (I : Invariant R) : K →+* R :=
  PositiveGrothendieck.ringUniversalEquiv presentation I.toPositive

@[simp]
theorem lift_cls {R : Type*} [CommRing R] (I : Invariant R) (X : Object) :
    lift I (cls X) = I.toFun X :=
  PositiveGrothendieck.ringUniversalEquiv_of presentation I.toPositive X

/-- Two ring homomorphisms out of `RealForm.K` agree as soon as they agree on all real form
classes `cls X`. -/
theorem hom_ext {R : Type*} [CommRing R] {F G : K →+* R}
    (h : ∀ X : Object, F (cls X) = G (cls X)) : F = G := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro x
  have hplus : F.comp completionHom = G.comp completionHom := homPlus_ext h
  exact DFunLike.congr_fun hplus x

/-- Universal property of the Grothendieck ring `RealForm.K` (`K^c Var_ℂ`): ring homomorphisms
`RealForm.K →+* R` correspond bijectively to scissor-multiplicative invariants of real forms
valued in `R`. -/
def universalEquiv {R : Type*} [CommRing R] : Invariant R ≃ (K →+* R) where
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

/-! ### Conjugation-invariant locally closed subset classes and finite partitions -/

/-- The class in `RealForm.K` of a conjugation-invariant locally closed subset `S ⊆ X.X.scheme`
(and `0` otherwise). -/
def subsetClass (X : Object) (S : Set X.X.scheme) : K :=
  if h : IsLocallyClosed S ∧ IsInvariant X S then
    cls (locallyClosedObject X S h.1 h.2)
  else 0

theorem subsetClass_of_locallyClosed (X : Object) (S : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hInv : IsInvariant X S) :
    subsetClass X S = cls (locallyClosedObject X S hS hInv) := by
  simp only [subsetClass, hS, hInv, and_self, ↓reduceDIte]

theorem subsetClass_empty (X : Object) : subsetClass X ∅ = 0 := by
  rw [subsetClass_of_locallyClosed X ∅ isClosed_empty.isLocallyClosed (IsInvariant.empty X)]
  apply cls_empty
  exact ⟨fun x =>
    (locallyClosedInclusion_range X ∅ isClosed_empty.isLocallyClosed
      (IsInvariant.empty X)).subset ⟨x, rfl⟩⟩

theorem subsetClass_univ (X : Object) : subsetClass X Set.univ = cls X := by
  rw [subsetClass_of_locallyClosed X Set.univ isClosed_univ.isLocallyClosed (IsInvariant.univ X)]
  have := locallyClosedInclusion_isImmersion X Set.univ isClosed_univ.isLocallyClosed
    (IsInvariant.univ X)
  have : IsImmersion (Morphism.id X).hom.hom := inferInstanceAs (IsImmersion (𝟙 X.X.scheme))
  exact cls_immersed_eq
    (locallyClosedInclusion X Set.univ isClosed_univ.isLocallyClosed (IsInvariant.univ X))
    (Morphism.id X)
    (by rw [locallyClosedInclusion_range]; exact Set.range_id.symm)

theorem subsetClass_split (X : Object) (S Z : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hSinv : IsInvariant X S)
    (hZ : IsClosed Z) (hZinv : IsInvariant X Z) :
    subsetClass X S = subsetClass X (S ∩ Z) + subsetClass X (S \ Z) := by
  have hC : IsLocallyClosed (S ∩ Z) := hS.inter hZ.isLocallyClosed
  have hCinv : IsInvariant X (S ∩ Z) := hSinv.inter hZinv
  have hU : IsLocallyClosed (S \ Z) := hS.inter hZ.isOpen_compl.isLocallyClosed
  have hUinv : IsInvariant X (S \ Z) := hSinv.sdiff hZinv
  let i := locallyClosedMorphism X hC hCinv hS hSinv Set.inter_subset_left
  let j := locallyClosedMorphism X hU hUinv hS hSinv Set.sdiff_subset
  let b := (locallyClosedInclusion X S hS hSinv).hom.hom
  have := locallyClosedMorphism_isImmersion X hC hCinv hS hSinv Set.inter_subset_left
  have := locallyClosedMorphism_isImmersion X hU hUinv hS hSinv Set.sdiff_subset
  have hrC : Set.range i.hom.hom = b ⁻¹' Z := by
    rw [locallyClosedMorphism_range]
    ext x
    have hx : b x ∈ S := (locallyClosedInclusion_range X S hS hSinv).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hrU : Set.range j.hom.hom = b ⁻¹' Zᶜ := by
    rw [locallyClosedMorphism_range]
    ext x
    have hx : b x ∈ S := (locallyClosedInclusion_range X S hS hSinv).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hc : IsClosedImmersion i.hom.hom :=
    immersion_closed_of_range i (by rw [hrC]; exact hZ.preimage b.continuous)
  have hu : IsOpenImmersion j.hom.hom :=
    immersion_open_of_range j (by rw [hrU]; exact hZ.isOpen_compl.preimage b.continuous)
  rw [subsetClass_of_locallyClosed X S hS hSinv,
    subsetClass_of_locallyClosed X (S ∩ Z) hC hCinv,
    subsetClass_of_locallyClosed X (S \ Z) hU hUinv]
  exact cls_scissor ⟨i, j, hc, hu, by rw [hrC, hrU]; rfl⟩

/-- The `LocallyClosedScissorFunction` associated to `RealForm.subsetClass X`, with
conjugation-invariance as the admissibility predicate. -/
def scissorFunction (X : Object) : LocallyClosedScissorFunction X.X.scheme K where
  admissible := IsInvariant X
  empty_admissible := IsInvariant.empty X
  inter_admissible hS hT := hS.inter hT
  sdiff_admissible hS hT := hS.sdiff hT
  closure_admissible hS := hS.closure
  value := subsetClass X
  empty := subsetClass_empty X
  split S Z hS hSinv hZ hZinv := subsetClass_split X S Z hS hSinv hZ hZinv

/-- Additivity of `subsetClass X` over any finite disjoint partition of a conjugation-invariant
locally closed subset `S ⊆ X.X.scheme` into conjugation-invariant locally closed pieces. -/
theorem subsetClass_finite_partition (X : Object) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (S : Set X.X.scheme) (D : ι → Set X.X.scheme)
    (hS : IsLocallyClosed S) (hSinv : IsInvariant X S)
    (hD : ∀ i ∈ s, IsLocallyClosed (D i)) (hDinv : ∀ i ∈ s, IsInvariant X (D i))
    (hsub : ∀ i ∈ s, D i ⊆ S)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j))
    (hcov : ∀ x ∈ S, ∃ i ∈ s, x ∈ D i) :
    subsetClass X S = ∑ i ∈ s, subsetClass X (D i) :=
  finite_locallyClosed_scissor_partition (scissorFunction X) s S D
    hS hSinv hD hDinv hsub hdisj hcov

/-- The class of a real form `X` equals the sum of the classes of any finite disjoint partition of
`X` into conjugation-invariant locally closed subsets. -/
theorem cls_finite_locallyClosed_partition (X : Object) {ι : Type*} [Fintype ι]
    (D : ι → Set X.X.scheme) (hD : ∀ i, IsLocallyClosed (D i))
    (hDinv : ∀ i, IsInvariant X (D i))
    (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcov : ∀ x : X.X.scheme, ∃ i, x ∈ D i) :
    cls X = ∑ i, subsetClass X (D i) := by
  rw [← subsetClass_univ X]
  exact subsetClass_finite_partition X Finset.univ Set.univ D
    isClosed_univ.isLocallyClosed (IsInvariant.univ X)
    (fun i _ => hD i) (fun i _ => hDinv i) (fun _ _ => Set.subset_univ _)
    (fun i _ j _ hne => hdisj hne)
    (fun x _ => let ⟨i, hi⟩ := hcov x; ⟨i, Finset.mem_univ i, hi⟩)

/-- The class of any equivariant immersed subvariety `f : Y ⟶ X` equals
`subsetClass X (Set.range f.hom.hom)`. -/
theorem cls_eq_subsetClass {X Y : Object} (f : Morphism Y X) [IsImmersion f.hom.hom] :
    cls Y = subsetClass X (Set.range f.hom.hom) := by
  have hS : IsLocallyClosed (Set.range f.hom.hom) := f.hom.hom.isLocallyClosed_range
  have hInv : IsInvariant X (Set.range f.hom.hom) := IsInvariant.range_morphism f
  rw [subsetClass_of_locallyClosed X (Set.range f.hom.hom) hS hInv]
  have := locallyClosedInclusion_isImmersion X (Set.range f.hom.hom) hS hInv
  exact cls_immersed_eq f (locallyClosedInclusion X (Set.range f.hom.hom) hS hInv)
    (locallyClosedInclusion_range X (Set.range f.hom.hom) hS hInv).symm

/-- The class of a real form `X` equals the sum of the classes of any finite family of equivariant
immersed subvarieties partitioning `X`. -/
theorem cls_finite_immersed_partition (X : Object) {ι : Type*} [Fintype ι]
    (Y : ι → Object) (f : ∀ i, Morphism (Y i) X) [∀ i, IsImmersion (f i).hom.hom]
    (hpart : ∀ x : X.X.scheme, ∃! i, x ∈ Set.range (f i).hom.hom) :
    cls X = ∑ i, cls (Y i) := by
  have hp := cls_finite_locallyClosed_partition X (fun i => Set.range (f i).hom.hom)
    (fun i => (f i).hom.hom.isLocallyClosed_range)
    (fun i => IsInvariant.range_morphism (f i))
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

/-! ### Common equivariant immersion refinements and `ImmersedPresentation` -/

/-- The reduced fibre product `Y ×_X Z` of an equivariant morphism `f : Y ⟶ X` and an equivariant
immersion `g : Z ⟶ X`, viewed as a conjugation-invariant immersed subvariety of `Y`. -/
def commonImmersionObject {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom.hom] : Object :=
  letI := reducedPullback_isReduced f.hom.hom g.hom.hom
  letI : IsImmersion (reducedPullbackFst f.hom.hom g.hom.hom) :=
    @Variety.Scissors.reducedPullbackFst_immersion ℂ _
      (Variety.ofComplex X.X) (Variety.ofComplex Y.X) (Variety.ofComplex Z.X)
      (Variety.Morphism.ofComplex f.hom) (Variety.Morphism.ofComplex g.hom) ‹IsImmersion g.hom.hom›
  immersedObject Y (reducedPullbackFst f.hom.hom g.hom.hom) (by
    rw [reducedPullbackFst_range]
    exact (IsInvariant.range_morphism g).preimage_morphism f)

/-- The first projection `Y ×_X Z ⟶ Y` (an equivariant immersion whenever `g` is an immersion). -/
def commonImmersionLeft {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom.hom] :
    Morphism (commonImmersionObject f g) Y :=
  letI := reducedPullback_isReduced f.hom.hom g.hom.hom
  letI : IsImmersion (reducedPullbackFst f.hom.hom g.hom.hom) :=
    @Variety.Scissors.reducedPullbackFst_immersion ℂ _
      (Variety.ofComplex X.X) (Variety.ofComplex Y.X) (Variety.ofComplex Z.X)
      (Variety.Morphism.ofComplex f.hom) (Variety.Morphism.ofComplex g.hom) ‹IsImmersion g.hom.hom›
  immersedInclusion Y (reducedPullbackFst f.hom.hom g.hom.hom) (by
    rw [reducedPullbackFst_range]
    exact (IsInvariant.range_morphism g).preimage_morphism f)

/-- The second projection `Y ×_X Z ⟶ Z`. -/
def commonImmersionRight {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom.hom] :
    Morphism (commonImmersionObject f g) Z where
  hom :=
    { hom := reducedPullbackSnd f.hom.hom g.hom.hom
      overC := by
        change reducedPullbackSnd f.hom.hom g.hom.hom ≫ Z.X.toC =
          reducedPullbackFst f.hom.hom g.hom.hom ≫ Y.X.toC
        rw [← g.hom.overC, ← f.hom.overC, ← Category.assoc, ← Category.assoc,
          reducedPullback_condition] }
  commutes := by
    apply (cancel_mono g.hom.hom).mp
    have hfst : (commonImmersionObject f g).real.sigma.asIso.hom ≫
          reducedPullbackFst f.hom.hom g.hom.hom =
        reducedPullbackFst f.hom.hom g.hom.hom ≫ Y.real.sigma.asIso.hom :=
      (commonImmersionLeft f g).commutes
    calc
      ((commonImmersionObject f g).real.sigma.asIso.hom ≫
          reducedPullbackSnd f.hom.hom g.hom.hom) ≫ g.hom.hom
          = (commonImmersionObject f g).real.sigma.asIso.hom ≫
              (reducedPullbackSnd f.hom.hom g.hom.hom ≫ g.hom.hom) := Category.assoc _ _ _
      _ = (commonImmersionObject f g).real.sigma.asIso.hom ≫
            (reducedPullbackFst f.hom.hom g.hom.hom ≫ f.hom.hom) := by
            rw [reducedPullback_condition]
      _ = ((commonImmersionObject f g).real.sigma.asIso.hom ≫
            reducedPullbackFst f.hom.hom g.hom.hom) ≫ f.hom.hom := (Category.assoc _ _ _).symm
      _ = (reducedPullbackFst f.hom.hom g.hom.hom ≫ Y.real.sigma.asIso.hom) ≫ f.hom.hom := by
            rw [hfst]
      _ = reducedPullbackFst f.hom.hom g.hom.hom ≫ (Y.real.sigma.asIso.hom ≫ f.hom.hom) :=
            Category.assoc _ _ _
      _ = reducedPullbackFst f.hom.hom g.hom.hom ≫ (f.hom.hom ≫ X.real.sigma.asIso.hom) := by
            rw [f.commutes]
      _ = (reducedPullbackFst f.hom.hom g.hom.hom ≫ f.hom.hom) ≫ X.real.sigma.asIso.hom :=
            (Category.assoc _ _ _).symm
      _ = (reducedPullbackSnd f.hom.hom g.hom.hom ≫ g.hom.hom) ≫ X.real.sigma.asIso.hom := by
            rw [reducedPullback_condition]
      _ = reducedPullbackSnd f.hom.hom g.hom.hom ≫ (g.hom.hom ≫ X.real.sigma.asIso.hom) :=
            Category.assoc _ _ _
      _ = reducedPullbackSnd f.hom.hom g.hom.hom ≫ (Z.real.sigma.asIso.hom ≫ g.hom.hom) := by
            rw [g.commutes]
      _ = (reducedPullbackSnd f.hom.hom g.hom.hom ≫ Z.real.sigma.asIso.hom) ≫ g.hom.hom :=
            (Category.assoc _ _ _).symm

theorem commonImmersionLeft_isImmersion {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom.hom] :
    IsImmersion (commonImmersionLeft f g).hom.hom :=
  @Variety.Scissors.reducedPullbackFst_immersion ℂ _
    (Variety.ofComplex X.X) (Variety.ofComplex Y.X) (Variety.ofComplex Z.X)
    (Variety.Morphism.ofComplex f.hom) (Variety.Morphism.ofComplex g.hom) ‹IsImmersion g.hom.hom›

theorem commonImmersionRight_isImmersion {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] :
    IsImmersion (commonImmersionRight f g).hom.hom :=
  @Variety.Scissors.reducedPullbackSnd_immersion ℂ _
    (Variety.ofComplex X.X) (Variety.ofComplex Y.X) (Variety.ofComplex Z.X)
    (Variety.Morphism.ofComplex f.hom) (Variety.Morphism.ofComplex g.hom) ‹IsImmersion f.hom.hom›

theorem commonImmersionLeft_range {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom.hom] :
    Set.range (commonImmersionLeft f g).hom.hom = f.hom.hom ⁻¹' Set.range g.hom.hom :=
  reducedPullbackFst_range f.hom.hom g.hom.hom

theorem commonImmersionRight_range {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom.hom] :
    Set.range (commonImmersionRight f g).hom.hom = g.hom.hom ⁻¹' Set.range f.hom.hom :=
  reducedPullbackSnd_range f.hom.hom g.hom.hom

/-- The common refinement of two affine real forms over `X` is affine. -/
theorem commonImmersionObject_isAffine {X Y Z : Object}
    [IsAffine Y.X.scheme] [IsAffine Z.X.scheme]
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.hom.hom] :
    IsAffine (commonImmersionObject f g).X.scheme :=
  @Variety.Scissors.reducedPullback_isAffine_over_variety ℂ _
    (Variety.ofComplex X.X) (Variety.ofComplex Y.X) (Variety.ofComplex Z.X)
    ‹IsAffine Y.X.scheme› ‹IsAffine Z.X.scheme›
    (Variety.Morphism.ofComplex f.hom) (Variety.Morphism.ofComplex g.hom)

/-- A finite disjoint partition of a subset `D ⊆ X.X.scheme` into equivariantly immersed real
forms. -/
structure ImmersedPresentation (X : Object) (D : Set X.X.scheme) where
  /-- Index type of the pieces. -/
  index : Type
  /-- Finiteness of the index type. -/
  finite : Fintype index
  /-- The pieces of the partition. -/
  piece : index → Object
  /-- The equivariant inclusion morphism of each piece into `X`. -/
  inclusion : ∀ i, Morphism (piece i) X
  /-- Each inclusion is an immersion. -/
  immersion : ∀ i, IsImmersion (inclusion i).hom.hom
  /-- Each piece lands inside `D`. -/
  contained : ∀ i, Set.range (inclusion i).hom.hom ⊆ D
  /-- Every point of `D` lies in the range of a unique piece. -/
  partition : ∀ x, x ∈ D ↔ ∃! i, x ∈ Set.range (inclusion i).hom.hom

namespace ImmersedPresentation

/-- The sum of the `RealForm.K`-classes of the pieces of an `ImmersedPresentation`. -/
def value {X : Object} {D : Set X.X.scheme} (c : ImmersedPresentation X D) : K :=
  letI := c.finite
  ∑ i, cls (c.piece i)

/-- The value of an equivariant immersed presentation of the whole real form `X` equals `cls X`. -/
theorem value_eq_cls {X : Object} (c : ImmersedPresentation X Set.univ) :
    c.value = cls X := by
  let _ := c.finite
  have := c.immersion
  exact (cls_finite_immersed_partition X c.piece c.inclusion
    (fun x => (c.partition x).mp (Set.mem_univ x))).symm

/-- The value of an equivariant immersed presentation of a conjugation-invariant locally closed
subset `D ⊆ X` equals `subsetClass X D`. -/
theorem value_eq_subsetClass {X : Object} {D : Set X.X.scheme}
    (hD : IsLocallyClosed D) (hDinv : IsInvariant X D)
    (c : ImmersedPresentation X D) : c.value = subsetClass X D := by
  let _ := c.finite
  have := c.immersion
  have hsum : subsetClass X D = ∑ i : c.index, subsetClass X (Set.range (c.inclusion i).hom.hom) :=
    subsetClass_finite_partition X Finset.univ D (fun i => Set.range (c.inclusion i).hom.hom)
      hD hDinv (fun i _ => (c.inclusion i).hom.hom.isLocallyClosed_range)
      (fun i _ => IsInvariant.range_morphism (c.inclusion i))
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

/-- Any two equivariant immersed presentations of the same subset `D ⊆ X.X.scheme` have the same
class in `RealForm.K`. -/
theorem value_independent {X : Object} {D : Set X.X.scheme}
    (c d : ImmersedPresentation X D) : c.value = d.value := by
  let _ := c.finite
  let _ := d.finite
  have := c.immersion
  have := d.immersion
  let P := fun i j => commonImmersionObject (c.inclusion i) (d.inclusion j)
  have hc (i : c.index) : cls (c.piece i) = ∑ j, cls (P i j) := by
    have : ∀ j, IsImmersion (commonImmersionLeft (c.inclusion i) (d.inclusion j)).hom.hom :=
      fun j => commonImmersionLeft_isImmersion _ _
    apply cls_finite_immersed_partition (c.piece i) (P i)
      (fun j => commonImmersionLeft (c.inclusion i) (d.inclusion j))
    intro x
    have hxD : (c.inclusion i).hom.hom x ∈ D := c.contained i (Set.mem_range_self x)
    obtain ⟨j, hj, huniq⟩ := (d.partition ((c.inclusion i).hom.hom x)).mp hxD
    have he (l : d.index) :
        x ∈ Set.range (commonImmersionLeft (c.inclusion i) (d.inclusion l)).hom.hom ↔
          (c.inclusion i).hom.hom x ∈ Set.range (d.inclusion l).hom.hom := by
      rw [commonImmersionLeft_range]
      rfl
    exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩
  have hd (j : d.index) : cls (d.piece j) = ∑ i, cls (P i j) := by
    have : ∀ i, IsImmersion (commonImmersionRight (c.inclusion i) (d.inclusion j)).hom.hom :=
      fun i => commonImmersionRight_isImmersion _ _
    apply cls_finite_immersed_partition (d.piece j) (fun i => P i j)
      (fun i => commonImmersionRight (c.inclusion i) (d.inclusion j))
    intro y
    have hyD : (d.inclusion j).hom.hom y ∈ D := d.contained j (Set.mem_range_self y)
    obtain ⟨i, hi, huniq⟩ := (c.partition ((d.inclusion j).hom.hom y)).mp hyD
    have he (l : c.index) :
        y ∈ Set.range (commonImmersionRight (c.inclusion l) (d.inclusion j)).hom.hom ↔
          (d.inclusion j).hom.hom y ∈ Set.range (c.inclusion l).hom.hom := by
      rw [commonImmersionRight_range]
      rfl
    exact ⟨i, (he i).mpr hi, fun l hl => huniq l ((he l).mp hl)⟩
  change (∑ i, cls (c.piece i)) = ∑ j, cls (d.piece j)
  simp_rw [hc, hd]
  exact Finset.sum_comm

/-- Refine an immersed presentation of `X` by immersed presentations of each piece. -/
def refine {X : Object} (c : ImmersedPresentation X Set.univ)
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
        change IsImmersion (((d a.1).inclusion a.2).hom.hom ≫ (c.inclusion a.1).hom.hom)
        infer_instance
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simp only [Set.mem_univ, true_iff]
        obtain ⟨i, ⟨y, hy⟩, hi⟩ := (c.partition x).mp (Set.mem_univ _)
        obtain ⟨j, ⟨z, hz⟩, hj⟩ := ((d i).partition y).mp (Set.mem_univ _)
        refine ⟨⟨i, j⟩, ⟨z, ?_⟩, ?_⟩
        · change (c.inclusion i).hom.hom (((d i).inclusion j).hom.hom z) = x
          rw [hz, hy]
        · rintro ⟨l, m⟩ ⟨w, hw⟩
          have hli : l = i := hi l ⟨((d l).inclusion m).hom.hom w, hw⟩
          cases hli
          have hmy : ((d i).inclusion m).hom.hom w = y :=
            (c.inclusion i).hom.hom.isEmbedding.injective (hw.trans hy.symm)
          have hmj : m = j := hj m ⟨w, hmy⟩
          exact congrArg (fun j => (⟨i, j⟩ : Σ i, (d i).index)) hmj }

/-- Pull back an immersed presentation of `Y` along any equivariant morphism `f : X ⟶ Y`. -/
def pullback {X Y : Object} (d : ImmersedPresentation Y Set.univ) (f : Morphism X Y) :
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
            x ∈ Set.range (commonImmersionLeft f (d.inclusion j)).hom.hom ↔
              f.hom.hom x ∈ Set.range (d.inclusion j).hom.hom := by
          rw [commonImmersionLeft_range]
          rfl
        obtain ⟨j, hj, huniq⟩ := (d.partition (f.hom.hom x)).mp (Set.mem_univ _)
        exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩ }

/-- Every real point of `X` factors uniquely through a unique piece of an equivariant immersed
presentation of `X`. -/
theorem point_factor {X : Object} (c : ImmersedPresentation X Set.univ) (p : Point X) :
    ∃! i, ∃ q : Point (c.piece i), pointMap (c.inclusion i) q = p := by
  obtain ⟨i, hi, huniq⟩ := (c.partition (p.val.val (default : PrimeSpectrum ℂ))).mp (Set.mem_univ _)
  have := c.immersion
  obtain ⟨q, hq⟩ := (mem_range_pointMap_of_immersion_iff (c.inclusion i) p).mpr hi
  refine ⟨i, ⟨q, hq⟩, ?_⟩
  rintro j ⟨r, hr⟩
  apply huniq j
  exact (mem_range_pointMap_of_immersion_iff (c.inclusion j) p).mp ⟨r, hr⟩

/-- An equivariant immersed presentation of `X` partitions its real points into a disjoint union. -/
def pointEquiv {X : Object} (c : ImmersedPresentation X Set.univ) :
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

end ImmersedPresentation

end GrothendieckRing

/-! ### Invariant affine presentations and the affine-generator presentation of `K^c Var_ℂ` -/

/-- An affine real form: a `RealForm.Object` whose underlying scheme is affine. -/
abbrev AffineObject := {X : Object // IsAffine X.X.scheme}

/-- A finite disjoint partition of a real form `X` into conjugation-invariant locally closed affine
subvarieties. -/
structure AffinePresentation (X : Object) where
  /-- The underlying equivariant immersed presentation of `X`. -/
  presentation : ImmersedPresentation X Set.univ
  /-- Every piece of the presentation is affine. -/
  affine : ∀ i, IsAffine (presentation.piece i).X.scheme

section AffineRingDefs

/-- The empty real form as an `AffineObject`. -/
def affineEmptyObject : AffineObject :=
  ⟨emptyObject, emptyObject_isAffine⟩

/-- The unit real form `(Spec ℂ, specConj)` as an `AffineObject`. -/
def affinePointObject : AffineObject :=
  ⟨pointObject, pointObject_isAffine⟩

/-- The reduced product of two affine real forms, as an `AffineObject`. -/
def affineProduct (X Y : AffineObject) : AffineObject :=
  ⟨product X.val Y.val, @product_isAffine X.val Y.val X.property Y.property⟩

/-- The positive scissor presentation of affine real forms, using equivariant isomorphisms, the
empty real form, `(Spec ℂ, specConj)`, reduced real products, and affine equivariant closed-open
scissors `[X] = [Y] + [Z]`. -/
def affinePresentation : PositiveGrothendieck.Presentation AffineObject where
  iso X Y := Nonempty (Iso X.val Y.val)
  empty := affineEmptyObject
  unit := affinePointObject
  product := affineProduct
  scissor Y Z X E := ClosedOpen X.val Y.val Z.val ∧ E = affineEmptyObject

/-- The positive Grothendieck semiring presented by affine real forms. -/
abbrev AffineKPlus := PositiveGrothendieck.KPlus affinePresentation

/-- The Grothendieck ring presented by affine real forms with affine equivariant closed-open
scissors. -/
abbrev AffineK := PositiveGrothendieck.KRing affinePresentation

/-- The class of an affine real form in `RealForm.AffineK`. -/
def affineCls (X : AffineObject) : AffineK :=
  PositiveGrothendieck.ringOf affinePresentation X

/-- A scissor-multiplicative invariant of affine real forms valued in a commutative semiring `R`. -/
structure AffineInvariant (R : Type*) [CommSemiring R] where
  /-- The value assigned to each affine real form. -/
  toFun : AffineObject → R
  /-- Invariance under equivariant isomorphisms of real forms. -/
  iso : ∀ {X Y : AffineObject}, Iso X.val Y.val → toFun X = toFun Y
  /-- The empty real form maps to `0`. -/
  empty : toFun affineEmptyObject = 0
  /-- The unit real form `(Spec ℂ, specConj)` maps to `1`. -/
  unit : toFun affinePointObject = 1
  /-- Reduced real products map to products in `R`. -/
  product : ∀ X Y : AffineObject, toFun (affineProduct X Y) = toFun X * toFun Y
  /-- Affine equivariant closed-open scissors map to addition in `R`. -/
  scissor : ∀ {X Y Z : AffineObject},
    ClosedOpen X.val Y.val Z.val → toFun X = toFun Y + toFun Z

/-- Convert a `RealForm.AffineInvariant` into a `PositiveGrothendieck.Invariant` for
`affinePresentation`. -/
def AffineInvariant.toPositive {R : Type*} [CommSemiring R] (I : AffineInvariant R) :
    PositiveGrothendieck.Invariant affinePresentation (R := R) where
  toFun := I.toFun
  iso h := h.elim I.iso
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor h := by
    rcases h with ⟨hco, rfl⟩
    rw [I.empty, add_zero]
    exact (I.scissor hco).symm

/-- Lift an `AffineInvariant` valued in a commutative ring `R` to a ring homomorphism
`RealForm.AffineK →+* R`. -/
def affineLift {R : Type*} [CommRing R] (I : AffineInvariant R) : AffineK →+* R :=
  PositiveGrothendieck.ringUniversalEquiv affinePresentation I.toPositive

@[simp]
theorem affineLift_affineCls {R : Type*} [CommRing R] (I : AffineInvariant R) (X : AffineObject) :
    affineLift I (affineCls X) = I.toFun X :=
  PositiveGrothendieck.ringUniversalEquiv_of affinePresentation I.toPositive X

/-- Two ring homomorphisms out of `RealForm.AffineK` agree as soon as they agree on all affine
real form classes `affineCls X`. -/
theorem affineHom_ext {R : Type*} [CommRing R] {F G : AffineK →+* R}
    (h : ∀ X : AffineObject, F (affineCls X) = G (affineCls X)) : F = G := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro x
  have hplus :
      F.comp (PositiveGrothendieck.completionHom affinePresentation) =
        G.comp (PositiveGrothendieck.completionHom affinePresentation) :=
    PositiveGrothendieck.hom_ext affinePresentation h
  exact DFunLike.congr_fun hplus x

theorem affineCls_iso {X Y : AffineObject} (e : Iso X.val Y.val) :
    affineCls X = affineCls Y :=
  congrArg (PositiveGrothendieck.completionHom affinePresentation)
    (PositiveGrothendieck.of_iso affinePresentation ⟨e⟩)

@[simp]
theorem affineCls_emptyObject : affineCls affineEmptyObject = 0 :=
  (congrArg (PositiveGrothendieck.completionHom affinePresentation)
    (PositiveGrothendieck.of_empty affinePresentation)).trans (map_zero _)

theorem affineCls_empty (X : AffineObject) (h : IsEmpty X.val.X.scheme) :
    affineCls X = 0 :=
  (affineCls_iso (isoEmptyOfIsEmpty X.val h)).trans affineCls_emptyObject

@[simp]
theorem affineCls_pointObject : affineCls affinePointObject = 1 :=
  (congrArg (PositiveGrothendieck.completionHom affinePresentation)
    (PositiveGrothendieck.of_unit affinePresentation)).trans (map_one _)

theorem affineCls_product (X Y : AffineObject) :
    affineCls (affineProduct X Y) = affineCls X * affineCls Y :=
  (congrArg (PositiveGrothendieck.completionHom affinePresentation)
    (PositiveGrothendieck.of_product affinePresentation X Y)).trans (map_mul _ _ _)

theorem affineCls_scissor {X Y Z : AffineObject} (h : ClosedOpen X.val Y.val Z.val) :
    affineCls X = affineCls Y + affineCls Z := by
  have hs := PositiveGrothendieck.of_scissor affinePresentation
    (show affinePresentation.scissor Y Z X affineEmptyObject from ⟨h, rfl⟩)
  have hcomp := congrArg (PositiveGrothendieck.completionHom affinePresentation) hs
  simp only [map_add] at hcomp
  change affineCls Y + affineCls Z = affineCls X + affineCls affineEmptyObject at hcomp
  rw [affineCls_emptyObject, add_zero] at hcomp
  exact hcomp.symm

/-- The canonical ring homomorphism `RealForm.AffineK →+* RealForm.K` sending
`affineCls X ↦ cls X.val`. -/
def ofAffineK : AffineK →+* K :=
  affineLift
    { toFun := fun X => cls X.val
      iso := fun e => cls_iso e
      empty := cls_emptyObject
      unit := cls_pointObject
      product := fun X Y => cls_product X.val Y.val
      scissor := fun h => cls_scissor h }

@[simp]
theorem ofAffineK_affineCls (X : AffineObject) : ofAffineK (affineCls X) = cls X.val :=
  affineLift_affineCls _ X

end AffineRingDefs

/-! ### Auxiliary invariant affine scissor calculus -/

namespace RealFormRing

attribute [local instance] ComplexVariety.reduced
attribute [local instance] reducedClosedScheme_isReduced reducedClosedInclusion_isClosedImmersion

/-- A conjugation-invariant closed subset of a conjugation-invariant affine open `U ⊆ X` gives an
affine equivariant immersed subvariety of `X`. -/
theorem affine_invariant_closed_piece (X : RealForm.Object) (U : X.X.scheme.Opens)
    (hU : IsAffineOpen U) (S : Set X.X.scheme) (hSU : S ⊆ U)
    (hS : IsClosed {x : U | x.val ∈ S}) (hSinv : IsInvariant X S) :
    ∃ (Y : RealForm.Object) (i : RealForm.Morphism Y X),
      IsImmersion i.hom.hom ∧ IsAffine Y.X.scheme ∧ Set.range i.hom.hom = S := by
  have : IsAffine U.toScheme := hU
  let C : Closeds U.toScheme := ⟨{x : U | x.val ∈ S}, hS⟩
  let j : reducedClosedScheme C ⟶ X.X.scheme := reducedClosedInclusion C ≫ U.ι
  have hj : IsImmersion j := by dsimp only [j]; infer_instance
  have hAff : IsAffine (reducedClosedScheme C) :=
    isAffine_of_isAffineHom (reducedClosedInclusion C)
  have hR : Set.range j = S := by
    change Set.range (U.ι ∘ reducedClosedInclusion C) = S
    rw [Set.range_comp, reducedClosedInclusion_range]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  have hInvJ : IsInvariant X (Set.range j) := by rwa [hR]
  exact ⟨immersedObject X j hInvJ, immersedInclusion X j hInvJ, hj, hAff, hR⟩

/-- Positive-semiring scissor induction for a finite conjugation-invariant open cover of a
conjugation-invariant closed subset `Z ⊆ X`. -/
theorem clsPlus_orderedOpenCover_aux :
    ∀ (n : ℕ) (X : RealForm.Object) (Z : Closeds X.X.scheme)
      (hZinv : IsInvariant X (Z : Set X.X.scheme))
      (U : Fin n → X.X.scheme.Opens) (hUinv : ∀ i, IsInvariant X (U i : Set X.X.scheme)),
      (∀ x ∈ (Z : Set X.X.scheme), ∃ i, x ∈ U i) →
      RealForm.clsPlus (RealForm.closedObject X Z hZinv) =
        ∑ i : Fin n,
          RealForm.clsPlus (RealForm.locallyClosedObject X
            ((Z : Set X.X.scheme) ∩ orderedOpenPiece U i)
            (Z.isClosed.isLocallyClosed.inter
              (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U i))
            (hZinv.inter (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv i))) := by
  intro n
  induction n with
  | zero =>
    intro X Z hZinv U _ hcov
    have hemp : IsEmpty (RealForm.closedObject X Z hZinv).X.scheme := ⟨fun x => by
      have hx : (RealForm.closedInclusion X Z hZinv).hom.hom x ∈ (Z : Set X.X.scheme) :=
        (RealForm.closedInclusion_range X Z hZinv).subset ⟨x, rfl⟩
      obtain ⟨i, _⟩ := hcov _ hx
      exact Fin.elim0 i⟩
    rw [RealForm.clsPlus_empty _ hemp, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    intro X Z hZinv U hUinv hcov
    let Z₁ : Closeds X.X.scheme :=
      ⟨(Z : Set X.X.scheme) \ (U 0 : Set X.X.scheme), Z.isClosed.sdiff (U 0).isOpen⟩
    have hZ₁inv : IsInvariant X (Z₁ : Set X.X.scheme) := hZinv.sdiff (hUinv 0)
    have hS0 : IsLocallyClosed ((Z : Set X.X.scheme) ∩ (U 0 : Set X.X.scheme)) :=
      Z.isClosed.isLocallyClosed.inter (U 0).isOpen.isLocallyClosed
    have hS0inv : IsInvariant X ((Z : Set X.X.scheme) ∩ (U 0 : Set X.X.scheme)) :=
      hZinv.inter (hUinv 0)
    have hincZ : IsClosedImmersion (RealForm.closedInclusion X Z hZinv).hom.hom :=
      RealForm.closedInclusion_isClosedImmersion X Z hZinv
    have hincZ₁ : IsClosedImmersion (RealForm.closedInclusion X Z₁ hZ₁inv).hom.hom :=
      RealForm.closedInclusion_isClosedImmersion X Z₁ hZ₁inv
    have hinc0 : IsImmersion (RealForm.locallyClosedInclusion X _ hS0 hS0inv).hom.hom :=
      RealForm.locallyClosedInclusion_isImmersion X _ hS0 hS0inv
    let iC : RealForm.Morphism (RealForm.closedObject X Z₁ hZ₁inv)
        (RealForm.closedObject X Z hZinv) :=
      RealForm.immersionLift (RealForm.closedInclusion X Z hZinv)
        (RealForm.closedInclusion X Z₁ hZ₁inv) (by
          rw [RealForm.closedInclusion_range, RealForm.closedInclusion_range]
          exact Set.sdiff_subset)
    let jO : RealForm.Morphism
        (RealForm.locallyClosedObject X ((Z : Set X.X.scheme) ∩ (U 0 : Set X.X.scheme)) hS0 hS0inv)
        (RealForm.closedObject X Z hZinv) :=
      RealForm.immersionLift (RealForm.closedInclusion X Z hZinv)
        (RealForm.locallyClosedInclusion X _ hS0 hS0inv) (by
          rw [RealForm.locallyClosedInclusion_range, RealForm.closedInclusion_range]
          exact Set.inter_subset_left)
    have hiC_imm : IsImmersion iC.hom.hom := RealForm.immersionLift_isImmersion _ _ _
    have hjO_imm : IsImmersion jO.hom.hom := RealForm.immersionLift_isImmersion _ _ _
    have hrC : Set.range iC.hom.hom =
        (RealForm.closedInclusion X Z hZinv).hom.hom ⁻¹' (Z₁ : Set X.X.scheme) := by
      rw [RealForm.immersionLift_range, RealForm.closedInclusion_range]
    have hrO : Set.range jO.hom.hom =
        (RealForm.closedInclusion X Z hZinv).hom.hom ⁻¹' (U 0 : Set X.X.scheme) := by
      rw [RealForm.immersionLift_range, RealForm.locallyClosedInclusion_range]
      ext x
      have hx : (RealForm.closedInclusion X Z hZinv).hom.hom x ∈ (Z : Set X.X.scheme) :=
        (RealForm.closedInclusion_range X Z hZinv).subset ⟨x, rfl⟩
      exact and_iff_right hx
    have hcomp : Set.range jO.hom.hom = (Set.range iC.hom.hom)ᶜ := by
      rw [hrO, hrC]
      ext x
      have hx : (RealForm.closedInclusion X Z hZinv).hom.hom x ∈ (Z : Set X.X.scheme) :=
        (RealForm.closedInclusion_range X Z hZinv).subset ⟨x, rfl⟩
      change (RealForm.closedInclusion X Z hZinv).hom.hom x ∈ (U 0 : Set X.X.scheme) ↔
        ¬((RealForm.closedInclusion X Z hZinv).hom.hom x ∈ (Z : Set X.X.scheme) ∧
          (RealForm.closedInclusion X Z hZinv).hom.hom x ∉ (U 0 : Set X.X.scheme))
      exact ⟨fun h h' => h'.2 h, fun h => by_contra fun hn => h ⟨hx, hn⟩⟩
    have hiC_cl : IsClosedImmersion iC.hom.hom :=
      RealForm.immersion_closed_of_range iC
        (by rw [hrC]; exact Z₁.isClosed.preimage (RealForm.closedInclusion X Z hZinv).hom.hom.continuous)
    have hjO_op : IsOpenImmersion jO.hom.hom :=
      RealForm.immersion_open_of_range jO
        (by rw [hrO]; exact (U 0).isOpen.preimage (RealForm.closedInclusion X Z hZinv).hom.hom.continuous)
    have hsplit : RealForm.clsPlus (RealForm.closedObject X Z hZinv) =
        RealForm.clsPlus (RealForm.closedObject X Z₁ hZ₁inv) +
          RealForm.clsPlus (RealForm.locallyClosedObject X
            ((Z : Set X.X.scheme) ∩ (U 0 : Set X.X.scheme)) hS0 hS0inv) :=
      RealForm.clsPlus_scissor ⟨iC, jO, hiC_cl, hjO_op, hcomp⟩
    let U' : Fin m → X.X.scheme.Opens := fun j => U j.succ
    have hU'inv : ∀ j, IsInvariant X (U' j : Set X.X.scheme) := fun j => hUinv j.succ
    have hcov' : ∀ x ∈ (Z₁ : Set X.X.scheme), ∃ j : Fin m, x ∈ U' j := by
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx.1
      refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
      intro h0
      exact False.elim (hx.2 h0)
    have hih := ih X Z₁ hZ₁inv U' hU'inv hcov'
    rw [hsplit, hih, Fin.sum_univ_succ, add_comm]
    congr 1
    · have h0eq : (Z : Set X.X.scheme) ∩ (U 0 : Set X.X.scheme) =
          (Z : Set X.X.scheme) ∩ orderedOpenPiece U 0 := by
        ext x
        simp only [Set.mem_inter_iff, orderedOpenPiece, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hxZ, hx0⟩ => ⟨hxZ, hx0, fun j hj => False.elim (Fin.not_lt_zero j hj)⟩,
          fun ⟨hxZ, hx0, _⟩ => ⟨hxZ, hx0⟩⟩
      have := RealForm.locallyClosedInclusion_isImmersion X _ hS0 hS0inv
      have := RealForm.locallyClosedInclusion_isImmersion X _
        (Z.isClosed.isLocallyClosed.inter
          (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U 0))
        (hZinv.inter (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv 0))
      exact RealForm.clsPlus_immersed_eq (RealForm.locallyClosedInclusion X _ hS0 hS0inv)
        (RealForm.locallyClosedInclusion X _
          (Z.isClosed.isLocallyClosed.inter
            (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U 0))
          (hZinv.inter (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv 0)))
        (by rw [RealForm.locallyClosedInclusion_range, RealForm.locallyClosedInclusion_range, h0eq])
    · apply Finset.sum_congr rfl
      intro j _
      have hjeq : (Z₁ : Set X.X.scheme) ∩ orderedOpenPiece U' j =
          (Z : Set X.X.scheme) ∩ orderedOpenPiece U j.succ := by
        ext x
        simp only [Set.mem_inter_iff, orderedOpenPiece, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxZ, hx0⟩, hxj, hlt⟩
          refine ⟨hxZ, hxj, fun l hl => ?_⟩
          exact Fin.cases (fun _ => hx0) (fun r hr => hlt r (Fin.succ_lt_succ_iff.mp hr)) l hl
        · rintro ⟨hxZ, hxj, hlt⟩
          exact ⟨⟨hxZ, hlt 0 (Fin.succ_pos j)⟩, hxj, fun r hr =>
            hlt r.succ (Fin.succ_lt_succ_iff.mpr hr)⟩
      have := RealForm.locallyClosedInclusion_isImmersion X _
        (Z₁.isClosed.isLocallyClosed.inter
          (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U' j))
        (hZ₁inv.inter (orderedOpenPiece_invariant U' X.real.sigma.asIso.hom hU'inv j))
      have := RealForm.locallyClosedInclusion_isImmersion X _
        (Z.isClosed.isLocallyClosed.inter
          (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U j.succ))
        (hZinv.inter (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv j.succ))
      exact RealForm.clsPlus_immersed_eq
        (RealForm.locallyClosedInclusion X _
          (Z₁.isClosed.isLocallyClosed.inter
            (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U' j))
          (hZ₁inv.inter (orderedOpenPiece_invariant U' X.real.sigma.asIso.hom hU'inv j)))
        (RealForm.locallyClosedInclusion X _
          (Z.isClosed.isLocallyClosed.inter
            (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U j.succ))
          (hZinv.inter (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv j.succ)))
        (by rw [RealForm.locallyClosedInclusion_range, RealForm.locallyClosedInclusion_range, hjeq])

/-! #### Invariant affine closed-open scissor calculus in `RealForm.AffineK` -/

/-- A conjugation-invariant closed subvariety of an affine real form, bundled as an
`AffineObject`. -/
def closedAffine (Y : AffineObject) (Z : Closeds Y.val.X.scheme)
    (hInv : IsInvariant Y.val (Z : Set Y.val.X.scheme)) : AffineObject :=
  ⟨closedObject Y.val Z hInv, @closedObject_isAffine Y.val Y.property Z hInv⟩

/-- The intersection of a conjugation-invariant closed subvariety `E` of an affine real form `Y`
with a conjugation-invariant affine open `U ⊆ Y`, bundled as an `AffineObject`. -/
def closedInterAffineOpen (Y : AffineObject) (E : Closeds Y.val.X.scheme)
    (hEinv : IsInvariant Y.val (E : Set Y.val.X.scheme))
    (U : Y.val.X.scheme.Opens) (hU : IsAffineOpen U)
    (hUinv : IsInvariant Y.val (U : Set Y.val.X.scheme)) : AffineObject :=
  letI : IsClosedImmersion (closedInclusion Y.val E hEinv).hom.hom :=
    closedInclusion_isClosedImmersion Y.val E hEinv
  let V : (closedObject Y.val E hEinv).X.scheme.Opens :=
    (closedInclusion Y.val E hEinv).hom.hom ⁻¹ᵁ U
  have hVinv : IsInvariant (closedObject Y.val E hEinv) (V : Set _) :=
    hUinv.preimage_morphism (closedInclusion Y.val E hEinv)
  ⟨openObject (closedObject Y.val E hEinv) V hVinv,
    openObject_isAffine (closedObject Y.val E hEinv) V hVinv
      (hU.preimage (closedInclusion Y.val E hEinv).hom.hom)⟩

/-- The canonical equivariant immersion of `closedInterAffineOpen` into `Y.val`. -/
def closedInterAffineOpenInclusion (Y : AffineObject) (E : Closeds Y.val.X.scheme)
    (hEinv : IsInvariant Y.val (E : Set Y.val.X.scheme))
    (U : Y.val.X.scheme.Opens) (hU : IsAffineOpen U)
    (hUinv : IsInvariant Y.val (U : Set Y.val.X.scheme)) :
    RealForm.Morphism (closedInterAffineOpen Y E hEinv U hU hUinv).val Y.val :=
  (closedInclusion Y.val E hEinv).comp
    (openInclusion (closedObject Y.val E hEinv)
      ((closedInclusion Y.val E hEinv).hom.hom ⁻¹ᵁ U)
      (hUinv.preimage_morphism (closedInclusion Y.val E hEinv)))

theorem closedInterAffineOpenInclusion_isImmersion (Y : AffineObject) (E : Closeds Y.val.X.scheme)
    (hEinv : IsInvariant Y.val (E : Set Y.val.X.scheme))
    (U : Y.val.X.scheme.Opens) (hU : IsAffineOpen U)
    (hUinv : IsInvariant Y.val (U : Set Y.val.X.scheme)) :
    IsImmersion (closedInterAffineOpenInclusion Y E hEinv U hU hUinv).hom.hom := by
  have := closedInclusion_isClosedImmersion Y.val E hEinv
  have := openInclusion_isOpenImmersion (closedObject Y.val E hEinv)
    ((closedInclusion Y.val E hEinv).hom.hom ⁻¹ᵁ U)
    (hUinv.preimage_morphism (closedInclusion Y.val E hEinv))
  change IsImmersion ((openInclusion _ _ _).hom.hom ≫ (closedInclusion Y.val E hEinv).hom.hom)
  infer_instance

theorem closedInterAffineOpenInclusion_range (Y : AffineObject) (E : Closeds Y.val.X.scheme)
    (hEinv : IsInvariant Y.val (E : Set Y.val.X.scheme))
    (U : Y.val.X.scheme.Opens) (hU : IsAffineOpen U)
    (hUinv : IsInvariant Y.val (U : Set Y.val.X.scheme)) :
    Set.range (closedInterAffineOpenInclusion Y E hEinv U hU hUinv).hom.hom =
      (E : Set Y.val.X.scheme) ∩ (U : Set Y.val.X.scheme) := by
  change Set.range ((closedInclusion Y.val E hEinv).hom.hom ∘
    ((closedInclusion Y.val E hEinv).hom.hom ⁻¹ᵁ U).ι) = _
  rw [Set.range_comp, Scheme.Opens.range_ι]
  change (closedInclusion Y.val E hEinv).hom.hom ''
    ((closedInclusion Y.val E hEinv).hom.hom ⁻¹' (U : Set Y.val.X.scheme)) = _
  rw [Set.image_preimage_eq_inter_range, closedInclusion_range, Set.inter_comm]

/-- Splitting an invariant closed subvariety `E` of an affine real form `Y` by an invariant affine
open `U` gives an affine equivariant closed-open scissor relation in `RealForm.AffineK`. -/
theorem affineCls_closed_split_affineOpen (Y : AffineObject) (E : Closeds Y.val.X.scheme)
    (hEinv : IsInvariant Y.val (E : Set Y.val.X.scheme))
    (U : Y.val.X.scheme.Opens) (hU : IsAffineOpen U)
    (hUinv : IsInvariant Y.val (U : Set Y.val.X.scheme)) :
    affineCls (closedAffine Y E hEinv) =
      affineCls (closedAffine Y
          ⟨(E : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme), E.isClosed.sdiff U.isOpen⟩
          (hEinv.sdiff hUinv)) +
        affineCls (closedInterAffineOpen Y E hEinv U hU hUinv) := by
  let E_cl : Closeds Y.val.X.scheme :=
    ⟨(E : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme), E.isClosed.sdiff U.isOpen⟩
  have hEcl_inv : IsInvariant Y.val (E_cl : Set Y.val.X.scheme) := hEinv.sdiff hUinv
  have hincE : IsClosedImmersion (closedInclusion Y.val E hEinv).hom.hom :=
    closedInclusion_isClosedImmersion Y.val E hEinv
  have hincEcl : IsClosedImmersion (closedInclusion Y.val E_cl hEcl_inv).hom.hom :=
    closedInclusion_isClosedImmersion Y.val E_cl hEcl_inv
  let i : RealForm.Morphism (closedObject Y.val E_cl hEcl_inv) (closedObject Y.val E hEinv) :=
    immersionLift (closedInclusion Y.val E hEinv) (closedInclusion Y.val E_cl hEcl_inv) (by
      rw [closedInclusion_range, closedInclusion_range]
      exact Set.sdiff_subset)
  let V : (closedObject Y.val E hEinv).X.scheme.Opens :=
    (closedInclusion Y.val E hEinv).hom.hom ⁻¹ᵁ U
  have hVinv : IsInvariant (closedObject Y.val E hEinv) (V : Set _) :=
    hUinv.preimage_morphism (closedInclusion Y.val E hEinv)
  let j : RealForm.Morphism (openObject (closedObject Y.val E hEinv) V hVinv)
      (closedObject Y.val E hEinv) :=
    openInclusion (closedObject Y.val E hEinv) V hVinv
  have hi_imm : IsImmersion i.hom.hom := immersionLift_isImmersion _ _ _
  have hr_i : Set.range i.hom.hom =
      (closedInclusion Y.val E hEinv).hom.hom ⁻¹' (E_cl : Set Y.val.X.scheme) := by
    rw [immersionLift_range, closedInclusion_range]
  have hi_cl : IsClosedImmersion i.hom.hom :=
    immersion_closed_of_range i
      (by rw [hr_i]; exact E_cl.isClosed.preimage (closedInclusion Y.val E hEinv).hom.hom.continuous)
  have hj_op : IsOpenImmersion j.hom.hom :=
    openInclusion_isOpenImmersion (closedObject Y.val E hEinv) V hVinv
  have hcomp : Set.range j.hom.hom = (Set.range i.hom.hom)ᶜ := by
    rw [openInclusion_range, hr_i]
    ext x
    have hx : (closedInclusion Y.val E hEinv).hom.hom x ∈ (E : Set Y.val.X.scheme) :=
      (closedInclusion_range Y.val E hEinv).subset ⟨x, rfl⟩
    change (closedInclusion Y.val E hEinv).hom.hom x ∈ (U : Set Y.val.X.scheme) ↔
      ¬((closedInclusion Y.val E hEinv).hom.hom x ∈ (E : Set Y.val.X.scheme) ∧
        (closedInclusion Y.val E hEinv).hom.hom x ∉ (U : Set Y.val.X.scheme))
    exact ⟨fun h h' => h'.2 h, fun h => by_contra fun hn => h ⟨hx, hn⟩⟩
  exact affineCls_scissor (X := closedAffine Y E hEinv) (Y := closedAffine Y E_cl hEcl_inv)
    (Z := closedInterAffineOpen Y E hEinv U hU hUinv) ⟨i, j, hi_cl, hj_op, hcomp⟩

/-- Two conjugation-invariant closed subvarieties of an affine real form with equal underlying sets
have equal classes in `RealForm.AffineK`. -/
theorem affineCls_closed_congr (Y : AffineObject)
    {A B : Closeds Y.val.X.scheme}
    (hAinv : IsInvariant Y.val (A : Set Y.val.X.scheme))
    (hBinv : IsInvariant Y.val (B : Set Y.val.X.scheme))
    (h : (A : Set Y.val.X.scheme) = (B : Set Y.val.X.scheme)) :
    affineCls (closedAffine Y A hAinv) = affineCls (closedAffine Y B hBinv) := by
  have := closedInclusion_isClosedImmersion Y.val A hAinv
  have := closedInclusion_isClosedImmersion Y.val B hBinv
  have hrange : Set.range (closedInclusion Y.val A hAinv).hom.hom =
      Set.range (closedInclusion Y.val B hBinv).hom.hom := by
    rw [closedInclusion_range, closedInclusion_range, h]
  exact affineCls_iso (X := closedAffine Y A hAinv) (Y := closedAffine Y B hBinv)
    (immersionIso (closedInclusion Y.val A hAinv) (closedInclusion Y.val B hBinv) hrange)

/-- Induction proving `[A ∪ B] + [A ∩ B] = [A] + [B]` in `RealForm.AffineK` for invariant closed
subvarieties `A, B` of an affine real form `Y` when `Bᶜ` is covered by `n` invariant affine
opens. -/
theorem affineCls_closed_union_inter_aux :
    ∀ (n : ℕ) (Y : AffineObject) (A B : Closeds Y.val.X.scheme)
      (hAinv : IsInvariant Y.val (A : Set Y.val.X.scheme))
      (hBinv : IsInvariant Y.val (B : Set Y.val.X.scheme))
      (U : Fin n → Y.val.X.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) →
      (∀ i, IsInvariant Y.val (U i : Set Y.val.X.scheme)) →
      (B : Set Y.val.X.scheme)ᶜ = ⋃ i, (U i : Set Y.val.X.scheme) →
      affineCls (closedAffine Y (A ⊔ B) (hAinv.union hBinv)) +
          affineCls (closedAffine Y (A ⊓ B) (hAinv.inter hBinv)) =
        affineCls (closedAffine Y A hAinv) + affineCls (closedAffine Y B hBinv) := by
  intro n
  induction n with
  | zero =>
    intro Y A B hAinv hBinv U _ _ hB
    have hBtop : (B : Set Y.val.X.scheme) = Set.univ := by
      have : (B : Set Y.val.X.scheme)ᶜ = ∅ := by simpa using hB
      exact Set.compl_empty_iff.mp this
    have hsup : ((A ⊔ B : Closeds Y.val.X.scheme) : Set Y.val.X.scheme) = (B : Set Y.val.X.scheme) := by
      change (A : Set Y.val.X.scheme) ∪ (B : Set Y.val.X.scheme) = (B : Set Y.val.X.scheme)
      rw [hBtop, Set.union_univ]
    have hinf : ((A ⊓ B : Closeds Y.val.X.scheme) : Set Y.val.X.scheme) = (A : Set Y.val.X.scheme) := by
      change (A : Set Y.val.X.scheme) ∩ (B : Set Y.val.X.scheme) = (A : Set Y.val.X.scheme)
      rw [hBtop, Set.inter_univ]
    rw [affineCls_closed_congr Y (hAinv.union hBinv) hBinv hsup,
      affineCls_closed_congr Y (hAinv.inter hBinv) hAinv hinf, add_comm]
  | succ m ih =>
    intro Y A B hAinv hBinv U hU hUinv hB
    let U₀ := U 0
    have hU₀ : IsAffineOpen U₀ := hU 0
    have hU₀inv : IsInvariant Y.val (U₀ : Set Y.val.X.scheme) := hUinv 0
    have hBU₀ : (B : Set Y.val.X.scheme) ⊆ (U₀ : Set Y.val.X.scheme)ᶜ := by
      intro x hxB hxU₀
      have hxBc : x ∈ (B : Set Y.val.X.scheme)ᶜ := by
        rw [hB]
        exact Set.mem_iUnion.mpr ⟨0, hxU₀⟩
      exact hxBc hxB
    have hsplit_sup := affineCls_closed_split_affineOpen Y (A ⊔ B) (hAinv.union hBinv) U₀ hU₀ hU₀inv
    have hsplit_A := affineCls_closed_split_affineOpen Y A hAinv U₀ hU₀ hU₀inv
    have hopen_eq :
        affineCls (closedInterAffineOpen Y (A ⊔ B) (hAinv.union hBinv) U₀ hU₀ hU₀inv) =
          affineCls (closedInterAffineOpen Y A hAinv U₀ hU₀ hU₀inv) := by
      have := closedInterAffineOpenInclusion_isImmersion Y (A ⊔ B) (hAinv.union hBinv) U₀ hU₀ hU₀inv
      have := closedInterAffineOpenInclusion_isImmersion Y A hAinv U₀ hU₀ hU₀inv
      apply affineCls_iso
      apply immersionIso (closedInterAffineOpenInclusion Y (A ⊔ B) (hAinv.union hBinv) U₀ hU₀ hU₀inv)
        (closedInterAffineOpenInclusion Y A hAinv U₀ hU₀ hU₀inv)
      rw [closedInterAffineOpenInclusion_range, closedInterAffineOpenInclusion_range]
      ext x
      constructor
      · rintro ⟨hxA | hxB, hxU₀⟩
        · exact ⟨hxA, hxU₀⟩
        · exact False.elim (hBU₀ hxB hxU₀)
      · rintro ⟨hxA, hxU₀⟩
        exact ⟨Or.inl hxA, hxU₀⟩
    let Z₀ : Closeds Y.val.X.scheme := ⟨(U₀ : Set Y.val.X.scheme)ᶜ, U₀.isOpen.isClosed_compl⟩
    have hZ₀inv : IsInvariant Y.val (Z₀ : Set Y.val.X.scheme) := hU₀inv.compl
    let Y' : AffineObject := closedAffine Y Z₀ hZ₀inv
    let ι : RealForm.Morphism Y'.val Y.val := closedInclusion Y.val Z₀ hZ₀inv
    have hι_cl : IsClosedImmersion ι.hom.hom := closedInclusion_isClosedImmersion Y.val Z₀ hZ₀inv
    have hι_range : Set.range ι.hom.hom = (U₀ : Set Y.val.X.scheme)ᶜ :=
      closedInclusion_range Y.val Z₀ hZ₀inv
    let A' : Closeds Y'.val.X.scheme :=
      ⟨ι.hom.hom ⁻¹' (A : Set Y.val.X.scheme), A.isClosed.preimage ι.hom.hom.continuous⟩
    let B' : Closeds Y'.val.X.scheme :=
      ⟨ι.hom.hom ⁻¹' (B : Set Y.val.X.scheme), B.isClosed.preimage ι.hom.hom.continuous⟩
    have hA'inv : IsInvariant Y'.val (A' : Set Y'.val.X.scheme) := hAinv.preimage_morphism ι
    have hB'inv : IsInvariant Y'.val (B' : Set Y'.val.X.scheme) := hBinv.preimage_morphism ι
    let U' : Fin m → Y'.val.X.scheme.Opens := fun j => ι.hom.hom ⁻¹ᵁ U j.succ
    have hU' : ∀ j, IsAffineOpen (U' j) := fun j => (hU j.succ).preimage ι.hom.hom
    have hU'inv : ∀ j, IsInvariant Y'.val (U' j : Set Y'.val.X.scheme) := fun j =>
      (hUinv j.succ).preimage_morphism ι
    have hB' : (B' : Set Y'.val.X.scheme)ᶜ = ⋃ j, (U' j : Set Y'.val.X.scheme) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion]
      change ι.hom.hom y ∉ (B : Set Y.val.X.scheme) ↔ ∃ j : Fin m, ι.hom.hom y ∈ U j.succ
      have hyU₀ : ι.hom.hom y ∉ (U₀ : Set Y.val.X.scheme) := hι_range.subset ⟨y, rfl⟩
      have hmem : ι.hom.hom y ∈ (B : Set Y.val.X.scheme)ᶜ ↔
          ∃ i : Fin (m + 1), ι.hom.hom y ∈ U i := by
        rw [hB, Set.mem_iUnion]
        rfl
      rw [show (ι.hom.hom y ∉ (B : Set Y.val.X.scheme)) ↔
            ι.hom.hom y ∈ (B : Set Y.val.X.scheme)ᶜ from Iff.rfl, hmem]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.cases (fun h0 => False.elim (hyU₀ h0)) (fun j hj => ⟨j, hj⟩) i hi
      · rintro ⟨j, hj⟩
        exact ⟨j.succ, hj⟩
    have hih := ih Y' A' B' hA'inv hB'inv U' hU' hU'inv hB'
    have hpull_eq : ∀ (C : Closeds Y'.val.X.scheme) (hCinv : IsInvariant Y'.val (C : Set _))
        (D : Closeds Y.val.X.scheme) (hDinv : IsInvariant Y.val (D : Set _)),
        (C : Set Y'.val.X.scheme) = ι.hom.hom ⁻¹' (D : Set Y.val.X.scheme) →
        (D : Set Y.val.X.scheme) ⊆ (U₀ : Set Y.val.X.scheme)ᶜ →
        affineCls (closedAffine Y' C hCinv) = affineCls (closedAffine Y D hDinv) := by
      intro C hCinv D hDinv hCD hDU₀
      have hincC : IsClosedImmersion (closedInclusion Y'.val C hCinv).hom.hom :=
        closedInclusion_isClosedImmersion Y'.val C hCinv
      have hincD : IsClosedImmersion (closedInclusion Y.val D hDinv).hom.hom :=
        closedInclusion_isClosedImmersion Y.val D hDinv
      have hcomp_imm : IsImmersion (ι.comp (closedInclusion Y'.val C hCinv)).hom.hom := by
        change IsImmersion ((closedInclusion Y'.val C hCinv).hom.hom ≫ ι.hom.hom)
        infer_instance
      apply affineCls_iso
      apply immersionIso (ι.comp (closedInclusion Y'.val C hCinv)) (closedInclusion Y.val D hDinv)
      rw [closedInclusion_range]
      change Set.range (ι.hom.hom ∘ (closedInclusion Y'.val C hCinv).hom.hom) = (D : Set Y.val.X.scheme)
      rw [Set.range_comp, closedInclusion_range, hCD, Set.image_preimage_eq_inter_range, hι_range]
      exact Set.inter_eq_left.mpr hDU₀
    have h_sup' : affineCls (closedAffine Y' (A' ⊔ B') (hA'inv.union hB'inv)) =
        affineCls (closedAffine Y
          ⟨((A ⊔ B : Closeds Y.val.X.scheme) : Set Y.val.X.scheme) \ (U₀ : Set Y.val.X.scheme),
            (A ⊔ B).isClosed.sdiff U₀.isOpen⟩
          ((hAinv.union hBinv).sdiff hU₀inv)) := by
      apply hpull_eq
      · ext y
        have hy : ι.hom.hom y ∉ (U₀ : Set Y.val.X.scheme) := hι_range.subset ⟨y, rfl⟩
        change (ι.hom.hom y ∈ (A : Set Y.val.X.scheme) ∨ ι.hom.hom y ∈ (B : Set Y.val.X.scheme)) ↔
          (ι.hom.hom y ∈ (A : Set Y.val.X.scheme) ∨ ι.hom.hom y ∈ (B : Set Y.val.X.scheme)) ∧
            ι.hom.hom y ∉ (U₀ : Set Y.val.X.scheme)
        simp [hy]
      · exact fun x hx => hx.2
    have h_inf' : affineCls (closedAffine Y' (A' ⊓ B') (hA'inv.inter hB'inv)) =
        affineCls (closedAffine Y (A ⊓ B) (hAinv.inter hBinv)) := by
      apply hpull_eq
      · rfl
      · exact fun x hx => hBU₀ hx.2
    have h_A' : affineCls (closedAffine Y' A' hA'inv) =
        affineCls (closedAffine Y
          ⟨(A : Set Y.val.X.scheme) \ (U₀ : Set Y.val.X.scheme), A.isClosed.sdiff U₀.isOpen⟩
          (hAinv.sdiff hU₀inv)) := by
      apply hpull_eq
      · ext y
        have hy : ι.hom.hom y ∉ (U₀ : Set Y.val.X.scheme) := hι_range.subset ⟨y, rfl⟩
        change ι.hom.hom y ∈ (A : Set Y.val.X.scheme) ↔
          ι.hom.hom y ∈ (A : Set Y.val.X.scheme) ∧ ι.hom.hom y ∉ (U₀ : Set Y.val.X.scheme)
        simp [hy]
      · exact fun x hx => hx.2
    have h_B' : affineCls (closedAffine Y' B' hB'inv) = affineCls (closedAffine Y B hBinv) :=
      hpull_eq B' hB'inv B hBinv rfl hBU₀
    rw [h_sup', h_inf', h_A', h_B'] at hih
    rw [hsplit_sup, hsplit_A, hopen_eq]
    calc
      (affineCls (closedAffine Y
          ⟨((A ⊔ B : Closeds Y.val.X.scheme) : Set Y.val.X.scheme) \ (U₀ : Set Y.val.X.scheme),
            (A ⊔ B).isClosed.sdiff U₀.isOpen⟩ ((hAinv.union hBinv).sdiff hU₀inv)) +
        affineCls (closedInterAffineOpen Y A hAinv U₀ hU₀ hU₀inv)) +
        affineCls (closedAffine Y (A ⊓ B) (hAinv.inter hBinv))
          = (affineCls (closedAffine Y
                ⟨((A ⊔ B : Closeds Y.val.X.scheme) : Set Y.val.X.scheme) \ (U₀ : Set Y.val.X.scheme),
                  (A ⊔ B).isClosed.sdiff U₀.isOpen⟩ ((hAinv.union hBinv).sdiff hU₀inv)) +
              affineCls (closedAffine Y (A ⊓ B) (hAinv.inter hBinv))) +
              affineCls (closedInterAffineOpen Y A hAinv U₀ hU₀ hU₀inv) := by abel
      _ = (affineCls (closedAffine Y
              ⟨(A : Set Y.val.X.scheme) \ (U₀ : Set Y.val.X.scheme), A.isClosed.sdiff U₀.isOpen⟩
              (hAinv.sdiff hU₀inv)) +
            affineCls (closedAffine Y B hBinv)) +
            affineCls (closedInterAffineOpen Y A hAinv U₀ hU₀ hU₀inv) := by rw [hih]
      _ = (affineCls (closedAffine Y
              ⟨(A : Set Y.val.X.scheme) \ (U₀ : Set Y.val.X.scheme), A.isClosed.sdiff U₀.isOpen⟩
              (hAinv.sdiff hU₀inv)) +
            affineCls (closedInterAffineOpen Y A hAinv U₀ hU₀ hU₀inv)) +
            affineCls (closedAffine Y B hBinv) := by abel

/-- Closed union-intersection additivity in `RealForm.AffineK`: for any two conjugation-invariant
closed subsets `A, B` of an affine real form `Y`, `[A ∪ B] + [A ∩ B] = [A] + [B]`. -/
theorem affineCls_closed_union_inter (Y : AffineObject) (A B : Closeds Y.val.X.scheme)
    (hAinv : IsInvariant Y.val (A : Set Y.val.X.scheme))
    (hBinv : IsInvariant Y.val (B : Set Y.val.X.scheme)) :
    affineCls (closedAffine Y (A ⊔ B) (hAinv.union hBinv)) +
        affineCls (closedAffine Y (A ⊓ B) (hAinv.inter hBinv)) =
      affineCls (closedAffine Y A hAinv) + affineCls (closedAffine Y B hBinv) := by
  obtain ⟨n, U, hU, hUinv, hB⟩ :=
    finite_invariant_affine_open_cover_of_isOpen Y.val (B : Set Y.val.X.scheme)ᶜ
      B.isClosed.isOpen_compl hBinv.compl
  exact affineCls_closed_union_inter_aux n Y A B hAinv hBinv U hU hUinv hB

/-- The class in `RealForm.AffineK` assigned to a conjugation-invariant locally closed subset `S`
of an affine real form `Y`, defined as `[closure S] - [closure S \ S]`. -/
def affineSubsetValue (Y : AffineObject) (S : Set Y.val.X.scheme) : AffineK :=
  if h : IsLocallyClosed S ∧ IsInvariant Y.val S then
    affineCls (closedAffine Y (Closeds.closure S) h.2.closure) -
      affineCls (closedAffine Y
        ⟨closure S \ S, Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed h.1⟩
        (h.2.closure.sdiff h.2))
  else 0

theorem affineSubsetValue_of_locallyClosed (Y : AffineObject) (S : Set Y.val.X.scheme)
    (hS : IsLocallyClosed S) (hSinv : IsInvariant Y.val S) :
    affineSubsetValue Y S =
      affineCls (closedAffine Y (Closeds.closure S) hSinv.closure) -
        affineCls (closedAffine Y
          ⟨closure S \ S, Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed hS⟩
          (hSinv.closure.sdiff hSinv)) := by
  simp only [affineSubsetValue, hS, hSinv, and_self, ↓reduceDIte]

theorem affineSubsetValue_empty (Y : AffineObject) : affineSubsetValue Y ∅ = 0 := by
  rw [affineSubsetValue_of_locallyClosed Y ∅ isClosed_empty.isLocallyClosed (IsInvariant.empty Y.val)]
  have h1 : IsEmpty (closedAffine Y (Closeds.closure (∅ : Set Y.val.X.scheme))
      (IsInvariant.empty Y.val).closure).val.X.scheme :=
    ⟨fun x => by
      have hx := (closedInclusion_range Y.val (Closeds.closure (∅ : Set Y.val.X.scheme))
        (IsInvariant.empty Y.val).closure).subset ⟨x, rfl⟩
      simp at hx⟩
  have h2 : IsEmpty (closedAffine Y
      ⟨closure (∅ : Set Y.val.X.scheme) \ ∅,
        Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed
          isClosed_empty.isLocallyClosed⟩
      ((IsInvariant.empty Y.val).closure.sdiff (IsInvariant.empty Y.val))).val.X.scheme :=
    ⟨fun x => by
      have hx := (closedInclusion_range Y.val
        ⟨closure (∅ : Set Y.val.X.scheme) \ ∅,
          Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed
            isClosed_empty.isLocallyClosed⟩
        ((IsInvariant.empty Y.val).closure.sdiff (IsInvariant.empty Y.val))).subset ⟨x, rfl⟩
      simp at hx⟩
  rw [affineCls_empty _ h1, affineCls_empty _ h2, sub_self]

/-- Splitting `affineSubsetValue Y S` by the closed complement `Uᶜ` of a single conjugation-invariant
affine open `U`. -/
theorem affineSubsetValue_split_affineOpen (Y : AffineObject) (S : Set Y.val.X.scheme)
    (hS : IsLocallyClosed S) (hSinv : IsInvariant Y.val S)
    (U : Y.val.X.scheme.Opens) (hU : IsAffineOpen U)
    (hUinv : IsInvariant Y.val (U : Set Y.val.X.scheme)) :
    affineSubsetValue Y S =
      affineSubsetValue Y (S ∩ (U : Set Y.val.X.scheme)ᶜ) +
        affineSubsetValue Y (S ∩ (U : Set Y.val.X.scheme)) := by
  have hSc : IsLocallyClosed (S ∩ (U : Set Y.val.X.scheme)ᶜ) :=
    hS.inter U.isOpen.isClosed_compl.isLocallyClosed
  have hSc_inv : IsInvariant Y.val (S ∩ (U : Set Y.val.X.scheme)ᶜ) := hSinv.inter hUinv.compl
  have hSo : IsLocallyClosed (S ∩ (U : Set Y.val.X.scheme)) :=
    hS.inter U.isOpen.isLocallyClosed
  have hSo_inv : IsInvariant Y.val (S ∩ (U : Set Y.val.X.scheme)) := hSinv.inter hUinv
  let C : Closeds Y.val.X.scheme := Closeds.closure S
  have hCinv : IsInvariant Y.val (C : Set Y.val.X.scheme) := hSinv.closure
  let K : Closeds Y.val.X.scheme :=
    ⟨closure S \ S, Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed hS⟩
  have hKinv : IsInvariant Y.val (K : Set Y.val.X.scheme) := hCinv.sdiff hSinv
  let C₁ : Closeds Y.val.X.scheme := Closeds.closure (S ∩ (U : Set Y.val.X.scheme)ᶜ)
  have hC₁inv : IsInvariant Y.val (C₁ : Set Y.val.X.scheme) := hSc_inv.closure
  let K₁ : Closeds Y.val.X.scheme :=
    ⟨closure (S ∩ (U : Set Y.val.X.scheme)ᶜ) \ (S ∩ (U : Set Y.val.X.scheme)ᶜ),
      Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed hSc⟩
  have hK₁inv : IsInvariant Y.val (K₁ : Set Y.val.X.scheme) := hC₁inv.sdiff hSc_inv
  let C₂ : Closeds Y.val.X.scheme := Closeds.closure (S ∩ (U : Set Y.val.X.scheme))
  have hC₂inv : IsInvariant Y.val (C₂ : Set Y.val.X.scheme) := hSo_inv.closure
  let K₂ : Closeds Y.val.X.scheme :=
    ⟨closure (S ∩ (U : Set Y.val.X.scheme)) \ (S ∩ (U : Set Y.val.X.scheme)),
      Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed hSo⟩
  have hK₂inv : IsInvariant Y.val (K₂ : Set Y.val.X.scheme) := hC₂inv.sdiff hSo_inv
  let CUc : Closeds Y.val.X.scheme :=
    ⟨(C : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme), C.isClosed.sdiff U.isOpen⟩
  have hCUc_inv : IsInvariant Y.val (CUc : Set Y.val.X.scheme) := hCinv.sdiff hUinv
  let KUc : Closeds Y.val.X.scheme :=
    ⟨(K : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme), K.isClosed.sdiff U.isOpen⟩
  have hKUc_inv : IsInvariant Y.val (KUc : Set Y.val.X.scheme) := hKinv.sdiff hUinv
  have hC_split := affineCls_closed_split_affineOpen Y C hCinv U hU hUinv
  have hK_split := affineCls_closed_split_affineOpen Y K hKinv U hU hUinv
  have hC₂_split := affineCls_closed_split_affineOpen Y C₂ hC₂inv U hU hUinv
  have hK₂_split := affineCls_closed_split_affineOpen Y K₂ hK₂inv U hU hUinv
  have hC₁_sub : (C₁ : Set Y.val.X.scheme) ⊆ (CUc : Set Y.val.X.scheme) := by
    have hsub1 : closure (S ∩ (U : Set Y.val.X.scheme)ᶜ) ⊆ closure S :=
      closure_mono Set.inter_subset_left
    have hsub2 : closure (S ∩ (U : Set Y.val.X.scheme)ᶜ) ⊆ (U : Set Y.val.X.scheme)ᶜ :=
      closure_minimal Set.inter_subset_right U.isOpen.isClosed_compl
    exact fun x hx => ⟨hsub1 hx, hsub2 hx⟩
  have hsup1 : ((C₁ ⊔ KUc : Closeds Y.val.X.scheme) : Set Y.val.X.scheme) =
      (CUc : Set Y.val.X.scheme) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hC₁_sub hx
      · exact ⟨hx.1.1, hx.2⟩
    · rintro ⟨hxC, hxU⟩
      by_cases hxS : x ∈ S
      · exact Or.inl (subset_closure ⟨hxS, hxU⟩)
      · exact Or.inr ⟨⟨hxC, hxS⟩, hxU⟩
  have hinf1 : ((C₁ ⊓ KUc : Closeds Y.val.X.scheme) : Set Y.val.X.scheme) =
      (K₁ : Set Y.val.X.scheme) := by
    ext x
    constructor
    · rintro ⟨hxC₁, ⟨_, hxS⟩, _⟩
      exact ⟨hxC₁, fun h => hxS h.1⟩
    · rintro ⟨hxC₁, hxSU⟩
      have hxCU := hC₁_sub hxC₁
      refine ⟨hxC₁, ⟨hxCU.1, fun hxS => hxSU ⟨hxS, hxCU.2⟩⟩, hxCU.2⟩
  have hterm1 :
      affineCls (closedAffine Y CUc hCUc_inv) - affineCls (closedAffine Y KUc hKUc_inv) =
        affineCls (closedAffine Y C₁ hC₁inv) - affineCls (closedAffine Y K₁ hK₁inv) := by
    have hui := affineCls_closed_union_inter Y C₁ KUc hC₁inv hKUc_inv
    rw [affineCls_closed_congr Y (hC₁inv.union hKUc_inv) hCUc_inv hsup1,
      affineCls_closed_congr Y (hC₁inv.inter hKUc_inv) hK₁inv hinf1] at hui
    exact sub_eq_sub_iff_add_eq_add.mpr hui
  have hC₂K₂_diff :
      ((C₂ : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme)) =
        ((K₂ : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme)) := by
    ext x
    constructor
    · rintro ⟨hxC₂, hxU⟩
      exact ⟨⟨hxC₂, fun h => hxU h.2⟩, hxU⟩
    · rintro ⟨⟨hxC₂, _⟩, hxU⟩
      exact ⟨hxC₂, hxU⟩
  have hC₂_inter_U :
      (C₂ : Set Y.val.X.scheme) ∩ (U : Set Y.val.X.scheme) =
        (C : Set Y.val.X.scheme) ∩ (U : Set Y.val.X.scheme) := by
    apply Set.Subset.antisymm
    · exact Set.inter_subset_inter_left _ (closure_mono Set.inter_subset_left)
    · exact fun x hx => ⟨U.isOpen.closure_inter hx, hx.2⟩
  have hK₂_inter_U :
      (K₂ : Set Y.val.X.scheme) ∩ (U : Set Y.val.X.scheme) =
        (K : Set Y.val.X.scheme) ∩ (U : Set Y.val.X.scheme) := by
    ext x
    constructor
    · rintro ⟨⟨hxC₂, hxSU⟩, hxU⟩
      have hxC : x ∈ (C : Set Y.val.X.scheme) := (hC₂_inter_U.subset ⟨hxC₂, hxU⟩).1
      exact ⟨⟨hxC, fun hxS => hxSU ⟨hxS, hxU⟩⟩, hxU⟩
    · rintro ⟨⟨hxC, hxS⟩, hxU⟩
      have hxC₂ : x ∈ (C₂ : Set Y.val.X.scheme) := (hC₂_inter_U.superset ⟨hxC, hxU⟩).1
      exact ⟨⟨hxC₂, fun h => hxS h.1⟩, hxU⟩
  have hC₂_open_eq :
      affineCls (closedInterAffineOpen Y C₂ hC₂inv U hU hUinv) =
        affineCls (closedInterAffineOpen Y C hCinv U hU hUinv) := by
    have := closedInterAffineOpenInclusion_isImmersion Y C₂ hC₂inv U hU hUinv
    have := closedInterAffineOpenInclusion_isImmersion Y C hCinv U hU hUinv
    exact affineCls_iso (immersionIso
      (closedInterAffineOpenInclusion Y C₂ hC₂inv U hU hUinv)
      (closedInterAffineOpenInclusion Y C hCinv U hU hUinv)
      (by rw [closedInterAffineOpenInclusion_range, closedInterAffineOpenInclusion_range,
        hC₂_inter_U]))
  have hK₂_open_eq :
      affineCls (closedInterAffineOpen Y K₂ hK₂inv U hU hUinv) =
        affineCls (closedInterAffineOpen Y K hKinv U hU hUinv) := by
    have := closedInterAffineOpenInclusion_isImmersion Y K₂ hK₂inv U hU hUinv
    have := closedInterAffineOpenInclusion_isImmersion Y K hKinv U hU hUinv
    exact affineCls_iso (immersionIso
      (closedInterAffineOpenInclusion Y K₂ hK₂inv U hU hUinv)
      (closedInterAffineOpenInclusion Y K hKinv U hU hUinv)
      (by rw [closedInterAffineOpenInclusion_range, closedInterAffineOpenInclusion_range,
        hK₂_inter_U]))
  have hterm2 :
      affineCls (closedAffine Y C₂ hC₂inv) - affineCls (closedAffine Y K₂ hK₂inv) =
        affineCls (closedInterAffineOpen Y C hCinv U hU hUinv) -
          affineCls (closedInterAffineOpen Y K hKinv U hU hUinv) := by
    rw [hC₂_split, hK₂_split, hC₂_open_eq, hK₂_open_eq,
      affineCls_closed_congr Y (A := ⟨(C₂ : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme),
          C₂.isClosed.sdiff U.isOpen⟩)
        (B := ⟨(K₂ : Set Y.val.X.scheme) \ (U : Set Y.val.X.scheme), K₂.isClosed.sdiff U.isOpen⟩)
        (hC₂inv.sdiff hUinv) (hK₂inv.sdiff hUinv) hC₂K₂_diff]
    abel
  rw [affineSubsetValue_of_locallyClosed Y S hS hSinv,
    affineSubsetValue_of_locallyClosed Y (S ∩ (U : Set Y.val.X.scheme)ᶜ) hSc hSc_inv,
    affineSubsetValue_of_locallyClosed Y (S ∩ (U : Set Y.val.X.scheme)) hSo hSo_inv]
  change affineCls (closedAffine Y C hCinv) - affineCls (closedAffine Y K hKinv) =
    (affineCls (closedAffine Y C₁ hC₁inv) - affineCls (closedAffine Y K₁ hK₁inv)) +
      (affineCls (closedAffine Y C₂ hC₂inv) - affineCls (closedAffine Y K₂ hK₂inv))
  rw [← hterm1, hterm2, hC_split, hK_split]
  change (affineCls (closedAffine Y CUc hCUc_inv) +
        affineCls (closedInterAffineOpen Y C hCinv U hU hUinv)) -
      (affineCls (closedAffine Y KUc hKUc_inv) +
        affineCls (closedInterAffineOpen Y K hKinv U hU hUinv)) = _
  abel

/-- Induction splitting `affineSubsetValue Y S` by any conjugation-invariant closed subset `W`
whose complement is a union of `n` conjugation-invariant affine opens. -/
theorem affineSubsetValue_split_aux :
    ∀ (n : ℕ) (Y : AffineObject) (S : Set Y.val.X.scheme)
      (_ : IsLocallyClosed S) (_ : IsInvariant Y.val S)
      (W : Set Y.val.X.scheme) (U : Fin n → Y.val.X.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) →
      (∀ i, IsInvariant Y.val (U i : Set Y.val.X.scheme)) →
      Wᶜ = ⋃ i, (U i : Set Y.val.X.scheme) →
      affineSubsetValue Y S = affineSubsetValue Y (S ∩ W) + affineSubsetValue Y (S \ W) := by
  intro n
  induction n with
  | zero =>
    intro Y S _ _ W U _ _ hW
    have hWuniv : W = Set.univ := by
      have : Wᶜ = ∅ := by simpa using hW
      exact Set.compl_empty_iff.mp this
    rw [hWuniv, Set.inter_univ, Set.sdiff_univ, affineSubsetValue_empty, add_zero]
  | succ m ih =>
    intro Y S hS hSinv W U hU hUinv hW
    let U₀ := U 0
    let W₀ : Set Y.val.X.scheme := (U₀ : Set Y.val.X.scheme)ᶜ
    let W' : Set Y.val.X.scheme := (⋃ j : Fin m, (U j.succ : Set Y.val.X.scheme))ᶜ
    have hW_eq : W = W₀ ∩ W' := by
      ext x
      have h1 : x ∈ Wᶜ ↔ ∃ i : Fin (m + 1), x ∈ U i := by
        rw [hW, Set.mem_iUnion]
        rfl
      constructor
      · intro hxW
        have hnot : ¬∃ i : Fin (m + 1), x ∈ U i := fun h => h1.mpr h hxW
        exact ⟨fun hx0 => hnot ⟨0, hx0⟩, fun hx' => by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
          exact hnot ⟨j.succ, hj⟩⟩
      · rintro ⟨hx0, hx'⟩
        by_contra hxWc
        obtain ⟨i, hi⟩ := h1.mp hxWc
        refine Fin.cases (fun h0 => hx0 h0) (fun j hj => hx' (Set.mem_iUnion.mpr ⟨j, hj⟩)) i hi
    have hW_closed : IsClosed W := by
      rw [← isOpen_compl_iff, hW]
      exact isOpen_iUnion (fun i => (U i).isOpen)
    have hW_inv : IsInvariant Y.val W := by
      have hWc_inv : IsInvariant Y.val Wᶜ := by
        rw [hW]
        exact IsInvariant.iUnion hUinv
      simpa only [compl_compl] using hWc_inv.compl
    have hSW₀ : IsLocallyClosed (S ∩ W₀) := hS.inter U₀.isOpen.isClosed_compl.isLocallyClosed
    have hSW₀_inv : IsInvariant Y.val (S ∩ W₀) := hSinv.inter (hUinv 0).compl
    have hSdW : IsLocallyClosed (S \ W) := hS.inter hW_closed.isOpen_compl.isLocallyClosed
    have hSdW_inv : IsInvariant Y.val (S \ W) := hSinv.sdiff hW_inv
    have h1 := affineSubsetValue_split_affineOpen Y S hS hSinv U₀ (hU 0) (hUinv 0)
    have h2 := ih Y (S ∩ W₀) hSW₀ hSW₀_inv W' (fun j => U j.succ)
      (fun j => hU j.succ) (fun j => hUinv j.succ) (compl_compl _)
    have h3 := affineSubsetValue_split_affineOpen Y (S \ W) hSdW hSdW_inv U₀ (hU 0) (hUinv 0)
    have heq1 : (S ∩ W₀) ∩ W' = S ∩ W := by rw [hW_eq, Set.inter_assoc]
    have heq2 : (S \ W) ∩ W₀ = (S ∩ W₀) \ W' := by
      ext x
      rw [hW_eq]
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    have heq3 : (S \ W) ∩ (U₀ : Set Y.val.X.scheme) = S ∩ (U₀ : Set Y.val.X.scheme) := by
      ext x
      rw [hW_eq]
      simp only [Set.mem_inter_iff, Set.mem_sdiff, W₀, Set.mem_compl_iff]
      tauto
    rw [heq1] at h2
    rw [heq2, heq3] at h3
    rw [h1, h2, h3]
    abel

/-- Splitting `affineSubsetValue Y S` by any conjugation-invariant closed subset `W` of an affine
real form `Y`. -/
theorem affineSubsetValue_split (Y : AffineObject) (S W : Set Y.val.X.scheme)
    (hS : IsLocallyClosed S) (hSinv : IsInvariant Y.val S)
    (hW : IsClosed W) (hWinv : IsInvariant Y.val W) :
    affineSubsetValue Y S = affineSubsetValue Y (S ∩ W) + affineSubsetValue Y (S \ W) := by
  obtain ⟨n, U, hU, hUinv, hWc⟩ :=
    finite_invariant_affine_open_cover_of_isOpen Y.val Wᶜ hW.isOpen_compl hWinv.compl
  exact affineSubsetValue_split_aux n Y S hS hSinv W U hU hUinv hWc

/-- The `LocallyClosedScissorFunction` on an affine real form `Y` valued in `RealForm.AffineK`,
with conjugation-invariance as admissibility. -/
def affineScissorFunction (Y : AffineObject) :
    LocallyClosedScissorFunction Y.val.X.scheme AffineK where
  admissible := IsInvariant Y.val
  empty_admissible := IsInvariant.empty Y.val
  inter_admissible hS hT := hS.inter hT
  sdiff_admissible hS hT := hS.sdiff hT
  closure_admissible hS := hS.closure
  value := affineSubsetValue Y
  empty := affineSubsetValue_empty Y
  split S W hS hSinv hW hWinv := affineSubsetValue_split Y S W hS hSinv hW hWinv

/-- For an affine real form `A` equivariantly immersed in an affine real form `Y`, `affineCls A`
equals `affineSubsetValue Y (Set.range f.hom.hom)`. -/
theorem affineCls_eq_affineSubsetValue {Y A : AffineObject}
    (f : RealForm.Morphism A.val Y.val) [IsImmersion f.hom.hom] :
    affineCls A = affineSubsetValue Y (Set.range f.hom.hom) := by
  let S := Set.range f.hom.hom
  have hS : IsLocallyClosed S := f.hom.hom.isLocallyClosed_range
  have hSinv : IsInvariant Y.val S := IsInvariant.range_morphism f
  let C : Closeds Y.val.X.scheme := Closeds.closure S
  have hCinv : IsInvariant Y.val (C : Set Y.val.X.scheme) := hSinv.closure
  let K : Closeds Y.val.X.scheme :=
    ⟨closure S \ S, Variety.AffinePresentation.isClosed_closure_diff_of_isLocallyClosed hS⟩
  have hKinv : IsInvariant Y.val (K : Set Y.val.X.scheme) := hCinv.sdiff hSinv
  have hincC : IsClosedImmersion (closedInclusion Y.val C hCinv).hom.hom :=
    closedInclusion_isClosedImmersion Y.val C hCinv
  have hincK : IsClosedImmersion (closedInclusion Y.val K hKinv).hom.hom :=
    closedInclusion_isClosedImmersion Y.val K hKinv
  let i : RealForm.Morphism (closedObject Y.val K hKinv) (closedObject Y.val C hCinv) :=
    immersionLift (closedInclusion Y.val C hCinv) (closedInclusion Y.val K hKinv) (by
      rw [closedInclusion_range, closedInclusion_range]
      exact Set.sdiff_subset)
  let j : RealForm.Morphism A.val (closedObject Y.val C hCinv) :=
    immersionLift (closedInclusion Y.val C hCinv) f (by
      rw [closedInclusion_range]
      exact subset_closure)
  have hi_imm : IsImmersion i.hom.hom := immersionLift_isImmersion _ _ _
  have hj_imm : IsImmersion j.hom.hom := immersionLift_isImmersion _ _ _
  have hr_i : Set.range i.hom.hom =
      (closedInclusion Y.val C hCinv).hom.hom ⁻¹' (K : Set Y.val.X.scheme) := by
    rw [immersionLift_range, closedInclusion_range]
  have hr_j : Set.range j.hom.hom = (closedInclusion Y.val C hCinv).hom.hom ⁻¹' S := by
    rw [immersionLift_range]
  have hcomp : Set.range j.hom.hom = (Set.range i.hom.hom)ᶜ := by
    rw [hr_j, hr_i]
    ext x
    have hx : (closedInclusion Y.val C hCinv).hom.hom x ∈ closure S :=
      (closedInclusion_range Y.val C hCinv).subset ⟨x, rfl⟩
    change (closedInclusion Y.val C hCinv).hom.hom x ∈ S ↔
      ¬((closedInclusion Y.val C hCinv).hom.hom x ∈ closure S ∧
        (closedInclusion Y.val C hCinv).hom.hom x ∉ S)
    exact ⟨fun h h' => h'.2 h, fun h => by_contra fun hn => h ⟨hx, hn⟩⟩
  have hi_cl : IsClosedImmersion i.hom.hom :=
    immersion_closed_of_range i
      (by rw [hr_i]; exact K.isClosed.preimage (closedInclusion Y.val C hCinv).hom.hom.continuous)
  have hj_op : IsOpenImmersion j.hom.hom :=
    immersion_open_of_range j (by
      rw [hcomp]
      exact i.hom.hom.isClosedEmbedding.isClosed_range.isOpen_compl)
  have hsc : affineCls (closedAffine Y C hCinv) = affineCls (closedAffine Y K hKinv) + affineCls A :=
    affineCls_scissor (X := closedAffine Y C hCinv) (Y := closedAffine Y K hKinv) (Z := A)
      ⟨i, j, hi_cl, hj_op, hcomp⟩
  rw [affineSubsetValue_of_locallyClosed Y S hS hSinv]
  exact eq_sub_of_add_eq' hsc.symm

/-- Additivity of `affineCls` for an affine real form `Y` partitioned into finitely many affine
equivariantly immersed subvarieties. -/
theorem affineCls_finite_immersed_partition (Y : AffineObject) {ι : Type*} [Fintype ι]
    (A : ι → AffineObject) (f : ∀ i, RealForm.Morphism (A i).val Y.val)
    [∀ i, IsImmersion (f i).hom.hom]
    (hpart : ∀ x : Y.val.X.scheme, ∃! i, x ∈ Set.range (f i).hom.hom) :
    affineCls Y = ∑ i, affineCls (A i) := by
  have huniv : affineCls Y = affineSubsetValue Y Set.univ := by
    have : IsImmersion (RealForm.Morphism.id Y.val).hom.hom :=
      inferInstanceAs (IsImmersion (𝟙 Y.val.X.scheme))
    have hr : Set.range (RealForm.Morphism.id Y.val).hom.hom = Set.univ := by
      change Set.range (id : Y.val.X.scheme → Y.val.X.scheme) = Set.univ
      exact Set.range_id
    rw [← hr]
    exact affineCls_eq_affineSubsetValue (Y := Y) (A := Y) (RealForm.Morphism.id Y.val)
  have hsum : affineSubsetValue Y Set.univ =
      ∑ i : ι, affineSubsetValue Y (Set.range (f i).hom.hom) :=
    finite_locallyClosed_scissor_partition (affineScissorFunction Y) Finset.univ Set.univ
      (fun i => Set.range (f i).hom.hom) isClosed_univ.isLocallyClosed (IsInvariant.univ Y.val)
      (fun i _ => (f i).hom.hom.isLocallyClosed_range)
      (fun i _ => IsInvariant.range_morphism (f i))
      (fun _ _ => Set.subset_univ _)
      (by
        intro i _ j _ hne
        apply Set.disjoint_left.mpr
        intro x hxi hxj
        obtain ⟨l, _, huniq⟩ := hpart x
        exact hne ((huniq i hxi).trans (huniq j hxj).symm))
      (fun x _ => let ⟨i, hi, _⟩ := hpart x; ⟨i, Finset.mem_univ i, hi⟩)
  rw [huniv, hsum]
  apply Finset.sum_congr rfl
  intro i _
  exact (affineCls_eq_affineSubsetValue (f i)).symm

end RealFormRing

/-! ### Existence, independence, and invariant affine-generator presentation of `RealForm.K` -/

section MainResults

/-- The sum of the `RealForm.K`-classes of the pieces of an `AffinePresentation`. -/
def AffinePresentation.value {X : Object} (c : AffinePresentation X) : K :=
  c.presentation.value

/-- The sum of the `RealForm.AffineK`-classes of the pieces of an `AffinePresentation`. -/
def AffinePresentation.affineValue {X : Object} (c : AffinePresentation X) : AffineK :=
  letI := c.presentation.finite
  ∑ i, affineCls ⟨c.presentation.piece i, c.affine i⟩

/-- The trivial one-piece `AffinePresentation` of an affine real form. -/
def AffinePresentation.trivial (X : Object) [IsAffine X.X.scheme] : AffinePresentation X where
  presentation :=
    { index := PUnit
      finite := inferInstance
      piece := fun _ => X
      inclusion := fun _ => Morphism.id X
      immersion := fun _ => inferInstanceAs (IsImmersion (𝟙 X.X.scheme))
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simp only [Set.mem_univ, true_iff, Morphism.id_hom]
        exact ⟨PUnit.unit, Set.mem_range.mpr ⟨x, rfl⟩,
          fun y _ => Subsingleton.elim y PUnit.unit⟩ }
  affine := fun _ => inferInstance

/-- Every real form admits a finite partition into conjugation-invariant locally closed affine
subvarieties. -/
theorem finite_invariant_affine_presentation (X : Object) : Nonempty (AffinePresentation X) := by
  obtain ⟨n, U, hU, hUinv, hcov⟩ := finite_invariant_affine_open_cover X
  choose Y f hf hAff hR using fun i : Fin n =>
    RealFormRing.affine_invariant_closed_piece X (U i) (hU i) (orderedOpenPiece U i)
      (fun _ hz => hz.1) (orderedOpenPiece_closed U i)
      (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv i)
  refine ⟨⟨{
    index := Fin n
    finite := inferInstance
    piece := Y
    inclusion := f
    immersion := hf
    contained := fun _ => Set.subset_univ _
    partition := fun x => by
      simpa only [hR, Set.mem_univ, true_iff] using orderedOpenPiece_unique U hcov x }, hAff⟩⟩

/-- A chosen finite invariant affine presentation of a real form `X`. -/
def defaultAffinePresentation (X : Object) : AffinePresentation X :=
  Classical.choice (finite_invariant_affine_presentation X)

/-- The `RealForm.K`-value of any `AffinePresentation X` equals `cls X`. -/
theorem AffinePresentation.value_eq_cls {X : Object} (c : AffinePresentation X) :
    c.value = cls X :=
  c.presentation.value_eq_cls

/-- Independence of the `RealForm.K`-value of an `AffinePresentation X`. -/
theorem AffinePresentation.value_independent {X : Object} (c d : AffinePresentation X) :
    c.value = d.value :=
  c.presentation.value_independent d.presentation

/-- The common refinement of two `AffinePresentation`s of `X` is again an `AffinePresentation`
of `X`. -/
def AffinePresentation.commonRefinement {X : Object}
    (c d : AffinePresentation X) : AffinePresentation X := by
  letI := c.presentation.finite
  letI := d.presentation.finite
  have := c.presentation.immersion
  have := d.presentation.immersion
  have hAffC := c.affine
  have hAffD := d.affine
  refine
    { presentation :=
        { index := c.presentation.index × d.presentation.index
          finite := inferInstance
          piece := fun p =>
            commonImmersionObject (c.presentation.inclusion p.1) (d.presentation.inclusion p.2)
          inclusion := fun p =>
            (c.presentation.inclusion p.1).comp
              (commonImmersionLeft (c.presentation.inclusion p.1) (d.presentation.inclusion p.2))
          immersion := fun p => by
            have := commonImmersionLeft_isImmersion
              (c.presentation.inclusion p.1) (d.presentation.inclusion p.2)
            change IsImmersion
              ((commonImmersionLeft _ _).hom.hom ≫ (c.presentation.inclusion p.1).hom.hom)
            infer_instance
          contained := fun _ => Set.subset_univ _
          partition := fun x => by
            simp only [Set.mem_univ, true_iff]
            obtain ⟨i, hi, huniq_i⟩ := (c.presentation.partition x).mp (Set.mem_univ x)
            obtain ⟨j, hj, huniq_j⟩ := (d.presentation.partition x).mp (Set.mem_univ x)
            have hrange (p : c.presentation.index × d.presentation.index) :
                x ∈ Set.range ((c.presentation.inclusion p.1).comp
                    (commonImmersionLeft (c.presentation.inclusion p.1)
                      (d.presentation.inclusion p.2))).hom.hom ↔
                  x ∈ Set.range (c.presentation.inclusion p.1).hom.hom ∧
                    x ∈ Set.range (d.presentation.inclusion p.2).hom.hom := by
              change x ∈ Set.range ((c.presentation.inclusion p.1).hom.hom ∘
                (commonImmersionLeft (c.presentation.inclusion p.1)
                  (d.presentation.inclusion p.2)).hom.hom) ↔ _
              rw [Set.range_comp, commonImmersionLeft_range, Set.image_preimage_eq_inter_range,
                Set.inter_comm]
              rfl
            refine ⟨(i, j), (hrange (i, j)).mpr ⟨hi, hj⟩, ?_⟩
            rintro ⟨i', j'⟩ hp'
            obtain ⟨hi', hj'⟩ := (hrange (i', j')).mp hp'
            exact Prod.ext (huniq_i i' hi') (huniq_j j' hj') }
      affine := fun p =>
        commonImmersionObject_isAffine
          (c.presentation.inclusion p.1) (d.presentation.inclusion p.2) }

/-- Push forward an `AffinePresentation X` along an equivariant isomorphism `e : Iso X Y`. -/
def AffinePresentation.ofIso {X Y : Object} (c : AffinePresentation X) (e : Iso X Y) :
    AffinePresentation Y where
  presentation :=
    { index := c.presentation.index
      finite := c.presentation.finite
      piece := c.presentation.piece
      inclusion := fun i => e.toMorphism.comp (c.presentation.inclusion i)
      immersion := fun i => by
        have := c.presentation.immersion i
        change IsImmersion ((c.presentation.inclusion i).hom.hom ≫ e.iso.hom)
        infer_instance
      contained := fun _ => Set.subset_univ _
      partition := fun y => by
        simp only [Set.mem_univ, true_iff]
        have hrange (i : c.presentation.index) :
            y ∈ Set.range (e.toMorphism.comp (c.presentation.inclusion i)).hom.hom ↔
              e.iso.inv y ∈ Set.range (c.presentation.inclusion i).hom.hom := by
          constructor
          · rintro ⟨z, hz⟩
            refine ⟨z, ?_⟩
            have h1 := congrArg e.iso.inv hz
            change e.iso.inv (e.iso.hom ((c.presentation.inclusion i).hom.hom z)) = e.iso.inv y at h1
            have h2 : e.iso.inv (e.iso.hom ((c.presentation.inclusion i).hom.hom z)) =
                (c.presentation.inclusion i).hom.hom z :=
              (Scheme.homeoOfIso e.iso).symm_apply_apply _
            exact h2.symm.trans h1
          · rintro ⟨z, hz⟩
            refine ⟨z, ?_⟩
            change e.iso.hom ((c.presentation.inclusion i).hom.hom z) = y
            rw [hz]
            exact (Scheme.homeoOfIso e.iso).apply_symm_apply y
        obtain ⟨i, hi, huniq⟩ := (c.presentation.partition (e.iso.inv y)).mp (Set.mem_univ _)
        exact ⟨i, (hrange i).mpr hi, fun j hj => huniq j ((hrange j).mp hj)⟩ }
  affine := c.affine

/-- The product of two `AffinePresentation`s is an `AffinePresentation` of the reduced real
product. -/
def AffinePresentation.product {X Y : Object}
    (c : AffinePresentation X) (d : AffinePresentation Y) :
    AffinePresentation (RealForm.product X Y) := by
  letI := c.presentation.finite
  letI := d.presentation.finite
  have := c.presentation.immersion
  have := d.presentation.immersion
  have := c.affine
  have := d.affine
  exact
    { presentation :=
        { index := c.presentation.index × d.presentation.index
          finite := inferInstance
          piece := fun p => RealForm.product (c.presentation.piece p.1) (d.presentation.piece p.2)
          inclusion := fun p =>
            productMap (c.presentation.inclusion p.1) (d.presentation.inclusion p.2)
          immersion := fun p => productMap_immersion _ _
          contained := fun _ => Set.subset_univ _
          partition := fun z => by
            simp only [Set.mem_univ, true_iff]
            obtain ⟨i, hi, huniq_i⟩ :=
              (c.presentation.partition ((productFst X Y).hom.hom z)).mp (Set.mem_univ _)
            obtain ⟨j, hj, huniq_j⟩ :=
              (d.presentation.partition ((productSnd X Y).hom.hom z)).mp (Set.mem_univ _)
            refine ⟨(i, j), by dsimp only; rw [productMap_range]; exact ⟨hi, hj⟩, ?_⟩
            rintro ⟨i', j'⟩ hz'
            rw [productMap_range] at hz'
            exact Prod.ext (huniq_i i' hz'.1) (huniq_j j' hz'.2) }
      affine := fun p =>
        product_isAffine (c.presentation.piece p.1) (d.presentation.piece p.2) }

/-- Combine `AffinePresentation`s of `Y` and `Z` along an equivariant closed-open decomposition
of `X`. -/
def AffinePresentation.ofClosedOpen {X Y Z : Object}
    (i : Morphism Y X) (j : Morphism Z X)
    [IsClosedImmersion i.hom.hom] [IsOpenImmersion j.hom.hom]
    (hcomp : Set.range j.hom.hom = (Set.range i.hom.hom)ᶜ)
    (cY : AffinePresentation Y) (cZ : AffinePresentation Z) :
    AffinePresentation X := by
  letI := cY.presentation.finite
  letI := cZ.presentation.finite
  have := cY.presentation.immersion
  have := cZ.presentation.immersion
  exact
    { presentation :=
        { index := cY.presentation.index ⊕ cZ.presentation.index
          finite := inferInstance
          piece := Sum.elim cY.presentation.piece cZ.presentation.piece
          inclusion := fun a => match a with
            | Sum.inl b => i.comp (cY.presentation.inclusion b)
            | Sum.inr c => j.comp (cZ.presentation.inclusion c)
          immersion := fun a => match a with
            | Sum.inl b => by
                change IsImmersion ((cY.presentation.inclusion b).hom.hom ≫ i.hom.hom)
                infer_instance
            | Sum.inr c => by
                change IsImmersion ((cZ.presentation.inclusion c).hom.hom ≫ j.hom.hom)
                infer_instance
          contained := fun _ => Set.subset_univ _
          partition := fun x => by
            simp only [Set.mem_univ, true_iff]
            by_cases hx : x ∈ Set.range i.hom.hom
            · obtain ⟨y, rfl⟩ := hx
              obtain ⟨b, hb, huniq⟩ := (cY.presentation.partition y).mp (Set.mem_univ y)
              refine ⟨Sum.inl b, ?_, ?_⟩
              · obtain ⟨w, hw⟩ := hb
                refine ⟨w, ?_⟩
                change i.hom.hom ((cY.presentation.inclusion b).hom.hom w) = i.hom.hom y
                rw [hw]
              · rintro (b' | c') ⟨w, hw⟩
                · have hwy : (cY.presentation.inclusion b').hom.hom w = y :=
                    i.hom.hom.isEmbedding.injective hw
                  exact congrArg Sum.inl (huniq b' ⟨w, hwy⟩)
                · have hmemj : i.hom.hom y ∈ Set.range j.hom.hom :=
                    ⟨(cZ.presentation.inclusion c').hom.hom w, hw⟩
                  rw [hcomp] at hmemj
                  exact False.elim (hmemj ⟨y, rfl⟩)
            · have hxj : x ∈ Set.range j.hom.hom := by rw [hcomp]; exact hx
              obtain ⟨z, rfl⟩ := hxj
              obtain ⟨c, hc, huniq⟩ := (cZ.presentation.partition z).mp (Set.mem_univ z)
              refine ⟨Sum.inr c, ?_, ?_⟩
              · obtain ⟨w, hw⟩ := hc
                refine ⟨w, ?_⟩
                change j.hom.hom ((cZ.presentation.inclusion c).hom.hom w) = j.hom.hom z
                rw [hw]
              · rintro (b' | c') ⟨w, hw⟩
                · exact False.elim (hx ⟨(cY.presentation.inclusion b').hom.hom w, hw⟩)
                · have hwz : (cZ.presentation.inclusion c').hom.hom w = z :=
                    j.hom.hom.isEmbedding.injective hw
                  exact congrArg Sum.inr (huniq c' ⟨w, hwz⟩) }
      affine := fun a => match a with
        | Sum.inl b => cY.affine b
        | Sum.inr c => cZ.affine c }

/-! #### Generation of `RealForm.KPlus` and `RealForm.K` by affine real forms -/

/-- Every real form class in `RealForm.KPlus` is a finite sum of classes of affine real forms. -/
theorem clsPlus_eq_sum_affine (X : Object) :
    ∃ (n : ℕ) (A : Fin n → Object),
      (∀ i, IsAffine (A i).X.scheme) ∧ clsPlus X = ∑ i, clsPlus (A i) := by
  obtain ⟨n, U, hU, hUinv, hcov⟩ := finite_invariant_affine_open_cover X
  choose A f hf hAff hR using fun i : Fin n =>
    RealFormRing.affine_invariant_closed_piece X (U i) (hU i) (orderedOpenPiece U i)
      (fun _ hz => hz.1) (orderedOpenPiece_closed U i)
      (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv i)
  refine ⟨n, A, hAff, ?_⟩
  have htop : clsPlus X = clsPlus (closedObject X ⊤ (IsInvariant.univ X)) := by
    have := closedInclusion_isClosedImmersion X ⊤ (IsInvariant.univ X)
    have : IsImmersion (Morphism.id X).hom.hom := inferInstanceAs (IsImmersion (𝟙 X.X.scheme))
    exact clsPlus_immersed_eq (Morphism.id X) (closedInclusion X ⊤ (IsInvariant.univ X))
      (by rw [closedInclusion_range]; exact Set.range_id)
  rw [htop, RealFormRing.clsPlus_orderedOpenCover_aux n X ⊤ (IsInvariant.univ X) U hUinv
    (fun x _ => hcov x)]
  apply Finset.sum_congr rfl
  intro i _
  have := hf i
  have := locallyClosedInclusion_isImmersion X _
    ((⊤ : Closeds X.X.scheme).isClosed.isLocallyClosed.inter
      (Variety.AffinePresentation.orderedOpenPiece_isLocallyClosed U i))
    ((IsInvariant.univ X).inter (orderedOpenPiece_invariant U X.real.sigma.asIso.hom hUinv i))
  exact clsPlus_immersed_eq _ (f i) (by
    rw [locallyClosedInclusion_range, hR i]
    exact Set.univ_inter _)

/-- Every real form class in `RealForm.K` is a finite sum of classes of affine real forms. -/
theorem cls_eq_sum_affine (X : Object) :
    ∃ (n : ℕ) (A : Fin n → Object),
      (∀ i, IsAffine (A i).X.scheme) ∧ cls X = ∑ i, cls (A i) := by
  obtain ⟨n, A, hAff, hsum⟩ := clsPlus_eq_sum_affine X
  refine ⟨n, A, hAff, ?_⟩
  have := congrArg completionHom hsum
  simpa only [completionHom_clsPlus, map_sum] using this

/-- Two semiring homomorphisms out of `RealForm.KPlus` agree as soon as they agree on all affine
real forms. -/
theorem homPlus_ext_affine {R : Type*} [CommSemiring R] {F G : KPlus →+* R}
    (h : ∀ X : Object, IsAffine X.X.scheme → F (clsPlus X) = G (clsPlus X)) : F = G := by
  apply homPlus_ext
  intro X
  obtain ⟨n, A, hAff, hsum⟩ := clsPlus_eq_sum_affine X
  rw [hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h (A i) (hAff i))

/-- Two ring homomorphisms out of `RealForm.K` agree as soon as they agree on all affine real
forms. -/
theorem hom_ext_affine {R : Type*} [CommRing R] {F G : K →+* R}
    (h : ∀ X : Object, IsAffine X.X.scheme → F (cls X) = G (cls X)) : F = G := by
  apply hom_ext
  intro X
  obtain ⟨n, A, hAff, hsum⟩ := cls_eq_sum_affine X
  rw [hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h (A i) (hAff i))

/-- Every element of `RealForm.KPlus` is a finite sum of classes of affine real forms. -/
theorem exists_eq_sum_affine_KPlus (a : KPlus) :
    ∃ (n : ℕ) (A : Fin n → Object),
      (∀ i, IsAffine (A i).X.scheme) ∧ a = ∑ i, clsPlus (A i) := by
  obtain ⟨p, rfl⟩ := (PositiveGrothendieck.congruence presentation).mk'_surjective a
  induction p using MvPolynomial.induction_on with
  | C m =>
    refine ⟨m, fun _ => pointObject, fun _ => pointObject_isAffine, ?_⟩
    have hm : MvPolynomial.C m = (m : MvPolynomial Object ℕ) := map_natCast MvPolynomial.C m
    change PositiveGrothendieck.quotientHom presentation (MvPolynomial.C m) = _
    rw [hm, map_natCast]
    simp [clsPlus_pointObject]
  | add p q ihp ihq =>
    obtain ⟨n₁, A₁, hA₁, hp⟩ := ihp
    obtain ⟨n₂, A₂, hA₂, hq⟩ := ihq
    refine ⟨n₁ + n₂, Fin.append A₁ A₂, fun i => ?_, ?_⟩
    · exact Fin.addCases (fun j => by simpa only [Fin.append_left] using hA₁ j)
        (fun j => by simpa only [Fin.append_right] using hA₂ j) i
    · rw [map_add, hp, hq, Fin.sum_univ_add]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
      · simp [Fin.append_left]
      · simp [Fin.append_right]
  | mul_X p X ihp =>
    obtain ⟨n₁, A₁, hA₁, hp⟩ := ihp
    obtain ⟨n₂, A₂, hA₂, hX⟩ := clsPlus_eq_sum_affine X
    let e : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
    refine ⟨n₁ * n₂, fun t => RealForm.product (A₁ (e t).1) (A₂ (e t).2),
      fun t => @product_isAffine _ _ (hA₁ (e t).1) (hA₂ (e t).2), ?_⟩
    rw [map_mul, hp]
    change (∑ i, clsPlus (A₁ i)) * clsPlus X = _
    rw [hX, Finset.sum_mul_sum]
    calc
      ∑ i : Fin n₁, ∑ j : Fin n₂, clsPlus (A₁ i) * clsPlus (A₂ j)
          = ∑ q : Fin n₁ × Fin n₂, clsPlus (RealForm.product (A₁ q.1) (A₂ q.2)) := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact (clsPlus_product (A₁ i) (A₂ j)).symm
      _ = ∑ t : Fin (n₁ * n₂), clsPlus (RealForm.product (A₁ (e t).1) (A₂ (e t).2)) :=
            (Equiv.sum_comp e _).symm

/-- The classes of affine real forms generate `RealForm.K` as an additive group. -/
theorem addSubgroup_closure_affine_eq_top :
    AddSubgroup.closure {z : K | ∃ X : Object, IsAffine X.X.scheme ∧ z = cls X} = ⊤ := by
  let H : AddSubgroup K :=
    AddSubgroup.closure {z : K | ∃ X : Object, IsAffine X.X.scheme ∧ z = cls X}
  have hof : ∀ a : KPlus, completionHom a ∈ H := fun a => by
    obtain ⟨n, A, hA, rfl⟩ := exists_eq_sum_affine_KPlus a
    rw [map_sum]
    exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨A i, hA i, rfl⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  exact H.sub_mem (hof a) (hof b)

/-- The classes of affine real forms generate `RealForm.K` as a ring. -/
theorem subring_closure_affine_eq_top :
    Subring.closure {z : K | ∃ X : Object, IsAffine X.X.scheme ∧ z = cls X} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hle :
      AddSubgroup.closure {z : K | ∃ X : Object, IsAffine X.X.scheme ∧ z = cls X} ≤
        (Subring.closure {z : K | ∃ X : Object, IsAffine X.X.scheme ∧ z = cls X}).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    exact Subring.subset_closure
  have hz : z ∈ AddSubgroup.closure {z : K | ∃ X : Object, IsAffine X.X.scheme ∧ z = cls X} := by
    rw [addSubgroup_closure_affine_eq_top]
    trivial
  exact hle hz

/-! #### Independence of `AffinePresentation.affineValue` and `RealForm.affineRingEquiv` -/

/-- Any two finite invariant affine presentations of a real form `X` have the same sum of classes
already in `RealForm.AffineK`. -/
theorem AffinePresentation.affineValue_independent {X : Object}
    (c d : AffinePresentation X) : c.affineValue = d.affineValue := by
  let _ := c.presentation.finite
  let _ := d.presentation.finite
  have := c.presentation.immersion
  have := d.presentation.immersion
  have := c.affine
  have := d.affine
  let P : c.presentation.index → d.presentation.index → AffineObject := fun i j =>
    ⟨commonImmersionObject (c.presentation.inclusion i) (d.presentation.inclusion j),
      commonImmersionObject_isAffine (c.presentation.inclusion i) (d.presentation.inclusion j)⟩
  have hc (i : c.presentation.index) :
      affineCls ⟨c.presentation.piece i, c.affine i⟩ = ∑ j, affineCls (P i j) := by
    have : ∀ j, IsImmersion
        (commonImmersionLeft (c.presentation.inclusion i) (d.presentation.inclusion j)).hom.hom :=
      fun j => commonImmersionLeft_isImmersion _ _
    apply RealFormRing.affineCls_finite_immersed_partition
      ⟨c.presentation.piece i, c.affine i⟩ (P i)
      (fun j => commonImmersionLeft (c.presentation.inclusion i) (d.presentation.inclusion j))
    intro x
    obtain ⟨j, hj, huniq⟩ :=
      (d.presentation.partition ((c.presentation.inclusion i).hom.hom x)).mp (Set.mem_univ _)
    have he (l : d.presentation.index) :
        x ∈ Set.range (commonImmersionLeft (c.presentation.inclusion i)
            (d.presentation.inclusion l)).hom.hom ↔
          (c.presentation.inclusion i).hom.hom x ∈ Set.range (d.presentation.inclusion l).hom.hom := by
      rw [commonImmersionLeft_range]
      rfl
    exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩
  have hd (j : d.presentation.index) :
      affineCls ⟨d.presentation.piece j, d.affine j⟩ = ∑ i, affineCls (P i j) := by
    have : ∀ i, IsImmersion
        (commonImmersionRight (c.presentation.inclusion i) (d.presentation.inclusion j)).hom.hom :=
      fun i => commonImmersionRight_isImmersion _ _
    apply RealFormRing.affineCls_finite_immersed_partition
      ⟨d.presentation.piece j, d.affine j⟩ (fun i => P i j)
      (fun i => commonImmersionRight (c.presentation.inclusion i) (d.presentation.inclusion j))
    intro y
    obtain ⟨i, hi, huniq⟩ :=
      (c.presentation.partition ((d.presentation.inclusion j).hom.hom y)).mp (Set.mem_univ _)
    have he (l : c.presentation.index) :
        y ∈ Set.range (commonImmersionRight (c.presentation.inclusion l)
            (d.presentation.inclusion j)).hom.hom ↔
          (d.presentation.inclusion j).hom.hom y ∈ Set.range (c.presentation.inclusion l).hom.hom := by
      rw [commonImmersionRight_range]
      rfl
    exact ⟨i, (he i).mpr hi, fun l hl => huniq l ((he l).mp hl)⟩
  change (∑ i, affineCls ⟨c.presentation.piece i, c.affine i⟩) =
    ∑ j, affineCls ⟨d.presentation.piece j, d.affine j⟩
  simp_rw [hc, hd]
  exact Finset.sum_comm

/-- The inverse ring homomorphism `RealForm.K →+* RealForm.AffineK`, sending each real form class
`[X]` to the sum of the affine classes of any finite invariant affine presentation of `X`. -/
def toAffineK : K →+* AffineK :=
  lift
    { toFun := fun X => (defaultAffinePresentation X).affineValue
      iso := fun {X Y} e => by
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation Y)
          ((defaultAffinePresentation X).ofIso e)]
        rfl
      empty := by
        have := emptyObject_isAffine
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation emptyObject)
          (AffinePresentation.trivial emptyObject)]
        change ∑ _ : PUnit, affineCls affineEmptyObject = 0
        simp
      unit := by
        have := pointObject_isAffine
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation pointObject)
          (AffinePresentation.trivial pointObject)]
        change ∑ _ : PUnit, affineCls affinePointObject = 1
        simp
      product := fun X Y => by
        let c := defaultAffinePresentation X
        let d := defaultAffinePresentation Y
        let _ := c.presentation.finite
        let _ := d.presentation.finite
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation (product X Y))
          (c.product d)]
        change ∑ p : c.presentation.index × d.presentation.index,
            affineCls (affineProduct ⟨c.presentation.piece p.1, c.affine p.1⟩
              ⟨d.presentation.piece p.2, d.affine p.2⟩) =
          (∑ i, affineCls ⟨c.presentation.piece i, c.affine i⟩) *
            (∑ j, affineCls ⟨d.presentation.piece j, d.affine j⟩)
        simp_rw [affineCls_product]
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      scissor := fun {X Y Z} h => by
        obtain ⟨i, j, hi, hj, hcomp⟩ := h
        let cY := defaultAffinePresentation Y
        let cZ := defaultAffinePresentation Z
        let _ := cY.presentation.finite
        let _ := cZ.presentation.finite
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation X)
          (AffinePresentation.ofClosedOpen i j hcomp cY cZ)]
        change ∑ a : cY.presentation.index ⊕ cZ.presentation.index, _ = _
        rw [Fintype.sum_sum_type]
        rfl }

/-- For any finite invariant affine presentation `c` of `X`, `toAffineK (cls X) = c.affineValue`. -/
theorem toAffineK_cls_eq_affineValue {X : Object} (c : AffinePresentation X) :
    toAffineK (cls X) = c.affineValue := by
  rw [toAffineK, lift_cls]
  exact AffinePresentation.affineValue_independent _ c

@[simp]
theorem toAffineK_cls_affine (X : AffineObject) :
    toAffineK (cls X.val) = affineCls X := by
  have := X.property
  rw [toAffineK_cls_eq_affineValue (AffinePresentation.trivial X.val)]
  change ∑ _ : PUnit, affineCls X = affineCls X
  simp

/-- The Grothendieck ring `RealForm.AffineK` presented by affine real forms with affine equivariant
closed-open scissors is canonically isomorphic to `RealForm.K` (`K^c Var_ℂ`). -/
def affineRingEquiv : AffineK ≃+* K where
  toFun := ofAffineK
  invFun := toAffineK
  left_inv x := by
    have hcomp : toAffineK.comp ofAffineK = RingHom.id AffineK := by
      apply affineHom_ext
      intro X
      simp
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    have hcomp : ofAffineK.comp toAffineK = RingHom.id K := by
      apply hom_ext_affine
      intro X hX
      have h := toAffineK_cls_affine ⟨X, hX⟩
      simp [h]
    exact DFunLike.congr_fun hcomp x
  map_mul' := ofAffineK.map_mul
  map_add' := ofAffineK.map_add

@[simp]
theorem affineRingEquiv_affineCls (X : AffineObject) :
    affineRingEquiv (affineCls X) = cls X.val :=
  ofAffineK_affineCls X

theorem affineRingEquiv_symm_cls {X : Object} (c : AffinePresentation X) :
    affineRingEquiv.symm (cls X) = c.affineValue :=
  toAffineK_cls_eq_affineValue c

end MainResults

end RealForm

/-! ### Paper-level Grothendieck ring abbreviation -/

/-- The Grothendieck ring `K^c Var_ℂ` of `RealForm.Object` (complex varieties equipped with an
algebraic real structure and affine-orbit neighborhoods), matching `K^c Var_ℂ` in Section 3.2.

Difference from the paper's wording: `RealForm.Object` uses reduced separated finite-type schemes
with an algebraic involution covering `specConj` and affine-orbit neighborhoods, rather than
restricting to quasi-projective varieties at the definition level. -/
abbrev KcVarC := RealForm.K

end MotivicMilnor.Section3
