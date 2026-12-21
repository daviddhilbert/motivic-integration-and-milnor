import MilnorSection3.Variety.DihedralProducts
import MilnorSection3.Variety.DihedralImmersions
import HilbertMathlib.Foundation.Grothendieck.PositivePresentation
import HilbertMathlib.Foundation.Grothendieck.PositiveCompletion

/-!
# Section 3 · The Grothendieck semiring and ring `K^{♭, δ̂} Var_ℝ`

Formalization of the raw Grothendieck semiring `DihedralVariety.KPlus` (`K_+^{♭, δ̂} Var_ℝ`) and
Grothendieck ring `DihedralVariety.Raw` (`KFlatDeltaHatVarR = K^{♭, δ̂} Var_ℝ`) built from
`DihedralVariety.Object` (complexified real varieties carrying good `δ̂`-actions), matching
Definition 3.4 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

The working category uses affine neighbourhoods of `δ̂`-orbits instead of quasi-projectivity.
This file constructs:

* `DihedralVariety.ClosedOpen X Y Z`: a `δ̂`-equivariant decomposition of `X` into a closed
  subvariety `Y` and its complementary open subvariety `Z`, with stability under isomorphisms and
  products and constructors from invariant closed subsets and equivariant closed immersions;
* `DihedralVariety.presentation`: a `PositiveGrothendieck.Presentation DihedralVariety.Object`
  encoding `δ̂`-equivariant isomorphisms, empty object, unit (`Spec ℂ` with conjugation), reduced
  products with the diagonal `δ̂`-action, and invariant closed-open scissors `[X] = [Y] + [Z]`;
* `DihedralVariety.KPlus` and `DihedralVariety.Raw`: the positive Grothendieck semiring and its
  groupification, with class maps `clsPlus` and `cls`, completion homomorphism `completionHom`, all
  class identities (`cls_empty`, `cls_unit`, `cls_iso`, `cls_mul`, `cls_product`, `cls_scissor`,
  `cls_closeds`, `cls_closedImmersion`, `cls_immersed_eq`, and their `KPlus` counterparts);
* universal properties (`DihedralVariety.Invariant`, `liftPlus`, `lift`, `homPlus_ext`, `hom_ext`,
  `universalEquivPlus`, `universalEquiv`);
* adapter maps with the existing complex equivariant ring `EquivariantVariety.Ring`
  (`forgetRealToComplexInvariant`, `forgetRealToComplexRaw`, `Invariant.ofEquivariant`);
* paper-level abbreviations `KPlusFlatDeltaHatVarR` and `KFlatDeltaHatVarR` in
  `MotivicMilnor.Section3`.

The quotient by the linear-action ideal (`K^{δ̂} Var_ℝ`), Remark 3.5 on varieties, and Lemma 3.10
are in `Variety/DihedralLinearIdeal.lean`, `DihedralTwist.lean`, `DihedralTwistIdeal.lean` and
`DihedralForgetful.lean`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralRing`.
* The Grothendieck semiring/ring API lives in `MotivicMilnor.Section3.DihedralVariety`.
* Paper-level abbreviations `KPlusFlatDeltaHatVarR` and `KFlatDeltaHatVarR` live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open DiamondIntegral.Section5 SpecialTransformations.Section4

namespace MotivicMilnor.Section3

namespace DihedralVariety

/-! ### Invariant closed-open scissor decompositions -/

/-- A `δ̂`-equivariant closed-open decomposition of a dihedral variety `X`: an equivariant closed
immersion `i : Y ⟶ X` and an equivariant open immersion `j : Z ⟶ X` with complementary images. -/
def ClosedOpen (X Y Z : Object) : Prop :=
  ∃ (i : Morphism Y X) (j : Morphism Z X),
    IsClosedImmersion i.rot.hom ∧
    IsOpenImmersion j.rot.hom ∧
    Set.range j.rot.hom = (Set.range i.rot.hom)ᶜ

/-- Every `δ̂`-invariant closed subset `Z` of `X` yields a `ClosedOpen` decomposition of `X` into
`closedObject X Z hZ` and `closedComplementObject X Z hZ`. -/
theorem closedOpen_of_closeds (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    ClosedOpen X (closedObject X Z hZ) (closedComplementObject X Z hZ) :=
  ⟨closedInclusion X Z hZ, closedComplementInclusion X Z hZ,
    closedInclusion_isClosedImmersion X Z hZ,
    closedComplementInclusion_isOpenImmersion X Z hZ,
    closedComplementInclusion_range_compl X Z hZ⟩

/-- Every `δ̂`-equivariant closed immersion `i : Z ⟶ X` yields a `ClosedOpen` decomposition of `X`
into `Z` and `complementObject i`. -/
theorem closedOpen_of_closedImmersion {X Z : Object}
    (i : Morphism Z X) [IsClosedImmersion i.rot.hom] :
    ClosedOpen X Z (complementObject i) :=
  ⟨i, complementInclusion i, inferInstance, complementInclusion_isOpenImmersion i,
    complementInclusion_range i⟩

/-- `ClosedOpen` is stable under `δ̂`-equivariant isomorphisms of all three dihedral varieties. -/
theorem ClosedOpen.of_iso {X X' Y Y' Z Z' : Object}
    (h : ClosedOpen X Y Z) (eX : Iso X X') (eY : Iso Y Y') (eZ : Iso Z Z') :
    ClosedOpen X' Y' Z' := by
  obtain ⟨i, j, hi, hj, hcomp⟩ := h
  refine ⟨eX.toMorphism.comp (i.comp eY.invMorphism),
    eX.toMorphism.comp (j.comp eZ.invMorphism), ?_, ?_, ?_⟩
  · change IsClosedImmersion (eY.rot.iso.inv ≫ i.rot.hom ≫ eX.rot.iso.hom)
    infer_instance
  · change IsOpenImmersion (eZ.rot.iso.inv ≫ j.rot.hom ≫ eX.rot.iso.hom)
    infer_instance
  · have hY : Function.Surjective eY.rot.iso.inv := (Scheme.homeoOfIso eY.rot.iso.symm).surjective
    have hZ : Function.Surjective eZ.rot.iso.inv := (Scheme.homeoOfIso eZ.rot.iso.symm).surjective
    have hX : Function.Bijective eX.rot.iso.hom := (Scheme.homeoOfIso eX.rot.iso).bijective
    have hrange_i : Set.range (eX.toMorphism.comp (i.comp eY.invMorphism)).rot.hom =
        eX.rot.iso.hom '' Set.range i.rot.hom := by
      change Set.range (eX.rot.iso.hom ∘ (i.rot.hom ∘ eY.rot.iso.inv)) = _
      rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hY, Set.image_univ]
    have hrange_j : Set.range (eX.toMorphism.comp (j.comp eZ.invMorphism)).rot.hom =
        eX.rot.iso.hom '' Set.range j.rot.hom := by
      change Set.range (eX.rot.iso.hom ∘ (j.rot.hom ∘ eZ.rot.iso.inv)) = _
      rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr hZ, Set.image_univ]
    rw [hrange_j, hrange_i, hcomp, Set.image_compl_eq hX]

namespace DihedralRing

theorem productMap_id_left_range {W X Y : Object} (f : Morphism Y X) :
    Set.range (productMap (Morphism.id W) f).rot.hom =
      (productSnd W X).rot.hom ⁻¹' Set.range f.rot.hom := by
  rw [productMap_range]
  have hid : Set.range (Morphism.id W).rot.hom = Set.univ := Set.range_id
  rw [hid, Set.preimage_univ, Set.univ_inter]

theorem productMap_id_right_range {W X Y : Object} (f : Morphism Y X) :
    Set.range (productMap f (Morphism.id W)).rot.hom =
      (productFst X W).rot.hom ⁻¹' Set.range f.rot.hom := by
  rw [productMap_range]
  have hid : Set.range (Morphism.id W).rot.hom = Set.univ := Set.range_id
  rw [hid, Set.preimage_univ, Set.inter_univ]

end DihedralRing

/-- `ClosedOpen` is preserved by multiplying on the left by any dihedral variety `W`. -/
theorem ClosedOpen.product_left {W X Y Z : Object} (h : ClosedOpen X Y Z) :
    ClosedOpen (product W X) (product W Y) (product W Z) := by
  obtain ⟨i, j, hi, hj, hcomp⟩ := h
  let i' := productMap (Morphism.id W) i
  let j' := productMap (Morphism.id W) j
  have : IsImmersion (Morphism.id W).rot.hom := inferInstanceAs (IsImmersion (𝟙 W.rot.scheme))
  have : IsImmersion i'.rot.hom := productMap_immersion (Morphism.id W) i
  have : IsImmersion j'.rot.hom := productMap_immersion (Morphism.id W) j
  have hri : Set.range i'.rot.hom = (productSnd W X).rot.hom ⁻¹' Set.range i.rot.hom :=
    DihedralRing.productMap_id_left_range i
  have hrj : Set.range j'.rot.hom = (productSnd W X).rot.hom ⁻¹' Set.range j.rot.hom :=
    DihedralRing.productMap_id_left_range j
  refine ⟨i', j', ?_, ?_, ?_⟩
  · exact immersion_closed_of_range i'
      (hri ▸ i.rot.hom.isClosedEmbedding.isClosed_range.preimage (productSnd W X).rot.hom.continuous)
  · exact immersion_open_of_range j'
      (hrj ▸ j.rot.hom.isOpenEmbedding.isOpen_range.preimage (productSnd W X).rot.hom.continuous)
  · rw [hrj, hri, hcomp]
    rfl

/-- `ClosedOpen` is preserved by multiplying on the right by any dihedral variety `W`. -/
theorem ClosedOpen.product_right {W X Y Z : Object} (h : ClosedOpen X Y Z) :
    ClosedOpen (product X W) (product Y W) (product Z W) :=
  (h.product_left (W := W)).of_iso (productSymm W X) (productSymm W Y) (productSymm W Z)

/-! ### Positive presentation, Grothendieck semiring `KPlus`, and Grothendieck ring `Raw` -/

/-- The positive scissor presentation on `DihedralVariety.Object` (complexified real varieties
carrying good `δ̂`-actions): `δ̂`-equivariant isomorphisms, empty object, unit `Spec ℂ`, reduced
products with the diagonal action, and invariant closed-open scissors `[X] = [Y] + [Z]`. -/
def presentation : PositiveGrothendieck.Presentation Object where
  iso X Y := Nonempty (Iso X Y)
  empty := emptyObject
  unit := pointObject
  product := product
  scissor Y Z X E := ClosedOpen X Y Z ∧ E = emptyObject

/-- The positive Grothendieck semiring `K_+^{♭, δ̂} Var_ℝ` built from `DihedralVariety.Object`
(complexified real varieties carrying good `δ̂`-actions). -/
abbrev KPlus := PositiveGrothendieck.KPlus presentation

/-- The raw Grothendieck ring `K^{♭, δ̂} Var_ℝ` built from `DihedralVariety.Object` (complexified
real varieties carrying good `δ̂`-actions), obtained by groupifying `DihedralVariety.presentation`.

Difference from the paper's wording: the working category replaces quasi-projectivity by affine
neighborhoods of `δ̂`-orbits (every quasi-projective variety with a good `δ̂`-action satisfies
this condition, which is what the constructions use). -/
abbrev Raw := PositiveGrothendieck.KRing presentation

/-- The class `[X]_+` of a dihedral variety `X` in the positive Grothendieck semiring `KPlus`. -/
def clsPlus (X : Object) : KPlus :=
  PositiveGrothendieck.of presentation X

/-- The class `[X]` of a dihedral variety `X` in the raw Grothendieck ring `Raw`
(`K^{♭, δ̂} Var_ℝ`). -/
def cls (X : Object) : Raw :=
  PositiveGrothendieck.ringOf presentation X

/-- The canonical group-completion semiring homomorphism `KPlus →+* Raw`. -/
def completionHom : KPlus →+* Raw :=
  PositiveGrothendieck.completionHom presentation

@[simp]
theorem completionHom_clsPlus (X : Object) : completionHom (clsPlus X) = cls X := rfl

/-! ### Defining class relations in `KPlus` and `Raw` -/

theorem clsPlus_iso {X Y : Object} (e : Iso X Y) : clsPlus X = clsPlus Y :=
  PositiveGrothendieck.of_iso presentation ⟨e⟩

@[simp]
theorem clsPlus_emptyObject : clsPlus emptyObject = 0 :=
  PositiveGrothendieck.of_empty presentation

theorem clsPlus_empty (X : Object) (h : IsEmpty X.rot.scheme) : clsPlus X = 0 :=
  (clsPlus_iso (isoEmptyOfIsEmpty X h)).trans clsPlus_emptyObject

@[simp]
theorem clsPlus_pointObject : clsPlus pointObject = 1 :=
  PositiveGrothendieck.of_unit presentation

theorem clsPlus_unit (X : Object) (h : IsIso X.rot.toC) : clsPlus X = 1 := by
  have : IsIso X.rot.toC := h
  exact (clsPlus_iso (isoPointOfIsIso X)).trans clsPlus_pointObject

theorem clsPlus_mul (X Y : Object) : clsPlus (product X Y) = clsPlus X * clsPlus Y :=
  PositiveGrothendieck.of_product presentation X Y

theorem clsPlus_product {P X Y : Object} (p : ProductPresentation P X Y) :
    clsPlus P = clsPlus X * clsPlus Y :=
  (clsPlus_iso p.toProductIso).trans (clsPlus_mul X Y)

theorem clsPlus_scissor {X Y Z : Object} (h : ClosedOpen X Y Z) :
    clsPlus X = clsPlus Y + clsPlus Z := by
  have hs := PositiveGrothendieck.of_scissor presentation
    (show presentation.scissor Y Z X emptyObject from ⟨h, rfl⟩)
  change clsPlus Y + clsPlus Z = clsPlus X + clsPlus emptyObject at hs
  rw [clsPlus_emptyObject, add_zero] at hs
  exact hs.symm

theorem clsPlus_closeds (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    clsPlus X = clsPlus (closedObject X Z hZ) + clsPlus (closedComplementObject X Z hZ) :=
  clsPlus_scissor (closedOpen_of_closeds X Z hZ)

theorem clsPlus_closedImmersion {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.rot.hom] :
    clsPlus X = clsPlus Z + clsPlus (complementObject i) :=
  clsPlus_scissor (closedOpen_of_closedImmersion i)

theorem clsPlus_immersed_eq {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] (h : Set.range f.rot.hom = Set.range g.rot.hom) :
    clsPlus Y = clsPlus Z :=
  clsPlus_iso (immersionIso f g h)

theorem cls_iso {X Y : Object} (e : Iso X Y) : cls X = cls Y :=
  congrArg completionHom (clsPlus_iso e)

@[simp]
theorem cls_emptyObject : cls emptyObject = 0 := by
  rw [← completionHom_clsPlus, clsPlus_emptyObject, map_zero]

theorem cls_empty (X : Object) (h : IsEmpty X.rot.scheme) : cls X = 0 :=
  (cls_iso (isoEmptyOfIsEmpty X h)).trans cls_emptyObject

@[simp]
theorem cls_pointObject : cls pointObject = 1 := by
  rw [← completionHom_clsPlus, clsPlus_pointObject, map_one]

theorem cls_unit (X : Object) (h : IsIso X.rot.toC) : cls X = 1 := by
  have : IsIso X.rot.toC := h
  exact (cls_iso (isoPointOfIsIso X)).trans cls_pointObject

theorem cls_mul (X Y : Object) : cls (product X Y) = cls X * cls Y :=
  (congrArg completionHom (clsPlus_mul X Y)).trans (completionHom.map_mul (clsPlus X) (clsPlus Y))

theorem cls_product {P X Y : Object} (p : ProductPresentation P X Y) :
    cls P = cls X * cls Y :=
  (cls_iso p.toProductIso).trans (cls_mul X Y)

theorem cls_scissor {X Y Z : Object} (h : ClosedOpen X Y Z) :
    cls X = cls Y + cls Z :=
  (congrArg completionHom (clsPlus_scissor h)).trans
    (completionHom.map_add (clsPlus Y) (clsPlus Z))

theorem cls_closeds (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    cls X = cls (closedObject X Z hZ) + cls (closedComplementObject X Z hZ) :=
  cls_scissor (closedOpen_of_closeds X Z hZ)

theorem cls_closedImmersion {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.rot.hom] :
    cls X = cls Z + cls (complementObject i) :=
  cls_scissor (closedOpen_of_closedImmersion i)

theorem cls_immersed_eq {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] (h : Set.range f.rot.hom = Set.range g.rot.hom) :
    cls Y = cls Z :=
  cls_iso (immersionIso f g h)

/-! ### Universal property of `KPlus` and `Raw` -/

/-- A scissor-multiplicative invariant of dihedral varieties valued in a commutative semiring `R`. -/
structure Invariant (R : Type*) [CommSemiring R] where
  /-- The value assigned to each dihedral variety. -/
  toFun : Object → R
  /-- Invariance under `δ̂`-equivariant isomorphisms. -/
  iso : ∀ {X Y : Object}, Iso X Y → toFun X = toFun Y
  /-- The empty dihedral variety maps to `0`. -/
  empty : toFun emptyObject = 0
  /-- The unit dihedral variety `Spec ℂ` maps to `1`. -/
  unit : toFun pointObject = 1
  /-- Reduced products with the diagonal action map to products in `R`. -/
  product : ∀ X Y : Object, toFun (product X Y) = toFun X * toFun Y
  /-- Invariant closed-open scissors map to addition in `R`. -/
  scissor : ∀ {X Y Z : Object}, ClosedOpen X Y Z → toFun X = toFun Y + toFun Z

namespace Invariant

@[ext]
theorem ext {R : Type*} [CommSemiring R] {I J : Invariant R}
    (h : ∀ X, I.toFun X = J.toFun X) : I = J := by
  cases I
  cases J
  congr
  exact funext h

theorem empty_of_isEmpty {R : Type*} [CommSemiring R] (I : Invariant R)
    (X : Object) (h : IsEmpty X.rot.scheme) : I.toFun X = 0 :=
  (I.iso (isoEmptyOfIsEmpty X h)).trans I.empty

theorem unit_of_isIso {R : Type*} [CommSemiring R] (I : Invariant R)
    (X : Object) (h : IsIso X.rot.toC) : I.toFun X = 1 := by
  have : IsIso X.rot.toC := h
  exact (I.iso (isoPointOfIsIso X)).trans I.unit

theorem product_of_presentation {R : Type*} [CommSemiring R] (I : Invariant R)
    {P X Y : Object} (p : ProductPresentation P X Y) :
    I.toFun P = I.toFun X * I.toFun Y :=
  (I.iso p.toProductIso).trans (I.product X Y)

/-- Convert a `DihedralVariety.Invariant` into a `PositiveGrothendieck.Invariant` for
`DihedralVariety.presentation`. -/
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

/-- Convert a `PositiveGrothendieck.Invariant` for `DihedralVariety.presentation` into a
`DihedralVariety.Invariant`. -/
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

/-- Lift a dihedral scissor invariant valued in a commutative semiring `R` to a semiring
homomorphism `KPlus →+* R`. -/
def liftPlus {R : Type*} [CommSemiring R] (I : Invariant R) : KPlus →+* R :=
  PositiveGrothendieck.lift presentation I.toPositive

@[simp]
theorem liftPlus_clsPlus {R : Type*} [CommSemiring R] (I : Invariant R) (X : Object) :
    liftPlus I (clsPlus X) = I.toFun X :=
  PositiveGrothendieck.lift_of presentation I.toPositive X

/-- Two semiring homomorphisms out of `KPlus` agree as soon as they agree on all classes
`clsPlus X`. -/
theorem homPlus_ext {R : Type*} [CommSemiring R] (f g : KPlus →+* R)
    (h : ∀ X : Object, f (clsPlus X) = g (clsPlus X)) : f = g :=
  PositiveGrothendieck.hom_ext presentation h

/-- Universal property of the positive Grothendieck semiring `KPlus`. -/
def universalEquivPlus {R : Type*} [CommSemiring R] : Invariant R ≃ (KPlus →+* R) where
  toFun := liftPlus
  invFun F :=
    { toFun := fun X => F (clsPlus X)
      iso := fun e => congrArg F (clsPlus_iso e)
      empty := (congrArg F clsPlus_emptyObject).trans F.map_zero
      unit := (congrArg F clsPlus_pointObject).trans F.map_one
      product := fun X Y => (congrArg F (clsPlus_mul X Y)).trans (F.map_mul _ _)
      scissor := fun h => (congrArg F (clsPlus_scissor h)).trans (F.map_add _ _) }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact liftPlus_clsPlus I X
  right_inv F := by
    apply homPlus_ext
    intro X
    exact liftPlus_clsPlus _ X

/-- Lift a dihedral scissor invariant valued in a commutative ring `R` to a ring homomorphism
`Raw →+* R`. -/
def lift {R : Type*} [CommRing R] (I : Invariant R) : Raw →+* R :=
  PositiveGrothendieck.ringUniversalEquiv presentation I.toPositive

@[simp]
theorem lift_cls {R : Type*} [CommRing R] (I : Invariant R) (X : Object) :
    lift I (cls X) = I.toFun X :=
  PositiveGrothendieck.ringUniversalEquiv_of presentation I.toPositive X

/-- Two ring homomorphisms out of `Raw` (`K^{♭, δ̂} Var_ℝ`) agree as soon as they agree on all
dihedral variety classes `cls X`. -/
theorem hom_ext {R : Type*} [CommRing R] (f g : Raw →+* R)
    (h : ∀ X : Object, f (cls X) = g (cls X)) : f = g := by
  apply (PositiveGrothendieck.ringUniversalEquiv presentation).symm.injective
  apply PositiveGrothendieck.Invariant.ext
  intro X
  exact h X

/-- Universal property of the raw Grothendieck ring `Raw` (`K^{♭, δ̂} Var_ℝ`): ring homomorphisms
`Raw →+* R` correspond bijectively to scissor-multiplicative dihedral invariants valued in `R`. -/
def universalEquiv {R : Type*} [CommRing R] : Invariant R ≃ (Raw →+* R) where
  toFun := lift
  invFun F :=
    { toFun := fun X => F (cls X)
      iso := fun e => congrArg F (cls_iso e)
      empty := (congrArg F cls_emptyObject).trans F.map_zero
      unit := (congrArg F cls_pointObject).trans F.map_one
      product := fun X Y => (congrArg F (cls_mul X Y)).trans (F.map_mul _ _)
      scissor := fun h => (congrArg F (cls_scissor h)).trans (F.map_add _ _) }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact lift_cls I X
  right_inv F := by
    apply hom_ext
    intro X
    exact lift_cls _ X

/-! ### Map adapters with the existing complex equivariant ring `EquivariantVariety.Ring` -/

/-- The scissor-multiplicative dihedral invariant sending `X` to the class of `X.rot` in the
existing complex equivariant Grothendieck ring `EquivariantVariety.Ring`. -/
def forgetRealToComplexInvariant : Invariant EquivariantVariety.Ring where
  toFun X := EquivariantVariety.objectClass X.rot
  iso e := EquivariantVariety.objectClass_iso e.rot
  empty := EquivariantVariety.objectClass_empty emptyObject.rot emptyObject_isEmpty
  unit := EquivariantVariety.objectClass_unit pointObject.rot
    (inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
  product X Y :=
    EquivariantVariety.objectClass_product (product X Y).rot X.rot Y.rot
      (productPresentation X Y).rot
  scissor h := by
    rcases h with ⟨i, j, hi, hj, hcomp⟩
    exact EquivariantVariety.objectClass_scissor _ _ _ i.rot j.rot hi hj hcomp

/-- Forgetful ring homomorphism `K^{♭, δ̂} Var_ℝ →+* K^{♭, μ̂} Var_ℂ`, forgetting the real
structure. -/
def forgetRealToComplexRaw : Raw →+* EquivariantVariety.Ring :=
  lift forgetRealToComplexInvariant

@[simp]
theorem forgetRealToComplexRaw_cls (X : Object) :
    forgetRealToComplexRaw (cls X) = EquivariantVariety.objectClass X.rot :=
  lift_cls forgetRealToComplexInvariant X

/-- Pull back an `EquivariantVariety.Invariant R` along `X ↦ X.rot` to obtain a
`DihedralVariety.Invariant R`. -/
def Invariant.ofEquivariant {R : Type*} [CommRing R]
    (I : EquivariantVariety.Invariant R) : Invariant R where
  toFun X := I.value X.rot
  iso e := I.iso _ _ e.rot
  empty := I.empty emptyObject.rot emptyObject_isEmpty
  unit := I.unit pointObject.rot (inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
  product X Y := I.product (DihedralVariety.product X Y).rot X.rot Y.rot (productPresentation X Y).rot
  scissor h := by
    rcases h with ⟨i, j, hi, hj, hcomp⟩
    exact I.scissor _ _ _ i.rot j.rot hi hj hcomp

theorem lift_ofEquivariant {R : Type*} [CommRing R]
    (I : EquivariantVariety.Invariant R) :
    lift (Invariant.ofEquivariant I) =
      (EquivariantVariety.lift I).comp forgetRealToComplexRaw := by
  apply hom_ext
  intro X
  simp only [lift_cls, RingHom.comp_apply, forgetRealToComplexRaw_cls,
    EquivariantVariety.lift_objectClass]
  rfl

end DihedralVariety

/-! ### Paper-level Grothendieck ring abbreviations (Definition 3.4) -/

/-- The positive Grothendieck semiring `K_+^{♭, δ̂} Var_ℝ` built from `DihedralVariety.Object`
(complexified real varieties carrying good `δ̂`-actions). -/
abbrev KPlusFlatDeltaHatVarR := DihedralVariety.KPlus

/-- **Definition 3.4** (`K^{♭, δ̂} Var_ℝ`).

Difference from the paper's wording: formalized as the groupification `DihedralVariety.Raw` of the
positive presentation `DihedralVariety.presentation` on the working affine-orbit category; the
quotient by the linear-action ideal (`K^{δ̂} Var_ℝ`) is in `Variety/DihedralLinearIdeal.lean`. -/
abbrev KFlatDeltaHatVarR := DihedralVariety.Raw

end MotivicMilnor.Section3
