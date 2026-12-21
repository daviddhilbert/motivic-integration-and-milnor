import MilnorSection3.Variety.Basic
import FubiniTheorems.Decomposition.ReducedSchemeProducts
import FubiniTheorems.Decomposition.ReducedPullbackMaps

/-!
# Section 3 · Reduced products, unit, and empty algebraic varieties over a field `k`

Foundation for the multiplicative and base-object structure on `Variety.Object k` used in the
Grothendieck ring `K Var_k` of Section 3.2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

This file constructs:

* `Variety.emptyObject k`: the empty variety over `Spec k`, its initiality (`emptyTo`,
  `emptyTo_unique`), uniqueness up to isomorphism (`isoEmptyOfIsEmpty`, `isoOfIsEmpty`), and
  emptiness of its `k`-points and `K`-valued points;
* `Variety.pointObject k`: the unit (point) variety `Spec k` over `Spec k`, its terminality
  (`toPoint`, `toPoint_unique`), uniqueness up to isomorphism (`isoPointOfIsIso`), and the
  singleton equivalences on its `k`-points and `K`-valued points;
* `Variety.product X Y`: the reduced fibre product `reducedPullback X.toBase Y.toBase` over
  `Spec k`, together with its projections (`productFst`, `productSnd`), universal property for
  reduced schemes and varieties (`productLift`, `product_hom_ext`, `productLift_unique`,
  `product_scheme_lift`), functoriality (`productMap`, `productIso`, immersion and range
  preservation, affineness of products of affine varieties), arbitrary product presentations
  (`ProductPresentation`), symmetry (`productSymm`), associativity (`productAssoc`), unit
  (`productPointLeft`, `productPointRight`), and empty-product (`productEmptyLeft`,
  `productEmptyRight`) isomorphisms;
* `Variety.pointProductEquiv` and `Variety.fieldPointProductEquiv`: canonical natural bijections
  `(X ×_k Y)(k) ≃ X(k) × Y(k)` and `(X ×_k Y)(K) ≃ X(K) × Y(K)`.

## Namespace conventions

* Auxiliary technical lemmas on reduced pullbacks live in `MotivicMilnor.Section3.Variety.Products`.
* The variety constructions and theorems live in `MotivicMilnor.Section3.Variety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

namespace Variety

namespace Products

/-- A reduced pullback `reducedPullback f g` is quasi-compact (`CompactSpace`) whenever `f` is
quasi-compact and `Y` is quasi-compact. -/
theorem reducedPullback_compactSpace {X Y Z : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f] [CompactSpace Y] :
    CompactSpace (reducedPullback f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : CompactSpace ↑(pullback f g) := inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace (schemeReductionMap (pullback f g))

/-- The first projection `reducedPullbackFst f g` is locally of finite type whenever `g` is. -/
theorem reducedPullbackFst_locallyOfFiniteType {X Y Z : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [LocallyOfFiniteType g] :
    LocallyOfFiniteType (reducedPullbackFst f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : LocallyOfFiniteType (pullback.fst f g) :=
    MorphismProperty.pullback_fst f g inferInstance
  unfold reducedPullbackFst
  infer_instance

/-- The first projection `reducedPullbackFst f g` is separated whenever `g` is. -/
theorem reducedPullbackFst_isSeparated {X Y Z : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsSeparated g] :
    IsSeparated (reducedPullbackFst f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : IsSeparated (pullback.fst f g) :=
    MorphismProperty.pullback_fst f g inferInstance
  unfold reducedPullbackFst
  infer_instance

/-- The reduced pullback of affine schemes over an affine base is affine. -/
theorem reducedPullback_isAffine {X Y Z : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine Z]
    (f : X ⟶ Z) (g : Y ⟶ Z) : IsAffine (reducedPullback f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : IsAffineHom g := (HasAffineProperty.iff_of_isAffine (P := @IsAffineHom)).mpr inferInstance
  have : IsAffine (pullback f g) := inferInstance
  exact isAffine_of_isAffineHom (schemeReductionMap (pullback f g))

end Products

section EmptyAndPoint

variable {k : Type} [Field k]

/-! ### The empty variety over `k` -/

/-- The empty algebraic variety over `k`, with underlying empty scheme `∅`. -/
def emptyObject (k : Type) [Field k] : Object k where
  scheme := (∅ : Scheme.{0})
  toBase := Scheme.emptyTo (Spec (.of k))
  locally_finite_type := inferInstance
  compact := inferInstance
  separated := inferInstance
  reduced := isReduced_of_isOpenImmersion (Scheme.emptyTo (Spec (.of k)))

/-- The underlying scheme of `emptyObject k` is empty. -/
theorem emptyObject_isEmpty (k : Type) [Field k] : IsEmpty (emptyObject k).scheme :=
  inferInstanceAs (IsEmpty (∅ : Scheme.{0}))

/-- The empty variety over `k` is affine. -/
theorem emptyObject_isAffine (k : Type) [Field k] : IsAffine (emptyObject k).scheme :=
  @isAffine_of_isEmpty _ (emptyObject_isEmpty k)

/-- The unique morphism from `emptyObject k` to any variety `X` over `k`. -/
def emptyTo (X : Object k) : Morphism (emptyObject k) X where
  hom := Scheme.emptyTo X.scheme
  overBase := Scheme.empty_ext _ _

/-- Any morphism out of `emptyObject k` equals `emptyTo`. -/
theorem emptyTo_unique {X : Object k} (f : Morphism (emptyObject k) X) : f = emptyTo X := by
  ext
  exact Scheme.empty_ext _ _

/-- Every variety over `k` with empty underlying scheme is canonically isomorphic to
`emptyObject k`. -/
def isoEmptyOfIsEmpty (X : Object k) (h : IsEmpty X.scheme) : Iso X (emptyObject k) := by
  letI : IsEmpty X.scheme := h
  let e : X.scheme ≅ (∅ : Scheme.{0}) :=
    (isInitialOfIsEmpty (X := X.scheme)).uniqueUpToIso emptyIsInitial
  refine
    { iso := e
      overBase := (isInitialOfIsEmpty (X := X.scheme)).hom_ext _ _ }

/-- Any two varieties over `k` with empty underlying schemes are isomorphic. -/
def isoOfIsEmpty {X Y : Object k} (hX : IsEmpty X.scheme) (hY : IsEmpty Y.scheme) : Iso X Y :=
  (isoEmptyOfIsEmpty X hX).trans (isoEmptyOfIsEmpty Y hY).symm

/-- A variety with empty underlying scheme has no `k`-points. -/
theorem isEmpty_point_of_isEmpty {X : Object k} (h : IsEmpty X.scheme) : IsEmpty (Point X) :=
  ⟨fun p => h.false (p.val (default : PrimeSpectrum k))⟩

/-- A variety with empty underlying scheme has no `K`-valued points for any field extension
`K / k`. -/
theorem isEmpty_fieldPoint_of_isEmpty {X : Object k} (h : IsEmpty X.scheme)
    (K : Type) [Field K] [Algebra k K] : IsEmpty (FieldPoint X K) :=
  ⟨fun p => h.false (p.val (default : PrimeSpectrum K))⟩

/-- The empty variety `emptyObject k` has no `k`-points. -/
theorem emptyObject_point_isEmpty (k : Type) [Field k] : IsEmpty (Point (emptyObject k)) :=
  isEmpty_point_of_isEmpty (emptyObject_isEmpty k)

/-! ### The unit (point) variety `Spec k` over `k` -/

/-- The unit (point) algebraic variety `Spec k` over `k`. -/
def pointObject (k : Type) [Field k] : Object k where
  scheme := Spec (.of k)
  toBase := 𝟙 (Spec (.of k))
  locally_finite_type := inferInstance
  compact := inferInstance
  separated := inferInstance
  reduced := inferInstance

/-- The unit variety `pointObject k` is affine. -/
theorem pointObject_isAffine (k : Type) [Field k] : IsAffine (pointObject k).scheme :=
  inferInstanceAs (IsAffine (Spec (.of k)))

/-- The unique morphism from any variety `X` over `k` to `pointObject k`. -/
def toPoint (X : Object k) : Morphism X (pointObject k) where
  hom := X.toBase
  overBase := Category.comp_id _

/-- Every morphism into `pointObject k` equals `toPoint`. -/
theorem toPoint_unique {X : Object k} (f : Morphism X (pointObject k)) : f = toPoint X := by
  ext
  simpa only [toPoint, pointObject, Category.comp_id] using f.overBase

/-- Any variety whose structure morphism `X.toBase : X.scheme ⟶ Spec k` is an isomorphism is
canonically isomorphic to `pointObject k`. -/
def isoPointOfIsIso (X : Object k) [IsIso X.toBase] : Iso X (pointObject k) where
  iso := asIso X.toBase
  overBase := Category.comp_id _

/-- The `k`-points of `pointObject k` form a singleton. -/
def pointPointEquiv (k : Type) [Field k] : Point (pointObject k) ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨𝟙 (Spec (.of k)), Category.id_comp _⟩
  left_inv p := by
    apply Subtype.ext
    simpa only [pointObject, Category.comp_id] using p.property.symm
  right_inv _ := rfl

/-- The `K`-valued points of `pointObject k` form a singleton for any field extension `K / k`. -/
def fieldPointPointEquiv (k : Type) [Field k] (K : Type) [Field K] [Algebra k K] :
    FieldPoint (pointObject k) K ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨Spec.map (CommRingCat.ofHom (algebraMap k K)), Category.comp_id _⟩
  left_inv p := by
    apply Subtype.ext
    simpa only [pointObject, Category.comp_id] using p.property.symm
  right_inv _ := rfl

end EmptyAndPoint

/-! ### Reduced products of algebraic varieties over `k` -/

section Product

variable {k : Type} [Field k]

/-- The reduced fibre product `X ×_k Y` of two algebraic varieties over `k`, formed as
`reducedPullback X.toBase Y.toBase` over `Spec k`. -/
def product (X Y : Object k) : Object k := by
  have : LocallyOfFiniteType X.toBase := X.locally_finite_type
  have : LocallyOfFiniteType Y.toBase := Y.locally_finite_type
  have : CompactSpace X.scheme := X.compact
  have : CompactSpace Y.scheme := Y.compact
  have : IsSeparated X.toBase := X.separated
  have : IsSeparated Y.toBase := Y.separated
  have : QuasiCompact X.toBase := X.quasiCompact_toBase
  have : LocallyOfFiniteType (reducedPullbackFst X.toBase Y.toBase) :=
    Products.reducedPullbackFst_locallyOfFiniteType X.toBase Y.toBase
  have : IsSeparated (reducedPullbackFst X.toBase Y.toBase) :=
    Products.reducedPullbackFst_isSeparated X.toBase Y.toBase
  exact
    { scheme := reducedPullback X.toBase Y.toBase
      toBase := reducedPullbackFst X.toBase Y.toBase ≫ X.toBase
      locally_finite_type := inferInstance
      compact := Products.reducedPullback_compactSpace X.toBase Y.toBase
      separated := inferInstance
      reduced := reducedPullback_isReduced X.toBase Y.toBase }

/-- The reduced product of two affine varieties over `k` is affine. -/
theorem product_isAffine (X Y : Object k) [IsAffine X.scheme] [IsAffine Y.scheme] :
    IsAffine (product X Y).scheme :=
  Products.reducedPullback_isAffine X.toBase Y.toBase

/-- The first projection `X ×_k Y ⟶ X`. -/
def productFst (X Y : Object k) : Morphism (product X Y) X where
  hom := reducedPullbackFst X.toBase Y.toBase
  overBase := rfl

/-- The second projection `X ×_k Y ⟶ Y`. -/
def productSnd (X Y : Object k) : Morphism (product X Y) Y where
  hom := reducedPullbackSnd X.toBase Y.toBase
  overBase := (reducedPullback_condition X.toBase Y.toBase).symm

@[simp]
theorem productFst_hom (X Y : Object k) :
    (productFst X Y).hom = reducedPullbackFst X.toBase Y.toBase := rfl

@[simp]
theorem productSnd_hom (X Y : Object k) :
    (productSnd X Y).hom = reducedPullbackSnd X.toBase Y.toBase := rfl

/-- Universal pairing morphism `W ⟶ X ×_k Y` for varieties over `k`. -/
def productLift {W X Y : Object k} (f : Morphism W X) (g : Morphism W Y) :
    Morphism W (product X Y) := by
  have : AlgebraicGeometry.IsReduced W.scheme := W.reduced
  refine
    { hom := reducedPullbackLift X.toBase Y.toBase f.hom g.hom (by rw [f.overBase, g.overBase])
      overBase := ?_ }
  change reducedPullbackLift X.toBase Y.toBase f.hom g.hom _ ≫
      (reducedPullbackFst X.toBase Y.toBase ≫ X.toBase) = W.toBase
  rw [← Category.assoc, reducedPullbackLift_fst, f.overBase]

@[simp]
theorem productLift_fst {W X Y : Object k} (f : Morphism W X) (g : Morphism W Y) :
    (productFst X Y).comp (productLift f g) = f := by
  have : AlgebraicGeometry.IsReduced W.scheme := W.reduced
  ext
  exact reducedPullbackLift_fst X.toBase Y.toBase f.hom g.hom (by rw [f.overBase, g.overBase])

@[simp]
theorem productLift_snd {W X Y : Object k} (f : Morphism W X) (g : Morphism W Y) :
    (productSnd X Y).comp (productLift f g) = g := by
  have : AlgebraicGeometry.IsReduced W.scheme := W.reduced
  ext
  exact reducedPullbackLift_snd X.toBase Y.toBase f.hom g.hom (by rw [f.overBase, g.overBase])

@[reassoc (attr := simp)]
theorem productLift_hom_fst {W X Y : Object k} (f : Morphism W X) (g : Morphism W Y) :
    (productLift f g).hom ≫ (productFst X Y).hom = f.hom :=
  congrArg Morphism.hom (productLift_fst f g)

@[reassoc (attr := simp)]
theorem productLift_hom_snd {W X Y : Object k} (f : Morphism W X) (g : Morphism W Y) :
    (productLift f g).hom ≫ (productSnd X Y).hom = g.hom :=
  congrArg Morphism.hom (productLift_snd f g)

/-- Two morphisms into `product X Y` agree as soon as their compositions with both projections
agree. -/
theorem product_hom_ext {W X Y : Object k} {a b : Morphism W (product X Y)}
    (hL : (productFst X Y).comp a = (productFst X Y).comp b)
    (hR : (productSnd X Y).comp a = (productSnd X Y).comp b) : a = b := by
  ext
  exact reducedPullback_hom_ext X.toBase Y.toBase a.hom b.hom
    (congrArg Morphism.hom hL) (congrArg Morphism.hom hR)

/-- Uniqueness in the universal property of `product X Y` in the category of varieties over `k`. -/
theorem productLift_unique {W X Y : Object k} (f : Morphism W X) (g : Morphism W Y)
    (m : Morphism W (product X Y))
    (hL : (productFst X Y).comp m = f) (hR : (productSnd X Y).comp m = g) :
    m = productLift f g :=
  product_hom_ext (hL.trans (productLift_fst f g).symm) (hR.trans (productLift_snd f g).symm)

/-- Universal property of `product X Y` for morphisms from an arbitrary reduced scheme `W`
commuting with the structure morphisms to `Spec k`. -/
theorem product_scheme_lift {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W] {X Y : Object k}
    (a : W ⟶ X.scheme) (b : W ⟶ Y.scheme) (h : a ≫ X.toBase = b ≫ Y.toBase) :
    ∃! m : W ⟶ (product X Y).scheme,
      m ≫ (productFst X Y).hom = a ∧ m ≫ (productSnd X Y).hom = b := by
  refine ⟨reducedPullbackLift X.toBase Y.toBase a b h,
    ⟨reducedPullbackLift_fst _ _ _ _ _, reducedPullbackLift_snd _ _ _ _ _⟩, ?_⟩
  rintro m ⟨hL, hR⟩
  apply reducedPullback_hom_ext X.toBase Y.toBase
  · exact hL.trans (reducedPullbackLift_fst _ _ _ _ _).symm
  · exact hR.trans (reducedPullbackLift_snd _ _ _ _ _).symm

/-- Functorial action of `product` on morphisms of varieties over `k`. -/
def productMap {X X' Y Y' : Object k} (f : Morphism X X') (g : Morphism Y Y') :
    Morphism (product X Y) (product X' Y') where
  hom :=
    reducedPullbackMap X.toBase Y.toBase X'.toBase Y'.toBase
      f.hom g.hom f.overBase.symm g.overBase.symm
  overBase := by
    change reducedPullbackMap X.toBase Y.toBase X'.toBase Y'.toBase
        f.hom g.hom f.overBase.symm g.overBase.symm ≫
      (reducedPullbackFst X'.toBase Y'.toBase ≫ X'.toBase) =
      reducedPullbackFst X.toBase Y.toBase ≫ X.toBase
    rw [← Category.assoc, reducedPullbackMap_fst, Category.assoc, f.overBase]

@[simp]
theorem productMap_fst {X X' Y Y' : Object k} (f : Morphism X X') (g : Morphism Y Y') :
    (productFst X' Y').comp (productMap f g) = f.comp (productFst X Y) := by
  ext
  exact reducedPullbackMap_fst X.toBase Y.toBase X'.toBase Y'.toBase
    f.hom g.hom f.overBase.symm g.overBase.symm

@[simp]
theorem productMap_snd {X X' Y Y' : Object k} (f : Morphism X X') (g : Morphism Y Y') :
    (productSnd X' Y').comp (productMap f g) = g.comp (productSnd X Y) := by
  ext
  exact reducedPullbackMap_snd X.toBase Y.toBase X'.toBase Y'.toBase
    f.hom g.hom f.overBase.symm g.overBase.symm

@[reassoc (attr := simp)]
theorem productMap_hom_fst {X X' Y Y' : Object k} (f : Morphism X X') (g : Morphism Y Y') :
    (productMap f g).hom ≫ (productFst X' Y').hom = (productFst X Y).hom ≫ f.hom :=
  congrArg Morphism.hom (productMap_fst f g)

@[reassoc (attr := simp)]
theorem productMap_hom_snd {X X' Y Y' : Object k} (f : Morphism X X') (g : Morphism Y Y') :
    (productMap f g).hom ≫ (productSnd X' Y').hom = (productSnd X Y).hom ≫ g.hom :=
  congrArg Morphism.hom (productMap_snd f g)

@[simp]
theorem productMap_id (X Y : Object k) :
    productMap (Morphism.id X) (Morphism.id Y) = Morphism.id (product X Y) := by
  apply product_hom_ext <;> simp

@[simp]
theorem productMap_comp {X X' X'' Y Y' Y'' : Object k}
    (f' : Morphism X' X'') (f : Morphism X X')
    (g' : Morphism Y' Y'') (g : Morphism Y Y') :
    productMap (f'.comp f) (g'.comp g) = (productMap f' g').comp (productMap f g) := by
  apply product_hom_ext
  · ext
    simp only [Morphism.comp_hom, Category.assoc, productMap_hom_fst, productMap_hom_fst_assoc]
  · ext
    simp only [Morphism.comp_hom, Category.assoc, productMap_hom_snd, productMap_hom_snd_assoc]

/-- The reduced product of two immersions is an immersion. -/
theorem productMap_immersion {X X' Y Y' : Object k}
    (f : Morphism X X') (g : Morphism Y Y')
    [IsImmersion f.hom] [IsImmersion g.hom] :
    IsImmersion (productMap f g).hom :=
  reducedPullbackMap_immersion X.toBase Y.toBase X'.toBase Y'.toBase
    f.hom g.hom f.overBase.symm g.overBase.symm

/-- The scheme-point range of `productMap f g` is the intersection of the preimages of the ranges
of `f` and `g`. -/
theorem productMap_range {X X' Y Y' : Object k} (f : Morphism X X') (g : Morphism Y Y') :
    Set.range (productMap f g).hom =
      (productFst X' Y').hom ⁻¹' Set.range f.hom ∩ (productSnd X' Y').hom ⁻¹' Set.range g.hom :=
  reducedPullbackMap_range X.toBase Y.toBase X'.toBase Y'.toBase
    f.hom g.hom f.overBase.symm g.overBase.symm

/-- Functorial action of `product` on isomorphisms of varieties over `k`. -/
def productIso {X X' Y Y' : Object k} (eX : Iso X X') (eY : Iso Y Y') :
    Iso (product X Y) (product X' Y') where
  iso :=
    { hom := (productMap eX.toMorphism eY.toMorphism).hom
      inv := (productMap eX.invMorphism eY.invMorphism).hom
      hom_inv_id := by
        have h : (productMap eX.invMorphism eY.invMorphism).comp
            (productMap eX.toMorphism eY.toMorphism) = Morphism.id (product X Y) := by
          rw [← productMap_comp, eX.invMorphism_comp_toMorphism, eY.invMorphism_comp_toMorphism,
            productMap_id]
        exact congrArg Morphism.hom h
      inv_hom_id := by
        have h : (productMap eX.toMorphism eY.toMorphism).comp
            (productMap eX.invMorphism eY.invMorphism) = Morphism.id (product X' Y') := by
          rw [← productMap_comp, eX.toMorphism_comp_invMorphism, eY.toMorphism_comp_invMorphism,
            productMap_id]
        exact congrArg Morphism.hom h }
  overBase := (productMap eX.toMorphism eY.toMorphism).overBase

/-! ### Symmetry, associativity, unit, and empty-product isomorphisms -/

/-- Symmetry isomorphism `X ×_k Y ≅ Y ×_k X` of reduced products over `k`. -/
def productSymm (X Y : Object k) : Iso (product X Y) (product Y X) where
  iso :=
    { hom := (productLift (productSnd X Y) (productFst X Y)).hom
      inv := (productLift (productSnd Y X) (productFst Y X)).hom
      hom_inv_id := by
        have h : (productLift (productSnd Y X) (productFst Y X)).comp
            (productLift (productSnd X Y) (productFst X Y)) = Morphism.id (product X Y) := by
          apply product_hom_ext
          · rw [← Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
          · rw [← Morphism.comp_assoc, productLift_snd, productLift_fst, Morphism.comp_id]
        exact congrArg Morphism.hom h
      inv_hom_id := by
        have h : (productLift (productSnd X Y) (productFst X Y)).comp
            (productLift (productSnd Y X) (productFst Y X)) = Morphism.id (product Y X) := by
          apply product_hom_ext
          · rw [← Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
          · rw [← Morphism.comp_assoc, productLift_snd, productLift_fst, Morphism.comp_id]
        exact congrArg Morphism.hom h }
  overBase := (productLift (productSnd X Y) (productFst X Y)).overBase

@[simp]
theorem productSymm_fst (X Y : Object k) :
    (productFst Y X).comp (productSymm X Y).toMorphism = productSnd X Y :=
  productLift_fst (productSnd X Y) (productFst X Y)

@[simp]
theorem productSymm_snd (X Y : Object k) :
    (productSnd Y X).comp (productSymm X Y).toMorphism = productFst X Y :=
  productLift_snd (productSnd X Y) (productFst X Y)

/-- Associativity isomorphism `(X ×_k Y) ×_k Z ≅ X ×_k (Y ×_k Z)` of reduced products over `k`. -/
def productAssoc (X Y Z : Object k) :
    Iso (product (product X Y) Z) (product X (product Y Z)) :=
  let fwd : Morphism (product (product X Y) Z) (product X (product Y Z)) :=
    productLift
      ((productFst X Y).comp (productFst (product X Y) Z))
      (productLift ((productSnd X Y).comp (productFst (product X Y) Z))
        (productSnd (product X Y) Z))
  let bwd : Morphism (product X (product Y Z)) (product (product X Y) Z) :=
    productLift
      (productLift (productFst X (product Y Z))
        ((productFst Y Z).comp (productSnd X (product Y Z))))
      ((productSnd Y Z).comp (productSnd X (product Y Z)))
  { iso :=
      { hom := fwd.hom
        inv := bwd.hom
        hom_inv_id := by
          have h : bwd.comp fwd = Morphism.id (product (product X Y) Z) := by
            apply product_hom_ext
            · apply product_hom_ext
              · dsimp only [fwd, bwd]
                rw [← Morphism.comp_assoc (productFst (product X Y) Z), productLift_fst,
                  ← Morphism.comp_assoc (productFst X Y), productLift_fst,
                  ← Morphism.comp_assoc, productLift_fst, Morphism.comp_id]
              · dsimp only [fwd, bwd]
                rw [← Morphism.comp_assoc (productFst (product X Y) Z), productLift_fst,
                  ← Morphism.comp_assoc (productSnd X Y), productLift_snd,
                  Morphism.comp_assoc, productLift_snd, ← Morphism.comp_assoc, productLift_fst,
                  Morphism.comp_id]
            · dsimp only [fwd, bwd]
              rw [← Morphism.comp_assoc (productSnd (product X Y) Z), productLift_snd,
                Morphism.comp_assoc, productLift_snd, productLift_snd, Morphism.comp_id]
          exact congrArg Morphism.hom h
        inv_hom_id := by
          have h : fwd.comp bwd = Morphism.id (product X (product Y Z)) := by
            apply product_hom_ext
            · dsimp only [fwd, bwd]
              rw [← Morphism.comp_assoc (productFst X (product Y Z)), productLift_fst,
                Morphism.comp_assoc, productLift_fst, productLift_fst, Morphism.comp_id]
            · apply product_hom_ext
              · dsimp only [fwd, bwd]
                rw [← Morphism.comp_assoc (productSnd X (product Y Z)), productLift_snd,
                  ← Morphism.comp_assoc (productFst Y Z), productLift_fst,
                  Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
              · dsimp only [fwd, bwd]
                rw [← Morphism.comp_assoc (productSnd X (product Y Z)), productLift_snd,
                  ← Morphism.comp_assoc (productSnd Y Z), productLift_snd,
                  productLift_snd, Morphism.comp_id]
          exact congrArg Morphism.hom h }
    overBase := fwd.overBase }

/-- Left unit isomorphism `Spec k ×_k X ≅ X`. -/
def productPointLeft (X : Object k) : Iso (product (pointObject k) X) X :=
  let fwd : Morphism (product (pointObject k) X) X := productSnd (pointObject k) X
  let bwd : Morphism X (product (pointObject k) X) := productLift (toPoint X) (Morphism.id X)
  { iso :=
      { hom := fwd.hom
        inv := bwd.hom
        hom_inv_id := by
          have h : bwd.comp fwd = Morphism.id (product (pointObject k) X) := by
            apply product_hom_ext
            · exact (toPoint_unique _).trans (toPoint_unique _).symm
            · dsimp only [fwd, bwd]
              rw [← Morphism.comp_assoc, productLift_snd, Morphism.id_comp, Morphism.comp_id]
          exact congrArg Morphism.hom h
        inv_hom_id := by
          have h : fwd.comp bwd = Morphism.id X := by
            dsimp only [fwd, bwd]
            exact productLift_snd (toPoint X) (Morphism.id X)
          exact congrArg Morphism.hom h }
    overBase := fwd.overBase }

/-- Right unit isomorphism `X ×_k Spec k ≅ X`. -/
def productPointRight (X : Object k) : Iso (product X (pointObject k)) X :=
  (productSymm X (pointObject k)).trans (productPointLeft X)

/-- Left empty-product isomorphism `∅ ×_k X ≅ ∅`. -/
def productEmptyLeft (X : Object k) : Iso (product (emptyObject k) X) (emptyObject k) :=
  isoEmptyOfIsEmpty (product (emptyObject k) X)
    ⟨fun z => (emptyObject_isEmpty k).false ((productFst (emptyObject k) X).hom z)⟩

/-- Right empty-product isomorphism `X ×_k ∅ ≅ ∅`. -/
def productEmptyRight (X : Object k) : Iso (product X (emptyObject k)) (emptyObject k) :=
  (productSymm X (emptyObject k)).trans (productEmptyLeft X)

/-! ### Arbitrary product presentations and `k`-points of products -/

/-- A presentation of a variety `P` over `k` as the reduced fibre product of two varieties `X` and
`Y` over `Spec k`. -/
structure ProductPresentation (P X Y : Object k) where
  /-- The isomorphism of underlying schemes with `reducedPullback X.toBase Y.toBase`. -/
  iso : P.scheme ≅ reducedPullback X.toBase Y.toBase
  /-- Compatibility with the structure morphisms to `Spec k`. -/
  overBase : iso.hom ≫ reducedPullbackFst X.toBase Y.toBase ≫ X.toBase = P.toBase

namespace ProductPresentation

/-- The first projection morphism `P ⟶ X` of a product presentation. -/
def fst {P X Y : Object k} (c : ProductPresentation P X Y) : Morphism P X where
  hom := c.iso.hom ≫ reducedPullbackFst X.toBase Y.toBase
  overBase := by rw [Category.assoc, c.overBase]

/-- The second projection morphism `P ⟶ Y` of a product presentation. -/
def snd {P X Y : Object k} (c : ProductPresentation P X Y) : Morphism P Y where
  hom := c.iso.hom ≫ reducedPullbackSnd X.toBase Y.toBase
  overBase := by
    rw [Category.assoc, ← reducedPullback_condition X.toBase Y.toBase, c.overBase]

theorem hom_ext {P X Y : Object k} (c : ProductPresentation P X Y) {W : Scheme.{0}}
    (a b : W ⟶ P.scheme)
    (hL : a ≫ c.fst.hom = b ≫ c.fst.hom)
    (hR : a ≫ c.snd.hom = b ≫ c.snd.hom) : a = b := by
  apply (cancel_mono c.iso.hom).mp
  apply reducedPullback_hom_ext X.toBase Y.toBase
  · simpa only [fst, Category.assoc] using hL
  · simpa only [snd, Category.assoc] using hR

/-- Every product presentation `P` of `X` and `Y` is canonically isomorphic to `product X Y`. -/
def toProductIso {P X Y : Object k} (c : ProductPresentation P X Y) : Iso P (product X Y) where
  iso := c.iso
  overBase := c.overBase

/-- Canonical bijection `Point P ≃ Point X × Point Y` for any product presentation `P` of `X`
and `Y`. -/
def pointEquiv {P X Y : Object k} (c : ProductPresentation P X Y) :
    Point P ≃ Point X × Point Y where
  toFun p := (pointMap c.fst p, pointMap c.snd p)
  invFun pq :=
    let p := pq.1
    let q := pq.2
    have hcond : p.val ≫ X.toBase = q.val ≫ Y.toBase := by
      rw [p.property, q.property]
    let m : Spec (.of k) ⟶ P.scheme :=
      reducedPullbackLift X.toBase Y.toBase p.val q.val hcond ≫ c.iso.inv
    have hm_fst : m ≫ c.fst.hom = p.val := by
      change (reducedPullbackLift X.toBase Y.toBase p.val q.val hcond ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.toBase Y.toBase) = p.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
    ⟨m, by
      rw [← c.fst.overBase, ← Category.assoc, hm_fst]
      exact p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply c.hom_ext
    · change (reducedPullbackLift X.toBase Y.toBase _ _ _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.toBase Y.toBase) = p.val ≫ c.fst.hom
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
      rfl
    · change (reducedPullbackLift X.toBase Y.toBase _ _ _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackSnd X.toBase Y.toBase) = p.val ≫ c.snd.hom
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
      rfl
  right_inv pq := by
    apply Prod.ext
    · apply Subtype.ext
      change (reducedPullbackLift X.toBase Y.toBase pq.1.val pq.2.val _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.toBase Y.toBase) = pq.1.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
    · apply Subtype.ext
      change (reducedPullbackLift X.toBase Y.toBase pq.1.val pq.2.val _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackSnd X.toBase Y.toBase) = pq.2.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]

/-- Canonical bijection `FieldPoint P K ≃ FieldPoint X K × FieldPoint Y K` for any product
presentation `P` of `X` and `Y` and any field extension `K / k`. -/
def fieldPointEquiv {P X Y : Object k} (c : ProductPresentation P X Y)
    (K : Type) [Field K] [Algebra k K] :
    FieldPoint P K ≃ FieldPoint X K × FieldPoint Y K where
  toFun p := (fieldPointMap c.fst p, fieldPointMap c.snd p)
  invFun pq :=
    let p := pq.1
    let q := pq.2
    have hcond : p.val ≫ X.toBase = q.val ≫ Y.toBase := by
      rw [p.property, q.property]
    let m : Spec (.of K) ⟶ P.scheme :=
      reducedPullbackLift X.toBase Y.toBase p.val q.val hcond ≫ c.iso.inv
    have hm_fst : m ≫ c.fst.hom = p.val := by
      change (reducedPullbackLift X.toBase Y.toBase p.val q.val hcond ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.toBase Y.toBase) = p.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
    ⟨m, by
      rw [← c.fst.overBase, ← Category.assoc, hm_fst]
      exact p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply c.hom_ext
    · change (reducedPullbackLift X.toBase Y.toBase _ _ _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.toBase Y.toBase) = p.val ≫ c.fst.hom
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
      rfl
    · change (reducedPullbackLift X.toBase Y.toBase _ _ _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackSnd X.toBase Y.toBase) = p.val ≫ c.snd.hom
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
      rfl
  right_inv pq := by
    apply Prod.ext
    · apply Subtype.ext
      change (reducedPullbackLift X.toBase Y.toBase pq.1.val pq.2.val _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.toBase Y.toBase) = pq.1.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
    · apply Subtype.ext
      change (reducedPullbackLift X.toBase Y.toBase pq.1.val pq.2.val _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackSnd X.toBase Y.toBase) = pq.2.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]

@[simp]
theorem pointEquiv_apply {P X Y : Object k} (c : ProductPresentation P X Y) (p : Point P) :
    c.pointEquiv p = (pointMap c.fst p, pointMap c.snd p) := rfl

@[simp]
theorem fieldPointEquiv_apply {P X Y : Object k} (c : ProductPresentation P X Y)
    (K : Type) [Field K] [Algebra k K] (p : FieldPoint P K) :
    c.fieldPointEquiv K p = (fieldPointMap c.fst p, fieldPointMap c.snd p) := rfl

end ProductPresentation

/-- The canonical product presentation of `product X Y`. -/
def productPresentation (X Y : Object k) : ProductPresentation (product X Y) X Y where
  iso := CategoryTheory.Iso.refl _
  overBase := Category.id_comp _

/-- Canonical bijection `(X ×_k Y)(k) ≃ X(k) × Y(k)` on `k`-rational points. -/
def pointProductEquiv (X Y : Object k) : Point (product X Y) ≃ Point X × Point Y :=
  (productPresentation X Y).pointEquiv

@[simp]
theorem pointProductEquiv_apply (X Y : Object k) (p : Point (product X Y)) :
    pointProductEquiv X Y p = (pointMap (productFst X Y) p, pointMap (productSnd X Y) p) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    exact congrArg (fun m => p.val ≫ m) (Category.id_comp _)

/-- Naturality of `pointProductEquiv` with respect to morphisms of varieties over `k`. -/
theorem pointProductEquiv_productMap {X X' Y Y' : Object k}
    (f : Morphism X X') (g : Morphism Y Y') (p : Point (product X Y)) :
    pointProductEquiv X' Y' (pointMap (productMap f g) p) =
      (pointMap f (pointProductEquiv X Y p).1, pointMap g (pointProductEquiv X Y p).2) := by
  simp only [pointProductEquiv_apply]
  apply Prod.ext
  · apply Subtype.ext
    change (p.val ≫ (productMap f g).hom) ≫ (productFst X' Y').hom =
      (p.val ≫ (productFst X Y).hom) ≫ f.hom
    rw [Category.assoc, productMap_hom_fst, Category.assoc]
  · apply Subtype.ext
    change (p.val ≫ (productMap f g).hom) ≫ (productSnd X' Y').hom =
      (p.val ≫ (productSnd X Y).hom) ≫ g.hom
    rw [Category.assoc, productMap_hom_snd, Category.assoc]

/-- Canonical bijection `(X ×_k Y)(K) ≃ X(K) × Y(K)` on `K`-valued points for any field extension
`K / k`. -/
def fieldPointProductEquiv (X Y : Object k) (K : Type) [Field K] [Algebra k K] :
    FieldPoint (product X Y) K ≃ FieldPoint X K × FieldPoint Y K :=
  (productPresentation X Y).fieldPointEquiv K

@[simp]
theorem fieldPointProductEquiv_apply (X Y : Object k) (K : Type) [Field K] [Algebra k K]
    (p : FieldPoint (product X Y) K) :
    fieldPointProductEquiv X Y K p =
      (fieldPointMap (productFst X Y) p, fieldPointMap (productSnd X Y) p) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    exact congrArg (fun m => p.val ≫ m) (Category.id_comp _)

/-- Naturality of `fieldPointProductEquiv` with respect to morphisms of varieties over `k`. -/
theorem fieldPointProductEquiv_productMap {X X' Y Y' : Object k}
    (f : Morphism X X') (g : Morphism Y Y')
    (K : Type) [Field K] [Algebra k K] (p : FieldPoint (product X Y) K) :
    fieldPointProductEquiv X' Y' K (fieldPointMap (productMap f g) p) =
      (fieldPointMap f (fieldPointProductEquiv X Y K p).1,
        fieldPointMap g (fieldPointProductEquiv X Y K p).2) := by
  simp only [fieldPointProductEquiv_apply]
  apply Prod.ext
  · apply Subtype.ext
    change (p.val ≫ (productMap f g).hom) ≫ (productFst X' Y').hom =
      (p.val ≫ (productFst X Y).hom) ≫ f.hom
    rw [Category.assoc, productMap_hom_fst, Category.assoc]
  · apply Subtype.ext
    change (p.val ≫ (productMap f g).hom) ≫ (productSnd X' Y').hom =
      (p.val ≫ (productSnd X Y).hom) ≫ g.hom
    rw [Category.assoc, productMap_hom_snd, Category.assoc]

end Product

end Variety

end MotivicMilnor.Section3
