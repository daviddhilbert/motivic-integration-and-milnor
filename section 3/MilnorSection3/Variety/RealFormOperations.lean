import MilnorSection3.Variety.Products
import MilnorSection3.Variety.Immersions
import MilnorSection3.Variety.RealStructure

/-!
# Section 3 · Real products, invariant subvarieties, complements, and real points

Operations on complexified varieties over `ℝ` (`RealForm.Object`) needed to build the
Grothendieck ring `K^c Var_ℂ` in Section 3.2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

This file constructs:

* `RealForm.emptyObject` and `RealForm.pointObject`: the empty real form and the point real form
  `(Spec ℂ, specConj)`, with their initial/terminal universal properties, uniqueness up to
  isomorphism, and real-point descriptions;
* the complete API for reduced real products `RealForm.product X Y` (building on
  `RealStructure.lean`): `product_isAffine`, universal pairing `productLift`, `product_hom_ext`,
  `productLift_unique`, functoriality laws for `productMap`, `productIso`, immersion and range
  preservation, symmetry (`productSymm`), associativity (`productAssoc`), unit
  (`productPointLeft`, `productPointRight`), and empty-product (`productEmptyLeft`,
  `productEmptyRight`) isomorphisms;
* `RealForm.IsInvariant`: conjugation-invariant subsets of a real form, their closure under
  Boolean operations, Zariski closure, preimages, and ranges of morphisms;
* invariant affine open neighborhood theorems (`exists_invariant_isAffineOpen_mem`,
  `exists_invariant_isAffineOpen_mem_and_subset`, `finite_invariant_affine_open_cover_of_isOpen`,
  `finite_invariant_affine_open_cover`): every conjugation-invariant open subset of a real form
  admits a finite cover by conjugation-invariant affine opens;
* conjugation-invariant locally closed subvarieties (`immersedObject`, `closedObject`, `openObject`,
  `closedComplementObject`, `complementObject`, `locallyClosedObject`), their induced algebraic
  real structures and inherited affine-orbit goodness, unique equivariant lifts and isomorphisms
  (`immersionLift`, `immersionIso`, `locallyClosedIso`, `locallyClosedMorphism`);
* real points of invariant subvarieties and complementary decompositions
  (`pointImmersionEquiv`, `pointLocallyClosedEquiv`, `pointClosedEquiv`, `pointOpenEquiv`,
  `pointClosedOpenEquiv`).

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Variety.RealFormOperations`.
* Real-form operations live in `MotivicMilnor.Section3.RealForm`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

namespace Variety.RealFormOperations

/-- In any local ring, if `a` is a unit and `b` is not a unit, then `a + b` is a unit. -/
theorem isUnit_add_of_isUnit_of_not_isUnit {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (ha : IsUnit a) (hb : ¬IsUnit b) : IsUnit (a + b) := by
  rw [← IsLocalRing.notMem_maximalIdeal] at ha ⊢
  have hbm : b ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal b).mpr (mem_nonunits_iff.mpr hb)
  intro hab
  have ha' : a ∈ IsLocalRing.maximalIdeal R := by
    have := (IsLocalRing.maximalIdeal R).sub_mem hab hbm
    simpa only [add_sub_cancel_right] using this
  exact ha ha'

/-- In any local ring, if `a + b` is a unit, then either `a` or `b` is a unit. -/
theorem isUnit_or_isUnit_of_isUnit_add {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (hab : IsUnit (a + b)) : IsUnit a ∨ IsUnit b := by
  by_contra h
  push Not at h
  have ham : a ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr h.1)
  have hbm : b ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal b).mpr (mem_nonunits_iff.mpr h.2)
  have hmem : a + b ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).add_mem ham hbm
  exact (IsLocalRing.notMem_maximalIdeal.mpr hab) hmem

/-- For any involutive endomorphism `τ : V ⟶ V` of an affine scheme `V` and any `τ`-invariant
open `W' ⊆ V` containing `x' : V`, there exists a `τ`-fixed global section `g : Γ(V, ⊤)` such
that `x' ∈ V.basicOpen g` and `V.basicOpen g ≤ W'`. -/
theorem exists_fixed_basicOpen_of_involutive {V : Scheme.{0}} [IsAffine V]
    (τ : V ⟶ V) (hτ : τ ≫ τ = 𝟙 V)
    (W' : V.Opens) (hW' : ∀ y : V, τ y ∈ W' ↔ y ∈ W')
    (x' : V) (hx' : x' ∈ W') :
    ∃ g : Γ(V, ⊤), τ.appTop g = g ∧ x' ∈ V.basicOpen g ∧ V.basicOpen g ≤ W' := by
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfW⟩ :=
    Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen V) hx'
  let f' : Γ(V, ⊤) := τ.appTop f
  have hτ_app_sq : ∀ a : Γ(V, ⊤), τ.appTop (τ.appTop a) = a := by
    intro a
    have hcomp : (τ ≫ τ).appTop = τ.appTop ≫ τ.appTop := Scheme.Hom.comp_appTop τ τ
    have hid : (𝟙 V : V ⟶ V).appTop = 𝟙 Γ(V, ⊤) := Scheme.Hom.id_appTop
    have h1 := congrArg (fun m : Γ(V, ⊤) ⟶ Γ(V, ⊤) => m a) (hcomp.symm.trans (by rw [hτ, hid]))
    exact h1
  have hpre_f : τ ⁻¹ᵁ V.basicOpen f = V.basicOpen f' := by
    exact Scheme.preimage_basicOpen_top τ f
  have hmem_f' : ∀ y : V, y ∈ V.basicOpen f' ↔ τ y ∈ V.basicOpen f := by
    intro y
    change y ∈ V.basicOpen f' ↔ y ∈ τ ⁻¹ᵁ V.basicOpen f
    rw [hpre_f]
  by_cases hτxf : τ x' ∈ V.basicOpen f
  · refine ⟨f * f', ?_, ?_, ?_⟩
    · rw [map_mul]
      change τ.appTop f * τ.appTop (τ.appTop f) = f * f'
      rw [hτ_app_sq f, mul_comm]
    · rw [Scheme.basicOpen_mul]
      exact ⟨hxf, (hmem_f' x').mpr hτxf⟩
    · rw [Scheme.basicOpen_mul]
      exact inf_le_left.trans hfW
  · refine ⟨f + f', ?_, ?_, ?_⟩
    · rw [map_add]
      change τ.appTop f + τ.appTop (τ.appTop f) = f + f'
      rw [hτ_app_sq f, add_comm]
    · rw [V.mem_basicOpen (f + f') x' (by trivial), map_add]
      have hu : IsUnit (V.presheaf.germ ⊤ x' (by trivial) f) :=
        (V.mem_basicOpen f x' (by trivial)).mp hxf
      have hnu : ¬IsUnit (V.presheaf.germ ⊤ x' (by trivial) f') := by
        rw [← V.mem_basicOpen f' x' (by trivial), hmem_f']
        exact hτxf
      exact isUnit_add_of_isUnit_of_not_isUnit hu hnu
    · intro y hy
      by_contra hyW
      have hτyW : τ y ∉ W' := fun h => hyW ((hW' y).mp h)
      have hyf : y ∉ V.basicOpen f := fun h => hyW (hfW h)
      have hyf' : y ∉ V.basicOpen f' := fun h => hτyW (hfW ((hmem_f' y).mp h))
      rw [V.mem_basicOpen (f + f') y (by trivial), map_add] at hy
      rcases isUnit_or_isUnit_of_isUnit_add hy with hu | hu'
      · exact hyf ((V.mem_basicOpen f y (by trivial)).mpr hu)
      · exact hyf' ((V.mem_basicOpen f' y (by trivial)).mpr hu')

end Variety.RealFormOperations

namespace RealForm

/-! ### Basic scheme properties of real forms -/

/-- Every real form has a Noetherian underlying Zariski space. -/
theorem Object.noetherian (X : Object) : NoetherianSpace X.X.scheme :=
  (Variety.ofComplex X.X).noetherian

/-- Every real form has a separated underlying scheme over `Spec ℤ`. -/
theorem Object.schemeSeparated (X : Object) : X.X.scheme.IsSeparated :=
  (Variety.ofComplex X.X).schemeSeparated

/-- The structure morphism `X.X.toC : X.X.scheme ⟶ Spec ℂ` is quasi-compact. -/
theorem Object.quasiCompact_toC (X : Object) : QuasiCompact X.X.toC :=
  (Variety.ofComplex X.X).quasiCompact_toBase

/-! ### Empty and point real forms -/

/-- The empty real form: the empty scheme over `Spec ℂ` with the trivial real structure. -/
def emptyObject : Object where
  X := (Variety.emptyObject ℂ).toComplex
  real :=
    { sigma := 1
      overConj := Scheme.empty_ext _ _
      sq := one_mul 1 }
  good x := (Variety.emptyObject_isEmpty ℂ).elim x

/-- The underlying scheme of `RealForm.emptyObject` is empty. -/
theorem emptyObject_isEmpty : IsEmpty emptyObject.X.scheme :=
  Variety.emptyObject_isEmpty ℂ

/-- The empty real form is affine. -/
theorem emptyObject_isAffine : IsAffine emptyObject.X.scheme :=
  Variety.emptyObject_isAffine ℂ

/-- The unique morphism from `RealForm.emptyObject` to any real form `X`. -/
def emptyTo (X : Object) : Morphism emptyObject X where
  hom :=
    { hom := Scheme.emptyTo X.X.scheme
      overC := Scheme.empty_ext _ _ }
  commutes := Scheme.empty_ext _ _

/-- Every morphism out of `RealForm.emptyObject` equals `emptyTo`. -/
theorem emptyTo_unique {X : Object} (f : Morphism emptyObject X) : f = emptyTo X := by
  ext
  exact Scheme.empty_ext _ _

/-- Every real form with empty underlying scheme is canonically isomorphic to `emptyObject`. -/
def isoEmptyOfIsEmpty (X : Object) (h : IsEmpty X.X.scheme) : Iso X emptyObject := by
  letI : IsEmpty X.X.scheme := h
  let e : X.X.scheme ≅ (∅ : Scheme.{0}) :=
    (isInitialOfIsEmpty (X := X.X.scheme)).uniqueUpToIso emptyIsInitial
  refine
    { iso := e
      overC := (isInitialOfIsEmpty (X := X.X.scheme)).hom_ext _ _
      commutes := (isInitialOfIsEmpty (X := X.X.scheme)).hom_ext _ _ }

/-- Any two real forms with empty underlying schemes are isomorphic. -/
def isoOfIsEmpty {X Y : Object} (hX : IsEmpty X.X.scheme) (hY : IsEmpty Y.X.scheme) : Iso X Y :=
  (isoEmptyOfIsEmpty X hX).trans (isoEmptyOfIsEmpty Y hY).symm

/-- A real form with empty underlying scheme has no real points. -/
theorem isEmpty_point_of_isEmpty {X : Object} (h : IsEmpty X.X.scheme) : IsEmpty (Point X) :=
  ⟨fun p => h.false (p.val.val (default : PrimeSpectrum ℂ))⟩

/-- `RealForm.emptyObject` has no real points. -/
theorem emptyObject_point_isEmpty : IsEmpty (Point emptyObject) :=
  isEmpty_point_of_isEmpty emptyObject_isEmpty

/-- The unit (point) real form `(Spec ℂ, specConj)`: the complexification of `Spec ℝ`. -/
def pointObject : Object where
  X := (Variety.pointObject ℂ).toComplex
  real :=
    { sigma := specConjAut
      overConj := by
        change specConj ≫ 𝟙 (Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) ≫ specConj
        simp
      sq := specConjAut_sq }
  good _ := ⟨⊤, @isAffineOpen_top _ (Variety.pointObject_isAffine ℂ), trivial, trivial⟩

/-- The unit real form `pointObject` is affine. -/
theorem pointObject_isAffine : IsAffine pointObject.X.scheme :=
  Variety.pointObject_isAffine ℂ

/-- The unique morphism from any real form `X` to `pointObject`. -/
def toPoint (X : Object) : Morphism X pointObject where
  hom :=
    { hom := X.X.toC
      overC := Category.comp_id _ }
  commutes := X.real.overConj

/-- Every morphism into `pointObject` equals `toPoint`. -/
theorem toPoint_unique {X : Object} (f : Morphism X pointObject) : f = toPoint X := by
  ext
  simpa only [toPoint, pointObject, Variety.pointObject, Variety.Object.toComplex,
    Category.comp_id] using f.hom.overC

/-- Any real form whose structure morphism `X.X.toC : X.X.scheme ⟶ Spec ℂ` is an isomorphism is
canonically isomorphic to `pointObject`. -/
def isoPointOfIsIso (X : Object) [IsIso X.X.toC] : Iso X pointObject where
  iso := asIso X.X.toC
  overC := Category.comp_id _
  commutes := X.real.overConj

/-- The real points of `pointObject` form a singleton. -/
def pointPointEquiv : Point pointObject ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ :=
    ⟨⟨𝟙 (Spec (.of ℂ)), by
        change 𝟙 (Spec (.of ℂ)) ≫ 𝟙 (Spec (.of ℂ)) = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
        rw [Category.id_comp, Variety.Basic.specMap_algebraMap_self]⟩, by
      apply Subtype.ext
      change specConj ≫ 𝟙 (Spec (.of ℂ)) ≫ specConj = 𝟙 (Spec (.of ℂ))
      rw [Category.id_comp, specConj_sq]⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    have hp : p.val.val ≫ 𝟙 (Spec (.of ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := p.val.property
    have hp' : p.val.val = 𝟙 (Spec (.of ℂ)) := by
      calc
        p.val.val = p.val.val ≫ 𝟙 (Spec (.of ℂ)) := (Category.comp_id _).symm
        _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := hp
        _ = 𝟙 (Spec (.of ℂ)) := Variety.Basic.specMap_algebraMap_self ℂ
    exact hp'.symm
  right_inv _ := rfl

/-! ### Real products: universal property, functoriality, and structural isomorphisms -/

/-- The reduced product of two affine real forms is affine. -/
theorem product_isAffine (X Y : Object) [IsAffine X.X.scheme] [IsAffine Y.X.scheme] :
    IsAffine (product X Y).X.scheme :=
  Variety.Products.reducedPullback_isAffine X.X.toC Y.X.toC

/-- Universal pairing morphism `W ⟶ product X Y` for real forms. -/
def productLift {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    Morphism W (product X Y) := by
  have : AlgebraicGeometry.IsReduced W.X.scheme := W.X.reduced
  refine
    { hom :=
        { hom := reducedPullbackLift X.X.toC Y.X.toC f.hom.hom g.hom.hom
            (by rw [f.hom.overC, g.hom.overC])
          overC := ?_ }
      commutes := ?_ }
  · change reducedPullbackLift X.X.toC Y.X.toC f.hom.hom g.hom.hom _ ≫
      (reducedPullbackFst X.X.toC Y.X.toC ≫ X.X.toC) = W.X.toC
    rw [← Category.assoc, reducedPullbackLift_fst, f.hom.overC]
  · change W.real.sigma.asIso.hom ≫
        reducedPullbackLift X.X.toC Y.X.toC f.hom.hom g.hom.hom _ =
      reducedPullbackLift X.X.toC Y.X.toC f.hom.hom g.hom.hom _ ≫
        (productRealStructure X Y).sigma.asIso.hom
    apply reducedPullback_hom_ext X.X.toC Y.X.toC
    · rw [Category.assoc, reducedPullbackLift_fst, Category.assoc, productRealStructure_fst,
        ← Category.assoc, reducedPullbackLift_fst, f.commutes]
    · rw [Category.assoc, reducedPullbackLift_snd, Category.assoc, productRealStructure_snd,
        ← Category.assoc, reducedPullbackLift_snd, g.commutes]

@[simp]
theorem productLift_fst {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productFst X Y).comp (productLift f g) = f := by
  have : AlgebraicGeometry.IsReduced W.X.scheme := W.X.reduced
  ext
  change (productLift f g).hom.hom ≫ (productFst X Y).hom.hom = f.hom.hom
  rw [productFst_hom]
  exact reducedPullbackLift_fst X.X.toC Y.X.toC f.hom.hom g.hom.hom
    (by rw [f.hom.overC, g.hom.overC])

@[simp]
theorem productLift_snd {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productSnd X Y).comp (productLift f g) = g := by
  have : AlgebraicGeometry.IsReduced W.X.scheme := W.X.reduced
  ext
  change (productLift f g).hom.hom ≫ (productSnd X Y).hom.hom = g.hom.hom
  rw [productSnd_hom]
  exact reducedPullbackLift_snd X.X.toC Y.X.toC f.hom.hom g.hom.hom
    (by rw [f.hom.overC, g.hom.overC])

@[reassoc (attr := simp)]
theorem productLift_hom_fst {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productLift f g).hom.hom ≫ (productFst X Y).hom.hom = f.hom.hom :=
  congrArg (fun m => m.hom.hom) (productLift_fst f g)

@[reassoc (attr := simp)]
theorem productLift_hom_snd {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productLift f g).hom.hom ≫ (productSnd X Y).hom.hom = g.hom.hom :=
  congrArg (fun m => m.hom.hom) (productLift_snd f g)

/-- Two morphisms of real forms into `product X Y` agree as soon as their compositions with both
projections agree. -/
theorem product_hom_ext {W X Y : Object} {a b : Morphism W (product X Y)}
    (hL : (productFst X Y).comp a = (productFst X Y).comp b)
    (hR : (productSnd X Y).comp a = (productSnd X Y).comp b) : a = b := by
  ext
  apply reducedPullback_hom_ext X.X.toC Y.X.toC
  · simpa only [Morphism.comp_hom, productFst_hom] using congrArg (fun m => m.hom.hom) hL
  · simpa only [Morphism.comp_hom, productSnd_hom] using congrArg (fun m => m.hom.hom) hR

/-- Uniqueness in the universal property of `RealForm.product X Y`. -/
theorem productLift_unique {W X Y : Object} (f : Morphism W X) (g : Morphism W Y)
    (m : Morphism W (product X Y))
    (hL : (productFst X Y).comp m = f) (hR : (productSnd X Y).comp m = g) :
    m = productLift f g :=
  product_hom_ext (hL.trans (productLift_fst f g).symm) (hR.trans (productLift_snd f g).symm)

@[simp]
theorem productMap_fst {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productFst X' Y').comp (productMap f g) = f.comp (productFst X Y) := by
  ext
  change (productMap f g).hom.hom ≫ (productFst X' Y').hom.hom = (productFst X Y).hom.hom ≫ f.hom.hom
  rw [productFst_hom, productFst_hom]
  exact reducedPullbackMap_fst X.X.toC Y.X.toC X'.X.toC Y'.X.toC
    f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm

@[simp]
theorem productMap_snd {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productSnd X' Y').comp (productMap f g) = g.comp (productSnd X Y) := by
  ext
  change (productMap f g).hom.hom ≫ (productSnd X' Y').hom.hom = (productSnd X Y).hom.hom ≫ g.hom.hom
  rw [productSnd_hom, productSnd_hom]
  exact reducedPullbackMap_snd X.X.toC Y.X.toC X'.X.toC Y'.X.toC
    f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm

@[reassoc (attr := simp)]
theorem productMap_hom_fst {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productMap f g).hom.hom ≫ (productFst X' Y').hom.hom = (productFst X Y).hom.hom ≫ f.hom.hom :=
  congrArg (fun m => m.hom.hom) (productMap_fst f g)

@[reassoc (attr := simp)]
theorem productMap_hom_snd {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productMap f g).hom.hom ≫ (productSnd X' Y').hom.hom = (productSnd X Y).hom.hom ≫ g.hom.hom :=
  congrArg (fun m => m.hom.hom) (productMap_snd f g)

@[simp]
theorem productMap_id (X Y : Object) :
    productMap (Morphism.id X) (Morphism.id Y) = Morphism.id (product X Y) := by
  apply product_hom_ext <;> simp

@[simp]
theorem productMap_comp {X X' X'' Y Y' Y'' : Object}
    (f' : Morphism X' X'') (f : Morphism X X')
    (g' : Morphism Y' Y'') (g : Morphism Y Y') :
    productMap (f'.comp f) (g'.comp g) = (productMap f' g').comp (productMap f g) := by
  apply product_hom_ext
  · ext
    simp only [Morphism.comp_hom, Category.assoc, productMap_hom_fst, productMap_hom_fst_assoc]
  · ext
    simp only [Morphism.comp_hom, Category.assoc, productMap_hom_snd, productMap_hom_snd_assoc]

/-- The reduced product of two equivariant immersions of real forms is an immersion. -/
theorem productMap_immersion {X X' Y Y' : Object}
    (f : Morphism X X') (g : Morphism Y Y')
    [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] :
    IsImmersion (productMap f g).hom.hom :=
  reducedPullbackMap_immersion X.X.toC Y.X.toC X'.X.toC Y'.X.toC
    f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm

/-- The scheme-point range of `productMap f g` is the intersection of the preimages of the ranges
of `f` and `g`. -/
theorem productMap_range {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    Set.range (productMap f g).hom.hom =
      (productFst X' Y').hom.hom ⁻¹' Set.range f.hom.hom ∩
        (productSnd X' Y').hom.hom ⁻¹' Set.range g.hom.hom := by
  rw [productFst_hom, productSnd_hom]
  exact reducedPullbackMap_range X.X.toC Y.X.toC X'.X.toC Y'.X.toC
    f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm

/-- Functorial action of `RealForm.product` on isomorphisms of real forms. -/
def productIso {X X' Y Y' : Object} (eX : Iso X X') (eY : Iso Y Y') :
    Iso (product X Y) (product X' Y') where
  iso :=
    { hom := (productMap eX.toMorphism eY.toMorphism).hom.hom
      inv := (productMap eX.invMorphism eY.invMorphism).hom.hom
      hom_inv_id := by
        have h : (productMap eX.invMorphism eY.invMorphism).comp
            (productMap eX.toMorphism eY.toMorphism) = Morphism.id (product X Y) := by
          rw [← productMap_comp, eX.invMorphism_comp_toMorphism, eY.invMorphism_comp_toMorphism,
            productMap_id]
        exact congrArg (fun m => m.hom.hom) h
      inv_hom_id := by
        have h : (productMap eX.toMorphism eY.toMorphism).comp
            (productMap eX.invMorphism eY.invMorphism) = Morphism.id (product X' Y') := by
          rw [← productMap_comp, eX.toMorphism_comp_invMorphism, eY.toMorphism_comp_invMorphism,
            productMap_id]
        exact congrArg (fun m => m.hom.hom) h }
  overC := (productMap eX.toMorphism eY.toMorphism).hom.overC
  commutes := (productMap eX.toMorphism eY.toMorphism).commutes

/-- Symmetry isomorphism `X ×_ℂ Y ≅ Y ×_ℂ X` of real forms. -/
def productSymm (X Y : Object) : Iso (product X Y) (product Y X) where
  iso :=
    { hom := (productLift (productSnd X Y) (productFst X Y)).hom.hom
      inv := (productLift (productSnd Y X) (productFst Y X)).hom.hom
      hom_inv_id := by
        have h : (productLift (productSnd Y X) (productFst Y X)).comp
            (productLift (productSnd X Y) (productFst X Y)) = Morphism.id (product X Y) := by
          apply product_hom_ext
          · rw [← Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
          · rw [← Morphism.comp_assoc, productLift_snd, productLift_fst, Morphism.comp_id]
        exact congrArg (fun m => m.hom.hom) h
      inv_hom_id := by
        have h : (productLift (productSnd X Y) (productFst X Y)).comp
            (productLift (productSnd Y X) (productFst Y X)) = Morphism.id (product Y X) := by
          apply product_hom_ext
          · rw [← Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
          · rw [← Morphism.comp_assoc, productLift_snd, productLift_fst, Morphism.comp_id]
        exact congrArg (fun m => m.hom.hom) h }
  overC := (productLift (productSnd X Y) (productFst X Y)).hom.overC
  commutes := (productLift (productSnd X Y) (productFst X Y)).commutes

@[simp]
theorem productSymm_fst (X Y : Object) :
    (productFst Y X).comp (productSymm X Y).toMorphism = productSnd X Y :=
  productLift_fst (productSnd X Y) (productFst X Y)

@[simp]
theorem productSymm_snd (X Y : Object) :
    (productSnd Y X).comp (productSymm X Y).toMorphism = productFst X Y :=
  productLift_snd (productSnd X Y) (productFst X Y)

/-- Associativity isomorphism `(X ×_ℂ Y) ×_ℂ Z ≅ X ×_ℂ (Y ×_ℂ Z)` of real forms. -/
def productAssoc (X Y Z : Object) :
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
      { hom := fwd.hom.hom
        inv := bwd.hom.hom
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
          exact congrArg (fun m => m.hom.hom) h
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
          exact congrArg (fun m => m.hom.hom) h }
    overC := fwd.hom.overC
    commutes := fwd.commutes }

/-- Left unit isomorphism `(Spec ℂ, specConj) ×_ℂ X ≅ X`. -/
def productPointLeft (X : Object) : Iso (product pointObject X) X :=
  let fwd : Morphism (product pointObject X) X := productSnd pointObject X
  let bwd : Morphism X (product pointObject X) := productLift (toPoint X) (Morphism.id X)
  { iso :=
      { hom := fwd.hom.hom
        inv := bwd.hom.hom
        hom_inv_id := by
          have h : bwd.comp fwd = Morphism.id (product pointObject X) := by
            apply product_hom_ext
            · exact (toPoint_unique _).trans (toPoint_unique _).symm
            · dsimp only [fwd, bwd]
              rw [← Morphism.comp_assoc, productLift_snd, Morphism.id_comp, Morphism.comp_id]
          exact congrArg (fun m => m.hom.hom) h
        inv_hom_id := by
          have h : fwd.comp bwd = Morphism.id X := by
            dsimp only [fwd, bwd]
            exact productLift_snd (toPoint X) (Morphism.id X)
          exact congrArg (fun m => m.hom.hom) h }
    overC := fwd.hom.overC
    commutes := fwd.commutes }

/-- Right unit isomorphism `X ×_ℂ (Spec ℂ, specConj) ≅ X`. -/
def productPointRight (X : Object) : Iso (product X pointObject) X :=
  (productSymm X pointObject).trans (productPointLeft X)

/-- Left empty-product isomorphism `∅ ×_ℂ X ≅ ∅`. -/
def productEmptyLeft (X : Object) : Iso (product emptyObject X) emptyObject :=
  isoEmptyOfIsEmpty (product emptyObject X)
    ⟨fun z => emptyObject_isEmpty.false ((productFst emptyObject X).hom.hom z)⟩

/-- Right empty-product isomorphism `X ×_ℂ ∅ ≅ ∅`. -/
def productEmptyRight (X : Object) : Iso (product X emptyObject) emptyObject :=
  (productSymm X emptyObject).trans (productEmptyLeft X)

/-! ### Conjugation-invariant subsets and invariant affine open neighborhoods -/

/-- A subset `S ⊆ X.X.scheme` of a real form `X` is conjugation-invariant if it is stable under
the involution `X.real.sigma`. -/
def IsInvariant (X : Object) (S : Set X.X.scheme) : Prop :=
  ∀ x : X.X.scheme, X.real.sigma.asIso.hom x ∈ S ↔ x ∈ S

namespace IsInvariant

theorem empty (X : Object) : IsInvariant X ∅ := fun _ => Iff.rfl

theorem univ (X : Object) : IsInvariant X Set.univ := fun _ => Iff.rfl

theorem compl {X : Object} {S : Set X.X.scheme} (hS : IsInvariant X S) : IsInvariant X Sᶜ :=
  fun x => not_congr (hS x)

theorem inter {X : Object} {S T : Set X.X.scheme} (hS : IsInvariant X S) (hT : IsInvariant X T) :
    IsInvariant X (S ∩ T) :=
  fun x => and_congr (hS x) (hT x)

theorem union {X : Object} {S T : Set X.X.scheme} (hS : IsInvariant X S) (hT : IsInvariant X T) :
    IsInvariant X (S ∪ T) :=
  fun x => or_congr (hS x) (hT x)

theorem sdiff {X : Object} {S T : Set X.X.scheme} (hS : IsInvariant X S) (hT : IsInvariant X T) :
    IsInvariant X (S \ T) :=
  hS.inter hT.compl

theorem iInter {X : Object} {ι : Sort*} {S : ι → Set X.X.scheme}
    (hS : ∀ i, IsInvariant X (S i)) : IsInvariant X (⋂ i, S i) := fun x => by
  simp only [Set.mem_iInter]
  exact forall_congr' (fun i => hS i x)

theorem iUnion {X : Object} {ι : Sort*} {S : ι → Set X.X.scheme}
    (hS : ∀ i, IsInvariant X (S i)) : IsInvariant X (⋃ i, S i) := fun x => by
  simp only [Set.mem_iUnion]
  exact exists_congr (fun i => hS i x)

theorem preimage_eq {X : Object} {S : Set X.X.scheme} (hS : IsInvariant X S) :
    X.real.sigma.asIso.hom ⁻¹' S = S :=
  Set.ext hS

theorem image_eq {X : Object} {S : Set X.X.scheme} (hS : IsInvariant X S) :
    X.real.sigma.asIso.hom '' S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hS y).mpr hy
  · intro hx
    refine ⟨X.real.sigma.asIso.hom x, (hS x).mpr hx, X.real.sigma_apply_apply x⟩

/-- The Zariski closure of a conjugation-invariant subset is conjugation-invariant. -/
theorem closure {X : Object} {S : Set X.X.scheme} (hS : IsInvariant X S) :
    IsInvariant X (_root_.closure S) := by
  let h := Scheme.homeoOfIso X.real.sigma.asIso
  have himg : h '' _root_.closure S = _root_.closure S := by
    rw [Homeomorph.image_closure h S]
    change _root_.closure (X.real.sigma.asIso.hom '' S) = _root_.closure S
    rw [hS.image_eq]
  intro x
  constructor
  · intro hx
    have h1 : X.real.sigma.asIso.hom (X.real.sigma.asIso.hom x) ∈ h '' _root_.closure S :=
      ⟨X.real.sigma.asIso.hom x, hx, rfl⟩
    rw [himg, X.real.sigma_apply_apply] at h1
    exact h1
  · intro hx
    have h1 : X.real.sigma.asIso.hom x ∈ h '' _root_.closure S := ⟨x, hx, rfl⟩
    rwa [himg] at h1

/-- The preimage of a conjugation-invariant subset along a morphism of real forms is
conjugation-invariant. -/
theorem preimage_morphism {X Y : Object} (f : Morphism X Y) {S : Set Y.X.scheme}
    (hS : IsInvariant Y S) : IsInvariant X (f.hom.hom ⁻¹' S) := by
  intro x
  have hcomm : f.hom.hom (X.real.sigma.asIso.hom x) = Y.real.sigma.asIso.hom (f.hom.hom x) :=
    congrArg (fun m => m x) f.commutes
  change f.hom.hom (X.real.sigma.asIso.hom x) ∈ S ↔ f.hom.hom x ∈ S
  rw [hcomm]
  exact hS (f.hom.hom x)

/-- The set-theoretic range of any morphism of real forms is conjugation-invariant. -/
theorem range_morphism {X Y : Object} (f : Morphism X Y) :
    IsInvariant Y (Set.range f.hom.hom) := by
  intro y
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨X.real.sigma.asIso.hom x, ?_⟩
    have hcomm : f.hom.hom (X.real.sigma.asIso.hom x) = Y.real.sigma.asIso.hom (f.hom.hom x) :=
      congrArg (fun m => m x) f.commutes
    rw [hcomm, hx, Y.real.sigma_apply_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨X.real.sigma.asIso.hom x, ?_⟩
    exact congrArg (fun m => m x) f.commutes

end IsInvariant

/-- Every point of a real form `X` lies in a conjugation-invariant affine open subset. -/
theorem exists_invariant_isAffineOpen_mem (X : Object) (x : X.X.scheme) :
    ∃ U : X.X.scheme.Opens,
      IsAffineOpen U ∧ IsInvariant X (U : Set X.X.scheme) ∧ x ∈ U := by
  have : X.X.scheme.IsSeparated := X.schemeSeparated
  obtain ⟨V, hV, hxV, hσxV⟩ := X.good x
  let U : X.X.scheme.Opens := V ⊓ (X.real.sigma.asIso.hom ⁻¹ᵁ V)
  refine ⟨U, hV.inf (hV.preimage X.real.sigma.asIso.hom), ?_, ⟨hxV, hσxV⟩⟩
  intro y
  change (X.real.sigma.asIso.hom y ∈ V ∧ X.real.sigma.asIso.hom (X.real.sigma.asIso.hom y) ∈ V) ↔
    (y ∈ V ∧ X.real.sigma.asIso.hom y ∈ V)
  rw [X.real.sigma_apply_apply]
  exact and_comm

/-- Every point of a conjugation-invariant open subset `W` of a real form `X` lies in a
conjugation-invariant affine open subset `U ≤ W`. -/
theorem exists_invariant_isAffineOpen_mem_and_subset (X : Object)
    (W : X.X.scheme.Opens) (hW : IsInvariant X (W : Set X.X.scheme))
    (x : X.X.scheme) (hx : x ∈ W) :
    ∃ U : X.X.scheme.Opens,
      IsAffineOpen U ∧ IsInvariant X (U : Set X.X.scheme) ∧ x ∈ U ∧ U ≤ W := by
  obtain ⟨V, hV, hVinv, hxV⟩ := exists_invariant_isAffineOpen_mem X x
  have : IsAffine V.toScheme := hV
  have hrange : Set.range (V.ι ≫ X.real.sigma.asIso.hom) ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (hVinv y.val).mpr y.property
  let τ : V.toScheme ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι (V.ι ≫ X.real.sigma.asIso.hom) hrange
  have hτ_fac : τ ≫ V.ι = V.ι ≫ X.real.sigma.asIso.hom :=
    IsOpenImmersion.lift_fac V.ι (V.ι ≫ X.real.sigma.asIso.hom) hrange
  have hτ_sq : τ ≫ τ = 𝟙 V.toScheme := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hτ_fac, ← Category.assoc, hτ_fac, Category.assoc,
      X.real.sigma_hom_comp_self, Category.comp_id, Category.id_comp]
  have hτ_val : ∀ y : V.toScheme, (τ y).val = X.real.sigma.asIso.hom y.val := fun y =>
    congrArg (fun m => m y) hτ_fac
  let W' : V.toScheme.Opens := V.ι ⁻¹ᵁ W
  have hW'_inv : ∀ y : V.toScheme, τ y ∈ W' ↔ y ∈ W' := fun y => by
    change (τ y).val ∈ W ↔ y.val ∈ W
    rw [hτ_val y]
    exact hW y.val
  let x' : V.toScheme := ⟨x, hxV⟩
  have hx' : x' ∈ W' := hx
  obtain ⟨g, hg_fix, hxg, hgW'⟩ :=
    Variety.RealFormOperations.exists_fixed_basicOpen_of_involutive τ hτ_sq W' hW'_inv x' hx'
  let B : V.toScheme.Opens := V.toScheme.basicOpen g
  have hB_aff : IsAffine B.toScheme := (isAffineOpen_top V.toScheme).basicOpen g
  let ιB : B.toScheme ⟶ X.X.scheme := B.ι ≫ V.ι
  let U : X.X.scheme.Opens := ιB.opensRange
  have hU_aff : IsAffineOpen U := isAffineOpen_opensRange ιB
  have hU_mem : ∀ z : X.X.scheme, z ∈ U ↔ ∃ hz : z ∈ V, (⟨z, hz⟩ : V.toScheme) ∈ B := by
    intro z
    change z ∈ Set.range (V.ι ∘ B.ι) ↔ _
    rw [Set.range_comp, Scheme.Opens.range_ι]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, hu⟩
    · rintro ⟨hz, hB⟩
      exact ⟨⟨z, hz⟩, hB, rfl⟩
  have hB_inv : ∀ y : V.toScheme, τ y ∈ B ↔ y ∈ B := fun y => by
    change y ∈ τ ⁻¹ᵁ V.toScheme.basicOpen g ↔ y ∈ V.toScheme.basicOpen g
    rw [Scheme.preimage_basicOpen_top τ g, hg_fix]
  refine ⟨U, hU_aff, ?_, ?_, ?_⟩
  · intro z
    change X.real.sigma.asIso.hom z ∈ U ↔ z ∈ U
    rw [hU_mem, hU_mem]
    constructor
    · rintro ⟨hσzV, hσzB⟩
      have hzV : z ∈ V := (hVinv z).mp hσzV
      refine ⟨hzV, ?_⟩
      have heq : (⟨X.real.sigma.asIso.hom z, hσzV⟩ : V.toScheme) = τ ⟨z, hzV⟩ :=
        Subtype.ext (hτ_val ⟨z, hzV⟩).symm
      rw [heq] at hσzB
      exact (hB_inv ⟨z, hzV⟩).mp hσzB
    · rintro ⟨hzV, hzB⟩
      have hσzV : X.real.sigma.asIso.hom z ∈ V := (hVinv z).mpr hzV
      refine ⟨hσzV, ?_⟩
      have heq : (⟨X.real.sigma.asIso.hom z, hσzV⟩ : V.toScheme) = τ ⟨z, hzV⟩ :=
        Subtype.ext (hτ_val ⟨z, hzV⟩).symm
      rw [heq]
      exact (hB_inv ⟨z, hzV⟩).mpr hzB
  · exact (hU_mem x).mpr ⟨hxV, hxg⟩
  · intro z hz
    obtain ⟨hzV, hzB⟩ := (hU_mem z).mp hz
    exact hgW' hzB

/-- Every conjugation-invariant open subset of a real form is a finite union of
conjugation-invariant affine opens. -/
theorem finite_invariant_affine_open_cover_of_isOpen (X : Object)
    (W : Set X.X.scheme) (hW : IsOpen W) (hInv : IsInvariant X W) :
    ∃ (n : ℕ) (U : Fin n → X.X.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) ∧
      (∀ i, IsInvariant X (U i : Set X.X.scheme)) ∧
      W = ⋃ i, (U i : Set X.X.scheme) := by
  let _ : NoetherianSpace X.X.scheme := X.noetherian
  have hpt : ∀ x : W, ∃ U : X.X.scheme.Opens,
      IsAffineOpen U ∧ IsInvariant X (U : Set X.X.scheme) ∧
        x.val ∈ U ∧ (U : Set X.X.scheme) ⊆ W := fun x => by
    obtain ⟨U, hU, hUinv, hxU, hUW⟩ :=
      exists_invariant_isAffineOpen_mem_and_subset X ⟨W, hW⟩ hInv x.val x.property
    exact ⟨U, hU, hUinv, hxU, hUW⟩
  choose V hV hVinv hmem hsub using hpt
  have hcov : W ⊆ ⋃ x : W, (V x : Set X.X.scheme) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact W).elim_finite_subcover
    (fun x : W => (V x : Set X.X.scheme)) (fun x => (V x).isOpen) hcov
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  refine ⟨n, fun i => V (e i).val, fun i => hV (e i).val, fun i => hVinv (e i).val, ?_⟩
  ext z
  constructor
  · intro hz
    have hzs := hs hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hzs
    obtain ⟨hxs, hzx⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxs⟩, ?_⟩
    change z ∈ (V (e (e.symm ⟨x, hxs⟩)).val : Set X.X.scheme)
    rw [e.apply_symm_apply]
    exact hzx
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact hsub (e i).val hi

/-- Every real form admits a finite open cover by conjugation-invariant affine opens. -/
theorem finite_invariant_affine_open_cover (X : Object) :
    ∃ (n : ℕ) (U : Fin n → X.X.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) ∧
      (∀ i, IsInvariant X (U i : Set X.X.scheme)) ∧
      (∀ x : X.X.scheme, ∃ i, x ∈ U i) := by
  obtain ⟨n, U, hU, hInv, huniv⟩ :=
    finite_invariant_affine_open_cover_of_isOpen X Set.univ isOpen_univ (IsInvariant.univ X)
  refine ⟨n, U, hU, hInv, fun x => ?_⟩
  have hx : x ∈ ⋃ i, (U i : Set X.X.scheme) := by
    rw [← huniv]
    trivial
  exact Set.mem_iUnion.mp hx

/-! ### Conjugation-invariant reduced immersed, closed, open, and locally closed subvarieties -/

section Immersions

attribute [local instance] ComplexVariety.reduced
attribute [local instance] reducedClosedScheme_isReduced reducedClosedInclusion_isClosedImmersion
attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion

/-- The induced real structure on a reduced scheme immersed in a real form `X` with
conjugation-invariant range. -/
def immersedRealStructure (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.X.scheme) [IsImmersion f] (hInv : IsInvariant X (Set.range f)) :
    RealStructure (Variety.immersedObject (Variety.ofComplex X.X) f).toComplex :=
  let hrange : Set.range (f ≫ X.real.sigma.asIso.hom) ⊆ Set.range f := by
    rintro _ ⟨y, rfl⟩
    exact (hInv (f y)).mpr ⟨y, rfl⟩
  let σ : Y ⟶ Y := reducedImmersionLift f (f ≫ X.real.sigma.asIso.hom) hrange
  have hσ_fac : σ ≫ f = f ≫ X.real.sigma.asIso.hom :=
    reducedImmersionLift_fac f (f ≫ X.real.sigma.asIso.hom) hrange
  have hσ_sq : σ ≫ σ = 𝟙 Y := by
    apply (cancel_mono f).mp
    rw [Category.assoc, hσ_fac, ← Category.assoc, hσ_fac, Category.assoc,
      X.real.sigma_hom_comp_self, Category.comp_id, Category.id_comp]
  { sigma := Aut.of
      { hom := σ
        inv := σ
        hom_inv_id := hσ_sq
        inv_hom_id := hσ_sq }
    overConj := by
      change σ ≫ (f ≫ X.X.toC) = (f ≫ X.X.toC) ≫ specConj
      rw [← Category.assoc, hσ_fac, Category.assoc, X.real.overConj, ← Category.assoc]
    sq := by
      apply Aut.ext
      apply CategoryTheory.Iso.ext
      exact hσ_sq }

theorem immersedRealStructure_fac (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.X.scheme) [IsImmersion f] (hInv : IsInvariant X (Set.range f)) :
    (immersedRealStructure X f hInv).sigma.asIso.hom ≫ f = f ≫ X.real.sigma.asIso.hom :=
  reducedImmersionLift_fac f (f ≫ X.real.sigma.asIso.hom) (by
    rintro _ ⟨y, rfl⟩
    exact (hInv (f y)).mpr ⟨y, rfl⟩)

/-- Any reduced scheme equipped with an immersion `f : Y ⟶ X.X.scheme` into a real form `X`
whose range is conjugation-invariant inherits a canonical real form structure (unique real
structure making `f` equivariant, together with the affine-orbit property `good`). -/
def immersedObject (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.X.scheme) [IsImmersion f] (hInv : IsInvariant X (Set.range f)) : Object where
  X := (Variety.immersedObject (Variety.ofComplex X.X) f).toComplex
  real := immersedRealStructure X f hInv
  good y := by
    have hσ_fac : (immersedRealStructure X f hInv).sigma.asIso.hom ≫ f =
        f ≫ X.real.sigma.asIso.hom := immersedRealStructure_fac X f hInv
    let S : Set X.X.scheme := Set.range f
    have hS : IsLocallyClosed S := f.isLocallyClosed_range
    let K : Set X.X.scheme := closure S \ S
    have hK_cl : IsClosed K := by
      simpa only [coborder, compl_compl] using hS.isOpen_coborder.isClosed_compl
    have hK_inv : IsInvariant X K := hInv.closure.sdiff hInv
    let W : X.X.scheme.Opens := ⟨Kᶜ, hK_cl.isOpen_compl⟩
    have hW_inv : IsInvariant X (W : Set X.X.scheme) := hK_inv.compl
    have hfyW : f y ∈ W := fun h => h.2 ⟨y, rfl⟩
    obtain ⟨U, hU, hUinv, hfyU, hUW⟩ :=
      exists_invariant_isAffineOpen_mem_and_subset X W hW_inv (f y) hfyW
    let V : Y.Opens := f ⁻¹ᵁ U
    have hyV : y ∈ V := hfyU
    have hσyV : (immersedRealStructure X f hInv).sigma.asIso.hom y ∈ V := by
      change f ((immersedRealStructure X f hInv).sigma.asIso.hom y) ∈ U
      have hcomm : f ((immersedRealStructure X f hInv).sigma.asIso.hom y) =
          X.real.sigma.asIso.hom (f y) := congrArg (fun m => m y) hσ_fac
      rw [hcomm]
      exact (hUinv (f y)).mpr hfyU
    have hV_aff : IsAffineOpen V := by
      have : IsAffine U.toScheme := hU
      have : AlgebraicGeometry.IsReduced V.toScheme := isReduced_of_isOpenImmersion V.ι
      have hVf_range : Set.range (V.ι ≫ f) ⊆ Set.range U.ι := by
        rintro _ ⟨v, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact v.property
      let f' : V.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (V.ι ≫ f) hVf_range
      have hf'_fac : f' ≫ U.ι = V.ι ≫ f := IsOpenImmersion.lift_fac U.ι (V.ι ≫ f) hVf_range
      have : IsImmersion (f' ≫ U.ι) := by rw [hf'_fac]; infer_instance
      have : IsImmersion f' := IsImmersion.of_comp f' U.ι
      have hrange_f' : Set.range f' = U.ι ⁻¹' closure S := by
        ext u
        constructor
        · rintro ⟨v, hv⟩
          have heq : U.ι (f' v) = U.ι u := congrArg U.ι hv
          have hf'v : U.ι (f' v) = f v.val := congrArg (fun m => m v) hf'_fac
          change U.ι u ∈ closure S
          rw [← heq, hf'v]
          exact subset_closure ⟨v.val, rfl⟩
        · intro hu
          have huW : u.val ∈ W := hUW u.property
          have huS : u.val ∈ S := by
            by_contra hnot
            exact huW ⟨hu, hnot⟩
          obtain ⟨z, hz⟩ := huS
          have hzV : z ∈ V := by
            change f z ∈ U
            rw [hz]
            exact u.property
          refine ⟨⟨z, hzV⟩, U.ι.isOpenEmbedding.injective ?_⟩
          have hf'z : U.ι (f' ⟨z, hzV⟩) = f z := congrArg (fun m => m ⟨z, hzV⟩) hf'_fac
          exact hf'z.trans hz
      have hf'_cl : IsClosedImmersion f' :=
        reduced_immersion_closed_of_range f'
          (by rw [hrange_f']; exact isClosed_closure.preimage U.ι.continuous)
      exact isAffine_of_isAffineHom f'
    exact ⟨V, hV_aff, hyV, hσyV⟩

/-- The canonical equivariant immersion morphism `immersedObject X f hInv ⟶ X`. -/
def immersedInclusion (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.X.scheme) [IsImmersion f] (hInv : IsInvariant X (Set.range f)) :
    Morphism (immersedObject X f hInv) X where
  hom := ⟨f, rfl⟩
  commutes := immersedRealStructure_fac X f hInv

@[simp]
theorem immersedInclusion_hom (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.X.scheme) [IsImmersion f] (hInv : IsInvariant X (Set.range f)) :
    (immersedInclusion X f hInv).hom.hom = f := rfl

theorem immersedInclusion_isImmersion (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.X.scheme) [IsImmersion f] (hInv : IsInvariant X (Set.range f)) :
    IsImmersion (immersedInclusion X f hInv).hom.hom :=
  inferInstanceAs (IsImmersion f)

/-- The canonical reduced closed subvariety of a real form `X` supported on a conjugation-invariant
closed subset `Z`. -/
def closedObject (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) : Object :=
  immersedObject X (reducedClosedInclusion Z) (by rwa [reducedClosedInclusion_range])

/-- The canonical equivariant closed immersion `closedObject X Z hInv ⟶ X`. -/
def closedInclusion (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    Morphism (closedObject X Z hInv) X :=
  immersedInclusion X (reducedClosedInclusion Z) (by rwa [reducedClosedInclusion_range])

@[simp]
theorem closedInclusion_hom (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    (closedInclusion X Z hInv).hom.hom = reducedClosedInclusion Z := rfl

theorem closedInclusion_isClosedImmersion (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    IsClosedImmersion (closedInclusion X Z hInv).hom.hom :=
  reducedClosedInclusion_isClosedImmersion Z

theorem closedInclusion_range (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    Set.range (closedInclusion X Z hInv).hom.hom = (Z : Set X.X.scheme) :=
  reducedClosedInclusion_range Z

/-- A conjugation-invariant closed subvariety of an affine real form is affine. -/
theorem closedObject_isAffine (X : Object) [IsAffine X.X.scheme]
    (Z : Closeds X.X.scheme) (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    IsAffine (closedObject X Z hInv).X.scheme :=
  isAffine_of_isAffineHom (reducedClosedInclusion Z)

/-- The canonical open subvariety of a real form `X` supported on a conjugation-invariant open
subset `U`. -/
def openObject (X : Object) (U : X.X.scheme.Opens)
    (hInv : IsInvariant X (U : Set X.X.scheme)) : Object :=
  letI : AlgebraicGeometry.IsReduced X.X.scheme := X.X.reduced
  letI : AlgebraicGeometry.IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  immersedObject X U.ι (by rwa [Scheme.Opens.range_ι])

/-- The canonical equivariant open immersion `openObject X U hInv ⟶ X`. -/
def openInclusion (X : Object) (U : X.X.scheme.Opens)
    (hInv : IsInvariant X (U : Set X.X.scheme)) :
    Morphism (openObject X U hInv) X :=
  letI : AlgebraicGeometry.IsReduced X.X.scheme := X.X.reduced
  letI : AlgebraicGeometry.IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  immersedInclusion X U.ι (by rwa [Scheme.Opens.range_ι])

@[simp]
theorem openInclusion_hom (X : Object) (U : X.X.scheme.Opens)
    (hInv : IsInvariant X (U : Set X.X.scheme)) :
    (openInclusion X U hInv).hom.hom = U.ι := rfl

theorem openInclusion_isOpenImmersion (X : Object) (U : X.X.scheme.Opens)
    (hInv : IsInvariant X (U : Set X.X.scheme)) :
    IsOpenImmersion (openInclusion X U hInv).hom.hom :=
  inferInstanceAs (IsOpenImmersion U.ι)

theorem openInclusion_range (X : Object) (U : X.X.scheme.Opens)
    (hInv : IsInvariant X (U : Set X.X.scheme)) :
    Set.range (openInclusion X U hInv).hom.hom = (U : Set X.X.scheme) :=
  Scheme.Opens.range_ι U

/-- A conjugation-invariant open subvariety supported on an affine open is affine. -/
theorem openObject_isAffine (X : Object) (U : X.X.scheme.Opens)
    (hInv : IsInvariant X (U : Set X.X.scheme)) (hU : IsAffineOpen U) :
    IsAffine (openObject X U hInv).X.scheme := hU

/-- The open complement of a closed subset `Z` of a real form `X`. -/
def closedComplementOpen (X : Object) (Z : Closeds X.X.scheme) : X.X.scheme.Opens :=
  ⟨(Z : Set X.X.scheme)ᶜ, Z.isClosed.isOpen_compl⟩

theorem closedComplementOpen_isInvariant (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    IsInvariant X (closedComplementOpen X Z : Set X.X.scheme) :=
  hInv.compl

/-- The open complement real form `X \ Z` of a conjugation-invariant closed subset `Z`. -/
def closedComplementObject (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) : Object :=
  openObject X (closedComplementOpen X Z) (closedComplementOpen_isInvariant X Z hInv)

/-- The canonical equivariant open immersion `X \ Z ⟶ X`. -/
def closedComplementInclusion (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    Morphism (closedComplementObject X Z hInv) X :=
  openInclusion X (closedComplementOpen X Z) (closedComplementOpen_isInvariant X Z hInv)

theorem closedComplementInclusion_isOpenImmersion (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    IsOpenImmersion (closedComplementInclusion X Z hInv).hom.hom :=
  openInclusion_isOpenImmersion X _ _

theorem closedComplementInclusion_range (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    Set.range (closedComplementInclusion X Z hInv).hom.hom = (Z : Set X.X.scheme)ᶜ :=
  openInclusion_range X _ _

theorem closedComplementInclusion_range_compl (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    Set.range (closedComplementInclusion X Z hInv).hom.hom =
      (Set.range (closedInclusion X Z hInv).hom.hom)ᶜ := by
  rw [closedComplementInclusion_range, closedInclusion_range]

/-- The open complement of the image of an equivariant closed immersion `i : Z ⟶ X`. -/
def complementOpen {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.hom.hom] :
    X.X.scheme.Opens :=
  ⟨(Set.range i.hom.hom)ᶜ, i.hom.hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem complementOpen_isInvariant {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.hom.hom] :
    IsInvariant X (complementOpen i : Set X.X.scheme) :=
  (IsInvariant.range_morphism i).compl

/-- The open complement real form `X \ i(Z)` of an equivariant closed immersion `i : Z ⟶ X`. -/
def complementObject {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.hom.hom] : Object :=
  openObject X (complementOpen i) (complementOpen_isInvariant i)

/-- The canonical equivariant open immersion `X \ i(Z) ⟶ X`. -/
def complementInclusion {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.hom.hom] :
    Morphism (complementObject i) X :=
  openInclusion X (complementOpen i) (complementOpen_isInvariant i)

theorem complementInclusion_isOpenImmersion {X Z : Object}
    (i : Morphism Z X) [IsClosedImmersion i.hom.hom] :
    IsOpenImmersion (complementInclusion i).hom.hom :=
  openInclusion_isOpenImmersion X _ _

theorem complementInclusion_range {X Z : Object}
    (i : Morphism Z X) [IsClosedImmersion i.hom.hom] :
    Set.range (complementInclusion i).hom.hom = (Set.range i.hom.hom)ᶜ :=
  openInclusion_range X _ _

/-- The canonical reduced locally closed subvariety of a real form `X` supported on a
conjugation-invariant locally closed subset `S ⊆ X.X.scheme`. -/
def locallyClosedObject (X : Object) (S : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hInv : IsInvariant X S) : Object :=
  immersedObject X (reducedLocallyClosedInclusion S hS)
    (by rwa [reducedLocallyClosedInclusion_range])

/-- The canonical equivariant immersion `locallyClosedObject X S hS hInv ⟶ X`. -/
def locallyClosedInclusion (X : Object) (S : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hInv : IsInvariant X S) :
    Morphism (locallyClosedObject X S hS hInv) X :=
  immersedInclusion X (reducedLocallyClosedInclusion S hS)
    (by rwa [reducedLocallyClosedInclusion_range])

@[simp]
theorem locallyClosedInclusion_hom (X : Object) (S : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hInv : IsInvariant X S) :
    (locallyClosedInclusion X S hS hInv).hom.hom = reducedLocallyClosedInclusion S hS := rfl

theorem locallyClosedInclusion_isImmersion (X : Object) (S : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hInv : IsInvariant X S) :
    IsImmersion (locallyClosedInclusion X S hS hInv).hom.hom :=
  reducedLocallyClosedInclusion_isImmersion S hS

theorem locallyClosedInclusion_range (X : Object) (S : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hInv : IsInvariant X S) :
    Set.range (locallyClosedInclusion X S hS hInv).hom.hom = S :=
  reducedLocallyClosedInclusion_range S hS

/-! ### Equivariant factorization through immersions and uniqueness up to isomorphism -/

/-- A morphism `g : Z ⟶ X` of real forms whose set-theoretic range lies in the range of an
equivariant immersion `f : Y ⟶ X` factors uniquely as a morphism of real forms through `f`. -/
def immersionLift {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (g : Morphism Z X) (h : Set.range g.hom.hom ⊆ Set.range f.hom.hom) : Morphism Z Y :=
  let L : Z.X.scheme ⟶ Y.X.scheme := reducedImmersionLift f.hom.hom g.hom.hom h
  have hL : L ≫ f.hom.hom = g.hom.hom := reducedImmersionLift_fac f.hom.hom g.hom.hom h
  { hom :=
      { hom := L
        overC := by rw [← f.hom.overC, ← Category.assoc, hL, g.hom.overC] }
    commutes := by
      apply (cancel_mono f.hom.hom).mp
      change (Z.real.sigma.asIso.hom ≫ L) ≫ f.hom.hom =
        (L ≫ Y.real.sigma.asIso.hom) ≫ f.hom.hom
      rw [Category.assoc, hL, Category.assoc, f.commutes, ← Category.assoc, hL, g.commutes] }

@[simp]
theorem immersionLift_fac {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (g : Morphism Z X) (h : Set.range g.hom.hom ⊆ Set.range f.hom.hom) :
    f.comp (immersionLift f g h) = g := by
  ext
  exact reducedImmersionLift_fac f.hom.hom g.hom.hom h

@[reassoc (attr := simp)]
theorem immersionLift_hom_fac {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (g : Morphism Z X) (h : Set.range g.hom.hom ⊆ Set.range f.hom.hom) :
    (immersionLift f g h).hom.hom ≫ f.hom.hom = g.hom.hom :=
  congrArg (fun m => m.hom.hom) (immersionLift_fac f g h)

/-- Uniqueness of the equivariant factorization through an immersion of real forms. -/
theorem immersionLift_unique {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (g : Morphism Z X) (h : Set.range g.hom.hom ⊆ Set.range f.hom.hom)
    (L : Morphism Z Y) (hL : f.comp L = g) : L = immersionLift f g h := by
  ext
  apply (cancel_mono f.hom.hom).mp
  rw [immersionLift_hom_fac]
  exact congrArg (fun m => m.hom.hom) hL

theorem immersionLift_isImmersion {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (g : Morphism Z X) [IsImmersion g.hom.hom] (h : Set.range g.hom.hom ⊆ Set.range f.hom.hom) :
    IsImmersion (immersionLift f g h).hom.hom := by
  have : IsImmersion ((immersionLift f g h).hom.hom ≫ f.hom.hom) := by
    rw [immersionLift_hom_fac]
    infer_instance
  exact IsImmersion.of_comp _ f.hom.hom

theorem immersionLift_range {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (g : Morphism Z X) (h : Set.range g.hom.hom ⊆ Set.range f.hom.hom) :
    Set.range (immersionLift f g h).hom.hom = f.hom.hom ⁻¹' Set.range g.hom.hom := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    have he := congrArg (fun m : Z.X.scheme ⟶ X.X.scheme => m z) (immersionLift_hom_fac f g h)
    change f.hom.hom ((immersionLift f g h).hom.hom z) ∈ Set.range g.hom.hom
    exact ⟨z, he.symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, f.hom.hom.isEmbedding.injective ?_⟩
    have he := congrArg (fun m : Z.X.scheme ⟶ X.X.scheme => m z) (immersionLift_hom_fac f g h)
    exact he.trans hz

/-- Any two equivariant immersions of real forms into `X` with the same scheme-point range are
canonically isomorphic as real forms over `X`. -/
def immersionIso {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] (h : Set.range f.hom.hom = Set.range g.hom.hom) :
    Iso Y Z :=
  let e := reducedImmersionIso f.hom.hom g.hom.hom h
  have he : e.hom ≫ g.hom.hom = f.hom.hom := reducedImmersionIso_fac f.hom.hom g.hom.hom h
  { iso := e
    overC := by rw [← g.hom.overC, ← Category.assoc, he, f.hom.overC]
    commutes := by
      apply (cancel_mono g.hom.hom).mp
      rw [Category.assoc, he, Category.assoc, g.commutes, ← Category.assoc, he, f.commutes] }

@[simp]
theorem immersionIso_fac {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] (h : Set.range f.hom.hom = Set.range g.hom.hom) :
    g.comp (immersionIso f g h).toMorphism = f := by
  ext
  exact reducedImmersionIso_fac f.hom.hom g.hom.hom h

@[reassoc (attr := simp)]
theorem immersionIso_hom_fac {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] (h : Set.range f.hom.hom = Set.range g.hom.hom) :
    (immersionIso f g h).iso.hom ≫ g.hom.hom = f.hom.hom :=
  congrArg (fun m => m.hom.hom) (immersionIso_fac f g h)

/-- Uniqueness of the equivariant isomorphism between two immersions with the same range over `X`. -/
theorem immersionIso_unique {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom.hom] [IsImmersion g.hom.hom] (h : Set.range f.hom.hom = Set.range g.hom.hom)
    (e : Iso Y Z) (he : g.comp e.toMorphism = f) : e = immersionIso f g h := by
  ext
  apply (cancel_mono g.hom.hom).mp
  rw [immersionIso_hom_fac]
  exact congrArg (fun m => m.hom.hom) he

/-- Any equivariant immersion `f : Y ⟶ X` with range `S` identifies `Y` canonically with
`locallyClosedObject X S hS hInv`. -/
def locallyClosedIso {X Y : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (S : Set X.X.scheme) (hS : IsLocallyClosed S) (hInv : IsInvariant X S)
    (h : Set.range f.hom.hom = S) :
    Iso Y (locallyClosedObject X S hS hInv) :=
  letI := locallyClosedInclusion_isImmersion X S hS hInv
  immersionIso f (locallyClosedInclusion X S hS hInv)
    (h.trans (locallyClosedInclusion_range X S hS hInv).symm)

/-- The canonical equivariant inclusion morphism between nested conjugation-invariant locally
closed subvarieties of `X`. -/
def locallyClosedMorphism (X : Object) {A B : Set X.X.scheme}
    (hA : IsLocallyClosed A) (hAinv : IsInvariant X A)
    (hB : IsLocallyClosed B) (hBinv : IsInvariant X B) (hAB : A ⊆ B) :
    Morphism (locallyClosedObject X A hA hAinv) (locallyClosedObject X B hB hBinv) :=
  letI := locallyClosedInclusion_isImmersion X B hB hBinv
  immersionLift (locallyClosedInclusion X B hB hBinv) (locallyClosedInclusion X A hA hAinv) (by
    rw [locallyClosedInclusion_range, locallyClosedInclusion_range]
    exact hAB)

@[simp]
theorem locallyClosedMorphism_fac (X : Object) {A B : Set X.X.scheme}
    (hA : IsLocallyClosed A) (hAinv : IsInvariant X A)
    (hB : IsLocallyClosed B) (hBinv : IsInvariant X B) (hAB : A ⊆ B) :
    (locallyClosedInclusion X B hB hBinv).comp (locallyClosedMorphism X hA hAinv hB hBinv hAB) =
      locallyClosedInclusion X A hA hAinv := by
  have := locallyClosedInclusion_isImmersion X B hB hBinv
  exact immersionLift_fac _ _ _

theorem locallyClosedMorphism_isImmersion (X : Object) {A B : Set X.X.scheme}
    (hA : IsLocallyClosed A) (hAinv : IsInvariant X A)
    (hB : IsLocallyClosed B) (hBinv : IsInvariant X B) (hAB : A ⊆ B) :
    IsImmersion (locallyClosedMorphism X hA hAinv hB hBinv hAB).hom.hom := by
  have := locallyClosedInclusion_isImmersion X A hA hAinv
  have := locallyClosedInclusion_isImmersion X B hB hBinv
  exact immersionLift_isImmersion _ _ _

theorem locallyClosedMorphism_range (X : Object) {A B : Set X.X.scheme}
    (hA : IsLocallyClosed A) (hAinv : IsInvariant X A)
    (hB : IsLocallyClosed B) (hBinv : IsInvariant X B) (hAB : A ⊆ B) :
    Set.range (locallyClosedMorphism X hA hAinv hB hBinv hAB).hom.hom =
      (locallyClosedInclusion X B hB hBinv).hom.hom ⁻¹' A := by
  have := locallyClosedInclusion_isImmersion X B hB hBinv
  rw [locallyClosedMorphism, immersionLift_range, locallyClosedInclusion_range]

/-- An equivariant immersion of real forms with closed range is a closed immersion. -/
theorem immersion_closed_of_range {X Y : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (hf : IsClosed (Set.range f.hom.hom)) : IsClosedImmersion f.hom.hom :=
  letI : AlgebraicGeometry.IsReduced Y.X.scheme := Y.X.reduced
  reduced_immersion_closed_of_range f.hom.hom hf

/-- An equivariant immersion of real forms with open range is an open immersion. -/
theorem immersion_open_of_range {X Y : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (hf : IsOpen (Set.range f.hom.hom)) : IsOpenImmersion f.hom.hom :=
  letI : AlgebraicGeometry.IsReduced Y.X.scheme := Y.X.reduced
  reduced_immersion_open_of_range f.hom.hom hf

/-! ### Real points of invariant subvarieties and complements -/

/-- An equivariant immersion of real forms induces an injective map on real points. -/
theorem pointMap_injective_of_immersion {X Y : Object} (f : Morphism Y X) [IsImmersion f.hom.hom] :
    Function.Injective (pointMap f) := by
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  apply (cancel_mono f.hom.hom).mp
  exact congrArg (fun r => r.val.val) hpq

/-- A real point of `X` lies in the image of an equivariant immersion `f : Y ⟶ X` if and only if
its underlying scheme point lies in `Set.range f.hom.hom`. -/
theorem mem_range_pointMap_of_immersion_iff {X Y : Object}
    (f : Morphism Y X) [IsImmersion f.hom.hom] (p : Point X) :
    p ∈ Set.range (pointMap f) ↔ p.val.val (default : PrimeSpectrum ℂ) ∈ Set.range f.hom.hom := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val.val (default : PrimeSpectrum ℂ), rfl⟩
  · intro hp
    have hR : Set.range p.val.val ⊆ Set.range f.hom.hom :=
      (Variety.Immersions.range_fieldSpec_subset_iff p.val.val (Set.range f.hom.hom)).mpr hp
    let L : Spec (.of ℂ) ⟶ Y.X.scheme := reducedImmersionLift f.hom.hom p.val.val hR
    have hL : L ≫ f.hom.hom = p.val.val := reducedImmersionLift_fac f.hom.hom p.val.val hR
    let qC : Y.X.Point (K := ℂ) :=
      ⟨L, by
        change L ≫ Y.X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
        rw [← f.hom.overC, ← Category.assoc, hL]
        exact p.val.property⟩
    have hq_fix : conjPoint Y qC = qC := by
      apply Subtype.ext
      apply (cancel_mono f.hom.hom).mp
      change (specConj ≫ L ≫ Y.real.sigma.asIso.hom) ≫ f.hom.hom = L ≫ f.hom.hom
      rw [Category.assoc, Category.assoc, f.commutes, ← Category.assoc L, hL]
      exact congrArg Subtype.val p.property
    refine ⟨⟨qC, hq_fix⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hL

/-- Canonical bijection between the real points of an equivariantly immersed subvariety
`f : Y ⟶ X` and the real points of `X` landing in `Set.range f.hom.hom`. -/
def pointImmersionEquiv {X Y : Object} (f : Morphism Y X) [IsImmersion f.hom.hom] :
    Point Y ≃ {p : Point X // p.val.val (default : PrimeSpectrum ℂ) ∈ Set.range f.hom.hom} where
  toFun q := ⟨pointMap f q, ⟨q.val.val (default : PrimeSpectrum ℂ), rfl⟩⟩
  invFun p :=
    let hR : Set.range p.val.val.val ⊆ Set.range f.hom.hom :=
      (Variety.Immersions.range_fieldSpec_subset_iff p.val.val.val (Set.range f.hom.hom)).mpr
        p.property
    let L : Spec (.of ℂ) ⟶ Y.X.scheme := reducedImmersionLift f.hom.hom p.val.val.val hR
    have hL : L ≫ f.hom.hom = p.val.val.val := reducedImmersionLift_fac f.hom.hom p.val.val.val hR
    let qC : Y.X.Point (K := ℂ) :=
      ⟨L, by
        change L ≫ Y.X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
        rw [← f.hom.overC, ← Category.assoc, hL]
        exact p.val.val.property⟩
    ⟨qC, by
      apply Subtype.ext
      apply (cancel_mono f.hom.hom).mp
      change (specConj ≫ L ≫ Y.real.sigma.asIso.hom) ≫ f.hom.hom = L ≫ f.hom.hom
      rw [Category.assoc, Category.assoc, f.commutes, ← Category.assoc L, hL]
      exact congrArg Subtype.val p.val.property⟩
  left_inv q := by
    apply pointMap_injective_of_immersion f
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [pointMap, ComplexVariety.Morphism.pointMap]
    exact reducedImmersionLift_fac _ _ _
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [pointMap, ComplexVariety.Morphism.pointMap]
    exact reducedImmersionLift_fac _ _ _

@[simp]
theorem pointImmersionEquiv_apply_val {X Y : Object} (f : Morphism Y X) [IsImmersion f.hom.hom]
    (q : Point Y) : (pointImmersionEquiv f q).val = pointMap f q := rfl

/-- Canonical bijection between the real points of `locallyClosedObject X S hS hInv` and the real
points of `X` landing in `S`. -/
def pointLocallyClosedEquiv (X : Object) (S : Set X.X.scheme)
    (hS : IsLocallyClosed S) (hInv : IsInvariant X S) :
    Point (locallyClosedObject X S hS hInv) ≃
      {p : Point X // p.val.val (default : PrimeSpectrum ℂ) ∈ S} :=
  letI := locallyClosedInclusion_isImmersion X S hS hInv
  (pointImmersionEquiv (locallyClosedInclusion X S hS hInv)).trans
    (Equiv.subtypeEquivRight (fun p => by rw [locallyClosedInclusion_range]))

/-- Canonical bijection between the real points of `closedObject X Z hInv` and the real points of
`X` landing in `Z`. -/
def pointClosedEquiv (X : Object) (Z : Closeds X.X.scheme)
    (hInv : IsInvariant X (Z : Set X.X.scheme)) :
    Point (closedObject X Z hInv) ≃
      {p : Point X // p.val.val (default : PrimeSpectrum ℂ) ∈ (Z : Set X.X.scheme)} :=
  letI := closedInclusion_isClosedImmersion X Z hInv
  (pointImmersionEquiv (closedInclusion X Z hInv)).trans
    (Equiv.subtypeEquivRight (fun p => by rw [closedInclusion_range]))

/-- Canonical bijection between the real points of `openObject X U hInv` and the real points of
`X` landing in `U`. -/
def pointOpenEquiv (X : Object) (U : X.X.scheme.Opens)
    (hInv : IsInvariant X (U : Set X.X.scheme)) :
    Point (openObject X U hInv) ≃
      {p : Point X // p.val.val (default : PrimeSpectrum ℂ) ∈ (U : Set X.X.scheme)} :=
  letI := openInclusion_isOpenImmersion X U hInv
  (pointImmersionEquiv (openInclusion X U hInv)).trans
    (Equiv.subtypeEquivRight (fun p => by rw [openInclusion_range]))

/-- Complementary equivariant immersions partition the real points of `X` into a disjoint sum. -/
def pointClosedOpenEquiv {X Y Z : Object} (i : Morphism Y X) (j : Morphism Z X)
    [IsImmersion i.hom.hom] [IsImmersion j.hom.hom]
    (hcomp : Set.range j.hom.hom = (Set.range i.hom.hom)ᶜ) :
    Point Y ⊕ Point Z ≃ Point X :=
  (Equiv.sumCongr (pointImmersionEquiv i)
    ((pointImmersionEquiv j).trans
      (Equiv.subtypeEquivRight (fun p => by rw [hcomp]; rfl)))).trans
    (Equiv.sumCompl (fun p : Point X => p.val.val (default : PrimeSpectrum ℂ) ∈ Set.range i.hom.hom))

@[simp]
theorem pointClosedOpenEquiv_inl {X Y Z : Object} (i : Morphism Y X) (j : Morphism Z X)
    [IsImmersion i.hom.hom] [IsImmersion j.hom.hom]
    (hcomp : Set.range j.hom.hom = (Set.range i.hom.hom)ᶜ) (p : Point Y) :
    pointClosedOpenEquiv i j hcomp (Sum.inl p) = pointMap i p := rfl

@[simp]
theorem pointClosedOpenEquiv_inr {X Y Z : Object} (i : Morphism Y X) (j : Morphism Z X)
    [IsImmersion i.hom.hom] [IsImmersion j.hom.hom]
    (hcomp : Set.range j.hom.hom = (Set.range i.hom.hom)ᶜ) (q : Point Z) :
    pointClosedOpenEquiv i j hcomp (Sum.inr q) = pointMap j q := rfl

end Immersions

end RealForm

end MotivicMilnor.Section3
