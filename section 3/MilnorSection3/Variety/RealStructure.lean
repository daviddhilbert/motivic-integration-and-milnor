import MilnorSection3.Variety.Basic
import FubiniTheorems.Decomposition.ReducedSchemeProducts
import FubiniTheorems.Decomposition.ReducedPullbackMaps

/-!
# Section 3 · Algebraic real structures, real forms, and real points

Formalization of algebraic real structures on complex varieties, the category of real forms
(complex varieties with an algebraic real structure and affine-orbit neighborhoods), and their
real points, corresponding to the opening paragraphs of Section 3.2 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

Conventions:

* The paper's antiholomorphic involution is formalized algebraically as a `RealStructure X`: a
  scheme automorphism `σ : Aut X.scheme` covering complex conjugation `specConj : Spec ℂ ⟶ Spec ℂ`
  with `σ * σ = 1`.
* `RealForm.Object` pairs a `ComplexVariety` with a `RealStructure` and the affine-orbit condition
  (every scheme point `x` and its conjugate `σ(x)` lie in a common affine open, which for
  quasi-projective varieties is automatic).
* `RealForm.Morphism` and `RealForm.Iso` are morphisms and isomorphisms over `Spec ℂ` commuting
  with `σ`, with identity, composition, inverses, a `Category RealForm.Object` instance, and
  conversion between bundled `RealForm.Iso` and categorical isomorphisms.
* `RealForm.conjPoint X` acts on the complex points `X.X.Point (K := ℂ)` by
  `p ↦ specConj ≫ p ≫ σ` (using **both** conjugations so that the result remains a morphism over
  `Spec ℂ`), and `RealForm.Point X` is its subtype of fixed points. Taking fixed points of `σ` on
  the underlying topological space of the scheme would give the wrong set (for instance, a
  conjugation-invariant nonreal prime or generic point can be fixed topologically).
* `RealForm.product` constructs the reduced fibre product of two real forms over `Spec ℂ` with
  the induced diagonal real structure and inherited affine-orbit property, together with
  `RealForm.ProductPresentation`, functoriality of `RealForm.Point`, and the product compatibility
  bijection `RealForm.pointProductEquiv : Point (product X Y) ≃ Point X × Point Y`.

## Namespace conventions

* `specConj`, `specConj_sq`, `specConjAut`, and `RealStructure` live in `MotivicMilnor.Section3`.
* Auxiliary lemmas for `RealStructure` and reduced pullbacks live in
  `MotivicMilnor.Section3.RealStructure`.
* Real forms, morphisms, isomorphisms, real points, and products live in
  `MotivicMilnor.Section3.RealForm`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

/-! ### Complex conjugation on `Spec ℂ` -/

/-- The scheme automorphism of `Spec ℂ` induced by complex conjugation `ℂ ≃ₐ[ℝ] ℂ`.

Formalizes the base conjugation `c` on `Spec ℂ` in Section 3.2 of
*Motivic integration and Milnor fiber*. -/
def specConj : Spec (.of ℂ) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom Complex.conjAe.toRingHom)

/-- Complex conjugation on `Spec ℂ` is an involution: `specConj ≫ specConj = 𝟙 (Spec ℂ)`. -/
@[reassoc (attr := simp)]
theorem specConj_sq : specConj ≫ specConj = 𝟙 (Spec (.of ℂ)) := by
  unfold specConj
  rw [← Spec.map_comp]
  have h :
      CommRingCat.ofHom Complex.conjAe.toRingHom ≫ CommRingCat.ofHom Complex.conjAe.toRingHom =
        𝟙 (CommRingCat.of ℂ) := by
    ext z
    exact Complex.conj_conj z
  rw [h, Spec.map_id]

/-- Complex conjugation on `Spec ℂ`, bundled as an element of `Aut (Spec ℂ)`. -/
def specConjAut : Aut (Spec (.of ℂ)) :=
  Aut.of
    { hom := specConj
      inv := specConj
      hom_inv_id := specConj_sq
      inv_hom_id := specConj_sq }

@[simp]
theorem specConjAut_hom : specConjAut.asIso.hom = specConj := rfl

@[simp]
theorem specConjAut_inv : specConjAut.asIso.inv = specConj := rfl

@[simp]
theorem specConjAut_sq : specConjAut * specConjAut = 1 := by
  apply Aut.ext
  apply Iso.ext
  exact specConj_sq

@[simp]
theorem specConjAut_inv_eq : specConjAut⁻¹ = specConjAut :=
  inv_eq_of_mul_eq_one_left specConjAut_sq

/-! ### Algebraic real structures on complex varieties -/

/-- An algebraic real structure on a complex variety `X`: an involutive scheme automorphism
`sigma : Aut X.scheme` covering complex conjugation `specConj : Spec ℂ ⟶ Spec ℂ` so that it
provides a genuine algebraic descent datum. -/
structure RealStructure (X : ComplexVariety) where
  /-- The involutive scheme automorphism `σ : Aut X.scheme`. -/
  sigma : Aut X.scheme
  /-- `σ` covers complex conjugation on `Spec ℂ`. -/
  overConj : sigma.asIso.hom ≫ X.toC = X.toC ≫ specConj
  /-- `σ` is an involution (`σ² = 1`). -/
  sq : sigma * sigma = 1

attribute [reassoc (attr := simp)] RealStructure.overConj

namespace RealStructure

@[ext]
theorem ext {X : ComplexVariety} {r₁ r₂ : RealStructure X} (h : r₁.sigma = r₂.sigma) :
    r₁ = r₂ := by
  cases r₁
  cases r₂
  cases h
  rfl

@[simp]
theorem sigma_inv {X : ComplexVariety} (r : RealStructure X) : r.sigma⁻¹ = r.sigma :=
  inv_eq_of_mul_eq_one_left r.sq

@[reassoc (attr := simp)]
theorem sigma_hom_comp_self {X : ComplexVariety} (r : RealStructure X) :
    r.sigma.asIso.hom ≫ r.sigma.asIso.hom = 𝟙 X.scheme := by
  have h := congrArg (fun a : Aut X.scheme => a.asIso.hom) r.sq
  exact h

@[simp]
theorem sigma_inv_eq_hom {X : ComplexVariety} (r : RealStructure X) :
    r.sigma.asIso.inv = r.sigma.asIso.hom := by
  have h := congrArg (fun a : Aut X.scheme => a.asIso.hom) r.sigma_inv
  exact h

@[reassoc (attr := simp)]
theorem overConj_inv {X : ComplexVariety} (r : RealStructure X) :
    r.sigma.asIso.inv ≫ X.toC = X.toC ≫ specConj := by
  rw [r.sigma_inv_eq_hom]
  exact r.overConj

@[simp]
theorem sigma_apply_apply {X : ComplexVariety} (r : RealStructure X) (x : X.scheme) :
    r.sigma.asIso.hom (r.sigma.asIso.hom x) = x := by
  have h := congrArg (fun m : X.scheme ⟶ X.scheme => m x) r.sigma_hom_comp_self
  exact h

theorem sigma_involutive {X : ComplexVariety} (r : RealStructure X) :
    Function.Involutive r.sigma.asIso.hom :=
  r.sigma_apply_apply

/-! #### Auxiliary reduced-pullback properties (shared with complexification) -/

/-- In a pullback over an affine base `Z`, the intersection of the preimages of affine opens
`U ⊆ X` and `V ⊆ Y` is an affine open. -/
theorem pullback_isAffineOpen_inf {X Y Z : Scheme.{0}} [IsAffine Z]
    (f : X ⟶ Z) (g : Y ⟶ Z)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  let f' : U.toScheme ⟶ Z := U.ι ≫ f
  let g' : V.toScheme ⟶ Z := V.ι ≫ g
  have : IsAffineHom g' := (HasAffineProperty.iff_of_isAffine (P := @IsAffineHom)).mpr hV
  have : IsAffine (pullback f' g') := inferInstance
  let p : pullback f' g' ⟶ pullback f g :=
    pullback.map f' g' f g U.ι V.ι (𝟙 Z) (by simp [f']) (by simp [g'])
  have : IsOpenImmersion p :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance
      (by simp [f']) (by simp [g'])
  convert isAffineOpen_opensRange p
  apply Opens.ext
  change ((pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V : (pullback f g).Opens) : Set _) =
    Set.range p
  rw [Scheme.Pullback.range_map]
  simp

/-- In a reduced pullback over an affine base `Z`, the intersection of the preimages of affine
opens `U ⊆ X` and `V ⊆ Y` is an affine open. -/
theorem reducedPullback_isAffineOpen_inf {X Y Z : Scheme.{0}} [IsAffine Z]
    (f : X ⟶ Z) (g : Y ⟶ Z)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (reducedPullbackFst f g ⁻¹ᵁ U ⊓ reducedPullbackSnd f g ⁻¹ᵁ V) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have hW : IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) :=
    pullback_isAffineOpen_inf f g hU hV
  have hpre :
      schemeReductionMap (pullback f g) ⁻¹ᵁ
          (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) =
        reducedPullbackFst f g ⁻¹ᵁ U ⊓ reducedPullbackSnd f g ⁻¹ᵁ V := by
    apply Opens.ext
    rfl
  rw [← hpre]
  exact hW.preimage (schemeReductionMap (pullback f g))

/-- A reduced pullback `reducedPullback f g` is quasi-compact (`CompactSpace`) whenever `f` is
quasi-compact and `Y` is quasi-compact. -/
theorem reducedPullback_compactSpace {X Y Z : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f] [CompactSpace Y] :
    CompactSpace (reducedPullback f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : CompactSpace ↑(pullback f g) := inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace (schemeReductionMap (pullback f g))

/-- The first projection `reducedPullbackFst f g` is an affine morphism whenever `g` is affine. -/
theorem reducedPullbackFst_isAffineHom {X Y Z : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsAffineHom g] :
    IsAffineHom (reducedPullbackFst f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : IsAffineHom (pullback.fst f g) := MorphismProperty.pullback_fst f g inferInstance
  unfold reducedPullbackFst
  infer_instance

/-- The second projection `reducedPullbackSnd f g` is locally of finite type whenever `f` is. -/
theorem reducedPullbackSnd_locallyOfFiniteType {X Y Z : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [LocallyOfFiniteType f] :
    LocallyOfFiniteType (reducedPullbackSnd f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : LocallyOfFiniteType (pullback.snd f g) :=
    MorphismProperty.pullback_snd f g inferInstance
  unfold reducedPullbackSnd
  infer_instance

/-- The second projection `reducedPullbackSnd f g` is separated whenever `f` is. -/
theorem reducedPullbackSnd_isSeparated {X Y Z : Scheme.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsSeparated f] :
    IsSeparated (reducedPullbackSnd f g) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f g)) :=
    schemeReductionMap_isClosedImmersion _
  have : IsSeparated (pullback.snd f g) :=
    MorphismProperty.pullback_snd f g inferInstance
  unfold reducedPullbackSnd
  infer_instance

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

end RealStructure

/-! ### The category of real forms and their real points -/

namespace RealForm

/-- A complex variety equipped with an algebraic real structure whose conjugation orbits admit
affine neighborhoods.

Formalizes the objects of the category of complex varieties endowed with an antiholomorphic
involution in Section 3.2 of *Motivic integration and Milnor fiber* (carrying the affine-orbit
condition `good`, which holds automatically for quasi-projective varieties and for
complexifications of real varieties). -/
structure Object where
  /-- The underlying complex variety. -/
  X : ComplexVariety
  /-- The algebraic real structure on `X`. -/
  real : RealStructure X
  /-- Every scheme point and its conjugate lie in a common affine open subset. -/
  good :
    ∀ x : X.scheme, ∃ U : X.scheme.Opens,
      IsAffineOpen U ∧ x ∈ U ∧ real.sigma.asIso.hom x ∈ U

/-- A morphism of real forms: a morphism of underlying complex varieties over `Spec ℂ` commuting
with the real structures. -/
structure Morphism (X Y : Object) where
  /-- The underlying morphism of complex varieties over `Spec ℂ`. -/
  hom : X.X.Morphism Y.X
  /-- Equivariance with respect to the real structures. -/
  commutes :
    X.real.sigma.asIso.hom ≫ hom.hom =
      hom.hom ≫ Y.real.sigma.asIso.hom

attribute [reassoc (attr := simp)] Morphism.commutes

namespace Morphism

@[ext]
theorem ext {X Y : Object} {f g : Morphism X Y} (h : f.hom.hom = g.hom.hom) : f = g := by
  cases f with | mk hf hc =>
  cases g with | mk hg hd =>
  cases hf
  cases hg
  cases h
  rfl

/-- The identity morphism of a real form. -/
def id (X : Object) : Morphism X X where
  hom := ⟨𝟙 X.X.scheme, Category.id_comp _⟩
  commutes := by simp

/-- Composition of morphisms of real forms, in function order (`(g.comp f).hom.hom = f.hom.hom ≫ g.hom.hom`). -/
def comp {X Y Z : Object} (g : Morphism Y Z) (f : Morphism X Y) : Morphism X Z where
  hom :=
    { hom := f.hom.hom ≫ g.hom.hom
      overC := by rw [Category.assoc, g.hom.overC, f.hom.overC] }
  commutes := by
    rw [← Category.assoc, f.commutes, Category.assoc, g.commutes, ← Category.assoc]

@[simp]
theorem id_hom (X : Object) : (Morphism.id X).hom.hom = 𝟙 X.X.scheme := rfl

@[simp]
theorem comp_hom {X Y Z : Object} (g : Morphism Y Z) (f : Morphism X Y) :
    (g.comp f).hom.hom = f.hom.hom ≫ g.hom.hom := rfl

@[simp]
theorem id_comp {X Y : Object} (f : Morphism X Y) : (Morphism.id Y).comp f = f := by
  ext
  exact Category.comp_id _

@[simp]
theorem comp_id {X Y : Object} (f : Morphism X Y) : f.comp (Morphism.id X) = f := by
  ext
  exact Category.id_comp _

@[simp]
theorem comp_assoc {W X Y Z : Object}
    (h : Morphism Y Z) (g : Morphism X Y) (f : Morphism W X) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext
  exact (Category.assoc _ _ _).symm

end Morphism

/-- An isomorphism of real forms: an isomorphism of underlying schemes over `Spec ℂ` commuting
with the real structures. -/
structure Iso (X Y : Object) where
  /-- The underlying isomorphism of schemes. -/
  iso : X.X.scheme ≅ Y.X.scheme
  /-- Compatibility of the forward morphism with the structure morphisms to `Spec ℂ`. -/
  overC : iso.hom ≫ Y.X.toC = X.X.toC
  /-- Equivariance of the forward morphism with respect to the real structures. -/
  commutes :
    X.real.sigma.asIso.hom ≫ iso.hom =
      iso.hom ≫ Y.real.sigma.asIso.hom

attribute [reassoc (attr := simp)] Iso.overC Iso.commutes

namespace Iso

@[ext]
theorem ext {X Y : Object} {e₁ e₂ : Iso X Y} (h : e₁.iso.hom = e₂.iso.hom) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr
  exact CategoryTheory.Iso.ext h

/-- The inverse of a real-form isomorphism commutes with the structure morphisms to `Spec ℂ`. -/
@[reassoc (attr := simp)]
theorem inv_overC {X Y : Object} (e : Iso X Y) :
    e.iso.inv ≫ X.X.toC = Y.X.toC := by
  rw [← e.overC, ← Category.assoc, e.iso.inv_hom_id, Category.id_comp]

/-- The inverse of a real-form isomorphism commutes with the real structures. -/
@[reassoc (attr := simp)]
theorem inv_commutes {X Y : Object} (e : Iso X Y) :
    Y.real.sigma.asIso.hom ≫ e.iso.inv = e.iso.inv ≫ X.real.sigma.asIso.hom := by
  apply (cancel_mono e.iso.hom).mp
  calc
    (Y.real.sigma.asIso.hom ≫ e.iso.inv) ≫ e.iso.hom
        = Y.real.sigma.asIso.hom := by simp
    _ = e.iso.inv ≫ (e.iso.hom ≫ Y.real.sigma.asIso.hom) := by simp
    _ = e.iso.inv ≫ (X.real.sigma.asIso.hom ≫ e.iso.hom) := by rw [e.commutes]
    _ = (e.iso.inv ≫ X.real.sigma.asIso.hom) ≫ e.iso.hom := (Category.assoc _ _ _).symm

/-- The forward morphism underlying a real-form isomorphism. -/
def toMorphism {X Y : Object} (e : Iso X Y) : Morphism X Y where
  hom := ⟨e.iso.hom, e.overC⟩
  commutes := e.commutes

/-- The inverse morphism underlying a real-form isomorphism. -/
def invMorphism {X Y : Object} (e : Iso X Y) : Morphism Y X where
  hom := ⟨e.iso.inv, e.inv_overC⟩
  commutes := e.inv_commutes

/-- The identity isomorphism of a real form. -/
def refl (X : Object) : Iso X X where
  iso := CategoryTheory.Iso.refl X.X.scheme
  overC := Category.id_comp _
  commutes := by simp

/-- The inverse of an isomorphism of real forms. -/
def symm {X Y : Object} (e : Iso X Y) : Iso Y X where
  iso := e.iso.symm
  overC := e.inv_overC
  commutes := e.inv_commutes

/-- Composition (in diagrammatic order) of isomorphisms of real forms. -/
def trans {X Y Z : Object} (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z where
  iso := e₁.iso ≪≫ e₂.iso
  overC := by
    change (e₁.iso.hom ≫ e₂.iso.hom) ≫ Z.X.toC = X.X.toC
    rw [Category.assoc, e₂.overC, e₁.overC]
  commutes := by
    change X.real.sigma.asIso.hom ≫ (e₁.iso.hom ≫ e₂.iso.hom) =
      (e₁.iso.hom ≫ e₂.iso.hom) ≫ Z.real.sigma.asIso.hom
    rw [← Category.assoc, e₁.commutes, Category.assoc, e₂.commutes, ← Category.assoc]

@[simp]
theorem toMorphism_hom {X Y : Object} (e : Iso X Y) : e.toMorphism.hom.hom = e.iso.hom := rfl

@[simp]
theorem invMorphism_hom {X Y : Object} (e : Iso X Y) : e.invMorphism.hom.hom = e.iso.inv := rfl

@[simp]
theorem refl_iso (X : Object) : (Iso.refl X).iso = CategoryTheory.Iso.refl X.X.scheme := rfl

@[simp]
theorem symm_iso {X Y : Object} (e : Iso X Y) : e.symm.iso = e.iso.symm := rfl

@[simp]
theorem trans_iso {X Y Z : Object} (e₁ : Iso X Y) (e₂ : Iso Y Z) :
    (e₁.trans e₂).iso = e₁.iso ≪≫ e₂.iso := rfl

@[simp]
theorem symm_symm {X Y : Object} (e : Iso X Y) : e.symm.symm = e := by
  ext
  rfl

@[simp]
theorem invMorphism_comp_toMorphism {X Y : Object} (e : Iso X Y) :
    e.invMorphism.comp e.toMorphism = Morphism.id X := by
  ext
  exact e.iso.hom_inv_id

@[simp]
theorem toMorphism_comp_invMorphism {X Y : Object} (e : Iso X Y) :
    e.toMorphism.comp e.invMorphism = Morphism.id Y := by
  ext
  exact e.iso.inv_hom_id

end Iso

/-- Real forms and their equivariant morphisms over `Spec ℂ` form a category. -/
instance instCategoryObject : Category Object where
  Hom X Y := Morphism X Y
  id X := Morphism.id X
  comp f g := Morphism.comp g f
  id_comp f := Morphism.comp_id f
  comp_id f := Morphism.id_comp f
  assoc f g h := (Morphism.comp_assoc h g f).symm

@[simp]
theorem category_id_hom (X : Object) :
    (𝟙 X : Morphism X X).hom.hom = 𝟙 X.X.scheme := rfl

@[simp]
theorem category_comp_hom {X Y Z : Object} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.hom = f.hom.hom ≫ g.hom.hom := rfl

/-- Convert a bundled `RealForm.Iso X Y` into a categorical isomorphism `X ≅ Y`. -/
def Iso.toCatIso {X Y : Object} (e : Iso X Y) : X ≅ Y where
  hom := e.toMorphism
  inv := e.invMorphism
  hom_inv_id := e.invMorphism_comp_toMorphism
  inv_hom_id := e.toMorphism_comp_invMorphism

/-- Convert a categorical isomorphism `X ≅ Y` in `RealForm.Object` into a bundled
`RealForm.Iso X Y`. -/
def Iso.ofCatIso {X Y : Object} (e : X ≅ Y) : Iso X Y where
  iso :=
    { hom := e.hom.hom.hom
      inv := e.inv.hom.hom
      hom_inv_id := congrArg (fun f => f.hom.hom) e.hom_inv_id
      inv_hom_id := congrArg (fun f => f.hom.hom) e.inv_hom_id }
  overC := e.hom.hom.overC
  commutes := e.hom.commutes

@[simp]
theorem Iso.ofCatIso_toCatIso {X Y : Object} (e : Iso X Y) :
    Iso.ofCatIso e.toCatIso = e := by
  ext
  rfl

@[simp]
theorem Iso.toCatIso_ofCatIso {X Y : Object} (e : X ≅ Y) :
    (Iso.ofCatIso e).toCatIso = e := by
  apply CategoryTheory.Iso.ext
  exact Morphism.ext rfl

/-- Bundled real-form isomorphisms `RealForm.Iso X Y` are equivalent to categorical isomorphisms
`X ≅ Y`. -/
def Iso.catIsoEquiv {X Y : Object} : Iso X Y ≃ (X ≅ Y) where
  toFun := Iso.toCatIso
  invFun := Iso.ofCatIso
  left_inv := Iso.ofCatIso_toCatIso
  right_inv := Iso.toCatIso_ofCatIso

/-! ### Complex conjugation on complex points and actual real points -/

/-- The involution induced by a real form `X` on its complex-valued points `X(ℂ)`:
a point `p : Spec ℂ ⟶ X` over `Spec ℂ` is sent to `specConj ≫ p ≫ σ`.

Both conjugations (`specConj` on the source and `σ` on the target) are essential so that the
resulting morphism still commutes with `X.X.toC : X ⟶ Spec ℂ`. -/
def conjPoint (X : Object) (p : X.X.Point (K := ℂ)) : X.X.Point (K := ℂ) :=
  ⟨specConj ≫ p.val ≫ X.real.sigma.asIso.hom, by
    change (specConj ≫ p.val ≫ X.real.sigma.asIso.hom) ≫ X.X.toC =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
    have hp : p.val ≫ X.X.toC = 𝟙 (Spec (.of ℂ)) := by
      have h := p.property
      change p.val ≫ X.X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) at h
      rwa [Variety.Basic.specMap_algebraMap_self] at h
    rw [Category.assoc, Category.assoc, X.real.overConj, ← Category.assoc p.val, hp,
      Category.id_comp, specConj_sq, Variety.Basic.specMap_algebraMap_self]⟩

@[simp]
theorem conjPoint_val (X : Object) (p : X.X.Point (K := ℂ)) :
    (conjPoint X p).val = specConj ≫ p.val ≫ X.real.sigma.asIso.hom := rfl

/-- The conjugation action `conjPoint X` on complex points is an involution. -/
theorem conjPoint_involutive (X : Object) : Function.Involutive (conjPoint X) := by
  intro p
  apply Subtype.ext
  change specConj ≫ (specConj ≫ p.val ≫ X.real.sigma.asIso.hom) ≫ X.real.sigma.asIso.hom = p.val
  simp only [Category.assoc, specConj_sq_assoc, X.real.sigma_hom_comp_self, Category.comp_id]

@[simp]
theorem conjPoint_conjPoint (X : Object) (p : X.X.Point (K := ℂ)) :
    conjPoint X (conjPoint X p) = p :=
  conjPoint_involutive X p

/-- Morphisms of real forms are equivariant for the conjugation action on complex points. -/
theorem conjPoint_pointMap {X Y : Object} (f : Morphism X Y) (p : X.X.Point (K := ℂ)) :
    conjPoint Y (f.hom.pointMap p) = f.hom.pointMap (conjPoint X p) := by
  apply Subtype.ext
  change specConj ≫ (p.val ≫ f.hom.hom) ≫ Y.real.sigma.asIso.hom =
    (specConj ≫ p.val ≫ X.real.sigma.asIso.hom) ≫ f.hom.hom
  simp only [Category.assoc, ← f.commutes]

/-- The real points of a real form `X`: the subtype of complex points `X.X.Point (K := ℂ)` fixed
by the induced conjugation map `conjPoint X`.

Note that taking fixed points of `σ` on the underlying topological space of `X.X.scheme` would be
strictly wrong, as nonreal primes or generic points can be topologically fixed by `σ` without
corresponding to any real point. -/
def Point (X : Object) : Type :=
  {p : X.X.Point (K := ℂ) // conjPoint X p = p}

/-- Pushforward of real points along a morphism of real forms. -/
def pointMap {X Y : Object} (f : Morphism X Y) (p : Point X) : Point Y :=
  ⟨f.hom.pointMap p.val, by
    rw [conjPoint_pointMap, p.property]⟩

@[simp]
theorem pointMap_val {X Y : Object} (f : Morphism X Y) (p : Point X) :
    (pointMap f p).val = f.hom.pointMap p.val := rfl

@[simp]
theorem pointMap_id (X : Object) (p : Point X) :
    pointMap (Morphism.id X) p = p := by
  apply Subtype.ext
  apply Subtype.ext
  exact Category.comp_id _

@[simp]
theorem pointMap_comp {X Y Z : Object}
    (g : Morphism Y Z) (f : Morphism X Y) (p : Point X) :
    pointMap (g.comp f) p = pointMap g (pointMap f p) := by
  apply Subtype.ext
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

/-- An isomorphism of real forms induces a bijection on real points. -/
def pointIsoEquiv {X Y : Object} (e : Iso X Y) : Point X ≃ Point Y where
  toFun := pointMap e.toMorphism
  invFun := pointMap e.invMorphism
  left_inv p := by
    rw [← pointMap_comp, e.invMorphism_comp_toMorphism, pointMap_id]
  right_inv q := by
    rw [← pointMap_comp, e.toMorphism_comp_invMorphism, pointMap_id]

/-! ### Reduced products of real forms and product compatibility of real points -/

/-- A presentation of a real form `P` as the reduced fibre product of two real forms `X` and `Y`
over `Spec ℂ`, compatible with the real structures. -/
structure ProductPresentation (P X Y : Object) where
  /-- The isomorphism of underlying schemes with the reduced pullback over `Spec ℂ`. -/
  iso : P.X.scheme ≅ reducedPullback X.X.toC Y.X.toC
  /-- Compatibility with the structure morphism to `Spec ℂ`. -/
  overC : iso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC ≫ X.X.toC = P.X.toC
  /-- First projection commutes with the real structures. -/
  fst_commutes :
    P.real.sigma.asIso.hom ≫ (iso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC) =
      (iso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC) ≫ X.real.sigma.asIso.hom
  /-- Second projection commutes with the real structures. -/
  snd_commutes :
    P.real.sigma.asIso.hom ≫ (iso.hom ≫ reducedPullbackSnd X.X.toC Y.X.toC) =
      (iso.hom ≫ reducedPullbackSnd X.X.toC Y.X.toC) ≫ Y.real.sigma.asIso.hom

namespace ProductPresentation

/-- The first projection morphism `P ⟶ X` of a product presentation. -/
def fst {P X Y : Object} (c : ProductPresentation P X Y) : Morphism P X where
  hom :=
    { hom := c.iso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC
      overC := by rw [Category.assoc, c.overC] }
  commutes := c.fst_commutes

/-- The second projection morphism `P ⟶ Y` of a product presentation. -/
def snd {P X Y : Object} (c : ProductPresentation P X Y) : Morphism P Y where
  hom :=
    { hom := c.iso.hom ≫ reducedPullbackSnd X.X.toC Y.X.toC
      overC := by
        rw [Category.assoc, ← reducedPullback_condition X.X.toC Y.X.toC, c.overC] }
  commutes := c.snd_commutes

theorem hom_ext {P X Y : Object} (c : ProductPresentation P X Y) {W : Scheme.{0}}
    (a b : W ⟶ P.X.scheme)
    (hL : a ≫ c.fst.hom.hom = b ≫ c.fst.hom.hom)
    (hR : a ≫ c.snd.hom.hom = b ≫ c.snd.hom.hom) : a = b := by
  apply (cancel_mono c.iso.hom).mp
  apply reducedPullback_hom_ext X.X.toC Y.X.toC
  · simpa only [fst, Category.assoc] using hL
  · simpa only [snd, Category.assoc] using hR

/-- Real points of any product presentation `P` of `X` and `Y` are canonically in bijection with
`Point X × Point Y`. -/
def pointEquiv {P X Y : Object} (c : ProductPresentation P X Y) :
    Point P ≃ Point X × Point Y where
  toFun p := (pointMap c.fst p, pointMap c.snd p)
  invFun pq :=
    let p := pq.1
    let q := pq.2
    have hcond : p.val.val ≫ X.X.toC = q.val.val ≫ Y.X.toC := by
      have hp : p.val.val ≫ X.X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := p.val.property
      have hq : q.val.val ≫ Y.X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := q.val.property
      rw [hp, hq]
    let m : Spec (.of ℂ) ⟶ P.X.scheme :=
      reducedPullbackLift X.X.toC Y.X.toC p.val.val q.val.val hcond ≫ c.iso.inv
    have hm_fst : m ≫ c.fst.hom.hom = p.val.val := by
      change (reducedPullbackLift X.X.toC Y.X.toC p.val.val q.val.val hcond ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC) = p.val.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
    have hm_snd : m ≫ c.snd.hom.hom = q.val.val := by
      change (reducedPullbackLift X.X.toC Y.X.toC p.val.val q.val.val hcond ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackSnd X.X.toC Y.X.toC) = q.val.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
    let pt : P.X.Point (K := ℂ) :=
      ⟨m, by
        change m ≫ P.X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
        rw [← c.fst.hom.overC, ← Category.assoc, hm_fst]
        exact p.val.property⟩
    ⟨pt, by
      apply Subtype.ext
      apply c.hom_ext
      · change (specConj ≫ m ≫ P.real.sigma.asIso.hom) ≫ c.fst.hom.hom = m ≫ c.fst.hom.hom
        rw [Category.assoc, Category.assoc, c.fst.commutes, ← Category.assoc m, hm_fst]
        exact congrArg Subtype.val p.property
      · change (specConj ≫ m ≫ P.real.sigma.asIso.hom) ≫ c.snd.hom.hom = m ≫ c.snd.hom.hom
        rw [Category.assoc, Category.assoc, c.snd.commutes, ← Category.assoc m, hm_snd]
        exact congrArg Subtype.val q.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply c.hom_ext
    · change (reducedPullbackLift X.X.toC Y.X.toC _ _ _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC) = p.val.val ≫ c.fst.hom.hom
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
      rfl
    · change (reducedPullbackLift X.X.toC Y.X.toC _ _ _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackSnd X.X.toC Y.X.toC) = p.val.val ≫ c.snd.hom.hom
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
      rfl
  right_inv pq := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change (reducedPullbackLift X.X.toC Y.X.toC pq.1.val.val pq.2.val.val _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC) = pq.1.val.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
    · apply Subtype.ext
      apply Subtype.ext
      change (reducedPullbackLift X.X.toC Y.X.toC pq.1.val.val pq.2.val.val _ ≫ c.iso.inv) ≫
        (c.iso.hom ≫ reducedPullbackSnd X.X.toC Y.X.toC) = pq.2.val.val
      simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]

@[simp]
theorem pointEquiv_apply {P X Y : Object} (c : ProductPresentation P X Y) (p : Point P) :
    c.pointEquiv p = (pointMap c.fst p, pointMap c.snd p) := rfl

end ProductPresentation

/-- The underlying `ComplexVariety` of the reduced product of two real forms over `Spec ℂ`. -/
def productComplexVariety (X Y : Object) : ComplexVariety := by
  have : LocallyOfFiniteType X.X.toC := X.X.locally_finite_type
  have : LocallyOfFiniteType Y.X.toC := Y.X.locally_finite_type
  have : CompactSpace X.X.scheme := X.X.compact
  have : CompactSpace Y.X.scheme := Y.X.compact
  have : IsSeparated X.X.toC := X.X.separated
  have : IsSeparated Y.X.toC := Y.X.separated
  have : QuasiCompact X.X.toC :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr X.X.compact
  have : LocallyOfFiniteType (reducedPullbackFst X.X.toC Y.X.toC) :=
    RealStructure.reducedPullbackFst_locallyOfFiniteType X.X.toC Y.X.toC
  have : IsSeparated (reducedPullbackFst X.X.toC Y.X.toC) :=
    RealStructure.reducedPullbackFst_isSeparated X.X.toC Y.X.toC
  exact
    { scheme := reducedPullback X.X.toC Y.X.toC
      toC := reducedPullbackFst X.X.toC Y.X.toC ≫ X.X.toC
      locally_finite_type := inferInstance
      compact := RealStructure.reducedPullback_compactSpace X.X.toC Y.X.toC
      separated := inferInstance
      reduced := reducedPullback_isReduced X.X.toC Y.X.toC }

/-- The diagonal real structure on the reduced product of two real forms over `Spec ℂ`. -/
def productRealStructure (X Y : Object) : RealStructure (productComplexVariety X Y) := by
  have : AlgebraicGeometry.IsReduced (reducedPullback X.X.toC Y.X.toC) :=
    reducedPullback_isReduced X.X.toC Y.X.toC
  let σ : reducedPullback X.X.toC Y.X.toC ⟶ reducedPullback X.X.toC Y.X.toC :=
    reducedPullbackLift X.X.toC Y.X.toC
      (reducedPullbackFst X.X.toC Y.X.toC ≫ X.real.sigma.asIso.hom)
      (reducedPullbackSnd X.X.toC Y.X.toC ≫ Y.real.sigma.asIso.hom) (by
        rw [Category.assoc, Category.assoc, X.real.overConj, Y.real.overConj,
          ← Category.assoc, ← Category.assoc, reducedPullback_condition])
  have hσ_fst : σ ≫ reducedPullbackFst X.X.toC Y.X.toC =
      reducedPullbackFst X.X.toC Y.X.toC ≫ X.real.sigma.asIso.hom :=
    reducedPullbackLift_fst _ _ _ _ _
  have hσ_snd : σ ≫ reducedPullbackSnd X.X.toC Y.X.toC =
      reducedPullbackSnd X.X.toC Y.X.toC ≫ Y.real.sigma.asIso.hom :=
    reducedPullbackLift_snd _ _ _ _ _
  have hσ_sq : σ ≫ σ = 𝟙 _ := by
    apply reducedPullback_hom_ext X.X.toC Y.X.toC
    · rw [Category.assoc, hσ_fst, ← Category.assoc, hσ_fst, Category.assoc,
        X.real.sigma_hom_comp_self, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hσ_snd, ← Category.assoc, hσ_snd, Category.assoc,
        Y.real.sigma_hom_comp_self, Category.comp_id, Category.id_comp]
  let σAut : Aut (reducedPullback X.X.toC Y.X.toC) :=
    Aut.of
      { hom := σ
        inv := σ
        hom_inv_id := hσ_sq
        inv_hom_id := hσ_sq }
  refine
    { sigma := σAut
      overConj := ?_
      sq := ?_ }
  · change σ ≫ (reducedPullbackFst X.X.toC Y.X.toC ≫ X.X.toC) =
      (reducedPullbackFst X.X.toC Y.X.toC ≫ X.X.toC) ≫ specConj
    rw [← Category.assoc, hσ_fst, Category.assoc, X.real.overConj, ← Category.assoc]
  · apply Aut.ext
    apply CategoryTheory.Iso.ext
    exact hσ_sq

@[reassoc (attr := simp)]
theorem productRealStructure_fst (X Y : Object) :
    (productRealStructure X Y).sigma.asIso.hom ≫ reducedPullbackFst X.X.toC Y.X.toC =
      reducedPullbackFst X.X.toC Y.X.toC ≫ X.real.sigma.asIso.hom := by
  have : AlgebraicGeometry.IsReduced (productComplexVariety X Y).scheme :=
    (productComplexVariety X Y).reduced
  exact reducedPullbackLift_fst X.X.toC Y.X.toC _ _ _

@[reassoc (attr := simp)]
theorem productRealStructure_snd (X Y : Object) :
    (productRealStructure X Y).sigma.asIso.hom ≫ reducedPullbackSnd X.X.toC Y.X.toC =
      reducedPullbackSnd X.X.toC Y.X.toC ≫ Y.real.sigma.asIso.hom := by
  have : AlgebraicGeometry.IsReduced (productComplexVariety X Y).scheme :=
    (productComplexVariety X Y).reduced
  exact reducedPullbackLift_snd X.X.toC Y.X.toC _ _ _

/-- The reduced fibre product `X ×_{Spec ℂ} Y` of two real forms, with the diagonal real
structure and inherited affine-orbit neighborhoods. -/
def product (X Y : Object) : Object where
  X := productComplexVariety X Y
  real := productRealStructure X Y
  good z := by
    obtain ⟨U, hU, hxU, hσxU⟩ := X.good (reducedPullbackFst X.X.toC Y.X.toC z)
    obtain ⟨V, hV, hyV, hσyV⟩ := Y.good (reducedPullbackSnd X.X.toC Y.X.toC z)
    refine ⟨reducedPullbackFst X.X.toC Y.X.toC ⁻¹ᵁ U ⊓
        reducedPullbackSnd X.X.toC Y.X.toC ⁻¹ᵁ V,
      RealStructure.reducedPullback_isAffineOpen_inf X.X.toC Y.X.toC hU hV,
      ⟨hxU, hyV⟩, ?_⟩
    have hfst_z :
        reducedPullbackFst X.X.toC Y.X.toC ((productRealStructure X Y).sigma.asIso.hom z) =
          X.real.sigma.asIso.hom (reducedPullbackFst X.X.toC Y.X.toC z) :=
      congrArg (fun m => m z) (productRealStructure_fst X Y)
    have hsnd_z :
        reducedPullbackSnd X.X.toC Y.X.toC ((productRealStructure X Y).sigma.asIso.hom z) =
          Y.real.sigma.asIso.hom (reducedPullbackSnd X.X.toC Y.X.toC z) :=
      congrArg (fun m => m z) (productRealStructure_snd X Y)
    exact ⟨by change reducedPullbackFst X.X.toC Y.X.toC _ ∈ U; rw [hfst_z]; exact hσxU,
      by change reducedPullbackSnd X.X.toC Y.X.toC _ ∈ V; rw [hsnd_z]; exact hσyV⟩

/-- The canonical product presentation of `RealForm.product X Y`. -/
def productPresentation (X Y : Object) : ProductPresentation (product X Y) X Y where
  iso := CategoryTheory.Iso.refl _
  overC := Category.id_comp _
  fst_commutes := by
    change (productRealStructure X Y).sigma.asIso.hom ≫
        (𝟙 _ ≫ reducedPullbackFst X.X.toC Y.X.toC) =
      (𝟙 _ ≫ reducedPullbackFst X.X.toC Y.X.toC) ≫ X.real.sigma.asIso.hom
    rw [Category.id_comp]
    exact productRealStructure_fst X Y
  snd_commutes := by
    change (productRealStructure X Y).sigma.asIso.hom ≫
        (𝟙 _ ≫ reducedPullbackSnd X.X.toC Y.X.toC) =
      (𝟙 _ ≫ reducedPullbackSnd X.X.toC Y.X.toC) ≫ Y.real.sigma.asIso.hom
    rw [Category.id_comp]
    exact productRealStructure_snd X Y

/-- Any product presentation `P` of `X` and `Y` is canonically isomorphic to `RealForm.product X Y`. -/
def ProductPresentation.toProductIso {P X Y : Object} (c : ProductPresentation P X Y) :
    Iso P (product X Y) where
  iso := c.iso
  overC := c.overC
  commutes := by
    change P.real.sigma.asIso.hom ≫ c.iso.hom =
      c.iso.hom ≫ (productRealStructure X Y).sigma.asIso.hom
    apply reducedPullback_hom_ext X.X.toC Y.X.toC
    · rw [Category.assoc, c.fst_commutes, Category.assoc, Category.assoc,
        productRealStructure_fst]
    · rw [Category.assoc, c.snd_commutes, Category.assoc, Category.assoc,
        productRealStructure_snd]

/-- The first projection `product X Y ⟶ X`. -/
def productFst (X Y : Object) : Morphism (product X Y) X :=
  (productPresentation X Y).fst

/-- The second projection `product X Y ⟶ Y`. -/
def productSnd (X Y : Object) : Morphism (product X Y) Y :=
  (productPresentation X Y).snd

@[simp]
theorem productFst_hom (X Y : Object) :
    (productFst X Y).hom.hom = reducedPullbackFst X.X.toC Y.X.toC := by
  change 𝟙 _ ≫ reducedPullbackFst X.X.toC Y.X.toC = _
  exact Category.id_comp _

@[simp]
theorem productSnd_hom (X Y : Object) :
    (productSnd X Y).hom.hom = reducedPullbackSnd X.X.toC Y.X.toC := by
  change 𝟙 _ ≫ reducedPullbackSnd X.X.toC Y.X.toC = _
  exact Category.id_comp _

/-- Functoriality of `RealForm.product` on morphisms. -/
def productMap {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    Morphism (product X Y) (product X' Y') where
  hom :=
    { hom :=
        reducedPullbackMap X.X.toC Y.X.toC X'.X.toC Y'.X.toC
          f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm
      overC := by
        change reducedPullbackMap X.X.toC Y.X.toC X'.X.toC Y'.X.toC
            f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm ≫
          (reducedPullbackFst X'.X.toC Y'.X.toC ≫ X'.X.toC) =
          reducedPullbackFst X.X.toC Y.X.toC ≫ X.X.toC
        rw [← Category.assoc, reducedPullbackMap_fst, Category.assoc, f.hom.overC] }
  commutes := by
    change (productRealStructure X Y).sigma.asIso.hom ≫
        reducedPullbackMap X.X.toC Y.X.toC X'.X.toC Y'.X.toC
          f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm =
      reducedPullbackMap X.X.toC Y.X.toC X'.X.toC Y'.X.toC
          f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm ≫
        (productRealStructure X' Y').sigma.asIso.hom
    apply reducedPullback_hom_ext X'.X.toC Y'.X.toC
    · rw [Category.assoc, reducedPullbackMap_fst, ← Category.assoc,
        productRealStructure_fst, Category.assoc, f.commutes,
        Category.assoc, productRealStructure_fst, ← Category.assoc,
        ← Category.assoc, reducedPullbackMap_fst]
    · rw [Category.assoc, reducedPullbackMap_snd, ← Category.assoc,
        productRealStructure_snd, Category.assoc, g.commutes,
        Category.assoc, productRealStructure_snd, ← Category.assoc,
        ← Category.assoc, reducedPullbackMap_snd]

/-- Real points commute with reduced products of real forms:
`Point (product X Y) ≃ Point X × Point Y`. -/
def pointProductEquiv (X Y : Object) : Point (product X Y) ≃ Point X × Point Y :=
  (productPresentation X Y).pointEquiv

@[simp]
theorem pointProductEquiv_apply (X Y : Object) (p : Point (product X Y)) :
    pointProductEquiv X Y p = (pointMap (productFst X Y) p, pointMap (productSnd X Y) p) := rfl

/-- Naturality of `pointProductEquiv` with respect to morphisms of real forms. -/
theorem pointProductEquiv_productMap {X X' Y Y' : Object}
    (f : Morphism X X') (g : Morphism Y Y') (p : Point (product X Y)) :
    pointProductEquiv X' Y' (pointMap (productMap f g) p) =
      (pointMap f (pointProductEquiv X Y p).1, pointMap g (pointProductEquiv X Y p).2) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    change (p.val.val ≫ reducedPullbackMap X.X.toC Y.X.toC X'.X.toC Y'.X.toC
        f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm) ≫
      (productFst X' Y').hom.hom =
      (p.val.val ≫ (productFst X Y).hom.hom) ≫ f.hom.hom
    rw [productFst_hom, productFst_hom, Category.assoc, reducedPullbackMap_fst, Category.assoc]
  · apply Subtype.ext
    apply Subtype.ext
    change (p.val.val ≫ reducedPullbackMap X.X.toC Y.X.toC X'.X.toC Y'.X.toC
        f.hom.hom g.hom.hom f.hom.overC.symm g.hom.overC.symm) ≫
      (productSnd X' Y').hom.hom =
      (p.val.val ≫ (productSnd X Y).hom.hom) ≫ g.hom.hom
    rw [productSnd_hom, productSnd_hom, Category.assoc, reducedPullbackMap_snd, Category.assoc]

end RealForm

end MotivicMilnor.Section3
