import FubiniTheorems.Decomposition.ComplexVarietyCharts
import FubiniTheorems.Decomposition.ComplexVarietyAffinePoints
import FubiniTheorems.Decomposition.ComplexAffineMorphisms

/-!
# Section 3 · Algebraic varieties over a field `k`

Foundation for the variety layer of Section 3.2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

This file introduces a field-polymorphic notion of algebraic
variety over a field `k`:

* `Variety.Object k`: a reduced, separated, quasi-compact (`CompactSpace`), locally-of-finite-type
  scheme over `Spec k` (matching the existing `DiamondIntegral.Section5.ComplexVariety` when
  `k = ℂ`);
* `Variety.Morphism X Y` and `Variety.Iso X Y`: morphisms and isomorphisms over `Spec k`, with
  identities, composition, inverses, a `Category (Variety.Object k)` instance, and the equivalence
  between bundled `Variety.Iso X Y` and categorical isomorphisms `X ≅ Y`;
* `Variety.Point X` (the `k`-points `X(k)`) and `Variety.FieldPoint X K` (the `K`-valued points
  `X(K)` for a field extension `K / k`), together with functorial pushforwards along morphisms;
* bidirectional conversions `Variety.Object.toComplex` / `Variety.ofComplex` (and on morphisms,
  isomorphisms, and points) between `Variety.Object ℂ` and `ComplexVariety`, together with round-trip
  identities and the forgetful map `underlyingComplex : EquivariantVariety.Object → ComplexVariety`.

## Namespace conventions

* The ordinary variety category lives in `MotivicMilnor.Section3.Variety`.
* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Variety.Basic`.
* `underlyingComplex` lives in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

namespace Variety

namespace Basic

/-- For any commutative ring `R`, `Spec.map (algebraMap R R)` is the identity morphism on
`Spec (.of R)`. -/
@[simp]
theorem specMap_algebraMap_self (R : Type) [CommRing R] :
    Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
  change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 (Spec (.of R))
  exact Spec.map_id _

end Basic

/-- An algebraic variety over a field `k`: a reduced, separated, quasi-compact (`CompactSpace`),
locally of finite type scheme over `Spec k`.

When `k = ℂ`, this matches `DiamondIntegral.Section5.ComplexVariety`. Note that `compact` is
quasi-compactness of the underlying Zariski topological space, not Euclidean compactness of real
points. -/
structure Object (k : Type) [Field k] where
  /-- The underlying scheme. -/
  scheme : Scheme.{0}
  /-- The structure morphism to `Spec k`. -/
  toBase : scheme ⟶ Spec (.of k)
  /-- `toBase` is locally of finite type. -/
  locally_finite_type : LocallyOfFiniteType toBase
  /-- The underlying Zariski space is quasi-compact. -/
  compact : CompactSpace scheme
  /-- `toBase` is separated. -/
  separated : IsSeparated toBase
  /-- The scheme is reduced. -/
  reduced : AlgebraicGeometry.IsReduced scheme

section ObjectProperties

variable {k : Type} [Field k]

/-- Every variety over a field `k` has a Noetherian underlying topological space. -/
theorem Object.noetherian (X : Object k) : NoetherianSpace X.scheme := by
  have : LocallyOfFiniteType X.toBase := X.locally_finite_type
  have : CompactSpace X.scheme := X.compact
  have : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.toBase
  have : IsNoetherian X.scheme := ⟨⟩
  infer_instance

/-- Every variety over a field `k` is separated over `Spec ℤ` (`X.scheme.IsSeparated`). -/
theorem Object.schemeSeparated (X : Object k) : X.scheme.IsSeparated := by
  have : IsSeparated X.toBase := X.separated
  constructor
  have he : terminal.from X.scheme = X.toBase ≫ terminal.from (Spec (.of k)) :=
    terminal.hom_ext _ _
  rw [he]
  infer_instance

/-- The structure morphism `X.toBase : X.scheme ⟶ Spec k` of a variety is quasi-compact. -/
theorem Object.quasiCompact_toBase (X : Object k) : QuasiCompact X.toBase := by
  have : CompactSpace X.scheme := X.compact
  exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr X.compact

end ObjectProperties

/-- A morphism of algebraic varieties over `k`: a scheme morphism commuting with the structure
morphisms to `Spec k`. -/
structure Morphism {k : Type} [Field k] (X Y : Object k) where
  /-- The underlying morphism of schemes. -/
  hom : X.scheme ⟶ Y.scheme
  /-- Compatibility with the structure morphisms to `Spec k`. -/
  overBase : hom ≫ Y.toBase = X.toBase

attribute [reassoc (attr := simp)] Morphism.overBase

namespace Morphism

variable {k : Type} [Field k]

@[ext]
theorem ext {X Y : Object k} {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity morphism of a variety over `k`. -/
def id (X : Object k) : Morphism X X where
  hom := 𝟙 X.scheme
  overBase := Category.id_comp _

/-- Composition of morphisms of varieties over `k`, in function order (`(g.comp f).hom = f.hom ≫ g.hom`). -/
def comp {X Y Z : Object k} (g : Morphism Y Z) (f : Morphism X Y) : Morphism X Z where
  hom := f.hom ≫ g.hom
  overBase := by rw [Category.assoc, g.overBase, f.overBase]

@[simp]
theorem id_hom (X : Object k) : (Morphism.id X).hom = 𝟙 X.scheme := rfl

@[simp]
theorem comp_hom {X Y Z : Object k} (g : Morphism Y Z) (f : Morphism X Y) :
    (g.comp f).hom = f.hom ≫ g.hom := rfl

@[simp]
theorem id_comp {X Y : Object k} (f : Morphism X Y) : (Morphism.id Y).comp f = f := by
  ext
  exact Category.comp_id _

@[simp]
theorem comp_id {X Y : Object k} (f : Morphism X Y) : f.comp (Morphism.id X) = f := by
  ext
  exact Category.id_comp _

@[simp]
theorem comp_assoc {W X Y Z : Object k}
    (h : Morphism Y Z) (g : Morphism X Y) (f : Morphism W X) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext
  exact (Category.assoc _ _ _).symm

end Morphism

/-- An isomorphism of algebraic varieties over `k`: an isomorphism of underlying schemes commuting
with the structure morphisms to `Spec k`. -/
structure Iso {k : Type} [Field k] (X Y : Object k) where
  /-- The underlying isomorphism of schemes. -/
  iso : X.scheme ≅ Y.scheme
  /-- Compatibility of the forward morphism with the structure morphisms to `Spec k`. -/
  overBase : iso.hom ≫ Y.toBase = X.toBase

attribute [reassoc (attr := simp)] Iso.overBase

namespace Iso

variable {k : Type} [Field k]

@[ext]
theorem ext {X Y : Object k} {e₁ e₂ : Iso X Y} (h : e₁.iso.hom = e₂.iso.hom) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr
  exact CategoryTheory.Iso.ext h

/-- The inverse of a variety isomorphism also commutes with the structure morphisms. -/
@[reassoc (attr := simp)]
theorem inv_overBase {X Y : Object k} (e : Iso X Y) :
    e.iso.inv ≫ X.toBase = Y.toBase := by
  rw [← e.overBase, ← Category.assoc, e.iso.inv_hom_id, Category.id_comp]

/-- The forward morphism underlying a variety isomorphism. -/
def toMorphism {X Y : Object k} (e : Iso X Y) : Morphism X Y where
  hom := e.iso.hom
  overBase := e.overBase

/-- The inverse morphism underlying a variety isomorphism. -/
def invMorphism {X Y : Object k} (e : Iso X Y) : Morphism Y X where
  hom := e.iso.inv
  overBase := e.inv_overBase

/-- The identity isomorphism of a variety over `k`. -/
def refl (X : Object k) : Iso X X where
  iso := CategoryTheory.Iso.refl X.scheme
  overBase := Category.id_comp _

/-- The inverse of an isomorphism of varieties over `k`. -/
def symm {X Y : Object k} (e : Iso X Y) : Iso Y X where
  iso := e.iso.symm
  overBase := e.inv_overBase

/-- Composition (in diagrammatic order) of isomorphisms of varieties over `k`. -/
def trans {X Y Z : Object k} (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z where
  iso := e₁.iso ≪≫ e₂.iso
  overBase := by
    change (e₁.iso.hom ≫ e₂.iso.hom) ≫ Z.toBase = X.toBase
    rw [Category.assoc, e₂.overBase, e₁.overBase]

@[simp]
theorem toMorphism_hom {X Y : Object k} (e : Iso X Y) : e.toMorphism.hom = e.iso.hom := rfl

@[simp]
theorem invMorphism_hom {X Y : Object k} (e : Iso X Y) : e.invMorphism.hom = e.iso.inv := rfl

@[simp]
theorem refl_iso (X : Object k) : (Iso.refl X).iso = CategoryTheory.Iso.refl X.scheme := rfl

@[simp]
theorem symm_iso {X Y : Object k} (e : Iso X Y) : e.symm.iso = e.iso.symm := rfl

@[simp]
theorem trans_iso {X Y Z : Object k} (e₁ : Iso X Y) (e₂ : Iso Y Z) :
    (e₁.trans e₂).iso = e₁.iso ≪≫ e₂.iso := rfl

@[simp]
theorem symm_symm {X Y : Object k} (e : Iso X Y) : e.symm.symm = e := by
  ext
  rfl

@[simp]
theorem invMorphism_comp_toMorphism {X Y : Object k} (e : Iso X Y) :
    e.invMorphism.comp e.toMorphism = Morphism.id X := by
  ext
  exact e.iso.hom_inv_id

@[simp]
theorem toMorphism_comp_invMorphism {X Y : Object k} (e : Iso X Y) :
    e.toMorphism.comp e.invMorphism = Morphism.id Y := by
  ext
  exact e.iso.inv_hom_id

end Iso

/-- Varieties over `k` and their morphisms over `Spec k` form a category. -/
instance instCategoryObject (k : Type) [Field k] : Category (Object k) where
  Hom X Y := Morphism X Y
  id X := Morphism.id X
  comp f g := Morphism.comp g f
  id_comp f := Morphism.comp_id f
  comp_id f := Morphism.id_comp f
  assoc f g h := (Morphism.comp_assoc h g f).symm

@[simp]
theorem category_id_hom {k : Type} [Field k] (X : Object k) :
    (𝟙 X : Morphism X X).hom = 𝟙 X.scheme := rfl

@[simp]
theorem category_comp_hom {k : Type} [Field k] {X Y Z : Object k}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Convert a bundled `Variety.Iso X Y` into a categorical isomorphism `X ≅ Y`. -/
def Iso.toCatIso {k : Type} [Field k] {X Y : Object k} (e : Iso X Y) : X ≅ Y where
  hom := e.toMorphism
  inv := e.invMorphism
  hom_inv_id := e.invMorphism_comp_toMorphism
  inv_hom_id := e.toMorphism_comp_invMorphism

/-- Convert a categorical isomorphism `X ≅ Y` in `Variety.Object k` into a bundled
`Variety.Iso X Y`. -/
def Iso.ofCatIso {k : Type} [Field k] {X Y : Object k} (e : X ≅ Y) : Iso X Y where
  iso :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg Morphism.hom e.hom_inv_id
      inv_hom_id := congrArg Morphism.hom e.inv_hom_id }
  overBase := e.hom.overBase

@[simp]
theorem Iso.ofCatIso_toCatIso {k : Type} [Field k] {X Y : Object k} (e : Iso X Y) :
    Iso.ofCatIso e.toCatIso = e := by
  ext
  rfl

@[simp]
theorem Iso.toCatIso_ofCatIso {k : Type} [Field k] {X Y : Object k} (e : X ≅ Y) :
    (Iso.ofCatIso e).toCatIso = e := by
  apply CategoryTheory.Iso.ext
  exact Morphism.ext rfl

/-- Bundled variety isomorphisms `Variety.Iso X Y` are equivalent to categorical isomorphisms
`X ≅ Y`. -/
def Iso.catIsoEquiv {k : Type} [Field k] {X Y : Object k} : Iso X Y ≃ (X ≅ Y) where
  toFun := Iso.toCatIso
  invFun := Iso.ofCatIso
  left_inv := Iso.ofCatIso_toCatIso
  right_inv := Iso.toCatIso_ofCatIso

/-! ### `k`-points and `K`-valued points of a variety over `k` -/

/-- The type of `k`-rational points `X(k)` of a variety `X` over `k`: sections of
`X.toBase : X.scheme ⟶ Spec k`.

For `k = ℝ`, this formalizes the set `X(ℝ)` of real points of a variety `X` over `ℝ` in Section 3.2
of *Motivic integration and Milnor fiber*. -/
def Point {k : Type} [Field k] (X : Object k) : Type :=
  {p : Spec (.of k) ⟶ X.scheme // p ≫ X.toBase = 𝟙 _}

/-- Pushforward of `k`-points along a morphism of varieties over `k`. -/
def pointMap {k : Type} [Field k] {X Y : Object k} (f : Morphism X Y) (p : Point X) : Point Y :=
  ⟨p.val ≫ f.hom, by rw [Category.assoc, f.overBase, p.property]⟩

@[simp]
theorem pointMap_val {k : Type} [Field k] {X Y : Object k} (f : Morphism X Y) (p : Point X) :
    (pointMap f p).val = p.val ≫ f.hom := rfl

@[simp]
theorem pointMap_id {k : Type} [Field k] (X : Object k) (p : Point X) :
    pointMap (Morphism.id X) p = p := by
  apply Subtype.ext
  exact Category.comp_id _

@[simp]
theorem pointMap_comp {k : Type} [Field k] {X Y Z : Object k}
    (g : Morphism Y Z) (f : Morphism X Y) (p : Point X) :
    pointMap (g.comp f) p = pointMap g (pointMap f p) := by
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

/-- An isomorphism of varieties over `k` induces a bijection on `k`-points. -/
def pointIsoEquiv {k : Type} [Field k] {X Y : Object k} (e : Iso X Y) :
    Point X ≃ Point Y where
  toFun := pointMap e.toMorphism
  invFun := pointMap e.invMorphism
  left_inv p := by
    rw [← pointMap_comp, e.invMorphism_comp_toMorphism, pointMap_id]
  right_inv q := by
    rw [← pointMap_comp, e.toMorphism_comp_invMorphism, pointMap_id]

/-- The type of `K`-valued points `X(K)` of a variety `X` over `k`, for a field extension `K / k`:
morphisms `Spec K ⟶ X` over `Spec k`.

For `k = ℝ` and `K = ℂ`, this formalizes the set `X(ℂ)` of complex points of a variety `X` over
`ℝ` in Section 3.2 of *Motivic integration and Milnor fiber*. -/
def FieldPoint {k : Type} [Field k] (X : Object k) (K : Type) [Field K] [Algebra k K] : Type :=
  {p : Spec (.of K) ⟶ X.scheme // p ≫ X.toBase = Spec.map (CommRingCat.ofHom (algebraMap k K))}

/-- Pushforward of `K`-valued points along a morphism of varieties over `k`. -/
def fieldPointMap {k : Type} [Field k] {X Y : Object k} (f : Morphism X Y)
    {K : Type} [Field K] [Algebra k K] (p : FieldPoint X K) : FieldPoint Y K :=
  ⟨p.val ≫ f.hom, by rw [Category.assoc, f.overBase, p.property]⟩

@[simp]
theorem fieldPointMap_val {k : Type} [Field k] {X Y : Object k} (f : Morphism X Y)
    {K : Type} [Field K] [Algebra k K] (p : FieldPoint X K) :
    (fieldPointMap f p).val = p.val ≫ f.hom := rfl

@[simp]
theorem fieldPointMap_id {k : Type} [Field k] (X : Object k)
    {K : Type} [Field K] [Algebra k K] (p : FieldPoint X K) :
    fieldPointMap (Morphism.id X) p = p := by
  apply Subtype.ext
  exact Category.comp_id _

@[simp]
theorem fieldPointMap_comp {k : Type} [Field k] {X Y Z : Object k}
    (g : Morphism Y Z) (f : Morphism X Y)
    {K : Type} [Field K] [Algebra k K] (p : FieldPoint X K) :
    fieldPointMap (g.comp f) p = fieldPointMap g (fieldPointMap f p) := by
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

/-- An isomorphism of varieties over `k` induces a bijection on `K`-valued points. -/
def fieldPointIsoEquiv {k : Type} [Field k] {X Y : Object k} (e : Iso X Y)
    (K : Type) [Field K] [Algebra k K] : FieldPoint X K ≃ FieldPoint Y K where
  toFun := fieldPointMap e.toMorphism
  invFun := fieldPointMap e.invMorphism
  left_inv p := by
    rw [← fieldPointMap_comp, e.invMorphism_comp_toMorphism, fieldPointMap_id]
  right_inv q := by
    rw [← fieldPointMap_comp, e.toMorphism_comp_invMorphism, fieldPointMap_id]

/-- Canonical identification between `Point X` and `FieldPoint X k`. -/
def pointEquivFieldPoint {k : Type} [Field k] (X : Object k) :
    Point X ≃ FieldPoint X k where
  toFun p := ⟨p.val, by rw [p.property, Basic.specMap_algebraMap_self]⟩
  invFun p := ⟨p.val, by rw [p.property, Basic.specMap_algebraMap_self]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Conversions between `Variety.Object ℂ` and `ComplexVariety` -/

/-- Convert a `Variety.Object ℂ` into a `DiamondIntegral.Section5.ComplexVariety`. -/
def Object.toComplex (X : Object ℂ) : ComplexVariety where
  scheme := X.scheme
  toC := X.toBase
  locally_finite_type := X.locally_finite_type
  compact := X.compact
  separated := X.separated
  reduced := X.reduced

/-- Convert a `DiamondIntegral.Section5.ComplexVariety` into a `Variety.Object ℂ`. -/
def ofComplex (X : ComplexVariety) : Object ℂ where
  scheme := X.scheme
  toBase := X.toC
  locally_finite_type := X.locally_finite_type
  compact := X.compact
  separated := X.separated
  reduced := X.reduced

@[simp]
theorem ofComplex_toComplex (X : Object ℂ) : ofComplex X.toComplex = X := rfl

@[simp]
theorem toComplex_ofComplex (X : ComplexVariety) : (ofComplex X).toComplex = X := rfl

/-- The canonical equivalence between `Variety.Object ℂ` and `ComplexVariety`. -/
def objectComplexEquiv : Object ℂ ≃ ComplexVariety where
  toFun := Object.toComplex
  invFun := ofComplex
  left_inv := ofComplex_toComplex
  right_inv := toComplex_ofComplex

/-- Convert a morphism of `Variety.Object ℂ` into a `ComplexVariety.Morphism`. -/
def Morphism.toComplex {X Y : Object ℂ} (f : Morphism X Y) :
    X.toComplex.Morphism Y.toComplex where
  hom := f.hom
  overC := f.overBase

/-- Convert a `ComplexVariety.Morphism` into a morphism of `Variety.Object ℂ`. -/
def Morphism.ofComplex {X Y : ComplexVariety} (f : X.Morphism Y) :
    Morphism (ofComplex X) (ofComplex Y) where
  hom := f.hom
  overBase := f.overC

@[simp]
theorem Morphism.ofComplex_toComplex {X Y : Object ℂ} (f : Morphism X Y) :
    Morphism.ofComplex f.toComplex = f := rfl

@[simp]
theorem Morphism.toComplex_ofComplex {X Y : ComplexVariety} (f : X.Morphism Y) :
    (Morphism.ofComplex f).toComplex = f := rfl

@[simp]
theorem Morphism.toComplex_hom {X Y : Object ℂ} (f : Morphism X Y) :
    f.toComplex.hom = f.hom := rfl

@[simp]
theorem Morphism.ofComplex_hom {X Y : ComplexVariety} (f : X.Morphism Y) :
    (Morphism.ofComplex f).hom = f.hom := rfl

/-- The canonical equivalence between morphisms in `Variety.Object ℂ` and
`ComplexVariety.Morphism`. -/
def morphismComplexEquiv {X Y : Object ℂ} :
    Morphism X Y ≃ X.toComplex.Morphism Y.toComplex where
  toFun := Morphism.toComplex
  invFun f := Morphism.ofComplex f
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward `ComplexVariety.Morphism` associated to an isomorphism in `Variety.Object ℂ`. -/
def Iso.toComplexMorphism {X Y : Object ℂ} (e : Iso X Y) :
    X.toComplex.Morphism Y.toComplex :=
  e.toMorphism.toComplex

/-- Inverse `ComplexVariety.Morphism` associated to an isomorphism in `Variety.Object ℂ`. -/
def Iso.invComplexMorphism {X Y : Object ℂ} (e : Iso X Y) :
    Y.toComplex.Morphism X.toComplex :=
  e.invMorphism.toComplex

/-- Build an isomorphism in `Variety.Object ℂ` from mutually inverse `ComplexVariety.Morphism`s. -/
def Iso.ofComplexMorphisms {X Y : ComplexVariety}
    (f : X.Morphism Y) (g : Y.Morphism X)
    (hfg : f.hom ≫ g.hom = 𝟙 X.scheme) (hgf : g.hom ≫ f.hom = 𝟙 Y.scheme) :
    Iso (ofComplex X) (ofComplex Y) where
  iso :=
    { hom := f.hom
      inv := g.hom
      hom_inv_id := hfg
      inv_hom_id := hgf }
  overBase := f.overC

@[simp]
theorem Iso.ofComplexMorphisms_toComplexMorphism {X Y : Object ℂ} (e : Iso X Y) :
    Iso.ofComplexMorphisms e.toComplexMorphism e.invComplexMorphism
      e.iso.hom_inv_id e.iso.inv_hom_id = e := by
  ext
  rfl

@[simp]
theorem Iso.toComplexMorphism_ofComplexMorphisms {X Y : ComplexVariety}
    (f : X.Morphism Y) (g : Y.Morphism X)
    (hfg : f.hom ≫ g.hom = 𝟙 X.scheme) (hgf : g.hom ≫ f.hom = 𝟙 Y.scheme) :
    (Iso.ofComplexMorphisms f g hfg hgf).toComplexMorphism = f := rfl

@[simp]
theorem Iso.invComplexMorphism_ofComplexMorphisms {X Y : ComplexVariety}
    (f : X.Morphism Y) (g : Y.Morphism X)
    (hfg : f.hom ≫ g.hom = 𝟙 X.scheme) (hgf : g.hom ≫ f.hom = 𝟙 Y.scheme) :
    (Iso.ofComplexMorphisms f g hfg hgf).invComplexMorphism = g := rfl

/-- Canonical bijection between `Variety.Point X` and `X.toComplex.Point (K := ℂ)` for
`X : Variety.Object ℂ`. -/
def pointComplexEquiv (X : Object ℂ) :
    Point X ≃ X.toComplex.Point (K := ℂ) where
  toFun p := ⟨p.val, by
    change p.val ≫ X.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
    rw [p.property, Basic.specMap_algebraMap_self]⟩
  invFun p := ⟨p.val, by
    have hp : p.val ≫ X.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := p.property
    rwa [Basic.specMap_algebraMap_self] at hp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection between `Variety.FieldPoint X K` and `X.toComplex.Point (K := K)` for
`X : Variety.Object ℂ` and a `ℂ`-field `K`. -/
def fieldPointComplexEquiv (X : Object ℂ) (K : Type) [Field K] [Algebra ℂ K] :
    FieldPoint X K ≃ X.toComplex.Point (K := K) where
  toFun p := ⟨p.val, p.property⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pointComplexEquiv_map {X Y : Object ℂ} (f : Morphism X Y) (p : Point X) :
    pointComplexEquiv Y (pointMap f p) = f.toComplex.pointMap (pointComplexEquiv X p) := by
  apply Subtype.ext
  rfl

theorem fieldPointComplexEquiv_map {X Y : Object ℂ} (f : Morphism X Y)
    {K : Type} [Field K] [Algebra ℂ K] (p : FieldPoint X K) :
    fieldPointComplexEquiv Y K (fieldPointMap f p) =
      f.toComplex.pointMap (fieldPointComplexEquiv X K p) := by
  apply Subtype.ext
  rfl

end Variety

/-- Forget the compatible-root action on an `EquivariantVariety.Object`, returning its underlying
`ComplexVariety`. -/
def underlyingComplex (X : EquivariantVariety.Object) : ComplexVariety where
  scheme := X.scheme
  toC := X.toC
  locally_finite_type := X.locally_finite_type
  compact := X.compact
  separated := X.separated
  reduced := X.reduced

/-- Forget equivariance on an `EquivariantVariety.Morphism`, returning a `ComplexVariety.Morphism`. -/
def underlyingComplexMorphism {X Y : EquivariantVariety.Object}
    (f : EquivariantVariety.Morphism X Y) :
    (underlyingComplex X).Morphism (underlyingComplex Y) where
  hom := f.hom
  overC := f.overC

end MotivicMilnor.Section3
