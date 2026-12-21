import MilnorSection3.Variety.Basic
import FubiniTheorems.Decomposition.ReducedInducedSchemes
import FubiniTheorems.Decomposition.ReducedImmersionIsomorphisms
import FubiniTheorems.Decomposition.ReducedImmersionRangeProperties

/-!
# Section 3 · Reduced locally closed subvarieties and immersions over a field `k`

Foundation for subvarieties, immersions, closed-open complements, and `k`-points of subvarieties
in `Variety.Object k`, used in the scissor presentation of `K Var_k` in Section 3.2 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* `Variety.immersedObject` and `Variety.immersedInclusion`: upgrading any immersion from a reduced
  scheme into a variety `X` over `k` to a variety over `k` (deriving `CompactSpace` from
  Noetherianity of `X.scheme`, and `LocallyOfFiniteType` / `IsSeparated` from the immersion);
* `Variety.closedObject`, `Variety.openObject`, `Variety.locallyClosedObject` and their canonical
  inclusions (reusing `reducedClosedScheme`, `reducedLocallyClosedScheme`, and `Opens.toScheme`);
* `Variety.closedComplementObject` and `Variety.complementObject`: the open complement of a closed
  subset or closed immersion;
* `Variety.immersionLift`, `Variety.immersionIso`, and `Variety.immersionIso_unique`: unique
  factorization of morphisms into a reduced immersion and uniqueness of a reduced locally closed
  subvariety with a prescribed underlying locus up to unique isomorphism over `X`;
* `Variety.locallyClosedMorphism`: canonical inclusion morphisms between nested locally closed
  subvarieties;
* `Variety.pointImmersionEquiv`, `Variety.pointLocallyClosedEquiv`,
  `Variety.pointClosedOpenEquiv`, and their `FieldPoint` counterparts: identification of `k`-points
  and `K`-valued points of a subvariety with those points of `X` landing in the subvariety locus.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Variety.Immersions`.
* The variety constructions and theorems live in `MotivicMilnor.Section3.Variety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

namespace Variety

namespace Immersions

/-- For any morphism `p : Spec K ⟶ X` from the spectrum of a field `K`, the range of `p` is
contained in a subset `S ⊆ X` if and only if the image of the unique point of `Spec K` lies
in `S`. -/
theorem range_fieldSpec_subset_iff {K : Type} [Field K] {X : Scheme.{0}}
    (p : Spec (.of K) ⟶ X) (S : Set X) :
    Set.range p ⊆ S ↔ p (default : PrimeSpectrum K) ∈ S := by
  constructor
  · intro h
    exact h ⟨(default : PrimeSpectrum K), rfl⟩
  · rintro h _ ⟨y, rfl⟩
    have hy : y = (default : PrimeSpectrum K) := Subsingleton.elim _ _
    rw [hy]
    exact h

end Immersions

section Immersions

variable {k : Type} [Field k]

attribute [local instance] Object.locally_finite_type Object.compact Object.separated Object.reduced
attribute [local instance] reducedClosedScheme_isReduced reducedClosedInclusion_isClosedImmersion
attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion

/-! ### General reduced immersed subvarieties -/

/-- Any reduced scheme equipped with an immersion `f : Y ⟶ X.scheme` into a variety `X` over `k`
is itself a variety over `k`. -/
def immersedObject (X : Object k) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.scheme) [IsImmersion f] : Object k := by
  letI : NoetherianSpace X.scheme := X.noetherian
  letI : NoetherianSpace Y := f.isEmbedding.isInducing.noetherianSpace
  exact
    { scheme := Y
      toBase := f ≫ X.toBase
      locally_finite_type := inferInstance
      compact := inferInstance
      separated := inferInstance
      reduced := inferInstance }

/-- The canonical immersion morphism `immersedObject X f ⟶ X`. -/
def immersedInclusion (X : Object k) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.scheme) [IsImmersion f] : Morphism (immersedObject X f) X where
  hom := f
  overBase := rfl

@[simp]
theorem immersedInclusion_hom (X : Object k) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.scheme) [IsImmersion f] :
    (immersedInclusion X f).hom = f := rfl

theorem immersedInclusion_isImmersion (X : Object k) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.scheme) [IsImmersion f] :
    IsImmersion (immersedInclusion X f).hom :=
  inferInstanceAs (IsImmersion f)

/-! ### Reduced closed, open, and locally closed subvarieties -/

/-- The canonical reduced closed subvariety of `X` supported on a closed subset `Z`. -/
def closedObject (X : Object k) (Z : Closeds X.scheme) : Object k :=
  immersedObject X (reducedClosedInclusion Z)

/-- The canonical closed immersion `closedObject X Z ⟶ X`. -/
def closedInclusion (X : Object k) (Z : Closeds X.scheme) : Morphism (closedObject X Z) X :=
  immersedInclusion X (reducedClosedInclusion Z)

@[simp]
theorem closedInclusion_hom (X : Object k) (Z : Closeds X.scheme) :
    (closedInclusion X Z).hom = reducedClosedInclusion Z := rfl

theorem closedInclusion_isClosedImmersion (X : Object k) (Z : Closeds X.scheme) :
    IsClosedImmersion (closedInclusion X Z).hom :=
  reducedClosedInclusion_isClosedImmersion Z

theorem closedInclusion_range (X : Object k) (Z : Closeds X.scheme) :
    Set.range (closedInclusion X Z).hom = (Z : Set X.scheme) :=
  reducedClosedInclusion_range Z

/-- A closed subvariety of an affine variety is affine. -/
theorem closedObject_isAffine (X : Object k) [IsAffine X.scheme] (Z : Closeds X.scheme) :
    IsAffine (closedObject X Z).scheme :=
  isAffine_of_isAffineHom (reducedClosedInclusion Z)

/-- The canonical open subvariety of `X` supported on an open subset `U`. -/
def openObject (X : Object k) (U : X.scheme.Opens) : Object k :=
  letI : AlgebraicGeometry.IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  immersedObject X U.ι

/-- The canonical open immersion `openObject X U ⟶ X`. -/
def openInclusion (X : Object k) (U : X.scheme.Opens) : Morphism (openObject X U) X :=
  letI : AlgebraicGeometry.IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  immersedInclusion X U.ι

@[simp]
theorem openInclusion_hom (X : Object k) (U : X.scheme.Opens) :
    (openInclusion X U).hom = U.ι := rfl

theorem openInclusion_isOpenImmersion (X : Object k) (U : X.scheme.Opens) :
    IsOpenImmersion (openInclusion X U).hom :=
  inferInstanceAs (IsOpenImmersion U.ι)

theorem openInclusion_range (X : Object k) (U : X.scheme.Opens) :
    Set.range (openInclusion X U).hom = (U : Set X.scheme) :=
  Scheme.Opens.range_ι U

/-- An open subvariety supported on an affine open is affine. -/
theorem openObject_isAffine (X : Object k) (U : X.scheme.Opens) (hU : IsAffineOpen U) :
    IsAffine (openObject X U).scheme := hU

/-- The open complement of a closed subset `Z` of `X.scheme`. -/
def closedComplementOpen (X : Object k) (Z : Closeds X.scheme) : X.scheme.Opens :=
  ⟨(Z : Set X.scheme)ᶜ, Z.isClosed.isOpen_compl⟩

/-- The open complement subvariety `X \ Z` of a closed subset `Z` of `X`. -/
def closedComplementObject (X : Object k) (Z : Closeds X.scheme) : Object k :=
  openObject X (closedComplementOpen X Z)

/-- The canonical open immersion `X \ Z ⟶ X` of the complement of a closed subset `Z`. -/
def closedComplementInclusion (X : Object k) (Z : Closeds X.scheme) :
    Morphism (closedComplementObject X Z) X :=
  openInclusion X (closedComplementOpen X Z)

theorem closedComplementInclusion_isOpenImmersion (X : Object k) (Z : Closeds X.scheme) :
    IsOpenImmersion (closedComplementInclusion X Z).hom :=
  openInclusion_isOpenImmersion X (closedComplementOpen X Z)

theorem closedComplementInclusion_range (X : Object k) (Z : Closeds X.scheme) :
    Set.range (closedComplementInclusion X Z).hom = (Z : Set X.scheme)ᶜ :=
  openInclusion_range X (closedComplementOpen X Z)

theorem closedComplementInclusion_range_compl (X : Object k) (Z : Closeds X.scheme) :
    Set.range (closedComplementInclusion X Z).hom = (Set.range (closedInclusion X Z).hom)ᶜ := by
  rw [closedComplementInclusion_range, closedInclusion_range]

/-- The open complement of the image of a closed immersion `i : Z ⟶ X`. -/
def complementOpen {X Z : Object k} (i : Morphism Z X) [IsClosedImmersion i.hom] :
    X.scheme.Opens :=
  ⟨(Set.range i.hom)ᶜ, i.hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The open complement variety `X \ i(Z)` of a closed immersion `i : Z ⟶ X`. -/
def complementObject {X Z : Object k} (i : Morphism Z X) [IsClosedImmersion i.hom] : Object k :=
  openObject X (complementOpen i)

/-- The canonical open immersion `X \ i(Z) ⟶ X` of the complement of a closed immersion. -/
def complementInclusion {X Z : Object k} (i : Morphism Z X) [IsClosedImmersion i.hom] :
    Morphism (complementObject i) X :=
  openInclusion X (complementOpen i)

theorem complementInclusion_isOpenImmersion {X Z : Object k}
    (i : Morphism Z X) [IsClosedImmersion i.hom] :
    IsOpenImmersion (complementInclusion i).hom :=
  openInclusion_isOpenImmersion X (complementOpen i)

theorem complementInclusion_range {X Z : Object k}
    (i : Morphism Z X) [IsClosedImmersion i.hom] :
    Set.range (complementInclusion i).hom = (Set.range i.hom)ᶜ :=
  openInclusion_range X (complementOpen i)

/-- The canonical reduced locally closed subvariety of `X` supported on a locally closed subset
`S ⊆ X.scheme`. -/
def locallyClosedObject (X : Object k) (S : Set X.scheme) (hS : IsLocallyClosed S) : Object k :=
  immersedObject X (reducedLocallyClosedInclusion S hS)

/-- The canonical immersion `locallyClosedObject X S hS ⟶ X`. -/
def locallyClosedInclusion (X : Object k) (S : Set X.scheme) (hS : IsLocallyClosed S) :
    Morphism (locallyClosedObject X S hS) X :=
  immersedInclusion X (reducedLocallyClosedInclusion S hS)

@[simp]
theorem locallyClosedInclusion_hom (X : Object k) (S : Set X.scheme) (hS : IsLocallyClosed S) :
    (locallyClosedInclusion X S hS).hom = reducedLocallyClosedInclusion S hS := rfl

theorem locallyClosedInclusion_isImmersion (X : Object k) (S : Set X.scheme)
    (hS : IsLocallyClosed S) :
    IsImmersion (locallyClosedInclusion X S hS).hom :=
  reducedLocallyClosedInclusion_isImmersion S hS

theorem locallyClosedInclusion_range (X : Object k) (S : Set X.scheme) (hS : IsLocallyClosed S) :
    Set.range (locallyClosedInclusion X S hS).hom = S :=
  reducedLocallyClosedInclusion_range S hS

/-! ### Factorization through immersions and uniqueness up to isomorphism -/

/-- A morphism `g : Z ⟶ X` of varieties over `k` whose set-theoretic range lies in the range of
an immersion `f : Y ⟶ X` factors uniquely through `f`. -/
def immersionLift {X Y Z : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (g : Morphism Z X) (h : Set.range g.hom ⊆ Set.range f.hom) : Morphism Z Y where
  hom := reducedImmersionLift f.hom g.hom h
  overBase := by
    rw [← f.overBase, ← Category.assoc, reducedImmersionLift_fac, g.overBase]

@[simp]
theorem immersionLift_fac {X Y Z : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (g : Morphism Z X) (h : Set.range g.hom ⊆ Set.range f.hom) :
    f.comp (immersionLift f g h) = g := by
  ext
  exact reducedImmersionLift_fac f.hom g.hom h

@[reassoc (attr := simp)]
theorem immersionLift_hom_fac {X Y Z : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (g : Morphism Z X) (h : Set.range g.hom ⊆ Set.range f.hom) :
    (immersionLift f g h).hom ≫ f.hom = g.hom :=
  reducedImmersionLift_fac f.hom g.hom h

/-- Uniqueness of the factorization through an immersion of varieties over `k`. -/
theorem immersionLift_unique {X Y Z : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (g : Morphism Z X) (h : Set.range g.hom ⊆ Set.range f.hom)
    (L : Morphism Z Y) (hL : f.comp L = g) : L = immersionLift f g h := by
  ext
  apply (cancel_mono f.hom).mp
  rw [immersionLift_hom_fac]
  exact congrArg Morphism.hom hL

/-- If `g : Z ⟶ X` is an immersion factoring through an immersion `f : Y ⟶ X`, then the lift
`Z ⟶ Y` is itself an immersion. -/
theorem immersionLift_isImmersion {X Y Z : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (g : Morphism Z X) [IsImmersion g.hom] (h : Set.range g.hom ⊆ Set.range f.hom) :
    IsImmersion (immersionLift f g h).hom := by
  have : IsImmersion ((immersionLift f g h).hom ≫ f.hom) := by
    rw [immersionLift_hom_fac]
    infer_instance
  exact IsImmersion.of_comp _ f.hom

/-- The range of `immersionLift f g h` is the preimage of `Set.range g.hom` under `f.hom`. -/
theorem immersionLift_range {X Y Z : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (g : Morphism Z X) (h : Set.range g.hom ⊆ Set.range f.hom) :
    Set.range (immersionLift f g h).hom = f.hom ⁻¹' Set.range g.hom := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    have he := congrArg (fun m : Z.scheme ⟶ X.scheme => m z) (immersionLift_hom_fac f g h)
    change f.hom ((immersionLift f g h).hom z) ∈ Set.range g.hom
    exact ⟨z, he.symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, f.hom.isEmbedding.injective ?_⟩
    have he := congrArg (fun m : Z.scheme ⟶ X.scheme => m z) (immersionLift_hom_fac f g h)
    exact he.trans hz

/-- Any two reduced immersions into `X` with the same scheme-point range are canonically
isomorphic over `X`. -/
def immersionIso {X Y Z : Object k} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    Iso Y Z where
  iso := reducedImmersionIso f.hom g.hom h
  overBase := by
    rw [← g.overBase, ← Category.assoc, reducedImmersionIso_fac, f.overBase]

@[simp]
theorem immersionIso_fac {X Y Z : Object k} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    g.comp (immersionIso f g h).toMorphism = f := by
  ext
  exact reducedImmersionIso_fac f.hom g.hom h

@[reassoc (attr := simp)]
theorem immersionIso_hom_fac {X Y Z : Object k} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    (immersionIso f g h).iso.hom ≫ g.hom = f.hom :=
  reducedImmersionIso_fac f.hom g.hom h

/-- Uniqueness of the isomorphism between two immersions with the same range over `X`. -/
theorem immersionIso_unique {X Y Z : Object k} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom)
    (e : Iso Y Z) (he : g.comp e.toMorphism = f) : e = immersionIso f g h := by
  ext
  apply (cancel_mono g.hom).mp
  rw [immersionIso_hom_fac]
  exact congrArg Morphism.hom he

/-- Any immersion `f : Y ⟶ X` with range `S` identifies `Y` canonically with
`locallyClosedObject X S hS`. -/
def locallyClosedIso {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (S : Set X.scheme) (hS : IsLocallyClosed S) (h : Set.range f.hom = S) :
    Iso Y (locallyClosedObject X S hS) :=
  letI := locallyClosedInclusion_isImmersion X S hS
  immersionIso f (locallyClosedInclusion X S hS)
    (h.trans (locallyClosedInclusion_range X S hS).symm)

/-- The canonical inclusion morphism between nested locally closed subvarieties of `X`. -/
def locallyClosedMorphism (X : Object k) {A B : Set X.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    Morphism (locallyClosedObject X A hA) (locallyClosedObject X B hB) :=
  letI := locallyClosedInclusion_isImmersion X B hB
  immersionLift (locallyClosedInclusion X B hB) (locallyClosedInclusion X A hA) (by
    rw [locallyClosedInclusion_range, locallyClosedInclusion_range]
    exact hAB)

@[simp]
theorem locallyClosedMorphism_fac (X : Object k) {A B : Set X.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    (locallyClosedInclusion X B hB).comp (locallyClosedMorphism X hA hB hAB) =
      locallyClosedInclusion X A hA := by
  have := locallyClosedInclusion_isImmersion X B hB
  exact immersionLift_fac _ _ _

theorem locallyClosedMorphism_isImmersion (X : Object k) {A B : Set X.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    IsImmersion (locallyClosedMorphism X hA hB hAB).hom := by
  have := locallyClosedInclusion_isImmersion X A hA
  have := locallyClosedInclusion_isImmersion X B hB
  exact immersionLift_isImmersion _ _ _

theorem locallyClosedMorphism_range (X : Object k) {A B : Set X.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B) (hAB : A ⊆ B) :
    Set.range (locallyClosedMorphism X hA hB hAB).hom =
      (locallyClosedInclusion X B hB).hom ⁻¹' A := by
  have := locallyClosedInclusion_isImmersion X B hB
  rw [locallyClosedMorphism, immersionLift_range, locallyClosedInclusion_range]

/-- An immersion of varieties over `k` with closed range is a closed immersion. -/
theorem immersion_closed_of_range {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (hf : IsClosed (Set.range f.hom)) : IsClosedImmersion f.hom :=
  reduced_immersion_closed_of_range f.hom hf

/-- An immersion of varieties over `k` with open range is an open immersion. -/
theorem immersion_open_of_range {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (hf : IsOpen (Set.range f.hom)) : IsOpenImmersion f.hom :=
  reduced_immersion_open_of_range f.hom hf

/-! ### `k`-points and `K`-valued points of subvarieties -/

/-- An immersion of varieties over `k` induces an injective map on `k`-points. -/
theorem pointMap_injective_of_immersion {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom] :
    Function.Injective (pointMap f) := by
  intro p q hpq
  apply Subtype.ext
  apply (cancel_mono f.hom).mp
  exact congrArg Subtype.val hpq

/-- A `k`-point of `X` lies in the image of an immersion `f : Y ⟶ X` if and only if its
underlying scheme point lies in `Set.range f.hom`. -/
theorem mem_range_pointMap_of_immersion_iff {X Y : Object k}
    (f : Morphism Y X) [IsImmersion f.hom] (p : Point X) :
    p ∈ Set.range (pointMap f) ↔ p.val (default : PrimeSpectrum k) ∈ Set.range f.hom := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val (default : PrimeSpectrum k), rfl⟩
  · intro hp
    have hR : Set.range p.val ⊆ Set.range f.hom :=
      (Immersions.range_fieldSpec_subset_iff p.val (Set.range f.hom)).mpr hp
    let L : Spec (.of k) ⟶ Y.scheme := reducedImmersionLift f.hom p.val hR
    have hL : L ≫ f.hom = p.val := reducedImmersionLift_fac f.hom p.val hR
    refine ⟨⟨L, by rw [← f.overBase, ← Category.assoc, hL, p.property]⟩, Subtype.ext hL⟩

/-- Canonical bijection between the `k`-points of an immersed subvariety `f : Y ⟶ X` and the
`k`-points of `X` landing in `Set.range f.hom`. -/
def pointImmersionEquiv {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom] :
    Point Y ≃ {p : Point X // p.val (default : PrimeSpectrum k) ∈ Set.range f.hom} where
  toFun q := ⟨pointMap f q, ⟨q.val (default : PrimeSpectrum k), rfl⟩⟩
  invFun p :=
    let hR : Set.range p.val.val ⊆ Set.range f.hom :=
      (Immersions.range_fieldSpec_subset_iff p.val.val (Set.range f.hom)).mpr p.property
    let L : Spec (.of k) ⟶ Y.scheme := reducedImmersionLift f.hom p.val.val hR
    ⟨L, by rw [← f.overBase, ← Category.assoc, reducedImmersionLift_fac, p.val.property]⟩
  left_inv q := by
    apply pointMap_injective_of_immersion f
    apply Subtype.ext
    dsimp only [pointMap]
    exact reducedImmersionLift_fac _ _ _
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [pointMap]
    exact reducedImmersionLift_fac _ _ _

@[simp]
theorem pointImmersionEquiv_apply_val {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (q : Point Y) : (pointImmersionEquiv f q).val = pointMap f q := rfl

/-- Canonical bijection between the `k`-points of `locallyClosedObject X S hS` and the `k`-points
of `X` landing in `S`. -/
def pointLocallyClosedEquiv (X : Object k) (S : Set X.scheme) (hS : IsLocallyClosed S) :
    Point (locallyClosedObject X S hS) ≃ {p : Point X // p.val (default : PrimeSpectrum k) ∈ S} :=
  letI := locallyClosedInclusion_isImmersion X S hS
  (pointImmersionEquiv (locallyClosedInclusion X S hS)).trans
    (Equiv.subtypeEquivRight (fun p => by rw [locallyClosedInclusion_range]))

/-- Canonical bijection between the `k`-points of `closedObject X Z` and the `k`-points of `X`
landing in `Z`. -/
def pointClosedEquiv (X : Object k) (Z : Closeds X.scheme) :
    Point (closedObject X Z) ≃
      {p : Point X // p.val (default : PrimeSpectrum k) ∈ (Z : Set X.scheme)} :=
  letI := closedInclusion_isClosedImmersion X Z
  (pointImmersionEquiv (closedInclusion X Z)).trans
    (Equiv.subtypeEquivRight (fun p => by rw [closedInclusion_range]))

/-- Canonical bijection between the `k`-points of `openObject X U` and the `k`-points of `X`
landing in `U`. -/
def pointOpenEquiv (X : Object k) (U : X.scheme.Opens) :
    Point (openObject X U) ≃
      {p : Point X // p.val (default : PrimeSpectrum k) ∈ (U : Set X.scheme)} :=
  letI := openInclusion_isOpenImmersion X U
  (pointImmersionEquiv (openInclusion X U)).trans
    (Equiv.subtypeEquivRight (fun p => by rw [openInclusion_range]))

/-- Complementary immersions partition the `k`-points of `X` into a disjoint sum. -/
def pointClosedOpenEquiv {X Y Z : Object k} (i : Morphism Y X) (j : Morphism Z X)
    [IsImmersion i.hom] [IsImmersion j.hom] (hcomp : Set.range j.hom = (Set.range i.hom)ᶜ) :
    Point Y ⊕ Point Z ≃ Point X :=
  (Equiv.sumCongr (pointImmersionEquiv i)
    ((pointImmersionEquiv j).trans
      (Equiv.subtypeEquivRight (fun p => by rw [hcomp]; rfl)))).trans
    (Equiv.sumCompl (fun p : Point X => p.val (default : PrimeSpectrum k) ∈ Set.range i.hom))

@[simp]
theorem pointClosedOpenEquiv_inl {X Y Z : Object k} (i : Morphism Y X) (j : Morphism Z X)
    [IsImmersion i.hom] [IsImmersion j.hom] (hcomp : Set.range j.hom = (Set.range i.hom)ᶜ)
    (p : Point Y) :
    pointClosedOpenEquiv i j hcomp (Sum.inl p) = pointMap i p := rfl

@[simp]
theorem pointClosedOpenEquiv_inr {X Y Z : Object k} (i : Morphism Y X) (j : Morphism Z X)
    [IsImmersion i.hom] [IsImmersion j.hom] (hcomp : Set.range j.hom = (Set.range i.hom)ᶜ)
    (q : Point Z) :
    pointClosedOpenEquiv i j hcomp (Sum.inr q) = pointMap j q := rfl

/-- An immersion of varieties over `k` induces an injective map on `K`-valued points for every
field extension `K / k`. -/
theorem fieldPointMap_injective_of_immersion {X Y : Object k} (f : Morphism Y X)
    [IsImmersion f.hom] (K : Type) [Field K] [Algebra k K] :
    Function.Injective (fieldPointMap f (K := K)) := by
  intro p q hpq
  apply Subtype.ext
  apply (cancel_mono f.hom).mp
  exact congrArg Subtype.val hpq

/-- A `K`-valued point of `X` lies in the image of an immersion `f : Y ⟶ X` if and only if its
underlying scheme point lies in `Set.range f.hom`. -/
theorem mem_range_fieldPointMap_of_immersion_iff {X Y : Object k}
    (f : Morphism Y X) [IsImmersion f.hom]
    (K : Type) [Field K] [Algebra k K] (p : FieldPoint X K) :
    p ∈ Set.range (fieldPointMap f (K := K)) ↔
      p.val (default : PrimeSpectrum K) ∈ Set.range f.hom := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val (default : PrimeSpectrum K), rfl⟩
  · intro hp
    have hR : Set.range p.val ⊆ Set.range f.hom :=
      (Immersions.range_fieldSpec_subset_iff p.val (Set.range f.hom)).mpr hp
    let L : Spec (.of K) ⟶ Y.scheme := reducedImmersionLift f.hom p.val hR
    have hL : L ≫ f.hom = p.val := reducedImmersionLift_fac f.hom p.val hR
    refine ⟨⟨L, by rw [← f.overBase, ← Category.assoc, hL, p.property]⟩, Subtype.ext hL⟩

/-- Canonical bijection between the `K`-valued points of an immersed subvariety `f : Y ⟶ X` and
those of `X` landing in `Set.range f.hom`. -/
def fieldPointImmersionEquiv {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom]
    (K : Type) [Field K] [Algebra k K] :
    FieldPoint Y K ≃ {p : FieldPoint X K // p.val (default : PrimeSpectrum K) ∈ Set.range f.hom} where
  toFun q := ⟨fieldPointMap f q, ⟨q.val (default : PrimeSpectrum K), rfl⟩⟩
  invFun p :=
    let hR : Set.range p.val.val ⊆ Set.range f.hom :=
      (Immersions.range_fieldSpec_subset_iff p.val.val (Set.range f.hom)).mpr p.property
    let L : Spec (.of K) ⟶ Y.scheme := reducedImmersionLift f.hom p.val.val hR
    ⟨L, by rw [← f.overBase, ← Category.assoc, reducedImmersionLift_fac, p.val.property]⟩
  left_inv q := by
    apply fieldPointMap_injective_of_immersion f K
    apply Subtype.ext
    dsimp only [fieldPointMap]
    exact reducedImmersionLift_fac _ _ _
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [fieldPointMap]
    exact reducedImmersionLift_fac _ _ _

/-- Canonical bijection between the `K`-valued points of `locallyClosedObject X S hS` and those of
`X` landing in `S`. -/
def fieldPointLocallyClosedEquiv (X : Object k) (S : Set X.scheme) (hS : IsLocallyClosed S)
    (K : Type) [Field K] [Algebra k K] :
    FieldPoint (locallyClosedObject X S hS) K ≃
      {p : FieldPoint X K // p.val (default : PrimeSpectrum K) ∈ S} :=
  letI := locallyClosedInclusion_isImmersion X S hS
  (fieldPointImmersionEquiv (locallyClosedInclusion X S hS) K).trans
    (Equiv.subtypeEquivRight (fun p => by rw [locallyClosedInclusion_range]))

/-- Complementary immersions partition the `K`-valued points of `X` into a disjoint sum. -/
def fieldPointClosedOpenEquiv {X Y Z : Object k} (i : Morphism Y X) (j : Morphism Z X)
    [IsImmersion i.hom] [IsImmersion j.hom] (hcomp : Set.range j.hom = (Set.range i.hom)ᶜ)
    (K : Type) [Field K] [Algebra k K] :
    FieldPoint Y K ⊕ FieldPoint Z K ≃ FieldPoint X K :=
  (Equiv.sumCongr (fieldPointImmersionEquiv i K)
    ((fieldPointImmersionEquiv j K).trans
      (Equiv.subtypeEquivRight (fun p => by rw [hcomp]; rfl)))).trans
    (Equiv.sumCompl (fun p : FieldPoint X K => p.val (default : PrimeSpectrum K) ∈ Set.range i.hom))

end Immersions

end Variety

end MotivicMilnor.Section3
