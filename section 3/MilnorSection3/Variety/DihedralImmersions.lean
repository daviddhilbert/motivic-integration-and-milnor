import MilnorSection3.Variety.DihedralObject
import MilnorSection3.Variety.Immersions
import FubiniTheorems.Corollaries.VarietySubsetObjects
import FubiniTheorems.Corollaries.VarietyImmersionFactorizations
import FubiniTheorems.Decomposition.ReducedImmersionSchemeActions
import FubiniTheorems.Decomposition.ReducedImmersionIsomorphisms
import FubiniTheorems.Decomposition.ReducedImmersionRangeProperties

/-!
# Section 3 · `δ̂`-invariant reduced immersions, subvarieties, and complements

Foundation for `δ̂`-invariant locally closed, closed, and open subvarieties of dihedral varieties
(`DihedralVariety.Object`, Definition 3.4 of *Motivic integration and Milnor fiber*,
G. Fichou and Y. Yin).

This file constructs:

* `DihedralVariety.Object.Invariant X D`: `δ̂`-invariance of a subset `D ⊆ X.rot.scheme`, its
  characterization in terms of `μ̂`-invariance and `σ`-invariance (`invariant_iff`), closure under
  Boolean operations and topological closure/coborder, and automatic invariance of ranges and
  preimages of `δ̂`-equivariant morphisms;
* `DihedralVariety.invariantImmersedObject` and `invariantImmersedInclusion`: upgrading any
  `δ̂`-invariant immersion `f : Y ⟶ X.rot.scheme` from a reduced scheme `Y` into a dihedral variety
  `X` to a `DihedralVariety.Object` with the restricted finite-level `δ̂`-action and inherited
  affine-orbit goodness (via `finite_points_affine_neighborhood_over_affine_open`);
* canonical invariant subvarieties: `closedObject` / `closedInclusion`,
  `openObject` / `openInclusion`, `locallyClosedObject` / `locallyClosedInclusion`, and open
  complements (`closedComplementObject` / `closedComplementInclusion` for an invariant closed
  subset, and `complementObject` / `complementInclusion` for an equivariant closed immersion);
* unique equivariant factorization through immersions (`immersionLift`, `immersionLift_unique`),
  canonical equivariant isomorphism between immersions with the same range (`immersionIso`,
  `immersionIso_unique`, `locallyClosedIso`), and nested locally closed inclusions
  (`locallyClosedMorphism`).

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralImmersions`.
* The dihedral immersion constructions and theorems live in `MotivicMilnor.Section3.DihedralVariety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace DihedralVariety

/-! ### `δ̂`-invariant subsets of a dihedral variety -/

/-- A subset `D ⊆ X.rot.scheme` is `δ̂`-invariant if every element `g ∈ δ̂` preserves membership
in `D`. -/
def Object.Invariant (X : Object) (D : Set X.rot.scheme) : Prop :=
  ∀ g : deltaHat, ∀ x : X.rot.scheme, schemePointAction X.action g x ∈ D ↔ x ∈ D

/-- `δ̂`-invariance of a subset `D ⊆ X.rot.scheme` is equivalent to simultaneous `μ̂`-invariance and
`σ`-invariance. -/
theorem Object.invariant_iff (X : Object) (D : Set X.rot.scheme) :
    X.Invariant D ↔
      X.rot.Invariant D ∧ ∀ x : X.rot.scheme, X.real.sigma.asIso.hom x ∈ D ↔ x ∈ D := by
  constructor
  · intro h
    refine ⟨fun η x => ?_, fun x => ?_⟩
    · simpa only [schemePointAction, Object.action_inl] using h (deltaHatInl η) x
    · have h' := h deltaHatConj x
      rw [schemePointAction, Object.action_conj] at h'
      exact h'
  · rintro ⟨hrot, hreal⟩ g x
    rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
    · simpa only [schemePointAction, Object.action_inl] using hrot η x
    · rw [schemePointAction_mul, schemePointAction, Object.action_inl,
        schemePointAction, Object.action_conj]
      exact (hrot η (X.real.sigma.asIso.hom x)).trans (hreal x)

namespace Object.Invariant

theorem toRot {X : Object} {D : Set X.rot.scheme} (h : X.Invariant D) :
    X.rot.Invariant D :=
  ((X.invariant_iff D).mp h).1

theorem sigma {X : Object} {D : Set X.rot.scheme} (h : X.Invariant D) (x : X.rot.scheme) :
    X.real.sigma.asIso.hom x ∈ D ↔ x ∈ D :=
  ((X.invariant_iff D).mp h).2 x

theorem empty (X : Object) : X.Invariant ∅ :=
  fun _ _ => Iff.rfl

theorem univ (X : Object) : X.Invariant Set.univ :=
  fun _ _ => Iff.rfl

theorem compl {X : Object} {D : Set X.rot.scheme} (h : X.Invariant D) :
    X.Invariant Dᶜ :=
  fun g x => not_congr (h g x)

theorem inter {X : Object} {D₁ D₂ : Set X.rot.scheme}
    (h₁ : X.Invariant D₁) (h₂ : X.Invariant D₂) : X.Invariant (D₁ ∩ D₂) :=
  fun g x => and_congr (h₁ g x) (h₂ g x)

theorem union {X : Object} {D₁ D₂ : Set X.rot.scheme}
    (h₁ : X.Invariant D₁) (h₂ : X.Invariant D₂) : X.Invariant (D₁ ∪ D₂) :=
  fun g x => or_congr (h₁ g x) (h₂ g x)

theorem sdiff {X : Object} {D₁ D₂ : Set X.rot.scheme}
    (h₁ : X.Invariant D₁) (h₂ : X.Invariant D₂) : X.Invariant (D₁ \ D₂) :=
  fun g x => and_congr (h₁ g x) (not_congr (h₂ g x))

theorem closure {X : Object} {D : Set X.rot.scheme} (h : X.Invariant D) :
    X.Invariant (closure D) :=
  schemeAction_closure_invariant X.action D h

theorem coborder {X : Object} {D : Set X.rot.scheme} (h : X.Invariant D) :
    X.Invariant (coborder D) :=
  schemeAction_coborder_invariant X.action D h

/-- The image of any `δ̂`-equivariant morphism is `δ̂`-invariant. -/
theorem range_of_morphism {X Y : Object} (f : Morphism Y X) :
    X.Invariant (Set.range f.rot.hom) := by
  have hmem : ∀ (g : deltaHat) (x : X.rot.scheme),
      x ∈ Set.range f.rot.hom → schemePointAction X.action g x ∈ Set.range f.rot.hom := by
    rintro g _ ⟨y, rfl⟩
    refine ⟨schemePointAction Y.action g y, ?_⟩
    exact congrArg (fun m : Y.rot.scheme ⟶ X.rot.scheme => m y) (f.equivariant g)
  intro g x
  constructor
  · intro hx
    have h := hmem g⁻¹ _ hx
    have he : schemePointAction X.action g⁻¹ (schemePointAction X.action g x) = x := by
      rw [← schemePointAction_mul, inv_mul_cancel, schemePointAction_one]
    exact he ▸ h
  · exact hmem g x

/-- The preimage of a `δ̂`-invariant subset along any `δ̂`-equivariant morphism is `δ̂`-invariant. -/
theorem preimage_of_morphism {X Y : Object} (f : Morphism Y X)
    {D : Set X.rot.scheme} (hD : X.Invariant D) :
    Y.Invariant (f.rot.hom ⁻¹' D) := by
  intro g y
  change f.rot.hom (schemePointAction Y.action g y) ∈ D ↔ f.rot.hom y ∈ D
  have he : f.rot.hom (schemePointAction Y.action g y) =
      schemePointAction X.action g (f.rot.hom y) :=
    congrArg (fun m : Y.rot.scheme ⟶ X.rot.scheme => m y) (f.equivariant g)
  rw [he]
  exact hD g (f.rot.hom y)

end Object.Invariant

/-! ### Auxiliary lemmas for restricting `δ̂`-actions to invariant reduced immersions -/

namespace DihedralImmersions

/-- The restricted `δ̂`-action on a reduced scheme immersed onto a `δ̂`-invariant subset of `X`. -/
def restrictedDeltaHatAction (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.rot.scheme) [IsImmersion f] (hInv : X.Invariant (Set.range f)) :
    deltaHat →* Aut Y :=
  reducedImmersionSchemeAction f X.action hInv

@[reassoc]
theorem restrictedDeltaHatAction_fac (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.rot.scheme) [IsImmersion f] (hInv : X.Invariant (Set.range f)) (g : deltaHat) :
    (restrictedDeltaHatAction X f hInv g).asIso.hom ≫ f = f ≫ (X.action g).asIso.hom :=
  reducedImmersionSchemeAction_fac f X.action hInv g

/-- Restricting the full `δ̂`-action and then precomposing with `μ̂ ↪ δ̂` agrees with restricting
the `μ̂`-action directly. -/
theorem restrictedDeltaHatAction_inl_eq (X : Object) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.rot.scheme) [IsImmersion f]
    (hInv : X.Invariant (Set.range f)) (η : muHat) :
    restrictedDeltaHatAction X f hInv (deltaHatInl η) =
      reducedImmersionSchemeAction f X.rot.action hInv.toRot η := by
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply (cancel_mono f).mp
  rw [restrictedDeltaHatAction_fac, reducedImmersionSchemeAction_fac, Object.action_inl]

/-- The restricted `δ̂`-action on an invariant reduced immersion factors through a finite dihedral
group `δ_N`. -/
theorem restrictedDeltaHatAction_finite_level (X : Object) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.rot.scheme) [IsImmersion f]
    (hInv : X.Invariant (Set.range f)) :
    ∃ N : ℕ+, ∃ ρ : deltaN N →* Aut Y,
      restrictedDeltaHatAction X f hInv = ρ.comp (deltaHatProj N) := by
  obtain ⟨N, ρX, hρX⟩ := X.action_finite_level
  have hInvN : ∀ g z, schemePointAction ρX g z ∈ Set.range f ↔ z ∈ Set.range f := by
    intro g z
    obtain ⟨gHat, rfl⟩ := DihedralObject.deltaHatProj_surjective N g
    have hh := hInv gHat z
    rw [hρX] at hh
    exact hh
  refine ⟨N, reducedImmersionSchemeAction f ρX hInvN, ?_⟩
  apply MonoidHom.ext
  intro g
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply (cancel_mono f).mp
  change (restrictedDeltaHatAction X f hInv g).asIso.hom ≫ f =
    (reducedImmersionSchemeAction f ρX hInvN (deltaHatProj N g)).asIso.hom ≫ f
  rw [restrictedDeltaHatAction_fac, reducedImmersionSchemeAction_fac, hρX]
  rfl

/-- Every `δ̂`-orbit under the restricted action is finite. -/
theorem restrictedDeltaHatAction_finite_orbit (X : Object) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.rot.scheme) [IsImmersion f]
    (hInv : X.Invariant (Set.range f)) (y : Y) :
    (Set.range fun g : deltaHat =>
      schemePointAction (restrictedDeltaHatAction X f hInv) g y).Finite := by
  obtain ⟨N, ρ, hρ⟩ := restrictedDeltaHatAction_finite_level X f hInv
  refine (Set.finite_range (fun g : deltaN N => schemePointAction ρ g y)).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨deltaHatProj N g, ?_⟩
  rw [hρ]
  rfl

/-- Inherited affine-orbit goodness for an invariant reduced immersion: every full `δ̂`-orbit in `Y`
lies in an affine open subset of `Y` (via `finite_points_affine_neighborhood_over_affine_open`). -/
theorem restrictedDeltaHatAction_isGood (X : Object) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.rot.scheme) [IsImmersion f]
    (hInv : X.Invariant (Set.range f)) (y : Y) :
    ∃ V : Y.Opens, IsAffineOpen V ∧
      ∀ g : deltaHat, schemePointAction (restrictedDeltaHatAction X f hInv) g y ∈ V := by
  obtain ⟨U, hU, hOrbit⟩ := X.good_action (f y)
  obtain ⟨V, hV, hTV⟩ := finite_points_affine_neighborhood_over_affine_open f
    (Set.range fun g : deltaHat => schemePointAction (restrictedDeltaHatAction X f hInv) g y)
    (restrictedDeltaHatAction_finite_orbit X f hInv y) U hU (by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      have he := congrArg (fun m : Y ⟶ X.rot.scheme => m y)
        (restrictedDeltaHatAction_fac X f hInv g)
      change f (schemePointAction (restrictedDeltaHatAction X f hInv) g y) =
        schemePointAction X.action g (f y) at he
      exact he.symm ▸ hOrbit g)
  exact ⟨V, hV, fun g => hTV ⟨g, rfl⟩⟩

/-- The restricted real structure on an invariant reduced immersion `f : Y ⟶ X.rot.scheme`. -/
def restrictedRealStructure (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.rot.scheme) [IsImmersion f] (hInv : X.Invariant (Set.range f)) :
    RealStructure (underlyingComplex (EquivariantVariety.invariantImmersedObject X.rot f hInv.toRot)) where
  sigma := restrictedDeltaHatAction X f hInv deltaHatConj
  overConj := by
    change (restrictedDeltaHatAction X f hInv deltaHatConj).asIso.hom ≫ (f ≫ X.rot.toC) =
      (f ≫ X.rot.toC) ≫ specConj
    rw [← Category.assoc, restrictedDeltaHatAction_fac, Object.action_conj, Category.assoc]
    exact (congrArg (fun m => f ≫ m) X.real.overConj).trans (Category.assoc _ _ _).symm
  sq := by
    change restrictedDeltaHatAction X f hInv deltaHatConj *
        restrictedDeltaHatAction X f hInv deltaHatConj = 1
    rw [← map_mul, deltaHatConj_mul_self, map_one]

end DihedralImmersions

/-! ### General `δ̂`-invariant reduced immersed subvarieties -/

section Immersions

attribute [local instance] Object.noetherian
attribute [local instance] reducedClosedScheme_isReduced reducedClosedInclusion_isClosedImmersion
attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion

/-- Upgrade any `δ̂`-invariant immersion `f : Y ⟶ X.rot.scheme` from a reduced scheme `Y` into a
dihedral variety `X` to a `DihedralVariety.Object`, with the restricted `δ̂`-action and inherited
affine-orbit goodness. -/
def invariantImmersedObject (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.rot.scheme) [IsImmersion f] (hInv : X.Invariant (Set.range f)) : Object where
  rot := EquivariantVariety.invariantImmersedObject X.rot f hInv.toRot
  real := DihedralImmersions.restrictedRealStructure X f hInv
  inversion η := by
    change DihedralImmersions.restrictedDeltaHatAction X f hInv deltaHatConj *
        reducedImmersionSchemeAction f X.rot.action hInv.toRot η *
        DihedralImmersions.restrictedDeltaHatAction X f hInv deltaHatConj =
      reducedImmersionSchemeAction f X.rot.action hInv.toRot η⁻¹
    rw [← DihedralImmersions.restrictedDeltaHatAction_inl_eq X f hInv η,
      ← DihedralImmersions.restrictedDeltaHatAction_inl_eq X f hInv η⁻¹,
      ← map_mul, ← map_mul, lemma_3_3_conj_eq_inl_inv]
  good y := by
    obtain ⟨V, hV, hOrbit⟩ := DihedralImmersions.restrictedDeltaHatAction_isGood X f hInv y
    refine ⟨V, hV, fun η => ?_, fun η => ?_⟩
    · have h := hOrbit (deltaHatInl η)
      rw [schemePointAction, DihedralImmersions.restrictedDeltaHatAction_inl_eq] at h
      exact h
    · have h := hOrbit (deltaHatInl η * deltaHatConj)
      rw [schemePointAction_mul, schemePointAction,
        DihedralImmersions.restrictedDeltaHatAction_inl_eq] at h
      exact h

/-- The full `δ̂`-action on `invariantImmersedObject X f hInv` coincides with
`reducedImmersionSchemeAction f X.action hInv`. -/
theorem invariantImmersedObject_action (X : Object) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.rot.scheme) [IsImmersion f]
    (hInv : X.Invariant (Set.range f)) :
    (invariantImmersedObject X f hInv).action =
      DihedralImmersions.restrictedDeltaHatAction X f hInv := by
  apply MonoidHom.ext
  intro g
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · rw [Object.action_inl]
    exact (DihedralImmersions.restrictedDeltaHatAction_inl_eq X f hInv η).symm
  · rw [map_mul, map_mul, Object.action_inl, Object.action_conj]
    change reducedImmersionSchemeAction f X.rot.action hInv.toRot η *
        DihedralImmersions.restrictedDeltaHatAction X f hInv deltaHatConj = _
    congr 1
    exact (DihedralImmersions.restrictedDeltaHatAction_inl_eq X f hInv η).symm

/-- The canonical `δ̂`-equivariant immersion `invariantImmersedObject X f hInv ⟶ X`. -/
def invariantImmersedInclusion (X : Object) {Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ X.rot.scheme) [IsImmersion f] (hInv : X.Invariant (Set.range f)) :
    Morphism (invariantImmersedObject X f hInv) X where
  rot := EquivariantVariety.invariantImmersedInclusion X.rot f hInv.toRot
  commutes := by
    change (DihedralImmersions.restrictedDeltaHatAction X f hInv deltaHatConj).asIso.hom ≫ f =
      f ≫ X.real.sigma.asIso.hom
    rw [DihedralImmersions.restrictedDeltaHatAction_fac, Object.action_conj]

@[simp]
theorem invariantImmersedInclusion_hom (X : Object) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.rot.scheme) [IsImmersion f]
    (hInv : X.Invariant (Set.range f)) :
    (invariantImmersedInclusion X f hInv).rot.hom = f := rfl

theorem invariantImmersedInclusion_isImmersion (X : Object) {Y : Scheme.{0}}
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X.rot.scheme) [IsImmersion f]
    (hInv : X.Invariant (Set.range f)) :
    IsImmersion (invariantImmersedInclusion X f hInv).rot.hom :=
  inferInstanceAs (IsImmersion f)

/-! ### Canonical invariant closed, open, complement, and locally closed subvarieties -/

/-- The canonical `δ̂`-invariant reduced closed subvariety of `X` supported on an invariant closed
subset `Z`. -/
def closedObject (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) : Object :=
  invariantImmersedObject X (reducedClosedInclusion Z)
    (by simpa only [reducedClosedInclusion_range] using hZ)

/-- The canonical `δ̂`-equivariant closed immersion `closedObject X Z hZ ⟶ X`. -/
def closedInclusion (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) : Morphism (closedObject X Z hZ) X :=
  invariantImmersedInclusion X (reducedClosedInclusion Z)
    (by simpa only [reducedClosedInclusion_range] using hZ)

@[simp]
theorem closedInclusion_hom (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    (closedInclusion X Z hZ).rot.hom = reducedClosedInclusion Z := rfl

theorem closedInclusion_isClosedImmersion (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    IsClosedImmersion (closedInclusion X Z hZ).rot.hom :=
  reducedClosedInclusion_isClosedImmersion Z

theorem closedInclusion_range (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    Set.range (closedInclusion X Z hZ).rot.hom = (Z : Set X.rot.scheme) :=
  reducedClosedInclusion_range Z

/-- An invariant closed subvariety of an affine dihedral variety is affine. -/
theorem closedObject_isAffine (X : Object) [IsAffine X.rot.scheme] (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    IsAffine (closedObject X Z hZ).rot.scheme :=
  isAffine_of_isAffineHom (reducedClosedInclusion Z)

/-- The canonical `δ̂`-invariant open subvariety of `X` supported on an invariant open subset `U`. -/
def openObject (X : Object) (U : X.rot.scheme.Opens)
    (hU : X.Invariant (U : Set X.rot.scheme)) : Object :=
  letI : AlgebraicGeometry.IsReduced U.toScheme :=
    letI : AlgebraicGeometry.IsReduced X.rot.scheme := X.rot.reduced
    isReduced_of_isOpenImmersion U.ι
  invariantImmersedObject X U.ι (by simpa only [Scheme.Opens.range_ι] using hU)

/-- The canonical `δ̂`-equivariant open immersion `openObject X U hU ⟶ X`. -/
def openInclusion (X : Object) (U : X.rot.scheme.Opens)
    (hU : X.Invariant (U : Set X.rot.scheme)) : Morphism (openObject X U hU) X :=
  letI : AlgebraicGeometry.IsReduced U.toScheme :=
    letI : AlgebraicGeometry.IsReduced X.rot.scheme := X.rot.reduced
    isReduced_of_isOpenImmersion U.ι
  invariantImmersedInclusion X U.ι (by simpa only [Scheme.Opens.range_ι] using hU)

@[simp]
theorem openInclusion_hom (X : Object) (U : X.rot.scheme.Opens)
    (hU : X.Invariant (U : Set X.rot.scheme)) :
    (openInclusion X U hU).rot.hom = U.ι := rfl

theorem openInclusion_isOpenImmersion (X : Object) (U : X.rot.scheme.Opens)
    (hU : X.Invariant (U : Set X.rot.scheme)) :
    IsOpenImmersion (openInclusion X U hU).rot.hom :=
  inferInstanceAs (IsOpenImmersion U.ι)

theorem openInclusion_range (X : Object) (U : X.rot.scheme.Opens)
    (hU : X.Invariant (U : Set X.rot.scheme)) :
    Set.range (openInclusion X U hU).rot.hom = (U : Set X.rot.scheme) :=
  Scheme.Opens.range_ι U

/-- An invariant open subvariety supported on an affine open is affine. -/
theorem openObject_isAffine (X : Object) (U : X.rot.scheme.Opens)
    (hU : X.Invariant (U : Set X.rot.scheme)) (hAff : IsAffineOpen U) :
    IsAffine (openObject X U hU).rot.scheme :=
  hAff

/-- The open complement of a closed subset `Z` of `X.rot.scheme`. -/
def closedComplementOpen (X : Object) (Z : Closeds X.rot.scheme) : X.rot.scheme.Opens :=
  ⟨(Z : Set X.rot.scheme)ᶜ, Z.isClosed.isOpen_compl⟩

theorem closedComplementOpen_invariant (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    X.Invariant (closedComplementOpen X Z : Set X.rot.scheme) :=
  hZ.compl

/-- The `δ̂`-invariant open complement subvariety `X \ Z` of an invariant closed subset `Z`. -/
def closedComplementObject (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) : Object :=
  openObject X (closedComplementOpen X Z) (closedComplementOpen_invariant X Z hZ)

/-- The canonical `δ̂`-equivariant open immersion `X \ Z ⟶ X`. -/
def closedComplementInclusion (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    Morphism (closedComplementObject X Z hZ) X :=
  openInclusion X (closedComplementOpen X Z) (closedComplementOpen_invariant X Z hZ)

theorem closedComplementInclusion_isOpenImmersion (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    IsOpenImmersion (closedComplementInclusion X Z hZ).rot.hom :=
  openInclusion_isOpenImmersion X (closedComplementOpen X Z) (closedComplementOpen_invariant X Z hZ)

theorem closedComplementInclusion_range (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    Set.range (closedComplementInclusion X Z hZ).rot.hom = (Z : Set X.rot.scheme)ᶜ :=
  openInclusion_range X (closedComplementOpen X Z) (closedComplementOpen_invariant X Z hZ)

theorem closedComplementInclusion_range_compl (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    Set.range (closedComplementInclusion X Z hZ).rot.hom =
      (Set.range (closedInclusion X Z hZ).rot.hom)ᶜ := by
  rw [closedComplementInclusion_range, closedInclusion_range]

/-- The open complement of the image of a `δ̂`-equivariant closed immersion `i : Z ⟶ X`. -/
def complementOpen {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.rot.hom] :
    X.rot.scheme.Opens :=
  ⟨(Set.range i.rot.hom)ᶜ, i.rot.hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem complementOpen_invariant {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.rot.hom] :
    X.Invariant (complementOpen i : Set X.rot.scheme) :=
  (Object.Invariant.range_of_morphism i).compl

/-- The `δ̂`-invariant open complement dihedral variety `X \ i(Z)` of an equivariant closed
immersion `i : Z ⟶ X`. -/
def complementObject {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.rot.hom] : Object :=
  openObject X (complementOpen i) (complementOpen_invariant i)

/-- The canonical `δ̂`-equivariant open immersion `X \ i(Z) ⟶ X`. -/
def complementInclusion {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.rot.hom] :
    Morphism (complementObject i) X :=
  openInclusion X (complementOpen i) (complementOpen_invariant i)

theorem complementInclusion_isOpenImmersion {X Z : Object} (i : Morphism Z X)
    [IsClosedImmersion i.rot.hom] :
    IsOpenImmersion (complementInclusion i).rot.hom :=
  openInclusion_isOpenImmersion X (complementOpen i) (complementOpen_invariant i)

theorem complementInclusion_range {X Z : Object} (i : Morphism Z X)
    [IsClosedImmersion i.rot.hom] :
    Set.range (complementInclusion i).rot.hom = (Set.range i.rot.hom)ᶜ :=
  openInclusion_range X (complementOpen i) (complementOpen_invariant i)

/-- The canonical `δ̂`-invariant reduced locally closed subvariety of `X` supported on an invariant
locally closed subset `D ⊆ X.rot.scheme`. -/
def locallyClosedObject (X : Object) (D : Set X.rot.scheme)
    (hD : IsLocallyClosed D) (hi : X.Invariant D) : Object :=
  invariantImmersedObject X (reducedLocallyClosedInclusion D hD)
    (by simpa only [reducedLocallyClosedInclusion_range] using hi)

/-- The canonical `δ̂`-equivariant immersion `locallyClosedObject X D hD hi ⟶ X`. -/
def locallyClosedInclusion (X : Object) (D : Set X.rot.scheme)
    (hD : IsLocallyClosed D) (hi : X.Invariant D) :
    Morphism (locallyClosedObject X D hD hi) X :=
  invariantImmersedInclusion X (reducedLocallyClosedInclusion D hD)
    (by simpa only [reducedLocallyClosedInclusion_range] using hi)

@[simp]
theorem locallyClosedObject_rot (X : Object) (D : Set X.rot.scheme)
    (hD : IsLocallyClosed D) (hi : X.Invariant D) :
    (locallyClosedObject X D hD hi).rot = EquivariantVariety.subsetObject X.rot D hD hi.toRot :=
  rfl

@[simp]
theorem locallyClosedInclusion_hom (X : Object) (D : Set X.rot.scheme)
    (hD : IsLocallyClosed D) (hi : X.Invariant D) :
    (locallyClosedInclusion X D hD hi).rot.hom = reducedLocallyClosedInclusion D hD := rfl

theorem locallyClosedInclusion_isImmersion (X : Object) (D : Set X.rot.scheme)
    (hD : IsLocallyClosed D) (hi : X.Invariant D) :
    IsImmersion (locallyClosedInclusion X D hD hi).rot.hom :=
  reducedLocallyClosedInclusion_isImmersion D hD

theorem locallyClosedInclusion_range (X : Object) (D : Set X.rot.scheme)
    (hD : IsLocallyClosed D) (hi : X.Invariant D) :
    Set.range (locallyClosedInclusion X D hD hi).rot.hom = D :=
  reducedLocallyClosedInclusion_range D hD

/-! ### Equivariant factorization through immersions and uniqueness up to isomorphism -/

/-- A `δ̂`-equivariant morphism `g : Z ⟶ X` whose scheme-point range lies in the range of an
equivariant immersion `f : Y ⟶ X` factors uniquely through `f` as a `δ̂`-equivariant morphism. -/
def immersionLift {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (g : Morphism Z X) (h : Set.range g.rot.hom ⊆ Set.range f.rot.hom) : Morphism Z Y where
  rot := f.rot.factorThrough g.rot h
  commutes := by
    have : AlgebraicGeometry.IsReduced Z.rot.scheme := Z.rot.reduced
    apply (cancel_mono f.rot.hom).mp
    calc
      (Z.real.sigma.asIso.hom ≫ (f.rot.factorThrough g.rot h).hom) ≫ f.rot.hom
          = Z.real.sigma.asIso.hom ≫ g.rot.hom := by
            rw [Category.assoc, f.rot.factorThrough_fac g.rot h]
      _ = g.rot.hom ≫ X.real.sigma.asIso.hom := g.commutes
      _ = ((f.rot.factorThrough g.rot h).hom ≫ f.rot.hom) ≫ X.real.sigma.asIso.hom := by
            rw [f.rot.factorThrough_fac g.rot h]
      _ = (f.rot.factorThrough g.rot h).hom ≫ (f.rot.hom ≫ X.real.sigma.asIso.hom) :=
            Category.assoc _ _ _
      _ = (f.rot.factorThrough g.rot h).hom ≫ (Y.real.sigma.asIso.hom ≫ f.rot.hom) := by
            rw [f.commutes]
      _ = ((f.rot.factorThrough g.rot h).hom ≫ Y.real.sigma.asIso.hom) ≫ f.rot.hom :=
            (Category.assoc _ _ _).symm

@[simp]
theorem immersionLift_fac {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (g : Morphism Z X) (h : Set.range g.rot.hom ⊆ Set.range f.rot.hom) :
    f.comp (immersionLift f g h) = g := by
  ext
  exact f.rot.factorThrough_fac g.rot h

@[reassoc (attr := simp)]
theorem immersionLift_hom_fac {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (g : Morphism Z X) (h : Set.range g.rot.hom ⊆ Set.range f.rot.hom) :
    (immersionLift f g h).rot.hom ≫ f.rot.hom = g.rot.hom :=
  f.rot.factorThrough_fac g.rot h

/-- Uniqueness of the equivariant factorization through an immersion of dihedral varieties. -/
theorem immersionLift_unique {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (g : Morphism Z X) (h : Set.range g.rot.hom ⊆ Set.range f.rot.hom)
    (L : Morphism Z Y) (hL : f.comp L = g) : L = immersionLift f g h := by
  ext
  apply (cancel_mono f.rot.hom).mp
  rw [immersionLift_hom_fac]
  exact congrArg (fun m => m.rot.hom) hL

/-- If `g : Z ⟶ X` is an immersion factoring through an immersion `f : Y ⟶ X`, then the lift
`Z ⟶ Y` is itself an immersion. -/
theorem immersionLift_isImmersion {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (g : Morphism Z X) [IsImmersion g.rot.hom] (h : Set.range g.rot.hom ⊆ Set.range f.rot.hom) :
    IsImmersion (immersionLift f g h).rot.hom := by
  have : IsImmersion ((immersionLift f g h).rot.hom ≫ f.rot.hom) := by
    rw [immersionLift_hom_fac]
    infer_instance
  exact IsImmersion.of_comp _ f.rot.hom

/-- The range of `immersionLift f g h` is the preimage of `Set.range g.rot.hom` under `f.rot.hom`. -/
theorem immersionLift_range {X Y Z : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (g : Morphism Z X) (h : Set.range g.rot.hom ⊆ Set.range f.rot.hom) :
    Set.range (immersionLift f g h).rot.hom = f.rot.hom ⁻¹' Set.range g.rot.hom := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    have he := congrArg (fun m : Z.rot.scheme ⟶ X.rot.scheme => m z) (immersionLift_hom_fac f g h)
    change f.rot.hom ((immersionLift f g h).rot.hom z) ∈ Set.range g.rot.hom
    exact ⟨z, he.symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, f.rot.hom.isEmbedding.injective ?_⟩
    have he := congrArg (fun m : Z.rot.scheme ⟶ X.rot.scheme => m z) (immersionLift_hom_fac f g h)
    exact he.trans hz

/-- Any two `δ̂`-equivariant immersions into `X` with the same scheme-point range are canonically
`δ̂`-equivariantly isomorphic over `X`. -/
def immersionIso {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] (h : Set.range f.rot.hom = Set.range g.rot.hom) :
    Iso Y Z where
  rot := EquivariantVariety.immersedPresentationIso f.rot g.rot h
  commutes := by
    have : AlgebraicGeometry.IsReduced Y.rot.scheme := Y.rot.reduced
    have : AlgebraicGeometry.IsReduced Z.rot.scheme := Z.rot.reduced
    have hEq := reducedImmersionIso_equivariant f.rot.hom g.rot.hom h Y.action Z.action X.action
      f.equivariant g.equivariant deltaHatConj
    rw [Object.action_conj, Object.action_conj] at hEq
    exact hEq

@[simp]
theorem immersionIso_fac {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] (h : Set.range f.rot.hom = Set.range g.rot.hom) :
    g.comp (immersionIso f g h).toMorphism = f := by
  have : AlgebraicGeometry.IsReduced Y.rot.scheme := Y.rot.reduced
  have : AlgebraicGeometry.IsReduced Z.rot.scheme := Z.rot.reduced
  ext
  exact reducedImmersionIso_fac f.rot.hom g.rot.hom h

@[reassoc (attr := simp)]
theorem immersionIso_hom_fac {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] (h : Set.range f.rot.hom = Set.range g.rot.hom) :
    (immersionIso f g h).rot.iso.hom ≫ g.rot.hom = f.rot.hom :=
  congrArg (fun m => m.rot.hom) (immersionIso_fac f g h)

/-- Uniqueness of the equivariant isomorphism between two immersions with the same range over `X`. -/
theorem immersionIso_unique {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] (h : Set.range f.rot.hom = Set.range g.rot.hom)
    (e : Iso Y Z) (he : g.comp e.toMorphism = f) : e = immersionIso f g h := by
  ext
  apply (cancel_mono g.rot.hom).mp
  rw [immersionIso_hom_fac]
  exact congrArg (fun m => m.rot.hom) he

/-- Any `δ̂`-equivariant immersion `f : Y ⟶ X` with range `D` identifies `Y` canonically with
`locallyClosedObject X D hD hi`. -/
def locallyClosedIso {X Y : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (D : Set X.rot.scheme) (hD : IsLocallyClosed D) (hi : X.Invariant D)
    (h : Set.range f.rot.hom = D) :
    Iso Y (locallyClosedObject X D hD hi) :=
  letI := locallyClosedInclusion_isImmersion X D hD hi
  immersionIso f (locallyClosedInclusion X D hD hi)
    (h.trans (locallyClosedInclusion_range X D hD hi).symm)

/-- The canonical `δ̂`-equivariant inclusion morphism between nested invariant locally closed
subvarieties of `X`. -/
def locallyClosedMorphism (X : Object) {A B : Set X.rot.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hiA : X.Invariant A) (hiB : X.Invariant B) (hAB : A ⊆ B) :
    Morphism (locallyClosedObject X A hA hiA) (locallyClosedObject X B hB hiB) :=
  letI := locallyClosedInclusion_isImmersion X B hB hiB
  immersionLift (locallyClosedInclusion X B hB hiB) (locallyClosedInclusion X A hA hiA) (by
    rw [locallyClosedInclusion_range, locallyClosedInclusion_range]
    exact hAB)

@[simp]
theorem locallyClosedMorphism_fac (X : Object) {A B : Set X.rot.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hiA : X.Invariant A) (hiB : X.Invariant B) (hAB : A ⊆ B) :
    (locallyClosedInclusion X B hB hiB).comp (locallyClosedMorphism X hA hB hiA hiB hAB) =
      locallyClosedInclusion X A hA hiA := by
  have := locallyClosedInclusion_isImmersion X B hB hiB
  exact immersionLift_fac _ _ _

theorem locallyClosedMorphism_isImmersion (X : Object) {A B : Set X.rot.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hiA : X.Invariant A) (hiB : X.Invariant B) (hAB : A ⊆ B) :
    IsImmersion (locallyClosedMorphism X hA hB hiA hiB hAB).rot.hom := by
  have := locallyClosedInclusion_isImmersion X A hA hiA
  have := locallyClosedInclusion_isImmersion X B hB hiB
  exact immersionLift_isImmersion _ _ _

theorem locallyClosedMorphism_range (X : Object) {A B : Set X.rot.scheme}
    (hA : IsLocallyClosed A) (hB : IsLocallyClosed B)
    (hiA : X.Invariant A) (hiB : X.Invariant B) (hAB : A ⊆ B) :
    Set.range (locallyClosedMorphism X hA hB hiA hiB hAB).rot.hom =
      (locallyClosedInclusion X B hB hiB).rot.hom ⁻¹' A := by
  have := locallyClosedInclusion_isImmersion X B hB hiB
  rw [locallyClosedMorphism, immersionLift_range, locallyClosedInclusion_range]

/-- A `δ̂`-equivariant immersion with closed range is a closed immersion. -/
theorem immersion_closed_of_range {X Y : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (hf : IsClosed (Set.range f.rot.hom)) : IsClosedImmersion f.rot.hom := by
  have : AlgebraicGeometry.IsReduced Y.rot.scheme := Y.rot.reduced
  exact reduced_immersion_closed_of_range f.rot.hom hf

/-- A `δ̂`-equivariant immersion with open range is an open immersion. -/
theorem immersion_open_of_range {X Y : Object} (f : Morphism Y X) [IsImmersion f.rot.hom]
    (hf : IsOpen (Set.range f.rot.hom)) : IsOpenImmersion f.rot.hom := by
  have : AlgebraicGeometry.IsReduced Y.rot.scheme := Y.rot.reduced
  have : AlgebraicGeometry.IsReduced X.rot.scheme := X.rot.reduced
  exact reduced_immersion_open_of_range f.rot.hom hf

end Immersions

end DihedralVariety

end MotivicMilnor.Section3
