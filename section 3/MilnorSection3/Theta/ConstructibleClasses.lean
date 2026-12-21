import MilnorSection3.Theta.DihedralConstructible
import MilnorSection3.Variety.DihedralAffineStrata
import MilnorSection3.Variety.DihedralForgetful
import FubiniTheorems.Decomposition.DiagonalGeometricValues
import FubiniTheorems.Decomposition.DiagonalGeometricUnit
import FubiniTheorems.Decomposition.DiagonalGeometricProducts
import FubiniTheorems.Decomposition.ConstructibleVarietyClasses
import FubiniTheorems.Decomposition.ConstructibleClassScissors
import FubiniTheorems.Decomposition.ImmersedPresentationLoci
import FubiniTheorems.Decomposition.AffineSpaceProducts
import FubiniTheorems.Decomposition.RationalAffineCoordinateMaps

/-!
# Section 3 · Dihedral constructible spectrum classes and geometric values

Formalization of `δ̂`-invariant constructible subset classes in `DihedralVariety.Raw`
(`K^{♭, δ̂} Var_ℝ`) and the geometric value `DihedralConstructible.geometricValue` assigning to
every dihedral constructible set `X ⊆ ℂ^n` its class in `K^{♭, δ̂} Var_ℝ`.

This constructs the geometric evaluation of dihedral constructible sets on the way to the
homomorphism `Θ` at the start of Section 3.3 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

In the paper, Kummer coordinates give the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` of (3.6) (as in
[Forey–Yin, *Fubini*, Notation 7.3] and [HL, §4.3]): for `U ∈ RES` contained in a product of residue lines
`∏_j L_{a_j/N}`, `Θ([U])` is the class of the image `g_r(U(puC)) ⊆ ℂ^n` under the Kummer coordinates
for the positive root `r = rv(t^{1/N})` in `puR`, with `σ ∈ μ̂` acting by `x_j ↦ σ_N^{a_j} x_j` and `c`
by complex conjugation.

Concretely, this module establishes:

* `spectrum_conj_invariant`: conjugation invariance of `complexSpectrumExtension` on all prime
  spectrum points of `𝔸^n_ℂ` (deduced from tuple-point conjugation invariance via
  `constructible_eq_of_complex_points`);
* equivariant coordinate projections `DihedralVariety.diagonalLeft`, `DihedralVariety.diagonalRight`,
  the equivariant product isomorphism `DihedralVariety.diagonalProductIso` identifying
  `diagonalObject (Fin.append q r)` with `product (diagonalObject q) (diagonalObject r)`, and
  `DihedralVariety.diagonalProductMap`;
* `DihedralVariety.constructibleClass X D hc hi : DihedralVariety.Raw` for every `δ̂`-invariant
  constructible subset `D` of a dihedral variety `X`, constructed from a finite `δ̂`-invariant
  locally closed partition (`finite_invariant_constructible_substrata` applied to a finite dihedral
  level `δ_N`) and independent of the chosen `ImmersedPresentation` by intersection refinement;
* the complete API for `constructibleClass`: presentation equality, immersed subvarieties, empty
  and universal sets, disjoint unions, constructible scissors, reduced products, diagonal affine
  products, and compatibility with `EquivariantVariety.constructibleClass` after forgetting the
  real structure;
* `DihedralConstructible.geometricValue : DihedralConstructible.Object → DihedralVariety.Raw`,
  with its empty, unit, scissor, product, and real-forgetful compatibility theorems.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Theta.ConstructibleClasses`.
* `spectrum_conj_invariant` lives in `MotivicMilnor.Section3`.
* Variety-side constructible classes and diagonal product maps live in
  `MotivicMilnor.Section3.DihedralVariety`.
* `geometricValue` and its properties live in `MotivicMilnor.Section3.DihedralConstructible`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace MotivicMilnor.Section3

namespace Theta.ConstructibleClasses

/-! ### Conjugation invariance of constructible subsets of `Spec ℂ[x₁, …, xₙ]` -/

/-- Coordinate renaming `MvPolynomial.rename f` commutes with coordinatewise coefficient conjugation
`affineConjRingHom`. -/
theorem affineConjRingHom_comp_rename {n m : ℕ} (f : Fin n → Fin m) :
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom m).comp
        (MvPolynomial.rename (R := ℂ) f).toRingHom =
      (MvPolynomial.rename (R := ℂ) f).toRingHom.comp
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom m
        (MvPolynomial.rename f (MvPolynomial.C z)) =
      MvPolynomial.rename f (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (MvPolynomial.C z))
    rw [MvPolynomial.rename_C, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C, MvPolynomial.rename_C]
  · intro i
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom m
        (MvPolynomial.rename f (MvPolynomial.X i)) =
      MvPolynomial.rename f (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (MvPolynomial.X i))
    rw [MvPolynomial.rename_X, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X, MvPolynomial.rename_X]

/-- A constructible subset of `Spec ℂ[x₁, …, xₙ]` is invariant under the canonical affine real
structure `RealStructure.affine n` as soon as its complex tuple points are closed under
coordinatewise complex conjugation. -/
theorem constructible_conj_invariant_of_complex_points {n : ℕ}
    (U : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) (hU : IsConstructible U)
    (hpoint : ∀ x : Fin n → ℂ,
      complexTupleSpectrumPoint (tupleConj x) ∈ U ↔ complexTupleSpectrumPoint x ∈ U) :
    ∀ p, (RealStructure.affine n).sigma.asIso.hom p ∈ U ↔ p ∈ U := by
  have : NoetherianSpace (RealStructure.affineComplexVariety n).scheme :=
    (DihedralVariety.diagonalObject (fun _ : Fin n => (0 : ℚ))).noetherian
  let σ := (RealStructure.affine n).sigma.asIso.hom
  have hpre : IsConstructible (σ ⁻¹' U) :=
    hU.preimage σ.continuous (fun _ _ _ => fun _ _ _ => NoetherianSpace.isCompact _)
  have he : σ ⁻¹' U = U := constructible_eq_of_complex_points _ _ hpre hU (fun φ => by
    rw [← complexTupleSpectrumPoint_algHom φ]
    have hσ : σ (complexTupleSpectrumPoint (fun i => φ (MvPolynomial.X i))) =
        complexTupleSpectrumPoint (tupleConj (fun i => φ (MvPolynomial.X i))) := by
      have h := DihedralVariety.diagonalObject_point_action_conj (fun _ : Fin n => (0 : ℚ))
        (fun i => φ (MvPolynomial.X i))
      rw [schemePointAction, DihedralVariety.Object.action_conj] at h
      exact h
    change σ (complexTupleSpectrumPoint (fun i => φ (MvPolynomial.X i))) ∈ U ↔ _
    rw [hσ]
    exact hpoint (fun i => φ (MvPolynomial.X i)))
  intro p
  exact Set.ext_iff.mp he p

/-- Conjugation invariance of `complexSpectrumExtension D hD` on all prime spectrum points for any
definable conjugation-invariant tuple set `D ⊆ ℂ^n`. -/
theorem complexSpectrumExtension_conj_invariant {n : ℕ} (D : Set (Fin n → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D) (hcD : ConjInvariant D) :
    ∀ p, (RealStructure.affine n).sigma.asIso.hom p ∈ complexSpectrumExtension D hD ↔
      p ∈ complexSpectrumExtension D hD := by
  apply constructible_conj_invariant_of_complex_points _ (complexSpectrumExtension_constructible D hD)
  intro x
  rw [complexSpectrumExtension_point, complexSpectrumExtension_point]
  exact hcD x

/-- Full `δ̂`-invariance of `complexSpectrumExtension D hD` inside `diagonalObject q` for any
definable, rotation- and conjugation-invariant tuple set `D ⊆ ℂ^n`. -/
theorem complexSpectrumExtension_dihedral_invariant {n : ℕ} (q : Fin n → ℚ) (D : Set (Fin n → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant q D) (hcD : ConjInvariant D) :
    (DihedralVariety.diagonalObject q).Invariant (complexSpectrumExtension D hD) :=
  ((DihedralVariety.diagonalObject q).invariant_iff _).mpr
    ⟨complexSpectrumExtension_invariant q D hD hiD,
      complexSpectrumExtension_conj_invariant D hD hcD⟩

end Theta.ConstructibleClasses

/-! ### Conjugation invariance of the spectrum extension of a dihedral constructible object -/

/-- Conjugation invariance of the prime-spectrum extension of a dihedral constructible object
`X ⊆ ℂ^n`.

Every dihedral constructible object `X` has a conjugation-invariant domain in `ℂ^n`; this theorem
transfers conjugation invariance to all scheme points of `Spec ℂ[x₁, …, xₙ]`, preparing the
assignment of `δ̂`-invariant geometric classes in `K^{♭, δ̂} Var_ℝ` for the homomorphism `Θ` of
Section 3.3 of *Motivic integration and Milnor fiber*. -/
theorem spectrum_conj_invariant (X : DihedralConstructible.Object) :
    let D := complexSpectrumExtension X.rot.domain X.rot.definable
    ∀ p,
      (DihedralVariety.diagonalObject X.rot.weights).real.sigma.asIso.hom p ∈ D ↔ p ∈ D :=
  Theta.ConstructibleClasses.complexSpectrumExtension_conj_invariant X.rot.domain X.rot.definable
    X.real

/-! ### Diagonal coordinate morphisms and product identifications in `DihedralVariety` -/

namespace DihedralVariety

/-- A coordinate renaming respecting rational weights induces a `δ̂`-equivariant morphism between
diagonal dihedral affine spaces. -/
def diagonalCoordinateMap {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    (f : Fin n → Fin m) (hf : ∀ i, r (f i) = q i) :
    Morphism (diagonalObject r) (diagonalObject q) where
  rot := rationalAffineCoordinateMap q r f hf
  commutes := by
    change (RealStructure.affine m).sigma.asIso.hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) f).toRingHom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) f).toRingHom) ≫
        (RealStructure.affine n).sigma.asIso.hom
    rw [RealStructure.affine_sigma_hom, RealStructure.affine_sigma_hom,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact Theta.ConstructibleClasses.affineConjRingHom_comp_rename f

/-- Left coordinate projection `diagonalObject (Fin.append q r) ⟶ diagonalObject q`. -/
def diagonalLeft {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) :
    Morphism (diagonalObject (Fin.append q r)) (diagonalObject q) :=
  diagonalCoordinateMap q (Fin.append q r) (Fin.castAdd m) (fun i => Fin.append_left q r i)

/-- Right coordinate projection `diagonalObject (Fin.append q r) ⟶ diagonalObject r`. -/
def diagonalRight {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) :
    Morphism (diagonalObject (Fin.append q r)) (diagonalObject r) :=
  diagonalCoordinateMap r (Fin.append q r) (Fin.natAdd n) (fun j => Fin.append_right q r j)

@[simp]
theorem diagonalLeft_rot {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) :
    (diagonalLeft q r).rot = rationalAffineLeft q r := rfl

@[simp]
theorem diagonalRight_rot {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) :
    (diagonalRight q r).rot = rationalAffineRight q r := rfl

/-- Canonical `δ̂`-equivariant isomorphism identifying `diagonalObject (Fin.append q r)` with the
reduced product `product (diagonalObject q) (diagonalObject r)`. -/
def diagonalProductIso {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) :
    Iso (diagonalObject (Fin.append q r)) (product (diagonalObject q) (diagonalObject r)) := by
  let L := productLift (diagonalLeft q r) (diagonalRight q r)
  have hhom : (affineSpaceReducedProductIso n m).hom = L.rot.hom := by
    apply reducedPullback_hom_ext (diagonalObject q).rot.toC (diagonalObject r).rot.toC
    · exact (affineSpaceReducedProductIso_fst n m).trans
        (productLift_hom_fst (diagonalLeft q r) (diagonalRight q r)).symm
    · exact (affineSpaceReducedProductIso_snd n m).trans
        (productLift_hom_snd (diagonalLeft q r) (diagonalRight q r)).symm
  exact
    { rot :=
        { iso := affineSpaceReducedProductIso n m
          overC := hhom.symm ▸ L.rot.overC
          equivariant := fun η => hhom.symm ▸ L.rot.equivariant η }
      commutes := hhom.symm ▸ L.commutes }

@[simp]
theorem diagonalProductIso_hom {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) :
    (diagonalProductIso q r).rot.iso.hom = (affineSpaceReducedProductIso n m).hom := rfl

@[simp]
theorem diagonalProductIso_inv {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) :
    (diagonalProductIso q r).rot.iso.inv = (affineSpaceReducedProductIso n m).inv := rfl

/-- The `δ̂`-equivariant product morphism `product Y Z ⟶ diagonalObject (Fin.append q r)` induced by
morphisms `f : Y ⟶ diagonalObject q` and `g : Z ⟶ diagonalObject r`. -/
def diagonalProductMap {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) {Y Z : Object}
    (f : Morphism Y (diagonalObject q)) (g : Morphism Z (diagonalObject r)) :
    Morphism (product Y Z) (diagonalObject (Fin.append q r)) :=
  (diagonalProductIso q r).invMorphism.comp (productMap f g)

theorem diagonalProductMap_hom {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) {Y Z : Object}
    (f : Morphism Y (diagonalObject q)) (g : Morphism Z (diagonalObject r)) :
    (diagonalProductMap q r f g).rot.hom = affineImmersedProductMap q r f.rot g.rot :=
  rfl

theorem diagonalProductMap_immersion {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) {Y Z : Object}
    (f : Morphism Y (diagonalObject q)) (g : Morphism Z (diagonalObject r))
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    IsImmersion (diagonalProductMap q r f g).rot.hom :=
  affineImmersedProductMap_immersion q r f.rot g.rot

theorem diagonalProductMap_range {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) {Y Z : Object}
    (f : Morphism Y (diagonalObject q)) (g : Morphism Z (diagonalObject r)) :
    Set.range (diagonalProductMap q r f g).rot.hom =
      (diagonalLeft q r).rot.hom ⁻¹' Set.range f.rot.hom ∩
        (diagonalRight q r).rot.hom ⁻¹' Set.range g.rot.hom :=
  affineImmersedProductMap_range q r f.rot g.rot

/-! ### Operations on `ImmersedPresentation` and constructible subset classes -/

namespace ImmersedPresentation

/-- The locus of any `ImmersedPresentation` is constructible in `X.rot.scheme`. -/
theorem constructible {X : Object} {D : Set X.rot.scheme} (c : ImmersedPresentation X D) :
    IsConstructible D := by
  let _ := c.finite
  have := X.noetherian
  have (i : c.index) := c.immersion i
  rw [c.locus_eq]
  exact IsConstructible.iUnion (fun i =>
    locallyClosed_constructible_of_noetherian (c.inclusion i).rot.hom.isLocallyClosed_range)

/-- Transport an `ImmersedPresentation` along an equality of subsets. -/
def changeLocus {X : Object} {D E : Set X.rot.scheme} (c : ImmersedPresentation X D) (he : D = E) :
    ImmersedPresentation X E :=
  he ▸ c

theorem changeLocus_value {X : Object} {D E : Set X.rot.scheme} (c : ImmersedPresentation X D)
    (he : D = E) : (c.changeLocus he).value = c.value := by
  subst E
  rfl

end ImmersedPresentation

/-- The singleton `ImmersedPresentation` of the range of an equivariant immersion `f : Y ⟶ X`. -/
def singletonImmersedPresentation {X Y : Object} (f : Morphism Y X) [IsImmersion f.rot.hom] :
    ImmersedPresentation X (Set.range f.rot.hom) where
  index := PUnit
  finite := inferInstance
  piece := fun _ => Y
  inclusion := fun _ => f
  immersion := fun _ => inferInstance
  contained := fun _ => Set.Subset.refl _
  partition := fun _ =>
    ⟨fun hx => ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩, fun ⟨_, hx, _⟩ => hx⟩

/-- The empty `ImmersedPresentation` of `∅ ⊆ X.rot.scheme`. -/
def emptyImmersedPresentation (X : Object) : ImmersedPresentation X ∅ where
  index := Fin 0
  finite := inferInstance
  piece := Fin.elim0
  inclusion := fun i => Fin.elim0 i
  immersion := fun i => Fin.elim0 i
  contained := fun i => Fin.elim0 i
  partition := fun _ => by simp

/-- Disjoint union of two `ImmersedPresentation`s inside `X`. -/
def appendImmersedPresentation {X : Object} {D E : Set X.rot.scheme}
    (c : ImmersedPresentation X D) (d : ImmersedPresentation X E) (hDE : Disjoint D E) :
    ImmersedPresentation X (D ∪ E) := by
  letI := c.finite
  letI := d.finite
  refine
    { index := c.index ⊕ d.index
      finite := inferInstance
      piece := Sum.elim c.piece d.piece
      inclusion := fun j => Sum.casesOn j c.inclusion d.inclusion
      immersion := fun j => ?_
      contained := fun j => ?_
      partition := fun x => ?_ }
  · cases j with
    | inl i => exact c.immersion i
    | inr i => exact d.immersion i
  · cases j with
    | inl i => exact (c.contained i).trans Set.subset_union_left
    | inr i => exact (d.contained i).trans Set.subset_union_right
  · constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi, huniq⟩ := (c.partition x).mp hx
        refine ⟨Sum.inl i, hi, ?_⟩
        intro j hj
        cases j with
        | inl j => exact congrArg Sum.inl (huniq j hj)
        | inr j => exact False.elim (Set.disjoint_left.mp hDE hx (d.contained j hj))
      · obtain ⟨i, hi, huniq⟩ := (d.partition x).mp hx
        refine ⟨Sum.inr i, hi, ?_⟩
        intro j hj
        cases j with
        | inl j => exact False.elim (Set.disjoint_left.mp hDE (c.contained j hj) hx)
        | inr j => exact congrArg Sum.inr (huniq j hj)
    · rintro ⟨j, hj, _⟩
      cases j with
      | inl i => exact Or.inl (c.contained i hj)
      | inr i => exact Or.inr (d.contained i hj)

theorem appendImmersedPresentation_value {X : Object} {D E : Set X.rot.scheme}
    (c : ImmersedPresentation X D) (d : ImmersedPresentation X E) (hDE : Disjoint D E) :
    (appendImmersedPresentation c d hDE).value = c.value + d.value := by
  let _ := c.finite
  let _ := d.finite
  change (∑ j : c.index ⊕ d.index, cls (Sum.elim c.piece d.piece j)) = _
  exact Fintype.sum_sum_type _

/-- Every `δ̂`-invariant constructible subset of a dihedral variety `X` admits a finite
`δ̂`-invariant `ImmersedPresentation` (obtained by applying `finite_invariant_constructible_substrata`
to a finite dihedral level `δ_N` of `X.action`). -/
theorem invariant_constructible_immersed_presentation (X : Object) (D : Set X.rot.scheme)
    (hD : IsConstructible D) (hiD : X.Invariant D) : Nonempty (ImmersedPresentation X D) := by
  obtain ⟨N, ρ, hρ⟩ := X.action_finite_level
  have hiρ : ∀ g x, schemePointAction ρ g x ∈ D ↔ x ∈ D := by
    intro g x
    obtain ⟨gHat, rfl⟩ := DihedralObject.deltaHatProj_surjective N g
    have hh := hiD gHat x
    rw [hρ] at hh
    exact hh
  obtain ⟨n, S, hS, hSD, hSi, hpart, _⟩ := finite_invariant_constructible_substrata
    (schemeActionHomeomorph ρ) D hD hiρ
    (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hiS (i : Fin n) : X.Invariant (S i) := by
    intro g x
    rw [hρ]
    exact hSi i (deltaHatProj N g) x
  refine ⟨?_⟩
  exact
    { index := Fin n
      finite := inferInstance
      piece := fun i => locallyClosedObject X (S i) (hS i) (hiS i)
      inclusion := fun i => locallyClosedInclusion X (S i) (hS i) (hiS i)
      immersion := fun i => locallyClosedInclusion_isImmersion X (S i) (hS i) (hiS i)
      contained := fun i =>
        (locallyClosedInclusion_range X (S i) (hS i) (hiS i)).subset.trans (hSD i)
      partition := fun x => by
        simp only [locallyClosedInclusion_range]
        exact hpart x }

/-- The class in `DihedralVariety.Raw` (`K^{♭, δ̂} Var_ℝ`) of a `δ̂`-invariant constructible subset
`D ⊆ X.rot.scheme`, defined as the sum of piece classes of a finite `δ̂`-invariant
`ImmersedPresentation` and independent of that choice by `ImmersedPresentation.value_independent`. -/
def constructibleClass (X : Object) (D : Set X.rot.scheme)
    (hc : IsConstructible D) (hi : X.Invariant D) : Raw :=
  (Classical.choice (invariant_constructible_immersed_presentation X D hc hi)).value

/-- `constructibleClass X D hc hi` equals the value of every `ImmersedPresentation X D`. -/
theorem constructibleClass_eq_presentation (X : Object) (D : Set X.rot.scheme)
    (hc : IsConstructible D) (hi : X.Invariant D) (c : ImmersedPresentation X D) :
    constructibleClass X D hc hi = c.value :=
  ImmersedPresentation.value_independent _ c

theorem constructibleClass_set_congr (X : Object) (D E : Set X.rot.scheme)
    (hD : IsConstructible D) (hE : IsConstructible E)
    (hiD : X.Invariant D) (hiE : X.Invariant E) (he : D = E) :
    constructibleClass X D hD hiD = constructibleClass X E hE hiE := by
  subst E
  rfl

/-- The constructible class of the range of an equivariant immersion `f : Y ⟶ X` is `cls Y`. -/
theorem constructibleClass_of_immersion {X Y : Object} (f : Morphism Y X)
    [IsImmersion f.rot.hom] :
    constructibleClass X (Set.range f.rot.hom)
      (by have := X.noetherian; exact locallyClosed_constructible_of_noetherian f.rot.hom.isLocallyClosed_range)
      (Object.Invariant.range_of_morphism f) = cls Y := by
  rw [constructibleClass_eq_presentation _ _ _ _ (singletonImmersedPresentation f)]
  simp [ImmersedPresentation.value, singletonImmersedPresentation]

/-- The constructible class of the empty subset of `X` is `0`. -/
theorem constructibleClass_empty (X : Object) :
    constructibleClass X ∅ IsConstructible.empty (Object.Invariant.empty X) = 0 := by
  rw [constructibleClass_eq_presentation _ _ _ _ (emptyImmersedPresentation X)]
  simp [ImmersedPresentation.value, emptyImmersedPresentation]

/-- The constructible class of all of `X` is `cls X`. -/
theorem constructibleClass_univ (X : Object) :
    constructibleClass X Set.univ IsConstructible.univ (Object.Invariant.univ X) = cls X := by
  let f := Morphism.id X
  have : IsImmersion f.rot.hom := inferInstanceAs (IsImmersion (𝟙 X.rot.scheme))
  let c := (singletonImmersedPresentation f).changeLocus Set.range_id
  rw [constructibleClass_eq_presentation _ _ _ _ c, ImmersedPresentation.changeLocus_value]
  simp [ImmersedPresentation.value, singletonImmersedPresentation]

/-- Disjoint union additivity for `constructibleClass`. -/
theorem constructibleClass_disjoint_union (X : Object) (D E : Set X.rot.scheme)
    (hD : IsConstructible D) (hE : IsConstructible E)
    (hiD : X.Invariant D) (hiE : X.Invariant E) (hDE : Disjoint D E) :
    constructibleClass X (D ∪ E) (hD.union hE) (hiD.union hiE) =
      constructibleClass X D hD hiD + constructibleClass X E hE hiE := by
  let c := Classical.choice (invariant_constructible_immersed_presentation X D hD hiD)
  let d := Classical.choice (invariant_constructible_immersed_presentation X E hE hiE)
  rw [constructibleClass_eq_presentation _ _ _ _ (appendImmersedPresentation c d hDE),
    appendImmersedPresentation_value]
  rfl

/-- Constructible scissor relation for `constructibleClass`: `[D] = [D ∩ E] + [D \ E]`. -/
theorem constructibleClass_scissor (X : Object) (D E : Set X.rot.scheme)
    (hD : IsConstructible D) (hE : IsConstructible E)
    (hiD : X.Invariant D) (hiE : X.Invariant E) :
    constructibleClass X D hD hiD =
      constructibleClass X (D ∩ E) (hD.inter hE) (hiD.inter hiE) +
        constructibleClass X (D \ E) (hD.sdiff hE) (hiD.sdiff hiE) := by
  have hDE : Disjoint (D ∩ E) (D \ E) := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hh := constructibleClass_disjoint_union X (D ∩ E) (D \ E) (hD.inter hE) (hD.sdiff hE)
    (hiD.inter hiE) (hiD.sdiff hiE) hDE
  simpa only [Set.inter_union_sdiff] using hh

/-! ### Products of constructible subsets and product additivity of `constructibleClass` -/

/-- The product locus `p₁⁻¹(D) ∩ p₂⁻¹(E)` inside `product X Y`. -/
def productLocus (X Y : Object) (D : Set X.rot.scheme) (E : Set Y.rot.scheme) :
    Set (product X Y).rot.scheme :=
  (productFst X Y).rot.hom ⁻¹' D ∩ (productSnd X Y).rot.hom ⁻¹' E

theorem productLocus_constructible (X Y : Object) {D : Set X.rot.scheme} {E : Set Y.rot.scheme}
    (hD : IsConstructible D) (hE : IsConstructible E) :
    IsConstructible (productLocus X Y D E) := by
  have := (product X Y).noetherian
  exact (hD.preimage (productFst X Y).rot.hom.continuous
      (fun _ _ _ => fun _ _ _ => NoetherianSpace.isCompact _)).inter
    (hE.preimage (productSnd X Y).rot.hom.continuous
      (fun _ _ _ => fun _ _ _ => NoetherianSpace.isCompact _))

theorem productLocus_invariant (X Y : Object) {D : Set X.rot.scheme} {E : Set Y.rot.scheme}
    (hiD : X.Invariant D) (hiE : Y.Invariant E) :
    (product X Y).Invariant (productLocus X Y D E) :=
  (Object.Invariant.preimage_of_morphism (productFst X Y) hiD).inter
    (Object.Invariant.preimage_of_morphism (productSnd X Y) hiE)

/-- Product of two `ImmersedPresentation`s inside `product X Y`. -/
def productImmersedPresentation {X Y : Object} {D : Set X.rot.scheme} {E : Set Y.rot.scheme}
    (c : ImmersedPresentation X D) (d : ImmersedPresentation Y E) :
    ImmersedPresentation (product X Y) (productLocus X Y D E) := by
  letI := c.finite
  letI := d.finite
  letI (i : c.index) := c.immersion i
  letI (j : d.index) := d.immersion j
  refine
    { index := c.index × d.index
      finite := inferInstance
      piece := fun p => product (c.piece p.1) (d.piece p.2)
      inclusion := fun p => productMap (c.inclusion p.1) (d.inclusion p.2)
      immersion := fun p => productMap_immersion (c.inclusion p.1) (d.inclusion p.2)
      contained := fun p z hz => ?_
      partition := fun z => ?_ }
  · rw [productMap_range] at hz
    exact ⟨c.contained p.1 hz.1, d.contained p.2 hz.2⟩
  · have he (p : c.index × d.index) :
        z ∈ Set.range (productMap (c.inclusion p.1) (d.inclusion p.2)).rot.hom ↔
          (productFst X Y).rot.hom z ∈ Set.range (c.inclusion p.1).rot.hom ∧
            (productSnd X Y).rot.hom z ∈ Set.range (d.inclusion p.2).rot.hom := by
      rw [productMap_range]
      rfl
    constructor
    · intro hz
      obtain ⟨i, hi, hui⟩ := (c.partition ((productFst X Y).rot.hom z)).mp hz.1
      obtain ⟨j, hj, huj⟩ := (d.partition ((productSnd X Y).rot.hom z)).mp hz.2
      refine ⟨(i, j), (he (i, j)).mpr ⟨hi, hj⟩, fun p hp => ?_⟩
      have hh := (he p).mp hp
      exact Prod.ext (hui p.1 hh.1) (huj p.2 hh.2)
    · rintro ⟨p, hp, _⟩
      have hh := (he p).mp hp
      exact ⟨c.contained p.1 hh.1, d.contained p.2 hh.2⟩

theorem productImmersedPresentation_value {X Y : Object}
    {D : Set X.rot.scheme} {E : Set Y.rot.scheme}
    (c : ImmersedPresentation X D) (d : ImmersedPresentation Y E) :
    (productImmersedPresentation c d).value = c.value * d.value := by
  let _ := c.finite
  let _ := d.finite
  change (∑ p : c.index × d.index, cls (product (c.piece p.1) (d.piece p.2))) =
    (∑ i, cls (c.piece i)) * (∑ j, cls (d.piece j))
  simp_rw [cls_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- Multiplicativity of `constructibleClass` for reduced products of dihedral varieties. -/
theorem constructibleClass_product (X Y : Object) (D : Set X.rot.scheme) (E : Set Y.rot.scheme)
    (hD : IsConstructible D) (hE : IsConstructible E)
    (hiD : X.Invariant D) (hiE : Y.Invariant E) :
    constructibleClass (product X Y) (productLocus X Y D E)
      (productLocus_constructible X Y hD hE) (productLocus_invariant X Y hiD hiE) =
      constructibleClass X D hD hiD * constructibleClass Y E hE hiE := by
  let c := Classical.choice (invariant_constructible_immersed_presentation X D hD hiD)
  let d := Classical.choice (invariant_constructible_immersed_presentation Y E hE hiE)
  rw [constructibleClass_eq_presentation _ _ _ _ (productImmersedPresentation c d),
    productImmersedPresentation_value]
  rfl

/-- `affineProductLocus q r D E` is `δ̂`-invariant inside `diagonalObject (Fin.append q r)`. -/
theorem affineProductLocus_dihedral_invariant {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))}
    {E : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))}
    (hiD : (diagonalObject q).Invariant D) (hiE : (diagonalObject r).Invariant E) :
    (diagonalObject (Fin.append q r)).Invariant (affineProductLocus q r D E) :=
  (Object.Invariant.preimage_of_morphism (diagonalLeft q r) hiD).inter
    (Object.Invariant.preimage_of_morphism (diagonalRight q r) hiE)

/-- Product of immersed presentations inside `diagonalObject (Fin.append q r)`. -/
def diagonalProductImmersedPresentation {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))}
    {E : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))}
    (c : ImmersedPresentation (diagonalObject q) D)
    (d : ImmersedPresentation (diagonalObject r) E) :
    ImmersedPresentation (diagonalObject (Fin.append q r)) (affineProductLocus q r D E) := by
  letI := c.finite
  letI := d.finite
  letI (i : c.index) := c.immersion i
  letI (j : d.index) := d.immersion j
  refine
    { index := c.index × d.index
      finite := inferInstance
      piece := fun p => product (c.piece p.1) (d.piece p.2)
      inclusion := fun p => diagonalProductMap q r (c.inclusion p.1) (d.inclusion p.2)
      immersion := fun p => diagonalProductMap_immersion q r (c.inclusion p.1) (d.inclusion p.2)
      contained := fun p z hz => ?_
      partition := fun z => ?_ }
  · rw [diagonalProductMap_range] at hz
    exact ⟨c.contained p.1 hz.1, d.contained p.2 hz.2⟩
  · have he (p : c.index × d.index) :
        z ∈ Set.range (diagonalProductMap q r (c.inclusion p.1) (d.inclusion p.2)).rot.hom ↔
          (diagonalLeft q r).rot.hom z ∈ Set.range (c.inclusion p.1).rot.hom ∧
            (diagonalRight q r).rot.hom z ∈ Set.range (d.inclusion p.2).rot.hom := by
      rw [diagonalProductMap_range]
      rfl
    constructor
    · intro hz
      obtain ⟨i, hi, hui⟩ := (c.partition ((diagonalLeft q r).rot.hom z)).mp hz.1
      obtain ⟨j, hj, huj⟩ := (d.partition ((diagonalRight q r).rot.hom z)).mp hz.2
      refine ⟨(i, j), (he (i, j)).mpr ⟨hi, hj⟩, fun p hp => ?_⟩
      have hh := (he p).mp hp
      exact Prod.ext (hui p.1 hh.1) (huj p.2 hh.2)
    · rintro ⟨p, hp, _⟩
      have hh := (he p).mp hp
      exact ⟨c.contained p.1 hh.1, d.contained p.2 hh.2⟩

theorem diagonalProductImmersedPresentation_value {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))}
    {E : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))}
    (c : ImmersedPresentation (diagonalObject q) D)
    (d : ImmersedPresentation (diagonalObject r) E) :
    (diagonalProductImmersedPresentation q r c d).value = c.value * d.value := by
  let _ := c.finite
  let _ := d.finite
  change (∑ p : c.index × d.index, cls (product (c.piece p.1) (d.piece p.2))) =
    (∑ i, cls (c.piece i)) * (∑ j, cls (d.piece j))
  simp_rw [cls_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- Multiplicativity of `constructibleClass` on diagonal dihedral affine spaces. -/
theorem constructibleClass_diagonal_product {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    (D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)))
    (E : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ)))
    (hD : IsConstructible D) (hE : IsConstructible E)
    (hiD : (diagonalObject q).Invariant D) (hiE : (diagonalObject r).Invariant E) :
    constructibleClass (diagonalObject (Fin.append q r)) (affineProductLocus q r D E)
      (affineProductLocus_constructible q r hD hE)
      (affineProductLocus_dihedral_invariant q r hiD hiE) =
      constructibleClass (diagonalObject q) D hD hiD *
        constructibleClass (diagonalObject r) E hE hiE := by
  let c := Classical.choice (invariant_constructible_immersed_presentation (diagonalObject q) D hD hiD)
  let d := Classical.choice (invariant_constructible_immersed_presentation (diagonalObject r) E hE hiE)
  rw [constructibleClass_eq_presentation _ _ _ _ (diagonalProductImmersedPresentation q r c d),
    diagonalProductImmersedPresentation_value]
  rfl

/-- Forgetting the real structure on `DihedralVariety.constructibleClass` recovers
`EquivariantVariety.constructibleClass`. -/
theorem forgetRealToComplexRaw_constructibleClass (X : Object) (D : Set X.rot.scheme)
    (hD : IsConstructible D) (hiD : X.Invariant D) :
    forgetRealToComplexRaw (constructibleClass X D hD hiD) =
      EquivariantVariety.constructibleClass X.rot D hD hiD.toRot := by
  let c := Classical.choice (invariant_constructible_immersed_presentation X D hD hiD)
  rw [constructibleClass_eq_presentation X D hD hiD c,
    ImmersedPresentation.forgetRealToComplexRaw_value,
    EquivariantVariety.constructibleClass_eq_presentation X.rot D hD hiD.toRot c.toEquivariant]

end DihedralVariety

/-! ### Geometric values of dihedral constructible objects -/

namespace DihedralConstructible

/-- The geometric class in `DihedralVariety.Raw` (`K^{♭, δ̂} Var_ℝ`) associated to a dihedral
constructible object `X ⊆ ℂ^n`, defined as the constructible class of `complexSpectrumExtension`
inside `DihedralVariety.diagonalObject X.rot.weights`.

Implements the geometric class of `g_r(U(puC)) ⊆ ℂ^n` (with `σ ∈ μ̂` acting diagonally by
`x_j ↦ σ_N^{a_j} x_j` and `c` by complex conjugation) in Section 3.3 of
*Motivic integration and Milnor fiber*. -/
def geometricValue (X : Object) : DihedralVariety.Raw :=
  DihedralVariety.constructibleClass
    (DihedralVariety.diagonalObject X.rot.weights)
    (complexSpectrumExtension X.rot.domain X.rot.definable)
    (complexSpectrumExtension_constructible _ _)
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ X.rot.invariant X.real)

/-- Any dihedral constructible object with empty domain has geometric value `0`. -/
theorem geometricValue_empty (X : Object) (hX : X.rot.domain = ∅) :
    geometricValue X = 0 := by
  unfold geometricValue
  have he : complexSpectrumExtension X.rot.domain X.rot.definable = ∅ := by
    apply constructible_eq_of_complex_points _ _ (complexSpectrumExtension_constructible _ _)
      IsConstructible.empty
    intro φ
    rw [← complexTupleSpectrumPoint_algHom φ, complexSpectrumExtension_point, hX]
    rfl
  exact (DihedralVariety.constructibleClass_set_congr _ _ _ _ _ _ _ he).trans
    (DihedralVariety.constructibleClass_empty _)

/-- The unit dihedral constructible object has geometric value `1`. -/
theorem geometricValue_unit : geometricValue unit = 1 := by
  have he := complexSpectrumExtension_univ (n := 0) unit.rot.definable
  have hc := DihedralVariety.constructibleClass_set_congr
    (DihedralVariety.diagonalObject (Fin.elim0 : Fin 0 → ℚ))
    (complexSpectrumExtension Set.univ unit.rot.definable) Set.univ
    (complexSpectrumExtension_constructible _ _) IsConstructible.univ
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ unit.rot.invariant unit.real)
    (DihedralVariety.Object.Invariant.univ _) he
  exact hc.trans ((DihedralVariety.constructibleClass_univ _).trans
    (DihedralVariety.cls_unit _ rationalAffineObject_zero_toC_isIso))

/-- Invariant constructible scissor relation for `geometricValue`. -/
theorem geometricValue_scissor (X : Object) (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D) (hcD : ConjInvariant D) :
    geometricValue X =
      geometricValue (cut X D hD hiD hcD) + geometricValue (outside X D hD hiD hcD) := by
  have hh := DihedralVariety.constructibleClass_scissor
    (DihedralVariety.diagonalObject X.rot.weights)
    (complexSpectrumExtension X.rot.domain X.rot.definable)
    (complexSpectrumExtension D hD)
    (complexSpectrumExtension_constructible _ _)
    (complexSpectrumExtension_constructible _ _)
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ X.rot.invariant X.real)
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ hiD hcD)
  have hc : geometricValue (cut X D hD hiD hcD) =
      DihedralVariety.constructibleClass (DihedralVariety.diagonalObject X.rot.weights)
        (complexSpectrumExtension X.rot.domain X.rot.definable ∩ complexSpectrumExtension D hD)
        ((complexSpectrumExtension_constructible _ _).inter
          (complexSpectrumExtension_constructible _ _))
        ((Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
          _ _ _ X.rot.invariant X.real).inter
          (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
            _ _ _ hiD hcD)) :=
    DihedralVariety.constructibleClass_set_congr _ _ _ _ _ _ _
      (complexSpectrumExtension_inter X.rot.domain D X.rot.definable hD)
  have hu : geometricValue (outside X D hD hiD hcD) =
      DihedralVariety.constructibleClass (DihedralVariety.diagonalObject X.rot.weights)
        (complexSpectrumExtension X.rot.domain X.rot.definable \ complexSpectrumExtension D hD)
        ((complexSpectrumExtension_constructible _ _).sdiff
          (complexSpectrumExtension_constructible _ _))
        ((Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
          _ _ _ X.rot.invariant X.real).sdiff
          (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
            _ _ _ hiD hcD)) :=
    DihedralVariety.constructibleClass_set_congr _ _ _ _ _ _ _
      (complexSpectrumExtension_sdiff X.rot.domain D X.rot.definable hD)
  rw [hc, hu]
  exact hh

/-- Multiplicativity of `geometricValue` for products of dihedral constructible objects. -/
theorem geometricValue_product (X Y : Object) :
    geometricValue (product X Y) = geometricValue X * geometricValue Y := by
  have hh := DihedralVariety.constructibleClass_diagonal_product X.rot.weights Y.rot.weights
    (complexSpectrumExtension X.rot.domain X.rot.definable)
    (complexSpectrumExtension Y.rot.domain Y.rot.definable)
    (complexSpectrumExtension_constructible _ _)
    (complexSpectrumExtension_constructible _ _)
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ X.rot.invariant X.real)
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ Y.rot.invariant Y.real)
  have he : geometricValue (product X Y) =
      DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (Fin.append X.rot.weights Y.rot.weights))
        (affineProductLocus X.rot.weights Y.rot.weights
          (complexSpectrumExtension X.rot.domain X.rot.definable)
          (complexSpectrumExtension Y.rot.domain Y.rot.definable))
        (affineProductLocus_constructible _ _
          (complexSpectrumExtension_constructible _ _)
          (complexSpectrumExtension_constructible _ _))
        (DihedralVariety.affineProductLocus_dihedral_invariant _ _
          (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
            _ _ _ X.rot.invariant X.real)
          (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
            _ _ _ Y.rot.invariant Y.real)) :=
    DihedralVariety.constructibleClass_set_congr _ _ _ _ _ _ _
      (complexSpectrumExtension_product X.rot Y.rot)
  exact he.trans hh

/-- Forgetting the real structure on `DihedralConstructible.geometricValue X` recovers
`DiagonalConstructible.geometricValue X.rot`. -/
theorem forgetRealRaw_geometricValue (X : Object) :
    forgetRealRaw (geometricValue X) = DiagonalConstructible.geometricValue X.rot :=
  DihedralVariety.forgetRealToComplexRaw_constructibleClass
    (DihedralVariety.diagonalObject X.rot.weights)
    (complexSpectrumExtension X.rot.domain X.rot.definable)
    (complexSpectrumExtension_constructible _ _)
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ X.rot.invariant X.real)

end DihedralConstructible

end MotivicMilnor.Section3
