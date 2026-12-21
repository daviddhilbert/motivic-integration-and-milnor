import MilnorSection3.Variety.RealStructure
import MilnorSection3.Dihedral
import FubiniTheorems.Corollaries.VarietyMorphisms
import FubiniTheorems.Corollaries.VarietyImmersedObjects
import FubiniTheorems.Decomposition.AffineVarietyEmbeddings

/-!
# Section 3 · Complexified varieties over `ℝ` with good `δ̂`-actions

Formalization of the first part of Definition 3.4 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

The working category uses affine neighbourhoods of `δ̂`-orbits instead of quasi-projectivity.
This file establishes:

* the canonical base dihedral actions `deltaNBaseAction N : deltaN N →* Aut (Spec ℂ)` and
  `deltaHatBaseAction : deltaHat →* Aut (Spec ℂ)` (trivial on `μ_N`/`μ̂`, acting by `specConjAut`
  on the conjugation element `c`);
* the paper-level predicate `IsGoodDeltaHatAction X hHat` on a real form `X : RealForm.Object`
  and a scheme action `hHat : deltaHat →* Aut X.X.scheme`: covering `deltaHatBaseAction`,
  factoring through some finite `δ_n`-action, inducing `X.real.sigma` on `c` (hence the canonical
  `Gal(ℂ / ℝ)`-action), and having every `δ̂`-orbit contained in an affine open subset;
* `DihedralVariety.Object`, storing the rotation object `rot : EquivariantVariety.Object`, the
  compatible real structure `real : RealStructure (underlyingComplex rot)` satisfying the
  Lemma 3.3 inversion relation `σ * ρ(η) * σ = ρ(η⁻¹)`, and affine neighborhoods for full
  `δ̂`-orbits;
* reconstruction of the full `δ̂`-action `Object.action : deltaHat →* Aut X.rot.scheme`, its
  identities on `μ̂` and `c` (`action_inl`, `action_conj`, `action_inr`), base compatibility
  (`action_overBase`), finite-level factorization through some `δ_N` (`action_finite_level`,
  `action_finite_level_overBase`), and the canonical equivalence `objectEquivGoodAction` between
  `DihedralVariety.Object` and pairs `(X : RealForm.Object, ĥ)` satisfying `IsGoodDeltaHatAction`;
* `DihedralVariety.Morphism`, `DihedralVariety.Iso`, the `δ̂`-equivariance criterion
  `equivariant_iff`, the `Category DihedralVariety.Object` instance, and the equivalence
  `Iso.catIsoEquiv` between bundled and categorical isomorphisms;
* forgetting to `RealForm.Object` (`Object.toRealForm`, `Morphism.toRealForm`, `Iso.toRealForm`,
  `forgetRealFormFunctor`), forgetting to `EquivariantVariety.Object` (`Object.toEquivariant`,
  `Morphism.toEquivariant`, `Iso.toEquivariant`), and equipping any real form with the trivial
  `μ̂`-action (`trivialAction`, `trivialMorphism`, `trivialIso`, `trivialActionFunctor`).

## Namespace conventions

* Base dihedral actions (`deltaNBaseAction`, `deltaHatBaseAction`) and the Definition 3.4
  predicate `IsGoodDeltaHatAction` live in `MotivicMilnor.Section3`.
* Auxiliary lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralObject`.
* The dihedral variety category (`Object`, `Morphism`, `Iso`, actions, forgetful maps) lives in
  `MotivicMilnor.Section3.DihedralVariety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace DihedralVariety

namespace DihedralObject

/-! ### Compatibility between `muHatProj` and `finiteRootProjection`, and helper group lemmas -/

/-- Identification between `MotivicMilnor.Section2.muHatProj N` and
`DiamondIntegral.Section5.finiteRootProjection N` (the single conversion lemma between the two
projections). -/
theorem muHatProj_eq_finiteRootProjection (N : ℕ+) :
    muHatProj N = finiteRootProjection N :=
  MonoidHom.ext fun _ => Subtype.ext rfl

/-- Every element of `δ_N` is either `deltaNInl N ζ` or `deltaNInl N ζ * deltaNConj N` for some
`ζ ∈ μ_N`. -/
theorem deltaN_eq_inl_or_inl_mul_conj (N : ℕ+) (g : deltaN N) :
    (∃ ζ : rootsOfUnity (N : ℕ) ℂ, g = deltaNInl N ζ) ∨
      (∃ ζ : rootsOfUnity (N : ℕ) ℂ, g = deltaNInl N ζ * deltaNConj N) := by
  rcases Dihedral.galComplex_eq_one_or_conj g.right with h1 | h1
  · left
    refine ⟨g.left, SemidirectProduct.ext rfl h1⟩
  · right
    refine ⟨g.left, SemidirectProduct.ext ?_ ?_⟩
    · change g.left = g.left * galComplexInvAction (rootsOfUnity (N : ℕ) ℂ) 1 1
      simp
    · change g.right = 1 * Complex.conjAe
      rw [one_mul, h1]

/-- Every projection `deltaHatProj N : δ̂ →* δ_N` is surjective. -/
theorem deltaHatProj_surjective (N : ℕ+) : Function.Surjective (deltaHatProj N) := by
  intro g
  rcases deltaN_eq_inl_or_inl_mul_conj N g with ⟨ζ, rfl⟩ | ⟨ζ, rfl⟩
  · obtain ⟨η, hη⟩ := finiteRootProjection_surjective N ζ
    refine ⟨deltaHatInl η, ?_⟩
    rw [deltaHatProj_inl, muHatProj_eq_finiteRootProjection, hη]
  · obtain ⟨η, hη⟩ := finiteRootProjection_surjective N ζ
    refine ⟨deltaHatInl η * deltaHatConj, ?_⟩
    rw [map_mul, deltaHatProj_inl, deltaHatProj_conj, muHatProj_eq_finiteRootProjection, hη]

/-- Compatibility of `deltaHatProj` with `deltaNTransition` as a `MonoidHom` identity. -/
theorem deltaHatProj_comp_transition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    (deltaNTransition h).comp (deltaHatProj M) = deltaHatProj N :=
  MonoidHom.ext fun x => deltaHat_compatible x h

/-- The Galois action of `Gal(ℂ / ℝ)` on `Spec ℂ`, sending `1 ↦ 1` and `Complex.conjAe ↦ specConjAut`. -/
def galComplexBaseAction : (ℂ ≃ₐ[ℝ] ℂ) →* Aut (Spec (.of ℂ)) where
  toFun g := if g = 1 then 1 else specConjAut
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rcases Dihedral.galComplex_eq_one_or_conj g₁ with rfl | rfl <;>
      rcases Dihedral.galComplex_eq_one_or_conj g₂ with rfl | rfl <;>
      simp [Dihedral.complexConjAe_ne_one]

@[simp]
theorem galComplexBaseAction_one : galComplexBaseAction 1 = 1 := by
  simp [galComplexBaseAction]

@[simp]
theorem galComplexBaseAction_conjAe : galComplexBaseAction Complex.conjAe = specConjAut := by
  simp [galComplexBaseAction, Dihedral.complexConjAe_ne_one]

/-- The Galois action of `Gal(ℂ / ℝ)` on a scheme `S` induced by an involutive automorphism
`σ : Aut S` (`σ * σ = 1`): `1 ↦ 1` and `Complex.conjAe ↦ σ`. -/
def galComplexInvolutionAction {S : Scheme.{0}} (σ : Aut S) (hσ : σ * σ = 1) :
    (ℂ ≃ₐ[ℝ] ℂ) →* Aut S where
  toFun g := if g = 1 then 1 else σ
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rcases Dihedral.galComplex_eq_one_or_conj g₁ with rfl | rfl <;>
      rcases Dihedral.galComplex_eq_one_or_conj g₂ with rfl | rfl <;>
      simp [Dihedral.complexConjAe_ne_one, hσ]

@[simp]
theorem galComplexInvolutionAction_one {S : Scheme.{0}} (σ : Aut S) (hσ : σ * σ = 1) :
    galComplexInvolutionAction σ hσ 1 = 1 := by
  simp [galComplexInvolutionAction]

@[simp]
theorem galComplexInvolutionAction_conjAe {S : Scheme.{0}} (σ : Aut S) (hσ : σ * σ = 1) :
    galComplexInvolutionAction σ hσ Complex.conjAe = σ := by
  simp [galComplexInvolutionAction, Dihedral.complexConjAe_ne_one]

/-- The Galois action of `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩)` on a scheme `S` induced by an involutive
automorphism `σ : Aut S` (`σ * σ = 1`): `1 ↦ 1` and `puiseuxConjOverRealPuiseux ↦ σ`. -/
def galPuiseuxInvolutionAction {S : Scheme.{0}} (σ : Aut S) (hσ : σ * σ = 1) :
    (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) →* Aut S where
  toFun g := if g = 1 then 1 else σ
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj g₁ with rfl | rfl <;>
      rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj g₂ with rfl | rfl <;>
      simp [Dihedral.puiseuxConjOverRealPuiseux_ne_one, hσ]

@[simp]
theorem galPuiseuxInvolutionAction_one {S : Scheme.{0}} (σ : Aut S) (hσ : σ * σ = 1) :
    galPuiseuxInvolutionAction σ hσ 1 = 1 := by
  simp [galPuiseuxInvolutionAction]

@[simp]
theorem galPuiseuxInvolutionAction_conj {S : Scheme.{0}} (σ : Aut S) (hσ : σ * σ = 1) :
    galPuiseuxInvolutionAction σ hσ puiseuxConjOverRealPuiseux = σ := by
  simp [galPuiseuxInvolutionAction, Dihedral.puiseuxConjOverRealPuiseux_ne_one]

end DihedralObject

end DihedralVariety

/-! ### Base dihedral actions on `Spec ℂ` -/

/-- The canonical action of the finite dihedral group `δ_N` on `Spec ℂ`: the subgroup `μ_N` acts
trivially and the conjugation reflection `c` acts as `specConjAut`. -/
def deltaNBaseAction (N : ℕ+) : deltaN N →* Aut (Spec (.of ℂ)) :=
  SemidirectProduct.lift 1 DihedralVariety.DihedralObject.galComplexBaseAction (fun g => by
    apply MonoidHom.ext
    intro ζ
    simp)

@[simp]
theorem deltaNBaseAction_inl (N : ℕ+) (ζ : rootsOfUnity (N : ℕ) ℂ) :
    deltaNBaseAction N (deltaNInl N ζ) = 1 :=
  SemidirectProduct.lift_inl _ _ _ ζ

@[simp]
theorem deltaNBaseAction_inr (N : ℕ+) (g : ℂ ≃ₐ[ℝ] ℂ) :
    deltaNBaseAction N (deltaNInr N g) =
      DihedralVariety.DihedralObject.galComplexBaseAction g :=
  SemidirectProduct.lift_inr _ _ _ g

@[simp]
theorem deltaNBaseAction_conj (N : ℕ+) :
    deltaNBaseAction N (deltaNConj N) = specConjAut := by
  rw [deltaNConj, deltaNBaseAction_inr, DihedralVariety.DihedralObject.galComplexBaseAction_conjAe]

theorem deltaNBaseAction_transition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    (deltaNBaseAction N).comp (deltaNTransition h) = deltaNBaseAction M := by
  apply SemidirectProduct.hom_ext
  · apply MonoidHom.ext
    intro ζ
    change deltaNBaseAction N (deltaNTransition h (deltaNInl M ζ)) =
      deltaNBaseAction M (deltaNInl M ζ)
    rw [deltaNTransition_inl, deltaNBaseAction_inl, deltaNBaseAction_inl]
  · apply MonoidHom.ext
    intro g
    change deltaNBaseAction N (deltaNTransition h (deltaNInr M g)) =
      deltaNBaseAction M (deltaNInr M g)
    rw [deltaNTransition_inr, deltaNBaseAction_inr, deltaNBaseAction_inr]

/-- The canonical action of the profinite dihedral group `δ̂` on `Spec ℂ`: `μ̂` acts trivially and
the conjugation element `c = deltaHatConj` acts as `specConjAut`. -/
def deltaHatBaseAction : deltaHat →* Aut (Spec (.of ℂ)) :=
  (deltaNBaseAction 1).comp (deltaHatProj 1)

theorem deltaHatBaseAction_comp_proj (N : ℕ+) :
    (deltaNBaseAction N).comp (deltaHatProj N) = deltaHatBaseAction := by
  have h1 : ((1 : ℕ+) : ℕ) ∣ (N : ℕ) := one_dvd (N : ℕ)
  rw [← deltaNBaseAction_transition h1, MonoidHom.comp_assoc,
    DihedralVariety.DihedralObject.deltaHatProj_comp_transition h1]
  rfl

@[simp]
theorem deltaHatBaseAction_inl (η : muHat) :
    deltaHatBaseAction (deltaHatInl η) = 1 := by
  change deltaNBaseAction 1 (deltaHatProj 1 (deltaHatInl η)) = 1
  rw [deltaHatProj_inl, deltaNBaseAction_inl]

@[simp]
theorem deltaHatBaseAction_conj :
    deltaHatBaseAction deltaHatConj = specConjAut := by
  change deltaNBaseAction 1 (deltaHatProj 1 deltaHatConj) = specConjAut
  rw [deltaHatProj_conj, deltaNBaseAction_conj]

theorem deltaHatBaseAction_inr (g : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) :
    deltaHatBaseAction (deltaHatInr g) = if g = 1 then 1 else specConjAut := by
  rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj g with rfl | rfl
  · simp [map_one]
  · simp only [Dihedral.puiseuxConjOverRealPuiseux_ne_one, ↓reduceIte]
    exact deltaHatBaseAction_conj

/-! ### Definition 3.4 (good `δ̂`-actions on complexified varieties over `ℝ`) -/

/-- **Definition 3.4** (good `δ̂`-action on a complexified variety over `ℝ`).

Difference from the paper's wording: the working category replaces quasi-projectivity by the
affine-orbit condition
`affine_orbits` (every `δ̂`-orbit lies in an affine open subset of `X`), and explicitly records
base compatibility `overBase` with `deltaHatBaseAction` on `Spec ℂ`. -/
structure IsGoodDeltaHatAction (X : RealForm.Object)
    (hHat : deltaHat →* Aut X.X.scheme) : Prop where
  /-- The `δ̂`-action covers `deltaHatBaseAction` on `Spec ℂ` (so `μ̂` acts over `ℂ` and `c`
  covers `specConj`). -/
  overBase : ∀ g : deltaHat,
    (hHat g).asIso.hom ≫ X.X.toC = X.X.toC ≫ (deltaHatBaseAction g).asIso.hom
  /-- The action factors through some finite dihedral group `δ_N`. -/
  finite_level : ∃ N : ℕ+, ∃ ρ : deltaN N →* Aut X.X.scheme,
    hHat = ρ.comp (deltaHatProj N)
  /-- The induced `Gal(ℂ / ℝ)`-action sends `c` to the canonical antiholomorphic involution
  `X.real.sigma`. -/
  conj_eq : hHat deltaHatConj = X.real.sigma
  /-- Every `δ̂`-orbit of a scheme point lies in a common affine open subset. -/
  affine_orbits : ∀ x : X.X.scheme, ∃ U : X.X.scheme.Opens,
    IsAffineOpen U ∧ ∀ g : deltaHat, schemePointAction hHat g x ∈ U

namespace IsGoodDeltaHatAction

/-- The `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ≅ Gal(ℂ / ℝ)`-action induced by a good `δ̂`-action coincides with the
canonical real structure (`1 ↦ 1`, `c ↦ X.real.sigma`). -/
theorem induced_galois {X : RealForm.Object} {hHat : deltaHat →* Aut X.X.scheme}
    (h : IsGoodDeltaHatAction X hHat)
    (g : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) :
    hHat (deltaHatInr g) = if g = 1 then 1 else X.real.sigma := by
  rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj g with rfl | rfl
  · simp [map_one]
  · simp only [Dihedral.puiseuxConjOverRealPuiseux_ne_one, ↓reduceIte]
    exact h.conj_eq

/-- The restricted `μ̂`-action of a good `δ̂`-action fixes the structure morphism to `Spec ℂ`. -/
theorem overC_inl {X : RealForm.Object} {hHat : deltaHat →* Aut X.X.scheme}
    (h : IsGoodDeltaHatAction X hHat) (η : muHat) :
    (hHat (deltaHatInl η)).asIso.hom ≫ X.X.toC = X.X.toC := by
  have hb := h.overBase (deltaHatInl η)
  rw [deltaHatBaseAction_inl] at hb
  simpa using hb

/-- Compatibility of the `μ̂`-action and the real structure by **Lemma 3.3**:
`σ * ĥ(η) * σ = ĥ(η⁻¹)`. -/
theorem inversion {X : RealForm.Object} {hHat : deltaHat →* Aut X.X.scheme}
    (h : IsGoodDeltaHatAction X hHat) (η : muHat) :
    X.real.sigma * hHat (deltaHatInl η) * X.real.sigma = hHat (deltaHatInl η⁻¹) := by
  rw [← h.conj_eq, ← map_mul, ← map_mul, lemma_3_3_conj_eq_inl_inv]

/-- Any good `δ̂`-action factors through a finite `δ_N`-action covering `deltaNBaseAction N` and
sending `c ∈ δ_N` to `X.real.sigma`. -/
theorem finite_level_overBase {X : RealForm.Object} {hHat : deltaHat →* Aut X.X.scheme}
    (h : IsGoodDeltaHatAction X hHat) :
    ∃ N : ℕ+, ∃ ρ : deltaN N →* Aut X.X.scheme,
      hHat = ρ.comp (deltaHatProj N) ∧
      (∀ g : deltaN N,
        (ρ g).asIso.hom ≫ X.X.toC = X.X.toC ≫ (deltaNBaseAction N g).asIso.hom) ∧
      ρ (deltaNConj N) = X.real.sigma := by
  obtain ⟨N, ρ, hρ⟩ := h.finite_level
  refine ⟨N, ρ, hρ, ?_, ?_⟩
  · intro g
    obtain ⟨gHat, rfl⟩ := DihedralVariety.DihedralObject.deltaHatProj_surjective N g
    have hb := h.overBase gHat
    rw [hρ, ← deltaHatBaseAction_comp_proj N] at hb
    exact hb
  · have hc := h.conj_eq
    rw [hρ] at hc
    change ρ (deltaHatProj N deltaHatConj) = X.real.sigma at hc
    rwa [deltaHatProj_conj] at hc

end IsGoodDeltaHatAction

/-! ### The category `DihedralVariety` (Definition 3.4, working affine-chart formulation) -/

namespace DihedralVariety

/-- A complexified variety over `ℝ` endowed with a good `δ̂`-action.

Formalizes the objects `𝐗 = (X, ĥ)` of Definition 3.4 of *Motivic integration and Milnor fiber*.

The object stores the underlying finite-level `μ̂`-equivariant
complex variety `rot : EquivariantVariety.Object`, an algebraic `RealStructure` on
`underlyingComplex rot` compatible with `rot.action` by Lemma 3.3 (`σ * ρ(η) * σ = ρ(η⁻¹)`), and
the affine-orbit condition for the full `δ̂`-orbit (which replaces quasi-projectivity in the
working category). The full `δ̂`-action is
recovered canonically as `Object.action`, and `objectEquivGoodAction` identifies `Object` with
pairs `(X : RealForm.Object, ĥ)` satisfying `IsGoodDeltaHatAction X ĥ`. -/
structure Object where
  /-- The underlying finite-level `μ̂`-equivariant complex variety. -/
  rot : EquivariantVariety.Object
  /-- The compatible algebraic real structure on the underlying complex variety. -/
  real : RealStructure (underlyingComplex rot)
  /-- Lemma 3.3 compatibility between the real structure and the `μ̂`-action: `c η c = η⁻¹`. -/
  inversion :
    ∀ η : muHat,
      @HMul.hMul (Aut rot.scheme) (Aut rot.scheme) (Aut rot.scheme) _
        (@HMul.hMul (Aut rot.scheme) (Aut rot.scheme) (Aut rot.scheme) _
          real.sigma (rot.action η))
        real.sigma =
      rot.action η⁻¹
  /-- Every `δ̂`-orbit of a scheme point lies in a common affine open subset. -/
  good :
    ∀ x : rot.scheme, ∃ U : rot.scheme.Opens,
      IsAffineOpen U ∧
      (∀ η : muHat, schemePointAction rot.action η x ∈ U) ∧
      (∀ η : muHat,
        schemePointAction rot.action η
          (real.sigma.asIso.hom x) ∈ U)

namespace Object

/-- Every dihedral variety has a Noetherian underlying topological space. -/
theorem noetherian (X : Object) : NoetherianSpace X.rot.scheme :=
  X.rot.noetherian

/-- Every dihedral variety is separated over `Spec ℤ` (`X.rot.scheme.IsSeparated`). -/
theorem schemeSeparated (X : Object) : X.rot.scheme.IsSeparated :=
  X.rot.schemeSeparated

/-- The structure morphism `X.rot.toC : X.rot.scheme ⟶ Spec ℂ` is quasi-compact. -/
theorem quasiCompact_toC (X : Object) : QuasiCompact X.rot.toC := by
  have : CompactSpace X.rot.scheme := X.rot.compact
  exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr X.rot.compact

/-- The real-structure involution `X.real.sigma`, typed directly in `Aut X.rot.scheme`. -/
def sigma (X : Object) : Aut X.rot.scheme :=
  X.real.sigma

@[simp]
theorem sigma_sq (X : Object) : X.sigma * X.sigma = 1 :=
  X.real.sq

@[simp]
theorem sigma_inv (X : Object) : X.sigma⁻¹ = X.sigma :=
  X.real.sigma_inv

theorem sigma_inversion (X : Object) (η : muHat) :
    X.sigma * X.rot.action η * X.sigma = X.rot.action η⁻¹ :=
  X.inversion η

/-- Lemma 3.3 form of the compatibility relation: `σ * ρ(η) * σ * ρ(η) = 1`. -/
theorem inversion_lemma_3_3 (X : Object) (η : muHat) :
    X.sigma * X.rot.action η * X.sigma * X.rot.action η = 1 := by
  rw [X.sigma_inversion η, ← map_mul, inv_mul_cancel, map_one]

/-- Commutation form of the compatibility relation: `σ * ρ(η) = ρ(η⁻¹) * σ`. -/
theorem real_mul_rot (X : Object) (η : muHat) :
    X.sigma * X.rot.action η = X.rot.action η⁻¹ * X.sigma := by
  calc
    X.sigma * X.rot.action η
        = X.sigma * X.rot.action η * (X.sigma * X.sigma) := by
          rw [X.sigma_sq, mul_one]
    _ = (X.sigma * X.rot.action η * X.sigma) * X.sigma := by
          rw [← mul_assoc]
    _ = X.rot.action η⁻¹ * X.sigma := by
          rw [X.sigma_inversion η]

/-- Morphism-level form of the Lemma 3.3 inversion relation. -/
@[reassoc]
theorem inversion_hom (X : Object) (η : muHat) :
    X.real.sigma.asIso.hom ≫ (X.rot.action η).asIso.hom ≫ X.real.sigma.asIso.hom =
      (X.rot.action η⁻¹).asIso.hom := by
  have h : (X.sigma * X.rot.action η * X.sigma).asIso.hom = (X.rot.action η⁻¹).asIso.hom :=
    congrArg (fun a : Aut X.rot.scheme => a.asIso.hom) (X.sigma_inversion η)
  change (X.real.sigma.asIso.hom ≫ (X.rot.action η).asIso.hom) ≫ X.real.sigma.asIso.hom =
    (X.rot.action η⁻¹).asIso.hom at h
  simpa only [Category.assoc] using h

/-! ### Recovering the full `δ̂`-action -/

/-- The full `δ̂`-action `ĥ : δ̂ →* Aut X.rot.scheme` recovered from the `μ̂`-action `X.rot.action`
and the compatible real structure `X.real`. -/
def action (X : Object) : deltaHat →* Aut X.rot.scheme :=
  (SemidirectProduct.lift X.rot.action (DihedralObject.galPuiseuxInvolutionAction X.sigma X.sigma_sq)
    (fun g => by
      apply MonoidHom.ext
      intro η
      rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj g with rfl | rfl
      · simp
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          galPuiseuxOverRealInvAction_conj, DihedralObject.galPuiseuxInvolutionAction_conj,
          MulAut.conj_apply, X.sigma_inv]
        exact (X.sigma_inversion η).symm)).comp deltaHatEquivSemidirect.toMonoidHom

@[simp]
theorem action_inl (X : Object) (η : muHat) :
    X.action (deltaHatInl η) = X.rot.action η := by
  dsimp only [action]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, deltaHatEquivSemidirect_inl,
    SemidirectProduct.lift_inl]

@[simp]
theorem action_conj (X : Object) :
    X.action deltaHatConj = X.real.sigma := by
  dsimp only [action]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, deltaHatEquivSemidirect_conj,
    SemidirectProduct.lift_inr, DihedralObject.galPuiseuxInvolutionAction_conj]
  rfl

theorem action_inr (X : Object)
    (g : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) :
    X.action (deltaHatInr g) = if g = 1 then 1 else X.real.sigma := by
  dsimp only [action]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, deltaHatEquivSemidirect_inr,
    SemidirectProduct.lift_inr]
  rfl

/-- The recovered `δ̂`-action covers `deltaHatBaseAction` on `Spec ℂ`. -/
@[reassoc]
theorem action_overBase (X : Object) (g : deltaHat) :
    (X.action g).asIso.hom ≫ X.rot.toC =
      X.rot.toC ≫ (deltaHatBaseAction g).asIso.hom := by
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · rw [action_inl, deltaHatBaseAction_inl]
    simpa using X.rot.overC η
  · rw [map_mul, action_inl, action_conj, map_mul, deltaHatBaseAction_inl, deltaHatBaseAction_conj,
      one_mul]
    change (X.real.sigma.asIso.hom ≫ (X.rot.action η).asIso.hom) ≫ X.rot.toC =
      X.rot.toC ≫ specConj
    rw [Category.assoc, X.rot.overC η]
    exact X.real.overConj

/-- The recovered `δ̂`-action factors through a finite dihedral group `δ_N`. -/
theorem action_finite_level (X : Object) :
    ∃ N : ℕ+, ∃ ρ : deltaN N →* Aut X.rot.scheme,
      X.action = ρ.comp (deltaHatProj N) := by
  obtain ⟨N, ρRot, hρRot, _⟩ := X.rot.finite_level_overC
  have hInvN : ∀ ζ : rootsOfUnity (N : ℕ) ℂ,
      X.sigma * ρRot ζ * X.sigma = ρRot ζ⁻¹ := by
    intro ζ
    obtain ⟨η, rfl⟩ := finiteRootProjection_surjective N ζ
    have h := X.sigma_inversion η
    rw [hρRot] at h
    simpa only [MonoidHom.comp_apply, map_inv] using h
  have hρCompat : ∀ g : ℂ ≃ₐ[ℝ] ℂ,
      ρRot.comp (galComplexInvAction (rootsOfUnity (N : ℕ) ℂ) g).toMonoidHom =
        (MulAut.conj (DihedralObject.galComplexInvolutionAction X.sigma X.sigma_sq g)).toMonoidHom.comp
          ρRot := fun g => by
    apply MonoidHom.ext
    intro ζ
    rcases Dihedral.galComplex_eq_one_or_conj g with rfl | rfl
    · simp
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, galComplexInvAction_conjAe,
        Dihedral.commGroupInvAut_apply, DihedralObject.galComplexInvolutionAction_conjAe,
        MulAut.conj_apply, X.sigma_inv]
      exact (hInvN ζ).symm
  let ρ : deltaN N →* Aut X.rot.scheme :=
    SemidirectProduct.lift ρRot (DihedralObject.galComplexInvolutionAction X.sigma X.sigma_sq) hρCompat
  refine ⟨N, ρ, ?_⟩
  apply MonoidHom.ext
  intro g
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · rw [action_inl, hρRot]
    change ρRot (finiteRootProjection N η) = ρ (deltaHatProj N (deltaHatInl η))
    rw [deltaHatProj_inl, DihedralObject.muHatProj_eq_finiteRootProjection]
    exact (SemidirectProduct.lift_inl ρRot _ hρCompat (finiteRootProjection N η)).symm
  · rw [map_mul, map_mul, action_inl, action_conj, MonoidHom.comp_apply, MonoidHom.comp_apply,
      deltaHatProj_inl, deltaHatProj_conj, DihedralObject.muHatProj_eq_finiteRootProjection]
    have h1 : X.rot.action η = ρ (deltaNInl N (finiteRootProjection N η)) := by
      rw [hρRot]
      exact (SemidirectProduct.lift_inl ρRot _ hρCompat (finiteRootProjection N η)).symm
    have h2 : X.sigma = ρ (deltaNConj N) := by
      have hr := SemidirectProduct.lift_inr ρRot
        (DihedralObject.galComplexInvolutionAction X.sigma X.sigma_sq) hρCompat Complex.conjAe
      rw [DihedralObject.galComplexInvolutionAction_conjAe] at hr
      exact hr.symm
    change X.rot.action η * X.sigma = _
    rw [h1, h2]

/-- The full `δ̂`-orbit of every scheme point of `X` lies in an affine open subset. -/
theorem good_action (X : Object) (x : X.rot.scheme) :
    ∃ U : X.rot.scheme.Opens, IsAffineOpen U ∧
      ∀ g : deltaHat, schemePointAction X.action g x ∈ U := by
  obtain ⟨U, hU, hU1, hU2⟩ := X.good x
  refine ⟨U, hU, fun g => ?_⟩
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · rw [schemePointAction, action_inl]
    exact hU1 η
  · rw [schemePointAction_mul, schemePointAction, action_inl, schemePointAction, action_conj]
    exact hU2 η

/-- Every `δ̂`-orbit of a scheme point of `X` is finite (since the action factors through a finite
dihedral group `δ_N`). -/
theorem finite_orbit (X : Object) (x : X.rot.scheme) :
    (Set.range fun g : deltaHat => schemePointAction X.action g x).Finite := by
  obtain ⟨N, ρ, hρ⟩ := X.action_finite_level
  refine (Set.finite_range (fun g : deltaN N => schemePointAction ρ g x)).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨deltaHatProj N g, ?_⟩
  rw [hρ]
  rfl

/-! ### Forgetting to `RealForm.Object` and to `EquivariantVariety.Object` -/

/-- Forget the `μ̂`-action on a dihedral variety `X`, retaining the underlying complexified variety
over `ℝ` (`RealForm.Object`). -/
def toRealForm (X : Object) : RealForm.Object where
  X := underlyingComplex X.rot
  real := X.real
  good x := by
    obtain ⟨U, hU, hU1, hU2⟩ := X.good x
    refine ⟨U, hU, ?_, ?_⟩
    · have h1 := hU1 1
      rwa [schemePointAction_one] at h1
    · have h2 := hU2 1
      rwa [schemePointAction_one] at h2

/-- Forget the real structure on a dihedral variety `X`, retaining the underlying `μ̂`-equivariant
complex variety `EquivariantVariety.Object`. -/
abbrev toEquivariant (X : Object) : EquivariantVariety.Object :=
  X.rot

/-- The recovered `δ̂`-action `X.action` is a good `δ̂`-action on `X.toRealForm` in the sense of
Definition 3.4. -/
theorem isGoodDeltaHatAction (X : Object) :
    IsGoodDeltaHatAction X.toRealForm X.action where
  overBase := X.action_overBase
  finite_level := X.action_finite_level
  conj_eq := X.action_conj
  affine_orbits := X.good_action

/-- Finite-level factorization of `X.action` with base compatibility and `ρ(c) = X.real.sigma`. -/
theorem action_finite_level_overBase (X : Object) :
    ∃ N : ℕ+, ∃ ρ : deltaN N →* Aut X.rot.scheme,
      X.action = ρ.comp (deltaHatProj N) ∧
      (∀ g : deltaN N,
        (ρ g).asIso.hom ≫ X.rot.toC = X.rot.toC ≫ (deltaNBaseAction N g).asIso.hom) ∧
      ρ (deltaNConj N) = X.real.sigma :=
  X.isGoodDeltaHatAction.finite_level_overBase

/-! ### Converse constructor from a real form with a good `δ̂`-action -/

/-- Construct a `DihedralVariety.Object` from a complexified variety over `ℝ` (`RealForm.Object`)
and a good `δ̂`-action `hHat` on it (Definition 3.4). -/
def ofGoodAction (X : RealForm.Object) (hHat : deltaHat →* Aut X.X.scheme)
    (hGood : IsGoodDeltaHatAction X hHat) : Object where
  rot :=
    { scheme := X.X.scheme
      toC := X.X.toC
      locally_finite_type := X.X.locally_finite_type
      compact := X.X.compact
      separated := X.X.separated
      reduced := X.X.reduced
      action := hHat.comp deltaHatInl
      overC := hGood.overC_inl
      finite_level := by
        obtain ⟨N, ρ, hρ⟩ := hGood.finite_level
        refine ⟨N, ρ.comp (deltaNInl N), ?_⟩
        apply MonoidHom.ext
        intro η
        change hHat (deltaHatInl η) = ρ (deltaNInl N (finiteRootProjection N η))
        rw [hρ, MonoidHom.comp_apply, deltaHatProj_inl,
          DihedralObject.muHatProj_eq_finiteRootProjection]
      good := fun x => by
        obtain ⟨U, hU, hOrb⟩ := hGood.affine_orbits x
        exact ⟨U, hU, fun η => hOrb (deltaHatInl η)⟩ }
  real := X.real
  inversion := hGood.inversion
  good := fun x => by
    obtain ⟨U, hU, hOrb⟩ := hGood.affine_orbits x
    refine ⟨U, hU, fun η => hOrb (deltaHatInl η), fun η => ?_⟩
    have h := hOrb (deltaHatInl η * deltaHatConj)
    rw [schemePointAction_mul, schemePointAction, schemePointAction, hGood.conj_eq] at h
    exact h

@[simp]
theorem ofGoodAction_toRealForm (X : RealForm.Object) (hHat : deltaHat →* Aut X.X.scheme)
    (hGood : IsGoodDeltaHatAction X hHat) :
    (ofGoodAction X hHat hGood).toRealForm = X :=
  rfl

@[simp]
theorem ofGoodAction_action (X : RealForm.Object) (hHat : deltaHat →* Aut X.X.scheme)
    (hGood : IsGoodDeltaHatAction X hHat) :
    (ofGoodAction X hHat hGood).action = hHat := by
  apply MonoidHom.ext
  intro g
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · rw [action_inl]
    rfl
  · rw [map_mul, map_mul, action_inl, action_conj]
    change hHat (deltaHatInl η) * X.real.sigma = hHat (deltaHatInl η) * hHat deltaHatConj
    rw [hGood.conj_eq]

@[simp]
theorem ofGoodAction_self (X : Object) :
    ofGoodAction X.toRealForm X.action X.isGoodDeltaHatAction = X := by
  have hact : X.action.comp deltaHatInl = X.rot.action :=
    MonoidHom.ext X.action_inl
  cases X with
  | mk rot real inv good =>
    cases rot with
    | mk scheme toC lft comp sep red rotAction overC fl goodRot =>
      dsimp only [ofGoodAction, toRealForm, underlyingComplex] at hact ⊢
      congr 1
      · congr 1
      · exact proof_irrel_heq _ _
      · exact proof_irrel_heq _ _

end Object

/-- Equivalence between `DihedralVariety.Object` and pairs `(X : RealForm.Object, ĥ)` where `ĥ` is
a good `δ̂`-action on `X` in the sense of Definition 3.4. -/
def objectEquivGoodAction :
    Object ≃ Σ X : RealForm.Object,
      {hHat : deltaHat →* Aut X.X.scheme // IsGoodDeltaHatAction X hHat} where
  toFun X := ⟨X.toRealForm, ⟨X.action, X.isGoodDeltaHatAction⟩⟩
  invFun p := Object.ofGoodAction p.1 p.2.val p.2.property
  left_inv X := Object.ofGoodAction_self X
  right_inv p := by
    rcases p with ⟨X, ⟨hHat, hGood⟩⟩
    apply Sigma.ext
    · exact Object.ofGoodAction_toRealForm X hHat hGood
    · exact heq_of_eq (Subtype.ext (Object.ofGoodAction_action X hHat hGood))

/-! ### Morphisms and isomorphisms of dihedral varieties -/

/-- A `δ̂`-equivariant morphism between complexified varieties over `ℝ` with good `δ̂`-actions
(Definition 3.4): a morphism of complex varieties over `Spec ℂ` commuting with both the `μ̂`-action
and the real structure `σ` (equivalently, commuting with the full `δ̂`-action; see
`equivariant_iff`). -/
structure Morphism (X Y : Object) where
  /-- The underlying `μ̂`-equivariant morphism of complex varieties over `Spec ℂ`. -/
  rot : EquivariantVariety.Morphism X.rot Y.rot
  /-- Equivariance with respect to the real structures. -/
  commutes :
    X.real.sigma.asIso.hom ≫ rot.hom =
      rot.hom ≫ Y.real.sigma.asIso.hom

attribute [reassoc (attr := simp)] Morphism.commutes

/-- Criterion for `δ̂`-equivariance of a scheme morphism `f : X.rot.scheme ⟶ Y.rot.scheme`:
commuting with the full `δ̂`-action is equivalent to commuting with the `μ̂`-action and with the
real structure `σ`. -/
theorem equivariant_iff {X Y : Object}
    (f : X.rot.scheme ⟶ Y.rot.scheme) :
    (∀ g : deltaHat,
      (X.action g).asIso.hom ≫ f =
        f ≫ (Y.action g).asIso.hom) ↔
    ((∀ η : muHat,
      (X.rot.action η).asIso.hom ≫ f =
        f ≫ (Y.rot.action η).asIso.hom) ∧
      X.real.sigma.asIso.hom ≫ f =
        f ≫ Y.real.sigma.asIso.hom) := by
  constructor
  · intro h
    refine ⟨fun η => ?_, ?_⟩
    · simpa only [Object.action_inl] using h (deltaHatInl η)
    · simpa only [Object.action_conj] using h deltaHatConj
  · rintro ⟨hrot, hreal⟩ g
    rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
    · simpa only [Object.action_inl] using hrot η
    · rw [map_mul, map_mul, Object.action_inl, Object.action_conj, Object.action_inl,
        Object.action_conj]
      change (X.real.sigma.asIso.hom ≫ (X.rot.action η).asIso.hom) ≫ f =
        f ≫ (Y.real.sigma.asIso.hom ≫ (Y.rot.action η).asIso.hom)
      rw [Category.assoc, hrot η, ← Category.assoc, hreal, Category.assoc]

namespace Morphism

@[ext]
theorem ext {X Y : Object} {f g : Morphism X Y} (h : f.rot.hom = g.rot.hom) : f = g := by
  cases f with | mk hf hc =>
  cases g with | mk hg hd =>
  cases hf
  cases hg
  cases h
  rfl

/-- Every morphism of dihedral varieties is equivariant for the full `δ̂`-action. -/
@[reassoc]
theorem equivariant {X Y : Object} (f : Morphism X Y) (g : deltaHat) :
    (X.action g).asIso.hom ≫ f.rot.hom = f.rot.hom ≫ (Y.action g).asIso.hom :=
  (equivariant_iff f.rot.hom).mpr ⟨f.rot.equivariant, f.commutes⟩ g

/-- Construct a `DihedralVariety.Morphism` from a `δ̂`-equivariant morphism over `Spec ℂ`. -/
def ofDeltaHatEquivariant {X Y : Object} (hom : X.rot.scheme ⟶ Y.rot.scheme)
    (overC : hom ≫ Y.rot.toC = X.rot.toC)
    (hEquiv : ∀ g : deltaHat, (X.action g).asIso.hom ≫ hom = hom ≫ (Y.action g).asIso.hom) :
    Morphism X Y where
  rot :=
    { hom := hom
      overC := overC
      equivariant := ((equivariant_iff hom).mp hEquiv).1 }
  commutes := ((equivariant_iff hom).mp hEquiv).2

/-- The identity morphism of a dihedral variety. -/
def id (X : Object) : Morphism X X where
  rot := EquivariantVariety.Morphism.id X.rot
  commutes := by
    change X.sigma.asIso.hom ≫ 𝟙 X.rot.scheme = 𝟙 X.rot.scheme ≫ X.sigma.asIso.hom
    rw [Category.comp_id, Category.id_comp]

/-- Composition of morphisms of dihedral varieties, in function order
(`(g.comp f).rot.hom = f.rot.hom ≫ g.rot.hom`). -/
def comp {X Y Z : Object} (g : Morphism Y Z) (f : Morphism X Y) : Morphism X Z where
  rot := g.rot.comp f.rot
  commutes := by
    change X.real.sigma.asIso.hom ≫ (f.rot.hom ≫ g.rot.hom) =
      (f.rot.hom ≫ g.rot.hom) ≫ Z.real.sigma.asIso.hom
    rw [← Category.assoc, f.commutes, Category.assoc, g.commutes, ← Category.assoc]

@[simp]
theorem id_hom (X : Object) : (Morphism.id X).rot.hom = 𝟙 X.rot.scheme := rfl

@[simp]
theorem comp_hom {X Y Z : Object} (g : Morphism Y Z) (f : Morphism X Y) :
    (g.comp f).rot.hom = f.rot.hom ≫ g.rot.hom := rfl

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

/-- Forget the `μ̂`-action on a morphism of dihedral varieties, obtaining a `RealForm.Morphism`. -/
def toRealForm {X Y : Object} (f : Morphism X Y) :
    RealForm.Morphism X.toRealForm Y.toRealForm where
  hom := underlyingComplexMorphism f.rot
  commutes := f.commutes

/-- Forget the real structure on a morphism of dihedral varieties, obtaining an
`EquivariantVariety.Morphism`. -/
abbrev toEquivariant {X Y : Object} (f : Morphism X Y) :
    EquivariantVariety.Morphism X.rot Y.rot :=
  f.rot

@[simp]
theorem toRealForm_hom {X Y : Object} (f : Morphism X Y) :
    f.toRealForm.hom.hom = f.rot.hom := rfl

@[simp]
theorem toRealForm_id (X : Object) :
    (Morphism.id X).toRealForm = RealForm.Morphism.id X.toRealForm := by
  ext
  rfl

@[simp]
theorem toRealForm_comp {X Y Z : Object} (g : Morphism Y Z) (f : Morphism X Y) :
    (g.comp f).toRealForm = g.toRealForm.comp f.toRealForm := by
  ext
  rfl

end Morphism

/-- A `δ̂`-equivariant isomorphism between complexified varieties over `ℝ` with good `δ̂`-actions. -/
structure Iso (X Y : Object) where
  /-- The underlying `μ̂`-equivariant isomorphism of complex varieties over `Spec ℂ`. -/
  rot : EquivariantVariety.Iso X.rot Y.rot
  /-- Equivariance of the forward morphism with respect to the real structures. -/
  commutes :
    X.real.sigma.asIso.hom ≫ rot.iso.hom =
      rot.iso.hom ≫ Y.real.sigma.asIso.hom

attribute [reassoc (attr := simp)] Iso.commutes

namespace Iso

@[ext]
theorem ext {X Y : Object} {e₁ e₂ : Iso X Y} (h : e₁.rot.iso.hom = e₂.rot.iso.hom) : e₁ = e₂ := by
  cases e₁ with | mk r₁ c₁ =>
  cases e₂ with | mk r₂ c₂ =>
  cases r₁ with | mk i₁ o₁ eq₁ =>
  cases r₂ with | mk i₂ o₂ eq₂ =>
  have hi : i₁ = i₂ := CategoryTheory.Iso.ext h
  cases hi
  rfl

/-- The forward morphism of a dihedral isomorphism is equivariant for the full `δ̂`-action. -/
@[reassoc]
theorem equivariant {X Y : Object} (e : Iso X Y) (g : deltaHat) :
    (X.action g).asIso.hom ≫ e.rot.iso.hom = e.rot.iso.hom ≫ (Y.action g).asIso.hom :=
  (equivariant_iff e.rot.iso.hom).mpr ⟨e.rot.equivariant, e.commutes⟩ g

/-- The inverse of a dihedral isomorphism commutes with the structure morphisms to `Spec ℂ`. -/
@[reassoc (attr := simp)]
theorem inv_overC {X Y : Object} (e : Iso X Y) :
    e.rot.iso.inv ≫ X.rot.toC = Y.rot.toC :=
  e.rot.symm.overC

/-- The inverse of a dihedral isomorphism commutes with the real structures. -/
@[reassoc (attr := simp)]
theorem inv_commutes {X Y : Object} (e : Iso X Y) :
    Y.real.sigma.asIso.hom ≫ e.rot.iso.inv = e.rot.iso.inv ≫ X.real.sigma.asIso.hom := by
  apply (cancel_mono e.rot.iso.hom).mp
  calc
    (Y.real.sigma.asIso.hom ≫ e.rot.iso.inv) ≫ e.rot.iso.hom
        = Y.real.sigma.asIso.hom := by simp
    _ = e.rot.iso.inv ≫ (e.rot.iso.hom ≫ Y.real.sigma.asIso.hom) := by simp
    _ = e.rot.iso.inv ≫ (X.real.sigma.asIso.hom ≫ e.rot.iso.hom) := by rw [e.commutes]
    _ = (e.rot.iso.inv ≫ X.real.sigma.asIso.hom) ≫ e.rot.iso.hom := (Category.assoc _ _ _).symm

/-- The inverse of a dihedral isomorphism is equivariant for the full `δ̂`-action. -/
@[reassoc]
theorem inv_equivariant {X Y : Object} (e : Iso X Y) (g : deltaHat) :
    (Y.action g).asIso.hom ≫ e.rot.iso.inv = e.rot.iso.inv ≫ (X.action g).asIso.hom :=
  (equivariant_iff e.rot.iso.inv).mpr ⟨e.rot.symm.equivariant, e.inv_commutes⟩ g

/-- The forward morphism underlying a dihedral isomorphism. -/
def toMorphism {X Y : Object} (e : Iso X Y) : Morphism X Y where
  rot := e.rot.toMorphism
  commutes := e.commutes

/-- The inverse morphism underlying a dihedral isomorphism. -/
def invMorphism {X Y : Object} (e : Iso X Y) : Morphism Y X where
  rot := e.rot.symm.toMorphism
  commutes := e.inv_commutes

/-- The identity isomorphism of a dihedral variety. -/
def refl (X : Object) : Iso X X where
  rot := EquivariantVariety.Iso.refl X.rot
  commutes := by
    change X.sigma.asIso.hom ≫ 𝟙 X.rot.scheme = 𝟙 X.rot.scheme ≫ X.sigma.asIso.hom
    rw [Category.comp_id, Category.id_comp]

/-- The inverse of an isomorphism of dihedral varieties. -/
def symm {X Y : Object} (e : Iso X Y) : Iso Y X where
  rot := e.rot.symm
  commutes := e.inv_commutes

/-- Composition (in diagrammatic order) of isomorphisms of dihedral varieties. -/
def trans {X Y Z : Object} (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z where
  rot := e₁.rot.trans e₂.rot
  commutes := by
    change X.real.sigma.asIso.hom ≫ (e₁.rot.iso.hom ≫ e₂.rot.iso.hom) =
      (e₁.rot.iso.hom ≫ e₂.rot.iso.hom) ≫ Z.real.sigma.asIso.hom
    rw [← Category.assoc, e₁.commutes, Category.assoc, e₂.commutes, ← Category.assoc]

/-- Construct a dihedral isomorphism from a `δ̂`-equivariant scheme isomorphism over `Spec ℂ`. -/
def ofDeltaHatEquivariant {X Y : Object} (iso : X.rot.scheme ≅ Y.rot.scheme)
    (overC : iso.hom ≫ Y.rot.toC = X.rot.toC)
    (hEquiv : ∀ g : deltaHat, (X.action g).asIso.hom ≫ iso.hom = iso.hom ≫ (Y.action g).asIso.hom) :
    Iso X Y where
  rot :=
    { iso := iso
      overC := overC
      equivariant := ((equivariant_iff iso.hom).mp hEquiv).1 }
  commutes := ((equivariant_iff iso.hom).mp hEquiv).2

@[simp]
theorem toMorphism_hom {X Y : Object} (e : Iso X Y) : e.toMorphism.rot.hom = e.rot.iso.hom := rfl

@[simp]
theorem invMorphism_hom {X Y : Object} (e : Iso X Y) : e.invMorphism.rot.hom = e.rot.iso.inv := rfl

@[simp]
theorem refl_iso (X : Object) : (Iso.refl X).rot.iso = CategoryTheory.Iso.refl X.rot.scheme := rfl

@[simp]
theorem symm_iso {X Y : Object} (e : Iso X Y) : e.symm.rot.iso = e.rot.iso.symm := rfl

@[simp]
theorem trans_iso {X Y Z : Object} (e₁ : Iso X Y) (e₂ : Iso Y Z) :
    (e₁.trans e₂).rot.iso = e₁.rot.iso ≪≫ e₂.rot.iso := rfl

@[simp]
theorem symm_symm {X Y : Object} (e : Iso X Y) : e.symm.symm = e := by
  ext
  rfl

@[simp]
theorem invMorphism_comp_toMorphism {X Y : Object} (e : Iso X Y) :
    e.invMorphism.comp e.toMorphism = Morphism.id X := by
  ext
  exact e.rot.iso.hom_inv_id

@[simp]
theorem toMorphism_comp_invMorphism {X Y : Object} (e : Iso X Y) :
    e.toMorphism.comp e.invMorphism = Morphism.id Y := by
  ext
  exact e.rot.iso.inv_hom_id

/-- Forget the `μ̂`-action on an isomorphism of dihedral varieties, obtaining a `RealForm.Iso`. -/
def toRealForm {X Y : Object} (e : Iso X Y) :
    RealForm.Iso X.toRealForm Y.toRealForm where
  iso := e.rot.iso
  overC := e.rot.overC
  commutes := e.commutes

/-- Forget the real structure on an isomorphism of dihedral varieties, obtaining an
`EquivariantVariety.Iso`. -/
abbrev toEquivariant {X Y : Object} (e : Iso X Y) :
    EquivariantVariety.Iso X.rot Y.rot :=
  e.rot

@[simp]
theorem toRealForm_iso {X Y : Object} (e : Iso X Y) : e.toRealForm.iso = e.rot.iso := rfl

end Iso

/-! ### Category instance and equivalence with categorical isomorphisms -/

/-- Complexified varieties over `ℝ` with good `δ̂`-actions and `δ̂`-equivariant morphisms form a
category (Definition 3.4). -/
instance instCategoryObject : Category Object where
  Hom X Y := Morphism X Y
  id X := Morphism.id X
  comp f g := Morphism.comp g f
  id_comp f := Morphism.comp_id f
  comp_id f := Morphism.id_comp f
  assoc f g h := (Morphism.comp_assoc h g f).symm

@[simp]
theorem category_id_hom (X : Object) :
    (𝟙 X : Morphism X X).rot.hom = 𝟙 X.rot.scheme := rfl

@[simp]
theorem category_comp_hom {X Y Z : Object} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).rot.hom = f.rot.hom ≫ g.rot.hom := rfl

/-- Convert a bundled `DihedralVariety.Iso X Y` into a categorical isomorphism `X ≅ Y`. -/
def Iso.toCatIso {X Y : Object} (e : Iso X Y) : X ≅ Y where
  hom := e.toMorphism
  inv := e.invMorphism
  hom_inv_id := e.invMorphism_comp_toMorphism
  inv_hom_id := e.toMorphism_comp_invMorphism

/-- Convert a categorical isomorphism `X ≅ Y` in `DihedralVariety.Object` into a bundled
`DihedralVariety.Iso X Y`. -/
def Iso.ofCatIso {X Y : Object} (e : X ≅ Y) : Iso X Y where
  rot :=
    { iso :=
        { hom := e.hom.rot.hom
          inv := e.inv.rot.hom
          hom_inv_id := congrArg (fun f => f.rot.hom) e.hom_inv_id
          inv_hom_id := congrArg (fun f => f.rot.hom) e.inv_hom_id }
      overC := e.hom.rot.overC
      equivariant := e.hom.rot.equivariant }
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

/-- Bundled dihedral isomorphisms `DihedralVariety.Iso X Y` are equivalent to categorical
isomorphisms `X ≅ Y`. -/
def Iso.catIsoEquiv {X Y : Object} : Iso X Y ≃ (X ≅ Y) where
  toFun := Iso.toCatIso
  invFun := Iso.ofCatIso
  left_inv := Iso.ofCatIso_toCatIso
  right_inv := Iso.toCatIso_ofCatIso

/-! ### Forgetful functor to `RealForm.Object` and trivial `μ̂`-action section -/

/-- The forgetful functor from complexified varieties over `ℝ` with good `δ̂`-actions to real forms,
forgetting the `μ̂`-action. -/
def forgetRealFormFunctor : Object ⥤ RealForm.Object where
  obj := Object.toRealForm
  map f := f.toRealForm
  map_id := Morphism.toRealForm_id
  map_comp f g := Morphism.toRealForm_comp g f

/-- Equip any complexified variety over `ℝ` (`RealForm.Object`) with the trivial `μ̂`-action,
yielding a dihedral variety whose `δ̂`-action factors through `Gal(ℂ / ℝ)`. -/
def trivialAction (X : RealForm.Object) : Object where
  rot := X.X.trivialObject
  real := X.real
  inversion η := by
    change X.real.sigma * 1 * X.real.sigma = 1
    rw [mul_one, X.real.sq]
  good x := by
    obtain ⟨U, hU, hxU, hσxU⟩ := X.good x
    refine ⟨U, hU, fun _ => hxU, fun _ => hσxU⟩

@[simp]
theorem trivialAction_toRealForm (X : RealForm.Object) :
    (trivialAction X).toRealForm = X :=
  rfl

@[simp]
theorem trivialAction_action_inl (X : RealForm.Object) (η : muHat) :
    (trivialAction X).action (deltaHatInl η) = 1 :=
  Object.action_inl (trivialAction X) η

@[simp]
theorem trivialAction_action_conj (X : RealForm.Object) :
    (trivialAction X).action deltaHatConj = X.real.sigma :=
  Object.action_conj (trivialAction X)

/-- Equip a morphism of real forms with equivariance for the trivial `μ̂`-actions. -/
def trivialMorphism {X Y : RealForm.Object} (f : RealForm.Morphism X Y) :
    Morphism (trivialAction X) (trivialAction Y) where
  rot := f.hom.trivialMorphism
  commutes := f.commutes

/-- Equip an isomorphism of real forms with equivariance for the trivial `μ̂`-actions. -/
def trivialIso {X Y : RealForm.Object} (e : RealForm.Iso X Y) :
    Iso (trivialAction X) (trivialAction Y) where
  rot :=
    { iso := e.iso
      overC := e.overC
      equivariant := fun _ => by simp [trivialAction, ComplexVariety.trivialObject] }
  commutes := e.commutes

/-- The functor equipping every real form with the trivial `μ̂`-action (section of
`forgetRealFormFunctor`). -/
def trivialActionFunctor : RealForm.Object ⥤ Object where
  obj := trivialAction
  map f := trivialMorphism f
  map_id _ := Morphism.ext rfl
  map_comp _ _ := Morphism.ext rfl

@[simp]
theorem forgetRealFormFunctor_trivialActionFunctor_obj (X : RealForm.Object) :
    forgetRealFormFunctor.obj (trivialActionFunctor.obj X) = X :=
  rfl

end DihedralVariety

end MotivicMilnor.Section3
