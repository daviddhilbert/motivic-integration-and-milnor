import MilnorSection3.Variety.DihedralDiagonal
import FubiniTheorems.Decomposition.LocallyClosedScissorAdditivity
import FubiniTheorems.Decomposition.InvariantAffineStratification
import FubiniTheorems.Decomposition.FiniteAffineVarietyPresentations
import FubiniTheorems.Comparison.GeometricComparisonSurjectivity

/-!
# Section 3 · Invariant immersed, affine, and diagonal presentations of dihedral varieties

Formalization of finite `δ̂`-invariant locally closed, affine, and diagonal-embedded partitions of
dihedral varieties, their scissor class identities in `K^{♭, δ̂} Var_ℝ` and `K^{δ̂} Var_ℝ`, and the
forgetful conversion to `EquivariantVariety.AffineVarietyPresentation` and
`DiagonalVarietyPresentation`.

This completes the geometric stratification input preparing the surjectivity part of Remark 3.12
of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

In place of constructing geometric quotients `X / μ_n`, we apply
`finite_invariant_affine_stratification` to a finite dihedral level `δ_N` of `X.action`, yielding
a finite partition of `X` into `δ̂`-invariant affine locally closed subvarieties, and combine it
with `affine_diagonal_closed_embedding` to embed every piece equivariantly into a diagonal affine
space `diagonalObject q`.

This file provides:

* `subsetClass`, `scissorFunction`, `subsetClass_finite_partition`,
  `cls_finite_locallyClosed_partition`, `cls_finite_immersed_partition`, and
  `clsK_finite_immersed_partition`: additivity of classes in `Raw` (`K^{♭, δ̂} Var_ℝ`) and `K`
  (`K^{δ̂} Var_ℝ`) over arbitrary finite disjoint invariant locally closed and immersed partitions;
* `commonImmersionObject`, `commonImmersionLeft`, `commonImmersionRight`, and
  `commonImmersionObject_isAffine`: equivariant reduced fibre products along immersions;
* `ImmersedPresentation`, with `value`, `value_eq_cls`, `cls_eq_sum`, `clsK_eq_sum`,
  `value_independent`, `locus_eq`, `invariant`, `refine`, `pullback`, and forgetful conversion
  `ImmersedPresentation.toEquivariant` to `EquivariantVariety.ImmersedPresentation`;
* `AffinePresentation`, its existence `finite_affine_presentation` for every dihedral variety,
  its class identities `cls_eq_sum` / `clsK_eq_sum`, its forgetful conversion
  `AffinePresentation.toEquivariant` to `EquivariantVariety.AffineVarietyPresentation`, and its
  upgrade `AffinePresentation.toDiagonalPresentation` (with closed-immersion embeddings);
* `DiagonalPresentation`, its existence `finite_diagonal_presentation` for every dihedral variety,
  its class identities `cls_eq_sum` / `clsK_eq_sum`, and its forgetful conversion
  `DiagonalPresentation.toEquivariant` to `DiagonalVarietyPresentation`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralAffineStrata`.
* Presentations, class identities, and existence theorems live in
  `MotivicMilnor.Section3.DihedralVariety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace DihedralVariety

/-! ### Auxiliary lemmas for reduced pullbacks and invariant affine strata -/

namespace DihedralAffineStrata

attribute [local instance] reducedClosedScheme_isReduced reducedClosedInclusion_isClosedImmersion

/-- The first projection of a reduced pullback along an immersion is an immersion. -/
theorem reducedPullbackFst_immersion {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] :
    IsImmersion (reducedPullbackFst f.rot.hom g.rot.hom) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f.rot.hom g.rot.hom)) :=
    schemeReductionMap_isClosedImmersion _
  unfold reducedPullbackFst
  infer_instance

/-- The second projection of a reduced pullback along an immersion is an immersion. -/
theorem reducedPullbackSnd_immersion {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion f.rot.hom] :
    IsImmersion (reducedPullbackSnd f.rot.hom g.rot.hom) := by
  have : IsClosedImmersion (schemeReductionMap (pullback f.rot.hom g.rot.hom)) :=
    schemeReductionMap_isClosedImmersion _
  unfold reducedPullbackSnd
  infer_instance

/-- Any morphism from an affine dihedral variety into a dihedral variety is an affine morphism,
because the target is separated over `Spec ℂ`. -/
theorem isAffineHom_of_isAffine_source {X Y : Object} [IsAffine Y.rot.scheme]
    (f : Morphism Y X) : IsAffineHom f.rot.hom := by
  have : IsSeparated X.rot.toC := X.rot.separated
  have : IsAffineHom (f.rot.hom ≫ X.rot.toC) := by
    rw [f.rot.overC]
    exact (HasAffineProperty.iff_of_isAffine (P := @IsAffineHom)).mpr inferInstance
  exact IsAffineHom.of_comp f.rot.hom X.rot.toC

/-- The reduced fibre product of two affine dihedral varieties over any dihedral variety `X` is
affine. -/
theorem reducedPullback_isAffine_over_variety {X Y Z : Object}
    [IsAffine Y.rot.scheme] [IsAffine Z.rot.scheme]
    (f : Morphism Y X) (g : Morphism Z X) :
    IsAffine (reducedPullback f.rot.hom g.rot.hom) := by
  have : IsAffineHom g.rot.hom := isAffineHom_of_isAffine_source g
  have : IsAffineHom (pullback.fst f.rot.hom g.rot.hom) :=
    MorphismProperty.pullback_fst f.rot.hom g.rot.hom inferInstance
  have : IsAffine (pullback f.rot.hom g.rot.hom) :=
    isAffine_of_isAffineHom (pullback.fst f.rot.hom g.rot.hom)
  have : IsClosedImmersion (schemeReductionMap (pullback f.rot.hom g.rot.hom)) :=
    schemeReductionMap_isClosedImmersion _
  exact isAffine_of_isAffineHom (schemeReductionMap (pullback f.rot.hom g.rot.hom))

/-- A `δ̂`-invariant closed subset of an affine open of a dihedral variety `X` is the range of a
`δ̂`-equivariant immersion from an affine dihedral variety. -/
theorem invariant_affine_closed_piece (X : Object) (U : X.rot.scheme.Opens) (hU : IsAffineOpen U)
    (S : Set X.rot.scheme) (hSU : S ⊆ U) (hS : IsClosed {x : U | x.val ∈ S})
    (hiS : X.Invariant S) :
    ∃ Y : Object, ∃ i : Morphism Y X,
      IsImmersion i.rot.hom ∧ IsAffine Y.rot.scheme ∧ Set.range i.rot.hom = S := by
  have : IsAffine U.toScheme := hU
  let C : Closeds U.toScheme := ⟨{x : U | x.val ∈ S}, hS⟩
  let j : reducedClosedScheme C ⟶ X.rot.scheme := reducedClosedInclusion C ≫ U.ι
  have hjImm : IsImmersion j := by dsimp only [j]; infer_instance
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
  have hiR : X.Invariant (Set.range j) := by simpa only [hR] using hiS
  let Y := invariantImmersedObject X j hiR
  let i := invariantImmersedInclusion X j hiR
  exact ⟨Y, i, hjImm, hAff, hR⟩

end DihedralAffineStrata

/-! ### Locally closed subset classes and finite partition additivity -/

/-- The Grothendieck ring class in `Raw` (`K^{♭, δ̂} Var_ℝ`) of a `δ̂`-invariant locally closed
subset `S ⊆ X.rot.scheme` (and `0` otherwise). -/
def subsetClass (X : Object) (S : Set X.rot.scheme) : Raw :=
  if h : IsLocallyClosed S ∧ X.Invariant S then
    cls (locallyClosedObject X S h.1 h.2)
  else
    0

theorem subsetClass_of_locallyClosed (X : Object) (S : Set X.rot.scheme)
    (hS : IsLocallyClosed S) (hi : X.Invariant S) :
    subsetClass X S = cls (locallyClosedObject X S hS hi) := by
  unfold subsetClass
  exact dite_eq_left ⟨hS, hi⟩

theorem subsetClass_empty (X : Object) : subsetClass X ∅ = 0 := by
  rw [subsetClass_of_locallyClosed X ∅ isClosed_empty.isLocallyClosed (Object.Invariant.empty X)]
  apply cls_empty
  refine ⟨fun x => ?_⟩
  have hx : (locallyClosedInclusion X ∅ isClosed_empty.isLocallyClosed
      (Object.Invariant.empty X)).rot.hom x ∈ (∅ : Set X.rot.scheme) :=
    (locallyClosedInclusion_range X ∅ isClosed_empty.isLocallyClosed
      (Object.Invariant.empty X)).subset ⟨x, rfl⟩
  exact hx

theorem subsetClass_univ (X : Object) : subsetClass X Set.univ = cls X := by
  rw [subsetClass_of_locallyClosed X Set.univ isClosed_univ.isLocallyClosed
    (Object.Invariant.univ X)]
  have := locallyClosedInclusion_isImmersion X Set.univ isClosed_univ.isLocallyClosed
    (Object.Invariant.univ X)
  have : IsImmersion (Morphism.id X).rot.hom := inferInstanceAs (IsImmersion (𝟙 X.rot.scheme))
  exact cls_immersed_eq
    (locallyClosedInclusion X Set.univ isClosed_univ.isLocallyClosed (Object.Invariant.univ X))
    (Morphism.id X)
    ((locallyClosedInclusion_range X Set.univ isClosed_univ.isLocallyClosed
      (Object.Invariant.univ X)).trans Set.range_id.symm)

/-- Closed-open scissor splitting of `subsetClass X` for any invariant locally closed subset `S`
and any invariant closed subset `Z`. -/
theorem subsetClass_split (X : Object) (S Z : Set X.rot.scheme)
    (hS : IsLocallyClosed S) (hiS : X.Invariant S)
    (hZ : IsClosed Z) (hiZ : X.Invariant Z) :
    subsetClass X S = subsetClass X (S ∩ Z) + subsetClass X (S \ Z) := by
  have hC : IsLocallyClosed (S ∩ Z) := hS.inter hZ.isLocallyClosed
  have hiC : X.Invariant (S ∩ Z) := hiS.inter hiZ
  have hU : IsLocallyClosed (S \ Z) := hS.inter hZ.isOpen_compl.isLocallyClosed
  have hiU : X.Invariant (S \ Z) := hiS.sdiff hiZ
  let i := locallyClosedMorphism X hC hS hiC hiS Set.inter_subset_left
  let j := locallyClosedMorphism X hU hS hiU hiS Set.sdiff_subset
  let b := (locallyClosedInclusion X S hS hiS).rot.hom
  have := locallyClosedMorphism_isImmersion X hC hS hiC hiS Set.inter_subset_left
  have := locallyClosedMorphism_isImmersion X hU hS hiU hiS Set.sdiff_subset
  have hrC : Set.range i.rot.hom = b ⁻¹' Z := by
    rw [locallyClosedMorphism_range]
    ext x
    have hx : b x ∈ S := (locallyClosedInclusion_range X S hS hiS).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hrU : Set.range j.rot.hom = b ⁻¹' Zᶜ := by
    rw [locallyClosedMorphism_range]
    ext x
    have hx : b x ∈ S := (locallyClosedInclusion_range X S hS hiS).subset ⟨x, rfl⟩
    exact and_iff_right hx
  have hc : IsClosedImmersion i.rot.hom :=
    immersion_closed_of_range i (by rw [hrC]; exact hZ.preimage b.continuous)
  have hu : IsOpenImmersion j.rot.hom :=
    immersion_open_of_range j (by rw [hrU]; exact hZ.isOpen_compl.preimage b.continuous)
  rw [subsetClass_of_locallyClosed X S hS hiS,
    subsetClass_of_locallyClosed X (S ∩ Z) hC hiC,
    subsetClass_of_locallyClosed X (S \ Z) hU hiU]
  exact cls_scissor ⟨i, j, hc, hu, by rw [hrC, hrU]; rfl⟩

/-- The `LocallyClosedScissorFunction` associated to `DihedralVariety.subsetClass X`, with
`δ̂`-invariance as admissibility. -/
def scissorFunction (X : Object) : LocallyClosedScissorFunction X.rot.scheme Raw where
  admissible := X.Invariant
  empty_admissible := Object.Invariant.empty X
  inter_admissible := Object.Invariant.inter
  sdiff_admissible := Object.Invariant.sdiff
  closure_admissible := Object.Invariant.closure
  value := subsetClass X
  empty := subsetClass_empty X
  split S Z hS hiS hZ hiZ := subsetClass_split X S Z hS hiS hZ hiZ

/-- Additivity of `subsetClass X` over any finite disjoint partition of an invariant locally closed
subset `S ⊆ X.rot.scheme` into invariant locally closed pieces. -/
theorem subsetClass_finite_partition (X : Object) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (S : Set X.rot.scheme) (D : ι → Set X.rot.scheme)
    (hS : IsLocallyClosed S) (hiS : X.Invariant S)
    (hD : ∀ i ∈ s, IsLocallyClosed (D i)) (hiD : ∀ i ∈ s, X.Invariant (D i))
    (hsub : ∀ i ∈ s, D i ⊆ S)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j))
    (hcov : ∀ x ∈ S, ∃ i ∈ s, x ∈ D i) :
    subsetClass X S = ∑ i ∈ s, subsetClass X (D i) :=
  finite_locallyClosed_scissor_partition (scissorFunction X) s S D
    hS hiS hD hiD hsub hdisj hcov

/-- The class of a dihedral variety `X` equals the sum of the classes of any finite disjoint
partition of `X` into `δ̂`-invariant locally closed subsets. -/
theorem cls_finite_locallyClosed_partition (X : Object) {ι : Type*} [Fintype ι]
    (D : ι → Set X.rot.scheme) (hD : ∀ i, IsLocallyClosed (D i)) (hiD : ∀ i, X.Invariant (D i))
    (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcov : ∀ x : X.rot.scheme, ∃ i, x ∈ D i) :
    cls X = ∑ i, subsetClass X (D i) := by
  rw [← subsetClass_univ X]
  exact subsetClass_finite_partition X Finset.univ Set.univ D
    isClosed_univ.isLocallyClosed (Object.Invariant.univ X)
    (fun i _ => hD i) (fun i _ => hiD i) (fun _ _ => Set.subset_univ _)
    (fun i _ j _ hne => hdisj hne)
    (fun x _ => let ⟨i, hi⟩ := hcov x; ⟨i, Finset.mem_univ i, hi⟩)

/-- The class of any `δ̂`-equivariantly immersed subvariety `f : Y ⟶ X` equals
`subsetClass X (Set.range f.rot.hom)`. -/
theorem cls_eq_subsetClass {X Y : Object} (f : Morphism Y X) [IsImmersion f.rot.hom] :
    cls Y = subsetClass X (Set.range f.rot.hom) := by
  have hS : IsLocallyClosed (Set.range f.rot.hom) := f.rot.hom.isLocallyClosed_range
  have hiS : X.Invariant (Set.range f.rot.hom) := Object.Invariant.range_of_morphism f
  rw [subsetClass_of_locallyClosed X (Set.range f.rot.hom) hS hiS]
  have := locallyClosedInclusion_isImmersion X (Set.range f.rot.hom) hS hiS
  exact cls_immersed_eq f (locallyClosedInclusion X (Set.range f.rot.hom) hS hiS)
    (locallyClosedInclusion_range X (Set.range f.rot.hom) hS hiS).symm

/-- The class of a dihedral variety `X` in `Raw` (`K^{♭, δ̂} Var_ℝ`) equals the sum of the classes
of any finite family of `δ̂`-equivariantly immersed subvarieties partitioning `X`. -/
theorem cls_finite_immersed_partition (X : Object) {ι : Type*} [Fintype ι]
    (Y : ι → Object) (f : ∀ i, Morphism (Y i) X) [∀ i, IsImmersion (f i).rot.hom]
    (hpart : ∀ x : X.rot.scheme, ∃! i, x ∈ Set.range (f i).rot.hom) :
    cls X = ∑ i, cls (Y i) := by
  have hp := cls_finite_locallyClosed_partition X (fun i => Set.range (f i).rot.hom)
    (fun i => (f i).rot.hom.isLocallyClosed_range)
    (fun i => Object.Invariant.range_of_morphism (f i))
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

/-- The class of a dihedral variety `X` in `K` (`K^{δ̂} Var_ℝ`) equals the sum of the classes of
any finite family of `δ̂`-equivariantly immersed subvarieties partitioning `X`. -/
theorem clsK_finite_immersed_partition (X : Object) {ι : Type*} [Fintype ι]
    (Y : ι → Object) (f : ∀ i, Morphism (Y i) X) [∀ i, IsImmersion (f i).rot.hom]
    (hpart : ∀ x : X.rot.scheme, ∃! i, x ∈ Set.range (f i).rot.hom) :
    clsK X = ∑ i, clsK (Y i) := by
  have h := congrArg quotient (cls_finite_immersed_partition X Y f hpart)
  simpa only [quotient_cls, map_sum] using h

/-! ### Common equivariant immersion refinements -/

/-- The reduced fibre product `Y ×_X Z` of a dihedral morphism `f : Y ⟶ X` and an equivariant
immersion `g : Z ⟶ X`, equipped with the restricted `δ̂`-action as an invariant immersed
subvariety of `Y`. -/
def commonImmersionObject {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] : Object :=
  letI := reducedPullback_isReduced f.rot.hom g.rot.hom
  letI := DihedralAffineStrata.reducedPullbackFst_immersion f g
  invariantImmersedObject Y (reducedPullbackFst f.rot.hom g.rot.hom) (by
    rw [reducedPullbackFst_range]
    exact Object.Invariant.preimage_of_morphism f (Object.Invariant.range_of_morphism g))

/-- The first projection `Y ×_X Z ⟶ Y`, a `δ̂`-equivariant immersion whenever `g` is an
immersion. -/
def commonImmersionLeft {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] :
    Morphism (commonImmersionObject f g) Y :=
  letI := reducedPullback_isReduced f.rot.hom g.rot.hom
  letI := DihedralAffineStrata.reducedPullbackFst_immersion f g
  invariantImmersedInclusion Y (reducedPullbackFst f.rot.hom g.rot.hom) (by
    rw [reducedPullbackFst_range]
    exact Object.Invariant.preimage_of_morphism f (Object.Invariant.range_of_morphism g))

/-- The second projection `Y ×_X Z ⟶ Z` of a common immersion refinement, `δ̂`-equivariant. -/
def commonImmersionRight {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] :
    Morphism (commonImmersionObject f g) Z :=
  letI := reducedPullback_isReduced f.rot.hom g.rot.hom
  letI := DihedralAffineStrata.reducedPullbackFst_immersion f g
  Morphism.ofDeltaHatEquivariant (reducedPullbackSnd f.rot.hom g.rot.hom)
    (by
      change reducedPullbackSnd f.rot.hom g.rot.hom ≫ Z.rot.toC =
        reducedPullbackFst f.rot.hom g.rot.hom ≫ Y.rot.toC
      rw [← g.rot.overC, ← f.rot.overC, ← Category.assoc, ← Category.assoc,
        reducedPullback_condition])
    (fun h => by
      apply (cancel_mono g.rot.hom).mp
      have hfst : ((commonImmersionObject f g).action h).asIso.hom ≫
            reducedPullbackFst f.rot.hom g.rot.hom =
          reducedPullbackFst f.rot.hom g.rot.hom ≫ (Y.action h).asIso.hom :=
        (commonImmersionLeft f g).equivariant h
      calc
        (((commonImmersionObject f g).action h).asIso.hom ≫
            reducedPullbackSnd f.rot.hom g.rot.hom) ≫ g.rot.hom
            = ((commonImmersionObject f g).action h).asIso.hom ≫
                (reducedPullbackSnd f.rot.hom g.rot.hom ≫ g.rot.hom) := Category.assoc _ _ _
        _ = ((commonImmersionObject f g).action h).asIso.hom ≫
                (reducedPullbackFst f.rot.hom g.rot.hom ≫ f.rot.hom) := by
              rw [reducedPullback_condition]
        _ = (((commonImmersionObject f g).action h).asIso.hom ≫
                reducedPullbackFst f.rot.hom g.rot.hom) ≫ f.rot.hom := (Category.assoc _ _ _).symm
        _ = (reducedPullbackFst f.rot.hom g.rot.hom ≫ (Y.action h).asIso.hom) ≫ f.rot.hom := by
              rw [hfst]
        _ = reducedPullbackFst f.rot.hom g.rot.hom ≫
                ((Y.action h).asIso.hom ≫ f.rot.hom) := Category.assoc _ _ _
        _ = reducedPullbackFst f.rot.hom g.rot.hom ≫
                (f.rot.hom ≫ (X.action h).asIso.hom) := by rw [f.equivariant h]
        _ = (reducedPullbackFst f.rot.hom g.rot.hom ≫ f.rot.hom) ≫ (X.action h).asIso.hom :=
              (Category.assoc _ _ _).symm
        _ = (reducedPullbackSnd f.rot.hom g.rot.hom ≫ g.rot.hom) ≫ (X.action h).asIso.hom := by
              rw [reducedPullback_condition]
        _ = reducedPullbackSnd f.rot.hom g.rot.hom ≫
                (g.rot.hom ≫ (X.action h).asIso.hom) := Category.assoc _ _ _
        _ = reducedPullbackSnd f.rot.hom g.rot.hom ≫
                ((Z.action h).asIso.hom ≫ g.rot.hom) := by rw [g.equivariant h]
        _ = (reducedPullbackSnd f.rot.hom g.rot.hom ≫ (Z.action h).asIso.hom) ≫ g.rot.hom :=
              (Category.assoc _ _ _).symm)

theorem commonImmersionLeft_isImmersion {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] :
    IsImmersion (commonImmersionLeft f g).rot.hom :=
  DihedralAffineStrata.reducedPullbackFst_immersion f g

theorem commonImmersionRight_isImmersion {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    IsImmersion (commonImmersionRight f g).rot.hom :=
  DihedralAffineStrata.reducedPullbackSnd_immersion f g

theorem commonImmersionLeft_range {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] :
    Set.range (commonImmersionLeft f g).rot.hom = f.rot.hom ⁻¹' Set.range g.rot.hom :=
  reducedPullbackFst_range f.rot.hom g.rot.hom

theorem commonImmersionRight_range {X Y Z : Object}
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] :
    Set.range (commonImmersionRight f g).rot.hom = g.rot.hom ⁻¹' Set.range f.rot.hom :=
  reducedPullbackSnd_range f.rot.hom g.rot.hom

/-- The common refinement of two affine dihedral varieties over `X` is affine. -/
theorem commonImmersionObject_isAffine {X Y Z : Object}
    [IsAffine Y.rot.scheme] [IsAffine Z.rot.scheme]
    (f : Morphism Y X) (g : Morphism Z X) [IsImmersion g.rot.hom] :
    IsAffine (commonImmersionObject f g).rot.scheme :=
  DihedralAffineStrata.reducedPullback_isAffine_over_variety f g

/-! ### Invariant immersed presentations `ImmersedPresentation` -/

/-- A finite disjoint partition of a subset `D ⊆ X.rot.scheme` into `δ̂`-invariant reduced immersed
subvarieties of a dihedral variety `X`. -/
structure ImmersedPresentation (X : Object) (D : Set X.rot.scheme) where
  /-- Index type of the pieces. -/
  index : Type
  /-- Finiteness of the index type. -/
  finite : Fintype index
  /-- The pieces of the partition. -/
  piece : index → Object
  /-- The `δ̂`-equivariant inclusion morphism of each piece into `X`. -/
  inclusion : ∀ i, Morphism (piece i) X
  /-- Each inclusion is an immersion. -/
  immersion : ∀ i, IsImmersion (inclusion i).rot.hom
  /-- Each piece lands inside `D`. -/
  contained : ∀ i, Set.range (inclusion i).rot.hom ⊆ D
  /-- Every point of `D` lies in the range of a unique piece. -/
  partition : ∀ x, x ∈ D ↔ ∃! i, x ∈ Set.range (inclusion i).rot.hom

namespace ImmersedPresentation

/-- The sum of the `Raw` (`K^{♭, δ̂} Var_ℝ`) classes of the pieces of an `ImmersedPresentation`. -/
def value {X : Object} {D : Set X.rot.scheme} (c : ImmersedPresentation X D) : Raw :=
  letI := c.finite
  ∑ i, cls (c.piece i)

/-- The sum of the `K` (`K^{δ̂} Var_ℝ`) classes of the pieces of an `ImmersedPresentation`. -/
def valueK {X : Object} {D : Set X.rot.scheme} (c : ImmersedPresentation X D) : K :=
  letI := c.finite
  ∑ i, clsK (c.piece i)

theorem quotient_value {X : Object} {D : Set X.rot.scheme} (c : ImmersedPresentation X D) :
    quotient c.value = c.valueK := by
  let _ := c.finite
  change quotient (∑ i, cls (c.piece i)) = ∑ i, clsK (c.piece i)
  simp only [map_sum, quotient_cls]

/-- The locus `D` of an `ImmersedPresentation` equals the union of the ranges of its pieces. -/
theorem locus_eq {X : Object} {D : Set X.rot.scheme} (c : ImmersedPresentation X D) :
    D = ⋃ i, Set.range (c.inclusion i).rot.hom := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, _⟩ := (c.partition x).mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact c.contained i hi

/-- The locus `D` of any `ImmersedPresentation` is automatically `δ̂`-invariant. -/
theorem invariant {X : Object} {D : Set X.rot.scheme} (c : ImmersedPresentation X D) :
    X.Invariant D := by
  intro g x
  rw [c.locus_eq]
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => Object.Invariant.range_of_morphism (c.inclusion i) g x

/-- The value of an `ImmersedPresentation` of the whole dihedral variety `X` equals `cls X`. -/
theorem value_eq_cls {X : Object} (c : ImmersedPresentation X Set.univ) :
    c.value = cls X := by
  let _ := c.finite
  have := c.immersion
  exact (cls_finite_immersed_partition X c.piece c.inclusion
    (fun x => (c.partition x).mp (Set.mem_univ x))).symm

/-- Class identity in `Raw` (`K^{♭, δ̂} Var_ℝ`) for an immersed presentation of `X`:
`cls X = ∑ i, cls (c.piece i)`. -/
theorem cls_eq_sum {X : Object} (c : ImmersedPresentation X Set.univ) :
    cls X = letI := c.finite; ∑ i, cls (c.piece i) :=
  c.value_eq_cls.symm

/-- Class identity in `K` (`K^{δ̂} Var_ℝ`) for an immersed presentation of `X`:
`clsK X = ∑ i, clsK (c.piece i)`. -/
theorem clsK_eq_sum {X : Object} (c : ImmersedPresentation X Set.univ) :
    clsK X = letI := c.finite; ∑ i, clsK (c.piece i) := by
  rw [← quotient_cls, ← c.value_eq_cls, c.quotient_value]
  rfl

/-- The value of an `ImmersedPresentation` of a locally closed subset `D ⊆ X` equals
`subsetClass X D`. -/
theorem value_eq_subsetClass {X : Object} {D : Set X.rot.scheme} (hD : IsLocallyClosed D)
    (c : ImmersedPresentation X D) : c.value = subsetClass X D := by
  let _ := c.finite
  have := c.immersion
  have hsum : subsetClass X D = ∑ i : c.index, subsetClass X (Set.range (c.inclusion i).rot.hom) :=
    subsetClass_finite_partition X Finset.univ D (fun i => Set.range (c.inclusion i).rot.hom)
      hD c.invariant
      (fun i _ => (c.inclusion i).rot.hom.isLocallyClosed_range)
      (fun i _ => Object.Invariant.range_of_morphism (c.inclusion i))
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

/-- Any two `ImmersedPresentation`s of the same subset `D ⊆ X.rot.scheme` (not necessarily locally
closed) have the same class in `Raw` (`K^{♭, δ̂} Var_ℝ`). -/
theorem value_independent {X : Object} {D : Set X.rot.scheme}
    (c d : ImmersedPresentation X D) : c.value = d.value := by
  let _ := c.finite
  let _ := d.finite
  have := c.immersion
  have := d.immersion
  let P := fun i j => commonImmersionObject (c.inclusion i) (d.inclusion j)
  have hc (i : c.index) : cls (c.piece i) = ∑ j, cls (P i j) := by
    have : ∀ j, IsImmersion (commonImmersionLeft (c.inclusion i) (d.inclusion j)).rot.hom :=
      fun j => commonImmersionLeft_isImmersion _ _
    apply cls_finite_immersed_partition (c.piece i) (P i)
      (fun j => commonImmersionLeft (c.inclusion i) (d.inclusion j))
    intro x
    have hxD : (c.inclusion i).rot.hom x ∈ D := c.contained i (Set.mem_range_self x)
    obtain ⟨j, hj, huniq⟩ := (d.partition ((c.inclusion i).rot.hom x)).mp hxD
    have he (l : d.index) :
        x ∈ Set.range (commonImmersionLeft (c.inclusion i) (d.inclusion l)).rot.hom ↔
          (c.inclusion i).rot.hom x ∈ Set.range (d.inclusion l).rot.hom := by
      rw [commonImmersionLeft_range]
      rfl
    exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩
  have hd (j : d.index) : cls (d.piece j) = ∑ i, cls (P i j) := by
    have : ∀ i, IsImmersion (commonImmersionRight (c.inclusion i) (d.inclusion j)).rot.hom :=
      fun i => commonImmersionRight_isImmersion _ _
    apply cls_finite_immersed_partition (d.piece j) (fun i => P i j)
      (fun i => commonImmersionRight (c.inclusion i) (d.inclusion j))
    intro y
    have hyD : (d.inclusion j).rot.hom y ∈ D := d.contained j (Set.mem_range_self y)
    obtain ⟨i, hi, huniq⟩ := (c.partition ((d.inclusion j).rot.hom y)).mp hyD
    have he (l : c.index) :
        y ∈ Set.range (commonImmersionRight (c.inclusion l) (d.inclusion j)).rot.hom ↔
          (d.inclusion j).rot.hom y ∈ Set.range (c.inclusion l).rot.hom := by
      rw [commonImmersionRight_range]
      rfl
    exact ⟨i, (he i).mpr hi, fun l hl => huniq l ((he l).mp hl)⟩
  change (∑ i, cls (c.piece i)) = ∑ j, cls (d.piece j)
  simp_rw [hc, hd]
  exact Finset.sum_comm

/-- Refine an `ImmersedPresentation` of `X` by immersed presentations of each piece. -/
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
        change IsImmersion (((d a.1).inclusion a.2).rot.hom ≫ (c.inclusion a.1).rot.hom)
        infer_instance
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simp only [Set.mem_univ, true_iff]
        obtain ⟨i, ⟨y, hy⟩, hi⟩ := (c.partition x).mp (Set.mem_univ _)
        obtain ⟨j, ⟨z, hz⟩, hj⟩ := ((d i).partition y).mp (Set.mem_univ _)
        refine ⟨⟨i, j⟩, ⟨z, ?_⟩, ?_⟩
        · change (c.inclusion i).rot.hom (((d i).inclusion j).rot.hom z) = x
          rw [hz, hy]
        · rintro ⟨l, m⟩ ⟨w, hw⟩
          have hli : l = i := hi l ⟨((d l).inclusion m).rot.hom w, hw⟩
          cases hli
          have hmy : ((d i).inclusion m).rot.hom w = y :=
            (c.inclusion i).rot.hom.isEmbedding.injective (hw.trans hy.symm)
          have hmj : m = j := hj m ⟨w, hmy⟩
          exact congrArg (fun j => (⟨i, j⟩ : Σ i, (d i).index)) hmj }

/-- Pull back an `ImmersedPresentation` of `Y` along any `δ̂`-equivariant morphism `f : X ⟶ Y`. -/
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
            x ∈ Set.range (commonImmersionLeft f (d.inclusion j)).rot.hom ↔
              f.rot.hom x ∈ Set.range (d.inclusion j).rot.hom := by
          rw [commonImmersionLeft_range]
          rfl
        obtain ⟨j, hj, huniq⟩ := (d.partition (f.rot.hom x)).mp (Set.mem_univ _)
        exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩ }

/-- Forget the real structure on a dihedral `ImmersedPresentation`, yielding an
`EquivariantVariety.ImmersedPresentation X.rot D`. -/
def toEquivariant {X : Object} {D : Set X.rot.scheme} (c : ImmersedPresentation X D) :
    EquivariantVariety.ImmersedPresentation X.rot D where
  index := c.index
  finite := c.finite
  piece := fun i => (c.piece i).rot
  inclusion := fun i => (c.inclusion i).rot
  immersion := c.immersion
  contained := c.contained
  partition := c.partition

/-- Forgetting the real structure on `c.value` recovers `c.toEquivariant.value`. -/
theorem forgetRealToComplexRaw_value {X : Object} {D : Set X.rot.scheme}
    (c : ImmersedPresentation X D) :
    forgetRealToComplexRaw c.value = c.toEquivariant.value := by
  let _ := c.finite
  change forgetRealToComplexRaw (∑ i, cls (c.piece i)) =
    ∑ i, EquivariantVariety.objectClass (c.piece i).rot
  simp only [map_sum, forgetRealToComplexRaw_cls]

end ImmersedPresentation

/-! ### Invariant affine presentations `AffinePresentation` -/

/-- A finite disjoint partition of a dihedral variety `X` into `δ̂`-invariant affine locally closed
subvarieties. -/
structure AffinePresentation (X : Object) where
  /-- The underlying invariant immersed presentation of `X`. -/
  presentation : ImmersedPresentation X Set.univ
  /-- Every piece is affine. -/
  affine : ∀ i, IsAffine (presentation.piece i).rot.scheme

namespace AffinePresentation

/-- Class identity in `Raw` (`K^{♭, δ̂} Var_ℝ`) for an affine presentation of `X`:
`cls X = ∑ i, cls (c.presentation.piece i)`. -/
theorem cls_eq_sum {X : Object} (c : AffinePresentation X) :
    cls X = letI := c.presentation.finite; ∑ i, cls (c.presentation.piece i) :=
  c.presentation.cls_eq_sum

/-- Class identity in `K` (`K^{δ̂} Var_ℝ`) for an affine presentation of `X`:
`clsK X = ∑ i, clsK (c.presentation.piece i)`. -/
theorem clsK_eq_sum {X : Object} (c : AffinePresentation X) :
    clsK X = letI := c.presentation.finite; ∑ i, clsK (c.presentation.piece i) :=
  c.presentation.clsK_eq_sum

/-- Forget the real structure on a dihedral `AffinePresentation`, yielding an
`EquivariantVariety.AffineVarietyPresentation X.rot`. -/
def toEquivariant {X : Object} (c : AffinePresentation X) :
    EquivariantVariety.AffineVarietyPresentation X.rot where
  presentation := c.presentation.toEquivariant
  affine := c.affine

end AffinePresentation

/-- Every dihedral variety admits a finite `δ̂`-invariant affine presentation.

Obtained by applying `finite_invariant_affine_stratification` to a finite dihedral level `δ_N` of
`X.action` and forming the reduced closed subschemes of the resulting affine open cover. -/
theorem finite_affine_presentation (X : Object) : Nonempty (AffinePresentation X) := by
  obtain ⟨N, ρ, hρ⟩ := X.action_finite_level
  have : CompactSpace X.rot.scheme := X.rot.compact
  have := X.schemeSeparated
  have hgood : ∀ x : X.rot.scheme, ∃ U : X.rot.scheme.Opens, IsAffineOpen U ∧
      ∀ g : deltaN N, schemePointAction ρ g x ∈ U := by
    intro x
    obtain ⟨U, hU, hOrbit⟩ := X.good_action x
    refine ⟨U, hU, fun g => ?_⟩
    obtain ⟨gHat, rfl⟩ := DihedralObject.deltaHatProj_surjective N g
    have hh := hOrbit gHat
    change schemePointAction X.action gHat x ∈ U at hh
    rw [hρ] at hh
    exact hh
  obtain ⟨n, U, S, hU, hSU, hS, hpart, hSi⟩ := finite_invariant_affine_stratification ρ hgood
  have hiS (i : Fin n) : X.Invariant (S i) := by
    intro g x
    rw [hρ]
    exact hSi i (deltaHatProj N g) x
  choose Y f hf hAff hR using
    fun i => DihedralAffineStrata.invariant_affine_closed_piece X (U i) (hU i) (S i) (hSU i)
      (hS i) (hiS i)
  refine ⟨?_⟩
  exact
    { presentation :=
        { index := Fin n
          finite := inferInstance
          piece := Y
          inclusion := f
          immersion := hf
          contained := fun _ => Set.subset_univ _
          partition := fun x => by
            simpa only [hR, Set.mem_univ, true_iff] using hpart x }
      affine := hAff }

/-! ### Diagonal presentations `DiagonalPresentation` -/

/-- A finite disjoint partition of a dihedral variety `X` into `δ̂`-invariant locally closed pieces,
each equipped with a `δ̂`-equivariant immersion into a diagonal dihedral affine space
`diagonalObject (weights i)`.

This replaces the quotient-by-`μ_n` reduction in Remark 3.12 of
*Motivic integration and Milnor fiber*. -/
structure DiagonalPresentation (X : Object) where
  /-- The underlying invariant immersed presentation of `X`. -/
  presentation : ImmersedPresentation X Set.univ
  /-- The ambient affine dimension of each piece. -/
  arity : presentation.index → ℕ
  /-- The rational diagonal weights of each ambient diagonal affine space. -/
  weights : ∀ i, Fin (arity i) → ℚ
  /-- The `δ̂`-equivariant embedding of each piece into `diagonalObject (weights i)`. -/
  embedding : ∀ i, Morphism (presentation.piece i) (diagonalObject (weights i))
  /-- Each embedding is an immersion. -/
  immersion : ∀ i, IsImmersion (embedding i).rot.hom

namespace DiagonalPresentation

/-- Class identity in `Raw` (`K^{♭, δ̂} Var_ℝ`) for a diagonal presentation of `X`:
`cls X = ∑ i, cls (c.presentation.piece i)`. -/
theorem cls_eq_sum {X : Object} (c : DiagonalPresentation X) :
    cls X = letI := c.presentation.finite; ∑ i, cls (c.presentation.piece i) :=
  c.presentation.cls_eq_sum

/-- Class identity in `K` (`K^{δ̂} Var_ℝ`) for a diagonal presentation of `X`:
`clsK X = ∑ i, clsK (c.presentation.piece i)`. -/
theorem clsK_eq_sum {X : Object} (c : DiagonalPresentation X) :
    clsK X = letI := c.presentation.finite; ∑ i, clsK (c.presentation.piece i) :=
  c.presentation.clsK_eq_sum

/-- Forget the real structure on a dihedral `DiagonalPresentation`, yielding a
`DiagonalVarietyPresentation X.rot`. -/
def toEquivariant {X : Object} (c : DiagonalPresentation X) :
    DiagonalVarietyPresentation X.rot where
  presentation := c.presentation.toEquivariant
  arity := c.arity
  weights := c.weights
  embedding := fun i => (c.embedding i).rot
  immersion := c.immersion

end DiagonalPresentation

/-- Upgrade any `AffinePresentation X` to a `DiagonalPresentation X` by embedding each affine piece
equivariantly as a closed subvariety of a diagonal dihedral affine space via
`affine_diagonal_closed_embedding`. -/
def AffinePresentation.toDiagonalPresentation {X : Object} (c : AffinePresentation X) :
    DiagonalPresentation X :=
  let n : c.presentation.index → ℕ := fun i =>
    letI := c.affine i
    Classical.choose (affine_diagonal_closed_embedding (c.presentation.piece i))
  let q : ∀ i, Fin (n i) → ℚ := fun i =>
    letI := c.affine i
    Classical.choose (Classical.choose_spec (affine_diagonal_closed_embedding (c.presentation.piece i)))
  let f : ∀ i, Morphism (c.presentation.piece i) (diagonalObject (q i)) := fun i =>
    letI := c.affine i
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec (affine_diagonal_closed_embedding (c.presentation.piece i))))
  have hf : ∀ i, IsClosedImmersion (f i).rot.hom := fun i =>
    letI := c.affine i
    Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (affine_diagonal_closed_embedding (c.presentation.piece i))))
  { presentation := c.presentation
    arity := n
    weights := q
    embedding := f
    immersion := fun i => letI := hf i; inferInstance }

/-- Every embedding produced by `AffinePresentation.toDiagonalPresentation` is in fact a closed
immersion. -/
theorem AffinePresentation.toDiagonalPresentation_isClosedImmersion {X : Object}
    (c : AffinePresentation X) (i : c.presentation.index) :
    IsClosedImmersion (c.toDiagonalPresentation.embedding i).rot.hom := by
  have := c.affine i
  exact Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (affine_diagonal_closed_embedding (c.presentation.piece i))))

/-- Every dihedral variety admits a finite `δ̂`-invariant `DiagonalPresentation` (whose piece
embeddings are closed immersions into diagonal dihedral affine spaces).

This is the geometric decomposition preparing the surjectivity of `Θ` in Remark 3.12 of
*Motivic integration and Milnor fiber*. -/
theorem finite_diagonal_presentation (X : Object) : Nonempty (DiagonalPresentation X) := by
  obtain ⟨c⟩ := finite_affine_presentation X
  exact ⟨c.toDiagonalPresentation⟩

end DihedralVariety

end MotivicMilnor.Section3
