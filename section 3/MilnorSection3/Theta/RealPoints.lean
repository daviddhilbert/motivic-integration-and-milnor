import MilnorSection3.Theta.Theta
import MilnorSection3.Variety.RealPointComparison

/-!
# Section 3 · Real points of Kummer images and `Ξ ∘ Θ`

Formalization of the real-point evaluation of `Ξ ∘ Θ` in the second half of Remark 3.12 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

In Remark 3.12 of the paper, over the real Puiseux field `puR = ℝ⟨⟨t⟩⟩`, the same Kummer
coordinates `g_r` (with `r = rv(t^{1/N})` for the positive root `t^{1/N} ∈ puR`) carry `U(puR)`,
for an `RES` object `U ⊆ ∏_j L_{a_j/N}`, onto the real points `g_r(U(puC)) ∩ ℝ^n`, so that
`Ξ(Θ([U])) = [g_r(U(puR))]` in `K RVar`.

Concretely, this module establishes:

* `Variety.constructibleClass X D hD`: the class in `Variety.K k` of any constructible subset
  `D ⊆ X.scheme` of a variety `X` over a field `k`, via finite immersed presentations, together
  with vanishing in `RealVariety.K k` when `D` has no `k`-points and equality when two
  constructible loci share the same `k`-points;
* `RealConstructible.AlgFormula.spectrumLocus`: the constructible locus in `𝔸^n_k` associated to
  an algebraic Boolean formula `φ : AlgFormula k n`, with its explicit basic-cell immersed
  presentation;
* `RealConstructible.value` and `realConstructibleClass S hS : KRVar`: the class in `K RVar` of a
  real algebraically constructible subset `S ⊆ ℝ^n` through the constructible locus of a defining
  formula in `𝔸^n_ℝ`, proved independent of the defining formula (and of any constructible locus in
  `𝔸^n_ℝ` having the same `ℝ`-points) and compatible with `pointsBCRQuot`;
* `Theta.RealPoints.complexifyAffineIso n`: the canonical real-form isomorphism
  `complexify (𝔸^n_ℝ) ≅ RealForm.affine n`;
* `realDomain X`, `realObject X`, `Phi_geometricValue_eq_formula`, and `Xi_geometricValue`: for
  every dihedral constructible object `X ⊆ ℂ^n`, its real locus `X ∩ ℝ^n` is real algebraically
  constructible and `Ξ(qDelta (DihedralConstructible.geometricValue X)) = [X ∩ ℝ^n]` in `K RVar`;
* `kummerCoordRealImage N a U` (`g_{r_N}(U(puR)) ⊆ ℝ^n`) and `Xi_Theta_frame`: for every `RES`
  object `U` over `ℝ((t))` contained in `∏_j L_{a_j/N}`, `Ξ(Θ([U])) = [g_{r_N}(U(puR))]` in
  `K RVar`.

Conventions: `KRVar` is presented as the quotient of `K Var_ℝ` by the ideal of varieties without
real points, and the working category of dihedral varieties uses affine orbit neighbourhoods instead
of quasi-projectivity.

## Namespace conventions

* Auxiliary technical constructions and transport lemmas live in
  `MotivicMilnor.Section3.Theta.RealPoints`.
* Variety-level constructible classes live in `MotivicMilnor.Section3.Variety` and
  `MotivicMilnor.Section3.RealVariety`.
* Formula loci and `KRVar`-valued constructible classes live in
  `MotivicMilnor.Section3.RealConstructible` and `MotivicMilnor.Section3`.
* Main real-locus and Remark 3.12 evaluation theorems (`realDomain`, `realObject`,
  `Xi_geometricValue`, `kummerCoordRealImage`, `Xi_Theta_frame`) live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open TensorProduct
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace MotivicMilnor.Section3

/-! ### Part 1: Constructible subset classes in `Variety.K k` and `RealVariety.K k` -/

namespace Variety

section ConstructibleClasses

variable {k : Type} [Field k]

/-- Every constructible subset `D ⊆ X.scheme` of a variety `X` over `k` admits a finite disjoint
immersed presentation. -/
theorem constructible_immersed_presentation (X : Object k) (D : Set X.scheme)
    (hD : IsConstructible D) : Nonempty (ImmersedPresentation X D) := by
  let trivAction : PUnit →* (X.scheme ≃ₜ X.scheme) :=
    { toFun := fun _ => Homeomorph.refl X.scheme
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨n, S, hS, hSD, _, hpart, _⟩ := finite_invariant_constructible_substrata
    trivAction D hD (fun _ _ => Iff.rfl)
    (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨?_⟩
  exact
    { index := Fin n
      finite := inferInstance
      piece := fun i => locallyClosedObject X (S i) (hS i)
      inclusion := fun i => locallyClosedInclusion X (S i) (hS i)
      immersion := fun i => locallyClosedInclusion_isImmersion X (S i) (hS i)
      contained := fun i => (locallyClosedInclusion_range X (S i) (hS i)).subset.trans (hSD i)
      partition := fun x => by
        simp only [locallyClosedInclusion_range]
        exact hpart x }

/-- The class in `Variety.K k` of a constructible subset `D ⊆ X.scheme` of a variety `X` over `k`,
defined via any finite disjoint immersed presentation of `D`. -/
def constructibleClass (X : Object k) (D : Set X.scheme) (hD : IsConstructible D) : K k :=
  (Classical.choice (constructible_immersed_presentation X D hD)).value

/-- `Variety.constructibleClass X D hD` equals the value of every `ImmersedPresentation X D`. -/
theorem constructibleClass_eq_presentation (X : Object k) (D : Set X.scheme)
    (hD : IsConstructible D) (c : ImmersedPresentation X D) :
    constructibleClass X D hD = c.value :=
  ImmersedPresentation.value_independent _ c

/-- `Variety.constructibleClass` depends only on the underlying subset `D`. -/
theorem constructibleClass_set_congr (X : Object k) (D E : Set X.scheme)
    (hD : IsConstructible D) (hE : IsConstructible E) (h : D = E) :
    constructibleClass X D hD = constructibleClass X E hE := by
  subst h
  rfl

/-- The empty subset has constructible class `0`. -/
theorem constructibleClass_empty (X : Object k) :
    constructibleClass X ∅ IsConstructible.empty = 0 := by
  let c : ImmersedPresentation X ∅ :=
    { index := Fin 0
      finite := inferInstance
      piece := Fin.elim0
      inclusion := fun i => Fin.elim0 i
      immersion := fun i => Fin.elim0 i
      contained := fun i => Fin.elim0 i
      partition := fun x =>
        ⟨fun h => False.elim h, fun ⟨i, _, _⟩ => Fin.elim0 i⟩ }
  rw [constructibleClass_eq_presentation X ∅ IsConstructible.empty c]
  simp [ImmersedPresentation.value, c]

/-- The whole variety `X` has constructible class `Variety.cls X`. -/
theorem constructibleClass_univ (X : Object k) :
    constructibleClass X Set.univ IsConstructible.univ = cls X := by
  let c : ImmersedPresentation X Set.univ :=
    { index := PUnit
      finite := inferInstance
      piece := fun _ => X
      inclusion := fun _ => Morphism.id X
      immersion := fun _ => inferInstanceAs (IsImmersion (𝟙 X.scheme))
      contained := fun _ => Set.subset_univ _
      partition := fun x =>
        ⟨fun _ => ⟨PUnit.unit, ⟨x, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩, fun _ => trivial⟩ }
  rw [constructibleClass_eq_presentation X Set.univ IsConstructible.univ c]
  simp [ImmersedPresentation.value, c]

/-- The constructible class of the range of an immersion `f : Y ⟶ X` equals `Variety.cls Y`. -/
theorem constructibleClass_of_immersion {X Y : Object k} (f : Morphism Y X) [IsImmersion f.hom] :
    constructibleClass X (Set.range f.hom)
      (by let _ := X.noetherian; exact locallyClosed_constructible_of_noetherian f.hom.isLocallyClosed_range) =
      cls Y := by
  let c : ImmersedPresentation X (Set.range f.hom) :=
    { index := PUnit
      finite := inferInstance
      piece := fun _ => Y
      inclusion := fun _ => f
      immersion := fun _ => inferInstance
      contained := fun _ => Set.Subset.refl _
      partition := fun _ =>
        ⟨fun hx => ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩, fun ⟨_, hx, _⟩ => hx⟩ }
  rw [constructibleClass_eq_presentation X (Set.range f.hom) _ c]
  simp [ImmersedPresentation.value, c]

/-- Additivity of `Variety.constructibleClass` on disjoint unions of constructible subsets. -/
theorem constructibleClass_union_disjoint (X : Object k) (D E : Set X.scheme)
    (hD : IsConstructible D) (hE : IsConstructible E) (hdisj : Disjoint D E) :
    constructibleClass X (D ∪ E) (hD.union hE) =
      constructibleClass X D hD + constructibleClass X E hE := by
  let c := Classical.choice (constructible_immersed_presentation X D hD)
  let d := Classical.choice (constructible_immersed_presentation X E hE)
  let _ := c.finite
  let _ := d.finite
  let u : ImmersedPresentation X (D ∪ E) :=
    { index := c.index ⊕ d.index
      finite := inferInstance
      piece := Sum.elim c.piece d.piece
      inclusion := fun i => Sum.recOn i c.inclusion d.inclusion
      immersion := fun i => Sum.recOn i c.immersion d.immersion
      contained := fun i => Sum.recOn i
        (fun j => (c.contained j).trans Set.subset_union_left)
        (fun j => (d.contained j).trans Set.subset_union_right)
      partition := fun x => by
        constructor
        · rintro (hxD | hxE)
          · obtain ⟨i, hi, hui⟩ := (c.partition x).mp hxD
            refine ⟨Sum.inl i, hi, ?_⟩
            rintro (i' | j') h'
            · exact congrArg Sum.inl (hui i' h')
            · exact False.elim (Set.disjoint_left.mp hdisj hxD (d.contained j' h'))
          · obtain ⟨j, hj, huj⟩ := (d.partition x).mp hxE
            refine ⟨Sum.inr j, hj, ?_⟩
            rintro (i' | j') h'
            · exact False.elim (Set.disjoint_left.mp hdisj (c.contained i' h') hxE)
            · exact congrArg Sum.inr (huj j' h')
        · rintro ⟨i | j, h, _⟩
          · exact Or.inl (c.contained i h)
          · exact Or.inr (d.contained j h) }
  rw [constructibleClass_eq_presentation X (D ∪ E) (hD.union hE) u,
    constructibleClass_eq_presentation X D hD c,
    constructibleClass_eq_presentation X E hE d]
  change (∑ i : c.index ⊕ d.index, cls (Sum.elim c.piece d.piece i)) =
    (∑ i : c.index, cls (c.piece i)) + (∑ j : d.index, cls (d.piece j))
  rw [Fintype.sum_sum_type]
  rfl

/-- Constructible scissor relation `[D] = [D ∩ E] + [D \ E]` in `Variety.K k`. -/
theorem constructibleClass_scissor (X : Object k) (D E : Set X.scheme)
    (hD : IsConstructible D) (hE : IsConstructible E) :
    constructibleClass X D hD =
      constructibleClass X (D ∩ E) (hD.inter hE) +
        constructibleClass X (D \ E) (hD.sdiff hE) := by
  have hde : D = (D ∩ E) ∪ (D \ E) := (Set.inter_union_sdiff D E).symm
  rw [constructibleClass_set_congr X D ((D ∩ E) ∪ (D \ E)) hD ((hD.inter hE).union (hD.sdiff hE)) hde]
  exact constructibleClass_union_disjoint X (D ∩ E) (D \ E) (hD.inter hE) (hD.sdiff hE)
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)

end ConstructibleClasses

end Variety

namespace RealVariety

variable {k : Type} [Field k]

/-- A constructible subset `D ⊆ X.scheme` containing no `k`-rational points of `X` has class `0`
in `RealVariety.K k`. -/
theorem realPoints_constructibleClass_eq_zero_of_no_points (X : Variety.Object k)
    (D : Set X.scheme) (hD : IsConstructible D)
    (hno : ∀ p : Variety.Point X, p.val (default : PrimeSpectrum k) ∉ D) :
    realPoints k (Variety.constructibleClass X D hD) = 0 := by
  let c := Classical.choice (Variety.constructible_immersed_presentation X D hD)
  let _ := c.finite
  rw [Variety.constructibleClass_eq_presentation X D hD c]
  change realPoints k (∑ i : c.index, Variety.cls (c.piece i)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  apply cls_eq_zero_of_isEmpty_point (c.piece i)
  refine ⟨fun q => ?_⟩
  have hmem : (Variety.pointMap (c.inclusion i) q).val (default : PrimeSpectrum k) ∈ D := by
    apply c.contained i
    exact ⟨q.val (default : PrimeSpectrum k), rfl⟩
  exact hno (Variety.pointMap (c.inclusion i) q) hmem

/-- Two constructible subsets `D, E ⊆ X.scheme` containing the same `k`-rational points of `X` have
the same image in `RealVariety.K k`, since their symmetric difference has no `k`-points. -/
theorem realPoints_constructibleClass_eq_of_same_points (X : Variety.Object k)
    (D E : Set X.scheme) (hD : IsConstructible D) (hE : IsConstructible E)
    (hsame : ∀ p : Variety.Point X,
      p.val (default : PrimeSpectrum k) ∈ D ↔ p.val (default : PrimeSpectrum k) ∈ E) :
    realPoints k (Variety.constructibleClass X D hD) =
      realPoints k (Variety.constructibleClass X E hE) := by
  have h1 := congrArg (realPoints k) (Variety.constructibleClass_scissor X D E hD hE)
  have h2 := congrArg (realPoints k) (Variety.constructibleClass_scissor X E D hE hD)
  rw [map_add] at h1 h2
  have hDE : realPoints k (Variety.constructibleClass X (D \ E) (hD.sdiff hE)) = 0 :=
    realPoints_constructibleClass_eq_zero_of_no_points X (D \ E) (hD.sdiff hE)
      (fun p hp => hp.2 ((hsame p).mp hp.1))
  have hED : realPoints k (Variety.constructibleClass X (E \ D) (hE.sdiff hD)) = 0 :=
    realPoints_constructibleClass_eq_zero_of_no_points X (E \ D) (hE.sdiff hD)
      (fun p hp => hp.2 ((hsame p).mpr hp.1))
  rw [hDE, add_zero] at h1
  rw [hED, add_zero] at h2
  rw [h1, h2]
  exact congrArg (realPoints k)
    (Variety.constructibleClass_set_congr X (D ∩ E) (E ∩ D) (hD.inter hE) (hE.inter hD)
      (Set.inter_comm D E))

end RealVariety

/-! ### Part 2: Constructible loci in `𝔸^n_k` and classes of real algebraically constructible sets -/

namespace RealConstructible

namespace AlgFormula

section SpectrumLocus

variable {k : Type} [Field k] {n : ℕ}

/-- The prime-spectrum constructible locus in `𝔸^n_k = Spec k[X₁, …, Xₙ]` defined by a Boolean
polynomial formula `φ : AlgFormula k n`. -/
def spectrumLocus : AlgFormula k n → Set (Variety.RealPointComparison.affineSpace k n).scheme
  | .zero p => PrimeSpectrum.zeroLocus ({p} : Set (MvPolynomial (Fin n) k))
  | .and φ ψ => φ.spectrumLocus ∩ ψ.spectrumLocus
  | .neg φ => φ.spectrumLocusᶜ

@[simp]
theorem spectrumLocus_zero (p : MvPolynomial (Fin n) k) :
    (zero p).spectrumLocus = PrimeSpectrum.zeroLocus ({p} : Set (MvPolynomial (Fin n) k)) := rfl

@[simp]
theorem spectrumLocus_and (φ ψ : AlgFormula k n) :
    (and φ ψ).spectrumLocus = φ.spectrumLocus ∩ ψ.spectrumLocus := rfl

@[simp]
theorem spectrumLocus_neg (φ : AlgFormula k n) :
    (neg φ).spectrumLocus = φ.spectrumLocusᶜ := rfl

/-- The spectrum locus of any `AlgFormula k n` is a constructible subset of `𝔸^n_k`. -/
theorem spectrumLocus_isConstructible (φ : AlgFormula k n) :
    IsConstructible φ.spectrumLocus := by
  let _ : NoetherianSpace (Variety.RealPointComparison.affineSpace k n).scheme :=
    (Variety.RealPointComparison.affineSpace k n).noetherian
  induction φ with
  | zero p =>
    exact locallyClosed_constructible_of_noetherian
      (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed
  | and _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | neg _ ih => exact ih.compl

/-- On any `k`-rational point `p : Variety.Point (𝔸^n_k)`, membership in `φ.spectrumLocus` agrees
with `φ.holds` on the coordinate tuple of `p`. -/
theorem mem_spectrumLocus_point_iff (φ : AlgFormula k n)
    (p : Variety.Point (Variety.RealPointComparison.affineSpace k n)) :
    p.val (default : PrimeSpectrum k) ∈ φ.spectrumLocus ↔
      φ.holds
        (Variety.RealPointComparison.affinePointLocusEquiv
          (Variety.RealPointComparison.affineSpaceAffine k n)
          (Variety.RealPointComparison.affineSpacePresentation k n) p).val := by
  have hp_eq : p.val = Spec.map (CommRingCat.ofHom (MvPolynomial.eval
      (Variety.RealPointComparison.affinePointLocusEquiv
        (Variety.RealPointComparison.affineSpaceAffine k n)
        (Variety.RealPointComparison.affineSpacePresentation k n) p).val)) :=
    Variety.RealPointComparison.affineSpace_point_val_eq n p
  have hbot : (default : PrimeSpectrum k).asIdeal = ⊥ :=
    Ideal.eq_bot_of_prime (default : PrimeSpectrum k).asIdeal
  induction φ with
  | zero q =>
    rw [spectrumLocus_zero, holds_zero]
    have hp_pt : p.val (default : PrimeSpectrum k) =
        PrimeSpectrum.comap (MvPolynomial.eval
          (Variety.RealPointComparison.affinePointLocusEquiv
            (Variety.RealPointComparison.affineSpaceAffine k n)
            (Variety.RealPointComparison.affineSpacePresentation k n) p).val)
          (default : PrimeSpectrum k) :=
      congrArg (fun m : Spec (.of k) ⟶ (Variety.RealPointComparison.affineSpace k n).scheme =>
        m (default : PrimeSpectrum k)) hp_eq
    rw [hp_pt]
    change PrimeSpectrum.comap _ (default : PrimeSpectrum k) ∈
        PrimeSpectrum.zeroLocus ({q} : Set (MvPolynomial (Fin n) k)) ↔ _
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
      PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hbot, Ideal.mem_bot]
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | neg _ ih => exact not_congr ih

/-- Prime-spectrum evaluation of `AlgFormula.evalTruth`: on any prime `𝔭 ∈ Spec k[X₁, …, Xₙ]`,
membership in `φ.spectrumLocus` is determined by the subset `A ⊆ S` of atoms in `𝔭`. -/
theorem mem_spectrumLocus_iff_evalTruth {S A : Finset (MvPolynomial (Fin n) k)}
    (φ : AlgFormula k n) (hφ : φ.atoms ⊆ S)
    (𝔭 : PrimeSpectrum (MvPolynomial (Fin n) k))
    (hzero : ∀ p ∈ A, p ∈ 𝔭.asIdeal)
    (hnzero : ∀ p ∈ S \ A, p ∉ 𝔭.asIdeal) :
    𝔭 ∈ φ.spectrumLocus ↔ φ.evalTruth A = true := by
  induction φ with
  | zero q =>
    have hqS : q ∈ S := hφ (by simp [atoms])
    change 𝔭 ∈ PrimeSpectrum.zeroLocus ({q} : Set (MvPolynomial (Fin n) k)) ↔
      (decide (q ∈ A)) = true
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe, decide_eq_true_eq]
    constructor
    · intro hq
      by_contra hqA
      exact hnzero q (Finset.mem_sdiff.mpr ⟨hqS, hqA⟩) hq
    · intro hqA
      exact hzero q hqA
  | and φ₁ φ₂ ih₁ ih₂ =>
    have h1 : φ₁.atoms ⊆ S := Finset.Subset.trans Finset.subset_union_left hφ
    have h2 : φ₂.atoms ⊆ S := Finset.Subset.trans Finset.subset_union_right hφ
    simp only [spectrumLocus_and, Set.mem_inter_iff, evalTruth, Bool.and_eq_true, ih₁ h1, ih₂ h2]
  | neg φ ih =>
    simp only [spectrumLocus_neg, Set.mem_compl_iff, evalTruth, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, ih hφ]

/-- Explicit finite disjoint immersed presentation of `φ.spectrumLocus ⊆ 𝔸^n_k` by the affine
locally closed basic-cell subvarieties `V(A) ∩ D(∏_{p ∈ S \ A} p)`. -/
def basicCellPresentation (φ : AlgFormula k n) :
    Variety.ImmersedPresentation (Variety.RealPointComparison.affineSpace k n) φ.spectrumLocus := by
  let _ : IsAffine (Variety.RealPointComparison.affineSpace k n).scheme :=
    Variety.RealPointComparison.affineSpace_isAffine k n
  let S := φ.atoms
  let ι : Type := {A : S.powerset // φ.evalTruth A.val = true}
  let g : ι → MvPolynomial (Fin n) k := fun i => ∏ p ∈ S \ i.val.val, p
  have hrange (i : ι) (𝔭 : PrimeSpectrum (MvPolynomial (Fin n) k)) :
      𝔭 ∈ Set.range (Variety.RealPointComparison.basicCellInclusion i.val.val (g i)).hom ↔
        (∀ p ∈ i.val.val, p ∈ 𝔭.asIdeal) ∧ (∀ p ∈ S \ i.val.val, p ∉ 𝔭.asIdeal) := by
    let Z : Closeds (Variety.RealPointComparison.affineSpace k n).scheme :=
      ⟨PrimeSpectrum.zeroLocus (i.val.val : Set (MvPolynomial (Fin n) k)),
        PrimeSpectrum.isClosed_zeroLocus _⟩
    let U : (Variety.RealPointComparison.affineSpace k n).scheme.Opens :=
      (Variety.RealPointComparison.affineSpace k n).scheme.basicOpen
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv (g i))
    have hU : IsAffineOpen U :=
      (isAffineOpen_top (Variety.RealPointComparison.affineSpace k n).scheme).basicOpen _
    have hU_eq : (U : Set (Variety.RealPointComparison.affineSpace k n).scheme) =
        (PrimeSpectrum.basicOpen (g i) : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) :=
      congrArg (fun W : (Variety.RealPointComparison.affineSpace k n).scheme.Opens =>
          (W : Set (Variety.RealPointComparison.affineSpace k n).scheme))
        (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin n) k)) (g i))
    have hrb : Set.range (Variety.RealPointComparison.basicCellInclusion i.val.val (g i)).hom =
        (Z : Set (Variety.RealPointComparison.affineSpace k n).scheme) ∩
          (U : Set (Variety.RealPointComparison.affineSpace k n).scheme) :=
      Variety.AffinePresentation.closedInterAffineOpenInclusion_range
        (Variety.RealPointComparison.affineSpaceAffine k n) Z U hU
    rw [hrb, Set.mem_inter_iff, hU_eq]
    change (i.val.val : Set (MvPolynomial (Fin n) k)) ⊆ 𝔭.asIdeal ∧ g i ∉ 𝔭.asIdeal ↔ _
    refine and_congr (by simp [Set.subset_def]) ?_
    change (∏ p ∈ S \ i.val.val, p) ∉ 𝔭.asIdeal ↔ _
    rw [𝔭.isPrime.prod_mem_iff]
    push Not
    rfl
  refine
    { index := ι
      finite := inferInstance
      piece := fun i => (Variety.RealPointComparison.basicCellVariety i.val.val (g i)).val
      inclusion := fun i => Variety.RealPointComparison.basicCellInclusion i.val.val (g i)
      immersion := fun i => Variety.RealPointComparison.basicCellInclusion_isImmersion i.val.val (g i)
      contained := fun i 𝔭 h𝔭 => by
        obtain ⟨hz, hnz⟩ := (hrange i 𝔭).mp h𝔭
        exact (φ.mem_spectrumLocus_iff_evalTruth (Finset.Subset.refl S) 𝔭 hz hnz).mpr i.property
      partition := fun 𝔭 => by
        constructor
        · intro h𝔭
          let A : Finset (MvPolynomial (Fin n) k) := S.filter (fun p => p ∈ 𝔭.asIdeal)
          have hAS : A ⊆ S := Finset.filter_subset _ S
          have hz : ∀ p ∈ A, p ∈ 𝔭.asIdeal := fun p hp => (Finset.mem_filter.mp hp).2
          have hnz : ∀ p ∈ S \ A, p ∉ 𝔭.asIdeal := fun p hp => by
            obtain ⟨hpS, hpA⟩ := Finset.mem_sdiff.mp hp
            intro hmem
            exact hpA (Finset.mem_filter.mpr ⟨hpS, hmem⟩)
          have htruth : φ.evalTruth A = true :=
            (φ.mem_spectrumLocus_iff_evalTruth (Finset.Subset.refl S) 𝔭 hz hnz).mp h𝔭
          let i₀ : ι := ⟨⟨A, Finset.mem_powerset.mpr hAS⟩, htruth⟩
          refine ⟨i₀, (hrange i₀ 𝔭).mpr ⟨hz, hnz⟩, fun j hj => ?_⟩
          obtain ⟨hzj, hnzj⟩ := (hrange j 𝔭).mp hj
          apply Subtype.ext
          apply Subtype.ext
          ext p
          constructor
          · intro hpj
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp j.val.property hpj, hzj p hpj⟩
          · intro hpA
            obtain ⟨hpS, hp𝔭⟩ := Finset.mem_filter.mp hpA
            by_contra hpj
            exact hnzj p (Finset.mem_sdiff.mpr ⟨hpS, hpj⟩) hp𝔭
        · rintro ⟨i, hi, _⟩
          obtain ⟨hz, hnz⟩ := (hrange i 𝔭).mp hi
          exact (φ.mem_spectrumLocus_iff_evalTruth (Finset.Subset.refl S) 𝔭 hz hnz).mpr i.property }

end SpectrumLocus

end AlgFormula

section RealVarietyValue

variable {k : Type} [Field k]

/-- The class in `RealVariety.K k` of an algebraically constructible object `X : RealConstructible.Object k`,
obtained by choosing a defining polynomial Boolean formula `φ`, forming its constructible locus in
`𝔸^n_k`, and projecting to `RealVariety.K k`. -/
def value (X : Object k) : RealVariety.K k :=
  let φ := Classical.choose X.constructible
  RealVariety.realPoints k
    (Variety.constructibleClass (Variety.RealPointComparison.affineSpace k X.arity)
      φ.spectrumLocus φ.spectrumLocus_isConstructible)

/-- Independence of the defining formula: `RealConstructible.value X` agrees with the image in
`RealVariety.K k` of the constructible locus in `𝔸^n_k` of *any* defining formula `φ` for `X`. -/
theorem value_eq_formula (X : Object k) (φ : AlgFormula k X.arity)
    (hφ : X.domain = {x | φ.holds x}) :
    value X =
      RealVariety.realPoints k
        (Variety.constructibleClass (Variety.RealPointComparison.affineSpace k X.arity)
          φ.spectrumLocus φ.spectrumLocus_isConstructible) := by
  let ψ := Classical.choose X.constructible
  have hψ : X.domain = {x | ψ.holds x} := Classical.choose_spec X.constructible
  apply RealVariety.realPoints_constructibleClass_eq_of_same_points
  intro p
  rw [ψ.mem_spectrumLocus_point_iff p, φ.mem_spectrumLocus_point_iff p]
  have heq : {x | ψ.holds x} = {x | φ.holds x} := hψ.symm.trans hφ
  exact Set.ext_iff.mp heq _

/-- Independence of the constructible locus in `𝔸^n_k`: any constructible subset `D ⊆ 𝔸^n_k` whose
`k`-rational points coincide with `X.domain` has image `RealConstructible.value X` in
`RealVariety.K k`. -/
theorem value_eq_locus (X : Object k)
    (D : Set (Variety.RealPointComparison.affineSpace k X.arity).scheme) (hD : IsConstructible D)
    (hpts : ∀ p : Variety.Point (Variety.RealPointComparison.affineSpace k X.arity),
      p.val (default : PrimeSpectrum k) ∈ D ↔
        (Variety.RealPointComparison.affinePointLocusEquiv
          (Variety.RealPointComparison.affineSpaceAffine k X.arity)
          (Variety.RealPointComparison.affineSpacePresentation k X.arity) p).val ∈ X.domain) :
    value X =
      RealVariety.realPoints k
        (Variety.constructibleClass (Variety.RealPointComparison.affineSpace k X.arity) D hD) := by
  obtain ⟨φ, hφ⟩ := X.constructible
  rw [value_eq_formula X φ hφ]
  apply RealVariety.realPoints_constructibleClass_eq_of_same_points
  intro p
  rw [φ.mem_spectrumLocus_point_iff p, hpts p, hφ]
  rfl

/-- Under the Bochnak–Coste–Roy comparison homomorphism `pointsBCRQuotGen k`, `RealConstructible.value X`
recovers the intrinsic class `RealConstructible.cls X`. -/
theorem pointsBCRQuotGen_value (X : Object k) :
    RealVariety.pointsBCRQuotGen k (value X) = cls X := by
  obtain ⟨φ, hφ⟩ := X.constructible
  rw [value_eq_formula X φ hφ, RealVariety.pointsBCRQuotGen_realPoints]
  let c := φ.basicCellPresentation
  rw [Variety.constructibleClass_eq_presentation _ _ _ c]
  let S := φ.atoms
  let ι : Type := {A : S.powerset // φ.evalTruth A.val = true}
  let g : ι → MvPolynomial (Fin X.arity) k := fun i => ∏ p ∈ S \ i.val.val, p
  change RealVariety.pointsBCRGen k
      (∑ i : ι, Variety.cls (Variety.RealPointComparison.basicCellVariety i.val.val (g i)).val) =
    cls X
  rw [map_sum]
  have hmem_cell : ∀ (i : ι) (x : Fin X.arity → k),
      x ∈ basicCell i.val.val (g i) ↔
        (∀ p ∈ i.val.val, MvPolynomial.eval x p = 0) ∧
          (∀ p ∈ S \ i.val.val, MvPolynomial.eval x p ≠ 0) := fun i x => by
    simp only [basicCell, Set.mem_ofPred_eq, g, map_prod, Finset.prod_ne_zero_iff]
  let P : ConstructiblePartition X :=
    { index := ι
      finite := inferInstance
      piece := fun i => basicCell i.val.val (g i)
      constructible := fun i => isAlgConstructible_basicCell i.val.val (g i)
      subset := fun i x hx => by
        rw [hφ]
        obtain ⟨hz, hnz⟩ := (hmem_cell i x).mp hx
        exact (φ.holds_iff_evalTruth (Finset.Subset.refl S) x hz hnz).mpr i.property
      disjoint := fun i j hne => by
        apply Set.disjoint_left.mpr
        intro x hxi hxj
        obtain ⟨hzi, hnzi⟩ := (hmem_cell i x).mp hxi
        obtain ⟨hzj, hnzj⟩ := (hmem_cell j x).mp hxj
        apply hne
        apply Subtype.ext
        apply Subtype.ext
        ext p
        constructor
        · intro hpi
          have hpS : p ∈ S := Finset.mem_powerset.mp i.val.property hpi
          by_contra hpj
          exact hnzj p (Finset.mem_sdiff.mpr ⟨hpS, hpj⟩) (hzi p hpi)
        · intro hpj
          have hpS : p ∈ S := Finset.mem_powerset.mp j.val.property hpj
          by_contra hpi
          exact hnzi p (Finset.mem_sdiff.mpr ⟨hpS, hpi⟩) (hzj p hpj)
      cover := fun x hx => by
        rw [hφ] at hx
        let Ax : Finset (MvPolynomial (Fin X.arity) k) := S.filter (fun p => MvPolynomial.eval x p = 0)
        have hAxS : Ax ⊆ S := Finset.filter_subset _ S
        have hzx : ∀ p ∈ Ax, MvPolynomial.eval x p = 0 := fun p hp => (Finset.mem_filter.mp hp).2
        have hnzx : ∀ p ∈ S \ Ax, MvPolynomial.eval x p ≠ 0 := fun p hp => by
          obtain ⟨hpS, hpAx⟩ := Finset.mem_sdiff.mp hp
          intro hp0
          exact hpAx (Finset.mem_filter.mpr ⟨hpS, hp0⟩)
        have htruth : φ.evalTruth Ax = true :=
          (φ.holds_iff_evalTruth (Finset.Subset.refl S) x hzx hnzx).mp hx
        let i : ι := ⟨⟨Ax, Finset.mem_powerset.mpr hAxS⟩, htruth⟩
        exact ⟨i, (hmem_cell i x).mpr ⟨hzx, hnzx⟩⟩ }
  rw [cls_partition X P]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact RealVariety.pointsBCRGen_cls_basicCellVariety i.val.val (g i)

end RealVarietyValue

end RealConstructible

/-- **Class in `KRVar` of a real algebraically constructible subset of `ℝ^n`**:
assigns to any algebraically constructible subset `S ⊆ ℝ^n` the image in `KRVar` (under `Ξ_ℝ`) of
the constructible locus in `𝔸^n_ℝ` defined by any Boolean polynomial formula cutting out `S`.
This is independent of the choice of defining formula (and of any constructible locus in `𝔸^n_ℝ`
with the same real points) because the symmetric difference has no real points. -/
def realConstructibleClass {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : RealConstructible.IsAlgConstructible S) : KRVar :=
  RealConstructible.value ⟨n, S, hS⟩

theorem realConstructibleClass_eq_formula {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : RealConstructible.IsAlgConstructible S) (φ : RealConstructible.AlgFormula ℝ n)
    (hφ : S = {x | φ.holds x}) :
    realConstructibleClass S hS =
      XiR (Variety.constructibleClass (Variety.RealPointComparison.affineSpace ℝ n)
        φ.spectrumLocus φ.spectrumLocus_isConstructible) :=
  RealConstructible.value_eq_formula ⟨n, S, hS⟩ φ hφ

theorem realConstructibleClass_eq_locus {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : RealConstructible.IsAlgConstructible S)
    (D : Set (Variety.RealPointComparison.affineSpace ℝ n).scheme) (hD : IsConstructible D)
    (hpts : ∀ p : Variety.Point (Variety.RealPointComparison.affineSpace ℝ n),
      p.val (default : PrimeSpectrum ℝ) ∈ D ↔
        (Variety.RealPointComparison.affinePointLocusEquiv
          (Variety.RealPointComparison.affineSpaceAffine ℝ n)
          (Variety.RealPointComparison.affineSpacePresentation ℝ n) p).val ∈ S) :
    realConstructibleClass S hS =
      XiR (Variety.constructibleClass (Variety.RealPointComparison.affineSpace ℝ n) D hD) :=
  RealConstructible.value_eq_locus ⟨n, S, hS⟩ D hD hpts

theorem realConstructibleClass_congr {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : RealConstructible.IsAlgConstructible S) (hT : RealConstructible.IsAlgConstructible T)
    (h : S = T) :
    realConstructibleClass S hS = realConstructibleClass T hT := by
  subst h
  rfl

theorem realConstructibleClass_empty (n : ℕ) :
    realConstructibleClass (∅ : Set (Fin n → ℝ)) RealConstructible.isAlgConstructible_empty = 0 := by
  rw [realConstructibleClass_eq_locus ∅ RealConstructible.isAlgConstructible_empty ∅
      IsConstructible.empty (fun _ => Iff.rfl),
    Variety.constructibleClass_empty, map_zero]

theorem realConstructibleClass_univ (n : ℕ) :
    realConstructibleClass (Set.univ : Set (Fin n → ℝ)) RealConstructible.isAlgConstructible_univ =
      XiR (Variety.cls (Variety.RealPointComparison.affineSpace ℝ n)) := by
  rw [realConstructibleClass_eq_locus Set.univ RealConstructible.isAlgConstructible_univ Set.univ
      IsConstructible.univ (fun _ => Iff.rfl),
    Variety.constructibleClass_univ]

theorem realConstructibleClass_scissor {n : ℕ} (S T : Set (Fin n → ℝ))
    (hS : RealConstructible.IsAlgConstructible S) (hT : RealConstructible.IsAlgConstructible T) :
    realConstructibleClass S hS =
      realConstructibleClass (S ∩ T) (hS.inter hT) +
        realConstructibleClass (S \ T) (hS.sdiff hT) := by
  obtain ⟨φ, rfl⟩ := hS
  obtain ⟨ψ, rfl⟩ := hT
  rw [realConstructibleClass_eq_formula _ _ φ rfl,
    realConstructibleClass_eq_formula _ _ (φ.and ψ) (by ext x; simp),
    realConstructibleClass_eq_formula _ _ (φ.and ψ.neg) (by ext x; simp [Set.sdiff_eq])]
  change XiR (Variety.constructibleClass _ φ.spectrumLocus _) =
    XiR (Variety.constructibleClass _ (φ.spectrumLocus ∩ ψ.spectrumLocus) _) +
      XiR (Variety.constructibleClass _ (φ.spectrumLocus ∩ ψ.spectrumLocusᶜ) _)
  rw [← map_add]
  exact congrArg XiR (Variety.constructibleClass_scissor _ φ.spectrumLocus ψ.spectrumLocus
    φ.spectrumLocus_isConstructible ψ.spectrumLocus_isConstructible)

theorem realConstructibleClass_union_disjoint {n : ℕ} (S T : Set (Fin n → ℝ))
    (hS : RealConstructible.IsAlgConstructible S) (hT : RealConstructible.IsAlgConstructible T)
    (hdisj : Disjoint S T) :
    realConstructibleClass (S ∪ T) (hS.union hT) =
      realConstructibleClass S hS + realConstructibleClass T hT := by
  have h1 := realConstructibleClass_scissor (S ∪ T) S (hS.union hT) hS
  have hI : (S ∪ T) ∩ S = S := Set.union_inter_cancel_left
  have hD : (S ∪ T) \ S = T := Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.mp hdisj ▸
    by intro x hx; exact False.elim (Set.disjoint_left.mp hdisj hx.1 hx.2))
  rw [h1, realConstructibleClass_congr _ hS hI, realConstructibleClass_congr _ hT hD]

/-- Under `pointsBCRQuot : KRVar →+* RealConstructible.K ℝ`, `realConstructibleClass S hS` maps to
`RealConstructible.cls ⟨n, S, hS⟩`. -/
theorem pointsBCRQuot_realConstructibleClass {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : RealConstructible.IsAlgConstructible S) :
    pointsBCRQuot (realConstructibleClass S hS) = RealConstructible.cls ⟨n, S, hS⟩ :=
  RealConstructible.pointsBCRQuotGen_value ⟨n, S, hS⟩

/-! ### Part 3: Complexification of `𝔸^n_ℝ` and evaluation of `Φ` and `Ξ` on `DihedralConstructible` -/

namespace Theta.RealPoints

/-- Canonical `ℂ`-algebra isomorphism `ℂ ⊗[ℝ] ℝ[X₁, …, Xₙ] ≃ₐ[ℂ] ℂ[X₁, …, Xₙ]`. -/
def complexTensorMvPolyEquiv (n : ℕ) :
    (ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  let fwd : (ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    Algebra.TensorProduct.lift
      (Algebra.ofId ℂ (MvPolynomial (Fin n) ℂ))
      ((MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)).restrictScalars ℝ)
      (fun _ _ => Commute.all _ _)
  let bwd : MvPolynomial (Fin n) ℂ →ₐ[ℂ] (ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) :=
    MvPolynomial.aeval (fun i : Fin n => (1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.X i)
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, MvPolynomial.aeval_X, fwd,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.coe_restrictScalars',
        MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X])
    (by
      apply AlgHom.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul z p =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        have hfwd : fwd (z ⊗ₜ[ℝ] p) =
            MvPolynomial.C z * MvPolynomial.map Complex.ofRealHom p := by
          dsimp only [fwd]
          rw [Algebra.TensorProduct.lift_tmul]
          rfl
        rw [hfwd, map_mul]
        have hz : bwd (MvPolynomial.C z) = z ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ) := by
          change bwd (algebraMap ℂ (MvPolynomial (Fin n) ℂ) z) = _
          rw [AlgHom.commutes]
          rfl
        have hp : bwd (MvPolynomial.map Complex.ofRealHom p) = (1 : ℂ) ⊗ₜ[ℝ] p := by
          have hcomp : bwd.toRingHom.comp (MvPolynomial.map Complex.ofRealHom) =
              (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := MvPolynomial (Fin n) ℝ)).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro r
              change bwd (MvPolynomial.map Complex.ofRealHom (MvPolynomial.C r)) =
                (1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.C r
              rw [MvPolynomial.map_C]
              change bwd (algebraMap ℂ (MvPolynomial (Fin n) ℂ) (algebraMap ℝ ℂ r)) =
                (1 : ℂ) ⊗ₜ[ℝ] (algebraMap ℝ (MvPolynomial (Fin n) ℝ) r)
              rw [AlgHom.commutes]
              change (algebraMap ℝ ℂ r) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ) =
                (1 : ℂ) ⊗ₜ[ℝ] (algebraMap ℝ (MvPolynomial (Fin n) ℝ) r)
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                TensorProduct.smul_tmul]
            · intro i
              change bwd (MvPolynomial.map Complex.ofRealHom (MvPolynomial.X i)) =
                (1 : ℂ) ⊗ₜ[ℝ] MvPolynomial.X i
              rw [MvPolynomial.map_X]
              exact MvPolynomial.aeval_X _ i
          exact RingHom.congr_fun hcomp p
        rw [hz, hp, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y ihx ihy =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ihx ihy ⊢
        rw [ihx, ihy])

theorem complexTensorMvPolyEquiv_tmul (n : ℕ) (z : ℂ) (p : MvPolynomial (Fin n) ℝ) :
    complexTensorMvPolyEquiv n (z ⊗ₜ[ℝ] p) =
      MvPolynomial.C z * MvPolynomial.map Complex.ofRealHom p := by
  change Algebra.TensorProduct.lift (Algebra.ofId ℂ (MvPolynomial (Fin n) ℂ))
      ((MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)).restrictScalars ℝ)
      (fun _ _ => Commute.all _ _) (z ⊗ₜ[ℝ] p) = _
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

theorem complexTensorMvPolyEquiv_includeRight (n : ℕ) :
    (complexTensorMvPolyEquiv n).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := MvPolynomial (Fin n) ℝ)).toRingHom =
      MvPolynomial.map Complex.ofRealHom := by
  apply RingHom.ext
  intro p
  change complexTensorMvPolyEquiv n ((1 : ℂ) ⊗ₜ[ℝ] p) = MvPolynomial.map Complex.ofRealHom p
  rw [complexTensorMvPolyEquiv_tmul, map_one, one_mul]

theorem complexTensorMvPolyEquiv_conj (n : ℕ) :
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n).comp
        (complexTensorMvPolyEquiv n).toRingHom =
      (complexTensorMvPolyEquiv n).toRingHom.comp
        (complexTensorConj (MvPolynomial (Fin n) ℝ)).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z p =>
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (complexTensorMvPolyEquiv n (z ⊗ₜ[ℝ] p)) =
      complexTensorMvPolyEquiv n
        (complexTensorConj (MvPolynomial (Fin n) ℝ) (z ⊗ₜ[ℝ] p))
    rw [complexTensorConj_tmul, complexTensorMvPolyEquiv_tmul,
      complexTensorMvPolyEquiv_tmul, map_mul,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
    congr 1
    have hfix : (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n).comp
        (MvPolynomial.map Complex.ofRealHom) = MvPolynomial.map Complex.ofRealHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
            (MvPolynomial.map Complex.ofRealHom (MvPolynomial.C r)) =
          MvPolynomial.map Complex.ofRealHom (MvPolynomial.C r)
        rw [MvPolynomial.map_C, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
        exact congrArg MvPolynomial.C (Complex.conj_ofReal r)
      · intro i
        change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
            (MvPolynomial.map Complex.ofRealHom (MvPolynomial.X i)) =
          MvPolynomial.map Complex.ofRealHom (MvPolynomial.X i)
        rw [MvPolynomial.map_X, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]
    exact RingHom.congr_fun hfix p
  | add x y ihx ihy =>
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (complexTensorMvPolyEquiv n (x + y)) =
      complexTensorMvPolyEquiv n
        (complexTensorConj (MvPolynomial (Fin n) ℝ) (x + y))
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) ihx ihy

/-- Canonical real-form isomorphism identifying `complexify (𝔸^n_ℝ)` with `RealForm.affine n`. -/
def complexifyAffineIso (n : ℕ) :
    RealForm.Iso (complexify (Variety.RealPointComparison.affineSpace ℝ n)) (RealForm.affine n) := by
  let B := MvPolynomial (Fin n) ℝ
  let eSpec := Variety.AffineRealDescent.complexificationSpecIso B
  let eAlg := Variety.AffineRealDescent.ringEquivToCommRingCatIso
    (complexTensorMvPolyEquiv n).toRingEquiv
  let eScheme : complexificationScheme (Variety.RealPointComparison.affineSpace ℝ n) ≅
      Spec (.of (MvPolynomial (Fin n) ℂ)) :=
    eSpec ≪≫ Scheme.Spec.mapIso eAlg.symm.op
  have heScheme_inv : eScheme.inv =
      Spec.map (CommRingCat.ofHom (complexTensorMvPolyEquiv n).toRingHom) ≫ eSpec.inv := rfl
  refine
    { iso := eScheme
      overC := ?_
      commutes := ?_ }
  · rw [← Iso.eq_inv_comp]
    change (RealForm.affine n).X.toC =
      eScheme.inv ≫ complexificationSnd (Variety.AffineRealDescent.specVarietyOfRealAlgebra B)
    rw [heScheme_inv, Category.assoc, Variety.AffineRealDescent.complexificationSpecIso_inv_snd B]
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) =
      Spec.map (CommRingCat.ofHom (complexTensorMvPolyEquiv n).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] B)))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact ((complexTensorMvPolyEquiv n).commutes z).symm
  · have hinv : (RealStructure.affine n).sigma.asIso.hom ≫ eScheme.inv =
        eScheme.inv ≫ (complexificationRealStructure _).sigma.asIso.hom := by
      change (RealStructure.affine n).sigma.asIso.hom ≫
          (Spec.map (CommRingCat.ofHom (complexTensorMvPolyEquiv n).toRingHom) ≫ eSpec.inv) =
        (Spec.map (CommRingCat.ofHom (complexTensorMvPolyEquiv n).toRingHom) ≫ eSpec.inv) ≫
          (complexificationRealStructure (Variety.AffineRealDescent.specVarietyOfRealAlgebra B)).sigma.asIso.hom
      rw [← Category.assoc, RealStructure.affine_sigma_hom, ← Spec.map_comp,
        Category.assoc, ← Variety.AffineRealDescent.complexificationSpecIso_inv_conj B,
        ← Category.assoc, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      exact complexTensorMvPolyEquiv_conj n
    calc (complexificationRealStructure _).sigma.asIso.hom ≫ eScheme.hom
        = eScheme.hom ≫ eScheme.inv ≫ (complexificationRealStructure _).sigma.asIso.hom ≫ eScheme.hom := by
          rw [Iso.hom_inv_id_assoc]
      _ = eScheme.hom ≫ ((RealStructure.affine n).sigma.asIso.hom ≫ eScheme.inv) ≫ eScheme.hom := by
          rw [← Category.assoc eScheme.inv, ← hinv, Category.assoc]
      _ = eScheme.hom ≫ (RealStructure.affine n).sigma.asIso.hom := by
          rw [Category.assoc, eScheme.inv_hom_id]
          exact congrArg (eScheme.hom ≫ ·) (Category.comp_id _)

/-- The projection `RealForm.affine n ⟶ 𝔸^n_ℝ` via `complexifyAffineIso` is `Spec.map` of
coefficient extension `MvPolynomial.map Complex.ofRealHom`. -/
theorem complexifyAffineIso_inv_comp_fst (n : ℕ) :
    (complexifyAffineIso n).iso.inv ≫
        complexificationFst (Variety.RealPointComparison.affineSpace ℝ n) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) Complex.ofRealHom)) := by
  change (Spec.map (CommRingCat.ofHom (complexTensorMvPolyEquiv n).toRingHom) ≫
      (Variety.AffineRealDescent.complexificationSpecIso (MvPolynomial (Fin n) ℝ)).inv) ≫
      complexificationFst (Variety.AffineRealDescent.specVarietyOfRealAlgebra
        (MvPolynomial (Fin n) ℝ)) = _
  rw [Category.assoc, Variety.AffineRealDescent.complexificationSpecIso_inv_fst, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact complexTensorMvPolyEquiv_includeRight n

/-- On complex tuple points `x : Fin n → ℂ`, membership in the pullback of `φ.spectrumLocus` along
coefficient extension `ℝ[X] → ℂ[X]` is literally `φ.holdsIn x`. -/
theorem mem_preimage_spectrumLocus_complexTuple {n : ℕ} (φ : RealConstructible.AlgFormula ℝ n)
    (x : Fin n → ℂ) :
    complexTupleSpectrumPoint x ∈
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) Complex.ofRealHom))) ⁻¹'
          φ.spectrumLocus ↔
      φ.holdsIn x := by
  have hpoint : complexTupleSpectrumPoint x = complexAlgebraPoint (MvPolynomial.aeval x) := by
    simpa only [MvPolynomial.aeval_X] using complexTupleSpectrumPoint_algHom (MvPolynomial.aeval x)
  induction φ with
  | zero p =>
    rw [Set.mem_preimage, RealConstructible.AlgFormula.spectrumLocus_zero,
      RealConstructible.AlgFormula.holdsIn_zero, hpoint]
    change PrimeSpectrum.comap (MvPolynomial.map Complex.ofRealHom)
        (complexAlgebraPoint (MvPolynomial.aeval x)) ∈
        PrimeSpectrum.zeroLocus ({p} : Set (MvPolynomial (Fin n) ℝ)) ↔
      MvPolynomial.aeval x p = 0
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
      PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    change (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
        (MvPolynomial.map Complex.ofRealHom p) = 0 ↔
      MvPolynomial.aeval x p = 0
    have heval : (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
        (MvPolynomial.map Complex.ofRealHom p) = MvPolynomial.aeval x p := by
      have hcomp : ((MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom).comp
          (MvPolynomial.map Complex.ofRealHom) =
          (MvPolynomial.aeval x : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℂ).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r
          change MvPolynomial.aeval x (MvPolynomial.map Complex.ofRealHom (MvPolynomial.C r)) =
            MvPolynomial.aeval x (MvPolynomial.C r)
          rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          rfl
        · intro i
          change MvPolynomial.aeval x (MvPolynomial.map Complex.ofRealHom (MvPolynomial.X i)) =
            MvPolynomial.aeval x (MvPolynomial.X i)
          rw [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact RingHom.congr_fun hcomp p
    rw [heval]
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | neg _ ih => exact not_congr ih

/-- For a real polynomial Boolean formula `φ` cutting out `D ⊆ ℂ^n`, the prime-spectrum extension
`complexSpectrumExtension D hD` equals the preimage of `φ.spectrumLocus` under `𝔸^n_ℂ → 𝔸^n_ℝ`. -/
theorem complexSpectrumExtension_eq_preimage_spectrumLocus {n : ℕ}
    (D : Set (Fin n → ℂ)) (hD : (Set.univ : Set ℂ).Definable FirstOrder.Language.ring D)
    (φ : RealConstructible.AlgFormula ℝ n)
    (hφ : ∀ x : Fin n → ℂ, x ∈ D ↔ φ.holdsIn x) :
    complexSpectrumExtension D hD =
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) Complex.ofRealHom))) ⁻¹'
        φ.spectrumLocus := by
  let _ : NoetherianSpace (RealForm.affine n).X.scheme := (RealForm.affine n).noetherian
  let π := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) Complex.ofRealHom))
  have hpre : IsConstructible (π ⁻¹' φ.spectrumLocus) :=
    φ.spectrumLocus_isConstructible.preimage π.continuous
      (fun _ _ _ => fun _ _ _ => NoetherianSpace.isCompact _)
  apply constructible_eq_of_complex_points _ _ (complexSpectrumExtension_constructible D hD) hpre
  intro α
  rw [← complexTupleSpectrumPoint_algHom α, complexSpectrumExtension_point,
    mem_preimage_spectrumLocus_complexTuple]
  exact hφ _

/-- Every real-constructible subset `W ⊆ ℂ^n` (`IsRealConstructible W`) is cut out on complex tuples
by a real polynomial Boolean formula `φ : RealConstructible.AlgFormula ℝ n`. -/
theorem exists_algFormula_of_isRealConstructible {n : ℕ} {W : Set (Fin n → ℂ)}
    (hW : IsRealConstructible W) :
    ∃ φ : RealConstructible.AlgFormula ℝ n, ∀ x : Fin n → ℂ, x ∈ W ↔ φ.holdsIn x := by
  induction hW with
  | zeroSet p =>
    refine ⟨.zero p, fun x => ?_⟩
    rw [RealConstructible.AlgFormula.holdsIn_zero]
    rfl
  | compl _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨.neg φ, fun x => ?_⟩
    rw [RealConstructible.AlgFormula.holdsIn_neg, Set.mem_compl_iff, hφ x]
  | union _ _ ih₁ ih₂ =>
    obtain ⟨φ₁, hφ₁⟩ := ih₁
    obtain ⟨φ₂, hφ₂⟩ := ih₂
    refine ⟨φ₁.or φ₂, fun x => ?_⟩
    simp only [RealConstructible.AlgFormula.or, RealConstructible.AlgFormula.holdsIn_neg,
      RealConstructible.AlgFormula.holdsIn_and, not_and_or, not_not, Set.mem_union, hφ₁ x, hφ₂ x]

/-- Evaluating `AlgFormula.holdsIn` on real tuples embedded into `ℂ^n` agrees with `AlgFormula.holds`. -/
theorem holdsIn_ofReal_iff_holds {n : ℕ} (φ : RealConstructible.AlgFormula ℝ n) (x : Fin n → ℝ) :
    φ.holdsIn (fun i => (x i : ℂ)) ↔ φ.holds x := by
  induction φ with
  | zero p =>
    rw [RealConstructible.AlgFormula.holdsIn_zero, RealConstructible.AlgFormula.holds_zero]
    have heq : MvPolynomial.aeval (fun i => (x i : ℂ)) p = ((MvPolynomial.eval x p : ℝ) : ℂ) := by
      have hcomp : (MvPolynomial.aeval (fun i => (x i : ℂ)) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℂ).toRingHom =
          Complex.ofRealHom.comp (MvPolynomial.eval x) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; simp
      exact RingHom.congr_fun hcomp p
    rw [heq, Complex.ofReal_eq_zero]
  | and _ _ ih₁ ih₂ =>
    rw [RealConstructible.AlgFormula.holdsIn_and, RealConstructible.AlgFormula.holds_and, ih₁, ih₂]
  | neg _ ih =>
    rw [RealConstructible.AlgFormula.holdsIn_neg, RealConstructible.AlgFormula.holds_neg, ih]

/-- Forgetting the `μ̂`-action on `DihedralConstructible.geometricValue X` recovers the
complexification of `Variety.constructibleClass (𝔸^n_ℝ) φ.spectrumLocus` for any real defining
formula `φ` of `X.rot.domain`. -/
theorem forgetRotationRaw_geometricValue_eq_complexify (X : DihedralConstructible.Object)
    (φ : RealConstructible.AlgFormula ℝ X.rot.arity)
    (hφ : ∀ x : Fin X.rot.arity → ℂ, x ∈ X.rot.domain ↔ φ.holdsIn x) :
    forgetRotationRaw (DihedralConstructible.geometricValue X) =
      realFormEquiv
        (Variety.constructibleClass (Variety.RealPointComparison.affineSpace ℝ X.rot.arity)
          φ.spectrumLocus φ.spectrumLocus_isConstructible) := by
  let n := X.rot.arity
  let D_spec := complexSpectrumExtension X.rot.domain X.rot.definable
  let c := Classical.choice
    (DihedralVariety.invariant_constructible_immersed_presentation
      (DihedralVariety.diagonalObject X.rot.weights) D_spec
      (complexSpectrumExtension_constructible _ _)
      (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
        _ _ _ X.rot.invariant X.real))
  let d := φ.basicCellPresentation
  let _ := c.finite
  let _ := d.finite
  have hD_eq : D_spec =
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) Complex.ofRealHom))) ⁻¹'
        φ.spectrumLocus :=
    complexSpectrumExtension_eq_preimage_spectrumLocus X.rot.domain X.rot.definable φ hφ
  let e_aff := complexifyAffineIso n
  have hrange_d (i : d.index) :
      Set.range (e_aff.toMorphism.comp (complexifyMap (d.inclusion i))).hom.hom =
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) Complex.ofRealHom))) ⁻¹'
          Set.range (d.inclusion i).hom := by
    have := d.immersion i
    change Set.range ((complexifyMap (d.inclusion i)).hom.hom ≫ e_aff.iso.hom) = _
    have hcomp : Set.range ((complexifyMap (d.inclusion i)).hom.hom ≫ e_aff.iso.hom) =
        e_aff.iso.inv ⁻¹' Set.range (complexifyMap (d.inclusion i)).hom.hom := by
      ext z
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have h1 : e_aff.iso.inv (((complexifyMap (d.inclusion i)).hom.hom ≫ e_aff.iso.hom) w) =
            e_aff.iso.inv z := congrArg e_aff.iso.inv hw
        have h2 : e_aff.iso.inv (((complexifyMap (d.inclusion i)).hom.hom ≫ e_aff.iso.hom) w) =
            ((complexifyMap (d.inclusion i)).hom.hom ≫ e_aff.iso.hom ≫ e_aff.iso.inv) w := rfl
        rw [h2, e_aff.iso.hom_inv_id, Category.comp_id] at h1
        exact h1
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have h1 : ((complexifyMap (d.inclusion i)).hom.hom ≫ e_aff.iso.hom) w =
            (e_aff.iso.inv ≫ e_aff.iso.hom) z := congrArg e_aff.iso.hom hw
        rw [e_aff.iso.inv_hom_id] at h1
        exact h1
    rw [hcomp, complexifyMap_range (d.inclusion i)]
    ext z
    have hpt : (e_aff.iso.inv ≫ complexificationFst (Variety.RealPointComparison.affineSpace ℝ n)) z =
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) Complex.ofRealHom))) z :=
      congrArg (fun m => m z) (complexifyAffineIso_inv_comp_fst n)
    exact Iff.of_eq (congrArg (· ∈ Set.range (d.inclusion i).hom) hpt)
  let cRF : RealForm.ImmersedPresentation (RealForm.affine n) D_spec :=
    { index := c.index
      finite := c.finite
      piece := fun i => (c.piece i).toRealForm
      inclusion := fun i => (c.inclusion i).toRealForm
      immersion := fun i => c.immersion i
      contained := fun i => c.contained i
      partition := fun x => c.partition x }
  let dRF : RealForm.ImmersedPresentation (RealForm.affine n) D_spec :=
    { index := d.index
      finite := d.finite
      piece := fun i => complexify (d.piece i)
      inclusion := fun i => e_aff.toMorphism.comp (complexifyMap (d.inclusion i))
      immersion := fun i => by
        have := d.immersion i
        have : IsImmersion (complexifyMap (d.inclusion i)).hom.hom :=
          complexifyMap_isImmersion (d.inclusion i)
        change IsImmersion ((complexifyMap (d.inclusion i)).hom.hom ≫ e_aff.iso.hom)
        infer_instance
      contained := fun i => by
        rw [hrange_d i, hD_eq]
        exact Set.preimage_mono (d.contained i)
      partition := fun z => by
        rw [hD_eq]
        simp_rw [hrange_d]
        exact d.partition _ }
  have hlhs : forgetRotationRaw (DihedralConstructible.geometricValue X) = cRF.value := by
    rw [DihedralConstructible.geometricValue,
      DihedralVariety.constructibleClass_eq_presentation
        (DihedralVariety.diagonalObject X.rot.weights) D_spec
        (complexSpectrumExtension_constructible _ _)
        (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
          _ _ _ X.rot.invariant X.real) c]
    change forgetRotationRaw (∑ i : c.index, DihedralVariety.cls (c.piece i)) =
      ∑ i : c.index, RealForm.cls (c.piece i).toRealForm
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => forgetRotationRaw_cls (c.piece i)
  have hrhs : realFormEquiv (Variety.constructibleClass
      (Variety.RealPointComparison.affineSpace ℝ n) φ.spectrumLocus
      φ.spectrumLocus_isConstructible) = dRF.value := by
    rw [Variety.constructibleClass_eq_presentation _ _ _ d]
    change realFormEquiv (∑ i : d.index, Variety.cls (d.piece i)) =
      ∑ i : d.index, RealForm.cls (complexify (d.piece i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => realFormEquiv_class (d.piece i)
  rw [hlhs, hrhs]
  exact cRF.value_independent dRF

end Theta.RealPoints

/-- The real locus `X ∩ ℝ^n ⊆ ℝ^n` of a dihedral constructible object `X ⊆ ℂ^n`. -/
def realDomain (X : DihedralConstructible.Object) : Set (Fin X.rot.arity → ℝ) :=
  {x | (fun i => (x i : ℂ)) ∈ X.rot.domain}

/-- Every dihedral constructible object `X ⊆ ℂ^n` is cut out on `ℂ^n` by a real polynomial Boolean
formula `φ : RealConstructible.AlgFormula ℝ X.rot.arity` (via Galois descent `ℂ → ℝ`). -/
theorem exists_realFormula_of_dihedral (X : DihedralConstructible.Object) :
    ∃ φ : RealConstructible.AlgFormula ℝ X.rot.arity,
      ∀ x : Fin X.rot.arity → ℂ, x ∈ X.rot.domain ↔ φ.holdsIn x := by
  have hreal : IsRealConstructible X.rot.domain :=
    (KummerReal.isRealConstructible_iff_definable X.rot.domain).mpr
      (galois_descent_complex_to_real_definable X.rot.domain
        ((KummerReal.isComplexConstructible_iff_definable X.rot.domain).mpr X.rot.definable)
        X.real)
  exact Theta.RealPoints.exists_algFormula_of_isRealConstructible hreal

/-- The real locus `realDomain X = X ∩ ℝ^n` of any dihedral constructible object `X` is real
algebraically constructible. -/
theorem realDomain_isAlgConstructible (X : DihedralConstructible.Object) :
    RealConstructible.IsAlgConstructible (realDomain X) := by
  obtain ⟨φ, hφ⟩ := exists_realFormula_of_dihedral X
  refine ⟨φ, ?_⟩
  ext x
  exact (hφ (fun i => (x i : ℂ))).trans (Theta.RealPoints.holdsIn_ofReal_iff_holds φ x)

/-- The real locus `realDomain X` bundled as a `RealConstructible.Object ℝ`. -/
def realObject (X : DihedralConstructible.Object) : RealConstructible.Object ℝ where
  arity := X.rot.arity
  domain := realDomain X
  constructible := realDomain_isAlgConstructible X

/-- Evaluating `Φ : K^{δ̂} Var_ℝ →+* K Var_ℝ` on `qDelta (DihedralConstructible.geometricValue X)`
gives the constructible class in `𝔸^n_ℝ` of any real polynomial Boolean formula defining
`X.rot.domain`. -/
theorem Phi_geometricValue_eq_formula (X : DihedralConstructible.Object)
    (φ : RealConstructible.AlgFormula ℝ X.rot.arity)
    (hφ : ∀ x : Fin X.rot.arity → ℂ, x ∈ X.rot.domain ↔ φ.holdsIn x) :
    Phi (qDelta (DihedralConstructible.geometricValue X)) =
      Variety.constructibleClass (Variety.RealPointComparison.affineSpace ℝ X.rot.arity)
        φ.spectrumLocus φ.spectrumLocus_isConstructible := by
  change realFormEquiv.symm (forgetRotation (qDelta (DihedralConstructible.geometricValue X))) = _
  rw [forgetRotation_qDelta, Theta.RealPoints.forgetRotationRaw_geometricValue_eq_complexify X φ hφ,
    realFormEquiv.symm_apply_apply]

/-- **Evaluation of `Ξ` on dihedral constructible objects**:
for every dihedral constructible object `X ⊆ ℂ^n`, `Ξ (qDelta (DihedralConstructible.geometricValue X))`
equals the class in `K RVar` (`RealConstructible.value (realObject X)`) of its real locus `X ∩ ℝ^n`. -/
theorem Xi_geometricValue (X : DihedralConstructible.Object) :
    Xi (qDelta (DihedralConstructible.geometricValue X)) =
      RealConstructible.value (realObject X) := by
  obtain ⟨φ, hφ⟩ := exists_realFormula_of_dihedral X
  have hdom : (realObject X).domain = {x | φ.holds x} := by
    ext x
    exact (hφ (fun i => (x i : ℂ))).trans (Theta.RealPoints.holdsIn_ofReal_iff_holds φ x)
  change XiR (Phi (qDelta (DihedralConstructible.geometricValue X))) = _
  rw [Phi_geometricValue_eq_formula X φ hφ, RealConstructible.value_eq_formula (realObject X) φ hdom]
  rfl

/-- Equivalent form of `Xi_geometricValue` written via `realConstructibleClass`. -/
theorem Xi_geometricValue_eq_realConstructibleClass (X : DihedralConstructible.Object) :
    Xi (qDelta (DihedralConstructible.geometricValue X)) =
      realConstructibleClass (realDomain X) (realDomain_isAlgConstructible X) :=
  Xi_geometricValue X

/-- `Ξ` sends the dihedral affine line class `[(𝔸^1_ℂ, c)]` to `[𝔸^1_ℝ]` in `KRVar`. -/
theorem Xi_dihedralAffineLineClass :
    Xi (DihedralVariety.clsK (DihedralVariety.affineTrivial 1)) =
      XiR (Variety.cls (Variety.RealPointComparison.affineSpace ℝ 1)) := by
  have h1 : DihedralVariety.clsK (DihedralVariety.affineTrivial 1) =
      qDelta (DihedralConstructible.geometricValue (DihedralConstructible.affineLine 0)) := by
    change DihedralVariety.clsK (DihedralVariety.affineTrivial 1) =
      qDelta (DihedralConstructible.geometricValue (DihedralConstructible.affineSpace (fun _ : Fin 1 => (0 : ℚ))))
    rw [DihedralConstructible.geometricValue_affineSpace, qDelta_cls]
    exact (DihedralVariety.clsK_diagonalObject _).symm
  rw [h1, Xi_geometricValue_eq_realConstructibleClass]
  have huniv : realDomain (DihedralConstructible.affineLine 0) = Set.univ := rfl
  rw [realConstructibleClass_congr _ RealConstructible.isAlgConstructible_univ huniv,
    realConstructibleClass_univ]
  rfl

/-! ### Part 4: Real Kummer-coordinate image `g_r(U(puR))` and `Ξ(Θ([U])) = [g_r(U(puR))]` -/

/-- The `ℝ^n`-valued Kummer-coordinate image `g_{r_N}(U(puR)) ⊆ ℝ^n` of a subset `U ⊆ RV^n`
with respect to the positive real `N`-th root `r_N = rv(t^{1/N})`. -/
def kummerCoordRealImage {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    Set (Fin n → ℝ) :=
  {x | (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈
    kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U}

theorem mem_kummerCoordRealImage_iff {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N))
    (x : Fin n → ℝ) :
    x ∈ kummerCoordRealImage N a U ↔
      (fun j => (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient (x j))) ∈ U :=
  Iff.rfl

/-- `kummerCoordRealImage N a U` is the real slice `{x : ℝ^n | (x : ℂ^n) ∈ g_{r_N}(U(puC))}` of
`kummerCoordComplexImage N a U`. -/
theorem mem_kummerCoordRealImage_iff_complex {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N))
    (x : Fin n → ℝ) :
    x ∈ kummerCoordRealImage N a U ↔
      (fun j => (x j : ℂ)) ∈ kummerCoordComplexImage N a U :=
  Iff.rfl

/-- `kummerCoordRealImage N a U` equals the image of `U(puR) ∩ (∏_j L_{a_j/N})(puR)` under the
real Kummer-coordinate bijection `kummerCoordPuREquivReal N a`. -/
theorem kummerCoordRealImage_eq_image_puR {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordRealImage N a U =
      kummerCoordPuREquivReal N a ''
        {u : puRPoints (valueLineProductSet closedRealLaurentKummerGround N a) | u.val ∈ U} := by
  ext x
  constructor
  · intro hx
    refine ⟨(kummerCoordPuREquivReal N a).symm x, hx,
      (kummerCoordPuREquivReal N a).apply_symm_apply x⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_kummerCoordRealImage_iff]
    have hspec : ∀ j,
        ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient
            (kummerCoordPuREquivReal N a u j) =
          kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)
            ((valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, u.property.1⟩) j := fun j =>
      congrArg (fun y : closedRealResiduePoints n => y.val j)
        ((realTupleEquivResiduePoints n).apply_symm_apply (kummerCoordPuREquiv N a u))
    have heq : (fun j => (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient
          (kummerCoordPuREquivReal N a u j))) = u.val := by
      funext j
      rw [hspec j, residueRV_kummerCoord_apply, mul_comm,
        div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
          (realPosKummerRoot N) (a j))]
      rfl
    rw [heq]
    exact hu

/-- `kummerCoordRealImage N a` depends only on the `puR`-trace `U(puR)`. -/
theorem kummerCoordRealImage_puRPoints {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordRealImage N a (puRPoints U) = kummerCoordRealImage N a U := by
  ext x
  simp only [kummerCoordRealImage, Set.mem_ofPred_eq, kummerCoordImage_puRPoints_eq_inter_real,
    Set.mem_inter_iff]
  exact and_iff_left (fun j => ⟨x j, rfl⟩)

/-- For any `ℝ((t))`-definable `RV`-set `D`, the real Kummer image `kummerCoordRealImage N a D.carrier`
is the real locus `realDomain (kummerCoordDihedralObject N a D)`. -/
theorem kummerCoordRealImage_eq_realDomain {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    kummerCoordRealImage N a D.carrier = realDomain (kummerCoordDihedralObject N a D) := rfl

/-- For every `ℝ((t))`-definable `RV`-set `D`, its real Kummer image `g_{r_N}(D(puR)) ⊆ ℝ^n` is
real algebraically constructible. -/
theorem kummerCoordRealImage_isAlgConstructible {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    RealConstructible.IsAlgConstructible (kummerCoordRealImage N a D.carrier) :=
  realDomain_isAlgConstructible (kummerCoordDihedralObject N a D)

/-- **Remark 3.12 (computation of `Ξ(Θ([U])) = [g_r(U(puR))]`)**:
for every `RES` object `U` over `S = ℝ((t))` contained in a product of residue lines
`∏_j L_{a_j/N}`, choosing the positive real `N`-th root `r = rv(t^{1/N})` with `t^{1/N} ∈ puR`,
the image `Ξ(Θ([U]))` in `K RVar` equals the class of the real algebraically constructible set
`g_r(U(puR)) = g_r(U(puC)) ∩ ℝ^n ⊆ ℝ^n`.

How the Lean form compares to the paper:
* `K RVar` is presented as the quotient `KRVar = K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`, and the class of the
  real algebraically constructible subset `g_r(U(puR)) ⊆ ℝ^n` is `realConstructibleClass`;
* `g_r(U(puR))` is formalized by `kummerCoordRealImage N a U.obj.domain.carrier`, proved equal to
  the image of `U(puR)` under `kummerCoordPuREquivReal N a` in `kummerCoordRealImage_eq_image_puR`. -/
theorem Xi_Theta_frame {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hs : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
      realConstructibleClass (kummerCoordRealImage N a U.obj.domain.carrier)
        (kummerCoordRealImage_isAlgConstructible N a U.obj.domain) := by
  rw [Theta_frame_geometricValue U N a hs, Xi_geometricValue_eq_realConstructibleClass]
  rfl

/-- General-ambient form of `Xi_Theta_frame`: for any `PuiseuxAmbient A` and any `RES` object `U`
over `ℝ((t))` contained in `∏_j L_{a_j/N}`, `Ξ(ThetaAmbient A ([U]))` equals the class in `KRVar`
of the real locus of `ambientFramedObject A U N a`. -/
theorem Xi_ThetaAmbient_frame (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hs : U.obj.domain.carrier ⊆ valueLineProductSet (realLaurentKummerGround A) N a) :
    Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) =
      realConstructibleClass (realDomain (ambientFramedObject A U N a))
        (realDomain_isAlgConstructible (ambientFramedObject A U N a)) := by
  rw [ThetaAmbient_frame A U N a hs, Xi_geometricValue_eq_realConstructibleClass]

end MotivicMilnor.Section3
