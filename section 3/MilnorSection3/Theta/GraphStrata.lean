import MilnorSection3.Theta.ConstructibleClasses
import FubiniTheorems.Decomposition.DiagonalGeometricBijections
import FubiniTheorems.Decomposition.EquivariantGraphDecomposition
import FubiniTheorems.Decomposition.AffineBranchBaseCompatibility
import FubiniTheorems.Decomposition.ComplexOverlapAgreement
import FubiniTheorems.Decomposition.SchemeOverlapAgreement
import FubiniTheorems.Decomposition.EquivariantBranchGluing
import FubiniTheorems.Decomposition.InvariantBranchStratifications
import FubiniTheorems.Decomposition.InvariantGraphProjectionImages
import FubiniTheorems.Decomposition.GraphBranchEquivariance
import FubiniTheorems.Decomposition.FiniteCertifiedBranchPieces

/-!
# Section 3 · Dihedral graph stratifications and invariance of geometric values

Formalization of the invariance of `DihedralConstructible.geometricValue` under dihedral
constructible isomorphisms (`DihedralConstructible.geometricValue_iso`).

This establishes the well-definedness on isomorphism classes of the geometric realization map from
dihedral constructible sets to `K^{♭, δ̂} Var_ℝ` on the way to the homomorphism `Θ` of Section 3.3
of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

In the paper, Kummer coordinates give the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` of (3.6) (as in
[Forey–Yin, *Fubini*, Notation 7.3] and [HL, §4.3]): for `U ∈ RES` contained in a product of residue lines
`∏_j L_{a_j/N}`, `Θ([U])` is the class of the image `g_r(U(puC)) ⊆ ℂ^n` under the Kummer coordinates
for the positive root `r = rv(t^{1/N})` in `puR`, with `σ ∈ μ̂` acting by `x_j ↦ σ_N^{a_j} x_j` and `c`
by complex conjugation.

The proof reuses the nonequivariant algebraic graph decomposition
(`complex_constructible_bijection_algebraic_pieces`), stratifies the source and target projections
equivariantly under the finite dihedral group `δ_N` (`finite_invariant_branch_stratification`),
proves semilinear conjugation equivariance of the glued regular branch maps via conjugate complex
algebra structures and `complex_overlap_ring_agreement`, and compares the source and target sums
through the equivariant reduced fibre products (`DihedralVariety.commonImmersionObject` /
`certifiedCommonPiece`).

## Namespace conventions

* Semilinear overlap agreement, conjugate algebras, finite-level dihedral affine actions, and
  branch stratification lemmas live in `MotivicMilnor.Section3.Theta.GraphStrata`.
* The main invariance theorem `geometricValue_iso` lives in
  `MotivicMilnor.Section3.DihedralConstructible`.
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

namespace Theta.GraphStrata

/-! ### Conjugate complex algebras and semilinear branch overlap agreement -/

/-- Type copy of a commutative `ℂ`-algebra `A` intended to carry the conjugate scalar action
`z • a = (conj z) •_A a`. Kept opaque to typeclass search so the conjugate `Algebra ℂ` instance
cannot interfere with the original one. -/
def ConjAlg (A : Type) := A

section SemilinearOverlap

local instance conjAlgCommRing (A : Type) [CommRing A] : CommRing (ConjAlg A) :=
  inferInstanceAs (CommRing A)

local instance conjAlgAlgebra (A : Type) [CommRing A] [Algebra ℂ A] : Algebra ℂ (ConjAlg A) :=
  ((algebraMap ℂ A).comp Complex.conjAe.toRingHom).toAlgebra

private theorem conjAe_conjAe (z : ℂ) : Complex.conjAe (Complex.conjAe z) = z :=
  Complex.conj_conj z

private theorem conjAlg_algebraMap {A : Type} [CommRing A] [Algebra ℂ A] (z : ℂ) :
    algebraMap ℂ (ConjAlg A) z = algebraMap ℂ A (Complex.conjAe z) := rfl

private theorem conjAlg_finiteType {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] : Algebra.FiniteType ℂ (ConjAlg A) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ A).out
  let s' : Finset (ConjAlg A) := s
  refine ⟨⟨s', ?_⟩⟩
  apply le_antisymm le_top
  let T : Subalgebra ℂ (ConjAlg A) := Algebra.adjoin ℂ (s' : Set (ConjAlg A))
  let S' : Subalgebra ℂ A :=
    { carrier := {a : A | (a : ConjAlg A) ∈ T}
      mul_mem' := fun ha hb => T.mul_mem ha hb
      one_mem' := T.one_mem
      add_mem' := fun ha hb => T.add_mem ha hb
      zero_mem' := T.zero_mem
      algebraMap_mem' := fun z => by
        have h : algebraMap ℂ (ConjAlg A) (Complex.conjAe z) ∈ T :=
          T.algebraMap_mem (Complex.conjAe z)
        have heq : algebraMap ℂ (ConjAlg A) (Complex.conjAe z) = algebraMap ℂ A z := by
          rw [conjAlg_algebraMap, conjAe_conjAe]
        exact heq ▸ h }
  have hle : (⊤ : Subalgebra ℂ A) ≤ S' := by
    rw [← hs]
    exact Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin (s := (s' : Set (ConjAlg A))) hx)
  intro x _
  exact hle trivial

/-- Semilinear version of `complex_overlap_ring_agreement`: for conjugate-linear ring maps
`k : S →+* S` and `l : T →+* T`, point-level conjugate graph compatibility forces ring-level
agreement on every reduced ring `R`. -/
theorem semilinear_overlap_ring_agreement {S T A B : Type}
    [CommRing S] [CommRing T] [CommRing A] [CommRing B]
    [Algebra ℂ S] [Algebra ℂ T] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (f : S →ₐ[ℂ] A) (g : S →ₐ[ℂ] B) (a : T →ₐ[ℂ] A) (b : T →ₐ[ℂ] B)
    (k : S →+* S) (l : T →+* T)
    (hk : ∀ z : ℂ, k (algebraMap ℂ S z) = algebraMap ℂ S (Complex.conjAe z))
    (hl : ∀ z : ℂ, l (algebraMap ℂ T z) = algebraMap ℂ T (Complex.conjAe z))
    (hc : ∀ (φ : A →ₐ[ℂ] ℂ) (ψ : B →ₐ[ℂ] ℂ),
      Complex.conjAe.toRingHom.comp (φ.toRingHom.comp (f.toRingHom.comp k)) =
        ψ.toRingHom.comp g.toRingHom →
      Complex.conjAe.toRingHom.comp (φ.toRingHom.comp (a.toRingHom.comp l)) =
        ψ.toRingHom.comp b.toRingHom)
    {R : Type} [CommRing R] [IsReduced R] (u : A →+* R) (v : B →+* R)
    (he : u.comp (f.toRingHom.comp k) = v.comp g.toRingHom) :
    u.comp (a.toRingHom.comp l) = v.comp b.toRingHom := by
  have : Algebra.FiniteType ℂ (ConjAlg A) := conjAlg_finiteType
  let fk : S →ₐ[ℂ] ConjAlg A :=
    { toRingHom := f.toRingHom.comp k
      commutes' := fun z => by
        change f (k (algebraMap ℂ S z)) = algebraMap ℂ A (Complex.conjAe z)
        rw [hk z, f.commutes] }
  let al : T →ₐ[ℂ] ConjAlg A :=
    { toRingHom := a.toRingHom.comp l
      commutes' := fun z => by
        change a (l (algebraMap ℂ T z)) = algebraMap ℂ A (Complex.conjAe z)
        rw [hl z, a.commutes] }
  have hpoint (φ' : ConjAlg A →ₐ[ℂ] ℂ) (ψ : B →ₐ[ℂ] ℂ)
      (hfg : φ'.comp fk = ψ.comp g) : φ'.comp al = ψ.comp b := by
    let φ : A →ₐ[ℂ] ℂ :=
      { toRingHom := Complex.conjAe.toRingHom.comp φ'.toRingHom
        commutes' := fun z => by
          change Complex.conjAe (φ' (algebraMap ℂ A z)) = z
          have h1 : algebraMap ℂ A z = algebraMap ℂ (ConjAlg A) (Complex.conjAe z) := by
            rw [conjAlg_algebraMap, conjAe_conjAe]
          rw [h1, φ'.commutes]
          change Complex.conjAe (Complex.conjAe z) = z
          exact conjAe_conjAe z }
    have hφ_cancel : Complex.conjAe.toRingHom.comp φ.toRingHom = φ'.toRingHom := by
      ext x
      exact Complex.conj_conj (φ' x)
    have hin : Complex.conjAe.toRingHom.comp (φ.toRingHom.comp (f.toRingHom.comp k)) =
        ψ.toRingHom.comp g.toRingHom := by
      rw [← RingHom.comp_assoc, hφ_cancel]
      exact congrArg AlgHom.toRingHom hfg
    have hout := hc φ ψ hin
    rw [← RingHom.comp_assoc, hφ_cancel] at hout
    exact AlgHom.toRingHom_injective hout
  exact complex_overlap_ring_agreement fk g al b hpoint u v he

end SemilinearOverlap

theorem specRingHom_comp {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    (f : S →+* A) (k : R →+* S) :
    Spec.map (CommRingCat.ofHom (f.comp k)) =
      Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom k) := by
  change Spec.map (CommRingCat.ofHom k ≫ CommRingCat.ofHom f) = _
  exact Spec.map_comp _ _

/-- Scheme-level semilinear overlap agreement on any reduced scheme `X`. -/
theorem scheme_semilinear_overlap_agreement {S T A B : Type}
    [CommRing S] [CommRing T] [CommRing A] [CommRing B]
    [Algebra ℂ S] [Algebra ℂ T] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (f : S →ₐ[ℂ] A) (g : S →ₐ[ℂ] B) (a : T →ₐ[ℂ] A) (b : T →ₐ[ℂ] B)
    (k : S →+* S) (l : T →+* T)
    (hk : ∀ z : ℂ, k (algebraMap ℂ S z) = algebraMap ℂ S (Complex.conjAe z))
    (hl : ∀ z : ℂ, l (algebraMap ℂ T z) = algebraMap ℂ T (Complex.conjAe z))
    (hc : ∀ (φ : A →ₐ[ℂ] ℂ) (ψ : B →ₐ[ℂ] ℂ),
      Complex.conjAe.toRingHom.comp (φ.toRingHom.comp (f.toRingHom.comp k)) =
        ψ.toRingHom.comp g.toRingHom →
      Complex.conjAe.toRingHom.comp (φ.toRingHom.comp (a.toRingHom.comp l)) =
        ψ.toRingHom.comp b.toRingHom)
    {X : Scheme} [AlgebraicGeometry.IsReduced X]
    (u : X ⟶ Spec (.of A)) (v : X ⟶ Spec (.of B))
    (he : u ≫ Spec.map (CommRingCat.ofHom (f.toRingHom.comp k)) =
      v ≫ Spec.map (CommRingCat.ofHom g.toRingHom)) :
    u ≫ Spec.map (CommRingCat.ofHom (a.toRingHom.comp l)) =
      v ≫ Spec.map (CommRingCat.ofHom b.toRingHom) := by
  apply schemeAffinePullback_injective
  rw [schemeAffinePullback_comp, schemeAffinePullback_comp]
  have hi := congrArg schemeAffinePullback he
  rw [schemeAffinePullback_comp, schemeAffinePullback_comp] at hi
  exact semilinear_overlap_ring_agreement f g a b k l hk hl hc
    (schemeAffinePullback u) (schemeAffinePullback v) hi

/-- Semilinear equivariance for a regular map `F` glued from affine branch certificates: if `s`
intertwines `base` with a conjugate-linear `k : S →+* S` and complex graph points satisfy the
conjugate compatibility condition, then `s` intertwines `F` with `l : T →+* T`. -/
theorem affineBranchCertificate_semilinear_equivariant {S T J : Type}
    [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra ℂ (A j)] [∀ j, Algebra.FiniteType ℂ (A j)]
    {f : ∀ j, S →ₐ[ℂ] A j} {a : ∀ j, T →ₐ[ℂ] A j}
    {X : Scheme} [AlgebraicGeometry.IsReduced X]
    {base : X ⟶ Spec (.of S)} {F : X ⟶ Spec (.of T)}
    (c : AffineBranchCertificate A f a base F)
    (s : X ⟶ X) (k : S →+* S) (l : T →+* T)
    (hk : ∀ z : ℂ, k (algebraMap ℂ S z) = algebraMap ℂ S (Complex.conjAe z))
    (hl : ∀ z : ℂ, l (algebraMap ℂ T z) = algebraMap ℂ T (Complex.conjAe z))
    (hs : s ≫ base = base ≫ Spec.map (CommRingCat.ofHom k))
    (hc : ∀ i j (φ : A i →ₐ[ℂ] ℂ) (ψ : A j →ₐ[ℂ] ℂ),
      Complex.conjAe.toRingHom.comp (φ.toRingHom.comp ((f i).toRingHom.comp k)) =
        ψ.toRingHom.comp (f j).toRingHom →
      Complex.conjAe.toRingHom.comp (φ.toRingHom.comp ((a i).toRingHom.comp l)) =
        ψ.toRingHom.comp (a j).toRingHom) :
    s ≫ F = F ≫ Spec.map (CommRingCat.ofHom l) := by
  apply c.cover.hom_ext
  intro i
  let V : (c.cover.X i).OpenCover := c.cover.pullback₁ (c.cover.f i ≫ s)
  apply V.hom_ext
  intro j
  let p := V.f j
  let q := c.cover.pullbackHom (c.cover.f i ≫ s) j
  have : AlgebraicGeometry.IsReduced (c.cover.X i) := isReduced_of_isOpenImmersion (c.cover.f i)
  have : AlgebraicGeometry.IsReduced (V.X j) := isReduced_of_isOpenImmersion p
  have hpb : p ≫ (c.cover.f i ≫ s) = q ≫ c.cover.f j :=
    (c.cover.pullbackHom_map (c.cover.f i ≫ s) j).symm
  have hi : (p ≫ c.lift i) ≫ Spec.map (CommRingCat.ofHom ((f (c.index i)).toRingHom.comp k)) =
      (q ≫ c.lift j) ≫ Spec.map (CommRingCat.ofHom (f (c.index j)).toRingHom) := by
    rw [specRingHom_comp]
    calc
      (p ≫ c.lift i) ≫ (Spec.map (CommRingCat.ofHom (f (c.index i)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom k))
          = p ≫ ((c.lift i ≫ Spec.map (CommRingCat.ofHom (f (c.index i)).toRingHom)) ≫
              Spec.map (CommRingCat.ofHom k)) := by simp only [Category.assoc]
      _ = p ≫ ((c.cover.f i ≫ base) ≫ Spec.map (CommRingCat.ofHom k)) := by rw [c.input_fac i]
      _ = p ≫ (c.cover.f i ≫ (s ≫ base)) := by rw [Category.assoc, ← hs]
      _ = (p ≫ (c.cover.f i ≫ s)) ≫ base := by simp only [Category.assoc]
      _ = (q ≫ c.cover.f j) ≫ base := congrArg (fun b => b ≫ base) hpb
      _ = (q ≫ c.lift j) ≫ Spec.map (CommRingCat.ofHom (f (c.index j)).toRingHom) := by
            rw [Category.assoc, ← c.input_fac j, ← Category.assoc]
  have he := scheme_semilinear_overlap_agreement (f (c.index i)) (f (c.index j))
    (a (c.index i)) (a (c.index j)) k l hk hl (hc (c.index i) (c.index j))
    (p ≫ c.lift i) (q ≫ c.lift j) hi
  rw [specRingHom_comp] at he
  calc
    p ≫ (c.cover.f i ≫ (s ≫ F)) = (p ≫ (c.cover.f i ≫ s)) ≫ F := by simp only [Category.assoc]
    _ = (q ≫ c.cover.f j) ≫ F := congrArg (fun b => b ≫ F) hpb
    _ = (q ≫ c.lift j) ≫ Spec.map (CommRingCat.ofHom (a (c.index j)).toRingHom) := by
          rw [Category.assoc, ← c.output_fac j, ← Category.assoc]
    _ = (p ≫ c.lift i) ≫ (Spec.map (CommRingCat.ofHom (a (c.index i)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom l)) := he.symm
    _ = p ≫ ((c.lift i ≫ Spec.map (CommRingCat.ofHom (a (c.index i)).toRingHom)) ≫
          Spec.map (CommRingCat.ofHom l)) := by simp only [Category.assoc]
    _ = p ≫ ((c.cover.f i ≫ F) ≫ Spec.map (CommRingCat.ofHom l)) := by rw [c.output_fac i]
    _ = p ≫ (c.cover.f i ≫ (F ≫ Spec.map (CommRingCat.ofHom l))) := by simp only [Category.assoc]

/-- Point-level conjugate compatibility for the basic constructible graph pieces of a conjugation-
invariant functional complex graph `G`. -/
theorem graph_branches_conj_compatible {n m : ℕ} {J : Type}
    (D : J → PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) ℂ))
    (G : Set (Fin n ⊕ Fin m → ℂ))
    (hD : ∀ j v, complexTupleSpectrumPoint v ∈ (D j).toSet → v ∈ G)
    (hu : ∀ (x : Fin n → ℂ) (y z : Fin m → ℂ),
      Sum.elim x y ∈ G → Sum.elim x z ∈ G → y = z)
    (hConj : ∀ (x : Fin n → ℂ) (y : Fin m → ℂ),
      Sum.elim (tupleConj x) (tupleConj y) ∈ G ↔ Sum.elim x y ∈ G) :
    ∀ i j (φ : BasicConstructibleCoordinateRing (D i) →ₐ[ℂ] ℂ)
      (ψ : BasicConstructibleCoordinateRing (D j) →ₐ[ℂ] ℂ),
      Complex.conjAe.toRingHom.comp
          (φ.toRingHom.comp ((basicGraphLeft (D i)).toRingHom.comp
            (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n))) =
        ψ.toRingHom.comp (basicGraphLeft (D j)).toRingHom →
      Complex.conjAe.toRingHom.comp
          (φ.toRingHom.comp ((basicGraphRight (D i)).toRingHom.comp
            (DihedralVariety.DihedralLinearIdeal.affineConjRingHom m))) =
        ψ.toRingHom.comp (basicGraphRight (D j)).toRingHom := by
  intro i j φ ψ he
  have hi := (hConj _ _).mpr (hD i _ (basicGraphPoint_mem (D i) φ))
  have hj := hD j _ (basicGraphPoint_mem (D j) ψ)
  have hx : tupleConj (fun t => φ (basicGraphLeft (D i) (MvPolynomial.X t))) =
      fun t => ψ (basicGraphLeft (D j) (MvPolynomial.X t)) := by
    funext t
    have ht := RingHom.congr_fun he (MvPolynomial.X t)
    change Complex.conjAe (φ (basicGraphLeft (D i)
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.X t)))) =
      ψ (basicGraphLeft (D j) (MvPolynomial.X t)) at ht
    rwa [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X] at ht
  rw [hx] at hi
  have hy := hu _ _ _ hi hj
  apply MvPolynomial.ringHom_ext
  · intro z
    change Complex.conjAe (φ (basicGraphRight (D i)
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom m (MvPolynomial.C z)))) =
      ψ (basicGraphRight (D j) (MvPolynomial.C z))
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
    change Complex.conjAe (φ (basicGraphRight (D i) (algebraMap ℂ _ (Complex.conjAe z)))) =
      ψ (basicGraphRight (D j) (algebraMap ℂ _ z))
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact Complex.conj_conj z
  · intro t
    change Complex.conjAe (φ (basicGraphRight (D i)
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom m (MvPolynomial.X t)))) =
      ψ (basicGraphRight (D j) (MvPolynomial.X t))
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]
    exact congrFun hy t

/-! ### Finite-level dihedral actions on affine space and graph projection invariance -/

/-- The canonical affine conjugation automorphism typed directly in
`Aut (Spec (.of (MvPolynomial (Fin n) ℂ)))`. -/
private def affineSigmaAut (n : ℕ) : Aut (Spec (.of (MvPolynomial (Fin n) ℂ))) :=
  (RealStructure.affine n).sigma

private theorem affineSigmaAut_sq (n : ℕ) : affineSigmaAut n * affineSigmaAut n = 1 :=
  (RealStructure.affine n).sq

private theorem affineSigmaAut_inv (n : ℕ) : (affineSigmaAut n)⁻¹ = affineSigmaAut n :=
  (RealStructure.affine n).sigma_inv

private theorem affineConjRingHom_comp_polynomialDiagonalAction {n : ℕ} (N : ℕ+)
    (w : Fin n → ℤ) (ζ : rootsOfUnity (N : ℕ) ℂ) :
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n).comp
        (((finiteDiagonalAlgebraAction N w ζ).toRingHom).comp
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)) =
      (finiteDiagonalAlgebraAction N w ζ⁻¹).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (polynomialDiagonalAction w ζ.val
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.C z))) =
      polynomialDiagonalAction w (ζ⁻¹).val (MvPolynomial.C z)
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (polynomialDiagonalAction w ζ.val (algebraMap ℂ _ (Complex.conjAe z))) =
      polynomialDiagonalAction w (ζ⁻¹).val (algebraMap ℂ _ z)
    rw [AlgHom.commutes, AlgHom.commutes]
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (MvPolynomial.C (Complex.conjAe z)) = MvPolynomial.C z
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C, conjAe_conjAe]
  · intro i
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (polynomialDiagonalAction w ζ.val
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.X i))) =
      polynomialDiagonalAction w (ζ⁻¹).val (MvPolynomial.X i)
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]
    change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
        (MvPolynomial.aeval (fun j => MvPolynomial.C ((ζ.val ^ w j : ℂˣ) : ℂ) * MvPolynomial.X j)
          (MvPolynomial.X i)) =
      MvPolynomial.aeval (fun j => MvPolynomial.C (((ζ⁻¹).val ^ w j : ℂˣ) : ℂ) * MvPolynomial.X j)
        (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]
    congr 2
    have h := RealCharacterBasis.conjAe_inv_zpow_rootOfUnity N ζ⁻¹ (w i)
    simpa only [inv_inv] using h

private theorem affineSigmaAut_inversion {n : ℕ} (N : ℕ+) (w : Fin n → ℤ)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    affineSigmaAut n * algebraSpecAction (finiteDiagonalAlgebraAction N w) ζ * affineSigmaAut n =
      algebraSpecAction (finiteDiagonalAlgebraAction N w) ζ⁻¹ := by
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  change (affineSigmaAut n).asIso.hom ≫
      (algebraSpecAction (finiteDiagonalAlgebraAction N w) ζ).asIso.hom ≫
      (affineSigmaAut n).asIso.hom =
    (algebraSpecAction (finiteDiagonalAlgebraAction N w) ζ⁻¹).asIso.hom
  rw [algebraSpecAction_hom, algebraSpecAction_hom]
  change (RealStructure.affine n).sigma.asIso.hom ≫
      Spec.map (CommRingCat.ofHom (finiteDiagonalAlgebraAction N w ζ⁻¹).toRingHom) ≫
      (RealStructure.affine n).sigma.asIso.hom =
    Spec.map (CommRingCat.ofHom (finiteDiagonalAlgebraAction N w (ζ⁻¹)⁻¹).toRingHom)
  rw [RealStructure.affine_sigma_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact affineConjRingHom_comp_polynomialDiagonalAction N w ζ⁻¹

private theorem liftDeltaNAction_compat {S : Scheme.{0}} (N : ℕ+)
    (ρRot : rootsOfUnity (N : ℕ) ℂ →* Aut S) (σ : Aut S) (hσ : σ * σ = 1)
    (hInv : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, σ * ρRot ζ * σ = ρRot ζ⁻¹)
    (g : ℂ ≃ₐ[ℝ] ℂ) :
    ρRot.comp (galComplexInvAction (rootsOfUnity (N : ℕ) ℂ) g).toMonoidHom =
      (MulAut.conj (DihedralVariety.DihedralObject.galComplexInvolutionAction σ hσ g)).toMonoidHom.comp
        ρRot := by
  apply MonoidHom.ext
  intro ζ
  rcases Dihedral.galComplex_eq_one_or_conj g with rfl | rfl
  · simp
  · have hσinv : σ⁻¹ = σ := by
      apply mul_left_cancel (a := σ)
      rw [mul_inv_cancel, hσ]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, galComplexInvAction_conjAe,
      Dihedral.commGroupInvAut_apply,
      DihedralVariety.DihedralObject.galComplexInvolutionAction_conjAe, MulAut.conj_apply,
      hσinv]
    exact (hInv ζ).symm

private def liftDeltaNAction {S : Scheme.{0}} (N : ℕ+)
    (ρRot : rootsOfUnity (N : ℕ) ℂ →* Aut S) (σ : Aut S) (hσ : σ * σ = 1)
    (hInv : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, σ * ρRot ζ * σ = ρRot ζ⁻¹) :
    deltaN N →* Aut S :=
  SemidirectProduct.lift ρRot
    (DihedralVariety.DihedralObject.galComplexInvolutionAction σ hσ)
    (liftDeltaNAction_compat N ρRot σ hσ hInv)

private theorem liftDeltaNAction_inl {S : Scheme.{0}} (N : ℕ+)
    (ρRot : rootsOfUnity (N : ℕ) ℂ →* Aut S) (σ : Aut S) (hσ : σ * σ = 1)
    (hInv : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, σ * ρRot ζ * σ = ρRot ζ⁻¹)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    liftDeltaNAction N ρRot σ hσ hInv (deltaNInl N ζ) = ρRot ζ :=
  SemidirectProduct.lift_inl ρRot
    (DihedralVariety.DihedralObject.galComplexInvolutionAction σ hσ)
    (liftDeltaNAction_compat N ρRot σ hσ hInv) ζ

private theorem liftDeltaNAction_conj {S : Scheme.{0}} (N : ℕ+)
    (ρRot : rootsOfUnity (N : ℕ) ℂ →* Aut S) (σ : Aut S) (hσ : σ * σ = 1)
    (hInv : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, σ * ρRot ζ * σ = ρRot ζ⁻¹) :
    liftDeltaNAction N ρRot σ hσ hInv (deltaNConj N) = σ := by
  have hr := SemidirectProduct.lift_inr ρRot
    (DihedralVariety.DihedralObject.galComplexInvolutionAction σ hσ)
    (liftDeltaNAction_compat N ρRot σ hσ hInv) Complex.conjAe
  rw [DihedralVariety.DihedralObject.galComplexInvolutionAction_conjAe] at hr
  exact hr

/-- The finite dihedral group `δ_N` acting on `Spec ℂ[x₁, …, xₙ]` by diagonal polynomial weights `w`
on `μ_N` and `RealStructure.affine n` on `c`. -/
def deltaNAffineAction {n : ℕ} (N : ℕ+) (w : Fin n → ℤ) :
    deltaN N →* Aut (Spec (.of (MvPolynomial (Fin n) ℂ))) :=
  liftDeltaNAction N (algebraSpecAction (finiteDiagonalAlgebraAction N w))
    (affineSigmaAut n) (affineSigmaAut_sq n) (affineSigmaAut_inversion N w)

@[simp]
theorem deltaNAffineAction_inl {n : ℕ} (N : ℕ+) (w : Fin n → ℤ) (ζ : rootsOfUnity (N : ℕ) ℂ) :
    deltaNAffineAction N w (deltaNInl N ζ) = algebraSpecAction (finiteDiagonalAlgebraAction N w) ζ :=
  liftDeltaNAction_inl N _ _ _ _ ζ

@[simp]
theorem deltaNAffineAction_conj {n : ℕ} (N : ℕ+) (w : Fin n → ℤ) :
    deltaNAffineAction N w (deltaNConj N) = (RealStructure.affine n).sigma :=
  liftDeltaNAction_conj N _ _ _ _

/-- At a common denominator `q_i = a_i / N`, the `δ̂`-action on `diagonalObject q` factors through
`deltaHatProj N` via `deltaNAffineAction N (-a)`. -/
theorem diagonalObject_action_common_level {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    (DihedralVariety.diagonalObject (fun i => (a i : ℚ) / (N : ℕ))).action =
      (deltaNAffineAction N (fun i => -a i)).comp (deltaHatProj N) := by
  apply MonoidHom.ext
  intro g
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · have h1 : (DihedralVariety.diagonalObject (fun i => (a i : ℚ) / (N : ℕ))).action (deltaHatInl η) =
        (rationalAffineObject (fun i => (a i : ℚ) / (N : ℕ))).action η :=
      DihedralVariety.Object.action_inl _ η
    have h2 : (rationalAffineObject (fun i => (a i : ℚ) / (N : ℕ))).action η =
        algebraSpecAction (finiteDiagonalAlgebraAction N (fun i => -a i))
          (finiteRootProjection N η) :=
      congrArg (fun φ => φ η) (rationalAffineObject_common_level N a)
    have h3 : ((deltaNAffineAction N (fun i => -a i)).comp (deltaHatProj N)) (deltaHatInl η) =
        algebraSpecAction (finiteDiagonalAlgebraAction N (fun i => -a i))
          (finiteRootProjection N η) := by
      change deltaNAffineAction N (fun i => -a i) (deltaHatProj N (deltaHatInl η)) = _
      rw [deltaHatProj_inl, DihedralVariety.DihedralObject.muHatProj_eq_finiteRootProjection,
        deltaNAffineAction_inl]
    exact h1.trans (h2.trans h3.symm)
  · apply Aut.ext
    apply CategoryTheory.Iso.ext
    have hrot : ((DihedralVariety.diagonalObject (fun i => (a i : ℚ) / (N : ℕ))).action
        (deltaHatInl η)).asIso.hom =
        (algebraSpecAction (finiteDiagonalAlgebraAction N (fun i => -a i))
          (finiteRootProjection N η)).asIso.hom := by
      rw [DihedralVariety.Object.action_inl]
      exact congrArg (fun φ => (φ η).asIso.hom) (rationalAffineObject_common_level N a)
    have hconj : ((DihedralVariety.diagonalObject (fun i => (a i : ℚ) / (N : ℕ))).action
        deltaHatConj).asIso.hom = (RealStructure.affine n).sigma.asIso.hom := by
      rw [DihedralVariety.Object.action_conj]
      rfl
    have hR : (((deltaNAffineAction N (fun i => -a i)).comp (deltaHatProj N))
        (deltaHatInl η * deltaHatConj)).asIso.hom =
        (RealStructure.affine n).sigma.asIso.hom ≫
          (algebraSpecAction (finiteDiagonalAlgebraAction N (fun i => -a i))
            (finiteRootProjection N η)).asIso.hom := by
      change (deltaNAffineAction N (fun i => -a i)
          (deltaHatProj N (deltaHatInl η * deltaHatConj))).asIso.hom = _
      rw [map_mul, deltaHatProj_inl, deltaHatProj_conj,
        DihedralVariety.DihedralObject.muHatProj_eq_finiteRootProjection,
        map_mul, deltaNAffineAction_inl, deltaNAffineAction_conj]
      rfl
    have hL : ((DihedralVariety.diagonalObject (fun i => (a i : ℚ) / (N : ℕ))).action
        (deltaHatInl η * deltaHatConj)).asIso.hom =
        (RealStructure.affine n).sigma.asIso.hom ≫
          (algebraSpecAction (finiteDiagonalAlgebraAction N (fun i => -a i))
            (finiteRootProjection N η)).asIso.hom := by
      rw [map_mul]
      change ((DihedralVariety.diagonalObject _).action deltaHatConj).asIso.hom ≫
          ((DihedralVariety.diagonalObject _).action (deltaHatInl η)).asIso.hom = _
      rw [hconj, hrot]
    exact hL.trans hR.symm

/-- Conjugation invariance of `complexEquivGraph e` deduced from conjugation invariance of
`framedEquivGraph`. -/
theorem complexEquivGraph_conj_invariant {n m : ℕ}
    {D : Set (Fin n → ℂ)} {E : Set (Fin m → ℂ)} (e : D ≃ E)
    (hG : ConjInvariant (framedEquivGraph D E e)) :
    ∀ (x : Fin n → ℂ) (y : Fin m → ℂ),
      Sum.elim (tupleConj x) (tupleConj y) ∈ complexEquivGraph e ↔
        Sum.elim x y ∈ complexEquivGraph e := by
  intro x y
  have h := hG (Fin.append x y)
  rw [tupleConj_append] at h
  simpa only [framedEquivGraph, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right,
    complexEquivGraph_pair] using h

/-- Full `δ_N`-invariance of the source graph-projection union `⋃ j, range (Spec.map (basicGraphLeft (D j)))`. -/
theorem basicGraphLeft_image_dihedral_invariant {n m : ℕ} {J : Type} [Fintype J]
    (D : J → PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) ℂ))
    [∀ j, IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphLeft (D j)).toRingHom))]
    (G : Set (Fin n ⊕ Fin m → ℂ))
    (hG : ∀ v, v ∈ G ↔ ∃ j, complexTupleSpectrumPoint v ∈ (D j).toSet)
    (N : ℕ+) (w : Fin n → ℤ) (v : Fin m → ℤ)
    (hRot : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) x y,
      Sum.elim (weightedAction w ζ.val x) (weightedAction v ζ.val y) ∈ G ↔ Sum.elim x y ∈ G)
    (hConj : ∀ (x : Fin n → ℂ) (y : Fin m → ℂ),
      Sum.elim (tupleConj x) (tupleConj y) ∈ G ↔ Sum.elim x y ∈ G) :
    ∀ g x, schemePointAction (deltaNAffineAction N w) g x ∈
        (⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphLeft (D j)).toRingHom))) ↔
      x ∈ ⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphLeft (D j)).toRingHom)) := by
  let U := ⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphLeft (D j)).toRingHom))
  have hU : IsConstructible U := IsConstructible.iUnion (fun j =>
    locallyClosed_constructible_of_noetherian (Scheme.Hom.isLocallyClosed_range _))
  have hUrot := basicGraphLeft_image_invariant D G hG N w v hRot
  have hUconj : ∀ x, (RealStructure.affine n).sigma.asIso.hom x ∈ U ↔ x ∈ U := by
    apply Theta.ConstructibleClasses.constructible_conj_invariant_of_complex_points U hU
    intro x
    have h1 : complexTupleSpectrumPoint (tupleConj x) =
        complexAlgebraPoint (MvPolynomial.aeval (tupleConj x)) := by
      simpa only [MvPolynomial.aeval_X] using
        complexTupleSpectrumPoint_algHom (MvPolynomial.aeval (tupleConj x))
    have h2 : complexTupleSpectrumPoint x = complexAlgebraPoint (MvPolynomial.aeval x) := by
      simpa only [MvPolynomial.aeval_X] using
        complexTupleSpectrumPoint_algHom (MvPolynomial.aeval x)
    rw [h1, h2, basicGraphLeft_complex_image_iff D G hG, basicGraphLeft_complex_image_iff D G hG]
    simp only [MvPolynomial.aeval_X]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨tupleConj y, ?_⟩
      exact (hConj x (tupleConj y)).mp (by simpa only [tupleConj_conj] using hy)
    · rintro ⟨y, hy⟩
      exact ⟨tupleConj y, (hConj x y).mpr hy⟩
  intro g x
  rcases DihedralVariety.DihedralObject.deltaN_eq_inl_or_inl_mul_conj N g with
      ⟨ζ, rfl⟩ | ⟨ζ, rfl⟩
  · simpa only [schemePointAction, deltaNAffineAction_inl] using hUrot ζ x
  · rw [schemePointAction_mul, schemePointAction, deltaNAffineAction_inl,
      schemePointAction, deltaNAffineAction_conj]
    exact (hUrot ζ ((RealStructure.affine n).sigma.asIso.hom x)).trans (hUconj x)

/-- Full `δ_N`-invariance of the target graph-projection union `⋃ j, range (Spec.map (basicGraphRight (D j)))`. -/
theorem basicGraphRight_image_dihedral_invariant {n m : ℕ} {J : Type} [Fintype J]
    (D : J → PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n ⊕ Fin m) ℂ))
    [∀ j, IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphRight (D j)).toRingHom))]
    (G : Set (Fin n ⊕ Fin m → ℂ))
    (hG : ∀ v, v ∈ G ↔ ∃ j, complexTupleSpectrumPoint v ∈ (D j).toSet)
    (N : ℕ+) (w : Fin n → ℤ) (v : Fin m → ℤ)
    (hRot : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) x y,
      Sum.elim (weightedAction w ζ.val x) (weightedAction v ζ.val y) ∈ G ↔ Sum.elim x y ∈ G)
    (hConj : ∀ (x : Fin n → ℂ) (y : Fin m → ℂ),
      Sum.elim (tupleConj x) (tupleConj y) ∈ G ↔ Sum.elim x y ∈ G) :
    ∀ g x, schemePointAction (deltaNAffineAction N v) g x ∈
        (⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphRight (D j)).toRingHom))) ↔
      x ∈ ⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphRight (D j)).toRingHom)) := by
  let U := ⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphRight (D j)).toRingHom))
  have hU : IsConstructible U := IsConstructible.iUnion (fun j =>
    locallyClosed_constructible_of_noetherian (Scheme.Hom.isLocallyClosed_range _))
  have hUrot := basicGraphRight_image_invariant D G hG N w v hRot
  have hUconj : ∀ x, (RealStructure.affine m).sigma.asIso.hom x ∈ U ↔ x ∈ U := by
    apply Theta.ConstructibleClasses.constructible_conj_invariant_of_complex_points U hU
    intro y
    have h1 : complexTupleSpectrumPoint (tupleConj y) =
        complexAlgebraPoint (MvPolynomial.aeval (tupleConj y)) := by
      simpa only [MvPolynomial.aeval_X] using
        complexTupleSpectrumPoint_algHom (MvPolynomial.aeval (tupleConj y))
    have h2 : complexTupleSpectrumPoint y = complexAlgebraPoint (MvPolynomial.aeval y) := by
      simpa only [MvPolynomial.aeval_X] using
        complexTupleSpectrumPoint_algHom (MvPolynomial.aeval y)
    rw [h1, h2, basicGraphRight_complex_image_iff D G hG, basicGraphRight_complex_image_iff D G hG]
    simp only [MvPolynomial.aeval_X]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨tupleConj x, ?_⟩
      exact (hConj (tupleConj x) y).mp (by simpa only [tupleConj_conj] using hx)
    · rintro ⟨x, hx⟩
      exact ⟨tupleConj x, (hConj x y).mpr hx⟩
  intro g x
  rcases DihedralVariety.DihedralObject.deltaN_eq_inl_or_inl_mul_conj N g with
      ⟨ζ, rfl⟩ | ⟨ζ, rfl⟩
  · simpa only [schemePointAction, deltaNAffineAction_inl] using hUrot ζ x
  · rw [schemePointAction_mul, schemePointAction, deltaNAffineAction_inl,
      schemePointAction, deltaNAffineAction_conj]
    exact (hUrot ζ ((RealStructure.affine m).sigma.asIso.hom x)).trans (hUconj x)

/-- Transport a dihedral `ImmersedPresentation` along an equality of rational weight tuples. -/
def changeDiagonalPresentationWeights {n : ℕ} {q r : Fin n → ℚ}
    {D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))}
    (c : DihedralVariety.ImmersedPresentation (DihedralVariety.diagonalObject q) D) (he : q = r) :
    DihedralVariety.ImmersedPresentation (DihedralVariety.diagonalObject r) D :=
  he ▸ c

theorem changeDiagonalPresentationWeights_value {n : ℕ} {q r : Fin n → ℚ}
    {D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))}
    (c : DihedralVariety.ImmersedPresentation (DihedralVariety.diagonalObject q) D) (he : q = r) :
    (changeDiagonalPresentationWeights c he).value = c.value := by
  subst r
  rfl

theorem geometricValue_of_presentation (X : DihedralConstructible.Object)
    {q : Fin X.rot.arity → ℚ} (hq : X.rot.weights = q)
    (c : DihedralVariety.ImmersedPresentation (DihedralVariety.diagonalObject q)
      (complexSpectrumExtension X.rot.domain X.rot.definable)) :
    DihedralConstructible.geometricValue X = c.value :=
  (DihedralVariety.constructibleClass_eq_presentation _ _ _ _
      (changeDiagonalPresentationWeights c hq.symm)).trans
    (changeDiagonalPresentationWeights_value c hq.symm)

/-- Invariance of `DihedralConstructible.geometricValue` under an isomorphism at a fixed common
denominator level `N`. -/
theorem geometricValue_iso_at_level
    (X Y : DihedralConstructible.Object) (e : DihedralConstructible.Iso X Y)
    (N : ℕ+) (a : Fin X.rot.arity → ℤ) (b : Fin Y.rot.arity → ℤ)
    (hqX : X.rot.weights = fun i => (a i : ℚ) / (N : ℕ))
    (hqY : Y.rot.weights = fun j => (b j : ℚ) / (N : ℕ))
    (hG : FiniteInvariant N (Fin.append a b)
      (framedEquivGraph X.rot.domain Y.rot.domain e.rot.equiv)) :
    DihedralConstructible.geometricValue X = DihedralConstructible.geometricValue Y := by
  have : ∀ (D : PrimeSpectrum.BasicConstructibleSetData
      (MvPolynomial (Fin X.rot.arity ⊕ Fin Y.rot.arity) ℂ)),
      _root_.IsReduced (BasicConstructibleCoordinateRing D) :=
    fun D => basicConstructibleCoordinate_reduced D
  have : ∀ (D : PrimeSpectrum.BasicConstructibleSetData
      (MvPolynomial (Fin X.rot.arity ⊕ Fin Y.rot.arity) ℂ)),
      Algebra.FiniteType ℂ (BasicConstructibleCoordinateRing D) :=
    fun D => basicConstructibleCoordinate_finiteType D
  let G := complexEquivGraph e.rot.equiv
  have hGdef := complexEquivGraph_definable e.rot.equiv e.rot.graph_definable
  have hu := complexEquivGraph_forward_unique e.rot.equiv
  have hv := complexEquivGraph_inverse_unique e.rot.equiv
  have hRot := complexEquivGraph_finite_invariant e.rot.equiv N a b hG
  have hConj := complexEquivGraph_conj_invariant e.rot.equiv e.realGraph
  obtain ⟨J, hJ, D, hImm, _, hD, hpart⟩ :=
    complex_constructible_bijection_algebraic_pieces G hGdef hu hv
  let _ := hJ
  have (j : J) : IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphLeft (D j)).toRingHom)) :=
    (hImm j).1
  have (j : J) : IsImmersion (Spec.map (CommRingCat.ofHom (basicGraphRight (D j)).toRingHom)) :=
    (hImm j).2
  have hcover (z : Fin X.rot.arity ⊕ Fin Y.rot.arity → ℂ) :
      z ∈ G ↔ ∃ j, complexTupleSpectrumPoint z ∈ (D j).toSet :=
    ⟨fun hz => ((hpart z).mp hz).exists, fun ⟨j, hj⟩ => hD j z hj⟩
  have hc := graph_branches_complex_compatible D G hD hu
  have hd := graph_branches_inverse_complex_compatible D G hD hv
  let qX : Fin X.rot.arity → ℚ := fun i => (a i : ℚ) / (N : ℕ)
  let qY : Fin Y.rot.arity → ℚ := fun j => (b j : ℚ) / (N : ℕ)
  obtain ⟨c, σ, hσ⟩ := finite_invariant_branch_stratification hc
    (deltaNAffineAction N (fun i => -a i))
    (basicGraphLeft_image_dihedral_invariant D G hcover N (fun i => -a i) (fun j => -b j) hRot hConj)
  obtain ⟨d, τ, hτ⟩ := finite_invariant_branch_stratification hd
    (deltaNAffineAction N (fun j => -b j))
    (basicGraphRight_image_dihedral_invariant D G hcover N (fun i => -a i) (fun j => -b j) hRot hConj)
  have hRangeInv_c (i : c.index) :
      (DihedralVariety.diagonalObject qX).Invariant (Set.range (c.base i)) := by
    intro g x
    rw [diagonalObject_action_common_level N a]
    have hstep (k : deltaN N) (z : PrimeSpectrum (MvPolynomial (Fin X.rot.arity) ℂ)) :
        z ∈ Set.range (c.base i) →
          schemePointAction (deltaNAffineAction N (fun i => -a i)) k z ∈ Set.range (c.base i) := by
      rintro ⟨y, rfl⟩
      refine ⟨schemePointAction (σ i) k y, ?_⟩
      exact congrArg (fun m => m y) (hσ i k)
    constructor
    · intro hx
      have h := hstep (deltaHatProj N g)⁻¹ _ hx
      have he : schemePointAction (deltaNAffineAction N (fun i => -a i)) (deltaHatProj N g)⁻¹
          (schemePointAction (deltaNAffineAction N (fun i => -a i)) (deltaHatProj N g) x) = x := by
        rw [← schemePointAction_mul, inv_mul_cancel, schemePointAction_one]
      exact he ▸ h
    · exact hstep (deltaHatProj N g) x
  have hRangeInv_d (j : d.index) :
      (DihedralVariety.diagonalObject qY).Invariant (Set.range (d.base j)) := by
    intro g x
    rw [diagonalObject_action_common_level N b]
    have hstep (k : deltaN N) (z : PrimeSpectrum (MvPolynomial (Fin Y.rot.arity) ℂ)) :
        z ∈ Set.range (d.base j) →
          schemePointAction (deltaNAffineAction N (fun j => -b j)) k z ∈ Set.range (d.base j) := by
      rintro ⟨y, rfl⟩
      refine ⟨schemePointAction (τ j) k y, ?_⟩
      exact congrArg (fun m => m y) (hτ j k)
    constructor
    · intro hx
      have h := hstep (deltaHatProj N g)⁻¹ _ hx
      have he : schemePointAction (deltaNAffineAction N (fun j => -b j)) (deltaHatProj N g)⁻¹
          (schemePointAction (deltaNAffineAction N (fun j => -b j)) (deltaHatProj N g) x) = x := by
        rw [← schemePointAction_mul, inv_mul_cancel, schemePointAction_one]
      exact he ▸ h
    · exact hstep (deltaHatProj N g) x
  let sourceVar : c.index → DihedralVariety.Object := fun i =>
    letI := c.reduced i
    letI := c.immersion i
    DihedralVariety.invariantImmersedObject (DihedralVariety.diagonalObject qX)
      (c.base i) (hRangeInv_c i)
  let sourceInc : ∀ i, DihedralVariety.Morphism (sourceVar i) (DihedralVariety.diagonalObject qX) :=
    fun i =>
      letI := c.reduced i
      letI := c.immersion i
      DihedralVariety.invariantImmersedInclusion (DihedralVariety.diagonalObject qX)
        (c.base i) (hRangeInv_c i)
  let targetVar : d.index → DihedralVariety.Object := fun j =>
    letI := d.reduced j
    letI := d.immersion j
    DihedralVariety.invariantImmersedObject (DihedralVariety.diagonalObject qY)
      (d.base j) (hRangeInv_d j)
  let targetInc : ∀ j, DihedralVariety.Morphism (targetVar j) (DihedralVariety.diagonalObject qY) :=
    fun j =>
      letI := d.reduced j
      letI := d.immersion j
      DihedralVariety.invariantImmersedInclusion (DihedralVariety.diagonalObject qY)
        (d.base j) (hRangeInv_d j)
  have hSourceAct (i : c.index) (g : deltaHat) :
      ((sourceVar i).action g).asIso.hom = (σ i (deltaHatProj N g)).asIso.hom := by
    have := c.immersion i
    apply (cancel_mono (c.base i)).mp
    have h1 := (sourceInc i).equivariant g
    change ((sourceVar i).action g).asIso.hom ≫ c.base i =
      c.base i ≫ ((DihedralVariety.diagonalObject qX).action g).asIso.hom at h1
    rw [h1, diagonalObject_action_common_level N a]
    exact (hσ i (deltaHatProj N g)).symm
  have hSourceRot (i : c.index) (η : muHat) :
      ((sourceVar i).rot.action η).asIso.hom =
        (σ i (deltaNInl N (finiteRootProjection N η))).asIso.hom := by
    have h := hSourceAct i (deltaHatInl η)
    rw [DihedralVariety.Object.action_inl, deltaHatProj_inl,
      DihedralVariety.DihedralObject.muHatProj_eq_finiteRootProjection] at h
    exact h
  have hSourceConj (i : c.index) :
      (sourceVar i).real.sigma.asIso.hom = (σ i (deltaNConj N)).asIso.hom := by
    have h := hSourceAct i deltaHatConj
    rw [DihedralVariety.Object.action_conj, deltaHatProj_conj] at h
    exact h
  have hSourceOutEquiv (i : c.index) (η : muHat) :
      ((sourceVar i).rot.action η).asIso.hom ≫ c.output i =
        c.output i ≫ ((DihedralVariety.diagonalObject qY).rot.action η).asIso.hom := by
    have := c.reduced i
    rw [hSourceRot i η]
    have hqYact : ((DihedralVariety.diagonalObject qY).rot.action η).asIso.hom =
        (algebraSpecAction (finiteDiagonalAlgebraAction N (fun j => -b j))
          (finiteRootProjection N η)).asIso.hom :=
      congrArg (fun φ => (φ η).asIso.hom) (rationalAffineObject_common_level N b)
    rw [hqYact, algebraSpecAction_hom]
    have hs : (σ i (deltaNInl N (finiteRootProjection N η))).asIso.hom ≫ c.base i =
        c.base i ≫ Spec.map (CommRingCat.ofHom
          ((finiteDiagonalAlgebraAction N (fun i => -a i))
            (finiteRootProjection N η)⁻¹).toAlgHom.toRingHom) := by
      have h := hσ i (deltaNInl N (finiteRootProjection N η))
      rwa [deltaNAffineAction_inl, algebraSpecAction_hom] at h
    have ht (x : MvPolynomial (Fin X.rot.arity) ℂ →ₐ[ℂ] ℂ)
        (y : MvPolynomial (Fin Y.rot.arity) ℂ →ₐ[ℂ] ℂ)
        (hxy : Sum.elim (fun r => x (MvPolynomial.X r)) (fun t => y (MvPolynomial.X t)) ∈ G) :
        Sum.elim
            (fun r => (x.comp (polynomialDiagonalAction (fun i => -a i)
              ((finiteRootProjection N η)⁻¹).val)) (MvPolynomial.X r))
            (fun t => (y.comp (polynomialDiagonalAction (fun j => -b j)
              ((finiteRootProjection N η)⁻¹).val)) (MvPolynomial.X t)) ∈ G := by
      rw [polynomialDiagonalAction_point, polynomialDiagonalAction_point]
      exact (hRot (finiteRootProjection N η)⁻¹ _ _).mpr hxy
    exact (c.certificate i).equivariant
      (σ i (deltaNInl N (finiteRootProjection N η))).asIso.hom
      ((finiteDiagonalAlgebraAction N (fun i => -a i)) (finiteRootProjection N η)⁻¹).toAlgHom
      ((finiteDiagonalAlgebraAction N (fun j => -b j)) (finiteRootProjection N η)⁻¹).toAlgHom
      hs
      (graph_branches_transformed_complex_compatible D G hD hu _ _ ht)
  have hSourceOutConj (i : c.index) :
      (sourceVar i).real.sigma.asIso.hom ≫ c.output i =
        c.output i ≫ (DihedralVariety.diagonalObject qY).real.sigma.asIso.hom := by
    have := c.reduced i
    rw [hSourceConj i]
    change (σ i (deltaNConj N)).asIso.hom ≫ c.output i =
      c.output i ≫ (RealStructure.affine Y.rot.arity).sigma.asIso.hom
    rw [RealStructure.affine_sigma_hom]
    have hs : (σ i (deltaNConj N)).asIso.hom ≫ c.base i =
        c.base i ≫ Spec.map (CommRingCat.ofHom
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom X.rot.arity)) := by
      have h := hσ i (deltaNConj N)
      rw [deltaNAffineAction_conj, RealStructure.affine_sigma_hom] at h
      exact h
    exact affineBranchCertificate_semilinear_equivariant (c.certificate i)
      (σ i (deltaNConj N)).asIso.hom
      (DihedralVariety.DihedralLinearIdeal.affineConjRingHom X.rot.arity)
      (DihedralVariety.DihedralLinearIdeal.affineConjRingHom Y.rot.arity)
      (fun z => DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C X.rot.arity z)
      (fun z => DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C Y.rot.arity z)
      hs
      (graph_branches_conj_compatible D G hD hu hConj)
  let sourceOut : ∀ i, DihedralVariety.Morphism (sourceVar i) (DihedralVariety.diagonalObject qY) :=
    fun i =>
      { rot :=
          { hom := c.output i
            overC := (c.certificate i).overC
            equivariant := hSourceOutEquiv i }
        commutes := hSourceOutConj i }
  have hTargetImm : ∀ j, IsImmersion (targetInc j).rot.hom := d.immersion
  let commonVar : c.index → d.index → DihedralVariety.Object := fun i j =>
    letI := hTargetImm j
    DihedralVariety.commonImmersionObject (sourceOut i) (targetInc j)
  let commonL : ∀ i j, DihedralVariety.Morphism (commonVar i j) (sourceVar i) := fun i j =>
    letI := hTargetImm j
    DihedralVariety.commonImmersionLeft (sourceOut i) (targetInc j)
  let commonR : ∀ i j, DihedralVariety.Morphism (commonVar i j) (targetVar j) := fun i j =>
    letI := hTargetImm j
    DihedralVariety.commonImmersionRight (sourceOut i) (targetInc j)
  have hCommonImm (i : c.index) (j : d.index) :
      IsImmersion (commonL i j).rot.hom ∧ IsImmersion (commonR i j).rot.hom := by
    have hi := certifiedCommon_immersions hd c d i j
    exact ⟨hi.1, hi.2.1⟩
  let _ := c.finite
  let _ := d.finite
  have hSourcePart (i : c.index) :
      DihedralVariety.cls (sourceVar i) = ∑ j, DihedralVariety.cls (commonVar i j) := by
    have (j : d.index) : IsImmersion (commonL i j).rot.hom := (hCommonImm i j).1
    exact DihedralVariety.cls_finite_immersed_partition (sourceVar i)
      (fun j => commonVar i j) (fun j => commonL i j)
      (certifiedCommon_left_partition c d i)
  have hTargetPart (j : d.index) :
      DihedralVariety.cls (targetVar j) = ∑ i, DihedralVariety.cls (commonVar i j) := by
    have (i : c.index) : IsImmersion (commonR i j).rot.hom := (hCommonImm i j).2
    exact DihedralVariety.cls_finite_immersed_partition (targetVar j)
      (fun i => commonVar i j) (fun i => commonR i j)
      (certifiedCommon_right_partition hc hd c d j)
  have hSumEq : (∑ i, DihedralVariety.cls (sourceVar i)) =
      ∑ j, DihedralVariety.cls (targetVar j) := by
    simp_rw [hSourcePart, hTargetPart]
    exact Finset.sum_comm
  let sourceLocus : Set (PrimeSpectrum (MvPolynomial (Fin X.rot.arity) ℂ)) :=
    ⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphLeft (D j)).toRingHom))
  let targetLocus : Set (PrimeSpectrum (MvPolynomial (Fin Y.rot.arity) ℂ)) :=
    ⋃ j, Set.range (Spec.map (CommRingCat.ofHom (basicGraphRight (D j)).toRingHom))
  let sourcePres :
      DihedralVariety.ImmersedPresentation (DihedralVariety.diagonalObject qX) sourceLocus :=
    { index := c.index
      finite := c.finite
      piece := sourceVar
      inclusion := sourceInc
      immersion := c.immersion
      contained := fun i => by
        rintro _ ⟨x, rfl⟩
        exact affineBranchRelation_mem_left _ _ _ ((c.certificate i).point x)
      partition := c.partition }
  let targetPres :
      DihedralVariety.ImmersedPresentation (DihedralVariety.diagonalObject qY) targetLocus :=
    { index := d.index
      finite := d.finite
      piece := targetVar
      inclusion := targetInc
      immersion := d.immersion
      contained := fun j => by
        rintro _ ⟨x, rfl⟩
        exact affineBranchRelation_mem_left _ _ _ ((d.certificate j).point x)
      partition := d.partition }
  have hSourceLocus : sourceLocus = complexSpectrumExtension X.rot.domain X.rot.definable := by
    apply constructible_eq_of_complex_points _ _ sourcePres.constructible
      (complexSpectrumExtension_constructible _ _)
    intro φ
    rw [basicGraphLeft_complex_image_iff D G hcover φ, complexEquivGraph_source,
      ← complexTupleSpectrumPoint_algHom φ, complexSpectrumExtension_point]
  have hTargetLocus : targetLocus = complexSpectrumExtension Y.rot.domain Y.rot.definable := by
    apply constructible_eq_of_complex_points _ _ targetPres.constructible
      (complexSpectrumExtension_constructible _ _)
    intro φ
    rw [basicGraphRight_complex_image_iff D G hcover φ, complexEquivGraph_target,
      ← complexTupleSpectrumPoint_algHom φ, complexSpectrumExtension_point]
  have hX : DihedralConstructible.geometricValue X = sourcePres.value :=
    (geometricValue_of_presentation X hqX (sourcePres.changeLocus hSourceLocus)).trans
      (sourcePres.changeLocus_value hSourceLocus)
  have hY : DihedralConstructible.geometricValue Y = targetPres.value :=
    (geometricValue_of_presentation Y hqY (targetPres.changeLocus hTargetLocus)).trans
      (targetPres.changeLocus_value hTargetLocus)
  exact hX.trans (hSumEq.trans hY.symm)

end Theta.GraphStrata

/-! ### Invariance of `DihedralConstructible.geometricValue` under dihedral isomorphisms -/

namespace DihedralConstructible

/-- Equivariant constructible bijections (respecting both the diagonal `μ̂`-action and coordinatewise
complex conjugation) preserve `DihedralConstructible.geometricValue` in `DihedralVariety.Raw`
(`K^{♭, δ̂} Var_ℝ`).

Formalizes the well-definedness on isomorphism classes of the geometric realization of dihedral
constructible sets entering the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` in Section 3.3 of
*Motivic integration and Milnor fiber*. -/
theorem geometricValue_iso {X Y : Object} (e : Iso X Y) :
    geometricValue X = geometricValue Y := by
  obtain ⟨N, w, hw⟩ := rational_tuple_common_level
    (X.rot.arity + Y.rot.arity) (Fin.append X.rot.weights Y.rot.weights)
  let a := fun i => w (Fin.castAdd Y.rot.arity i)
  let b := fun j => w (Fin.natAdd X.rot.arity j)
  have hqX : X.rot.weights = fun i => (a i : ℚ) / (N : ℕ) := by
    funext i
    simpa only [Fin.append_left] using hw (Fin.castAdd Y.rot.arity i)
  have hqY : Y.rot.weights = fun j => (b j : ℚ) / (N : ℕ) := by
    funext j
    simpa only [Fin.append_right] using hw (Fin.natAdd X.rot.arity j)
  have hF : FiniteInvariant N w (framedEquivGraph X.rot.domain Y.rot.domain e.rot.equiv) :=
    (rationalInvariant_iff_finite N w _).mp (by
      rw [← funext hw]
      exact e.rot.graph_invariant)
  apply Theta.GraphStrata.geometricValue_iso_at_level X Y e N a b hqX hqY
  have he : Fin.append a b = w := Fin.append_castAdd_natAdd (f := w)
  simpa only [he] using hF

end DihedralConstructible

end MotivicMilnor.Section3
