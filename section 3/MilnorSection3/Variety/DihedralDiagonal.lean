import MilnorSection3.Variety.RealCharacterBasis
import MilnorSection3.Variety.DihedralLinearIdeal
import FubiniTheorems.Decomposition.AffineVarietyEmbeddings
import FubiniTheorems.Decomposition.ConstructibleSpectrumObjects

/-!
# Section 3 · Diagonal dihedral affine spaces and equivariant affine embeddings

Formalization of diagonal `δ̂`-actions on affine space `𝔸^n_ℂ` with its standard real structure,
their complex and real points, their equivalence with good linear `δ̂`-actions (hence membership in
the linear-action ideal of equation (3.2)), and equivariant closed immersions of arbitrary affine
dihedral varieties into diagonal dihedral affine spaces.

This prepares the geometric side of the homomorphism `Θ : K_+ RES → K^{δ̂} Var_ℝ` and its
surjectivity in Remark 3.12 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* `DihedralVariety.Object.actionPoint`: the left `δ̂`-action on complex points `X(ℂ)` of any
  dihedral variety, restricting to the `μ̂`-action on `deltaHatInl η` and to `RealForm.conjPoint`
  on `deltaHatConj`;
* `DihedralVariety.diagonalObject q`: the affine space `𝔸^n_ℂ` equipped with the rational diagonal
  rotation object `rationalAffineObject q` (sign convention: polynomial weights `-q`, complex-point
  weights `+q`, with `diagonalObject_rot : (diagonalObject q).rot = rationalAffineObject q`) and
  the canonical real structure `RealStructure.affine n`;
* `diagonalComplexPointEquiv q` (`𝔸^n_ℂ(ℂ) ≃ (Fin n → ℂ)`) and `diagonalRealPointEquiv q`
  (`𝔸^n_ℂ(ℝ) ≃ (Fin n → ℝ)`), with the explicit formulas on complex points (`σ ∈ μ̂` acts by
  `rationalAction q σ`, i.e., `x_j ↦ σ_N^{a_j} x_j` when `q_j = a_j / N`, and `c` acts by
  coordinatewise conjugation) and on closed spectrum points (`complexTupleSpectrumPoint`);
* `GoodLinearAction.diagonal`, `diagonalLinearIso`, `diagonalObject_iso_linearObject`,
  `diagonalObject_sub_affineTrivial_mem_linearIdeal`, `clsK_diagonalObject`,
  `diagonalObjectZeroIso`, and the converse real-compatible diagonalization
  `linearObject_iso_diagonalObject` (via `finite_cyclic_real_character_basis`);
* `DihedralVariety.affine_diagonal_closed_embedding`: every affine dihedral variety admits a
  `δ̂`-equivariant closed immersion into `diagonalObject q` for some rational weight tuple `q`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralDiagonal`.
* Main definitions and theorems live in `MotivicMilnor.Section3.DihedralVariety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory Module
open DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace DihedralVariety

/-! ### The `δ̂`-action on complex points of a dihedral variety -/

namespace Object

/-- The left `δ̂`-action on the complex points `X(ℂ)` of a dihedral variety `X`:
`g · p = (base(g))⁻¹ ≫ p ≫ (X.action g)`.

For `g = deltaHatInl η` (`η ∈ μ̂`), this is postcomposition with `(X.rot.action η).asIso.hom`;
for `g = deltaHatConj`, this is `RealForm.conjPoint X.toRealForm p`. -/
def actionPoint (X : Object) (g : deltaHat) (p : X.toRealForm.X.Point (K := ℂ)) :
    X.toRealForm.X.Point (K := ℂ) :=
  ⟨(deltaHatBaseAction g).asIso.inv ≫ p.val ≫ (X.action g).asIso.hom, by
    change ((deltaHatBaseAction g).asIso.inv ≫ p.val ≫ (X.action g).asIso.hom) ≫ X.rot.toC =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
    have hp : p.val ≫ X.rot.toC = 𝟙 (Spec (.of ℂ)) := by
      have h := p.property
      change p.val ≫ X.rot.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) at h
      rwa [Variety.Basic.specMap_algebraMap_self] at h
    rw [Category.assoc, Category.assoc, X.action_overBase g, ← Category.assoc p.val, hp,
      Category.id_comp, Iso.inv_hom_id, Variety.Basic.specMap_algebraMap_self]⟩

@[simp]
theorem actionPoint_val (X : Object) (g : deltaHat) (p : X.toRealForm.X.Point (K := ℂ)) :
    (X.actionPoint g p).val = (deltaHatBaseAction g).asIso.inv ≫ p.val ≫ (X.action g).asIso.hom :=
  rfl

@[simp]
theorem actionPoint_one (X : Object) (p : X.toRealForm.X.Point (K := ℂ)) :
    X.actionPoint 1 p = p := by
  apply Subtype.ext
  change (deltaHatBaseAction 1).asIso.inv ≫ p.val ≫ (X.action 1).asIso.hom = p.val
  rw [map_one, map_one]
  change 𝟙 (Spec (.of ℂ)) ≫ p.val ≫ 𝟙 X.toRealForm.X.scheme = p.val
  rw [Category.id_comp, Category.comp_id]

theorem actionPoint_mul (X : Object) (g₁ g₂ : deltaHat) (p : X.toRealForm.X.Point (K := ℂ)) :
    X.actionPoint (g₁ * g₂) p = X.actionPoint g₁ (X.actionPoint g₂ p) := by
  apply Subtype.ext
  change (deltaHatBaseAction (g₁ * g₂)).asIso.inv ≫ p.val ≫ (X.action (g₁ * g₂)).asIso.hom =
    (deltaHatBaseAction g₁).asIso.inv ≫
      ((deltaHatBaseAction g₂).asIso.inv ≫ p.val ≫ (X.action g₂).asIso.hom) ≫
      (X.action g₁).asIso.hom
  rw [map_mul, map_mul]
  change ((deltaHatBaseAction g₁).asIso.inv ≫ (deltaHatBaseAction g₂).asIso.inv) ≫ p.val ≫
      ((X.action g₂).asIso.hom ≫ (X.action g₁).asIso.hom) = _
  simp only [Category.assoc]

@[simp]
theorem actionPoint_inl_val (X : Object) (η : muHat) (p : X.toRealForm.X.Point (K := ℂ)) :
    (X.actionPoint (deltaHatInl η) p).val = p.val ≫ (X.rot.action η).asIso.hom := by
  rw [actionPoint_val, deltaHatBaseAction_inl, Object.action_inl]
  change 𝟙 (Spec (.of ℂ)) ≫ p.val ≫ (X.rot.action η).asIso.hom = _
  rw [Category.id_comp]

@[simp]
theorem actionPoint_conj (X : Object) (p : X.toRealForm.X.Point (K := ℂ)) :
    X.actionPoint deltaHatConj p = RealForm.conjPoint X.toRealForm p := by
  apply Subtype.ext
  rw [actionPoint_val, deltaHatBaseAction_conj, Object.action_conj, RealForm.conjPoint_val]
  rfl

end Object

/-! ### Auxiliary lemmas for diagonal polynomial actions, linear maps, and coordinate algebras -/

namespace DihedralDiagonal

/-- Complex conjugation on `MvPolynomial (Fin n) ℂ` intertwines `rationalPolynomialAction q η`
with `rationalPolynomialAction q η⁻¹`. -/
theorem affineConjRingHom_comp_rationalPolynomialAction {n : ℕ} (q : Fin n → ℚ) (η : muHat) :
    (DihedralLinearIdeal.affineConjRingHom n).comp
        ((rationalPolynomialAction q η).toRingHom.comp
          (DihedralLinearIdeal.affineConjRingHom n)) =
      (rationalPolynomialAction q η⁻¹).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change DihedralLinearIdeal.affineConjRingHom n
        ((rationalPolynomialAction q η)
          (DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.C z))) =
      (rationalPolynomialAction q η⁻¹) (MvPolynomial.C z)
    rw [DihedralLinearIdeal.affineConjRingHom_C]
    change DihedralLinearIdeal.affineConjRingHom n
        (rationalPolynomialHom q η (MvPolynomial.C (Complex.conjAe z))) =
      rationalPolynomialHom q η⁻¹ (MvPolynomial.C z)
    rw [rationalPolynomialHom, rationalPolynomialHom, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    change DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.C (Complex.conjAe z)) =
      MvPolynomial.C z
    rw [DihedralLinearIdeal.affineConjRingHom_C]
    congr 1
    exact Complex.conj_conj z
  · intro i
    change DihedralLinearIdeal.affineConjRingHom n
        (rationalPolynomialHom q η (DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.X i))) =
      rationalPolynomialHom q η⁻¹ (MvPolynomial.X i)
    rw [DihedralLinearIdeal.affineConjRingHom_X, rationalPolynomialHom, rationalPolynomialHom,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul, DihedralLinearIdeal.affineConjRingHom_C,
      DihedralLinearIdeal.affineConjRingHom_X]
    congr 2
    change starRingEnd ℂ ((compatibleRootCharacter η (Multiplicative.ofAdd (q i)) : ℂˣ) : ℂ) =
      ((compatibleRootCharacter η⁻¹ (Multiplicative.ofAdd (q i)) : ℂˣ) : ℂ)
    rw [Dihedral.compatibleRootCharacter_conj η (q i), compatibleRootCharacter_inv_system η (q i)]

/-- On `rationalAffineObject q`, the scheme automorphism of `η : μ̂` is `Spec.map` of
`rationalPolynomialAction (-q) η⁻¹`. -/
theorem rationalAffineObject_action_hom {n : ℕ} (q : Fin n → ℚ) (η : muHat) :
    ((rationalAffineObject q).action η).asIso.hom =
      Spec.map (CommRingCat.ofHom (rationalPolynomialAction (fun i => -q i) η⁻¹).toRingHom) :=
  rfl

/-- Conjugation of `MvPolynomial.aeval x` with `affineConjRingHom n` evaluates at the conjugate
tuple `fun j => Complex.conjAe (x j)`. -/
theorem conjAe_comp_aeval_comp_affineConj {n : ℕ} (x : Fin n → ℂ) :
    Complex.conjAe.toRingHom.comp
        ((MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom.comp
          (DihedralLinearIdeal.affineConjRingHom n)) =
      (MvPolynomial.aeval (fun j => Complex.conjAe (x j)) :
        MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change Complex.conjAe ((MvPolynomial.aeval x) (DihedralLinearIdeal.affineConjRingHom n
        (MvPolynomial.C z))) =
      (MvPolynomial.aeval (fun j => Complex.conjAe (x j))) (MvPolynomial.C z)
    rw [DihedralLinearIdeal.affineConjRingHom_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
    exact Complex.conj_conj z
  · intro i
    change Complex.conjAe ((MvPolynomial.aeval x) (DihedralLinearIdeal.affineConjRingHom n
        (MvPolynomial.X i))) =
      (MvPolynomial.aeval (fun j => Complex.conjAe (x j))) (MvPolynomial.X i)
    rw [DihedralLinearIdeal.affineConjRingHom_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- Any `ℂ`-linear map `(Fin r → ℂ) →ₗ[ℂ] (Fin n → ℂ)` commuting with coordinatewise complex
conjugation induces a polynomial map commuting with `affineConjRingHom`. -/
theorem affineConjRingHom_comp_linearPolynomialMap_of_real {r n : ℕ}
    (L : (Fin r → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hL : ∀ (x : Fin r → ℂ) (i : Fin n),
      Complex.conjAe (L x i) = L (fun j => Complex.conjAe (x j)) i) :
    (DihedralLinearIdeal.affineConjRingHom r).comp (linearPolynomialMap L).toRingHom =
      (linearPolynomialMap L).toRingHom.comp (DihedralLinearIdeal.affineConjRingHom n) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change DihedralLinearIdeal.affineConjRingHom r ((linearPolynomialMap L) (MvPolynomial.C z)) =
      (linearPolynomialMap L) (DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.C z))
    rw [DihedralLinearIdeal.affineConjRingHom_C, linearPolynomialMap, MvPolynomial.aeval_C,
      MvPolynomial.aeval_C]
    change DihedralLinearIdeal.affineConjRingHom r (MvPolynomial.C z) =
      MvPolynomial.C (Complex.conjAe z)
    exact DihedralLinearIdeal.affineConjRingHom_C r z
  · intro i
    simp only [RingHom.comp_apply, DihedralLinearIdeal.affineConjRingHom_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linearPolynomialMap, MvPolynomial.aeval_X,
      map_sum, map_mul, DihedralLinearIdeal.affineConjRingHom_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [hL (Pi.single j 1) i, DihedralLinearIdeal.conj_pi_single_one r j]

/-- If every vector of a basis `b : Basis (Fin n) ℂ (Fin r → ℂ)` is fixed by coordinatewise
complex conjugation, then its coordinate map `b.equivFun` commutes with coordinatewise complex
conjugation. -/
theorem basis_equivFun_commutes_conj {r n : ℕ} (b : Basis (Fin n) ℂ (Fin r → ℂ))
    (hfix : ∀ i : Fin n, (Conjugation.pi r).map (b i) = b i)
    (x : Fin r → ℂ) (i : Fin n) :
    Complex.conjAe (b.equivFun x i) = b.equivFun (fun j => Complex.conjAe (x j)) i := by
  have hx : x = ∑ k : Fin n, (b.equivFun x k) • b k := by
    simp [Basis.equivFun_apply]
  have hconj : (fun j => Complex.conjAe (x j)) =
      ∑ k : Fin n, (Complex.conjAe (b.equivFun x k)) • b k := by
    calc
      (fun j => Complex.conjAe (x j))
          = (Conjugation.pi r).map x := rfl
      _ = (Conjugation.pi r).map (∑ k : Fin n, (b.equivFun x k) • b k) := by
            conv_lhs => rw [hx]
      _ = ∑ k : Fin n, (Conjugation.pi r).map ((b.equivFun x k) • b k) :=
            map_sum (Conjugation.pi r).map _ Finset.univ
      _ = ∑ k : Fin n, (Complex.conjAe (b.equivFun x k)) • b k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [(Conjugation.pi r).semilinear, hfix k]
  have hcoord : b.equivFun (fun j => Complex.conjAe (x j)) =
      fun k => Complex.conjAe (b.equivFun x k) := by
    rw [hconj, map_sum]
    ext k
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_self,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (congrFun hcoord i).symm

/-- Scheme-level conjugation automorphism on `Spec Γ(X, ⊤)` transported along `isoSpec`. -/
def coordRealSpecHom (X : Object) [IsAffine X.rot.scheme] :
    Spec (.of Γ(X.rot.scheme, ⊤)) ⟶ Spec (.of Γ(X.rot.scheme, ⊤)) :=
  X.rot.scheme.isoSpec.inv ≫ X.real.sigma.asIso.hom ≫ X.rot.scheme.isoSpec.hom

theorem coordRealSpecHom_sq (X : Object) [IsAffine X.rot.scheme] :
    coordRealSpecHom X ≫ coordRealSpecHom X = 𝟙 (Spec (.of Γ(X.rot.scheme, ⊤))) := by
  unfold coordRealSpecHom
  simp only [Category.assoc, Iso.hom_inv_id_assoc, X.real.sigma_hom_comp_self_assoc, Iso.inv_hom_id]

theorem coordRealSpecHom_overConj (X : Object) [IsAffine X.rot.scheme] :
    letI := EquivariantVariety.coordinateAlgebra X.rot
    coordRealSpecHom X ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.rot.scheme, ⊤))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.rot.scheme, ⊤))) ≫ specConj := by
  let _ := EquivariantVariety.coordinateAlgebra X.rot
  unfold coordRealSpecHom
  rw [EquivariantVariety.coordinateSpec_toC X.rot]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (X.rot.scheme.isoSpec.inv ≫ ·) X.real.overConj

/-- The conjugate-linear ring involution on `Γ(X, ⊤)` induced by `X.real.sigma`. -/
def coordRealRingHom (X : Object) [IsAffine X.rot.scheme] :
    Γ(X.rot.scheme, ⊤) →+* Γ(X.rot.scheme, ⊤) :=
  (Spec.preimage (coordRealSpecHom X)).hom

theorem specMap_coordRealRingHom (X : Object) [IsAffine X.rot.scheme] :
    Spec.map (CommRingCat.ofHom (coordRealRingHom X)) = coordRealSpecHom X := by
  change Spec.map (Spec.preimage (coordRealSpecHom X)) = coordRealSpecHom X
  exact Spec.map_preimage _

theorem coordRealRingHom_involutive (X : Object) [IsAffine X.rot.scheme] :
    Function.Involutive (coordRealRingHom X) := by
  intro a
  have hcat :
      CommRingCat.ofHom (coordRealRingHom X) ≫ CommRingCat.ofHom (coordRealRingHom X) =
        𝟙 (CommRingCat.of Γ(X.rot.scheme, ⊤)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, specMap_coordRealRingHom, coordRealSpecHom_sq]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcat) a

theorem coordRealRingHom_algebraMap (X : Object) [IsAffine X.rot.scheme] :
    letI := EquivariantVariety.coordinateAlgebra X.rot
    ∀ z : ℂ, coordRealRingHom X (algebraMap ℂ Γ(X.rot.scheme, ⊤) z) =
      algebraMap ℂ Γ(X.rot.scheme, ⊤) (Complex.conjAe z) := by
  let _ := EquivariantVariety.coordinateAlgebra X.rot
  intro z
  have hcat :
      CommRingCat.ofHom (algebraMap ℂ Γ(X.rot.scheme, ⊤)) ≫
          CommRingCat.ofHom (coordRealRingHom X) =
        CommRingCat.ofHom Complex.conjAe.toRingHom ≫
          CommRingCat.ofHom (algebraMap ℂ Γ(X.rot.scheme, ⊤)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, specMap_coordRealRingHom]
    exact coordRealSpecHom_overConj X
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcat) z

/-- Compatibility of `coordRealRingHom X` with the finite-level `μ_N`-action on `Γ(X, ⊤)`:
`σ (α ζ a) = α ζ⁻¹ (σ a)`. -/
theorem coordRealRingHom_compat (X : Object) [IsAffine X.rot.scheme]
    (N : ℕ+) (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut X.rot.scheme)
    (hρ : X.rot.action = ρ.comp (finiteRootProjection N))
    (hρC : ∀ g, (ρ g).asIso.hom ≫ X.rot.toC = X.rot.toC)
    (ζ : rootsOfUnity (N : ℕ) ℂ) (a : Γ(X.rot.scheme, ⊤)) :
    letI := EquivariantVariety.coordinateAlgebra X.rot
    coordRealRingHom X (EquivariantVariety.coordinateAlgebraAction X.rot ρ hρC ζ a) =
      EquivariantVariety.coordinateAlgebraAction X.rot ρ hρC ζ⁻¹ (coordRealRingHom X a) := by
  let _ := EquivariantVariety.coordinateAlgebra X.rot
  let α := EquivariantVariety.coordinateAlgebraAction X.rot ρ hρC
  have hInvN : X.sigma * ρ ζ = ρ ζ⁻¹ * X.sigma := by
    obtain ⟨η, rfl⟩ := finiteRootProjection_surjective N ζ
    have h := X.real_mul_rot η
    rw [hρ] at h
    simpa only [MonoidHom.comp_apply, map_inv] using h
  have hInvHom : (ρ ζ).asIso.hom ≫ X.real.sigma.asIso.hom =
      X.real.sigma.asIso.hom ≫ (ρ ζ⁻¹).asIso.hom :=
    congrArg (fun u : Aut X.rot.scheme => u.asIso.hom) hInvN
  have hspec_α (g : rootsOfUnity (N : ℕ) ℂ) :
      Spec.map (CommRingCat.ofHom (α g).toRingHom) =
        X.rot.scheme.isoSpec.inv ≫ (ρ g⁻¹).asIso.hom ≫ X.rot.scheme.isoSpec.hom := by
    have h1 : (algebraSpecAction α g⁻¹).asIso.hom =
        Spec.map (CommRingCat.ofHom (α g).toRingHom) := by
      rw [algebraSpecAction_hom, inv_inv]
    rw [← h1]
    change (algebraSpecAction (EquivariantVariety.coordinateAlgebraAction X.rot ρ hρC) g⁻¹).asIso.hom = _
    unfold EquivariantVariety.coordinateAlgebraAction
    rw [algebraSpecAction_specActionAlgebraAction, EquivariantVariety.coordinateSchemeAction_hom]
  have hcat :
      CommRingCat.ofHom (α ζ).toRingHom ≫ CommRingCat.ofHom (coordRealRingHom X) =
        CommRingCat.ofHom (coordRealRingHom X) ≫ CommRingCat.ofHom (α ζ⁻¹).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, specMap_coordRealRingHom, hspec_α ζ, hspec_α ζ⁻¹, inv_inv]
    unfold coordRealSpecHom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc X.real.sigma.asIso.hom, ← hInvHom, Category.assoc]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcat) a

end DihedralDiagonal

/-! ### Diagonal dihedral affine spaces `diagonalObject q` -/

/-- Complex affine space `𝔸^n_ℂ` equipped with the rational diagonal `μ̂`-action of weights
`q : Fin n → ℚ` (`rationalAffineObject q`, with polynomial weights `-q` and complex-point weights
`+q`) and the canonical real structure `RealStructure.affine n`.

This equips affine `n`-space with a dihedral `δ̂`-action in which `μ̂` acts diagonally with
rational weights `q` and the conjugation involution acts by complex conjugation. -/
def diagonalObject {n : ℕ} (q : Fin n → ℚ) : Object where
  rot := rationalAffineObject q
  real := RealStructure.affine n
  inversion η := by
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    change (RealStructure.affine n).sigma.asIso.hom ≫
        ((rationalAffineObject q).action η).asIso.hom ≫
        (RealStructure.affine n).sigma.asIso.hom =
      ((rationalAffineObject q).action η⁻¹).asIso.hom
    rw [RealStructure.affine_sigma_hom,
      DihedralDiagonal.rationalAffineObject_action_hom,
      DihedralDiagonal.rationalAffineObject_action_hom,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact DihedralDiagonal.affineConjRingHom_comp_rationalPolynomialAction (fun i => -q i) η⁻¹
  good _ := ⟨⊤, @isAffineOpen_top (Spec (.of (MvPolynomial (Fin n) ℂ))) inferInstance,
    fun _ => trivial, fun _ => trivial⟩

/-- The underlying `μ̂`-equivariant rotation object of `diagonalObject q` is `rationalAffineObject q`
(same sign convention: polynomial weights `-q`, complex-point weights `+q`). -/
@[simp]
theorem diagonalObject_rot {n : ℕ} (q : Fin n → ℚ) :
    (diagonalObject q).rot = rationalAffineObject q :=
  rfl

/-- Forgetting the `μ̂`-action identifies `diagonalObject q` with the standard affine real form
`RealForm.affine n`. -/
@[simp]
theorem diagonalObject_toRealForm {n : ℕ} (q : Fin n → ℚ) :
    (diagonalObject q).toRealForm = RealForm.affine n :=
  rfl

/-- `diagonalObject q` is affine. -/
instance diagonalObject_isAffine {n : ℕ} (q : Fin n → ℚ) :
    IsAffine (diagonalObject q).rot.scheme :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin n) ℂ))))

/-! ### Complex and real points of `diagonalObject q` -/

/-- Canonical identification of the complex points `(diagonalObject q)(ℂ)` with `Fin n → ℂ`. -/
def diagonalComplexPointEquiv {n : ℕ} (q : Fin n → ℚ) :
    (diagonalObject q).toRealForm.X.Point (K := ℂ) ≃ (Fin n → ℂ) :=
  RealForm.affineComplexPointEquiv n

/-- Canonical identification of the real points `(diagonalObject q)(ℝ)` with `Fin n → ℝ`. -/
def diagonalRealPointEquiv {n : ℕ} (q : Fin n → ℚ) :
    RealForm.Point (diagonalObject q).toRealForm ≃ (Fin n → ℝ) :=
  RealForm.affinePointEquiv n

/-- Under `diagonalComplexPointEquiv q`, a real point `p` of `diagonalObject q` has complex
coordinates equal to the real inclusion of `diagonalRealPointEquiv q p`. -/
theorem diagonalComplexPointEquiv_of_realPoint {n : ℕ} (q : Fin n → ℚ)
    (p : RealForm.Point (diagonalObject q).toRealForm) (j : Fin n) :
    diagonalComplexPointEquiv q p.val j = (diagonalRealPointEquiv q p j : ℂ) := by
  have hfix : Complex.conjAe (diagonalComplexPointEquiv q p.val j) =
      diagonalComplexPointEquiv q p.val j := by
    have h := congrFun (RealForm.affineComplexPointEquiv_conjPoint n p.val) j
    have hp : RealForm.conjPoint (RealForm.affine n) p.val = p.val := p.property
    rw [hp] at h
    exact h.symm
  exact (Complex.conj_eq_iff_re.mp hfix).symm

/-- On complex points identified with `Fin n → ℂ`, an element `η ∈ μ̂` acts on `diagonalObject q`
by `rationalAction q η`. -/
theorem diagonalComplexPointEquiv_actionPoint_inl {n : ℕ} (q : Fin n → ℚ) (η : muHat)
    (p : (diagonalObject q).toRealForm.X.Point (K := ℂ)) :
    diagonalComplexPointEquiv q ((diagonalObject q).actionPoint (deltaHatInl η) p) =
      rationalAction q η (diagonalComplexPointEquiv q p) := by
  let x : Fin n → ℂ := diagonalComplexPointEquiv q p
  have hp : p = (diagonalComplexPointEquiv q).symm x :=
    ((diagonalComplexPointEquiv q).symm_apply_apply p).symm
  have hval : ((diagonalObject q).actionPoint (deltaHatInl η) p).val =
      ((diagonalComplexPointEquiv q).symm (rationalAction q η x)).val := by
    rw [Object.actionPoint_inl_val, hp]
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (rationalPolynomialAction (fun i => -q i) η⁻¹).toRingHom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (rationalAction q η x)).toRingHom)
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    have hEq : (MvPolynomial.aeval x).comp (rationalPolynomialAction (fun i => -q i) η⁻¹).toAlgHom =
        MvPolynomial.aeval (rationalAction q η x) := by
      apply MvPolynomial.algHom_ext
      intro i
      have hc := congrFun (rationalAffineObject_complex_action q η (MvPolynomial.aeval x)) i
      simpa only [MvPolynomial.aeval_X] using hc
    exact congrArg AlgHom.toRingHom hEq
  have hpt : (diagonalObject q).actionPoint (deltaHatInl η) p =
      (diagonalComplexPointEquiv q).symm (rationalAction q η x) :=
    Subtype.ext hval
  rw [hpt, (diagonalComplexPointEquiv q).apply_symm_apply]

/-- At a common denominator `q_j = a_j / N`, an element `σ ∈ μ̂` acts on the complex points of
`diagonalObject q` (identified with `Fin n → ℂ`) by `x_j ↦ σ_N^{a_j} x_j`. -/
theorem diagonalComplexPointEquiv_actionPoint_inl_common_level {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (σ : muHat) (p : (diagonalObject (fun j => (a j : ℚ) / (N : ℕ))).toRealForm.X.Point (K := ℂ))
    (j : Fin n) :
    diagonalComplexPointEquiv (fun j => (a j : ℚ) / (N : ℕ))
        ((diagonalObject (fun j => (a j : ℚ) / (N : ℕ))).actionPoint (deltaHatInl σ) p) j =
      ((muHatProj N σ).val : ℂ) ^ (a j) *
        diagonalComplexPointEquiv (fun j => (a j : ℚ) / (N : ℕ)) p j := by
  rw [diagonalComplexPointEquiv_actionPoint_inl, rationalAction_common_level]
  change ((σ.val N ^ a j : ℂˣ) : ℂ) * _ = ((muHatProj N σ).val : ℂ) ^ (a j) * _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- On complex points identified with `Fin n → ℂ`, the conjugation element `c = deltaHatConj` acts
on `diagonalObject q` by coordinatewise complex conjugation. -/
theorem diagonalComplexPointEquiv_actionPoint_conj {n : ℕ} (q : Fin n → ℚ)
    (p : (diagonalObject q).toRealForm.X.Point (K := ℂ)) :
    diagonalComplexPointEquiv q ((diagonalObject q).actionPoint deltaHatConj p) =
      fun j => Complex.conjAe (diagonalComplexPointEquiv q p j) := by
  rw [Object.actionPoint_conj]
  exact RealForm.affineComplexPointEquiv_conjPoint n p

/-- On complex points identified with `Fin n → ℂ`, `RealForm.conjPoint` on `diagonalObject q` is
coordinatewise complex conjugation. -/
theorem diagonalComplexPointEquiv_conjPoint {n : ℕ} (q : Fin n → ℚ)
    (p : (diagonalObject q).toRealForm.X.Point (K := ℂ)) :
    diagonalComplexPointEquiv q (RealForm.conjPoint (diagonalObject q).toRealForm p) =
      fun j => Complex.conjAe (diagonalComplexPointEquiv q p j) :=
  RealForm.affineComplexPointEquiv_conjPoint n p

/-- On closed spectrum points `complexTupleSpectrumPoint x`, `η ∈ μ̂` acts on `diagonalObject q`
by `rationalAction q η`. -/
theorem diagonalObject_point_action_inl {n : ℕ} (q : Fin n → ℚ) (η : muHat) (x : Fin n → ℂ) :
    schemePointAction (diagonalObject q).action (deltaHatInl η) (complexTupleSpectrumPoint x) =
      complexTupleSpectrumPoint (rationalAction q η x) := by
  rw [schemePointAction, Object.action_inl]
  exact rationalAffineObject_point_action q η x

/-- On closed spectrum points `complexTupleSpectrumPoint x`, `c = deltaHatConj` acts on
`diagonalObject q` by coordinatewise complex conjugation. -/
theorem diagonalObject_point_action_conj {n : ℕ} (q : Fin n → ℚ) (x : Fin n → ℂ) :
    schemePointAction (diagonalObject q).action deltaHatConj (complexTupleSpectrumPoint x) =
      complexTupleSpectrumPoint (fun j => Complex.conjAe (x j)) := by
  rw [schemePointAction, Object.action_conj]
  change PrimeSpectrum.comap (DihedralLinearIdeal.affineConjRingHom n)
      (complexTupleSpectrumPoint x) = complexTupleSpectrumPoint (fun j => Complex.conjAe (x j))
  have h1 : complexTupleSpectrumPoint x = complexAlgebraPoint (MvPolynomial.aeval x) := by
    simpa only [MvPolynomial.aeval_X] using
      complexTupleSpectrumPoint_algHom (MvPolynomial.aeval x)
  have h2 : complexTupleSpectrumPoint (fun j => Complex.conjAe (x j)) =
      complexAlgebraPoint (MvPolynomial.aeval (fun j => Complex.conjAe (x j))) := by
    simpa only [MvPolynomial.aeval_X] using
      complexTupleSpectrumPoint_algHom (MvPolynomial.aeval (fun j => Complex.conjAe (x j)))
  rw [h1, h2]
  apply PrimeSpectrum.ext
  ext p
  change (MvPolynomial.aeval x) (DihedralLinearIdeal.affineConjRingHom n p) = 0 ↔
    (MvPolynomial.aeval (fun j => Complex.conjAe (x j))) p = 0
  have he := RingHom.congr_fun (DihedralDiagonal.conjAe_comp_aeval_comp_affineConj x) p
  change Complex.conjAe ((MvPolynomial.aeval x) (DihedralLinearIdeal.affineConjRingHom n p)) =
    (MvPolynomial.aeval (fun j => Complex.conjAe (x j))) p at he
  rw [← he]
  exact (map_eq_zero_iff Complex.conjAe Complex.conjAe.injective).symm

/-! ### Comparison with good linear actions and membership in `linearIdeal` -/

/-- A diagonal representation at level `N : ℕ+` with integer weights `a : Fin n → ℤ` is a
`GoodLinearAction n`. -/
def GoodLinearAction.diagonal {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) : GoodLinearAction n where
  N := N
  ρ := diagonalLinearRepresentation N a
  compatible ζ x i := by
    change Complex.conjAe (((ζ.val ^ a i : ℂˣ) : ℂ) * x i) =
      ((((ζ⁻¹).val ^ a i : ℂˣ) : ℂ)) * Complex.conjAe (x i)
    rw [map_mul]
    congr 1
    have h := RealCharacterBasis.conjAe_inv_zpow_rootOfUnity N ζ⁻¹ (a i)
    simpa only [inv_inv] using h

/-- At a common denominator `q_i = a_i / N`, `linearObject (GoodLinearAction.diagonal N a)` is
`δ̂`-equivariantly isomorphic to `diagonalObject (fun i => (a i : ℚ) / (N : ℕ))`. -/
def diagonalLinearIso {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    Iso (linearObject (GoodLinearAction.diagonal N a))
      (diagonalObject (fun i => (a i : ℚ) / (N : ℕ))) where
  rot := diagonalFiniteAffineIso N a
  commutes := by
    change (RealStructure.affine n).sigma.asIso.hom ≫
        (linearCoordinateSchemeIso (Pi.basisFun ℂ (Fin n)).equivFun).hom =
      (linearCoordinateSchemeIso (Pi.basisFun ℂ (Fin n)).equivFun).hom ≫
        (RealStructure.affine n).sigma.asIso.hom
    rw [RealStructure.affine_sigma_hom, linearCoordinateSchemeIso_hom, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact DihedralDiagonal.affineConjRingHom_comp_linearPolynomialMap_of_real
      (Pi.basisFun ℂ (Fin n)).equivFun.toLinearMap (fun _ _ => rfl)

/-- Every `diagonalObject q` is `δ̂`-equivariantly isomorphic to `linearObject a` for a good linear
`δ̂`-action `a : GoodLinearAction n` at a common denominator. -/
theorem diagonalObject_iso_linearObject {n : ℕ} (q : Fin n → ℚ) :
    ∃ a : GoodLinearAction n, Nonempty (Iso (diagonalObject q) (linearObject a)) := by
  obtain ⟨N, w, hw⟩ := rational_tuple_common_level n q
  have hq : q = fun i => (w i : ℚ) / (N : ℕ) := funext hw
  refine ⟨GoodLinearAction.diagonal N w, ?_⟩
  rw [hq]
  exact ⟨(diagonalLinearIso N w).symm⟩

/-- Every diagonal affine space difference `[diagonalObject q] − [affineTrivial n]` lies in
`linearIdeal` (equation (3.2)), because every rational diagonal action is a good linear action at
a common denominator. -/
theorem diagonalObject_sub_affineTrivial_mem_linearIdeal {n : ℕ} (q : Fin n → ℚ) :
    cls (diagonalObject q) - cls (affineTrivial n) ∈ linearIdeal := by
  obtain ⟨a, ⟨e⟩⟩ := diagonalObject_iso_linearObject q
  rw [cls_iso e]
  exact mem_linearIdeal a

/-- In the quotient ring `K^{δ̂} Var_ℝ`, every diagonal affine space `diagonalObject q` has the same
class as the trivial-rotation affine space `affineTrivial n`. -/
theorem clsK_diagonalObject {n : ℕ} (q : Fin n → ℚ) :
    clsK (diagonalObject q) = clsK (affineTrivial n) := by
  apply sub_eq_zero.mp
  change quotient (cls (diagonalObject q)) - quotient (cls (affineTrivial n)) = 0
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (diagonalObject_sub_affineTrivial_mem_linearIdeal q)

/-- The zero-weight diagonal affine space `diagonalObject (fun _ => 0)` is `δ̂`-equivariantly
isomorphic to `affineTrivial n`. -/
def diagonalObjectZeroIso (n : ℕ) :
    Iso (diagonalObject (fun _ : Fin n => (0 : ℚ))) (affineTrivial n) where
  rot :=
    { iso := CategoryTheory.Iso.refl (Spec (.of (MvPolynomial (Fin n) ℂ)))
      overC := Category.id_comp _
      equivariant := fun η => by
        change ((rationalAffineObject (fun _ : Fin n => (0 : ℚ))).action η).asIso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ 𝟙 _
        rw [DihedralDiagonal.rationalAffineObject_action_hom, Category.comp_id, Category.id_comp]
        have hid : rationalPolynomialAction (fun _ : Fin n => -(0 : ℚ)) η⁻¹ = AlgEquiv.refl := by
          apply AlgEquiv.ext
          intro p
          have hhom : rationalPolynomialHom (fun _ : Fin n => -(0 : ℚ)) η⁻¹ = AlgHom.id ℂ _ := by
            apply MvPolynomial.algHom_ext
            intro i
            simp [rationalPolynomialHom]
          exact AlgHom.congr_fun hhom p
        rw [hid]
        exact Spec.map_id _ }
  commutes := by
    change (RealStructure.affine n).sigma.asIso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ (RealStructure.affine n).sigma.asIso.hom
    rw [Category.comp_id, Category.id_comp]

/-- Real-compatible diagonalization of a good linear `δ̂`-action: using
`finite_cyclic_real_character_basis`, every `linearObject a` is `δ̂`-equivariantly isomorphic to
`diagonalObject q` for some rational weights `q : Fin r → ℚ`. -/
theorem linearObject_iso_diagonalObject {r : ℕ} (a : GoodLinearAction r) :
    ∃ q : Fin r → ℚ, Nonempty (Iso (linearObject a) (diagonalObject q)) := by
  obtain ⟨n, b, w, hfix, hw⟩ := finite_cyclic_real_character_basis a.N
    (linearRepresentation a.ρ) (Conjugation.pi r) (fun ζ x => a.compatible_fun ζ x)
  have hnr : n = r := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_fin] at h1
    exact h1.symm
  subst hnr
  let q : Fin n → ℚ := fun i => (w i : ℚ) / (a.N : ℕ)
  refine ⟨q, ⟨?_⟩⟩
  exact
    { rot := characterBasisAffineIso a.N a.ρ b w hw
      commutes := by
        change (RealStructure.affine n).sigma.asIso.hom ≫
            (linearCoordinateSchemeIso b.equivFun).hom =
          (linearCoordinateSchemeIso b.equivFun).hom ≫
            (RealStructure.affine n).sigma.asIso.hom
        rw [RealStructure.affine_sigma_hom, linearCoordinateSchemeIso_hom, ← Spec.map_comp,
          ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        exact DihedralDiagonal.affineConjRingHom_comp_linearPolynomialMap_of_real
          b.equivFun.toLinearMap
          (DihedralDiagonal.basis_equivFun_commutes_conj b hfix) }

/-! ### Equivariant closed affine embeddings into diagonal dihedral affine spaces -/

/-- Every affine dihedral variety admits a `δ̂`-equivariant closed immersion into `diagonalObject q`
for some rational weight tuple `q : Fin n → ℚ`.

This is the affine embedding theorem replacing the quotient variety `X / μ_n` in the surjectivity
argument of Remark 3.12 of *Motivic integration and Milnor fiber*. -/
theorem affine_diagonal_closed_embedding
    (X : Object) [IsAffine X.rot.scheme] :
    ∃ n : ℕ, ∃ q : Fin n → ℚ,
      ∃ f : Morphism X (diagonalObject q),
        IsClosedImmersion f.rot.hom := by
  let _ := EquivariantVariety.coordinateAlgebra X.rot
  let _ := EquivariantVariety.coordinateAlgebra_finiteType X.rot
  obtain ⟨N, ρ, hρ, hρC⟩ := X.rot.finite_level_overC
  let α := EquivariantVariety.coordinateAlgebraAction X.rot ρ hρC
  obtain ⟨n, x, w, hi, hEqui, hConj⟩ :=
    finite_cyclic_real_equivariant_affine_embedding N α
      (DihedralDiagonal.coordRealRingHom X)
      (DihedralDiagonal.coordRealRingHom_involutive X)
      (DihedralDiagonal.coordRealRingHom_algebraMap X)
      (DihedralDiagonal.coordRealRingHom_compat X N ρ hρ hρC)
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(X.rot.scheme, ⊤) := MvPolynomial.aeval x
  let F := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let q : Fin n → ℚ := fun i => ((-w i : ℤ) : ℚ) / (N : ℕ)
  have hFC : F ≫ (rationalAffineObject q).toC =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.rot.scheme, ⊤))) := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = _
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact φ.commutes c
  have hFE (g : rootsOfUnity (N : ℕ) ℂ) :
      (algebraSpecAction α g).asIso.hom ≫ F =
        F ≫ (algebraSpecAction (finiteDiagonalAlgebraAction N w) g).asIso.hom := by
    rw [algebraSpecAction_hom, algebraSpecAction_hom]
    dsimp only [F]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom (hEqui g⁻¹)
  have hTarget : (rationalAffineObject q).action =
      (algebraSpecAction (finiteDiagonalAlgebraAction N w)).comp (finiteRootProjection N) := by
    simpa only [neg_neg] using rationalAffineObject_common_level N (fun i => -w i)
  have hFConj : DihedralDiagonal.coordRealSpecHom X ≫ F =
      F ≫ (RealStructure.affine n).sigma.asIso.hom := by
    rw [← DihedralDiagonal.specMap_coordRealRingHom X, RealStructure.affine_sigma_hom]
    dsimp only [F]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact hConj
  let f : Morphism X (diagonalObject q) :=
    { rot :=
        { hom := X.rot.scheme.isoSpec.hom ≫ F
          overC := by
            change (X.rot.scheme.isoSpec.hom ≫ F) ≫ (rationalAffineObject q).toC = X.rot.toC
            rw [Category.assoc, hFC]
            exact EquivariantVariety.coordinateIso_overC X.rot
          equivariant := fun η => by
            change (X.rot.action η).asIso.hom ≫ (X.rot.scheme.isoSpec.hom ≫ F) =
              (X.rot.scheme.isoSpec.hom ≫ F) ≫ ((rationalAffineObject q).action η).asIso.hom
            rw [hρ, hTarget]
            change (ρ (finiteRootProjection N η)).asIso.hom ≫ (X.rot.scheme.isoSpec.hom ≫ F) =
              (X.rot.scheme.isoSpec.hom ≫ F) ≫
                (algebraSpecAction (finiteDiagonalAlgebraAction N w)
                  (finiteRootProjection N η)).asIso.hom
            rw [← Category.assoc, EquivariantVariety.coordinateIso_equivariant X.rot ρ hρC,
              Category.assoc, hFE, ← Category.assoc] }
      commutes := by
        change X.real.sigma.asIso.hom ≫ (X.rot.scheme.isoSpec.hom ≫ F) =
          (X.rot.scheme.isoSpec.hom ≫ F) ≫ (RealStructure.affine n).sigma.asIso.hom
        have hσ : X.real.sigma.asIso.hom ≫ X.rot.scheme.isoSpec.hom =
            X.rot.scheme.isoSpec.hom ≫ DihedralDiagonal.coordRealSpecHom X := by
          unfold DihedralDiagonal.coordRealSpecHom
          simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        rw [← Category.assoc, hσ, Category.assoc, hFConj, ← Category.assoc] }
  have : IsClosedImmersion F := hi
  exact ⟨n, q, f, inferInstanceAs (IsClosedImmersion (X.rot.scheme.isoSpec.hom ≫ F))⟩

end DihedralVariety

end MotivicMilnor.Section3
