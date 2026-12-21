import MilnorSection3.Variety.DihedralRing
import FubiniTheorems.Decomposition.LinearAffineActions

/-!
# Section 3 · The linear-action ideal and the Grothendieck ring `K^{δ̂} Var_ℝ`

Formalization of the end of Definition 3.4 and equation (3.2) of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* reusable affine real-structure constructors (`RealStructure.specComplexVariety`,
  `RealStructure.ofSpecRingInvolution`, `RealStructure.ofSpecConjLinearInvolution`,
  `RealForm.ofSpecRingInvolution`, `RealForm.ofSpecConjLinearInvolution`) producing a
  `RealStructure` and `RealForm.Object` on `Spec A` from any conjugate-linear ring involution of a
  finitely generated reduced `ℂ`-algebra `A`;
* the canonical real structure on affine space `𝔸^n_ℂ = Spec ℂ[X_0, …, X_{n-1}]` induced by
  coefficientwise complex conjugation (`RealStructure.affine n`, `RealForm.affine n`), together
  with the identification of its complex points with `Fin n → ℂ`
  (`RealForm.affineComplexPointEquiv n`) under which `RealForm.conjPoint` is coordinatewise complex
  conjugation (`RealForm.affineComplexPointEquiv_conjPoint`) and its real points are `Fin n → ℝ`
  (`RealForm.affinePointEquiv n`);
* good linear `δ̂`-actions on `𝔸^n_ℂ` (`DihedralVariety.GoodLinearAction n`): a finite level
  `N : ℕ+` and a `ℂ`-linear representation `ρ : μ_N →* GL_n(ℂ)` compatible with coordinatewise
  complex conjugation (`conj (ρ ζ x) = ρ ζ⁻¹ (conj x)`, Lemma 3.3);
* the corresponding dihedral variety `DihedralVariety.linearObject a` (whose rotation object is
  `finiteLinearAffineObject a.N a.ρ` and whose real structure is `RealStructure.affine n`) and the
  trivial-rotation affine space `DihedralVariety.affineTrivial n = (𝔸^n_ℂ, c)`, together with the
  exact equality of underlying real forms
  `(linearObject a).toRealForm = (affineTrivial n).toRealForm` and the dihedral isomorphism
  between the linear object of the trivial representation and `affineTrivial n`
  (`linearObjectTrivialAtIso`, `linearObjectTrivialIso`);
* the linear-action ideal in the paper's exact form (3.2) (`DihedralVariety.linearRelations`,
  `DihedralVariety.linearIdeal`) and its equality with the ideal spanned by the unmultiplied
  differences `[linearObject a] - [affineTrivial n]` (`DihedralVariety.linearIdeal_eq_span_unit`);
* the quotient ring `DihedralVariety.K := Raw ⧸ linearIdeal`, its quotient homomorphism
  `DihedralVariety.quotient`, class map `DihedralVariety.clsK` with all scissor-multiplicative and
  linear-action identities (`clsK_iso`, `clsK_empty`, `clsK_pointObject`, `clsK_unit`, `clsK_mul`,
  `clsK_product`, `clsK_scissor`, `clsK_linear`, `clsK_linear_self`), universal property (`liftK`,
  `liftK_clsK`, `homK_ext`), and the paper-level abbreviation `KDeltaHatVarR` in
  `MotivicMilnor.Section3`.

## Namespace conventions

* Reusable affine real-structure constructors live in `MotivicMilnor.Section3.RealStructure` and
  `MotivicMilnor.Section3.RealForm`.
* Auxiliary technical lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralLinearIdeal`.
* Linear actions, linear objects, the ideal, and the quotient ring API live in
  `MotivicMilnor.Section3.DihedralVariety`.
* The paper-level abbreviation `KDeltaHatVarR` lives in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

/-! ### Reusable affine real-structure constructors on `Spec A` -/

namespace RealStructure

/-- The affine complex variety `Spec A` associated to a finitely generated reduced `ℂ`-algebra `A`,
with structure morphism induced by `algebraMap ℂ A`. -/
def specComplexVariety (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A] : ComplexVariety where
  scheme := Spec (.of A)
  toC := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  locally_finite_type := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ A)
  compact := inferInstance
  separated := inferInstance
  reduced := inferInstance

/-- Construct an algebraic `RealStructure` on `Spec A` from an involutive ring endomorphism
`σ : A →+* A` satisfying `σ (algebraMap ℂ A z) = algebraMap ℂ A (conj z)`.

This reusable constructor handles any affine complex variety `Spec A` whose real structure is
presented by a conjugate-linear ring involution on its coordinate algebra. -/
def ofSpecRingInvolution (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A]
    (σ : A →+* A) (hinv : Function.Involutive σ)
    (hconj : ∀ z : ℂ, σ (algebraMap ℂ A z) = algebraMap ℂ A (Complex.conjAe z)) :
    RealStructure (specComplexVariety A) :=
  let m : Spec (.of A) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom σ)
  have hm_sq : m ≫ m = 𝟙 (Spec (.of A)) := by
    dsimp only [m]
    rw [← Spec.map_comp]
    have hcomp : CommRingCat.ofHom σ ≫ CommRingCat.ofHom σ = 𝟙 (CommRingCat.of A) := by
      ext a
      exact hinv a
    rw [hcomp, Spec.map_id]
  let σAut : Aut (Spec (.of A)) :=
    Aut.of
      { hom := m
        inv := m
        hom_inv_id := hm_sq
        inv_hom_id := hm_sq }
  { sigma := σAut
    overConj := by
      change m ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ≫ specConj
      dsimp only [m]
      unfold specConj
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext z
      exact hconj z
    sq := by
      apply Aut.ext
      apply CategoryTheory.Iso.ext
      exact hm_sq }

@[simp]
theorem ofSpecRingInvolution_sigma_hom (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A]
    (σ : A →+* A) (hinv : Function.Involutive σ)
    (hconj : ∀ z : ℂ, σ (algebraMap ℂ A z) = algebraMap ℂ A (Complex.conjAe z)) :
    (ofSpecRingInvolution A σ hinv hconj).sigma.asIso.hom = Spec.map (CommRingCat.ofHom σ) :=
  rfl

/-- Construct an algebraic `RealStructure` on `Spec A` from a conjugate-linear ring involution
`σ : A ≃+* A` of a finitely generated reduced `ℂ`-algebra `A`. -/
def ofSpecConjLinearInvolution (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A]
    (σ : A ≃+* A) (hinv : Function.Involutive σ)
    (hsemi : ∀ (z : ℂ) (a : A), σ (z • a) = Complex.conjAe z • σ a) :
    RealStructure (specComplexVariety A) :=
  ofSpecRingInvolution A σ.toRingHom hinv (fun z => by
    change σ (algebraMap ℂ A z) = algebraMap ℂ A (Complex.conjAe z)
    have h := hsemi z (1 : A)
    simpa only [Algebra.smul_def, mul_one, map_one] using h)

@[simp]
theorem ofSpecConjLinearInvolution_sigma_hom (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A]
    (σ : A ≃+* A) (hinv : Function.Involutive σ)
    (hsemi : ∀ (z : ℂ) (a : A), σ (z • a) = Complex.conjAe z • σ a) :
    (ofSpecConjLinearInvolution A σ hinv hsemi).sigma.asIso.hom =
      Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  rfl

end RealStructure

namespace RealForm

/-- Construct an affine `RealForm.Object` on `Spec A` from an involutive ring endomorphism
`σ : A →+* A` satisfying `σ (algebraMap ℂ A z) = algebraMap ℂ A (conj z)`. -/
def ofSpecRingInvolution (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A]
    (σ : A →+* A) (hinv : Function.Involutive σ)
    (hconj : ∀ z : ℂ, σ (algebraMap ℂ A z) = algebraMap ℂ A (Complex.conjAe z)) :
    Object where
  X := RealStructure.specComplexVariety A
  real := RealStructure.ofSpecRingInvolution A σ hinv hconj
  good _ := ⟨⊤, @isAffineOpen_top (Spec (.of A)) inferInstance, trivial, trivial⟩

/-- Construct an affine `RealForm.Object` on `Spec A` from a conjugate-linear ring involution
`σ : A ≃+* A` of a finitely generated reduced `ℂ`-algebra `A`. -/
def ofSpecConjLinearInvolution (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A]
    (σ : A ≃+* A) (hinv : Function.Involutive σ)
    (hsemi : ∀ (z : ℂ) (a : A), σ (z • a) = Complex.conjAe z • σ a) :
    Object where
  X := RealStructure.specComplexVariety A
  real := RealStructure.ofSpecConjLinearInvolution A σ hinv hsemi
  good _ := ⟨⊤, @isAffineOpen_top (Spec (.of A)) inferInstance, trivial, trivial⟩

end RealForm

/-! ### Auxiliary algebra lemmas for affine space conjugation and linear actions -/

namespace DihedralVariety

namespace DihedralLinearIdeal

/-- Coefficientwise complex conjugation on the `n`-variable complex polynomial ring
`ℂ[X_0, …, X_{n-1}]`. -/
def affineConjRingHom (n : ℕ) : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map Complex.conjAe.toRingHom

@[simp]
theorem affineConjRingHom_C (n : ℕ) (z : ℂ) :
    affineConjRingHom n (MvPolynomial.C z) = MvPolynomial.C (Complex.conjAe z) :=
  MvPolynomial.map_C _ z

@[simp]
theorem affineConjRingHom_X (n : ℕ) (i : Fin n) :
    affineConjRingHom n (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ i

theorem affineConjRingHom_involutive (n : ℕ) : Function.Involutive (affineConjRingHom n) := by
  intro p
  unfold affineConjRingHom
  rw [MvPolynomial.map_map]
  have hid : Complex.conjAe.toRingHom.comp Complex.conjAe.toRingHom = RingHom.id ℂ := by
    ext z
    exact Complex.conj_conj z
  rw [hid, MvPolynomial.map_id]

theorem affineConjRingHom_algebraMap (n : ℕ) (z : ℂ) :
    affineConjRingHom n (algebraMap ℂ (MvPolynomial (Fin n) ℂ) z) =
      algebraMap ℂ (MvPolynomial (Fin n) ℂ) (Complex.conjAe z) :=
  affineConjRingHom_C n z

/-- Coefficientwise conjugation fixes the standard basis vector `Pi.single j 1 : Fin n → ℂ`. -/
theorem conj_pi_single_one (n : ℕ) (j : Fin n) :
    (fun k => Complex.conjAe ((Pi.single j (1 : ℂ) : Fin n → ℂ) k)) =
      (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
  funext k
  by_cases h : k = j
  · subst h
    simp
  · simp [h]

/-- Explicit formula for the scheme automorphism of `finiteLinearAffineObject N ρ` induced by
`η : μ̂`: double contravariance cancels, so it is `Spec.map` of `linearPolynomialMap (ρ (π_N η))`. -/
theorem finiteLinearAffineObject_action_hom {n : ℕ} (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) (η : muHat) :
    ((finiteLinearAffineObject N ρ).action η).asIso.hom =
      Spec.map (CommRingCat.ofHom
        (linearPolynomialMap (ρ (finiteRootProjection N η)).toLinearMap).toRingHom) := by
  change (algebraSpecAction (linearPolynomialAction ρ) (finiteRootProjection N η)).asIso.hom = _
  rw [algebraSpecAction_hom]
  change Spec.map (CommRingCat.ofHom
    (linearPolynomialEquiv (ρ ((finiteRootProjection N η)⁻¹)⁻¹)).toRingHom) = _
  rw [inv_inv]
  rfl

/-- Conjugation by `affineConjRingHom n` intertwines `linearPolynomialMap (ρ ζ)` with
`linearPolynomialMap (ρ ζ⁻¹)` whenever `ρ` satisfies the Lemma 3.3 compatibility with coordinatewise
complex conjugation. -/
theorem affineConjRingHom_comp_linearPolynomialMap {n : ℕ} (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)))
    (hcompat : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ) (i : Fin n),
      Complex.conjAe (ρ ζ x i) = ρ ζ⁻¹ (fun j => Complex.conjAe (x j)) i)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    (affineConjRingHom n).comp
        ((linearPolynomialMap (ρ ζ).toLinearMap).toRingHom.comp (affineConjRingHom n)) =
      (linearPolynomialMap (ρ ζ⁻¹).toLinearMap).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change affineConjRingHom n
        ((linearPolynomialMap (ρ ζ).toLinearMap)
          (affineConjRingHom n (MvPolynomial.C z))) =
      (linearPolynomialMap (ρ ζ⁻¹).toLinearMap) (MvPolynomial.C z)
    rw [affineConjRingHom_C, linearPolynomialMap, linearPolynomialMap,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    change affineConjRingHom n (MvPolynomial.C (Complex.conjAe z)) = MvPolynomial.C z
    rw [affineConjRingHom_C]
    congr 1
    exact Complex.conj_conj z
  · intro i
    simp only [RingHom.comp_apply, affineConjRingHom_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, linearPolynomialMap, MvPolynomial.aeval_X, map_sum, map_mul,
      affineConjRingHom_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    change Complex.conjAe (ρ ζ (Pi.single j 1) i) = ρ ζ⁻¹ (Pi.single j 1) i
    rw [hcompat ζ (Pi.single j 1) i, conj_pi_single_one n j]

end DihedralLinearIdeal

end DihedralVariety

/-! ### Canonical real structure of affine space `𝔸^n_ℂ` and its points -/

namespace RealStructure

/-- The complex variety `𝔸^n_ℂ = Spec ℂ[X_0, …, X_{n-1}]`. -/
def affineComplexVariety (n : ℕ) : ComplexVariety :=
  specComplexVariety (MvPolynomial (Fin n) ℂ)

/-- The canonical algebraic real structure on `𝔸^n_ℂ = 𝔸^n_ℝ ⊗_ℝ ℂ`, induced by coefficientwise
complex conjugation on `ℂ[X_0, …, X_{n-1}]`. -/
def affine (n : ℕ) : RealStructure (affineComplexVariety n) :=
  ofSpecRingInvolution (MvPolynomial (Fin n) ℂ)
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom_involutive n)
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom_algebraMap n)

@[simp]
theorem affine_sigma_hom (n : ℕ) :
    (affine n).sigma.asIso.hom =
      Spec.map (CommRingCat.ofHom (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)) :=
  rfl

end RealStructure

namespace RealForm

/-- Complex affine `n`-space `(𝔸^n_ℂ, c)` equipped with its canonical real structure. -/
def affine (n : ℕ) : Object :=
  ofSpecRingInvolution (MvPolynomial (Fin n) ℂ)
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom_involutive n)
    (DihedralVariety.DihedralLinearIdeal.affineConjRingHom_algebraMap n)

/-- Canonical identification of the complex points `𝔸^n_ℂ(ℂ)` with `Fin n → ℂ`. -/
def affineComplexPointEquiv (n : ℕ) : (affine n).X.Point (K := ℂ) ≃ (Fin n → ℂ) where
  toFun p i := specOverAlgHom p.val p.property (MvPolynomial.X i)
  invFun x :=
    ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom), by
      change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
      rw [← Spec.map_comp]
      congr 1
      ext z
      exact (MvPolynomial.aeval x).commutes z⟩
  left_inv p := by
    apply Subtype.ext
    have hφ : MvPolynomial.aeval (fun i => specOverAlgHom p.val p.property (MvPolynomial.X i)) =
        specOverAlgHom p.val p.property := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval _).toRingHom) = p.val
    rw [hφ, specOverAlgHom_map]
  right_inv x := by
    funext i
    have hφ : specOverAlgHom (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom))
        (by
          rw [← Spec.map_comp]
          congr 1
          ext z
          exact (MvPolynomial.aeval x).commutes z) = MvPolynomial.aeval x := by
      apply specMapAlgHom_injective
      exact specOverAlgHom_map _ _
    change (specOverAlgHom _ _) (MvPolynomial.X i) = x i
    rw [hφ, MvPolynomial.aeval_X]

/-- On complex points identified with `Fin n → ℂ`, the canonical real structure `RealForm.affine n`
acts as coordinatewise complex conjugation. -/
theorem conjPoint_affineComplexPointEquiv_symm (n : ℕ) (x : Fin n → ℂ) :
    conjPoint (affine n) ((affineComplexPointEquiv n).symm x) =
      (affineComplexPointEquiv n).symm (fun i => Complex.conjAe (x i)) := by
  apply Subtype.ext
  change specConj ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun i => Complex.conjAe (x i))).toRingHom)
  unfold specConj
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro z
    change Complex.conjAe
        ((MvPolynomial.aeval x) (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
          (MvPolynomial.C z))) =
      (MvPolynomial.aeval (fun i => Complex.conjAe (x i))) (MvPolynomial.C z)
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C, MvPolynomial.aeval_C,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
    exact Complex.conj_conj z
  · intro i
    change Complex.conjAe
        ((MvPolynomial.aeval x) (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
          (MvPolynomial.X i))) =
      (MvPolynomial.aeval (fun j => Complex.conjAe (x j))) (MvPolynomial.X i)
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]

/-- Under `affineComplexPointEquiv n : 𝔸^n_ℂ(ℂ) ≃ (Fin n → ℂ)`, the real-structure involution
`conjPoint (RealForm.affine n)` is coordinatewise complex conjugation. -/
theorem affineComplexPointEquiv_conjPoint (n : ℕ) (p : (affine n).X.Point (K := ℂ)) :
    affineComplexPointEquiv n (conjPoint (affine n) p) =
      fun i => Complex.conjAe (affineComplexPointEquiv n p i) := by
  have hp := conjPoint_affineComplexPointEquiv_symm n (affineComplexPointEquiv n p)
  rw [(affineComplexPointEquiv n).symm_apply_apply] at hp
  rw [hp, (affineComplexPointEquiv n).apply_symm_apply]

/-- The real points of `(𝔸^n_ℂ, c)` are canonically identified with `Fin n → ℝ`. -/
def affinePointEquiv (n : ℕ) : Point (affine n) ≃ (Fin n → ℝ) where
  toFun p i := (affineComplexPointEquiv n p.val i).re
  invFun r :=
    ⟨(affineComplexPointEquiv n).symm (fun i => (r i : ℂ)), by
      rw [conjPoint_affineComplexPointEquiv_symm]
      congr 1
      funext i
      exact Complex.conj_ofReal (r i)⟩
  left_inv p := by
    apply Subtype.ext
    apply (affineComplexPointEquiv n).injective
    rw [(affineComplexPointEquiv n).apply_symm_apply]
    funext i
    have hfix : Complex.conjAe (affineComplexPointEquiv n p.val i) =
        affineComplexPointEquiv n p.val i := by
      have h := congrFun (affineComplexPointEquiv_conjPoint n p.val) i
      rw [p.property] at h
      exact h.symm
    exact Complex.conj_eq_iff_re.mp hfix
  right_inv r := by
    funext i
    change (affineComplexPointEquiv n ((affineComplexPointEquiv n).symm (fun j => (r j : ℂ))) i).re =
      r i
    rw [(affineComplexPointEquiv n).apply_symm_apply]
    exact Complex.ofReal_re (r i)

end RealForm

/-! ### Good linear `δ̂`-actions on `𝔸^n_ℂ` and their dihedral varieties -/

namespace DihedralVariety

/-- A good linear `δ̂`-action on complex affine space `𝔸^n_ℂ`, in the sense of Definition 3.4 and
equation (3.2) of *Motivic integration and Milnor fiber*.

Why this structure is exactly a good linear `δ̂`-action on `𝔸^n_ℂ`:
* *good* (Definition 3.4) requires the `δ̂`-action to factor through some finite dihedral group
  `δ_N` and its induced `Gal(ℂ / ℝ)`-action to be the canonical antiholomorphic involution `c` on
  `𝔸^n_ℂ` (coordinatewise complex conjugation);
* *linear* requires `μ̂` to act through `μ_N` by `ℂ`-linear automorphisms `ρ : μ_N →* GL_n(ℂ)`;
* by Lemma 3.3, the semidirect product relation `c ζ c = ζ⁻¹` in `δ_N = Gal(ℂ / ℝ) ⋉ μ_N` is
  equivalent to `conj (ρ ζ x) = ρ ζ⁻¹ (conj x)` for all `ζ ∈ μ_N` and `x ∈ ℂ^n`. -/
structure GoodLinearAction (n : ℕ) where
  /-- The finite level `N : ℕ+` through which the `μ̂`-action factors. -/
  N : ℕ+
  /-- The finite-level `ℂ`-linear representation `ρ : μ_N →* GL_n(ℂ)`. -/
  ρ : rootsOfUnity (N : ℕ) ℂ →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
  /-- Compatibility with coordinatewise complex conjugation (Lemma 3.3):
  `conj (ρ ζ x) = ρ ζ⁻¹ (conj x)`. -/
  compatible :
    ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ) (i : Fin n),
      Complex.conjAe (ρ ζ x i) =
        ρ ζ⁻¹ (fun j => Complex.conjAe (x j)) i

namespace GoodLinearAction

/-- Function-level form of the Lemma 3.3 compatibility condition for a `GoodLinearAction`. -/
theorem compatible_fun {n : ℕ} (a : GoodLinearAction n)
    (ζ : rootsOfUnity (a.N : ℕ) ℂ) (x : Fin n → ℂ) :
    (fun i => Complex.conjAe (a.ρ ζ x i)) = a.ρ ζ⁻¹ (fun j => Complex.conjAe (x j)) :=
  funext (a.compatible ζ x)

/-- The trivial good linear `δ̂`-action on `𝔸^n_ℂ` viewed at a chosen finite level `N : ℕ+`. -/
def trivialAt (n : ℕ) (N : ℕ+) : GoodLinearAction n where
  N := N
  ρ := 1
  compatible _ _ _ := rfl

/-- The trivial good linear `δ̂`-action on `𝔸^n_ℂ` (at level `1`). -/
def trivial (n : ℕ) : GoodLinearAction n :=
  trivialAt n 1

end GoodLinearAction

/-- The dihedral variety `(𝔸^n_ℂ, ĥ)` associated to a good linear `δ̂`-action `a : GoodLinearAction n`:
its rotation object is `finiteLinearAffineObject a.N a.ρ` and its real structure is the canonical
antiholomorphic involution `RealStructure.affine n`. -/
def linearObject {n : ℕ} (a : GoodLinearAction n) : Object where
  rot := finiteLinearAffineObject a.N a.ρ
  real := RealStructure.affine n
  inversion η := by
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    change (RealStructure.affine n).sigma.asIso.hom ≫
        ((finiteLinearAffineObject a.N a.ρ).action η).asIso.hom ≫
        (RealStructure.affine n).sigma.asIso.hom =
      ((finiteLinearAffineObject a.N a.ρ).action η⁻¹).asIso.hom
    rw [RealStructure.affine_sigma_hom,
      DihedralLinearIdeal.finiteLinearAffineObject_action_hom,
      DihedralLinearIdeal.finiteLinearAffineObject_action_hom,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    rw [map_inv]
    exact DihedralLinearIdeal.affineConjRingHom_comp_linearPolynomialMap
      a.N a.ρ a.compatible (finiteRootProjection a.N η)
  good _ := ⟨⊤, @isAffineOpen_top (Spec (.of (MvPolynomial (Fin n) ℂ))) inferInstance,
    fun _ => trivial, fun _ => trivial⟩

/-- Complex affine space `(𝔸^n_ℂ, c)` with its canonical real structure and the trivial `μ̂`-action. -/
def affineTrivial (n : ℕ) : Object :=
  trivialAction (RealForm.affine n)

@[simp]
theorem linearObject_rot {n : ℕ} (a : GoodLinearAction n) :
    (linearObject a).rot = finiteLinearAffineObject a.N a.ρ :=
  rfl

@[simp]
theorem linearObject_toRealForm {n : ℕ} (a : GoodLinearAction n) :
    (linearObject a).toRealForm = RealForm.affine n :=
  rfl

@[simp]
theorem affineTrivial_toRealForm (n : ℕ) :
    (affineTrivial n).toRealForm = RealForm.affine n :=
  rfl

/-- Forgetting the `μ̂`-action identifies `(𝔸^n_ℂ, ĥ)` and `(𝔸^n_ℂ, c)` with the exact same real
form `RealForm.affine n`. -/
theorem linearObject_toRealForm_eq_affineTrivial {n : ℕ} (a : GoodLinearAction n) :
    (linearObject a).toRealForm = (affineTrivial n).toRealForm :=
  rfl

/-- On complex points identified with `Fin n → ℂ`, the `μ̂`-action of `linearObject a` acts by
`x ↦ a.ρ (finiteRootProjection a.N η) x`. -/
theorem linearObject_rot_point_apply {n : ℕ} (a : GoodLinearAction n) (η : muHat)
    (x : Fin n → ℂ) :
    ((RealForm.affineComplexPointEquiv n).symm x).val ≫ ((linearObject a).rot.action η).asIso.hom =
      ((RealForm.affineComplexPointEquiv n).symm (a.ρ (finiteRootProjection a.N η) x)).val := by
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      ((finiteLinearAffineObject a.N a.ρ).action η).asIso.hom =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (a.ρ (finiteRootProjection a.N η) x)).toRingHom)
  rw [DihedralLinearIdeal.finiteLinearAffineObject_action_hom, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom
    (linearPolynomialMap_point (a.ρ (finiteRootProjection a.N η)).toLinearMap x)

/-- The linear object of the trivial representation at any level `N : ℕ+` is `δ̂`-equivariantly
isomorphic to `affineTrivial n`. -/
def linearObjectTrivialAtIso (n : ℕ) (N : ℕ+) :
    Iso (linearObject (GoodLinearAction.trivialAt n N)) (affineTrivial n) where
  rot :=
    { iso := CategoryTheory.Iso.refl (Spec (.of (MvPolynomial (Fin n) ℂ)))
      overC := Category.id_comp _
      equivariant := fun η => by
        change ((finiteLinearAffineObject N (1 : rootsOfUnity (N : ℕ) ℂ →*
            ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)))).action η).asIso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ 𝟙 _
        rw [DihedralLinearIdeal.finiteLinearAffineObject_action_hom, Category.comp_id,
          Category.id_comp]
        have h1 :
            linearPolynomialMap ((1 : rootsOfUnity (N : ℕ) ℂ →*
              ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) (finiteRootProjection N η)).toLinearMap =
              AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
          simpa using linearPolynomialMap_id n
        rw [h1]
        exact Spec.map_id _ }
  commutes := by
    change (RealStructure.affine n).sigma.asIso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ (RealStructure.affine n).sigma.asIso.hom
    rw [Category.comp_id, Category.id_comp]

/-- The linear object of the trivial good linear action is `δ̂`-equivariantly isomorphic to
`affineTrivial n`. -/
def linearObjectTrivialIso (n : ℕ) :
    Iso (linearObject (GoodLinearAction.trivial n)) (affineTrivial n) :=
  linearObjectTrivialAtIso n 1

/-! ### The linear-action ideal (equation (3.2)) -/

/-- The generating set of equation (3.2) in `K^{♭, δ̂} Var_ℝ`:
`[𝐗 × (𝔸^n_ℂ, ĥ)] − [𝐗 × (𝔸^n_ℂ, c)]` for any dihedral variety `𝐗` and good linear `δ̂`-action
`ĥ` on `𝔸^n_ℂ`.

Formalizes the generators (3.2) in Definition 3.4 of *Motivic integration and Milnor fiber*. -/
def linearRelations : Set Raw :=
  {z | ∃ (X : Object) (n : ℕ) (a : GoodLinearAction n),
    z = cls (product X (linearObject a)) - cls (product X (affineTrivial n))}

/-- The linear-action ideal in `K^{♭, δ̂} Var_ℝ`, generated by the relations (3.2).

Formalizes the ideal in Definition 3.4 of *Motivic integration and Milnor fiber*. -/
def linearIdeal : Ideal Raw :=
  Ideal.span linearRelations

/-- Every product linear-action difference (3.2) lies in `linearIdeal`. -/
theorem mem_linearIdeal_product (X : Object) {n : ℕ} (a : GoodLinearAction n) :
    cls (product X (linearObject a)) - cls (product X (affineTrivial n)) ∈ linearIdeal :=
  Ideal.subset_span ⟨X, n, a, rfl⟩

/-- Every unmultiplied linear-action difference `[linearObject a] - [affineTrivial n]` lies in
`linearIdeal`. -/
theorem mem_linearIdeal {n : ℕ} (a : GoodLinearAction n) :
    cls (linearObject a) - cls (affineTrivial n) ∈ linearIdeal := by
  have h := mem_linearIdeal_product pointObject a
  simpa only [cls_mul, cls_pointObject, one_mul] using h

/-- The linear-action ideal generated by the product relations (3.2) is equally generated by the
unmultiplied differences `[(𝔸^n_ℂ, ĥ)] − [(𝔸^n_ℂ, c)]`. -/
theorem linearIdeal_eq_span_unit :
    linearIdeal =
      Ideal.span {z : Raw | ∃ (n : ℕ) (a : GoodLinearAction n),
        z = cls (linearObject a) - cls (affineTrivial n)} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨X, n, a, rfl⟩
    rw [cls_mul, cls_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ (cls X) (Ideal.subset_span ⟨n, a, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨n, a, rfl⟩
    exact mem_linearIdeal a

/-! ### The quotient ring `DihedralVariety.K` (`K^{δ̂} Var_ℝ`) and its universal property -/

/-- The Grothendieck ring `K^{δ̂} Var_ℝ`, defined as the quotient of `DihedralVariety.Raw`
(`K^{♭, δ̂} Var_ℝ`) by `DihedralVariety.linearIdeal`.

Formalizes the end of Definition 3.4 of *Motivic integration and Milnor fiber*.

Difference from the paper's wording: `DihedralVariety.Raw` is constructed on the working category
with affine-orbit neighborhoods instead of quasi-projectivity (every quasi-projective variety
satisfies this condition, which is what the constructions use). -/
abbrev K := Raw ⧸ linearIdeal

/-- The canonical quotient ring homomorphism `K^{♭, δ̂} Var_ℝ →+* K^{δ̂} Var_ℝ`. -/
def quotient : Raw →+* K :=
  Ideal.Quotient.mk linearIdeal

/-- The quotient map `quotient : Raw →+* K` is surjective. -/
theorem quotient_surjective : Function.Surjective quotient :=
  Ideal.Quotient.mk_surjective

/-- The kernel of `quotient : Raw →+* K` is `linearIdeal`. -/
theorem ker_quotient : RingHom.ker quotient = linearIdeal :=
  Ideal.mk_ker

/-- The class `[𝐗]` of a dihedral variety `𝐗` in the quotient ring `DihedralVariety.K`
(`K^{δ̂} Var_ℝ`). -/
def clsK (X : Object) : K :=
  quotient (cls X)

@[simp]
theorem quotient_cls (X : Object) : quotient (cls X) = clsK X :=
  rfl

/-! ### Class identities in `DihedralVariety.K` -/

theorem clsK_iso {X Y : Object} (e : Iso X Y) : clsK X = clsK Y :=
  congrArg quotient (cls_iso e)

@[simp]
theorem clsK_emptyObject : clsK emptyObject = 0 := by
  rw [clsK, cls_emptyObject, map_zero]

theorem clsK_empty (X : Object) (h : IsEmpty X.rot.scheme) : clsK X = 0 := by
  rw [clsK, cls_empty X h, map_zero]

@[simp]
theorem clsK_pointObject : clsK pointObject = 1 := by
  rw [clsK, cls_pointObject, map_one]

theorem clsK_unit (X : Object) (h : IsIso X.rot.toC) : clsK X = 1 := by
  rw [clsK, cls_unit X h, map_one]

theorem clsK_mul (X Y : Object) : clsK (product X Y) = clsK X * clsK Y := by
  rw [clsK, cls_mul, map_mul]
  rfl

theorem clsK_product {P X Y : Object} (p : ProductPresentation P X Y) :
    clsK P = clsK X * clsK Y := by
  rw [clsK, cls_product p, map_mul]
  rfl

theorem clsK_scissor {X Y Z : Object} (h : ClosedOpen X Y Z) :
    clsK X = clsK Y + clsK Z := by
  rw [clsK, cls_scissor h, map_add]
  rfl

theorem clsK_closeds (X : Object) (Z : Closeds X.rot.scheme)
    (hZ : X.Invariant (Z : Set X.rot.scheme)) :
    clsK X = clsK (closedObject X Z hZ) + clsK (closedComplementObject X Z hZ) :=
  clsK_scissor (closedOpen_of_closeds X Z hZ)

theorem clsK_closedImmersion {X Z : Object} (i : Morphism Z X) [IsClosedImmersion i.rot.hom] :
    clsK X = clsK Z + clsK (complementObject i) :=
  clsK_scissor (closedOpen_of_closedImmersion i)

theorem clsK_immersed_eq {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] (h : Set.range f.rot.hom = Set.range g.rot.hom) :
    clsK Y = clsK Z :=
  clsK_iso (immersionIso f g h)

/-- Equation (3.2) in `K^{δ̂} Var_ℝ`: for every dihedral variety `X` and every good linear
`δ̂`-action `a` on `𝔸^n_ℂ`, `[X × (𝔸^n_ℂ, ĥ)] = [X × (𝔸^n_ℂ, c)]`.

Formalizes equation (3.2) in Definition 3.4 of *Motivic integration and Milnor fiber*. -/
theorem clsK_linear (X : Object) {n : ℕ} (a : GoodLinearAction n) :
    clsK (product X (linearObject a)) = clsK (product X (affineTrivial n)) := by
  apply sub_eq_zero.mp
  change quotient (cls (product X (linearObject a))) -
      quotient (cls (product X (affineTrivial n))) = 0
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_linearIdeal_product X a)

/-- Unmultiplied form of (3.2) in `K^{δ̂} Var_ℝ`: `[(𝔸^n_ℂ, ĥ)] = [(𝔸^n_ℂ, c)]`. -/
theorem clsK_linear_self {n : ℕ} (a : GoodLinearAction n) :
    clsK (linearObject a) = clsK (affineTrivial n) := by
  apply sub_eq_zero.mp
  change quotient (cls (linearObject a)) - quotient (cls (affineTrivial n)) = 0
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_linearIdeal a)

/-! ### Universal property of `DihedralVariety.K` -/

/-- Universal property of `DihedralVariety.K`: a ring homomorphism `f : Raw →+* R` sending
`[linearObject a]` to `[affineTrivial n]` for every good linear `δ̂`-action `a` kills `linearIdeal`
and descends uniquely to a ring homomorphism `K →+* R`. -/
def liftK {R : Type*} [CommRing R] (f : Raw →+* R)
    (hf : ∀ (n : ℕ) (a : GoodLinearAction n),
      f (cls (linearObject a)) = f (cls (affineTrivial n))) :
    K →+* R :=
  Ideal.Quotient.lift linearIdeal f (by
    intro z hz
    have hle : linearIdeal ≤ RingHom.ker f := by
      rw [linearIdeal_eq_span_unit]
      apply Ideal.span_le.mpr
      rintro _ ⟨n, a, rfl⟩
      change f (cls (linearObject a) - cls (affineTrivial n)) = 0
      rw [map_sub, hf n a, sub_self]
    exact hle hz)

@[simp]
theorem liftK_quotient {R : Type*} [CommRing R] (f : Raw →+* R)
    (hf : ∀ (n : ℕ) (a : GoodLinearAction n),
      f (cls (linearObject a)) = f (cls (affineTrivial n)))
    (x : Raw) :
    liftK f hf (quotient x) = f x :=
  rfl

@[simp]
theorem liftK_clsK {R : Type*} [CommRing R] (f : Raw →+* R)
    (hf : ∀ (n : ℕ) (a : GoodLinearAction n),
      f (cls (linearObject a)) = f (cls (affineTrivial n)))
    (X : Object) :
    liftK f hf (clsK X) = f (cls X) :=
  rfl

/-- Two ring homomorphisms out of `DihedralVariety.K` agree as soon as they agree on all dihedral
variety classes `clsK X`. -/
theorem homK_ext {R : Type*} [CommRing R] {F G : K →+* R}
    (h : ∀ X : Object, F (clsK X) = G (clsK X)) : F = G := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := quotient_surjective z
  have hcomp : F.comp quotient = G.comp quotient :=
    hom_ext (F.comp quotient) (G.comp quotient) h
  exact DFunLike.congr_fun hcomp x

end DihedralVariety

/-! ### Paper-level Grothendieck ring abbreviation (Definition 3.4, end) -/

/-- **Definition 3.4** (`K^{δ̂} Var_ℝ`).

Difference from the paper's wording: `DihedralVariety.Raw` is built on the working category with
affine-orbit neighborhoods rather than quasi-projectivity (every quasi-projective variety satisfies
this condition, which is what the constructions use). -/
abbrev KDeltaHatVarR := DihedralVariety.K

end MotivicMilnor.Section3
