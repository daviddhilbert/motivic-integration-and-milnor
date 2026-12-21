import MilnorSection3.Variety.RealStructure
import MilnorSection3.Variety.Complexification
import MilnorSection3.Variety.Products

/-!
# Section 3 · Affine real descent for reduced finitely generated `ℂ`-algebras and affine real forms

Formalization of Galois descent from `ℂ` to `ℝ` for reduced finitely generated algebras equipped
with a conjugate-linear ring involution, and its geometric consequence for affine real forms,
supporting the ring isomorphism `K Var_ℝ ≅ K^c Var_ℂ` in Section 3.2 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* `AffineRealAlgebra`: a reduced finitely generated `ℂ`-algebra `A` equipped with a
  conjugate-linear ring involution `sigma : A ≃+* A`;
* `fixedAlgebra A : Subalgebra ℝ A.A`, the `ℝ`-subalgebra of `sigma`-fixed elements, via the
  decomposition `a = u(a) + i v(a)` with `u(a) = (a + σ(a))/2` and `v(a) = (a - σ(a))/(2i)`;
* `fixedAlgebra_reduced` and `fixedAlgebra_finiteType`: `fixedAlgebra A` is reduced and finitely
  generated over `ℝ`;
* `scalarExtensionEquiv A : ℂ ⊗[ℝ] ↥(fixedAlgebra A) ≃ₐ[ℂ] A.A`, intertwining `conj ⊗ id` with
  `A.sigma`, together with naturality (`fixedAlgebraMap`, `scalarExtensionEquiv_naturality`,
  `fixedAlgebraEquiv`);
* the converse for any reduced finitely generated `ℝ`-algebra `B`: `complexTensor_isReduced`,
  `complexTensor_finiteType`, `complexTensorRealAlgebra`, and
  `fixedAlgebraComplexTensorEquiv : B ≃ₐ[ℝ] fixedAlgebra (complexTensorRealAlgebra B)`;
* scheme-level affine descent: `affineRealAlgebraOf X`, `descendAffine X : Variety.Object ℝ`,
  `descendAffineMap`, `descendAffineIso`, the natural isomorphism
  `complexifyDescendAffineIso X : RealForm.Iso (complexify (descendAffine X)) X`, and
  `descendAffineComplexifyIso Y : Variety.Iso (descendAffine (complexify Y)) Y` for affine
  varieties over `ℝ`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Variety.AffineRealDescent`.
* Main definitions and theorems (`AffineRealAlgebra`, `fixedAlgebra`, `scalarExtensionEquiv`,
  `descendAffine`, `complexifyDescendAffineIso`, `descendAffineComplexifyIso`) live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

/-! ### Algebra-level affine real descent -/

/-- A reduced finitely generated `ℂ`-algebra equipped with a conjugate-linear ring involution.

Formalizes the affine algebraic input for real Galois descent.
The `Algebra ℝ A` and `IsScalarTower ℝ ℂ A` fields carry the compatible `ℝ`-algebra structure
(matching scalar restriction along `ℝ ↪ ℂ` or the canonical structure on `ℂ ⊗[ℝ] B`). -/
structure AffineRealAlgebra where
  /-- The underlying ring. -/
  A : Type
  /-- Commutative ring structure on `A`. -/
  [ring : CommRing A]
  /-- `ℂ`-algebra structure on `A`. -/
  [alg : Algebra ℂ A]
  /-- Compatible `ℝ`-algebra structure on `A`. -/
  [algR : Algebra ℝ A]
  /-- Compatibility of the `ℝ`- and `ℂ`-algebra structures. -/
  [tower : IsScalarTower ℝ ℂ A]
  /-- `A` is finitely generated as a `ℂ`-algebra. -/
  finiteType : Algebra.FiniteType ℂ A
  /-- `A` is reduced. -/
  reduced : IsReduced A
  /-- The ring involution `σ : A ≃+* A`. -/
  sigma : A ≃+* A
  /-- `σ` is involutive (`σ(σ(a)) = a`). -/
  involutive : Function.Involutive sigma
  /-- `σ` is conjugate-linear over `ℂ`. -/
  semilinear : ∀ (z : ℂ) (a : A), sigma (z • a) = Complex.conjAe z • sigma a

attribute [instance] AffineRealAlgebra.ring AffineRealAlgebra.alg
  AffineRealAlgebra.algR AffineRealAlgebra.tower

namespace AffineRealAlgebra

/-- Construct an `AffineRealAlgebra` from a `ℂ`-algebra by restricting scalars along `ℝ ↪ ℂ`. -/
def ofComplexAlgebra (A : Type) [CommRing A] [Algebra ℂ A]
    (finiteType : Algebra.FiniteType ℂ A) (reduced : IsReduced A)
    (sigma : A ≃+* A) (involutive : Function.Involutive sigma)
    (semilinear : ∀ (z : ℂ) (a : A), sigma (z • a) = Complex.conjAe z • sigma a) :
    AffineRealAlgebra :=
  letI : Algebra ℝ A := Algebra.compHom A (algebraMap ℝ ℂ)
  letI : IsScalarTower ℝ ℂ A := IsScalarTower.of_algebraMap_eq' rfl
  { A := A
    finiteType := finiteType
    reduced := reduced
    sigma := sigma
    involutive := involutive
    semilinear := semilinear }

@[simp]
theorem sigma_sigma (A : AffineRealAlgebra) (a : A.A) : A.sigma (A.sigma a) = a :=
  A.involutive a

theorem sigma_algebraMap (A : AffineRealAlgebra) (z : ℂ) :
    A.sigma (algebraMap ℂ A.A z) = algebraMap ℂ A.A (Complex.conjAe z) := by
  have h := A.semilinear z (1 : A.A)
  simpa only [Algebra.smul_def, mul_one, map_one] using h

theorem sigma_algebraMap_real (A : AffineRealAlgebra) (r : ℝ) :
    A.sigma (algebraMap ℝ A.A r) = algebraMap ℝ A.A r := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ A.A, A.sigma_algebraMap]
  congr 1
  exact Complex.conj_ofReal r

theorem sigma_smul_real (A : AffineRealAlgebra) (r : ℝ) (a : A.A) :
    A.sigma (r • a) = r • A.sigma a := by
  rw [Algebra.smul_def, map_mul, A.sigma_algebraMap_real, ← Algebra.smul_def]

end AffineRealAlgebra

/-- The `ℝ`-subalgebra of `A.sigma`-fixed elements of an `AffineRealAlgebra`. -/
def fixedAlgebra (A : AffineRealAlgebra) : Subalgebra ℝ A.A where
  carrier := {a : A.A | A.sigma a = a}
  mul_mem' := fun {a b} ha hb => by
    change A.sigma (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one A.sigma
  add_mem' := fun {a b} ha hb => by
    change A.sigma (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := map_zero A.sigma
  algebraMap_mem' := A.sigma_algebraMap_real

@[simp]
theorem mem_fixedAlgebra {A : AffineRealAlgebra} {a : A.A} :
    a ∈ fixedAlgebra A ↔ A.sigma a = a := Iff.rfl

/-- The real part `u(a) = (a + σ(a)) / 2` of an element `a : A.A`, lying in `fixedAlgebra A`. -/
def realPart (A : AffineRealAlgebra) (a : A.A) : fixedAlgebra A :=
  ⟨((2 : ℂ)⁻¹ : ℂ) • (a + A.sigma a), by
    rw [mem_fixedAlgebra, A.semilinear, map_add, A.sigma_sigma, add_comm]
    have hconj : Complex.conjAe ((2 : ℂ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      rw [map_inv₀, map_ofNat]
    rw [hconj]⟩

/-- The imaginary part `v(a) = (a - σ(a)) / (2i) = (-i/2)(a - σ(a))` of an element `a : A.A`,
lying in `fixedAlgebra A`. -/
def imagPart (A : AffineRealAlgebra) (a : A.A) : fixedAlgebra A :=
  ⟨(-((2 : ℂ)⁻¹ * Complex.I)) • (a - A.sigma a), by
    rw [mem_fixedAlgebra, A.semilinear, map_sub, A.sigma_sigma]
    have hconj : Complex.conjAe (-((2 : ℂ)⁻¹ * Complex.I)) = (2 : ℂ)⁻¹ * Complex.I := by
      rw [map_neg, map_mul, map_inv₀, map_ofNat]
      change -((2 : ℂ)⁻¹ * starRingEnd ℂ Complex.I) = (2 : ℂ)⁻¹ * Complex.I
      rw [Complex.conj_I, mul_neg, neg_neg]
    rw [hconj, ← neg_sub a (A.sigma a), smul_neg, ← neg_smul]⟩

theorem eq_realPart_add_I_smul_imagPart (A : AffineRealAlgebra) (a : A.A) :
    a = (realPart A a : A.A) + Complex.I • (imagPart A a : A.A) := by
  change a = ((2 : ℂ)⁻¹ : ℂ) • (a + A.sigma a) +
      Complex.I • ((-((2 : ℂ)⁻¹ * Complex.I)) • (a - A.sigma a))
  rw [smul_smul]
  have hI : Complex.I * (-((2 : ℂ)⁻¹ * Complex.I)) = (2 : ℂ)⁻¹ := by
    calc
      Complex.I * (-((2 : ℂ)⁻¹ * Complex.I)) = -((2 : ℂ)⁻¹ * (Complex.I * Complex.I)) := by ring
      _ = -((2 : ℂ)⁻¹ * (-1)) := by rw [Complex.I_mul_I]
      _ = (2 : ℂ)⁻¹ := by ring
  rw [hI, ← smul_add]
  have hsum : (a + A.sigma a) + (a - A.sigma a) = (2 : ℂ) • a := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  have h2 : (2 : ℂ)⁻¹ * (2 : ℂ) = 1 := inv_mul_cancel₀ (by norm_num)
  rw [h2, one_smul]

@[simp]
theorem realPart_add (A : AffineRealAlgebra) (a b : A.A) :
    realPart A (a + b) = realPart A a + realPart A b := by
  apply Subtype.ext
  change ((2 : ℂ)⁻¹ : ℂ) • ((a + b) + A.sigma (a + b)) =
    ((2 : ℂ)⁻¹ : ℂ) • (a + A.sigma a) + ((2 : ℂ)⁻¹ : ℂ) • (b + A.sigma b)
  rw [map_add, ← smul_add]
  congr 1
  abel

@[simp]
theorem imagPart_add (A : AffineRealAlgebra) (a b : A.A) :
    imagPart A (a + b) = imagPart A a + imagPart A b := by
  apply Subtype.ext
  change (-((2 : ℂ)⁻¹ * Complex.I)) • ((a + b) - A.sigma (a + b)) =
    (-((2 : ℂ)⁻¹ * Complex.I)) • (a - A.sigma a) + (-((2 : ℂ)⁻¹ * Complex.I)) • (b - A.sigma b)
  rw [map_add, ← smul_add]
  congr 1
  abel

@[simp]
theorem realPart_smul_fixed (A : AffineRealAlgebra) (z : ℂ) (b : fixedAlgebra A) :
    realPart A (z • (b : A.A)) = z.re • b := by
  apply Subtype.ext
  change ((2 : ℂ)⁻¹ : ℂ) • (z • (b : A.A) + A.sigma (z • (b : A.A))) =
    (z.re : ℝ) • (b : A.A)
  have hre : (z.re : ℝ) • (b : A.A) = (z.re : ℂ) • (b : A.A) := by
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ A.A]
    rfl
  rw [A.semilinear, mem_fixedAlgebra.mp b.property, ← add_smul, smul_smul, hre]
  congr 1
  apply Complex.ext
  · change (((2 : ℂ)⁻¹ * (z + starRingEnd ℂ z)).re) = (z.re : ℂ).re
    simp [Complex.add_re, Complex.conj_re]
    ring
  · change (((2 : ℂ)⁻¹ * (z + starRingEnd ℂ z)).im) = (z.re : ℂ).im
    simp [Complex.add_im, Complex.conj_im]

@[simp]
theorem imagPart_smul_fixed (A : AffineRealAlgebra) (z : ℂ) (b : fixedAlgebra A) :
    imagPart A (z • (b : A.A)) = z.im • b := by
  apply Subtype.ext
  change (-((2 : ℂ)⁻¹ * Complex.I)) • (z • (b : A.A) - A.sigma (z • (b : A.A))) =
    (z.im : ℝ) • (b : A.A)
  have him : (z.im : ℝ) • (b : A.A) = (z.im : ℂ) • (b : A.A) := by
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ A.A]
    rfl
  rw [A.semilinear, mem_fixedAlgebra.mp b.property, ← sub_smul, smul_smul, him]
  congr 1
  apply Complex.ext
  · change ((-((2 : ℂ)⁻¹ * Complex.I) * (z - starRingEnd ℂ z)).re) = (z.im : ℂ).re
    simp [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  · change ((-((2 : ℂ)⁻¹ * Complex.I) * (z - starRingEnd ℂ z)).im) = (z.im : ℂ).im
    simp [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]

@[simp]
theorem realPart_of_fixed (A : AffineRealAlgebra) (b : fixedAlgebra A) :
    realPart A (b : A.A) = b := by
  have h := realPart_smul_fixed A (1 : ℂ) b
  simpa using h

@[simp]
theorem imagPart_of_fixed (A : AffineRealAlgebra) (b : fixedAlgebra A) :
    imagPart A (b : A.A) = 0 := by
  have h := imagPart_smul_fixed A (1 : ℂ) b
  simpa using h

theorem realPart_add_I_smul_fixed (A : AffineRealAlgebra) (u v : fixedAlgebra A) :
    realPart A ((u : A.A) + Complex.I • (v : A.A)) = u := by
  rw [realPart_add, realPart_of_fixed, realPart_smul_fixed]
  simp

theorem imagPart_add_I_smul_fixed (A : AffineRealAlgebra) (u v : fixedAlgebra A) :
    imagPart A ((u : A.A) + Complex.I • (v : A.A)) = v := by
  rw [imagPart_add, imagPart_of_fixed, imagPart_smul_fixed]
  simp

theorem realPart_mul (A : AffineRealAlgebra) (a b : A.A) :
    realPart A (a * b) = realPart A a * realPart A b - imagPart A a * imagPart A b := by
  let u₁ := realPart A a
  let v₁ := imagPart A a
  let u₂ := realPart A b
  let v₂ := imagPart A b
  have ha : a = (u₁ : A.A) + Complex.I • (v₁ : A.A) := eq_realPart_add_I_smul_imagPart A a
  have hb : b = (u₂ : A.A) + Complex.I • (v₂ : A.A) := eq_realPart_add_I_smul_imagPart A b
  have hmul : a * b =
      ((u₁ * u₂ - v₁ * v₂ : fixedAlgebra A) : A.A) +
        Complex.I • ((u₁ * v₂ + v₁ * u₂ : fixedAlgebra A) : A.A) := by
    rw [ha, hb]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul]
    calc
      ((u₁ : A.A) + Complex.I • (v₁ : A.A)) * ((u₂ : A.A) + Complex.I • (v₂ : A.A))
          = (u₁ : A.A) * (u₂ : A.A) + Complex.I • ((u₁ : A.A) * (v₂ : A.A)) +
              Complex.I • ((v₁ : A.A) * (u₂ : A.A)) +
              (Complex.I * Complex.I) • ((v₁ : A.A) * (v₂ : A.A)) := by
            simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              smul_add, smul_smul]
            abel
      _ = ((u₁ : A.A) * (u₂ : A.A) - (v₁ : A.A) * (v₂ : A.A)) +
            Complex.I • ((u₁ : A.A) * (v₂ : A.A) + (v₁ : A.A) * (u₂ : A.A)) := by
            rw [Complex.I_mul_I, neg_one_smul, smul_add]
            abel
  rw [hmul, realPart_add_I_smul_fixed]

theorem imagPart_mul (A : AffineRealAlgebra) (a b : A.A) :
    imagPart A (a * b) = realPart A a * imagPart A b + imagPart A a * realPart A b := by
  let u₁ := realPart A a
  let v₁ := imagPart A a
  let u₂ := realPart A b
  let v₂ := imagPart A b
  have ha : a = (u₁ : A.A) + Complex.I • (v₁ : A.A) := eq_realPart_add_I_smul_imagPart A a
  have hb : b = (u₂ : A.A) + Complex.I • (v₂ : A.A) := eq_realPart_add_I_smul_imagPart A b
  have hmul : a * b =
      ((u₁ * u₂ - v₁ * v₂ : fixedAlgebra A) : A.A) +
        Complex.I • ((u₁ * v₂ + v₁ * u₂ : fixedAlgebra A) : A.A) := by
    rw [ha, hb]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul]
    calc
      ((u₁ : A.A) + Complex.I • (v₁ : A.A)) * ((u₂ : A.A) + Complex.I • (v₂ : A.A))
          = (u₁ : A.A) * (u₂ : A.A) + Complex.I • ((u₁ : A.A) * (v₂ : A.A)) +
              Complex.I • ((v₁ : A.A) * (u₂ : A.A)) +
              (Complex.I * Complex.I) • ((v₁ : A.A) * (v₂ : A.A)) := by
            simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              smul_add, smul_smul]
            abel
      _ = ((u₁ : A.A) * (u₂ : A.A) - (v₁ : A.A) * (v₂ : A.A)) +
            Complex.I • ((u₁ : A.A) * (v₂ : A.A) + (v₁ : A.A) * (u₂ : A.A)) := by
            rw [Complex.I_mul_I, neg_one_smul, smul_add]
            abel
  rw [hmul, imagPart_add_I_smul_fixed]

/-- The fixed subalgebra `fixedAlgebra A` is reduced whenever `A` is reduced. -/
theorem fixedAlgebra_reduced (A : AffineRealAlgebra) : IsReduced (fixedAlgebra A) := by
  have : IsReduced A.A := A.reduced
  refine ⟨fun b hb => ?_⟩
  apply Subtype.ext
  exact (hb.map (fixedAlgebra A).val.toRingHom).eq_zero

/-- The fixed subalgebra `fixedAlgebra A` of a finitely generated `ℂ`-algebra with conjugate-linear
involution is finitely generated as an `ℝ`-algebra. -/
theorem fixedAlgebra_finiteType (A : AffineRealAlgebra) :
    Algebra.FiniteType ℝ (fixedAlgebra A) := by
  obtain ⟨s, hs⟩ := A.finiteType.out
  let t : Finset (fixedAlgebra A) := s.image (realPart A) ∪ s.image (imagPart A)
  let S₀ : Subalgebra ℝ (fixedAlgebra A) := Algebra.adjoin ℝ (t : Set (fixedAlgebra A))
  let M : Subalgebra ℂ A.A :=
    { carrier := {a : A.A | realPart A a ∈ S₀ ∧ imagPart A a ∈ S₀}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · rw [realPart_mul]
          exact S₀.sub_mem (S₀.mul_mem ha.1 hb.1) (S₀.mul_mem ha.2 hb.2)
        · rw [imagPart_mul]
          exact S₀.add_mem (S₀.mul_mem ha.1 hb.2) (S₀.mul_mem ha.2 hb.1)
      one_mem' := by
        refine ⟨?_, ?_⟩
        · have h1 : realPart A (1 : A.A) = (1 : fixedAlgebra A) := realPart_of_fixed A 1
          rw [h1]
          exact S₀.one_mem
        · have h0 : imagPart A (1 : A.A) = (0 : fixedAlgebra A) := imagPart_of_fixed A 1
          rw [h0]
          exact S₀.zero_mem
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · rw [realPart_add]
          exact S₀.add_mem ha.1 hb.1
        · rw [imagPart_add]
          exact S₀.add_mem ha.2 hb.2
      zero_mem' := by
        refine ⟨?_, ?_⟩
        · have h0 : realPart A (0 : A.A) = (0 : fixedAlgebra A) := realPart_of_fixed A 0
          rw [h0]
          exact S₀.zero_mem
        · have h0 : imagPart A (0 : A.A) = (0 : fixedAlgebra A) := imagPart_of_fixed A 0
          rw [h0]
          exact S₀.zero_mem
      algebraMap_mem' := fun z => by
        have hz : algebraMap ℂ A.A z = z • ((1 : fixedAlgebra A) : A.A) := by
          rw [Algebra.smul_def, Subalgebra.coe_one, mul_one]
        rw [hz]
        refine ⟨?_, ?_⟩
        · rw [realPart_smul_fixed]
          exact S₀.smul_mem S₀.one_mem z.re
        · rw [imagPart_smul_fixed]
          exact S₀.smul_mem S₀.one_mem z.im }
  have hsM : (s : Set A.A) ⊆ (M : Set A.A) := by
    intro a ha
    refine ⟨Algebra.subset_adjoin ?_, Algebra.subset_adjoin ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have htop : (⊤ : Subalgebra ℂ A.A) ≤ M := by
    rw [← hs]
    exact Algebra.adjoin_le hsM
  refine ⟨⟨t, ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  have hbM : (b : A.A) ∈ M := htop trivial
  have hbr : realPart A (b : A.A) = b := realPart_of_fixed A b
  rw [← hbr]
  exact hbM.1

/-- Complex conjugation acting on the first factor of `ℂ ⊗[ℝ] B`, as a ring automorphism. -/
def complexTensorConj (B : Type) [CommRing B] [Algebra ℝ B] :
    (ℂ ⊗[ℝ] B) ≃+* (ℂ ⊗[ℝ] B) :=
  (Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl : B ≃ₐ[ℝ] B)).toRingEquiv

@[simp]
theorem complexTensorConj_tmul (B : Type) [CommRing B] [Algebra ℝ B] (z : ℂ) (b : B) :
    complexTensorConj B (z ⊗ₜ[ℝ] b) = Complex.conjAe z ⊗ₜ[ℝ] b := rfl

theorem complexTensorConj_involutive (B : Type) [CommRing B] [Algebra ℝ B] :
    Function.Involutive (complexTensorConj B) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z b =>
    simp only [complexTensorConj_tmul]
    congr 1
    exact Complex.conj_conj z
  | add x y ihx ihy =>
    rw [map_add, map_add, ihx, ihy]

theorem complexTensorConj_semilinear (B : Type) [CommRing B] [Algebra ℝ B]
    (z : ℂ) (x : ℂ ⊗[ℝ] B) :
    complexTensorConj B (z • x) = Complex.conjAe z • complexTensorConj B x := by
  induction x using TensorProduct.inductionOn with
  | tmul w b =>
    change complexTensorConj B ((z * w) ⊗ₜ[ℝ] b) =
      (Complex.conjAe z * Complex.conjAe w) ⊗ₜ[ℝ] b
    rw [complexTensorConj_tmul, map_mul]
  | add x y ihx ihy =>
    rw [smul_add, map_add, ihx, ihy, map_add, smul_add]

/-- The canonical `ℂ`-algebra isomorphism `ℂ ⊗[ℝ] (fixedAlgebra A) ≃ₐ[ℂ] A.A` for any
`AffineRealAlgebra`. -/
def scalarExtensionEquiv (A : AffineRealAlgebra) :
    ℂ ⊗[ℝ] ↥(fixedAlgebra A) ≃ₐ[ℂ] A.A :=
  let fwd : ℂ ⊗[ℝ] ↥(fixedAlgebra A) →ₐ[ℂ] A.A :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ A.A) (fixedAlgebra A).val
      (fun _ _ => Commute.all _ _)
  let bwd : A.A → ℂ ⊗[ℝ] ↥(fixedAlgebra A) := fun a =>
    (1 : ℂ) ⊗ₜ[ℝ] realPart A a + Complex.I ⊗ₜ[ℝ] imagPart A a
  AlgEquiv.ofAlgHom fwd
    { toFun := bwd
      map_one' := by
        dsimp only [bwd]
        have h1 : realPart A (1 : A.A) = (1 : fixedAlgebra A) := realPart_of_fixed A 1
        have h0 : imagPart A (1 : A.A) = (0 : fixedAlgebra A) := imagPart_of_fixed A 1
        rw [h1, h0, TensorProduct.tmul_zero, add_zero]
        rfl
      map_mul' := fun a b => by
        dsimp only [bwd]
        rw [realPart_mul, imagPart_mul, TensorProduct.tmul_sub, TensorProduct.tmul_add]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          Complex.I_mul_I]
        rw [show (-1 : ℂ) ⊗ₜ[ℝ] (imagPart A a * imagPart A b) =
            -((1 : ℂ) ⊗ₜ[ℝ] (imagPart A a * imagPart A b)) from TensorProduct.neg_tmul _ _]
        abel
      map_zero' := by
        dsimp only [bwd]
        have h1 : realPart A (0 : A.A) = (0 : fixedAlgebra A) := realPart_of_fixed A 0
        have h0 : imagPart A (0 : A.A) = (0 : fixedAlgebra A) := imagPart_of_fixed A 0
        rw [h1, h0, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
      map_add' := fun a b => by
        dsimp only [bwd]
        rw [realPart_add, imagPart_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
        abel
      commutes' := fun z => by
        dsimp only [bwd]
        have hz : algebraMap ℂ A.A z = z • ((1 : fixedAlgebra A) : A.A) := by
          rw [Algebra.smul_def, Subalgebra.coe_one, mul_one]
        rw [hz, realPart_smul_fixed, imagPart_smul_fixed,
          ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
        change (z.re • (1 : ℂ) + z.im • Complex.I) ⊗ₜ[ℝ] (1 : fixedAlgebra A) =
          z ⊗ₜ[ℝ] (1 : fixedAlgebra A)
        congr 1
        simp only [Complex.real_smul, mul_one]
        exact Complex.re_add_im z }
    (by
      ext a
      change fwd (bwd a) = a
      dsimp only [fwd, bwd]
      rw [map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      simp only [Algebra.ofId_apply, map_one, one_mul, Subalgebra.coe_val]
      rw [← Algebra.smul_def]
      exact (eq_realPart_add_I_smul_imagPart A a).symm)
    (by
      apply Algebra.TensorProduct.ext'
      intro z b
      change bwd (fwd (z ⊗ₜ[ℝ] b)) = z ⊗ₜ[ℝ] b
      have hfwd : fwd (z ⊗ₜ[ℝ] b) = z • (b : A.A) := by
        dsimp only [fwd]
        rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Subalgebra.coe_val,
          ← Algebra.smul_def]
      rw [hfwd]
      dsimp only [bwd]
      rw [realPart_smul_fixed, imagPart_smul_fixed,
        ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      simp only [Complex.real_smul, mul_one]
      exact Complex.re_add_im z)

@[simp]
theorem scalarExtensionEquiv_tmul (A : AffineRealAlgebra) (z : ℂ) (b : fixedAlgebra A) :
    scalarExtensionEquiv A (z ⊗ₜ[ℝ] b) = z • (b : A.A) := by
  change Algebra.TensorProduct.lift (Algebra.ofId ℂ A.A) (fixedAlgebra A).val
    (fun _ _ => Commute.all _ _) (z ⊗ₜ[ℝ] b) = _
  rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Subalgebra.coe_val, ← Algebra.smul_def]

@[simp]
theorem scalarExtensionEquiv_symm_apply (A : AffineRealAlgebra) (a : A.A) :
    (scalarExtensionEquiv A).symm a =
      (1 : ℂ) ⊗ₜ[ℝ] realPart A a + Complex.I ⊗ₜ[ℝ] imagPart A a := rfl

/-- `scalarExtensionEquiv A` intertwines `complexTensorConj (fixedAlgebra A)` with `A.sigma`. -/
theorem scalarExtensionEquiv_conj (A : AffineRealAlgebra) (x : ℂ ⊗[ℝ] ↥(fixedAlgebra A)) :
    A.sigma (scalarExtensionEquiv A x) =
      scalarExtensionEquiv A (complexTensorConj (fixedAlgebra A) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z b =>
    rw [scalarExtensionEquiv_tmul, A.semilinear, mem_fixedAlgebra.mp b.property,
      complexTensorConj_tmul, scalarExtensionEquiv_tmul]
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, map_add, ihx, ihy]

/-- Restriction of an equivariant `ℂ`-algebra homomorphism to fixed `ℝ`-subalgebras. -/
def fixedAlgebraMap {A B : AffineRealAlgebra} (φ : A.A →ₐ[ℂ] B.A)
    (hφ : ∀ a, B.sigma (φ a) = φ (A.sigma a)) :
    fixedAlgebra A →ₐ[ℝ] fixedAlgebra B where
  toFun b := ⟨φ b.val, by
    rw [mem_fixedAlgebra, hφ, mem_fixedAlgebra.mp b.property]⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' a b := Subtype.ext (map_mul φ a.val b.val)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' a b := Subtype.ext (map_add φ a.val b.val)
  commutes' r := by
    apply Subtype.ext
    change φ (algebraMap ℝ A.A r) = algebraMap ℝ B.A r
    rw [IsScalarTower.algebraMap_apply ℝ ℂ A.A, IsScalarTower.algebraMap_apply ℝ ℂ B.A,
      φ.commutes]

@[simp]
theorem fixedAlgebraMap_coe {A B : AffineRealAlgebra} (φ : A.A →ₐ[ℂ] B.A)
    (hφ : ∀ a, B.sigma (φ a) = φ (A.sigma a)) (b : fixedAlgebra A) :
    (fixedAlgebraMap φ hφ b : B.A) = φ (b : A.A) := rfl

/-- Naturality of `scalarExtensionEquiv` for equivariant `ℂ`-algebra homomorphisms. -/
theorem scalarExtensionEquiv_naturality {A B : AffineRealAlgebra} (φ : A.A →ₐ[ℂ] B.A)
    (hφ : ∀ a, B.sigma (φ a) = φ (A.sigma a)) (x : ℂ ⊗[ℝ] ↥(fixedAlgebra A)) :
    φ (scalarExtensionEquiv A x) =
      scalarExtensionEquiv B
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) (fixedAlgebraMap φ hφ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z b =>
    simp only [scalarExtensionEquiv_tmul, map_smul, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, fixedAlgebraMap_coe]
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, map_add, ihx, ihy]

/-- Restriction of an equivariant `ℂ`-algebra isomorphism to fixed `ℝ`-subalgebras. -/
def fixedAlgebraEquiv {A B : AffineRealAlgebra} (e : A.A ≃ₐ[ℂ] B.A)
    (he : ∀ a, B.sigma (e a) = e (A.sigma a)) :
    fixedAlgebra A ≃ₐ[ℝ] fixedAlgebra B :=
  AlgEquiv.ofAlgHom (fixedAlgebraMap e.toAlgHom he)
    (fixedAlgebraMap e.symm.toAlgHom (fun b => by
      apply e.injective
      change e (A.sigma (e.symm b)) = e (e.symm (B.sigma b))
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]))
    (by
      ext b
      exact e.apply_symm_apply b.val)
    (by
      ext a
      exact e.symm_apply_apply a.val)

/-! ### Converse: reducedness, finite type, and fixed subalgebra of `ℂ ⊗[ℝ] B` -/

namespace Variety.AffineRealDescent

/-- The `ℝ`-linear real-part projection `ℂ ⊗[ℝ] B →ₗ[ℝ] B` sending `z ⊗ₜ b ↦ z.re • b`. -/
def tensorReProj (B : Type) [CommRing B] [Algebra ℝ B] : (ℂ ⊗[ℝ] B) →ₗ[ℝ] B :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun (z : ℂ) (b : B) => z.re • b)
      (fun z₁ z₂ b => by rw [Complex.add_re, add_smul])
      (fun r z b => by
        rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, mul_smul])
      (fun z b₁ b₂ => smul_add _ _ _)
      (fun r z b => smul_comm z.re r b))

@[simp]
theorem tensorReProj_tmul (B : Type) [CommRing B] [Algebra ℝ B] (z : ℂ) (b : B) :
    tensorReProj B (z ⊗ₜ[ℝ] b) = z.re • b := rfl

/-- The `ℝ`-linear imaginary-part projection `ℂ ⊗[ℝ] B →ₗ[ℝ] B` sending `z ⊗ₜ b ↦ z.im • b`. -/
def tensorImProj (B : Type) [CommRing B] [Algebra ℝ B] : (ℂ ⊗[ℝ] B) →ₗ[ℝ] B :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun (z : ℂ) (b : B) => z.im • b)
      (fun z₁ z₂ b => by rw [Complex.add_im, add_smul])
      (fun r z b => by
        rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, mul_smul])
      (fun z b₁ b₂ => smul_add _ _ _)
      (fun r z b => smul_comm z.im r b))

@[simp]
theorem tensorImProj_tmul (B : Type) [CommRing B] [Algebra ℝ B] (z : ℂ) (b : B) :
    tensorImProj B (z ⊗ₜ[ℝ] b) = z.im • b := rfl

/-- Every element `x ∈ ℂ ⊗[ℝ] B` decomposes uniquely as
`1 ⊗ₜ tensorReProj B x + I ⊗ₜ tensorImProj B x`. -/
theorem tensor_eq_re_add_I_im (B : Type) [CommRing B] [Algebra ℝ B] (x : ℂ ⊗[ℝ] B) :
    x = (1 : ℂ) ⊗ₜ[ℝ] tensorReProj B x + Complex.I ⊗ₜ[ℝ] tensorImProj B x := by
  induction x using TensorProduct.inductionOn with
  | tmul z b =>
    rw [tensorReProj_tmul, tensorImProj_tmul,
      ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im z).symm
  | add x y ihx ihy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    calc
      x + y = ((1 : ℂ) ⊗ₜ[ℝ] tensorReProj B x + Complex.I ⊗ₜ[ℝ] tensorImProj B x) +
          ((1 : ℂ) ⊗ₜ[ℝ] tensorReProj B y + Complex.I ⊗ₜ[ℝ] tensorImProj B y) := by
            conv_lhs => rw [ihx, ihy]
      _ = _ := by abel

/-- The canonical inclusion `b ↦ 1 ⊗ₜ b : B →ₐ[ℝ] ℂ ⊗[ℝ] B` is injective. -/
theorem includeRight_injective (B : Type) [CommRing B] [Algebra ℝ B] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := B)) := by
  intro b₁ b₂ h
  have hre := congrArg (tensorReProj B) h
  simpa only [Algebra.TensorProduct.includeRight_apply, tensorReProj_tmul, Complex.one_re,
    one_smul] using hre

/-- Every `complexTensorConj B`-fixed element of `ℂ ⊗[ℝ] B` equals `1 ⊗ₜ tensorReProj B x`. -/
theorem eq_one_tmul_reProj_of_conj_fixed (B : Type) [CommRing B] [Algebra ℝ B]
    {x : ℂ ⊗[ℝ] B} (hx : complexTensorConj B x = x) :
    x = (1 : ℂ) ⊗ₜ[ℝ] tensorReProj B x := by
  let u : B := tensorReProj B x
  let v : B := tensorImProj B x
  have hdec : x = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := tensor_eq_re_add_I_im B x
  have hconj : complexTensorConj B x = (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v := by
    rw [hdec, map_add, complexTensorConj_tmul, complexTensorConj_tmul, map_one]
    have hI : Complex.conjAe Complex.I = -Complex.I := Complex.conj_I
    rw [hI, TensorProduct.neg_tmul, sub_eq_add_neg]
  have him : v = 0 := by
    have hsub : x - complexTensorConj B x = (2 : ℂ) • (Complex.I ⊗ₜ[ℝ] v) := by
      rw [hconj, hdec, two_smul]
      abel
    rw [hx, sub_self] at hsub
    have hzero : Complex.I ⊗ₜ[ℝ] v = 0 := by
      have hmul := congrArg (fun t : ℂ ⊗[ℝ] B => (2 : ℂ)⁻¹ • t) hsub.symm
      rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_zero] at hmul
      exact hmul
    have him' := congrArg (tensorImProj B) hzero
    simpa only [tensorImProj_tmul, Complex.I_im, one_smul, map_zero] using him'
  rw [him, TensorProduct.tmul_zero, add_zero] at hdec
  exact hdec

/-- `ℂ ⊗[ℝ] B` is reduced whenever `B` is a reduced `ℝ`-algebra. -/
theorem complexTensor_isReduced (B : Type) [CommRing B] [Algebra ℝ B] [IsReduced B] :
    IsReduced (ℂ ⊗[ℝ] B) := by
  refine ⟨fun x hx => ?_⟩
  let u : B := tensorReProj B x
  let v : B := tensorImProj B x
  have hσx : IsNilpotent (complexTensorConj B x) := hx.map (complexTensorConj B).toRingHom
  have hadd : IsNilpotent (x + complexTensorConj B x) :=
    (Commute.all x (complexTensorConj B x)).isNilpotent_add hx hσx
  have hsub : IsNilpotent (x - complexTensorConj B x) :=
    (Commute.all x (complexTensorConj B x)).isNilpotent_sub hx hσx
  have hdec : x = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := tensor_eq_re_add_I_im B x
  have hconj : complexTensorConj B x = (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v := by
    rw [hdec, map_add, complexTensorConj_tmul, complexTensorConj_tmul, map_one]
    have hI : Complex.conjAe Complex.I = -Complex.I := Complex.conj_I
    rw [hI, TensorProduct.neg_tmul, sub_eq_add_neg]
  have h1 : x + complexTensorConj B x = (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] u) := by
    rw [hconj, hdec, two_smul]
    abel
  have h2 : x - complexTensorConj B x = (2 * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] v) := by
    rw [hconj, hdec]
    change ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) - ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) =
      ((2 * Complex.I) * 1) ⊗ₜ[ℝ] v
    rw [mul_one, two_mul, TensorProduct.add_tmul]
    abel
  have hre_nil : IsNilpotent ((1 : ℂ) ⊗ₜ[ℝ] u) := by
    rw [h1] at hadd
    obtain ⟨n, hn⟩ := hadd
    refine ⟨n, ?_⟩
    rw [smul_pow] at hn
    have hmul := congrArg (fun t : ℂ ⊗[ℝ] B => ((2 : ℂ) ^ n)⁻¹ • t) hn
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul, smul_zero] at hmul
    exact hmul
  have him_nil : IsNilpotent ((1 : ℂ) ⊗ₜ[ℝ] v) := by
    rw [h2] at hsub
    obtain ⟨n, hn⟩ := hsub
    refine ⟨n, ?_⟩
    rw [smul_pow] at hn
    have hne : (2 * Complex.I : ℂ) ^ n ≠ 0 :=
      pow_ne_zero n (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hmul := congrArg (fun t : ℂ ⊗[ℝ] B => ((2 * Complex.I : ℂ) ^ n)⁻¹ • t) hn
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hmul
    exact hmul
  have hre0 : u = 0 := by
    obtain ⟨n, hn⟩ := hre_nil
    exact IsNilpotent.eq_zero ⟨n, includeRight_injective B (by rw [map_pow, map_zero]; exact hn)⟩
  have him0 : v = 0 := by
    obtain ⟨n, hn⟩ := him_nil
    exact IsNilpotent.eq_zero ⟨n, includeRight_injective B (by rw [map_pow, map_zero]; exact hn)⟩
  rw [hdec, hre0, him0, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

/-- `ℂ ⊗[ℝ] B` is finitely generated over `ℂ` whenever `B` is finitely generated over `ℝ`. -/
theorem complexTensor_finiteType (B : Type) [CommRing B] [Algebra ℝ B]
    [hft : Algebra.FiniteType ℝ B] : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B) := by
  obtain ⟨s, hs⟩ := hft.out
  let t : Finset (ℂ ⊗[ℝ] B) := s.image (fun b => (1 : ℂ) ⊗ₜ[ℝ] b)
  refine ⟨⟨t, ?_⟩⟩
  rw [eq_top_iff]
  have hmem : ∀ x : ℂ ⊗[ℝ] B, x ∈ Algebra.adjoin ℂ (t : Set (ℂ ⊗[ℝ] B)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add a b iha ihb => exact Subalgebra.add_mem _ iha ihb
    | tmul z b =>
      have hzb : z ⊗ₜ[ℝ] b = z • ((1 : ℂ) ⊗ₜ[ℝ] b) := by
        change z ⊗ₜ[ℝ] b = (z * 1) ⊗ₜ[ℝ] b
        rw [mul_one]
      rw [hzb]
      apply Subalgebra.smul_mem
      let S₁ : Subalgebra ℝ B :=
        ((Algebra.adjoin ℂ (t : Set (ℂ ⊗[ℝ] B))).restrictScalars ℝ).comap
          (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := B))
      have hsS₁ : (s : Set B) ⊆ (S₁ : Set B) := by
        intro c hc
        change (1 : ℂ) ⊗ₜ[ℝ] c ∈ Algebra.adjoin ℂ (t : Set (ℂ ⊗[ℝ] B))
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hc))
      have htop : (⊤ : Subalgebra ℝ B) ≤ S₁ := by
        rw [← hs]
        exact Algebra.adjoin_le hsS₁
      exact htop (show b ∈ (⊤ : Subalgebra ℝ B) from trivial)
  exact fun x _ => hmem x

end Variety.AffineRealDescent

/-- The canonical `AffineRealAlgebra` on `ℂ ⊗[ℝ] B` for a reduced finitely generated `ℝ`-algebra
`B`, with involution `complexTensorConj B`. -/
def complexTensorRealAlgebra (B : Type) [CommRing B] [Algebra ℝ B]
    [hft : Algebra.FiniteType ℝ B] [hred : IsReduced B] : AffineRealAlgebra where
  A := ℂ ⊗[ℝ] B
  finiteType := Variety.AffineRealDescent.complexTensor_finiteType B
  reduced := Variety.AffineRealDescent.complexTensor_isReduced B
  sigma := complexTensorConj B
  involutive := complexTensorConj_involutive B
  semilinear := complexTensorConj_semilinear B

/-- For any reduced finitely generated `ℝ`-algebra `B`, the fixed subalgebra of `ℂ ⊗[ℝ] B` under
`complexTensorConj B` is canonically isomorphic to `B`. -/
def fixedAlgebraComplexTensorEquiv (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] :
    B ≃ₐ[ℝ] ↥(fixedAlgebra (complexTensorRealAlgebra B)) :=
  AlgEquiv.ofBijective
    { toFun := fun b => ⟨(1 : ℂ) ⊗ₜ[ℝ] b, by
        rw [mem_fixedAlgebra]
        change complexTensorConj B ((1 : ℂ) ⊗ₜ[ℝ] b) = (1 : ℂ) ⊗ₜ[ℝ] b
        rw [complexTensorConj_tmul, map_one]⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun b₁ b₂ => Subtype.ext (by
        change (1 : ℂ) ⊗ₜ[ℝ] (b₁ * b₂) = ((1 : ℂ) ⊗ₜ[ℝ] b₁) * ((1 : ℂ) ⊗ₜ[ℝ] b₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul])
      map_zero' := Subtype.ext (TensorProduct.tmul_zero _ _)
      map_add' := fun b₁ b₂ => Subtype.ext (TensorProduct.tmul_add _ _ _)
      commutes' := fun r => Subtype.ext
        ((Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := B)).commutes r) }
    (by
      constructor
      · intro b₁ b₂ h
        exact Variety.AffineRealDescent.includeRight_injective B (congrArg Subtype.val h)
      · intro x
        refine ⟨Variety.AffineRealDescent.tensorReProj B x.val, Subtype.ext ?_⟩
        exact (Variety.AffineRealDescent.eq_one_tmul_reProj_of_conj_fixed B
          (mem_fixedAlgebra.mp x.property)).symm)

@[simp]
theorem fixedAlgebraComplexTensorEquiv_apply (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] (b : B) :
    (fixedAlgebraComplexTensorEquiv B b).val = (1 : ℂ) ⊗ₜ[ℝ] b := rfl

/-! ### Scheme-level affine real descent -/

namespace Variety.AffineRealDescent

/-- If a scheme `S` is already reduced, `schemeReductionMap S : schemeReduction S ⟶ S` is an
isomorphism. -/
def schemeReductionIsoOfIsReduced (S : Scheme.{0}) [AlgebraicGeometry.IsReduced S] :
    schemeReduction S ≅ S where
  hom := schemeReductionMap S
  inv := schemeReductionLift (𝟙 S)
  hom_inv_id := by
    have : IsClosedImmersion (schemeReductionMap S) := schemeReductionMap_isClosedImmersion S
    apply (cancel_mono (schemeReductionMap S)).mp
    rw [Category.assoc, schemeReductionLift_fac, Category.comp_id, Category.id_comp]
  inv_hom_id := schemeReductionLift_fac (𝟙 S)

/-- An affine variety over `ℝ` built from a reduced finitely generated `ℝ`-algebra `B`. -/
def specVarietyOfRealAlgebra (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] : Variety.Object ℝ where
  scheme := Spec (.of B)
  toBase := Spec.map (CommRingCat.ofHom (algebraMap ℝ B))
  locally_finite_type := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  compact := inferInstance
  separated := inferInstance
  reduced := inferInstance

theorem specVarietyOfRealAlgebra_isAffine (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] :
    IsAffine (specVarietyOfRealAlgebra B).scheme :=
  inferInstanceAs (IsAffine (Spec (.of B)))

/-- Convert a ring equivalence `R ≃+* S` into an isomorphism in `CommRingCat`. -/
def ringEquivToCommRingCatIso {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    CommRingCat.of R ≅ CommRingCat.of S where
  hom := CommRingCat.ofHom e.toRingHom
  inv := CommRingCat.ofHom e.symm.toRingHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Convert an isomorphism in `CommRingCat` into a ring equivalence. -/
def commRingCatIsoToRingEquiv {R S : CommRingCat.{0}} (e : R ≅ S) : R ≃+* S where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (fun m : R ⟶ R => m x) e.hom_inv_id
  right_inv y := congrArg (fun m : S ⟶ S => m y) e.inv_hom_id
  map_mul' := map_mul e.hom.hom
  map_add' := map_add e.hom.hom

/-- The pullback `Spec B ×_{Spec ℝ} Spec ℂ` is canonically isomorphic to `Spec (ℂ ⊗[ℝ] B)`. -/
def pullbackSpecRealComplexIso (B : Type) [CommRing B] [Algebra ℝ B] :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ B)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ≅ Spec (.of (ℂ ⊗[ℝ] B)) :=
  pullbackSpecIso ℝ B ℂ ≪≫
    Scheme.Spec.mapIso
      (ringEquivToCommRingCatIso (Algebra.TensorProduct.comm ℝ B ℂ).toRingEquiv.symm).op

theorem pullbackSpecRealComplex_isReduced (B : Type) [CommRing B] [Algebra ℝ B] [IsReduced B] :
    AlgebraicGeometry.IsReduced
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ B)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))) := by
  have : IsReduced (ℂ ⊗[ℝ] B) := complexTensor_isReduced B
  have : AlgebraicGeometry.IsReduced (Spec (.of (ℂ ⊗[ℝ] B))) := inferInstance
  exact isReduced_of_isOpenImmersion (pullbackSpecRealComplexIso B).hom

/-- Canonical scheme isomorphism between `complexificationScheme (specVarietyOfRealAlgebra B)`
and `Spec (.of (ℂ ⊗[ℝ] B))`. -/
def complexificationSpecIso (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] :
    complexificationScheme (specVarietyOfRealAlgebra B) ≅ Spec (.of (ℂ ⊗[ℝ] B)) :=
  letI : AlgebraicGeometry.IsReduced
      (pullback (specVarietyOfRealAlgebra B).toBase specRealToComplexBase) :=
    pullbackSpecRealComplex_isReduced B
  (schemeReductionIsoOfIsReduced _) ≪≫ pullbackSpecRealComplexIso B

@[reassoc]
theorem complexificationSpecIso_inv_fst (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] :
    (complexificationSpecIso B).inv ≫ complexificationFst (specVarietyOfRealAlgebra B) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := B)).toRingHom) := by
  have : AlgebraicGeometry.IsReduced
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ B)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))) :=
    pullbackSpecRealComplex_isReduced B
  dsimp only [complexificationSpecIso, Iso.trans_inv, schemeReductionIsoOfIsReduced,
    pullbackSpecRealComplexIso, complexificationFst, reducedPullbackFst,
    specVarietyOfRealAlgebra, specRealToComplexBase]
  rw [Category.assoc, Category.assoc, ← Category.assoc (schemeReductionLift (𝟙 _)),
    schemeReductionLift_fac, Category.id_comp, pullbackSpecIso_inv_fst]
  change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.comm ℝ B ℂ).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = _
  rw [← Spec.map_comp]
  congr 1

@[reassoc]
theorem complexificationSpecIso_inv_snd (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] :
    (complexificationSpecIso B).inv ≫ complexificationSnd (specVarietyOfRealAlgebra B) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] B))) := by
  have : AlgebraicGeometry.IsReduced
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ B)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))) :=
    pullbackSpecRealComplex_isReduced B
  dsimp only [complexificationSpecIso, Iso.trans_inv, schemeReductionIsoOfIsReduced,
    pullbackSpecRealComplexIso, complexificationSnd, reducedPullbackSnd,
    specVarietyOfRealAlgebra, specRealToComplexBase]
  rw [Category.assoc, Category.assoc, ← Category.assoc (schemeReductionLift (𝟙 _)),
    schemeReductionLift_fac, Category.id_comp, pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.comm ℝ B ℂ).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℝ)
        (A := B) (B := ℂ)).toRingHom) = _
  rw [← Spec.map_comp]
  congr 1

@[reassoc]
theorem complexificationSpecIso_inv_conj (B : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] :
    Spec.map (CommRingCat.ofHom (complexTensorConj B).toRingHom) ≫
        (complexificationSpecIso B).inv =
      (complexificationSpecIso B).inv ≫
        (complexificationRealStructure (specVarietyOfRealAlgebra B)).sigma.asIso.hom := by
  apply reducedPullback_hom_ext (specVarietyOfRealAlgebra B).toBase specRealToComplexBase
  · change (Spec.map (CommRingCat.ofHom (complexTensorConj B).toRingHom) ≫
        (complexificationSpecIso B).inv) ≫ complexificationFst (specVarietyOfRealAlgebra B) =
      ((complexificationSpecIso B).inv ≫
        (complexificationRealStructure (specVarietyOfRealAlgebra B)).sigma.asIso.hom) ≫
        complexificationFst (specVarietyOfRealAlgebra B)
    rw [Category.assoc, complexificationSpecIso_inv_fst, Category.assoc,
      complexificationRealStructure_fst, complexificationSpecIso_inv_fst, ← Spec.map_comp]
    congr 1
    ext b
    change complexTensorConj B ((1 : ℂ) ⊗ₜ[ℝ] b) = (1 : ℂ) ⊗ₜ[ℝ] b
    rw [complexTensorConj_tmul, map_one]
  · change (Spec.map (CommRingCat.ofHom (complexTensorConj B).toRingHom) ≫
        (complexificationSpecIso B).inv) ≫ complexificationSnd (specVarietyOfRealAlgebra B) =
      ((complexificationSpecIso B).inv ≫
        (complexificationRealStructure (specVarietyOfRealAlgebra B)).sigma.asIso.hom) ≫
        complexificationSnd (specVarietyOfRealAlgebra B)
    rw [Category.assoc, complexificationSpecIso_inv_snd, Category.assoc,
      complexificationRealStructure_snd, ← Category.assoc, complexificationSpecIso_inv_snd,
      ← Spec.map_comp]
    unfold specConj
    rw [← Spec.map_comp]
    congr 1

/-- Naturality of `complexificationSpecIso` for `ℝ`-algebra homomorphisms. -/
theorem complexificationSpecIso_inv_naturality
    {B₁ B₂ : Type} [CommRing B₁] [Algebra ℝ B₁] [Algebra.FiniteType ℝ B₁] [IsReduced B₁]
    [CommRing B₂] [Algebra ℝ B₂] [Algebra.FiniteType ℝ B₂] [IsReduced B₂]
    (ψ : B₁ →ₐ[ℝ] B₂) :
    Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) ψ).toRingHom) ≫
        (complexificationSpecIso B₁).inv =
      (complexificationSpecIso B₂).inv ≫
        (complexifyMap
          ({ hom := Spec.map (CommRingCat.ofHom ψ.toRingHom)
             overBase := by
               change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
                   Spec.map (CommRingCat.ofHom (algebraMap ℝ B₁)) =
                 Spec.map (CommRingCat.ofHom (algebraMap ℝ B₂))
               rw [← Spec.map_comp]
               congr 1
               ext r
               exact ψ.commutes r } :
            Variety.Morphism (specVarietyOfRealAlgebra B₂)
              (specVarietyOfRealAlgebra B₁))).hom.hom := by
  apply reducedPullback_hom_ext (specVarietyOfRealAlgebra B₁).toBase specRealToComplexBase
  · change (Spec.map _ ≫ (complexificationSpecIso B₁).inv) ≫
        complexificationFst (specVarietyOfRealAlgebra B₁) =
      ((complexificationSpecIso B₂).inv ≫ (complexifyMap _).hom.hom) ≫
        complexificationFst (specVarietyOfRealAlgebra B₁)
    rw [Category.assoc, complexificationSpecIso_inv_fst, Category.assoc, complexifyMap_fst,
      ← Category.assoc, complexificationSpecIso_inv_fst, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  · change (Spec.map _ ≫ (complexificationSpecIso B₁).inv) ≫
        complexificationSnd (specVarietyOfRealAlgebra B₁) =
      ((complexificationSpecIso B₂).inv ≫ (complexifyMap _).hom.hom) ≫
        complexificationSnd (specVarietyOfRealAlgebra B₁)
    rw [Category.assoc, complexificationSpecIso_inv_snd, Category.assoc, complexifyMap_snd,
      complexificationSpecIso_inv_snd, ← Spec.map_comp]
    congr 1
    ext z
    change (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) ψ) (z ⊗ₜ[ℝ] (1 : B₁)) = z ⊗ₜ[ℝ] (1 : B₂)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- The structure ring homomorphism `k →+* Γ(X, ⊤)` associated to a morphism `f : X ⟶ Spec k`. -/
def baseToGlobalSections {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) :
    k →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom

theorem specMap_baseToGlobalSections {k : Type} [Field k] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) :
    Spec.map (CommRingCat.ofHom (baseToGlobalSections f)) = X.isoSpec.inv ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) = X.isoSpec.inv ≫ f
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv (.of k), Scheme.isoSpec_inv_naturality]

theorem finiteType_globalSections_of_locallyOfFiniteType {k : Type} [Field k]
    {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    @Algebra.FiniteType k Γ(X, ⊤) _ _ (baseToGlobalSections f).toAlgebra := by
  let _ : Algebra k Γ(X, ⊤) := (baseToGlobalSections f).toAlgebra
  have hspec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (baseToGlobalSections f))) := by
    rw [specMap_baseToGlobalSections f]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hspec
  exact RingHom.finiteType_algebraMap.mp hspec

theorem appTop_comp_baseToGlobalSections {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (toX : X ⟶ Spec (.of k)) (toY : Y ⟶ Spec (.of k)) (h : f ≫ toY = toX)
    (c : k) :
    f.appTop (baseToGlobalSections toY c) = baseToGlobalSections toX c := by
  have hcomp : ((Scheme.ΓSpecIso (.of k)).inv ≫ toY.appTop) ≫ f.appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫ toX.appTop := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, h]
  exact congrArg (fun m : CommRingCat.of k ⟶ Γ(X, ⊤) => m c) hcomp

end Variety.AffineRealDescent

/-- The `AffineRealAlgebra` associated to the global sections of an affine real form `X`. -/
def affineRealAlgebraOf (X : RealForm.Object) [IsAffine X.X.scheme] : AffineRealAlgebra :=
  letI : Algebra ℂ Γ(X.X.scheme, ⊤) :=
    (Variety.AffineRealDescent.baseToGlobalSections X.X.toC).toAlgebra
  haveI : LocallyOfFiniteType X.X.toC := X.X.locally_finite_type
  have hft : Algebra.FiniteType ℂ Γ(X.X.scheme, ⊤) :=
    Variety.AffineRealDescent.finiteType_globalSections_of_locallyOfFiniteType X.X.toC
  have hred : IsReduced Γ(X.X.scheme, ⊤) := X.X.reduced.component_reduced ⊤
  let sHom : Γ(X.X.scheme, ⊤) →+* Γ(X.X.scheme, ⊤) := X.real.sigma.asIso.hom.appTop.hom
  have hs_sq : ∀ a : Γ(X.X.scheme, ⊤), sHom (sHom a) = a := fun a => by
    have hcomp : X.real.sigma.asIso.hom.appTop ≫ X.real.sigma.asIso.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, X.real.sigma_hom_comp_self, Scheme.Hom.id_appTop]
    exact congrArg (fun m : Γ(X.X.scheme, ⊤) ⟶ Γ(X.X.scheme, ⊤) => m a) hcomp
  let s : Γ(X.X.scheme, ⊤) ≃+* Γ(X.X.scheme, ⊤) :=
    { toFun := sHom
      invFun := sHom
      left_inv := hs_sq
      right_inv := hs_sq
      map_mul' := map_mul sHom
      map_add' := map_add sHom }
  have hsemi : ∀ (z : ℂ) (a : Γ(X.X.scheme, ⊤)), s (z • a) = Complex.conjAe z • s a := by
    intro z a
    change sHom (Variety.AffineRealDescent.baseToGlobalSections X.X.toC z * a) =
      Variety.AffineRealDescent.baseToGlobalSections X.X.toC (Complex.conjAe z) * sHom a
    rw [map_mul]
    congr 1
    have hcomp :
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.X.toC.appTop) ≫ X.real.sigma.asIso.hom.appTop =
          CommRingCat.ofHom Complex.conjAe.toRingHom ≫
            ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.X.toC.appTop) := by
      calc
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.X.toC.appTop) ≫ X.real.sigma.asIso.hom.appTop
            = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (X.real.sigma.asIso.hom ≫ X.X.toC).appTop := by
              rw [Category.assoc, Scheme.Hom.comp_appTop]
        _ = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (X.X.toC ≫ specConj).appTop := by
              rw [X.real.overConj]
        _ = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ specConj.appTop) ≫ X.X.toC.appTop := by
              rw [Scheme.Hom.comp_appTop, Category.assoc]
        _ = (CommRingCat.ofHom Complex.conjAe.toRingHom ≫ (Scheme.ΓSpecIso (.of ℂ)).inv) ≫
              X.X.toC.appTop := by
              congr 1
              exact (Scheme.ΓSpecIso_inv_naturality
                (CommRingCat.ofHom Complex.conjAe.toRingHom)).symm
        _ = CommRingCat.ofHom Complex.conjAe.toRingHom ≫
              ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.X.toC.appTop) := Category.assoc _ _ _
    exact congrArg (fun m : CommRingCat.of ℂ ⟶ Γ(X.X.scheme, ⊤) => m z) hcomp
  AffineRealAlgebra.ofComplexAlgebra Γ(X.X.scheme, ⊤) hft hred s hs_sq hsemi

/-- The descended affine variety over `ℝ` corresponding to an affine real form `X`:
`Spec (Γ(X, ⊤)^σ)`. -/
def descendAffine (X : RealForm.Object) [IsAffine X.X.scheme] : Variety.Object ℝ :=
  letI := fixedAlgebra_finiteType (affineRealAlgebraOf X)
  letI := fixedAlgebra_reduced (affineRealAlgebraOf X)
  Variety.AffineRealDescent.specVarietyOfRealAlgebra (fixedAlgebra (affineRealAlgebraOf X))

/-- `descendAffine X` is an affine variety over `ℝ`. -/
theorem descendAffine_isAffine (X : RealForm.Object) [IsAffine X.X.scheme] :
    IsAffine (descendAffine X).scheme :=
  letI := fixedAlgebra_finiteType (affineRealAlgebraOf X)
  letI := fixedAlgebra_reduced (affineRealAlgebraOf X)
  Variety.AffineRealDescent.specVarietyOfRealAlgebra_isAffine (fixedAlgebra (affineRealAlgebraOf X))

/-- The equivariant `ℂ`-algebra homomorphism on global sections induced by a morphism of affine
real forms. -/
def affineRealAlgebraMap {X Y : RealForm.Object} [IsAffine X.X.scheme] [IsAffine Y.X.scheme]
    (f : RealForm.Morphism X Y) :
    (affineRealAlgebraOf Y).A →ₐ[ℂ] (affineRealAlgebraOf X).A where
  toRingHom := f.hom.hom.appTop.hom
  commutes' z :=
    Variety.AffineRealDescent.appTop_comp_baseToGlobalSections f.hom.hom X.X.toC Y.X.toC
      f.hom.overC z

theorem affineRealAlgebraMap_commutes {X Y : RealForm.Object}
    [IsAffine X.X.scheme] [IsAffine Y.X.scheme] (f : RealForm.Morphism X Y)
    (a : (affineRealAlgebraOf Y).A) :
    (affineRealAlgebraOf X).sigma (affineRealAlgebraMap f a) =
      affineRealAlgebraMap f ((affineRealAlgebraOf Y).sigma a) := by
  have hcomp : f.hom.hom.appTop ≫ X.real.sigma.asIso.hom.appTop =
      Y.real.sigma.asIso.hom.appTop ≫ f.hom.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, f.commutes]
  exact congrArg (fun m : Γ(Y.X.scheme, ⊤) ⟶ Γ(X.X.scheme, ⊤) => m a) hcomp

/-- Functoriality of `descendAffine` on equivariant morphisms between affine real forms. -/
def descendAffineMap {X Y : RealForm.Object} [IsAffine X.X.scheme] [IsAffine Y.X.scheme]
    (f : RealForm.Morphism X Y) :
    Variety.Morphism (descendAffine X) (descendAffine Y) where
  hom :=
    Spec.map (CommRingCat.ofHom
      (fixedAlgebraMap (affineRealAlgebraMap f) (affineRealAlgebraMap_commutes f)).toRingHom)
  overBase := by
    change Spec.map (CommRingCat.ofHom
        (fixedAlgebraMap (affineRealAlgebraMap f) (affineRealAlgebraMap_commutes f)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℝ (fixedAlgebra (affineRealAlgebraOf Y)))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℝ (fixedAlgebra (affineRealAlgebraOf X))))
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact congrArg Subtype.val
      ((fixedAlgebraMap (affineRealAlgebraMap f) (affineRealAlgebraMap_commutes f)).commutes r)

@[simp]
theorem descendAffineMap_id (X : RealForm.Object) [IsAffine X.X.scheme] :
    descendAffineMap (RealForm.Morphism.id X) = Variety.Morphism.id (descendAffine X) := by
  ext
  change Spec.map _ = 𝟙 (Spec (.of (fixedAlgebra (affineRealAlgebraOf X))))
  rw [← Spec.map_id]
  congr 1

@[simp]
theorem descendAffineMap_comp {X Y Z : RealForm.Object}
    [IsAffine X.X.scheme] [IsAffine Y.X.scheme] [IsAffine Z.X.scheme]
    (g : RealForm.Morphism Y Z) (f : RealForm.Morphism X Y) :
    descendAffineMap (g.comp f) = (descendAffineMap g).comp (descendAffineMap f) := by
  ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1

/-- Functoriality of `descendAffine` on equivariant isomorphisms between affine real forms. -/
def descendAffineIso {X Y : RealForm.Object} [IsAffine X.X.scheme] [IsAffine Y.X.scheme]
    (e : RealForm.Iso X Y) :
    Variety.Iso (descendAffine X) (descendAffine Y) where
  iso :=
    { hom := (descendAffineMap e.toMorphism).hom
      inv := (descendAffineMap e.invMorphism).hom
      hom_inv_id := by
        have h : (descendAffineMap e.invMorphism).comp (descendAffineMap e.toMorphism) =
            Variety.Morphism.id (descendAffine X) := by
          rw [← descendAffineMap_comp, e.invMorphism_comp_toMorphism, descendAffineMap_id]
        exact congrArg Variety.Morphism.hom h
      inv_hom_id := by
        have h : (descendAffineMap e.toMorphism).comp (descendAffineMap e.invMorphism) =
            Variety.Morphism.id (descendAffine Y) := by
          rw [← descendAffineMap_comp, e.toMorphism_comp_invMorphism, descendAffineMap_id]
        exact congrArg Variety.Morphism.hom h }
  overBase := (descendAffineMap e.toMorphism).overBase

/-- The underlying scheme isomorphism `complexificationScheme (descendAffine X) ≅ X.X.scheme`
for an affine real form `X`. -/
def complexifyDescendAffineSchemeIso (X : RealForm.Object) [IsAffine X.X.scheme] :
    complexificationScheme (descendAffine X) ≅ X.X.scheme :=
  let A := affineRealAlgebraOf X
  letI := fixedAlgebra_finiteType A
  letI := fixedAlgebra_reduced A
  Variety.AffineRealDescent.complexificationSpecIso (fixedAlgebra A) ≪≫
    Scheme.Spec.mapIso
      (Variety.AffineRealDescent.ringEquivToCommRingCatIso
        (scalarExtensionEquiv A).toRingEquiv.symm).op ≪≫
    X.X.scheme.isoSpec.symm

theorem complexifyDescendAffineSchemeIso_inv (X : RealForm.Object) [IsAffine X.X.scheme] :
    (complexifyDescendAffineSchemeIso X).inv =
      X.X.scheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (scalarExtensionEquiv (affineRealAlgebraOf X)).toRingHom) ≫
        (@Variety.AffineRealDescent.complexificationSpecIso
          (fixedAlgebra (affineRealAlgebraOf X)) _ _
          (fixedAlgebra_finiteType (affineRealAlgebraOf X))
          (fixedAlgebra_reduced (affineRealAlgebraOf X))).inv := by
  dsimp only [complexifyDescendAffineSchemeIso, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Quiver.Hom.unop_op]
  rw [Category.assoc]
  rfl

/-- Every affine real form `X` is canonically isomorphic to the complexification
`complexify (descendAffine X)` of its descended affine variety over `ℝ`.

Formalizes the affine case of the paper's statement in Section 3.2 of
*Motivic integration and Milnor fiber*. -/
def complexifyDescendAffineIso (X : RealForm.Object) [IsAffine X.X.scheme] :
    RealForm.Iso (complexify (descendAffine X)) X where
  iso := complexifyDescendAffineSchemeIso X
  overC := by
    let A := affineRealAlgebraOf X
    let _ := fixedAlgebra_finiteType A
    let _ := fixedAlgebra_reduced A
    let eSpec : complexificationScheme (descendAffine X) ≅ Spec (.of (ℂ ⊗[ℝ] fixedAlgebra A)) :=
      Variety.AffineRealDescent.complexificationSpecIso (fixedAlgebra A)
    have hinv_snd : eSpec.inv ≫ complexificationSnd (descendAffine X) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] fixedAlgebra A))) :=
      Variety.AffineRealDescent.complexificationSpecIso_inv_snd (fixedAlgebra A)
    change (complexifyDescendAffineSchemeIso X).hom ≫ X.X.toC = complexificationSnd (descendAffine X)
    rw [← Iso.eq_inv_comp]
    symm
    rw [complexifyDescendAffineSchemeIso_inv X]
    change (X.X.scheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫ eSpec.inv) ≫
        complexificationSnd (descendAffine X) = X.X.toC
    rw [Category.assoc, Category.assoc, hinv_snd, ← Spec.map_comp]
    have hmap :
        CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] fixedAlgebra A)) ≫
            CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom =
          CommRingCat.ofHom (Variety.AffineRealDescent.baseToGlobalSections X.X.toC) := by
      ext z
      exact (scalarExtensionEquiv A).commutes z
    rw [hmap, Variety.AffineRealDescent.specMap_baseToGlobalSections,
      X.X.scheme.isoSpec.hom_inv_id_assoc]
  commutes := by
    let A := affineRealAlgebraOf X
    let _ := fixedAlgebra_finiteType A
    let _ := fixedAlgebra_reduced A
    let eSpec : complexificationScheme (descendAffine X) ≅ Spec (.of (ℂ ⊗[ℝ] fixedAlgebra A)) :=
      Variety.AffineRealDescent.complexificationSpecIso (fixedAlgebra A)
    have hinv_conj :
        Spec.map (CommRingCat.ofHom (complexTensorConj (fixedAlgebra A)).toRingHom) ≫ eSpec.inv =
          eSpec.inv ≫ (complexificationRealStructure (descendAffine X)).sigma.asIso.hom :=
      Variety.AffineRealDescent.complexificationSpecIso_inv_conj (fixedAlgebra A)
    have hring_conj :
        CommRingCat.ofHom (complexTensorConj (fixedAlgebra A)).toRingHom ≫
            CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom =
          CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom ≫ X.real.sigma.asIso.hom.appTop :=
      CommRingCat.hom_ext (RingHom.ext fun x => (scalarExtensionEquiv_conj A x).symm)
    have hspec_conj :
        Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (complexTensorConj (fixedAlgebra A)).toRingHom) =
          Spec.map X.real.sigma.asIso.hom.appTop ≫
            Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) := by
      rw [← Spec.map_comp, ← Spec.map_comp, hring_conj]
    change (complexificationRealStructure (descendAffine X)).sigma.asIso.hom ≫
        (complexifyDescendAffineSchemeIso X).hom =
      (complexifyDescendAffineSchemeIso X).hom ≫ X.real.sigma.asIso.hom
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    rw [complexifyDescendAffineSchemeIso_inv X]
    change (X.X.scheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫ eSpec.inv) ≫
        (complexificationRealStructure (descendAffine X)).sigma.asIso.hom =
      X.real.sigma.asIso.hom ≫ (X.X.scheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫ eSpec.inv)
    calc
      (X.X.scheme.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫ eSpec.inv) ≫
          (complexificationRealStructure (descendAffine X)).sigma.asIso.hom
          = X.X.scheme.isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫
              (eSpec.inv ≫ (complexificationRealStructure (descendAffine X)).sigma.asIso.hom) := by
            simp only [Category.assoc]
      _ = X.X.scheme.isoSpec.hom ≫
            Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫
            (Spec.map (CommRingCat.ofHom (complexTensorConj (fixedAlgebra A)).toRingHom) ≫
              eSpec.inv) := by
            rw [← hinv_conj]
      _ = X.X.scheme.isoSpec.hom ≫
            (Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫
              Spec.map (CommRingCat.ofHom (complexTensorConj (fixedAlgebra A)).toRingHom)) ≫
            eSpec.inv := by simp only [Category.assoc]
      _ = X.X.scheme.isoSpec.hom ≫
            (Spec.map X.real.sigma.asIso.hom.appTop ≫
              Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom)) ≫
            eSpec.inv := by rw [hspec_conj]
      _ = (X.X.scheme.isoSpec.hom ≫ Spec.map X.real.sigma.asIso.hom.appTop) ≫
            Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫ eSpec.inv := by
            simp only [Category.assoc]
      _ = X.real.sigma.asIso.hom ≫ X.X.scheme.isoSpec.hom ≫
            Spec.map (CommRingCat.ofHom (scalarExtensionEquiv A).toRingHom) ≫ eSpec.inv := by
            rw [Scheme.isoSpec_hom_naturality, Category.assoc]

/-- Naturality of `complexifyDescendAffineIso` with respect to equivariant morphisms between
affine real forms. -/
theorem complexifyDescendAffineIso_naturality {X Y : RealForm.Object}
    [IsAffine X.X.scheme] [IsAffine Y.X.scheme] (f : RealForm.Morphism X Y) :
    (complexifyDescendAffineIso Y).toMorphism.comp (complexifyMap (descendAffineMap f)) =
      f.comp (complexifyDescendAffineIso X).toMorphism := by
  let AX := affineRealAlgebraOf X
  let AY := affineRealAlgebraOf Y
  let _ := fixedAlgebra_finiteType AX
  let _ := fixedAlgebra_reduced AX
  let _ := fixedAlgebra_finiteType AY
  let _ := fixedAlgebra_reduced AY
  ext
  change (complexifyMap (descendAffineMap f)).hom.hom ≫ (complexifyDescendAffineSchemeIso Y).hom =
    (complexifyDescendAffineSchemeIso X).hom ≫ f.hom.hom
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  rw [complexifyDescendAffineSchemeIso_inv X, complexifyDescendAffineSchemeIso_inv Y]
  let eSpecX : complexificationScheme (descendAffine X) ≅ Spec (.of (ℂ ⊗[ℝ] fixedAlgebra AX)) :=
    Variety.AffineRealDescent.complexificationSpecIso (fixedAlgebra AX)
  let eSpecY : complexificationScheme (descendAffine Y) ≅ Spec (.of (ℂ ⊗[ℝ] fixedAlgebra AY)) :=
    Variety.AffineRealDescent.complexificationSpecIso (fixedAlgebra AY)
  let ψ := fixedAlgebraMap (affineRealAlgebraMap f) (affineRealAlgebraMap_commutes f)
  have hnat :
      eSpecX.inv ≫ (complexifyMap (descendAffineMap f)).hom.hom =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) ψ).toRingHom) ≫
          eSpecY.inv :=
    (Variety.AffineRealDescent.complexificationSpecIso_inv_naturality ψ).symm
  have hring :
      CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) ψ).toRingHom ≫
          CommRingCat.ofHom (scalarExtensionEquiv AX).toRingHom =
        CommRingCat.ofHom (scalarExtensionEquiv AY).toRingHom ≫ f.hom.hom.appTop :=
    CommRingCat.hom_ext (RingHom.ext fun x =>
      (scalarExtensionEquiv_naturality (affineRealAlgebraMap f)
        (affineRealAlgebraMap_commutes f) x).symm)
  have hspec :
      Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AX).toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) ψ).toRingHom) =
        Spec.map f.hom.hom.appTop ≫
          Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AY).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp, hring]
  change (X.X.scheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AX).toRingHom) ≫ eSpecX.inv) ≫
      (complexifyMap (descendAffineMap f)).hom.hom =
    f.hom.hom ≫ (Y.X.scheme.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AY).toRingHom) ≫ eSpecY.inv)
  calc
    (X.X.scheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AX).toRingHom) ≫ eSpecX.inv) ≫
      (complexifyMap (descendAffineMap f)).hom.hom
        = X.X.scheme.isoSpec.hom ≫
            Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AX).toRingHom) ≫
            (eSpecX.inv ≫ (complexifyMap (descendAffineMap f)).hom.hom) := by
          simp only [Category.assoc]
    _ = X.X.scheme.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AX).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) ψ).toRingHom) ≫
            eSpecY.inv) := by
          rw [hnat]
    _ = X.X.scheme.isoSpec.hom ≫
          (Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AX).toRingHom) ≫
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) ψ).toRingHom)) ≫
          eSpecY.inv := by simp only [Category.assoc]
    _ = X.X.scheme.isoSpec.hom ≫
          (Spec.map f.hom.hom.appTop ≫
            Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AY).toRingHom)) ≫
          eSpecY.inv := by rw [hspec]
    _ = (X.X.scheme.isoSpec.hom ≫ Spec.map f.hom.hom.appTop) ≫
          Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AY).toRingHom) ≫ eSpecY.inv := by
          simp only [Category.assoc]
    _ = f.hom.hom ≫ Y.X.scheme.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (scalarExtensionEquiv AY).toRingHom) ≫ eSpecY.inv := by
          rw [Scheme.isoSpec_hom_naturality, Category.assoc]

/-- Complexification of an affine variety over `ℝ` is affine. -/
theorem complexify_isAffine (Y : Variety.Object ℝ) [IsAffine Y.scheme] :
    IsAffine (complexify Y).X.scheme := by
  have : IsAffineHom specRealToComplexBase := Complexification.specRealToComplexBase_isAffineHom
  have : IsAffineHom (complexificationFst Y) :=
    RealStructure.reducedPullbackFst_isAffineHom Y.toBase specRealToComplexBase
  exact isAffine_of_isAffineHom (complexificationFst Y)

/-- For any affine variety `Y` over `ℝ`, descending its complexification recovers `Y` up to
canonical isomorphism. -/
def descendAffineComplexifyIso (Y : Variety.Object ℝ) [IsAffine Y.scheme] :
    @Variety.Iso ℝ _ (@descendAffine (complexify Y) (complexify_isAffine Y)) Y := by
  letI : IsAffine (complexify Y).X.scheme := complexify_isAffine Y
  letI : Algebra ℝ Γ(Y.scheme, ⊤) :=
    (Variety.AffineRealDescent.baseToGlobalSections Y.toBase).toAlgebra
  haveI : LocallyOfFiniteType Y.toBase := Y.locally_finite_type
  haveI : Algebra.FiniteType ℝ Γ(Y.scheme, ⊤) :=
    Variety.AffineRealDescent.finiteType_globalSections_of_locallyOfFiniteType Y.toBase
  haveI : IsReduced Γ(Y.scheme, ⊤) := Y.reduced.component_reduced ⊤
  let B : Variety.Object ℝ :=
    Variety.AffineRealDescent.specVarietyOfRealAlgebra Γ(Y.scheme, ⊤)
  letI : IsAffine B.scheme := Variety.AffineRealDescent.specVarietyOfRealAlgebra_isAffine _
  letI : IsAffine (complexify B).X.scheme := complexify_isAffine B
  let eY : Variety.Iso Y B :=
    { iso := Y.scheme.isoSpec
      overBase := by
        change Y.scheme.isoSpec.hom ≫
            Spec.map (CommRingCat.ofHom (Variety.AffineRealDescent.baseToGlobalSections Y.toBase)) =
          Y.toBase
        rw [Variety.AffineRealDescent.specMap_baseToGlobalSections,
          Y.scheme.isoSpec.hom_inv_id_assoc] }
  let eC : RealForm.Iso (complexify Y) (complexify B) := complexifyIso eY
  let eD1 : Variety.Iso (descendAffine (complexify Y)) (descendAffine (complexify B)) :=
    descendAffineIso eC
  let eSpec : complexificationScheme B ≅ Spec (.of (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤))) :=
    Variety.AffineRealDescent.complexificationSpecIso Γ(Y.scheme, ⊤)
  let eΓ : CommRingCat.of (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤)) ≅ Γ(complexificationScheme B, ⊤) :=
    { hom := (Scheme.ΓSpecIso (.of (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤)))).inv ≫ eSpec.hom.appTop
      inv := eSpec.inv.appTop ≫ (Scheme.ΓSpecIso (.of (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤)))).hom
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc eSpec.hom.appTop, ← Scheme.Hom.comp_appTop,
          eSpec.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).hom, Iso.hom_inv_id,
          Category.id_comp, ← Scheme.Hom.comp_appTop, eSpec.hom_inv_id, Scheme.Hom.id_appTop] }
  let φ : (complexTensorRealAlgebra Γ(Y.scheme, ⊤)).A ≃ₐ[ℂ]
      (affineRealAlgebraOf (complexify B)).A :=
    { toRingEquiv := Variety.AffineRealDescent.commRingCatIsoToRingEquiv eΓ
      commutes' := fun z => by
        have hcomp :
            CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤))) ≫ eΓ.hom =
              (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (complexificationSnd B).appTop := by
          dsimp only [eΓ]
          rw [← Category.assoc]
          have h1 :
              CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤))) ≫
                  (Scheme.ΓSpecIso (.of (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤)))).inv =
                (Scheme.ΓSpecIso (.of ℂ)).inv ≫
                  (Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤))))).appTop :=
            Scheme.ΓSpecIso_inv_naturality _
          rw [h1, Category.assoc]
          congr 1
          rw [← Scheme.Hom.comp_appTop]
          congr 1
          rw [← Variety.AffineRealDescent.complexificationSpecIso_inv_snd,
            eSpec.hom_inv_id_assoc]
        exact congrArg (fun m : CommRingCat.of ℂ ⟶ Γ(complexificationScheme B, ⊤) => m z) hcomp }
  have hφ_conj : ∀ a,
      (affineRealAlgebraOf (complexify B)).sigma (φ a) =
        φ ((complexTensorRealAlgebra Γ(Y.scheme, ⊤)).sigma a) := by
    intro a
    have hσ_eq :
        (complexificationRealStructure B).sigma.asIso.hom ≫ eSpec.hom =
          eSpec.hom ≫ Spec.map (CommRingCat.ofHom (complexTensorConj Γ(Y.scheme, ⊤)).toRingHom) := by
      change (complexificationRealStructure (Variety.AffineRealDescent.specVarietyOfRealAlgebra
          Γ(Y.scheme, ⊤))).sigma.asIso.hom ≫ eSpec.hom = _
      rw [← Iso.eq_comp_inv, Category.assoc,
        Variety.AffineRealDescent.complexificationSpecIso_inv_conj, eSpec.hom_inv_id_assoc]
    have hcomp :
        eΓ.hom ≫ (complexificationRealStructure B).sigma.asIso.hom.appTop =
          CommRingCat.ofHom (complexTensorConj Γ(Y.scheme, ⊤)).toRingHom ≫ eΓ.hom := by
      dsimp only [eΓ]
      rw [Category.assoc]
      have h1 :
          eSpec.hom.appTop ≫ (complexificationRealStructure B).sigma.asIso.hom.appTop =
            (Spec.map (CommRingCat.ofHom (complexTensorConj Γ(Y.scheme, ⊤)).toRingHom)).appTop ≫
              eSpec.hom.appTop := by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
        exact congrArg Scheme.Hom.appTop hσ_eq
      rw [h1, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (complexTensorConj Γ(Y.scheme, ⊤)).toRingHom),
        Category.assoc]
    exact congrArg
      (fun m : CommRingCat.of (ℂ ⊗[ℝ] Γ(Y.scheme, ⊤)) ⟶ Γ(complexificationScheme B, ⊤) => m a)
      hcomp
  let eFixed : Γ(Y.scheme, ⊤) ≃ₐ[ℝ]
      ↥(fixedAlgebra (affineRealAlgebraOf (complexify B))) :=
    (fixedAlgebraComplexTensorEquiv Γ(Y.scheme, ⊤)).trans (fixedAlgebraEquiv φ hφ_conj)
  let eD2 : Variety.Iso (descendAffine (complexify B)) B :=
    { iso := Scheme.Spec.mapIso
        (Variety.AffineRealDescent.ringEquivToCommRingCatIso eFixed.toRingEquiv).op
      overBase := by
        change Spec.map (CommRingCat.ofHom eFixed.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℝ Γ(Y.scheme, ⊤))) =
          Spec.map (CommRingCat.ofHom
            (algebraMap ℝ (fixedAlgebra (affineRealAlgebraOf (complexify B)))))
        rw [← Spec.map_comp]
        congr 1
        ext r
        exact congrArg Subtype.val (eFixed.commutes r) }
  exact (eD1.trans eD2).trans eY.symm

end MotivicMilnor.Section3
