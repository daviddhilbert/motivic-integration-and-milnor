import MilnorSection4.TopologicalMilnor
import MilnorSection4.Lemma422
import MilnorSection3.FiberDisc

/-!
# Section 4.2.2 · The complex topological Milnor fibre and Theorem 4.23

This module formalizes the complex Milnor fibre comparison of Section 4.2.2 of G. Fichou and
Y. Yin, *Motivic integration and Milnor fiber*, culminating in Theorem 4.23:

1. **Complex polynomial germ charts (`ComplexGermChart`, `ComplexGermChart.EtaleAtOrigin`)**:
   affine presentations of a smooth complex germ at the origin in `𝔸^N_ℂ` by complex polynomials
   `F_1, ..., F_k`, `f`, and étale coordinates `q_1, ..., q_d` vanishing at `0`, with invertible
   combined `(F, q)` Jacobian at `0` when `k + d = N`.
2. **Real-pair coordinates and topological Milnor fibres over `ℝ` and `RealPuiseux`**:
   identifying `ℂ^N ≃ ℝ^{2N}` and `ComplexPuiseux^N ≃ RealPuiseux^{2N}` via real and imaginary
   parts, we define the closed, open, and boundary topological Milnor fibres `F̄_{a,r}`, `F_{a,r}`,
   and `∂F̄_{a,r}` in `ℝ^{2N}` (semialgebraic), their Puiseux counterparts `𝓕̄_r`, `𝓕_r`, `∂𝓕̄_r`
   in `RealPuiseux^{2N}`, and the infinitesimal complex Milnor fibre `𝓕` as a `TVF_*` object.
3. **Literature input (`ComplexMilnorBoundaryEuler`)**:
   for `0 < a ≪ r ≪ 1` in an étale complex germ chart, the o-minimal Euler characteristic over `ℝ`
   of the boundary `∂F̄_{a,r}` vanishes.
4. **Complex analogues of Lemmas 4.13 and 4.14**:
   * `complex_lemma_4_13`: for sufficiently small positive non-infinitesimal `r`,
     `[𝓕] = [𝓕̄_r] - [(0, r] \ 𝓜^+] · [∂𝓕̄_r]` and `[𝓕] = [𝓕_r] - [(0, r) \ 𝓜^+] · [∂𝓕̄_r]`
     in `K TVF_*`.
   * `complex_lemma_4_14`: for every real `r > 0` and sufficiently small real `a > 0`, the
     o-minimal Euler characteristics of `F̄_{a,r}`, `F_{a,r}`, and `∂F̄_{a,r}` over `ℝ` equal those
     of `𝓕̄_r`, `𝓕_r`, and `∂𝓕̄_r` over `RealPuiseux`.
5. **Nonarchimedean Milnor fibre `𝒳`, Lemma 3.27A, and `closedD_VF`**:
   constructing `𝒳` and its point fibre `𝒳_point` as objects of `VF_*` over `ℂ((t))`
   (`closedPuiseuxPaperGround`), Lemma 3.27A yields `[𝒳] = [rv(t)^♯] · [𝒳_point]` in `K VF_*`.
   Under `closedD_VF`, `[𝒳_point]` maps to `[𝓕]` and `[rv(t)^♯]` maps to `[𝓜(puR)]^2`, whose
   integral under `∫^T` is `[1]^2`, giving `∫^T (D_VF [𝒳]) = [1]^2 · ∫^T [𝓕]` and
   `χ^T_{b,g}(D_VF [𝒳]) = χ^T_{b,g}([𝓕])`. Together with Lemma 4.22, this gives
   `χ_ℂ([𝒳]) = χ^T_b([𝓕]) = χ^T_g([𝓕])`.
6. **Theorem 4.23 (`theorem_4_23`)**:
   for sufficiently small `0 < a ≪ r ≪ 1`, both `F̄_{a,r}` and `F_{a,r}` have matching o-minimal
   Euler characteristics, which also coincide with `χ^T_b([𝓕])`, `χ^T_g([𝓕])`, and `χ_ℂ([𝒳])`.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3
open Algebra.GrothendieckAddGroup
open scoped Matrix

namespace MotivicMilnor.Section4

/-! ### Part 1: Complex polynomial germ charts and Jacobian regularity -/

/-- A local polynomial presentation of a complex germ at the origin: defining equations
`F_1, ..., F_k ∈ ℂ[X_1, ..., X_N]`, a regular function `f ∈ ℂ[X_1, ..., X_N]`, and chart
coordinates `q_1, ..., q_d ∈ ℂ[X_1, ..., X_N]`, all vanishing at `0 ∈ ℂ^N`. -/
structure ComplexGermChart where
  /-- Ambient affine dimension `N`. -/
  ambient : ℕ
  /-- Target coordinate dimension `d`. -/
  dim : ℕ
  /-- Number of defining equations `k`. -/
  equations : ℕ
  /-- Defining equations `F_1, ..., F_k` of the affine chart in `𝔸^N_ℂ`. -/
  F : Fin equations → MvPolynomial (Fin ambient) ℂ
  /-- Polynomial representative of the regular function `f`. -/
  f : MvPolynomial (Fin ambient) ℂ
  /-- Polynomial coordinates `q_1, ..., q_d` of the chart map to `𝔸^d_ℂ`. -/
  q : Fin dim → MvPolynomial (Fin ambient) ℂ
  /-- The origin satisfies the equations `F(0) = 0`. -/
  origin_F : ∀ j, MvPolynomial.constantCoeff (F j) = 0
  /-- The function vanishes at the origin: `f(0) = 0`. -/
  origin_f : MvPolynomial.constantCoeff f = 0
  /-- The chart map sends the origin to `0`: `q(0) = 0`. -/
  origin_q : ∀ i, MvPolynomial.constantCoeff (q i) = 0

namespace ComplexGermChart

/-- The combined tuple `(F, q) : Fin (equations + dim) → ℂ[X_1, ..., X_N]`. -/
def combined (C : ComplexGermChart) : Fin (C.equations + C.dim) → MvPolynomial (Fin C.ambient) ℂ :=
  Fin.append C.F C.q

/-- The `(equations + dim) × ambient` Jacobian matrix of `(F, q)` at the origin `0 ∈ ℂ^N`. -/
def jacobianAtOrigin (C : ComplexGermChart) :
    Matrix (Fin (C.equations + C.dim)) (Fin C.ambient) ℂ :=
  fun i j => MvPolynomial.constantCoeff (MvPolynomial.pderiv j (C.combined i))

/-- When `equations + dim = ambient`, the square `ambient × ambient` Jacobian matrix of `(F, q)`
at the origin. -/
def squareJacobian (C : ComplexGermChart) (h : C.equations + C.dim = C.ambient) :
    Matrix (Fin C.ambient) (Fin C.ambient) ℂ :=
  fun i j => C.jacobianAtOrigin (Fin.cast h.symm i) j

/-- The complex polynomial chart `C` is étale at the origin: `equations + dim = ambient` and the
combined `(F, q)` Jacobian matrix at `0` has nonzero determinant over `ℂ`. -/
structure EtaleAtOrigin (C : ComplexGermChart) : Prop where
  /-- Complete-intersection dimension count `k + d = N`. -/
  dim_eq : C.equations + C.dim = C.ambient
  /-- Nonvanishing of the combined `(F, q)` Jacobian determinant at the origin. -/
  det_ne_zero : (C.squareJacobian dim_eq).det ≠ 0

end ComplexGermChart

/-! ### Part 2: Real-pair coordinates on `ℂ^N` and complex polynomial evaluation -/

/-- Interleaved real-coordinate identification `(Fin n → ℂ) ≃ (Fin (2 * n) → ℝ)` sending
`z = (z_0, ..., z_{n-1})` to `(Re z_0, Im z_0, ..., Re z_{n-1}, Im z_{n-1})`. -/
def complexTupleEquiv (n : ℕ) : (Fin n → ℂ) ≃ (Fin (2 * n) → ℝ) where
  toFun z j :=
    if j.val % 2 = 0 then
      (z ⟨j.val / 2, by omega⟩).re
    else
      (z ⟨j.val / 2, by omega⟩).im
  invFun p i :=
    ⟨p ⟨2 * i.val, by omega⟩, p ⟨2 * i.val + 1, by omega⟩⟩
  left_inv z := by
    funext i
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have h1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * i.val) / 2 = i.val := by omega
    have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
    apply Complex.ext
    · simp only [h0, ↓reduceIte, hd0, Fin.eta]
    · simp only [h1, ↓reduceIte, hd1, Fin.eta]
  right_inv p := by
    funext j
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only; omega

@[simp]
theorem complexTupleEquiv_re {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    complexTupleEquiv n z ⟨2 * i.val, by omega⟩ = (z i).re := by
  have h0 : (2 * i.val) % 2 = 0 := by omega
  have hd0 : (2 * i.val) / 2 = i.val := by omega
  simp [complexTupleEquiv, h0, hd0]

@[simp]
theorem complexTupleEquiv_im {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    complexTupleEquiv n z ⟨2 * i.val + 1, by omega⟩ = (z i).im := by
  have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
  simp [complexTupleEquiv, hd1]

namespace ComplexMilnor

private def complexRingEquivGaussian : ℂ ≃+* GaussianPair ℝ where
  toFun z := ⟨z.re, z.im⟩
  invFun p := ⟨p.re, p.im⟩
  left_inv z := by apply Complex.ext <;> rfl
  right_inv p := by apply GaussianPair.ext <;> rfl
  map_mul' z w := by apply GaussianPair.ext <;> simp
  map_add' z w := by apply GaussianPair.ext <;> simp

private def evalGaussianPolyReal {n : ℕ} (p : Fin (2 * n) → ℝ) :
    GaussianPair (MvPolynomial (Fin (2 * n)) ℝ) →+* GaussianPair ℝ where
  toFun g := ⟨MvPolynomial.eval p g.re, MvPolynomial.eval p g.im⟩
  map_one' := by apply GaussianPair.ext <;> simp
  map_mul' g₁ g₂ := by apply GaussianPair.ext <;> simp
  map_zero' := by apply GaussianPair.ext <;> simp
  map_add' g₁ g₂ := by apply GaussianPair.ext <;> simp

private theorem eval_complex_gaussian {n : ℕ} (p : Fin (2 * n) → ℝ) :
    complexRingEquivGaussian.toRingHom.comp
        (MvPolynomial.eval₂Hom (RingHom.id ℂ) ((complexTupleEquiv n).symm p)) =
      (evalGaussianPolyReal p).comp ComplexPairs.mvPolyToGaussian := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.id_apply,
      ComplexPairs.mvPolyToGaussian, ComplexPairs.complexToGaussianPoly, evalGaussianPolyReal,
      complexRingEquivGaussian, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      RingEquiv.toRingHom_eq_coe, MvPolynomial.eval_C]
    rfl
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', ComplexPairs.mvPolyToGaussian,
      evalGaussianPolyReal, complexRingEquivGaussian, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, RingEquiv.toRingHom_eq_coe, MvPolynomial.eval_X]
    rfl

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (g : Fin (2 * n) → M) :
    ∑ j : Fin (2 * n), g j =
      ∑ i : Fin n, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
      left_inv := fun ⟨i, b⟩ => by
        ext <;> dsimp only <;> omega
      right_inv := fun j => by
        ext; dsimp only; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  rfl

end ComplexMilnor

/-- Evaluating a complex polynomial `g ∈ ℂ[X_1, ..., X_n]` at `z ∈ ℂ^n` has real part equal to
`mvPolyRe g` evaluated at the real coordinates of `z`. -/
theorem re_eval_complexPoly {n : ℕ} (g : MvPolynomial (Fin n) ℂ) (p : Fin (2 * n) → ℝ) :
    (MvPolynomial.eval ((complexTupleEquiv n).symm p) g).re =
      MvPolynomial.eval p (mvPolyRe g) :=
  congrArg (fun φ => (φ g).re) (ComplexMilnor.eval_complex_gaussian p)

/-- Evaluating a complex polynomial `g ∈ ℂ[X_1, ..., X_n]` at `z ∈ ℂ^n` has imaginary part equal
to `mvPolyIm g` evaluated at the real coordinates of `z`. -/
theorem im_eval_complexPoly {n : ℕ} (g : MvPolynomial (Fin n) ℂ) (p : Fin (2 * n) → ℝ) :
    (MvPolynomial.eval ((complexTupleEquiv n).symm p) g).im =
      MvPolynomial.eval p (mvPolyIm g) :=
  congrArg (fun φ => (φ g).im) (ComplexMilnor.eval_complex_gaussian p)

/-- The squared Euclidean norm on `ℝ^{2n}` coincides with `∑ i, Complex.normSq (z i)` on `ℂ^n`. -/
theorem sqNorm_eq_sum_complex_normSq {n : ℕ} (p : Fin (2 * n) → ℝ) :
    sqNorm p = ∑ i : Fin n, Complex.normSq ((complexTupleEquiv n).symm p i) := by
  unfold sqNorm
  rw [ComplexMilnor.sum_fin_two_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change p ⟨2 * i.val, by omega⟩ ^ 2 + p ⟨2 * i.val + 1, by omega⟩ ^ 2 =
    Complex.normSq ⟨p ⟨2 * i.val, by omega⟩, p ⟨2 * i.val + 1, by omega⟩⟩
  rw [Complex.normSq_apply]
  ring

/-- The squared Euclidean norm on `RealPuiseux^{2n}` equals
`∑ i, (Re c_i)^2 + (Im c_i)^2` on `ComplexPuiseux^n`. -/
theorem sqNorm_vfTupleEquiv {n : ℕ} (c : Fin n → ComplexPuiseux) :
    sqNorm (vfTupleEquiv n c) =
      ∑ i : Fin n, (complexPuiseuxRe (c i) ^ 2 + complexPuiseuxIm (c i) ^ 2) := by
  unfold sqNorm
  rw [ComplexMilnor.sum_fin_two_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vfTupleEquiv_re, vfTupleEquiv_im]

/-- The uniformizer `t = puiseuxRoot 1` inside `ComplexPuiseux`. -/
def complexPuiseuxUniformizer : ComplexPuiseux :=
  puiseuxRoot (k := ℂ) 1

theorem realPuiseuxToComplexPuiseux_puiseuxUniformizer :
    realPuiseuxToComplexPuiseux puiseuxUniformizer = complexPuiseuxUniformizer := by
  apply Subtype.ext
  ext q
  rw [realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_coeff, Complex.ofRealHom_eq_coe,
    puiseuxUniformizer, complexPuiseuxUniformizer, puiseuxRoot_coe, puiseuxRoot_coe]
  by_cases hq : q = 1
  · subst hq
    simp
  · simp [HahnSeries.coeff_single_of_ne hq]

theorem complexPuiseuxRe_uniformizer :
    complexPuiseuxRe complexPuiseuxUniformizer = puiseuxUniformizer := by
  rw [← realPuiseuxToComplexPuiseux_puiseuxUniformizer]
  have h : realPuiseuxToComplexPuiseux puiseuxUniformizer =
      pairToComplexPuiseux (puiseuxUniformizer, 0) := by
    simp [pairToComplexPuiseux]
  rw [h, complexPuiseuxRe_pair]

theorem complexPuiseuxIm_uniformizer :
    complexPuiseuxIm complexPuiseuxUniformizer = 0 := by
  rw [← realPuiseuxToComplexPuiseux_puiseuxUniformizer]
  have h : realPuiseuxToComplexPuiseux puiseuxUniformizer =
      pairToComplexPuiseux (puiseuxUniformizer, 0) := by
    simp [pairToComplexPuiseux]
  rw [h, complexPuiseuxIm_pair]

theorem evalRealPoly_eq_eval_map {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (p : Fin m → RealPuiseux) :
    evalRealPoly P p = MvPolynomial.eval p (MvPolynomial.map realToRealPuiseux P) := by
  rw [evalRealPoly, MvPolynomial.eval_map]

/-! ### Part 3: Complex Milnor fibres over `ℝ` and `RealPuiseux`, and the boundary input -/

namespace ComplexMilnor

/-- Semialgebraic formula over `ℝ` in `2 * C.ambient` variables expressing `F_j(x) = 0` for all
defining equations `j : Fin C.equations` (both real and imaginary parts). -/
def chartEquationsFormula (C : ComplexGermChart) : Semialgebraic.Formula ℝ (2 * C.ambient) :=
  Trivialization.conjList
    ((List.finRange C.equations).map fun j =>
      .and (.zero (mvPolyRe (C.F j))) (.zero (mvPolyIm (C.F j))))

theorem holds_chartEquationsFormula (C : ComplexGermChart) (x : Fin (2 * C.ambient) → ℝ) :
    (chartEquationsFormula C).holds x ↔
      ∀ j : Fin C.equations,
        MvPolynomial.eval x (mvPolyRe (C.F j)) = 0 ∧
        MvPolynomial.eval x (mvPolyIm (C.F j)) = 0 := by
  simp [chartEquationsFormula, Trivialization.holds_conjList]

theorem holds_baseChange_chartEquationsFormula (C : ComplexGermChart)
    (x : Fin (2 * C.ambient) → RealPuiseux) :
    ((chartEquationsFormula C).baseChange RealPuiseux).holds x ↔
      ∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe (C.F j))) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm (C.F j))) = 0 := by
  simp [chartEquationsFormula, Trivialization.baseChange_conjList, Trivialization.holds_conjList,
    Semialgebraic.Formula.baseChange, algebraMap_real_realPuiseux_eq]

end ComplexMilnor

/-- The closed complex topological Milnor fibre
`F̄_{a, r} = {x ∈ X(ℂ) | ‖x‖² ≤ r² ∧ f(x) = a}` read in `ℝ^{2N}` via `complexTupleEquiv`. -/
def closedComplexRealMilnorFiber (C : ComplexGermChart) (a r : ℝ) :
    Set (Fin (2 * C.ambient) → ℝ) :=
  {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (mvPolyRe (C.F j)) = 0 ∧
        MvPolynomial.eval x (mvPolyIm (C.F j)) = 0) ∧
    sqNorm x ≤ r ^ 2 ∧
    MvPolynomial.eval x (mvPolyRe C.f) = a ∧
    MvPolynomial.eval x (mvPolyIm C.f) = 0}

/-- The open complex topological Milnor fibre
`F_{a, r} = {x ∈ X(ℂ) | ‖x‖² < r² ∧ f(x) = a}` read in `ℝ^{2N}` via `complexTupleEquiv`. -/
def openComplexRealMilnorFiber (C : ComplexGermChart) (a r : ℝ) :
    Set (Fin (2 * C.ambient) → ℝ) :=
  {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (mvPolyRe (C.F j)) = 0 ∧
        MvPolynomial.eval x (mvPolyIm (C.F j)) = 0) ∧
    sqNorm x < r ^ 2 ∧
    MvPolynomial.eval x (mvPolyRe C.f) = a ∧
    MvPolynomial.eval x (mvPolyIm C.f) = 0}

/-- The boundary `∂F̄_{a, r} = {x ∈ X(ℂ) | ‖x‖² = r² ∧ f(x) = a}` of the closed complex
topological Milnor fibre, read in `ℝ^{2N}` via `complexTupleEquiv`. -/
def boundaryComplexRealMilnorFiber (C : ComplexGermChart) (a r : ℝ) :
    Set (Fin (2 * C.ambient) → ℝ) :=
  {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (mvPolyRe (C.F j)) = 0 ∧
        MvPolynomial.eval x (mvPolyIm (C.F j)) = 0) ∧
    sqNorm x = r ^ 2 ∧
    MvPolynomial.eval x (mvPolyRe C.f) = a ∧
    MvPolynomial.eval x (mvPolyIm C.f) = 0}

theorem mem_closedComplexRealMilnorFiber_iff (C : ComplexGermChart) (a r : ℝ)
    (x : Fin (2 * C.ambient) → ℝ) :
    x ∈ closedComplexRealMilnorFiber C a r ↔
      (∀ j : Fin C.equations,
        MvPolynomial.eval ((complexTupleEquiv C.ambient).symm x) (C.F j) = 0) ∧
      (∑ i : Fin C.ambient, Complex.normSq ((complexTupleEquiv C.ambient).symm x i)) ≤ r ^ 2 ∧
      MvPolynomial.eval ((complexTupleEquiv C.ambient).symm x) C.f = (a : ℂ) := by
  simp only [closedComplexRealMilnorFiber, Set.mem_ofPred_eq, ← re_eval_complexPoly,
    ← im_eval_complexPoly, ← sqNorm_eq_sum_complex_normSq, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]

theorem mem_openComplexRealMilnorFiber_iff (C : ComplexGermChart) (a r : ℝ)
    (x : Fin (2 * C.ambient) → ℝ) :
    x ∈ openComplexRealMilnorFiber C a r ↔
      (∀ j : Fin C.equations,
        MvPolynomial.eval ((complexTupleEquiv C.ambient).symm x) (C.F j) = 0) ∧
      (∑ i : Fin C.ambient, Complex.normSq ((complexTupleEquiv C.ambient).symm x i)) < r ^ 2 ∧
      MvPolynomial.eval ((complexTupleEquiv C.ambient).symm x) C.f = (a : ℂ) := by
  simp only [openComplexRealMilnorFiber, Set.mem_ofPred_eq, ← re_eval_complexPoly,
    ← im_eval_complexPoly, ← sqNorm_eq_sum_complex_normSq, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]

theorem mem_boundaryComplexRealMilnorFiber_iff (C : ComplexGermChart) (a r : ℝ)
    (x : Fin (2 * C.ambient) → ℝ) :
    x ∈ boundaryComplexRealMilnorFiber C a r ↔
      (∀ j : Fin C.equations,
        MvPolynomial.eval ((complexTupleEquiv C.ambient).symm x) (C.F j) = 0) ∧
      (∑ i : Fin C.ambient, Complex.normSq ((complexTupleEquiv C.ambient).symm x i)) = r ^ 2 ∧
      MvPolynomial.eval ((complexTupleEquiv C.ambient).symm x) C.f = (a : ℂ) := by
  simp only [boundaryComplexRealMilnorFiber, Set.mem_ofPred_eq, ← re_eval_complexPoly,
    ← im_eval_complexPoly, ← sqNorm_eq_sum_complex_normSq, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]

theorem openComplexRealMilnorFiber_disjoint_boundary (C : ComplexGermChart) (a r : ℝ) :
    Disjoint (openComplexRealMilnorFiber C a r) (boundaryComplexRealMilnorFiber C a r) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hlt, _⟩ ⟨_, heq, _⟩
  exact hlt.ne heq

theorem openComplexRealMilnorFiber_union_boundary (C : ComplexGermChart) (a r : ℝ) :
    openComplexRealMilnorFiber C a r ∪ boundaryComplexRealMilnorFiber C a r =
      closedComplexRealMilnorFiber C a r := by
  ext x
  simp only [Set.mem_union, openComplexRealMilnorFiber, boundaryComplexRealMilnorFiber,
    closedComplexRealMilnorFiber, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hF, hlt, hf⟩ | ⟨hF, heq, hf⟩)
    · exact ⟨hF, hlt.le, hf⟩
    · exact ⟨hF, heq.le, hf⟩
  · rintro ⟨hF, hle, hf⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hF, hlt, hf⟩
    · exact Or.inr ⟨hF, heq, hf⟩

theorem isSemialgebraic_closedComplexRealMilnorFiber (C : ComplexGermChart) (a r : ℝ) :
    Semialgebraic.IsSemialgebraic (closedComplexRealMilnorFiber C a r) := by
  refine ⟨.and (ComplexMilnor.chartEquationsFormula C)
      (.and (.neg (.pos (sqNormPoly (2 * C.ambient) ℝ - MvPolynomial.C (r ^ 2))))
        (.and (.zero (mvPolyRe C.f - MvPolynomial.C a)) (.zero (mvPolyIm C.f)))), ?_⟩
  ext x
  simp only [closedComplexRealMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    ComplexMilnor.holds_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_pos, not_lt, sub_eq_zero]

theorem isSemialgebraic_openComplexRealMilnorFiber (C : ComplexGermChart) (a r : ℝ) :
    Semialgebraic.IsSemialgebraic (openComplexRealMilnorFiber C a r) := by
  refine ⟨.and (ComplexMilnor.chartEquationsFormula C)
      (.and (.pos (MvPolynomial.C (r ^ 2) - sqNormPoly (2 * C.ambient) ℝ))
        (.and (.zero (mvPolyRe C.f - MvPolynomial.C a)) (.zero (mvPolyIm C.f)))), ?_⟩
  ext x
  simp only [openComplexRealMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    ComplexMilnor.holds_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_pos, sub_eq_zero]

theorem isSemialgebraic_boundaryComplexRealMilnorFiber (C : ComplexGermChart) (a r : ℝ) :
    Semialgebraic.IsSemialgebraic (boundaryComplexRealMilnorFiber C a r) := by
  refine ⟨.and (ComplexMilnor.chartEquationsFormula C)
      (.and (.zero (sqNormPoly (2 * C.ambient) ℝ - MvPolynomial.C (r ^ 2)))
        (.and (.zero (mvPolyRe C.f - MvPolynomial.C a)) (.zero (mvPolyIm C.f)))), ?_⟩
  ext x
  simp only [boundaryComplexRealMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    ComplexMilnor.holds_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_eq_zero]

/-- The class `[F̄_{a, r}] ∈ KDef ℝ` of the closed complex topological Milnor fibre. -/
def closedComplexRealMilnorFiberClass (C : ComplexGermChart) (a r : ℝ) : KDef ℝ :=
  KDef.clsSet (closedComplexRealMilnorFiber C a r)
    (isSemialgebraic_closedComplexRealMilnorFiber C a r)

/-- The class `[F_{a, r}] ∈ KDef ℝ` of the open complex topological Milnor fibre. -/
def openComplexRealMilnorFiberClass (C : ComplexGermChart) (a r : ℝ) : KDef ℝ :=
  KDef.clsSet (openComplexRealMilnorFiber C a r)
    (isSemialgebraic_openComplexRealMilnorFiber C a r)

/-- The class `[∂F̄_{a, r}] ∈ KDef ℝ` of the boundary of the complex topological Milnor fibre. -/
def boundaryComplexRealMilnorFiberClass (C : ComplexGermChart) (a r : ℝ) : KDef ℝ :=
  KDef.clsSet (boundaryComplexRealMilnorFiber C a r)
    (isSemialgebraic_boundaryComplexRealMilnorFiber C a r)

/-- Additivity `[F̄_{a, r}] = [F_{a, r}] + [∂F̄_{a, r}]` in `KDef ℝ`. -/
theorem closedComplexRealMilnorFiberClass_eq_add (C : ComplexGermChart) (a r : ℝ) :
    closedComplexRealMilnorFiberClass C a r =
      openComplexRealMilnorFiberClass C a r + boundaryComplexRealMilnorFiberClass C a r := by
  unfold closedComplexRealMilnorFiberClass openComplexRealMilnorFiberClass
    boundaryComplexRealMilnorFiberClass
  have h1 := KDef.cls_eq_of_domain_eq (isSemialgebraic_closedComplexRealMilnorFiber C a r)
    ((isSemialgebraic_openComplexRealMilnorFiber C a r).union
      (isSemialgebraic_boundaryComplexRealMilnorFiber C a r))
    (openComplexRealMilnorFiber_union_boundary C a r).symm
  exact h1.trans (KDef.cls_disjointUnion (isSemialgebraic_openComplexRealMilnorFiber C a r)
    (isSemialgebraic_boundaryComplexRealMilnorFiber C a r)
    (openComplexRealMilnorFiber_disjoint_boundary C a r))

/-- Literature input: vanishing of the o-minimal Euler characteristic of the boundary `∂F̄_{a,r}`
of the complex topological Milnor fibre for `0 < a ≪ r ≪ 1`.

In a smooth complex germ chart `C` of dimension `d` at the origin, for sufficiently small real
`0 < a ≪ r ≪ 1`, the fibre `f⁻¹(a)` meets the sphere `{x ∈ ℂ^N : ‖x‖ = r}` transversally
(for an isolated singularity J. Milnor, *Singular points of complex hypersurfaces*, 1968; in general
H. A. Hamm and Lê D. T., *Un théorème de Zariski du type de Lefschetz*, 1973), so `∂F̄_{a,r}` is a compact smooth
manifold without boundary of odd real dimension `2d - 3` (and empty when `d ≤ 1` or when `f`
vanishes identically near `0`). The topological Euler characteristic of a closed manifold of odd
dimension vanishes, and for compact semialgebraic sets the o-minimal Euler characteristic equals
the topological Euler characteristic (M. Coste, *Real algebraic sets*, §1.8).

Formulated uniformly over every function satisfying `IsSemialgebraicEuler ℝ`, so the hypothesis
does not depend on cell decomposition or Euler characteristic existence. -/
structure ComplexMilnorBoundaryEuler : Prop where
  /-- For every étale complex germ chart `C`, there is `r₀ > 0` such that for every `r ∈ (0, r₀)`
  there is `a₀ > 0` such that for every `a ∈ (0, a₀)`, every semialgebraic Euler characteristic on
  `ℝ` vanishes on `∂F̄_{a,r}` read in `ℝ^{2N}`. -/
  euler_boundary_eq_zero :
    ∀ (C : ComplexGermChart), C.EtaleAtOrigin →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
          ∀ (χ : (n : ℕ) → Set (Fin n → ℝ) → ℤ), IsSemialgebraicEuler ℝ χ →
            χ (2 * C.ambient) (boundaryComplexRealMilnorFiber C a r) = 0

theorem ComplexMilnorBoundaryEuler.ominimalEuler_eq_zero
    (hmilnor : ComplexMilnorBoundaryEuler)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (C : ComplexGermChart) (hC : C.EtaleAtOrigin) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        ominimalEuler hcell heuler ℝ (boundaryComplexRealMilnorFiberClass C a r) = 0 := by
  obtain ⟨r₀, hr₀, h⟩ := hmilnor.euler_boundary_eq_zero C hC
  refine ⟨r₀, hr₀, fun r hr_pos hr_lt => ?_⟩
  obtain ⟨a₀, ha₀, ha⟩ := h r hr_pos hr_lt
  refine ⟨a₀, ha₀, fun a ha_pos ha_lt => ?_⟩
  obtain ⟨χ, hχ⟩ := heuler.exists_euler ℝ
  rw [boundaryComplexRealMilnorFiberClass, ominimalEuler_clsSet hcell heuler ℝ hχ]
  exact ha a ha_pos ha_lt χ hχ

/-! #### Semialgebraic complex Milnor fibres over `RealPuiseux` (`puR^{2N}`) -/

/-- The closed Puiseux complex Milnor fibre
`𝓕̄_r = {x ∈ X(puC) | ‖x‖² ≤ r² ∧ f(x) = t}` read in `RealPuiseux^{2N}`. -/
def closedComplexPuiseuxMilnorFiber (C : ComplexGermChart) (r : RealPuiseux) :
    Set (Fin (2 * C.ambient) → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe (C.F j))) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm (C.F j))) = 0) ∧
    sqNorm x ≤ r ^ 2 ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f)) = puiseuxUniformizer ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)) = 0}

/-- The open Puiseux complex Milnor fibre
`𝓕_r = {x ∈ X(puC) | ‖x‖² < r² ∧ f(x) = t}` read in `RealPuiseux^{2N}`. -/
def openComplexPuiseuxMilnorFiber (C : ComplexGermChart) (r : RealPuiseux) :
    Set (Fin (2 * C.ambient) → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe (C.F j))) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm (C.F j))) = 0) ∧
    sqNorm x < r ^ 2 ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f)) = puiseuxUniformizer ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)) = 0}

/-- The boundary `∂𝓕̄_r = {x ∈ X(puC) | ‖x‖² = r² ∧ f(x) = t}` read in `RealPuiseux^{2N}`. -/
def boundaryComplexPuiseuxMilnorFiber (C : ComplexGermChart) (r : RealPuiseux) :
    Set (Fin (2 * C.ambient) → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe (C.F j))) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm (C.F j))) = 0) ∧
    sqNorm x = r ^ 2 ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f)) = puiseuxUniformizer ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)) = 0}

theorem mem_closedComplexPuiseuxMilnorFiber_iff (C : ComplexGermChart) (r : RealPuiseux)
    (x : Fin (2 * C.ambient) → RealPuiseux) :
    x ∈ closedComplexPuiseuxMilnorFiber C r ↔
      (∀ j : Fin C.equations, evalComplexPoly (C.F j) ((vfTupleEquiv C.ambient).symm x) = 0) ∧
      sqNorm x ≤ r ^ 2 ∧
      evalComplexPoly C.f ((vfTupleEquiv C.ambient).symm x) = complexPuiseuxUniformizer := by
  have heq_iff (u v : ComplexPuiseux) :
      u = v ↔
        complexPuiseuxRe u = complexPuiseuxRe v ∧ complexPuiseuxIm u = complexPuiseuxIm v := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hre, him⟩
      exact complexPuiseuxEquivPair.injective (Prod.ext hre him)
  simp only [closedComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq, heq_iff, complexPuiseuxRe_zero,
    complexPuiseuxIm_zero, complexPuiseuxRe_uniformizer, complexPuiseuxIm_uniformizer,
    complexPuiseuxRe_evalComplexPoly, complexPuiseuxIm_evalComplexPoly, evalRealPoly_eq_eval_map]

theorem mem_openComplexPuiseuxMilnorFiber_iff (C : ComplexGermChart) (r : RealPuiseux)
    (x : Fin (2 * C.ambient) → RealPuiseux) :
    x ∈ openComplexPuiseuxMilnorFiber C r ↔
      (∀ j : Fin C.equations, evalComplexPoly (C.F j) ((vfTupleEquiv C.ambient).symm x) = 0) ∧
      sqNorm x < r ^ 2 ∧
      evalComplexPoly C.f ((vfTupleEquiv C.ambient).symm x) = complexPuiseuxUniformizer := by
  have heq_iff (u v : ComplexPuiseux) :
      u = v ↔
        complexPuiseuxRe u = complexPuiseuxRe v ∧ complexPuiseuxIm u = complexPuiseuxIm v := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hre, him⟩
      exact complexPuiseuxEquivPair.injective (Prod.ext hre him)
  simp only [openComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq, heq_iff, complexPuiseuxRe_zero,
    complexPuiseuxIm_zero, complexPuiseuxRe_uniformizer, complexPuiseuxIm_uniformizer,
    complexPuiseuxRe_evalComplexPoly, complexPuiseuxIm_evalComplexPoly, evalRealPoly_eq_eval_map]

theorem mem_boundaryComplexPuiseuxMilnorFiber_iff (C : ComplexGermChart) (r : RealPuiseux)
    (x : Fin (2 * C.ambient) → RealPuiseux) :
    x ∈ boundaryComplexPuiseuxMilnorFiber C r ↔
      (∀ j : Fin C.equations, evalComplexPoly (C.F j) ((vfTupleEquiv C.ambient).symm x) = 0) ∧
      sqNorm x = r ^ 2 ∧
      evalComplexPoly C.f ((vfTupleEquiv C.ambient).symm x) = complexPuiseuxUniformizer := by
  have heq_iff (u v : ComplexPuiseux) :
      u = v ↔
        complexPuiseuxRe u = complexPuiseuxRe v ∧ complexPuiseuxIm u = complexPuiseuxIm v := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hre, him⟩
      exact complexPuiseuxEquivPair.injective (Prod.ext hre him)
  simp only [boundaryComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq, heq_iff, complexPuiseuxRe_zero,
    complexPuiseuxIm_zero, complexPuiseuxRe_uniformizer, complexPuiseuxIm_uniformizer,
    complexPuiseuxRe_evalComplexPoly, complexPuiseuxIm_evalComplexPoly, evalRealPoly_eq_eval_map]

theorem boundaryComplexPuiseuxMilnorFiber_eq_sdiff (C : ComplexGermChart) (r : RealPuiseux) :
    boundaryComplexPuiseuxMilnorFiber C r =
      closedComplexPuiseuxMilnorFiber C r \ openComplexPuiseuxMilnorFiber C r := by
  ext x
  simp only [boundaryComplexPuiseuxMilnorFiber, closedComplexPuiseuxMilnorFiber,
    openComplexPuiseuxMilnorFiber, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hF, hsq, hf⟩
    exact ⟨⟨hF, hsq.le, hf⟩, fun ⟨_, hlt, _⟩ => hlt.ne hsq⟩
  · rintro ⟨⟨hF, hle, hf⟩, hnot⟩
    refine ⟨hF, le_antisymm hle ?_, hf⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hnot ⟨hF, hlt, hf⟩

theorem openComplexPuiseuxMilnorFiber_disjoint_boundary (C : ComplexGermChart) (r : RealPuiseux) :
    Disjoint (openComplexPuiseuxMilnorFiber C r) (boundaryComplexPuiseuxMilnorFiber C r) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hlt, _⟩ ⟨_, heq, _⟩
  exact hlt.ne heq

theorem openComplexPuiseuxMilnorFiber_union_boundary (C : ComplexGermChart) (r : RealPuiseux) :
    openComplexPuiseuxMilnorFiber C r ∪ boundaryComplexPuiseuxMilnorFiber C r =
      closedComplexPuiseuxMilnorFiber C r := by
  ext x
  simp only [Set.mem_union, openComplexPuiseuxMilnorFiber, boundaryComplexPuiseuxMilnorFiber,
    closedComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hF, hlt, hf⟩ | ⟨hF, heq, hf⟩)
    · exact ⟨hF, hlt.le, hf⟩
    · exact ⟨hF, heq.le, hf⟩
  · rintro ⟨hF, hle, hf⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hF, hlt, hf⟩
    · exact Or.inr ⟨hF, heq, hf⟩

theorem isSemialgebraic_closedComplexPuiseuxMilnorFiber (C : ComplexGermChart) (r : RealPuiseux) :
    Semialgebraic.IsSemialgebraic (closedComplexPuiseuxMilnorFiber C r) := by
  refine ⟨.and ((ComplexMilnor.chartEquationsFormula C).baseChange RealPuiseux)
      (.and (.neg (.pos (sqNormPoly (2 * C.ambient) RealPuiseux - MvPolynomial.C (r ^ 2))))
        (.and (.zero (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f) -
            MvPolynomial.C puiseuxUniformizer))
          (.zero (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f))))), ?_⟩
  ext x
  simp only [closedComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, eval_sqNormPoly,
    MvPolynomial.eval_C, sub_pos, not_lt, sub_eq_zero]

theorem isSemialgebraic_openComplexPuiseuxMilnorFiber (C : ComplexGermChart) (r : RealPuiseux) :
    Semialgebraic.IsSemialgebraic (openComplexPuiseuxMilnorFiber C r) := by
  refine ⟨.and ((ComplexMilnor.chartEquationsFormula C).baseChange RealPuiseux)
      (.and (.pos (MvPolynomial.C (r ^ 2) - sqNormPoly (2 * C.ambient) RealPuiseux))
        (.and (.zero (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f) -
            MvPolynomial.C puiseuxUniformizer))
          (.zero (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f))))), ?_⟩
  ext x
  simp only [openComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, eval_sqNormPoly,
    MvPolynomial.eval_C, sub_pos, sub_eq_zero]

theorem isSemialgebraic_boundaryComplexPuiseuxMilnorFiber (C : ComplexGermChart)
    (r : RealPuiseux) :
    Semialgebraic.IsSemialgebraic (boundaryComplexPuiseuxMilnorFiber C r) := by
  refine ⟨.and ((ComplexMilnor.chartEquationsFormula C).baseChange RealPuiseux)
      (.and (.zero (sqNormPoly (2 * C.ambient) RealPuiseux - MvPolynomial.C (r ^ 2)))
        (.and (.zero (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f) -
            MvPolynomial.C puiseuxUniformizer))
          (.zero (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f))))), ?_⟩
  ext x
  simp only [boundaryComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, eval_sqNormPoly,
    MvPolynomial.eval_C, sub_eq_zero]

/-- The class `[𝓕̄_r] ∈ KDef RealPuiseux` of the closed Puiseux complex Milnor fibre. -/
def closedComplexPuiseuxMilnorFiberClass (C : ComplexGermChart) (r : RealPuiseux) :
    KDef RealPuiseux :=
  KDef.clsSet (closedComplexPuiseuxMilnorFiber C r)
    (isSemialgebraic_closedComplexPuiseuxMilnorFiber C r)

/-- The class `[𝓕_r] ∈ KDef RealPuiseux` of the open Puiseux complex Milnor fibre. -/
def openComplexPuiseuxMilnorFiberClass (C : ComplexGermChart) (r : RealPuiseux) :
    KDef RealPuiseux :=
  KDef.clsSet (openComplexPuiseuxMilnorFiber C r)
    (isSemialgebraic_openComplexPuiseuxMilnorFiber C r)

/-- The class `[∂𝓕̄_r] ∈ KDef RealPuiseux` of the boundary of the Puiseux complex Milnor fibre. -/
def boundaryComplexPuiseuxMilnorFiberClass (C : ComplexGermChart) (r : RealPuiseux) :
    KDef RealPuiseux :=
  KDef.clsSet (boundaryComplexPuiseuxMilnorFiber C r)
    (isSemialgebraic_boundaryComplexPuiseuxMilnorFiber C r)

/-- Additivity `[𝓕̄_r] = [𝓕_r] + [∂𝓕̄_r]` in `KDef RealPuiseux`. -/
theorem closedComplexPuiseuxMilnorFiberClass_eq_add (C : ComplexGermChart) (r : RealPuiseux) :
    closedComplexPuiseuxMilnorFiberClass C r =
      openComplexPuiseuxMilnorFiberClass C r + boundaryComplexPuiseuxMilnorFiberClass C r := by
  unfold closedComplexPuiseuxMilnorFiberClass openComplexPuiseuxMilnorFiberClass
    boundaryComplexPuiseuxMilnorFiberClass
  have h1 := KDef.cls_eq_of_domain_eq (isSemialgebraic_closedComplexPuiseuxMilnorFiber C r)
    ((isSemialgebraic_openComplexPuiseuxMilnorFiber C r).union
      (isSemialgebraic_boundaryComplexPuiseuxMilnorFiber C r))
    (openComplexPuiseuxMilnorFiber_union_boundary C r).symm
  exact h1.trans (KDef.cls_disjointUnion (isSemialgebraic_openComplexPuiseuxMilnorFiber C r)
    (isSemialgebraic_boundaryComplexPuiseuxMilnorFiber C r)
    (openComplexPuiseuxMilnorFiber_disjoint_boundary C r))

/-! #### The infinitesimal complex Milnor fibre `𝓕` as a `TVF_*` object -/

/-- The infinitesimal complex Milnor fibre
`𝓕 = {x ∈ X(O(puC)) | x ∈ 𝓜(puC)^N ∧ f(x) = t}` read in `RealPuiseux^{2N}`. -/
def complexInfinitesimalMilnorFiber (C : ComplexGermChart) :
    Set (Fin (2 * C.ambient) → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe (C.F j))) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm (C.F j))) = 0) ∧
    (∀ i : Fin (2 * C.ambient), x i ∈ realPuiseuxValuationRing.nonunits) ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f)) = puiseuxUniformizer ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)) = 0}

theorem mem_complexInfinitesimalMilnorFiber_iff_sqNorm (C : ComplexGermChart)
    (x : Fin (2 * C.ambient) → RealPuiseux) :
    x ∈ complexInfinitesimalMilnorFiber C ↔
      (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe (C.F j))) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm (C.F j))) = 0) ∧
      sqNorm x ∈ realPuiseuxValuationRing.nonunits ∧
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f)) =
        puiseuxUniformizer ∧
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)) = 0 := by
  simp only [complexInfinitesimalMilnorFiber, Set.mem_ofPred_eq, sqNorm_mem_nonunits_iff]

/-- Coordinatewise characterization of `𝓕` in `ComplexPuiseux^N`: `x ∈ 𝓜(puC)^N`, `F(x) = 0`,
and `f(x) = t`. -/
theorem mem_complexInfinitesimalMilnorFiber_iff_complexPuiseux (C : ComplexGermChart)
    (c : Fin C.ambient → ComplexPuiseux) :
    vfTupleEquiv C.ambient c ∈ complexInfinitesimalMilnorFiber C ↔
      (∀ j : Fin C.equations, evalComplexPoly (C.F j) c = 0) ∧
      (∀ i : Fin C.ambient, puiseuxValuation ℂ (c i) < 1) ∧
      evalComplexPoly C.f c = complexPuiseuxUniformizer := by
  have heq_iff (u v : ComplexPuiseux) :
      u = v ↔
        complexPuiseuxRe u = complexPuiseuxRe v ∧ complexPuiseuxIm u = complexPuiseuxIm v := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hre, him⟩
      exact complexPuiseuxEquivPair.injective (Prod.ext hre him)
  have hM : (∀ j : Fin (2 * C.ambient),
        vfTupleEquiv C.ambient c j ∈ realPuiseuxValuationRing.nonunits) ↔
      ∀ i : Fin C.ambient, puiseuxValuation ℂ (c i) < 1 := by
    constructor
    · intro h i
      rw [mem_complexPuiseuxMaximalIdeal_iff_pair]
      exact ⟨by simpa [vfTupleEquiv_re] using h ⟨2 * i.val, by omega⟩,
        by simpa [vfTupleEquiv_im] using h ⟨2 * i.val + 1, by omega⟩⟩
    · intro h j
      have hi := (mem_complexPuiseuxMaximalIdeal_iff_pair (c ⟨j.val / 2, by omega⟩)).mp
        (h ⟨j.val / 2, by omega⟩)
      change (if j.val % 2 = 0 then complexPuiseuxRe (c ⟨j.val / 2, by omega⟩)
        else complexPuiseuxIm (c ⟨j.val / 2, by omega⟩)) ∈ realPuiseuxValuationRing.nonunits
      split_ifs
      · exact hi.1
      · exact hi.2
  have hpoly (g : MvPolynomial (Fin C.ambient) ℂ) :
      complexPuiseuxRe (evalComplexPoly g c) =
        MvPolynomial.eval (vfTupleEquiv C.ambient c)
          (MvPolynomial.map realToRealPuiseux (mvPolyRe g)) ∧
      complexPuiseuxIm (evalComplexPoly g c) =
        MvPolynomial.eval (vfTupleEquiv C.ambient c)
          (MvPolynomial.map realToRealPuiseux (mvPolyIm g)) := by
    have hre := complexPuiseuxRe_evalComplexPoly g (vfTupleEquiv C.ambient c)
    have him := complexPuiseuxIm_evalComplexPoly g (vfTupleEquiv C.ambient c)
    rw [Equiv.symm_apply_apply, evalRealPoly_eq_eval_map] at hre him
    exact ⟨hre, him⟩
  simp only [complexInfinitesimalMilnorFiber, Set.mem_ofPred_eq, hM, heq_iff,
    complexPuiseuxRe_zero, complexPuiseuxIm_zero, complexPuiseuxRe_uniformizer,
    complexPuiseuxIm_uniformizer, (hpoly _).1, (hpoly _).2]

theorem complexInfinitesimalMilnorFiber_subset_open {C : ComplexGermChart} {r : RealPuiseux}
    (hr_pos : 0 < r) (hr_notM : r ∉ realPuiseuxValuationRing.nonunits) :
    complexInfinitesimalMilnorFiber C ⊆ openComplexPuiseuxMilnorFiber C r := by
  rintro x ⟨hF, hxM, hf⟩
  exact ⟨hF, sqNorm_lt_sq_of_mem_nonunits hxM hr_pos hr_notM, hf⟩

theorem complexInfinitesimalMilnorFiber_subset_closed {C : ComplexGermChart} {r : RealPuiseux}
    (hr_pos : 0 < r) (hr_notM : r ∉ realPuiseuxValuationRing.nonunits) :
    complexInfinitesimalMilnorFiber C ⊆ closedComplexPuiseuxMilnorFiber C r := by
  rintro x ⟨hF, hxM, hf⟩
  exact ⟨hF, (sqNorm_lt_sq_of_mem_nonunits hxM hr_pos hr_notM).le, hf⟩

/-- The infinitesimal complex Milnor fibre `𝓕` is definable in `realPuiseuxTCVFStructure` over
`realPuiseuxOrdFullBase`. -/
theorem complexInfinitesimalMilnorFiber_definable (C : ComplexGermChart) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C)) := by
  let S_alg : Set (Fin (2 * C.ambient) → RealPuiseux) :=
    {x | (∀ j : Fin C.equations,
          MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe (C.F j))) = 0 ∧
          MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm (C.F j))) = 0) ∧
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f)) = puiseuxUniformizer ∧
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)) = 0}
  have hS_alg : Semialgebraic.IsSemialgebraic S_alg := by
    refine ⟨.and ((ComplexMilnor.chartEquationsFormula C).baseChange RealPuiseux)
        (.and (.zero (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f) -
            MvPolynomial.C puiseuxUniformizer))
          (.zero (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)))), ?_⟩
    ext x
    simp only [S_alg, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
      ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.eval_C,
      sub_eq_zero]
  have hcoord (i : Fin (2 * C.ambient)) :
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
            (MixedVariables (2 * C.ambient) (Fin 0)) |
          a .vf i ∈ realPuiseuxValuationRing.nonunits} := by
    let relabel : ∀ s, MixedVariables 1 (Fin 0) s → MixedVariables (2 * C.ambient) (Fin 0) s
      | .vf => fun _ => i
      | .rv => Fin.elim0
    exact TConvexIntegral.unaryVF_maximalIdeal_definable.pullback_relabel relabel
  have hEq : semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C) =
      semialgebraicVFCarrier S_alg ∩
        ⋂ i : Fin (2 * C.ambient),
          {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
              (MixedVariables (2 * C.ambient) (Fin 0)) |
            a .vf i ∈ realPuiseuxValuationRing.nonunits} := by
    ext a
    simp only [semialgebraicVFCarrier, complexInfinitesimalMilnorFiber, S_alg, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hF, hM, hfRe, hfIm⟩ => ⟨⟨hF, hfRe, hfIm⟩, hM⟩,
      fun ⟨⟨hF, hfRe, hfIm⟩, hM⟩ => ⟨hF, hM, hfRe, hfIm⟩⟩
  rw [hEq]
  exact (semialgebraicVFCarrier_definable hS_alg).inter (SortedDefinableOver.iInter hcoord)

/-- The infinitesimal complex Milnor fibre `𝓕` as an object of `TVF_*`. -/
def complexInfinitesimalMilnorFiberVF (C : ComplexGermChart) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  ⟨2 * C.ambient,
    { vfArity := 2 * C.ambient
      rvArity := 0
      carrier := semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C)
      definable := complexInfinitesimalMilnorFiber_definable C
      dimension := ambient_vf_dimension_bound _
      finiteFibers := fun _ => Set.toFinite _ }⟩

/-- The class `[𝓕] ∈ K TVF_*` of the infinitesimal complex Milnor fibre. -/
def complexInfinitesimalMilnorFiberClass (C : ComplexGermChart) : KTVFStar :=
  kTVFClass (complexInfinitesimalMilnorFiberVF C)

/-! ### Part 4: Complex analogues of Lemmas 4.13 and 4.14 -/

/-- Complex analogue of Lemma 4.13: under semialgebraic trivialization, for every complex germ
chart `C` there exists a positive real threshold `s` such that for every positive non-infinitesimal
`r < realToRealPuiseux s` in `RealPuiseux`, in `K TVF_*`:
`[𝓕] = [𝓕̄_r] - [(0, r] \ 𝓜^+] · [∂𝓕̄_r]` and
`[𝓕] = [𝓕_r] - [(0, r) \ 𝓜^+] · [∂𝓕̄_r]`. -/
theorem complex_lemma_4_13 (htriv : SemialgebraicTrivialization) (C : ComplexGermChart) :
    ∃ s : ℝ, 0 < s ∧
      ∀ r : RealPuiseux, 0 < r → r ∉ realPuiseuxValuationRing.nonunits →
        r < realToRealPuiseux s →
        complexInfinitesimalMilnorFiberClass C =
          defTInclusion (closedComplexPuiseuxMilnorFiberClass C r) -
            kTVFClass (IocDiffPosMaximalIdealVF r) *
              defTInclusion (boundaryComplexPuiseuxMilnorFiberClass C r) ∧
        complexInfinitesimalMilnorFiberClass C =
          defTInclusion (openComplexPuiseuxMilnorFiberClass C r) -
            kTVFClass (IooDiffPosMaximalIdealVF r) *
              defTInclusion (boundaryComplexPuiseuxMilnorFiberClass C r) := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  let N := 2 * C.ambient
  let A : Set (Fin (N + 1) → RealPuiseux) :=
    {z | 0 < z 0 ∧ Fin.tail z ∈ boundaryComplexPuiseuxMilnorFiber C (z 0)}
  have hA : Semialgebraic.IsSemialgebraic A := by
    let φF : Semialgebraic.Formula RealPuiseux (N + 1) :=
      Trivialization.preimageFormula Fin.succ
        ((ComplexMilnor.chartEquationsFormula C).baseChange RealPuiseux)
    let φNorm : Semialgebraic.Formula RealPuiseux (N + 1) :=
      .zero (MvPolynomial.rename Fin.succ (sqNormPoly N RealPuiseux) - MvPolynomial.X 0 ^ 2)
    let φfRe : Semialgebraic.Formula RealPuiseux (N + 1) :=
      .zero (MvPolynomial.rename Fin.succ (MvPolynomial.map realToRealPuiseux (mvPolyRe C.f)) -
        MvPolynomial.C puiseuxUniformizer)
    let φfIm : Semialgebraic.Formula RealPuiseux (N + 1) :=
      .zero (MvPolynomial.rename Fin.succ (MvPolynomial.map realToRealPuiseux (mvPolyIm C.f)))
    refine ⟨.and (.pos (MvPolynomial.X 0)) (.and φF (.and φNorm (.and φfRe φfIm))), ?_⟩
    ext z
    simp only [A, boundaryComplexPuiseuxMilnorFiber, Set.mem_ofPred_eq,
      Semialgebraic.Formula.holds, φF, φNorm, φfRe, φfIm, Trivialization.holds_preimageFormula,
      ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.eval_rename,
      eval_sqNormPoly, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    rfl
  obtain ⟨k, p, hp, htriv_p⟩ := htriv.trivialize RealPuiseux A hA
  obtain ⟨i, s, hs_pos, hJ_mem⟩ := exists_unit_openPartitionInterval_realPuiseux p hp
  refine ⟨s, hs_pos, fun r hr_pos hr_notM hr_lt => ?_⟩
  let J : Set RealPuiseux := openPartitionInterval p i
  have hr_J : r ∈ J := hJ_mem r hr_pos hr_notM hr_lt
  obtain ⟨e, hproj⟩ := htriv_p i r hr_J
  have hproj_symm : ∀ w : familyRestrict A J, (e.equiv.symm w).val 0 = w.val 0 := by
    intro w
    have h := hproj (e.equiv.symm w)
    rw [e.equiv.apply_symm_apply] at h
    exact h.symm
  have hfiber_r : familyFiber A r = boundaryComplexPuiseuxMilnorFiber C r := by
    ext x
    simp only [mem_familyFiber, A, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, hr_pos,
      true_and]
  have hIoc_sub_J : IocDiffPosMaximalIdeal r ⊆ J := by
    rintro u ⟨⟨hu0, hule⟩, hunot⟩
    have hunotM : u ∉ realPuiseuxValuationRing.nonunits := fun h => hunot ⟨hu0, h⟩
    exact hJ_mem u hu0 hunotM (hule.trans_lt hr_lt)
  let diffSet : Set (Fin N → RealPuiseux) :=
    closedComplexPuiseuxMilnorFiber C r \ complexInfinitesimalMilnorFiber C
  have hdiff_def : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (semialgebraicVFCarrier diffSet) := by
    have hEq : semialgebraicVFCarrier diffSet =
        semialgebraicVFCarrier (closedComplexPuiseuxMilnorFiber C r) ∩
          (semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C))ᶜ := rfl
    rw [hEq]
    exact (semialgebraicVFCarrier_definable
      (isSemialgebraic_closedComplexPuiseuxMilnorFiber C r)).inter
      (complexInfinitesimalMilnorFiber_definable C).compl
  let diffObj : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
    ⟨N,
      { vfArity := N
        rvArity := 0
        carrier := semialgebraicVFCarrier diffSet
        definable := hdiff_def
        dimension := ambient_vf_dimension_bound _
        finiteFibers := fun _ => Set.toFinite _ }⟩
  let closedObj : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
    semialgebraicVFObject ⟨N, closedComplexPuiseuxMilnorFiber C r,
      isSemialgebraic_closedComplexPuiseuxMilnorFiber C r⟩
  let bdyObj : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
    semialgebraicVFObject ⟨N, boundaryComplexPuiseuxMilnorFiber C r,
      isSemialgebraic_boundaryComplexPuiseuxMilnorFiber C r⟩
  have hcut : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase closedObj =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (complexInfinitesimalMilnorFiberVF C) +
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase diffObj := by
    have hdisj : Disjoint (semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C))
        (semialgebraicVFCarrier diffSet) := by
      rw [Set.disjoint_left]
      rintro a ha ⟨_, hna⟩
      exact hna ha
    have hcov : semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C) ∪
        semialgebraicVFCarrier diffSet =
        semialgebraicVFCarrier (closedComplexPuiseuxMilnorFiber C r) := by
      ext a
      change a .vf ∈ complexInfinitesimalMilnorFiber C ∪ diffSet ↔
        a .vf ∈ closedComplexPuiseuxMilnorFiber C r
      rw [Set.union_sdiff_cancel (complexInfinitesimalMilnorFiber_subset_closed hr_pos hr_notM)]
    exact field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (VFRelation.cut closedObj (complexInfinitesimalMilnorFiberVF C) diffObj
        (semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C))
        (semialgebraicVFCarrier diffSet)
        (complexInfinitesimalMilnorFiber_definable C) hdiff_def hdisj hcov
        (MixedDefinablyEquivalent.refl (complexInfinitesimalMilnorFiber_definable C))
        (MixedDefinablyEquivalent.refl hdiff_def))
  have hposSqrt : ∀ x : Fin N → RealPuiseux, x ∈ diffSet →
      ∃! u : RealPuiseux, 0 < u ∧ u ^ 2 = sqNorm x := by
    intro x ⟨hx_closed, hx_notF⟩
    have hsq_notM : sqNorm x ∉ realPuiseuxValuationRing.nonunits := fun hM =>
      hx_notF ((mem_complexInfinitesimalMilnorFiber_iff_sqNorm C x).mpr
        ⟨hx_closed.1, hM, hx_closed.2.2⟩)
    have hsq_ne : sqNorm x ≠ 0 := by
      intro h0
      apply hsq_notM
      rw [h0, ValuationSubring.mem_nonunits_iff, map_zero]
      exact zero_lt_one
    have hsq_pos : 0 < sqNorm x := lt_of_le_of_ne (sqNorm_nonneg x) hsq_ne.symm
    obtain ⟨v, hv⟩ := realPuiseux_isSquare_of_pos hsq_pos
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hv; exact hsq_ne hv
    refine ⟨|v|, ⟨abs_pos.mpr hv_ne, by rw [sq_abs, sq, ← hv]⟩,
      fun u ⟨hu_pos, hu_sq⟩ => ?_⟩
    have h1 : u ^ 2 = |v| ^ 2 := by rw [hu_sq, sq_abs, sq, ← hv]
    have h2 : (u - |v|) * (u + |v|) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · linarith [abs_pos.mpr hv_ne]
  have hsq_le_sq : ∀ {u : RealPuiseux}, 0 < u → u ≤ r → u ^ 2 ≤ r ^ 2 := fun hu0 hle => by
    rw [sq, sq]
    exact mul_le_mul hle hle hu0.le hr_pos.le
  have hle_of_sq : ∀ {u : RealPuiseux}, u ^ 2 ≤ r ^ 2 → u ≤ r := fun {u} hsq => by
    by_contra hgt
    rw [not_le] at hgt
    have hlt : r ^ 2 < u ^ 2 := by
      rw [sq, sq]
      exact mul_lt_mul'' hgt hgt hr_pos.le hr_pos.le
    exact not_le_of_gt hlt hsq
  have hmemA : ∀ (u : RealPuiseux) (x : Fin N → RealPuiseux), 0 < u →
      x ∈ boundaryComplexPuiseuxMilnorFiber C u → Fin.cons u x ∈ A := by
    intro u x hu hx
    simp only [A, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons]
    exact ⟨hu, hx⟩
  have hprod_equiv :
      MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (mixedProduct (TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r))
          (semialgebraicVFCarrier (boundaryComplexPuiseuxMilnorFiber C r)))
        (semialgebraicVFCarrier diffSet) := by
    let Dom := mixedProduct (TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r))
      (semialgebraicVFCarrier (boundaryComplexPuiseuxMilnorFiber C r))
    let Cod := semialgebraicVFCarrier diffSet
    let eqv : Dom ≃ Cod :=
      { toFun := fun a =>
          let u : RealPuiseux := a.val .vf (.inl 0)
          let y : Fin N → RealPuiseux := fun j => a.val .vf (.inr j)
          have hu_mem : u ∈ IocDiffPosMaximalIdeal r := a.property.1
          have hy_mem : y ∈ familyFiber A r := hfiber_r.symm ▸ a.property.2
          have hz_mem : Fin.cons u y ∈ familyProd J (familyFiber A r) :=
            (cons_mem_familyProd J (familyFiber A r) u y).mpr ⟨hIoc_sub_J hu_mem, hy_mem⟩
          let w := e.equiv ⟨Fin.cons u y, hz_mem⟩
          have hw0 : w.val 0 = u := by simpa using hproj ⟨Fin.cons u y, hz_mem⟩
          have hw_bdy : Fin.tail w.val ∈ boundaryComplexPuiseuxMilnorFiber C u := by
            have h := w.property.1.2
            rwa [hw0] at h
          ⟨fun s => match s with | .vf => Fin.tail w.val | .rv => Fin.elim0,
            by
              refine ⟨⟨hw_bdy.1, ?_, hw_bdy.2.2⟩, ?_⟩
              · rw [hw_bdy.2.1]
                exact hsq_le_sq hu_mem.1.1 hu_mem.1.2
              · intro hF
                have hsqM : sqNorm (Fin.tail w.val) ∈ realPuiseuxValuationRing.nonunits :=
                  ((mem_complexInfinitesimalMilnorFiber_iff_sqNorm C _).mp hF).2.1
                rw [hw_bdy.2.1, mem_nonunits_sq_iff] at hsqM
                exact hu_mem.2 ⟨hu_mem.1.1, hsqM⟩⟩
        invFun := fun b =>
          let x : Fin N → RealPuiseux := b.val .vf
          let hu_ex := hposSqrt x b.property
          let u : RealPuiseux := hu_ex.choose
          have hu_pos : 0 < u := hu_ex.choose_spec.1.1
          have hu_sq : u ^ 2 = sqNorm x := hu_ex.choose_spec.1.2
          have hu_le : u ≤ r := hle_of_sq (hu_sq.trans_le b.property.1.2.1)
          have hu_notM : u ∉ realPuiseuxValuationRing.nonunits := fun hM =>
            b.property.2 ((mem_complexInfinitesimalMilnorFiber_iff_sqNorm C x).mpr
              ⟨b.property.1.1, hu_sq ▸ (mem_nonunits_sq_iff u).mpr hM, b.property.1.2.2⟩)
          have hu_mem : u ∈ IocDiffPosMaximalIdeal r :=
            ⟨⟨hu_pos, hu_le⟩, fun h => hu_notM h.2⟩
          have hw_mem : Fin.cons u x ∈ familyRestrict A J :=
            (cons_mem_familyRestrict A J u x).mpr
              ⟨hmemA u x hu_pos ⟨b.property.1.1, hu_sq.symm, b.property.1.2.2⟩,
                hIoc_sub_J hu_mem⟩
          let z := e.equiv.symm ⟨Fin.cons u x, hw_mem⟩
          ⟨fun s => match s with
            | .vf => Sum.elim (fun _ => u) (Fin.tail z.val)
            | .rv => fun i => by cases i with | inl j => exact j.elim0 | inr j => exact j.elim0,
           ⟨hu_mem, by
              show Fin.tail z.val ∈ boundaryComplexPuiseuxMilnorFiber C r
              rw [← hfiber_r]
              exact z.property.2⟩⟩
        left_inv := fun a => by
          apply Subtype.ext
          funext s i
          cases s with
          | rv => cases i with | inl j => exact j.elim0 | inr j => exact j.elim0
          | vf =>
            let u : RealPuiseux := a.val .vf (.inl 0)
            let y : Fin N → RealPuiseux := fun j => a.val .vf (.inr j)
            have hu_pos : 0 < u := a.property.1.1.1
            have hu_le : u ≤ r := a.property.1.1.2
            have hz_mem : Fin.cons u y ∈ familyProd J (familyFiber A r) :=
              (cons_mem_familyProd J (familyFiber A r) u y).mpr
                ⟨hIoc_sub_J a.property.1, hfiber_r.symm ▸ a.property.2⟩
            let w := e.equiv ⟨Fin.cons u y, hz_mem⟩
            have hw0 : w.val 0 = u := by simpa using hproj ⟨Fin.cons u y, hz_mem⟩
            have hw_bdy : Fin.tail w.val ∈ boundaryComplexPuiseuxMilnorFiber C u := by
              have h := w.property.1.2; rwa [hw0] at h
            have hdiff_w : Fin.tail w.val ∈ diffSet := by
              refine ⟨⟨hw_bdy.1, ?_, hw_bdy.2.2⟩, ?_⟩
              · rw [hw_bdy.2.1]; exact hsq_le_sq hu_pos hu_le
              · intro hF
                have hM := ((mem_complexInfinitesimalMilnorFiber_iff_sqNorm C _).mp hF).2.1
                rw [hw_bdy.2.1, mem_nonunits_sq_iff] at hM
                exact a.property.1.2 ⟨hu_pos, hM⟩
            have hu_uniq : (hposSqrt (Fin.tail w.val) hdiff_w).choose = u :=
              ((hposSqrt (Fin.tail w.val) hdiff_w).choose_spec.2 u
                ⟨hu_pos, hw_bdy.2.1.symm⟩).symm
            have hcons_w : Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose (Fin.tail w.val) =
                w.val := by
              rw [hu_uniq, ← hw0]
              exact Fin.cons_self_tail w.val
            cases i with
            | inl j =>
              rw [Fin.fin_one_eq_zero j]
              exact hu_uniq
            | inr j =>
              have hw_mem' :
                  Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose (Fin.tail w.val) ∈
                    familyRestrict A J := hcons_w.symm ▸ w.property
              have hsub : (⟨Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose (Fin.tail w.val),
                  hw_mem'⟩ : familyRestrict A J) = w := Subtype.ext hcons_w
              change Fin.tail (e.equiv.symm ⟨Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose
                (Fin.tail w.val), hw_mem'⟩).val j = y j
              rw [hsub, e.equiv.symm_apply_apply]
              simp [y]
        right_inv := fun b => by
          apply Subtype.ext
          funext s i
          cases s with
          | rv => exact i.elim0
          | vf =>
            let x : Fin N → RealPuiseux := b.val .vf
            let hu_ex := hposSqrt x b.property
            let u : RealPuiseux := hu_ex.choose
            have hu_pos : 0 < u := hu_ex.choose_spec.1.1
            have hu_sq : u ^ 2 = sqNorm x := hu_ex.choose_spec.1.2
            have hu_le : u ≤ r := hle_of_sq (hu_sq.trans_le b.property.1.2.1)
            have hu_notM : u ∉ realPuiseuxValuationRing.nonunits := fun hM =>
              b.property.2 ((mem_complexInfinitesimalMilnorFiber_iff_sqNorm C x).mpr
                ⟨b.property.1.1, hu_sq ▸ (mem_nonunits_sq_iff u).mpr hM, b.property.1.2.2⟩)
            have hw_mem : Fin.cons u x ∈ familyRestrict A J :=
              (cons_mem_familyRestrict A J u x).mpr
                ⟨hmemA u x hu_pos ⟨b.property.1.1, hu_sq.symm, b.property.1.2.2⟩,
                  hIoc_sub_J ⟨⟨hu_pos, hu_le⟩, fun h => hu_notM h.2⟩⟩
            let z := e.equiv.symm ⟨Fin.cons u x, hw_mem⟩
            have hz0 : z.val 0 = u := by simpa using hproj_symm ⟨Fin.cons u x, hw_mem⟩
            have hcons_z : Fin.cons u (Fin.tail z.val) = z.val := by
              rw [← hz0]
              exact Fin.cons_self_tail z.val
            have hz_mem' : Fin.cons u (Fin.tail z.val) ∈ familyProd J (familyFiber A r) :=
              hcons_z.symm ▸ z.property
            have hsub : (⟨Fin.cons u (Fin.tail z.val), hz_mem'⟩ :
                familyProd J (familyFiber A r)) = z := Subtype.ext hcons_z
            change Fin.tail (e.equiv ⟨Fin.cons u (Fin.tail z.val), hz_mem'⟩).val i = x i
            rw [hsub, e.equiv.apply_symm_apply]
            simp [x] }
    refine ⟨eqv, ?_⟩
    let W := SumVariables (SumVariables (MixedVariables 1 (Fin 0)) (MixedVariables N (Fin 0)))
      (MixedVariables N (Fin 0))
    let relIoc : ∀ s, MixedVariables 1 (Fin 0) s → W s
      | .vf => fun _ => .inl (.inl 0)
      | .rv => Fin.elim0
    let relGraph : ∀ s, MixedVariables ((N + 1) + (N + 1)) (Fin 0) s → W s
      | .vf => Fin.addCases
          (Fin.cons (.inl (.inl 0)) (fun j => .inl (.inr j)))
          (Fin.cons (.inl (.inl 0)) (fun j => .inr j))
      | .rv => Fin.elim0
    have hrel_vf (w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W) :
        w .vf ∘ relGraph .vf =
          Fin.append (Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))))
            (Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inr j))) := by
      funext k
      refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · dsimp only [Function.comp_apply, relGraph]
        rw [Fin.addCases_left, Fin.append_left]
        refine Fin.cases ?_ (fun j => ?_) a <;> simp
      · dsimp only [Function.comp_apply, relGraph]
        rw [Fin.addCases_right, Fin.append_right]
        refine Fin.cases ?_ (fun j => ?_) b <;> simp
    have hGraphEq :
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          ∃ ha : (fun s => w s ∘ Sum.inl) ∈ Dom,
            (eqv ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} =
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          (fun s => w s ∘ relIoc s) ∈
            TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r)} ∩
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          (fun s => w s ∘ relGraph s) ∈
            semialgebraicVFCarrier (semialgebraicGraph e.equiv)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, semialgebraicVFCarrier, hrel_vf,
        append_mem_semialgebraicGraph, TConvexIntegral.unaryVFCarrier]
      change (∃ ha : (fun s => w s ∘ Sum.inl) ∈ Dom,
          (eqv ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr) ↔
        w .vf (.inl (.inl 0)) ∈ IocDiffPosMaximalIdeal r ∧
          ∃ hz : Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))) ∈
              familyProd J (familyFiber A r),
            (e.equiv ⟨_, hz⟩).val =
              Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inr j))
      constructor
      · rintro ⟨ha, heq⟩
        have hu_mem : w .vf (.inl (.inl 0)) ∈ IocDiffPosMaximalIdeal r := ha.1
        have hz_mem : Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))) ∈
            familyProd J (familyFiber A r) :=
          (cons_mem_familyProd J (familyFiber A r) _ _).mpr
            ⟨hIoc_sub_J hu_mem, hfiber_r.symm ▸ ha.2⟩
        refine ⟨hu_mem, hz_mem, ?_⟩
        let v := (e.equiv ⟨Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))),
          hz_mem⟩).val
        have htail : Fin.tail v = fun j => w .vf (.inr j) := by
          funext j
          exact congrFun (congrFun heq .vf) j
        have h0 : v 0 = w .vf (.inl (.inl 0)) := by
          simpa using hproj ⟨_, hz_mem⟩
        have hcons : Fin.cons (w .vf (.inl (.inl 0))) (Fin.tail v) = v := by
          rw [← h0]
          exact Fin.cons_self_tail v
        change v = Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inr j))
        rw [← htail, hcons]
      · rintro ⟨hu_mem, hz_mem, heval⟩
        have hy_mem : (fun j => w .vf (.inl (.inr j))) ∈ boundaryComplexPuiseuxMilnorFiber C r := by
          rw [← hfiber_r]
          exact ((cons_mem_familyProd J (familyFiber A r) _ _).mp hz_mem).2
        have ha : (fun s => w s ∘ Sum.inl) ∈ Dom := ⟨hu_mem, hy_mem⟩
        refine ⟨ha, ?_⟩
        funext s j
        cases s with
        | rv => exact j.elim0
        | vf =>
          change Fin.tail (e.equiv ⟨_, hz_mem⟩).val j = w .vf (.inr j)
          rw [heval]
          simp
    unfold DefinableRelation
    rw [hGraphEq]
    exact ((unaryVF_IocDiffPosMaximalIdeal_definable r).pullback_relabel relIoc).inter
      ((semialgebraicVFCarrier_definable e.semialgebraic_graph).pullback_relabel relGraph)
  have hprod : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase diffObj =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (IocDiffPosMaximalIdealVF r) *
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase bdyObj :=
    field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (VFRelation.product (IocDiffPosMaximalIdealVF r) bdyObj diffObj hprod_equiv)
  have hfirst : complexInfinitesimalMilnorFiberClass C =
      defTInclusion (closedComplexPuiseuxMilnorFiberClass C r) -
        kTVFClass (IocDiffPosMaximalIdealVF r) *
          defTInclusion (boundaryComplexPuiseuxMilnorFiberClass C r) := by
    have hcls : kTVFClass closedObj =
        complexInfinitesimalMilnorFiberClass C +
          kTVFClass (IocDiffPosMaximalIdealVF r) * kTVFClass bdyObj := by
      unfold complexInfinitesimalMilnorFiberClass kTVFClass
      rw [hcut, hprod, (SemiringGroupification.of KPlusTVFStar).map_add,
        (SemiringGroupification.of KPlusTVFStar).map_mul]
    have hclosed_eq :
        defTInclusion (closedComplexPuiseuxMilnorFiberClass C r) = kTVFClass closedObj :=
      defTInclusion_clsSet _ _
    have hbdy_eq :
        defTInclusion (boundaryComplexPuiseuxMilnorFiberClass C r) = kTVFClass bdyObj :=
      defTInclusion_clsSet _ _
    rw [hclosed_eq, hbdy_eq, hcls, add_sub_cancel_right]
  refine ⟨hfirst, ?_⟩
  have hadd : defTInclusion (closedComplexPuiseuxMilnorFiberClass C r) =
      defTInclusion (openComplexPuiseuxMilnorFiberClass C r) +
        defTInclusion (boundaryComplexPuiseuxMilnorFiberClass C r) := by
    rw [closedComplexPuiseuxMilnorFiberClass_eq_add, map_add]
  rw [hfirst, hadd, kTVFClass_IocDiff_eq_IooDiff_add_one hr_pos hr_notM]
  ring

/-- Complex analogue of Lemma 4.14: for every complex germ chart `C` and real `r > 0`, there is
`a₀ > 0` such that for every real `a ∈ (0, a₀)`, the o-minimal Euler characteristics of `F̄_{a,r}`,
`F_{a,r}`, and `∂F̄_{a,r}` over `ℝ` agree with those of `𝓕̄_r`, `𝓕_r`, and `∂𝓕̄_r` over
`RealPuiseux`. -/
theorem complex_lemma_4_14
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (C : ComplexGermChart) (r : ℝ) (_hr : 0 < r) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ominimalEuler hcell heuler ℝ (closedComplexRealMilnorFiberClass C a r) =
        ominimalEuler hcell heuler RealPuiseux
          (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) ∧
      ominimalEuler hcell heuler ℝ (openComplexRealMilnorFiberClass C a r) =
        ominimalEuler hcell heuler RealPuiseux
          (openComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) ∧
      ominimalEuler hcell heuler ℝ (boundaryComplexRealMilnorFiberClass C a r) =
        ominimalEuler hcell heuler RealPuiseux
          (boundaryComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
  let N := 2 * C.ambient
  let φF : Semialgebraic.Formula ℝ (N + 1) :=
    Trivialization.preimageFormula Fin.succ (ComplexMilnor.chartEquationsFormula C)
  let φf : Semialgebraic.Formula ℝ (N + 1) :=
    .and (.zero (MvPolynomial.rename Fin.succ (mvPolyRe C.f) - MvPolynomial.X 0))
      (.zero (MvPolynomial.rename Fin.succ (mvPolyIm C.f)))
  let φClosed : Semialgebraic.Formula ℝ (N + 1) :=
    .and φF (.and (.neg (.pos (MvPolynomial.rename Fin.succ (sqNormPoly N ℝ) -
      MvPolynomial.C (r ^ 2)))) φf)
  let φOpen : Semialgebraic.Formula ℝ (N + 1) :=
    .and φF (.and (.pos (MvPolynomial.C (r ^ 2) -
      MvPolynomial.rename Fin.succ (sqNormPoly N ℝ))) φf)
  let φBdy : Semialgebraic.Formula ℝ (N + 1) :=
    .and φF (.and (.zero (MvPolynomial.rename Fin.succ (sqNormPoly N ℝ) -
      MvPolynomial.C (r ^ 2))) φf)
  have hClosedR (a : ℝ) :
      familyFiber {z : Fin (N + 1) → ℝ | φClosed.holds z} a =
        closedComplexRealMilnorFiber C a r := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φClosed, φF, φf, Semialgebraic.Formula.holds,
      Trivialization.holds_preimageFormula, ComplexMilnor.holds_chartEquationsFormula, map_sub,
      MvPolynomial.eval_rename, eval_sqNormPoly, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_pos, not_lt, sub_eq_zero, closedComplexRealMilnorFiber]
    rfl
  have hOpenR (a : ℝ) :
      familyFiber {z : Fin (N + 1) → ℝ | φOpen.holds z} a =
        openComplexRealMilnorFiber C a r := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φOpen, φF, φf, Semialgebraic.Formula.holds,
      Trivialization.holds_preimageFormula, ComplexMilnor.holds_chartEquationsFormula, map_sub,
      MvPolynomial.eval_rename, eval_sqNormPoly, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_pos, sub_eq_zero, openComplexRealMilnorFiber]
    rfl
  have hBdyR (a : ℝ) :
      familyFiber {z : Fin (N + 1) → ℝ | φBdy.holds z} a =
        boundaryComplexRealMilnorFiber C a r := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φBdy, φF, φf, Semialgebraic.Formula.holds,
      Trivialization.holds_preimageFormula, ComplexMilnor.holds_chartEquationsFormula, map_sub,
      MvPolynomial.eval_rename, eval_sqNormPoly, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_eq_zero, boundaryComplexRealMilnorFiber]
    rfl
  have hClosedPuR :
      familyFiber {z : Fin (N + 1) → RealPuiseux | (φClosed.baseChange RealPuiseux).holds z}
        puiseuxUniformizer = closedComplexPuiseuxMilnorFiber C (realToRealPuiseux r) := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φClosed, φF, φf,
      Semialgebraic.Formula.baseChange, Trivialization.baseChange_preimageFormula,
      Semialgebraic.Formula.holds, Trivialization.holds_preimageFormula,
      ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.map_rename,
      MvPolynomial.eval_rename, map_sqNormPoly, eval_sqNormPoly, MvPolynomial.map_C,
      MvPolynomial.eval_C, MvPolynomial.map_X, MvPolynomial.eval_X, algebraMap_real_realPuiseux_eq,
      map_pow, sub_pos, not_lt, sub_eq_zero, closedComplexPuiseuxMilnorFiber]
    rfl
  have hOpenPuR :
      familyFiber {z : Fin (N + 1) → RealPuiseux | (φOpen.baseChange RealPuiseux).holds z}
        puiseuxUniformizer = openComplexPuiseuxMilnorFiber C (realToRealPuiseux r) := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φOpen, φF, φf,
      Semialgebraic.Formula.baseChange, Trivialization.baseChange_preimageFormula,
      Semialgebraic.Formula.holds, Trivialization.holds_preimageFormula,
      ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.map_rename,
      MvPolynomial.eval_rename, map_sqNormPoly, eval_sqNormPoly, MvPolynomial.map_C,
      MvPolynomial.eval_C, MvPolynomial.map_X, MvPolynomial.eval_X, algebraMap_real_realPuiseux_eq,
      map_pow, sub_pos, sub_eq_zero, openComplexPuiseuxMilnorFiber]
    rfl
  have hBdyPuR :
      familyFiber {z : Fin (N + 1) → RealPuiseux | (φBdy.baseChange RealPuiseux).holds z}
        puiseuxUniformizer = boundaryComplexPuiseuxMilnorFiber C (realToRealPuiseux r) := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φBdy, φF, φf,
      Semialgebraic.Formula.baseChange, Trivialization.baseChange_preimageFormula,
      Semialgebraic.Formula.holds, Trivialization.holds_preimageFormula,
      ComplexMilnor.holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.map_rename,
      MvPolynomial.eval_rename, map_sqNormPoly, eval_sqNormPoly, MvPolynomial.map_C,
      MvPolynomial.eval_C, MvPolynomial.map_X, MvPolynomial.eval_X, algebraMap_real_realPuiseux_eq,
      map_pow, sub_eq_zero, boundaryComplexPuiseuxMilnorFiber]
    rfl
  obtain ⟨a₁, ha₁_pos, hEqClosed⟩ :=
    ominimalEuler_family_real_eq_realPuiseux hQE hcell heuler htriv φClosed
  obtain ⟨a₂, ha₂_pos, hEqOpen⟩ :=
    ominimalEuler_family_real_eq_realPuiseux hQE hcell heuler htriv φOpen
  obtain ⟨a₃, ha₃_pos, hEqBdy⟩ :=
    ominimalEuler_family_real_eq_realPuiseux hQE hcell heuler htriv φBdy
  refine ⟨min a₁ (min a₂ a₃), lt_min ha₁_pos (lt_min ha₂_pos ha₃_pos),
    fun a ha_pos ha_lt => ⟨?_, ?_, ?_⟩⟩
  · have h := hEqClosed a ha_pos (ha_lt.trans_le (min_le_left _ _))
    have hL : KDef.clsSet (familyFiber {z : Fin (N + 1) → ℝ | φClosed.holds z} a)
          (isSemialgebraic_familyFiber ⟨φClosed, rfl⟩ a) =
        closedComplexRealMilnorFiberClass C a r :=
      KDef.cls_eq_of_domain_eq _ (isSemialgebraic_closedComplexRealMilnorFiber C a r) (hClosedR a)
    have hR : KDef.clsSet
          (familyFiber {z : Fin (N + 1) → RealPuiseux | (φClosed.baseChange RealPuiseux).holds z}
            puiseuxUniformizer)
          (isSemialgebraic_familyFiber
            ⟨φClosed.baseChange RealPuiseux, rfl⟩ puiseuxUniformizer) =
        closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r) :=
      KDef.cls_eq_of_domain_eq _
        (isSemialgebraic_closedComplexPuiseuxMilnorFiber C (realToRealPuiseux r)) hClosedPuR
    rw [← hL, ← hR]
    exact h
  · have h := hEqOpen a ha_pos
      (ha_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hL : KDef.clsSet (familyFiber {z : Fin (N + 1) → ℝ | φOpen.holds z} a)
          (isSemialgebraic_familyFiber ⟨φOpen, rfl⟩ a) =
        openComplexRealMilnorFiberClass C a r :=
      KDef.cls_eq_of_domain_eq _ (isSemialgebraic_openComplexRealMilnorFiber C a r) (hOpenR a)
    have hR : KDef.clsSet
          (familyFiber {z : Fin (N + 1) → RealPuiseux | (φOpen.baseChange RealPuiseux).holds z}
            puiseuxUniformizer)
          (isSemialgebraic_familyFiber
            ⟨φOpen.baseChange RealPuiseux, rfl⟩ puiseuxUniformizer) =
        openComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r) :=
      KDef.cls_eq_of_domain_eq _
        (isSemialgebraic_openComplexPuiseuxMilnorFiber C (realToRealPuiseux r)) hOpenPuR
    rw [← hL, ← hR]
    exact h
  · have h := hEqBdy a ha_pos
      (ha_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hL : KDef.clsSet (familyFiber {z : Fin (N + 1) → ℝ | φBdy.holds z} a)
          (isSemialgebraic_familyFiber ⟨φBdy, rfl⟩ a) =
        boundaryComplexRealMilnorFiberClass C a r :=
      KDef.cls_eq_of_domain_eq _ (isSemialgebraic_boundaryComplexRealMilnorFiber C a r) (hBdyR a)
    have hR : KDef.clsSet
          (familyFiber {z : Fin (N + 1) → RealPuiseux | (φBdy.baseChange RealPuiseux).holds z}
            puiseuxUniformizer)
          (isSemialgebraic_familyFiber
            ⟨φBdy.baseChange RealPuiseux, rfl⟩ puiseuxUniformizer) =
        boundaryComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r) :=
      KDef.cls_eq_of_domain_eq _
        (isSemialgebraic_boundaryComplexPuiseuxMilnorFiber C (realToRealPuiseux r)) hBdyPuR
    rw [← hL, ← hR]
    exact h

/-! ### Part 5: Complex nonarchimedean Milnor fibre `𝒳`, Lemma 3.27A, and `closedD_VF` -/

namespace ComplexMilnor

private abbrev amb : PuiseuxAmbient := DiamondIntegral.Section8.Closed.ambient
private abbrev P : PaperGround amb.N := closedPuiseuxPaperGround
private abbrev Bℂ : Subfield (VF amb.N) := ambientComplexSubfield amb
private abbrev t₀ : VF amb.N := closedPuiseuxKummerGround.uniformizer.val

private theorem uniformizer_eq_ambientComplexPuiseuxHom :
    t₀ = ambientComplexPuiseuxHom amb complexPuiseuxUniformizer := by
  change ambientComplexLaurentHom amb (HahnSeries.single (1 : ℤ) (1 : ℂ)) =
    ambientComplexPuiseuxHom amb complexPuiseuxUniformizer
  rw [ambientComplexLaurentHom_eq_comp_complexPuiseux, RingHom.comp_apply]
  congr 1

private theorem eval_map_ambientComplexFieldHom {N : ℕ} (p : MvPolynomial (Fin N) ℂ)
    (c : Fin N → ComplexPuiseux) :
    MvPolynomial.eval (ambientComplexPuiseuxHom amb ∘ c)
        (MvPolynomial.map (ambientComplexFieldHom amb.e) p) =
      ambientComplexPuiseuxHom amb (evalComplexPoly p c) := by
  have hhom : ambientComplexFieldHom amb.e =
      (ambientComplexPuiseuxHom amb).comp (puiseuxConstant (k := ℂ)) := rfl
  rw [hhom, evalComplexPoly, ← MvPolynomial.map_map, MvPolynomial.eval_map,
    MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
  rfl

private theorem valuation_lt_one_ambientComplexPuiseuxHom_iff (c : ComplexPuiseux) :
    P.v (ambientComplexPuiseuxHom amb c) < 1 ↔ puiseuxValuation ℂ c < 1 := by
  have h1 : P.v (ambientComplexPuiseuxHom amb c) < 1 ↔
      ¬ VFValued.predV (1 : VF amb.N) (ambientComplexPuiseuxHom amb c) := by
    rw [P.hv 1 (ambientComplexPuiseuxHom amb c), map_one, not_le]
  rw [h1, Values.vf_pred_iff_gamma_le, not_le]
  have hone : (1 : VF amb.N) = ambientComplexPuiseuxHom amb 1 := (map_one _).symm
  conv_lhs => rw [hone]
  rw [← not_le, Examples.Example322Partition.ambientComplexPuiseuxHom_vfValueHom_le_iff amb,
    not_le]
  have hord1 : ((1 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop = 0 := by
    rw [Subfield.coe_one, HahnSeries.orderTop_one]
  rw [hord1]
  rfl

/-! #### Translating complex polynomials to `LRV[[vfFieldNames Bℂ]]`-terms -/

private abbrev lrvConstTerm {α : Type} (c : ℂ) : (LRV[[vfFieldNames Bℂ]]).Term α :=
  Term.func (L := LRV[[vfFieldNames Bℂ]]) (l := 0)
    (Sum.inr (⟨(ambientComplexFieldHom amb.e c).val,
      ⟨ambientComplexFieldHom amb.e c, ⟨c, rfl⟩, rfl⟩⟩ : vfFieldNames Bℂ)) Fin.elim0

private abbrev lrvZeroTerm {α : Type} : (LRV[[vfFieldNames Bℂ]]).Term α :=
  Term.func (L := LRV[[vfFieldNames Bℂ]]) (Sum.inl Fn.vfZero) Fin.elim0

private abbrev lrvOneTerm {α : Type} : (LRV[[vfFieldNames Bℂ]]).Term α :=
  Term.func (L := LRV[[vfFieldNames Bℂ]]) (Sum.inl Fn.vfOne) Fin.elim0

private abbrev lrvAddTerm {α : Type} (u w : (LRV[[vfFieldNames Bℂ]]).Term α) :
    (LRV[[vfFieldNames Bℂ]]).Term α :=
  Term.func (L := LRV[[vfFieldNames Bℂ]]) (Sum.inl Fn.vfAdd) ![u, w]

private abbrev lrvMulTerm {α : Type} (u w : (LRV[[vfFieldNames Bℂ]]).Term α) :
    (LRV[[vfFieldNames Bℂ]]).Term α :=
  Term.func (L := LRV[[vfFieldNames Bℂ]]) (Sum.inl Fn.vfMul) ![u, w]

private def lrvPowTerm {α : Type} (u : (LRV[[vfFieldNames Bℂ]]).Term α) :
    ℕ → (LRV[[vfFieldNames Bℂ]]).Term α
  | 0 => lrvOneTerm
  | k + 1 => lrvMulTerm (lrvPowTerm u k) u

private theorem realize_lrvConstTerm {α : Type} (v : α → amb.N) (c : ℂ) :
    (lrvConstTerm (α := α) c).realize v = (ambientComplexFieldHom amb.e c).val := rfl

private theorem realize_lrvZeroTerm {α : Type} (v : α → amb.N) :
    (lrvZeroTerm (α := α)).realize v = (0 : VF amb.N).val := by
  change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
  congr 1; funext i; exact i.elim0

private theorem realize_lrvOneTerm {α : Type} (v : α → amb.N) :
    (lrvOneTerm (α := α)).realize v = (1 : VF amb.N).val := by
  change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
  congr 1; funext i; exact i.elim0

private theorem realize_lrvAddTerm {α : Type} (v : α → amb.N)
    (u w : (LRV[[vfFieldNames Bℂ]]).Term α) (a b : VF amb.N)
    (hu : u.realize v = a.val) (hw : w.realize v = b.val) :
    (lrvAddTerm u w).realize v = (a + b).val := by
  change Structure.funMap (L := LRV) Fn.vfAdd (fun i => (![u, w] i).realize v) = iVFAdd a.val b.val
  have heq : (fun i : Fin 2 => (![u, w] i).realize v) = ![a.val, b.val] := by
    funext i; fin_cases i
    · exact hu
    · exact hw
  rw [heq]; rfl

private theorem realize_lrvMulTerm {α : Type} (v : α → amb.N)
    (u w : (LRV[[vfFieldNames Bℂ]]).Term α) (a b : VF amb.N)
    (hu : u.realize v = a.val) (hw : w.realize v = b.val) :
    (lrvMulTerm u w).realize v = (a * b).val := by
  change Structure.funMap (L := LRV) Fn.vfMul (fun i => (![u, w] i).realize v) = iVFMul a.val b.val
  have heq : (fun i : Fin 2 => (![u, w] i).realize v) = ![a.val, b.val] := by
    funext i; fin_cases i
    · exact hu
    · exact hw
  rw [heq]; rfl

private theorem realize_lrvPowTerm {α : Type} (v : α → amb.N)
    (u : (LRV[[vfFieldNames Bℂ]]).Term α) (a : VF amb.N)
    (hu : u.realize v = a.val) (k : ℕ) :
    (lrvPowTerm u k).realize v = (a ^ k).val := by
  induction k with
  | zero => exact realize_lrvOneTerm v
  | succ k ih =>
    rw [pow_succ]
    exact realize_lrvMulTerm v (lrvPowTerm u k) u (a ^ k) a ih hu

/-- Translate a complex polynomial `p ∈ ℂ[X_1, ..., X_N]` into an `LRV[[vfFieldNames Bℂ]]`-term
evaluated on `vars : Fin N → Term α`. -/
private def complexPolyLRVTerm {N : ℕ} {α : Type}
    (vars : Fin N → (LRV[[vfFieldNames Bℂ]]).Term α)
    (p : MvPolynomial (Fin N) ℂ) : (LRV[[vfFieldNames Bℂ]]).Term α :=
  p.support.toList.foldr
    (fun d acc =>
      let monTerm : (LRV[[vfFieldNames Bℂ]]).Term α :=
        d.support.toList.foldr
          (fun i mAcc => lrvMulTerm (lrvPowTerm (vars i) (d i)) mAcc)
          lrvOneTerm
      lrvAddTerm (lrvMulTerm (lrvConstTerm (p.coeff d)) monTerm) acc)
    lrvZeroTerm

private theorem realize_complexPolyLRVTerm {N : ℕ} {α : Type} (v : α → amb.N)
    (vars : Fin N → (LRV[[vfFieldNames Bℂ]]).Term α)
    (x : Fin N → VF amb.N) (hvars : ∀ i, (vars i).realize v = (x i).val)
    (p : MvPolynomial (Fin N) ℂ) :
    (complexPolyLRVTerm vars p).realize v =
      (MvPolynomial.eval x (MvPolynomial.map (ambientComplexFieldHom amb.e) p)).val := by
  unfold complexPolyLRVTerm
  have hfold_add : ∀ (l : List (Fin N →₀ ℕ)),
      (l.foldr (fun d acc =>
        lrvAddTerm
          (lrvMulTerm (lrvConstTerm (p.coeff d))
            (d.support.toList.foldr (fun i mAcc => lrvMulTerm (lrvPowTerm (vars i) (d i)) mAcc)
              lrvOneTerm)) acc)
        lrvZeroTerm).realize v =
      ((l.map fun d => ambientComplexFieldHom amb.e (p.coeff d) *
        ∏ i ∈ d.support, x i ^ d i).sum : VF amb.N).val := by
    intro l
    induction l with
    | nil => exact realize_lrvZeroTerm v
    | cons d ds ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hfold_mul : ∀ (s : List (Fin N)),
          (s.foldr (fun i mAcc => lrvMulTerm (lrvPowTerm (vars i) (d i)) mAcc)
            lrvOneTerm).realize v =
          ((s.map fun i => x i ^ d i).prod : VF amb.N).val := by
        intro s
        induction s with
        | nil => exact realize_lrvOneTerm v
        | cons i is ihs =>
          simp only [List.foldr_cons, List.map_cons, List.prod_cons]
          exact realize_lrvMulTerm v _ _ _ _ (realize_lrvPowTerm v _ _ (hvars i) (d i)) ihs
      have hterm : (lrvMulTerm (lrvConstTerm (p.coeff d))
            (d.support.toList.foldr (fun i mAcc => lrvMulTerm (lrvPowTerm (vars i) (d i)) mAcc)
              lrvOneTerm)).realize v =
          (ambientComplexFieldHom amb.e (p.coeff d) * ∏ i ∈ d.support, x i ^ d i).val := by
        refine realize_lrvMulTerm v _ _ _ _ (realize_lrvConstTerm v (p.coeff d)) ?_
        rw [hfold_mul]
        apply congrArg (Subtype.val : VF amb.N → amb.N)
        exact (Multiset.prod_coe (d.support.toList.map fun i => x i ^ d i)).symm.trans
          (by rw [← Multiset.map_coe, Finset.coe_toList]; rfl)
      exact realize_lrvAddTerm v _ _ _ _ hterm ih
  rw [hfold_add]
  apply congrArg (Subtype.val : VF amb.N → amb.N)
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  trans ∑ d ∈ p.support, ambientComplexFieldHom amb.e (p.coeff d) * ∏ i ∈ d.support, x i ^ d i
  · exact (Multiset.sum_coe (p.support.toList.map fun d =>
        ambientComplexFieldHom amb.e (p.coeff d) * ∏ i ∈ d.support, x i ^ d i)).symm.trans
      (by rw [← Multiset.map_coe, Finset.coe_toList]; rfl)
  refine Finset.sum_congr rfl fun d _ => congrArg _ ?_
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    simp [Finsupp.notMem_support_iff.mp hi]

private def conjLRVFormula {α : Type} :
    List ((LRV[[vfFieldNames Bℂ]]).Formula α) → (LRV[[vfFieldNames Bℂ]]).Formula α
  | [] => ⊤
  | φ :: φs => φ ⊓ conjLRVFormula φs

private theorem realize_conjLRVFormula {α : Type} (v : α → amb.N)
    (l : List ((LRV[[vfFieldNames Bℂ]]).Formula α)) :
    (conjLRVFormula l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [conjLRVFormula]
  | cons φ φs ih => simp [conjLRVFormula, ih]

end ComplexMilnor

/-- The tube `Y = {x ∈ X(O) | x ∈ 𝓜^N}` in `VF^N` for a complex germ chart `C`, over the
saturated complex Puiseux ambient `DiamondIntegral.Section8.Closed.ambient`. -/
def complexChartTube (C : ComplexGermChart) :
    Set (Fin C.ambient → VF DiamondIntegral.Section8.Closed.ambient.N) :=
  {x | (∀ i : Fin C.ambient, closedPuiseuxPaperGround.v (x i) < 1) ∧
    ∀ j : Fin C.equations,
      MvPolynomial.eval x
        (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e)
          (C.F j)) = 0}

/-- The restriction of `f` to the tube `Y = complexChartTube C`. -/
def complexChartFun (C : ComplexGermChart) :
    complexChartTube C → VF DiamondIntegral.Section8.Closed.ambient.N :=
  fun x => MvPolynomial.eval x.val
    (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e) C.f)

/-- `Y = complexChartTube C` is definable with parameters from `ℂ` alone (`vfFieldNames Bℂ`). -/
theorem complexChartTube_definableOver (C : ComplexGermChart) :
    VFSetDefinableOver
      (vfFieldNames (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient))
      (complexChartTube C) := by
  let A := vfFieldNames (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient)
  let φMax : (LRV[[A]]).Formula (Fin C.ambient) :=
    ComplexMilnor.conjLRVFormula
      ((List.finRange C.ambient).map fun i =>
        (LRV.lhomWithConstants A).onFormula (FiberDisc.formulaInMaximal (Term.var i)))
  let φEq : (LRV[[A]]).Formula (Fin C.ambient) :=
    ComplexMilnor.conjLRVFormula
      ((List.finRange C.equations).map fun j =>
        (ComplexMilnor.complexPolyLRVTerm (fun i => Term.var i) (C.F j)).equal
          ComplexMilnor.lrvZeroTerm)
  refine ⟨φMax ⊓ φEq, fun x => ?_⟩
  simp only [Formula.realize_inf, φMax, φEq, ComplexMilnor.realize_conjLRVFormula, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    LHom.realize_onFormula, Formula.realize_equal, complexChartTube, Set.mem_ofPred_eq]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i => ?_
    exact (FiberDisc.realize_formulaInMaximal closedPuiseuxPaperGround
      (fun k => (x k).val) (Term.var i) (x i) rfl).symm
  · refine forall_congr' fun j => ?_
    rw [ComplexMilnor.realize_complexPolyLRVTerm _ _ x (fun _ => rfl) (C.F j),
      ComplexMilnor.realize_lrvZeroTerm]
    exact Subtype.ext_iff

/-- The function `f : complexChartTube C → VF` is definable with parameters from `ℂ` alone. -/
theorem complexChartFun_definableOver (C : ComplexGermChart) :
    VFFunDefinableOver
      (vfFieldNames (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient))
      (complexChartFun C) := by
  let A := vfFieldNames (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient)
  let vars : Fin C.ambient → (LRV[[A]]).Term (Fin C.ambient ⊕ Fin 1) :=
    fun i => Term.var (.inl i)
  let φMax : (LRV[[A]]).Formula (Fin C.ambient ⊕ Fin 1) :=
    ComplexMilnor.conjLRVFormula
      ((List.finRange C.ambient).map fun i =>
        (LRV.lhomWithConstants A).onFormula (FiberDisc.formulaInMaximal (Term.var (.inl i))))
  let φEq : (LRV[[A]]).Formula (Fin C.ambient ⊕ Fin 1) :=
    ComplexMilnor.conjLRVFormula
      ((List.finRange C.equations).map fun j =>
        (ComplexMilnor.complexPolyLRVTerm vars (C.F j)).equal ComplexMilnor.lrvZeroTerm)
  let φf : (LRV[[A]]).Formula (Fin C.ambient ⊕ Fin 1) :=
    (ComplexMilnor.complexPolyLRVTerm vars C.f).equal (Term.var (.inr 0))
  refine ⟨(φMax ⊓ φEq) ⊓ φf, fun x y => ?_⟩
  let v : Fin C.ambient ⊕ Fin 1 → DiamondIntegral.Section8.Closed.ambient.N :=
    Sum.elim (fun i => (x i).val) ![y.val]
  have hvars : ∀ i, (vars i).realize v = (x i).val := fun _ => rfl
  simp only [Formula.realize_inf, φMax, φEq, φf, ComplexMilnor.realize_conjLRVFormula,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    LHom.realize_onFormula, Formula.realize_equal]
  have hMax : (∀ i : Fin C.ambient, (FiberDisc.formulaInMaximal (Term.var (.inl i))).Realize v) ↔
      ∀ i : Fin C.ambient, closedPuiseuxPaperGround.v (x i) < 1 :=
    forall_congr' fun i =>
      FiberDisc.realize_formulaInMaximal closedPuiseuxPaperGround v
        (Term.var (.inl i)) (x i) rfl
  have hEq : (∀ j : Fin C.equations,
        (ComplexMilnor.complexPolyLRVTerm vars (C.F j)).realize v =
          (ComplexMilnor.lrvZeroTerm (α := Fin C.ambient ⊕ Fin 1)).realize v) ↔
      ∀ j : Fin C.equations,
        MvPolynomial.eval x
          (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e)
            (C.F j)) = 0 := by
    refine forall_congr' fun j => ?_
    rw [ComplexMilnor.realize_complexPolyLRVTerm v vars x hvars (C.F j),
      ComplexMilnor.realize_lrvZeroTerm]
    exact Subtype.ext_iff.symm
  have hf : (ComplexMilnor.complexPolyLRVTerm vars C.f).realize v =
        (Term.var (L := LRV[[A]]) (.inr (0 : Fin 1))).realize v ↔
      MvPolynomial.eval x
        (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e) C.f) =
        y := by
    rw [ComplexMilnor.realize_complexPolyLRVTerm v vars x hvars C.f]
    exact Subtype.ext_iff.symm
  rw [hMax, hEq, hf]
  change (∃ hx : x ∈ complexChartTube C,
      MvPolynomial.eval x
        (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e) C.f) =
        y) ↔ x ∈ complexChartTube C ∧
      MvPolynomial.eval x
        (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e) C.f) =
        y
  exact exists_prop

/-- The complex nonarchimedean Milnor fibre
`𝒳 = {x ∈ X(O) | x ∈ 𝓜^N ∧ rv(f(x)) = rv(t)}` as an object of `VF_*` over `ℂ((t))`
(`closedPuiseuxPaperGround`). -/
def complexNonarchimedeanMilnorFiberVFObj (C : ComplexGermChart) :
    GammaGroundFiniteVFObject closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ :=
  fiberDiscVFObj closedPuiseuxPaperGround
    (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient)
    (ambientComplexSubfield_le_complexLaurent DiamondIntegral.Section8.Closed.ambient)
    closedPuiseuxKummerGround.uniformizer.val
    closedPuiseuxKummerGround.uniformizer.property
    (complexChartFun C) (complexChartFun_definableOver C)

/-- Membership characterization of the complex nonarchimedean Milnor fibre `𝒳`. -/
theorem mem_complexNonarchimedeanMilnorFiberVFObj_iff (C : ComplexGermChart)
    (q : Mixed DiamondIntegral.Section8.Closed.ambient.N C.ambient 0) :
    q ∈ (complexNonarchimedeanMilnorFiberVFObj C).domain.carrier ↔
      (∀ i : Fin C.ambient, closedPuiseuxPaperGround.v (q.1 i) < 1) ∧
      (∀ j : Fin C.equations,
        MvPolynomial.eval q.1
          (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e)
            (C.F j)) = 0) ∧
      rv DiamondIntegral.Section8.Closed.ambient.N
          (MvPolynomial.eval q.1
            (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e)
              C.f)) =
        rv DiamondIntegral.Section8.Closed.ambient.N
          closedPuiseuxKummerGround.uniformizer.val := by
  change q.1 ∈ fiberOverSet (complexChartFun C)
      (rvDisc (rv DiamondIntegral.Section8.Closed.ambient.N
        closedPuiseuxKummerGround.uniformizer.val)) ↔ _
  simp only [fiberOverSet, complexChartTube, complexChartFun, rvDisc, Set.mem_ofPred_eq,
    exists_prop, and_assoc]

/-- The point fibre `𝒳_point = {x ∈ X(O) | x ∈ 𝓜^N ∧ f(x) = t}` as an object of `VF_*` over
`ℂ((t))` (`closedPuiseuxPaperGround`). -/
def complexPointFiberVFObj (C : ComplexGermChart) :
    GammaGroundFiniteVFObject closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ :=
  fiberPointVFObj closedPuiseuxPaperGround
    (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient)
    (ambientComplexSubfield_le_complexLaurent DiamondIntegral.Section8.Closed.ambient)
    closedPuiseuxKummerGround.uniformizer.val
    closedPuiseuxKummerGround.uniformizer.property
    (complexChartFun C) (complexChartFun_definableOver C)

/-- Membership characterization of the point fibre `𝒳_point`. -/
theorem mem_complexPointFiberVFObj_iff (C : ComplexGermChart)
    (q : Mixed DiamondIntegral.Section8.Closed.ambient.N C.ambient 0) :
    q ∈ (complexPointFiberVFObj C).domain.carrier ↔
      (∀ i : Fin C.ambient, closedPuiseuxPaperGround.v (q.1 i) < 1) ∧
      (∀ j : Fin C.equations,
        MvPolynomial.eval q.1
          (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e)
            (C.F j)) = 0) ∧
      MvPolynomial.eval q.1
          (MvPolynomial.map (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e)
            C.f) =
        closedPuiseuxKummerGround.uniformizer.val := by
  change q.1 ∈ fiberOver (complexChartFun C) closedPuiseuxKummerGround.uniformizer.val ↔ _
  simp only [fiberOver, complexChartTube, complexChartFun, Set.mem_ofPred_eq, exists_prop,
    and_assoc]

/-- The open disc `rv(t)^♯ = {a ∈ VF | rv(a) = rv(t)}` as an object of `VF_*` over `ℂ((t))`. -/
def complexUniformizerDiscVFObj :
    GammaGroundFiniteVFObject closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ :=
  rvDiscVFObj closedPuiseuxPaperGround
    closedPuiseuxKummerGround.uniformizer.val
    closedPuiseuxKummerGround.uniformizer.property

/-- The class `[𝒳] ∈ K VF_*` of the complex nonarchimedean Milnor fibre over `ℂ((t))`. -/
def complexNonarchimedeanMilnorFiberClass (C : ComplexGermChart) :
    GammaGroundVFGrothendieckRing closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ :=
  of (gammaGroundVFSemiringClass (complexNonarchimedeanMilnorFiberVFObj C))

/-- The class `[𝒳_point] ∈ K VF_*` of the point fibre `f⁻¹(t)` over `ℂ((t))`. -/
def complexPointFiberClass (C : ComplexGermChart) :
    GammaGroundVFGrothendieckRing closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ :=
  of (gammaGroundVFSemiringClass (complexPointFiberVFObj C))

/-- The class `[rv(t)^♯] ∈ K VF_*` of the uniformizer `rv`-disc over `ℂ((t))`. -/
def complexUniformizerDiscClass :
    GammaGroundVFGrothendieckRing closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ :=
  of (gammaGroundVFSemiringClass complexUniformizerDiscVFObj)

/-- Applying Lemma 3.27A over `ℂ((t))` with `B = ℂ` and `a₀ = t` yields
`[𝒳] = [rv(t)^♯] · [𝒳_point]` in `K VF_*`. -/
theorem complex_milnor_fiber_factorization (C : ComplexGermChart) :
    complexNonarchimedeanMilnorFiberClass C =
      complexUniformizerDiscClass * complexPointFiberClass C :=
  lemma_3_27A_vfClass closedPuiseuxPaperGround
    (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient)
    (ambientComplexSubfield_le_complexLaurent DiamondIntegral.Section8.Closed.ambient)
    closedPuiseuxKummerGround.uniformizer.val
    closedPuiseuxKummerGround.uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero closedPuiseuxKummerGround)
    (FiberDisc.kummerUniformizer_val_ne_one closedPuiseuxKummerGround)
    (complexChartFun C)
    (complexChartTube_definableOver C)
    (complexChartFun_definableOver C)
    closedPuiseux_conditionII

/-! #### Image under `closedD_VF : K VF_* →+* K TVF_*` -/

namespace ComplexMilnor

private theorem closedD_VF_class
    (U : GammaGroundFiniteVFObject closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    closedD_VF (of (gammaGroundVFSemiringClass U)) =
      SemiringGroupification.of KPlusTVFStar
        (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (closedComplexVFFunctor.obj U).obj) :=
  D_VF_class amb U

end ComplexMilnor

/-- Under the real-pair interpretation `closedD_VF`, the point fibre `𝒳_point` has the exact same
`K TVF_*` class as the infinitesimal complex Milnor fibre `𝓕`. -/
theorem closedD_VF_complexPointFiber (C : ComplexGermChart) :
    closedD_VF (complexPointFiberClass C) = complexInfinitesimalMilnorFiberClass C := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  rw [complexPointFiberClass, ComplexMilnor.closedD_VF_class,
    complexInfinitesimalMilnorFiberClass, kTVFClass]
  congr 1
  have hcarrier :
      (interpMixedSet ComplexMilnor.amb (complexPointFiberVFObj C).domain.carrier :
          Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing)
            (MixedVariables (2 * C.ambient) (Fin 0)))) =
        semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C) := by
    ext a
    simp only [interpMixedSet, semialgebraicVFCarrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, t, hvf, _, hmem⟩
      let c' : Fin C.ambient → ComplexPuiseux := c
      have hvf' : a .vf = vfTupleEquiv C.ambient c' := hvf
      change a .vf ∈ complexInfinitesimalMilnorFiber C
      rw [hvf']
      have hmem' : (ambientComplexPuiseuxHom ComplexMilnor.amb ∘ c') ∈
          fiberOver (complexChartFun C) ComplexMilnor.t₀ := hmem
      obtain ⟨⟨hmax, hF⟩, hf⟩ := hmem'
      exact (mem_complexInfinitesimalMilnorFiber_iff_complexPuiseux C c').mpr
        ⟨fun j => by
          have hj := hF j
          rw [ComplexMilnor.eval_map_ambientComplexFieldHom] at hj
          exact (ambientComplexPuiseuxHom ComplexMilnor.amb).injective
            (hj.trans (map_zero _).symm),
         fun i => (ComplexMilnor.valuation_lt_one_ambientComplexPuiseuxHom_iff (c' i)).mp (hmax i),
         by
          have hf' : ambientComplexPuiseuxHom ComplexMilnor.amb (evalComplexPoly C.f c') =
              ambientComplexPuiseuxHom ComplexMilnor.amb complexPuiseuxUniformizer := by
            rw [← ComplexMilnor.eval_map_ambientComplexFieldHom,
              ← ComplexMilnor.uniformizer_eq_ambientComplexPuiseuxHom]
            exact hf
          exact (ambientComplexPuiseuxHom ComplexMilnor.amb).injective hf'⟩
    · intro ha
      let c : Fin C.ambient → ComplexPuiseux := (vfTupleEquiv C.ambient).symm (a .vf)
      have hc : vfTupleEquiv C.ambient c = a .vf := (vfTupleEquiv C.ambient).apply_symm_apply _
      have ha' := (mem_complexInfinitesimalMilnorFiber_iff_complexPuiseux C c).mp (hc.symm ▸ ha)
      refine ⟨c, Fin.elim0, hc.symm, funext fun j => j.elim0, ?_⟩
      change (ambientComplexPuiseuxHom ComplexMilnor.amb ∘ c) ∈
        fiberOver (complexChartFun C) ComplexMilnor.t₀
      refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩
      · exact (ComplexMilnor.valuation_lt_one_ambientComplexPuiseuxHom_iff (c i)).mpr (ha'.2.1 i)
      · rw [ComplexMilnor.eval_map_ambientComplexFieldHom, ha'.1 j, map_zero]
      · change MvPolynomial.eval (ambientComplexPuiseuxHom ComplexMilnor.amb ∘ c) _ =
          ComplexMilnor.t₀
        rw [ComplexMilnor.eval_map_ambientComplexFieldHom, ha'.2.2,
          ComplexMilnor.uniformizer_eq_ambientComplexPuiseuxHom]
  apply fieldClass_of_iso
  change MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (interpMixedSet ComplexMilnor.amb (complexPointFiberVFObj C).domain.carrier :
      Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing)
        (MixedVariables (2 * C.ambient) (Fin 0))))
    (semialgebraicVFCarrier (complexInfinitesimalMilnorFiber C))
  rw [hcarrier]
  exact MixedDefinablyEquivalent.refl (complexInfinitesimalMilnorFiber_definable C)

namespace ComplexMilnor

private theorem rv_ambientComplexPuiseuxHom_eq_iff (c₁ c₂ : ComplexPuiseux) :
    rv amb.N (ambientComplexPuiseuxHom amb c₁) = rv amb.N (ambientComplexPuiseuxHom amb c₂) ↔
      rvOfField c₁ = rvOfField c₂ := by
  let : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  constructor
  · intro h
    have hval : (CanonicalRV.encodedRv (ambientComplexPuiseuxHom amb c₁)).val =
        (CanonicalRV.encodedRv (ambientComplexPuiseuxHom amb c₂)).val :=
      congrArg Subtype.val h
    rw [ambientPuiseux_rv_val amb.e c₁, ambientPuiseux_rv_val amb.e c₂] at hval
    exact Sum.inr_injective (amb.e.injective hval)
  · intro h
    apply Subtype.ext
    change (CanonicalRV.encodedRv (ambientComplexPuiseuxHom amb c₁)).val =
      (CanonicalRV.encodedRv (ambientComplexPuiseuxHom amb c₂)).val
    rw [ambientPuiseux_rv_val amb.e c₁, ambientPuiseux_rv_val amb.e c₂, h]

private theorem rvOfField_pair_eq_uniformizer_iff (a b : RealPuiseux) :
    rvOfField (pairToComplexPuiseux (a, b)) = rvOfField complexPuiseuxUniformizer ↔
      (a - puiseuxUniformizer) / puiseuxUniformizer ∈ realPuiseuxValuationRing.nonunits ∧
      b / puiseuxUniformizer ∈ realPuiseuxValuationRing.nonunits := by
  have ht_ne : puiseuxUniformizer ≠ 0 := puiseuxUniformizer_pos.ne'
  have ht_pair : complexPuiseuxUniformizer = pairToComplexPuiseux (puiseuxUniformizer, 0) := by
    rw [← realPuiseuxToComplexPuiseux_puiseuxUniformizer]
    simp [pairToComplexPuiseux]
  have ht_ord_lt : (puiseuxUniformizer : HahnSeries ℚ ℝ).orderTop <
      ((0 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := by
    rw [Subfield.coe_zero, HahnSeries.orderTop_zero, puiseuxUniformizer, puiseuxRoot_coe,
      HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_lt_top _
  have hrv_t_ne : rv realPuiseuxValuationRing puiseuxUniformizer ≠ 0 :=
    (rv_eq_zero_iff realPuiseuxValuationRing).not.mpr ht_ne
  have hpair_t : rvComplexToRealPair (rvOfField complexPuiseuxUniformizer) =
      (rv realPuiseuxValuationRing puiseuxUniformizer, 0) := by
    rw [ht_pair, rvComplexToRealPair_rv_eq, ite_eq_left ht_ord_lt]
  rw [← rvComplexToRealPair_injective.eq_iff, hpair_t, rvComplexToRealPair_rv_eq]
  have hval_div (x : RealPuiseux) :
      x / puiseuxUniformizer ∈ realPuiseuxValuationRing.nonunits ↔
        realPuiseuxValuationRing.valuation x <
          realPuiseuxValuationRing.valuation puiseuxUniformizer := by
    rw [ValuationSubring.mem_nonunits_iff, map_div₀]
    have ht_vpos : 0 < realPuiseuxValuationRing.valuation puiseuxUniformizer :=
      zero_lt_iff.mpr ((map_ne_zero _).mpr ht_ne)
    exact div_lt_one₀ ht_vpos
  constructor
  · intro h
    by_cases hlt : (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop
    · rw [ite_eq_left hlt] at h
      have hrv_a : rv realPuiseuxValuationRing a = rv realPuiseuxValuationRing puiseuxUniformizer :=
        congrArg Prod.fst h
      have hsub_val : realPuiseuxValuationRing.valuation (a - puiseuxUniformizer) <
          realPuiseuxValuationRing.valuation puiseuxUniformizer :=
        (rv_eq_rv_iff_valuation realPuiseuxValuationRing ht_ne).mp hrv_a
      have hval_a : realPuiseuxValuationRing.valuation a =
          realPuiseuxValuationRing.valuation puiseuxUniformizer := by
        have hv := congrArg (unsignedValue realPuiseuxValuationRing) hrv_a
        simpa [unsignedValue_rv] using hv
      have hval_b : realPuiseuxValuationRing.valuation b <
          realPuiseuxValuationRing.valuation puiseuxUniformizer := by
        rw [← hval_a]
        exact (ComplexPairs.realPuiseux_orderTop_lt_iff_valuation_lt a b).mp hlt
      exact ⟨(hval_div _).mpr hsub_val, (hval_div _).mpr hval_b⟩
    · rw [ite_eq_right hlt] at h
      by_cases hgt : (b : HahnSeries ℚ ℝ).orderTop < (a : HahnSeries ℚ ℝ).orderTop
      · rw [ite_eq_left hgt] at h
        exact absurd (congrArg Prod.fst h).symm hrv_t_ne
      · rw [ite_eq_right hgt] at h
        have hrv_a : rv realPuiseuxValuationRing a =
            rv realPuiseuxValuationRing puiseuxUniformizer := congrArg Prod.fst h
        have hrv_b : rv realPuiseuxValuationRing b = 0 := congrArg Prod.snd h
        have hb0 : b = 0 := (rv_eq_zero_iff realPuiseuxValuationRing).mp hrv_b
        have ha_ne : a ≠ 0 := fun ha0 =>
          hrv_t_ne (hrv_a.symm.trans (by rw [ha0, map_zero]))
        have ha_lt : (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop := by
          rw [hb0, Subfield.coe_zero, HahnSeries.orderTop_zero]
          exact lt_top_iff_ne_top.mpr
            (HahnSeries.orderTop_ne_top.mpr (fun h0 => ha_ne (Subtype.ext h0)))
        exact absurd ha_lt hlt
  · rintro ⟨haM, hbM⟩
    have hsub_val : realPuiseuxValuationRing.valuation (a - puiseuxUniformizer) <
        realPuiseuxValuationRing.valuation puiseuxUniformizer := (hval_div _).mp haM
    have hb_val : realPuiseuxValuationRing.valuation b <
        realPuiseuxValuationRing.valuation puiseuxUniformizer := (hval_div _).mp hbM
    have hrv_a : rv realPuiseuxValuationRing a = rv realPuiseuxValuationRing puiseuxUniformizer :=
      (rv_eq_rv_iff_valuation realPuiseuxValuationRing ht_ne).mpr hsub_val
    have hval_a : realPuiseuxValuationRing.valuation a =
        realPuiseuxValuationRing.valuation puiseuxUniformizer := by
      have hv := congrArg (unsignedValue realPuiseuxValuationRing) hrv_a
      simpa [unsignedValue_rv] using hv
    have hlt : (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop := by
      rw [ComplexPairs.realPuiseux_orderTop_lt_iff_valuation_lt, hval_a]
      exact hb_val
    rw [ite_eq_left hlt, hrv_a]

end ComplexMilnor

/-- Under `closedD_VF`, the open disc `rv(t)^♯ = t(1 + 𝓜(puC))` corresponds to
`t(1 + 𝓜(puR)) × t 𝓜(puR)`, whose class in `K TVF_*` is `[𝓜(puR)] · [𝓜(puR)]`. -/
theorem closedD_VF_complexUniformizerDisc :
    closedD_VF complexUniformizerDiscClass =
      kTVFClass maximalIdealTVF * kTVFClass maximalIdealTVF := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  rw [complexUniformizerDiscClass, ComplexMilnor.closedD_VF_class, kTVFClass,
    ← (SemiringGroupification.of KPlusTVFStar).map_mul]
  congr 1
  have ht_ne : puiseuxUniformizer ≠ 0 := puiseuxUniformizer_pos.ne'
  let DiscCarrier : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing)
      (MixedVariables 2 (Fin 0))) :=
    interpMixedSet ComplexMilnor.amb complexUniformizerDiscVFObj.domain.carrier
  let ProdCarrier : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing)
      (SumVariables (MixedVariables 1 (Fin 0)) (MixedVariables 1 (Fin 0)))) :=
    mixedProduct (TConvexIntegral.unaryVFCarrier realPuiseuxValuationRing.nonunits)
      (TConvexIntegral.unaryVFCarrier realPuiseuxValuationRing.nonunits)
  have hmem_disc (a : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
      (MixedVariables 2 (Fin 0))) :
      a ∈ DiscCarrier ↔
        (a .vf 0 - puiseuxUniformizer) / puiseuxUniformizer ∈ realPuiseuxValuationRing.nonunits ∧
        a .vf 1 / puiseuxUniformizer ∈ realPuiseuxValuationRing.nonunits := by
    simp only [DiscCarrier, interpMixedSet]
    constructor
    · rintro ⟨c, _, hvf, _, hmem⟩
      let c' : Fin 1 → ComplexPuiseux := c
      have hvf' : a .vf = vfTupleEquiv 1 c' := hvf
      have h0 : a .vf 0 = complexPuiseuxRe (c' 0) :=
        (congrFun hvf' (0 : Fin 2)).trans (vfTupleEquiv_re c' 0)
      have h1 : a .vf 1 = complexPuiseuxIm (c' 0) :=
        (congrFun hvf' (1 : Fin 2)).trans (vfTupleEquiv_im c' 0)
      have hc0 : c' 0 = pairToComplexPuiseux (a .vf 0, a .vf 1) := by
        rw [h0, h1]
        exact complexPuiseux_eq_re_add_I_mul_im (c' 0)
      have hrv : rv ComplexMilnor.amb.N
            (ambientComplexPuiseuxHom ComplexMilnor.amb (c' 0)) =
          rv ComplexMilnor.amb.N
            (ambientComplexPuiseuxHom ComplexMilnor.amb complexPuiseuxUniformizer) := by
        rw [← ComplexMilnor.uniformizer_eq_ambientComplexPuiseuxHom]
        exact hmem
      rw [hc0, ComplexMilnor.rv_ambientComplexPuiseuxHom_eq_iff,
        ComplexMilnor.rvOfField_pair_eq_uniformizer_iff] at hrv
      exact hrv
    · rintro ⟨ha, hb⟩
      let c : Fin 1 → ComplexPuiseux := fun _ => pairToComplexPuiseux (a .vf 0, a .vf 1)
      refine ⟨c, Fin.elim0, ?_, funext fun j => j.elim0, ?_⟩
      · funext j
        fin_cases j
        · simp [c, vfTupleEquiv]
        · simp [c, vfTupleEquiv]
      · change rv ComplexMilnor.amb.N
            (ambientComplexPuiseuxHom ComplexMilnor.amb (c 0)) =
          rv ComplexMilnor.amb.N ComplexMilnor.t₀
        rw [ComplexMilnor.uniformizer_eq_ambientComplexPuiseuxHom,
          ComplexMilnor.rv_ambientComplexPuiseuxHom_eq_iff]
        exact (ComplexMilnor.rvOfField_pair_eq_uniformizer_iff (a .vf 0) (a .vf 1)).mpr ⟨ha, hb⟩
  have heqv : MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      ProdCarrier DiscCarrier := by
    let eqv : ProdCarrier ≃ DiscCarrier :=
      { toFun := fun p =>
          let u := p.val .vf (.inl 0)
          let v := p.val .vf (.inr 0)
          have hu : u ∈ realPuiseuxValuationRing.nonunits := p.property.1
          have hv : v ∈ realPuiseuxValuationRing.nonunits := p.property.2
          ⟨fun s => match s with
            | .vf => ![puiseuxUniformizer * (1 + u), puiseuxUniformizer * v]
            | .rv => Fin.elim0,
           (hmem_disc _).mpr ⟨by
              have hcalc : (puiseuxUniformizer * (1 + u) - puiseuxUniformizer) /
                  puiseuxUniformizer = u := by
                field_simp [ht_ne]
                ring
              simpa [hcalc] using hu,
            by
              have hcalc : puiseuxUniformizer * v / puiseuxUniformizer = v := by
                field_simp [ht_ne]
              simpa [hcalc] using hv⟩⟩
        invFun := fun a =>
          let u := (a.val .vf 0 - puiseuxUniformizer) / puiseuxUniformizer
          let v := a.val .vf 1 / puiseuxUniformizer
          ⟨fun s => match s with
            | .vf => Sum.elim (fun _ => u) (fun _ => v)
            | .rv => fun i => by cases i with | inl j => exact j.elim0 | inr j => exact j.elim0,
           ⟨((hmem_disc a.val).mp a.property).1, ((hmem_disc a.val).mp a.property).2⟩⟩
        left_inv := fun p => by
          apply Subtype.ext; funext s i
          cases s with
          | rv => cases i with | inl j => exact j.elim0 | inr j => exact j.elim0
          | vf =>
            cases i with
            | inl j =>
              rw [Fin.fin_one_eq_zero j]
              change (puiseuxUniformizer * (1 + p.val .vf (.inl 0)) - puiseuxUniformizer) /
                puiseuxUniformizer = p.val .vf (.inl 0)
              field_simp [ht_ne]
              ring
            | inr j =>
              rw [Fin.fin_one_eq_zero j]
              change puiseuxUniformizer * p.val .vf (.inr 0) / puiseuxUniformizer =
                p.val .vf (.inr 0)
              field_simp [ht_ne]
        right_inv := fun a => by
          apply Subtype.ext; funext s i
          cases s with
          | rv => exact i.elim0
          | vf =>
            fin_cases i
            · change puiseuxUniformizer *
                (1 + (a.val .vf 0 - puiseuxUniformizer) / puiseuxUniformizer) = a.val .vf 0
              field_simp [ht_ne]
              ring
            · change puiseuxUniformizer * (a.val .vf 1 / puiseuxUniformizer) = a.val .vf 1
              field_simp [ht_ne] }
    refine ⟨eqv, ?_⟩
    let W := SumVariables (SumVariables (MixedVariables 1 (Fin 0)) (MixedVariables 1 (Fin 0)))
      (MixedVariables 2 (Fin 0))
    let relL : ∀ s, MixedVariables 1 (Fin 0) s → W s
      | .vf => fun _ => .inl (.inl 0)
      | .rv => Fin.elim0
    let relR : ∀ s, MixedVariables 1 (Fin 0) s → W s
      | .vf => fun _ => .inl (.inr 0)
      | .rv => Fin.elim0
    let relEq : ∀ s, MixedVariables 4 (Fin 0) s → W s
      | .vf => fun k => match k with
          | ⟨0, _⟩ => .inl (.inl 0)
          | ⟨1, _⟩ => .inl (.inr 0)
          | ⟨2, _⟩ => .inr 0
          | ⟨3, _⟩ => .inr 1
      | .rv => Fin.elim0
    let S_lin : Set (Fin 4 → RealPuiseux) :=
      {z | puiseuxUniformizer * (1 + z 0) = z 2 ∧ puiseuxUniformizer * z 1 = z 3}
    have hS_lin : Semialgebraic.IsSemialgebraic S_lin := by
      refine ⟨.and (.zero (MvPolynomial.C puiseuxUniformizer * (1 + MvPolynomial.X 0) -
          MvPolynomial.X 2))
        (.zero (MvPolynomial.C puiseuxUniformizer * MvPolynomial.X 1 - MvPolynomial.X 3)), ?_⟩
      ext z
      simp [S_lin, sub_eq_zero]
    have hGraphEq :
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          ∃ hp : (fun s => w s ∘ Sum.inl) ∈ ProdCarrier,
            (eqv ⟨fun s => w s ∘ Sum.inl, hp⟩).val = fun s => w s ∘ Sum.inr} =
        ({w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          (fun s => w s ∘ relL s) ∈
            TConvexIntegral.unaryVFCarrier realPuiseuxValuationRing.nonunits} ∩
         {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          (fun s => w s ∘ relR s) ∈
            TConvexIntegral.unaryVFCarrier realPuiseuxValuationRing.nonunits}) ∩
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          (fun s => w s ∘ relEq s) ∈ semialgebraicVFCarrier S_lin} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, TConvexIntegral.unaryVFCarrier,
        semialgebraicVFCarrier, S_lin]
      constructor
      · rintro ⟨hp, heq⟩
        refine ⟨⟨hp.1, hp.2⟩, ?_, ?_⟩
        · exact congrFun (congrFun heq .vf) (0 : Fin 2)
        · exact congrFun (congrFun heq .vf) (1 : Fin 2)
      · rintro ⟨⟨hu, hv⟩, h0, h1⟩
        refine ⟨⟨hu, hv⟩, ?_⟩
        funext s j
        cases s with
        | rv => exact j.elim0
        | vf =>
          fin_cases j
          · exact h0
          · exact h1
    change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
        ∃ hp : (fun s => w s ∘ Sum.inl) ∈ ProdCarrier,
          (eqv ⟨fun s => w s ∘ Sum.inl, hp⟩).val = fun s => w s ∘ Sum.inr}
    rw [hGraphEq]
    exact ((TConvexIntegral.unaryVF_maximalIdeal_definable.pullback_relabel relL).inter
      (TConvexIntegral.unaryVF_maximalIdeal_definable.pullback_relabel relR)).inter
      ((semialgebraicVFCarrier_definable hS_lin).pullback_relabel relEq)
  exact field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (VFRelation.product maximalIdealTVF maximalIdealTVF
      (closedComplexVFFunctor.obj complexUniformizerDiscVFObj).obj heqv)

/-- Under `∫^T`, the real-pair image of `[rv(t)^♯]` equals `[1]^2` in `K TRV[*] / (P - 1)`. -/
theorem ringIntegralT_closedD_VF_complexUniformizerDisc (I : RealPuiseuxIntegrationAndEulerData) :
    ringIntegralT I (closedD_VF complexUniformizerDiscClass) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass ^ 2 := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  let : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  have hIntM : ringIntegralT I (kTVFClass maximalIdealTVF) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass := by
    let ptObj : RVObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase 1 :=
      residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase
    have hM_eq : kTVFClass maximalIdealTVF =
        SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨1, ptObj⟩) :=
      congrArg (SemiringGroupification.of KPlusTVFStar)
        TConvexIntegral.fieldClass_maximalIdeal_eq_lift_point
    rw [hM_eq, ← liftClassHom_class I.liftsRV ⟨1, ptObj⟩, ringIntegralT_lift]
    rfl
  rw [closedD_VF_complexUniformizerDisc, map_mul, hIntM, sq]

/-- Under `∫^T ∘ D_VF`, `[𝒳]` satisfies `∫^T (D_VF [𝒳]) = [1]^2 · ∫^T [𝓕]` in
`K TRV[*] / (P - 1)`. -/
theorem ringIntegralT_closedD_VF_complexNonarchimedeanMilnorFiber
    (I : RealPuiseuxIntegrationAndEulerData) (C : ComplexGermChart) :
    ringIntegralT I (closedD_VF (complexNonarchimedeanMilnorFiberClass C)) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass ^ 2 *
        ringIntegralT I (complexInfinitesimalMilnorFiberClass C) := by
  rw [complex_milnor_fiber_factorization C, map_mul, map_mul,
    ringIntegralT_closedD_VF_complexUniformizerDisc I, closedD_VF_complexPointFiber C]

/-- Both `χ^T_b` and `χ^T_g` take the same values on `D_VF [𝒳]` and on `[𝓕]`. -/
theorem chiT_closedD_VF_complexNonarchimedeanMilnorFiber
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (C : ComplexGermChart) :
    chiTb I T (closedD_VF (complexNonarchimedeanMilnorFiberClass C)) =
      chiTb I T (complexInfinitesimalMilnorFiberClass C) ∧
    chiTg I T (closedD_VF (complexNonarchimedeanMilnorFiberClass C)) =
      chiTg I T (complexInfinitesimalMilnorFiberClass C) := by
  have hint := ringIntegralT_closedD_VF_complexNonarchimedeanMilnorFiber I C
  constructor
  · rw [chiTb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hint,
      map_mul, map_pow, T.ETbQuot_mk, T.ETb_point, one_pow, one_mul]
    rfl
  · rw [chiTg, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hint,
      map_mul, map_pow, T.ETgQuot_mk, T.ETg_point]
    norm_num

/-- Combining the factorization with Lemma 4.22 gives
`eK (χ^T_b([𝓕])) = χ_ℂ([𝒳])` and `eK (χ^T_g([𝓕])) = χ_ℂ([𝒳])`. -/
theorem chiComplex_complexNonarchimedeanMilnorFiber
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) (C : ComplexGermChart) :
    eK (chiTb I T (complexInfinitesimalMilnorFiberClass C)) =
      chiComplex eK (complexNonarchimedeanMilnorFiberClass C) ∧
    eK (chiTg I T (complexInfinitesimalMilnorFiberClass C)) =
      chiComplex eK (complexNonarchimedeanMilnorFiberClass C) := by
  have hT := chiT_closedD_VF_complexNonarchimedeanMilnorFiber I T C
  have h422 := chiComplex_eq I T eK
  have hb : eK (chiTb I T (closedD_VF (complexNonarchimedeanMilnorFiberClass C))) =
      chiComplex eK (complexNonarchimedeanMilnorFiberClass C) := by
    have h := DFunLike.congr_fun h422.1 (complexNonarchimedeanMilnorFiberClass C)
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  have hg : eK (chiTg I T (closedD_VF (complexNonarchimedeanMilnorFiberClass C))) =
      chiComplex eK (complexNonarchimedeanMilnorFiberClass C) := by
    have h := DFunLike.congr_fun h422.2.1 (complexNonarchimedeanMilnorFiberClass C)
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  exact ⟨by rw [← hT.1, hb], by rw [← hT.2, hg]⟩

/-! ### Part 6: Theorem 4.23 -/

/-- **Theorem 4.23**: Let `C` be an étale complex polynomial germ chart. Then there exists `r₀ > 0`
in `ℝ` such that for any `r ∈ (0, r₀)` there exists `a₀ > 0` in `ℝ` such that for all
`a ∈ (0, a₀)`:
* `F̄_{a,r}` (the closed topological Milnor fibre) has o-minimal Euler characteristic equal to both
  `eK (χ^T_b([𝓕]))` and `eK (χ^T_g([𝓕]))`;
* `F_{a,r}` (the open topological Milnor fibre) has the same o-minimal Euler characteristic as
  `F̄_{a,r}`;
* `eK (χ^T_b([𝓕])) = χ_ℂ([𝒳])`, where `[𝒳]` is the nonarchimedean Milnor fibre. -/
theorem theorem_4_23
    (hQE : MotivicMilnor.Section3.RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (hmilnor : ComplexMilnorBoundaryEuler)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ)
    (C : ComplexGermChart)
    (hC : C.EtaleAtOrigin) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        ominimalEuler hcell heuler ℝ (closedComplexRealMilnorFiberClass C a r) =
          eK (chiTb I T (complexInfinitesimalMilnorFiberClass C)) ∧
        ominimalEuler hcell heuler ℝ (closedComplexRealMilnorFiberClass C a r) =
          eK (chiTg I T (complexInfinitesimalMilnorFiberClass C)) ∧
        ominimalEuler hcell heuler ℝ (openComplexRealMilnorFiberClass C a r) =
          ominimalEuler hcell heuler ℝ (closedComplexRealMilnorFiberClass C a r) ∧
        eK (chiTb I T (complexInfinitesimalMilnorFiberClass C)) =
          chiComplex eK (complexNonarchimedeanMilnorFiberClass C) := by
  obtain ⟨r₁, hr₁_pos, h413⟩ := complex_lemma_4_13 htriv C
  obtain ⟨r₂, hr₂_pos, hBdyZero⟩ := hmilnor.ominimalEuler_eq_zero hcell heuler C hC
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun r hr_pos hr_lt => ?_⟩
  have hu := realToRealPuiseux_mem_posValuationUnits hr_pos
  have hrel :=
    (h413 (realToRealPuiseux r) hu.1 hu.2.2
      (realToRealPuiseux_strictMono (hr_lt.trans_le (min_le_left _ _)))).1
  have h48 := example_4_8_halfOpenDiff_int I T eK r hr_pos
  have hopen := section_4_2_opening hcell heuler I T eK
  have hchiB_closed :
      eK (chiTb I T (defTInclusion
          (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)))) =
        ominimalEuler hcell heuler RealPuiseux
          (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    have h := DFunLike.congr_fun hopen.2
      (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r))
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  have hchiG_closed :
      eK (chiTg I T (defTInclusion
          (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)))) =
        ominimalEuler hcell heuler RealPuiseux
          (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    have h := DFunLike.congr_fun hopen.1
      (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r))
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  have hchiG_bdy :
      eK (chiTg I T (defTInclusion
          (boundaryComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)))) =
        ominimalEuler hcell heuler RealPuiseux
          (boundaryComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    have h := DFunLike.congr_fun hopen.1
      (boundaryComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r))
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  have hchiB_F : eK (chiTb I T (complexInfinitesimalMilnorFiberClass C)) =
      ominimalEuler hcell heuler RealPuiseux
        (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    rw [hrel, map_sub, map_mul, map_sub, map_mul, hchiB_closed, kTVFClass_IocDiff_real,
      h48.2, zero_mul, sub_zero]
  have hchiG_F : eK (chiTg I T (complexInfinitesimalMilnorFiberClass C)) =
      ominimalEuler hcell heuler RealPuiseux
          (closedComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) -
        ominimalEuler hcell heuler RealPuiseux
          (boundaryComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    rw [hrel, map_sub, map_mul, map_sub, map_mul, hchiG_closed, kTVFClass_IocDiff_real,
      h48.1, one_mul, hchiG_bdy]
  obtain ⟨a₁, ha₁_pos, h414⟩ := complex_lemma_4_14 hQE hcell heuler htriv C r hr_pos
  obtain ⟨a₂, ha₂_pos, hBdy⟩ := hBdyZero r hr_pos (hr_lt.trans_le (min_le_right _ _))
  refine ⟨min a₁ a₂, lt_min ha₁_pos ha₂_pos, fun a ha_pos ha_lt => ?_⟩
  have h14 := h414 a ha_pos (ha_lt.trans_le (min_le_left _ _))
  have hb0 := hBdy a ha_pos (ha_lt.trans_le (min_le_right _ _))
  have hb0_puR : ominimalEuler hcell heuler RealPuiseux
      (boundaryComplexPuiseuxMilnorFiberClass C (realToRealPuiseux r)) = 0 :=
    h14.2.2.symm.trans hb0
  have hopen_eq_closed :
      ominimalEuler hcell heuler ℝ (openComplexRealMilnorFiberClass C a r) =
        ominimalEuler hcell heuler ℝ (closedComplexRealMilnorFiberClass C a r) := by
    rw [closedComplexRealMilnorFiberClass_eq_add, map_add, hb0, add_zero]
  refine ⟨h14.1.trans hchiB_F.symm, ?_, hopen_eq_closed,
    (chiComplex_complexNonarchimedeanMilnorFiber I T eK C).1⟩
  rw [hchiG_F, hb0_puR, sub_zero]
  exact h14.1

end MotivicMilnor.Section4
