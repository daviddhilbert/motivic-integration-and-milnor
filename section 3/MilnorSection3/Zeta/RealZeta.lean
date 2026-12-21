import MilnorSection3.Zeta.RealHmLocalized
import «section 8».RationalSeries

/-!
# Section 3 · The real zeta series

The coefficient of `T^m` is the Laurent evaluation of the integer part of `h_m`.
On the natural subring this is exactly `η ∘ h_m`. The integer-part formula also gives
an additive extension to the full bounded RV ring, and the annular ideal is killed there.
A coefficient ring map preserving the affine-line unit commutes with this series termwise.
-/

set_option autoImplicit false

noncomputable section

open DiamondIntegral.Section4 DiamondIntegral.Section8
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "J" => relativeAnnularIdeal P

variable {R : Type*} [CommRing R] (θ : ReducedRESRing P →+* R) (L : Rˣ)

namespace RealZeta

private def coefficient (x : MeasuredBoundedRVRing P) (m : ℕ) : R :=
  if hm₀ : m = 0 then 0 else
    PuiseuxPolynomial.eta L
      (PuiseuxPolynomial.integerPart R (hm θ ⟨m, Nat.pos_of_ne_zero hm₀⟩ x))

end RealZeta

/-- In the proof of Theorem 3.19: the series `Z([𝐔])(T) = ∑_{m ∈ ℤ⁺} (Ξ ∘ η ∘ h_m)([𝐔]) T^m`.

Here `θ` takes the place of the coefficient map `Ξ ∘ Θ`, and `L` represents `[𝔸]`.
Taking the integer part gives an additive extension to every bounded RV class. On the
natural subring every `h_m` already has only integer exponents. -/
def realZeta : MeasuredBoundedRVRing P →+ PowerSeries R where
  toFun x := PowerSeries.mk (RealZeta.coefficient θ L x)
  map_zero' := by
    ext m
    rw [PowerSeries.coeff_mk, map_zero]
    unfold RealZeta.coefficient
    split <;> simp
  map_add' x y := by
    ext m
    simp only [PowerSeries.coeff_mk, map_add]
    unfold RealZeta.coefficient
    split <;> simp_all

namespace RealZeta

@[simp] theorem coeff_zero (x : MeasuredBoundedRVRing P) :
    PowerSeries.coeff 0 (realZeta θ L x) = 0 := by
  simp [realZeta, coefficient]

theorem coeff_pos (x : MeasuredBoundedRVRing P) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (realZeta θ L x) =
      PuiseuxPolynomial.eta L (PuiseuxPolynomial.integerPart R (hm θ m x)) := by
  simp [realZeta, coefficient, m.ne_zero]
  rfl

private theorem annular_kills (hL : (L : R) = θ (Retraction.reducedRESAffineClass P))
    (x : MeasuredBoundedRVRing P) (hx : x ∈ J) : realZeta θ L x = 0 := by
  ext m
  obtain rfl | hm₀ := eq_or_ne m 0
  · simp
  let n : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm₀⟩
  change PowerSeries.coeff (n : ℕ) (realZeta θ L x) = _
  rw [coeff_pos, map_zero]
  apply PuiseuxPolynomial.eta_integerPart_of_mem_span
  have hle : J ≤ (Ideal.span (Set.singleton (PuiseuxPolynomial.ofLaurent R
      (PuiseuxPolynomial.annularElement L)))).comap (hm θ n) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, D, rfl⟩
    exact RealHmAnnular.hm_generator_mem θ D n L hL
  exact hle hx

end RealZeta

/-- In the proof of Theorem 3.19: the coefficients of `Z([𝐔])(T)` are `(Ξ ∘ η ∘ h_m)([𝐔])`.

For an element of the natural subring, the coefficient is the original evaluation
`η ∘ h_m` on the `m`-th natural subring. The coefficient map includes `Ξ`. -/
theorem realZeta_coeff_natural (x : naturalRingAll θ) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (realZeta θ L x) =
      etaHm θ m L ⟨x, (Subring.mem_iInf.mp x.property) m⟩ :=
  RealZeta.coeff_pos θ L x m

/-- In the proof of Theorem 3.19: the zeta series of a class modulo `J_var` (for
`∫^◇[𝒳] = [𝐔]/J_var` it is `Z¹(T)`).

The coefficientwise integer-part formula descends to the full annular quotient by the
annular divisibility argument of Lemma 8.3. On the image of the natural subring its
coefficients are `η ∘ h_m` and hence independent of the chosen representative. -/
def realZetaQuotient (hL : (L : R) = θ (Retraction.reducedRESAffineClass P)) :
    (MeasuredBoundedRVRing P ⧸ J) →+ PowerSeries R :=
  QuotientAddGroup.lift (relativeAnnularIdeal P).toAddSubgroup (realZeta θ L)
    (RealZeta.annular_kills θ L hL)

namespace RealZeta

@[simp] theorem quotient_mk (hL : (L : R) = θ (Retraction.reducedRESAffineClass P))
    (x : MeasuredBoundedRVRing P) :
    realZetaQuotient θ L hL (Ideal.Quotient.mk J x) = realZeta θ L x := rfl

end RealZeta

/-- In the proof of Theorem 3.19: the coefficients of the zeta series modulo `J_var`.

On the image of the natural subring, the quotient series uses the evaluation of
Remark 3.14, which factors `η ∘ h_m` through the quotient by Lemma 8.3. -/
theorem realZetaQuotient_coeff_natural (hL : (L : R) = θ (Retraction.reducedRESAffineClass P))
    (x : naturalRingAll θ) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (realZetaQuotient θ L hL (Ideal.Quotient.mk J x)) =
      remark_3_14_evaluation θ m L hL ((RealHmLocalized.naturalQuotientMap θ m).rangeRestrict
        ⟨x, (Subring.mem_iInf.mp x.property) m⟩) := by
  rw [RealZeta.quotient_mk, realZeta_coeff_natural]
  symm
  exact RingHom.liftOfSurjective_comp_apply _ _ _ _

section ChangeCoefficients

variable {S : Type*} [CommRing S] (L' : Sˣ) (f : R →+* S)
    (hf : f (L : R) = (L' : S))

namespace RealZeta

private theorem hm_map (m : ℕ+) (x : MeasuredBoundedRVRing P) :
    AddMonoidAlgebra.mapRingHom ℚ f (hm θ m x) = hm (f.comp θ) m x := by
  have h : (AddMonoidAlgebra.mapRingHom ℚ f).comp (hm θ m) = hm (f.comp θ) m := by
    apply RVBoundedGrading.hom_ext (P).BT
    intro k a
    rw [RingHom.comp_apply, hm_lattice_fibre_formula, hm_lattice_fibre_formula]
    simp only [map_sum, AddMonoidAlgebra.mapRingHom_single, RingHom.comp_apply]
  exact DFunLike.congr_fun h x

include hf in
private theorem eta_integerPart_map (p : PuiseuxPolynomial R) :
    f (PuiseuxPolynomial.eta L (PuiseuxPolynomial.integerPart R p)) =
      PuiseuxPolynomial.eta L' (PuiseuxPolynomial.integerPart S
        (AddMonoidAlgebra.mapRingHom ℚ f p)) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single a b =>
    rw [AddMonoidAlgebra.mapRingHom_single]
    by_cases ha : a ∈ Set.range (Int.cast : ℤ → ℚ)
    · obtain ⟨z, rfl⟩ := ha
      rw [PuiseuxPolynomial.integerPart_single_int, PuiseuxPolynomial.integerPart_single_int]
      have hunit : Units.map f.toMonoidHom L = L' := Units.ext hf
      have hpow : f ((L ^ z : Rˣ) : R) = ((L' ^ z : Sˣ) : S) := by
        change ((Units.map f.toMonoidHom (L ^ z) : Sˣ) : S) = _
        rw [map_zpow, hunit]
      simp only [PuiseuxPolynomial.eta, LaurentPolynomial.single_eq_C_mul_T,
        LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply, map_mul, hpow]
    · rw [PuiseuxPolynomial.integerPart_single_of_not_int R ha,
        PuiseuxPolynomial.integerPart_single_of_not_int S ha, map_zero, map_zero, map_zero]

end RealZeta

include hf in
/-- Proposition 3.16 obtains `Z¹(T)` from the zeta function with coefficients in `K^δ̂ Var_ℝ` by
applying `Ξ` termwise.

For a ring map `f` preserving the affine-line unit, termwise application of `f`
agrees with replacing the coefficient map `θ` by `f ∘ θ`. This identity also
holds for the integer-part extension on the entire bounded RV ring. -/
theorem realZeta_map (x : MeasuredBoundedRVRing P) :
    PowerSeries.map f (realZeta θ L x) = realZeta (f.comp θ) L' x := by
  ext m
  rw [PowerSeries.coeff_map]
  obtain rfl | hm₀ := eq_or_ne m 0
  · simp
  let n : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm₀⟩
  change f (PowerSeries.coeff (n : ℕ) (realZeta θ L x)) =
    PowerSeries.coeff (n : ℕ) (realZeta (f.comp θ) L' x)
  rw [RealZeta.coeff_pos, RealZeta.coeff_pos (f.comp θ) L' x n, ← RealZeta.hm_map θ f n x]
  exact RealZeta.eta_integerPart_map L L' f hf (hm θ n x)

end ChangeCoefficients

end MotivicMilnor.Section3
