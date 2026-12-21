import MilnorSection3.Zeta.RealConstantLift
import MilnorSection3.Zeta.RealHmAnnular
import MilnorSection3.Zeta.RealHmFormula

/-!
# Section 3 · Evaluating the diamond integral on constant forms

Remark 3.14 gives an integral-exponent criterion for `h_m` and uses it to evaluate the diamond
integral of a constant integral-form object. The evaluation factors through the image of the
natural subring in the annular quotient by `J_var`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 RVMeasuredCharts RVMeasuredBounds
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "π" => uniformizerValue C
local notation "Γ" => Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)
local notation "J" => relativeAnnularIdeal P

variable {R : Type*} [CommRing R] (θ : ReducedRESRing P →+* R)

namespace RealHmLocalized

/-- A corrected weight lies on the lattice if the form and all structural values do. -/
private theorem correctedWeight_inLattice {k : ℕ} (a : Chart (RealLattice.B C) k) (m : ℕ+)
    {u : Fin a.arity → (C).N} (hu : u ∈ RealLattice.latticeDomain C a m)
    (hvol : InLattice π m (a.volume u)) : InLattice π m (a.correctedWeight u) := by
  unfold Chart.correctedWeight
  apply hvol.mul
  have hcoord := RealLattice.map_lattice C a.domain_definable a.coordinate a.coordinate_definable
    m hu.1 hu.2
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact inLattice_one _ _
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (hcoord i).mul ih

/-- An integral value, expressed as a power of the uniformizer value, lies on every lattice. -/
private theorem int_inLattice (m : ℕ+) (z : ℤ) : InLattice π m (π ^ z) :=
  ⟨z * (m.val : ℤ), by rw [zpow_mul, zpow_natCast]⟩

/-- The exponent of a lattice weight is an integer. -/
private theorem integerExponent_of_inLattice (m : ℕ+) {w : Γ} (h : InLattice π m w) :
    -(m : ℚ) * ratValue π w ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨z, hz⟩ := (inLattice_iff (one_lt_uniformizerValue C) m.ne_zero (h.isRationalValue m.ne_zero)).mp h
  exact ⟨-z, by rw [Int.cast_neg, neg_mul, hz]⟩

/-- The quotient homomorphism restricted to the natural subring. -/
def naturalQuotientMap (m : ℕ+) : naturalRing θ m →+* MeasuredBoundedRVRing P ⧸ J :=
  (Ideal.Quotient.mk J).comp (naturalRing θ m).subtype

/-- The common kernel implication for the restricted quotient map and the Laurent evaluation. -/
private theorem naturalQuotient_ker_le (m : ℕ+) (L : Rˣ)
    (hL : (L : R) = θ (Retraction.reducedRESAffineClass P)) :
    RingHom.ker (naturalQuotientMap θ m).rangeRestrict ≤ RingHom.ker (etaHm θ m L) := by
  intro x hx
  apply RingHom.mem_ker.mpr
  apply lemma_8_3_real θ m L hL x
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact congrArg Subtype.val (RingHom.mem_ker.mp hx)

end RealHmLocalized

/-- Remark 3.14.

The index `t` ranges over the monomial pieces paired with their lattice value tuples in
`termFinset`. Each monomial exponent is the rational coordinate of its corrected weight
multiplied by `-m`. -/
theorem remark_3_14_constant_exponents (m : ℕ+) {k : ℕ}
    (a : RVBoundedCharts.BoundedChart (P).BT k) (l : Γ)
    (hl : InLattice π m l) (ha : ∀ u ∈ a.toChart.domain, a.toChart.volume u = l)
    (D : WeightedMonomialDecomposition C (RealHm.promoteBounded C a).toChart)
    {t : RealHmFormula.TermIndex D}
    (ht : t ∈ RealHmFormula.termFinset D (RealHm.promoteBounded C a).domain_bounded m) :
    -(m : ℚ) * ratValue π (RealHmFormula.weight D t) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  let b := RealHm.promoteBounded C a
  obtain ⟨u, hu⟩ := RealHmFormula.valueFibre_nonempty D b.domain_bounded m ht
  obtain ⟨hu, huw⟩ := RealHmFormula.member_fibre D b.domain_bounded m ht u hu
  have hvol : InLattice π m (b.toChart.volume u) := (ha u hu.1).symm ▸ hl
  exact RealHmLocalized.integerExponent_of_inLattice m
    (huw ▸ RealHmLocalized.correctedWeight_inLattice b.toChart m hu hvol)

/-- Remark 3.14.

Here `InLattice` expresses `l ∈ m⁻¹ℤ` in the multiplicative value group. A real-definable
structural map sends lattice points to lattice points, so the corrected weights still lie on
the lattice and each term of the lattice-fibre formula has integral exponent. -/
theorem remark_3_14_constant_natural (m : ℕ+) {k : ℕ}
    (a : RVBoundedCharts.BoundedChart (P).BT k) (l : Γ)
    (hl : InLattice π m l) (ha : ∀ u ∈ a.toChart.domain, a.toChart.volume u = l) :
    RVBoundedRing.objectClass a ∈ naturalRing θ m := by
  change hm θ m (RVBoundedRing.objectClass a) ∈ PuiseuxPolynomial.laurentSubring R
  rw [hm_lattice_fibre_formula]
  apply Subring.sum_mem
  intro w hw
  set b := RealHm.promoteBounded C a
  obtain ⟨u, hu, huw⟩ := (RealLattice.mem_weights C b.toChart b.domain_bounded m w).mp hw
  have hvol : InLattice π m (b.toChart.volume u) := by
    change InLattice π m (a.toChart.volume u)
    rw [ha u hu.1]
    exact hl
  have hweight : InLattice π m w :=
    huw ▸ RealHmLocalized.correctedWeight_inLattice b.toChart m hu hvol
  obtain ⟨z, hz⟩ := RealHmLocalized.integerExponent_of_inLattice m hweight
  refine ⟨AddMonoidAlgebra.single z
    (θ (nativeRESChartClass (RealLattice.fibreChart C b.toChart b.domain_bounded m w))), ?_⟩
  rw [PuiseuxPolynomial.ofLaurent_single, hz]

/-- Remark 3.14.

The source form is constantly `v(t)^z` for an integer `z`. The same bounded RV chart
represents the integral at every positive index `m`. -/
theorem remark_3_14_integral_mem_natural_image {k : ℕ} (A : DiamondVFObject P k) (z : ℤ)
    (hA : ∀ p, gammaMapValue A.form p = π ^ z) :
    theorem_2_6_diamondIntegral P (diamondKVFClass P A) ∈
      (naturalRingAll θ).map (Ideal.Quotient.mk J) := by
  obtain ⟨a, ha, hq⟩ := remark_3_14_constant_lift A (π ^ z) hA
  refine ⟨RVBoundedRing.objectClass a, ?_, hq.symm⟩
  change RVBoundedRing.objectClass a ∈ ⨅ m : ℕ+, naturalRing θ m
  rw [Subring.mem_iInf]
  intro m
  exact remark_3_14_constant_natural θ m a (π ^ z) (RealHmLocalized.int_inLattice m z) ha

/-- Remark 3.14.

The evaluation descends to a ring homomorphism on the image of the `m`-th natural subring
in the quotient. Its affine-line unit is `L = θ([𝔸])`. -/
def remark_3_14_evaluation (m : ℕ+) (L : Rˣ) (hL : (L : R) = θ (Retraction.reducedRESAffineClass P)) :
    (RealHmLocalized.naturalQuotientMap θ m).range →+* R :=
  let q := RealHmLocalized.naturalQuotientMap θ m
  q.rangeRestrict.liftOfSurjective q.rangeRestrict_surjective
    ⟨etaHm θ m L, RealHmLocalized.naturalQuotient_ker_le θ m L hL⟩

/-- Remark 3.14.

For a constant integral-form object the value exists and is independent of the natural
representative of the integral. The first conjunct supplies a representative explicitly so
uniqueness does not rely on a vacuous condition. -/
theorem remark_3_14_wellDefined (m : ℕ+) (L : Rˣ)
    (hL : (L : R) = θ (Retraction.reducedRESAffineClass P)) {k : ℕ}
    (A : DiamondVFObject P k) (z : ℤ) (hA : ∀ p, gammaMapValue A.form p = π ^ z) :
    ∃! r : R,
      (∃ x : naturalRing θ m,
        Ideal.Quotient.mk J (x : MeasuredBoundedRVRing P) =
          theorem_2_6_diamondIntegral P (diamondKVFClass P A)) ∧
      ∀ x : naturalRing θ m,
        Ideal.Quotient.mk J (x : MeasuredBoundedRVRing P) =
          theorem_2_6_diamondIntegral P (diamondKVFClass P A) → etaHm θ m L x = r := by
  obtain ⟨a, ha, hq⟩ := remark_3_14_constant_lift A (π ^ z) hA
  let a₀ : naturalRing θ m := ⟨RVBoundedRing.objectClass a,
    remark_3_14_constant_natural θ m a (π ^ z) (RealHmLocalized.int_inLattice m z) ha⟩
  let q := RealHmLocalized.naturalQuotientMap θ m
  have h_eval (x : naturalRing θ m) :
      remark_3_14_evaluation θ m L hL (q.rangeRestrict x) = etaHm θ m L x :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  refine ⟨etaHm θ m L a₀, ⟨⟨a₀, hq.symm⟩, ?_⟩, fun r hr => (hr.2 a₀ hq.symm).symm⟩
  intro x hx
  have he : q.rangeRestrict x = q.rangeRestrict a₀ := Subtype.ext (hx.trans hq)
  rw [← h_eval x, he, h_eval a₀]

end MotivicMilnor.Section3
