import MilnorSection3.Zeta.RealLiftCoefficient

/-!
# Section 3 · The normalized class of a real RV lift

The count of free coefficients in each lattice piece cancels the normalized cutoff
power. The remaining exponent is the negative structural value of the piece and
the common correction for the scale of the VF coordinates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section4 RVMeasuredCharts
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section7.ChartOfMeasured
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealLiftEvaluation

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround

private abbrev ground : Set (C).N := (P).S

open RealLiftPresentation RealLiftCoefficient

variable {R : Type*} [CommRing R] (θ : ReducedRESRing P →+* R)

/-- The real bounded RV chart of the lift, with its class in the natural subring. -/
def liftNatural (m : ℕ+) {n : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (M := (C).N) ground n)
    (hU : U.doublyBounded) (hform : ∀ u, gammaMapValue U.form u = 1) :
    naturalRing θ m :=
  ⟨RVBoundedRing.objectClass (objOf (P).hc (P).S U hU),
    remark_3_14_constant_natural θ m _ 1 (inLattice_one (uniformizerValue C) m)
      (chart_form U hU hform)⟩

private theorem unit_exponents (a : Rˣ) (N B D : ℕ) (e : ℤ)
    (h : (N : ℤ) - B = e - D) :
    (a : R) ^ N * ((a⁻¹ : Rˣ) : R) ^ B =
      ((a ^ e : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) ^ D := by
  have hN : (a : R) ^ N = ((a ^ (N : ℤ) : Rˣ) : R) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have hneg (k : ℕ) : ((a⁻¹ : Rˣ) : R) ^ k = ((a ^ (-(k : ℤ)) : Rˣ) : R) := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, inv_pow]
  rw [hN, hneg B, hneg D, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    ← sub_eq_add_neg, ← sub_eq_add_neg, h]

/-- The normalized truncation of a scaled real RV lift computes its Laurent evaluation,
with the affine power accounting for the common shift of the VF coordinates. -/
theorem lift_evaluation (φ : ReducedRESAffineLoc P →+* R) (Lunit : Rˣ)
    (hφ : ∀ x : ReducedRESRing P, φ (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x) = θ x)
    (hL : (Lunit : R) = θ (Retraction.reducedRESAffineClass P))
    (hInv : φ (Retraction.reducedRESAffineInv P) = ((Lunit⁻¹ : Rˣ) : R))
    {n : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (M := (C).N) ground n) (hU : U.doublyBounded)
    (hform : ∀ u, gammaMapValue U.form u = 1) (m : ℕ+) :
    ∃ L₀ b₀ : ℕ, ∀ L, L₀ ≤ L → ∀ b : Fin n → ℕ, (∀ i, b₀ + (m : ℕ) * L ≤ b i) →
      ∀ hi : Invariant m b (mixedSet (RealTruncation.trace (scaled U L))),
        φ (normalizedTruncClass m b (scaled U L) hi (scaled_rvBounded U hU L)) =
          etaHm θ m Lunit (liftNatural θ m U hU hform) *
            ((Lunit⁻¹ : Rˣ) : R) ^ (n * ((m : ℕ) * L)) := by
  obtain ⟨N, hZ⟩ := RealLiftCount.structural_patterns (realChart U hU).toChart m
    (chart_structural_bounded U hU)
  let Z : Finset (Fin n → ℤ) :=
    patternBox (-((m : ℕ) : ℤ) * N) (((m : ℕ) : ℤ) * N)
  refine ⟨N, (m : ℕ) * N, fun L hL₀ b hb hi => ?_⟩
  have hbox (z : Fin n → ℤ) (hz : z ∈ Z) (i : Fin n) :
      -((m : ℕ) : ℤ) * N ≤ z i ∧ z i ≤ ((m : ℕ) : ℤ) * N :=
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
  have hz0 : ∀ z ∈ Z, ∀ i, 0 ≤ z i + (m : ℕ) * L := by
    intro z hz i
    have hNL : ((m : ℕ) : ℤ) * N ≤ ((m : ℕ) : ℤ) * L :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hL₀) (by positivity)
    have h := (hbox z hz i).1
    rw [neg_mul] at h
    linarith
  have hzb : ∀ z ∈ Z, ∀ i, lead m L z i ≤ b i := by
    intro z hz i
    have hbi : ((m : ℕ) : ℤ) * N + ((m : ℕ) : ℤ) * L ≤ b i := by
      exact_mod_cast hb i
    have hzi := (hbox z hz i).2
    have h := hz0 z hz i
    have he : ((lead m L z i : ℕ) : ℤ) = z i + (m : ℕ) * L := Int.toNat_of_nonneg h
    exact_mod_cast (show ((lead m L z i : ℕ) : ℤ) ≤ b i from by rw [he]; linarith)
  have hraw := reduced_lift_class U hU m L b hi hform Z hZ hz0 hzb
  have hcount := RealLiftCount.etaHm_structuralFibre_sum θ m Lunit (objOf (P).hc (P).S U hU)
    (chart_form U hU hform) Z hZ (liftNatural θ m U hU hform).property
  change etaHm θ m Lunit (liftNatural θ m U hU hform) = _ at hcount
  rw [normalizedTruncClass, hraw, map_mul, hφ, map_pow, hInv, hcount]
  simp only [map_sum, map_mul, map_pow, ← hL, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z hz => ?_
  rw [reduced_piece U hU m w z, mul_assoc, unit_exponents Lunit _ _ _ _
    (Truncation.exponent_eq m L b z (hz0 z hz) (hzb z hz)), ← mul_assoc]

end MotivicMilnor.Section3.RealLiftEvaluation
