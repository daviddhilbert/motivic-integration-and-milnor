import MilnorSection3.Zeta.RealHmLocalized
import MilnorSection3.Zeta.RealSignedTruncation
import MilnorSection3.Zeta.RealLift
import MilnorSection3.Zeta.RealTruncCompare
import MilnorSection3.Zeta.RealTruncScale
import MilnorSection3.Zeta.RealLiftEvaluation

/-!
# Section 3 · Evaluating the coefficient in Lemma 3.15

The affine localization of the reduced RES class is evaluated using the same
affine-line unit as the Laurent evaluation of the diamond integral.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 DiamondIntegral.Section4 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondLift
open DiamondIntegral.Section6.DiamondSurjectivity
open DiamondIntegral.Section7.ChartOfMeasured
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "π" => PuiseuxValues.uniformizerValue C

variable {R : Type*} [CommRing R] (θ : ReducedRESRing P →+* R) (L : Rˣ)
  (hL : (L : R) = θ (Retraction.reducedRESAffineClass P))

/-- Extension of an arbitrary coefficient ring homomorphism `θ : ReducedRESRing P →+* R` to the
affine-line localization `ReducedRESAffineLoc P`, defined whenever `θ([𝔸])` equals the given
unit `L : Rˣ`. -/
def thetaLocalization : ReducedRESAffineLoc P →+* R :=
  IsLocalization.Away.lift (Retraction.reducedRESAffineClass P)
    (show IsUnit (θ (Retraction.reducedRESAffineClass P)) from hL ▸ L.isUnit)

namespace RealLemma315

theorem thetaLocalization_class (x : ReducedRESRing P) :
    thetaLocalization θ L hL (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x) = θ x :=
  IsLocalization.Away.lift_eq _ _ _

theorem thetaLocalization_affineInv :
    thetaLocalization θ L hL (Retraction.reducedRESAffineInv P) = ((L⁻¹ : Rˣ) : R) := by
  let f := thetaLocalization θ L hL
  have h := congrArg f (Retraction.reducedRESAffineClass_mul_inv P)
  rw [map_mul, map_one, thetaLocalization_class, ← hL] at h
  calc
    f (Retraction.reducedRESAffineInv P) =
        ((L⁻¹ : Rˣ) : R) * ((L : R) * f (Retraction.reducedRESAffineInv P)) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ((L⁻¹ : Rˣ) : R) := by rw [h, mul_one]

/-- The left-hand side of Lemma 3.15, defined on a VF object with constant zero form. -/
def integralAtZero (m : ℕ+) {n : ℕ} (A : DiamondVFObject P n)
    (hA : ∀ a, gammaMapValue A.form a = 1) : R :=
  remark_3_14_evaluation θ m L hL
    ⟨theorem_2_6_diamondIntegral P (diamondKVFClass P A), by
      obtain ⟨a, ha, hq⟩ := remark_3_14_constant_lift A 1 hA
      have hnat := remark_3_14_constant_natural θ m a 1 (inLattice_one π m) ha
      exact ⟨⟨RVBoundedRing.objectClass a, hnat⟩, hq.symm⟩⟩

/-- The same evaluation can use any representative in the natural subring. -/
theorem integralAtZero_rep (m : ℕ+) {n : ℕ} (A : DiamondVFObject P n)
    (hA : ∀ a, gammaMapValue A.form a = 1) (x : naturalRing θ m)
    (hx : Ideal.Quotient.mk (relativeAnnularIdeal P) (x : MeasuredBoundedRVRing P) =
      theorem_2_6_diamondIntegral P (diamondKVFClass P A)) :
    integralAtZero θ L hL m A hA = etaHm θ m L x := by
  let q := RealHmLocalized.naturalQuotientMap θ m
  have hmem : theorem_2_6_diamondIntegral P (diamondKVFClass P A) ∈ q.range := ⟨x, hx⟩
  have he : (⟨theorem_2_6_diamondIntegral P (diamondKVFClass P A), hmem⟩ : q.range) =
      q.rangeRestrict x := Subtype.ext hx.symm
  unfold integralAtZero
  rw [he]
  exact RingHom.liftOfSurjective_comp_apply _ _ _ _

/-- The proper invariant object attached to an integral set with lattice cutoff. -/
def zeroFormAtCutoff {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) RealTruncation.realParameters)
    (hO : RealTruncBounds.Integral C A.carrier)
    (hi : AmbInvariant C (RealTruncBounds.signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier)
    (hfin : ∀ x : Fin n → VF (C).N, {u | (x, u) ∈ A.carrier}.Finite) :
    DiamondVFObject P n :=
  RealLift.zeroFormObject A (RealLift.properInvariant_of_cutoff A m _
    (fun i => inLattice_qpow π (b i) m.ne_zero) hO hRV
    ((RealTruncBounds.ambInvariant_iff_alphaInvariant C).mp hi)) hfin

private theorem cancel_inverse_power (k : ℕ) {x y : R}
    (h : x * ((L⁻¹ : Rˣ) : R) ^ k = y * ((L⁻¹ : Rˣ) : R) ^ k) : x = y := by
  have he : (((L⁻¹ : Rˣ) : R) ^ k) * ((L : R) ^ k) = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  have h' := congrArg (fun r : R => r * (L : R) ^ k) h
  show x = y
  simpa only [mul_assoc, he, mul_one] using h'

private theorem compare_scaled {n l k : ℕ} (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) RealTruncation.realParameters)
    (B : DefSet (rawMixedSpace (M := (C).N) n k) RealTruncation.realParameters)
    (hB : ProperInvariant RealTruncation.realParameters B.carrier)
    (hRA : RVSupportDoublyBounded A.carrier)
    (hI : RationalIntegral m (mixedSet (RealTruncation.trace A)))
    (hA : Invariant m b (mixedSet (RealTruncation.trace A)))
    (hchain : RealTruncCompare.EventualEq m A B) (r : R)
    (hEval : ∃ N M : ℕ, ∀ t ≥ N, ∀ c : Fin n → ℕ,
      (∀ i, M + (m : ℕ) * t ≤ c i) →
      ∀ hc : Invariant m c (mixedSet (RealTruncation.trace (RealTruncBounds.scaleDefSet C t B))),
      thetaLocalization θ L hL (normalizedTruncClass m c (RealTruncBounds.scaleDefSet C t B) hc
        (RealTruncBounds.scaleDefSet_rvBounded C t B hB.rvBounded)) =
        r * ((L⁻¹ : Rˣ) : R) ^ (n * ((m : ℕ) * t))) :
    r = thetaLocalization θ L hL (normalizedTruncClass m b A hA hRA) := by
  let _ := (P).valued
  obtain ⟨N₁, hN₁⟩ := hchain
  obtain ⟨N₂, M, hN₂⟩ := hEval
  let t := max N₁ N₂
  let B' := RealTruncChain.complexSet C B
  have gB := good_of_proper C m (P).G (P).hv B'
    (hB.base_mono (RealTruncChain.real_subset_complex C))
  obtain ⟨c, hc, hiB⟩ := invariant_of_good C m gB t (fun _ => M + (m : ℕ) * t)
  have hB' : Invariant m c (mixedSet (RealTruncation.trace (RealTruncBounds.scaleDefSet C t B))) :=
    (RealTruncBounds.scaleDefSet_trace C t B).symm ▸ hiB
  have hA' : Invariant m (bL m b t)
      (mixedSet (RealTruncation.trace (RealTruncBounds.scaleDefSet C t A))) :=
    (RealTruncBounds.scaleDefSet_trace C t A).symm ▸ invariant_scale m b t hA
  have hRA' := RealTruncBounds.scaleDefSet_rvBounded C t A hRA
  have hRB' := RealTruncBounds.scaleDefSet_rvBounded C t B hB.rvBounded
  have hScale := RealTruncScale.scale_compare m b t A hI hA hA' hRA hRA'
  have hCompare := hN₁ t (le_max_left _ _) (bL m b t) c hA' hB' hRA' hRB'
  have hRight := hN₂ t (le_max_right _ _) c hc hB'
  have hLeft := congrArg (thetaLocalization θ L hL) (hCompare.symm.trans hScale)
  rw [map_mul, map_pow, thetaLocalization_affineInv, hRight] at hLeft
  exact cancel_inverse_power L _ hLeft

end RealLemma315

open RealLemma315

/-- Lemma 3.15.

The coefficients are evaluated by an arbitrary `θ : !K RES →+* R` whose affine-line
class is the unit `L`, and `thetaLocalization` extends it to the right-hand side. The
vector `b` consists of the signed numerators `b_i = m β_i`. Properness is expressed
by integrality of the VF coordinates and double boundedness of the RV labels. The
constant volume `0` is represented by `1` in the multiplicative value group. -/
theorem lemma_3_15 {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) RealTruncation.realParameters)
    (hO : RealTruncBounds.Integral C A.carrier)
    (hi : AmbInvariant C (RealTruncBounds.signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier)
    (hfin : ∀ x : Fin n → VF (C).N, {u | (x, u) ∈ A.carrier}.Finite) :
    integralAtZero θ L hL m (zeroFormAtCutoff m b A hO hi hRV hfin) (fun _ => rfl) =
      thetaLocalization θ L hL (Atilde m A hO hRV ⟨b, hi⟩) := by
  let _ := (P).valued
  let A₀ := zeroFormAtCutoff m b A hO hi hRV hfin
  have hA₀ : ∀ a, gammaMapValue A₀.form a = 1 := fun _ => rfl
  obtain ⟨ω, D, hω, hU, hform, hP, _⟩ := exists_specialCovariantLift A₀ hA₀
  let U := liftDataObject D
  let x := RealLiftEvaluation.liftNatural θ m U hU hform
  have hq : Ideal.Quotient.mk (relativeAnnularIdeal P) (x : MeasuredBoundedRVRing P) =
      theorem_2_6_diamondIntegral P (diamondKVFClass P A₀) :=
    (RealLift.integral_lift P A₀ hω D).symm
  have hchain : RealTruncCompare.EventualEq m A (rvLift U.object) :=
    RealTruncCompare.chain_compare m A (rvLift U.object) D.map D.special
  have he := RealLiftEvaluation.lift_evaluation θ (thetaLocalization θ L hL) L
    (thetaLocalization_class θ L hL) hL (thetaLocalization_affineInv θ L hL) U hU hform m
  change integralAtZero θ L hL m A₀ hA₀ = _
  rw [integralAtZero_rep θ L hL m A₀ hA₀ x hq,
    Atilde_eq_normalizedTruncClass m b A hO hRV _ hi, RealSignedTruncation.signed_eq_clamped]
  exact compare_scaled θ L hL m (fun i => (b i).toNat) A (rvLift U.object) hP hRV
    (RealTruncBounds.rationalIntegral_zero C m A hO)
    (RealSignedTruncation.invariant m b A hO hi) hchain (etaHm θ m L x) he

end MotivicMilnor.Section3
