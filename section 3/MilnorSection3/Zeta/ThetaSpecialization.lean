import MilnorSection3.Zeta.ThetaLocalization
import MilnorSection3.Zeta.RealLemma315

/-!
# Section 3 · Counting and Laurent evaluation with Θ

The realization of reduced RES classes gives `h_m` coefficients in the equivariant variety
ring with the affine line inverted. Integer exponents allow Laurent evaluation at the affine
line. The evaluation descends to the image of the natural subring in the annular quotient,
where Lemma 3.15 identifies it with the realization of the normalized truncation class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open LaurentPolynomial
open SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section6
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "C₀" => DiamondIntegral.Section8.Closed.ambient
local notation "π" => uniformizerValue C₀
local notation "Γ" => Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)
local notation "J" => relativeAnnularIdeal P
local notation "ι" => algebraMap DihedralVariety.K DihedralAffineLocalization

/-- Equation (3.10). Laurent evaluation `η` sends `T` to the class of the affine line,
which is a unit in the localized equivariant variety ring. -/
abbrev etaTheta : DihedralAffineLocalization[T;T⁻¹] →+* DihedralAffineLocalization :=
  eta dihedralAffineUnit

/-- Equation (3.10) on the Laurent variable, with the affine-line class mapped into the
localization. -/
theorem etaTheta_T : etaTheta (LaurentPolynomial.T 1) = ι dihedralAffineClass := by
  rw [etaTheta, eta_T thetaToDihedralLocalization dihedralAffineUnit dihedralAffineUnit_eq]
  exact dihedralAffineUnit_eq.symm.trans dihedralAffineUnit_val

/-- Section 3.3. The counting homomorphism `h_m` sends a doubly bounded measured RV class to a
Puiseux polynomial whose coefficients are realized by `Θ` and then localized. -/
abbrev hmTheta (m : ℕ+) : MeasuredBoundedRVRing P →+* PuiseuxPolynomial DihedralAffineLocalization :=
  hm thetaToDihedralLocalization m

set_option maxHeartbeats 1000000 in
/-- Equation (3.11). Each monomial piece contributes `Θ([V_i])[𝔾_m]^ℓᵢ`, multiplied by the sum
of monomials over its lattice value tuples. The two indices track the weight partition and
the monomial decomposition of a part. The torus has trivial rotations, and the multiplicative
value group is converted to rational exponents using `v(t)` as a uniformizer. -/
theorem formula_3_11_Theta (m : ℕ+) {k : ℕ} (U : RVBoundedCharts.BoundedChart (P).BT k)
    (D : WeightedMonomialDecomposition C₀ (RealHm.promoteBounded C₀ U).toChart) :
    hmTheta m (RVBoundedRing.objectClass U) =
      ∑ j, ∑ i, AddMonoidAlgebra.single 0
          (ι (Theta (Retraction.resToReducedRES P
              (Section3RESClassCuts.ordinaryClass ((D.decompositions j).pieces i).residueRESObject)) *
            DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine 0) ^
              ((D.decompositions j).pieces i).freeDim)) *
        ∑ γ ∈ RealHmFormula.valueFinset D ⟨j, i⟩ (RealHm.promoteBounded C₀ U).domain_bounded m,
          AddMonoidAlgebra.single (-(m : ℚ) * ratValue π (D.sigma j i γ))
            (1 : DihedralAffineLocalization) := by
  rw [hmTheta, formula_3_11 thetaToDihedralLocalization m U D]
  simp only [thetaToDihedralLocalization, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, Theta_reducedRESTorusClass.1, map_mul, map_pow]

/-- Section 3.3, using Forey–Yin, Lemma 8.2. The decomposition-free formula groups the
lattice points by their corrected weight `w`. The coefficient is the localized realization of
the RES fibre `U_w^(m)`, and its exponent is `-m` times the rational coordinate of `w`. -/
theorem hmTheta_lattice_fibre_formula (m : ℕ+) {k : ℕ} (U : RVBoundedCharts.BoundedChart (P).BT k) :
    let U' := RealHm.promoteBounded C₀ U
    hmTheta m (RVBoundedRing.objectClass U) =
      ∑ w ∈ RealLattice.weights C₀ U'.toChart U'.domain_bounded m,
        AddMonoidAlgebra.single (-(m : ℚ) * ratValue π w)
          (ι (Theta (nativeRESChartClass (RealLattice.fibreChart C₀ U'.toChart U'.domain_bounded m w)))) :=
  hm_lattice_fibre_formula thetaToDihedralLocalization m U

/-- Section 3.3. The `m`-th natural subring is the preimage under `h_m` of the Laurent subring
of the Puiseux polynomial ring. -/
abbrev naturalRingTheta (m : ℕ+) : Subring (MeasuredBoundedRVRing P) :=
  naturalRing thetaToDihedralLocalization m

/-- Section 3.3. The composite `η ∘ h_m` evaluates the integer-exponent polynomial of every
class in the `m`-th natural subring. -/
abbrev etaHmTheta (m : ℕ+) : naturalRingTheta m →+* DihedralAffineLocalization :=
  etaHm thetaToDihedralLocalization m dihedralAffineUnit

/-- Section 3.3, using Forey–Yin, Lemma 8.3. The evaluation `η ∘ h_m` kills the intersection
of the annular ideal `J_var` with the `m`-th natural subring. -/
theorem etaHmTheta_eq_zero_of_mem_annular (m : ℕ+) (x : naturalRingTheta m)
    (hx : (x : MeasuredBoundedRVRing P) ∈ J) : etaHmTheta m x = 0 :=
  lemma_8_3_real thetaToDihedralLocalization m dihedralAffineUnit dihedralAffineUnit_eq x hx

/-- Remark 3.14. The natural subring without an index is the intersection over all
positive integers `m`. -/
abbrev naturalRingAllTheta : Subring (MeasuredBoundedRVRing P) :=
  naturalRingAll thetaToDihedralLocalization

/-- Remark 3.14. If a measured RV chart has constant form in the `m`-lattice, its class is in
the `m`-th natural subring. The integrality of each exponent is independent of `Θ` and is
proved by `remark_3_14_constant_exponents`. -/
theorem remark_3_14_constant_naturalTheta (m : ℕ+) {k : ℕ}
    (U : RVBoundedCharts.BoundedChart (P).BT k) (l : Γ)
    (hl : InLattice π m l) (hU : ∀ u ∈ U.toChart.domain, U.toChart.volume u = l) :
    RVBoundedRing.objectClass U ∈ naturalRingTheta m :=
  remark_3_14_constant_natural thetaToDihedralLocalization m U l hl hU

/-- Remark 3.14. The diamond integral of a constant integral-form object lies in the
image of the common natural subring in the quotient by `J_var`. The constant integer `z`
is encoded by the multiplicative form `v(t)^z`. -/
theorem remark_3_14_integral_mem_natural_imageTheta {k : ℕ} (A : DiamondVFObject P k) (z : ℤ)
    (hA : ∀ p, gammaMapValue A.form p = π ^ z) :
    theorem_2_6_diamondIntegral P (diamondKVFClass P A) ∈
      naturalRingAllTheta.map (Ideal.Quotient.mk J) :=
  remark_3_14_integral_mem_natural_image thetaToDihedralLocalization A z hA

/-- Remark 3.14. Laurent evaluation after counting factors through the image of the
`m`-th natural subring in the annular quotient. -/
abbrev remark_3_14_evaluationTheta (m : ℕ+) :
    (RealHmLocalized.naturalQuotientMap thetaToDihedralLocalization m).range →+*
      DihedralAffineLocalization :=
  remark_3_14_evaluation thetaToDihedralLocalization m dihedralAffineUnit dihedralAffineUnit_eq

/-- Remark 3.14. For a constant integral-form object, the diamond integral has a natural
representative, and all such representatives give the same localized equivariant class
under `η ∘ h_m`. -/
theorem remark_3_14_wellDefinedTheta (m : ℕ+) {k : ℕ} (A : DiamondVFObject P k) (z : ℤ)
    (hA : ∀ p, gammaMapValue A.form p = π ^ z) :
    ∃! r : DihedralAffineLocalization,
      (∃ x : naturalRingTheta m,
        Ideal.Quotient.mk J (x : MeasuredBoundedRVRing P) =
          theorem_2_6_diamondIntegral P (diamondKVFClass P A)) ∧
      ∀ x : naturalRingTheta m,
        Ideal.Quotient.mk J (x : MeasuredBoundedRVRing P) =
          theorem_2_6_diamondIntegral P (diamondKVFClass P A) → etaHmTheta m x = r :=
  remark_3_14_wellDefined thetaToDihedralLocalization m dihedralAffineUnit dihedralAffineUnit_eq A z hA

/-- Remark 3.14, zero-form case. This is the value of `η ∘ h_m ∘ ∫^◇` on a measured
VF object of constant form zero, represented by `1` in the multiplicative value group. -/
abbrev integralAtZeroTheta (m : ℕ+) {n : ℕ} (A : DiamondVFObject P n)
    (hA : ∀ a, gammaMapValue A.form a = 1) : DihedralAffineLocalization :=
  RealLemma315.integralAtZero thetaToDihedralLocalization dihedralAffineUnit dihedralAffineUnit_eq m A hA

/-- On a natural representative of the integral, the zero-form evaluation of
Remark 3.14 is `η ∘ h_m` applied to that representative. -/
theorem integralAtZeroTheta_eq_etaHmTheta (m : ℕ+) {n : ℕ} (A : DiamondVFObject P n)
    (hA : ∀ a, gammaMapValue A.form a = 1) (x : naturalRingTheta m)
    (hx : Ideal.Quotient.mk J (x : MeasuredBoundedRVRing P) =
      theorem_2_6_diamondIntegral P (diamondKVFClass P A)) :
    integralAtZeroTheta m A hA = etaHmTheta m x :=
  RealLemma315.integralAtZero_rep thetaToDihedralLocalization dihedralAffineUnit
    dihedralAffineUnit_eq m A hA x hx

/-- Lemma 3.15. On a zero-form object, Laurent evaluation of the `m`-th count of the diamond
integral is the image under localized `Θ` of the normalized truncation class. The integral
coordinates, invariant cutoff with numerators `b_i = m β_i`, and doubly bounded labels give
the proper set in the paper, and `hfin` expresses finite fibres of its VF projection. -/
theorem lemma_3_15_Theta {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C₀).N) n l) RealTruncation.realParameters)
    (hO : RealTruncBounds.Integral C₀ A.carrier)
    (hi : AmbInvariant C₀ (RealTruncBounds.signedRadius C₀ m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier)
    (hfin : ∀ x : Fin n → VF (C₀).N, {u | (x, u) ∈ A.carrier}.Finite) :
    integralAtZeroTheta m (RealLemma315.zeroFormAtCutoff m b A hO hi hRV hfin) (fun _ => rfl) =
      localizedTheta (Atilde m A hO hRV ⟨b, hi⟩) := by
  exact (lemma_3_15 thetaToDihedralLocalization dihedralAffineUnit dihedralAffineUnit_eq
    m b A hO hi hRV hfin).trans
    (DFunLike.congr_fun ThetaLocalization.thetaLocalization_eq_localizedTheta _)

/-- The paragraph following Lemma 3.15. Localized `Ξ` takes the equivariant truncation
identity to an equality of classes of real varieties with the affine line inverted. -/
theorem lemma_3_15_Theta_Xi {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C₀).N) n l) RealTruncation.realParameters)
    (hO : RealTruncBounds.Integral C₀ A.carrier)
    (hi : AmbInvariant C₀ (RealTruncBounds.signedRadius C₀ m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier)
    (hfin : ∀ x : Fin n → VF (C₀).N, {u | (x, u) ∈ A.carrier}.Finite) :
    localizedXi
        (integralAtZeroTheta m (RealLemma315.zeroFormAtCutoff m b A hO hi hRV hfin) (fun _ => rfl)) =
      localizedXi (localizedTheta (Atilde m A hO hRV ⟨b, hi⟩)) :=
  congrArg localizedXi (lemma_3_15_Theta m b A hO hi hRV hfin)

end MotivicMilnor.Section3
