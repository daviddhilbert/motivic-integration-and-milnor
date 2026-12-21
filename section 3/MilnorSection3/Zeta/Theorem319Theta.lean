import MilnorSection3.Zeta.ThetaSpecialization
import MilnorSection3.Zeta.MilnorClassComparison

/-!
# Section 3.4 · The real motivic zeta function and its limit

The positive zeta function is obtained by evaluating the diamond integral with the localized
`Θ` and then applying `Ξ` coefficientwise. Its dagger fraction has a finite limit at infinity.
The negative of that limit is the image of the real motivic volume in the localized ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open DiamondIntegral.Section4 DiamondIntegral.Section6
open SpecialTransformations.Section3
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "C₀" => DiamondIntegral.Section8.Closed.ambient
local notation "J" => relativeAnnularIdeal P

/-- Equation (3.13): the positive zeta function of the Milnor fiber in an étale chart is the
coefficientwise image under the localized `Ξ` of the series computed with `Θ`. The sum over
positive integers is encoded as a formal power series. -/
def positiveZetaTheta (C : GermChart) (hC : C.EtaleAtOrigin) : PowerSeries RealAffineLocalization :=
  PowerSeries.map localizedXi
    (positiveZeta thetaToDihedralLocalization dihedralAffineUnit dihedralAffineUnit_eq C hC)

/-- Equation (3.13): the positive zeta series starts in positive degree. -/
@[simp] theorem positiveZetaTheta_coeff_zero (C : GermChart) (hC : C.EtaleAtOrigin) :
    PowerSeries.coeff 0 (positiveZetaTheta C hC) = 0 := by
  rw [positiveZetaTheta, PowerSeries.coeff_map, positiveZeta_coeff_zero, map_zero]

/-- Equation (3.13): the coefficient of `T^m` is the localized real image of the evaluation of
the diamond integral of the Milnor fiber, namely `(Ξ ∘ η ∘ h_m ∘ ∫^◇)([𝒳])`. -/
theorem positiveZetaTheta_coeff_pos (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (positiveZetaTheta C hC) =
      localizedXi (integralAtZeroTheta m (milnorVFObject C₀ C hC)
        (milnorVFObject_form_eq_one C₀ C hC)) := by
  rw [positiveZetaTheta, PowerSeries.coeff_map, positiveZeta_coeff_pos]
  rfl

/-- Equation (3.13): applying the localized `Ξ` coefficientwise gives the same zeta series as
using `Ξ ∘ Θ` as the coefficient map from the start. -/
theorem positiveZetaTheta_eq_specialization (C : GermChart) (hC : C.EtaleAtOrigin) :
    positiveZetaTheta C hC =
      positiveZeta thetaToRealLocalization realAffineUnit realAffineUnit_eq C hC := by
  have specialize (L : RealAffineLocalizationˣ)
      (hL : (L : RealAffineLocalization) =
        thetaToRealLocalization (Retraction.reducedRESAffineClass P))
      (hmap : Units.map localizedXi.toMonoidHom dihedralAffineUnit = L) :
      positiveZetaTheta C hC = positiveZeta thetaToRealLocalization L hL C hC := by
    subst L
    exact positiveZeta_map thetaToDihedralLocalization localizedXi dihedralAffineUnit
      dihedralAffineUnit_eq C hC
  exact specialize realAffineUnit realAffineUnit_eq localizedXi_dihedralAffineUnit

namespace Theorem319Theta

private theorem xi_affine_unit :
    localizedXi (dihedralAffineUnit : DihedralAffineLocalization) =
      (realAffineUnit : RealAffineLocalization) :=
  congrArg (fun u : RealAffineLocalizationˣ => (u : RealAffineLocalization))
    localizedXi_dihedralAffineUnit

private theorem quotient_coeff (m : ℕ+) (x : naturalRingTheta m)
    {q : MeasuredBoundedRVRing P ⧸ J}
    (hx : Ideal.Quotient.mk J (x : MeasuredBoundedRVRing P) = q) :
    PowerSeries.coeff (m : ℕ)
      (realZetaQuotient thetaToDihedralLocalization dihedralAffineUnit dihedralAffineUnit_eq q) =
      etaHmTheta m x := by
  rw [← hx, RealZeta.quotient_mk, RealZeta.coeff_pos]
  rfl

end Theorem319Theta

/-- The RV series in the proof of Theorem 3.19 can be computed using `Θ` and then applying `Ξ`
to its coefficients, or using `Ξ ∘ Θ` directly. The integer-part extension makes this an
identity on the whole bounded RV ring, including the natural subring used in the paper. -/
theorem realZetaTheta_eq_specialization (x : MeasuredBoundedRVRing P) :
    PowerSeries.map localizedXi (realZeta thetaToDihedralLocalization dihedralAffineUnit x) =
      realZeta thetaToRealLocalization realAffineUnit x :=
  realZeta_map thetaToDihedralLocalization dihedralAffineUnit realAffineUnit localizedXi
    Theorem319Theta.xi_affine_unit x

/-- Equation (3.13) on a diamond VF object. The series is formed on its diamond integral in the
annular quotient and then mapped by `Ξ`. On zero-form objects its positive coefficients are the
evaluations of Remark 3.14. -/
def positiveZetaVFTheta {d : ℕ} (A : DiamondVFObject P d) : PowerSeries RealAffineLocalization :=
  PowerSeries.map localizedXi
    (realZetaQuotient thetaToDihedralLocalization dihedralAffineUnit dihedralAffineUnit_eq
      (theorem_2_6_diamondIntegral P (diamondKVFClass P A)))

/-- The coefficient change in the proof of Theorem 3.19 descends to the annular quotient.
Computing the VF series with `Ξ ∘ Θ` agrees with applying `Ξ` after the series with `Θ`. -/
theorem positiveZetaVFTheta_eq_specialization {d : ℕ} (A : DiamondVFObject P d) :
    positiveZetaVFTheta A = realZetaQuotient thetaToRealLocalization realAffineUnit realAffineUnit_eq
      (theorem_2_6_diamondIntegral P (diamondKVFClass P A)) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (theorem_2_6_diamondIntegral P (diamondKVFClass P A))
  rw [positiveZetaVFTheta, ← hx, RealZeta.quotient_mk, RealZeta.quotient_mk]
  exact realZetaTheta_eq_specialization x

namespace Theorem319Theta

@[simp] private theorem vf_coeff_zero {d : ℕ} (A : DiamondVFObject P d) :
    PowerSeries.coeff 0 (positiveZetaVFTheta A) = 0 := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (theorem_2_6_diamondIntegral P (diamondKVFClass P A))
  rw [positiveZetaVFTheta, PowerSeries.coeff_map, ← hx, RealZeta.quotient_mk,
    RealZeta.coeff_zero, map_zero]

end Theorem319Theta

/-- Equation (3.13) for a zero-form diamond VF object. The form is written as `1` in the
multiplicative value group. The coefficient is `(Ξ ∘ η ∘ h_m ∘ ∫^◇)([A])`. -/
theorem positiveZetaVFTheta_coeff_pos {d : ℕ} (A : DiamondVFObject P d)
    (hA : ∀ p, gammaMapValue A.form p = 1) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (positiveZetaVFTheta A) =
      localizedXi (integralAtZeroTheta m A hA) := by
  obtain ⟨x, hx, hq⟩ := remark_3_14_integral_mem_natural_image thetaToDihedralLocalization A 0
    (by simpa only [zpow_zero] using hA)
  let y : naturalRingTheta m := ⟨x, (Subring.mem_iInf.mp hx) m⟩
  rw [positiveZetaVFTheta, PowerSeries.coeff_map, Theorem319Theta.quotient_coeff m y hq,
    integralAtZeroTheta_eq_etaHmTheta m A hA y hq]

/-- Notation 3.18: the dagger localization of `K RVar[[𝔸]⁻¹][T]` at the products of
`1 − [𝔸]^a T^b`, for integral `a` and positive integral `b`. -/
abbrev RealZetaDaggerRing := DaggerRing realAffineUnit

/-- In the proof of Theorem 3.19, the localized `Ξ` induces a map on dagger fractions with a
finite limit at infinity. The source uses the same family of denominators with the dihedral
affine-line class. -/
def localizedXiDaggerFinite : DaggerFinite dihedralAffineUnit →+* DaggerFinite realAffineUnit :=
  daggerFiniteMap dihedralAffineUnit realAffineUnit localizedXi Theorem319Theta.xi_affine_unit

/-- In the proof of Theorem 3.19, the localized `Ξ` acts termwise on the expansions of dagger
fractions with finite limits. -/
theorem localizedXiDaggerFinite_expansion (z : DaggerFinite dihedralAffineUnit) :
    daggerExpansion realAffineUnit (localizedXiDaggerFinite z) =
      PowerSeries.map localizedXi (daggerExpansion dihedralAffineUnit z) :=
  DFunLike.congr_fun
    (daggerExpansion_map dihedralAffineUnit realAffineUnit localizedXi
      Theorem319Theta.xi_affine_unit) z.val

/-- In the proof of Theorem 3.19, passing to real classes commutes with the limit used in
equation (3.15). -/
theorem localizedXiDaggerFinite_limit (z : DaggerFinite dihedralAffineUnit) :
    limitAtInfinity realAffineUnit (localizedXiDaggerFinite z) =
      localizedXi (limitAtInfinity dihedralAffineUnit z) :=
  DFunLike.congr_fun
    (limitAtInfinity_map dihedralAffineUnit realAffineUnit localizedXi
      Theorem319Theta.xi_affine_unit) z

/-- Theorem 3.19 and equation (3.16) for any zero-form diamond VF object. A dagger fraction
with finite limit expands to the zeta series, and minus its limit is
`(Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇)([A])` in `K RVar[[𝔸]⁻¹]`. Zero form is encoded by the constant `1`. -/
theorem theorem_3_19_Theta_vf {d : ℕ} (A : DiamondVFObject P d)
    (hA : ∀ p, gammaMapValue A.form p = 1) :
    ∃ z : DaggerFinite realAffineUnit,
      daggerExpansion realAffineUnit z = positiveZetaVFTheta A ∧
      -limitAtInfinity realAffineUnit z = localizedXi (thetaToDihedralLocalization
        (RealTheorem319.eulerOnQuotient (theorem_2_6_diamondIntegral P (diamondKVFClass P A)))) := by
  obtain ⟨z, hz, hlim⟩ := theorem_3_19_vf thetaToDihedralLocalization dihedralAffineUnit
    dihedralAffineUnit_eq A hA
  refine ⟨localizedXiDaggerFinite z, ?_, ?_⟩
  · rw [localizedXiDaggerFinite_expansion, hz]
    rfl
  · rw [localizedXiDaggerFinite_limit, ← map_neg, hlim]

namespace Theorem319Theta

private theorem chart_eq_vf (C : GermChart) (hC : C.EtaleAtOrigin) :
    positiveZetaTheta C hC = positiveZetaVFTheta (milnorVFObject C₀ C hC) := by
  ext n
  obtain rfl | hn := eq_or_ne n 0
  · rw [positiveZetaTheta_coeff_zero, vf_coeff_zero]
  let m : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
  change PowerSeries.coeff (m : ℕ) _ = PowerSeries.coeff (m : ℕ) _
  rw [positiveZetaTheta_coeff_pos, positiveZetaVFTheta_coeff_pos _ (milnorVFObject_form_eq_one C₀ C hC)]

end Theorem319Theta

/-- Theorem 3.19 and equation (3.16) for the nonarchimedean Milnor fiber in an étale chart.
The witness gives membership of `Z¹(T)` in the dagger ring through its expansion, and the
finite limit gives its negative value as `(Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇)([𝒳])`. -/
theorem theorem_3_19_Theta (C : GermChart) (hC : C.EtaleAtOrigin) :
    ∃ z : DaggerFinite realAffineUnit,
      daggerExpansion realAffineUnit z = positiveZetaTheta C hC ∧
      -limitAtInfinity realAffineUnit z = localizedXi (thetaToDihedralLocalization
        (RealTheorem319.eulerOnQuotient (milnorDiamondIntegral C hC))) := by
  rw [Theorem319Theta.chart_eq_vf]
  exact theorem_3_19_Theta_vf (milnorVFObject C₀ C hC) (milnorVFObject_form_eq_one C₀ C hC)

/-- Theorem 3.19 for a smooth germ with a certified chart. The certificate gives the chart's
étaleness and identifies the Milnor fiber used to form the series. -/
theorem theorem_3_19_Theta_ofGerm (g : SmoothGerm) {C : GermChart} (hP : PresentsGerm g C) :
    ∃ z : DaggerFinite realAffineUnit,
      daggerExpansion realAffineUnit z = positiveZetaTheta C hP.etaleAtOrigin ∧
      -limitAtInfinity realAffineUnit z = localizedXi (thetaToDihedralLocalization
        (RealTheorem319.eulerOnQuotient (milnorDiamondIntegral C hP.etaleAtOrigin))) :=
  theorem_3_19_Theta C hP.etaleAtOrigin

/-- Equation (3.15) and the paragraph after Theorem 3.19. The direct real motivic Milnor class
in `K RVar` maps to the negative zeta limit when the affine-line class is inverted. -/
theorem positiveMotivicMilnorClass_eq_zetaLimit (C : GermChart) (hC : C.EtaleAtOrigin)
    (z : DaggerFinite realAffineUnit) (hz : daggerExpansion realAffineUnit z = positiveZetaTheta C hC) :
    -limitAtInfinity realAffineUnit z = algebraMap KRVar RealAffineLocalization
      (positiveMotivicMilnorClass C hC) := by
  obtain ⟨w, hw, hlim⟩ := theorem_3_19_Theta C hC
  have hzw : z = w := Subtype.ext (daggerExpansion_injective realAffineUnit (hz.trans hw.symm))
  rw [hzw, hlim, positiveMotivicMilnorClass_eq_diamond]
  exact thetaToRealLocalization_apply _

end MotivicMilnor.Section3
