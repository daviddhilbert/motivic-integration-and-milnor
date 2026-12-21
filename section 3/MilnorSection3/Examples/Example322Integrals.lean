import MilnorSection3.Examples.Example322Partition
import MilnorSection3.TraceRetraction

/-!
# Section 3 · Example 3.22 (integrals of the four pieces and Euler characteristics)

Formalization of the integral computations and o-minimal Euler characteristic evaluations in
Example 3.22 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin) for
`f(x, y) = x⁶ + x²y² + y⁶` on `𝔸²` at the origin.

Continuing from the seven-piece partition `𝒳¹ = A ⊔ A' ⊔ B ⊔ B' ⊔ C ⊔ C' ⊔ D` in
`Example322Partition`, this module establishes:

* the three `RES` objects over `ℝ((t))` and their `puR`-traces:
  - `example322ResA` (`{x ∈ RV | x⁶ = rv(t)}` in `RES[1]`, `example322TraceResA` in `RES_puR[1]`),
  - `example322ResC` (`{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}` in `RES[2]`, with the sum
    taken in the residue line `L₁ = 1^♯ ⊎ {0₁}`, `example322TraceResC` in `RES_puR[2]`),
  - `example322ResD` (`{x ∈ RV | x² = rv(t)}` in `RES[1]`, `example322TraceResD` in `RES_puR[1]`);
* the two `Γ` intervals over `ℝ((t))` and their `puR`-traces:
  - `example322GammaPieceB`, `example322GammaObjB`, `example322TraceGammaB` for `(1/3, ∞)` in `Γ[1]`,
  - `example322GammaPieceD`, `example322GammaObjD`, `example322TraceGammaD` for `(1/6, 1/3)` in `Γ[1]`;
* the `ℝ((t))`-definable bijection `(x, y) ↦ (xy, y)` from `D` onto
  `{(x, y) ∈ ℳ² | rv(x²) = rv(t), 1/6 < v(y) < 1/3}` (`example322BijectionD`,
  `example322TraceBijectionD`);
* the four motivic integral formulas in `K RV_puR[*]/(P − 1)` expressed via the image of
  `K RES_puR[*] ⊗ K Γ_puR[*]` (`psiMTensorGroup`):
  - `∫_puR [A] = [{x⁶ = rv(t)}]` (`example322_integral_A`),
  - `∫_puR [B] = [{x⁶ = rv(t)}] ⊗ [(1/3, ∞)]` (`example322_integral_B`),
  - `∫_puR [C] = [{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}]` (`example322_integral_C`),
  - `∫_puR [D] = [{x² = rv(t)}] ⊗ [(1/6, 1/3)]` (`example322_integral_D`);
* the bounded o-minimal Euler characteristic values `χ_b((1/3, ∞)) = 0` (`example322_chiB_B`,
  `example322_chiBM_B`) and `χ_b((1/6, 1/3)) = −1` (`example322_chiB_D`, `example322_chiBM_D`).

Conventions: the value group `Γ` is written multiplicatively while preserving the valuative order
direction (`1 < v(t) < ∞`, with rational values `q ∈ ℚ` embedded by `rationalValue`).

## Namespace conventions

* Auxiliary definability, value-group arithmetic, residue-line addition, and lifting-bijection
  lemmas live in `MotivicMilnor.Section3.Examples.Example322Integrals`.
* Paper-level objects and statements (`example322ResA`, `example322ResC`, `example322ResD`,
  `example322GammaObjB`, `example322GammaObjD`, `example322BijectionD`, `example322_integral_A`,
  `example322_integral_B`, `example322_integral_C`, `example322_integral_D`, `example322_chiBM_B`,
  `example322_chiBM_D`, ...) live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.GammaCells
open MotivicMilnor.Section2
open scoped TensorProduct

namespace MotivicMilnor.Section3

namespace Examples.Example322Integrals

open Examples.Example322Partition (A₀ N₀ K₀ P₀ M₀)

/-! ### Part 1 · Value-group arithmetic and `ValueLine K₀ 1` addition helpers -/

/-- `(rationalValue K₀ (1 / 6)) ^ 6 = K₀.tGamma`. -/
theorem rat_one_sixth_pow_six : rationalValue K₀ (1 / 6 : ℚ) ^ 6 = K₀.tGamma := by
  have h := rationalValue_fraction_pow K₀ 1 6
  simpa using h

/-- `(rationalValue K₀ (1 / 3)) ^ 3 = K₀.tGamma`. -/
theorem rat_one_third_pow_three : rationalValue K₀ (1 / 3 : ℚ) ^ 3 = K₀.tGamma := by
  have h := rationalValue_fraction_pow K₀ 1 3
  simpa using h

/-- `(rationalValue K₀ (1 / 2)) ^ 2 = K₀.tGamma`. -/
theorem rat_one_half_pow_two : rationalValue K₀ (1 / 2 : ℚ) ^ 2 = K₀.tGamma := by
  have h := rationalValue_fraction_pow K₀ 1 2
  simpa using h

/-- `rationalValue K₀ (1 / 6) * rationalValue K₀ (1 / 3) = rationalValue K₀ (1 / 2)`. -/
theorem rat_sixth_mul_third :
    rationalValue K₀ (1 / 6 : ℚ) * rationalValue K₀ (1 / 3 : ℚ) =
      rationalValue K₀ (1 / 2 : ℚ) := by
  rw [← rationalValue_add]
  congr 1
  norm_num

/-- `rationalValue K₀ (1 / 6) < rationalValue K₀ (1 / 3)`. -/
theorem rat_sixth_lt_third :
    rationalValue K₀ (1 / 6 : ℚ) < rationalValue K₀ (1 / 3 : ℚ) := by
  have hle : rationalValue K₀ (1 / 6 : ℚ) ≤ rationalValue K₀ (1 / 3 : ℚ) :=
    (rationalValue_le_iff K₀ (1 / 6) (1 / 3)).mpr (by norm_num)
  refine lt_of_le_of_ne hle fun h => ?_
  have hq : (1 / 6 : ℚ) = 1 / 3 := rationalValue_injective K₀ h
  norm_num at hq

/-- `1 < rationalValue K₀ (1 / 6)`. -/
theorem one_lt_rat_sixth : (1 : Values.Gamma (M := N₀)) < rationalValue K₀ (1 / 6 : ℚ) := by
  rw [← rationalValue_zero K₀]
  have hle : rationalValue K₀ 0 ≤ rationalValue K₀ (1 / 6 : ℚ) :=
    (rationalValue_le_iff K₀ 0 (1 / 6)).mpr (by norm_num)
  refine lt_of_le_of_ne hle fun h => ?_
  have hq : (0 : ℚ) = 1 / 6 := rationalValue_injective K₀ h
  norm_num at hq

/-- `1 < rationalValue K₀ (1 / 2)`. -/
theorem one_lt_rat_half : (1 : Values.Gamma (M := N₀)) < rationalValue K₀ (1 / 2 : ℚ) := by
  rw [← rationalValue_zero K₀]
  have hle : rationalValue K₀ 0 ≤ rationalValue K₀ (1 / 2 : ℚ) :=
    (rationalValue_le_iff K₀ 0 (1 / 2)).mpr (by norm_num)
  refine lt_of_le_of_ne hle fun h => ?_
  have hq : (0 : ℚ) = 1 / 2 := rationalValue_injective K₀ h
  norm_num at hq

/-- `Values.vrv u = γ.val` implies `u ≠ 0`. -/
theorem rv_ne_zero_of_vrv_eq {u : CanonicalRV.RVSort N₀} {γ : Values.Gamma (M := N₀)}
    (h : Values.vrv u = γ.val) : u ≠ 0 :=
  Kummer.ne_zero_of_vrv_eq_gamma h

/-- For `u : RV`, `vrv (u ^ 6) = v(t) ↔ vrv u = 1/6`. -/
theorem vrv_pow_six_eq_tGamma_iff (u : CanonicalRV.RVSort N₀) :
    Values.vrv (u ^ 6) = K₀.tGamma.val ↔ Values.vrv u = (rationalValue K₀ (1 / 6 : ℚ)).val := by
  constructor
  · intro h
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), RVOperations.vrv_zero] at h
      exact K₀.tGamma.property (h.symm.trans Values.infinity_eq_zero.symm)
    have hvne : Values.vrv u ≠ Values.infinity := by
      rw [Values.infinity_eq_zero]
      exact (Kummer.vrv_ne_zero_iff u).mpr hu0
    let γ : Values.Gamma (M := N₀) := ⟨Values.vrv u, hvne⟩
    have hγ6 : γ ^ 6 = K₀.tGamma := by
      apply Subtype.ext
      rw [Kummer.gamma_val_pow, ← Kummer.vrv_pow]
      exact h
    have hγeq : γ = rationalValue K₀ (1 / 6 : ℚ) :=
      Kummer.gamma_pow_injective (by decide : (6 : ℕ) ≠ 0) (hγ6.trans rat_one_sixth_pow_six.symm)
    exact congrArg Subtype.val hγeq
  · intro h
    rw [Kummer.vrv_pow, h, ← Kummer.gamma_val_pow, rat_one_sixth_pow_six]

/-- For `u : RV`, `vrv (u ^ 2) = v(t) ↔ vrv u = 1/2`. -/
theorem vrv_pow_two_eq_tGamma_iff (u : CanonicalRV.RVSort N₀) :
    Values.vrv (u ^ 2) = K₀.tGamma.val ↔ Values.vrv u = (rationalValue K₀ (1 / 2 : ℚ)).val := by
  constructor
  · intro h
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), RVOperations.vrv_zero] at h
      exact K₀.tGamma.property (h.symm.trans Values.infinity_eq_zero.symm)
    have hvne : Values.vrv u ≠ Values.infinity := by
      rw [Values.infinity_eq_zero]
      exact (Kummer.vrv_ne_zero_iff u).mpr hu0
    let γ : Values.Gamma (M := N₀) := ⟨Values.vrv u, hvne⟩
    have hγ2 : γ ^ 2 = K₀.tGamma := by
      apply Subtype.ext
      rw [Kummer.gamma_val_pow, ← Kummer.vrv_pow]
      exact h
    have hγeq : γ = rationalValue K₀ (1 / 2 : ℚ) :=
      Kummer.gamma_pow_injective (by decide : (2 : ℕ) ≠ 0) (hγ2.trans rat_one_half_pow_two.symm)
    exact congrArg Subtype.val hγeq
  · intro h
    rw [Kummer.vrv_pow, h, ← Kummer.gamma_val_pow, rat_one_half_pow_two]

/-- Given `vrv u = 1/6`, `vrv (u^2 * w^2) = v(t) ↔ vrv w = 1/3`. -/
theorem vrv_x2y2_eq_tGamma_iff {u w : CanonicalRV.RVSort N₀}
    (hu : Values.vrv u = (rationalValue K₀ (1 / 6 : ℚ)).val) :
    Values.vrv (u ^ 2 * w ^ 2) = K₀.tGamma.val ↔
      Values.vrv w = (rationalValue K₀ (1 / 3 : ℚ)).val := by
  constructor
  · intro h
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), mul_zero, RVOperations.vrv_zero] at h
      exact K₀.tGamma.property (h.symm.trans Values.infinity_eq_zero.symm)
    have hvne : Values.vrv w ≠ Values.infinity := by
      rw [Values.infinity_eq_zero]
      exact (Kummer.vrv_ne_zero_iff w).mpr hw0
    let γ : Values.Gamma (M := N₀) := ⟨Values.vrv w, hvne⟩
    have hprod2 : (rationalValue K₀ (1 / 6 : ℚ) * γ) ^ 2 = K₀.tGamma := by
      apply Subtype.ext
      rw [Kummer.gamma_val_pow, Values.gamma_val_mul, mul_pow, ← hu,
        ← Kummer.vrv_pow, ← Kummer.vrv_pow, ← RVOperations.vrv_mul]
      exact h
    have hprod : rationalValue K₀ (1 / 6 : ℚ) * γ = rationalValue K₀ (1 / 2 : ℚ) :=
      Kummer.gamma_pow_injective (by decide : (2 : ℕ) ≠ 0) (hprod2.trans rat_one_half_pow_two.symm)
    have hγeq : γ = rationalValue K₀ (1 / 3 : ℚ) :=
      mul_left_cancel (hprod.trans rat_sixth_mul_third.symm)
    exact congrArg Subtype.val hγeq
  · intro hw
    have hmul : (rationalValue K₀ (1 / 6 : ℚ) * rationalValue K₀ (1 / 3 : ℚ)) ^ 2 = K₀.tGamma := by
      rw [rat_sixth_mul_third, rat_one_half_pow_two]
    rw [RVOperations.vrv_mul, Kummer.vrv_pow, Kummer.vrv_pow, hu, hw,
      ← mul_pow, ← Values.gamma_val_mul, ← Kummer.gamma_val_pow, hmul]

/-- Characterization of `(a + b).val = K₀.rvUniformizer` in `ValueLine K₀ 1` in terms of
`ValuedModelMap.addK` in the residue field. -/
theorem valueLineOne_add_eq_rvUniformizer_iff (a b : ValueLine K₀ 1) :
    (a + b).val = K₀.rvUniformizer ↔
      ValuedModelMap.addK (a.val / K₀.rvUniformizer) (b.val / K₀.rvUniformizer) = 1 := by
  have hs : Values.vrv K₀.rvUniformizer = (rationalValue K₀ 1).val := by
    rw [K₀.vrv_rvUniformizer, rationalValue_one]
  have haK : ValuedModelMap.inK (a.val / K₀.rvUniformizer) :=
    Kummer.valueLine_ratio_inK K₀ 1 a hs
  have hbK : ValuedModelMap.inK (b.val / K₀.rvUniformizer) :=
    Kummer.valueLine_ratio_inK K₀ 1 b hs
  rw [ValueLine.add_val_of_gen K₀ 1 hs a b, residueRV_add,
    residueRV_part haK, residueRV_part hbK]
  constructor
  · intro h
    have hne : K₀.rvUniformizer ≠ 0 := K₀.rvUniformizer_ne_zero
    calc
      ValuedModelMap.addK (a.val / K₀.rvUniformizer) (b.val / K₀.rvUniformizer)
          = K₀.rvUniformizer⁻¹ * (K₀.rvUniformizer *
              ValuedModelMap.addK (a.val / K₀.rvUniformizer) (b.val / K₀.rvUniformizer)) := by
            rw [inv_mul_cancel_left₀ hne]
      _ = K₀.rvUniformizer⁻¹ * K₀.rvUniformizer := by rw [h]
      _ = 1 := inv_mul_cancel₀ hne
  · intro h
    rw [h, mul_one]

/-- Construct an element of the residue line `ValueLine K₀ 1` from an `RV` element of value `v(t)`. -/
def mkValueLineOne (u : CanonicalRV.RVSort N₀) (hu : Values.vrv u = K₀.tGamma.val) :
    ValueLine K₀ 1 :=
  ⟨u, Or.inr (by rw [rationalValue_one]; exact hu)⟩

/-- Valuation-1 elements of `VF N₀` satisfy `rv (x + y) = rv(t) ↔ (rv x + rv y = rv(t) in L₁)`. -/
theorem vf_add_rv_eq_rvUniformizer_iff_valueLineOne {x y : VF N₀}
    (hx : Values.vfValueHom x = K₀.tGamma.val)
    (hy : Values.vfValueHom y = K₀.tGamma.val) :
    rv N₀ (x + y) = K₀.rvUniformizer ↔
      (mkValueLineOne (rv N₀ x) hx + mkValueLineOne (rv N₀ y) hy).val = K₀.rvUniformizer := by
  let t : VF N₀ := K₀.uniformizer.val
  have ht0 : t ≠ 0 := fun h => K₀.uniformizer_ne_zero (Subtype.ext h)
  have htrv : rv N₀ t = K₀.rvUniformizer := rfl
  have hvt : Values.vfValueHom t = K₀.tGamma.val := K₀.vrv_rvUniformizer
  let x' : VF N₀ := x / t
  let y' : VF N₀ := y / t
  have hvx'_eq : Values.vfValueHom x' = 1 := by
    change Values.vfValueHom (x / t) = 1
    rw [map_div₀, hx, hvt, div_self (by
      rw [← Values.infinity_eq_zero]
      exact K₀.tGamma.property)]
  have hvy'_eq : Values.vfValueHom y' = 1 := by
    change Values.vfValueHom (y / t) = 1
    rw [map_div₀, hy, hvt, div_self (by
      rw [← Values.infinity_eq_zero]
      exact K₀.tGamma.property)]
  have hpv_one_iff (z : VF N₀) :
      Values.presentationValuation z = 1 ↔ Values.vfValueHom z = 1 := by
    constructor
    · intro h
      have h1 := (vfValue_eq_iff Values.presentationValuation Values.presentation_compatible z 1).mpr
        (by rw [h, map_one])
      exact h1.trans Values.vf_value_one
    · intro h
      have h1 := (vfValue_eq_iff Values.presentationValuation Values.presentation_compatible z 1).mp
        (h.trans Values.vf_value_one.symm)
      exact h1.trans (map_one _)
  have hpvx' : Values.presentationValuation x' = 1 := (hpv_one_iff x').mpr hvx'_eq
  have hpvy' : Values.presentationValuation y' = 1 := (hpv_one_iff y').mpr hvy'_eq
  let ox' : (Values.presentationValuation (M := N₀)).valuationSubring :=
    ⟨x', (Valuation.mem_valuationSubring_iff _ _).mpr hpvx'.le⟩
  let oy' : (Values.presentationValuation (M := N₀)).valuationSubring :=
    ⟨y', (Valuation.mem_valuationSubring_iff _ _).mpr hpvy'.le⟩
  have hred_x' : residueRV (IsLocalRing.residue _ ox') = rv N₀ x / K₀.rvUniformizer := by
    change CanonicalResidue.toRV _ _ (IsLocalRing.residue _ ox') = _
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction, ite_eq_left hpvx']
    change RVOperations.rvHom (x / t) = RVOperations.rvHom x / RVOperations.rvHom t
    exact map_div₀ RVOperations.rvHom x t
  have hred_y' : residueRV (IsLocalRing.residue _ oy') = rv N₀ y / K₀.rvUniformizer := by
    change CanonicalResidue.toRV _ _ (IsLocalRing.residue _ oy') = _
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction, ite_eq_left hpvy']
    change RVOperations.rvHom (y / t) = RVOperations.rvHom y / RVOperations.rvHom t
    exact map_div₀ RVOperations.rvHom y t
  have hsum_red :
      ValuedModelMap.addK (rv N₀ x / K₀.rvUniformizer) (rv N₀ y / K₀.rvUniformizer) =
        CanonicalResidue.reduction Values.presentationValuation (ox' + oy') := by
    rw [← hred_x', ← hred_y', ← residueRV_add, ← map_add]
    exact CanonicalResidue.toRV_residue _ _ (ox' + oy')
  rw [valueLineOne_add_eq_rvUniformizer_iff]
  change rv N₀ (x + y) = K₀.rvUniformizer ↔
    ValuedModelMap.addK (rv N₀ x / K₀.rvUniformizer) (rv N₀ y / K₀.rvUniformizer) = 1
  rw [hsum_red]
  have hdiv_sum : (ox' + oy' : VF N₀) = (x + y) / t := (add_div x y t).symm
  have hrv_div : rv N₀ (x + y) = K₀.rvUniformizer ↔ rv N₀ ((x + y) / t) = 1 := by
    have hdiv : rv N₀ ((x + y) / t) = rv N₀ (x + y) / K₀.rvUniformizer := by
      rw [← htrv]
      exact map_div₀ RVOperations.rvHom (x + y) t
    rw [hdiv, div_eq_one_iff_eq K₀.rvUniformizer_ne_zero]
  rw [hrv_div]
  change rv N₀ ((x + y) / t) = 1 ↔
    (if Values.presentationValuation (ox' + oy' : VF N₀) = 1
      then CanonicalRV.encodedRv (ox' + oy' : VF N₀) else ValuedModelMap.zeroRV) = 1
  rw [hdiv_sum]
  by_cases h1 : Values.presentationValuation ((x + y) / t) = 1
  · rw [ite_eq_left h1]
    exact Iff.rfl
  · rw [ite_eq_right h1]
    have hzero_ne : (ValuedModelMap.zeroRV (M := N₀)) ≠ (1 : CanonicalRV.RVSort N₀) := by
      rw [RVOperations.zeroRV_eq]
      exact zero_ne_one
    have hrv_ne : rv N₀ ((x + y) / t) ≠ 1 := by
      intro hrv1
      apply h1
      apply (hpv_one_iff _).mpr
      have hvv := congrArg Values.vrv hrv1
      exact hvv.trans RVOperations.vrv_one
    exact iff_of_false hrv_ne hzero_ne

/-- Nonzero `x : VF N₀` satisfies `v(x^6) > 1 ↔ v(x) > 1/6`. -/
theorem vfValueHom_pow_six_gt_tGamma_iff {x : VF N₀} (hx : x ≠ 0) :
    K₀.tGamma.val < Values.vfValueHom (x ^ 6) ↔
      (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom x := by
  have hvx : Values.vfValueHom x ≠ Values.infinity :=
    ne_of_lt ((Example322Partition.vfValueHom_lt_infinity_iff x).mpr hx)
  let γ : Values.Gamma (M := N₀) := ⟨Values.vfValueHom x, hvx⟩
  have h1 : Values.vfValueHom (x ^ 6) = (γ ^ 6).val := by
    rw [map_pow, Kummer.gamma_val_pow]
  change K₀.tGamma.val < Values.vfValueHom (x ^ 6) ↔
    (rationalValue K₀ (1 / 6 : ℚ)).val < γ.val
  rw [h1]
  change K₀.tGamma < γ ^ 6 ↔ rationalValue K₀ (1 / 6 : ℚ) < γ
  rw [← rat_one_sixth_pow_six]
  constructor
  · intro hlt
    by_contra hle
    exact not_lt_of_ge (pow_le_pow_left' (not_lt.mp hle) 6) hlt
  · intro hlt
    exact lt_of_le_of_ne (pow_le_pow_left' hlt.le 6) (fun heq =>
      hlt.ne (Kummer.gamma_pow_injective (by decide : (6 : ℕ) ≠ 0) heq))

/-- Valuation equivalence characterizing Piece `B` over `{rv(x^6) = rv(t)}`. -/
theorem pieceB_cond_iff {x y : VF N₀}
    (hrv : rv N₀ (x ^ 6) = K₀.rvUniformizer) :
    ((K₀.tGamma.val < Values.vfValueHom (y ^ 6) ∧
        Values.vfValueHom (y ^ 6) < Values.infinity) ∧
      K₀.tGamma.val < Values.vfValueHom (x ^ 2 * y ^ 2)) ↔
    (y ≠ 0 ∧ (rationalValue K₀ (1 / 3 : ℚ)).val < Values.vfValueHom y) := by
  have hx6_val : Values.vfValueHom (x ^ 6) = K₀.tGamma.val :=
    (Example322Partition.vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have hx_val : Values.vfValueHom x = (rationalValue K₀ (1 / 6 : ℚ)).val := by
    have hrv6 : Values.vrv ((rv N₀ x) ^ 6) = K₀.tGamma.val := by
      have : (rv N₀ x) ^ 6 = rv N₀ (x ^ 6) := (map_pow RVOperations.rvHom x 6).symm
      rw [this]; exact hx6_val
    exact (vrv_pow_six_eq_tGamma_iff (rv N₀ x)).mp hrv6
  constructor
  · rintro ⟨⟨_, hy6_fin⟩, hxy_gt⟩
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), map_zero, ← Values.infinity_eq_zero] at hy6_fin
      exact lt_irrefl _ hy6_fin
    refine ⟨hy0, ?_⟩
    have hvy : Values.vfValueHom y ≠ Values.infinity :=
      ne_of_lt ((Example322Partition.vfValueHom_lt_infinity_iff y).mpr hy0)
    let γ : Values.Gamma (M := N₀) := ⟨Values.vfValueHom y, hvy⟩
    have hxy_eq : Values.vfValueHom (x ^ 2 * y ^ 2) =
        ((rationalValue K₀ (1 / 6 : ℚ) * γ) ^ 2).val := by
      rw [map_mul, map_pow, map_pow, hx_val, Kummer.gamma_val_pow, Values.gamma_val_mul, mul_pow]
    change K₀.tGamma.val < Values.vfValueHom (x ^ 2 * y ^ 2) at hxy_gt
    rw [hxy_eq] at hxy_gt
    change K₀.tGamma < (rationalValue K₀ (1 / 6 : ℚ) * γ) ^ 2 at hxy_gt
    rw [← rat_one_half_pow_two] at hxy_gt
    have hprod_lt : rationalValue K₀ (1 / 2 : ℚ) < rationalValue K₀ (1 / 6 : ℚ) * γ := by
      by_contra hle
      exact not_lt_of_ge (pow_le_pow_left' (not_lt.mp hle) 2) hxy_gt
    rw [← rat_sixth_mul_third] at hprod_lt
    exact (mul_lt_mul_iff_left (rationalValue K₀ (1 / 6 : ℚ))).mp hprod_lt
  · rintro ⟨hy0, hy_gt⟩
    have hvy : Values.vfValueHom y ≠ Values.infinity :=
      ne_of_lt ((Example322Partition.vfValueHom_lt_infinity_iff y).mpr hy0)
    let γ : Values.Gamma (M := N₀) := ⟨Values.vfValueHom y, hvy⟩
    have hγ_gt : rationalValue K₀ (1 / 3 : ℚ) < γ := hy_gt
    have hy6_gt : K₀.tGamma.val < Values.vfValueHom (y ^ 6) := by
      apply (vfValueHom_pow_six_gt_tGamma_iff hy0).mpr
      exact rat_sixth_lt_third.trans hγ_gt
    have hy6_fin : Values.vfValueHom (y ^ 6) < Values.infinity :=
      (Example322Partition.vfValueHom_lt_infinity_iff _).mpr (pow_ne_zero 6 hy0)
    have hxy_gt : K₀.tGamma.val < Values.vfValueHom (x ^ 2 * y ^ 2) := by
      have hxy_eq : Values.vfValueHom (x ^ 2 * y ^ 2) =
          ((rationalValue K₀ (1 / 6 : ℚ) * γ) ^ 2).val := by
        rw [map_mul, map_pow, map_pow, hx_val, Kummer.gamma_val_pow, Values.gamma_val_mul, mul_pow]
      rw [hxy_eq]
      change K₀.tGamma < (rationalValue K₀ (1 / 6 : ℚ) * γ) ^ 2
      have hprod_lt : rationalValue K₀ (1 / 2 : ℚ) < rationalValue K₀ (1 / 6 : ℚ) * γ := by
        rw [← rat_sixth_mul_third]
        exact (mul_lt_mul_iff_left (rationalValue K₀ (1 / 6 : ℚ))).mpr hγ_gt
      rw [← rat_one_half_pow_two]
      exact lt_of_le_of_ne (pow_le_pow_left' hprod_lt.le 2) (fun heq =>
        hprod_lt.ne (Kummer.gamma_pow_injective (by decide : (2 : ℕ) ≠ 0) heq))
    exact ⟨⟨hy6_gt, hy6_fin⟩, hxy_gt⟩

/-- Valuation equivalence for Piece `D` under the change of variables `(x, y) ↦ (x * y, y)`. -/
theorem pieceD_cond_iff (x y : VF N₀) :
    (K₀.tGamma.val < Values.vfValueHom (x ^ 6) ∧
      K₀.tGamma.val < Values.vfValueHom (y ^ 6) ∧
      rv N₀ (x ^ 2 * y ^ 2) = K₀.rvUniformizer) ↔
    (y ≠ 0 ∧ rv N₀ ((x * y) ^ 2) = K₀.rvUniformizer ∧
      (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom y ∧
      Values.vfValueHom y < (rationalValue K₀ (1 / 3 : ℚ)).val) := by
  have hsq : x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
  constructor
  · rintro ⟨hx6, hy6, hrv⟩
    rw [hsq] at hrv
    have hxy0 : x * y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hrv
      have hrv0 : rv N₀ (0 : VF N₀) = 0 := RVOperations.rv_zero
      exact K₀.rvUniformizer_ne_zero (hrv.symm.trans hrv0)
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
    have hvx_gt : (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom x :=
      (vfValueHom_pow_six_gt_tGamma_iff hx0).mp hx6
    have hvy_gt : (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom y :=
      (vfValueHom_pow_six_gt_tGamma_iff hy0).mp hy6
    have hxy_val : Values.vfValueHom (x * y) = (rationalValue K₀ (1 / 2 : ℚ)).val := by
      have hrv2 : Values.vrv ((rv N₀ (x * y)) ^ 2) = K₀.tGamma.val := by
        have : (rv N₀ (x * y)) ^ 2 = rv N₀ ((x * y) ^ 2) :=
          (map_pow RVOperations.rvHom (x * y) 2).symm
        rw [this]
        exact (Example322Partition.vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
      exact (vrv_pow_two_eq_tGamma_iff (rv N₀ (x * y))).mp hrv2
    let γx : Values.Gamma (M := N₀) :=
      ⟨Values.vfValueHom x, ne_of_lt ((Example322Partition.vfValueHom_lt_infinity_iff x).mpr hx0)⟩
    let γy : Values.Gamma (M := N₀) :=
      ⟨Values.vfValueHom y, ne_of_lt ((Example322Partition.vfValueHom_lt_infinity_iff y).mpr hy0)⟩
    have hprod : γx * γy = rationalValue K₀ (1 / 2 : ℚ) := by
      apply Subtype.ext
      rw [Values.gamma_val_mul, ← map_mul]
      exact hxy_val
    have hγx_gt : rationalValue K₀ (1 / 6 : ℚ) < γx := hvx_gt
    have hγy_lt : γy < rationalValue K₀ (1 / 3 : ℚ) := by
      have hmul : rationalValue K₀ (1 / 6 : ℚ) * γy < γx * γy :=
        (mul_lt_mul_iff_right γy).mpr hγx_gt
      rw [hprod, ← rat_sixth_mul_third] at hmul
      exact (mul_lt_mul_iff_left (rationalValue K₀ (1 / 6 : ℚ))).mp hmul
    exact ⟨hy0, hrv, hvy_gt, hγy_lt⟩
  · rintro ⟨hy0, hrv, hvy_gt, hvy_lt⟩
    have hxy0 : x * y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hrv
      have hrv0 : rv N₀ (0 : VF N₀) = 0 := RVOperations.rv_zero
      exact K₀.rvUniformizer_ne_zero (hrv.symm.trans hrv0)
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
    have hxy_val : Values.vfValueHom (x * y) = (rationalValue K₀ (1 / 2 : ℚ)).val := by
      have hrv2 : Values.vrv ((rv N₀ (x * y)) ^ 2) = K₀.tGamma.val := by
        have : (rv N₀ (x * y)) ^ 2 = rv N₀ ((x * y) ^ 2) :=
          (map_pow RVOperations.rvHom (x * y) 2).symm
        rw [this]
        exact (Example322Partition.vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
      exact (vrv_pow_two_eq_tGamma_iff (rv N₀ (x * y))).mp hrv2
    let γx : Values.Gamma (M := N₀) :=
      ⟨Values.vfValueHom x, ne_of_lt ((Example322Partition.vfValueHom_lt_infinity_iff x).mpr hx0)⟩
    let γy : Values.Gamma (M := N₀) :=
      ⟨Values.vfValueHom y, ne_of_lt ((Example322Partition.vfValueHom_lt_infinity_iff y).mpr hy0)⟩
    have hprod : γx * γy = rationalValue K₀ (1 / 2 : ℚ) := by
      apply Subtype.ext
      rw [Values.gamma_val_mul, ← map_mul]
      exact hxy_val
    have hγy_lt : γy < rationalValue K₀ (1 / 3 : ℚ) := hvy_lt
    have hγx_gt : rationalValue K₀ (1 / 6 : ℚ) < γx := by
      have hmul : rationalValue K₀ (1 / 6 : ℚ) * γy < rationalValue K₀ (1 / 6 : ℚ) *
          rationalValue K₀ (1 / 3 : ℚ) :=
        (mul_lt_mul_iff_left (rationalValue K₀ (1 / 6 : ℚ))).mpr hγy_lt
      rw [rat_sixth_mul_third, ← hprod] at hmul
      exact (mul_lt_mul_iff_right γy).mp hmul
    refine ⟨(vfValueHom_pow_six_gt_tGamma_iff hx0).mpr hγx_gt,
      (vfValueHom_pow_six_gt_tGamma_iff hy0).mpr hvy_gt, ?_⟩
    rw [hsq]
    exact hrv

/-! ### Part 2 · `RV`-definability combinators over `K₀.S` -/

/-- `K₀.rvUniformizer⁻¹` lies in `K₀.S`. -/
theorem rvUniformizerInv_mem_S : (K₀.rvUniformizer⁻¹).val ∈ K₀.S := by
  have hinv_vf : (K₀.uniformizer.val⁻¹).val ∈ K₀.S :=
    (K₀.B₀.mem_iff K₀.uniformizer.val⁻¹).mp (K₀.field.inv_mem K₀.uniformizer.property)
  have hinv_rv : K₀.rvUniformizer⁻¹ = rv N₀ K₀.uniformizer.val⁻¹ := by
    change (RVOperations.rvHom K₀.uniformizer.val)⁻¹ = RVOperations.rvHom (K₀.uniformizer.val⁻¹)
    exact (map_inv₀ RVOperations.rvHom K₀.uniformizer.val).symm
  rw [hinv_rv]
  exact K₀.S.fun_mem Fn.rvMap ![K₀.uniformizer.val⁻¹.val] (fun i => by fin_cases i; exact hinv_vf)

/-- Constant function taking a value in `K₀.S` is `K₀.S`-definable. -/
theorem rvDefFun_const {n : ℕ} {c : N₀} (hc : c ∈ K₀.S) :
    (K₀.S : Set N₀).DefinableFun LRV (fun _ : Fin n → N₀ => c) := by
  refine ⟨(Term.var (none : Option (Fin n))).equal
    (Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (l := 0)
      (Sum.inr (⟨c, hc⟩ : (K₀.S : Set N₀))) Fin.elim0), ?_⟩
  ext z
  change c = z none ↔ z none = c
  exact eq_comm

/-- Pointwise `iRVMul` of two `K₀.S`-definable functions is `K₀.S`-definable. -/
theorem rvDefFun_mul {n : ℕ} {f g : (Fin n → N₀) → N₀}
    (hf : (K₀.S : Set N₀).DefinableFun LRV f)
    (hg : (K₀.S : Set N₀).DefinableFun LRV g) :
    (K₀.S : Set N₀).DefinableFun LRV (fun z => iRVMul (f z) (g z)) :=
  (Set.DefinableFun.of_empty
    (Set.DefinableFun.fun_symbol (M := N₀) (L := LRV) Fn.rvMul)).comp
    (show (K₀.S : Set N₀).DefinableMap LRV (fun z : Fin n → N₀ => ![f z, g z]) from
      fun j => by fin_cases j <;> [exact hf; exact hg])

/-- Pointwise `iKAdd` of two `K₀.S`-definable functions is `K₀.S`-definable. -/
theorem rvDefFun_kAdd {n : ℕ} {f g : (Fin n → N₀) → N₀}
    (hf : (K₀.S : Set N₀).DefinableFun LRV f)
    (hg : (K₀.S : Set N₀).DefinableFun LRV g) :
    (K₀.S : Set N₀).DefinableFun LRV (fun z => iKAdd (f z) (g z)) :=
  (Set.DefinableFun.of_empty
    (Set.DefinableFun.fun_symbol (M := N₀) (L := LRV) Fn.kAdd)).comp
    (show (K₀.S : Set N₀).DefinableMap LRV (fun z : Fin n → N₀ => ![f z, g z]) from
      fun j => by fin_cases j <;> [exact hf; exact hg])

/-- `iRVOne` is `K₀.S`-definable as a constant function. -/
theorem rvDefFun_one {n : ℕ} :
    (K₀.S : Set N₀).DefinableFun LRV (fun _ : Fin n → N₀ => iRVOne) := by
  simpa using rvConstantCode_definable (M := N₀) (K₀.S : Set N₀) (ι := Fin n) true

/-- Lift a raw `K₀.S`-definable predicate on `Fin n → N₀` to a `GammaGroundDefSet` in `rawRVSpace n`. -/
def rawRVDefSet_of_raw {n : ℕ} (P : (Fin n → N₀) → Prop)
    (hP : (K₀.S : Set N₀).Definable LRV {z : Fin n → N₀ | P z}) :
    GammaGroundDefSet K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) n) :=
  GammaGroundDefSet.ofReal
    { carrier := {u : Fin n → CanonicalRV.RVSort N₀ | P (fun i => (u i).val)}
      definable := by
        have hdom : (K₀.S : Set N₀).Definable LRV (rawRVSpace (M := N₀) n).domain :=
          (rawRVSpace (M := N₀) n).domain_definable.mono (Set.empty_subset _)
        change (K₀.S : Set N₀).Definable LRV
          ((rawRVSpace (M := N₀) n).preimage {u | P (fun i => (u i).val)})
        convert hdom.inter hP using 1
        ext z
        simp only [Space.preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hz, hu⟩
          refine ⟨hz, ?_⟩
          have hdec : (fun i => ((rawRVSpace (M := N₀) n).decode ⟨z, hz⟩ i).val) = z :=
            rvValues_decode ⟨z, hz⟩
          rwa [← hdec]
        · rintro ⟨hz, hPz⟩
          refine ⟨hz, ?_⟩
          have hdec : (fun i => ((rawRVSpace (M := N₀) n).decode ⟨z, hz⟩ i).val) = z :=
            rvValues_decode ⟨z, hz⟩
          rwa [hdec] }

/-- `(u ^ 2).val = iRVMul u.val u.val`. -/
theorem rv_sq_val (u : CanonicalRV.RVSort N₀) : (u ^ 2).val = iRVMul u.val u.val := by
  rw [sq, RVOperations.mul_val]

/-- `(u ^ 6).val` expanded in terms of `iRVMul`. -/
theorem rv_pow_six_val (u : CanonicalRV.RVSort N₀) :
    (u ^ 6).val = iRVMul (iRVMul u.val u.val) (iRVMul (iRVMul u.val u.val) (iRVMul u.val u.val)) := by
  have h6 : u ^ 6 = (u * u) * ((u * u) * (u * u)) := by
    rw [show (6 : ℕ) = 2 + (2 + 2) from rfl, pow_add, pow_add, sq]
  simp only [h6, RVOperations.mul_val]

/-- `(u / K₀.rvUniformizer).val = iRVMul u.val (K₀.rvUniformizer⁻¹).val`. -/
theorem rv_div_unif_val (u : CanonicalRV.RVSort N₀) :
    (u / K₀.rvUniformizer).val = iRVMul u.val (K₀.rvUniformizer⁻¹).val := by
  rw [div_eq_mul_inv, RVOperations.mul_val]

/-! ### Part 3 · Carrier characterizations for `gammaGroundGammaRVCodeLift` and `product` -/

/-- Exact carrier membership in `(gammaGroundGammaRVCodeLift I).domain` for a unary `Γ`-piece `I`. -/
theorem mem_gammaGroundGammaRVCodeLift_1 (I : GammaGroundGammaPiece K₀.hc K₀.B_Γ 1)
    (u : Fin 1 → CanonicalRV.RVSort N₀) :
    u ∈ (gammaGroundGammaRVCodeLift I).domain.carrier ↔
      ∃ h0 : Values.vrv (u 0) ≠ Values.infinity,
        (fun _ : Fin 1 => (⟨Values.vrv (u 0), h0⟩ : Values.Gamma (M := N₀))) ∈ I.carrier := by
  constructor
  · rintro ⟨c, hc⟩
    have h0eq : (u 0).val = c.val.val ((0 : Fin 1), (0 : Fin 1)) := by
      have h := congrFun hc 0
      exact (congrArg Subtype.val h).symm
    have hu0_ne : (u 0).val ≠ iRVZero := by
      rw [h0eq]
      exact (c.val.property 0).2
    have hv_ne : Values.vrv (u 0) ≠ Values.infinity := by
      intro hinf
      exact hu0_ne ((Values.vrv_eq_infinity_iff (u 0)).mp hinf)
    refine ⟨hv_ne, ?_⟩
    have hdec : ((volumeGammaSpace K₀.hc).power (Fin 1)).decode c.val =
        (fun _ : Fin 1 => (⟨Values.vrv (u 0), hv_ne⟩ : Values.Gamma (M := N₀))) := by
      funext i
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      apply Subtype.ext
      change Values.vrv ⟨c.val.val ((0 : Fin 1), (0 : Fin 1)), (c.val.property 0).1⟩ = Values.vrv (u 0)
      congr 1
      exact Subtype.ext h0eq.symm
    rw [← hdec]
    exact c.property
  · rintro ⟨h0, hmem⟩
    have hu0_ne : (u 0).val ≠ iRVZero := fun hz =>
      h0 ((Values.vrv_eq_infinity_iff (u 0)).mpr hz)
    let code : ((volumeGammaSpace K₀.hc).power (Fin 1)).domain :=
      ⟨fun p => (u p.1).val, fun i => by
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        exact ⟨(u 0).property, hu0_ne⟩⟩
    have hdec : ((volumeGammaSpace K₀.hc).power (Fin 1)).decode code =
        (fun _ : Fin 1 => (⟨Values.vrv (u 0), h0⟩ : Values.Gamma (M := N₀))) := by
      funext i
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      apply Subtype.ext
      rfl
    have hcode_mem : code ∈ (gammaGroundCodePreimage I).carrier := by
      change ((volumeGammaSpace K₀.hc).power (Fin 1)).decode code ∈ I.carrier
      rw [hdec]
      exact hmem
    refine ⟨⟨code, hcode_mem⟩, ?_⟩
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    apply Subtype.ext
    rfl

/-- Exact carrier membership in `(U.product V).domain`. -/
theorem mem_rvProduct_domain_11
    {U V : GammaGroundRVObject K₀.hc K₀.B_Γ 1}
    (u : Fin (U.arity + V.arity) → CanonicalRV.RVSort N₀) :
    u ∈ (U.product V).domain.carrier ↔
      (fun i : Fin U.arity => u (Fin.castAdd V.arity i)) ∈ U.domain.carrier ∧
        (fun j : Fin V.arity => u (Fin.natAdd U.arity j)) ∈ V.domain.carrier := by
  constructor
  · rintro ⟨⟨⟨u1, u2⟩, hu1, hu2⟩, rfl⟩
    have hL : (fun i : Fin U.arity => rvAppend u1 u2 (Fin.castAdd V.arity i)) = u1 :=
      funext (fun i => Fin.append_left u1 u2 i)
    have hR : (fun j : Fin V.arity => rvAppend u1 u2 (Fin.natAdd U.arity j)) = u2 :=
      funext (fun j => Fin.append_right u1 u2 j)
    exact ⟨hL.symm ▸ hu1, hR.symm ▸ hu2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(fun i => u (Fin.castAdd V.arity i), fun j => u (Fin.natAdd U.arity j)), h1, h2⟩, ?_⟩
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j

/-- When `U` and `V` both have `arity = 1` and identity inclusion `volume`, the product
`U.product V` also has identity volume map. -/
theorem rvProduct_volume_eq_self
    {U V : GammaGroundRVObject K₀.hc K₀.B_Γ 1}
    (hUar : U.arity = 1) (hVar : V.arity = 1)
    (hUvol : ∀ a : U.domain, (U.volume a).val = fun i => a.val (Fin.cast hUar.symm i))
    (hVvol : ∀ b : V.domain, (V.volume b).val = fun j => b.val (Fin.cast hVar.symm j))
    (a : (U.product V).domain) :
    ((U.product V).volume a).val =
      fun k : Fin (1 + 1) => a.val (Fin.cast (by omega : 1 + 1 = U.arity + V.arity) k) := by
  let ab := gammaGroundRVUnpack U.domain V.domain a
  have hab : rvAppend ab.val.1 ab.val.2 = a.val := by
    have h := (gammaGroundRVPack U.domain V.domain).toImage.apply_inverse
      ((gammaGroundRVPack U.domain V.domain).toImage_bijective
        (gammaGroundRVPack_injective U.domain V.domain)) a
    exact congrArg Subtype.val h
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · change rvAppend (U.volume ⟨ab.val.1, ab.property.1⟩).val
      (V.volume ⟨ab.val.2, ab.property.2⟩).val (Fin.castAdd 1 i) = _
    rw [rvAppend, Fin.append_left, hUvol, ← hab, rvAppend]
    have hcast : Fin.cast (by omega : 1 + 1 = U.arity + V.arity) (Fin.castAdd 1 i) =
        Fin.castAdd V.arity (Fin.cast hUar.symm i) := by
      ext; simp
    rw [hcast, Fin.append_left]
  · change rvAppend (U.volume ⟨ab.val.1, ab.property.1⟩).val
      (V.volume ⟨ab.val.2, ab.property.2⟩).val (Fin.natAdd 1 j) = _
    rw [rvAppend, Fin.append_right, hVvol, ← hab, rvAppend]
    have hcast : Fin.cast (by omega : 1 + 1 = U.arity + V.arity) (Fin.natAdd 1 j) =
        Fin.natAdd U.arity (Fin.cast hVar.symm j) := by
      ext; simp [hUar]
    rw [hcast, Fin.append_right]

/-! ### Part 4 · Global definable maps between `rawMixedSpace` -/

/-- Constant map sending any point of `rawMixedSpace k m` to `Fin.elim0 : rawRVSpace 0`. -/
def constRV0 (k m : ℕ) :
    Map (DefSet.univ (rawMixedSpace (M := N₀) k m) (K₀.S : Set N₀))
      (DefSet.univ (rawRVSpace (M := N₀) 0) (K₀.S : Set N₀)) :=
  Map.ofCodes (DefSet.univ (rawMixedSpace (M := N₀) k m) (K₀.S : Set N₀))
    (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (fun i => i.elim0)
    (fun _ => ⟨Fin.elim0, funext (fun i => i.elim0)⟩)
    (fun _ => funext (fun i => i.elim0))

/-- Global definable projection `rawMixedSpace k m → rawMixedSpace k 0` forgetting RV coordinates. -/
def mixedForgetRV (k m : ℕ) :
    Map (DefSet.univ (rawMixedSpace (M := N₀) k m) (K₀.S : Set N₀))
      (DefSet.univ (rawMixedSpace (M := N₀) k 0) (K₀.S : Set N₀)) :=
  ((universalProductFst (rawVFSpace (M := N₀) k) (rawRVSpace (M := N₀) m) (K₀.S : Set N₀)).pair
    (constRV0 k m)).toUniv

@[simp] theorem mixedForgetRV_apply (k m : ℕ)
    (q : DefSet.univ (rawMixedSpace (M := N₀) k m) (K₀.S : Set N₀)) :
    (mixedForgetRV k m q).val = (q.val.1, Fin.elim0) := rfl

/-- Global definable embedding `x ↦ ![x 0, 0]` from `rawVFSpace 1` into `rawVFSpace 2`. -/
def vfEmbedZero12 :
    Map (DefSet.univ (rawVFSpace (M := N₀) 1) (K₀.S : Set N₀))
      (DefSet.univ (rawVFSpace (M := N₀) 2) (K₀.S : Set N₀)) := by
  let F : (Fin 1 → N₀) → (Fin 2 → N₀) := fun z => ![z 0, Transfer.iVFZero]
  have hF : (K₀.S : Set N₀).DefinableMap LRV F := by
    intro i
    fin_cases i
    · exact Set.DefinableFun.proj LRV
    · exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := N₀) (L := LRV) Fn.vfZero)).comp
        (fun j : Fin 0 => j.elim0)
  have hdom : ∀ c : (rawVFSpace (M := N₀) 1).domain,
      F c.val ∈ (rawVFSpace (M := N₀) 2).domain := by
    intro c
    let x := (rawVFSpace (M := N₀) 1).decode c
    refine ⟨![x 0, 0], ?_⟩
    funext i
    fin_cases i
    · exact congrFun (Space.ofEmbedding_decode vfValues vfValues_injective
        (rawVFSpace (M := N₀) 1).domain_definable c) 0
    · rfl
  exact Map.ofCodes (DefSet.univ (rawVFSpace (M := N₀) 1) (K₀.S : Set N₀))
    (fun x => ![x 0, 0]) F hF hdom (fun c => by
      apply vfValues_injective
      funext i
      have hd2 := congrFun (Space.ofEmbedding_decode vfValues vfValues_injective
        (rawVFSpace (M := N₀) 2).domain_definable ⟨F c.val, hdom c⟩) i
      fin_cases i
      · exact hd2.trans (congrFun (Space.ofEmbedding_decode vfValues vfValues_injective
          (rawVFSpace (M := N₀) 1).domain_definable c) 0).symm
      · exact hd2)

/-- Global definable map `rawMixedSpace 1 1 → rawMixedSpace 2 0` sending `(![x], u) ↦ (![x, 0], ∅)`. -/
def mixedLiftAToVF2 :
    Map (DefSet.univ (rawMixedSpace (M := N₀) 1 1) (K₀.S : Set N₀))
      (DefSet.univ (rawMixedSpace (M := N₀) 2 0) (K₀.S : Set N₀)) :=
  ((vfEmbedZero12.comp
    (universalProductFst (rawVFSpace (M := N₀) 1) (rawRVSpace (M := N₀) 1) (K₀.S : Set N₀))).pair
    (constRV0 1 1)).toUniv

@[simp] theorem mixedLiftAToVF2_apply
    (q : DefSet.univ (rawMixedSpace (M := N₀) 1 1) (K₀.S : Set N₀)) :
    (mixedLiftAToVF2 q).val = (![q.val.1 0, 0], Fin.elim0) := rfl

/-- Global definable map `(x, y) ↦ (x * y, y)` on `rawVFSpace 2`. -/
def vfMulFirst :
    Map (DefSet.univ (rawVFSpace (M := N₀) 2) (K₀.S : Set N₀))
      (DefSet.univ (rawVFSpace (M := N₀) 2) (K₀.S : Set N₀)) := by
  let F : (Fin 2 → N₀) → (Fin 2 → N₀) := fun z => ![iVFMul (z 0) (z 1), z 1]
  have hF : (K₀.S : Set N₀).DefinableMap LRV F := by
    intro i
    fin_cases i
    · exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := N₀) (L := LRV) Fn.vfMul)).comp
        (show (K₀.S : Set N₀).DefinableMap LRV (fun z : Fin 2 → N₀ => ![z 0, z 1]) from
          fun j => by fin_cases j <;> exact Set.DefinableFun.proj LRV)
    · exact Set.DefinableFun.proj LRV
  have hdom : ∀ c : (rawVFSpace (M := N₀) 2).domain,
      F c.val ∈ (rawVFSpace (M := N₀) 2).domain := by
    intro c
    let cv : Fin 2 → N₀ := c.val
    let x : Fin 2 → VF N₀ := (rawVFSpace (M := N₀) 2).decode c
    have hx : vfValues x = cv :=
      Space.ofEmbedding_decode vfValues vfValues_injective (rawVFSpace (M := N₀) 2).domain_definable c
    refine ⟨![x 0 * x 1, x 1], ?_⟩
    funext i
    fin_cases i
    · change iVFMul (vfValues x 0) (vfValues x 1) = iVFMul (cv 0) (cv 1)
      rw [congrFun hx 0, congrFun hx 1]
    · exact congrFun hx 1
  exact Map.ofCodes (DefSet.univ (rawVFSpace (M := N₀) 2) (K₀.S : Set N₀))
    (fun x => ![x 0 * x 1, x 1]) F hF hdom (fun c => by
      let cv : Fin 2 → N₀ := c.val
      let x : Fin 2 → VF N₀ := (rawVFSpace (M := N₀) 2).decode c
      have hx : vfValues x = cv :=
        Space.ofEmbedding_decode vfValues vfValues_injective (rawVFSpace (M := N₀) 2).domain_definable c
      have hy : vfValues ((rawVFSpace (M := N₀) 2).decode ⟨F cv, hdom c⟩) = F cv :=
        Space.ofEmbedding_decode vfValues vfValues_injective
          (rawVFSpace (M := N₀) 2).domain_definable ⟨F cv, hdom c⟩
      apply vfValues_injective
      rw [hy]
      funext i
      fin_cases i
      · change iVFMul (cv 0) (cv 1) = iVFMul (vfValues x 0) (vfValues x 1)
        rw [← congrFun hx 0, ← congrFun hx 1]
      · exact (congrFun hx 1).symm)

/-- Global definable map `((x, y), ∅) ↦ ((x * y, y), ∅)` on `rawMixedSpace 2 0`. -/
def mixedMulFirst :
    Map (DefSet.univ (rawMixedSpace (M := N₀) 2 0) (K₀.S : Set N₀))
      (DefSet.univ (rawMixedSpace (M := N₀) 2 0) (K₀.S : Set N₀)) :=
  ((vfMulFirst.comp
    (universalProductFst (rawVFSpace (M := N₀) 2) (rawRVSpace (M := N₀) 0) (K₀.S : Set N₀))).pair
    (universalProductSnd (rawVFSpace (M := N₀) 2) (rawRVSpace (M := N₀) 0) (K₀.S : Set N₀))).toUniv

@[simp] theorem mixedMulFirst_apply
    (q : DefSet.univ (rawMixedSpace (M := N₀) 2 0) (K₀.S : Set N₀)) :
    (mixedMulFirst q).val = (![q.val.1 0 * q.val.1 1, q.val.1 1], q.val.2) := rfl

/-! ### Part 5 · Single-piece bounded Euler characteristic formula -/

/-- Evaluation of `chiB P₀` on a single `Γ`-piece via `GammaIteratedIntegral.integrateAll`. -/
theorem chiB_single_piece_eq_integrateAll {l : ℕ}
    (G : GammaGroundGammaPiece K₀.hc K₀.B_Γ l) :
    chiB P₀ (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single G))) =
      GammaIteratedIntegral.integrateAll P₀.h00 P₀.context.uncountable.le P₀.hs P₀.B_Γ
        P₀.context.small_real P₀.context.small_gamma EulerKind.bounded l
        (GammaIndicators.indicatorFamily P₀.B_Γ G.carrier
          ((Section3GammaCodeBridge.native_iff G.carrier).mp G.definable)) := by
  change Retraction.chartChi P₀ EulerKind.bounded
    ((Section3GammaRingEquivalences.ordinary P₀.hc P₀.B_Γ).symm
      (Section3GammaNativeClassCuts.ordinaryClass (GammaGroundGammaObject.single G))) = _
  rw [Section3GammaRingEquivalences.ordinary_symm_class]
  unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
  change Retraction.chartChi P₀ EulerKind.bounded
    (∑ i : Fin 1, GammaOrdinaryRing.objectClass
      (Section3GammaChartBridge.ordinaryFamily (GammaGroundGammaObject.single G) i)) = _
  rw [Fin.sum_univ_one]
  unfold Retraction.chartChi
  rw [GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one]
  rfl

/-- `chiBM` on a `puR`-trace of a `Γ`-object equals `chiB` on the `ℝ((t))`-object. -/
theorem chiBM_traceObj {l : ℕ} (I : GammaGroundGammaObject K₀.hc K₀.B_Γ l) :
    chiBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (of (traceGammaSemiringClass (M₀.gammaTraceObj I))) =
      chiB P₀ (of (gammaGroundGammaSemiringClass I)) := by
  have h := RingHom.congr_fun
    (chiBM_comp_gammaTraceRingHom M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma)
    (of (gammaGroundGammaSemiringClass I))
  simpa only [RingHom.comp_apply, gammaTraceRingHom_of, gammaTraceHom_class] using h

end Examples.Example322Integrals

open Examples.Example322Partition (A₀ N₀ K₀ P₀ M₀)
open Examples.Example322Integrals

/-! ### Part 6 · The `RES` objects and `Γ` intervals of Example 3.22 -/

/-- **Example 3.22 (`{x⁶ = rv(t)}` in `RES[1]`)**:
the `ℝ((t))`-definable `RES[1]` object `{u ∈ RV | u⁶ = rv(t)}` appearing in `∫_puR [A]` and
`∫_puR [B]`. -/
def example322ResA : GammaGroundRESObject K₀.hc K₀.B_Γ 1 := by
  let P : (Fin 1 → N₀) → Prop := fun z =>
    iRVMul (iRVMul (z 0) (z 0)) (iRVMul (iRVMul (z 0) (z 0)) (iRVMul (z 0) (z 0))) =
      K₀.rvUniformizer.val
  have hP : (K₀.S : Set N₀).Definable LRV {z : Fin 1 → N₀ | P z} := by
    have h0 : (K₀.S : Set N₀).DefinableFun LRV (fun z : Fin 1 → N₀ => z 0) :=
      Set.DefinableFun.proj LRV
    have h2 := rvDefFun_mul h0 h0
    have h6 := rvDefFun_mul h2 (rvDefFun_mul h2 h2)
    exact h6.ofPred_eq (rvDefFun_const K₀.rvUniformizer_mem_S)
  let dom := rawRVDefSet_of_raw P hP
  have hmem (u : Fin 1 → CanonicalRV.RVSort N₀) :
      u ∈ dom.carrier ↔ (u 0) ^ 6 = K₀.rvUniformizer := by
    change P (fun i => (u i).val) ↔ _
    rw [Subtype.ext_iff, rv_pow_six_val]
  let rvObj : GammaGroundRVObject K₀.hc K₀.B_Γ 1 :=
    { arity := 1
      domain := dom
      volume := GammaGroundMap.inclusion (fun _ _ => Set.mem_univ _)
      finite := GammaGroundMap.finiteFibres_of_injective (fun a b h =>
        Subtype.ext (congrArg (fun t : GammaGroundDefSet.univ K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) 1) => t.val) h))
      nonzero := fun a i => by
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        have h6 : (a.val 0) ^ 6 = K₀.rvUniformizer := (hmem a.val).mp a.property
        have hne : a.val 0 ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide)] at h6
          exact K₀.rvUniformizer_ne_zero h6.symm
        intro hz
        exact hne (Subtype.ext (hz.trans RVOperations.zero_val.symm)) }
  refine ⟨rvObj, ?_⟩
  apply (Set.finite_singleton (fun _ : Fin 1 => (rationalValue K₀ (1 / 6 : ℚ)).val)).subset
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_singleton_iff]
  funext i
  have hi : i = 0 := Fin.fin_one_eq_zero i
  subst hi
  have h6 : (u 0) ^ 6 = K₀.rvUniformizer := (hmem u).mp hu
  exact (vrv_pow_six_eq_tGamma_iff (u 0)).mp (by rw [h6, K₀.vrv_rvUniformizer])

theorem mem_example322ResA_iff (u : Fin 1 → CanonicalRV.RVSort N₀) :
    u ∈ example322ResA.obj.domain.carrier ↔ (u 0) ^ 6 = K₀.rvUniformizer := by
  change iRVMul (iRVMul (u 0).val (u 0).val)
      (iRVMul (iRVMul (u 0).val (u 0).val) (iRVMul (u 0).val (u 0).val)) = K₀.rvUniformizer.val ↔ _
  rw [Subtype.ext_iff, rv_pow_six_val]

/-- The `puR`-trace `[{x⁶ = rv(t)}]` in `RES_puR[1]`. -/
def example322TraceResA : TraceRESObj M₀ 1 := M₀.resTraceObj example322ResA

/-- Defining predicate of the `RES[2]` set `{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}`
with the sum taken in the residue line `L₁ = ValueLine K₀ 1`. -/
def example322ResCPred (u : Fin 2 → CanonicalRV.RVSort N₀) : Prop :=
  ∃ (h0 : Values.vrv (u 0) = (rationalValue K₀ (1 / 6 : ℚ)).val)
    (h1 : Values.vrv (u 1) = (rationalValue K₀ (1 / 3 : ℚ)).val),
    (mkValueLineOne ((u 0) ^ 6) ((vrv_pow_six_eq_tGamma_iff (u 0)).mpr h0) +
      mkValueLineOne ((u 0) ^ 2 * (u 1) ^ 2) ((vrv_x2y2_eq_tGamma_iff h0).mpr h1)).val =
        K₀.rvUniformizer

/-- Equivalent `ValuedModelMap.addK` form of `example322ResCPred`. -/
theorem example322ResCPred_iff (u : Fin 2 → CanonicalRV.RVSort N₀) :
    example322ResCPred u ↔
      Values.vrv (u 0) = (rationalValue K₀ (1 / 6 : ℚ)).val ∧
      Values.vrv (u 1) = (rationalValue K₀ (1 / 3 : ℚ)).val ∧
      ValuedModelMap.addK ((u 0) ^ 6 / K₀.rvUniformizer)
        (((u 0) ^ 2 * (u 1) ^ 2) / K₀.rvUniformizer) = 1 := by
  constructor
  · rintro ⟨h0, h1, hadd⟩
    exact ⟨h0, h1, (valueLineOne_add_eq_rvUniformizer_iff _ _).mp hadd⟩
  · rintro ⟨h0, h1, hadd⟩
    exact ⟨h0, h1, (valueLineOne_add_eq_rvUniformizer_iff _ _).mpr hadd⟩

/-- **Example 3.22 (`{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}` in `RES[2]`)**:
the `ℝ((t))`-definable `RES[2]` object appearing in `∫_puR [C]`, with `x⁶ + x²y²` evaluated via
`iKAdd` on the value-1 line `L₁ = ValueLine K₀ 1`. -/
def example322ResC : GammaGroundRESObject K₀.hc K₀.B_Γ 2 := by
  let d0 : GammaGroundDefSet K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) 2) :=
    GammaGroundDefSet.ofReal ⟨{u | Values.vrv (u 0) = (rationalValue K₀ (1 / 6 : ℚ)).val},
      Kummer.rawRV_coord_gamma_definable P₀ (0 : Fin 2) (rationalValue K₀ (1 / 6 : ℚ))
        (by simpa using rationalValue_definable K₀ 1 6)⟩
  let d1 : GammaGroundDefSet K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) 2) :=
    GammaGroundDefSet.ofReal ⟨{u | Values.vrv (u 1) = (rationalValue K₀ (1 / 3 : ℚ)).val},
      Kummer.rawRV_coord_gamma_definable P₀ (1 : Fin 2) (rationalValue K₀ (1 / 3 : ℚ))
        (by simpa using rationalValue_definable K₀ 1 3)⟩
  let Padd : (Fin 2 → N₀) → Prop := fun z =>
    iKAdd
      (iRVMul (iRVMul (iRVMul (z 0) (z 0)) (iRVMul (iRVMul (z 0) (z 0)) (iRVMul (z 0) (z 0))))
        (K₀.rvUniformizer⁻¹).val)
      (iRVMul (iRVMul (iRVMul (z 0) (z 0)) (iRVMul (z 1) (z 1))) (K₀.rvUniformizer⁻¹).val) =
      iRVOne
  have hPadd : (K₀.S : Set N₀).Definable LRV {z : Fin 2 → N₀ | Padd z} := by
    have hx : (K₀.S : Set N₀).DefinableFun LRV (fun z : Fin 2 → N₀ => z 0) :=
      Set.DefinableFun.proj LRV
    have hy : (K₀.S : Set N₀).DefinableFun LRV (fun z : Fin 2 → N₀ => z 1) :=
      Set.DefinableFun.proj LRV
    have hx2 := rvDefFun_mul hx hx
    have hy2 := rvDefFun_mul hy hy
    have hx6 := rvDefFun_mul hx2 (rvDefFun_mul hx2 hx2)
    have hx2y2 := rvDefFun_mul hx2 hy2
    have hinv := rvDefFun_const (n := 2) rvUniformizerInv_mem_S
    have hsum := rvDefFun_kAdd (rvDefFun_mul hx6 hinv) (rvDefFun_mul hx2y2 hinv)
    exact hsum.ofPred_eq rvDefFun_one
  let dAdd := rawRVDefSet_of_raw Padd hPadd
  let dom : GammaGroundDefSet K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) 2) := (d0.inter d1).inter dAdd
  have hmem (u : Fin 2 → CanonicalRV.RVSort N₀) :
      u ∈ dom.carrier ↔ example322ResCPred u := by
    rw [example322ResCPred_iff]
    change (Values.vrv (u 0) = (rationalValue K₀ (1 / 6 : ℚ)).val ∧
        Values.vrv (u 1) = (rationalValue K₀ (1 / 3 : ℚ)).val) ∧
      Padd (fun i => (u i).val) ↔ _
    rw [and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [Subtype.ext_iff, RVOperations.one_val]
    change Padd (fun i => (u i).val) ↔
      iKAdd ((u 0) ^ 6 / K₀.rvUniformizer).val (((u 0) ^ 2 * (u 1) ^ 2) / K₀.rvUniformizer).val =
        iRVOne
    rw [rv_div_unif_val, rv_div_unif_val, rv_pow_six_val, RVOperations.mul_val,
      rv_sq_val, rv_sq_val]
  let rvObj : GammaGroundRVObject K₀.hc K₀.B_Γ 2 :=
    { arity := 2
      domain := dom
      volume := GammaGroundMap.inclusion (fun _ _ => Set.mem_univ _)
      finite := GammaGroundMap.finiteFibres_of_injective (fun a b h =>
        Subtype.ext (congrArg (fun t : GammaGroundDefSet.univ K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) 2) => t.val) h))
      nonzero := fun a i => by
        obtain ⟨h0, h1, _⟩ := (hmem a.val).mp a.property
        fin_cases i
        · intro hz
          exact rv_ne_zero_of_vrv_eq h0 (Subtype.ext (hz.trans RVOperations.zero_val.symm))
        · intro hz
          exact rv_ne_zero_of_vrv_eq h1 (Subtype.ext (hz.trans RVOperations.zero_val.symm)) }
  refine ⟨rvObj, ?_⟩
  apply (Set.finite_singleton
    ![(rationalValue K₀ (1 / 6 : ℚ)).val, (rationalValue K₀ (1 / 3 : ℚ)).val]).subset
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨h0, h1, _⟩ := (hmem u).mp hu
  rw [Set.mem_singleton_iff]
  funext i
  fin_cases i <;> [exact h0; exact h1]

theorem mem_example322ResC_iff (u : Fin 2 → CanonicalRV.RVSort N₀) :
    u ∈ example322ResC.obj.domain.carrier ↔ example322ResCPred u := by
  rw [example322ResCPred_iff]
  change (Values.vrv (u 0) = (rationalValue K₀ (1 / 6 : ℚ)).val ∧
      Values.vrv (u 1) = (rationalValue K₀ (1 / 3 : ℚ)).val) ∧
    iKAdd
      (iRVMul (iRVMul (iRVMul (u 0).val (u 0).val)
          (iRVMul (iRVMul (u 0).val (u 0).val) (iRVMul (u 0).val (u 0).val)))
        (K₀.rvUniformizer⁻¹).val)
      (iRVMul (iRVMul (iRVMul (u 0).val (u 0).val) (iRVMul (u 1).val (u 1).val))
        (K₀.rvUniformizer⁻¹).val) = iRVOne ↔ _
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [Subtype.ext_iff, RVOperations.one_val]
  change _ ↔
    iKAdd ((u 0) ^ 6 / K₀.rvUniformizer).val (((u 0) ^ 2 * (u 1) ^ 2) / K₀.rvUniformizer).val =
      iRVOne
  rw [rv_div_unif_val, rv_div_unif_val, rv_pow_six_val, RVOperations.mul_val,
    rv_sq_val, rv_sq_val]

/-- The `puR`-trace `[{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}]` in `RES_puR[2]`. -/
def example322TraceResC : TraceRESObj M₀ 2 := M₀.resTraceObj example322ResC

/-- **Example 3.22 (`{x² = rv(t)}` in `RES[1]`)**:
the `ℝ((t))`-definable `RES[1]` object `{u ∈ RV | u² = rv(t)}` appearing in `∫_puR [D]`. -/
def example322ResD : GammaGroundRESObject K₀.hc K₀.B_Γ 1 := by
  let P : (Fin 1 → N₀) → Prop := fun z => iRVMul (z 0) (z 0) = K₀.rvUniformizer.val
  have hP : (K₀.S : Set N₀).Definable LRV {z : Fin 1 → N₀ | P z} := by
    have h0 : (K₀.S : Set N₀).DefinableFun LRV (fun z : Fin 1 → N₀ => z 0) :=
      Set.DefinableFun.proj LRV
    exact (rvDefFun_mul h0 h0).ofPred_eq (rvDefFun_const K₀.rvUniformizer_mem_S)
  let dom := rawRVDefSet_of_raw P hP
  have hmem (u : Fin 1 → CanonicalRV.RVSort N₀) :
      u ∈ dom.carrier ↔ (u 0) ^ 2 = K₀.rvUniformizer := by
    change P (fun i => (u i).val) ↔ _
    rw [Subtype.ext_iff, rv_sq_val]
  let rvObj : GammaGroundRVObject K₀.hc K₀.B_Γ 1 :=
    { arity := 1
      domain := dom
      volume := GammaGroundMap.inclusion (fun _ _ => Set.mem_univ _)
      finite := GammaGroundMap.finiteFibres_of_injective (fun a b h =>
        Subtype.ext (congrArg (fun t : GammaGroundDefSet.univ K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) 1) => t.val) h))
      nonzero := fun a i => by
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        have h2 : (a.val 0) ^ 2 = K₀.rvUniformizer := (hmem a.val).mp a.property
        have hne : a.val 0 ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide)] at h2
          exact K₀.rvUniformizer_ne_zero h2.symm
        intro hz
        exact hne (Subtype.ext (hz.trans RVOperations.zero_val.symm)) }
  refine ⟨rvObj, ?_⟩
  apply (Set.finite_singleton (fun _ : Fin 1 => (rationalValue K₀ (1 / 2 : ℚ)).val)).subset
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_singleton_iff]
  funext i
  have hi : i = 0 := Fin.fin_one_eq_zero i
  subst hi
  have h2 : (u 0) ^ 2 = K₀.rvUniformizer := (hmem u).mp hu
  exact (vrv_pow_two_eq_tGamma_iff (u 0)).mp (by rw [h2, K₀.vrv_rvUniformizer])

theorem mem_example322ResD_iff (u : Fin 1 → CanonicalRV.RVSort N₀) :
    u ∈ example322ResD.obj.domain.carrier ↔ (u 0) ^ 2 = K₀.rvUniformizer := by
  change iRVMul (u 0).val (u 0).val = K₀.rvUniformizer.val ↔ _
  rw [Subtype.ext_iff, rv_sq_val]

/-- The `puR`-trace `[{x² = rv(t)}]` in `RES_puR[1]`. -/
def example322TraceResD : TraceRESObj M₀ 1 := M₀.resTraceObj example322ResD

/-- **Example 3.22 (value-group ray `(1/3, ∞)`)**:
the definable `Γ`-piece `{γ ∈ Γ | 1/3 < γ}` appearing in `∫_puR [B]`. -/
def example322GammaPieceB : GammaGroundGammaPiece K₀.hc K₀.B_Γ 1 :=
  gammaGroundGammaTail (rationalValue K₀ (1 / 3 : ℚ))
    (by simpa using rationalValue_definable_B_Γ K₀ 1 3)

/-- The `Γ[1]` object `[(1/3, ∞)]` over `ℝ((t))`. -/
def example322GammaObjB : GammaGroundGammaObject K₀.hc K₀.B_Γ 1 :=
  GammaGroundGammaObject.single example322GammaPieceB

/-- The `puR`-trace `[(1/3, ∞)]` in `Γ_puR[1]`. -/
def example322TraceGammaB : TraceGammaObj M₀ 1 :=
  M₀.gammaTraceObj example322GammaObjB

/-- **Example 3.22 (open value-group interval `(1/6, 1/3)`)**:
the definable `Γ`-piece `{γ ∈ Γ | 1/6 < γ < 1/3}` appearing in `∫_puR [D]`. -/
def example322GammaPieceD : GammaGroundGammaPiece K₀.hc K₀.B_Γ 1 :=
  have h16 : GammaDefinableClosureAtBase K₀.B_Γ (rationalValue K₀ (1 / 6 : ℚ)) := by
    simpa using rationalValue_definable_B_Γ K₀ 1 6
  have h13 : GammaDefinableClosureAtBase K₀.B_Γ (rationalValue K₀ (1 / 3 : ℚ)) := by
    simpa using rationalValue_definable_B_Γ K₀ 1 3
  (gammaGroundGammaTail (rationalValue K₀ (1 / 6 : ℚ)) h16).inter
    ⟨{γ : Fin 1 → Values.Gamma (M := N₀) | γ 0 < rationalValue K₀ (1 / 3 : ℚ)},
      gammaGroundGammaPower_predicate_definable _
        ((FullGammaFunction.proj _ (0 : Fin 1)).lt
          (FullGammaFunction.constant (rationalValue K₀ (1 / 3 : ℚ))
            (integrationGammaDefinable h13)))⟩

theorem mem_example322GammaPieceD_iff (γ : Fin 1 → Values.Gamma (M := N₀)) :
    γ ∈ example322GammaPieceD.carrier ↔
      rationalValue K₀ (1 / 6 : ℚ) < γ 0 ∧ γ 0 < rationalValue K₀ (1 / 3 : ℚ) :=
  Iff.rfl

/-- The `Γ[1]` object `[(1/6, 1/3)]` over `ℝ((t))`. -/
def example322GammaObjD : GammaGroundGammaObject K₀.hc K₀.B_Γ 1 :=
  GammaGroundGammaObject.single example322GammaPieceD

/-- The `puR`-trace `[(1/6, 1/3)]` in `Γ_puR[1]`. -/
def example322TraceGammaD : TraceGammaObj M₀ 1 :=
  M₀.gammaTraceObj example322GammaObjD

/-! ### Part 7 · The definable bijection `(x, y) ↦ (xy, y)` for Piece `D` -/

/-- **Example 3.22 (target set for the change of variables on `D`)**:
the subset `{(x, y) ∈ ℳ² | rv(x²) = rv(t), 1/6 < v(y) < 1/3}` of `VF²`. -/
def example322SetDTarget : Set (Fin 2 → VF N₀) :=
  {p | p ∈ maximalIdealSq P₀ ∧
    rv N₀ ((p 0) ^ 2) = K₀.rvUniformizer ∧
    (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom (p 1) ∧
    Values.vfValueHom (p 1) < (rationalValue K₀ (1 / 3 : ℚ)).val}

/-- `example322SetDTarget` as a `GammaGroundFiniteVFObject` over `ℝ((t))`. -/
def example322VFObjDTarget : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ := by
  let tX0 : LRV.Term (Fin 2) := Term.var 0
  let tX1 : LRV.Term (Fin 2) := Term.var 1
  let tX0_2 : LRV.Term (Fin 2) := FiberDisc.termSq tX0
  let tX1_3 : LRV.Term (Fin 2) := Term.func Fn.vfMul ![tX1, FiberDisc.termSq tX1]
  let tX1_6 : LRV.Term (Fin 2) := FiberDisc.termPow6 tX1
  let fValLtT : (LRV.withConstants (K₀.S : Set N₀)).Formula (Fin 2) :=
    let r := Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.rvMap)
      ![Examples.Example322Partition.liftTerm tX1_3]
    ∼(Relations.formula₂ (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Rel.rvLe)
      Examples.Example322Partition.rvUniformizerTerm r)
  let φ : (LRV.withConstants (K₀.S : Set N₀)).Formula (Fin 2) :=
    (Examples.Example322Partition.formulaRvEqT tX0_2) ⊓
    (Examples.Example322Partition.formulaValGtT tX1_6) ⊓
    fValLtT
  refine Examples.Example322Partition.vfObjOfFormula example322SetDTarget φ (fun x => ?_)
  set v : Fin 2 → N₀ := fun i => (x i).val
  have hvx02 : tX0_2.realize v = ((x 0) ^ 2).val :=
    FiberDisc.realize_termSq v tX0 (x 0) rfl
  have hvx16 : tX1_6.realize v = ((x 1) ^ 6).val :=
    FiberDisc.realize_termPow6 v tX1 (x 1) rfl
  have hvx13 : tX1_3.realize v = ((x 1) ^ 3).val := by
    have hx12 := FiberDisc.realize_termSq v tX1 (x 1) rfl
    change Structure.funMap (L := LRV) Fn.vfMul
        (fun i => (![tX1, FiberDisc.termSq tX1] i).realize v) = ((x 1) ^ 3).val
    have heq : (fun i : Fin 2 => (![tX1, FiberDisc.termSq tX1] i).realize v) =
        ![(x 1).val, ((x 1) ^ 2).val] := by
      funext i; fin_cases i
      · rfl
      · exact hx12
    rw [heq]
    have h3 : (x 1) ^ 3 = x 1 * (x 1) ^ 2 := by ring
    rw [h3]; rfl
  have h1 : (Examples.Example322Partition.formulaRvEqT tX0_2).Realize v ↔
      rv N₀ ((x 0) ^ 2) = K₀.rvUniformizer :=
    Examples.Example322Partition.realize_formulaRvEqT v tX0_2 ((x 0) ^ 2) hvx02
  have h2 : (Examples.Example322Partition.formulaValGtT tX1_6).Realize v ↔
      K₀.tGamma.val < Values.vfValueHom ((x 1) ^ 6) :=
    Examples.Example322Partition.realize_formulaValGtT v tX1_6 ((x 1) ^ 6) hvx16
  have h3 : fValLtT.Realize v ↔ Values.vfValueHom ((x 1) ^ 3) < K₀.tGamma.val := by
    simp only [fValLtT, Formula.realize_not, Formula.realize_rel₂,
      Examples.Example322Partition.realize_rvMap_liftTerm v tX1_3 ((x 1) ^ 3) hvx13,
      Examples.Example322Partition.realize_rvUniformizerTerm]
    change ¬ iLe K₀.rvUniformizer.val (rv N₀ ((x 1) ^ 3)).val ↔ _
    rw [← Values.vrv_le_iff K₀.rvUniformizer (rv N₀ ((x 1) ^ 3)), K₀.vrv_rvUniformizer, not_le]
    rfl
  have hreal : φ.Realize v ↔
      rv N₀ ((x 0) ^ 2) = K₀.rvUniformizer ∧
      K₀.tGamma.val < Values.vfValueHom ((x 1) ^ 6) ∧
      Values.vfValueHom ((x 1) ^ 3) < K₀.tGamma.val := by
    simp only [φ, Formula.realize_inf, h1, h2, h3, and_assoc]
  rw [hreal]
  change _ ↔ (x ∈ maximalIdealSq P₀ ∧ rv N₀ ((x 0) ^ 2) = K₀.rvUniformizer ∧
    (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom (x 1) ∧
    Values.vfValueHom (x 1) < (rationalValue K₀ (1 / 3 : ℚ)).val)
  symm
  constructor
  · rintro ⟨_, hrv, hgt, hlt⟩
    have hy0 : x 1 ≠ 0 := by
      intro h0
      rw [h0, map_zero, ← Values.infinity_eq_zero] at hlt
      exact not_lt_of_ge (Values.le_infinity _) hlt
    have hv3_lt : Values.vfValueHom ((x 1) ^ 3) < K₀.tGamma.val := by
      let γ : Values.Gamma (M := N₀) :=
        ⟨Values.vfValueHom (x 1), ne_of_lt ((Examples.Example322Partition.vfValueHom_lt_infinity_iff _).mpr hy0)⟩
      have hγlt : γ < rationalValue K₀ (1 / 3 : ℚ) := hlt
      have hpow : γ ^ 3 < K₀.tGamma := by
        rw [← rat_one_third_pow_three]
        exact lt_of_le_of_ne (pow_le_pow_left' hγlt.le 3) (fun heq =>
          hγlt.ne (Kummer.gamma_pow_injective (by decide : (3 : ℕ) ≠ 0) heq))
      rw [map_pow]
      exact (Kummer.gamma_val_pow γ 3).symm ▸ hpow
    exact ⟨hrv, (vfValueHom_pow_six_gt_tGamma_iff hy0).mpr hgt, hv3_lt⟩
  · rintro ⟨hrv, hgt6, hlt3⟩
    have hy0 : x 1 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), map_zero, ← Values.infinity_eq_zero] at hlt3
      exact not_lt_of_ge (Values.le_infinity _) hlt3
    have hgt : (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom (x 1) :=
      (vfValueHom_pow_six_gt_tGamma_iff hy0).mp hgt6
    have hlt : Values.vfValueHom (x 1) < (rationalValue K₀ (1 / 3 : ℚ)).val := by
      let γ : Values.Gamma (M := N₀) :=
        ⟨Values.vfValueHom (x 1), ne_of_lt ((Examples.Example322Partition.vfValueHom_lt_infinity_iff _).mpr hy0)⟩
      have hγ3 : γ ^ 3 < K₀.tGamma := by
        change (γ ^ 3).val < K₀.tGamma.val
        rw [Kummer.gamma_val_pow, ← map_pow]
        exact hlt3
      rw [← rat_one_third_pow_three] at hγ3
      change γ < rationalValue K₀ (1 / 3 : ℚ)
      by_contra hle
      exact not_lt_of_ge (pow_le_pow_left' (not_lt.mp hle) 3) hγ3
    have hx0_val : Values.vfValueHom (x 0) = (rationalValue K₀ (1 / 2 : ℚ)).val := by
      have hrv2 : Values.vrv ((rv N₀ (x 0)) ^ 2) = K₀.tGamma.val := by
        have : (rv N₀ (x 0)) ^ 2 = rv N₀ ((x 0) ^ 2) := (map_pow RVOperations.rvHom (x 0) 2).symm
        rw [this]
        exact (Examples.Example322Partition.vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
      exact (vrv_pow_two_eq_tGamma_iff (rv N₀ (x 0))).mp hrv2
    have hx0M : P₀.v (x 0) < 1 := by
      apply (Examples.Example322Partition.v_lt_one_iff_one_lt_vfValueHom P₀ (x 0)).mpr
      rw [hx0_val]
      exact one_lt_rat_half
    have hx1M : P₀.v (x 1) < 1 := by
      apply (Examples.Example322Partition.v_lt_one_iff_one_lt_vfValueHom P₀ (x 1)).mpr
      exact lt_trans one_lt_rat_sixth hgt
    exact ⟨⟨hx0M, hx1M⟩, hrv, hgt, hlt⟩

/-- The `puR`-trace of `example322VFObjDTarget` in `VF_puR`. -/
def example322PieceDTarget : TraceVFObj M₀ :=
  M₀.vfTraceObj example322VFObjDTarget

/-- **Example 3.22 (change-of-variables bijection `(x, y) ↦ (xy, y)` on `D`)**:
the `ℝ((t))`-definable bijection `(x, y) ↦ (xy, y)` from `D` onto
`{(x, y) ∈ ℳ² | rv(x²) = rv(t), 1/6 < v(y) < 1/3}`. -/
def example322BijectionD : example322VFObjD ≅ example322VFObjDTarget := by
  let f : GammaGroundBijection example322VFObjD.domain example322VFObjDTarget.domain :=
    { map := GammaGroundMap.ofGlobal _ _ mixedMulFirst (fun q => by
        let p : Fin 2 → VF N₀ := q.val.1
        change ![p 0 * p 1, p 1] ∈ example322SetDTarget
        have hD : K₀.tGamma.val < Values.vfValueHom ((p 0) ^ 6) ∧
            K₀.tGamma.val < Values.vfValueHom ((p 1) ^ 6) ∧
            rv N₀ ((p 0) ^ 2 * (p 1) ^ 2) = K₀.rvUniformizer := q.property
        obtain ⟨hy0, hrv, hgt, hlt⟩ := (pieceD_cond_iff (p 0) (p 1)).mp hD
        have hxy_val : Values.vfValueHom (p 0 * p 1) =
            (rationalValue K₀ (1 / 2 : ℚ)).val := by
          have hrv2 : Values.vrv ((rv N₀ (p 0 * p 1)) ^ 2) = K₀.tGamma.val := by
            have : (rv N₀ (p 0 * p 1)) ^ 2 = rv N₀ ((p 0 * p 1) ^ 2) :=
              (map_pow RVOperations.rvHom _ 2).symm
            rw [this]
            exact (Examples.Example322Partition.vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
          exact (vrv_pow_two_eq_tGamma_iff _).mp hrv2
        have hm0 : P₀.v (p 0 * p 1) < 1 := by
          apply (Examples.Example322Partition.v_lt_one_iff_one_lt_vfValueHom P₀ _).mpr
          rw [hxy_val]
          exact one_lt_rat_half
        have hm1 : P₀.v (p 1) < 1 := by
          apply (Examples.Example322Partition.v_lt_one_iff_one_lt_vfValueHom P₀ _).mpr
          exact lt_trans one_lt_rat_sixth hgt
        exact ⟨⟨hm0, hm1⟩, hrv, hgt, hlt⟩)
      bijective := by
        constructor
        · intro a b hab
          let pa : Fin 2 → VF N₀ := a.val.1
          let pb : Fin 2 → VF N₀ := b.val.1
          have h1 : pa 0 * pa 1 = pb 0 * pb 1 :=
            congrArg (fun q : example322VFObjDTarget.domain => q.val.1 (0 : Fin 2)) hab
          have h2 : pa 1 = pb 1 :=
            congrArg (fun q : example322VFObjDTarget.domain => q.val.1 (1 : Fin 2)) hab
          have hy0 : pa 1 ≠ 0 :=
            ((pieceD_cond_iff (pa 0) (pa 1)).mp a.property).1
          have hx : pa 0 = pb 0 := mul_right_cancel₀ hy0 (h2 ▸ h1)
          apply Subtype.ext
          apply Prod.ext
          · funext i
            fin_cases i <;> [exact hx; exact h2]
          · funext i; exact i.elim0
        · intro b
          let pb : Fin 2 → VF N₀ := b.val.1
          obtain ⟨_, hrv, hgt, hlt⟩ := (b.property : pb ∈ example322SetDTarget)
          have hlt' : Values.vfValueHom (pb 1) < (rationalValue K₀ (1 / 3 : ℚ)).val := hlt
          have hy0 : pb 1 ≠ 0 := by
            intro h0
            rw [h0, map_zero, ← Values.infinity_eq_zero] at hlt'
            exact not_lt_of_ge (Values.le_infinity _) hlt'
          let x : VF N₀ := pb 0 / pb 1
          let y : VF N₀ := pb 1
          have hxy : x * y = pb 0 := div_mul_cancel₀ (pb 0) hy0
          have ha_mem : (![x, y], Fin.elim0) ∈ example322VFObjD.domain.carrier := by
            change K₀.tGamma.val < Values.vfValueHom (x ^ 6) ∧
              K₀.tGamma.val < Values.vfValueHom (y ^ 6) ∧
              rv N₀ (x ^ 2 * y ^ 2) = K₀.rvUniformizer
            exact (pieceD_cond_iff x y).mpr ⟨hy0, by rw [hxy]; exact hrv, hgt, hlt⟩
          refine ⟨⟨(![x, y], Fin.elim0), ha_mem⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · funext i
            fin_cases i
            · exact hxy
            · rfl
          · funext i; exact i.elim0 }
  exact asIso (show example322VFObjD ⟶ example322VFObjDTarget from f)

/-- Explicit action of `example322BijectionD`: `(x, y) ↦ (xy, y)`. -/
theorem example322BijectionD_apply (q : example322VFObjD.domain) :
    (example322BijectionD.hom.map q).val =
      (![q.val.1 (0 : Fin 2) * q.val.1 (1 : Fin 2), q.val.1 (1 : Fin 2)], q.val.2) := rfl

/-- The `puR`-trace isomorphism `D(puR) ≅ {(x, y) ∈ ℳ² | rv(x²) = rv(t), 1/6 < v(y) < 1/3}(puR)`
induced by `(x, y) ↦ (xy, y)`. -/
def example322TraceBijectionD : example322PieceD ≅ example322PieceDTarget :=
  M₀.vfTraceFunctor.mapIso example322BijectionD

/-! ### Part 8 · Lifting isomorphisms and the four motivic integrals in `K RV_puR[*]/(P − 1)` -/

/-- Lifting isomorphism `𝕃({x⁶ = rv(t)}) ≅ A` in `VF_*`. -/
def example322LiftIsoA :
    gammaGroundObjectLiftFinite example322ResA.obj ≅ example322VFObjA := by
  let f : GammaGroundBijection (gammaGroundObjectLift example322ResA.obj)
      example322VFObjA.domain :=
    { map := GammaGroundMap.ofGlobal _ _ mixedLiftAToVF2 (fun q => by
        change ![q.val.1 0, 0] ∈ example322SetA
        obtain ⟨u, _, hvol⟩ := q.property
        let uv : Fin 1 → CanonicalRV.RVSort N₀ := u.val
        have hu6 : (uv 0) ^ 6 = K₀.rvUniformizer :=
          (mem_example322ResA_iff uv).mp u.property
        have hrv0 : rv N₀ (q.val.1 0) = uv 0 := (congrFun hvol 0).symm
        refine ⟨rfl, ?_⟩
        change RVOperations.rvHom ((q.val.1 0) ^ 6) = K₀.rvUniformizer
        rw [map_pow]
        change (rv N₀ (q.val.1 0)) ^ 6 = K₀.rvUniformizer
        rw [hrv0]
        exact hu6)
      bijective := by
        constructor
        · intro a b hab
          have hx0 : a.val.1 0 = b.val.1 0 :=
            congrArg (fun q : example322VFObjA.domain => q.val.1 (0 : Fin 2)) hab
          have hx : a.val.1 = b.val.1 := by
            funext i; have hi : i = 0 := Fin.fin_one_eq_zero i; subst hi; exact hx0
          obtain ⟨ua, hua, hvola⟩ := a.property
          obtain ⟨ub, hub, hvolb⟩ := b.property
          have hu : a.val.2 = b.val.2 := by
            rw [← hua, ← hub]
            exact hvola.trans (by rw [hx]; exact hvolb.symm)
          exact Subtype.ext (Prod.ext hx hu)
        · intro b
          let pb : Fin 2 → VF N₀ := b.val.1
          obtain ⟨hb1, hbrv⟩ := (b.property : pb ∈ example322SetA)
          let x : VF N₀ := pb 0
          let u : Fin 1 → CanonicalRV.RVSort N₀ := ![rv N₀ x]
          have hu_mem : u ∈ example322ResA.obj.domain.carrier := by
            rw [mem_example322ResA_iff]
            change (RVOperations.rvHom x) ^ 6 = K₀.rvUniformizer
            rw [← map_pow]
            exact hbrv
          have hlift_mem : (![x], u) ∈ (gammaGroundObjectLift example322ResA.obj).carrier :=
            ⟨⟨u, hu_mem⟩, rfl, by
              funext i
              have hi : i = 0 := Fin.fin_one_eq_zero i
              subst hi; rfl⟩
          refine ⟨⟨(![x], u), hlift_mem⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · funext i
            fin_cases i
            · rfl
            · exact hb1.symm
          · funext i; exact i.elim0 }
  exact asIso (show gammaGroundObjectLiftFinite example322ResA.obj ⟶ example322VFObjA from f)

/-- Lifting isomorphism `𝕃({x⁶ = rv(t)} × (1/3, ∞)^♯) ≅ B` in `VF_*`. -/
def example322LiftIsoB :
    gammaGroundObjectLiftFinite
        (example322ResA.obj.product (gammaGroundGammaRVCodeLift example322GammaPieceB)) ≅
      example322VFObjB := by
  let U := example322ResA.obj
  let V := gammaGroundGammaRVCodeLift example322GammaPieceB
  have hvol : ∀ a : (U.product V).domain, ((U.product V).volume a).val = a.val := fun a =>
    rvProduct_volume_eq_self (U := U) (V := V) rfl rfl (fun _ => rfl) (fun _ => rfl) a
  let f : GammaGroundBijection (gammaGroundObjectLift (U.product V))
      example322VFObjB.domain :=
    { map := GammaGroundMap.ofGlobal _ _ (mixedForgetRV 2 2) (fun q => by
        let p : Fin 2 → VF N₀ := q.val.1
        change p ∈ example322SetB
        obtain ⟨u, _, hqu⟩ := q.property
        rw [hvol u] at hqu
        let uv : Fin 2 → CanonicalRV.RVSort N₀ := u.val
        obtain ⟨huA, huB⟩ := (mem_rvProduct_domain_11 (U := U) (V := V) uv).mp u.property
        have h0 : rv N₀ (p 0) = uv 0 := (congrFun hqu (0 : Fin 2)).symm
        have h1 : rv N₀ (p 1) = uv 1 := (congrFun hqu (1 : Fin 2)).symm
        have hrv6 : rv N₀ ((p 0) ^ 6) = K₀.rvUniformizer := by
          change RVOperations.rvHom ((p 0) ^ 6) = K₀.rvUniformizer
          rw [map_pow]
          change (rv N₀ (p 0)) ^ 6 = K₀.rvUniformizer
          rw [h0]
          exact (mem_example322ResA_iff _).mp huA
        obtain ⟨hv1, htail⟩ := (mem_gammaGroundGammaRVCodeLift_1 example322GammaPieceB _).mp huB
        have hy0 : p 1 ≠ 0 := by
          intro hzero
          apply hv1
          change Values.vrv (uv 1) = Values.infinity
          have hrv0 : rv N₀ (0 : VF N₀) = 0 := RVOperations.rv_zero
          rw [← h1, hzero, hrv0, RVOperations.vrv_zero, Values.infinity_eq_zero]
        have hy_gt : (rationalValue K₀ (1 / 3 : ℚ)).val < Values.vfValueHom (p 1) := by
          change (rationalValue K₀ (1 / 3 : ℚ)).val < Values.vrv (rv N₀ (p 1))
          rw [h1]
          exact htail
        have hcond := (pieceB_cond_iff hrv6).mpr ⟨hy0, hy_gt⟩
        exact ⟨hcond.1, hcond.2, hrv6⟩)
      bijective := by
        constructor
        · intro a b hab
          have hx : a.val.1 = b.val.1 := congrArg (fun q : example322VFObjB.domain => q.val.1) hab
          obtain ⟨ua, hua, hvola⟩ := a.property
          obtain ⟨ub, hub, hvolb⟩ := b.property
          rw [hvol ua] at hvola
          rw [hvol ub] at hvolb
          have hu : a.val.2 = b.val.2 := by
            rw [← hua, ← hub]
            exact hvola.trans (by rw [hx]; exact hvolb.symm)
          exact Subtype.ext (Prod.ext hx hu)
        · intro b
          let pb : Fin 2 → VF N₀ := b.val.1
          obtain ⟨hy6, hx2y2, hrv6⟩ := (b.property : pb ∈ example322SetB)
          obtain ⟨hy0, hy_gt⟩ := (pieceB_cond_iff hrv6).mp ⟨hy6, hx2y2⟩
          let u : Fin 2 → CanonicalRV.RVSort N₀ := tupleRV N₀ pb
          have huA : (fun i : Fin 1 => u (Fin.castAdd 1 i)) ∈ U.domain.carrier := by
            rw [mem_example322ResA_iff]
            change (RVOperations.rvHom (pb 0)) ^ 6 = K₀.rvUniformizer
            rw [← map_pow]
            exact hrv6
          have huB : (fun j : Fin 1 => u (Fin.natAdd 1 j)) ∈ V.domain.carrier := by
            rw [mem_gammaGroundGammaRVCodeLift_1]
            have hv1 : Values.vrv (u 1) ≠ Values.infinity :=
              ne_of_lt ((Examples.Example322Partition.vfValueHom_lt_infinity_iff (pb 1)).mpr hy0)
            exact ⟨hv1, hy_gt⟩
          have hu_mem : u ∈ (U.product V).domain.carrier :=
            (mem_rvProduct_domain_11 (U := U) (V := V) u).mpr ⟨huA, huB⟩
          have hlift_mem : (pb, u) ∈ (gammaGroundObjectLift (U.product V)).carrier :=
            ⟨⟨u, hu_mem⟩, rfl, hvol ⟨u, hu_mem⟩⟩
          refine ⟨⟨(pb, u), hlift_mem⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · funext i; exact i.elim0 }
  exact asIso (show gammaGroundObjectLiftFinite (U.product V) ⟶ example322VFObjB from f)

/-- Lifting isomorphism `𝕃({(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}) ≅ C` in `VF_*`. -/
def example322LiftIsoC :
    gammaGroundObjectLiftFinite example322ResC.obj ≅ example322VFObjC := by
  let f : GammaGroundBijection (gammaGroundObjectLift example322ResC.obj)
      example322VFObjC.domain :=
    { map := GammaGroundMap.ofGlobal _ _ (mixedForgetRV 2 2) (fun q => by
        let p : Fin 2 → VF N₀ := q.val.1
        change p ∈ example322SetC
        obtain ⟨u, _, hqu⟩ := q.property
        let uv : Fin 2 → CanonicalRV.RVSort N₀ := u.val
        have h0 : rv N₀ (p 0) = uv 0 := (congrFun hqu 0).symm
        have h1 : rv N₀ (p 1) = uv 1 := (congrFun hqu 1).symm
        obtain ⟨hv0, hv1, hadd⟩ := (mem_example322ResC_iff uv).mp u.property
        have hx6_val : Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val := by
          change Values.vrv (RVOperations.rvHom ((p 0) ^ 6)) = K₀.tGamma.val
          rw [map_pow]
          change Values.vrv ((rv N₀ (p 0)) ^ 6) = K₀.tGamma.val
          rw [h0]
          exact (vrv_pow_six_eq_tGamma_iff (uv 0)).mpr hv0
        have hx2y2_val : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val := by
          change Values.vrv (RVOperations.rvHom ((p 0) ^ 2 * (p 1) ^ 2)) = K₀.tGamma.val
          rw [map_mul, map_pow, map_pow]
          change Values.vrv ((rv N₀ (p 0)) ^ 2 * (rv N₀ (p 1)) ^ 2) = K₀.tGamma.val
          rw [h0, h1]
          exact (vrv_x2y2_eq_tGamma_iff hv0).mpr hv1
        refine ⟨hx6_val, hx2y2_val, ?_⟩
        rw [vf_add_rv_eq_rvUniformizer_iff_valueLineOne hx6_val hx2y2_val]
        have hpow6 : rv N₀ ((p 0) ^ 6) = (uv 0) ^ 6 := by
          change RVOperations.rvHom ((p 0) ^ 6) = (uv 0) ^ 6
          rw [map_pow]
          exact congrArg (· ^ 6) h0
        have hpow22 : rv N₀ ((p 0) ^ 2 * (p 1) ^ 2) = (uv 0) ^ 2 * (uv 1) ^ 2 := by
          change RVOperations.rvHom ((p 0) ^ 2 * (p 1) ^ 2) = _
          rw [map_mul, map_pow, map_pow]
          exact congrArg₂ (fun a b => a ^ 2 * b ^ 2) h0 h1
        have heq :
            mkValueLineOne (rv N₀ ((p 0) ^ 6)) hx6_val +
              mkValueLineOne (rv N₀ ((p 0) ^ 2 * (p 1) ^ 2)) hx2y2_val =
            mkValueLineOne ((uv 0) ^ 6) ((vrv_pow_six_eq_tGamma_iff _).mpr hv0) +
              mkValueLineOne ((uv 0) ^ 2 * (uv 1) ^ 2) ((vrv_x2y2_eq_tGamma_iff hv0).mpr hv1) := by
          congr 1 <;> apply Subtype.ext <;> [exact hpow6; exact hpow22]
        rw [heq]
        exact hadd)
      bijective := by
        constructor
        · intro a b hab
          have hx : a.val.1 = b.val.1 := congrArg (fun q : example322VFObjC.domain => q.val.1) hab
          obtain ⟨ua, hua, hvola⟩ := a.property
          obtain ⟨ub, hub, hvolb⟩ := b.property
          have hu : a.val.2 = b.val.2 := by
            rw [← hua, ← hub]
            exact hvola.trans (by rw [hx]; exact hvolb.symm)
          exact Subtype.ext (Prod.ext hx hu)
        · intro b
          let pb : Fin 2 → VF N₀ := b.val.1
          obtain ⟨hx6_val, hx2y2_val, hrv_sum⟩ := (b.property : pb ∈ example322SetC)
          let u : Fin 2 → CanonicalRV.RVSort N₀ := tupleRV N₀ pb
          have hpow6 : rv N₀ ((pb 0) ^ 6) = (u 0) ^ 6 := map_pow RVOperations.rvHom _ 6
          have hpow22 : rv N₀ ((pb 0) ^ 2 * (pb 1) ^ 2) = (u 0) ^ 2 * (u 1) ^ 2 := by
            change RVOperations.rvHom ((pb 0) ^ 2 * (pb 1) ^ 2) = _
            rw [map_mul, map_pow, map_pow]; rfl
          have hv0 : Values.vrv (u 0) = (rationalValue K₀ (1 / 6 : ℚ)).val :=
            (vrv_pow_six_eq_tGamma_iff (u 0)).mp (hpow6 ▸ hx6_val)
          have hv1 : Values.vrv (u 1) = (rationalValue K₀ (1 / 3 : ℚ)).val :=
            (vrv_x2y2_eq_tGamma_iff hv0).mp (hpow22 ▸ hx2y2_val)
          have hadd_vl := (vf_add_rv_eq_rvUniformizer_iff_valueLineOne hx6_val hx2y2_val).mp hrv_sum
          have hu_mem : u ∈ example322ResC.obj.domain.carrier := by
            rw [mem_example322ResC_iff]
            refine ⟨hv0, hv1, ?_⟩
            have heq :
                mkValueLineOne ((u 0) ^ 6) ((vrv_pow_six_eq_tGamma_iff _).mpr hv0) +
                  mkValueLineOne ((u 0) ^ 2 * (u 1) ^ 2) ((vrv_x2y2_eq_tGamma_iff hv0).mpr hv1) =
                mkValueLineOne (rv N₀ ((pb 0) ^ 6)) hx6_val +
                  mkValueLineOne (rv N₀ ((pb 0) ^ 2 * (pb 1) ^ 2)) hx2y2_val := by
              congr 1 <;> apply Subtype.ext <;> [exact hpow6.symm; exact hpow22.symm]
            rw [heq]
            exact hadd_vl
          refine ⟨⟨(pb, u), ⟨⟨u, hu_mem⟩, rfl, rfl⟩⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · funext i; exact i.elim0 }
  exact asIso (show gammaGroundObjectLiftFinite example322ResC.obj ⟶ example322VFObjC from f)

/-- Lifting isomorphism `𝕃({x² = rv(t)} × (1/6, 1/3)^♯) ≅ example322VFObjDTarget` in `VF_*`. -/
def example322LiftIsoDTarget :
    gammaGroundObjectLiftFinite
        (example322ResD.obj.product (gammaGroundGammaRVCodeLift example322GammaPieceD)) ≅
      example322VFObjDTarget := by
  let U := example322ResD.obj
  let V := gammaGroundGammaRVCodeLift example322GammaPieceD
  have hvol : ∀ a : (U.product V).domain, ((U.product V).volume a).val = a.val := fun a =>
    rvProduct_volume_eq_self (U := U) (V := V) rfl rfl (fun _ => rfl) (fun _ => rfl) a
  let f : GammaGroundBijection (gammaGroundObjectLift (U.product V))
      example322VFObjDTarget.domain :=
    { map := GammaGroundMap.ofGlobal _ _ (mixedForgetRV 2 2) (fun q => by
        let p : Fin 2 → VF N₀ := q.val.1
        change p ∈ example322SetDTarget
        obtain ⟨u, _, hqu⟩ := q.property
        rw [hvol u] at hqu
        let uv : Fin 2 → CanonicalRV.RVSort N₀ := u.val
        obtain ⟨huD, huI⟩ := (mem_rvProduct_domain_11 (U := U) (V := V) uv).mp u.property
        have h0 : rv N₀ (p 0) = uv 0 := (congrFun hqu (0 : Fin 2)).symm
        have h1 : rv N₀ (p 1) = uv 1 := (congrFun hqu (1 : Fin 2)).symm
        have hrv2 : rv N₀ ((p 0) ^ 2) = K₀.rvUniformizer := by
          change RVOperations.rvHom ((p 0) ^ 2) = K₀.rvUniformizer
          rw [map_pow]
          change (rv N₀ (p 0)) ^ 2 = K₀.rvUniformizer
          rw [h0]
          exact (mem_example322ResD_iff _).mp huD
        obtain ⟨_, hgt, hlt⟩ := (mem_gammaGroundGammaRVCodeLift_1 example322GammaPieceD _).mp huI
        have hy_gt : (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vfValueHom (p 1) := by
          change (rationalValue K₀ (1 / 6 : ℚ)).val < Values.vrv (rv N₀ (p 1))
          rw [h1]; exact hgt
        have hy_lt : Values.vfValueHom (p 1) < (rationalValue K₀ (1 / 3 : ℚ)).val := by
          change Values.vrv (rv N₀ (p 1)) < (rationalValue K₀ (1 / 3 : ℚ)).val
          rw [h1]; exact hlt
        have hx0_val : Values.vfValueHom (p 0) = (rationalValue K₀ (1 / 2 : ℚ)).val := by
          have h2 : Values.vrv ((rv N₀ (p 0)) ^ 2) = K₀.tGamma.val := by
            have : (rv N₀ (p 0)) ^ 2 = rv N₀ ((p 0) ^ 2) :=
              (map_pow RVOperations.rvHom _ 2).symm
            rw [this]
            exact (Examples.Example322Partition.vfValueHom_eq_of_rv_eq hrv2).trans K₀.vrv_rvUniformizer
          exact (vrv_pow_two_eq_tGamma_iff _).mp h2
        have hm0 : P₀.v (p 0) < 1 := by
          apply (Examples.Example322Partition.v_lt_one_iff_one_lt_vfValueHom P₀ _).mpr
          rw [hx0_val]; exact one_lt_rat_half
        have hm1 : P₀.v (p 1) < 1 := by
          apply (Examples.Example322Partition.v_lt_one_iff_one_lt_vfValueHom P₀ _).mpr
          exact lt_trans one_lt_rat_sixth hy_gt
        exact ⟨⟨hm0, hm1⟩, hrv2, hy_gt, hy_lt⟩)
      bijective := by
        constructor
        · intro a b hab
          have hx : a.val.1 = b.val.1 :=
            congrArg (fun q : example322VFObjDTarget.domain => q.val.1) hab
          obtain ⟨ua, hua, hvola⟩ := a.property
          obtain ⟨ub, hub, hvolb⟩ := b.property
          rw [hvol ua] at hvola
          rw [hvol ub] at hvolb
          have hu : a.val.2 = b.val.2 := by
            rw [← hua, ← hub]
            exact hvola.trans (by rw [hx]; exact hvolb.symm)
          exact Subtype.ext (Prod.ext hx hu)
        · intro b
          let pb : Fin 2 → VF N₀ := b.val.1
          obtain ⟨_, hrv2, hy_gt, hy_lt⟩ := (b.property : pb ∈ example322SetDTarget)
          let u : Fin 2 → CanonicalRV.RVSort N₀ := tupleRV N₀ pb
          have huD : (fun i : Fin 1 => u (Fin.castAdd 1 i)) ∈ U.domain.carrier := by
            rw [mem_example322ResD_iff]
            change (RVOperations.rvHom (pb 0)) ^ 2 = K₀.rvUniformizer
            rw [← map_pow]
            exact hrv2
          have huI : (fun j : Fin 1 => u (Fin.natAdd 1 j)) ∈ V.domain.carrier := by
            rw [mem_gammaGroundGammaRVCodeLift_1]
            have hy_lt' : Values.vfValueHom (pb 1) < (rationalValue K₀ (1 / 3 : ℚ)).val := hy_lt
            have hy0 : pb 1 ≠ 0 := by
              intro h0
              rw [h0, map_zero, ← Values.infinity_eq_zero] at hy_lt'
              exact not_lt_of_ge (Values.le_infinity _) hy_lt'
            have hv1 : Values.vrv (u 1) ≠ Values.infinity :=
              ne_of_lt ((Examples.Example322Partition.vfValueHom_lt_infinity_iff (pb 1)).mpr hy0)
            exact ⟨hv1, hy_gt, hy_lt⟩
          have hu_mem : u ∈ (U.product V).domain.carrier :=
            (mem_rvProduct_domain_11 (U := U) (V := V) u).mpr ⟨huD, huI⟩
          have hlift_mem : (pb, u) ∈ (gammaGroundObjectLift (U.product V)).carrier :=
            ⟨⟨u, hu_mem⟩, rfl, hvol ⟨u, hu_mem⟩⟩
          refine ⟨⟨(pb, u), hlift_mem⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · funext i; exact i.elim0 }
  exact asIso (show gammaGroundObjectLiftFinite (U.product V) ⟶ example322VFObjDTarget from f)

/-- Lifting isomorphism `𝕃({x² = rv(t)} × (1/6, 1/3)^♯) ≅ D` in `VF_*`, obtained by composing
`example322LiftIsoDTarget` with `example322BijectionD.symm`. -/
def example322LiftIsoD :
    gammaGroundObjectLiftFinite
        (example322ResD.obj.product (gammaGroundGammaRVCodeLift example322GammaPieceD)) ≅
      example322VFObjD :=
  example322LiftIsoDTarget ≪≫ example322BijectionD.symm

/-- **Example 3.22 (`∫_puR [A] = [{x⁶ = rv(t)}]`)**:
in `K RV_puR[*]/(P − 1)`, the real-Puiseux motivic integral of `A` equals the class of
`{x⁶ = rv(t)}` in `RES_puR[1]` (both directly and as the image of `[{x⁶ = rv(t)}] ⊗ 1` under `Ψ_puR`). -/
theorem example322_integral_A :
    traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceA)) =
        Ideal.Quotient.mk (ispIdealM M₀)
          (of (traceRVSemiringClass (M₀.rvTraceObj example322ResA.obj))) ∧
      traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceA)) =
        Ideal.Quotient.mk (ispIdealM M₀)
          (psiMTensorGroup M₀
            (of (traceRESSemiringClass example322TraceResA) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
              (1 : TraceGammaGrothendieckRing M₀))) := by
  have hA : of (traceVFSemiringClass example322PieceA) =
      of (traceVFSemiringClass (M₀.vfTraceObj (gammaGroundObjectLiftFinite example322ResA.obj))) := by
    have h := congrArg (vfTraceRingHom M₀)
      (congrArg of (gammaGroundVFSemiringClass_iso example322LiftIsoA.symm))
    rw [vfTraceRingHom_of, vfTraceRingHom_of, vfTraceHom_class, vfTraceHom_class] at h
    exact h
  have h1 : traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceA)) =
      Ideal.Quotient.mk (ispIdealM M₀)
        (of (traceRVSemiringClass (M₀.rvTraceObj example322ResA.obj))) := by
    rw [hA, traceVFIntegral_lift_class]
  have hpsi : psiMTensorGroup M₀
      (of (traceRESSemiringClass example322TraceResA) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
        (1 : TraceGammaGrothendieckRing M₀)) =
      of (traceRVSemiringClass (M₀.rvTraceObj example322ResA.obj)) := by
    change psiMTensorGroup M₀
      (of (traceRESSemiringClass example322TraceResA) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
        of (1 : TraceGammaPositiveSemiring M₀)) = _
    rw [psiMTensorGroup_tmul_of, psiMTensor_tmul, RingHom.map_one, mul_one,
      example322TraceResA, resTraceToRV_class]
    rfl
  exact ⟨h1, h1.trans (congrArg _ hpsi.symm)⟩

/-- **Example 3.22 (`∫_puR [B] = [{x⁶ = rv(t)}] ⊗ [(1/3, ∞)]`)**:
in `K RV_puR[*]/(P − 1)`, the real-Puiseux motivic integral of `B` equals the image under `Ψ_puR`
of `[{x⁶ = rv(t)}] ⊗ [(1/3, ∞)]` from `K RES_puR[*] ⊗ K Γ_puR[*]`. -/
theorem example322_integral_B :
    traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceB)) =
      Ideal.Quotient.mk (ispIdealM M₀)
        (psiMTensorGroup M₀
          (of (traceRESSemiringClass example322TraceResA) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
            of (traceGammaSemiringClass example322TraceGammaB))) := by
  let Vcode := gammaGroundGammaRVCodeLift example322GammaPieceB
  have hB : of (traceVFSemiringClass example322PieceB) =
      of (traceVFSemiringClass
        (M₀.vfTraceObj (gammaGroundObjectLiftFinite (example322ResA.obj.product Vcode)))) := by
    have h := congrArg (vfTraceRingHom M₀)
      (congrArg of (gammaGroundVFSemiringClass_iso example322LiftIsoB.symm))
    rw [vfTraceRingHom_of, vfTraceRingHom_of, vfTraceHom_class, vfTraceHom_class] at h
    exact h
  rw [hB, traceVFIntegral_lift_class, psiMTensorGroup_tmul_of, example322TraceResA,
    example322TraceGammaB, psiMTensor_objects]
  have hiso : example322ResA.obj.product Vcode ≅
      example322ResA.obj.product example322GammaObjB.rvLift :=
    gammaGroundRVProductIso (Iso.refl _)
      (asIso (show Vcode ⟶ example322GammaObjB.rvLift from
        gammaGroundGammaSingleLiftBijection example322GammaPieceB))
  have hrv := congrArg (rvTraceRingHom M₀) (congrArg of (gammaGroundRVSemiringClass_iso hiso))
  rw [rvTraceRingHom_of, rvTraceRingHom_of, rvTraceHom_class, rvTraceHom_class] at hrv
  exact congrArg (Ideal.Quotient.mk (ispIdealM M₀)) hrv

/-- **Example 3.22 (`∫_puR [C] = [{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}]`)**:
in `K RV_puR[*]/(P − 1)`, the real-Puiseux motivic integral of `C` equals the class of
`{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x⁶ + x²y² = rv(t)}` in `RES_puR[2]` (with the sum taken in the
residue line `L₁`), both directly and via `Ψ_puR`. -/
theorem example322_integral_C :
    traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceC)) =
        Ideal.Quotient.mk (ispIdealM M₀)
          (of (traceRVSemiringClass (M₀.rvTraceObj example322ResC.obj))) ∧
      traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceC)) =
        Ideal.Quotient.mk (ispIdealM M₀)
          (psiMTensorGroup M₀
            (of (traceRESSemiringClass example322TraceResC) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
              (1 : TraceGammaGrothendieckRing M₀))) := by
  have hC : of (traceVFSemiringClass example322PieceC) =
      of (traceVFSemiringClass (M₀.vfTraceObj (gammaGroundObjectLiftFinite example322ResC.obj))) := by
    have h := congrArg (vfTraceRingHom M₀)
      (congrArg of (gammaGroundVFSemiringClass_iso example322LiftIsoC.symm))
    rw [vfTraceRingHom_of, vfTraceRingHom_of, vfTraceHom_class, vfTraceHom_class] at h
    exact h
  have h1 : traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceC)) =
      Ideal.Quotient.mk (ispIdealM M₀)
        (of (traceRVSemiringClass (M₀.rvTraceObj example322ResC.obj))) := by
    rw [hC, traceVFIntegral_lift_class]
  have hpsi : psiMTensorGroup M₀
      (of (traceRESSemiringClass example322TraceResC) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
        (1 : TraceGammaGrothendieckRing M₀)) =
      of (traceRVSemiringClass (M₀.rvTraceObj example322ResC.obj)) := by
    change psiMTensorGroup M₀
      (of (traceRESSemiringClass example322TraceResC) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
        of (1 : TraceGammaPositiveSemiring M₀)) = _
    rw [psiMTensorGroup_tmul_of, psiMTensor_tmul, RingHom.map_one, mul_one,
      example322TraceResC, resTraceToRV_class]
    rfl
  exact ⟨h1, h1.trans (congrArg _ hpsi.symm)⟩

/-- **Example 3.22 (`∫_puR [D] = [{x² = rv(t)}] ⊗ [(1/6, 1/3)]`)**:
in `K RV_puR[*]/(P − 1)`, via the definable bijection `(x, y) ↦ (xy, y)` from `D` onto
`{(x, y) ∈ ℳ² | rv(x²) = rv(t), 1/6 < v(y) < 1/3}`, the real-Puiseux motivic integral of `D` equals
the image under `Ψ_puR` of `[{x² = rv(t)}] ⊗ [(1/6, 1/3)]` from `K RES_puR[*] ⊗ K Γ_puR[*]`. -/
theorem example322_integral_D :
    traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceD)) =
      Ideal.Quotient.mk (ispIdealM M₀)
        (psiMTensorGroup M₀
          (of (traceRESSemiringClass example322TraceResD) ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
            of (traceGammaSemiringClass example322TraceGammaD))) := by
  let Vcode := gammaGroundGammaRVCodeLift example322GammaPieceD
  have hD : of (traceVFSemiringClass example322PieceD) =
      of (traceVFSemiringClass
        (M₀.vfTraceObj (gammaGroundObjectLiftFinite (example322ResD.obj.product Vcode)))) := by
    have h := congrArg (vfTraceRingHom M₀)
      (congrArg of (gammaGroundVFSemiringClass_iso example322LiftIsoD.symm))
    rw [vfTraceRingHom_of, vfTraceRingHom_of, vfTraceHom_class, vfTraceHom_class] at h
    exact h
  rw [hD, traceVFIntegral_lift_class, psiMTensorGroup_tmul_of, example322TraceResD,
    example322TraceGammaD, psiMTensor_objects]
  have hiso : example322ResD.obj.product Vcode ≅
      example322ResD.obj.product example322GammaObjD.rvLift :=
    gammaGroundRVProductIso (Iso.refl _)
      (asIso (show Vcode ⟶ example322GammaObjD.rvLift from
        gammaGroundGammaSingleLiftBijection example322GammaPieceD))
  have hrv := congrArg (rvTraceRingHom M₀) (congrArg of (gammaGroundRVSemiringClass_iso hiso))
  rw [rvTraceRingHom_of, rvTraceRingHom_of, rvTraceHom_class, rvTraceHom_class] at hrv
  exact congrArg (Ideal.Quotient.mk (ispIdealM M₀)) hrv

/-! ### Part 9 · Bounded o-minimal Euler characteristics `χ_b((1/3, ∞)) = 0` and `χ_b((1/6, 1/3)) = −1` -/

/-- **Example 3.22 (`χ_b((1/3, ∞)) = 0`)**:
the bounded o-minimal Euler characteristic of the open ray `(1/3, ∞)` vanishes in `ℤ`. -/
theorem example322_chiB_B :
    chiB P₀ (of (gammaGroundGammaSemiringClass example322GammaObjB)) = 0 := by
  rw [example322GammaObjB, chiB_single_piece_eq_integrateAll]
  rw [GammaIteratedIntegral.integrateAll_unary_from_euler _ _ _ _ _ _ _ _
    (EulerFunction.ray EulerKind.bounded
      (GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 3 : ℚ))))]
  · rw [EulerFunction.totalEuler_ray]
    rfl
  · intro γ
    rw [EulerFunction.ray_eval]
    change (if ![γ] ∈ example322GammaPieceB.carrier then (1 : ℤ) else 0) =
      if GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 3 : ℚ)) <
        GammaDefinableEuler.toPaperGamma γ then 1 else 0
    have hiff : ![γ] ∈ example322GammaPieceB.carrier ↔
        GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 3 : ℚ)) <
          GammaDefinableEuler.toPaperGamma γ := Iff.rfl
    simp only [hiff]

/-- **Example 3.22 (`χ_{b, puR}((1/3, ∞)) = 0`)**:
the bounded trace Euler characteristic of `[(1/3, ∞)]` in `K Γ_puR[*]` equals `0`. -/
theorem example322_chiBM_B :
    chiBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (of (traceGammaSemiringClass example322TraceGammaB)) = 0 :=
  (chiBM_traceObj example322GammaObjB).trans example322_chiB_B

/-- **Example 3.22 (`χ_b((1/6, 1/3)) = −1`)**:
the bounded o-minimal Euler characteristic of the open interval `(1/6, 1/3)` equals `−1`. -/
theorem example322_chiB_D :
    chiB P₀ (of (gammaGroundGammaSemiringClass example322GammaObjD)) = -1 := by
  rw [example322GammaObjD, chiB_single_piece_eq_integrateAll]
  rw [GammaIteratedIntegral.integrateAll_unary_from_euler _ _ _ _ _ _ _ _
    (EulerFunction.openInterval EulerKind.bounded
      (GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 6 : ℚ)))
      (GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 3 : ℚ))))]
  · rw [EulerFunction.totalEuler_openInterval]
    have hlt : GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 6 : ℚ)) <
        GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 3 : ℚ)) := rat_sixth_lt_third
    exact ite_eq_left hlt
  · intro γ
    rw [EulerFunction.openInterval_eval]
    change (if ![γ] ∈ example322GammaPieceD.carrier then (1 : ℤ) else 0) =
      if GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 6 : ℚ)) <
          GammaDefinableEuler.toPaperGamma γ ∧
        GammaDefinableEuler.toPaperGamma γ <
          GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 3 : ℚ)) then 1 else 0
    have hiff : ![γ] ∈ example322GammaPieceD.carrier ↔
        GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 6 : ℚ)) <
          GammaDefinableEuler.toPaperGamma γ ∧
        GammaDefinableEuler.toPaperGamma γ <
          GammaDefinableEuler.toPaperGamma (rationalValue K₀ (1 / 3 : ℚ)) := Iff.rfl
    simp only [hiff]

/-- **Example 3.22 (`χ_{b, puR}((1/6, 1/3)) = −1`)**:
the bounded trace Euler characteristic of `[(1/6, 1/3)]` in `K Γ_puR[*]` equals `−1`. -/
theorem example322_chiBM_D :
    chiBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (of (traceGammaSemiringClass example322TraceGammaD)) = -1 :=
  (chiBM_traceObj example322GammaObjD).trans example322_chiB_D

end MotivicMilnor.Section3
