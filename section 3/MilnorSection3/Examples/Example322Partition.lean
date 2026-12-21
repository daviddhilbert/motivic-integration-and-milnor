import MilnorSection3.FiberDisc
import MilnorSection3.Milnor.MilnorFiber

/-!
# Section 3 · Example 3.22 (part 1): Partition of the real nonarchimedean Milnor fiber

Formalization of the first part of Example 3.22 in Section 3.4 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin): the chart presentation of
`f(x, y) = x⁶ + x²y² + y⁶` on `𝔸²` at the origin, the seven `ℝ((t))`-definable subsets
`A, A', B, B', C, C', D`, the non-cancellation of nonnegative leading terms over the real Puiseux
field `puR = ℝ⟨⟨t⟩⟩` showing that their `puR`-traces partition the real nonarchimedean Milnor fiber
`𝒳¹ = 𝒳(puR)` (in contrast to `puC = ℂ⟨⟨t⟩⟩`, where cancellation occurs), and the symmetry
identities `[A] = [A']`, `[B] = [B']`, `[C] = [C']`, and
`[𝒳¹] = 2[A] + 2[B] + 2[C] + [D]` in `K VF_puR`.

Conventions: the value group `Γ` is written multiplicatively in valuative order (`1 < v(t)`,
`v(0) = ∞` as the top element of `Γ_∞`), so the paper's additive conditions `v(a) = 1`, `v(a) > 1`,
and `∞ > v(a) > 1` are written as `Values.vfValueHom a = tGamma.val`,
`tGamma.val < Values.vfValueHom a`, and
`tGamma.val < Values.vfValueHom a ∧ Values.vfValueHom a < Values.infinity`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Examples.Example322Partition`.
* Paper-level objects, subsets, partition theorems, and class identities live in
  `MotivicMilnor.Section3`.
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
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section6
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.GammaCells
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

/-! ### Part 1 · Auxiliary valuation, non-cancellation, and definability helpers -/

namespace Examples.Example322Partition

abbrev A₀ : PuiseuxAmbient := DiamondIntegral.Section8.Closed.ambient
abbrev N₀ : Type := A₀.N
abbrev K₀ : KummerGround N₀ := closedRealLaurentKummerGround
abbrev P₀ : PaperGround N₀ := K₀.toPaperGround
abbrev M₀ : HenselianSubstructure P₀ := closedRealPuiseuxHenselianSubstructure

local instance : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
local instance : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := PuiseuxOriginal.canonical_model_ACVF

/-- Compatibility between `P.v` (Mathlib valuation order) and `Values.vfValueHom` (valuative order). -/
theorem v_le_iff_vfValueHom_ge {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) (x y : VF M) :
    P.v x ≤ P.v y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (P.hv x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

theorem v_lt_one_iff_one_lt_vfValueHom {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) (x : VF M) :
    P.v x < 1 ↔ (1 : Values.GammaTop (M := M)) < Values.vfValueHom x := by
  have h1 : P.v x ≤ P.v 1 ↔ Values.vfValueHom (1 : VF M) ≤ Values.vfValueHom x :=
    v_le_iff_vfValueHom_ge P x 1
  have h2 : P.v 1 ≤ P.v x ↔ Values.vfValueHom x ≤ Values.vfValueHom (1 : VF M) :=
    v_le_iff_vfValueHom_ge P 1 x
  rw [map_one, map_one] at h1 h2
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, h1, h2]

theorem vfValueHom_lt_infinity_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) :
    Values.vfValueHom x < Values.infinity ↔ x ≠ 0 := by
  constructor
  · intro h hx
    subst hx
    rw [map_zero, ← Values.infinity_eq_zero] at h
    exact lt_irrefl _ h
  · intro hx
    refine lt_of_le_of_ne (Values.le_infinity _) ?_
    intro h
    rw [Values.infinity_eq_zero] at h
    have h0 : Values.vrv (rv M x) = Values.infinity := h.trans Values.infinity_eq_zero.symm
    have hrv : (rv M x).val = iRVZero := (Values.vrv_eq_infinity_iff (rv M x)).mp h0
    exact hx ((rv_eq_zero_iff x).mp (Subtype.ext hrv))

theorem vfValueHom_eq_infinity_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) :
    Values.vfValueHom x = Values.infinity ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (ne_of_lt ((vfValueHom_lt_infinity_iff x).mpr hx)) h
  · rintro rfl
    rw [map_zero, Values.infinity_eq_zero]

theorem vfValueHom_pow_gt_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) (γ : Values.Gamma (M := M)) (n : ℕ) (hn : n ≠ 0) :
    (γ ^ n).val < Values.vfValueHom (x ^ n) ↔ γ.val < Values.vfValueHom x := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hn, map_zero, ← Values.infinity_eq_zero]
    exact iff_of_true
      (lt_of_le_of_ne (Values.le_infinity _) (γ ^ n).property)
      (lt_of_le_of_ne (Values.le_infinity _) γ.property)
  · have hx_ne : Values.vfValueHom x ≠ Values.infinity :=
      ne_of_lt ((vfValueHom_lt_infinity_iff x).mpr hx)
    let δ : Values.Gamma (M := M) := ⟨Values.vfValueHom x, hx_ne⟩
    have hδn : Values.vfValueHom (x ^ n) = (δ ^ n).val := by
      have hp : (δ ^ n).val = δ.val ^ n := map_pow Values.gammaValHom δ n
      rw [map_pow, hp]
    rw [hδn]
    change γ ^ n < δ ^ n ↔ γ < δ
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
      Kummer.gamma_pow_le_iff hn, Kummer.gamma_pow_le_iff hn]

theorem vfValueHom_pow_eq_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) (γ : Values.Gamma (M := M)) (n : ℕ) (hn : n ≠ 0) :
    Values.vfValueHom (x ^ n) = (γ ^ n).val ↔ Values.vfValueHom x = γ.val := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hn, map_zero, ← Values.infinity_eq_zero]
    exact iff_of_false (fun h => (γ ^ n).property h.symm) (fun h => γ.property h.symm)
  · have hx_ne : Values.vfValueHom x ≠ Values.infinity :=
      ne_of_lt ((vfValueHom_lt_infinity_iff x).mpr hx)
    let δ : Values.Gamma (M := M) := ⟨Values.vfValueHom x, hx_ne⟩
    have hδn : Values.vfValueHom (x ^ n) = (δ ^ n).val := by
      have hp : (δ ^ n).val = δ.val ^ n := map_pow Values.gammaValHom δ n
      rw [map_pow, hp]
    rw [hδn]
    constructor
    · intro h
      have h' : δ ^ n = γ ^ n := Subtype.ext h
      exact congrArg Subtype.val (Kummer.gamma_pow_injective hn h')
    · intro h
      have h' : δ = γ := Subtype.ext h
      rw [h']

theorem vfValueHom_pos_of_pow_ge {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VF M) (n : ℕ) (hn : n ≠ 0) {γ : Values.Gamma (M := M)} (hγ : 1 < γ)
    (h : γ.val ≤ Values.vfValueHom (x ^ n)) :
    (1 : Values.GammaTop (M := M)) < Values.vfValueHom x := by
  have h1 : ((1 : Values.Gamma (M := M)) ^ n).val < Values.vfValueHom (x ^ n) := by
    rw [one_pow]
    exact lt_of_lt_of_le (show (1 : Values.Gamma (M := M)).val < γ.val from hγ) h
  have h2 := (vfValueHom_pow_gt_iff x 1 n hn).mp h1
  rwa [Values.gamma_val_one] at h2

theorem vfValueHom_add_ge_min {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (a b : VF M) :
    min (Values.vfValueHom a) (Values.vfValueHom b) ≤ Values.vfValueHom (a + b) := by
  have hle : ∀ x y : VF M, Values.vfValueHom x ≤ Values.vfValueHom y ↔
      Values.presentationValuation y ≤ Values.presentationValuation x := fun x y =>
    (Values.vf_pred_iff_gamma_le y x).symm.trans (Values.presentation_compatible y x)
  have hmax : Values.presentationValuation (a + b) ≤
      max (Values.presentationValuation a) (Values.presentationValuation b) :=
    Values.presentationValuation.map_add a b
  rcases le_total (Values.vfValueHom a) (Values.vfValueHom b) with hab | hba
  · rw [min_eq_left hab, hle]
    exact hmax.trans (max_le le_rfl ((hle a b).mp hab))
  · rw [min_eq_right hba, hle]
    exact hmax.trans (max_le ((hle b a).mp hba) le_rfl)

theorem rv_add_eq_left_of_vfValueHom_lt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {a b : VF M} (hlt : Values.vfValueHom a < Values.vfValueHom b) :
    rv M (a + b) = rv M a := by
  have ha : a ≠ 0 := (vfValueHom_lt_infinity_iff a).mp (lt_of_lt_of_le hlt (Values.le_infinity _))
  apply rv_eq_of_value_close ha
  change Values.vfValueHom a < Values.vfValueHom (a + b - a)
  simpa only [add_sub_cancel_left] using hlt

theorem rv_add_eq_right_of_vfValueHom_lt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {a b : VF M} (hlt : Values.vfValueHom b < Values.vfValueHom a) :
    rv M (a + b) = rv M b := by
  rw [add_comm]
  exact rv_add_eq_left_of_vfValueHom_lt hlt

theorem vfValueHom_eq_of_rv_eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {a b : VF M} (h : rv M a = rv M b) :
    Values.vfValueHom a = Values.vfValueHom b :=
  congrArg Values.vrv h

/-! #### Order correspondence and non-cancellation of leading terms in `puR` -/

/-- For two real Hahn series with nonnegative leading coefficients, their sum also has nonnegative
leading coefficient and its order equals the minimum of their orders (no leading-term cancellation). -/
theorem hahn_add_nonneg_orderTop_and_leading {u v : HahnSeries ℚ ℝ}
    (hu : u = 0 ∨ 0 < u.leadingCoeff) (hv : v = 0 ∨ 0 < v.leadingCoeff) :
    (u + v).orderTop = min u.orderTop v.orderTop ∧
      (u + v = 0 ∨ 0 < (u + v).leadingCoeff) := by
  rcases hu with rfl | huPos
  · simp [hv]
  rcases hv with rfl | hvPos
  · simp [Or.inr huPos]
  have hu0 : u ≠ 0 := fun h => by rw [h, HahnSeries.leadingCoeff_zero] at huPos; exact lt_irrefl _ huPos
  have hv0 : v ≠ 0 := fun h => by rw [h, HahnSeries.leadingCoeff_zero] at hvPos; exact lt_irrefl _ hvPos
  set m : ℚ := min u.order v.order
  have hlt_zero : ∀ q : ℚ, q < m → (u + v).coeff q = 0 := by
    intro q hq
    rw [HahnSeries.coeff_add]
    have hqu : (q : WithTop ℚ) < u.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu0, WithTop.coe_lt_coe]
      exact lt_of_lt_of_le hq (min_le_left _ _)
    have hqv : (q : WithTop ℚ) < v.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hv0, WithTop.coe_lt_coe]
      exact lt_of_lt_of_le hq (min_le_right _ _)
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hqu,
      HahnSeries.coeff_eq_zero_of_lt_orderTop hqv, add_zero]
  have hm_pos : 0 < (u + v).coeff m := by
    rw [HahnSeries.coeff_add]
    rcases lt_trichotomy u.order v.order with hlt | heq | hgt
    · have hm : m = u.order := min_eq_left hlt.le
      have hvc : v.coeff m = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hv0, hm, WithTop.coe_lt_coe]
        exact hlt
      rw [hvc, add_zero, hm, ← HahnSeries.leadingCoeff_eq]
      exact huPos
    · have hm : m = u.order := by simp [m, heq]
      rw [hm, ← HahnSeries.leadingCoeff_eq, heq, ← HahnSeries.leadingCoeff_eq]
      exact add_pos huPos hvPos
    · have hm : m = v.order := min_eq_right hgt.le
      have huc : u.coeff m = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu0, hm, WithTop.coe_lt_coe]
        exact hgt
      rw [huc, zero_add, hm, ← HahnSeries.leadingCoeff_eq]
      exact hvPos
  have huv0 : u + v ≠ 0 := by
    intro h
    rw [h, HahnSeries.coeff_zero] at hm_pos
    exact lt_irrefl _ hm_pos
  have hord : (u + v).orderTop = (m : WithTop ℚ) := by
    apply le_antisymm
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero (ne_of_gt hm_pos)
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero huv0, WithTop.coe_le_coe]
      by_contra hlt
      have h0 := hlt_zero (u + v).order (not_le.mp hlt)
      rw [← HahnSeries.leadingCoeff_eq] at h0
      exact HahnSeries.leadingCoeff_ne_zero.mpr huv0 h0
  have hmin : min u.orderTop v.orderTop = (m : WithTop ℚ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu0,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hv0]
    exact (WithTop.coe_min u.order v.order).symm
  refine ⟨hord.trans hmin.symm, Or.inr ?_⟩
  have hord' : (u + v).order = m := by
    have h := (HahnSeries.order_eq_orderTop_of_ne_zero huv0).trans hord
    exact WithTop.coe_injective h
  rw [HahnSeries.leadingCoeff_eq, hord']
  exact hm_pos

theorem hahn_sq_nonneg_leading (u : HahnSeries ℚ ℝ) :
    u ^ 2 = 0 ∨ 0 < (u ^ 2).leadingCoeff := by
  by_cases hu : u = 0
  · left; rw [hu, zero_pow (by decide)]
  · right
    have h := FiberDisc.hahn_sq_order_and_leading hu
    rw [HahnSeries.leadingCoeff_eq, h.1, h.2]
    exact sq_pos_of_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hu)

/-- `realPuiseuxToComplexPuiseux` preserves `orderTop`. -/
theorem realPuiseuxToComplexPuiseux_orderTop (r : RealPuiseux) :
    ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      (r : HahnSeries ℚ ℝ).orderTop := by
  by_cases hr : (r : HahnSeries ℚ ℝ) = 0
  · have hc : ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ) = 0 := by
      ext q
      change ((r : HahnSeries ℚ ℝ).coeff q : ℂ) = 0
      rw [hr, HahnSeries.coeff_zero, Complex.ofReal_zero]
    rw [hr, hc, HahnSeries.orderTop_zero, HahnSeries.orderTop_zero]
  · have hc : ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ) ≠ 0 := by
      intro h
      apply hr
      ext q
      have hq := congrArg (fun s : HahnSeries ℚ ℂ => s.coeff q) h
      exact Complex.ofReal_eq_zero.mp hq
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hc]
    apply le_antisymm
    · rw [HahnSeries.order_eq_orderTop_of_ne_zero hc]
      apply HahnSeries.orderTop_le_of_coeff_ne_zero
      change ((r : HahnSeries ℚ ℝ).coeff (r : HahnSeries ℚ ℝ).order : ℂ) ≠ 0
      rw [Complex.ofReal_ne_zero, ← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hr
    · rw [WithTop.coe_le_coe]
      by_contra hlt
      have h0 : (r : HahnSeries ℚ ℝ).coeff
          ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).order = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr, WithTop.coe_lt_coe]
        exact not_le.mp hlt
      have hne := HahnSeries.leadingCoeff_ne_zero.mpr hc
      rw [HahnSeries.leadingCoeff_eq] at hne
      exact hne (by change ((r : HahnSeries ℚ ℝ).coeff _ : ℂ) = 0; rw [h0, Complex.ofReal_zero])

/-- `ambientComplexPuiseuxHom` preserves the valuative order between `orderTop` and `vfValueHom`. -/
theorem ambientComplexPuiseuxHom_vfValueHom_le_iff (A : PuiseuxAmbient)
    (x y : ComplexPuiseux) :
    Values.vfValueHom (ambientComplexPuiseuxHom A x) ≤
        Values.vfValueHom (ambientComplexPuiseuxHom A y) ↔
      (x : HahnSeries ℚ ℂ).orderTop ≤ (y : HahnSeries ℚ ℂ).orderTop := by
  rw [← Values.vf_pred_iff_gamma_le]
  have h1 : VFValued.predV (ambientComplexPuiseuxHom A y) (ambientComplexPuiseuxHom A x) ↔
      VFValued.predV (PuiseuxOriginal.taggedFieldEquiv.symm y)
        (PuiseuxOriginal.taggedFieldEquiv.symm x) :=
    elementaryVFFieldHom_predV A.e _ _
  rw [h1]
  have h2 := PuiseuxOriginal.taggedFieldEquiv_valuation
    (PuiseuxOriginal.taggedFieldEquiv.symm y) (PuiseuxOriginal.taggedFieldEquiv.symm x)
  simp only [RingEquiv.apply_symm_apply] at h2
  rw [h2]
  change Multiplicative.ofAdd (OrderDual.toDual (y : HahnSeries ℚ ℂ).orderTop) ≤
      Multiplicative.ofAdd (OrderDual.toDual (x : HahnSeries ℚ ℂ).orderTop) ↔ _
  rfl

/-- `ambientRealPuiseuxHom` preserves the valuative order between `orderTop` and `vfValueHom`. -/
theorem ambientRealPuiseuxHom_vfValueHom_le_iff (A : PuiseuxAmbient) (u v : RealPuiseux) :
    Values.vfValueHom (ambientRealPuiseuxHom A u) ≤
        Values.vfValueHom (ambientRealPuiseuxHom A v) ↔
      (u : HahnSeries ℚ ℝ).orderTop ≤ (v : HahnSeries ℚ ℝ).orderTop := by
  rw [ambientRealPuiseuxHom_eq_comp_complexPuiseux, RingHom.comp_apply, RingHom.comp_apply,
    ambientComplexPuiseuxHom_vfValueHom_le_iff,
    realPuiseuxToComplexPuiseux_orderTop, realPuiseuxToComplexPuiseux_orderTop]

theorem ambientRealPuiseuxHom_vfValueHom_eq_iff (A : PuiseuxAmbient) (u v : RealPuiseux) :
    Values.vfValueHom (ambientRealPuiseuxHom A u) =
        Values.vfValueHom (ambientRealPuiseuxHom A v) ↔
      (u : HahnSeries ℚ ℝ).orderTop = (v : HahnSeries ℚ ℝ).orderTop := by
  rw [le_antisymm_iff, le_antisymm_iff,
    ambientRealPuiseuxHom_vfValueHom_le_iff, ambientRealPuiseuxHom_vfValueHom_le_iff]

/-- In `puR` (embedded in `VF A.N`), the leading terms of two squares cannot cancel:
`v(a² + b²) = min(v(a²), v(b²))`. -/
theorem realPuiseux_noncancel_two_squares (A : PuiseuxAmbient) {a b : VF A.N}
    (ha : a ∈ ambientRealPuiseuxSubfield A) (hb : b ∈ ambientRealPuiseuxSubfield A) :
    Values.vfValueHom (a ^ 2 + b ^ 2) =
      min (Values.vfValueHom (a ^ 2)) (Values.vfValueHom (b ^ 2)) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have hord : ((u ^ 2 + v ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop =
      min ((u ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop
        ((v ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := by
    simpa only [Subfield.coe_add, SubmonoidClass.coe_pow] using
      (hahn_add_nonneg_orderTop_and_leading
        (hahn_sq_nonneg_leading (u : HahnSeries ℚ ℝ))
        (hahn_sq_nonneg_leading (v : HahnSeries ℚ ℝ))).1
  have hmap : ambientRealPuiseuxHom A u ^ 2 + ambientRealPuiseuxHom A v ^ 2 =
      ambientRealPuiseuxHom A (u ^ 2 + v ^ 2) := by
    simp only [map_add, map_pow]
  have hu2 : ambientRealPuiseuxHom A u ^ 2 = ambientRealPuiseuxHom A (u ^ 2) := (map_pow _ _ _).symm
  have hv2 : ambientRealPuiseuxHom A v ^ 2 = ambientRealPuiseuxHom A (v ^ 2) := (map_pow _ _ _).symm
  rw [hmap, hu2, hv2]
  rcases le_total ((u ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop
      ((v ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop with hle | hle
  · have hle' : Values.vfValueHom (ambientRealPuiseuxHom A (u ^ 2)) ≤
        Values.vfValueHom (ambientRealPuiseuxHom A (v ^ 2)) :=
      (ambientRealPuiseuxHom_vfValueHom_le_iff A (u ^ 2) (v ^ 2)).mpr hle
    rw [min_eq_left hle']
    apply (ambientRealPuiseuxHom_vfValueHom_eq_iff A _ _).mpr
    rw [hord, min_eq_left hle]
  · have hle' : Values.vfValueHom (ambientRealPuiseuxHom A (v ^ 2)) ≤
        Values.vfValueHom (ambientRealPuiseuxHom A (u ^ 2)) :=
      (ambientRealPuiseuxHom_vfValueHom_le_iff A (v ^ 2) (u ^ 2)).mpr hle
    rw [min_eq_right hle']
    apply (ambientRealPuiseuxHom_vfValueHom_eq_iff A _ _).mpr
    rw [hord, min_eq_right hle]

/-- In `puR` (embedded in `VF A.N`), the leading terms of three squares cannot cancel:
`v(a² + b² + c²) = min(v(a²), v(b²), v(c²))`. -/
theorem realPuiseux_noncancel_three_squares (A : PuiseuxAmbient) {a b c : VF A.N}
    (ha : a ∈ ambientRealPuiseuxSubfield A) (hb : b ∈ ambientRealPuiseuxSubfield A)
    (hc : c ∈ ambientRealPuiseuxSubfield A) :
    Values.vfValueHom (a ^ 2 + b ^ 2 + c ^ 2) =
      min (min (Values.vfValueHom (a ^ 2)) (Values.vfValueHom (b ^ 2)))
        (Values.vfValueHom (c ^ 2)) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  obtain ⟨w, rfl⟩ := hc
  have h12 := hahn_add_nonneg_orderTop_and_leading
    (hahn_sq_nonneg_leading (u : HahnSeries ℚ ℝ))
    (hahn_sq_nonneg_leading (v : HahnSeries ℚ ℝ))
  have h123 := hahn_add_nonneg_orderTop_and_leading h12.2
    (hahn_sq_nonneg_leading (w : HahnSeries ℚ ℝ))
  have hord : ((u ^ 2 + v ^ 2 + w ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop =
      min (min ((u ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop
          ((v ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop)
        ((w ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := by
    simpa only [Subfield.coe_add, SubmonoidClass.coe_pow] using h123.1.trans (by rw [h12.1])
  have hmap : ambientRealPuiseuxHom A u ^ 2 + ambientRealPuiseuxHom A v ^ 2 +
        ambientRealPuiseuxHom A w ^ 2 =
      ambientRealPuiseuxHom A (u ^ 2 + v ^ 2 + w ^ 2) := by
    simp only [map_add, map_pow]
  have hu2 : ambientRealPuiseuxHom A u ^ 2 = ambientRealPuiseuxHom A (u ^ 2) := (map_pow _ _ _).symm
  have hv2 : ambientRealPuiseuxHom A v ^ 2 = ambientRealPuiseuxHom A (v ^ 2) := (map_pow _ _ _).symm
  have hw2 : ambientRealPuiseuxHom A w ^ 2 = ambientRealPuiseuxHom A (w ^ 2) := (map_pow _ _ _).symm
  rw [hmap, hu2, hv2, hw2]
  have hle_iff := ambientRealPuiseuxHom_vfValueHom_le_iff A
  have heq_iff := ambientRealPuiseuxHom_vfValueHom_eq_iff A
  rcases le_total ((u ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop
      ((v ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop with huv | huv
  · rw [min_eq_left ((hle_iff _ _).mpr huv)]
    rw [min_eq_left huv] at hord
    rcases le_total ((u ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop
        ((w ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop with huw | huw
    · rw [min_eq_left ((hle_iff _ _).mpr huw)]
      rw [min_eq_left huw] at hord
      exact (heq_iff _ _).mpr hord
    · rw [min_eq_right ((hle_iff _ _).mpr huw)]
      rw [min_eq_right huw] at hord
      exact (heq_iff _ _).mpr hord
  · rw [min_eq_right ((hle_iff _ _).mpr huv)]
    rw [min_eq_right huv] at hord
    rcases le_total ((v ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop
        ((w ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop with hvw | hvw
    · rw [min_eq_left ((hle_iff _ _).mpr hvw)]
      rw [min_eq_left hvw] at hord
      exact (heq_iff _ _).mpr hord
    · rw [min_eq_right ((hle_iff _ _).mpr hvw)]
      rw [min_eq_right hvw] at hord
      exact (heq_iff _ _).mpr hord

/-! #### `LRV`-definability of the seven pieces over `ℝ((t))` -/

/-- Term for `x² * y²` in `LRV`. -/
def termX2Y2 {α : Type} (tx ty : LRV.Term α) : LRV.Term α :=
  Term.func Fn.vfMul ![FiberDisc.termSq tx, FiberDisc.termSq ty]

/-- Term for `x⁶ + x²y²` in `LRV`. -/
def termX6AddX2Y2 {α : Type} (tx ty : LRV.Term α) : LRV.Term α :=
  Term.func Fn.vfAdd ![FiberDisc.termPow6 tx, termX2Y2 tx ty]

theorem realize_termX2Y2 {α : Type} (v : α → N₀) (tx ty : LRV.Term α) (x y : VF N₀)
    (hx : tx.realize v = x.val) (hy : ty.realize v = y.val) :
    (termX2Y2 tx ty).realize v = (x ^ 2 * y ^ 2).val := by
  have hx2 := FiberDisc.realize_termSq v tx x hx
  have hy2 := FiberDisc.realize_termSq v ty y hy
  change Structure.funMap (L := LRV) Fn.vfMul (fun i => (![FiberDisc.termSq tx, FiberDisc.termSq ty] i).realize v) =
    iVFMul (x ^ 2).val (y ^ 2).val
  have heq : (fun i : Fin 2 => (![FiberDisc.termSq tx, FiberDisc.termSq ty] i).realize v) =
      ![(x ^ 2).val, (y ^ 2).val] := by
    funext i; fin_cases i
    · exact hx2
    · exact hy2
  rw [heq]; rfl

theorem realize_termX6AddX2Y2 {α : Type} (v : α → N₀) (tx ty : LRV.Term α) (x y : VF N₀)
    (hx : tx.realize v = x.val) (hy : ty.realize v = y.val) :
    (termX6AddX2Y2 tx ty).realize v = (x ^ 6 + x ^ 2 * y ^ 2).val := by
  have hx6 := FiberDisc.realize_termPow6 v tx x hx
  have hmid := realize_termX2Y2 v tx ty x y hx hy
  change Structure.funMap (L := LRV) Fn.vfAdd
      (fun i => (![FiberDisc.termPow6 tx, termX2Y2 tx ty] i).realize v) =
    iVFAdd (x ^ 6).val (x ^ 2 * y ^ 2).val
  have heq : (fun i : Fin 2 => (![FiberDisc.termPow6 tx, termX2Y2 tx ty] i).realize v) =
      ![(x ^ 6).val, (x ^ 2 * y ^ 2).val] := by
    funext i; fin_cases i
    · exact hx6
    · exact hmid
  rw [heq]; rfl

/-- Constant term for `rv(t)` in `LRV` with parameters from `K₀.S`. -/
def rvUniformizerTerm {α : Type} : (LRV.withConstants (K₀.S : Set N₀)).Term α :=
  Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (l := 0)
    (Sum.inr (⟨K₀.rvUniformizer.val, K₀.rvUniformizer_mem_S⟩ : (K₀.S : Set N₀))) Fin.elim0

/-- Lift a parameter-free `LRV.Term` into `LRV.withConstants K₀.S`. -/
def liftTerm {α : Type} (t : LRV.Term α) : (LRV.withConstants (K₀.S : Set N₀)).Term α :=
  (LRV.lhomWithConstants (K₀.S : Set N₀)).onTerm t

theorem realize_liftTerm {α : Type} (v : α → N₀) (t : LRV.Term α) :
    (liftTerm t).realize v = t.realize v :=
  LHom.realize_onTerm _ t v

/-- Formula expressing `rv(t₁) = rv(t)` over `K₀.S`. -/
def formulaRvEqT {α : Type} (t : LRV.Term α) :
    (LRV.withConstants (K₀.S : Set N₀)).Formula α :=
  (Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.rvMap) ![liftTerm t]).equal
    rvUniformizerTerm

/-- Formula expressing `v(t) = 1` (`Values.vfValueHom x = K₀.tGamma.val`) over `K₀.S`. -/
def formulaValEqT {α : Type} (t : LRV.Term α) :
    (LRV.withConstants (K₀.S : Set N₀)).Formula α :=
  let r := Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.rvMap) ![liftTerm t]
  Relations.formula₂ (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Rel.rvLe) r rvUniformizerTerm ⊓
    Relations.formula₂ (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Rel.rvLe) rvUniformizerTerm r

/-- Formula expressing `v(t) > 1` (`K₀.tGamma.val < Values.vfValueHom x`) over `K₀.S`. -/
def formulaValGtT {α : Type} (t : LRV.Term α) :
    (LRV.withConstants (K₀.S : Set N₀)).Formula α :=
  let r := Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.rvMap) ![liftTerm t]
  ∼(Relations.formula₂ (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Rel.rvLe) r rvUniformizerTerm)

/-- Formula expressing `t = 0` in `VF`. -/
def formulaEqZero {α : Type} (t : LRV.Term α) :
    (LRV.withConstants (K₀.S : Set N₀)).Formula α :=
  (liftTerm t).equal
    (Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.vfZero) Fin.elim0)

theorem realize_rvMap_liftTerm {α : Type} (v : α → N₀) (t : LRV.Term α) (x : VF N₀)
    (hx : t.realize v = x.val) :
    (Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.rvMap) ![liftTerm t]).realize v =
      (rv N₀ x).val := by
  change Structure.funMap (L := LRV) Fn.rvMap
      (fun i => (![liftTerm t] i).realize v) = iRv x.val
  have heq : (fun i : Fin 1 => (![liftTerm t] i).realize v) = ![x.val] := by
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact (realize_liftTerm v t).trans hx
  rw [heq]; rfl

theorem realize_rvUniformizerTerm {α : Type} (v : α → N₀) :
    (rvUniformizerTerm (α := α)).realize v = K₀.rvUniformizer.val := rfl

theorem realize_formulaRvEqT {α : Type} (v : α → N₀) (t : LRV.Term α) (x : VF N₀)
    (hx : t.realize v = x.val) :
    (formulaRvEqT t).Realize v ↔ rv N₀ x = K₀.rvUniformizer := by
  simp only [formulaRvEqT, Formula.realize_equal, realize_rvMap_liftTerm v t x hx,
    realize_rvUniformizerTerm]
  exact Subtype.ext_iff.symm

theorem realize_formulaValEqT {α : Type} (v : α → N₀) (t : LRV.Term α) (x : VF N₀)
    (hx : t.realize v = x.val) :
    (formulaValEqT t).Realize v ↔ Values.vfValueHom x = K₀.tGamma.val := by
  simp only [formulaValEqT, Formula.realize_inf, Formula.realize_rel₂,
    realize_rvMap_liftTerm v t x hx, realize_rvUniformizerTerm]
  change (iLe (rv N₀ x).val K₀.rvUniformizer.val ∧ iLe K₀.rvUniformizer.val (rv N₀ x).val) ↔ _
  rw [← Values.vrv_le_iff (rv N₀ x) K₀.rvUniformizer,
    ← Values.vrv_le_iff K₀.rvUniformizer (rv N₀ x), K₀.vrv_rvUniformizer]
  exact le_antisymm_iff.symm

theorem realize_formulaValGtT {α : Type} (v : α → N₀) (t : LRV.Term α) (x : VF N₀)
    (hx : t.realize v = x.val) :
    (formulaValGtT t).Realize v ↔ K₀.tGamma.val < Values.vfValueHom x := by
  simp only [formulaValGtT, Formula.realize_not, Formula.realize_rel₂,
    realize_rvMap_liftTerm v t x hx, realize_rvUniformizerTerm]
  change ¬ iLe (rv N₀ x).val K₀.rvUniformizer.val ↔ _
  rw [← Values.vrv_le_iff (rv N₀ x) K₀.rvUniformizer, K₀.vrv_rvUniformizer, not_le]
  rfl

theorem realize_formulaEqZero {α : Type} (v : α → N₀) (t : LRV.Term α) (x : VF N₀)
    (hx : t.realize v = x.val) :
    (formulaEqZero t).Realize v ↔ x = 0 := by
  have h0 : (Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.vfZero) Fin.elim0 :
      (LRV.withConstants (K₀.S : Set N₀)).Term α).realize v = (0 : VF N₀).val := by
    change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
    congr 1; funext i; exact i.elim0
  simp only [formulaEqZero, Formula.realize_equal, realize_liftTerm, hx, h0]
  exact Subtype.ext_iff.symm

/-- Build a `GammaGroundFiniteVFObject` in `VF² × RV⁰` from a subset `S ⊆ VF²` definable over `K₀.S`. -/
def vfObjOfFormula (S : Set (Fin 2 → VF N₀))
    (φ : (LRV.withConstants (K₀.S : Set N₀)).Formula (Fin 2))
    (hφ : ∀ x : Fin 2 → VF N₀, φ.Realize (fun i => (x i).val) ↔ x ∈ S) :
    GammaGroundFiniteVFObject K₀.hc K₀.B_Γ where
  vfArity := 2
  rvArity := 0
  domain := GammaGroundDefSet.ofReal
    { carrier := {q : Mixed N₀ 2 0 | q.1 ∈ S}
      definable := by
        let e : Fin 2 → Fin 2 ⊕ Fin 0 := Sum.inl
        let φ' : (LRV.withConstants (K₀.S : Set N₀)).Formula (Fin 2 ⊕ Fin 0) :=
          φ.relabel e
        have hdef : (K₀.S : Set N₀).Definable LRV (Set.ofPred φ'.Realize) := ⟨φ', rfl⟩
        have hpre := mixedValues_preimage_definable (M := N₀) (n := 2) (r := 0)
          (Set.ofPred φ'.Realize) hdef
        have hset : mixedValues ⁻¹' Set.ofPred φ'.Realize = {q : Mixed N₀ 2 0 | q.1 ∈ S} := by
          ext q
          change φ'.Realize (mixedValues q) ↔ q.1 ∈ S
          dsimp only [φ']
          rw [Formula.realize_relabel]
          exact hφ q.1
        rw [← hset]
        exact hpre }
  finite _ := Set.toFinite _

/-- The coordinate swap map `(![x, y], Fin.elim0) ↦ (![y, x], Fin.elim0)` on `VF² × RV⁰`. -/
def mixedSwapVF2 :
    Map (DefSet.univ (rawMixedSpace (M := N₀) 2 0) P₀.B_Γ.real)
      (DefSet.univ (rawMixedSpace (M := N₀) 2 0) P₀.B_Γ.real) := by
  let σ : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have hdom : ∀ c : (rawVFSpace (M := N₀) 2).domain,
      (fun i => c.val (σ i)) ∈ (rawVFSpace (M := N₀) 2).domain := by
    intro c
    let x : Fin 2 → VF N₀ := (rawVFSpace (M := N₀) 2).decode c
    have hx : vfValues x = c.val :=
      Space.ofEmbedding_decode vfValues vfValues_injective (rawVFSpace (M := N₀) 2).domain_definable c
    refine ⟨fun i => x (σ i), ?_⟩
    funext i
    exact congrFun hx (σ i)
  let vfSwap : Map (DefSet.univ (rawVFSpace (M := N₀) 2) P₀.B_Γ.real)
      (DefSet.univ (rawVFSpace (M := N₀) 2) P₀.B_Γ.real) :=
    Map.ofCodes (DefSet.univ (rawVFSpace (M := N₀) 2) P₀.B_Γ.real)
      (fun x => ![x 1, x 0])
      (fun z i => z (σ i))
      (fun i => Set.DefinableFun.proj LRV (i := σ i))
      hdom
      (fun c => by
        let x : Fin 2 → VF N₀ := (rawVFSpace (M := N₀) 2).decode c
        have hx : vfValues x = c.val :=
          Space.ofEmbedding_decode vfValues vfValues_injective (rawVFSpace (M := N₀) 2).domain_definable c
        have hy : vfValues ((rawVFSpace (M := N₀) 2).decode ⟨fun i => c.val (σ i), hdom c⟩) =
            fun i => c.val (σ i) :=
          Space.ofEmbedding_decode vfValues vfValues_injective (rawVFSpace (M := N₀) 2).domain_definable
            ⟨fun i => c.val (σ i), hdom c⟩
        apply vfValues_injective
        rw [hy]
        funext i
        fin_cases i
        · exact (congrFun hx 1).symm
        · exact (congrFun hx 0).symm)
  let constRV0 : Map (DefSet.univ (rawMixedSpace (M := N₀) 2 0) P₀.B_Γ.real)
      (DefSet.univ (rawRVSpace (M := N₀) 0) P₀.B_Γ.real) :=
    Map.ofCodes (DefSet.univ (rawMixedSpace (M := N₀) 2 0) P₀.B_Γ.real)
      (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      (fun i => i.elim0)
      (fun _ => ⟨Fin.elim0, funext fun i => i.elim0⟩)
      (fun _ => funext fun i => i.elim0)
  exact ((vfSwap.comp (universalProductFst (rawVFSpace (M := N₀) 2) (rawRVSpace (M := N₀) 0)
    P₀.B_Γ.real)).pair constRV0).toUniv

/-- Build a symmetry isomorphism between two `VF² × RV⁰` objects swapped by `(x, y) ↦ (y, x)`. -/
def swapIsoOfPred {U V : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ}
    (hU : U.vfArity = 2) (hUr : U.rvArity = 0)
    (hV : V.vfArity = 2) (hVr : V.rvArity = 0)
    {SU SV : Set (Fin 2 → VF N₀)}
    (hUc : ∀ q : Mixed N₀ 2 0, (hU ▸ hUr ▸ q : Mixed N₀ U.vfArity U.rvArity) ∈ U.domain.carrier ↔ q.1 ∈ SU)
    (hVc : ∀ q : Mixed N₀ 2 0, (hV ▸ hVr ▸ q : Mixed N₀ V.vfArity V.rvArity) ∈ V.domain.carrier ↔ q.1 ∈ SV)
    (hswap : ∀ x y : VF N₀, ![x, y] ∈ SU ↔ ![y, x] ∈ SV) :
    U ≅ V := by
  cases U with | mk nU rU dU fU =>
  cases V with | mk nV rV dV fV =>
  dsimp only at hU hUr hV hVr hUc hVc
  subst hU; subst hUr; subst hV; subst hVr
  have hmem : ∀ a : dU, (mixedSwapVF2 ⟨a.val, Set.mem_univ _⟩).val ∈ dV.carrier := by
    intro a
    rw [hVc]
    have ha : a.val.1 ∈ SU := (hUc a.val).mp a.property
    have ha' : ![a.val.1 0, a.val.1 1] = a.val.1 := by
      funext i; fin_cases i <;> rfl
    rw [← ha'] at ha
    exact (hswap (a.val.1 0) (a.val.1 1)).mp ha
  let F : GammaGroundMap dU dV := GammaGroundMap.ofGlobal dU dV mixedSwapVF2 hmem
  have hbij : Function.Bijective F := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Prod.ext
      · funext i
        have h1 := congrFun (congrArg (fun q : dV => q.val.1) hab)
        fin_cases i
        · exact h1 1
        · exact h1 0
      · funext j; exact j.elim0
    · intro b
      have hb : b.val.1 ∈ SV := (hVc b.val).mp b.property
      have hb' : ![b.val.1 0, b.val.1 1] = b.val.1 := by
        funext i; fin_cases i <;> rfl
      rw [← hb'] at hb
      have ha : (![b.val.1 1, b.val.1 0], (Fin.elim0 : Fin 0 → RVInfinity N₀)) ∈ dU.carrier :=
        (hUc _).mpr ((hswap (b.val.1 1) (b.val.1 0)).mpr hb)
      refine ⟨⟨(![b.val.1 1, b.val.1 0], Fin.elim0), ha⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · funext j; exact j.elim0
  exact asIso (show GammaGroundFiniteVFObject.mk 2 0 dU fU ⟶
    GammaGroundFiniteVFObject.mk 2 0 dV fV from ⟨F, hbij⟩)

/-- Binary disjoint union of two `GammaGroundFiniteVFObject`s in `VF² × RV⁰`. -/
def unionVFObj (U V : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ)
    (hU : U.vfArity = 2) (hUr : U.rvArity = 0)
    (hV : V.vfArity = 2) (hVr : V.rvArity = 0) :
    GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  match U, V, hU, hUr, hV, hVr with
  | ⟨2, 0, dU, _⟩, ⟨2, 0, dV, _⟩, rfl, rfl, rfl, rfl =>
    ⟨2, 0, dU.union dV, fun _ => Set.toFinite _⟩

/-- Scissor additivity for a disjoint union of two `VF² × RV⁰` objects in `K₊VF_*`. -/
theorem unionVFObj_class {dU dV : GammaGroundDefSet K₀.hc K₀.B_Γ (rawMixedSpace (M := N₀) 2 0)}
    (hdisj : Disjoint dU.carrier dV.carrier) :
    gammaGroundVFSemiringClass
        (⟨2, 0, dU.union dV, fun _ => Set.toFinite _⟩ : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ) =
      gammaGroundVFSemiringClass (⟨2, 0, dU, fun _ => Set.toFinite _⟩ : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ) +
        gammaGroundVFSemiringClass (⟨2, 0, dV, fun _ => Set.toFinite _⟩ : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ) := by
  let W : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ := ⟨2, 0, dU.union dV, fun _ => Set.toFinite _⟩
  have hsub : dU.carrier ⊆ W.domain.carrier := Set.subset_union_left
  have hsdiff : (W.domain.sdiff dU).carrier = dV.carrier := by
    change (dU.carrier ∪ dV.carrier) \ dU.carrier = dV.carrier
    exact Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.mp hdisj ▸
      fun x hx => False.elim (Set.disjoint_left.mp hdisj hx.1 hx.2))
  have hsc := gammaGroundVFSemiringClass_scissor
    (A := W.restrict dU hsub)
    (B := W.restrict (W.domain.sdiff dU) (fun _ h => h.1))
    (D := W)
    (E := GammaGroundFiniteVFObject.empty K₀.hc K₀.B_Γ)
    ⟨W, dU, hsub, rfl, rfl, rfl, rfl⟩
  rw [gammaGroundVFSemiringClass_empty, add_zero] at hsc
  have hA : W.restrict dU hsub = ⟨2, 0, dU, fun _ => Set.toFinite _⟩ := rfl
  have hB : gammaGroundVFSemiringClass (W.restrict (W.domain.sdiff dU) (fun _ h => h.1)) =
      gammaGroundVFSemiringClass (⟨2, 0, dV, fun _ => Set.toFinite _⟩ : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ) :=
    gammaGroundVFSemiringClass_iso
      (asIso (show W.restrict (W.domain.sdiff dU) (fun _ h => h.1) ⟶
        ⟨2, 0, dV, fun _ => Set.toFinite _⟩ from GammaGroundBijection.ofCarrierEq hsdiff))
  rw [hA, hB] at hsc
  exact hsc.symm

end Examples.Example322Partition

/-! ### Part 2 · The chart and nonarchimedean Milnor fiber of `f(x, y) = x⁶ + x²y² + y⁶` -/

open Examples.Example322Partition

/-- The polynomial `f(x, y) = x⁶ + x²y² + y⁶ ∈ ℝ[X₀, X₁]` of Example 3.22. -/
def example322Poly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 6

/-- **Example 3.22 (affine plane chart)**:
the polynomial germ chart for `f(x, y) = x⁶ + x²y² + y⁶` on `𝔸²` at the origin, with no defining
equations and the identity chart map `q = id`. -/
def example322GermChart : GermChart where
  ambient := 2
  dim := 2
  equations := 0
  F := Fin.elim0
  f := example322Poly
  q := fun i => MvPolynomial.X i
  origin_F := fun j => j.elim0
  origin_f := by
    change MvPolynomial.constantCoeff
        (MvPolynomial.X (0 : Fin 2) ^ 6 +
          MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) ^ 2 +
          MvPolynomial.X (1 : Fin 2) ^ 6) = (0 : ℝ)
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_mul,
      RingHom.map_pow, RingHom.map_pow, RingHom.map_pow, RingHom.map_pow,
      MvPolynomial.constantCoeff_X ℝ (0 : Fin 2), MvPolynomial.constantCoeff_X ℝ (1 : Fin 2)]
    norm_num
  origin_q := fun i => MvPolynomial.constantCoeff_X ℝ i

/-- The affine plane chart `example322GermChart` is étale at the origin (its Jacobian is the
`2 × 2` identity matrix). -/
theorem example322GermChart_etale : example322GermChart.EtaleAtOrigin where
  dim_eq := rfl
  det_ne_zero := by
    have hmat : example322GermChart.squareJacobian rfl = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      change MvPolynomial.constantCoeff
          (MvPolynomial.pderiv j (Fin.append (Fin.elim0 : Fin 0 → MvPolynomial (Fin 2) ℝ)
            (fun k : Fin 2 => MvPolynomial.X k) (Fin.cast rfl i))) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      have hcomb : Fin.append (Fin.elim0 : Fin 0 → MvPolynomial (Fin 2) ℝ)
          (fun k : Fin 2 => MvPolynomial.X k) (Fin.cast rfl i) = MvPolynomial.X i := by
        simp
      rw [hcomb, MvPolynomial.pderiv_X]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero

/-- The chart nonarchimedean Milnor fiber `milnorVFSet A₀ example322GermChart` coincides with
`example328MilnorFiber closedRealLaurentKummerGround` in `VF²`. -/
theorem example322MilnorVFSet_eq :
    milnorVFSet A₀ example322GermChart = example328MilnorFiber K₀ := by
  ext x
  rw [mem_milnorVFSet_iff]
  have hq : ∀ y : Fin 2 → VF N₀, realChartMap A₀ example322GermChart y = y := by
    intro y
    funext i
    change MvPolynomial.eval y (MvPolynomial.map (EtaleChart.ambientRealFieldHom A₀) (MvPolynomial.X i)) = y i
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  have hf : ∀ y : Fin 2 → VF N₀,
      MvPolynomial.eval y (EtaleChart.realPolyN (n := 2) A₀ example322Poly) = example328Poly y := by
    intro y
    change MvPolynomial.eval y
        (MvPolynomial.map (EtaleChart.ambientRealFieldHom A₀)
          (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 6)) =
      y 0 ^ 6 + y 0 ^ 2 * y 1 ^ 2 + y 1 ^ 6
    simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow,
      MvPolynomial.map_X, MvPolynomial.eval_X]
  have ht : tN A₀ = K₀.uniformizer.val := (MilnorFiber.realUniformizer_eq_tN A₀).symm
  have hball : ∀ y : Fin 2 → VF N₀, y ∈ realTube A₀ example322GermChart ↔ y ∈ maximalIdealSq P₀ := by
    intro y
    constructor
    · intro hy
      refine ⟨?_, ?_⟩
      · exact (v_lt_one_iff_one_lt_vfValueHom P₀ (y 0)).mpr (hy.1 (0 : Fin 2))
      · exact (v_lt_one_iff_one_lt_vfValueHom P₀ (y 1)).mpr (hy.1 (1 : Fin 2))
    · intro hy
      refine ⟨fun i => ?_, fun j => j.elim0⟩
      fin_cases i
      · exact (v_lt_one_iff_one_lt_vfValueHom P₀ (y 0)).mp hy.1
      · exact (v_lt_one_iff_one_lt_vfValueHom P₀ (y 1)).mp hy.2
  constructor
  · rintro ⟨y, hy, hrv, rfl⟩
    have hfy : MvPolynomial.eval y (EtaleChart.realPolyN A₀ example322GermChart.f) =
        example328Poly y := hf y
    rw [hfy, ht] at hrv
    rw [hq]
    exact ⟨(hball y).mp hy, hrv⟩
  · rintro ⟨hx, hrv⟩
    refine ⟨x, (hball x).mpr hx, ?_, hq x⟩
    exact (congrArg (rv N₀) (hf x)).trans (ht.symm ▸ hrv)

/-- The unmeasured VF object of the nonarchimedean Milnor fiber `𝒳` of `f(x, y) = x⁶ + x²y² + y⁶`
over `ℝ((t))`. -/
abbrev example322MilnorVFObj : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  example328MilnorFiberVFObj K₀

/-- Forgetting the constant zero volume form on `milnorVFObject A₀ example322GermChart` yields the
exact same class in `K VF_*` as `example322MilnorVFObj`. -/
theorem example322MilnorVFObj_eq_forgetDiamond :
    forgetDiamondToVF P₀
        (diamondKVFClass P₀ (milnorVFObject A₀ example322GermChart example322GermChart_etale)) =
      of (gammaGroundVFSemiringClass example322MilnorVFObj) := by
  rw [forgetDiamondToVF_class]
  congr 1
  have hcar : (DiamondIntegral.Section7.Remark728.forgetVF P₀.hc P₀.context
      (milnorVFObject A₀ example322GermChart example322GermChart_etale)).domain.carrier =
      example322MilnorVFObj.domain.carrier := by
    ext ⟨x, t⟩
    change (x, t) ∈ milnorSetReal A₀ example322GermChart ↔ x ∈ example328MilnorFiber K₀
    rw [← example322MilnorVFSet_eq]
    have ht : t = (Fin.elim0 : Fin 0 → CanonicalRV.RVSort N₀) := funext (fun i => i.elim0)
    rw [ht]
    exact Iff.rfl
  exact gammaGroundVFSemiringClass_iso
    (asIso (show DiamondIntegral.Section7.Remark728.forgetVF P₀.hc P₀.context
        (milnorVFObject A₀ example322GermChart example322GermChart_etale) ⟶
      example322MilnorVFObj from GammaGroundBijection.ofCarrierEq hcar))

/-- **Example 3.22 / Remark 3.20 (real nonarchimedean Milnor fiber `𝒳¹ = 𝒳(puR)`)**:
the `puR`-trace object of the nonarchimedean Milnor fiber `𝒳` of `f(x, y) = x⁶ + x²y² + y⁶` at the
origin, as an object of `VF_puR`. -/
def example322RealMilnorFiberObj : TraceVFObj M₀ :=
  M₀.vfTraceObj example322MilnorVFObj

/-! ### Part 3 · The seven `ℝ((t))`-definable pieces `A, A', B, B', C, C', D` of Example 3.22 -/

/-- **Example 3.22 (subset `A`)**: `A = {y = 0} ∩ {rv(x⁶) = rv(t)}` in `VF²`. -/
def example322SetA : Set (Fin 2 → VF N₀) :=
  {p | p 1 = 0 ∧ rv N₀ ((p 0) ^ 6) = K₀.rvUniformizer}

/-- **Example 3.22 (subset `A'`)**: `A' = {x = 0} ∩ {rv(y⁶) = rv(t)}` in `VF²`. -/
def example322SetA' : Set (Fin 2 → VF N₀) :=
  {p | p 0 = 0 ∧ rv N₀ ((p 1) ^ 6) = K₀.rvUniformizer}

/-- **Example 3.22 (subset `B`)**:
`B = {∞ > v(y⁶) > 1} ∩ {v(x²y²) > 1} ∩ {rv(x⁶) = rv(t)}` in `VF²`, with `Γ` written
multiplicatively (`K₀.tGamma.val < v(y⁶) < Values.infinity`, `K₀.tGamma.val < v(x²y²)`). -/
def example322SetB : Set (Fin 2 → VF N₀) :=
  {p | (K₀.tGamma.val < Values.vfValueHom ((p 1) ^ 6) ∧
          Values.vfValueHom ((p 1) ^ 6) < Values.infinity) ∧
        K₀.tGamma.val < Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) ∧
        rv N₀ ((p 0) ^ 6) = K₀.rvUniformizer}

/-- **Example 3.22 (subset `B'`)**:
`B' = {∞ > v(x⁶) > 1} ∩ {v(x²y²) > 1} ∩ {rv(y⁶) = rv(t)}` in `VF²`. -/
def example322SetB' : Set (Fin 2 → VF N₀) :=
  {p | (K₀.tGamma.val < Values.vfValueHom ((p 0) ^ 6) ∧
          Values.vfValueHom ((p 0) ^ 6) < Values.infinity) ∧
        K₀.tGamma.val < Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) ∧
        rv N₀ ((p 1) ^ 6) = K₀.rvUniformizer}

/-- **Example 3.22 (subset `C`)**:
`C = {v(x⁶) = v(x²y²) = 1} ∩ {rv(x⁶ + x²y²) = rv(t)}` in `VF²`. -/
def example322SetC : Set (Fin 2 → VF N₀) :=
  {p | Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val ∧
        Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val ∧
        rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) = K₀.rvUniformizer}

/-- **Example 3.22 (subset `C'`)**:
`C' = {v(x²y²) = v(y⁶) = 1} ∩ {rv(x²y² + y⁶) = rv(t)}` in `VF²`. -/
def example322SetC' : Set (Fin 2 → VF N₀) :=
  {p | Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val ∧
        Values.vfValueHom ((p 1) ^ 6) = K₀.tGamma.val ∧
        rv N₀ ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer}

/-- **Example 3.22 (subset `D`)**:
`D = {v(x⁶) > 1} ∩ {v(y⁶) > 1} ∩ {rv(x²y²) = rv(t)}` in `VF²`. -/
def example322SetD : Set (Fin 2 → VF N₀) :=
  {p | K₀.tGamma.val < Values.vfValueHom ((p 0) ^ 6) ∧
        K₀.tGamma.val < Values.vfValueHom ((p 1) ^ 6) ∧
        rv N₀ ((p 0) ^ 2 * (p 1) ^ 2) = K₀.rvUniformizer}

/-- `example322SetA` as an `ℝ((t))`-definable `VF`-object in `VF² × RV⁰`. -/
def example322VFObjA : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  vfObjOfFormula example322SetA
    (formulaEqZero (Term.var 1) ⊓ formulaRvEqT (FiberDisc.termPow6 (Term.var 0)))
    (fun x => by
      set v : Fin 2 → N₀ := fun i => (x i).val
      simp only [Formula.realize_inf,
        realize_formulaEqZero v (Term.var 1) (x 1) rfl,
        realize_formulaRvEqT v _ ((x 0) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 0) (x 0) rfl)]
      rfl)

/-- `example322SetA'` as an `ℝ((t))`-definable `VF`-object in `VF² × RV⁰`. -/
def example322VFObjA' : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  vfObjOfFormula example322SetA'
    (formulaEqZero (Term.var 0) ⊓ formulaRvEqT (FiberDisc.termPow6 (Term.var 1)))
    (fun x => by
      set v : Fin 2 → N₀ := fun i => (x i).val
      simp only [Formula.realize_inf,
        realize_formulaEqZero v (Term.var 0) (x 0) rfl,
        realize_formulaRvEqT v _ ((x 1) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 1) (x 1) rfl)]
      rfl)

/-- `example322SetB` as an `ℝ((t))`-definable `VF`-object in `VF² × RV⁰`. -/
def example322VFObjB : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  vfObjOfFormula example322SetB
    ((formulaValGtT (FiberDisc.termPow6 (Term.var 1)) ⊓ ∼(formulaEqZero (FiberDisc.termPow6 (Term.var 1)))) ⊓
      (formulaValGtT (termX2Y2 (Term.var 0) (Term.var 1)) ⊓
        formulaRvEqT (FiberDisc.termPow6 (Term.var 0))))
    (fun x => by
      set v : Fin 2 → N₀ := fun i => (x i).val
      simp only [Formula.realize_inf, Formula.realize_not,
        realize_formulaValGtT v _ ((x 1) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 1) (x 1) rfl),
        realize_formulaEqZero v _ ((x 1) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 1) (x 1) rfl),
        realize_formulaValGtT v _ ((x 0) ^ 2 * (x 1) ^ 2)
          (realize_termX2Y2 v (Term.var 0) (Term.var 1) (x 0) (x 1) rfl rfl),
        realize_formulaRvEqT v _ ((x 0) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 0) (x 0) rfl),
        ← vfValueHom_lt_infinity_iff]
      rfl)

/-- `example322SetB'` as an `ℝ((t))`-definable `VF`-object in `VF² × RV⁰`. -/
def example322VFObjB' : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  vfObjOfFormula example322SetB'
    ((formulaValGtT (FiberDisc.termPow6 (Term.var 0)) ⊓ ∼(formulaEqZero (FiberDisc.termPow6 (Term.var 0)))) ⊓
      (formulaValGtT (termX2Y2 (Term.var 0) (Term.var 1)) ⊓
        formulaRvEqT (FiberDisc.termPow6 (Term.var 1))))
    (fun x => by
      set v : Fin 2 → N₀ := fun i => (x i).val
      simp only [Formula.realize_inf, Formula.realize_not,
        realize_formulaValGtT v _ ((x 0) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 0) (x 0) rfl),
        realize_formulaEqZero v _ ((x 0) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 0) (x 0) rfl),
        realize_formulaValGtT v _ ((x 0) ^ 2 * (x 1) ^ 2)
          (realize_termX2Y2 v (Term.var 0) (Term.var 1) (x 0) (x 1) rfl rfl),
        realize_formulaRvEqT v _ ((x 1) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 1) (x 1) rfl),
        ← vfValueHom_lt_infinity_iff]
      rfl)

/-- `example322SetC` as an `ℝ((t))`-definable `VF`-object in `VF² × RV⁰`. -/
def example322VFObjC : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  vfObjOfFormula example322SetC
    (formulaValEqT (FiberDisc.termPow6 (Term.var 0)) ⊓
      (formulaValEqT (termX2Y2 (Term.var 0) (Term.var 1)) ⊓
        formulaRvEqT (termX6AddX2Y2 (Term.var 0) (Term.var 1))))
    (fun x => by
      set v : Fin 2 → N₀ := fun i => (x i).val
      simp only [Formula.realize_inf,
        realize_formulaValEqT v _ ((x 0) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 0) (x 0) rfl),
        realize_formulaValEqT v _ ((x 0) ^ 2 * (x 1) ^ 2)
          (realize_termX2Y2 v (Term.var 0) (Term.var 1) (x 0) (x 1) rfl rfl),
        realize_formulaRvEqT v _ ((x 0) ^ 6 + (x 0) ^ 2 * (x 1) ^ 2)
          (realize_termX6AddX2Y2 v (Term.var 0) (Term.var 1) (x 0) (x 1) rfl rfl)]
      rfl)

/-- `example322SetC'` as an `ℝ((t))`-definable `VF`-object in `VF² × RV⁰`. -/
def example322VFObjC' : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  vfObjOfFormula example322SetC'
    (formulaValEqT (termX2Y2 (Term.var 0) (Term.var 1)) ⊓
      (formulaValEqT (FiberDisc.termPow6 (Term.var 1)) ⊓
        formulaRvEqT (termX6AddX2Y2 (Term.var 1) (Term.var 0))))
    (fun x => by
      set v : Fin 2 → N₀ := fun i => (x i).val
      simp only [Formula.realize_inf,
        realize_formulaValEqT v _ ((x 0) ^ 2 * (x 1) ^ 2)
          (realize_termX2Y2 v (Term.var 0) (Term.var 1) (x 0) (x 1) rfl rfl),
        realize_formulaValEqT v _ ((x 1) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 1) (x 1) rfl),
        realize_formulaRvEqT v _ ((x 1) ^ 6 + (x 1) ^ 2 * (x 0) ^ 2)
          (realize_termX6AddX2Y2 v (Term.var 1) (Term.var 0) (x 1) (x 0) rfl rfl)]
      have hcomm : (x 1) ^ 6 + (x 1) ^ 2 * (x 0) ^ 2 = (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 6 := by ring
      rw [hcomm]
      rfl)

/-- `example322SetD` as an `ℝ((t))`-definable `VF`-object in `VF² × RV⁰`. -/
def example322VFObjD : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ :=
  vfObjOfFormula example322SetD
    (formulaValGtT (FiberDisc.termPow6 (Term.var 0)) ⊓
      (formulaValGtT (FiberDisc.termPow6 (Term.var 1)) ⊓
        formulaRvEqT (termX2Y2 (Term.var 0) (Term.var 1))))
    (fun x => by
      set v : Fin 2 → N₀ := fun i => (x i).val
      simp only [Formula.realize_inf,
        realize_formulaValGtT v _ ((x 0) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 0) (x 0) rfl),
        realize_formulaValGtT v _ ((x 1) ^ 6) (FiberDisc.realize_termPow6 v (Term.var 1) (x 1) rfl),
        realize_formulaRvEqT v _ ((x 0) ^ 2 * (x 1) ^ 2)
          (realize_termX2Y2 v (Term.var 0) (Term.var 1) (x 0) (x 1) rfl rfl)]
      rfl)

/-- The `puR`-trace object of `A` in `VF_puR`. -/
def example322PieceA : TraceVFObj M₀ := M₀.vfTraceObj example322VFObjA
/-- The `puR`-trace object of `A'` in `VF_puR`. -/
def example322PieceA' : TraceVFObj M₀ := M₀.vfTraceObj example322VFObjA'
/-- The `puR`-trace object of `B` in `VF_puR`. -/
def example322PieceB : TraceVFObj M₀ := M₀.vfTraceObj example322VFObjB
/-- The `puR`-trace object of `B'` in `VF_puR`. -/
def example322PieceB' : TraceVFObj M₀ := M₀.vfTraceObj example322VFObjB'
/-- The `puR`-trace object of `C` in `VF_puR`. -/
def example322PieceC : TraceVFObj M₀ := M₀.vfTraceObj example322VFObjC
/-- The `puR`-trace object of `C'` in `VF_puR`. -/
def example322PieceC' : TraceVFObj M₀ := M₀.vfTraceObj example322VFObjC'
/-- The `puR`-trace object of `D` in `VF_puR`. -/
def example322PieceD : TraceVFObj M₀ := M₀.vfTraceObj example322VFObjD

/-! ### Part 4 · Inclusions, pairwise disjointness, and partition of `𝒳¹ = 𝒳(puR)` -/

namespace Examples.Example322Partition

theorem example322SetC_val_y6 {p : Fin 2 → VF N₀} (hp : p ∈ example322SetC) :
    Values.vfValueHom ((p 1) ^ 6) = (K₀.tGamma ^ 2).val := by
  have hx6 : Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val := hp.1
  have hx2y2 : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val := hp.2.1
  have h1 : Values.vfValueHom ((p 0) ^ 6) * Values.vfValueHom ((p 1) ^ 6) =
      (Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2)) ^ 3 := by
    rw [← map_mul, ← map_pow]
    congr 1; ring
  rw [hx6, hx2y2] at h1
  have hpow3 : (K₀.tGamma ^ 3).val = K₀.tGamma.val ^ 3 := map_pow Values.gammaValHom K₀.tGamma 3
  have hy6_ne : Values.vfValueHom ((p 1) ^ 6) ≠ Values.infinity := by
    intro hinf
    have h0 : K₀.tGamma.val * 0 = (K₀.tGamma ^ 3).val := by
      calc K₀.tGamma.val * 0
          = K₀.tGamma.val * Values.vfValueHom ((p 1) ^ 6) :=
              congrArg (K₀.tGamma.val * ·) (Values.infinity_eq_zero.symm.trans hinf.symm)
        _ = K₀.tGamma.val ^ 3 := h1
        _ = (K₀.tGamma ^ 3).val := hpow3.symm
    rw [mul_zero] at h0
    exact (K₀.tGamma ^ 3).property (h0.symm.trans Values.infinity_eq_zero.symm)
  let δ : Values.Gamma (M := N₀) := ⟨Values.vfValueHom ((p 1) ^ 6), hy6_ne⟩
  have hδ : K₀.tGamma * δ = K₀.tGamma ^ 3 := by
    apply Subtype.ext
    change (K₀.tGamma * δ).val = (K₀.tGamma ^ 3).val
    rw [Values.gamma_val_mul, hpow3]
    exact h1
  have hδ2 : δ = K₀.tGamma ^ 2 := by
    apply mul_left_cancel (a := K₀.tGamma)
    rw [hδ]; group
  exact congrArg Subtype.val hδ2

theorem example322SetC'_val_x6 {p : Fin 2 → VF N₀} (hp : p ∈ example322SetC') :
    Values.vfValueHom ((p 0) ^ 6) = (K₀.tGamma ^ 2).val := by
  have hp' : ![p 1, p 0] ∈ example322SetC := by
    refine ⟨hp.2.1, ?_, ?_⟩
    · simpa [mul_comm] using hp.1
    · simpa [add_comm, mul_comm] using hp.2.2
  simpa using example322SetC_val_y6 hp'

theorem tGamma_lt_sq : K₀.tGamma.val < (K₀.tGamma ^ 2).val := by
  change K₀.tGamma < K₀.tGamma ^ 2
  rw [sq]
  exact lt_mul_of_one_lt_right' K₀.tGamma K₀.one_lt_tGamma

theorem example322SetA_subset : example322SetA ⊆ example328MilnorFiber K₀ := by
  intro p ⟨hy0, hrv⟩
  have hx6 : Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have hxM : P₀.v (p 0) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 0)).mpr
      (vfValueHom_pos_of_pow_ge (p 0) 6 (by decide) K₀.one_lt_tGamma hx6.ge)
  have hyM : P₀.v (p 1) < 1 := by
    rw [hy0, map_zero]; exact zero_lt_one
  refine ⟨⟨hxM, hyM⟩, ?_⟩
  change rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer
  rw [hy0]; simpa using hrv

theorem example322SetA'_subset : example322SetA' ⊆ example328MilnorFiber K₀ := by
  intro p ⟨hx0, hrv⟩
  have hy6 : Values.vfValueHom ((p 1) ^ 6) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have hxM : P₀.v (p 0) < 1 := by
    rw [hx0, map_zero]; exact zero_lt_one
  have hyM : P₀.v (p 1) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 1)).mpr
      (vfValueHom_pos_of_pow_ge (p 1) 6 (by decide) K₀.one_lt_tGamma hy6.ge)
  refine ⟨⟨hxM, hyM⟩, ?_⟩
  change rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer
  rw [hx0]; simpa using hrv

theorem example322SetB_subset : example322SetB ⊆ example328MilnorFiber K₀ := by
  intro p ⟨⟨hy6gt, _⟩, hx2y2gt, hrv⟩
  have hx6 : Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have hxM : P₀.v (p 0) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 0)).mpr
      (vfValueHom_pos_of_pow_ge (p 0) 6 (by decide) K₀.one_lt_tGamma hx6.ge)
  have hyM : P₀.v (p 1) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 1)).mpr
      (vfValueHom_pos_of_pow_ge (p 1) 6 (by decide) K₀.one_lt_tGamma hy6gt.le)
  refine ⟨⟨hxM, hyM⟩, ?_⟩
  change rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer
  rw [add_assoc]
  have htail : Values.vfValueHom ((p 0) ^ 6) < Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) :=
    lt_of_lt_of_le (by rw [hx6]; exact lt_min hx2y2gt hy6gt) (vfValueHom_add_ge_min _ _)
  rw [rv_add_eq_left_of_vfValueHom_lt htail]
  exact hrv

theorem example322SetB'_subset : example322SetB' ⊆ example328MilnorFiber K₀ := by
  intro p ⟨⟨hx6gt, _⟩, hx2y2gt, hrv⟩
  have hy6 : Values.vfValueHom ((p 1) ^ 6) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have hxM : P₀.v (p 0) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 0)).mpr
      (vfValueHom_pos_of_pow_ge (p 0) 6 (by decide) K₀.one_lt_tGamma hx6gt.le)
  have hyM : P₀.v (p 1) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 1)).mpr
      (vfValueHom_pos_of_pow_ge (p 1) 6 (by decide) K₀.one_lt_tGamma hy6.ge)
  refine ⟨⟨hxM, hyM⟩, ?_⟩
  change rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer
  have hhead : Values.vfValueHom ((p 1) ^ 6) < Values.vfValueHom ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) :=
    lt_of_lt_of_le (by rw [hy6]; exact lt_min hx6gt hx2y2gt) (vfValueHom_add_ge_min _ _)
  rw [rv_add_eq_right_of_vfValueHom_lt hhead]
  exact hrv

theorem example322SetC_subset : example322SetC ⊆ example328MilnorFiber K₀ := by
  intro p hp
  have hy6 : Values.vfValueHom ((p 1) ^ 6) = (K₀.tGamma ^ 2).val := example322SetC_val_y6 hp
  have hxM : P₀.v (p 0) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 0)).mpr
      (vfValueHom_pos_of_pow_ge (p 0) 6 (by decide) K₀.one_lt_tGamma hp.1.ge)
  have hyM : P₀.v (p 1) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 1)).mpr
      (vfValueHom_pos_of_pow_ge (p 1) 6 (by decide) K₀.one_lt_tGamma (hy6 ▸ tGamma_lt_sq.le))
  refine ⟨⟨hxM, hyM⟩, ?_⟩
  change rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer
  have hsum : Values.vfValueHom ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hp.2.2).trans K₀.vrv_rvUniformizer
  have hlt : Values.vfValueHom ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) < Values.vfValueHom ((p 1) ^ 6) := by
    rw [hsum, hy6]; exact tGamma_lt_sq
  rw [rv_add_eq_left_of_vfValueHom_lt hlt]
  exact hp.2.2

theorem example322SetC'_subset : example322SetC' ⊆ example328MilnorFiber K₀ := by
  intro p hp
  have hx6 : Values.vfValueHom ((p 0) ^ 6) = (K₀.tGamma ^ 2).val := example322SetC'_val_x6 hp
  have hxM : P₀.v (p 0) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 0)).mpr
      (vfValueHom_pos_of_pow_ge (p 0) 6 (by decide) K₀.one_lt_tGamma (hx6 ▸ tGamma_lt_sq.le))
  have hyM : P₀.v (p 1) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 1)).mpr
      (vfValueHom_pos_of_pow_ge (p 1) 6 (by decide) K₀.one_lt_tGamma hp.2.1.ge)
  refine ⟨⟨hxM, hyM⟩, ?_⟩
  change rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer
  rw [add_assoc]
  have hsum : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hp.2.2).trans K₀.vrv_rvUniformizer
  have hlt : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) < Values.vfValueHom ((p 0) ^ 6) := by
    rw [hsum, hx6]; exact tGamma_lt_sq
  rw [rv_add_eq_right_of_vfValueHom_lt hlt]
  exact hp.2.2

theorem example322SetD_subset : example322SetD ⊆ example328MilnorFiber K₀ := by
  intro p ⟨hx6gt, hy6gt, hrv⟩
  have hxM : P₀.v (p 0) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 0)).mpr
      (vfValueHom_pos_of_pow_ge (p 0) 6 (by decide) K₀.one_lt_tGamma hx6gt.le)
  have hyM : P₀.v (p 1) < 1 :=
    (v_lt_one_iff_one_lt_vfValueHom P₀ (p 1)).mpr
      (vfValueHom_pos_of_pow_ge (p 1) 6 (by decide) K₀.one_lt_tGamma hy6gt.le)
  refine ⟨⟨hxM, hyM⟩, ?_⟩
  change rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer
  have hx2y2 : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have heq : (p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6 =
      (p 0) ^ 2 * (p 1) ^ 2 + ((p 0) ^ 6 + (p 1) ^ 6) := by ring
  rw [heq]
  have hlt : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) < Values.vfValueHom ((p 0) ^ 6 + (p 1) ^ 6) :=
    lt_of_lt_of_le (by rw [hx2y2]; exact lt_min hx6gt hy6gt) (vfValueHom_add_ge_min _ _)
  rw [rv_add_eq_left_of_vfValueHom_lt hlt]
  exact hrv

/-- Indexed family of the seven subsets `(A, A', B, B', C, C', D)` of `VF²`. -/
def sevenSets : Fin 7 → Set (Fin 2 → VF N₀)
  | 0 => example322SetA
  | 1 => example322SetA'
  | 2 => example322SetB
  | 3 => example322SetB'
  | 4 => example322SetC
  | 5 => example322SetC'
  | 6 => example322SetD

/-- Tag each point of `VF²` by which of the seven pieces `A, A', B, B', C, C', D` it could lie in. -/
def classifyPiece (p : Fin 2 → VF N₀) : Fin 7 :=
  if Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val then
    if p 1 = 0 then 0
    else if Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val then 4
    else 2
  else if Values.vfValueHom ((p 1) ^ 6) = K₀.tGamma.val then
    if p 0 = 0 then 1
    else if Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val then 5
    else 3
  else 6

theorem classifyPiece_eq (i : Fin 7) {p : Fin 2 → VF N₀} (hp : p ∈ sevenSets i) :
    classifyPiece p = i := by
  have hx6_eq : ∀ {q : Fin 2 → VF N₀}, rv N₀ ((q 0) ^ 6) = K₀.rvUniformizer →
      Values.vfValueHom ((q 0) ^ 6) = K₀.tGamma.val := fun h =>
    (vfValueHom_eq_of_rv_eq h).trans K₀.vrv_rvUniformizer
  have hy6_eq : ∀ {q : Fin 2 → VF N₀}, rv N₀ ((q 1) ^ 6) = K₀.rvUniformizer →
      Values.vfValueHom ((q 1) ^ 6) = K₀.tGamma.val := fun h =>
    (vfValueHom_eq_of_rv_eq h).trans K₀.vrv_rvUniformizer
  have h_gt_of_zero : ∀ {x : VF N₀}, x = 0 → K₀.tGamma.val < Values.vfValueHom (x ^ 6) := by
    intro x hx; subst hx; rw [zero_pow (by decide), map_zero, ← Values.infinity_eq_zero]
    exact lt_of_le_of_ne (Values.le_infinity _) K₀.tGamma.property
  fin_cases i <;> dsimp only [sevenSets, classifyPiece] at hp ⊢
  · -- 0: A
    rw [ite_eq_left (hx6_eq hp.2), ite_eq_left hp.1]; rfl
  · -- 1: A'
    rw [ite_eq_right (ne_of_gt (h_gt_of_zero hp.1)), ite_eq_left (hy6_eq hp.2), ite_eq_left hp.1]; rfl
  · -- 2: B
    have hy0 : p 1 ≠ 0 := by
      intro h0
      exact (ne_of_lt hp.1.2) (by rw [h0, zero_pow (by decide), map_zero, Values.infinity_eq_zero])
    rw [ite_eq_left (hx6_eq hp.2.2), ite_eq_right hy0, ite_eq_right (ne_of_gt hp.2.1)]; rfl
  · -- 3: B'
    have hx0 : p 0 ≠ 0 := by
      intro h0
      exact (ne_of_lt hp.1.2) (by rw [h0, zero_pow (by decide), map_zero, Values.infinity_eq_zero])
    rw [ite_eq_right (ne_of_gt hp.1.1), ite_eq_left (hy6_eq hp.2.2), ite_eq_right hx0,
      ite_eq_right (ne_of_gt hp.2.1)]; rfl
  · -- 4: C
    have hy0 : p 1 ≠ 0 := by
      intro h0
      have hinf : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = Values.infinity := by
        rw [h0, zero_pow (by decide), mul_zero, map_zero, Values.infinity_eq_zero]
      exact K₀.tGamma.property (hp.2.1.symm.trans hinf)
    rw [ite_eq_left hp.1, ite_eq_right hy0, ite_eq_left hp.2.1]; rfl
  · -- 5: C'
    have hx6 : Values.vfValueHom ((p 0) ^ 6) ≠ K₀.tGamma.val := by
      rw [example322SetC'_val_x6 hp]
      exact ne_of_gt tGamma_lt_sq
    have hx0 : p 0 ≠ 0 := by
      intro h0
      have hinf : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = Values.infinity := by
        rw [h0, zero_pow (by decide), zero_mul, map_zero, Values.infinity_eq_zero]
      exact K₀.tGamma.property (hp.1.symm.trans hinf)
    rw [ite_eq_right hx6, ite_eq_left hp.2.1, ite_eq_right hx0, ite_eq_left hp.1]; rfl
  · -- 6: D
    rw [ite_eq_right (ne_of_gt hp.1), ite_eq_right (ne_of_gt hp.2.1)]; rfl

theorem sevenSets_pairwise_disjoint : Pairwise (fun i j => Disjoint (sevenSets i) (sevenSets j)) :=
  fun i j hij => Set.disjoint_left.mpr fun _ hi hj =>
    hij ((classifyPiece_eq i hi).symm.trans (classifyPiece_eq j hj))

/-- Covering of `𝒳¹ = 𝒳(puR)` by the seven sets, using non-cancellation of squares in `puR`. -/
theorem mem_sevenSets_of_mem_realMilnor {p : Fin 2 → VF N₀}
    (hpX : p ∈ example328MilnorFiber K₀)
    (hpR : ∀ i : Fin 2, p i ∈ ambientRealPuiseuxSubfield A₀) :
    ∃ i : Fin 7, p ∈ sevenSets i := by
  have hrv : rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer := hpX.2
  have hvf : Values.vfValueHom ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.tGamma.val :=
    (vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have hsq : (p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6 =
      ((p 0) ^ 3) ^ 2 + (p 0 * p 1) ^ 2 + ((p 1) ^ 3) ^ 2 := by ring
  have hnoncancel := realPuiseux_noncancel_three_squares A₀
    (Subfield.pow_mem _ (hpR 0) 3)
    (Subfield.mul_mem _ (hpR 0) (hpR 1))
    (Subfield.pow_mem _ (hpR 1) 3)
  have he1 : ((p 0) ^ 3) ^ 2 = (p 0) ^ 6 := by ring
  have he2 : (p 0 * p 1) ^ 2 = (p 0) ^ 2 * (p 1) ^ 2 := by ring
  have he3 : ((p 1) ^ 3) ^ 2 = (p 1) ^ 6 := by ring
  rw [hsq, hnoncancel, he1, he2, he3] at hvf
  have hx6_ge : K₀.tGamma.val ≤ Values.vfValueHom ((p 0) ^ 6) :=
    hvf.symm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx2y2_ge : K₀.tGamma.val ≤ Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) :=
    hvf.symm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hy6_ge : K₀.tGamma.val ≤ Values.vfValueHom ((p 1) ^ 6) :=
    hvf.symm.le.trans (min_le_right _ _)
  -- `v(x⁶) = 1` and `v(y⁶) = 1` cannot hold simultaneously (else `v(x²y²) = 2/3 < 1`).
  have hnot_both : ¬ (Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val ∧
      Values.vfValueHom ((p 1) ^ 6) = K₀.tGamma.val) := by
    rintro ⟨hx1, hy1⟩
    have hx0 : p 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), map_zero] at hx1
      exact K₀.tGamma.property (hx1.symm.trans Values.infinity_eq_zero.symm)
    have hy0 : p 1 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), map_zero] at hy1
      exact K₀.tGamma.property (hy1.symm.trans Values.infinity_eq_zero.symm)
    have hxy0 : (p 0) ^ 2 * (p 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0)
    let δ : Values.Gamma (M := N₀) :=
      ⟨Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2), ne_of_lt ((vfValueHom_lt_infinity_iff _).mpr hxy0)⟩
    have hδ_ge : K₀.tGamma ≤ δ := hx2y2_ge
    have hδ3 : δ ^ 3 = K₀.tGamma ^ 2 := by
      apply Subtype.ext
      have hpow : (δ ^ 3).val = (Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2)) ^ 3 :=
        map_pow Values.gammaValHom δ 3
      rw [hpow, ← map_pow]
      have h3 : ((p 0) ^ 2 * (p 1) ^ 2) ^ 3 = (p 0) ^ 6 * (p 1) ^ 6 := by ring
      rw [h3, map_mul, hx1, hy1, sq, Values.gamma_val_mul]
    have hge3 : K₀.tGamma ^ 3 ≤ K₀.tGamma ^ 2 := by
      rw [← hδ3]
      exact pow_le_pow_left' hδ_ge 3
    have hlt3 : K₀.tGamma ^ 2 < K₀.tGamma ^ 3 := by
      have h3 : K₀.tGamma ^ 3 = K₀.tGamma ^ 2 * K₀.tGamma := pow_succ K₀.tGamma 2
      rw [h3]
      simpa only [mul_one] using (mul_lt_mul_iff_left (K₀.tGamma ^ 2)).mpr K₀.one_lt_tGamma
    exact not_lt_of_ge hge3 hlt3
  rcases eq_or_lt_of_le hx6_ge with hx6eq | hx6gt
  · have hx6eq' : Values.vfValueHom ((p 0) ^ 6) = K₀.tGamma.val := hx6eq.symm
    have hy6gt : K₀.tGamma.val < Values.vfValueHom ((p 1) ^ 6) :=
      lt_of_le_of_ne hy6_ge (fun h => hnot_both ⟨hx6eq', h.symm⟩)
    rcases eq_or_lt_of_le hx2y2_ge with hx2eq | hx2gt
    · -- Case C: v(x⁶) = v(x²y²) = 1
      have hrvC : rv N₀ ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) = K₀.rvUniformizer := by
        have hsum_val : Values.vfValueHom ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val := by
          have h2 := realPuiseux_noncancel_two_squares A₀
            (Subfield.pow_mem _ (hpR 0) 3) (Subfield.mul_mem _ (hpR 0) (hpR 1))
          rw [he1, he2] at h2
          rw [h2, hx6eq', ← hx2eq, min_self]
        have hlt : Values.vfValueHom ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) <
            Values.vfValueHom ((p 1) ^ 6) := by rw [hsum_val]; exact hy6gt
        rw [← rv_add_eq_left_of_vfValueHom_lt hlt]
        exact hrv
      exact ⟨4, hx6eq', hx2eq.symm, hrvC⟩
    · -- Case A or B: v(x⁶) = 1, v(x²y²) > 1, v(y⁶) > 1
      have hrvX6 : rv N₀ ((p 0) ^ 6) = K₀.rvUniformizer := by
        rw [add_assoc] at hrv
        have hlt : Values.vfValueHom ((p 0) ^ 6) <
            Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) :=
          lt_of_lt_of_le (by rw [hx6eq']; exact lt_min hx2gt hy6gt) (vfValueHom_add_ge_min _ _)
        rwa [rv_add_eq_left_of_vfValueHom_lt hlt] at hrv
      by_cases hy0 : p 1 = 0
      · exact ⟨0, hy0, hrvX6⟩
      · exact ⟨2, ⟨hy6gt, (vfValueHom_lt_infinity_iff _).mpr (pow_ne_zero 6 hy0)⟩, hx2gt, hrvX6⟩
  · rcases eq_or_lt_of_le hy6_ge with hy6eq | hy6gt
    · have hy6eq' : Values.vfValueHom ((p 1) ^ 6) = K₀.tGamma.val := hy6eq.symm
      rcases eq_or_lt_of_le hx2y2_ge with hx2eq | hx2gt
      · -- Case C': v(x²y²) = v(y⁶) = 1
        have hrvC' : rv N₀ ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.rvUniformizer := by
          have hsum_val : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) = K₀.tGamma.val := by
            have h2 := realPuiseux_noncancel_two_squares A₀
              (Subfield.mul_mem _ (hpR 0) (hpR 1)) (Subfield.pow_mem _ (hpR 1) 3)
            rw [he2, he3] at h2
            rw [h2, ← hx2eq, hy6eq', min_self]
          have hlt : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6) <
              Values.vfValueHom ((p 0) ^ 6) := by rw [hsum_val]; exact hx6gt
          rw [add_assoc] at hrv
          rwa [rv_add_eq_right_of_vfValueHom_lt hlt] at hrv
        exact ⟨5, hx2eq.symm, hy6eq', hrvC'⟩
      · -- Case A' or B': v(y⁶) = 1, v(x²y²) > 1, v(x⁶) > 1
        have hrvY6 : rv N₀ ((p 1) ^ 6) = K₀.rvUniformizer := by
          have hlt : Values.vfValueHom ((p 1) ^ 6) <
              Values.vfValueHom ((p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2) :=
            lt_of_lt_of_le (by rw [hy6eq']; exact lt_min hx6gt hx2gt) (vfValueHom_add_ge_min _ _)
          rwa [rv_add_eq_right_of_vfValueHom_lt hlt] at hrv
        by_cases hx0 : p 0 = 0
        · exact ⟨1, hx0, hrvY6⟩
        · exact ⟨3, ⟨hx6gt, (vfValueHom_lt_infinity_iff _).mpr (pow_ne_zero 6 hx0)⟩, hx2gt, hrvY6⟩
    · -- Case D: v(x⁶) > 1, v(y⁶) > 1, so v(x²y²) = 1
      have hx2eq' : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) = K₀.tGamma.val := by
        apply le_antisymm _ hx2y2_ge
        by_contra hgt
        have hmin_gt : K₀.tGamma.val <
            min (min (Values.vfValueHom ((p 0) ^ 6)) (Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2)))
              (Values.vfValueHom ((p 1) ^ 6)) :=
          lt_min (lt_min hx6gt (not_le.mp hgt)) hy6gt
        rw [hvf] at hmin_gt
        exact lt_irrefl _ hmin_gt
      have hrvD : rv N₀ ((p 0) ^ 2 * (p 1) ^ 2) = K₀.rvUniformizer := by
        have heq : (p 0) ^ 6 + (p 0) ^ 2 * (p 1) ^ 2 + (p 1) ^ 6 =
            (p 0) ^ 2 * (p 1) ^ 2 + ((p 0) ^ 6 + (p 1) ^ 6) := by ring
        rw [heq] at hrv
        have hlt : Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) <
            Values.vfValueHom ((p 0) ^ 6 + (p 1) ^ 6) :=
          lt_of_lt_of_le (by rw [hx2eq']; exact lt_min hx6gt hy6gt) (vfValueHom_add_ge_min _ _)
        rwa [rv_add_eq_left_of_vfValueHom_lt hlt] at hrv
      exact ⟨6, hx6gt, hy6gt, hrvD⟩

end Examples.Example322Partition

/-- **Example 3.22 (non-cancellation of leading terms in `puR`)**:
for `x, y ∈ puR`, since `x⁶`, `x²y²`, and `y⁶` are squares, no leading-term cancellation occurs
between them, giving `v(x⁶ + x²y² + y⁶) = min(v(x⁶), v(x²y²), v(y⁶))` and
`v(x⁶ + x²y²) = min(v(x⁶), v(x²y²))`. -/
theorem example322_realPuiseux_noncancellation {x y : VF N₀}
    (hx : x ∈ ambientRealPuiseuxSubfield A₀) (hy : y ∈ ambientRealPuiseuxSubfield A₀) :
    Values.vfValueHom (x ^ 6 + x ^ 2 * y ^ 2 + y ^ 6) =
        min (min (Values.vfValueHom (x ^ 6)) (Values.vfValueHom (x ^ 2 * y ^ 2)))
          (Values.vfValueHom (y ^ 6)) ∧
      Values.vfValueHom (x ^ 6 + x ^ 2 * y ^ 2) =
        min (Values.vfValueHom (x ^ 6)) (Values.vfValueHom (x ^ 2 * y ^ 2)) := by
  have he1 : (x ^ 3) ^ 2 = x ^ 6 := by ring
  have he2 : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
  have he3 : (y ^ 3) ^ 2 = y ^ 6 := by ring
  have h3 := realPuiseux_noncancel_three_squares A₀
    (Subfield.pow_mem _ hx 3) (Subfield.mul_mem _ hx hy) (Subfield.pow_mem _ hy 3)
  have h2 := realPuiseux_noncancel_two_squares A₀
    (Subfield.pow_mem _ hx 3) (Subfield.mul_mem _ hx hy)
  rw [he1, he2, he3] at h3
  rw [he1, he2] at h2
  exact ⟨h3, h2⟩

/-- **Example 3.22 (partition of `𝒳¹ = 𝒳(puR)` into the seven pieces)**:
the seven `ℝ((t))`-definable subsets `A, A', B, B', C, C', D` are pairwise disjoint subsets of
`𝒳` already in `VF²`, and their `puR`-traces partition `𝒳¹ = 𝒳(puR)`: every point of `𝒳¹` lies in
a unique one of the seven `puR`-traces. -/
theorem example322_partition_realMilnor :
    (∀ i : Fin 7, sevenSets i ⊆ example328MilnorFiber K₀) ∧
      Pairwise (fun i j => Disjoint (sevenSets i) (sevenSets j)) ∧
      (∀ q : Mixed N₀ 2 0,
        q ∈ example322RealMilnorFiberObj.carrier ↔
          q ∈ example322PieceA.carrier ∨ q ∈ example322PieceA'.carrier ∨
          q ∈ example322PieceB.carrier ∨ q ∈ example322PieceB'.carrier ∨
          q ∈ example322PieceC.carrier ∨ q ∈ example322PieceC'.carrier ∨
          q ∈ example322PieceD.carrier) := by
  have hsub : ∀ i : Fin 7, sevenSets i ⊆ example328MilnorFiber K₀ := by
    intro i; fin_cases i
    · exact example322SetA_subset
    · exact example322SetA'_subset
    · exact example322SetB_subset
    · exact example322SetB'_subset
    · exact example322SetC_subset
    · exact example322SetC'_subset
    · exact example322SetD_subset
  refine ⟨hsub, sevenSets_pairwise_disjoint, fun q => ?_⟩
  constructor
  · rintro ⟨hqX, hqM⟩
    have hpR : ∀ i : Fin 2, q.1 i ∈ ambientRealPuiseuxSubfield A₀ := fun i =>
      (vfFieldCarrier_vf (ambientRealPuiseuxSubfield A₀) (q.1 i)).mp (hqM.1 i)
    obtain ⟨i, hi⟩ := mem_sevenSets_of_mem_realMilnor hqX hpR
    fin_cases i
    · exact Or.inl ⟨hi, hqM⟩
    · exact Or.inr (Or.inl ⟨hi, hqM⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hi, hqM⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hqM⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hqM⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hqM⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hqM⟩)))))
  · rintro (h | h | h | h | h | h | h)
    · exact ⟨example322SetA_subset h.1, h.2⟩
    · exact ⟨example322SetA'_subset h.1, h.2⟩
    · exact ⟨example322SetB_subset h.1, h.2⟩
    · exact ⟨example322SetB'_subset h.1, h.2⟩
    · exact ⟨example322SetC_subset h.1, h.2⟩
    · exact ⟨example322SetC'_subset h.1, h.2⟩
    · exact ⟨example322SetD_subset h.1, h.2⟩

/-- **Example 3.22 (cancellation over `puC`)**:
in contrast to `puR`, leading terms of `x⁶` and `x²y²` can cancel in the complex Puiseux field
`puC = ℂ⟨⟨t⟩⟩`: there exists a point `(x, y) ∈ 𝒳(puC)` with `v(x⁶) = v(x²y²) < 1`, which
consequently does not lie in any of the seven sets `A, A', B, B', C, C', D`. -/
theorem example322_complexPuiseux_cancellation :
    ∃ p : Fin 2 → VF N₀,
      (∀ i : Fin 2, p i ∈ ambientComplexPuiseuxSubfield A₀) ∧
      p ∈ example328MilnorFiber K₀ ∧
      Values.vfValueHom ((p 0) ^ 6) = Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) ∧
      Values.vfValueHom ((p 0) ^ 6) < K₀.tGamma.val ∧
      ∀ i : Fin 7, p ∉ sevenSets i := by
  let xC : ComplexPuiseux := puiseuxMonomial (1 / 10 : ℚ) (1 : ℂ)
  let yC : ComplexPuiseux :=
    puiseuxMonomial (1 / 5 : ℚ) Complex.I +
      puiseuxMonomial (3 / 5 : ℚ) (-(Complex.I / 2))
  let tC : ComplexPuiseux := puiseuxMonomial (1 : ℚ) (1 : ℂ)
  have htN : ambientComplexPuiseuxHom A₀ tC = K₀.uniformizer.val := by
    have h1 : K₀.uniformizer.val = ambientRealLaurentHom A₀ (HahnSeries.single (1 : ℤ) (1 : ℝ)) := rfl
    rw [h1, ambientRealLaurentHom_eq_comp_complexLaurent, RingHom.comp_apply,
      ambientComplexLaurentHom_eq_comp_complexPuiseux, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    symm
    ext q
    change (laurentToRational (k := ℂ) (n := 1) (by omega)
        (realLaurentToComplexLaurent (HahnSeries.single (1 : ℤ) (1 : ℝ)))).coeff q =
      (HahnSeries.single (1 : ℚ) (1 : ℂ)).coeff q
    have hrc : realLaurentToComplexLaurent (HahnSeries.single (1 : ℤ) (1 : ℝ)) =
        HahnSeries.single (1 : ℤ) (1 : ℂ) := by
      ext z
      rw [realLaurentToComplexLaurent, RealGround.hahnMapRingHom_coeff]
      by_cases hz : z = 1
      · subst hz; simp
      · simp [hz]
    rw [hrc]
    by_cases hq : q = 1
    · subst hq
      have h1q : rationalExponentMap 1 (1 : ℤ) = (1 : ℚ) := by
        change (1 : ℚ) / (1 : ℕ) = 1; simp
      rw [← h1q, PowerSeriesHensel.laurentToRational_coeff_map,
        HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    · rw [HahnSeries.coeff_single_of_ne hq]
      by_cases hmem : q ∈ Set.range (rationalExponentMap 1)
      · obtain ⟨z, rfl⟩ := hmem
        have hz1 : z ≠ 1 := by
          intro h; apply hq; subst h; change (1 : ℚ) / (1 : ℕ) = 1; simp
        rw [PowerSeriesHensel.laurentToRational_coeff_map, HahnSeries.coeff_single_of_ne hz1]
      · exact HahnSeries.embDomain_of_notMem_range hmem
  have hmul : ∀ (q₁ q₂ : ℚ) (c₁ c₂ : ℂ),
      puiseuxMonomial q₁ c₁ * puiseuxMonomial q₂ c₂ = puiseuxMonomial (q₁ + q₂) (c₁ * c₂) := by
    intro q₁ q₂ c₁ c₂
    apply Subtype.ext
    change HahnSeries.single q₁ c₁ * HahnSeries.single q₂ c₂ = HahnSeries.single (q₁ + q₂) (c₁ * c₂)
    exact HahnSeries.single_mul_single
  have hadd_same : ∀ (q : ℚ) (c₁ c₂ : ℂ),
      puiseuxMonomial q c₁ + puiseuxMonomial q c₂ = puiseuxMonomial q (c₁ + c₂) := by
    intro q c₁ c₂
    apply Subtype.ext
    change HahnSeries.single q c₁ + HahnSeries.single q c₂ = HahnSeries.single q (c₁ + c₂)
    exact (HahnSeries.single_add q c₁ c₂).symm
  have hzero : ∀ (q : ℚ), puiseuxMonomial q (0 : ℂ) = 0 := by
    intro q; apply Subtype.ext; ext x; change (HahnSeries.single q (0 : ℂ)).coeff x = 0; simp
  have hx2 : xC ^ 2 = puiseuxMonomial (1 / 5 : ℚ) (1 : ℂ) := by
    rw [sq, hmul]; norm_num
  have hx6 : xC ^ 6 = puiseuxMonomial (3 / 5 : ℚ) (1 : ℂ) := by
    have : xC ^ 6 = xC ^ 2 * (xC ^ 2 * xC ^ 2) := by ring
    rw [this, hx2, hmul, hmul]; norm_num
  have hy2 : yC ^ 2 =
      puiseuxMonomial (2 / 5 : ℚ) (-1 : ℂ) +
      puiseuxMonomial (4 / 5 : ℚ) (1 : ℂ) +
      puiseuxMonomial (6 / 5 : ℚ) (-1 / 4 : ℂ) := by
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    have h1 : (Complex.I : ℂ) * -(Complex.I / 2) = 1 / 2 := by
      have : (Complex.I : ℂ) * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      rw [this, hI2]; norm_num
    have h2 : -(Complex.I / 2) * (Complex.I : ℂ) = 1 / 2 := by rw [mul_comm, h1]
    have h3 : -(Complex.I / 2) * -(Complex.I / 2) = -1 / 4 := by
      have : -(Complex.I / 2) * -(Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
      rw [this, hI2]
    rw [sq]
    dsimp only [yC]
    rw [mul_add, add_mul, add_mul, hmul, hmul, hmul, hmul, hI2, h1, h2, h3]
    have hq1 : (1 / 5 : ℚ) + 1 / 5 = 2 / 5 := by norm_num
    have hq2 : (1 / 5 : ℚ) + 3 / 5 = 4 / 5 := by norm_num
    have hq3 : (3 / 5 : ℚ) + 1 / 5 = 4 / 5 := by norm_num
    have hq4 : (3 / 5 : ℚ) + 3 / 5 = 6 / 5 := by norm_num
    rw [hq1, hq2, hq3, hq4]
    have hmid : puiseuxMonomial (4 / 5 : ℚ) (1 / 2 : ℂ) + puiseuxMonomial (4 / 5 : ℚ) (1 / 2 : ℂ) =
        puiseuxMonomial (4 / 5 : ℚ) (1 : ℂ) := by
      rw [hadd_same]; norm_num
    calc (puiseuxMonomial (2 / 5 : ℚ) (-1 : ℂ) + puiseuxMonomial (4 / 5 : ℚ) (1 / 2 : ℂ)) +
          (puiseuxMonomial (4 / 5 : ℚ) (1 / 2 : ℂ) + puiseuxMonomial (6 / 5 : ℚ) (-1 / 4 : ℂ))
        = puiseuxMonomial (2 / 5 : ℚ) (-1 : ℂ) +
            (puiseuxMonomial (4 / 5 : ℚ) (1 / 2 : ℂ) + puiseuxMonomial (4 / 5 : ℚ) (1 / 2 : ℂ)) +
            puiseuxMonomial (6 / 5 : ℚ) (-1 / 4 : ℂ) := by ring
      _ = _ := by rw [hmid]
  have hx2y2 : xC ^ 2 * yC ^ 2 =
      puiseuxMonomial (3 / 5 : ℚ) (-1 : ℂ) + tC + puiseuxMonomial (7 / 5 : ℚ) (-1 / 4 : ℂ) := by
    rw [hx2, hy2, mul_add, mul_add, hmul, hmul, hmul]
    norm_num [tC]
  have hsum12 : xC ^ 6 + xC ^ 2 * yC ^ 2 = tC + puiseuxMonomial (7 / 5 : ℚ) (-1 / 4 : ℂ) := by
    rw [hx6, hx2y2]
    have hcancel : puiseuxMonomial (3 / 5 : ℚ) (1 : ℂ) + puiseuxMonomial (3 / 5 : ℚ) (-1 : ℂ) = 0 := by
      rw [hadd_same]; norm_num; exact hzero _
    calc puiseuxMonomial (3 / 5 : ℚ) (1 : ℂ) +
          (puiseuxMonomial (3 / 5 : ℚ) (-1 : ℂ) + tC + puiseuxMonomial (7 / 5 : ℚ) (-1 / 4 : ℂ))
        = (puiseuxMonomial (3 / 5 : ℚ) (1 : ℂ) + puiseuxMonomial (3 / 5 : ℚ) (-1 : ℂ)) +
            tC + puiseuxMonomial (7 / 5 : ℚ) (-1 / 4 : ℂ) := by ring
      _ = tC + puiseuxMonomial (7 / 5 : ℚ) (-1 / 4 : ℂ) := by rw [hcancel, zero_add]
  have hord_mon : ∀ (q : ℚ) {c : ℂ}, c ≠ 0 →
      ((puiseuxMonomial q c : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop = (q : WithTop ℚ) :=
    fun q _ hc => HahnSeries.orderTop_single hc
  have hord_x : (xC : HahnSeries ℚ ℂ).orderTop = ((1 / 10 : ℚ) : WithTop ℚ) :=
    hord_mon (1 / 10) one_ne_zero
  have hord_y : (yC : HahnSeries ℚ ℂ).orderTop = ((1 / 5 : ℚ) : WithTop ℚ) := by
    have h1 : ((puiseuxMonomial (1 / 5 : ℚ) Complex.I : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
        ((1 / 5 : ℚ) : WithTop ℚ) := hord_mon (1 / 5) Complex.I_ne_zero
    have h2 : ((puiseuxMonomial (3 / 5 : ℚ) (-(Complex.I / 2)) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
        ((3 / 5 : ℚ) : WithTop ℚ) := hord_mon (3 / 5) (by simp [Complex.I_ne_zero])
    apply le_antisymm
    · apply HahnSeries.orderTop_le_of_coeff_ne_zero
      change (HahnSeries.single (1 / 5 : ℚ) Complex.I +
        HahnSeries.single (3 / 5 : ℚ) (-(Complex.I / 2))).coeff (1 / 5 : ℚ) ≠ 0
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single_of_ne (by norm_num), add_zero]
      exact Complex.I_ne_zero
    · refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
      rw [h1, h2]
      exact le_min le_rfl (WithTop.coe_le_coe.mpr (by norm_num))
  have hord_t : (tC : HahnSeries ℚ ℂ).orderTop = ((1 : ℚ) : WithTop ℚ) :=
    hord_mon 1 one_ne_zero
  have hord_x6 : ((xC ^ 6 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop = ((3 / 5 : ℚ) : WithTop ℚ) := by
    rw [hx6]; exact hord_mon (3 / 5) one_ne_zero
  have hord_y6 : ((yC ^ 6 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop = ((6 / 5 : ℚ) : WithTop ℚ) := by
    change ((yC : HahnSeries ℚ ℂ) ^ 6).orderTop = _
    have h6 : (yC : HahnSeries ℚ ℂ) ^ 6 = (yC : HahnSeries ℚ ℂ) * ((yC : HahnSeries ℚ ℂ) *
        ((yC : HahnSeries ℚ ℂ) * ((yC : HahnSeries ℚ ℂ) * ((yC : HahnSeries ℚ ℂ) * (yC : HahnSeries ℚ ℂ))))) := by ring
    rw [h6, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hord_y]
    simp only [← WithTop.coe_add]
    norm_num
  have hord_x2y2 : ((xC ^ 2 * yC ^ 2 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      ((3 / 5 : ℚ) : WithTop ℚ) := by
    change ((xC : HahnSeries ℚ ℂ) ^ 2 * (yC : HahnSeries ℚ ℂ) ^ 2).orderTop = _
    rw [sq, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
      hord_x, hord_y]
    simp only [← WithTop.coe_add]
    norm_num
  let x := ambientComplexPuiseuxHom A₀ xC
  let y := ambientComplexPuiseuxHom A₀ yC
  let p : Fin 2 → VF N₀ := ![x, y]
  have hle_c := ambientComplexPuiseuxHom_vfValueHom_le_iff A₀
  have hlt_c : ∀ u v : ComplexPuiseux,
      Values.vfValueHom (ambientComplexPuiseuxHom A₀ u) <
        Values.vfValueHom (ambientComplexPuiseuxHom A₀ v) ↔
      (u : HahnSeries ℚ ℂ).orderTop < (v : HahnSeries ℚ ℂ).orderTop := by
    intro u v
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle_c, hle_c]
  have heq_c : ∀ u v : ComplexPuiseux,
      Values.vfValueHom (ambientComplexPuiseuxHom A₀ u) =
        Values.vfValueHom (ambientComplexPuiseuxHom A₀ v) ↔
      (u : HahnSeries ℚ ℂ).orderTop = (v : HahnSeries ℚ ℂ).orderTop := by
    intro u v
    rw [le_antisymm_iff, le_antisymm_iff, hle_c, hle_c]
  have hxM : P₀.v x < 1 := by
    rw [v_lt_one_iff_one_lt_vfValueHom]
    have h1 : (1 : Values.GammaTop (M := N₀)) = Values.vfValueHom (ambientComplexPuiseuxHom A₀ 1) := by
      rw [map_one, map_one]
    rw [h1, hlt_c, hord_x]
    change (1 : HahnSeries ℚ ℂ).orderTop < ((1 / 10 : ℚ) : WithTop ℚ)
    rw [HahnSeries.orderTop_one]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hyM : P₀.v y < 1 := by
    rw [v_lt_one_iff_one_lt_vfValueHom]
    have h1 : (1 : Values.GammaTop (M := N₀)) = Values.vfValueHom (ambientComplexPuiseuxHom A₀ 1) := by
      rw [map_one, map_one]
    rw [h1, hlt_c, hord_y]
    change (1 : HahnSeries ℚ ℂ).orderTop < ((1 / 5 : ℚ) : WithTop ℚ)
    rw [HahnSeries.orderTop_one]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hrv : rv N₀ (x ^ 6 + x ^ 2 * y ^ 2 + y ^ 6) = K₀.rvUniformizer := by
    have hmap : x ^ 6 + x ^ 2 * y ^ 2 + y ^ 6 =
        ambientComplexPuiseuxHom A₀ tC +
          ambientComplexPuiseuxHom A₀ (puiseuxMonomial (7 / 5 : ℚ) (-1 / 4 : ℂ) + yC ^ 6) := by
      have : x ^ 6 + x ^ 2 * y ^ 2 + y ^ 6 =
          ambientComplexPuiseuxHom A₀ ((xC ^ 6 + xC ^ 2 * yC ^ 2) + yC ^ 6) := by
        simp only [x, y, map_add, map_mul, map_pow]
      rw [this, hsum12, add_assoc, map_add]
    rw [hmap]
    have hlt_tail : Values.vfValueHom (ambientComplexPuiseuxHom A₀ tC) <
        Values.vfValueHom (ambientComplexPuiseuxHom A₀ (puiseuxMonomial (7 / 5 : ℚ) (-1 / 4 : ℂ) + yC ^ 6)) := by
      rw [hlt_c, hord_t]
      refine lt_of_lt_of_le ?_ HahnSeries.min_orderTop_le_orderTop_add
      rw [hord_mon (7 / 5) (by norm_num), hord_y6]
      exact lt_min (WithTop.coe_lt_coe.mpr (by norm_num)) (WithTop.coe_lt_coe.mpr (by norm_num))
    rw [rv_add_eq_left_of_vfValueHom_lt hlt_tail, htN]
    rfl
  have hv_eq : Values.vfValueHom ((p 0) ^ 6) = Values.vfValueHom ((p 0) ^ 2 * (p 1) ^ 2) := by
    change Values.vfValueHom (ambientComplexPuiseuxHom A₀ xC ^ 6) =
      Values.vfValueHom (ambientComplexPuiseuxHom A₀ xC ^ 2 * ambientComplexPuiseuxHom A₀ yC ^ 2)
    rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, heq_c, hord_x6, hord_x2y2]
  have hv_lt : Values.vfValueHom ((p 0) ^ 6) < K₀.tGamma.val := by
    have htval : K₀.tGamma.val = Values.vfValueHom (ambientComplexPuiseuxHom A₀ tC) := by
      rw [htN]; rfl
    rw [htval]
    change Values.vfValueHom (ambientComplexPuiseuxHom A₀ xC ^ 6) < _
    rw [← map_pow, hlt_c, hord_x6, hord_t]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hnot_seven : ∀ i : Fin 7, p ∉ sevenSets i := by
    intro i hi
    have hge : K₀.tGamma.val ≤ Values.vfValueHom ((p 0) ^ 6) := by
      fin_cases i <;> dsimp only [sevenSets] at hi
      · exact ((vfValueHom_eq_of_rv_eq hi.2).trans K₀.vrv_rvUniformizer).ge
      · rw [hi.1, zero_pow (by decide), map_zero, ← Values.infinity_eq_zero]
        exact Values.le_infinity _
      · exact ((vfValueHom_eq_of_rv_eq hi.2.2).trans K₀.vrv_rvUniformizer).ge
      · exact hi.1.1.le
      · exact hi.1.ge
      · exact (example322SetC'_val_x6 hi ▸ tGamma_lt_sq.le)
      · exact hi.1.le
    exact not_lt_of_ge hge hv_lt
  refine ⟨p, fun i => by fin_cases i <;> [exact ⟨xC, rfl⟩; exact ⟨yC, rfl⟩],
    ⟨⟨hxM, hyM⟩, hrv⟩, hv_eq, hv_lt, hnot_seven⟩

/-! ### Part 5 · Symmetry identities and Grothendieck-ring decomposition in `K VF_puR` -/

/-- **Example 3.22 (symmetry `A ≅ A'`)**: swapping `(x, y) ↦ (y, x)` is an `ℝ((t))`-definable
bijection from `A` onto `A'`. -/
def example322SymmetryA : example322VFObjA ≅ example322VFObjA' :=
  swapIsoOfPred (SU := example322SetA) (SV := example322SetA')
    rfl rfl rfl rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ _ => Iff.rfl)

/-- **Example 3.22 (symmetry `B ≅ B'`)**: swapping `(x, y) ↦ (y, x)` is an `ℝ((t))`-definable
bijection from `B` onto `B'`. -/
def example322SymmetryB : example322VFObjB ≅ example322VFObjB' :=
  swapIsoOfPred (SU := example322SetB) (SV := example322SetB')
    rfl rfl rfl rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun x y => by
      simp only [example322SetB, example322SetB', Set.mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_comm (x ^ 2) (y ^ 2)])

/-- **Example 3.22 (symmetry `C ≅ C'`)**: swapping `(x, y) ↦ (y, x)` is an `ℝ((t))`-definable
bijection from `C` onto `C'`. -/
def example322SymmetryC : example322VFObjC ≅ example322VFObjC' :=
  swapIsoOfPred (SU := example322SetC) (SV := example322SetC')
    rfl rfl rfl rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun x y => by
      simp only [example322SetC, example322SetC', Set.mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_comm (x ^ 2) (y ^ 2), add_comm (x ^ 6) (y ^ 2 * x ^ 2)]
      tauto)

/-- **Example 3.22 (symmetry identities in `K VF_puR`)**:
`[A] = [A']`, `[B] = [B']`, and `[C] = [C']` in `K VF_puR`. -/
theorem example322_symmetry_classes :
    of (traceVFSemiringClass example322PieceA) = of (traceVFSemiringClass example322PieceA') ∧
      of (traceVFSemiringClass example322PieceB) = of (traceVFSemiringClass example322PieceB') ∧
      of (traceVFSemiringClass example322PieceC) = of (traceVFSemiringClass example322PieceC') := by
  have h (U V : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ) (e : U ≅ V) :
      of (traceVFSemiringClass (M₀.vfTraceObj U)) = of (traceVFSemiringClass (M₀.vfTraceObj V)) := by
    have h1 := congrArg (vfTraceRingHom M₀) (congrArg of (gammaGroundVFSemiringClass_iso e))
    simpa only [vfTraceRingHom_of, vfTraceHom_class] using h1
  exact ⟨h _ _ example322SymmetryA, h _ _ example322SymmetryB, h _ _ example322SymmetryC⟩

/-- **Example 3.22 (additive decomposition of `[𝒳¹]` in `K VF_puR`)**:
`[𝒳¹] = [A] + [A'] + [B] + [B'] + [C] + [C'] + [D] = 2[A] + 2[B] + 2[C] + [D]` in `K VF_puR`. -/
theorem example322_realMilnor_class_decomp :
    of (traceVFSemiringClass example322RealMilnorFiberObj) =
        of (traceVFSemiringClass example322PieceA) + of (traceVFSemiringClass example322PieceA') +
        of (traceVFSemiringClass example322PieceB) + of (traceVFSemiringClass example322PieceB') +
        of (traceVFSemiringClass example322PieceC) + of (traceVFSemiringClass example322PieceC') +
        of (traceVFSemiringClass example322PieceD) ∧
      of (traceVFSemiringClass example322RealMilnorFiberObj) =
        2 * of (traceVFSemiringClass example322PieceA) +
        2 * of (traceVFSemiringClass example322PieceB) +
        2 * of (traceVFSemiringClass example322PieceC) +
        of (traceVFSemiringClass example322PieceD) := by
  let dA := example322VFObjA.domain
  let dA' := example322VFObjA'.domain
  let dB := example322VFObjB.domain
  let dB' := example322VFObjB'.domain
  let dC := example322VFObjC.domain
  let dC' := example322VFObjC'.domain
  let dD := example322VFObjD.domain
  have hdisj : ∀ (i j : Fin 7), i ≠ j →
      Disjoint {q : Mixed N₀ 2 0 | q.1 ∈ sevenSets i} {q : Mixed N₀ 2 0 | q.1 ∈ sevenSets j} :=
    fun i j hij => Set.disjoint_left.mpr fun q hi hj =>
      Set.disjoint_left.mp (sevenSets_pairwise_disjoint hij) hi hj
  let u1 := dA.union dA'
  let u2 := u1.union dB
  let u3 := u2.union dB'
  let u4 := u3.union dC
  let u5 := u4.union dC'
  let u6 := u5.union dD
  let Uall : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ := ⟨2, 0, u6, fun _ => Set.toFinite _⟩
  have hdisj1 : Disjoint dA.carrier dA'.carrier := hdisj 0 1 (by decide)
  have hdisj2 : Disjoint u1.carrier dB.carrier :=
    Set.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩
  have hdisj3 : Disjoint u2.carrier dB'.carrier :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hdisj 0 3 (by decide), hdisj 1 3 (by decide)⟩,
      hdisj 2 3 (by decide)⟩
  have hdisj4 : Disjoint u3.carrier dC.carrier :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨hdisj 0 4 (by decide), hdisj 1 4 (by decide)⟩, hdisj 2 4 (by decide)⟩,
      hdisj 3 4 (by decide)⟩
  have hdisj5 : Disjoint u4.carrier dC'.carrier :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨hdisj 0 5 (by decide), hdisj 1 5 (by decide)⟩, hdisj 2 5 (by decide)⟩,
      hdisj 3 5 (by decide)⟩, hdisj 4 5 (by decide)⟩
  have hdisj6 : Disjoint u5.carrier dD.carrier :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hdisj 0 6 (by decide), hdisj 1 6 (by decide)⟩,
      hdisj 2 6 (by decide)⟩, hdisj 3 6 (by decide)⟩, hdisj 4 6 (by decide)⟩, hdisj 5 6 (by decide)⟩
  have hsumVF : gammaGroundVFSemiringClass Uall =
      gammaGroundVFSemiringClass example322VFObjA + gammaGroundVFSemiringClass example322VFObjA' +
      gammaGroundVFSemiringClass example322VFObjB + gammaGroundVFSemiringClass example322VFObjB' +
      gammaGroundVFSemiringClass example322VFObjC + gammaGroundVFSemiringClass example322VFObjC' +
      gammaGroundVFSemiringClass example322VFObjD := by
    change gammaGroundVFSemiringClass (⟨2, 0, u5.union dD, fun _ => Set.toFinite _⟩ : GammaGroundFiniteVFObject K₀.hc K₀.B_Γ) = _
    rw [unionVFObj_class hdisj6, unionVFObj_class hdisj5, unionVFObj_class hdisj4,
      unionVFObj_class hdisj3, unionVFObj_class hdisj2, unionVFObj_class hdisj1]
    rfl
  have htr_eq : M₀.vfTraceObj Uall = example322RealMilnorFiberObj := by
    have hcar : M₀.trace Uall.domain.carrier = M₀.trace example322MilnorVFObj.domain.carrier := by
      ext q
      have hpart := example322_partition_realMilnor.2.2 q
      change (q ∈ u6.carrier ∧ q ∈ M₀.mixedPoints 2 0) ↔ q ∈ example322RealMilnorFiberObj.carrier
      rw [hpart]
      have hu6 : q ∈ u6.carrier ↔
          q ∈ dA.carrier ∨ q ∈ dA'.carrier ∨ q ∈ dB.carrier ∨ q ∈ dB'.carrier ∨
          q ∈ dC.carrier ∨ q ∈ dC'.carrier ∨ q ∈ dD.carrier := by
        simp only [u6, u5, u4, u3, u2, u1, GammaGroundDefSet.union, Set.mem_union, or_assoc]
      rw [hu6]
      change ((q ∈ dA.carrier ∨ q ∈ dA'.carrier ∨ q ∈ dB.carrier ∨ q ∈ dB'.carrier ∨
        q ∈ dC.carrier ∨ q ∈ dC'.carrier ∨ q ∈ dD.carrier) ∧ q ∈ M₀.mixedPoints 2 0) ↔
        (q ∈ dA.carrier ∧ q ∈ M₀.mixedPoints 2 0) ∨ (q ∈ dA'.carrier ∧ q ∈ M₀.mixedPoints 2 0) ∨
        (q ∈ dB.carrier ∧ q ∈ M₀.mixedPoints 2 0) ∨ (q ∈ dB'.carrier ∧ q ∈ M₀.mixedPoints 2 0) ∨
        (q ∈ dC.carrier ∧ q ∈ M₀.mixedPoints 2 0) ∨ (q ∈ dC'.carrier ∧ q ∈ M₀.mixedPoints 2 0) ∨
        (q ∈ dD.carrier ∧ q ∈ M₀.mixedPoints 2 0)
      simp only [or_and_right]
    change TraceVFObj.mk 2 0 (M₀.trace Uall.domain.carrier) _ =
      TraceVFObj.mk 2 0 (M₀.trace example322MilnorVFObj.domain.carrier) _
    simp only [hcar]
  have h7 : of (traceVFSemiringClass example322RealMilnorFiberObj) =
      of (traceVFSemiringClass example322PieceA) + of (traceVFSemiringClass example322PieceA') +
      of (traceVFSemiringClass example322PieceB) + of (traceVFSemiringClass example322PieceB') +
      of (traceVFSemiringClass example322PieceC) + of (traceVFSemiringClass example322PieceC') +
      of (traceVFSemiringClass example322PieceD) := by
    have h := congrArg (vfTraceRingHom M₀) (congrArg of hsumVF)
    simp only [map_add, vfTraceRingHom_of, vfTraceHom_class, htr_eq] at h
    exact h
  obtain ⟨hAA', hBB', hCC'⟩ := example322_symmetry_classes
  refine ⟨h7, ?_⟩
  rw [h7, ← hAA', ← hBB', ← hCC']
  ring

end MotivicMilnor.Section3
