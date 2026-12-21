import MilnorSection3.Milnor.RealMilnorFiber
import MilnorSection3.Examples.Example322

/-!
# Section 4 · Example 4.19 (Puiseux motivic integral and volumes for `f(x, y) = x^p y^q`)

Formalization of the Section 3 (`puR`-motivic) side of Example 4.19 for the monomial
`f(x, y) = x^p y^q` on the affine plane at the origin, where `p, q ≥ 1`, `m = gcd(p, q)`,
`p' = p / m`, `q' = q / m`, and `c, d ∈ ℤ` satisfy `p' d - q' c = 1`:

* the étale affine plane chart `example419GermChart p q hp hq` and `example419GermChart_etale`;
* the target set
  `{(x, y) ∈ (VF^×)² | rv(x^m) = rv(t), c / (m p') < v(y) < d / (m q')}`
  as an object of `VF_puR`, together with the `VF_puR`-isomorphism from `realMilnorVFObject` onto
  it induced by the monomial change of coordinates `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)` with
  inverse `(x, y) ↦ (x^d y^{-q'}, x^{-c} y^{p'})`;
* the real-Puiseux motivic integral in `K RV_puR[*] / (P - 1)`:
  `∫_puR [𝒳¹] = [{u : u^m = rv(t)}] ⊗ [(c / (m p'), d / (m q'))]`;
* the bounded and geometric o-minimal Euler characteristics `χ_b = χ_g = -1` of the open interval
  `(c / (m p'), d / (m q'))`;
* the bounded and geometric real-Puiseux motivic volumes (`example_4_19_volume_bounded` and
  `example_4_19_volume_geometric`):
  `Vol_puR([𝒳¹]) = -[𝔾_m] · [{x^m = 1}]` in `K RVar` and
  `Vol_{puR,g}([𝒳¹]) = -[𝔾_m] · [{x^m = 1}] · [𝔸]^{-2}` in `K RVar[[𝔸]^{-1}]`.

Conventions: on the Section 3 side the value group `Γ` is written multiplicatively in valuative
order (`1 < v(t) < ∞`), with rational multiples of `v(t)` embedded via `rationalValue`.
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
open DiamondIntegral.Section8.Milnor DiamondIntegral.Section8.GammaCells
open MotivicMilnor.Section2 MotivicMilnor.Section3
open scoped TensorProduct

namespace MotivicMilnor.Section4

namespace Example419Puiseux

abbrev A₀ : PuiseuxAmbient := DiamondIntegral.Section8.Closed.ambient
abbrev N₀ : Type := A₀.N
abbrev K₀ : KummerGround N₀ := closedRealLaurentKummerGround
abbrev P₀ : PaperGround N₀ := K₀.toPaperGround
abbrev M₀ : HenselianSubstructure P₀ := closedRealPuiseuxHenselianSubstructure

/-! ### Part 1 · Elementary arithmetic for `p, q, m, p', q', c, d` -/

theorem gcd_pos {p q : ℕ} (hp : 0 < p) : 0 < Nat.gcd p q :=
  Nat.gcd_pos_of_pos_left q hp

theorem gcd_mul_div_left (p q : ℕ) : Nat.gcd p q * (p / Nat.gcd p q) = p :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)

theorem gcd_mul_div_right (p q : ℕ) : Nat.gcd p q * (q / Nat.gcd p q) = q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)

theorem div_gcd_pos_left {p q : ℕ} (hp : 0 < p) : 0 < p / Nat.gcd p q := by
  have hm := gcd_mul_div_left p q
  by_contra h
  have h0 : p / Nat.gcd p q = 0 := Nat.eq_zero_of_not_pos h
  rw [h0, mul_zero] at hm
  exact hp.ne' hm.symm

theorem div_gcd_pos_right {p q : ℕ} (hq : 0 < q) : 0 < q / Nat.gcd p q := by
  have hm := gcd_mul_div_right p q
  by_contra h
  have h0 : q / Nat.gcd p q = 0 := Nat.eq_zero_of_not_pos h
  rw [h0, mul_zero] at hm
  exact hq.ne' hm.symm

theorem exists_bezout (p q : ℕ) (hp : 0 < p) :
    ∃ c d : ℤ,
      ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1 := by
  set p' := p / Nat.gcd p q
  set q' := q / Nat.gcd p q
  have hcop : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd (gcd_pos hp)
  have hbez := Nat.gcd_eq_gcd_ab p' q'
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨-Nat.gcdB p' q', Nat.gcdA p' q', ?_⟩
  linarith

theorem c_div_p_lt_d_div_q {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c d : ℤ}
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    (c : ℚ) / (p : ℚ) < (d : ℚ) / (q : ℚ) := by
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  rw [div_lt_div_iff₀ hpQ hqQ]
  have hm : (0 : ℚ) < (Nat.gcd p q : ℚ) := Nat.cast_pos.mpr (gcd_pos hp)
  have hp' : (p : ℚ) = (Nat.gcd p q : ℚ) * ((p / Nat.gcd p q : ℕ) : ℚ) := by
    exact_mod_cast (gcd_mul_div_left p q).symm
  have hq' : (q : ℚ) = (Nat.gcd p q : ℚ) * ((q / Nat.gcd p q : ℕ) : ℚ) := by
    exact_mod_cast (gcd_mul_div_right p q).symm
  have hcdQ : ((p / Nat.gcd p q : ℕ) : ℚ) * (d : ℚ) -
      ((q / Nat.gcd p q : ℕ) : ℚ) * (c : ℚ) = 1 := by
    have h := congrArg (Int.cast (R := ℚ)) hcd
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h
  have hdiff : (d : ℚ) * (p : ℚ) - (c : ℚ) * (q : ℚ) = (Nat.gcd p q : ℚ) := by
    rw [hp', hq']
    calc
      (d : ℚ) * ((Nat.gcd p q : ℚ) * ((p / Nat.gcd p q : ℕ) : ℚ)) -
          (c : ℚ) * ((Nat.gcd p q : ℚ) * ((q / Nat.gcd p q : ℕ) : ℚ))
        = (Nat.gcd p q : ℚ) * (((p / Nat.gcd p q : ℕ) : ℚ) * (d : ℚ) -
            ((q / Nat.gcd p q : ℕ) : ℚ) * (c : ℚ)) := by ring
      _ = (Nat.gcd p q : ℚ) * 1 := by rw [hcdQ]
      _ = (Nat.gcd p q : ℚ) := mul_one _
  linarith

theorem c_div_mp'_eq (p q : ℕ) (c : ℤ) :
    (c : ℚ) / ((Nat.gcd p q : ℚ) * ((p / Nat.gcd p q : ℕ) : ℚ)) =
      (c : ℚ) / (p : ℚ) := by
  have hp : (Nat.gcd p q : ℚ) * ((p / Nat.gcd p q : ℕ) : ℚ) = (p : ℚ) := by
    exact_mod_cast gcd_mul_div_left p q
  rw [hp]

theorem d_div_mq'_eq (p q : ℕ) (d : ℤ) :
    (d : ℚ) / ((Nat.gcd p q : ℚ) * ((q / Nat.gcd p q : ℕ) : ℚ)) =
      (d : ℚ) / (q : ℚ) := by
  have hq : (Nat.gcd p q : ℚ) * ((q / Nat.gcd p q : ℕ) : ℚ) = (q : ℚ) := by
    exact_mod_cast gcd_mul_div_right p q
  rw [hq]

/-! ### Part 2 · Valuation, `rationalValue`, and unimodular monomial equivalence -/

/-- Lift a nonzero element of `VF N₀` to its value in `Values.Gamma`. -/
def gammaOfNeZero {x : VF N₀} (hx : x ≠ 0) : Values.Gamma (M := N₀) :=
  ⟨Values.vfValueHom x,
    ne_of_lt ((Examples.Example322Partition.vfValueHom_lt_infinity_iff x).mpr hx)⟩

@[simp] theorem gammaOfNeZero_val {x : VF N₀} (hx : x ≠ 0) :
    (gammaOfNeZero hx).val = Values.vfValueHom x := rfl

theorem gammaOfNeZero_one : gammaOfNeZero (one_ne_zero : (1 : VF N₀) ≠ 0) = 1 := by
  apply Subtype.ext
  exact map_one Values.vfValueHom

theorem gammaOfNeZero_mul {x y : VF N₀} (hx : x ≠ 0) (hy : y ≠ 0) :
    gammaOfNeZero (mul_ne_zero hx hy) = gammaOfNeZero hx * gammaOfNeZero hy := by
  apply Subtype.ext
  change Values.vfValueHom (x * y) = (gammaOfNeZero hx * gammaOfNeZero hy).val
  rw [Values.gamma_val_mul, map_mul]
  rfl

theorem gammaOfNeZero_inv {x : VF N₀} (hx : x ≠ 0) :
    gammaOfNeZero (inv_ne_zero hx) = (gammaOfNeZero hx)⁻¹ := by
  apply mul_left_cancel (a := gammaOfNeZero hx)
  rw [← gammaOfNeZero_mul hx (inv_ne_zero hx), mul_inv_cancel]
  apply Subtype.ext
  change Values.vfValueHom (x * x⁻¹) = (1 : Values.Gamma (M := N₀)).val
  rw [mul_inv_cancel₀ hx, map_one, Values.gamma_val_one]

theorem gammaOfNeZero_pow {x : VF N₀} (hx : x ≠ 0) (n : ℕ) :
    gammaOfNeZero (pow_ne_zero n hx) = (gammaOfNeZero hx) ^ n := by
  apply Subtype.ext
  change Values.vfValueHom (x ^ n) = ((gammaOfNeZero hx) ^ n).val
  rw [Kummer.gamma_val_pow, map_pow]
  rfl

theorem gammaOfNeZero_zpow {x : VF N₀} (hx : x ≠ 0) (k : ℤ) :
    gammaOfNeZero (zpow_ne_zero k hx) = (gammaOfNeZero hx) ^ k := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact gammaOfNeZero_pow hx n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [gammaOfNeZero_inv (pow_ne_zero (n + 1) hx), gammaOfNeZero_pow hx (n + 1)]

theorem uniformizer_val_ne_zero : K₀.uniformizer.val ≠ (0 : VF N₀) :=
  fun h => K₀.uniformizer_ne_zero (Subtype.ext h)

theorem vfValueHom_uniformizer_zpow (k : ℤ) :
    Values.vfValueHom (K₀.uniformizer.val ^ k) = (K₀.tGamma ^ k).val := by
  have h1 : gammaOfNeZero uniformizer_val_ne_zero = K₀.tGamma :=
    Subtype.ext K₀.vrv_rvUniformizer
  have h2 := gammaOfNeZero_zpow uniformizer_val_ne_zero k
  rw [h1] at h2
  exact congrArg Subtype.val h2

theorem rv_uniformizer_zpow_mem_S (k : ℤ) :
    (rv N₀ (K₀.uniformizer.val ^ k)).val ∈ K₀.S := by
  have hk_field : K₀.uniformizer.val ^ k ∈ K₀.field :=
    K₀.field.zpow_mem K₀.uniformizer.property k
  have hk_S : (K₀.uniformizer.val ^ k).val ∈ K₀.S :=
    (K₀.B₀.mem_iff (K₀.uniformizer.val ^ k)).mp hk_field
  exact K₀.S.fun_mem Fn.rvMap ![(K₀.uniformizer.val ^ k).val]
    (fun i => by fin_cases i; exact hk_S)

theorem gamma_pow_lt_iff {γ δ : Values.Gamma (M := N₀)} {n : ℕ} (hn : n ≠ 0) :
    γ ^ n < δ ^ n ↔ γ < δ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
    Kummer.gamma_pow_le_iff hn, Kummer.gamma_pow_le_iff hn]

theorem rationalValue_lt_iff (q₁ q₂ : ℚ) :
    rationalValue K₀ q₁ < rationalValue K₀ q₂ ↔ q₁ < q₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
    rationalValue_le_iff K₀ q₁ q₂, rationalValue_le_iff K₀ q₂ q₁]

theorem rationalValue_div_pow (k : ℤ) (n : ℕ) (hn : 0 < n) :
    rationalValue K₀ ((k : ℚ) / (n : ℚ)) ^ n = K₀.tGamma ^ k :=
  rationalValue_fraction_pow K₀ k ⟨n, hn⟩

/-- For any `m > 0`, `vrv (u ^ m) = v(t) ↔ vrv u = 1 / m`. -/
theorem vrv_pow_eq_tGamma_iff {m : ℕ} (hm : 0 < m) (u : CanonicalRV.RVSort N₀) :
    Values.vrv (u ^ m) = K₀.tGamma.val ↔
      Values.vrv u = (rationalValue K₀ (1 / (m : ℚ))).val := by
  have hm0 : m ≠ 0 := hm.ne'
  have hpow : rationalValue K₀ (1 / (m : ℚ)) ^ m = K₀.tGamma := by
    have h := rationalValue_div_pow 1 m hm
    simpa only [Int.cast_one, zpow_one] using h
  constructor
  · intro h
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow hm0, RVOperations.vrv_zero] at h
      exact K₀.tGamma.property (h.symm.trans Values.infinity_eq_zero.symm)
    have hvne : Values.vrv u ≠ Values.infinity := by
      rw [Values.infinity_eq_zero]
      exact (Kummer.vrv_ne_zero_iff u).mpr hu0
    let γ : Values.Gamma (M := N₀) := ⟨Values.vrv u, hvne⟩
    have hγm : γ ^ m = K₀.tGamma := by
      apply Subtype.ext
      rw [Kummer.gamma_val_pow, ← Kummer.vrv_pow]
      exact h
    have hγeq : γ = rationalValue K₀ (1 / (m : ℚ)) :=
      Kummer.gamma_pow_injective hm0 (hγm.trans hpow.symm)
    exact congrArg Subtype.val hγeq
  · intro h
    rw [Kummer.vrv_pow, h, ← Kummer.gamma_val_pow, hpow]

/-- For nonzero `y : VF N₀`, `tGamma ^ k < v(y ^ n) ↔ rationalValue (k / n) < v(y)`. -/
theorem vfValueHom_pow_gt_tGamma_zpow_iff {y : VF N₀} (hy : y ≠ 0)
    (k : ℤ) {n : ℕ} (hn : 0 < n) :
    (K₀.tGamma ^ k).val < Values.vfValueHom (y ^ n) ↔
      (rationalValue K₀ ((k : ℚ) / (n : ℚ))).val < Values.vfValueHom y := by
  let γ := gammaOfNeZero hy
  have hyn : Values.vfValueHom (y ^ n) = (γ ^ n).val := by
    rw [← gammaOfNeZero_pow hy n]; rfl
  rw [hyn]
  change K₀.tGamma ^ k < γ ^ n ↔ rationalValue K₀ ((k : ℚ) / (n : ℚ)) < γ
  rw [← rationalValue_div_pow k n hn]
  exact gamma_pow_lt_iff hn.ne'

/-- For nonzero `y : VF N₀`, `v(y ^ n) < tGamma ^ k ↔ v(y) < rationalValue (k / n)`. -/
theorem vfValueHom_pow_lt_tGamma_zpow_iff {y : VF N₀} (hy : y ≠ 0)
    (k : ℤ) {n : ℕ} (hn : 0 < n) :
    Values.vfValueHom (y ^ n) < (K₀.tGamma ^ k).val ↔
      Values.vfValueHom y < (rationalValue K₀ ((k : ℚ) / (n : ℚ))).val := by
  let γ := gammaOfNeZero hy
  have hyn : Values.vfValueHom (y ^ n) = (γ ^ n).val := by
    rw [← gammaOfNeZero_pow hy n]; rfl
  rw [hyn]
  change γ ^ n < K₀.tGamma ^ k ↔ γ < rationalValue K₀ ((k : ℚ) / (n : ℚ))
  rw [← rationalValue_div_pow k n hn]
  exact gamma_pow_lt_iff hn.ne'

/-- Unimodular monomial identities in any field. -/
theorem monomial_inv_left {F : Type*} [Field F] {p' q' : ℕ} {c d : ℤ}
    (hcd : (p' : ℤ) * d - (q' : ℤ) * c = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ^ p' * y ^ q') ^ d * (x ^ c * y ^ d) ^ (-(q' : ℤ)) = x ∧
      (x ^ p' * y ^ q') ^ (-c) * (x ^ c * y ^ d) ^ p' = y := by
  have hx1 : (x ^ (p' : ℤ) * y ^ (q' : ℤ)) ^ d * (x ^ c * y ^ d) ^ (-(q' : ℤ)) = x := by
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add₀ hx, ← zpow_add₀ hy]
    have h1 : (p' : ℤ) * d + c * -(q' : ℤ) = 1 := by linarith
    have h2 : (q' : ℤ) * d + d * -(q' : ℤ) = 0 := by ring
    rw [h1, h2, zpow_one, zpow_zero, mul_one]
  have hy1 : (x ^ (p' : ℤ) * y ^ (q' : ℤ)) ^ (-c) * (x ^ c * y ^ d) ^ (p' : ℤ) = y := by
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add₀ hx, ← zpow_add₀ hy]
    have h1 : (p' : ℤ) * -c + c * (p' : ℤ) = 0 := by ring
    have h2 : (q' : ℤ) * -c + d * (p' : ℤ) = 1 := by linarith
    rw [h1, h2, zpow_zero, zpow_one, one_mul]
  simpa only [zpow_natCast] using And.intro hx1 hy1

theorem monomial_inv_right {F : Type*} [Field F] {p' q' : ℕ} {c d : ℤ}
    (hcd : (p' : ℤ) * d - (q' : ℤ) * c = 1) {u w : F} (hu : u ≠ 0) (hw : w ≠ 0) :
    (u ^ d * w ^ (-(q' : ℤ))) ^ p' * (u ^ (-c) * w ^ p') ^ q' = u ∧
      (u ^ d * w ^ (-(q' : ℤ))) ^ c * (u ^ (-c) * w ^ p') ^ d = w := by
  have hu1 : (u ^ d * w ^ (-(q' : ℤ))) ^ (p' : ℤ) *
      (u ^ (-c) * w ^ (p' : ℤ)) ^ (q' : ℤ) = u := by
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add₀ hu, ← zpow_add₀ hw]
    have h1 : d * (p' : ℤ) + -c * (q' : ℤ) = 1 := by linarith
    have h2 : -(q' : ℤ) * (p' : ℤ) + (p' : ℤ) * (q' : ℤ) = 0 := by ring
    rw [h1, h2, zpow_one, zpow_zero, mul_one]
  have hw1 : (u ^ d * w ^ (-(q' : ℤ))) ^ c * (u ^ (-c) * w ^ (p' : ℤ)) ^ d = w := by
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add₀ hu, ← zpow_add₀ hw]
    have h1 : d * c + -c * d = 0 := by ring
    have h2 : -(q' : ℤ) * c + (p' : ℤ) * d = 1 := by linarith
    rw [h1, h2, zpow_zero, zpow_one, one_mul]
  simpa only [zpow_natCast] using And.intro hu1 hw1

/-- Forward valuation and `rv` transfer under `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)`. -/
theorem monomial_fwd_mem {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c d : ℤ}
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1)
    {x y : VF N₀}
    (hxM : (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom x)
    (hyM : (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom y)
    (hrv : rv N₀ (x ^ p * y ^ q) = K₀.rvUniformizer) :
    let m := Nat.gcd p q
    let p' := p / m
    let q' := q / m
    let u := x ^ p' * y ^ q'
    let w := x ^ c * y ^ d
    u ≠ 0 ∧ w ≠ 0 ∧
      rv N₀ (u ^ m) = K₀.rvUniformizer ∧
      (rationalValue K₀ ((c : ℚ) / (p : ℚ))).val < Values.vfValueHom w ∧
      Values.vfValueHom w < (rationalValue K₀ ((d : ℚ) / (q : ℚ))).val := by
  intro m p' q' u w
  have hm : 0 < m := gcd_pos hp
  have hxy0 : x ^ p * y ^ q ≠ 0 := by
    intro h0
    rw [h0] at hrv
    have hrv0 : rv N₀ (0 : VF N₀) = 0 := RVOperations.rv_zero
    exact K₀.rvUniformizer_ne_zero (hrv.symm.trans hrv0)
  have hx0 : x ≠ 0 := fun h => hxy0 (by rw [h, zero_pow hp.ne', zero_mul])
  have hy0 : y ≠ 0 := fun h => hxy0 (by rw [h, zero_pow hq.ne', mul_zero])
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero p' hx0) (pow_ne_zero q' hy0)
  have hw0 : w ≠ 0 := mul_ne_zero (zpow_ne_zero c hx0) (zpow_ne_zero d hy0)
  have hum : u ^ m = x ^ p * y ^ q := by
    dsimp only [u]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p' m, mul_comm q' m,
      gcd_mul_div_left p q, gcd_mul_div_right p q]
  have hrv_u : rv N₀ (u ^ m) = K₀.rvUniformizer := hum ▸ hrv
  have hgu_m : (gammaOfNeZero hu0) ^ m = K₀.tGamma := by
    apply Subtype.ext
    rw [← gammaOfNeZero_pow hu0 m]
    exact (Examples.Example322Partition.vfValueHom_eq_of_rv_eq hrv_u).trans K₀.vrv_rvUniformizer
  have hinv := monomial_inv_left hcd hx0 hy0
  have hgx_eq : gammaOfNeZero hx0 =
      (gammaOfNeZero hu0) ^ d * (gammaOfNeZero hw0) ^ (-(q' : ℤ)) := by
    have h := congrArg (fun z => Values.vfValueHom z) hinv.1.symm
    apply Subtype.ext
    change Values.vfValueHom x = _
    rw [h, ← gammaOfNeZero_zpow hu0 d, ← gammaOfNeZero_zpow hw0 (-(q' : ℤ)),
      ← gammaOfNeZero_mul (zpow_ne_zero d hu0) (zpow_ne_zero (-(q' : ℤ)) hw0)]
    rfl
  have hgy_eq : gammaOfNeZero hy0 =
      (gammaOfNeZero hu0) ^ (-c) * (gammaOfNeZero hw0) ^ p' := by
    have h := congrArg (fun z => Values.vfValueHom z) hinv.2.symm
    apply Subtype.ext
    change Values.vfValueHom y = _
    rw [h, ← gammaOfNeZero_zpow hu0 (-c), ← gammaOfNeZero_pow hw0 p',
      ← gammaOfNeZero_mul (zpow_ne_zero (-c) hu0) (pow_ne_zero p' hw0)]
    rfl
  have hgx1 : (1 : Values.Gamma (M := N₀)) < gammaOfNeZero hx0 := hxM
  have hgy1 : (1 : Values.Gamma (M := N₀)) < gammaOfNeZero hy0 := hyM
  have hgw_lt : gammaOfNeZero hw0 < rationalValue K₀ ((d : ℚ) / (q : ℚ)) := by
    rw [hgx_eq, zpow_neg, zpow_natCast, lt_mul_inv_iff_mul_lt, one_mul] at hgx1
    have hpow := (gamma_pow_lt_iff hm.ne').mpr hgx1
    have hrhs : (gammaOfNeZero hu0 ^ d) ^ m = K₀.tGamma ^ d := by
      rw [← zpow_natCast (gammaOfNeZero hu0 ^ d) m, ← zpow_mul, mul_comm d (m : ℤ),
        zpow_mul, zpow_natCast, hgu_m]
    rw [← pow_mul, mul_comm q' m, gcd_mul_div_right p q, hrhs,
      ← rationalValue_div_pow d q hq] at hpow
    exact (gamma_pow_lt_iff hq.ne').mp hpow
  have hgw_gt : rationalValue K₀ ((c : ℚ) / (p : ℚ)) < gammaOfNeZero hw0 := by
    rw [hgy_eq, zpow_neg, lt_inv_mul_iff_mul_lt, mul_one] at hgy1
    have hpow := (gamma_pow_lt_iff hm.ne').mpr hgy1
    have hlhs : (gammaOfNeZero hu0 ^ c) ^ m = K₀.tGamma ^ c := by
      rw [← zpow_natCast (gammaOfNeZero hu0 ^ c) m, ← zpow_mul, mul_comm c (m : ℤ),
        zpow_mul, zpow_natCast, hgu_m]
    rw [← pow_mul, mul_comm p' m, gcd_mul_div_left p q, hlhs,
      ← rationalValue_div_pow c p hp] at hpow
    exact (gamma_pow_lt_iff hp.ne').mp hpow
  exact ⟨hu0, hw0, hrv_u, hgw_gt, hgw_lt⟩

/-- Backward valuation and `rv` transfer under `(u, w) ↦ (u^d w^{-q'}, u^{-c} w^{p'})`. -/
theorem monomial_bwd_mem {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c d : ℤ}
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1)
    {u w : VF N₀} (hu0 : u ≠ 0) (hw0 : w ≠ 0)
    (hrv : rv N₀ (u ^ Nat.gcd p q) = K₀.rvUniformizer)
    (hgt : (rationalValue K₀ ((c : ℚ) / (p : ℚ))).val < Values.vfValueHom w)
    (hlt : Values.vfValueHom w < (rationalValue K₀ ((d : ℚ) / (q : ℚ))).val) :
    let m := Nat.gcd p q
    let p' := p / m
    let q' := q / m
    let x := u ^ d * w ^ (-(q' : ℤ))
    let y := u ^ (-c) * w ^ p'
    (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom x ∧
      (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom y ∧
      rv N₀ (x ^ p * y ^ q) = K₀.rvUniformizer := by
  intro m p' q' x y
  have hm : 0 < m := gcd_pos hp
  have hx0 : x ≠ 0 := mul_ne_zero (zpow_ne_zero d hu0) (zpow_ne_zero (-(q' : ℤ)) hw0)
  have hy0 : y ≠ 0 := mul_ne_zero (zpow_ne_zero (-c) hu0) (pow_ne_zero p' hw0)
  have hgu_m : (gammaOfNeZero hu0) ^ m = K₀.tGamma := by
    apply Subtype.ext
    rw [← gammaOfNeZero_pow hu0 m]
    exact (Examples.Example322Partition.vfValueHom_eq_of_rv_eq hrv).trans K₀.vrv_rvUniformizer
  have hgx_eq : gammaOfNeZero hx0 =
      (gammaOfNeZero hu0) ^ d * (gammaOfNeZero hw0) ^ (-(q' : ℤ)) := by
    rw [gammaOfNeZero_mul (zpow_ne_zero d hu0) (zpow_ne_zero (-(q' : ℤ)) hw0),
      gammaOfNeZero_zpow hu0 d, gammaOfNeZero_zpow hw0 (-(q' : ℤ))]
  have hgy_eq : gammaOfNeZero hy0 =
      (gammaOfNeZero hu0) ^ (-c) * (gammaOfNeZero hw0) ^ p' := by
    rw [gammaOfNeZero_mul (zpow_ne_zero (-c) hu0) (pow_ne_zero p' hw0),
      gammaOfNeZero_zpow hu0 (-c), gammaOfNeZero_pow hw0 p']
  have hx1 : (1 : Values.Gamma (M := N₀)) < gammaOfNeZero hx0 := by
    rw [hgx_eq, zpow_neg, zpow_natCast, lt_mul_inv_iff_mul_lt, one_mul]
    apply (gamma_pow_lt_iff hm.ne').mp
    have hrhs : (gammaOfNeZero hu0 ^ d) ^ m = K₀.tGamma ^ d := by
      rw [← zpow_natCast (gammaOfNeZero hu0 ^ d) m, ← zpow_mul, mul_comm d (m : ℤ),
        zpow_mul, zpow_natCast, hgu_m]
    rw [← pow_mul, mul_comm q' m, gcd_mul_div_right p q, hrhs,
      ← rationalValue_div_pow d q hq]
    exact (gamma_pow_lt_iff hq.ne').mpr hlt
  have hy1 : (1 : Values.Gamma (M := N₀)) < gammaOfNeZero hy0 := by
    rw [hgy_eq, zpow_neg, lt_inv_mul_iff_mul_lt, mul_one]
    apply (gamma_pow_lt_iff hm.ne').mp
    have hlhs : (gammaOfNeZero hu0 ^ c) ^ m = K₀.tGamma ^ c := by
      rw [← zpow_natCast (gammaOfNeZero hu0 ^ c) m, ← zpow_mul, mul_comm c (m : ℤ),
        zpow_mul, zpow_natCast, hgu_m]
    rw [← pow_mul, mul_comm p' m, gcd_mul_div_left p q, hlhs,
      ← rationalValue_div_pow c p hp]
    exact (gamma_pow_lt_iff hp.ne').mpr hgt
  have hxy : x ^ p * y ^ q = u ^ m := by
    have hinv := (monomial_inv_right hcd hu0 hw0).1
    calc
      x ^ p * y ^ q = x ^ (p' * m) * y ^ (q' * m) := by
        rw [mul_comm p' m, mul_comm q' m, gcd_mul_div_left p q, gcd_mul_div_right p q]
      _ = (x ^ p' * y ^ q') ^ m := by rw [pow_mul, pow_mul, ← mul_pow]
      _ = u ^ m := by rw [hinv]
  exact ⟨hx1, hy1, hxy.symm ▸ hrv⟩

/-! ### Part 3 · `LRV` terms, formulas, and global monomial maps -/

/-- `n`-th power term `t^n` in `LRV`. -/
def vfPowTerm {α : Type} : ℕ → LRV.Term α → LRV.Term α
  | 0, _ => Term.func Fn.vfOne Fin.elim0
  | n + 1, t => Term.func Fn.vfMul ![vfPowTerm n t, t]

theorem realize_vfPowTerm {α : Type} (v : α → N₀) (n : ℕ) (t : LRV.Term α) (x : VF N₀)
    (hx : t.realize v = x.val) :
    (vfPowTerm n t).realize v = (x ^ n).val := by
  induction n with
  | zero =>
    rw [pow_zero]
    change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
    congr 1; funext i; exact i.elim0
  | succ n ih =>
    rw [pow_succ]
    change Structure.funMap (L := LRV) Fn.vfMul
        (fun i => (![vfPowTerm n t, t] i).realize v) = iVFMul (x ^ n).val x.val
    have heq : (fun i : Fin 2 => (![vfPowTerm n t, t] i).realize v) = ![(x ^ n).val, x.val] := by
      funext i; fin_cases i <;> [exact ih; exact hx]
    rw [heq]; rfl

/-- Constant term for `rv(t^k)` over `K₀.S`. -/
def rvPowUniformizerTerm {α : Type} (k : ℤ) : (LRV.withConstants (K₀.S : Set N₀)).Term α :=
  Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (l := 0)
    (Sum.inr (⟨(rv N₀ (K₀.uniformizer.val ^ k)).val,
      rv_uniformizer_zpow_mem_S k⟩ : (K₀.S : Set N₀)))
    Fin.elim0

theorem realize_rvPowUniformizerTerm {α : Type} (k : ℤ) (v : α → N₀) :
    (rvPowUniformizerTerm (α := α) k).realize v = (rv N₀ (K₀.uniformizer.val ^ k)).val := rfl

/-- Formula expressing `(K₀.tGamma ^ k).val < Values.vfValueHom x` over `K₀.S`. -/
def formulaValGtTPow {α : Type} (k : ℤ) (t : LRV.Term α) :
    (LRV.withConstants (K₀.S : Set N₀)).Formula α :=
  let r := Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.rvMap)
    ![Examples.Example322Partition.liftTerm t]
  ∼(Relations.formula₂ (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Rel.rvLe)
    r (rvPowUniformizerTerm k))

/-- Formula expressing `Values.vfValueHom x < (K₀.tGamma ^ k).val` over `K₀.S`. -/
def formulaValLtTPow {α : Type} (k : ℤ) (t : LRV.Term α) :
    (LRV.withConstants (K₀.S : Set N₀)).Formula α :=
  let r := Term.func (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Fn.rvMap)
    ![Examples.Example322Partition.liftTerm t]
  ∼(Relations.formula₂ (L := LRV.withConstants (K₀.S : Set N₀)) (Sum.inl Rel.rvLe)
    (rvPowUniformizerTerm k) r)

theorem realize_formulaValGtTPow {α : Type} (v : α → N₀) (k : ℤ) (t : LRV.Term α)
    (x : VF N₀) (hx : t.realize v = x.val) :
    (formulaValGtTPow k t).Realize v ↔ (K₀.tGamma ^ k).val < Values.vfValueHom x := by
  simp only [formulaValGtTPow, Formula.realize_not, Formula.realize_rel₂,
    Examples.Example322Partition.realize_rvMap_liftTerm v t x hx,
    realize_rvPowUniformizerTerm]
  change ¬ iLe (rv N₀ x).val (rv N₀ (K₀.uniformizer.val ^ k)).val ↔ _
  rw [← Values.vrv_le_iff (rv N₀ x) (rv N₀ (K₀.uniformizer.val ^ k)), not_le]
  change Values.vfValueHom (K₀.uniformizer.val ^ k) < Values.vfValueHom x ↔ _
  rw [vfValueHom_uniformizer_zpow k]

theorem realize_formulaValLtTPow {α : Type} (v : α → N₀) (k : ℤ) (t : LRV.Term α)
    (x : VF N₀) (hx : t.realize v = x.val) :
    (formulaValLtTPow k t).Realize v ↔ Values.vfValueHom x < (K₀.tGamma ^ k).val := by
  simp only [formulaValLtTPow, Formula.realize_not, Formula.realize_rel₂,
    Examples.Example322Partition.realize_rvMap_liftTerm v t x hx,
    realize_rvPowUniformizerTerm]
  change ¬ iLe (rv N₀ (K₀.uniformizer.val ^ k)).val (rv N₀ x).val ↔ _
  rw [← Values.vrv_le_iff (rv N₀ (K₀.uniformizer.val ^ k)) (rv N₀ x), not_le]
  change Values.vfValueHom x < Values.vfValueHom (K₀.uniformizer.val ^ k) ↔ _
  rw [vfValueHom_uniformizer_zpow k]

/-- Totalized multiplicative inverse on `N₀` extending `x ↦ x⁻¹` on `VF N₀`. -/
def vfInvCode (x : N₀) : N₀ :=
  if hx : iVF x then
    let a : VF N₀ := ⟨x, hx⟩
    (a⁻¹).val
  else Transfer.iVFZero

theorem vfInvCode_vf (x : VF N₀) : vfInvCode x.val = (x⁻¹).val := by
  simp [vfInvCode, x.property]

/-- `n`-th power operation on `N₀` extending `x ↦ x ^ n` on `VF N₀`. -/
def vfPowCode : ℕ → N₀ → N₀
  | 0, _ => Transfer.iVFOne
  | n + 1, x => iVFMul (vfPowCode n x) x

theorem vfPowCode_vf (n : ℕ) (x : VF N₀) : vfPowCode n x.val = (x ^ n).val := by
  induction n with
  | zero =>
    rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, vfPowCode, ih]; rfl

/-- Integer power operation on `N₀` extending `x ↦ x ^ k` on `VF N₀`. -/
def vfZPowCode : ℤ → N₀ → N₀
  | Int.ofNat n, x => vfPowCode n x
  | Int.negSucc n, x => vfInvCode (vfPowCode (n + 1) x)

theorem vfZPowCode_vf (k : ℤ) (x : VF N₀) : vfZPowCode k x.val = (x ^ k).val := by
  cases k with
  | ofNat n =>
    simp only [vfZPowCode, Int.ofNat_eq_natCast, zpow_natCast]
    exact vfPowCode_vf n x
  | negSucc n =>
    simp only [vfZPowCode, zpow_negSucc]
    rw [vfPowCode_vf (n + 1) x, vfInvCode_vf (x ^ (n + 1))]

/-- `vfInvCode` is `∅`-definable in `LRV` (via the graph of field inversion on `VF`). -/
theorem vfDefFun_inv_unary :
    (∅ : Set N₀).DefinableFun LRV (fun z : Fin 1 → N₀ => vfInvCode (z 0)) := by
  let xVar : LRV.Term (Option (Fin 1)) := Term.var (some (0 : Fin 1))
  let yVar : LRV.Term (Option (Fin 1)) := Term.var none
  let vf0 : LRV.Term (Option (Fin 1)) := Term.func Fn.vfZero Fin.elim0
  let vf1 : LRV.Term (Option (Fin 1)) := Term.func Fn.vfOne Fin.elim0
  let isVF : LRV.Term (Option (Fin 1)) → LRV.Formula (Option (Fin 1)) :=
    Relations.formula₁ (L := LRV) Rel.memVF
  let φ : LRV.Formula (Option (Fin 1)) :=
    ((isVF xVar ⊓ ∼(xVar.equal vf0)) ⊓
      (isVF yVar ⊓ (Term.func Fn.vfMul ![xVar, yVar]).equal vf1)) ⊔
    ((∼(isVF xVar) ⊔ xVar.equal vf0) ⊓ yVar.equal vf0)
  refine ⟨(LRV.lhomWithConstants (∅ : Set N₀)).onFormula φ, ?_⟩
  ext z
  change vfInvCode (z (some 0)) = z none ↔
    ((LRV.lhomWithConstants (∅ : Set N₀)).onFormula φ).Realize z
  rw [LHom.realize_onFormula]
  have hvf0 : vf0.realize z = Transfer.iVFZero := by
    change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
    congr 1; funext i; exact i.elim0
  have hvf1 : vf1.realize z = Transfer.iVFOne := by
    change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
    congr 1; funext i; exact i.elim0
  have hmul : (Term.func Fn.vfMul ![xVar, yVar]).realize z = iVFMul (z (some 0)) (z none) := by
    change Structure.funMap (L := LRV) Fn.vfMul
        (fun i => (![xVar, yVar] i).realize z) = iVFMul (z (some 0)) (z none)
    have heq : (fun i : Fin 2 => (![xVar, yVar] i).realize z) = ![z (some 0), z none] := by
      funext i; fin_cases i <;> rfl
    rw [heq]; rfl
  have hisVF : ∀ t : LRV.Term (Option (Fin 1)), (isVF t).Realize z ↔ iVF (t.realize z) := by
    intro t
    exact Formula.realize_rel₁
  simp only [φ, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, hisVF, hvf0, hvf1, hmul]
  change vfInvCode (z (some 0)) = z none ↔
    ((iVF (z (some 0)) ∧ z (some 0) ≠ Transfer.iVFZero) ∧
      (iVF (z none) ∧ iVFMul (z (some 0)) (z none) = Transfer.iVFOne)) ∨
    ((¬ iVF (z (some 0)) ∨ z (some 0) = Transfer.iVFZero) ∧ z none = Transfer.iVFZero)
  by_cases hx : iVF (z (some 0))
  · let a : VF N₀ := ⟨z (some 0), hx⟩
    have hinv_eq : vfInvCode (z (some 0)) = (a⁻¹).val := by
      simp [vfInvCode, hx, a]
    by_cases h0 : z (some 0) = Transfer.iVFZero
    · have ha0 : a = 0 := Subtype.ext h0
      have hinv0 : vfInvCode (z (some 0)) = Transfer.iVFZero := by
        rw [hinv_eq, ha0, inv_zero]
        rfl
      rw [hinv0]
      simp [h0, eq_comm]
    · have ha0 : a ≠ 0 := fun h => h0 (congrArg Subtype.val h)
      rw [hinv_eq]
      simp only [hx, h0, ne_eq, not_false_eq_true, true_and, not_true_eq_false, or_self,
        false_and, or_false]
      constructor
      · intro h
        rw [← h]
        have hmul1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
        exact ⟨(a⁻¹).property, congrArg (Subtype.val : VF N₀ → N₀) hmul1⟩
      · rintro ⟨hy, hxy⟩
        let b : VF N₀ := ⟨z none, hy⟩
        have hab : a * b = 1 := Subtype.ext hxy
        have hba : a⁻¹ = b := inv_eq_of_mul_eq_one_right hab
        exact congrArg (Subtype.val : VF N₀ → N₀) hba
  · have hinv : vfInvCode (z (some 0)) = Transfer.iVFZero := by simp [vfInvCode, hx]
    rw [hinv]
    simp [hx, eq_comm]

theorem vfDefFun_one {n : ℕ} :
    (K₀.S : Set N₀).DefinableFun LRV (fun _ : Fin n → N₀ => Transfer.iVFOne) :=
  (Set.DefinableFun.of_empty
    (Set.DefinableFun.fun_symbol (M := N₀) (L := LRV) Fn.vfOne)).comp
    (fun j : Fin 0 => j.elim0)

theorem vfDefFun_mul {n : ℕ} {f g : (Fin n → N₀) → N₀}
    (hf : (K₀.S : Set N₀).DefinableFun LRV f)
    (hg : (K₀.S : Set N₀).DefinableFun LRV g) :
    (K₀.S : Set N₀).DefinableFun LRV (fun z => iVFMul (f z) (g z)) :=
  (Set.DefinableFun.of_empty
    (Set.DefinableFun.fun_symbol (M := N₀) (L := LRV) Fn.vfMul)).comp
    (show (K₀.S : Set N₀).DefinableMap LRV (fun z : Fin n → N₀ => ![f z, g z]) from
      fun j => by fin_cases j <;> [exact hf; exact hg])

theorem vfDefFun_inv {n : ℕ} {f : (Fin n → N₀) → N₀}
    (hf : (K₀.S : Set N₀).DefinableFun LRV f) :
    (K₀.S : Set N₀).DefinableFun LRV (fun z => vfInvCode (f z)) :=
  (Set.DefinableFun.of_empty vfDefFun_inv_unary).comp
    (show (K₀.S : Set N₀).DefinableMap LRV (fun z : Fin n → N₀ => ![f z]) from
      fun j => by rw [Fin.fin_one_eq_zero j]; exact hf)

theorem vfDefFun_pow {n : ℕ} (k : ℕ) {f : (Fin n → N₀) → N₀}
    (hf : (K₀.S : Set N₀).DefinableFun LRV f) :
    (K₀.S : Set N₀).DefinableFun LRV (fun z => vfPowCode k (f z)) := by
  induction k with
  | zero => exact vfDefFun_one
  | succ k ih => exact vfDefFun_mul ih hf

theorem vfDefFun_zpow {n : ℕ} (k : ℤ) {f : (Fin n → N₀) → N₀}
    (hf : (K₀.S : Set N₀).DefinableFun LRV f) :
    (K₀.S : Set N₀).DefinableFun LRV (fun z => vfZPowCode k (f z)) := by
  cases k with
  | ofNat m => exact vfDefFun_pow m hf
  | negSucc m => exact vfDefFun_inv (vfDefFun_pow (m + 1) hf)

/-- Global `K₀.S`-definable monomial map `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)` on
`rawVFSpace 2`. -/
def vfMonomialMap (p' q' : ℕ) (c d : ℤ) :
    Map (DefSet.univ (rawVFSpace (M := N₀) 2) (K₀.S : Set N₀))
      (DefSet.univ (rawVFSpace (M := N₀) 2) (K₀.S : Set N₀)) := by
  let F : (Fin 2 → N₀) → (Fin 2 → N₀) := fun z =>
    ![iVFMul (vfPowCode p' (z 0)) (vfPowCode q' (z 1)),
      iVFMul (vfZPowCode c (z 0)) (vfZPowCode d (z 1))]
  have hF : (K₀.S : Set N₀).DefinableMap LRV F := by
    have hx : (K₀.S : Set N₀).DefinableFun LRV (fun z : Fin 2 → N₀ => z 0) :=
      Set.DefinableFun.proj LRV
    have hy : (K₀.S : Set N₀).DefinableFun LRV (fun z : Fin 2 → N₀ => z 1) :=
      Set.DefinableFun.proj LRV
    intro i
    fin_cases i
    · exact vfDefFun_mul (vfDefFun_pow p' hx) (vfDefFun_pow q' hy)
    · exact vfDefFun_mul (vfDefFun_zpow c hx) (vfDefFun_zpow d hy)
  have hdom : ∀ r : (rawVFSpace (M := N₀) 2).domain,
      F r.val ∈ (rawVFSpace (M := N₀) 2).domain := by
    intro r
    let rv : Fin 2 → N₀ := r.val
    let x : Fin 2 → VF N₀ := (rawVFSpace (M := N₀) 2).decode r
    have hx : vfValues x = rv :=
      Space.ofEmbedding_decode vfValues vfValues_injective
        (rawVFSpace (M := N₀) 2).domain_definable r
    refine ⟨![(x 0) ^ p' * (x 1) ^ q', (x 0) ^ c * (x 1) ^ d], ?_⟩
    funext i
    fin_cases i
    · change iVFMul ((x 0) ^ p').val ((x 1) ^ q').val =
        iVFMul (vfPowCode p' (rv 0)) (vfPowCode q' (rv 1))
      rw [← vfPowCode_vf, ← vfPowCode_vf, ← congrFun hx 0, ← congrFun hx 1]; rfl
    · change iVFMul ((x 0) ^ c).val ((x 1) ^ d).val =
        iVFMul (vfZPowCode c (rv 0)) (vfZPowCode d (rv 1))
      rw [← vfZPowCode_vf, ← vfZPowCode_vf, ← congrFun hx 0, ← congrFun hx 1]; rfl
  exact Map.ofCodes (DefSet.univ (rawVFSpace (M := N₀) 2) (K₀.S : Set N₀))
    (fun x => ![(x 0) ^ p' * (x 1) ^ q', (x 0) ^ c * (x 1) ^ d]) F hF hdom (fun r => by
      let rv : Fin 2 → N₀ := r.val
      let x : Fin 2 → VF N₀ := (rawVFSpace (M := N₀) 2).decode r
      have hx : vfValues x = rv :=
        Space.ofEmbedding_decode vfValues vfValues_injective
          (rawVFSpace (M := N₀) 2).domain_definable r
      have hy : vfValues ((rawVFSpace (M := N₀) 2).decode ⟨F rv, hdom r⟩) = F rv :=
        Space.ofEmbedding_decode vfValues vfValues_injective
          (rawVFSpace (M := N₀) 2).domain_definable ⟨F rv, hdom r⟩
      apply vfValues_injective
      rw [hy]
      funext i
      fin_cases i
      · change iVFMul (vfPowCode p' (rv 0)) (vfPowCode q' (rv 1)) =
          iVFMul ((x 0) ^ p').val ((x 1) ^ q').val
        rw [← vfPowCode_vf, ← vfPowCode_vf, ← congrFun hx 0, ← congrFun hx 1]; rfl
      · change iVFMul (vfZPowCode c (rv 0)) (vfZPowCode d (rv 1)) =
          iVFMul ((x 0) ^ c).val ((x 1) ^ d).val
        rw [← vfZPowCode_vf, ← vfZPowCode_vf, ← congrFun hx 0, ← congrFun hx 1]; rfl)

/-- Global `K₀.S`-definable monomial map on `rawMixedSpace 2 0`. -/
def mixedMonomialMap (p' q' : ℕ) (c d : ℤ) :
    Map (DefSet.univ (rawMixedSpace (M := N₀) 2 0) (K₀.S : Set N₀))
      (DefSet.univ (rawMixedSpace (M := N₀) 2 0) (K₀.S : Set N₀)) :=
  (((vfMonomialMap p' q' c d).comp
      (universalProductFst (rawVFSpace (M := N₀) 2) (rawRVSpace (M := N₀) 0)
        (K₀.S : Set N₀))).pair
    (universalProductSnd (rawVFSpace (M := N₀) 2) (rawRVSpace (M := N₀) 0)
      (K₀.S : Set N₀))).toUniv

@[simp] theorem mixedMonomialMap_apply (p' q' : ℕ) (c d : ℤ)
    (r : DefSet.univ (rawMixedSpace (M := N₀) 2 0) (K₀.S : Set N₀)) :
    (mixedMonomialMap p' q' c d r).val =
      (![(r.val.1 0) ^ p' * (r.val.1 1) ^ q', (r.val.1 0) ^ c * (r.val.1 1) ^ d], r.val.2) := rfl

/-! ### Part 4 · `RV` power coding and single-piece `chiG` helper -/

/-- `n`-th power operation on `N₀` extending `u ↦ u ^ n` on `RVSort N₀`. -/
def rvPowCode : ℕ → N₀ → N₀
  | 0, _ => iRVOne
  | n + 1, x => iRVMul (rvPowCode n x) x

theorem rvPowCode_rv (n : ℕ) (u : CanonicalRV.RVSort N₀) : rvPowCode n u.val = (u ^ n).val := by
  induction n with
  | zero =>
    rw [pow_zero]; exact RVOperations.one_val.symm
  | succ n ih =>
    rw [pow_succ, rvPowCode, ih, RVOperations.mul_val]

theorem rvDefFun_pow {n : ℕ} (k : ℕ) {f : (Fin n → N₀) → N₀}
    (hf : (K₀.S : Set N₀).DefinableFun LRV f) :
    (K₀.S : Set N₀).DefinableFun LRV (fun z => rvPowCode k (f z)) := by
  induction k with
  | zero => exact Examples.Example322Integrals.rvDefFun_one
  | succ k ih => exact Examples.Example322Integrals.rvDefFun_mul ih hf

/-- Evaluation of `chiG P₀` on a single `Γ`-piece via `GammaIteratedIntegral.integrateAll`. -/
theorem chiG_single_piece_eq_integrateAll {l : ℕ}
    (G : GammaGroundGammaPiece K₀.hc K₀.B_Γ l) :
    chiG P₀ (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single G))) =
      GammaIteratedIntegral.integrateAll P₀.h00 P₀.context.uncountable.le P₀.hs P₀.B_Γ
        P₀.context.small_real P₀.context.small_gamma EulerKind.geometric l
        (GammaIndicators.indicatorFamily P₀.B_Γ G.carrier
          ((Section3GammaCodeBridge.native_iff G.carrier).mp G.definable)) := by
  change Retraction.chartChi P₀ EulerKind.geometric
    ((Section3GammaRingEquivalences.ordinary P₀.hc P₀.B_Γ).symm
      (Section3GammaNativeClassCuts.ordinaryClass (GammaGroundGammaObject.single G))) = _
  rw [Section3GammaRingEquivalences.ordinary_symm_class]
  unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
  change Retraction.chartChi P₀ EulerKind.geometric
    (∑ i : Fin 1, GammaOrdinaryRing.objectClass
      (Section3GammaChartBridge.ordinaryFamily (GammaGroundGammaObject.single G) i)) = _
  rw [Fin.sum_univ_one]
  unfold Retraction.chartChi
  rw [GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one]
  rfl

/-- `chiGM` on a `puR`-trace of a `Γ`-object equals `chiG` on the `ℝ((t))`-object. -/
theorem chiGM_traceObj {l : ℕ} (I : GammaGroundGammaObject K₀.hc K₀.B_Γ l) :
    chiGM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (of (traceGammaSemiringClass (M₀.gammaTraceObj I))) =
      chiG P₀ (of (gammaGroundGammaSemiringClass I)) := by
  have h := RingHom.congr_fun
    (chiGM_comp_gammaTraceRingHom M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma)
    (of (gammaGroundGammaSemiringClass I))
  simpa only [RingHom.comp_apply, gammaTraceRingHom_of, gammaTraceHom_class] using h

/-- `ThetaPuRAffineLoc` maps `reducedRESTraceAffineInv M₀` to `krVarAffineInv`. -/
theorem ThetaPuRAffineLoc_inv :
    ThetaPuRAffineLoc (reducedRESTraceAffineInv M₀) = krVarAffineInv := by
  have h := RingHom.congr_fun diagram_3_8_affineLoc (Retraction.reducedRESAffineInv P₀)
  change ThetaPuRAffineLoc
      (reducedRESAffineLocTraceHom M₀ (Retraction.reducedRESAffineInv P₀)) =
    XiAffineLoc (ThetaAffineLoc (Retraction.reducedRESAffineInv P₀)) at h
  rw [reducedRESAffineLocTraceHom_inv, ThetaAffineLoc_inv, RealMilnorFiber.xiAffineLoc_inv] at h
  exact h

end Example419Puiseux

open Example419Puiseux

/-! ### Part 5 · Chart and real nonarchimedean Milnor fiber for `f(x, y) = x^p y^q` -/

/-- The monomial `f(x, y) = X₀^p X₁^q ∈ ℝ[X₀, X₁]`. -/
def example419Poly (p q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q

/-- Affine plane germ chart for `f(x, y) = x^p y^q` at the origin, with no equations and
identity coordinates. -/
def example419GermChart (p q : ℕ) (hp : 0 < p) (_hq : 0 < q) : GermChart where
  ambient := 2
  dim := 2
  equations := 0
  F := Fin.elim0
  f := example419Poly p q
  q := fun i => MvPolynomial.X i
  origin_F := fun j => j.elim0
  origin_f := by
    change MvPolynomial.constantCoeff
      (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q) = (0 : ℝ)
    rw [RingHom.map_mul, RingHom.map_pow, RingHom.map_pow,
      MvPolynomial.constantCoeff_X ℝ (0 : Fin 2), zero_pow hp.ne', zero_mul]
  origin_q := fun i => MvPolynomial.constantCoeff_X ℝ i

/-- The affine plane chart `example419GermChart` is étale at the origin (its Jacobian is the
`2 × 2` identity matrix). -/
theorem example419GermChart_etale (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (example419GermChart p q hp hq).EtaleAtOrigin where
  dim_eq := rfl
  det_ne_zero := by
    have hmat : (example419GermChart p q hp hq).squareJacobian rfl =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      change MvPolynomial.constantCoeff
          (MvPolynomial.pderiv j (Fin.append (Fin.elim0 : Fin 0 → MvPolynomial (Fin 2) ℝ)
            (fun k : Fin 2 => MvPolynomial.X k) (Fin.cast rfl i))) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      have hcomb : Fin.append (Fin.elim0 : Fin 0 → MvPolynomial (Fin 2) ℝ)
          (fun k : Fin 2 => MvPolynomial.X k) (Fin.cast rfl i) = MvPolynomial.X i := by
        simp
      rw [hcomb, MvPolynomial.pderiv_X]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero

/-- Explicit description of `milnorVFSet` for `example419GermChart`: points `(x, y) ∈ 𝓜²` with
`rv(x^p y^q) = rv(t)`. -/
theorem mem_example419MilnorVFSet_iff (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (x : Fin 2 → VF N₀) :
    x ∈ milnorVFSet A₀ (example419GermChart p q hp hq) ↔
      (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom (x 0) ∧
      (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom (x 1) ∧
      rv N₀ ((x 0) ^ p * (x 1) ^ q) = K₀.rvUniformizer := by
  rw [mem_milnorVFSet_iff]
  have hq_id : ∀ y : Fin 2 → VF N₀,
      realChartMap A₀ (example419GermChart p q hp hq) y = y := by
    intro y
    funext i
    change MvPolynomial.eval y
        (MvPolynomial.map (EtaleChart.ambientRealFieldHom A₀) (MvPolynomial.X i)) = y i
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
  have hf_eval : ∀ y : Fin 2 → VF N₀,
      MvPolynomial.eval y (EtaleChart.realPolyN (n := 2) A₀ (example419Poly p q)) =
        (y 0) ^ p * (y 1) ^ q := by
    intro y
    change MvPolynomial.eval y
        (MvPolynomial.map (EtaleChart.ambientRealFieldHom A₀)
          (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q)) = (y 0) ^ p * (y 1) ^ q
    simp only [RingHom.map_mul, RingHom.map_pow, MvPolynomial.map_X, MvPolynomial.eval_X]
  have ht : tN A₀ = K₀.uniformizer.val := (MilnorFiber.realUniformizer_eq_tN A₀).symm
  constructor
  · rintro ⟨y, hy, hrv, rfl⟩
    let y' : Fin 2 → VF N₀ := y
    have hy' : ∀ i : Fin 2, (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom (y' i) := hy.1
    rw [hq_id y']
    have hfy : MvPolynomial.eval y' (EtaleChart.realPolyN A₀ (example419GermChart p q hp hq).f) =
        (y' 0) ^ p * (y' 1) ^ q := hf_eval y'
    change rv A₀.N
        (MvPolynomial.eval y' (EtaleChart.realPolyN A₀ (example419GermChart p q hp hq).f)) =
      rv A₀.N (tN A₀) at hrv
    rw [hfy, ht] at hrv
    exact ⟨hy' (0 : Fin 2), hy' (1 : Fin 2), hrv⟩
  · rintro ⟨h0, h1, hrv⟩
    refine ⟨x, ⟨fun i => by fin_cases i <;> [exact h0; exact h1], fun j => j.elim0⟩,
      ?_, hq_id x⟩
    exact (congrArg (rv N₀) (hf_eval x)).trans (ht.symm ▸ hrv)

/-- The real nonarchimedean Milnor fiber `𝒳¹` for `f(x, y) = x^p y^q` as an object of
`VF_puR`. -/
abbrev example419RealMilnorObj (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : TraceVFObj M₀ :=
  realMilnorVFObject (example419GermChart p q hp hq) (example419GermChart_etale p q hp hq)

/-! ### Part 6 · Target set and unimodular monomial isomorphism in `VF_*` and `VF_puR` -/

/-- The target subset `{(u, w) ∈ (VF^×)² | rv(u^m) = rv(t), c/(mp') < v(w) < d/(mq')}` of
`VF²`. -/
def example419TargetSet (p q : ℕ) (c d : ℤ) : Set (Fin 2 → VF N₀) :=
  {z | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
    rv N₀ ((z 0) ^ Nat.gcd p q) = K₀.rvUniformizer ∧
    (rationalValue K₀ ((c : ℚ) / (p : ℚ))).val < Values.vfValueHom (z 1) ∧
    Values.vfValueHom (z 1) < (rationalValue K₀ ((d : ℚ) / (q : ℚ))).val}

/-- `example419TargetSet` as a `GammaGroundFiniteVFObject` over `ℝ((t))`. -/
def example419TargetVFObj (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ) :
    GammaGroundFiniteVFObject K₀.hc K₀.B_Γ := by
  let tX0 : LRV.Term (Fin 2) := Term.var 0
  let tX1 : LRV.Term (Fin 2) := Term.var 1
  let φ : (LRV.withConstants (K₀.S : Set N₀)).Formula (Fin 2) :=
    Examples.Example322Partition.formulaRvEqT (vfPowTerm (Nat.gcd p q) tX0) ⊓
    formulaValGtTPow c (vfPowTerm p tX1) ⊓
    formulaValLtTPow d (vfPowTerm q tX1)
  refine Examples.Example322Partition.vfObjOfFormula (example419TargetSet p q c d) φ (fun z => ?_)
  set v : Fin 2 → N₀ := fun i => (z i).val
  have h1 : (Examples.Example322Partition.formulaRvEqT (vfPowTerm (Nat.gcd p q) tX0)).Realize v ↔
      rv N₀ ((z 0) ^ Nat.gcd p q) = K₀.rvUniformizer :=
    Examples.Example322Partition.realize_formulaRvEqT v _ _
      (realize_vfPowTerm v (Nat.gcd p q) tX0 (z 0) rfl)
  have h2 : (formulaValGtTPow c (vfPowTerm p tX1)).Realize v ↔
      (K₀.tGamma ^ c).val < Values.vfValueHom ((z 1) ^ p) :=
    realize_formulaValGtTPow v c _ _ (realize_vfPowTerm v p tX1 (z 1) rfl)
  have h3 : (formulaValLtTPow d (vfPowTerm q tX1)).Realize v ↔
      Values.vfValueHom ((z 1) ^ q) < (K₀.tGamma ^ d).val :=
    realize_formulaValLtTPow v d _ _ (realize_vfPowTerm v q tX1 (z 1) rfl)
  simp only [φ, Formula.realize_inf, h1, h2, h3, and_assoc]
  change (rv N₀ ((z 0) ^ Nat.gcd p q) = K₀.rvUniformizer ∧
      (K₀.tGamma ^ c).val < Values.vfValueHom ((z 1) ^ p) ∧
      Values.vfValueHom ((z 1) ^ q) < (K₀.tGamma ^ d).val) ↔
    (z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ rv N₀ ((z 0) ^ Nat.gcd p q) = K₀.rvUniformizer ∧
      (rationalValue K₀ ((c : ℚ) / (p : ℚ))).val < Values.vfValueHom (z 1) ∧
      Values.vfValueHom (z 1) < (rationalValue K₀ ((d : ℚ) / (q : ℚ))).val)
  constructor
  · rintro ⟨hrv, hgt, hlt⟩
    have hz0 : z 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (gcd_pos hp).ne'] at hrv
      have hrv0 : rv N₀ (0 : VF N₀) = 0 := RVOperations.rv_zero
      exact K₀.rvUniformizer_ne_zero (hrv.symm.trans hrv0)
    have hz1 : z 1 ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne', map_zero, ← Values.infinity_eq_zero] at hlt
      exact not_lt_of_ge (Values.le_infinity _) hlt
    exact ⟨hz0, hz1, hrv,
      (vfValueHom_pow_gt_tGamma_zpow_iff hz1 c hp).mp hgt,
      (vfValueHom_pow_lt_tGamma_zpow_iff hz1 d hq).mp hlt⟩
  · rintro ⟨_, hz1, hrv, hgt, hlt⟩
    exact ⟨hrv,
      (vfValueHom_pow_gt_tGamma_zpow_iff hz1 c hp).mpr hgt,
      (vfValueHom_pow_lt_tGamma_zpow_iff hz1 d hq).mpr hlt⟩

/-- The `puR`-trace of the target set as a `TraceVFObj M₀`. -/
def example419TargetTraceObj (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ) : TraceVFObj M₀ :=
  M₀.vfTraceObj (example419TargetVFObj p q hp hq c d)

/-- The `ℝ((t))`-definable monomial bijection `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)` from the
ordinary Milnor fiber object onto `example419TargetVFObj`. -/
def example419Bijection (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    GammaGroundBijection
      (RealMilnorFiber.ordinaryObject (example419GermChart p q hp hq)
        (example419GermChart_etale p q hp hq)).domain
      (example419TargetVFObj p q hp hq c d).domain := by
  let src : GammaGroundDefSet K₀.hc K₀.B_Γ (rawMixedSpace (M := N₀) 2 0) :=
    (RealMilnorFiber.ordinaryObject (example419GermChart p q hp hq)
      (example419GermChart_etale p q hp hq)).domain
  let dst : GammaGroundDefSet K₀.hc K₀.B_Γ (rawMixedSpace (M := N₀) 2 0) :=
    (example419TargetVFObj p q hp hq c d).domain
  have hsrc_iff : ∀ r : Mixed N₀ 2 0, r ∈ src.carrier ↔
      (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom (r.1 0) ∧
      (1 : Values.GammaTop (M := N₀)) < Values.vfValueHom (r.1 1) ∧
      rv N₀ ((r.1 0) ^ p * (r.1 1) ^ q) = K₀.rvUniformizer := by
    intro r
    have hzero : r.2 = Fin.elim0 := funext fun i => i.elim0
    have hchart : r ∈ src.carrier ↔
        r.1 ∈ milnorVFSet A₀ (example419GermChart p q hp hq) := by
      change r ∈ milnorSetReal A₀ (example419GermChart p q hp hq) ↔
        (r.1, (Fin.elim0 : Fin 0 → CanonicalRV.RVSort N₀)) ∈
          milnorSetReal A₀ (example419GermChart p q hp hq)
      rw [show (r.1, (Fin.elim0 : Fin 0 → CanonicalRV.RVSort N₀)) = r from
        Prod.ext rfl hzero.symm]
    exact hchart.trans (mem_example419MilnorVFSet_iff p q hp hq r.1)
  set p' := p / Nat.gcd p q
  set q' := q / Nat.gcd p q
  let bij : GammaGroundBijection src dst :=
    { map := GammaGroundMap.ofGlobal src dst (mixedMonomialMap p' q' c d) (fun r => by
        obtain ⟨h0, h1, hrv⟩ := (hsrc_iff r.val).mp r.property
        exact monomial_fwd_mem hp hq hcd h0 h1 hrv)
      bijective := by
        constructor
        · intro a b hab
          obtain ⟨_, _, harv⟩ := (hsrc_iff a.val).mp a.property
          obtain ⟨_, _, hbrv⟩ := (hsrc_iff b.val).mp b.property
          have hax0 : a.val.1 0 ≠ 0 := fun h => by
            rw [h, zero_pow hp.ne', zero_mul] at harv
            exact K₀.rvUniformizer_ne_zero (harv.symm.trans RVOperations.rv_zero)
          have hay0 : a.val.1 1 ≠ 0 := fun h => by
            rw [h, zero_pow hq.ne', mul_zero] at harv
            exact K₀.rvUniformizer_ne_zero (harv.symm.trans RVOperations.rv_zero)
          have hbx0 : b.val.1 0 ≠ 0 := fun h => by
            rw [h, zero_pow hp.ne', zero_mul] at hbrv
            exact K₀.rvUniformizer_ne_zero (hbrv.symm.trans RVOperations.rv_zero)
          have hby0 : b.val.1 1 ≠ 0 := fun h => by
            rw [h, zero_pow hq.ne', mul_zero] at hbrv
            exact K₀.rvUniformizer_ne_zero (hbrv.symm.trans RVOperations.rv_zero)
          have h0eq : (a.val.1 0) ^ p' * (a.val.1 1) ^ q' =
              (b.val.1 0) ^ p' * (b.val.1 1) ^ q' :=
            congrArg (fun r : dst => r.val.1 (0 : Fin 2)) hab
          have h1eq : (a.val.1 0) ^ c * (a.val.1 1) ^ d =
              (b.val.1 0) ^ c * (b.val.1 1) ^ d :=
            congrArg (fun r : dst => r.val.1 (1 : Fin 2)) hab
          have hia := monomial_inv_left hcd hax0 hay0
          have hib := monomial_inv_left hcd hbx0 hby0
          have hx : a.val.1 0 = b.val.1 0 := by
            rw [← hia.1, ← hib.1, h0eq, h1eq]
          have hy : a.val.1 1 = b.val.1 1 := by
            rw [← hia.2, ← hib.2, h0eq, h1eq]
          apply Subtype.ext
          apply Prod.ext
          · funext i; fin_cases i <;> [exact hx; exact hy]
          · funext i; exact i.elim0
        · intro b
          obtain ⟨hu0, hw0, hrv, hgt, hlt⟩ :=
            (b.property : b.val.1 ∈ example419TargetSet p q c d)
          let u := b.val.1 0
          let w := b.val.1 1
          let x := u ^ d * w ^ (-(q' : ℤ))
          let y := u ^ (-c) * w ^ p'
          have hmem : (![x, y], (Fin.elim0 : Fin 0 → RVInfinity N₀)) ∈ src.carrier := by
            rw [hsrc_iff]
            exact monomial_bwd_mem hp hq hcd hu0 hw0 hrv hgt hlt
          have hinv := monomial_inv_right hcd hu0 hw0
          refine ⟨⟨(![x, y], Fin.elim0), hmem⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · funext i
            fin_cases i
            · exact hinv.1
            · exact hinv.2
          · funext i; exact i.elim0 }
  exact bij

/-- The `VF_*` isomorphism induced by `example419Bijection`. -/
def example419VFIso (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    RealMilnorFiber.ordinaryObject (example419GermChart p q hp hq)
        (example419GermChart_etale p q hp hq) ≅
      example419TargetVFObj p q hp hq c d :=
  asIso (show RealMilnorFiber.ordinaryObject (example419GermChart p q hp hq)
        (example419GermChart_etale p q hp hq) ⟶
      example419TargetVFObj p q hp hq c d from example419Bijection p q hp hq c d hcd)

/-- The `TraceVFHom` in `VF_puR` from `realMilnorVFObject` onto `example419TargetTraceObj`
given by the monomial map `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)`. -/
def example419TraceHom (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    TraceVFHom (example419RealMilnorObj p q hp hq)
      (example419TargetTraceObj p q hp hq c d) :=
  M₀.vfTraceHomOfBijection (example419Bijection p q hp hq c d hcd)

/-- Explicit action of `example419TraceHom`: `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)`. -/
theorem example419TraceHom_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1)
    (r : (example419RealMilnorObj p q hp hq).carrier) :
    let x : Fin 2 → VF N₀ := r.val.1
    ((example419TraceHom p q hp hq c d hcd).toEquiv r).val =
      (![(x 0) ^ (p / Nat.gcd p q) * (x 1) ^ (q / Nat.gcd p q),
          (x 0) ^ c * (x 1) ^ d], r.val.2) := rfl

/-- Explicit inverse action of `example419TraceHom`:
`(u, w) ↦ (u^d w^{-q'}, u^{-c} w^{p'})`. -/
theorem example419TraceHom_symm_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1)
    (r : (example419TargetTraceObj p q hp hq c d).carrier) :
    let z : Fin 2 → VF N₀ := r.val.1
    ((example419TraceHom p q hp hq c d hcd).toEquiv.symm r).val =
      (![(z 0) ^ d * (z 1) ^ (-((q / Nat.gcd p q : ℕ) : ℤ)),
          (z 0) ^ (-c) * (z 1) ^ (p / Nat.gcd p q)], r.val.2) := by
  let s := (example419TraceHom p q hp hq c d hcd).toEquiv.symm r
  have hsr : ((example419TraceHom p q hp hq c d hcd).toEquiv s).val = r.val :=
    congrArg Subtype.val ((example419TraceHom p q hp hq c d hcd).toEquiv.apply_symm_apply r)
  have hfwd := example419TraceHom_apply p q hp hq c d hcd s
  rw [hsr] at hfwd
  let x : Fin 2 → VF N₀ := s.val.1
  let z : Fin 2 → VF N₀ := r.val.1
  have hz0 : z 0 = (x 0) ^ (p / Nat.gcd p q) * (x 1) ^ (q / Nat.gcd p q) :=
    congrFun (congrArg Prod.fst hfwd) (0 : Fin 2)
  have hz1 : z 1 = (x 0) ^ c * (x 1) ^ d :=
    congrFun (congrArg Prod.fst hfwd) (1 : Fin 2)
  have hrv : s.val.2 = r.val.2 := (congrArg Prod.snd hfwd).symm
  have hsmem : x ∈ milnorVFSet A₀ (example419GermChart p q hp hq) := by
    have hzero : s.val.2 = Fin.elim0 := funext fun i => i.elim0
    have h1 : s.val ∈ milnorSetReal A₀ (example419GermChart p q hp hq) := s.property.1
    change (x, (Fin.elim0 : Fin 0 → CanonicalRV.RVSort N₀)) ∈
      milnorSetReal A₀ (example419GermChart p q hp hq)
    rwa [show (x, (Fin.elim0 : Fin 0 → CanonicalRV.RVSort N₀)) = s.val from
      Prod.ext rfl hzero.symm]
  have hrv_eq := ((mem_example419MilnorVFSet_iff p q hp hq x).mp hsmem).2.2
  have hx0 : x 0 ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne', zero_mul] at hrv_eq
    exact K₀.rvUniformizer_ne_zero (hrv_eq.symm.trans RVOperations.rv_zero)
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [h, zero_pow hq.ne', mul_zero] at hrv_eq
    exact K₀.rvUniformizer_ne_zero (hrv_eq.symm.trans RVOperations.rv_zero)
  have hinv := monomial_inv_left hcd hx0 hx1
  refine Prod.ext (funext fun i => ?_) hrv
  fin_cases i
  · change x 0 = (z 0) ^ d * (z 1) ^ (-((q / Nat.gcd p q : ℕ) : ℤ))
    rw [hz0, hz1, hinv.1]
  · change x 1 = (z 0) ^ (-c) * (z 1) ^ (p / Nat.gcd p q)
    rw [hz0, hz1, hinv.2]

/-! ### Part 7 · `RES[1]` object `{u : u^m = rv(t)}`, interval `(c/(mp'), d/(mq'))`, `∫_puR` -/

/-- The `ℝ((t))`-definable `RES[1]` object `{u ∈ RV | u^m = rv(t)}` for `m > 0`. -/
def example419ResObj (m : ℕ) (hm : 0 < m) : GammaGroundRESObject K₀.hc K₀.B_Γ 1 := by
  let P : (Fin 1 → N₀) → Prop := fun z => rvPowCode m (z 0) = K₀.rvUniformizer.val
  have hP : (K₀.S : Set N₀).Definable LRV {z : Fin 1 → N₀ | P z} :=
    (rvDefFun_pow m (Set.DefinableFun.proj LRV)).ofPred_eq
      (Examples.Example322Integrals.rvDefFun_const K₀.rvUniformizer_mem_S)
  let dom := Examples.Example322Integrals.rawRVDefSet_of_raw P hP
  have hmem (u : Fin 1 → CanonicalRV.RVSort N₀) :
      u ∈ dom.carrier ↔ (u 0) ^ m = K₀.rvUniformizer := by
    change rvPowCode m (u 0).val = K₀.rvUniformizer.val ↔ _
    rw [Subtype.ext_iff, rvPowCode_rv]
  let rvObj : GammaGroundRVObject K₀.hc K₀.B_Γ 1 :=
    { arity := 1
      domain := dom
      volume := GammaGroundMap.inclusion (fun _ _ => Set.mem_univ _)
      finite := GammaGroundMap.finiteFibres_of_injective (fun a b h =>
        Subtype.ext (congrArg
          (fun t : GammaGroundDefSet.univ K₀.hc K₀.B_Γ (rawRVSpace (M := N₀) 1) => t.val) h))
      nonzero := fun a i => by
        rw [Fin.fin_one_eq_zero i]
        have hmEq : (a.val 0) ^ m = K₀.rvUniformizer := (hmem a.val).mp a.property
        have hne : a.val 0 ≠ 0 := by
          intro h0
          rw [h0, zero_pow hm.ne'] at hmEq
          exact K₀.rvUniformizer_ne_zero hmEq.symm
        intro hz
        exact hne (Subtype.ext (hz.trans RVOperations.zero_val.symm)) }
  refine ⟨rvObj, ?_⟩
  apply (Set.finite_singleton (fun _ : Fin 1 => (rationalValue K₀ (1 / (m : ℚ))).val)).subset
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_singleton_iff]
  funext i
  rw [Fin.fin_one_eq_zero i]
  have hmEq : (u 0) ^ m = K₀.rvUniformizer := (hmem u).mp hu
  exact (vrv_pow_eq_tGamma_iff hm (u 0)).mp (by rw [hmEq, K₀.vrv_rvUniformizer])

theorem mem_example419ResObj_iff (m : ℕ) (hm : 0 < m) (u : Fin 1 → CanonicalRV.RVSort N₀) :
    u ∈ (example419ResObj m hm).obj.domain.carrier ↔ (u 0) ^ m = K₀.rvUniformizer := by
  change rvPowCode m (u 0).val = K₀.rvUniformizer.val ↔ _
  rw [Subtype.ext_iff, rvPowCode_rv]

/-- The `puR`-trace `[{u : u^m = rv(t)}]` in `RES_puR[1]`. -/
def example419TraceResObj (m : ℕ) (hm : 0 < m) : TraceRESObj M₀ 1 :=
  M₀.resTraceObj (example419ResObj m hm)

/-- The open value-group interval `(c / (m p'), d / (m q'))` (`= (c / p, d / q)`) in `Γ[1]`. -/
def example419GammaPiece (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ) :
    GammaGroundGammaPiece K₀.hc K₀.B_Γ 1 :=
  have hc : GammaDefinableClosureAtBase K₀.B_Γ (rationalValue K₀ ((c : ℚ) / (p : ℚ))) :=
    rationalValue_definable_B_Γ K₀ c ⟨p, hp⟩
  have hd : GammaDefinableClosureAtBase K₀.B_Γ (rationalValue K₀ ((d : ℚ) / (q : ℚ))) :=
    rationalValue_definable_B_Γ K₀ d ⟨q, hq⟩
  (gammaGroundGammaTail (rationalValue K₀ ((c : ℚ) / (p : ℚ))) hc).inter
    ⟨{γ : Fin 1 → Values.Gamma (M := N₀) |
        γ 0 < rationalValue K₀ ((d : ℚ) / (q : ℚ))},
      gammaGroundGammaPower_predicate_definable _
        ((FullGammaFunction.proj _ (0 : Fin 1)).lt
          (FullGammaFunction.constant (rationalValue K₀ ((d : ℚ) / (q : ℚ)))
            (integrationGammaDefinable hd)))⟩

/-- The `Γ[1]` object `[(c / (m p'), d / (m q'))]` over `ℝ((t))`. -/
def example419GammaObj (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ) :
    GammaGroundGammaObject K₀.hc K₀.B_Γ 1 :=
  GammaGroundGammaObject.single (example419GammaPiece p q hp hq c d)

/-- The `puR`-trace `[(c / (m p'), d / (m q'))]` in `Γ_puR[1]`. -/
def example419TraceGammaObj (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ) :
    TraceGammaObj M₀ 1 :=
  M₀.gammaTraceObj (example419GammaObj p q hp hq c d)

/-- Lifting isomorphism
`𝕃({u^m = rv(t)} × (c/(mp'), d/(mq'))^♯) ≅ example419TargetVFObj` in `VF_*`. -/
def example419LiftIsoTarget (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ) :
    gammaGroundObjectLiftFinite
        ((example419ResObj (Nat.gcd p q) (gcd_pos hp)).obj.product
          (gammaGroundGammaRVCodeLift (example419GammaPiece p q hp hq c d))) ≅
      example419TargetVFObj p q hp hq c d := by
  let U := (example419ResObj (Nat.gcd p q) (gcd_pos hp)).obj
  let V := gammaGroundGammaRVCodeLift (example419GammaPiece p q hp hq c d)
  have hvol : ∀ a : (U.product V).domain, ((U.product V).volume a).val = a.val := fun a =>
    Examples.Example322Integrals.rvProduct_volume_eq_self (U := U) (V := V)
      rfl rfl (fun _ => rfl) (fun _ => rfl) a
  let f : GammaGroundBijection (gammaGroundObjectLift (U.product V))
      (example419TargetVFObj p q hp hq c d).domain :=
    { map := GammaGroundMap.ofGlobal _ _ (Examples.Example322Integrals.mixedForgetRV 2 2)
        (fun r => by
        let z : Fin 2 → VF N₀ := r.val.1
        change z ∈ example419TargetSet p q c d
        obtain ⟨u, _, hru⟩ := r.property
        rw [hvol u] at hru
        let uv : Fin 2 → CanonicalRV.RVSort N₀ := u.val
        obtain ⟨huU, huI⟩ :=
          (Examples.Example322Integrals.mem_rvProduct_domain_11 (U := U) (V := V) uv).mp u.property
        have h0 : rv N₀ (z 0) = uv 0 := (congrFun hru (0 : Fin 2)).symm
        have h1 : rv N₀ (z 1) = uv 1 := (congrFun hru (1 : Fin 2)).symm
        have hrvm : rv N₀ ((z 0) ^ Nat.gcd p q) = K₀.rvUniformizer := by
          change RVOperations.rvHom ((z 0) ^ Nat.gcd p q) = K₀.rvUniformizer
          rw [map_pow]
          change (rv N₀ (z 0)) ^ Nat.gcd p q = K₀.rvUniformizer
          rw [h0]
          exact (mem_example419ResObj_iff (Nat.gcd p q) (gcd_pos hp) _).mp huU
        have hz0 : z 0 ≠ 0 := by
          intro hz
          rw [hz, zero_pow (gcd_pos hp).ne'] at hrvm
          exact K₀.rvUniformizer_ne_zero (hrvm.symm.trans RVOperations.rv_zero)
        obtain ⟨hv1, hgt, hlt⟩ :=
          (Examples.Example322Integrals.mem_gammaGroundGammaRVCodeLift_1
            (example419GammaPiece p q hp hq c d) _).mp huI
        have hz1 : z 1 ≠ 0 := by
          intro hz
          apply hv1
          change Values.vrv (uv 1) = Values.infinity
          have hrv0 : rv N₀ (0 : VF N₀) = 0 := RVOperations.rv_zero
          rw [← h1, hz, hrv0, RVOperations.vrv_zero, Values.infinity_eq_zero]
        have hy_gt :
            (rationalValue K₀ ((c : ℚ) / (p : ℚ))).val < Values.vfValueHom (z 1) := by
          change (rationalValue K₀ ((c : ℚ) / (p : ℚ))).val < Values.vrv (rv N₀ (z 1))
          rw [h1]; exact hgt
        have hy_lt :
            Values.vfValueHom (z 1) < (rationalValue K₀ ((d : ℚ) / (q : ℚ))).val := by
          change Values.vrv (rv N₀ (z 1)) < (rationalValue K₀ ((d : ℚ) / (q : ℚ))).val
          rw [h1]; exact hlt
        exact ⟨hz0, hz1, hrvm, hy_gt, hy_lt⟩)
      bijective := by
        constructor
        · intro a b hab
          have hx : a.val.1 = b.val.1 :=
            congrArg (fun r : (example419TargetVFObj p q hp hq c d).domain => r.val.1) hab
          obtain ⟨ua, hua, hvola⟩ := a.property
          obtain ⟨ub, hub, hvolb⟩ := b.property
          rw [hvol ua] at hvola
          rw [hvol ub] at hvolb
          have hu : a.val.2 = b.val.2 := by
            rw [← hua, ← hub]
            exact hvola.trans (by rw [hx]; exact hvolb.symm)
          exact Subtype.ext (Prod.ext hx hu)
        · intro b
          let zb : Fin 2 → VF N₀ := b.val.1
          obtain ⟨_, hz1, hrvm, hy_gt, hy_lt⟩ :=
            (b.property : zb ∈ example419TargetSet p q c d)
          let u : Fin 2 → CanonicalRV.RVSort N₀ := tupleRV N₀ zb
          have huU : (fun i : Fin 1 => u (Fin.castAdd 1 i)) ∈ U.domain.carrier := by
            rw [mem_example419ResObj_iff (Nat.gcd p q) (gcd_pos hp)]
            change (RVOperations.rvHom (zb 0)) ^ Nat.gcd p q = K₀.rvUniformizer
            rw [← map_pow]
            exact hrvm
          have huI : (fun j : Fin 1 => u (Fin.natAdd 1 j)) ∈ V.domain.carrier := by
            rw [Examples.Example322Integrals.mem_gammaGroundGammaRVCodeLift_1]
            have hv1 : Values.vrv (u 1) ≠ Values.infinity :=
              ne_of_lt ((Examples.Example322Partition.vfValueHom_lt_infinity_iff (zb 1)).mpr hz1)
            exact ⟨hv1, hy_gt, hy_lt⟩
          have hu_mem : u ∈ (U.product V).domain.carrier :=
            (Examples.Example322Integrals.mem_rvProduct_domain_11 (U := U) (V := V) u).mpr
              ⟨huU, huI⟩
          have hlift_mem : (zb, u) ∈ (gammaGroundObjectLift (U.product V)).carrier :=
            ⟨⟨u, hu_mem⟩, rfl, hvol ⟨u, hu_mem⟩⟩
          refine ⟨⟨(zb, u), hlift_mem⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · funext i; exact i.elim0 }
  exact asIso (show gammaGroundObjectLiftFinite (U.product V) ⟶
    example419TargetVFObj p q hp hq c d from f)

/-- Real-Puiseux motivic integral of `𝒳¹` for `f(x, y) = x^p y^q` in `K RV_puR[*] / (P - 1)`:
`∫_puR [𝒳¹] = [{u : u^m = rv(t)}] ⊗ [(c / (m p'), d / (m q'))]`. -/
theorem example419_integral (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    traceVFIntegral M₀ (of (traceVFSemiringClass (example419RealMilnorObj p q hp hq))) =
      Ideal.Quotient.mk (ispIdealM M₀)
        (psiMTensorGroup M₀
          (of (traceRESSemiringClass (example419TraceResObj (Nat.gcd p q) (gcd_pos hp)))
            ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
            of (traceGammaSemiringClass (example419TraceGammaObj p q hp hq c d)))) := by
  let U := example419ResObj (Nat.gcd p q) (gcd_pos hp)
  let Vcode := gammaGroundGammaRVCodeLift (example419GammaPiece p q hp hq c d)
  let hisoVF := example419LiftIsoTarget p q hp hq c d ≪≫
    (example419VFIso p q hp hq c d hcd).symm
  have hX : of (traceVFSemiringClass (example419RealMilnorObj p q hp hq)) =
      of (traceVFSemiringClass
        (M₀.vfTraceObj (gammaGroundObjectLiftFinite (U.obj.product Vcode)))) := by
    have h := congrArg (vfTraceRingHom M₀)
      (congrArg of (gammaGroundVFSemiringClass_iso hisoVF.symm))
    rw [vfTraceRingHom_of, vfTraceRingHom_of, vfTraceHom_class, vfTraceHom_class] at h
    exact h
  rw [hX, traceVFIntegral_lift_class, psiMTensorGroup_tmul_of,
    example419TraceResObj, example419TraceGammaObj, psiMTensor_objects]
  have hisoRV : U.obj.product Vcode ≅
      U.obj.product (example419GammaObj p q hp hq c d).rvLift :=
    gammaGroundRVProductIso (Iso.refl _)
      (asIso (show Vcode ⟶ (example419GammaObj p q hp hq c d).rvLift from
        gammaGroundGammaSingleLiftBijection (example419GammaPiece p q hp hq c d)))
  have hrv := congrArg (rvTraceRingHom M₀)
    (congrArg of (gammaGroundRVSemiringClass_iso hisoRV))
  rw [rvTraceRingHom_of, rvTraceRingHom_of, rvTraceHom_class, rvTraceHom_class] at hrv
  exact congrArg (Ideal.Quotient.mk (ispIdealM M₀)) hrv

/-! ### Part 8 · `χ_b`, `χ_g` of the open interval and `Θ_puR` on `{u^m = rv(t)}` -/

/-- The bounded o-minimal Euler characteristic of `(c/(mp'), d/(mq'))` is `-1`. -/
theorem example419_chiBM (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    chiBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (of (traceGammaSemiringClass (example419TraceGammaObj p q hp hq c d))) = -1 := by
  rw [example419TraceGammaObj, Examples.Example322Integrals.chiBM_traceObj,
    example419GammaObj, Examples.Example322Integrals.chiB_single_piece_eq_integrateAll]
  rw [GammaIteratedIntegral.integrateAll_unary_from_euler _ _ _ _ _ _ _ _
    (EulerFunction.openInterval EulerKind.bounded
      (GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))))
      (GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ)))))]
  · rw [EulerFunction.totalEuler_openInterval]
    have hlt : GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))) <
        GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ))) :=
      (rationalValue_lt_iff _ _).mpr (c_div_p_lt_d_div_q hp hq hcd)
    exact ite_eq_left hlt
  · intro γ
    rw [EulerFunction.openInterval_eval]
    change (if ![γ] ∈ (example419GammaPiece p q hp hq c d).carrier then (1 : ℤ) else 0) =
      if GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))) <
          GammaDefinableEuler.toPaperGamma γ ∧
        GammaDefinableEuler.toPaperGamma γ <
          GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ)))
      then 1 else 0
    have hiff : ![γ] ∈ (example419GammaPiece p q hp hq c d).carrier ↔
        GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))) <
          GammaDefinableEuler.toPaperGamma γ ∧
        GammaDefinableEuler.toPaperGamma γ <
          GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ))) := Iff.rfl
    simp only [hiff]

/-- The geometric o-minimal Euler characteristic of `(c/(mp'), d/(mq'))` is `-1`. -/
theorem example419_chiGM (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    chiGM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (of (traceGammaSemiringClass (example419TraceGammaObj p q hp hq c d))) = -1 := by
  rw [example419TraceGammaObj, chiGM_traceObj,
    example419GammaObj, chiG_single_piece_eq_integrateAll]
  rw [GammaIteratedIntegral.integrateAll_unary_from_euler _ _ _ _ _ _ _ _
    (EulerFunction.openInterval EulerKind.geometric
      (GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))))
      (GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ)))))]
  · rw [EulerFunction.totalEuler_openInterval]
    have hlt : GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))) <
        GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ))) :=
      (rationalValue_lt_iff _ _).mpr (c_div_p_lt_d_div_q hp hq hcd)
    exact ite_eq_left hlt
  · intro γ
    rw [EulerFunction.openInterval_eval]
    change (if ![γ] ∈ (example419GammaPiece p q hp hq c d).carrier then (1 : ℤ) else 0) =
      if GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))) <
          GammaDefinableEuler.toPaperGamma γ ∧
        GammaDefinableEuler.toPaperGamma γ <
          GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ)))
      then 1 else 0
    have hiff : ![γ] ∈ (example419GammaPiece p q hp hq c d).carrier ↔
        GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((c : ℚ) / (p : ℚ))) <
          GammaDefinableEuler.toPaperGamma γ ∧
        GammaDefinableEuler.toPaperGamma γ <
          GammaDefinableEuler.toPaperGamma (rationalValue K₀ ((d : ℚ) / (q : ℚ))) := Iff.rfl
    simp only [hiff]

/-- Real algebraic set `𝔾_m = {x ∈ ℝ | x ≠ 0}`. -/
def example419TorusSet : Set (Fin 1 → ℝ) :=
  {x | x 0 ≠ 0}

theorem example419TorusSet_isAlgConstructible :
    RealConstructible.IsAlgConstructible example419TorusSet := by
  have heq : example419TorusSet =
      RealConstructible.basicCell (∅ : Finset (MvPolynomial (Fin 1) ℝ)) (MvPolynomial.X 0) := by
    ext x
    simp [example419TorusSet, RealConstructible.basicCell]
  rw [heq]
  exact RealConstructible.isAlgConstructible_basicCell _ _

/-- The class `[𝔾_m]` in `K RVar` as `realConstructibleClass` of `{x ∈ ℝ | x ≠ 0}`. -/
def example419TorusClass : KRVar :=
  realConstructibleClass example419TorusSet example419TorusSet_isAlgConstructible

theorem example419TorusClass_eq_krVarTorusClass :
    example419TorusClass = krVarTorusClass :=
  krVarTorusClass_eq.2.2.symm

/-- Real algebraic set `{x ∈ ℝ | x^m = 1}` in `ℝ¹`. -/
def example419RootsSet (m : ℕ) : Set (Fin 1 → ℝ) :=
  {x | (x 0) ^ m = 1}

theorem example419RootsSet_eq_basicCell (m : ℕ) :
    example419RootsSet m =
      RealConstructible.basicCell
        ({MvPolynomial.X 0 ^ m - 1} : Finset (MvPolynomial (Fin 1) ℝ)) 1 := by
  ext x
  simp only [example419RootsSet, RealConstructible.basicCell, Set.mem_ofPred_eq,
    Finset.mem_singleton, forall_eq, RingHom.map_sub, RingHom.map_pow, MvPolynomial.eval_X,
    RingHom.map_one, sub_eq_zero, ne_eq, one_ne_zero, not_false_eq_true, and_true]

theorem example419RootsSet_isAlgConstructible (m : ℕ) :
    RealConstructible.IsAlgConstructible (example419RootsSet m) := by
  rw [example419RootsSet_eq_basicCell]
  exact RealConstructible.isAlgConstructible_basicCell _ _

/-- The class `[{x^m = 1}]` in `K RVar` as `realConstructibleClass` of `{x ∈ ℝ | x^m = 1}`. -/
def example419RootsClass (m : ℕ) : KRVar :=
  realConstructibleClass (example419RootsSet m) (example419RootsSet_isAlgConstructible m)

/-- `example419ResObj m hm` lies inside the value-line frame `valueLineProductSet K₀ m ![1]`. -/
theorem example419ResObj_subset_frame (m : ℕ) (hm : 0 < m) :
    (example419ResObj m hm).obj.domain.carrier ⊆ valueLineProductSet K₀ ⟨m, hm⟩ ![1] := by
  intro u hu j
  let u' : Fin 1 → CanonicalRV.RVSort N₀ := u
  let j' : Fin 1 := j
  have hj : j' = (0 : Fin 1) := Fin.fin_one_eq_zero j'
  change u' j' = 0 ∨ Values.vrv (u' j') = (rationalValue K₀ ((![1] j' : ℤ) / (m : ℕ))).val
  rw [hj]
  right
  have hmEq : (u' 0) ^ m = K₀.rvUniformizer := (mem_example419ResObj_iff m hm u').mp hu
  have hv : Values.vrv (u' 0) = (rationalValue K₀ (1 / (m : ℚ))).val :=
    (vrv_pow_eq_tGamma_iff hm (u' 0)).mp (by rw [hmEq, K₀.vrv_rvUniformizer])
  rw [hv]
  exact congrArg (fun q => (rationalValue K₀ q).val) (by simp)

/-- The real Kummer-coordinate image of `{u^m = rv(t)}` is `{x ∈ ℝ | x^m = 1}`. -/
theorem kummerCoordRealImage_example419ResObj (m : ℕ) (hm : 0 < m) :
    kummerCoordRealImage ⟨m, hm⟩ ![1] (example419ResObj m hm).obj.domain.carrier =
      example419RootsSet m := by
  ext x
  rw [mem_kummerCoordRealImage_iff, mem_example419ResObj_iff m hm]
  change ((realPosKummerRoot ⟨m, hm⟩).val ^ (1 : ℤ) *
      residueRV (ambientRealResidueHom A₀ (x 0))) ^ m = K₀.rvUniformizer ↔ (x 0) ^ m = 1
  have hrm : (realPosKummerRoot ⟨m, hm⟩).val ^ m = K₀.rvUniformizer :=
    (realPosKummerRoot ⟨m, hm⟩).property
  rw [zpow_one, mul_pow, hrm, ← Kummer.residueRV_pow, ← RingHom.map_pow]
  constructor
  · intro h
    have h1 : residueRV (ambientRealResidueHom A₀ ((x 0) ^ m)) =
        residueRV (ambientRealResidueHom A₀ 1) := by
      rw [RingHom.map_one, residueRV_one]
      exact mul_left_cancel₀ K₀.rvUniformizer_ne_zero (h.trans (mul_one _).symm)
    exact (ambientRealResidueHom A₀).injective (residueRV_injective h1)
  · intro h
    rw [h, RingHom.map_one, residueRV_one, mul_one]

/-- `ThetaPuR` evaluates `[{u^m = rv(t)}]` to `[{x^m = 1}]` in `K RVar`. -/
theorem ThetaPuR_example419TraceResObj (m : ℕ) (hm : 0 < m) :
    ThetaPuR (resTraceToReducedRESTrace M₀
        (of (traceRESSemiringClass (example419TraceResObj m hm)))) =
      example419RootsClass m := by
  rw [example419TraceResObj,
    (ThetaPuR_frame (example419ResObj m hm) ⟨m, hm⟩ ![1]
      (example419ResObj_subset_frame m hm)).2]
  exact realConstructibleClass_congr _ (example419RootsSet_isAlgConstructible m)
    (kummerCoordRealImage_example419ResObj m hm)

/-! ### Part 9 · Bounded and geometric real-Puiseux volumes of `𝒳¹` -/

/-- **Example 4.19 (bounded real-Puiseux motivic volume)**:
for `f(x, y) = x^p y^q` (`p, q ≥ 1`) on `𝔸²` at the origin, the bounded real-Puiseux volume of
the real nonarchimedean Milnor fiber `𝒳¹` equals `-[𝔾_m] · [{x^m = 1}]` in `K RVar`, where
`m = gcd(p, q)` and `[𝔾_m]`, `[{x^m = 1}]` are the classes of `{x ≠ 0}` and `{x^m = 1}` via
`realConstructibleClass`. -/
theorem example_4_19_volume_bounded (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    VolPuR (of (traceVFSemiringClass (example419RealMilnorObj p q hp hq))) =
      -(example419TorusClass * example419RootsClass (Nat.gcd p q)) := by
  obtain ⟨c, d, hcd⟩ := exists_bezout p q hp
  change ThetaPuR
      (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀ (of (traceVFSemiringClass (example419RealMilnorObj p q hp hq))))) = _
  rw [example419_integral p q hp hq c d hcd,
    retractionBM_psiMTensorGroup_objects M₀
      closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma,
    example419_chiBM p q hp hq c d hcd,
    Int.cast_neg, Int.cast_one, pow_one, map_mul, map_mul, map_neg, map_one,
    Examples.Example322.ThetaPuR_reducedRESTraceTorusClass,
    ThetaPuR_example419TraceResObj (Nat.gcd p q) (gcd_pos hp),
    example419TorusClass_eq_krVarTorusClass]
  change -1 * example419RootsClass (Nat.gcd p q) * krVarTorusClass =
    -(krVarTorusClass * example419RootsClass (Nat.gcd p q))
  ring

/-- **Example 4.19 (geometric real-Puiseux motivic volume)**:
for `f(x, y) = x^p y^q` (`p, q ≥ 1`) on `𝔸²` at the origin, the geometric real-Puiseux
volume of the real nonarchimedean Milnor fiber `𝒳¹` equals
`-[𝔾_m] · [{x^m = 1}] · [𝔸]^{-2}` in `K RVar[[𝔸]^{-1}]`, where `m = gcd(p, q)`. -/
theorem example_4_19_volume_geometric (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    VolPuRG (of (traceVFSemiringClass (example419RealMilnorObj p q hp hq))) =
      -(algebraMap KRVar KRVarAffineLoc example419TorusClass *
          algebraMap KRVar KRVarAffineLoc (example419RootsClass (Nat.gcd p q))) *
        krVarAffineInv ^ 2 := by
  obtain ⟨c, d, hcd⟩ := exists_bezout p q hp
  change ThetaPuRAffineLoc
      (retractionGM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀ (of (traceVFSemiringClass (example419RealMilnorObj p q hp hq))))) = _
  rw [example419_integral p q hp hq c d hcd,
    retractionGM_psiMTensorGroup_objects M₀
      closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma,
    example419_chiGM p q hp hq c d hcd,
    Int.cast_neg, Int.cast_one, pow_one, map_mul, map_mul, map_mul, map_neg, map_one, map_pow,
    ThetaPuRAffineLoc_inv]
  have halg : ∀ x : ReducedRESTraceRing M₀,
      ThetaPuRAffineLoc (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀) x) =
        algebraMap KRVar KRVarAffineLoc (ThetaPuR x) := fun x =>
    ThetaPuRAffineLocAmbient_algebraMap A₀ x
  change -1 *
      ThetaPuRAffineLoc (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀)
        (resTraceToReducedRESTrace M₀
          (of (traceRESSemiringClass (example419TraceResObj (Nat.gcd p q) (gcd_pos hp)))))) *
      ThetaPuRAffineLoc (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀)
        (reducedRESTraceTorusClass M₀)) *
      krVarAffineInv ^ (1 + 1) = _
  rw [halg, halg, ThetaPuR_example419TraceResObj (Nat.gcd p q) (gcd_pos hp),
    Examples.Example322.ThetaPuR_reducedRESTraceTorusClass,
    example419TorusClass_eq_krVarTorusClass]
  change -1 * algebraMap KRVar KRVarAffineLoc (example419RootsClass (Nat.gcd p q)) *
      algebraMap KRVar KRVarAffineLoc krVarTorusClass * krVarAffineInv ^ 2 =
    -(algebraMap KRVar KRVarAffineLoc krVarTorusClass *
      algebraMap KRVar KRVarAffineLoc (example419RootsClass (Nat.gcd p q))) * krVarAffineInv ^ 2
  ring

end MotivicMilnor.Section4
