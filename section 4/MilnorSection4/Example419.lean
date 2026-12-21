import MilnorSection4.TConvexIntegral
import MilnorSection4.Example419Puiseux

/-!
# Section 4 · Example 4.19 (T-convex integral and Euler characteristics for `f(x, y) = x^p y^q`)

Formalization of the T-convex side of Example 4.19 over `puR = ℝ⟨⟨t⟩⟩` (with all
parameters allowed) for `f(x, y) = x^p y^q` (`p, q ≥ 1`), where `m = gcd(p, q)`,
`p' = p / m`, `q' = q / m`, and `c, d ∈ ℤ` satisfy `p' d - q' c = 1`:

* the real nonarchimedean Milnor fiber
  `𝒳¹_T = {(x, y) ∈ puR² | x, y ∈ 𝓜, rv(x^p y^q) = rv(t)}` as a `TVF_*` object
  (`example419TVFObj p q`);
* the target set
  `{(u, w) ∈ (puR^×)² | rv(u^m) = rv(t), c / (m p') < v(w) < d / (m q')}`
  as a `TVF_*` object (`example419TTargetVFObj p q hp hq c d`) and the definable bijection from
  `𝒳¹_T` onto it given by `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)` with inverse
  `(u, w) ↦ (u^d w^{-q'}, u^{-c} w^{p'})`;
* the residue object `U_T = {u ∈ RV(puR) | u^m = rv(t)}` in `TRES[1]` (`example419TRESObj m hm`),
  consisting of `m' = if Even m then 2 else 1` points, with `forgetDegreeRingHom [U_T] = m'`;
* the signed-value preimage `I_T` of `(c / (m p'), d / (m q'))` in `TΓ[1]`
  (`example419TGammaSet p q hp hq c d`), consisting of two sign copies of a bounded open interval
  in the signed value group; decomposing a positive ray into a translated ray, a point, and an open
  interval gives `[I_T] = -2 · [{1}]` in `K TΓ[*]`, hence `χ_b(I_T) = -2` and `χ_g(I_T) = -2`;
* the T-convex integral formula `ringIntegralT I [𝒳¹_T] = Ψ^T([U_T] ⊗ [I_T]) mod (P - 1)`
  (`example419_ringIntegralT`);
* the main theorem `example_4_19`: for every `I : RealPuiseuxIntegrationAndEulerData`,
  `T : RealPuiseuxTGammaAndPsiData`, and `eK : KTRES ≃+* ℤ`,
  `eK (chiTb I T (kTVFClass (example419TVFObj p q))) = 2 * m'` and
  `eK (chiTg I T (kTVFClass (example419TVFObj p q))) = 2 * m'`,
  where `m' = if Even (Nat.gcd p q) then 2 else 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

open FirstOrder
open DiamondIntegral.Section5
open GeneralizedEuler.Section2
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open GeneralizedEuler.Section4
open GeneralizedEuler.Section5
open MotivicMilnor.Section3
open scoped TensorProduct

namespace MotivicMilnor.Section4

namespace Example419

private abbrev PuiSort := CanonicalSort realPuiseuxValuationRing
private abbrev MOrd := realPuiseuxTCVFStructure
private abbrev SOrd := realPuiseuxOrdFullBase
private abbrev puRUniformizer : RealPuiseux := puiseuxRoot (k := ℝ) 1

/-! ### Part 1 · Term and formula helpers in `realPuiseuxTCVFStructure` -/

private def ordVfZero {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.zero) (fun i => i.elim0)

private def ordVfOne {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.one) (fun i => i.elim0)

private def ordVfInv {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.inv) (expandHomogeneousArgs ![u])

private def ordVfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.sub) (expandHomogeneousArgs ![u, w])

private def ordVfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  ordVfSub u (ordVfSub ordVfZero w)

private def ordVfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.mul) (expandHomogeneousArgs ![u, w])

private def ordVfPow {Var : TCsort → Type*} :
    ℕ → SortedTerm orderedFieldLanguage ℚ Var .vf →
      SortedTerm orderedFieldLanguage ℚ Var .vf
  | 0, _ => ordVfOne
  | n + 1, u => ordVfMul (ordVfPow n u) u

private def ordVfZPow {Var : TCsort → Type*} :
    ℤ → SortedTerm orderedFieldLanguage ℚ Var .vf →
      SortedTerm orderedFieldLanguage ℚ Var .vf
  | Int.ofNat n, u => ordVfPow n u
  | Int.negSucc n, u => ordVfInv (ordVfPow (n + 1) u)

private def pairRVArgs {Z : TCsort → Type*} (x y : Z .rv) : SortedArgs Z [.rv, .rv]
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

private def ordRvOne {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvOne (fun i => i.elim0)

private def ordRvMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvMul (pairRVArgs u w)

private def ordRvPow {Var : TCsort → Type*} :
    ℕ → SortedTerm orderedFieldLanguage ℚ Var .rv →
      SortedTerm orderedFieldLanguage ℚ Var .rv
  | 0, _ => ordRvOne
  | n + 1, u => ordRvMul (ordRvPow n u) u

private def ordRvOf {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rv (expandHomogeneousArgs ![u])

private def ordNot {Var : TCsort → Type*}
    (φ : SortedFormula orderedFieldLanguage ℚ Var) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  φ.imp .falsum

private def ordAnd {Var : TCsort → Type*}
    (φ ψ : SortedFormula orderedFieldLanguage ℚ Var) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  ordNot (φ.imp (ordNot ψ))

private theorem realize_ordVfZero {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (ordVfZero (Var := Var)).realize MOrd v = (0 : RealPuiseux) := rfl

private theorem realize_ordVfOne {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (ordVfOne (Var := Var)).realize MOrd v = (1 : RealPuiseux) := rfl

private theorem realize_ordVfInv {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfInv u).realize MOrd v = (u.realize MOrd v)⁻¹ := rfl

private theorem realize_ordVfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfSub u w).realize MOrd v = u.realize MOrd v - w.realize MOrd v := rfl

private theorem realize_ordVfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfAdd u w).realize MOrd v = u.realize MOrd v + w.realize MOrd v := by
  rw [ordVfAdd, realize_ordVfSub, realize_ordVfSub, realize_ordVfZero]
  ring

private theorem realize_ordVfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfMul u w).realize MOrd v = u.realize MOrd v * w.realize MOrd v := rfl

private theorem realize_ordVfPow {Var : TCsort → Type*} (n : ℕ)
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfPow n u).realize MOrd v = (u.realize MOrd v) ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    rw [ordVfPow, realize_ordVfMul, ih, pow_succ]

private theorem realize_ordVfZPow {Var : TCsort → Type*} (k : ℤ)
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfZPow k u).realize MOrd v = (u.realize MOrd v) ^ k := by
  cases k with
  | ofNat n =>
    simp only [ordVfZPow, Int.ofNat_eq_natCast, zpow_natCast]
    exact realize_ordVfPow n u v
  | negSucc n =>
    simp only [ordVfZPow, zpow_negSucc]
    rw [realize_ordVfInv, realize_ordVfPow (n + 1) u v]

private theorem realize_ordRvOne {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (ordRvOne (Var := Var)).realize MOrd v = (1 : RealPuiseuxRV0) := rfl

private theorem realize_ordRvMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s) :
    (ordRvMul u w).realize MOrd v = u.realize MOrd v * w.realize MOrd v := rfl

private theorem rv0_pow_zero (u : RealPuiseuxRV0) : u ^ 0 = 1 := by
  cases u using WithZero.recZeroCoe with
  | zero => rfl
  | coe a => exact congrArg WithZero.coe (pow_zero a)

private theorem rv0_zero_pow {n : ℕ} (hn : n ≠ 0) : (0 : RealPuiseuxRV0) ^ n = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k => rfl

private theorem rv0_pow_succ (u : RealPuiseuxRV0) (n : ℕ) : u ^ (n + 1) = u ^ n * u := by
  cases u using WithZero.recZeroCoe with
  | zero => cases n <;> rfl
  | coe a =>
    change WithZero.coe (a ^ (n + 1)) = WithZero.coe (a ^ n) * WithZero.coe a
    rw [pow_succ, WithZero.coe_mul]

private theorem rv_pow_realPuiseux (x : RealPuiseux) (n : ℕ) :
    rv realPuiseuxValuationRing (x ^ n) = (rv realPuiseuxValuationRing x) ^ n := by
  induction n with
  | zero => rw [pow_zero, rv0_pow_zero, map_one]
  | succ n ih => rw [pow_succ, map_mul, ih, rv0_pow_succ]

private theorem realPuiseuxRV0Equiv_pow (u : RealPuiseuxRV0) (n : ℕ) :
    realPuiseuxRV0Equiv (u ^ n) = (realPuiseuxRV0Equiv u) ^ n := by
  induction n with
  | zero => rw [rv0_pow_zero, map_one, pow_zero]
  | succ n ih => rw [rv0_pow_succ, map_mul, ih, pow_succ]

private theorem realize_ordRvPow {Var : TCsort → Type*} (n : ℕ)
    (u : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s) :
    (ordRvPow n u).realize MOrd v = (u.realize MOrd v) ^ n := by
  induction n with
  | zero => exact (rv0_pow_zero _).symm
  | succ n ih =>
    rw [ordRvPow, realize_ordRvMul, ih, rv0_pow_succ]

private theorem realize_ordRvOf {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordRvOf u).realize MOrd v = rv realPuiseuxValuationRing (u.realize MOrd v) := rfl

private theorem realize_ordNot {Var : TCsort → Type*}
    (φ : SortedFormula orderedFieldLanguage ℚ Var) (v : ∀ s, Var s → PuiSort s) :
    (ordNot φ).realize MOrd v ↔ ¬ φ.realize MOrd v := Iff.rfl

private theorem realize_ordAnd {Var : TCsort → Type*}
    (φ ψ : SortedFormula orderedFieldLanguage ℚ Var) (v : ∀ s, Var s → PuiSort s) :
    (ordAnd φ ψ).realize MOrd v ↔ φ.realize MOrd v ∧ ψ.realize MOrd v := by
  simp only [ordAnd, realize_ordNot, SortedFormula.realize]
  tauto

/-! ### Part 2 · Order and valuation arithmetic in `RealPuiseux` and `RealPuiseuxGamma` -/

private theorem hahn_ne_zero {x : RealPuiseux} (hx : x ≠ 0) : (x : HahnSeries ℚ ℝ) ≠ 0 :=
  fun h => hx (Subtype.ext h)

private theorem order_mul_realPuiseux {x y : RealPuiseux} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x * y : RealPuiseux) : HahnSeries ℚ ℝ).order =
      (x : HahnSeries ℚ ℝ).order + (y : HahnSeries ℚ ℝ).order := by
  rw [Subfield.coe_mul]
  exact HahnSeries.order_mul (hahn_ne_zero hx) (hahn_ne_zero hy)

private theorem order_one_realPuiseux :
    ((1 : RealPuiseux) : HahnSeries ℚ ℝ).order = 0 := by
  rw [Subfield.coe_one, HahnSeries.order_one]

private theorem order_pow_realPuiseux {x : RealPuiseux} (hx : x ≠ 0) (n : ℕ) :
    ((x ^ n : RealPuiseux) : HahnSeries ℚ ℝ).order =
      (n : ℚ) * (x : HahnSeries ℚ ℝ).order := by
  induction n with
  | zero =>
    rw [pow_zero, order_one_realPuiseux, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, order_mul_realPuiseux (pow_ne_zero n hx) hx, ih, Nat.cast_succ]
    ring

private theorem order_inv_realPuiseux {x : RealPuiseux} (hx : x ≠ 0) :
    ((x⁻¹ : RealPuiseux) : HahnSeries ℚ ℝ).order = -((x : HahnSeries ℚ ℝ).order) := by
  have h := order_mul_realPuiseux hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one_realPuiseux] at h
  linarith

private theorem order_zpow_realPuiseux {x : RealPuiseux} (hx : x ≠ 0) (k : ℤ) :
    ((x ^ k : RealPuiseux) : HahnSeries ℚ ℝ).order =
      (k : ℚ) * (x : HahnSeries ℚ ℝ).order := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact order_pow_realPuiseux hx n
  | negSucc n =>
    simp only [zpow_negSucc, Int.cast_negSucc]
    rw [order_inv_realPuiseux (pow_ne_zero (n + 1) hx), order_pow_realPuiseux hx (n + 1)]
    push_cast
    ring

private theorem puRUniformizer_eq_monomial : puRUniformizer = puiseuxMonomial 1 1 := by
  apply Subtype.ext
  rw [puRUniformizer, puiseuxRoot_coe, puiseuxMonomial_coe]
  simp

private theorem puRUniformizer_ne_zero : puRUniformizer ≠ 0 :=
  puiseuxRoot_ne_zero 1

private theorem order_puiseuxMonomial_one (r : ℚ) :
    ((puiseuxMonomial r 1 : RealPuiseux) : HahnSeries ℚ ℝ).order = r := by
  rw [puiseuxMonomial_coe, HahnSeries.order_single one_ne_zero]

private theorem orderTop_puiseuxMonomial_one (r : ℚ) :
    ((puiseuxMonomial r 1 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop = (r : WithTop ℚ) := by
  rw [puiseuxMonomial_coe, HahnSeries.orderTop_single one_ne_zero]

private theorem leadingCoeff_puiseuxMonomial_one (r : ℚ) :
    ((puiseuxMonomial r 1 : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff = 1 := by
  rw [puiseuxMonomial_coe, HahnSeries.leadingCoeff_of_single]

private theorem puiseuxMonomial_one_ne_zero (r : ℚ) : puiseuxMonomial r (1 : ℝ) ≠ 0 :=
  OrderedPuiseux.puiseuxMonomial_ne_zero one_ne_zero

private theorem rv_ne_zero_of_ne_zero {x : RealPuiseux} (hx : x ≠ 0) :
    rv realPuiseuxValuationRing x ≠ 0 := by
  have h : rv realPuiseuxValuationRing ((Units.mk0 x hx : RealPuiseuxˣ) : RealPuiseux) =
      WithZero.coe (rvUnit realPuiseuxValuationRing (Units.mk0 x hx)) :=
    rv_coe_unit realPuiseuxValuationRing (Units.mk0 x hx)
  change rv realPuiseuxValuationRing ((Units.mk0 x hx : RealPuiseuxˣ) : RealPuiseux) ≠ 0
  rw [h]
  exact WithZero.coe_ne_zero

private theorem valuation_lt_iff_order_gt {x y : RealPuiseux} (hx : x ≠ 0) (hy : y ≠ 0) :
    realPuiseuxValuationRing.valuation x < realPuiseuxValuationRing.valuation y ↔
      (y : HahnSeries ℚ ℝ).order < (x : HahnSeries ℚ ℝ).order := by
  rw [realPuiseuxValuationRing_valuation_lt_iff,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hx),
    ← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hy),
    WithTop.coe_lt_coe]

private theorem mem_nonunits_iff_order_pos {x : RealPuiseux} (hx : x ≠ 0) :
    x ∈ realPuiseuxValuationRing.nonunits ↔ 0 < (x : HahnSeries ℚ ℝ).order := by
  rw [mem_realPuiseuxValuationRing_nonunits_iff,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hx),
    show (0 : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) from rfl, WithTop.coe_lt_coe]

private theorem valuation_div_lt_one_iff {x y : RealPuiseux} (hy : y ≠ 0) :
    realPuiseuxValuationRing.valuation x < realPuiseuxValuationRing.valuation y ↔
      x * y⁻¹ ∈ realPuiseuxValuationRing.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_mul, map_inv₀]
  have hypos : (0 : realPuiseuxValuationRing.ValueGroup) < realPuiseuxValuationRing.valuation y :=
    zero_lt_iff.mpr ((map_ne_zero _).mpr hy)
  constructor
  · intro h
    calc
      realPuiseuxValuationRing.valuation x * (realPuiseuxValuationRing.valuation y)⁻¹
          < realPuiseuxValuationRing.valuation y * (realPuiseuxValuationRing.valuation y)⁻¹ :=
        mul_lt_mul_of_pos_right h (inv_pos.mpr hypos)
      _ = 1 := mul_inv_cancel₀ hypos.ne'
  · intro h
    calc
      realPuiseuxValuationRing.valuation x
          = (realPuiseuxValuationRing.valuation x * (realPuiseuxValuationRing.valuation y)⁻¹) *
              realPuiseuxValuationRing.valuation y := by
            rw [mul_assoc, inv_mul_cancel₀ hypos.ne', mul_one]
      _ < 1 * realPuiseuxValuationRing.valuation y := mul_lt_mul_of_pos_right h hypos
      _ = realPuiseuxValuationRing.valuation y := one_mul _

private theorem rv_eq_rv_uniformizer_order {x : RealPuiseux}
    (h : rv realPuiseuxValuationRing x = rv realPuiseuxValuationRing puRUniformizer) :
    x ≠ 0 ∧ (x : HahnSeries ℚ ℝ).order = 1 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact rv_ne_zero_of_ne_zero puRUniformizer_ne_zero h.symm
  refine ⟨hx0, ?_⟩
  have heq := congrArg realPuiseuxRV0Equiv h
  rw [realPuiseuxRV0Equiv_rv_ne_zero hx0,
    realPuiseuxRV0Equiv_rv_ne_zero puRUniformizer_ne_zero] at heq
  have heq' : realPuiseuxLeadingTerm (Units.mk0 x hx0) =
      realPuiseuxLeadingTerm (Units.mk0 puRUniformizer puRUniformizer_ne_zero) :=
    WithZero.coe_injective heq
  have hord := congrArg (fun p : Multiplicative ℚ × ℝˣ => p.1.toAdd) heq'
  change (x : HahnSeries ℚ ℝ).order = (puRUniformizer : HahnSeries ℚ ℝ).order at hord
  rw [hord, puRUniformizer_eq_monomial, order_puiseuxMonomial_one]

/-- Real exponential coordinate `γ ↦ sgn · e^{-q} ∈ ℝˣ` of `RealPuiseuxGamma`. -/
private def gammaExp (g : RealPuiseuxGamma) : ℝ :=
  ((realPuiseuxGammaEquivSignedExp g : ℝˣ) : ℝ)

private theorem gammaExp_ne_zero (g : RealPuiseuxGamma) : gammaExp g ≠ 0 :=
  (realPuiseuxGammaEquivSignedExp g : ℝˣ).ne_zero

private theorem gammaExp_one : gammaExp 1 = 1 := by
  simp [gammaExp]

private theorem gammaExp_mul (a b : RealPuiseuxGamma) :
    gammaExp (a * b) = gammaExp a * gammaExp b := by
  simp [gammaExp]

private theorem gammaExp_inv (a : RealPuiseuxGamma) :
    gammaExp a⁻¹ = (gammaExp a)⁻¹ := by
  simp [gammaExp]

private theorem gammaExp_injective : Function.Injective gammaExp := by
  intro a b h
  apply realPuiseuxGammaEquivSignedExp.injective
  apply Subtype.ext
  exact Units.ext h

private theorem gammaExp_lt_iff (a b : RealPuiseuxGamma) :
    letI := realPuiseuxGammaLinearOrder
    a < b ↔ gammaExp a < gammaExp b :=
  realPuiseuxGammaEquivSignedExp_lt_iff a b

/-- Positive endpoint `signedVal(t^r)` in `RealPuiseuxGamma` for `r : ℚ`. -/
private def gammaEndpoint (r : ℚ) : RealPuiseuxGamma :=
  realPuiseuxSignedVal (Units.mk0 (puiseuxMonomial r (1 : ℝ)) (puiseuxMonomial_one_ne_zero r))

private theorem gammaExp_signedVal_monomial (r : ℚ) :
    gammaExp (gammaEndpoint r) = Real.exp (-(r : ℝ)) := by
  rw [gammaEndpoint, gammaExp, realPuiseuxGammaEquivSignedExp_signedVal]
  change ((SignType.sign
        ((puiseuxMonomial r 1 : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff : ℤ) : ℝ) *
      Real.exp (-(((puiseuxMonomial r 1 : RealPuiseux) : HahnSeries ℚ ℝ).order : ℝ)) = _
  rw [leadingCoeff_puiseuxMonomial_one, order_puiseuxMonomial_one, sign_one]
  simp

private theorem abs_gammaExp_signedVal_mk0 {x : RealPuiseux} (hx : x ≠ 0) :
    |gammaExp (realPuiseuxSignedVal (Units.mk0 x hx))| =
      Real.exp (-((x : HahnSeries ℚ ℝ).order : ℝ)) := by
  rw [gammaExp, realPuiseuxGammaEquivSignedExp_signedVal, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  change |((SignType.sign (x : HahnSeries ℚ ℝ).leadingCoeff : ℤ) : ℝ)| *
      Real.exp (-((x : HahnSeries ℚ ℝ).order : ℝ)) = _
  have hlc : (x : HahnSeries ℚ ℝ).leadingCoeff ≠ 0 :=
    HahnSeries.leadingCoeff_ne_zero.mpr (hahn_ne_zero hx)
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · rw [sign_eq_neg_one_iff.mpr hneg]; simp
  · rw [sign_eq_one_iff.mpr hpos]; simp

private theorem gammaExp_signedVal_neg_one :
    gammaExp (realPuiseuxSignedVal (-1)) = -1 := by
  rw [gammaExp, realPuiseuxGammaEquivSignedExp_signedVal]
  have hcoe : ((-1 : RealPuiseuxˣ).val : HahnSeries ℚ ℝ) = (-1 : HahnSeries ℚ ℝ) := by
    change ((-1 : RealPuiseux) : HahnSeries ℚ ℝ) = _
    rw [Subfield.coe_neg, Subfield.coe_one]
  rw [hcoe, HahnSeries.leadingCoeff_neg, HahnSeries.leadingCoeff_one,
    HahnSeries.order_neg, HahnSeries.order_one]
  have hs : SignType.sign (-1 : ℝ) = -1 := sign_eq_neg_one_iff.mpr (by norm_num)
  rw [hs]
  simp

private theorem realPuiseuxVrvLabel_surj (g : RealPuiseuxGamma) :
    ∃ t : RealPuiseuxRV0, t ≠ 0 ∧ realPuiseuxVrvLabel t = g := by
  obtain ⟨t, ht, hlab⟩ := signedLabel_rep realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex (realPuiseuxGammaEquivSignedValueGroup g)
  refine ⟨t, ht, ?_⟩
  change realPuiseuxGammaEquivSignedValueGroup.symm (realPuiseuxSignedLabel t) = g
  have hlab' : realPuiseuxSignedLabel t = realPuiseuxGammaEquivSignedValueGroup g := hlab
  rw [hlab', MulEquiv.symm_apply_apply]

private theorem realPuiseuxVrvLabel_eq_iff (t u : RealPuiseuxRV0) :
    realPuiseuxVrvLabel t = realPuiseuxVrvLabel u ↔
      realPuiseuxSignedLabel t = realPuiseuxSignedLabel u :=
  realPuiseuxGammaEquivSignedValueGroup.symm.injective.eq_iff

private theorem realPuiseuxVrvLabel_rv {x : RealPuiseux} (hx : x ≠ 0) :
    realPuiseuxVrvLabel (rv realPuiseuxValuationRing x) =
      realPuiseuxSignedVal (Units.mk0 x hx) := by
  apply realPuiseuxGammaEquivSignedValueGroup.injective
  change realPuiseuxGammaEquivSignedValueGroup
      (realPuiseuxGammaEquivSignedValueGroup.symm
        (realPuiseuxSignedLabel (rv realPuiseuxValuationRing x))) = _
  rw [MulEquiv.apply_symm_apply]
  let u := Units.mk0 x hx
  have hrv : rv realPuiseuxValuationRing x = (rvUnit realPuiseuxValuationRing u : RealPuiseuxRV0) :=
    rv_coe_unit realPuiseuxValuationRing u
  rw [hrv]
  change signedLabel realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      (WithZero.coe (rvUnit realPuiseuxValuationRing u)) =
    signedValueQuotientEquiv realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      (realPuiseuxVrv (rvUnit realPuiseuxValuationRing u))
  rfl

private theorem realPuiseuxVrvLabel_mul {t u : RealPuiseuxRV0} (ht : t ≠ 0) (hu : u ≠ 0) :
    realPuiseuxVrvLabel (t * u) = realPuiseuxVrvLabel t * realPuiseuxVrvLabel u := by
  change realPuiseuxGammaEquivSignedValueGroup.symm
      (signedLabel realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex (t * u)) =
    realPuiseuxGammaEquivSignedValueGroup.symm
      (signedLabel realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex t) *
    realPuiseuxGammaEquivSignedValueGroup.symm
      (signedLabel realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex u)
  rw [signedLabel_mul realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex ht hu, map_mul]

private theorem realPuiseuxVrvLabel_unsigned {t : RealPuiseuxRV0} (ht : t ≠ 0) :
    (realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel t) : realPuiseuxValuationRing.ValueGroup) =
      unsignedValue realPuiseuxValuationRing t := by
  change ((realPuiseuxGammaEquivSignedValueGroup
    (realPuiseuxGammaEquivSignedValueGroup.symm (realPuiseuxSignedLabel t))).2 :
      realPuiseuxValuationRing.ValueGroup) = _
  rw [MulEquiv.apply_symm_apply]
  exact (unsignedValue_of_signedLabel realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex t ht).symm

private theorem gammaToUnsigned_lt_iff_abs_gammaExp {a b : RealPuiseuxGamma} :
    realPuiseuxGammaToUnsigned a < realPuiseuxGammaToUnsigned b ↔
      |gammaExp a| < |gammaExp b| := by
  obtain ⟨sa, rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨sb, rfl⟩ := QuotientGroup.mk'_surjective _ b
  obtain ⟨ua, rfl⟩ := QuotientGroup.mk'_surjective _ sa
  obtain ⟨ub, rfl⟩ := QuotientGroup.mk'_surjective _ sb
  have hva : (realPuiseuxGammaToUnsigned (realPuiseuxSignedVal ua) :
      realPuiseuxValuationRing.ValueGroup) =
      realPuiseuxValuationRing.valuation (ua : RealPuiseux) := by
    have hrv : rv realPuiseuxValuationRing (ua : RealPuiseux) ≠ 0 := by
      rw [rv_coe_unit]; exact WithZero.coe_ne_zero
    have h1 := realPuiseuxVrvLabel_unsigned hrv
    rw [realPuiseuxVrvLabel_rv ua.ne_zero] at h1
    have hu : Units.mk0 (ua : RealPuiseux) ua.ne_zero = ua := Units.ext rfl
    rw [hu] at h1
    exact h1.trans (unsignedValue_rv realPuiseuxValuationRing (ua : RealPuiseux))
  have hvb : (realPuiseuxGammaToUnsigned (realPuiseuxSignedVal ub) :
      realPuiseuxValuationRing.ValueGroup) =
      realPuiseuxValuationRing.valuation (ub : RealPuiseux) := by
    have hrv : rv realPuiseuxValuationRing (ub : RealPuiseux) ≠ 0 := by
      rw [rv_coe_unit]; exact WithZero.coe_ne_zero
    have h1 := realPuiseuxVrvLabel_unsigned hrv
    rw [realPuiseuxVrvLabel_rv ub.ne_zero] at h1
    have hu : Units.mk0 (ub : RealPuiseux) ub.ne_zero = ub := Units.ext rfl
    rw [hu] at h1
    exact h1.trans (unsignedValue_rv realPuiseuxValuationRing (ub : RealPuiseux))
  have hlt1 : realPuiseuxGammaToUnsigned (realPuiseuxSignedVal ua) <
      realPuiseuxGammaToUnsigned (realPuiseuxSignedVal ub) ↔
      (ub.val : HahnSeries ℚ ℝ).order < (ua.val : HahnSeries ℚ ℝ).order := by
    rw [← Units.val_lt_val, hva, hvb, valuation_lt_iff_order_gt ua.ne_zero ub.ne_zero]
  have habs : ∀ u : RealPuiseuxˣ,
      |gammaExp (realPuiseuxSignedVal u)| =
        Real.exp (-((u.val : HahnSeries ℚ ℝ).order : ℝ)) := by
    intro u
    rw [gammaExp, realPuiseuxGammaEquivSignedExp_signedVal, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hlc : (u.val : HahnSeries ℚ ℝ).leadingCoeff ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mpr (hahn_ne_zero u.ne_zero)
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · rw [sign_eq_neg_one_iff.mpr hneg]; simp
    · rw [sign_eq_one_iff.mpr hpos]; simp
  change realPuiseuxGammaToUnsigned (realPuiseuxSignedVal ua) <
      realPuiseuxGammaToUnsigned (realPuiseuxSignedVal ub) ↔
    |gammaExp (realPuiseuxSignedVal ua)| < |gammaExp (realPuiseuxSignedVal ub)|
  rw [hlt1, habs ua, habs ub, Real.exp_lt_exp, neg_lt_neg_iff, Rat.cast_lt]

private theorem rv_pos_iff_gammaExp_pos {t : RealPuiseuxRV0} (ht : t ≠ 0) :
    letI := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    (0 : RealPuiseuxRV0) < t ↔ 0 < gammaExp (realPuiseuxVrvLabel t) := by
  let _ := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  cases t using WithZero.recZeroCoe with
  | zero => exact absurd rfl ht
  | coe a =>
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ a
    have hrv : (WithZero.coe (rvUnit realPuiseuxValuationRing u) : RealPuiseuxRV0) =
        rv realPuiseuxValuationRing (u : RealPuiseux) :=
      (rv_coe_unit realPuiseuxValuationRing u).symm
    rw [hrv, realPuiseuxVrvLabel_rv u.ne_zero]
    have hu : Units.mk0 (u : RealPuiseux) u.ne_zero = u := Units.ext rfl
    rw [hu, ← isPositiveRV_iff_pos realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex,
      gammaExp, realPuiseuxGammaEquivSignedExp_signedVal,
      isPositiveRV_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex,
      realPuiseux_pos_iff_leadingCoeff_pos]
    have hlc : (u.val : HahnSeries ℚ ℝ).leadingCoeff ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mpr (hahn_ne_zero u.ne_zero)
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · rw [sign_eq_neg_one_iff.mpr hneg]
      have hexp : 0 < Real.exp (-((u.val : HahnSeries ℚ ℝ).order : ℝ)) := Real.exp_pos _
      constructor
      · intro hp; exact absurd hp hneg.not_gt
      · intro hp
        change (0 : ℝ) <
          ((-1 : ℤ) : ℝ) * Real.exp (-((u.val : HahnSeries ℚ ℝ).order : ℝ)) at hp
        norm_num at hp
        linarith
    · rw [sign_eq_one_iff.mpr hpos]
      have hexp : 0 < Real.exp (-((u.val : HahnSeries ℚ ℝ).order : ℝ)) := Real.exp_pos _
      constructor
      · intro _
        change (0 : ℝ) <
          ((1 : ℤ) : ℝ) * Real.exp (-((u.val : HahnSeries ℚ ℝ).order : ℝ))
        norm_num
        exact hexp
      · intro _; exact hpos

private theorem signedValue_lt_iff_gammaExp_lt {t u : RealPuiseuxRV0}
    (ht : t ≠ 0) (hu : u ≠ 0) :
    letI := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    (t ≤ u ∧ realPuiseuxSignedLabel t ≠ realPuiseuxSignedLabel u) ↔
      gammaExp (realPuiseuxVrvLabel t) < gammaExp (realPuiseuxVrvLabel u) := by
  let _ := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ := realPuiseuxGammaLinearOrder
  rw [← gammaExp_lt_iff]
  change (t ≤ u ∧ realPuiseuxSignedLabel t ≠ realPuiseuxSignedLabel u) ↔
    (signedValueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).lt
      (WithZero.coe (realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel t)))
      (WithZero.coe (realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel u)))
  have hst : WithZero.coe (realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel t)) =
      signedValue realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex t := by
    change WithZero.coe (realPuiseuxGammaEquivSignedValueGroup
      (realPuiseuxGammaEquivSignedValueGroup.symm (realPuiseuxSignedLabel t))) = _
    rw [MulEquiv.apply_symm_apply]
    exact signedLabel_coe realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex ht
  have hsu : WithZero.coe (realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel u)) =
      signedValue realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex u := by
    change WithZero.coe (realPuiseuxGammaEquivSignedValueGroup
      (realPuiseuxGammaEquivSignedValueGroup.symm (realPuiseuxSignedLabel u))) = _
    rw [MulEquiv.apply_symm_apply]
    exact signedLabel_coe realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex hu
  rw [hst, hsu, signedValue_lt_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex]
  refine and_congr Iff.rfl ?_
  rw [← hst, ← hsu, ne_eq, ne_eq, WithZero.coe_inj]
  change realPuiseuxSignedLabel t ≠ realPuiseuxSignedLabel u ↔
    realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel t) ≠
      realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel u)
  simp [realPuiseuxVrvLabel]

/-! ### Part 3 · `TΓ[1]` definability, scissor cuts, and multiplication bijections -/

private theorem isRVSet_all_nonzero {I : Type} [Finite I] :
    isRVSet MOrd SOrd {x : I → RealPuiseuxRV0 | ∀ j, x j ≠ 0} := by
  have heq : {a : ∀ s, RVVariables I s → PuiSort s |
        a .rv ∈ {x : I → RealPuiseuxRV0 | ∀ j, x j ≠ 0}} =
      ⋂ j : I, ({a : ∀ s, RVVariables I s → PuiSort s | a .rv j = 0}ᶜ) := by
    ext a; simp
  rw [isRVSet, heq]
  exact SortedDefinableOver.iInter fun j =>
    SortedDefinableOver.compl ⟨SortedFormula.equal (.var (.inr j)) rvZeroTerm, fun _ => Iff.rfl⟩

private theorem tGammaDefinable_union {I : Type} [Finite I]
    {D E : Set (I → RealPuiseuxGamma)} (hD : TGammaDefinable D) (hE : TGammaDefinable E) :
    TGammaDefinable (D ∪ E) := by
  have hsharp : tGammaSharp (D ∪ E) = tGammaSharp D ∪ tGammaSharp E := by
    ext x; simp [tGammaSharp, and_or_left]
  rw [TGammaDefinable, hsharp]
  exact hD.union hE

private theorem tGammaDefinable_inter {I : Type} [Finite I]
    {D E : Set (I → RealPuiseuxGamma)} (hD : TGammaDefinable D) (hE : TGammaDefinable E) :
    TGammaDefinable (D ∩ E) := by
  have hsharp : tGammaSharp (D ∩ E) = tGammaSharp D ∩ tGammaSharp E := by
    ext x; simp [tGammaSharp]; tauto
  rw [TGammaDefinable, hsharp]
  exact hD.inter hE

private theorem tGammaDefinable_preimage_comp {I H : Type} [Finite I] [Finite H]
    (f : I → H) {D : Set (I → RealPuiseuxGamma)} (hD : TGammaDefinable D) :
    TGammaDefinable {y : H → RealPuiseuxGamma | y ∘ f ∈ D} := by
  have hpre := isRVSet_precomp (M := MOrd) (S := SOrd) f hD
  have hset : tGammaSharp {y : H → RealPuiseuxGamma | y ∘ f ∈ D} =
      {y : H → RealPuiseuxRV0 | ∀ j, y j ≠ 0} ∩ {y | y ∘ f ∈ tGammaSharp D} := by
    ext y
    simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨hy, hmem⟩ => ⟨hy, fun i => hy (f i), hmem⟩,
      fun ⟨hy, _, hmem⟩ => ⟨hy, hmem⟩⟩
  rw [TGammaDefinable, hset]
  exact isRVSet_all_nonzero.inter hpre

private theorem tGammaDefinable_pos :
    TGammaDefinable {g : Fin 1 → RealPuiseuxGamma | 0 < gammaExp (g 0)} := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let _ := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let xVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
  have hlt : isRVSet MOrd SOrd {x : Fin 1 → RealPuiseuxRV0 | (0 : RealPuiseuxRV0) < x 0} := by
    refine ⟨ordAnd (.rel .rvLE (pairRVArgs rvZeroTerm xVar))
      (ordNot (.equal rvZeroTerm xVar)), fun a => ?_⟩
    simp only [Set.mem_ofPred_eq, realize_ordAnd, realize_ordNot]
    change (0 : RealPuiseuxRV0) < a .rv 0 ↔
      (0 : RealPuiseuxRV0) ≤ a .rv 0 ∧ ¬ (0 : RealPuiseuxRV0) = a .rv 0
    exact lt_iff_le_and_ne
  have hset : tGammaSharp {g : Fin 1 → RealPuiseuxGamma | 0 < gammaExp (g 0)} =
      {x : Fin 1 → RealPuiseuxRV0 | ∀ j, x j ≠ 0} ∩
        {x : Fin 1 → RealPuiseuxRV0 | (0 : RealPuiseuxRV0) < x 0} := by
    ext x
    simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff, Function.comp_apply]
    constructor
    · rintro ⟨hnz, hpos⟩
      exact ⟨hnz, (rv_pos_iff_gammaExp_pos (hnz 0)).mpr hpos⟩
    · rintro ⟨hnz, hpos⟩
      exact ⟨hnz, (rv_pos_iff_gammaExp_pos (hnz 0)).mp hpos⟩
  rw [TGammaDefinable, hset]
  exact isRVSet_all_nonzero.inter hlt

private theorem tGammaDefinable_lt_const (a : RealPuiseuxGamma) :
    TGammaDefinable {g : Fin 1 → RealPuiseuxGamma | gammaExp (g 0) < gammaExp a} := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let _ := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  obtain ⟨rep, hrep_nz, hrep_lab⟩ := realPuiseuxVrvLabel_surj a
  let xVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
  let pVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv :=
    .var (.inl ⟨rep, Set.mem_univ _⟩)
  have hdef : isRVSet MOrd SOrd
      {x : Fin 1 → RealPuiseuxRV0 |
        x 0 ≤ rep ∧ realPuiseuxSignedLabel (x 0) ≠ realPuiseuxSignedLabel rep} := by
    refine ⟨ordAnd (.rel .rvLE (pairRVArgs xVar pVar))
      (ordNot (ModelTransfer.rvSameSignedLabelFormula xVar pVar)), fun v => ?_⟩
    simp only [Set.mem_ofPred_eq, realize_ordAnd, realize_ordNot]
    change (v .rv 0 ≤ rep ∧ realPuiseuxSignedLabel (v .rv 0) ≠ realPuiseuxSignedLabel rep) ↔
      v .rv 0 ≤ rep ∧ ¬ (ModelTransfer.rvSameSignedLabelFormula xVar pVar).realize
        (canonicalStructure realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow)
        (fun s => Sum.elim Subtype.val (v s))
    rw [ModelTransfer.realize_rvSameSignedLabelFormula]
    rfl
  have hset : tGammaSharp {g : Fin 1 → RealPuiseuxGamma | gammaExp (g 0) < gammaExp a} =
      {x : Fin 1 → RealPuiseuxRV0 | ∀ j, x j ≠ 0} ∩
        {x : Fin 1 → RealPuiseuxRV0 |
          x 0 ≤ rep ∧ realPuiseuxSignedLabel (x 0) ≠ realPuiseuxSignedLabel rep} := by
    ext x
    simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff, Function.comp_apply]
    constructor
    · rintro ⟨hnz, hlt⟩
      refine ⟨hnz, (signedValue_lt_iff_gammaExp_lt (hnz 0) hrep_nz).mpr ?_⟩
      rwa [hrep_lab]
    · rintro ⟨hnz, hle⟩
      refine ⟨hnz, ?_⟩
      have h := (signedValue_lt_iff_gammaExp_lt (hnz 0) hrep_nz).mp hle
      rwa [hrep_lab] at h
  rw [TGammaDefinable, hset]
  exact isRVSet_all_nonzero.inter hdef

private theorem tGammaDefinable_gt_const (a : RealPuiseuxGamma) :
    TGammaDefinable {g : Fin 1 → RealPuiseuxGamma | gammaExp a < gammaExp (g 0)} := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let _ := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  obtain ⟨rep, hrep_nz, hrep_lab⟩ := realPuiseuxVrvLabel_surj a
  let xVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
  let pVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv :=
    .var (.inl ⟨rep, Set.mem_univ _⟩)
  have hdef : isRVSet MOrd SOrd
      {x : Fin 1 → RealPuiseuxRV0 |
        rep ≤ x 0 ∧ realPuiseuxSignedLabel rep ≠ realPuiseuxSignedLabel (x 0)} := by
    refine ⟨ordAnd (.rel .rvLE (pairRVArgs pVar xVar))
      (ordNot (ModelTransfer.rvSameSignedLabelFormula pVar xVar)), fun v => ?_⟩
    simp only [Set.mem_ofPred_eq, realize_ordAnd, realize_ordNot]
    change (rep ≤ v .rv 0 ∧ realPuiseuxSignedLabel rep ≠ realPuiseuxSignedLabel (v .rv 0)) ↔
      rep ≤ v .rv 0 ∧ ¬ (ModelTransfer.rvSameSignedLabelFormula pVar xVar).realize
        (canonicalStructure realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow)
        (fun s => Sum.elim Subtype.val (v s))
    rw [ModelTransfer.realize_rvSameSignedLabelFormula]
    rfl
  have hset : tGammaSharp {g : Fin 1 → RealPuiseuxGamma | gammaExp a < gammaExp (g 0)} =
      {x : Fin 1 → RealPuiseuxRV0 | ∀ j, x j ≠ 0} ∩
        {x : Fin 1 → RealPuiseuxRV0 |
          rep ≤ x 0 ∧ realPuiseuxSignedLabel rep ≠ realPuiseuxSignedLabel (x 0)} := by
    ext x
    simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff, Function.comp_apply]
    constructor
    · rintro ⟨hnz, hlt⟩
      refine ⟨hnz, (signedValue_lt_iff_gammaExp_lt hrep_nz (hnz 0)).mpr ?_⟩
      rwa [hrep_lab]
    · rintro ⟨hnz, hle⟩
      refine ⟨hnz, ?_⟩
      have h := (signedValue_lt_iff_gammaExp_lt hrep_nz (hnz 0)).mp hle
      rwa [hrep_lab] at h
  rw [TGammaDefinable, hset]
  exact isRVSet_all_nonzero.inter hdef

private theorem tGammaDefinable_mul_graph (u : RealPuiseuxGamma) :
    TGammaDefinable {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w (.inr 0) = u * w (.inl 0)} := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  obtain ⟨rep, hrep_nz, hrep_lab⟩ := realPuiseuxVrvLabel_surj u
  let xVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inl 0))
  let yVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inr 0))
  let pVar : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv :=
    .var (.inl ⟨rep, Set.mem_univ _⟩)
  have hsame : isRVSet MOrd SOrd
      {x : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 |
        realPuiseuxSignedLabel (x (.inr 0)) = realPuiseuxSignedLabel (rep * x (.inl 0))} := by
    refine ⟨ModelTransfer.rvSameSignedLabelFormula yVar (ordRvMul pVar xVar), fun a => ?_⟩
    change realPuiseuxSignedLabel (a .rv (.inr 0)) =
        realPuiseuxSignedLabel (rep * a .rv (.inl 0)) ↔
      (ModelTransfer.rvSameSignedLabelFormula yVar (ordRvMul pVar xVar)).realize
        (canonicalStructure realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow)
        (fun s => Sum.elim Subtype.val (a s))
    rw [ModelTransfer.realize_rvSameSignedLabelFormula]
    rfl
  have hset : tGammaSharp {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w (.inr 0) = u * w (.inl 0)} =
      {x : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | ∀ j, x j ≠ 0} ∩
        {x : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 |
          realPuiseuxSignedLabel (x (.inr 0)) = realPuiseuxSignedLabel (rep * x (.inl 0))} := by
    ext x
    simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff, Function.comp_apply]
    constructor
    · rintro ⟨hnz, hmul⟩
      refine ⟨hnz, (realPuiseuxVrvLabel_eq_iff _ _).mp ?_⟩
      rw [realPuiseuxVrvLabel_mul hrep_nz (hnz (.inl 0)), hrep_lab]
      exact hmul
    · rintro ⟨hnz, hlab⟩
      refine ⟨hnz, ?_⟩
      have h := (realPuiseuxVrvLabel_eq_iff _ _).mpr hlab
      rw [realPuiseuxVrvLabel_mul hrep_nz (hnz (.inl 0)), hrep_lab] at h
      exact h
  rw [TGammaDefinable, hset]
  exact isRVSet_all_nonzero.inter hsame

/-- Left multiplication by `u : RealPuiseuxGamma` induces a `TΓ[1]`-morphism between single-piece
definable subsets when it carries one onto the other. -/
private def tGammaHom_mul_left (u : RealPuiseuxGamma)
    {D E : Set (Fin 1 → RealPuiseuxGamma)} (hD : TGammaDefinable D) (hE : TGammaDefinable E)
    (hiff : ∀ g : RealPuiseuxGamma,
      (fun _ : Fin 1 => g) ∈ D ↔ (fun _ : Fin 1 => u * g) ∈ E) :
    tGammaSingle D hD ⟶ tGammaSingle E hE :=
  let eqv : (tGammaSingle D hD).Points ≃ (tGammaSingle E hE).Points :=
    { toFun := fun ⟨_, x⟩ =>
        ⟨PUnit.unit, ⟨fun _ => u * x.val 0, by
          have hx : (fun _ : Fin 1 => x.val 0) = x.val :=
            funext fun i => by rw [Fin.fin_one_eq_zero i]
          exact (hiff (x.val 0)).mp (hx.symm ▸ x.property)⟩⟩
      invFun := fun ⟨_, y⟩ =>
        ⟨PUnit.unit, ⟨fun _ => u⁻¹ * y.val 0, by
          have hy : (fun _ : Fin 1 => y.val 0) = y.val :=
            funext fun i => by rw [Fin.fin_one_eq_zero i]
          exact (hiff (u⁻¹ * y.val 0)).mpr
            (by rw [mul_inv_cancel_left]; exact hy.symm ▸ y.property)⟩⟩
      left_inv := fun ⟨PUnit.unit, x⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => ?_)))
        rw [Fin.fin_one_eq_zero i]
        simp
      right_inv := fun ⟨PUnit.unit, y⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => ?_)))
        rw [Fin.fin_one_eq_zero i]
        simp }
  { equiv := eqv
    definable := fun i j => by
      cases i
      cases j
      change TGammaDefinable {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
        ∃ (x : D) (y : E), x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
          eqv ⟨PUnit.unit, x⟩ = ⟨PUnit.unit, y⟩}
      have hEq : {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
            ∃ (x : D) (y : E), x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
              eqv ⟨PUnit.unit, x⟩ = ⟨PUnit.unit, y⟩} =
          {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w ∘ Sum.inl ∈ D} ∩
            {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w (.inr 0) = u * w (.inl 0)} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨x, y, hx, hy, hxy⟩
          have hxD : w ∘ Sum.inl ∈ D := hx ▸ x.property
          have hxy' : (⟨fun _ => u * x.val 0, by
              have hx' : (fun _ : Fin 1 => x.val 0) = x.val :=
                funext fun i => by rw [Fin.fin_one_eq_zero i]
              exact (hiff (x.val 0)).mp (hx'.symm ▸ x.property)⟩ : E) = y :=
            eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
          have h0 : u * x.val 0 = y.val 0 := congrFun (congrArg Subtype.val hxy') 0
          have hxl : x.val 0 = w (.inl 0) := congrFun hx 0
          have hyr : y.val 0 = w (.inr 0) := congrFun hy 0
          exact ⟨hxD, by rw [← hyr, ← h0, hxl]⟩
        · rintro ⟨hwD, hmul⟩
          have hyE : w ∘ Sum.inr ∈ E := by
            have hw' : (fun _ : Fin 1 => w (.inl 0)) = w ∘ Sum.inl :=
              funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
            have h1 := (hiff (w (.inl 0))).mp (hw'.symm ▸ hwD)
            have h2 : (fun _ : Fin 1 => u * w (.inl 0)) = w ∘ Sum.inr :=
              funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hmul.symm
            exact h2 ▸ h1
          refine ⟨⟨w ∘ Sum.inl, hwD⟩, ⟨w ∘ Sum.inr, hyE⟩, rfl, rfl, ?_⟩
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => ?_)))
          rw [Fin.fin_one_eq_zero i]
          exact hmul.symm
      rw [hEq]
      exact tGammaDefinable_inter
        (tGammaDefinable_preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) hD)
        (tGammaDefinable_mul_graph u) }

/-- Disjoint-union cut equality in `K₊ TΓ[*]` for single-piece subsets of `Γ¹`. -/
private theorem tGammaPieceClass_cut {C A B : Set (Fin 1 → RealPuiseuxGamma)}
    (hC : TGammaDefinable C) (hA : TGammaDefinable A) (hB : TGammaDefinable B)
    (hdisj : Disjoint A B) (hcov : A ∪ B = C) :
    tGammaPieceClass C hC = tGammaPieceClass A hA + tGammaPieceClass B hB := by
  classical
  have hmemA_or_B : ∀ x ∈ C, x ∈ A ∨ x ∈ B := fun x hx => by
    rw [← hcov] at hx; exact hx
  let eqv : (tGammaSingle C hC).Points ≃ ((tGammaSingle A hA).sum (tGammaSingle B hB)).Points :=
    { toFun := fun ⟨PUnit.unit, x⟩ =>
        if hxA : x.val ∈ A then ⟨Sum.inl PUnit.unit, ⟨x.val, hxA⟩⟩
        else ⟨Sum.inr PUnit.unit, ⟨x.val, (hmemA_or_B x.val x.property).resolve_left hxA⟩⟩
      invFun := fun
        | ⟨Sum.inl PUnit.unit, x⟩ => ⟨PUnit.unit, ⟨x.val, hcov ▸ Or.inl x.property⟩⟩
        | ⟨Sum.inr PUnit.unit, y⟩ => ⟨PUnit.unit, ⟨y.val, hcov ▸ Or.inr y.property⟩⟩
      left_inv := fun ⟨PUnit.unit, x⟩ => by
        by_cases hxA : x.val ∈ A
        · simp [hxA]
        · simp [hxA]
      right_inv := fun
        | ⟨Sum.inl PUnit.unit, x⟩ => by
          have hxA : x.val ∈ A := x.property
          simp [hxA]
        | ⟨Sum.inr PUnit.unit, y⟩ => by
          have hnotA : y.val ∉ A := fun h => Set.disjoint_left.mp hdisj h y.property
          simp [hnotA] }
  let f : tGammaSingle C hC ⟶ (tGammaSingle A hA).sum (tGammaSingle B hB) :=
    { equiv := eqv
      definable := fun i j => by
        cases i
        cases j with
        | inl j =>
          cases j
          change TGammaDefinable {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
            ∃ (x : C) (y : A), x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
              eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inl PUnit.unit, y⟩}
          have hEq : {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
                ∃ (x : C) (y : A), x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                  eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inl PUnit.unit, y⟩} =
              {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w ∘ Sum.inl ∈ A} ∩
                {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w (.inr 0) = 1 * w (.inl 0)} := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, one_mul]
            constructor
            · rintro ⟨x, y, hx, hy, hxy⟩
              by_cases hxA : x.val ∈ A
              · simp only [eqv, Equiv.coe_fn_mk, hxA, ↓reduceDIte] at hxy
                have hxy' : (⟨x.val, hxA⟩ : A) = y := eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
                have h0 : x.val 0 = y.val 0 := congrFun (congrArg Subtype.val hxy') 0
                have hxl : x.val 0 = w (.inl 0) := congrFun hx 0
                have hyr : y.val 0 = w (.inr 0) := congrFun hy 0
                exact ⟨hx ▸ hxA, by rw [← hyr, ← h0, hxl]⟩
              · simp only [eqv, Equiv.coe_fn_mk, hxA, ↓reduceDIte] at hxy
                exact nomatch (congrArg Sigma.fst hxy)
            · rintro ⟨hwA, h0⟩
              have hfun : w ∘ Sum.inl = w ∘ Sum.inr :=
                funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h0.symm
              refine ⟨⟨w ∘ Sum.inl, hcov ▸ Or.inl hwA⟩,
                ⟨w ∘ Sum.inr, hfun ▸ hwA⟩, rfl, rfl, ?_⟩
              simp only [eqv, Equiv.coe_fn_mk, hwA, ↓reduceDIte]
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext hfun))
          rw [hEq]
          exact tGammaDefinable_inter
            (tGammaDefinable_preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) hA)
            (tGammaDefinable_mul_graph 1)
        | inr j =>
          cases j
          change TGammaDefinable {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
            ∃ (x : C) (y : B), x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
              eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inr PUnit.unit, y⟩}
          have hEq : {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
                ∃ (x : C) (y : B), x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                  eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inr PUnit.unit, y⟩} =
              {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w ∘ Sum.inl ∈ B} ∩
                {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma | w (.inr 0) = 1 * w (.inl 0)} := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, one_mul]
            constructor
            · rintro ⟨x, y, hx, hy, hxy⟩
              by_cases hxA : x.val ∈ A
              · simp only [eqv, Equiv.coe_fn_mk, hxA, ↓reduceDIte] at hxy
                exact nomatch (congrArg Sigma.fst hxy)
              · simp only [eqv, Equiv.coe_fn_mk, hxA, ↓reduceDIte] at hxy
                have hxy' : (⟨x.val, (hmemA_or_B x.val x.property).resolve_left hxA⟩ : B) = y :=
                  eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
                have h0 : x.val 0 = y.val 0 := congrFun (congrArg Subtype.val hxy') 0
                have hxl : x.val 0 = w (.inl 0) := congrFun hx 0
                have hyr : y.val 0 = w (.inr 0) := congrFun hy 0
                exact ⟨hx ▸ (hmemA_or_B x.val x.property).resolve_left hxA,
                  by rw [← hyr, ← h0, hxl]⟩
            · rintro ⟨hwB, h0⟩
              have hnotA : w ∘ Sum.inl ∉ A := fun h => Set.disjoint_left.mp hdisj h hwB
              have hfun : w ∘ Sum.inl = w ∘ Sum.inr :=
                funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h0.symm
              refine ⟨⟨w ∘ Sum.inl, hcov ▸ Or.inr hwB⟩,
                ⟨w ∘ Sum.inr, hfun ▸ hwB⟩, rfl, rfl, ?_⟩
              simp only [eqv, Equiv.coe_fn_mk, hnotA, ↓reduceDIte]
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext hfun))
          rw [hEq]
          exact tGammaDefinable_inter
            (tGammaDefinable_preimage_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) hB)
            (tGammaDefinable_mul_graph 1) }
  exact Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.cut _ _ _ ⟨f⟩))

/-- Every open interval in the positive branch of `RealPuiseuxGamma` has class `-[{1}]` in
`K TΓ[*]`. -/
private theorem posInterval_class_eq_neg_unit {g₁ g₂ : RealPuiseuxGamma}
    (hg₁ : 0 < gammaExp g₁) (hlt : gammaExp g₁ < gammaExp g₂) :
    let posInt : Set (Fin 1 → RealPuiseuxGamma) :=
      {g | gammaExp g₁ < gammaExp (g 0) ∧ gammaExp (g 0) < gammaExp g₂}
    have hInt : TGammaDefinable posInt :=
      tGammaDefinable_inter (tGammaDefinable_gt_const g₁) (tGammaDefinable_lt_const g₂)
    SemiringGroupification.of KPlusTGammaStar (tGammaPieceClass posInt hInt) =
      -(SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
          (TConvexIntegral.tGammaDefinable_singleton _))) := by
  intro posInt hInt
  have hg₂ : 0 < gammaExp g₂ := hg₁.trans hlt
  let ray₁ : Set (Fin 1 → RealPuiseuxGamma) :=
    {g | 0 < gammaExp (g 0) ∧ gammaExp (g 0) < gammaExp g₁}
  let ray₂ : Set (Fin 1 → RealPuiseuxGamma) :=
    {g | 0 < gammaExp (g 0) ∧ gammaExp (g 0) < gammaExp g₂}
  let pt₁ : Set (Fin 1 → RealPuiseuxGamma) := {fun _ : Fin 1 => g₁}
  let ray₁Pt : Set (Fin 1 → RealPuiseuxGamma) := ray₁ ∪ pt₁
  have hRay₁ : TGammaDefinable ray₁ :=
    tGammaDefinable_inter tGammaDefinable_pos (tGammaDefinable_lt_const g₁)
  have hRay₂ : TGammaDefinable ray₂ :=
    tGammaDefinable_inter tGammaDefinable_pos (tGammaDefinable_lt_const g₂)
  have hPt₁ : TGammaDefinable pt₁ := TConvexIntegral.tGammaDefinable_singleton _
  have hRay₁Pt : TGammaDefinable ray₁Pt := tGammaDefinable_union hRay₁ hPt₁
  have hdisj₁ : Disjoint ray₁ pt₁ := by
    rw [Set.disjoint_left]
    intro g hg1 hgp
    have h0 : g 0 = g₁ := congrFun hgp 0
    change 0 < gammaExp (g 0) ∧ gammaExp (g 0) < gammaExp g₁ at hg1
    rw [h0] at hg1
    exact lt_irrefl _ hg1.2
  have hdisj₂ : Disjoint ray₁Pt posInt := by
    rw [Set.disjoint_left]
    intro g hg12 hgi
    change gammaExp g₁ < gammaExp (g 0) ∧ gammaExp (g 0) < gammaExp g₂ at hgi
    rcases hg12 with hg1 | hgp
    · exact lt_asymm hg1.2 hgi.1
    · have h0 : g 0 = g₁ := congrFun hgp 0
      rw [h0] at hgi
      exact lt_irrefl _ hgi.1
  have hcov₂ : ray₁Pt ∪ posInt = ray₂ := by
    ext g
    simp only [Set.mem_union, ray₁Pt, ray₁, pt₁, posInt, ray₂, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ((⟨hpos, hlt1⟩ | rfl) | ⟨hgt1, hlt2⟩)
      · exact ⟨hpos, hlt1.trans hlt⟩
      · exact ⟨hg₁, hlt⟩
      · exact ⟨hg₁.trans hgt1, hlt2⟩
    · rintro ⟨hpos, hlt2⟩
      rcases lt_trichotomy (gammaExp (g 0)) (gammaExp g₁) with h | h | h
      · exact Or.inl (Or.inl ⟨hpos, h⟩)
      · exact Or.inl (Or.inr (funext fun i => by
          rw [Fin.fin_one_eq_zero i]; exact gammaExp_injective h))
      · exact Or.inr ⟨h, hlt2⟩
  have hcut : tGammaPieceClass ray₂ hRay₂ =
      tGammaPieceClass ray₁ hRay₁ + tGammaPieceClass pt₁ hPt₁ +
        tGammaPieceClass posInt hInt := by
    rw [tGammaPieceClass_cut hRay₂ hRay₁Pt hInt hdisj₂ hcov₂,
      tGammaPieceClass_cut hRay₁Pt hRay₁ hPt₁ hdisj₁ rfl]
  have hray_iso : tGammaSingle ray₂ hRay₂ ⟶ tGammaSingle ray₁ hRay₁ :=
    tGammaHom_mul_left (g₁ * g₂⁻¹) hRay₂ hRay₁ (fun g => by
      simp only [ray₂, ray₁, Set.mem_ofPred_eq, gammaExp_mul, gammaExp_inv]
      have hu : 0 < gammaExp g₁ * (gammaExp g₂)⁻¹ := mul_pos hg₁ (inv_pos.mpr hg₂)
      constructor
      · rintro ⟨hpos, hlt2⟩
        refine ⟨mul_pos hu hpos, ?_⟩
        calc
          gammaExp g₁ * (gammaExp g₂)⁻¹ * gammaExp g
              < gammaExp g₁ * (gammaExp g₂)⁻¹ * gammaExp g₂ :=
            mul_lt_mul_of_pos_left hlt2 hu
          _ = gammaExp g₁ := by field_simp [hg₂.ne']
      · rintro ⟨hpos, hlt1⟩
        have hgpos : 0 < gammaExp g := pos_of_mul_pos_right hpos hu.le
        refine ⟨hgpos, ?_⟩
        have h1 : gammaExp g₁ * (gammaExp g₂)⁻¹ * gammaExp g <
            gammaExp g₁ * (gammaExp g₂)⁻¹ * gammaExp g₂ := by
          have heq : gammaExp g₁ * (gammaExp g₂)⁻¹ * gammaExp g₂ = gammaExp g₁ := by
            field_simp [hg₂.ne']
          rwa [heq]
        exact lt_of_mul_lt_mul_left h1 hu.le)
  have hray_eq : tGammaPieceClass ray₂ hRay₂ = tGammaPieceClass ray₁ hRay₁ :=
    Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.iso _ _ ⟨hray_iso⟩))
  have hpt_iso : tGammaSingle pt₁ hPt₁ ⟶
      tGammaSingle ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
        (TConvexIntegral.tGammaDefinable_singleton _) :=
    tGammaHom_mul_left g₁⁻¹ hPt₁ _ (fun g => by
      simp only [pt₁, Set.mem_singleton_iff]
      constructor
      · intro h
        have h0 : g = g₁ := congrFun h 0
        funext _; rw [h0, inv_mul_cancel]
      · intro h
        have h0 : g₁⁻¹ * g = 1 := congrFun h 0
        funext _; exact (eq_of_inv_mul_eq_one h0).symm)
  have hpt_eq : tGammaPieceClass pt₁ hPt₁ =
      tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
        (TConvexIntegral.tGammaDefinable_singleton _) :=
    Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.iso _ _ ⟨hpt_iso⟩))
  have hring := congrArg (SemiringGroupification.of KPlusTGammaStar) hcut
  rw [hray_eq, hpt_eq, map_add, map_add] at hring
  have hzero : SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
          (TConvexIntegral.tGammaDefinable_singleton _)) +
      SemiringGroupification.of KPlusTGammaStar (tGammaPieceClass posInt hInt) = 0 := by
    have h := congrArg (fun z => z - SemiringGroupification.of KPlusTGammaStar
      (tGammaPieceClass ray₁ hRay₁)) hring
    rw [sub_self] at h
    calc
      SemiringGroupification.of KPlusTGammaStar
          (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
            (TConvexIntegral.tGammaDefinable_singleton _)) +
        SemiringGroupification.of KPlusTGammaStar (tGammaPieceClass posInt hInt)
        = (SemiringGroupification.of KPlusTGammaStar (tGammaPieceClass ray₁ hRay₁) +
            SemiringGroupification.of KPlusTGammaStar
              (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
                (TConvexIntegral.tGammaDefinable_singleton _)) +
            SemiringGroupification.of KPlusTGammaStar (tGammaPieceClass posInt hInt)) -
          SemiringGroupification.of KPlusTGammaStar (tGammaPieceClass ray₁ hRay₁) := by ring
      _ = 0 := h.symm
  exact eq_neg_of_add_eq_zero_right hzero

/-! ### Part 4 · Real `m`-th roots of `1` and `RV` `m`-th roots of `rv(t)` -/

private theorem real_pow_eq_one_iff {m : ℕ} (hm : 0 < m) (x : ℝ) :
    x ^ m = 1 ↔ (if Even m then x = 1 ∨ x = -1 else x = 1) := by
  by_cases he : Even m
  · simp only [he, ↓reduceIte]
    constructor
    · intro h
      have habs : |x| ^ m = 1 := by rw [← abs_pow, h, abs_one]
      have hxabs : |x| = 1 := by
        rcases lt_trichotomy |x| 1 with hlt | heq | hgt
        · exfalso
          have h1 : |x| ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (abs_nonneg x) hm.ne'
          rw [one_pow, habs] at h1
          exact lt_irrefl _ h1
        · exact heq
        · exfalso
          have h1 : (1 : ℝ) ^ m < |x| ^ m := pow_lt_pow_left₀ hgt zero_le_one hm.ne'
          rw [one_pow, habs] at h1
          exact lt_irrefl _ h1
      exact eq_or_eq_neg_of_abs_eq hxabs
    · rintro (rfl | rfl)
      · exact one_pow m
      · exact he.neg_one_pow
  · simp only [he, ↓reduceIte]
    have hodd : Odd m := Nat.not_even_iff_odd.mp he
    constructor
    · intro h
      have habs : |x| ^ m = 1 := by rw [← abs_pow, h, abs_one]
      have hxabs : |x| = 1 := by
        rcases lt_trichotomy |x| 1 with hlt | heq | hgt
        · exfalso
          have h1 : |x| ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (abs_nonneg x) hm.ne'
          rw [one_pow, habs] at h1
          exact lt_irrefl _ h1
        · exact heq
        · exfalso
          have h1 : (1 : ℝ) ^ m < |x| ^ m := pow_lt_pow_left₀ hgt zero_le_one hm.ne'
          rw [one_pow, habs] at h1
          exact lt_irrefl _ h1
      rcases eq_or_eq_neg_of_abs_eq hxabs with rfl | rfl
      · rfl
      · rw [hodd.neg_one_pow] at h
        norm_num at h
    · rintro rfl; exact one_pow m

/-- The positive `m`-th root `rv(t^{1/m})` of `rv(t)` in `RealPuiseuxRV0`. -/
private def rvPosRoot (m : ℕ) (hm : 0 < m) : RealPuiseuxRV0 :=
  rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) (⟨m, hm⟩ : ℕ+))

/-- The negative `m`-th root `rv(-t^{1/m})` of `rv(t)` in `RealPuiseuxRV0`. -/
private def rvNegRoot (m : ℕ) (hm : 0 < m) : RealPuiseuxRV0 :=
  rv realPuiseuxValuationRing (-(puiseuxRoot (k := ℝ) (⟨m, hm⟩ : ℕ+)))

private theorem rvPosRoot_ne_zero (m : ℕ) (hm : 0 < m) : rvPosRoot m hm ≠ 0 :=
  rv_ne_zero_of_ne_zero (puiseuxRoot_ne_zero (k := ℝ) (⟨m, hm⟩ : ℕ+))

private theorem rvPosRoot_ne_rvNegRoot (m : ℕ) (hm : 0 < m) :
    rvPosRoot m hm ≠ rvNegRoot m hm := by
  let mPos : ℕ+ := ⟨m, hm⟩
  intro h
  have h1 := congrArg realPuiseuxRV0Equiv h
  rw [rvPosRoot, rvNegRoot,
    realPuiseuxRV0Equiv_rv_ne_zero (puiseuxRoot_ne_zero (k := ℝ) mPos),
    realPuiseuxRV0Equiv_rv_ne_zero (neg_ne_zero.mpr (puiseuxRoot_ne_zero (k := ℝ) mPos))] at h1
  have h2 := congrArg (fun p : Multiplicative ℚ × ℝˣ => (p.2 : ℝ))
    (WithZero.coe_injective h1)
  change ((puiseuxRoot (k := ℝ) mPos : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff =
    ((-(puiseuxRoot (k := ℝ) mPos) : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff at h2
  rw [Subfield.coe_neg, puiseuxRoot_coe (k := ℝ) mPos, HahnSeries.leadingCoeff_neg,
    HahnSeries.leadingCoeff_of_single] at h2
  norm_num at h2

private theorem rv_pow_eq_rv_uniformizer_iff {m : ℕ} (hm : 0 < m) (u : RealPuiseuxRV0) :
    u ^ m = rv realPuiseuxValuationRing puRUniformizer ↔
      (if Even m then u = rvPosRoot m hm ∨ u = rvNegRoot m hm else u = rvPosRoot m hm) := by
  let mPos : ℕ+ := ⟨m, hm⟩
  have hpos_pow : rvPosRoot m hm ^ m = rv realPuiseuxValuationRing puRUniformizer := by
    rw [rvPosRoot, ← rv_pow_realPuiseux]
    exact congrArg (rv realPuiseuxValuationRing) (puiseuxRoot_pow (k := ℝ) mPos)
  have hneg_pow : Even m → rvNegRoot m hm ^ m = rv realPuiseuxValuationRing puRUniformizer := by
    intro he
    rw [rvNegRoot, ← rv_pow_realPuiseux, he.neg_pow]
    exact congrArg (rv realPuiseuxValuationRing) (puiseuxRoot_pow (k := ℝ) mPos)
  constructor
  · intro h
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, rv0_zero_pow hm.ne'] at h
      exact rv_ne_zero_of_ne_zero puRUniformizer_ne_zero h.symm
    cases u using WithZero.recZeroCoe with
    | zero => exact absurd rfl hu0
    | coe a =>
      have h' := congrArg realPuiseuxRV0Equiv h
      rw [realPuiseuxRV0Equiv_pow, realPuiseuxRV0Equiv_rv_ne_zero puRUniformizer_ne_zero] at h'
      change WithZero.coe ((realPuiseuxRVEquiv a) ^ m) =
        WithZero.coe (realPuiseuxLeadingTerm
          (Units.mk0 puRUniformizer puRUniformizer_ne_zero)) at h'
      have heq := WithZero.coe_injective h'
      have hord : m • (realPuiseuxRVEquiv a).1.toAdd = (1 : ℚ) := by
        have h1 := congrArg (fun p : Multiplicative ℚ × ℝˣ => p.1.toAdd) heq
        change m • (realPuiseuxRVEquiv a).1.toAdd =
          (puRUniformizer : HahnSeries ℚ ℝ).order at h1
        rw [h1, puRUniformizer_eq_monomial, order_puiseuxMonomial_one]
      have hq : (realPuiseuxRVEquiv a).1.toAdd = 1 / (m : ℚ) := by
        have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        rw [nsmul_eq_mul] at hord
        field_simp [hmQ]
        linarith
      have hcoeff : ((realPuiseuxRVEquiv a).2 : ℝ) ^ m = 1 := by
        have h1 := congrArg (fun p : Multiplicative ℚ × ℝˣ => (p.2 : ℝ)) heq
        change ((realPuiseuxRVEquiv a).2 : ℝ) ^ m =
          (puRUniformizer : HahnSeries ℚ ℝ).leadingCoeff at h1
        rw [h1, puRUniformizer_eq_monomial, leadingCoeff_puiseuxMonomial_one]
      have hpos_eq : realPuiseuxRV0Equiv (rvPosRoot m hm) =
          WithZero.coe (Multiplicative.ofAdd (1 / (m : ℚ)), (1 : ℝˣ)) := by
        rw [rvPosRoot, realPuiseuxRV0Equiv_rv_ne_zero (puiseuxRoot_ne_zero (k := ℝ) mPos)]
        apply congrArg WithZero.coe
        apply Prod.ext
        · change Multiplicative.ofAdd ((puiseuxRoot (k := ℝ) mPos : RealPuiseux) :
              HahnSeries ℚ ℝ).order = Multiplicative.ofAdd (1 / (m : ℚ))
          rw [puiseuxRoot_coe (k := ℝ) mPos, HahnSeries.order_single one_ne_zero]
          rfl
        · apply Units.ext
          change ((puiseuxRoot (k := ℝ) mPos : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff = 1
          rw [puiseuxRoot_coe (k := ℝ) mPos, HahnSeries.leadingCoeff_of_single]
      have hneg_eq : realPuiseuxRV0Equiv (rvNegRoot m hm) =
          WithZero.coe (Multiplicative.ofAdd (1 / (m : ℚ)), (-1 : ℝˣ)) := by
        rw [rvNegRoot, realPuiseuxRV0Equiv_rv_ne_zero
          (neg_ne_zero.mpr (puiseuxRoot_ne_zero (k := ℝ) mPos))]
        apply congrArg WithZero.coe
        apply Prod.ext
        · change Multiplicative.ofAdd ((-(puiseuxRoot (k := ℝ) mPos) : RealPuiseux) :
              HahnSeries ℚ ℝ).order = Multiplicative.ofAdd (1 / (m : ℚ))
          rw [Subfield.coe_neg, puiseuxRoot_coe (k := ℝ) mPos, HahnSeries.order_neg,
            HahnSeries.order_single one_ne_zero]
          rfl
        · apply Units.ext
          change ((-(puiseuxRoot (k := ℝ) mPos) : RealPuiseux) :
              HahnSeries ℚ ℝ).leadingCoeff = -1
          rw [Subfield.coe_neg, puiseuxRoot_coe (k := ℝ) mPos, HahnSeries.leadingCoeff_neg,
            HahnSeries.leadingCoeff_of_single]
      have hc := (real_pow_eq_one_iff hm ((realPuiseuxRVEquiv a).2 : ℝ)).mp hcoeff
      by_cases he : Even m
      · simp only [he, ↓reduceIte] at hc ⊢
        rcases hc with hc1 | hcm1
        · left
          apply realPuiseuxRV0Equiv.injective
          rw [hpos_eq]
          change WithZero.coe (realPuiseuxRVEquiv a) = _
          apply congrArg WithZero.coe
          apply Prod.ext
          · exact Equiv.injective Multiplicative.toAdd hq
          · exact Units.ext hc1
        · right
          apply realPuiseuxRV0Equiv.injective
          rw [hneg_eq]
          change WithZero.coe (realPuiseuxRVEquiv a) = _
          apply congrArg WithZero.coe
          apply Prod.ext
          · exact Equiv.injective Multiplicative.toAdd hq
          · exact Units.ext hcm1
      · simp only [he, ↓reduceIte] at hc ⊢
        apply realPuiseuxRV0Equiv.injective
        rw [hpos_eq]
        change WithZero.coe (realPuiseuxRVEquiv a) = _
        apply congrArg WithZero.coe
        apply Prod.ext
        · exact Equiv.injective Multiplicative.toAdd hq
        · exact Units.ext hc
  · by_cases he : Even m
    · simp only [he, ↓reduceIte]
      rintro (rfl | rfl)
      · exact hpos_pow
      · exact hneg_pow he
    · simp only [he, ↓reduceIte]
      rintro rfl
      exact hpos_pow

private theorem rvSingleton_equiv_point (r : RealPuiseuxRV0) :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    RVDefinablyEquivalent MOrd SOrd.carrier
      ({fun _ : Fin 1 => r} : Set (Fin 1 → RealPuiseuxRV0))
      (residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow SOrd).carrier := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let A : Set (Fin 1 → RealPuiseuxRV0) := {fun _ : Fin 1 => r}
  let PtCar : Set (Fin 1 → RealPuiseuxRV0) := {fun _ : Fin 1 => (1 : RealPuiseuxRV0)}
  change RVDefinablyEquivalent MOrd SOrd.carrier A PtCar
  let e : A ≃ PtCar :=
    { toFun := fun _ => ⟨fun _ => 1, rfl⟩
      invFun := fun _ => ⟨fun _ => r, rfl⟩
      left_inv := fun x => Subtype.ext (x.property : x.val = fun _ => r).symm
      right_inv := fun y => Subtype.ext (y.property : y.val = fun _ => 1).symm }
  refine ⟨e, ?_⟩
  let xi : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inl 0))
  let yi : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inr 0))
  let pr : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv :=
    .var (.inl ⟨r, Set.mem_univ _⟩)
  let p1 : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv :=
    .var (.inl ⟨1, Set.mem_univ _⟩)
  have hEq : rvGraph (X := PuiSort) (fun x : A => (e x).val) =
      {a : ∀ s, RVVariables (Fin 1 ⊕ Fin 1) s → PuiSort s |
        a .rv ∈ ({w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | w (.inl 0) = r} ∩
          {w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | w (.inr 0) = 1})} := by
    ext a
    simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, hx, hy⟩
      have hx0 : x.val 0 = r := congrFun x.property 0
      exact ⟨(congrFun hx 0).symm.trans hx0, (congrFun hy 0).symm⟩
    · rintro ⟨hr, h1⟩
      have hmem : a .rv ∘ Sum.inl ∈ A := funext fun i => by
        rw [Fin.fin_one_eq_zero i]; exact hr
      refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext fun j => ?_⟩
      exact (Fin.fin_one_eq_zero j).symm ▸ h1.symm
  rw [hEq]
  exact isRVSet_inter
    ⟨SortedFormula.equal xi pr, fun _ => Iff.rfl⟩
    ⟨SortedFormula.equal yi p1, fun _ => Iff.rfl⟩

/-- Binary VF carrier in `MixedVariables 2 (Fin 0)` associated to a subset of `puR²`. -/
def binaryVFCarrier (S : Set (Fin 2 → RealPuiseux)) :
    Set (SortedAssignment PuiSort (MixedVariables 2 (Fin 0))) :=
  {a | a .vf ∈ S}

/-- Build a `VFObject` of dimension at most `2` from a definable subset of `puR²`. -/
def binaryVFObject (S : Set (Fin 2 → RealPuiseux))
    (hS : SortedDefinableOver MOrd SOrd.carrier (binaryVFCarrier S)) :
    letI : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux
    VFObject MOrd SOrd :=
  letI : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux
  ⟨2,
    { vfArity := 2
      rvArity := 0
      carrier := binaryVFCarrier S
      definable := hS
      dimension := ambient_vf_dimension_bound _
      finiteFibers := fun _ => Set.toFinite _ }⟩

/-- Cartesian product of two degree-`1`, arity-`1` `RVObject`s with identity labels. -/
private def rvObjProd11
    (U V : RVObject MOrd SOrd 1) (hUar : U.arity = 1) (hVar : V.arity = 1)
    (hUlab : ∀ a : U.carrier, U.label a = fun i => a.val (Fin.cast hUar.symm i))
    (hVlab : ∀ b : V.carrier, V.label b = fun j => b.val (Fin.cast hVar.symm j)) :
    RVObject MOrd SOrd 2 := by
  let eU : Fin U.arity → Fin 2 := fun i => Fin.castAdd 1 (Fin.cast hUar i)
  let eV : Fin V.arity → Fin 2 := fun j => Fin.natAdd 1 (Fin.cast hVar j)
  let C : Set (Fin 2 → RealPuiseuxRV0) :=
    {y | y ∘ eU ∈ U.carrier ∧ y ∘ eV ∈ V.carrier}
  have hC : isRVSet MOrd SOrd C :=
    (isRVSet_precomp eU U.definable).inter (isRVSet_precomp eV V.definable)
  refine
    { arity := 2
      carrier := C
      definable := hC
      label := fun y => y.val
      graph := definable_identity_label MOrd SOrd hC
      nonzero := fun y j => by
        fin_cases j
        · have hu := U.nonzero ⟨y.val ∘ eU, y.property.1⟩ 0
          rw [hUlab] at hu
          exact hu
        · have hv := V.nonzero ⟨y.val ∘ eV, y.property.2⟩ 0
          rw [hVlab] at hv
          exact hv
      finiteFibers := fun z =>
        (Set.finite_singleton z).preimage Subtype.val_injective.injOn }

private theorem objectClass_rvObjProd11
    (U V : RVObject MOrd SOrd 1) (hUar : U.arity = 1) (hVar : V.arity = 1)
    (hUlab : ∀ a : U.carrier, U.label a = fun i => a.val (Fin.cast hUar.symm i))
    (hVlab : ∀ b : V.carrier, V.label b = fun j => b.val (Fin.cast hVar.symm j)) :
    objectClass MOrd SOrd ⟨2, rvObjProd11 U V hUar hVar hUlab hVlab⟩ =
      objectClass MOrd SOrd ⟨1, U⟩ * objectClass MOrd SOrd ⟨1, V⟩ := by
  let e : Fin U.arity ⊕ Fin V.arity ≃ Fin 2 :=
    (Equiv.sumCongr (finCongr hUar) (finCongr hVar)).trans finSumFinEquiv
  have heqv : RVDefinablyEquivalent MOrd SOrd.carrier
      (productSet U.carrier V.carrier)
      (rvObjProd11 U V hUar hVar hUlab hVlab).carrier := by
    have h := rv_reindex_equivalent MOrd SOrd e.symm
      (productSet U.carrier V.carrier) (rv_product_definable U.definable V.definable)
    have hcar : (rvObjProd11 U V hUar hVar hUlab hVlab).carrier =
        {y : Fin 2 → RealPuiseuxRV0 | y ∘ e.symm.symm ∈ productSet U.carrier V.carrier} := by
      ext y
      change (y ∘ (fun i => Fin.castAdd 1 (Fin.cast hUar i)) ∈ U.carrier ∧
          y ∘ (fun j => Fin.natAdd 1 (Fin.cast hVar j)) ∈ V.carrier) ↔
        y ∘ e ∈ productSet U.carrier V.carrier
      simp only [productSet, Set.mem_ofPred_eq]
      rfl
    rw [hcar]
    exact h
  exact scissors_sound MOrd SOrd
    (RVRelation.prod U V (rvObjProd11 U V hUar hVar hUlab hVlab) heqv)

end Example419

open Example419

/-! ### Part 5 · T-convex Milnor fiber `𝒳¹_T`, target set, and monomial bijection -/

/-- The real nonarchimedean Milnor fiber
`𝒳¹_T = {(x, y) ∈ puR² | x, y ∈ 𝓜, rv(x^p y^q) = rv(t)}` in `puR²`. -/
def example419TSet (p q : ℕ) : Set (Fin 2 → RealPuiseux) :=
  {x | x 0 ∈ realPuiseuxValuationRing.nonunits ∧
    x 1 ∈ realPuiseuxValuationRing.nonunits ∧
    rv realPuiseuxValuationRing (x 0 ^ p * x 1 ^ q) =
      rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1)}

theorem example419TSet_definable (p q : ℕ) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (binaryVFCarrier (example419TSet p q)) := by
  let x0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .vf :=
    .var (.inr (0 : Fin 2))
  let x1 : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .vf :=
    .var (.inr (1 : Fin 2))
  let rvt : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .rv :=
    .var (.inl ⟨rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1), Set.mem_univ _⟩)
  refine ⟨ordAnd (ordAnd (.equal (ordRvOf (ordVfAdd x0 ordVfOne)) ordRvOne)
        (.equal (ordRvOf (ordVfAdd x1 ordVfOne)) ordRvOne))
      (.equal (ordRvOf (ordVfMul (ordVfPow p x0) (ordVfPow q x1))) rvt), fun a => ?_⟩
  simp only [binaryVFCarrier, example419TSet, Set.mem_ofPred_eq, realize_ordAnd,
    SortedFormula.realize, realize_ordRvOf, realize_ordVfAdd, realize_ordVfOne, realize_ordRvOne,
    realize_ordVfMul, realize_ordVfPow, TConvexIntegral.mem_nonunits_iff_rv_add_one]
  tauto

/-- The real nonarchimedean Milnor fiber `𝒳¹_T` as a `TVF_*` object over `puR`. -/
def example419TVFObj (p q : ℕ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  binaryVFObject (example419TSet p q) (example419TSet_definable p q)

/-- The target set
`{(u, w) ∈ (puR^×)² | rv(u^m) = rv(t), c / (m p') < v(w) < d / (m q')}` in `puR²`. -/
def example419TTargetSet (p q : ℕ) (c d : ℤ) : Set (Fin 2 → RealPuiseux) :=
  {z | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧
    rv realPuiseuxValuationRing (z 0 ^ Nat.gcd p q) =
      rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1) ∧
    (((c : ℚ) / (p : ℚ) : ℚ) : WithTop ℚ) < (z 1 : HahnSeries ℚ ℝ).orderTop ∧
    (z 1 : HahnSeries ℚ ℝ).orderTop < (((d : ℚ) / (q : ℚ) : ℚ) : WithTop ℚ)}

theorem example419TTargetSet_definable (p q : ℕ) (hp : 0 < p) (c d : ℤ) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (binaryVFCarrier (example419TTargetSet p q c d)) := by
  let α : RealPuiseux := puiseuxMonomial ((c : ℚ) / (p : ℚ)) 1
  let β : RealPuiseux := puiseuxMonomial ((d : ℚ) / (q : ℚ)) 1
  have hα0 : α ≠ 0 := puiseuxMonomial_one_ne_zero _
  let u0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .vf :=
    .var (.inr (0 : Fin 2))
  let w0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .vf :=
    .var (.inr (1 : Fin 2))
  let αP : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .vf :=
    .var (.inl ⟨α, Set.mem_univ _⟩)
  let βP : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .vf :=
    .var (.inl ⟨β, Set.mem_univ _⟩)
  let rvt : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables 2 (Fin 0) s) .rv :=
    .var (.inl ⟨rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1), Set.mem_univ _⟩)
  refine ⟨ordAnd (ordAnd (ordNot (.equal w0 ordVfZero))
        (.equal (ordRvOf (ordVfPow (Nat.gcd p q) u0)) rvt))
      (ordAnd (.equal (ordRvOf (ordVfAdd (ordVfMul w0 (ordVfInv αP)) ordVfOne)) ordRvOne)
        (.equal (ordRvOf (ordVfAdd (ordVfMul βP (ordVfInv w0)) ordVfOne)) ordRvOne)),
      fun a => ?_⟩
  simp only [binaryVFCarrier, example419TTargetSet, Set.mem_ofPred_eq, realize_ordAnd,
    realize_ordNot, SortedFormula.realize, realize_ordVfZero, realize_ordRvOf, realize_ordVfPow,
    realize_ordVfAdd, realize_ordVfMul, realize_ordVfInv, realize_ordVfOne, realize_ordRvOne,
    ← TConvexIntegral.mem_nonunits_iff_rv_add_one]
  change (a .vf 0 ≠ 0 ∧ a .vf 1 ≠ 0 ∧
      rv realPuiseuxValuationRing (a .vf 0 ^ Nat.gcd p q) =
        rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1) ∧
      (((c : ℚ) / (p : ℚ) : ℚ) : WithTop ℚ) < (a .vf 1 : HahnSeries ℚ ℝ).orderTop ∧
      (a .vf 1 : HahnSeries ℚ ℝ).orderTop < (((d : ℚ) / (q : ℚ) : ℚ) : WithTop ℚ)) ↔
    ((a .vf 1 ≠ 0 ∧
      rv realPuiseuxValuationRing (a .vf 0 ^ Nat.gcd p q) =
        rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1)) ∧
      a .vf 1 * α⁻¹ ∈ realPuiseuxValuationRing.nonunits ∧
      β * (a .vf 1)⁻¹ ∈ realPuiseuxValuationRing.nonunits)
  have hm0 : Nat.gcd p q ≠ 0 := (Example419Puiseux.gcd_pos hp).ne'
  constructor
  · rintro ⟨_, hw0, hrv, hgt, hlt⟩
    refine ⟨⟨hw0, hrv⟩, ?_, ?_⟩
    · rw [← valuation_div_lt_one_iff hα0, realPuiseuxValuationRing_valuation_lt_iff,
        orderTop_puiseuxMonomial_one]
      exact hgt
    · rw [← valuation_div_lt_one_iff hw0, realPuiseuxValuationRing_valuation_lt_iff,
        orderTop_puiseuxMonomial_one]
      exact hlt
  · rintro ⟨⟨hw0, hrv⟩, h1, h2⟩
    have hu0 : a .vf 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow hm0, map_zero] at hrv
      exact rv_ne_zero_of_ne_zero puRUniformizer_ne_zero hrv.symm
    rw [← valuation_div_lt_one_iff hα0, realPuiseuxValuationRing_valuation_lt_iff,
      orderTop_puiseuxMonomial_one] at h1
    rw [← valuation_div_lt_one_iff hw0, realPuiseuxValuationRing_valuation_lt_iff,
      orderTop_puiseuxMonomial_one] at h2
    exact ⟨hu0, hw0, hrv, h1, h2⟩

/-- The target set as a `TVF_*` object over `puR`. -/
def example419TTargetVFObj (p q : ℕ) (hp : 0 < p) (c d : ℤ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  binaryVFObject (example419TTargetSet p q c d) (example419TTargetSet_definable p q hp c d)

/-- Explicit monomial bijection `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)` with inverse
`(u, w) ↦ (u^d w^{-q'}, u^{-c} w^{p'})` between `𝒳¹_T` and the target set over `puR`. -/
def example419MonomialEquiv (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    binaryVFCarrier (example419TSet p q) ≃ binaryVFCarrier (example419TTargetSet p q c d) := by
  let m := Nat.gcd p q
  let p' := p / m
  let q' := q / m
  have hm : 0 < m := Example419Puiseux.gcd_pos hp
  have hp_eq : m * p' = p := Example419Puiseux.gcd_mul_div_left p q
  have hq_eq : m * q' = q := Example419Puiseux.gcd_mul_div_right p q
  have hcdQ : (p' : ℚ) * (d : ℚ) - (q' : ℚ) * (c : ℚ) = 1 := by
    have h := congrArg (Int.cast (R := ℚ)) hcd
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h
  have hfwd : ∀ x : Fin 2 → RealPuiseux, x ∈ example419TSet p q →
      ![x 0 ^ p' * x 1 ^ q', x 0 ^ c * x 1 ^ d] ∈ example419TTargetSet p q c d := by
    intro x ⟨hxM, hyM, hrv⟩
    obtain ⟨hxy0, hxy_ord⟩ := rv_eq_rv_uniformizer_order hrv
    have hx0 : x 0 ≠ 0 := fun h => hxy0 (by rw [h, zero_pow hp.ne', zero_mul])
    have hy0 : x 1 ≠ 0 := fun h => hxy0 (by rw [h, zero_pow hq.ne', mul_zero])
    have hu0 : x 0 ^ p' * x 1 ^ q' ≠ 0 :=
      mul_ne_zero (pow_ne_zero p' hx0) (pow_ne_zero q' hy0)
    have hw0 : x 0 ^ c * x 1 ^ d ≠ 0 :=
      mul_ne_zero (zpow_ne_zero c hx0) (zpow_ne_zero d hy0)
    have hum : (x 0 ^ p' * x 1 ^ q') ^ m = x 0 ^ p * x 1 ^ q := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p' m, mul_comm q' m, hp_eq, hq_eq]
    have hrv_u : rv realPuiseuxValuationRing ((x 0 ^ p' * x 1 ^ q') ^ m) =
        rv realPuiseuxValuationRing puRUniformizer := hum ▸ hrv
    have hvx : 0 < (x 0 : HahnSeries ℚ ℝ).order := (mem_nonunits_iff_order_pos hx0).mp hxM
    have hvy : 0 < (x 1 : HahnSeries ℚ ℝ).order := (mem_nonunits_iff_order_pos hy0).mp hyM
    have hsum : (p : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
        (q : ℚ) * (x 1 : HahnSeries ℚ ℝ).order = 1 := by
      rw [order_mul_realPuiseux (pow_ne_zero p hx0) (pow_ne_zero q hy0),
        order_pow_realPuiseux hx0 p, order_pow_realPuiseux hy0 q] at hxy_ord
      exact hxy_ord
    have hvw : ((x 0 ^ c * x 1 ^ d : RealPuiseux) : HahnSeries ℚ ℝ).order =
        (c : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
          (d : ℚ) * (x 1 : HahnSeries ℚ ℝ).order := by
      rw [order_mul_realPuiseux (zpow_ne_zero c hx0) (zpow_ne_zero d hy0),
        order_zpow_realPuiseux hx0 c, order_zpow_realPuiseux hy0 d]
    have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
    have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
    have hpQ_eq : (p : ℚ) = (m : ℚ) * (p' : ℚ) := by exact_mod_cast hp_eq.symm
    have hqQ_eq : (q : ℚ) = (m : ℚ) * (q' : ℚ) := by exact_mod_cast hq_eq.symm
    have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    have hgt : (c : ℚ) / (p : ℚ) <
        ((x 0 ^ c * x 1 ^ d : RealPuiseux) : HahnSeries ℚ ℝ).order := by
      rw [div_lt_iff₀ hpQ, hvw]
      have hdiff : ((c : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
            (d : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) * (p : ℚ) - (c : ℚ) =
          (m : ℚ) * (x 1 : HahnSeries ℚ ℝ).order := by
        calc
          ((c : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
              (d : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) * (p : ℚ) - (c : ℚ)
            = ((c : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
                (d : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) * (p : ℚ) -
              (c : ℚ) * ((p : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
                (q : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) := by rw [hsum, mul_one]
          _ = ((p : ℚ) * (d : ℚ) - (q : ℚ) * (c : ℚ)) *
                (x 1 : HahnSeries ℚ ℝ).order := by ring
          _ = (m : ℚ) * ((p' : ℚ) * (d : ℚ) - (q' : ℚ) * (c : ℚ)) *
                (x 1 : HahnSeries ℚ ℝ).order := by rw [hpQ_eq, hqQ_eq]; ring
          _ = (m : ℚ) * (x 1 : HahnSeries ℚ ℝ).order := by rw [hcdQ, mul_one]
      have hpos : 0 < (m : ℚ) * (x 1 : HahnSeries ℚ ℝ).order := mul_pos hmQ hvy
      linarith
    have hlt : ((x 0 ^ c * x 1 ^ d : RealPuiseux) : HahnSeries ℚ ℝ).order <
        (d : ℚ) / (q : ℚ) := by
      rw [lt_div_iff₀ hqQ, hvw]
      have hdiff : (d : ℚ) - ((c : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
            (d : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) * (q : ℚ) =
          (m : ℚ) * (x 0 : HahnSeries ℚ ℝ).order := by
        calc
          (d : ℚ) - ((c : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
              (d : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) * (q : ℚ)
            = (d : ℚ) * ((p : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
                (q : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) -
              ((c : ℚ) * (x 0 : HahnSeries ℚ ℝ).order +
                (d : ℚ) * (x 1 : HahnSeries ℚ ℝ).order) * (q : ℚ) := by rw [hsum, mul_one]
          _ = ((p : ℚ) * (d : ℚ) - (q : ℚ) * (c : ℚ)) *
                (x 0 : HahnSeries ℚ ℝ).order := by ring
          _ = (m : ℚ) * ((p' : ℚ) * (d : ℚ) - (q' : ℚ) * (c : ℚ)) *
                (x 0 : HahnSeries ℚ ℝ).order := by rw [hpQ_eq, hqQ_eq]; ring
          _ = (m : ℚ) * (x 0 : HahnSeries ℚ ℝ).order := by rw [hcdQ, mul_one]
      have hpos : 0 < (m : ℚ) * (x 0 : HahnSeries ℚ ℝ).order := mul_pos hmQ hvx
      linarith
    have hordTop : ((x 0 ^ c * x 1 ^ d : RealPuiseux) : HahnSeries ℚ ℝ).orderTop =
        (((x 0 ^ c * x 1 ^ d : RealPuiseux) : HahnSeries ℚ ℝ).order : WithTop ℚ) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hw0)).symm
    refine ⟨hu0, hw0, hrv_u, ?_, ?_⟩
    · change (((c : ℚ) / (p : ℚ) : ℚ) : WithTop ℚ) <
        ((x 0 ^ c * x 1 ^ d : RealPuiseux) : HahnSeries ℚ ℝ).orderTop
      rw [hordTop, WithTop.coe_lt_coe]
      exact hgt
    · change ((x 0 ^ c * x 1 ^ d : RealPuiseux) : HahnSeries ℚ ℝ).orderTop <
        (((d : ℚ) / (q : ℚ) : ℚ) : WithTop ℚ)
      rw [hordTop, WithTop.coe_lt_coe]
      exact hlt
  have hbwd : ∀ z : Fin 2 → RealPuiseux, z ∈ example419TTargetSet p q c d →
      ![z 0 ^ d * z 1 ^ (-(q' : ℤ)), z 0 ^ (-c) * z 1 ^ p'] ∈ example419TSet p q := by
    intro z ⟨hu0, hw0, hrv, hgt, hlt⟩
    obtain ⟨_, hum_ord⟩ := rv_eq_rv_uniformizer_order hrv
    rw [order_pow_realPuiseux hu0 m] at hum_ord
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hw0),
      WithTop.coe_lt_coe] at hgt hlt
    let x := z 0 ^ d * z 1 ^ (-(q' : ℤ))
    let y := z 0 ^ (-c) * z 1 ^ p'
    have hx0 : x ≠ 0 := mul_ne_zero (zpow_ne_zero d hu0) (zpow_ne_zero (-(q' : ℤ)) hw0)
    have hy0 : y ≠ 0 := mul_ne_zero (zpow_ne_zero (-c) hu0) (pow_ne_zero p' hw0)
    have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
    have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
    have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    have hpQ_eq : (p : ℚ) = (m : ℚ) * (p' : ℚ) := by exact_mod_cast hp_eq.symm
    have hqQ_eq : (q : ℚ) = (m : ℚ) * (q' : ℚ) := by exact_mod_cast hq_eq.symm
    have hvx : 0 < (x : HahnSeries ℚ ℝ).order := by
      have hox : (x : HahnSeries ℚ ℝ).order =
          (d : ℚ) * (z 0 : HahnSeries ℚ ℝ).order -
            (q' : ℚ) * (z 1 : HahnSeries ℚ ℝ).order := by
        dsimp only [x]
        rw [order_mul_realPuiseux (zpow_ne_zero d hu0) (zpow_ne_zero (-(q' : ℤ)) hw0),
          order_zpow_realPuiseux hu0 d, order_zpow_realPuiseux hw0 (-(q' : ℤ))]
        push_cast; ring
      rw [hox]
      have hlt' := (lt_div_iff₀ hqQ).mp hlt
      have hm_mul : (m : ℚ) * ((d : ℚ) * (z 0 : HahnSeries ℚ ℝ).order -
            (q' : ℚ) * (z 1 : HahnSeries ℚ ℝ).order) =
          (d : ℚ) - (z 1 : HahnSeries ℚ ℝ).order * (q : ℚ) := by
        calc
          (m : ℚ) * ((d : ℚ) * (z 0 : HahnSeries ℚ ℝ).order -
              (q' : ℚ) * (z 1 : HahnSeries ℚ ℝ).order)
            = (d : ℚ) * ((m : ℚ) * (z 0 : HahnSeries ℚ ℝ).order) -
              (z 1 : HahnSeries ℚ ℝ).order * ((m : ℚ) * (q' : ℚ)) := by ring
          _ = (d : ℚ) - (z 1 : HahnSeries ℚ ℝ).order * (q : ℚ) := by
              rw [hum_ord, mul_one, ← hqQ_eq]
      nlinarith
    have hvy : 0 < (y : HahnSeries ℚ ℝ).order := by
      have hoy : (y : HahnSeries ℚ ℝ).order =
          -(c : ℚ) * (z 0 : HahnSeries ℚ ℝ).order +
            (p' : ℚ) * (z 1 : HahnSeries ℚ ℝ).order := by
        dsimp only [y]
        rw [order_mul_realPuiseux (zpow_ne_zero (-c) hu0) (pow_ne_zero p' hw0),
          order_zpow_realPuiseux hu0 (-c), order_pow_realPuiseux hw0 p']
        push_cast; ring
      rw [hoy]
      have hgt' := (div_lt_iff₀ hpQ).mp hgt
      have hm_mul : (m : ℚ) * (-(c : ℚ) * (z 0 : HahnSeries ℚ ℝ).order +
            (p' : ℚ) * (z 1 : HahnSeries ℚ ℝ).order) =
          (z 1 : HahnSeries ℚ ℝ).order * (p : ℚ) - (c : ℚ) := by
        calc
          (m : ℚ) * (-(c : ℚ) * (z 0 : HahnSeries ℚ ℝ).order +
              (p' : ℚ) * (z 1 : HahnSeries ℚ ℝ).order)
            = (z 1 : HahnSeries ℚ ℝ).order * ((m : ℚ) * (p' : ℚ)) -
              (c : ℚ) * ((m : ℚ) * (z 0 : HahnSeries ℚ ℝ).order) := by ring
          _ = (z 1 : HahnSeries ℚ ℝ).order * (p : ℚ) - (c : ℚ) := by
              rw [hum_ord, mul_one, ← hpQ_eq]
      nlinarith
    have hxy : x ^ p * y ^ q = z 0 ^ m := by
      have hinv := (Example419Puiseux.monomial_inv_right hcd hu0 hw0).1
      calc
        x ^ p * y ^ q = x ^ (p' * m) * y ^ (q' * m) := by
          rw [mul_comm p' m, mul_comm q' m, hp_eq, hq_eq]
        _ = (x ^ p' * y ^ q') ^ m := by rw [pow_mul, pow_mul, ← mul_pow]
        _ = z 0 ^ m := by rw [hinv]
    refine ⟨(mem_nonunits_iff_order_pos hx0).mpr hvx,
      (mem_nonunits_iff_order_pos hy0).mpr hvy, ?_⟩
    change rv realPuiseuxValuationRing (x ^ p * y ^ q) = _
    rw [hxy]
    exact hrv
  exact
    { toFun := fun a =>
        ⟨fun s => match s with
          | .vf => ![a.val .vf 0 ^ p' * a.val .vf 1 ^ q', a.val .vf 0 ^ c * a.val .vf 1 ^ d]
          | .rv => Fin.elim0,
         hfwd (a.val .vf) a.property⟩
      invFun := fun b =>
        ⟨fun s => match s with
          | .vf => ![b.val .vf 0 ^ d * b.val .vf 1 ^ (-(q' : ℤ)),
              b.val .vf 0 ^ (-c) * b.val .vf 1 ^ p']
          | .rv => Fin.elim0,
         hbwd (b.val .vf) b.property⟩
      left_inv := fun a => by
        obtain ⟨hxy0, _⟩ := rv_eq_rv_uniformizer_order a.property.2.2
        have hx0 : a.val .vf 0 ≠ 0 := fun h => hxy0 (by rw [h, zero_pow hp.ne', zero_mul])
        have hy0 : a.val .vf 1 ≠ 0 := fun h => hxy0 (by rw [h, zero_pow hq.ne', mul_zero])
        have hinv := Example419Puiseux.monomial_inv_left hcd hx0 hy0
        apply Subtype.ext; funext s i
        cases s with
        | vf => fin_cases i <;> [exact hinv.1; exact hinv.2]
        | rv => exact i.elim0
      right_inv := fun b => by
        have hinv := Example419Puiseux.monomial_inv_right hcd b.property.1 b.property.2.1
        apply Subtype.ext; funext s i
        cases s with
        | vf => fin_cases i <;> [exact hinv.1; exact hinv.2]
        | rv => exact i.elim0 }

theorem example419MonomialEquiv_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1)
    (a : binaryVFCarrier (example419TSet p q)) :
    (example419MonomialEquiv p q hp hq c d hcd a).val .vf =
      ![a.val .vf 0 ^ (p / Nat.gcd p q) * a.val .vf 1 ^ (q / Nat.gcd p q),
        a.val .vf 0 ^ c * a.val .vf 1 ^ d] := rfl

theorem example419MonomialEquiv_symm_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1)
    (b : binaryVFCarrier (example419TTargetSet p q c d)) :
    ((example419MonomialEquiv p q hp hq c d hcd).symm b).val .vf =
      ![b.val .vf 0 ^ d * b.val .vf 1 ^ (-((q / Nat.gcd p q : ℕ) : ℤ)),
        b.val .vf 0 ^ (-c) * b.val .vf 1 ^ (p / Nat.gcd p q)] := rfl

theorem example419MonomialEquiv_definable (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    DefinableRelation realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (fun a b => ∃ ha : a ∈ binaryVFCarrier (example419TSet p q),
        (example419MonomialEquiv p q hp hq c d hcd ⟨a, ha⟩).val = b) := by
  let p' := p / Nat.gcd p q
  let q' := q / Nat.gcd p q
  unfold DefinableRelation
  let W := SumVariables (MixedVariables 2 (Fin 0)) (MixedVariables 2 (Fin 0))
  have hEq : {w : SortedAssignment PuiSort W |
        ∃ ha : (fun s => w s ∘ Sum.inl) ∈ binaryVFCarrier (example419TSet p q),
          (example419MonomialEquiv p q hp hq c d hcd ⟨fun s => w s ∘ Sum.inl, ha⟩).val =
            fun s => w s ∘ Sum.inr} =
      {w : SortedAssignment PuiSort W |
        (fun s => w s ∘ Sum.inl) ∈ binaryVFCarrier (example419TSet p q)} ∩
      ({w : SortedAssignment PuiSort W |
          w .vf (.inr 0) = w .vf (.inl 0) ^ p' * w .vf (.inl 1) ^ q'} ∩
        {w : SortedAssignment PuiSort W |
          w .vf (.inr 1) = w .vf (.inl 0) ^ c * w .vf (.inl 1) ^ d}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨ha, h⟩
      exact ⟨ha, (congrFun (congrFun h .vf) 0).symm, (congrFun (congrFun h .vf) 1).symm⟩
    · rintro ⟨ha, h0, h1⟩
      refine ⟨ha, ?_⟩
      funext s i
      cases s with
      | vf => fin_cases i <;> [exact h0.symm; exact h1.symm]
      | rv => exact i.elim0
  rw [hEq]
  refine ((example419TSet_definable p q).pullback_relabel (fun _ => Sum.inl)).inter ?_
  let xL0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ W s) .vf := .var (.inr (.inl 0))
  let xL1 : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ W s) .vf := .var (.inr (.inl 1))
  let xR0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ W s) .vf := .var (.inr (.inr 0))
  let xR1 : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ W s) .vf := .var (.inr (.inr 1))
  refine SortedDefinableOver.inter ?_ ?_
  · refine ⟨.equal xR0 (ordVfMul (ordVfPow p' xL0) (ordVfPow q' xL1)), fun w => ?_⟩
    simp only [SortedFormula.realize, realize_ordVfMul, realize_ordVfPow]
    rfl
  · refine ⟨.equal xR1 (ordVfMul (ordVfZPow c xL0) (ordVfZPow d xL1)), fun w => ?_⟩
    simp only [SortedFormula.realize, realize_ordVfMul, realize_ordVfZPow]
    rfl

/-- Definable monomial bijection `(x, y) ↦ (x^{p'} y^{q'}, x^c y^d)` between `𝒳¹_T` and the
target set over `puR`. -/
theorem example419_monomial_definable_bijection (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (binaryVFCarrier (example419TSet p q))
      (binaryVFCarrier (example419TTargetSet p q c d)) :=
  ⟨example419MonomialEquiv p q hp hq c d hcd,
    example419MonomialEquiv_definable p q hp hq c d hcd⟩

/-! ### Part 6 · Residue object `U_T` in `TRES[1]` and signed-value interval `I_T` in `TΓ[1]` -/

/-- Carrier `{u ∈ RV(puR) | u^m = rv(t)}` of `U_T`. -/
def example419TRESCarrier (m : ℕ) : Set (Fin 1 → RealPuiseuxRV0) :=
  {u | (u 0) ^ m = rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1)}

theorem example419TRESCarrier_definable (m : ℕ) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase (example419TRESCarrier m) := by
  let u0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
  let rvt : SortedTerm orderedFieldLanguage ℚ
      (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv :=
    .var (.inl ⟨rv realPuiseuxValuationRing (puiseuxRoot (k := ℝ) 1), Set.mem_univ _⟩)
  refine ⟨.equal (ordRvPow m u0) rvt, fun a => ?_⟩
  simp only [example419TRESCarrier, Set.mem_ofPred_eq, SortedFormula.realize, realize_ordRvPow]
  rfl

/-- The `TRES[1]` object `U_T = {u ∈ RV(puR) | u^m = rv(t)}`. -/
def example419TRESObj (m : ℕ) (hm : 0 < m) :
    RVObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase 1 where
  arity := 1
  carrier := example419TRESCarrier m
  definable := example419TRESCarrier_definable m
  label u := u.val
  graph := definable_identity_label realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (example419TRESCarrier_definable m)
  nonzero u i := by
    rw [Fin.fin_one_eq_zero i]
    intro h0
    change u.val 0 = (0 : RealPuiseuxRV0) at h0
    have hu := u.property
    change (u.val 0) ^ m = rv realPuiseuxValuationRing puRUniformizer at hu
    rw [h0, rv0_zero_pow hm.ne'] at hu
    exact rv_ne_zero_of_ne_zero puRUniformizer_ne_zero hu.symm
  finiteFibers z := (Set.finite_singleton z).preimage Subtype.val_injective.injOn

theorem example419TRESObj_isResidue (m : ℕ) (hm : 0 < m) :
    (example419TRESObj m hm).IsResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      realPuiseuxSignedLabel := by
  have hsub : (example419TRESObj m hm).carrier ⊆
      ({fun _ : Fin 1 => rvPosRoot m hm, fun _ : Fin 1 => rvNegRoot m hm} :
        Set (Fin 1 → RealPuiseuxRV0)) := by
    intro (u : Fin 1 → RealPuiseuxRV0) hu
    have h := (rv_pow_eq_rv_uniformizer_iff hm (u 0)).mp hu
    by_cases he : Even m
    · simp only [he, ↓reduceIte] at h
      rcases h with h1 | h2
      · left; funext i; rw [Fin.fin_one_eq_zero i]; exact h1
      · right; funext i; rw [Fin.fin_one_eq_zero i]; exact h2
    · simp only [he, ↓reduceIte] at h
      left; funext i; rw [Fin.fin_one_eq_zero i]; exact h
  have hfin : (example419TRESObj m hm).carrier.Finite :=
    ((Set.finite_singleton _).insert _).subset hsub
  have _ : Finite (example419TRESObj m hm).carrier := hfin.to_subtype
  exact Set.finite_range _

/-- Class `x_U = [U_T]` in `K TRES[*]`. -/
def example419TRESClass (m : ℕ) (hm : 0 < m) : KTRESStar :=
  SemiringGroupification.of KPlusTRESStar
    (residueClass (example419TRESObj m hm) (example419TRESObj_isResidue m hm))

theorem example419TRESClass_mem_graded (m : ℕ) (hm : 0 < m) :
    example419TRESClass m hm ∈ KTRESGraded 1 :=
  AddSubgroup.subset_closure ⟨example419TRESObj m hm, example419TRESObj_isResidue m hm, rfl⟩

/-- `x_U` equals `m' · [1]` in `K TRES[*]`, where `m' = 2` if `m` is even and `1` if `m` is odd. -/
theorem example419TRESClass_eq (m : ℕ) (hm : 0 < m) :
    example419TRESClass m hm =
      ((if Even m then 2 else 1 : ℕ) : KTRESStar) * kTRESStarPointClass := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let ptObj := residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    realPuiseuxRVPow SOrd
  have hptRes : ptObj.IsResidue MOrd SOrd realPuiseuxSignedLabel :=
    residuePoint_finite realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      realPuiseuxRVPow SOrd realPuiseuxSignedLabel
  let Apos : Set (Fin 1 → RealPuiseuxRV0) := {fun _ : Fin 1 => rvPosRoot m hm}
  let Aneg : Set (Fin 1 → RealPuiseuxRV0) := {fun _ : Fin 1 => rvNegRoot m hm}
  have hApos_def : isRVSet MOrd SOrd Apos := by
    let x0 : SortedTerm orderedFieldLanguage ℚ
        (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
    let pr : SortedTerm orderedFieldLanguage ℚ
        (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv :=
      .var (.inl ⟨rvPosRoot m hm, Set.mem_univ _⟩)
    refine ⟨.equal x0 pr, fun a => ?_⟩
    simp only [Apos, Set.mem_singleton_iff, SortedFormula.realize]
    exact ⟨fun h => congrFun h 0,
      fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  have hAneg_def : isRVSet MOrd SOrd Aneg := by
    let x0 : SortedTerm orderedFieldLanguage ℚ
        (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
    let pr : SortedTerm orderedFieldLanguage ℚ
        (fun s => SOrd.carrier s ⊕ RVVariables (Fin 1) s) .rv :=
      .var (.inl ⟨rvNegRoot m hm, Set.mem_univ _⟩)
    refine ⟨.equal x0 pr, fun a => ?_⟩
    simp only [Aneg, Set.mem_singleton_iff, SortedFormula.realize]
    exact ⟨fun h => congrFun h 0,
      fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
  by_cases he : Even m
  · simp only [he, ↓reduceIte, Nat.cast_ofNat]
    have hdisj : Disjoint Apos Aneg := by
      rw [Set.disjoint_left]
      intro u h1 h2
      have h0 : rvPosRoot m hm = rvNegRoot m hm :=
        (congrFun h1 0).symm.trans (congrFun h2 0)
      exact rvPosRoot_ne_rvNegRoot m hm h0
    have hcov : Apos ∪ Aneg = (example419TRESObj m hm).carrier := by
      ext u
      simp only [Set.mem_union, Apos, Aneg, Set.mem_singleton_iff]
      change (u = (fun _ => rvPosRoot m hm) ∨ u = (fun _ => rvNegRoot m hm)) ↔
        (u 0) ^ m = rv realPuiseuxValuationRing puRUniformizer
      rw [rv_pow_eq_rv_uniformizer_iff hm (u 0)]
      simp only [he, ↓reduceIte]
      constructor
      · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rintro (h | h) <;> [left; right] <;>
          exact funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h
    have hplus : residueClass (example419TRESObj m hm) (example419TRESObj_isResidue m hm) =
        kPlusTRESStarPointClass + kPlusTRESStarPointClass :=
      residue_class_cut (example419TRESObj m hm) ptObj ptObj
        (example419TRESObj_isResidue m hm) hptRes hptRes Apos Aneg hApos_def hAneg_def
        hdisj hcov (rvSingleton_equiv_point (rvPosRoot m hm))
        (rvSingleton_equiv_point (rvNegRoot m hm))
    rw [example419TRESClass, hplus, map_add]
    change kTRESStarPointClass + kTRESStarPointClass = 2 * kTRESStarPointClass
    ring
  · simp only [he, ↓reduceIte, Nat.cast_one, one_mul]
    have hcar : (example419TRESObj m hm).carrier = Apos := by
      ext (u : Fin 1 → RealPuiseuxRV0)
      change (u 0) ^ m = rv realPuiseuxValuationRing puRUniformizer ↔ u = fun _ => rvPosRoot m hm
      rw [rv_pow_eq_rv_uniformizer_iff hm (u 0)]
      simp only [he, ↓reduceIte]
      exact ⟨fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h,
        fun h => congrFun h 0⟩
    have hiso : (example419TRESObj m hm).Isomorphic MOrd SOrd ptObj := by
      change RVDefinablyEquivalent MOrd SOrd.carrier (example419TRESObj m hm).carrier ptObj.carrier
      rw [hcar]
      exact rvSingleton_equiv_point (rvPosRoot m hm)
    have hplus : residueClass (example419TRESObj m hm) (example419TRESObj_isResidue m hm) =
        kPlusTRESStarPointClass :=
      residue_class_iso (example419TRESObj m hm) ptObj
        (example419TRESObj_isResidue m hm) hptRes hiso
    rw [example419TRESClass, hplus]
    rfl

/-- Under `forgetDegreeRingHom : K TRES[*] →+* K TRES`, `[U_T]` evaluates to `m'`. -/
theorem forgetDegreeRingHom_example419TRESClass (m : ℕ) (hm : 0 < m) :
    forgetDegreeRingHom (example419TRESClass m hm) = ((if Even m then 2 else 1 : ℕ) : KTRES) := by
  rw [example419TRESClass_eq m hm, map_mul, map_natCast, forgetDegreeRingHom_point, mul_one]

/-- Preimage `I_T ⊆ Γ¹` of the open valuation interval `(c / (m p'), d / (m q'))` in the signed
value group `RealPuiseuxGamma`. -/
def example419TGammaSet (p q : ℕ) (c d : ℤ) : Set (Fin 1 → RealPuiseuxGamma) :=
  {g | realPuiseuxGammaToUnsigned (gammaEndpoint ((d : ℚ) / (q : ℚ))) <
        realPuiseuxGammaToUnsigned (g 0) ∧
    realPuiseuxGammaToUnsigned (g 0) <
        realPuiseuxGammaToUnsigned (gammaEndpoint ((c : ℚ) / (p : ℚ)))}

theorem example419TGammaSet_definable (p q : ℕ) (c d : ℤ) :
    TGammaDefinable (example419TGammaSet p q c d) := by
  let g₁ := gammaEndpoint ((d : ℚ) / (q : ℚ))
  let g₂ := gammaEndpoint ((c : ℚ) / (p : ℚ))
  let sneg := realPuiseuxSignedVal (-1)
  have hg₁ : 0 < gammaExp g₁ := by
    rw [gammaExp_signedVal_monomial]; exact Real.exp_pos _
  have hg₂ : 0 < gammaExp g₂ := by
    rw [gammaExp_signedVal_monomial]; exact Real.exp_pos _
  have hsneg : gammaExp sneg = -1 := gammaExp_signedVal_neg_one
  have hEq : example419TGammaSet p q c d =
      ({g | gammaExp g₁ < gammaExp (g 0)} ∩ {g | gammaExp (g 0) < gammaExp g₂}) ∪
      ({g | gammaExp (sneg * g₂) < gammaExp (g 0)} ∩
        {g | gammaExp (g 0) < gammaExp (sneg * g₁)}) := by
    ext g
    change (realPuiseuxGammaToUnsigned g₁ < realPuiseuxGammaToUnsigned (g 0) ∧
        realPuiseuxGammaToUnsigned (g 0) < realPuiseuxGammaToUnsigned g₂) ↔ _
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      gammaToUnsigned_lt_iff_abs_gammaExp, abs_of_pos hg₁, abs_of_pos hg₂,
      gammaExp_mul, hsneg, neg_one_mul]
    rcases lt_or_gt_of_ne (gammaExp_ne_zero (g 0)) with hneg | hpos
    · rw [abs_of_neg hneg]
      constructor
      · intro h; right; exact ⟨by linarith, by linarith⟩
      · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · linarith
        · exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos hpos]
      constructor
      · intro h; left; exact h
      · rintro (h | ⟨_, h2⟩)
        · exact h
        · linarith
  rw [hEq]
  exact tGammaDefinable_union
    (tGammaDefinable_inter (tGammaDefinable_gt_const g₁) (tGammaDefinable_lt_const g₂))
    (tGammaDefinable_inter (tGammaDefinable_gt_const (sneg * g₂))
      (tGammaDefinable_lt_const (sneg * g₁)))

/-- Class `y_I = [I_T]` in `K TΓ[*]`. -/
def example419TGammaClass (p q : ℕ) (c d : ℤ) : KTGammaStar :=
  SemiringGroupification.of KPlusTGammaStar
    (tGammaPieceClass (example419TGammaSet p q c d) (example419TGammaSet_definable p q c d))

theorem example419TGammaClass_mem_graded (p q : ℕ) (c d : ℤ) :
    example419TGammaClass p q c d ∈ KTGamma 1 :=
  AddSubgroup.subset_closure ⟨tGammaSingle _ (example419TGammaSet_definable p q c d), rfl⟩

/-- In `K TΓ[*]`, `[I_T] = -2 · [{1}]` (the two sign branches of an open interval each have class
`-[{1}]`). -/
theorem example419TGammaClass_eq_neg_two_unit (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    example419TGammaClass p q c d =
      (-2 : KTGammaStar) * SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
          (TConvexIntegral.tGammaDefinable_singleton _)) := by
  let g₁ := gammaEndpoint ((d : ℚ) / (q : ℚ))
  let g₂ := gammaEndpoint ((c : ℚ) / (p : ℚ))
  let sneg := realPuiseuxSignedVal (-1)
  have hg₁ : 0 < gammaExp g₁ := by
    rw [gammaExp_signedVal_monomial]; exact Real.exp_pos _
  have hg₂ : 0 < gammaExp g₂ := by
    rw [gammaExp_signedVal_monomial]; exact Real.exp_pos _
  have hsneg : gammaExp sneg = -1 := gammaExp_signedVal_neg_one
  have hlt : gammaExp g₁ < gammaExp g₂ := by
    rw [gammaExp_signedVal_monomial, gammaExp_signedVal_monomial, Real.exp_lt_exp, neg_lt_neg_iff]
    exact_mod_cast Example419Puiseux.c_div_p_lt_d_div_q hp hq hcd
  let posInt : Set (Fin 1 → RealPuiseuxGamma) :=
    {g | gammaExp g₁ < gammaExp (g 0) ∧ gammaExp (g 0) < gammaExp g₂}
  let negInt : Set (Fin 1 → RealPuiseuxGamma) :=
    {g | gammaExp (sneg * g₂) < gammaExp (g 0) ∧ gammaExp (g 0) < gammaExp (sneg * g₁)}
  have hPos : TGammaDefinable posInt :=
    tGammaDefinable_inter (tGammaDefinable_gt_const g₁) (tGammaDefinable_lt_const g₂)
  have hNeg : TGammaDefinable negInt :=
    tGammaDefinable_inter (tGammaDefinable_gt_const (sneg * g₂))
      (tGammaDefinable_lt_const (sneg * g₁))
  have hdisj : Disjoint posInt negInt := by
    rw [Set.disjoint_left]
    intro g hpG hnG
    have h1 : 0 < gammaExp (g 0) := hg₁.trans hpG.1
    have h2 : gammaExp (g 0) < 0 := by
      have := hnG.2
      rw [gammaExp_mul, hsneg, neg_one_mul] at this
      linarith
    exact lt_asymm h1 h2
  have hcov : posInt ∪ negInt = example419TGammaSet p q c d := by
    ext g
    change g ∈ posInt ∪ negInt ↔
      (realPuiseuxGammaToUnsigned g₁ < realPuiseuxGammaToUnsigned (g 0) ∧
        realPuiseuxGammaToUnsigned (g 0) < realPuiseuxGammaToUnsigned g₂)
    simp only [Set.mem_union, posInt, negInt, Set.mem_ofPred_eq,
      gammaToUnsigned_lt_iff_abs_gammaExp, abs_of_pos hg₁, abs_of_pos hg₂,
      gammaExp_mul, hsneg, neg_one_mul]
    rcases lt_or_gt_of_ne (gammaExp_ne_zero (g 0)) with hneg | hpos
    · rw [abs_of_neg hneg]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · linarith
        · exact ⟨by linarith, by linarith⟩
      · intro h; right; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos hpos]
      constructor
      · rintro (h | ⟨_, h2⟩)
        · exact h
        · linarith
      · intro h; left; exact h
  have hiso : tGammaSingle posInt hPos ⟶ tGammaSingle negInt hNeg :=
    tGammaHom_mul_left sneg hPos hNeg (fun g => by
      simp only [posInt, negInt, Set.mem_ofPred_eq, gammaExp_mul, hsneg, neg_one_mul]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)
  have hneg_eq : tGammaPieceClass posInt hPos = tGammaPieceClass negInt hNeg :=
    Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.iso _ _ ⟨hiso⟩))
  have hcut := tGammaPieceClass_cut (example419TGammaSet_definable p q c d) hPos hNeg hdisj hcov
  rw [example419TGammaClass, hcut, ← hneg_eq, map_add, posInterval_class_eq_neg_unit hg₁ hlt]
  ring

/-- `χ_b(I_T) = -2` and `χ_g(I_T) = -2` for every `T : RealPuiseuxTGammaAndPsiData`. -/
theorem example419_tGammaChi (T : RealPuiseuxTGammaAndPsiData) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    T.tGammaChiB (example419TGammaClass p q c d) = -2 ∧
      T.tGammaChiG (example419TGammaClass p q c d) = -2 := by
  rw [example419TGammaClass_eq_neg_two_unit p q hp hq c d hcd, map_mul, map_mul,
    map_neg, map_neg, map_ofNat, map_ofNat, T.tGammaChiB_unit, T.tGammaChiG_unit]
  norm_num

/-! ### Part 7 · T-convex integral `∫^T [𝒳¹_T] = Ψ^T([U_T] ⊗ [I_T])` and `example_4_19` -/

/-- T-convex integral of `𝒳¹_T` in `K TRV[*] / (P - 1)`:
`∫^T [𝒳¹_T] = Ψ^T([U_T] ⊗ [I_T]) mod (P - 1)`. -/
theorem example419_ringIntegralT (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (c d : ℤ)
    (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) :
    ringIntegralT I (kTVFClass (example419TVFObj p q)) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))
        (T.psiT (example419TRESClass (Nat.gcd p q) (Example419Puiseux.gcd_pos hp)
          ⊗ₜ[KTGammaFinStar] example419TGammaClass p q c d)) := by
  let _ : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux
  let m := Nat.gcd p q
  have hm : 0 < m := Example419Puiseux.gcd_pos hp
  let U := example419TRESObj m hm
  let hI := example419TGammaSet_definable p q c d
  let V := tGammaSharpObject (example419TGammaSet p q c d) hI
  let W := rvObjProd11 U V rfl rfl (fun _ => rfl) (fun _ => rfl)
  -- Express `T.psiT (x_U ⊗ₜ y_I)` as the class of `W` in `KTRVStar`.
  have hpsi : T.psiT (example419TRESClass m hm ⊗ₜ[KTGammaFinStar]
        example419TGammaClass p q c d) =
      SemiringGroupification.of KPlusTRVStar (objectClass MOrd SOrd ⟨2, W⟩) := by
    rw [T.psiT_tmul, example419TRESClass, example419TGammaClass,
      includeResidueRingHom, SemiringGroupification.map_of, includeResidue_class,
      T.valueFactor_of, T.valueFactorPlus_piece, ← map_mul,
      ← objectClass_rvObjProd11 U V rfl rfl (fun _ => rfl) (fun _ => rfl)]
  -- Definable bijection `example419TTargetSet ≃ ObjectLift.carrier W`.
  have hW_mem : ∀ r : Fin 2 → RealPuiseuxRV0, r ∈ W.carrier ↔
      (r 0) ^ m = rv realPuiseuxValuationRing puRUniformizer ∧
      r 1 ≠ 0 ∧
      realPuiseuxGammaToUnsigned (gammaEndpoint ((d : ℚ) / (q : ℚ))) <
        realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (r 1)) ∧
      realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (r 1)) <
        realPuiseuxGammaToUnsigned (gammaEndpoint ((c : ℚ) / (p : ℚ))) := by
    intro r
    change (r 0) ^ m = rv realPuiseuxValuationRing puRUniformizer ∧
        ((∀ i : Fin 1, r (Fin.natAdd 1 i) ≠ 0) ∧
          realPuiseuxVrvLabel ∘ (fun i : Fin 1 => r (Fin.natAdd 1 i)) ∈
            example419TGammaSet p q c d) ↔ _
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨hnz, hmem⟩
      exact ⟨hnz 0, hmem.1, hmem.2⟩
    · rintro ⟨hr1, h1, h2⟩
      exact ⟨fun i => (Fin.fin_one_eq_zero i).symm ▸ hr1, h1, h2⟩
  have hlift_iff : ∀ x : Fin 2 → RealPuiseux,
      x ∈ example419TTargetSet p q c d ↔
        (fun i => rv realPuiseuxValuationRing (x i)) ∈ W.carrier := by
    intro x
    rw [hW_mem]
    have hrv_pow : (rv realPuiseuxValuationRing (x 0)) ^ m =
        rv realPuiseuxValuationRing (x 0 ^ m) := (rv_pow_realPuiseux (x 0) m).symm
    rw [hrv_pow]
    constructor
    · rintro ⟨_, hw0, hrv, hgt, hlt⟩
      have hrw0 : rv realPuiseuxValuationRing (x 1) ≠ 0 := rv_ne_zero_of_ne_zero hw0
      refine ⟨hrv, hrw0, ?_, ?_⟩
      · rw [realPuiseuxVrvLabel_rv hw0, gammaToUnsigned_lt_iff_abs_gammaExp,
          gammaExp_signedVal_monomial, abs_of_pos (Real.exp_pos _),
          abs_gammaExp_signedVal_mk0 hw0, Real.exp_lt_exp, neg_lt_neg_iff, Rat.cast_lt]
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hw0),
          WithTop.coe_lt_coe] at hlt
        exact hlt
      · rw [realPuiseuxVrvLabel_rv hw0, gammaToUnsigned_lt_iff_abs_gammaExp,
          gammaExp_signedVal_monomial, abs_of_pos (Real.exp_pos _),
          abs_gammaExp_signedVal_mk0 hw0, Real.exp_lt_exp, neg_lt_neg_iff, Rat.cast_lt]
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hw0),
          WithTop.coe_lt_coe] at hgt
        exact hgt
    · rintro ⟨hrv, hrw0, h1, h2⟩
      have hu0 : x 0 ≠ 0 := by
        intro h0
        rw [h0, zero_pow hm.ne', map_zero] at hrv
        exact rv_ne_zero_of_ne_zero puRUniformizer_ne_zero hrv.symm
      have hw0 : x 1 ≠ 0 := fun h0 => hrw0 (by rw [h0, map_zero])
      rw [realPuiseuxVrvLabel_rv hw0, gammaToUnsigned_lt_iff_abs_gammaExp,
        gammaExp_signedVal_monomial, abs_of_pos (Real.exp_pos _),
        abs_gammaExp_signedVal_mk0 hw0, Real.exp_lt_exp, neg_lt_neg_iff, Rat.cast_lt] at h1 h2
      refine ⟨hu0, hw0, hrv, ?_, ?_⟩
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hw0), WithTop.coe_lt_coe]
        exact h2
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hahn_ne_zero hw0), WithTop.coe_lt_coe]
        exact h1
  let eLift : binaryVFCarrier (example419TTargetSet p q c d) ≃ ObjectLift.carrier W :=
    { toFun := fun a =>
        ⟨fun s => match s with
          | .vf => a.val .vf
          | .rv => fun i => rv realPuiseuxValuationRing (a.val .vf i),
         ⟨⟨fun i => rv realPuiseuxValuationRing (a.val .vf i),
            (hlift_iff (a.val .vf)).mp a.property⟩, rfl, rfl⟩⟩
      invFun := fun b =>
        ⟨fun s => match s with
          | .vf => b.val .vf
          | .rv => Fin.elim0,
         (hlift_iff (b.val .vf)).mpr (by
            obtain ⟨u, _, hu2⟩ := b.property
            change u.val = fun i => rv realPuiseuxValuationRing (b.val .vf i) at hu2
            exact hu2 ▸ u.property)⟩
      left_inv := fun a => by
        apply Subtype.ext; funext s i
        cases s with
        | vf => rfl
        | rv => exact i.elim0
      right_inv := fun b => by
        apply Subtype.ext; funext s i
        cases s with
        | vf => rfl
        | rv =>
          obtain ⟨u, hu1, hu2⟩ := b.property
          have h1 : u.val i = b.val .rv i := congrFun hu1 i
          have h2 : u.val i = rv realPuiseuxValuationRing (b.val .vf i) := congrFun hu2 i
          exact h2.symm.trans h1 }
  have hLiftEquiv : MixedDefinablyEquivalent MOrd SOrd
      (binaryVFCarrier (example419TTargetSet p q c d)) (ObjectLift.carrier W) := by
    refine ⟨eLift, ?_⟩
    unfold DefinableRelation
    let Z := SumVariables (MixedVariables 2 (Fin 0)) (ObjectLift.Vars W)
    let i0 : ObjectLift.Vars W .rv := (0 : Fin 2)
    let i1 : ObjectLift.Vars W .rv := (1 : Fin 2)
    have hEq : {w : SortedAssignment PuiSort Z |
          ∃ ha : (fun s => w s ∘ Sum.inl) ∈ binaryVFCarrier (example419TTargetSet p q c d),
            (eLift ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} =
        {w : SortedAssignment PuiSort Z |
          (fun s => w s ∘ Sum.inl) ∈ binaryVFCarrier (example419TTargetSet p q c d)} ∩
        ({w : SortedAssignment PuiSort Z | w .vf (.inr 0) = w .vf (.inl 0)} ∩
         {w : SortedAssignment PuiSort Z | w .vf (.inr 1) = w .vf (.inl 1)} ∩
         {w : SortedAssignment PuiSort Z |
            w .rv (.inr i0) = rv realPuiseuxValuationRing (w .vf (.inl 0))} ∩
         {w : SortedAssignment PuiSort Z |
            w .rv (.inr i1) = rv realPuiseuxValuationRing (w .vf (.inl 1))}) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨ha, h⟩
        refine ⟨ha, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · exact (congrFun (congrFun h .vf) 0).symm
        · exact (congrFun (congrFun h .vf) 1).symm
        · exact (congrFun (congrFun h .rv) i0).symm
        · exact (congrFun (congrFun h .rv) i1).symm
      · rintro ⟨ha, ⟨⟨⟨h0, h1⟩, hr0⟩, hr1⟩⟩
        refine ⟨ha, ?_⟩
        funext s i
        cases s with
        | vf => fin_cases i <;> [exact h0.symm; exact h1.symm]
        | rv =>
          have hi : i = i0 ∨ i = i1 := by
            change i = (0 : Fin 2) ∨ i = (1 : Fin 2)
            fin_cases i <;> [left; right] <;> rfl
          rcases hi with rfl | rfl <;> [exact hr0.symm; exact hr1.symm]
    rw [hEq]
    refine ((example419TTargetSet_definable p q hp c d).pullback_relabel
      (fun _ => Sum.inl)).inter ?_
    let xL0 : SortedTerm orderedFieldLanguage ℚ (fun s => SOrd.carrier s ⊕ Z s) .vf :=
      .var (.inr (.inl 0))
    let xL1 : SortedTerm orderedFieldLanguage ℚ (fun s => SOrd.carrier s ⊕ Z s) .vf :=
      .var (.inr (.inl 1))
    let xR0 : SortedTerm orderedFieldLanguage ℚ (fun s => SOrd.carrier s ⊕ Z s) .vf :=
      .var (.inr (.inr 0))
    let xR1 : SortedTerm orderedFieldLanguage ℚ (fun s => SOrd.carrier s ⊕ Z s) .vf :=
      .var (.inr (.inr 1))
    let rR0 : SortedTerm orderedFieldLanguage ℚ (fun s => SOrd.carrier s ⊕ Z s) .rv :=
      .var (.inr (.inr i0))
    let rR1 : SortedTerm orderedFieldLanguage ℚ (fun s => SOrd.carrier s ⊕ Z s) .rv :=
      .var (.inr (.inr i1))
    refine (((SortedDefinableOver.inter ⟨.equal xR0 xL0, fun _ => Iff.rfl⟩
        ⟨.equal xR1 xL1, fun _ => Iff.rfl⟩).inter
      ⟨.equal rR0 (ordRvOf xL0), fun _ => Iff.rfl⟩).inter
      ⟨.equal rR1 (ordRvOf xL1), fun _ => Iff.rfl⟩)
  -- Combine `𝒳¹_T ≃ target ≃ ObjectLift W` in `K₊ TVF_*` and apply `ringIntegralT_lift`.
  have hVF_eq : fieldClass MOrd SOrd (example419TVFObj p q) = liftObjectClass ⟨2, W⟩ := by
    calc
      fieldClass MOrd SOrd (example419TVFObj p q)
        = fieldClass MOrd SOrd (example419TTargetVFObj p q hp c d) :=
          fieldClass_of_iso MOrd SOrd (example419_monomial_definable_bijection p q hp hq c d hcd)
      _ = liftObjectClass ⟨2, W⟩ := fieldClass_of_iso MOrd SOrd hLiftEquiv
  rw [hpsi, kTVFClass, hVF_eq, ← liftClassHom_class I.liftsRV ⟨2, W⟩, ringIntegralT_lift]

/-- **Example 4.19 (T-convex Euler characteristics of `𝒳¹_T` for `f(x, y) = x^p y^q`)**:
for every `p, q ≥ 1`, every integration package `I : RealPuiseuxIntegrationAndEulerData`,
every `T : RealPuiseuxTGammaAndPsiData`, and every ring isomorphism `eK : KTRES ≃+* ℤ`,
both generalized Euler characteristics of `𝒳¹_T` evaluate to `2 m'`, where
`m' = 2` if `gcd(p, q)` is even and `m' = 1` if `gcd(p, q)` is odd. -/
theorem example_4_19 (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) :
    let m' : ℤ := if Even (Nat.gcd p q) then 2 else 1
    eK (chiTb I T (kTVFClass (example419TVFObj p q))) = 2 * m' ∧
      eK (chiTg I T (kTVFClass (example419TVFObj p q))) = 2 * m' := by
  intro m'
  obtain ⟨c, d, hcd⟩ := Example419Puiseux.exists_bezout p q hp
  have hm : 0 < Nat.gcd p q := Example419Puiseux.gcd_pos hp
  have hInt := example419_ringIntegralT I T p q hp hq c d hcd
  have hchi := example419_tGammaChi T p q hp hq c d hcd
  have hxG : example419TRESClass (Nat.gcd p q) hm ∈ KTRESGraded 1 :=
    example419TRESClass_mem_graded (Nat.gcd p q) hm
  have hyG : example419TGammaClass p q c d ∈ KTGamma 1 :=
    example419TGammaClass_mem_graded p q c d
  have hfg : forgetDegreeRingHom (example419TRESClass (Nat.gcd p q) hm) = (m' : KTRES) := by
    rw [forgetDegreeRingHom_example419TRESClass (Nat.gcd p q) hm]
    dsimp only [m']
    split_ifs <;> norm_num
  have hTb : chiTb I T (kTVFClass (example419TVFObj p q)) = (2 * m' : KTRES) := by
    rw [chiTb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      hInt, T.ETbQuot_mk, T.ETb_psiT hxG hyG, hchi.1, hfg]
    norm_num
  have hTg : chiTg I T (kTVFClass (example419TVFObj p q)) = (2 * m' : KTRES) := by
    rw [chiTg, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      hInt, T.ETgQuot_mk, T.ETg_psiT hxG hyG, hchi.2, hfg]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hTb, map_mul, map_ofNat, map_intCast, Int.cast_id]
  · rw [hTg, map_mul, map_ofNat, map_intCast, Int.cast_id]

end MotivicMilnor.Section4
