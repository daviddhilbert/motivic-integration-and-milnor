import MilnorSection4.ModelTransfer
import «section 3».VFDimensionComparison
import Section4.ZariskiPrimeBound
import Section4.TupleIndependence
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundVFSemiring
import HilbertMathlib.Foundation.Grothendieck.PositiveCompletion

/-!
# Section 4.2.2 · Interpreting `ℂ⟨⟨t⟩⟩` in `ℝ⟨⟨t⟩⟩`, the injection `ι`, Example 4.21, and `D_VF`

Formalization of the opening of Section 4.2.2 (*The complex case*, through the
definition of `D_VF`) of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin):

1. **Field identification `ℂ⟨⟨t⟩⟩ ≅ ℝ⟨⟨t⟩⟩²` and valuation**:
   After fixing a square root `√−1` of `-1` (canonically `puiseuxConstant Complex.I`, and also for
   any `j` with `j² = -1`), `ComplexPuiseux ≃+* GaussianPair RealPuiseux` via `a + √−1 b ↦ (a, b)`,
   carrying `ℂ((t))` onto pairs in `ℝ((t))²`, `O(ℂ⟨⟨t⟩⟩)` onto `O(ℝ⟨⟨t⟩⟩)²`, `𝓜(ℂ⟨⟨t⟩⟩)` onto
   `𝓜(ℝ⟨⟨t⟩⟩)²`, `ℂ` onto `ℝ²`, and `ℂ⟦t⟧` onto `ℝ⟦t⟧²`. The valuation satisfies
   `v(a + √−1 b) = min{v(a), v(b)}` (in additive `orderTop` notation; `max` in multiplicative Krull
   notation), while `rv(a + √−1 b)` does not determine `rv(b)` when `v(a) < v(b)`.
2. **The definable injection `ι : RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)²`**:
   Explicit formula with `ι(∞) = (∞, ∞)` (written `0` in `RealPuiseuxRV0`) and the three-case
   characterization on `rv(a + √−1 b)`, proved well-defined (independent of representative),
   injective, with exact image characterization, and `0`-definable in `realPuiseuxTCVFStructure`.
3. **Example 4.21**:
   For `f, g ∈ ℂ[x₁, …, xₙ]`, the set `{c ∈ ℂ⟨⟨t⟩⟩ⁿ : v f(c) ≤ v g(c)}` equals, as a subset of
   `ℝ⟨⟨t⟩⟩^{2n}`, the union `({v Re f ≤ v Re g} ∩ {v Re f ≤ v Im g}) ∪ ({v Im f ≤ v Re g} ∩ {v Im f ≤ v Im g})`,
   in both additive (`orderTop`) and multiplicative (`puiseuxValuation`) forms, and is definable in
   `realPuiseuxTCVFStructure`.
4. **Interpretation of `ℂ⟨⟨t⟩⟩`-definable sets in `ℝ⟨⟨t⟩⟩`, faithful functors `VF[k] ⥤ TVF[2k]`
   and `VF_* ⥤ TVF_*`, and `D_VF : K VF_* →+* K TVF_*`**:
   Full structural translation of `LRV`-formulas on `(PuiseuxOriginal.Carrier, canonicalInterpret)`
   into `realPuiseuxTCVFStructure`, combined with elementarity of `P.e : Carrier ↪ₑ[LRV] P.N`
   and VF-dimension doubling (`vfDimension ≤ 2 * k`), yielding the faithful functors
   `VF[k] ⥤ TVF (2 * k)` and `VF_* ⥤ TVFStar`, preserving products, disjoint unions (scissors),
   and all object conditions, and the induced semiring and ring homomorphisms
   `D_VF_positive : K₊ VF_* →+* K₊ TVF_*` and `D_VF : K VF_* →+* K TVF_*`.

## Conventions

* Auxiliary definitions and lemmas live in `MotivicMilnor.Section4.ComplexPairs`; paper statements
  live in `MotivicMilnor.Section4`.
* The paper writes the value group additively (`v(0) = ∞`, `v(a + i b) = min{v(a), v(b)}`,
  `RV_∞ = RV ∪ {∞}`), whereas Lean's `puiseuxValuation` / `realPuiseuxValuation` uses Krull
  multiplicative order (`v(0) = 0`, `v(a + i b) = max{v(a), v(b)}`) and `RealPuiseuxRV0 = WithZero
  RealPuiseuxRV` uses `0` for `∞`. Additive statements are expressed with `HahnSeries.orderTop`
  into `WithTop ℚ`, alongside their multiplicative counterparts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-! ### Part 1: The Gaussian pair field `R²`, `puC ≅ puR²`, subfields, valuation `min`, and `rv` -/

/-- Pairs `(a, b) ∈ R²` equipped with the complex/Gaussian ring multiplication
`(a, b) * (c, d) = (a * c - b * d, a * d + b * c)` (representing `a + √−1 b`). When `R` is a
linearly ordered field (such as `ℝ`, `ℝ((t))`, or `ℝ⟨⟨t⟩⟩`), `a² + b² = 0 ↔ a = 0 ∧ b = 0`,
making `GaussianPair R` a field.

Used to formalize the field identification `ℂ⟨⟨t⟩⟩ ≅ ℝ⟨⟨t⟩⟩²` (and `ℂ((t)) ≅ ℝ((t))²`) of §4.2.2.

Note on Lean form: Mathlib's product `R × R` carries componentwise multiplication, so
`GaussianPair R` wraps `R × R` with the complex field operations while `GaussianPair.equivProd`
identifies its underlying set with `R × R`. -/
@[ext]
structure GaussianPair (R : Type*) where
  re : R
  im : R

namespace GaussianPair

/-- Underlying bijection `GaussianPair R ≃ R × R`. -/
def equivProd (R : Type*) : GaussianPair R ≃ R × R where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section CommRing

variable {R : Type*} [CommRing R]

instance : Zero (GaussianPair R) := ⟨⟨0, 0⟩⟩
instance : One (GaussianPair R) := ⟨⟨1, 0⟩⟩
instance : Add (GaussianPair R) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (GaussianPair R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (GaussianPair R) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (GaussianPair R) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : NatCast (GaussianPair R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (GaussianPair R) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_re : (0 : GaussianPair R).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussianPair R).im = 0 := rfl
@[simp] theorem one_re : (1 : GaussianPair R).re = 1 := rfl
@[simp] theorem one_im : (1 : GaussianPair R).im = 0 := rfl
@[simp] theorem add_re (z w : GaussianPair R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : GaussianPair R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : GaussianPair R) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : GaussianPair R) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : GaussianPair R) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : GaussianPair R) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : GaussianPair R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : GaussianPair R) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : GaussianPair R).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : GaussianPair R).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : (n : GaussianPair R).re = n := rfl
@[simp] theorem intCast_im (n : ℤ) : (n : GaussianPair R).im = 0 := rfl

instance : CommRing (GaussianPair R) where
  add_assoc a b c := by apply GaussianPair.ext <;> simp [add_assoc]
  zero_add a := by apply GaussianPair.ext <;> simp
  add_zero a := by apply GaussianPair.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply GaussianPair.ext <;> simp
  add_comm a b := by apply GaussianPair.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply GaussianPair.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply GaussianPair.ext <;> simp <;> ring
  one_mul a := by apply GaussianPair.ext <;> simp
  mul_one a := by apply GaussianPair.ext <;> simp
  left_distrib a b c := by apply GaussianPair.ext <;> simp <;> ring
  right_distrib a b c := by apply GaussianPair.ext <;> simp <;> ring
  zero_mul a := by apply GaussianPair.ext <;> simp
  mul_zero a := by apply GaussianPair.ext <;> simp
  mul_comm a b := by apply GaussianPair.ext <;> simp <;> ring
  natCast_zero := by apply GaussianPair.ext <;> simp
  natCast_succ n := by apply GaussianPair.ext <;> simp
  intCast_ofNat n := by apply GaussianPair.ext <;> simp
  intCast_negSucc n := by apply GaussianPair.ext <;> simp

end CommRing

section FieldInv

variable {R : Type*} [Field R]

instance : Inv (GaussianPair R) :=
  ⟨fun z => ⟨z.re * (z.re * z.re + z.im * z.im)⁻¹, -z.im * (z.re * z.re + z.im * z.im)⁻¹⟩⟩

@[simp] theorem inv_re (z : GaussianPair R) :
    z⁻¹.re = z.re * (z.re * z.re + z.im * z.im)⁻¹ := rfl

@[simp] theorem inv_im (z : GaussianPair R) :
    z⁻¹.im = -z.im * (z.re * z.re + z.im * z.im)⁻¹ := rfl

end FieldInv

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem normSq_eq_zero_iff (z : GaussianPair R) :
    z.re * z.re + z.im * z.im = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hr : 0 ≤ z.re * z.re := mul_self_nonneg z.re
    have hi : 0 ≤ z.im * z.im := mul_self_nonneg z.im
    have hre0 : z.re * z.re = 0 := le_antisymm (by linarith) hr
    have him0 : z.im * z.im = 0 := le_antisymm (by linarith) hi
    exact GaussianPair.ext (mul_self_eq_zero.mp hre0) (mul_self_eq_zero.mp him0)
  · rintro rfl
    simp

instance : Field (GaussianPair R) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg re h)⟩
  inv := Inv.inv
  inv_zero := by apply GaussianPair.ext <;> simp
  mul_inv_cancel a ha := by
    have hn : a.re * a.re + a.im * a.im ≠ 0 :=
      fun h => ha ((normSq_eq_zero_iff a).mp h)
    apply GaussianPair.ext
    · simp only [mul_re, inv_re, inv_im, one_re]
      calc a.re * (a.re * (a.re * a.re + a.im * a.im)⁻¹) -
            a.im * (-a.im * (a.re * a.re + a.im * a.im)⁻¹)
          = (a.re * a.re + a.im * a.im) * (a.re * a.re + a.im * a.im)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hn
    · simp only [mul_im, inv_re, inv_im, one_im]
      ring
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end OrderedField

end GaussianPair

namespace ComplexPairs

/-- Coefficientwise imaginary-part projection `HahnSeries Γ ℂ → HahnSeries Γ ℝ`. -/
def hahnImPart {Γ : Type*} [PartialOrder Γ] (x : HahnSeries Γ ℂ) : HahnSeries Γ ℝ :=
  x.map Complex.imAddGroupHom

@[simp]
theorem hahnImPart_coeff {Γ : Type*} [PartialOrder Γ] (x : HahnSeries Γ ℂ) (q : Γ) :
    (hahnImPart x).coeff q = (x.coeff q).im := rfl

/-- Coefficientwise real-part projection on any Hahn series over `ℂ`. -/
def hahnRePartGen {Γ : Type*} [PartialOrder Γ] (x : HahnSeries Γ ℂ) : HahnSeries Γ ℝ :=
  x.map Complex.reAddGroupHom

@[simp]
theorem hahnRePartGen_coeff {Γ : Type*} [PartialOrder Γ] (x : HahnSeries Γ ℂ) (q : Γ) :
    (hahnRePartGen x).coeff q = (x.coeff q).re := rfl

theorem hahnImPart_mem_puiseuxSubfield {x : HahnSeries ℚ ℂ} (hx : x ∈ puiseuxSubfield ℂ) :
    hahnImPart x ∈ puiseuxSubfield ℝ := by
  obtain ⟨n, hn, hmem⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [laurentToRational_range_iff] at hmem ⊢
  exact (HahnSeries.support_map_subset x Complex.imAddGroupHom.toZeroHom).trans hmem

/-- Every square root of `-1` in `ComplexPuiseux` is either `i` or `-i`. -/
theorem eq_I_or_neg_I_of_sq_eq_neg_one {j : ComplexPuiseux} (hj : j ^ 2 = -1) :
    j = puiseuxConstant Complex.I ∨ j = -puiseuxConstant Complex.I := by
  have hI : (puiseuxConstant Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hfac : (j - puiseuxConstant Complex.I) * (j + puiseuxConstant Complex.I) = 0 := by
    calc (j - puiseuxConstant Complex.I) * (j + puiseuxConstant Complex.I)
        = j ^ 2 - (puiseuxConstant Complex.I) ^ 2 := by ring
      _ = -1 - (-1) := by rw [hj, hI]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem realPuiseux_orderTop_lt_iff_valuation_lt (a b : RealPuiseux) :
    (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop ↔
      realPuiseuxValuationRing.valuation b < realPuiseuxValuationRing.valuation a :=
  (realPuiseuxValuationRing_valuation_lt_iff b a).symm

theorem realPuiseux_orderTop_le_iff_valuation_le (a b : RealPuiseux) :
    (a : HahnSeries ℚ ℝ).orderTop ≤ (b : HahnSeries ℚ ℝ).orderTop ↔
      realPuiseuxValuationRing.valuation b ≤ realPuiseuxValuationRing.valuation a := by
  rw [← not_lt, ← not_lt, realPuiseux_orderTop_lt_iff_valuation_lt]

/-- One-line valuation-strict-inequality characterization valid in every valued field:
`v_add(a) < v_add(b)` (i.e. `v_Krull(b) < v_Krull(a)`) iff `a ≠ 0 ∧ rv(a + b) = rv(a)`. -/
theorem valuation_lt_iff_ne_zero_and_rv_add_eq (a b : RealPuiseux) :
    realPuiseuxValuationRing.valuation b < realPuiseuxValuationRing.valuation a ↔
      a ≠ 0 ∧ rv realPuiseuxValuationRing (a + b) = rv realPuiseuxValuationRing a := by
  constructor
  · intro hlt
    have ha : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      exact not_lt_of_ge zero_le hlt
    refine ⟨ha, (rv_eq_rv_iff_valuation realPuiseuxValuationRing ha).mpr ?_⟩
    simpa only [add_sub_cancel_left] using hlt
  · rintro ⟨ha, hrv⟩
    have hlt := (rv_eq_rv_iff_valuation realPuiseuxValuationRing ha).mp hrv
    simpa only [add_sub_cancel_left] using hlt

/-- Additive `orderTop` version of `valuation_lt_iff_ne_zero_and_rv_add_eq`. -/
theorem orderTop_lt_iff_ne_zero_and_rv_add_eq (a b : RealPuiseux) :
    (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop ↔
      a ≠ 0 ∧ rv realPuiseuxValuationRing (a + b) = rv realPuiseuxValuationRing a :=
  (realPuiseux_orderTop_lt_iff_valuation_lt a b).trans
    (valuation_lt_iff_ne_zero_and_rv_add_eq a b)

/-- Additive `orderTop` non-strict inequality in terms of `rv`:
`v_add(a) ≤ v_add(b)` iff `¬ (b ≠ 0 ∧ rv(a + b) = rv(b))`. -/
theorem orderTop_le_iff_not_rv_add_eq (a b : RealPuiseux) :
    (a : HahnSeries ℚ ℝ).orderTop ≤ (b : HahnSeries ℚ ℝ).orderTop ↔
      ¬ (b ≠ 0 ∧ rv realPuiseuxValuationRing (a + b) = rv realPuiseuxValuationRing b) := by
  rw [← not_lt, orderTop_lt_iff_ne_zero_and_rv_add_eq b a, add_comm]

theorem puiseuxValuation_eq_of_orderTop {k : Type*} [Field k] (f : DiamondIntegral.Section5.PuiseuxSeries k) :
    puiseuxValuation k f = Multiplicative.ofAdd (OrderDual.toDual (f : HahnSeries ℚ k).orderTop) := rfl

theorem realPuiseuxValuation_eq_puiseuxValuation (a : RealPuiseux) :
    realPuiseuxValuation a = puiseuxValuation ℝ a := rfl

theorem coeff_pairToComplex (a b : RealPuiseux) (q : ℚ) :
    ((realPuiseuxToComplexPuiseux a +
        puiseuxConstant Complex.I * realPuiseuxToComplexPuiseux b : ComplexPuiseux) :
      HahnSeries ℚ ℂ).coeff q =
      ((a : HahnSeries ℚ ℝ).coeff q : ℂ) + Complex.I * ((b : HahnSeries ℚ ℝ).coeff q : ℂ) := by
  simp only [Subfield.coe_add, Subfield.coe_mul, HahnSeries.coeff_add, puiseuxConstant_coe,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_coeff, Complex.ofRealHom_eq_coe]

theorem support_pairToComplex (a b : RealPuiseux) :
    ((realPuiseuxToComplexPuiseux a +
        puiseuxConstant Complex.I * realPuiseuxToComplexPuiseux b : ComplexPuiseux) :
      HahnSeries ℚ ℂ).support =
      (a : HahnSeries ℚ ℝ).support ∪ (b : HahnSeries ℚ ℝ).support := by
  ext q
  simp only [HahnSeries.mem_support, Set.mem_union, coeff_pairToComplex]
  constructor
  · intro hne
    by_contra h
    push Not at h
    exact hne (by simp [h.1, h.2])
  · intro h h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    rcases h with ha | hb
    · exact ha hre
    · exact hb him

theorem order_mem_support_of_ne_zero {α : Type*} [LinearOrder α] [Zero α] {R : Type*} [Zero R]
    {x : HahnSeries α R} (hx : x ≠ 0) : x.order ∈ x.support := by
  rw [HahnSeries.mem_support, ← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.mpr hx

theorem orderTop_eq_min_of_support_union {α : Type*} [LinearOrder α] [Zero α]
    {R₁ R₂ R₃ : Type*} [Zero R₁] [Zero R₂] [Zero R₃]
    (x : HahnSeries α R₁) (a : HahnSeries α R₂) (b : HahnSeries α R₃)
    (hsupp : x.support = a.support ∪ b.support) :
    x.orderTop = min a.orderTop b.orderTop := by
  by_cases ha : a = 0
  · subst ha
    rw [HahnSeries.orderTop_zero, min_top_left]
    have hsupp' : x.support = b.support := by
      simpa only [HahnSeries.support_zero, Set.empty_union] using hsupp
    by_cases hb : b = 0
    · subst hb
      have hx : x = 0 := HahnSeries.support_eq_empty_iff.mp (by simpa using hsupp')
      rw [hx, HahnSeries.orderTop_zero, HahnSeries.orderTop_zero]
    · have hx : x ≠ 0 := fun hx0 =>
        hb (HahnSeries.support_eq_empty_iff.mp (by simpa [hx0] using hsupp'.symm))
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← HahnSeries.order_eq_orderTop_of_ne_zero hb]
      congr 1
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by
          have hmem : b.order ∈ b.support := order_mem_support_of_ne_zero hb
          rw [← hsupp'] at hmem
          exact hmem)
      · exact HahnSeries.order_le_of_coeff_ne_zero (by
          have hmem : x.order ∈ x.support := order_mem_support_of_ne_zero hx
          rw [hsupp'] at hmem
          exact hmem)
  · by_cases hb : b = 0
    · subst hb
      rw [HahnSeries.orderTop_zero, min_top_right]
      have hsupp' : x.support = a.support := by
        simpa only [HahnSeries.support_zero, Set.union_empty] using hsupp
      have hx : x ≠ 0 := fun hx0 =>
        ha (HahnSeries.support_eq_empty_iff.mp (by simpa [hx0] using hsupp'.symm))
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← HahnSeries.order_eq_orderTop_of_ne_zero ha]
      congr 1
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by
          have hmem : a.order ∈ a.support := order_mem_support_of_ne_zero ha
          rw [← hsupp'] at hmem
          exact hmem)
      · exact HahnSeries.order_le_of_coeff_ne_zero (by
          have hmem : x.order ∈ x.support := order_mem_support_of_ne_zero hx
          rw [hsupp'] at hmem
          exact hmem)
    · have hx : x ≠ 0 := fun hx0 => by
        have hmem : a.order ∈ a.support := order_mem_support_of_ne_zero ha
        have hmem' : a.order ∈ x.support := hsupp ▸ Or.inl hmem
        simp [hx0] at hmem'
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, ← HahnSeries.order_eq_orderTop_of_ne_zero ha,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hb, ← WithTop.coe_min]
      congr 1
      apply le_antisymm
      · apply le_min
        · exact HahnSeries.order_le_of_coeff_ne_zero (by
            have hmem : a.order ∈ a.support := order_mem_support_of_ne_zero ha
            exact (hsupp ▸ Or.inl hmem : a.order ∈ x.support))
        · exact HahnSeries.order_le_of_coeff_ne_zero (by
            have hmem : b.order ∈ b.support := order_mem_support_of_ne_zero hb
            exact (hsupp ▸ Or.inr hmem : b.order ∈ x.support))
      · have hmem : x.order ∈ a.support ∪ b.support := hsupp ▸ order_mem_support_of_ne_zero hx
        rcases hmem with hma | hmb
        · exact (min_le_left _ _).trans (HahnSeries.order_le_of_coeff_ne_zero hma)
        · exact (min_le_right _ _).trans (HahnSeries.order_le_of_coeff_ne_zero hmb)

end ComplexPairs

/-- The real part `Re c ∈ ℝ⟨⟨t⟩⟩` of a complex Puiseux series `c ∈ ℂ⟨⟨t⟩⟩`, taken coefficientwise.

Formalizes §4.2.2. -/
def complexPuiseuxRe (c : ComplexPuiseux) : RealPuiseux :=
  ⟨RealGround.hahnRePart (c : HahnSeries ℚ ℂ), RealGround.hahnRePart_mem_puiseuxSubfield c.property⟩

/-- The imaginary part `Im c ∈ ℝ⟨⟨t⟩⟩` of a complex Puiseux series `c ∈ ℂ⟨⟨t⟩⟩`, taken
coefficientwise.

Formalizes §4.2.2. -/
def complexPuiseuxIm (c : ComplexPuiseux) : RealPuiseux :=
  ⟨ComplexPairs.hahnImPart (c : HahnSeries ℚ ℂ), ComplexPairs.hahnImPart_mem_puiseuxSubfield c.property⟩

@[simp]
theorem complexPuiseuxRe_coeff (c : ComplexPuiseux) (q : ℚ) :
    ((complexPuiseuxRe c : RealPuiseux) : HahnSeries ℚ ℝ).coeff q =
      ((c : HahnSeries ℚ ℂ).coeff q).re := rfl

@[simp]
theorem complexPuiseuxIm_coeff (c : ComplexPuiseux) (q : ℚ) :
    ((complexPuiseuxIm c : RealPuiseux) : HahnSeries ℚ ℝ).coeff q =
      ((c : HahnSeries ℚ ℂ).coeff q).im := rfl

/-- The map `(a, b) ↦ a + √−1 b` from `ℝ⟨⟨t⟩⟩²` to `ℂ⟨⟨t⟩⟩` (for the canonical square root
`√−1 = puiseuxConstant Complex.I`). -/
def pairToComplexPuiseux (p : RealPuiseux × RealPuiseux) : ComplexPuiseux :=
  realPuiseuxToComplexPuiseux p.1 + puiseuxConstant Complex.I * realPuiseuxToComplexPuiseux p.2

@[simp]
theorem pairToComplexPuiseux_coeff (a b : RealPuiseux) (q : ℚ) :
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff q =
      ((a : HahnSeries ℚ ℝ).coeff q : ℂ) + Complex.I * ((b : HahnSeries ℚ ℝ).coeff q : ℂ) :=
  ComplexPairs.coeff_pairToComplex a b q

@[simp]
theorem complexPuiseuxRe_pair (a b : RealPuiseux) :
    complexPuiseuxRe (pairToComplexPuiseux (a, b)) = a := by
  apply Subtype.ext; ext q
  simp [pairToComplexPuiseux_coeff]

@[simp]
theorem complexPuiseuxIm_pair (a b : RealPuiseux) :
    complexPuiseuxIm (pairToComplexPuiseux (a, b)) = b := by
  apply Subtype.ext; ext q
  simp [pairToComplexPuiseux_coeff]

/-- Every complex Puiseux series decomposes uniquely as `c = Re c + √−1 Im c`. -/
theorem complexPuiseux_eq_re_add_I_mul_im (c : ComplexPuiseux) :
    c = pairToComplexPuiseux (complexPuiseuxRe c, complexPuiseuxIm c) := by
  apply Subtype.ext; ext q
  rw [pairToComplexPuiseux_coeff, complexPuiseuxRe_coeff, complexPuiseuxIm_coeff, mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

/-- **§4.2.2**: Equivalence `ComplexPuiseux ≃ RealPuiseux × RealPuiseux` pairing
`(complexPuiseuxRe c, complexPuiseuxIm c)` with inverse `pairToComplexPuiseux`.

Formalizes §4.2.2. -/
def complexPuiseuxEquivPair : ComplexPuiseux ≃ RealPuiseux × RealPuiseux where
  toFun c := (complexPuiseuxRe c, complexPuiseuxIm c)
  invFun := pairToComplexPuiseux
  left_inv c := (complexPuiseux_eq_re_add_I_mul_im c).symm
  right_inv p := Prod.ext (complexPuiseuxRe_pair p.1 p.2) (complexPuiseuxIm_pair p.1 p.2)

@[simp]
theorem complexPuiseuxEquivPair_apply (c : ComplexPuiseux) :
    complexPuiseuxEquivPair c = (complexPuiseuxRe c, complexPuiseuxIm c) := rfl

@[simp]
theorem complexPuiseuxEquivPair_symm_apply (p : RealPuiseux × RealPuiseux) :
    complexPuiseuxEquivPair.symm p = pairToComplexPuiseux p := rfl

/-- **§4.2.2**: Field isomorphism `ℂ⟨⟨t⟩⟩ ≃+* GaussianPair ℝ⟨⟨t⟩⟩` sending `a + √−1 b ↦ (a, b)`
(where `GaussianPair ℝ⟨⟨t⟩⟩` is `ℝ⟨⟨t⟩⟩²` with complex field operations).

Formalizes §4.2.2.

Note on Lean form: `GaussianPair RealPuiseux` carries the field structure on `ℝ⟨⟨t⟩⟩²` with
`(a, b) * (c, d) = (ac - bd, ad + bc)` and `GaussianPair.equivProd` identifies its carrier with
`RealPuiseux × RealPuiseux`. -/
def complexPuiseuxRingEquivGaussian : ComplexPuiseux ≃+* GaussianPair RealPuiseux where
  toFun c := ⟨complexPuiseuxRe c, complexPuiseuxIm c⟩
  invFun z := pairToComplexPuiseux (z.re, z.im)
  left_inv c := (complexPuiseux_eq_re_add_I_mul_im c).symm
  right_inv z := GaussianPair.ext (complexPuiseuxRe_pair z.re z.im) (complexPuiseuxIm_pair z.re z.im)
  map_add' c₁ c₂ := by
    apply GaussianPair.ext <;> apply Subtype.ext <;> ext q <;> simp
  map_mul' c₁ c₂ := by
    have h1 := complexPuiseux_eq_re_add_I_mul_im c₁
    have h2 := complexPuiseux_eq_re_add_I_mul_im c₂
    have hmul : c₁ * c₂ = pairToComplexPuiseux
        (complexPuiseuxRe c₁ * complexPuiseuxRe c₂ - complexPuiseuxIm c₁ * complexPuiseuxIm c₂,
         complexPuiseuxRe c₁ * complexPuiseuxIm c₂ + complexPuiseuxIm c₁ * complexPuiseuxRe c₂) := by
      conv_lhs => rw [h1, h2]
      simp only [pairToComplexPuiseux, map_sub, map_add, map_mul]
      have hI2 : puiseuxConstant Complex.I * puiseuxConstant Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      linear_combination
        (realPuiseuxToComplexPuiseux (complexPuiseuxIm c₁) *
          realPuiseuxToComplexPuiseux (complexPuiseuxIm c₂)) * hI2
    apply GaussianPair.ext
    · exact (congrArg complexPuiseuxRe hmul).trans (complexPuiseuxRe_pair _ _)
    · exact (congrArg complexPuiseuxIm hmul).trans (complexPuiseuxIm_pair _ _)

/-- **§4.2.2 (arbitrary choice of `√−1`)**: For any fixed square root `j : ℂ⟨⟨t⟩⟩` of `-1`
(`j² = -1`), there is a field isomorphism `ℂ⟨⟨t⟩⟩ ≃+* GaussianPair ℝ⟨⟨t⟩⟩` carrying `a + j b`
to `(a, b)`.

Formalizes §4.2.2. -/
def complexPuiseuxRingEquivGaussianOfSqNegOne (j : ComplexPuiseux) (_hj : j ^ 2 = -1) :
    ComplexPuiseux ≃+* GaussianPair RealPuiseux :=
  if j = puiseuxConstant Complex.I then
    complexPuiseuxRingEquivGaussian
  else
    puiseuxConj.trans complexPuiseuxRingEquivGaussian

theorem complexPuiseuxRingEquivGaussianOfSqNegOne_symm (j : ComplexPuiseux) (hj : j ^ 2 = -1)
    (a b : RealPuiseux) :
    (complexPuiseuxRingEquivGaussianOfSqNegOne j hj).symm ⟨a, b⟩ =
      realPuiseuxToComplexPuiseux a + j * realPuiseuxToComplexPuiseux b := by
  unfold complexPuiseuxRingEquivGaussianOfSqNegOne
  split_ifs with hI
  · subst hI; rfl
  · have hneg : j = -puiseuxConstant Complex.I :=
      (ComplexPairs.eq_I_or_neg_I_of_sq_eq_neg_one hj).resolve_left hI
    subst hneg
    change puiseuxConj (pairToComplexPuiseux (a, b)) = _
    simp only [pairToComplexPuiseux, map_add, map_mul, puiseuxConj_apply_realPuiseux,
      puiseuxConj_puiseuxConstant, Complex.conj_I, map_neg]

@[simp] theorem complexPuiseuxRe_zero : complexPuiseuxRe 0 = 0 :=
  congrArg GaussianPair.re (map_zero complexPuiseuxRingEquivGaussian)

@[simp] theorem complexPuiseuxIm_zero : complexPuiseuxIm 0 = 0 :=
  congrArg GaussianPair.im (map_zero complexPuiseuxRingEquivGaussian)

@[simp] theorem complexPuiseuxRe_one : complexPuiseuxRe 1 = 1 :=
  congrArg GaussianPair.re (map_one complexPuiseuxRingEquivGaussian)

@[simp] theorem complexPuiseuxIm_one : complexPuiseuxIm 1 = 0 :=
  congrArg GaussianPair.im (map_one complexPuiseuxRingEquivGaussian)

@[simp] theorem complexPuiseuxRe_add (x y : ComplexPuiseux) :
    complexPuiseuxRe (x + y) = complexPuiseuxRe x + complexPuiseuxRe y :=
  congrArg GaussianPair.re (map_add complexPuiseuxRingEquivGaussian x y)

@[simp] theorem complexPuiseuxIm_add (x y : ComplexPuiseux) :
    complexPuiseuxIm (x + y) = complexPuiseuxIm x + complexPuiseuxIm y :=
  congrArg GaussianPair.im (map_add complexPuiseuxRingEquivGaussian x y)

@[simp] theorem complexPuiseuxRe_neg (x : ComplexPuiseux) :
    complexPuiseuxRe (-x) = -complexPuiseuxRe x :=
  congrArg GaussianPair.re (map_neg complexPuiseuxRingEquivGaussian x)

@[simp] theorem complexPuiseuxIm_neg (x : ComplexPuiseux) :
    complexPuiseuxIm (-x) = -complexPuiseuxIm x :=
  congrArg GaussianPair.im (map_neg complexPuiseuxRingEquivGaussian x)

@[simp] theorem complexPuiseuxRe_mul (x y : ComplexPuiseux) :
    complexPuiseuxRe (x * y) =
      complexPuiseuxRe x * complexPuiseuxRe y - complexPuiseuxIm x * complexPuiseuxIm y :=
  congrArg GaussianPair.re (map_mul complexPuiseuxRingEquivGaussian x y)

@[simp] theorem complexPuiseuxIm_mul (x y : ComplexPuiseux) :
    complexPuiseuxIm (x * y) =
      complexPuiseuxRe x * complexPuiseuxIm y + complexPuiseuxIm x * complexPuiseuxRe y :=
  congrArg GaussianPair.im (map_mul complexPuiseuxRingEquivGaussian x y)

@[simp] theorem complexPuiseuxRe_inv (x : ComplexPuiseux) :
    complexPuiseuxRe x⁻¹ =
      complexPuiseuxRe x *
        (complexPuiseuxRe x * complexPuiseuxRe x + complexPuiseuxIm x * complexPuiseuxIm x)⁻¹ :=
  congrArg GaussianPair.re (map_inv₀ complexPuiseuxRingEquivGaussian x)

@[simp] theorem complexPuiseuxIm_inv (x : ComplexPuiseux) :
    complexPuiseuxIm x⁻¹ =
      -complexPuiseuxIm x *
        (complexPuiseuxRe x * complexPuiseuxRe x + complexPuiseuxIm x * complexPuiseuxIm x)⁻¹ :=
  congrArg GaussianPair.im (map_inv₀ complexPuiseuxRingEquivGaussian x)

@[simp] theorem complexPuiseuxRe_conj (x : ComplexPuiseux) :
    complexPuiseuxRe (puiseuxConj x) = complexPuiseuxRe x := by
  apply Subtype.ext; ext q; simp

@[simp] theorem complexPuiseuxIm_conj (x : ComplexPuiseux) :
    complexPuiseuxIm (puiseuxConj x) = -complexPuiseuxIm x := by
  apply Subtype.ext; ext q; simp

/-! #### Substructures: `ℂ((t)) ↔ ℝ((t))²`, `ℂ ↔ ℝ²`, `O(ℂ⟨⟨t⟩⟩) ↔ O(ℝ⟨⟨t⟩⟩)²`, `𝓜(ℂ⟨⟨t⟩⟩) ↔ 𝓜(ℝ⟨⟨t⟩⟩)²`, `ℂ⟦t⟧ ↔ ℝ⟦t⟧²` -/

/-- Real part of a complex Laurent series `ℂ((t)) → ℝ((t))`. -/
def complexLaurentRe (f : ComplexLaurent) : RealLaurent :=
  ComplexPairs.hahnRePartGen f

/-- Imaginary part of a complex Laurent series `ℂ((t)) → ℝ((t))`. -/
def complexLaurentIm (f : ComplexLaurent) : RealLaurent :=
  ComplexPairs.hahnImPart f

@[simp] theorem complexLaurentRe_coeff (f : ComplexLaurent) (z : ℤ) :
    (complexLaurentRe f).coeff z = (f.coeff z).re := rfl

@[simp] theorem complexLaurentIm_coeff (f : ComplexLaurent) (z : ℤ) :
    (complexLaurentIm f).coeff z = (f.coeff z).im := rfl

/-- `ℂ((t)) ≃ ℝ((t))²` sending `f ↦ (Re f, Im f)` and `(a, b) ↦ a + √−1 b`. -/
def complexLaurentEquivPair : ComplexLaurent ≃ RealLaurent × RealLaurent where
  toFun f := (complexLaurentRe f, complexLaurentIm f)
  invFun p := realLaurentToComplexLaurent p.1 +
    HahnSeries.C Complex.I * realLaurentToComplexLaurent p.2
  left_inv f := by
    ext z
    simp only [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      realLaurentToComplexLaurent, RealGround.hahnMapRingHom_coeff, Complex.ofRealHom_eq_coe,
      complexLaurentRe_coeff, complexLaurentIm_coeff]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  right_inv p := by
    apply Prod.ext <;> ext z <;>
      simp [complexLaurentRe, complexLaurentIm, realLaurentToComplexLaurent,
        RealGround.hahnMapRingHom_coeff]

/-- **§4.2.2**: Field isomorphism `ℂ((t)) ≃+* GaussianPair ℝ((t))` (after fixing `√−1`), compatible
with the identification `ℂ⟨⟨t⟩⟩ ≃+* GaussianPair ℝ⟨⟨t⟩⟩`.

Formalizes §4.2.2. -/
def complexLaurentRingEquivGaussian : ComplexLaurent ≃+* GaussianPair RealLaurent where
  toFun f := ⟨complexLaurentRe f, complexLaurentIm f⟩
  invFun z := realLaurentToComplexLaurent z.re +
    HahnSeries.C Complex.I * realLaurentToComplexLaurent z.im
  left_inv f := complexLaurentEquivPair.left_inv f
  right_inv z := by
    have h := complexLaurentEquivPair.right_inv (z.re, z.im)
    exact GaussianPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  map_add' f g := by apply GaussianPair.ext <;> ext z <;> simp
  map_mul' f g := by
    have hI2 : HahnSeries.C Complex.I * HahnSeries.C Complex.I = (-1 : ComplexLaurent) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have h1 := (complexLaurentEquivPair.left_inv f).symm
    have h2 := (complexLaurentEquivPair.left_inv g).symm
    have hmul : f * g = realLaurentToComplexLaurent
        (complexLaurentRe f * complexLaurentRe g - complexLaurentIm f * complexLaurentIm g) +
        HahnSeries.C Complex.I * realLaurentToComplexLaurent
        (complexLaurentRe f * complexLaurentIm g + complexLaurentIm f * complexLaurentRe g) := by
      conv_lhs => rw [h1, h2]
      simp only [complexLaurentEquivPair, map_sub, map_add, map_mul]
      linear_combination
        (realLaurentToComplexLaurent (complexLaurentIm f) *
          realLaurentToComplexLaurent (complexLaurentIm g)) * hI2
    apply GaussianPair.ext
    · rw [hmul]
      exact congrArg Prod.fst (complexLaurentEquivPair.right_inv (_, _))
    · rw [hmul]
      exact congrArg Prod.snd (complexLaurentEquivPair.right_inv (_, _))

/-- **§4.2.2**: Under `ℂ⟨⟨t⟩⟩ ≃ ℝ⟨⟨t⟩⟩²`, the subfield `ℂ((t)) ⊆ ℂ⟨⟨t⟩⟩` corresponds precisely to
pairs `(a, b) ∈ ℝ⟨⟨t⟩⟩²` whose coordinates both lie in `ℝ((t))`.

Formalizes §4.2.2. -/
theorem mem_complexLaurentInPuiseux_iff_pair (c : ComplexPuiseux) :
    c ∈ complexLaurentInPuiseux ↔
      complexPuiseuxRe c ∈ realLaurentToRealPuiseux.fieldRange ∧
      complexPuiseuxIm c ∈ realLaurentToRealPuiseux.fieldRange := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨⟨complexLaurentRe f, ?_⟩, ⟨complexLaurentIm f, ?_⟩⟩
    · apply Subtype.ext; ext q
      change (laurentToRational (k := ℝ) (n := 1) (by omega) (complexLaurentRe f)).coeff q =
        ((laurentToRational (k := ℂ) (n := 1) (by omega) f).coeff q).re
      by_cases hq : q ∈ Set.range (rationalExponentMap 1)
      · obtain ⟨z, rfl⟩ := hq
        have h1 : (laurentToRational (k := ℝ) (n := 1) (by omega) (complexLaurentRe f)).coeff
            (rationalExponentMap 1 z) = (complexLaurentRe f).coeff z := HahnSeries.embDomain_coeff
        have h2 : (laurentToRational (k := ℂ) (n := 1) (by omega) f).coeff
            (rationalExponentMap 1 z) = f.coeff z := HahnSeries.embDomain_coeff
        rw [h1, h2]
        rfl
      · have h1 : (laurentToRational (k := ℝ) (n := 1) (by omega) (complexLaurentRe f)).coeff q = 0 :=
          HahnSeries.embDomain_of_notMem_range hq
        have h2 : (laurentToRational (k := ℂ) (n := 1) (by omega) f).coeff q = 0 :=
          HahnSeries.embDomain_of_notMem_range hq
        rw [h1, h2, Complex.zero_re]
    · apply Subtype.ext; ext q
      change (laurentToRational (k := ℝ) (n := 1) (by omega) (complexLaurentIm f)).coeff q =
        ((laurentToRational (k := ℂ) (n := 1) (by omega) f).coeff q).im
      by_cases hq : q ∈ Set.range (rationalExponentMap 1)
      · obtain ⟨z, rfl⟩ := hq
        have h1 : (laurentToRational (k := ℝ) (n := 1) (by omega) (complexLaurentIm f)).coeff
            (rationalExponentMap 1 z) = (complexLaurentIm f).coeff z := HahnSeries.embDomain_coeff
        have h2 : (laurentToRational (k := ℂ) (n := 1) (by omega) f).coeff
            (rationalExponentMap 1 z) = f.coeff z := HahnSeries.embDomain_coeff
        rw [h1, h2]
        rfl
      · have h1 : (laurentToRational (k := ℝ) (n := 1) (by omega) (complexLaurentIm f)).coeff q = 0 :=
          HahnSeries.embDomain_of_notMem_range hq
        have h2 : (laurentToRational (k := ℂ) (n := 1) (by omega) f).coeff q = 0 :=
          HahnSeries.embDomain_of_notMem_range hq
        rw [h1, h2, Complex.zero_im]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨realLaurentToComplexLaurent a +
      HahnSeries.C Complex.I * realLaurentToComplexLaurent b, ?_⟩
    rw [complexPuiseux_eq_re_add_I_mul_im c, ← ha, ← hb]
    apply Subtype.ext; ext q
    change (laurentToRational (k := ℂ) (n := 1) (by omega)
        (realLaurentToComplexLaurent a +
          HahnSeries.C Complex.I * realLaurentToComplexLaurent b)).coeff q = _
    rw [pairToComplexPuiseux_coeff]
    by_cases hq : q ∈ Set.range (rationalExponentMap 1)
    · obtain ⟨z, rfl⟩ := hq
      have h1 : (laurentToRational (k := ℂ) (n := 1) (by omega)
          (realLaurentToComplexLaurent a +
            HahnSeries.C Complex.I * realLaurentToComplexLaurent b)).coeff (rationalExponentMap 1 z) =
          (realLaurentToComplexLaurent a +
            HahnSeries.C Complex.I * realLaurentToComplexLaurent b).coeff z :=
        HahnSeries.embDomain_coeff
      have h2 : (laurentToRational (k := ℝ) (n := 1) (by omega) a).coeff (rationalExponentMap 1 z) =
          a.coeff z := HahnSeries.embDomain_coeff
      have h3 : (laurentToRational (k := ℝ) (n := 1) (by omega) b).coeff (rationalExponentMap 1 z) =
          b.coeff z := HahnSeries.embDomain_coeff
      change (laurentToRational (k := ℂ) (n := 1) (by omega) _).coeff (rationalExponentMap 1 z) =
        ((laurentToRational (k := ℝ) (n := 1) (by omega) a).coeff (rationalExponentMap 1 z) : ℂ) +
          Complex.I * ((laurentToRational (k := ℝ) (n := 1) (by omega) b).coeff (rationalExponentMap 1 z) : ℂ)
      rw [h1, h2, h3]
      simp [realLaurentToComplexLaurent, RealGround.hahnMapRingHom_coeff]
    · have h1 : (laurentToRational (k := ℂ) (n := 1) (by omega)
          (realLaurentToComplexLaurent a +
            HahnSeries.C Complex.I * realLaurentToComplexLaurent b)).coeff q = 0 :=
        HahnSeries.embDomain_of_notMem_range hq
      have h2 : (laurentToRational (k := ℝ) (n := 1) (by omega) a).coeff q = 0 :=
        HahnSeries.embDomain_of_notMem_range hq
      have h3 : (laurentToRational (k := ℝ) (n := 1) (by omega) b).coeff q = 0 :=
        HahnSeries.embDomain_of_notMem_range hq
      change (laurentToRational (k := ℂ) (n := 1) (by omega) _).coeff q =
        ((laurentToRational (k := ℝ) (n := 1) (by omega) a).coeff q : ℂ) +
          Complex.I * ((laurentToRational (k := ℝ) (n := 1) (by omega) b).coeff q : ℂ)
      rw [h1, h2, h3]
      simp

/-- **§4.2.2 (compatibility with subrings)**: Under `ℂ⟨⟨t⟩⟩ ≃ ℝ⟨⟨t⟩⟩²`, the constant subfield `ℂ ⊆ ℂ⟨⟨t⟩⟩`
corresponds precisely to pairs with coordinates in `ℝ ⊆ ℝ⟨⟨t⟩⟩`. -/
theorem mem_complexConstants_iff_pair (c : ComplexPuiseux) :
    c ∈ Set.range (puiseuxConstant (k := ℂ)) ↔
      complexPuiseuxRe c ∈ Set.range realToRealPuiseux ∧
      complexPuiseuxIm c ∈ Set.range realToRealPuiseux := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨z.re, ?_⟩, ⟨z.im, ?_⟩⟩
    · apply Subtype.ext; ext q
      rw [realToRealPuiseux_coe, complexPuiseuxRe_coeff, puiseuxConstant_coe,
        HahnSeries.C_apply, HahnSeries.C_apply]
      by_cases hq : q = 0
      · subst hq; simp
      · simp [HahnSeries.coeff_single_of_ne hq]
    · apply Subtype.ext; ext q
      rw [realToRealPuiseux_coe, complexPuiseuxIm_coeff, puiseuxConstant_coe,
        HahnSeries.C_apply, HahnSeries.C_apply]
      by_cases hq : q = 0
      · subst hq; simp
      · simp [HahnSeries.coeff_single_of_ne hq]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
    rw [complexPuiseux_eq_re_add_I_mul_im c, ← ha, ← hb]
    apply Subtype.ext; ext q
    rw [puiseuxConstant_coe, pairToComplexPuiseux_coeff, realToRealPuiseux_coe,
      realToRealPuiseux_coe, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.C_apply]
    by_cases hq : q = 0
    · subst hq; simp
    · simp [HahnSeries.coeff_single_of_ne hq]

/-- **§4.2.2 (compatibility with subrings)**: Under `ℂ((t)) ≃ ℝ((t))²`, the power series ring `ℂ⟦t⟧` (series with
no negative-degree terms) corresponds precisely to `ℝ⟦t⟧²`. -/
theorem mem_complexPowerSeries_iff_pair (f : ComplexLaurent) :
    (∀ z : ℤ, z < 0 → f.coeff z = 0) ↔
      (∀ z : ℤ, z < 0 → (complexLaurentRe f).coeff z = 0) ∧
      (∀ z : ℤ, z < 0 → (complexLaurentIm f).coeff z = 0) := by
  constructor
  · intro h
    exact ⟨fun z hz => by rw [complexLaurentRe_coeff, h z hz, Complex.zero_re],
           fun z hz => by rw [complexLaurentIm_coeff, h z hz, Complex.zero_im]⟩
  · rintro ⟨hre, him⟩ z hz
    exact Complex.ext (hre z hz) (him z hz)

/-! #### Valuation formula `v(a + √−1 b) = min{v(a), v(b)}` and valuation ring / maximal ideal -/

/-- **§4.2.2**: Additive valuation formula for `pairToComplexPuiseux (a, b)`. Its
`HahnSeries.orderTop` equals `min (a : HahnSeries ℚ ℝ).orderTop (b : HahnSeries ℚ ℝ).orderTop`.

Formalizes §4.2.2. -/
theorem complexPuiseux_orderTop_pair (a b : RealPuiseux) :
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      min (a : HahnSeries ℚ ℝ).orderTop (b : HahnSeries ℚ ℝ).orderTop :=
  ComplexPairs.orderTop_eq_min_of_support_union _ _ _ (ComplexPairs.support_pairToComplex a b)

/-- Coordinate form of `v(c) = min{v(Re c), v(Im c)}` for any `c ∈ ℂ⟨⟨t⟩⟩`. -/
theorem complexPuiseux_orderTop_eq_min (c : ComplexPuiseux) :
    (c : HahnSeries ℚ ℂ).orderTop =
      min (complexPuiseuxRe c : HahnSeries ℚ ℝ).orderTop
          (complexPuiseuxIm c : HahnSeries ℚ ℝ).orderTop := by
  conv_lhs => rw [complexPuiseux_eq_re_add_I_mul_im c]
  exact complexPuiseux_orderTop_pair (complexPuiseuxRe c) (complexPuiseuxIm c)

/-- **§4.2.2 (multiplicative Krull valuation form)**: Because `puiseuxValuation` and
`realPuiseuxValuation` take values in `Multiplicative (WithTop ℚ)ᵒᵈ` (reversing the order on
`WithTop ℚ`), `v(a + √−1 b) = min{v(a), v(b)}` becomes
`puiseuxValuation ℂ (a + √−1 b) = max (realPuiseuxValuation a) (realPuiseuxValuation b)`. -/
theorem complexPuiseux_valuation_pair (a b : RealPuiseux) :
    puiseuxValuation ℂ (pairToComplexPuiseux (a, b)) =
      max (realPuiseuxValuation a) (realPuiseuxValuation b) := by
  change Multiplicative.ofAdd (OrderDual.toDual
      ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop) = _
  rw [complexPuiseux_orderTop_pair]
  rfl

/-- **§4.2.2 (compatibility with subrings)**: Under `ℂ⟨⟨t⟩⟩ ≃ ℝ⟨⟨t⟩⟩²`, the valuation ring `O(ℂ⟨⟨t⟩⟩)` corresponds
precisely to `O(ℝ⟨⟨t⟩⟩)²`. -/
theorem mem_complexPuiseuxValuationRing_iff_pair (c : ComplexPuiseux) :
    puiseuxValuation ℂ c ≤ 1 ↔
      complexPuiseuxRe c ∈ realPuiseuxValuationRing ∧
      complexPuiseuxIm c ∈ realPuiseuxValuationRing := by
  rw [mem_realPuiseuxValuationRing_iff, mem_realPuiseuxValuationRing_iff]
  change (0 : WithTop ℚ) ≤ (c : HahnSeries ℚ ℂ).orderTop ↔ _
  rw [complexPuiseux_orderTop_eq_min, le_min_iff]

/-- **§4.2.2 (compatibility with subrings)**: Under `ℂ⟨⟨t⟩⟩ ≃ ℝ⟨⟨t⟩⟩²`, the maximal ideal `𝓜(ℂ⟨⟨t⟩⟩)` corresponds
precisely to `𝓜(ℝ⟨⟨t⟩⟩)²`. -/
theorem mem_complexPuiseuxMaximalIdeal_iff_pair (c : ComplexPuiseux) :
    puiseuxValuation ℂ c < 1 ↔
      complexPuiseuxRe c ∈ realPuiseuxValuationRing.nonunits ∧
      complexPuiseuxIm c ∈ realPuiseuxValuationRing.nonunits := by
  rw [mem_realPuiseuxValuationRing_nonunits_iff, mem_realPuiseuxValuationRing_nonunits_iff]
  change (0 : WithTop ℚ) < (c : HahnSeries ℚ ℂ).orderTop ↔ _
  rw [complexPuiseux_orderTop_eq_min, lt_min_iff]

/-! #### `rv(a + √−1 b)` does not determine `rv(b)` when `v(a) < v(b)` -/

namespace ComplexPairs

theorem leadingCoeff_pair_of_orderTop_lt {a b : RealPuiseux}
    (h : (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop) :
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).order =
      (a : HahnSeries ℚ ℝ).order ∧
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff =
      ((a : HahnSeries ℚ ℝ).leadingCoeff : ℂ) := by
  have ha0 : (a : HahnSeries ℚ ℝ) ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at h
    exact not_top_lt h
  have hc_ordTop : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      (a : HahnSeries ℚ ℝ).orderTop := by
    rw [complexPuiseux_orderTop_pair, min_eq_left h.le]
  have hc0 : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ) ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at hc_ordTop
    exact ha0 (HahnSeries.orderTop_eq_top.mp hc_ordTop.symm)
  have hord : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).order =
      (a : HahnSeries ℚ ℝ).order := by
    have h1 := hc_ordTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hc0, ← HahnSeries.order_eq_orderTop_of_ne_zero ha0,
      WithTop.coe_eq_coe] at h1
    exact h1
  refine ⟨hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord, pairToComplexPuiseux_coeff]
  have hb0 : (b : HahnSeries ℚ ℝ).coeff (a : HahnSeries ℚ ℝ).order = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rwa [HahnSeries.order_eq_orderTop_of_ne_zero ha0]
  rw [hb0, Complex.ofReal_zero, mul_zero, add_zero]

theorem leadingCoeff_pair_of_orderTop_gt {a b : RealPuiseux}
    (h : (b : HahnSeries ℚ ℝ).orderTop < (a : HahnSeries ℚ ℝ).orderTop) :
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).order =
      (b : HahnSeries ℚ ℝ).order ∧
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff =
      Complex.I * ((b : HahnSeries ℚ ℝ).leadingCoeff : ℂ) := by
  have hb0 : (b : HahnSeries ℚ ℝ) ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at h
    exact not_top_lt h
  have hc_ordTop : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      (b : HahnSeries ℚ ℝ).orderTop := by
    rw [complexPuiseux_orderTop_pair, min_eq_right h.le]
  have hc0 : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ) ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at hc_ordTop
    exact hb0 (HahnSeries.orderTop_eq_top.mp hc_ordTop.symm)
  have hord : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).order =
      (b : HahnSeries ℚ ℝ).order := by
    have h1 := hc_ordTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hc0, ← HahnSeries.order_eq_orderTop_of_ne_zero hb0,
      WithTop.coe_eq_coe] at h1
    exact h1
  refine ⟨hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord, pairToComplexPuiseux_coeff]
  have ha0 : (a : HahnSeries ℚ ℝ).coeff (b : HahnSeries ℚ ℝ).order = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rwa [HahnSeries.order_eq_orderTop_of_ne_zero hb0]
  rw [ha0, Complex.ofReal_zero, zero_add]

theorem leadingCoeff_pair_of_orderTop_eq {a b : RealPuiseux}
    (ha : a ≠ 0)
    (h : (a : HahnSeries ℚ ℝ).orderTop = (b : HahnSeries ℚ ℝ).orderTop) :
    b ≠ 0 ∧
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).order =
      (a : HahnSeries ℚ ℝ).order ∧
    (a : HahnSeries ℚ ℝ).order = (b : HahnSeries ℚ ℝ).order ∧
    ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff =
      ((a : HahnSeries ℚ ℝ).leadingCoeff : ℂ) +
        Complex.I * ((b : HahnSeries ℚ ℝ).leadingCoeff : ℂ) := by
  have ha' : (a : HahnSeries ℚ ℝ) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hb' : (b : HahnSeries ℚ ℝ) ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.orderTop_zero] at h
    exact ha' (HahnSeries.orderTop_eq_top.mp h)
  have hb : b ≠ 0 := fun h0 => hb' (congrArg Subtype.val h0)
  have hc_ordTop : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      (a : HahnSeries ℚ ℝ).orderTop := by
    rw [complexPuiseux_orderTop_pair, h, min_self]
  have hc' : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ) ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at hc_ordTop
    exact ha' (HahnSeries.orderTop_eq_top.mp hc_ordTop.symm)
  have hord_ab : (a : HahnSeries ℚ ℝ).order = (b : HahnSeries ℚ ℝ).order := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha',
      ← HahnSeries.order_eq_orderTop_of_ne_zero hb', WithTop.coe_eq_coe] at h
    exact h
  have hord_ca : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).order =
      (a : HahnSeries ℚ ℝ).order := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hc',
      ← HahnSeries.order_eq_orderTop_of_ne_zero ha', WithTop.coe_eq_coe] at hc_ordTop
    exact hc_ordTop
  refine ⟨hb, hord_ca, hord_ab, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq,
    hord_ca, ← hord_ab, pairToComplexPuiseux_coeff]

theorem rvOfField_eq_some_iff (c : ComplexPuiseux) (hc : c ≠ 0) :
    rvOfField c = some (Multiplicative.ofAdd (c : HahnSeries ℚ ℂ).order,
      Units.mk0 (c : HahnSeries ℚ ℂ).leadingCoeff
        (HahnSeries.leadingCoeff_ne_zero.mpr (fun h => hc (Subtype.ext h)))) := by
  rw [rvOfField, RVCalc.rv_of_ne hc]
  rfl

end ComplexPairs

/-- **§4.2.2**: When `(a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop`, the
leading-term map `rvOfField` sends `pairToComplexPuiseux (a, b)` to the same element as
`realPuiseuxToComplexPuiseux a`, independently of `b`.

Formalizes §4.2.2. -/
theorem complexPuiseux_rv_eq_of_orderTop_lt {a b : RealPuiseux}
    (h : (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop) :
    rvOfField (pairToComplexPuiseux (a, b)) = rvOfField (realPuiseuxToComplexPuiseux a) := by
  have ha0 : (a : HahnSeries ℚ ℝ) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at h; exact not_top_lt h
  have ha : a ≠ 0 := fun h0 => ha0 (congrArg Subtype.val h0)
  have h1 := ComplexPairs.leadingCoeff_pair_of_orderTop_lt h
  have hlt0 : (a : HahnSeries ℚ ℝ).orderTop < ((0 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := by
    rw [Subfield.coe_zero, HahnSeries.orderTop_zero]
    exact lt_top_iff_ne_top.mpr (HahnSeries.orderTop_ne_top.mpr ha0)
  have h2 := ComplexPairs.leadingCoeff_pair_of_orderTop_lt hlt0
  have hc1 : pairToComplexPuiseux (a, b) ≠ 0 := by
    intro h0
    have := congrArg (fun x : ComplexPuiseux => (x : HahnSeries ℚ ℂ).leadingCoeff) h0
    rw [h1.2, Subfield.coe_zero, HahnSeries.leadingCoeff_zero, Complex.ofReal_eq_zero] at this
    exact HahnSeries.leadingCoeff_ne_zero.mpr ha0 this
  have hpa0 : pairToComplexPuiseux (a, 0) = realPuiseuxToComplexPuiseux a := by
    simp [pairToComplexPuiseux]
  have hc2 : realPuiseuxToComplexPuiseux a ≠ 0 := (map_ne_zero _).mpr ha
  rw [ComplexPairs.rvOfField_eq_some_iff _ hc1, ComplexPairs.rvOfField_eq_some_iff _ hc2]
  congr 1
  apply Prod.ext
  · change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    rw [h1.1, ← hpa0, h2.1]
  · apply Units.ext
    change ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff =
      ((realPuiseuxToComplexPuiseux a : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff
    rw [h1.2, ← hpa0, h2.2]

/-- **§4.2.2**: There is no map `RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)` recovering `rv(b)` from
`rv(a + √−1 b)` when `v(a) < v(b)` (even restricting to nonzero `a, b`); hence the identification
`a + √−1 b ↦ (a, b)` does not induce a map `RV(ℂ⟨⟨t⟩⟩) → RV(ℝ⟨⟨t⟩⟩)²` taking `rv(a + √−1 b)` to
`(rv(a), rv(b))`.

Formalizes §4.2.2. -/
theorem complexPuiseux_rv_not_determine_im_rv :
    ¬ ∃ g : PuiseuxOriginal.RV → RealPuiseuxRV0,
      ∀ a b : RealPuiseux, a ≠ 0 → b ≠ 0 →
        (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop →
        g (rvOfField (pairToComplexPuiseux (a, b))) = rv realPuiseuxValuationRing b := by
  rintro ⟨g, hg⟩
  let a : RealPuiseux := 1
  let b₁ : RealPuiseux := puiseuxMonomial 1 (1 : ℝ)
  let b₂ : RealPuiseux := puiseuxMonomial 1 (2 : ℝ)
  have ha : a ≠ 0 := one_ne_zero
  have hb₁ : b₁ ≠ 0 := OrderedPuiseux.puiseuxMonomial_ne_zero one_ne_zero
  have hb₂ : b₂ ≠ 0 := OrderedPuiseux.puiseuxMonomial_ne_zero two_ne_zero
  have hord_a : (a : HahnSeries ℚ ℝ).orderTop = (0 : ℚ) := by
    change (1 : HahnSeries ℚ ℝ).orderTop = (0 : ℚ)
    exact HahnSeries.orderTop_one
  have hord_b₁ : (b₁ : HahnSeries ℚ ℝ).orderTop = (1 : ℚ) := by
    change (HahnSeries.single (1 : ℚ) (1 : ℝ)).orderTop = (1 : ℚ)
    exact HahnSeries.orderTop_single one_ne_zero
  have hord_b₂ : (b₂ : HahnSeries ℚ ℝ).orderTop = (1 : ℚ) := by
    change (HahnSeries.single (1 : ℚ) (2 : ℝ)).orderTop = (1 : ℚ)
    exact HahnSeries.orderTop_single two_ne_zero
  have hlt₁ : (a : HahnSeries ℚ ℝ).orderTop < (b₁ : HahnSeries ℚ ℝ).orderTop := by
    rw [hord_a, hord_b₁]; exact WithTop.coe_lt_coe.mpr zero_lt_one
  have hlt₂ : (a : HahnSeries ℚ ℝ).orderTop < (b₂ : HahnSeries ℚ ℝ).orderTop := by
    rw [hord_a, hord_b₂]; exact WithTop.coe_lt_coe.mpr zero_lt_one
  have hrv_eq : rvOfField (pairToComplexPuiseux (a, b₁)) =
      rvOfField (pairToComplexPuiseux (a, b₂)) := by
    rw [complexPuiseux_rv_eq_of_orderTop_lt hlt₁, complexPuiseux_rv_eq_of_orderTop_lt hlt₂]
  have hrb_eq : rv realPuiseuxValuationRing b₁ = rv realPuiseuxValuationRing b₂ := by
    rw [← hg a b₁ ha hb₁ hlt₁, ← hg a b₂ ha hb₂ hlt₂, hrv_eq]
  have hlc := ((realPuiseuxRV_eq_iff_leading_pair b₁ b₂).mp hrb_eq).2
  change (HahnSeries.single (1 : ℚ) (1 : ℝ)).leadingCoeff =
    (HahnSeries.single (1 : ℚ) (2 : ℝ)).leadingCoeff at hlc
  rw [HahnSeries.leadingCoeff_of_single, HahnSeries.leadingCoeff_of_single] at hlc
  norm_num at hlc

/-! ### Part 2: The definable injection `ι : RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)²` -/

/-- **§4.2.2**: The canonical injection `ι : RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)²` sending `∞ ↦ (∞, ∞)`
(in Lean: `none ↦ (0, 0)`) and `some (q, z)` to `(re_q, im_q)` where each nonzero component of `z`
produces `(q, component)` in `RealPuiseuxRV0` and each zero component produces `0` (`∞`).

Formalizes §4.2.2.

Note on Lean form: `RV_∞(ℂ⟨⟨t⟩⟩)` is `PuiseuxOriginal.RV = Option (Multiplicative ℚ × ℂˣ)` with
`none` for `∞`, and `RV_∞(ℝ⟨⟨t⟩⟩)` is `RealPuiseuxRV0 = WithZero RealPuiseuxRV` with `0` for `∞`. -/
def rvComplexToRealPair : PuiseuxOriginal.RV → RealPuiseuxRV0 × RealPuiseuxRV0
  | none => (0, 0)
  | some p =>
      (if hre : (p.2 : ℂ).re = 0 then (0 : RealPuiseuxRV0)
        else (realPuiseuxRVEquiv.symm (p.1, Units.mk0 (p.2 : ℂ).re hre) : RealPuiseuxRV0),
       if him : (p.2 : ℂ).im = 0 then (0 : RealPuiseuxRV0)
        else (realPuiseuxRVEquiv.symm (p.1, Units.mk0 (p.2 : ℂ).im him) : RealPuiseuxRV0))

/-- Variant of `rvComplexToRealPair` on the quotient presentation `RVCalc.RV (puiseuxValuation ℂ)`. -/
def rvCalcComplexToRealPair (r : RVCalc.RV (puiseuxValuation ℂ)) :
    RealPuiseuxRV0 × RealPuiseuxRV0 :=
  rvComplexToRealPair (rvNormalEquiv r)

/-- **§4.2.2**: `ι(∞) = (∞, ∞)` (written `none ↦ (0, 0)`). -/
@[simp]
theorem rvComplexToRealPair_zero : rvComplexToRealPair none = (0, 0) := rfl

namespace ComplexPairs

theorem realPuiseuxRV0Equiv_coe_symm (p : Multiplicative ℚ × ℝˣ) :
    realPuiseuxRV0Equiv (realPuiseuxRVEquiv.symm p : RealPuiseuxRV0) =
      (p : WithZero (Multiplicative ℚ × ℝˣ)) := by
  change WithZero.map' realPuiseuxRVEquiv.toMonoidHom (realPuiseuxRVEquiv.symm p : RealPuiseuxRV0) = _
  rw [WithZero.map'_coe]
  exact congrArg WithZero.coe (realPuiseuxRVEquiv.apply_symm_apply p)

end ComplexPairs

/-- **§4.2.2**: The three-case formula for `ι(rv(a + √−1 b))` (in additive `orderTop` order).

Formalizes §4.2.2. -/
theorem rvComplexToRealPair_rv_eq (a b : RealPuiseux) :
    rvComplexToRealPair (rvOfField (pairToComplexPuiseux (a, b))) =
      if (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop then
        (rv realPuiseuxValuationRing a, 0)
      else if (b : HahnSeries ℚ ℝ).orderTop < (a : HahnSeries ℚ ℝ).orderTop then
        (0, rv realPuiseuxValuationRing b)
      else
        (rv realPuiseuxValuationRing a, rv realPuiseuxValuationRing b) := by
  by_cases hlt : (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop
  · rw [ite_eq_left hlt]
    have ha0 : (a : HahnSeries ℚ ℝ) ≠ 0 := by
      intro h0; rw [h0, HahnSeries.orderTop_zero] at hlt; exact not_top_lt hlt
    have ha : a ≠ 0 := fun h0 => ha0 (congrArg Subtype.val h0)
    have hlc := ComplexPairs.leadingCoeff_pair_of_orderTop_lt hlt
    have hc : pairToComplexPuiseux (a, b) ≠ 0 := by
      intro h0
      have := congrArg (fun x : ComplexPuiseux => (x : HahnSeries ℚ ℂ).leadingCoeff) h0
      rw [hlc.2, Subfield.coe_zero, HahnSeries.leadingCoeff_zero, Complex.ofReal_eq_zero] at this
      exact HahnSeries.leadingCoeff_ne_zero.mpr ha0 this
    rw [ComplexPairs.rvOfField_eq_some_iff _ hc, rvComplexToRealPair]
    have hre_val : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).re =
        (a : HahnSeries ℚ ℝ).leadingCoeff := by rw [hlc.2, Complex.ofReal_re]
    have him_val : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).im = 0 := by
      rw [hlc.2, Complex.ofReal_im]
    have hre_ne : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).re ≠ 0 := by
      rw [hre_val]; exact HahnSeries.leadingCoeff_ne_zero.mpr ha0
    apply Prod.ext
    · simp only [Units.val_mk0, dite_eq_right hre_ne]
      apply realPuiseuxRV0Equiv.injective
      rw [realPuiseuxRV0Equiv_rv_ne_zero ha, ComplexPairs.realPuiseuxRV0Equiv_coe_symm]
      congr 1
      apply Prod.ext
      · exact congrArg Multiplicative.ofAdd hlc.1
      · apply Units.ext; exact hre_val
    · simp only [Units.val_mk0, dite_eq_left him_val]
  · rw [ite_eq_right hlt]
    by_cases hgt : (b : HahnSeries ℚ ℝ).orderTop < (a : HahnSeries ℚ ℝ).orderTop
    · rw [ite_eq_left hgt]
      have hb0 : (b : HahnSeries ℚ ℝ) ≠ 0 := by
        intro h0; rw [h0, HahnSeries.orderTop_zero] at hgt; exact not_top_lt hgt
      have hb : b ≠ 0 := fun h0 => hb0 (congrArg Subtype.val h0)
      have hlc := ComplexPairs.leadingCoeff_pair_of_orderTop_gt hgt
      have hc : pairToComplexPuiseux (a, b) ≠ 0 := by
        intro h0
        have := congrArg (fun x : ComplexPuiseux => (x : HahnSeries ℚ ℂ).leadingCoeff) h0
        rw [hlc.2, Subfield.coe_zero, HahnSeries.leadingCoeff_zero] at this
        rcases mul_eq_zero.mp this with hI | hbl
        · exact Complex.I_ne_zero hI
        · exact HahnSeries.leadingCoeff_ne_zero.mpr hb0 (Complex.ofReal_eq_zero.mp hbl)
      rw [ComplexPairs.rvOfField_eq_some_iff _ hc, rvComplexToRealPair]
      have hre_val : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).re = 0 := by
        rw [hlc.2]; simp
      have him_val : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).im =
          (b : HahnSeries ℚ ℝ).leadingCoeff := by rw [hlc.2]; simp
      have him_ne : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).im ≠ 0 := by
        rw [him_val]; exact HahnSeries.leadingCoeff_ne_zero.mpr hb0
      apply Prod.ext
      · simp only [Units.val_mk0, dite_eq_left hre_val]
      · simp only [Units.val_mk0, dite_eq_right him_ne]
        apply realPuiseuxRV0Equiv.injective
        rw [realPuiseuxRV0Equiv_rv_ne_zero hb, ComplexPairs.realPuiseuxRV0Equiv_coe_symm]
        congr 1
        apply Prod.ext
        · exact congrArg Multiplicative.ofAdd hlc.1
        · apply Units.ext; exact him_val
    · rw [ite_eq_right hgt]
      have heq : (a : HahnSeries ℚ ℝ).orderTop = (b : HahnSeries ℚ ℝ).orderTop :=
        le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      by_cases ha : a = 0
      · subst ha
        have hb : b = 0 := by
          rw [Subfield.coe_zero, HahnSeries.orderTop_zero] at heq
          exact Subtype.ext (HahnSeries.orderTop_eq_top.mp heq.symm)
        subst hb
        have hpair0 : pairToComplexPuiseux (0, 0) = 0 := by simp [pairToComplexPuiseux]
        rw [hpair0, rvOfField_zero, rvComplexToRealPair_zero, map_zero]
      · have ha0 : (a : HahnSeries ℚ ℝ) ≠ 0 := fun h0 => ha (Subtype.ext h0)
        obtain ⟨hb, hord_ca, hord_ab, hlc⟩ := ComplexPairs.leadingCoeff_pair_of_orderTop_eq ha heq
        have hb0 : (b : HahnSeries ℚ ℝ) ≠ 0 := fun h0 => hb (Subtype.ext h0)
        have hc : pairToComplexPuiseux (a, b) ≠ 0 := by
          intro h0
          have h1 := congrArg (fun x : ComplexPuiseux => ((x : HahnSeries ℚ ℂ).leadingCoeff).re) h0
          rw [hlc, Subfield.coe_zero, HahnSeries.leadingCoeff_zero] at h1
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re] at h1
          exact HahnSeries.leadingCoeff_ne_zero.mpr ha0 h1
        rw [ComplexPairs.rvOfField_eq_some_iff _ hc, rvComplexToRealPair]
        have hre_val : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).re =
            (a : HahnSeries ℚ ℝ).leadingCoeff := by rw [hlc]; simp
        have him_val : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).im =
            (b : HahnSeries ℚ ℝ).leadingCoeff := by rw [hlc]; simp
        have hre_ne : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).re ≠ 0 := by
          rw [hre_val]; exact HahnSeries.leadingCoeff_ne_zero.mpr ha0
        have him_ne : (((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff).im ≠ 0 := by
          rw [him_val]; exact HahnSeries.leadingCoeff_ne_zero.mpr hb0
        apply Prod.ext
        · simp only [Units.val_mk0, dite_eq_right hre_ne]
          apply realPuiseuxRV0Equiv.injective
          rw [realPuiseuxRV0Equiv_rv_ne_zero ha, ComplexPairs.realPuiseuxRV0Equiv_coe_symm]
          congr 1
          apply Prod.ext
          · exact congrArg Multiplicative.ofAdd hord_ca
          · apply Units.ext; exact hre_val
        · simp only [Units.val_mk0, dite_eq_right him_ne]
          apply realPuiseuxRV0Equiv.injective
          rw [realPuiseuxRV0Equiv_rv_ne_zero hb, ComplexPairs.realPuiseuxRV0Equiv_coe_symm]
          congr 1
          apply Prod.ext
          · exact congrArg Multiplicative.ofAdd (hord_ca.trans hord_ab)
          · apply Units.ext; exact him_val

/-- **§4.2.2**: Well-definedness (independence of representative) of the three-case formula for `ι`:
if `rv(a₁ + √−1 b₁) = rv(a₂ + √−1 b₂)` in `RV_∞(ℂ⟨⟨t⟩⟩)`, then the three-case formula produces the
same pair in `RV_∞(ℝ⟨⟨t⟩⟩)²`. -/
theorem rvComplexToRealPair_wellDefined {a₁ b₁ a₂ b₂ : RealPuiseux}
    (h : rvOfField (pairToComplexPuiseux (a₁, b₁)) = rvOfField (pairToComplexPuiseux (a₂, b₂))) :
    (if (a₁ : HahnSeries ℚ ℝ).orderTop < (b₁ : HahnSeries ℚ ℝ).orderTop then
      (rv realPuiseuxValuationRing a₁, (0 : RealPuiseuxRV0))
    else if (b₁ : HahnSeries ℚ ℝ).orderTop < (a₁ : HahnSeries ℚ ℝ).orderTop then
      ((0 : RealPuiseuxRV0), rv realPuiseuxValuationRing b₁)
    else (rv realPuiseuxValuationRing a₁, rv realPuiseuxValuationRing b₁)) =
    (if (a₂ : HahnSeries ℚ ℝ).orderTop < (b₂ : HahnSeries ℚ ℝ).orderTop then
      (rv realPuiseuxValuationRing a₂, (0 : RealPuiseuxRV0))
    else if (b₂ : HahnSeries ℚ ℝ).orderTop < (a₂ : HahnSeries ℚ ℝ).orderTop then
      ((0 : RealPuiseuxRV0), rv realPuiseuxValuationRing b₂)
    else (rv realPuiseuxValuationRing a₂, rv realPuiseuxValuationRing b₂)) := by
  rw [← rvComplexToRealPair_rv_eq a₁ b₁, ← rvComplexToRealPair_rv_eq a₂ b₂, h]

/-- **§4.2.2**: Injectivity of `rvComplexToRealPair` (`ι : RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)²`).
Distinct elements of `RV_∞(ℂ⟨⟨t⟩⟩)` have distinct images under the three-case map into
`RV_∞(ℝ⟨⟨t⟩⟩)²`.

Formalizes §4.2.2. -/
theorem rvComplexToRealPair_injective : Function.Injective rvComplexToRealPair := by
  intro r₁ r₂ h
  cases r₁ with
  | none =>
    cases r₂ with
    | none => rfl
    | some p₂ =>
      exfalso
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [rvComplexToRealPair] at h1 h2
      have hre : (p₂.2 : ℂ).re = 0 := by
        by_contra hne
        rw [dite_eq_right hne] at h1
        exact WithZero.zero_ne_coe h1
      have him : (p₂.2 : ℂ).im = 0 := by
        by_contra hne
        rw [dite_eq_right hne] at h2
        exact WithZero.zero_ne_coe h2
      exact p₂.2.ne_zero (Complex.ext hre him)
  | some p₁ =>
    cases r₂ with
    | none =>
      exfalso
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [rvComplexToRealPair] at h1 h2
      have hre : (p₁.2 : ℂ).re = 0 := by
        by_contra hne
        rw [dite_eq_right hne] at h1
        exact WithZero.coe_ne_zero h1
      have him : (p₁.2 : ℂ).im = 0 := by
        by_contra hne
        rw [dite_eq_right hne] at h2
        exact WithZero.coe_ne_zero h2
      exact p₁.2.ne_zero (Complex.ext hre him)
    | some p₂ =>
      congr 1
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [rvComplexToRealPair] at h1 h2
      have hre_iff : (p₁.2 : ℂ).re = 0 ↔ (p₂.2 : ℂ).re = 0 := by
        constructor <;> intro h0
        · rw [dite_eq_left h0] at h1
          by_contra hne
          rw [dite_eq_right hne] at h1
          exact WithZero.zero_ne_coe h1
        · rw [dite_eq_left h0] at h1
          by_contra hne
          rw [dite_eq_right hne] at h1
          exact WithZero.coe_ne_zero h1
      have him_iff : (p₁.2 : ℂ).im = 0 ↔ (p₂.2 : ℂ).im = 0 := by
        constructor <;> intro h0
        · rw [dite_eq_left h0] at h2
          by_contra hne
          rw [dite_eq_right hne] at h2
          exact WithZero.zero_ne_coe h2
        · rw [dite_eq_left h0] at h2
          by_contra hne
          rw [dite_eq_right hne] at h2
          exact WithZero.coe_ne_zero h2
      have hre_eq : (p₁.2 : ℂ).re = (p₂.2 : ℂ).re := by
        by_cases hre1 : (p₁.2 : ℂ).re = 0
        · exact hre1.trans (hre_iff.mp hre1).symm
        · have hre2 : (p₂.2 : ℂ).re ≠ 0 := fun h0 => hre1 (hre_iff.mpr h0)
          rw [dite_eq_right hre1, dite_eq_right hre2] at h1
          have hpair := realPuiseuxRVEquiv.symm.injective (WithZero.coe_inj.mp h1)
          exact congrArg (fun p : Multiplicative ℚ × ℝˣ => (p.2 : ℝ)) hpair
      have him_eq : (p₁.2 : ℂ).im = (p₂.2 : ℂ).im := by
        by_cases him1 : (p₁.2 : ℂ).im = 0
        · exact him1.trans (him_iff.mp him1).symm
        · have him2 : (p₂.2 : ℂ).im ≠ 0 := fun h0 => him1 (him_iff.mpr h0)
          rw [dite_eq_right him1, dite_eq_right him2] at h2
          have hpair := realPuiseuxRVEquiv.symm.injective (WithZero.coe_inj.mp h2)
          exact congrArg (fun p : Multiplicative ℚ × ℝˣ => (p.2 : ℝ)) hpair
      have hq_eq : p₁.1 = p₂.1 := by
        by_cases hre1 : (p₁.2 : ℂ).re = 0
        · have him1 : (p₁.2 : ℂ).im ≠ 0 := fun hi => p₁.2.ne_zero (Complex.ext hre1 hi)
          have him2 : (p₂.2 : ℂ).im ≠ 0 := fun hi => him1 (him_iff.mpr hi)
          rw [dite_eq_right him1, dite_eq_right him2] at h2
          have hpair := realPuiseuxRVEquiv.symm.injective (WithZero.coe_inj.mp h2)
          exact congrArg (fun p : Multiplicative ℚ × ℝˣ => p.1) hpair
        · have hre2 : (p₂.2 : ℂ).re ≠ 0 := fun hr => hre1 (hre_iff.mpr hr)
          rw [dite_eq_right hre1, dite_eq_right hre2] at h1
          have hpair := realPuiseuxRVEquiv.symm.injective (WithZero.coe_inj.mp h1)
          exact congrArg (fun p : Multiplicative ℚ × ℝˣ => p.1) hpair
      exact Prod.ext hq_eq (Units.ext (Complex.ext hre_eq him_eq))

/-- Injectivity of `rvCalcComplexToRealPair : RVCalc.RV (puiseuxValuation ℂ) → RV₀(ℝ⟨⟨t⟩⟩)²`. -/
theorem rvCalcComplexToRealPair_injective : Function.Injective rvCalcComplexToRealPair :=
  rvComplexToRealPair_injective.comp rvNormalEquiv.injective

/-- Exact characterization of the image of `ι : RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)²`: a pair `(r, s)`
lies in `Set.range ι` iff `r = 0`, or `s = 0`, or `r` and `s` have the same unsigned valuation. -/
theorem mem_range_rvComplexToRealPair_iff (p : RealPuiseuxRV0 × RealPuiseuxRV0) :
    p ∈ Set.range rvComplexToRealPair ↔
      p.1 = 0 ∨ p.2 = 0 ∨
        unsignedValue realPuiseuxValuationRing p.1 = unsignedValue realPuiseuxValuationRing p.2 := by
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | none => exact Or.inl rfl
    | some u =>
      simp only [rvComplexToRealPair]
      by_cases hre : (u.2 : ℂ).re = 0
      · exact Or.inl (dite_eq_left hre)
      · by_cases him : (u.2 : ℂ).im = 0
        · exact Or.inr (Or.inl (dite_eq_left him))
        · right; right
          rw [dite_eq_right hre, dite_eq_right him]
          have hre_symm : (realPuiseuxRVEquiv.symm (u.1, Units.mk0 (u.2 : ℂ).re hre) : RealPuiseuxRV0) =
              rv realPuiseuxValuationRing (puiseuxMonomial u.1.toAdd (u.2 : ℂ).re) := by
            have hu1 : u.1 = Multiplicative.ofAdd u.1.toAdd := rfl
            rw [hu1, realPuiseuxRVEquiv_symm_apply]
            exact (rv_coe_unit realPuiseuxValuationRing _).symm
          have him_symm : (realPuiseuxRVEquiv.symm (u.1, Units.mk0 (u.2 : ℂ).im him) : RealPuiseuxRV0) =
              rv realPuiseuxValuationRing (puiseuxMonomial u.1.toAdd (u.2 : ℂ).im) := by
            have hu1 : u.1 = Multiplicative.ofAdd u.1.toAdd := rfl
            rw [hu1, realPuiseuxRVEquiv_symm_apply]
            exact (rv_coe_unit realPuiseuxValuationRing _).symm
          rw [hre_symm, him_symm, unsignedValue_rv, unsignedValue_rv]
          have h1 : (puiseuxMonomial u.1.toAdd (u.2 : ℂ).re : HahnSeries ℚ ℝ).orderTop =
              (puiseuxMonomial u.1.toAdd (u.2 : ℂ).im : HahnSeries ℚ ℝ).orderTop := by
            change (HahnSeries.single u.1.toAdd (u.2 : ℂ).re).orderTop =
              (HahnSeries.single u.1.toAdd (u.2 : ℂ).im).orderTop
            rw [HahnSeries.orderTop_single hre, HahnSeries.orderTop_single him]
          exact le_antisymm
            ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le _ _).mp h1.ge)
            ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le _ _).mp h1.le)
  · intro hp
    rcases hp with h1 | h2 | hval
    · cases h2' : p.2 using WithZero.recZeroCoe with
      | zero =>
        refine ⟨none, Prod.ext h1.symm h2'.symm⟩
      | coe v =>
        let q := (realPuiseuxRVEquiv v).1
        let c := (realPuiseuxRVEquiv v).2
        have hI : Complex.I * (c : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr c.ne_zero)
        refine ⟨some (q, Units.mk0 (Complex.I * (c : ℂ)) hI), ?_⟩
        apply Prod.ext
        · simp [rvComplexToRealPair, h1]
        · have him : (Complex.I * (c : ℂ)).im = (c : ℝ) := by simp
          have him_ne : (Complex.I * (c : ℂ)).im ≠ 0 := by rw [him]; exact c.ne_zero
          simp only [rvComplexToRealPair, Units.val_mk0, dite_eq_right him_ne, h2']
          congr 1
          have hpair : (q, Units.mk0 (Complex.I * (c : ℂ)).im him_ne) = realPuiseuxRVEquiv v :=
            Prod.ext rfl (Units.ext him)
          rw [hpair, MulEquiv.symm_apply_apply]
    · cases h1' : p.1 using WithZero.recZeroCoe with
      | zero =>
        refine ⟨none, Prod.ext h1'.symm h2.symm⟩
      | coe u =>
        let q := (realPuiseuxRVEquiv u).1
        let c := (realPuiseuxRVEquiv u).2
        have hc : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ne_zero
        refine ⟨some (q, Units.mk0 ((c : ℝ) : ℂ) hc), ?_⟩
        apply Prod.ext
        · have hre : ((c : ℝ) : ℂ).re = (c : ℝ) := Complex.ofReal_re _
          have hre_ne : ((c : ℝ) : ℂ).re ≠ 0 := by rw [hre]; exact c.ne_zero
          simp only [rvComplexToRealPair, Units.val_mk0, dite_eq_right hre_ne, h1']
          congr 1
          have hpair : (q, Units.mk0 ((c : ℝ) : ℂ).re hre_ne) = realPuiseuxRVEquiv u :=
            Prod.ext rfl (Units.ext hre)
          rw [hpair, MulEquiv.symm_apply_apply]
        · simp [rvComplexToRealPair, h2]
    · cases h1' : p.1 using WithZero.recZeroCoe with
      | zero =>
        rw [h1', map_zero] at hval
        have hp2 : p.2 = 0 := by
          obtain ⟨x, hx⟩ := rv_surjective realPuiseuxValuationRing p.2
          rw [← hx, unsignedValue_rv] at hval
          have hx0 : x = 0 := (map_eq_zero realPuiseuxValuationRing.valuation).mp hval.symm
          rw [← hx, hx0, map_zero]
        exact ⟨none, Prod.ext h1'.symm hp2.symm⟩
      | coe u =>
        cases h2' : p.2 using WithZero.recZeroCoe with
        | zero =>
          rw [h2', map_zero] at hval
          exfalso
          obtain ⟨x, hx⟩ := rv_surjective realPuiseuxValuationRing p.1
          rw [← hx, unsignedValue_rv] at hval
          have hx0 : x = 0 := (map_eq_zero realPuiseuxValuationRing.valuation).mp hval
          rw [hx0, map_zero] at hx
          exact WithZero.coe_ne_zero (h1'.symm.trans hx.symm)
        | coe v =>
          let q₁ := (realPuiseuxRVEquiv u).1
          let c₁ := (realPuiseuxRVEquiv u).2
          let q₂ := (realPuiseuxRVEquiv v).1
          let c₂ := (realPuiseuxRVEquiv v).2
          have hq : q₁ = q₂ := by
            have hu_eq : (u : RealPuiseuxRV0) = rv realPuiseuxValuationRing
                (puiseuxMonomial q₁.toAdd (c₁ : ℝ)) := by
              have h1 : (Multiplicative.ofAdd q₁.toAdd, c₁) = realPuiseuxRVEquiv u := rfl
              let m₁ : RealPuiseuxˣ := Units.mk0 (puiseuxMonomial q₁.toAdd (c₁ : ℝ))
                (OrderedPuiseux.puiseuxMonomial_ne_zero c₁.ne_zero)
              have hrv1 : rv realPuiseuxValuationRing (puiseuxMonomial q₁.toAdd (c₁ : ℝ)) =
                  (rvUnit realPuiseuxValuationRing m₁ : RealPuiseuxRV0) :=
                rv_coe_unit realPuiseuxValuationRing m₁
              rw [hrv1]
              congr 1
              rw [← realPuiseuxRVEquiv_symm_apply, h1, MulEquiv.symm_apply_apply]
            have hv_eq : (v : RealPuiseuxRV0) = rv realPuiseuxValuationRing
                (puiseuxMonomial q₂.toAdd (c₂ : ℝ)) := by
              have h2 : (Multiplicative.ofAdd q₂.toAdd, c₂) = realPuiseuxRVEquiv v := rfl
              let m₂ : RealPuiseuxˣ := Units.mk0 (puiseuxMonomial q₂.toAdd (c₂ : ℝ))
                (OrderedPuiseux.puiseuxMonomial_ne_zero c₂.ne_zero)
              have hrv2 : rv realPuiseuxValuationRing (puiseuxMonomial q₂.toAdd (c₂ : ℝ)) =
                  (rvUnit realPuiseuxValuationRing m₂ : RealPuiseuxRV0) :=
                rv_coe_unit realPuiseuxValuationRing m₂
              rw [hrv2]
              congr 1
              rw [← realPuiseuxRVEquiv_symm_apply, h2, MulEquiv.symm_apply_apply]
            rw [h1', h2', hu_eq, hv_eq, unsignedValue_rv, unsignedValue_rv] at hval
            have hord : (puiseuxMonomial q₁.toAdd (c₁ : ℝ) : HahnSeries ℚ ℝ).orderTop =
                (puiseuxMonomial q₂.toAdd (c₂ : ℝ) : HahnSeries ℚ ℝ).orderTop :=
              le_antisymm
                ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le _ _).mpr hval.ge)
                ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le _ _).mpr hval.le)
            change (HahnSeries.single q₁.toAdd (c₁ : ℝ)).orderTop =
              (HahnSeries.single q₂.toAdd (c₂ : ℝ)).orderTop at hord
            rw [HahnSeries.orderTop_single c₁.ne_zero, HahnSeries.orderTop_single c₂.ne_zero,
              WithTop.coe_eq_coe] at hord
            exact congrArg Multiplicative.ofAdd hord
          let z : ℂ := ((c₁ : ℝ) : ℂ) + Complex.I * ((c₂ : ℝ) : ℂ)
          have hz : z ≠ 0 := fun h0 =>
            c₁.ne_zero (by simpa [z] using congrArg Complex.re h0)
          refine ⟨some (q₁, Units.mk0 z hz), ?_⟩
          have hre : z.re = (c₁ : ℝ) := by simp [z]
          have him : z.im = (c₂ : ℝ) := by simp [z]
          have hre_ne : z.re ≠ 0 := by rw [hre]; exact c₁.ne_zero
          have him_ne : z.im ≠ 0 := by rw [him]; exact c₂.ne_zero
          apply Prod.ext
          · simp only [rvComplexToRealPair, Units.val_mk0, dite_eq_right hre_ne, h1']
            congr 1
            have hpair : (q₁, Units.mk0 z.re hre_ne) = realPuiseuxRVEquiv u :=
              Prod.ext rfl (Units.ext hre)
            rw [hpair, MulEquiv.symm_apply_apply]
          · simp only [rvComplexToRealPair, Units.val_mk0, dite_eq_right him_ne, h2']
            congr 1
            have hpair : (q₁, Units.mk0 z.im him_ne) = realPuiseuxRVEquiv v :=
              Prod.ext hq (Units.ext him)
            rw [hpair, MulEquiv.symm_apply_apply]

/-! #### Definability of `ι` and its image in `realPuiseuxTCVFStructure` -/

namespace ComplexPairs

abbrev PuiSort := CanonicalSort realPuiseuxValuationRing

/-- Helper: VF zero term in `SortedTerm orderedFieldLanguage ℚ`. -/
def vfZeroTerm {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf .zero) (fun i => i.elim0)

/-- Helper: VF one term in `SortedTerm orderedFieldLanguage ℚ`. -/
def vfOneTerm {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf .one) (fun i => i.elim0)

/-- Helper: VF subtraction term `u - v`. -/
def vfSubTerm {Var : TCsort → Type*} (u v : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf .sub) (fun | ⟨0, _⟩ => u | ⟨1, _⟩ => v)

/-- Helper: VF negation term `0 - u`. -/
def vfNegTerm {Var : TCsort → Type*} (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  vfSubTerm vfZeroTerm u

/-- Helper: VF addition term `u - (0 - v)`. -/
def vfAddTerm {Var : TCsort → Type*} (u v : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  vfSubTerm u (vfNegTerm v)

/-- Helper: VF multiplication term `u * v`. -/
def vfMulTerm {Var : TCsort → Type*} (u v : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf .mul) (fun | ⟨0, _⟩ => u | ⟨1, _⟩ => v)

/-- Helper: VF inversion term `u⁻¹`. -/
def vfInvTerm {Var : TCsort → Type*} (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf .inv) (fun | ⟨0, _⟩ => u)

/-- Helper: RV zero term `0`. -/
def rvZeroTerm {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvZero (fun i => i.elim0)

/-- Helper: RV one term `1`. -/
def rvOneTerm {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvOne (fun i => i.elim0)

/-- Helper: RV map term `rv(u)`. -/
def rvOfVFTerm {Var : TCsort → Type*} (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rv (fun | ⟨0, _⟩ => u)

/-- Helper: RV multiplication term `r * s`. -/
def rvMulTerm {Var : TCsort → Type*} (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvMul (fun | ⟨0, _⟩ => r | ⟨1, _⟩ => s)

/-- Helper: RV inversion term `r⁻¹`. -/
def rvInvTerm {Var : TCsort → Type*} (r : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvInv (fun | ⟨0, _⟩ => r)

/-- Helper: `residueNonzero r` formula (`unsignedValue r = 1`). -/
def residueNonzeroForm {Var : TCsort → Type*} (r : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  .rel .residueNonzero (fun | ⟨0, _⟩ => r)

@[simp] theorem realize_vfZeroTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (vfZeroTerm (Var := Var)).realize realPuiseuxTCVFStructure v = 0 := rfl

@[simp] theorem realize_vfOneTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (vfOneTerm (Var := Var)).realize realPuiseuxTCVFStructure v = 1 := rfl

@[simp] theorem realize_vfSubTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (vfSubTerm u w).realize realPuiseuxTCVFStructure v =
      u.realize realPuiseuxTCVFStructure v - w.realize realPuiseuxTCVFStructure v := rfl

@[simp] theorem realize_vfNegTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (vfNegTerm u).realize realPuiseuxTCVFStructure v =
      -(u.realize realPuiseuxTCVFStructure v) := by
  simp [vfNegTerm]

@[simp] theorem realize_vfAddTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (vfAddTerm u w).realize realPuiseuxTCVFStructure v =
      u.realize realPuiseuxTCVFStructure v + w.realize realPuiseuxTCVFStructure v := by
  simp [vfAddTerm]

@[simp] theorem realize_vfMulTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (vfMulTerm u w).realize realPuiseuxTCVFStructure v =
      u.realize realPuiseuxTCVFStructure v * w.realize realPuiseuxTCVFStructure v := rfl

@[simp] theorem realize_vfInvTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (vfInvTerm u).realize realPuiseuxTCVFStructure v =
      (u.realize realPuiseuxTCVFStructure v)⁻¹ := rfl

@[simp] theorem realize_rvZeroTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (rvZeroTerm (Var := Var)).realize realPuiseuxTCVFStructure v = 0 := rfl

@[simp] theorem realize_rvOneTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (rvOneTerm (Var := Var)).realize realPuiseuxTCVFStructure v = 1 := rfl

@[simp] theorem realize_rvOfVFTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (rvOfVFTerm u).realize realPuiseuxTCVFStructure v =
      rv realPuiseuxValuationRing (u.realize realPuiseuxTCVFStructure v) := rfl

@[simp] theorem realize_rvMulTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    (rvMulTerm r s).realize realPuiseuxTCVFStructure v =
      r.realize realPuiseuxTCVFStructure v * s.realize realPuiseuxTCVFStructure v := rfl

@[simp] theorem realize_rvInvTerm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (r : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    (rvInvTerm r).realize realPuiseuxTCVFStructure v =
      (r.realize realPuiseuxTCVFStructure v)⁻¹ := rfl

@[simp] theorem realize_residueNonzeroForm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (r : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    (residueNonzeroForm r).realize realPuiseuxTCVFStructure v ↔
      unsignedValue realPuiseuxValuationRing (r.realize realPuiseuxTCVFStructure v) = 1 := Iff.rfl

/-- Quantifier-free `L_RCF^RV`-formula expressing `v_add(u) < v_add(w)` (i.e.
`u ≠ 0 ∧ rv(u + w) = rv(u)`). -/
def vfOrderLtForm {Var : TCsort → Type*} (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  (SortedFormula.equal u vfZeroTerm).neg.conjunction
    (SortedFormula.equal (rvOfVFTerm (vfAddTerm u w)) (rvOfVFTerm u))

theorem realize_vfOrderLtForm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (vfOrderLtForm u w).realize realPuiseuxTCVFStructure v ↔
      (u.realize realPuiseuxTCVFStructure v : HahnSeries ℚ ℝ).orderTop <
        (w.realize realPuiseuxTCVFStructure v : HahnSeries ℚ ℝ).orderTop := by
  simp only [vfOrderLtForm, SortedFormula.realize_conjunction, SortedFormula.realize_neg,
    SortedFormula.realize, realize_vfZeroTerm, realize_rvOfVFTerm, realize_vfAddTerm]
  exact (orderTop_lt_iff_ne_zero_and_rv_add_eq _ _).symm

/-- Quantifier-free `L_RCF^RV`-formula expressing `v_add(u) ≤ v_add(w)` (i.e.
`¬ (v_add(w) < v_add(u))`). -/
def vfOrderLeForm {Var : TCsort → Type*} (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  (vfOrderLtForm w u).neg

theorem realize_vfOrderLeForm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    (vfOrderLeForm u w).realize realPuiseuxTCVFStructure v ↔
      (u.realize realPuiseuxTCVFStructure v : HahnSeries ℚ ℝ).orderTop ≤
        (w.realize realPuiseuxTCVFStructure v : HahnSeries ℚ ℝ).orderTop := by
  simp only [vfOrderLeForm, SortedFormula.realize_neg, realize_vfOrderLtForm, not_lt]

/-- Quantifier-free `L_RCF^RV`-formula expressing `ι(rv(a + √−1 b)) = (r, s)` on VF terms `a, b`
and RV terms `r, s`. -/
def iotaRvGraphForm {Var : TCsort → Type*}
    (a b : SortedTerm orderedFieldLanguage ℚ Var .vf)
    (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  let case1 := (vfOrderLtForm a b).conjunction
    ((SortedFormula.equal r (rvOfVFTerm a)).conjunction (SortedFormula.equal s rvZeroTerm))
  let case2 := (vfOrderLtForm b a).conjunction
    ((SortedFormula.equal r rvZeroTerm).conjunction (SortedFormula.equal s (rvOfVFTerm b)))
  let case3 := ((vfOrderLtForm a b).neg.conjunction (vfOrderLtForm b a).neg).conjunction
    ((SortedFormula.equal r (rvOfVFTerm a)).conjunction (SortedFormula.equal s (rvOfVFTerm b)))
  case1.disjunction (case2.disjunction case3)

theorem realize_iotaRvGraphForm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (a b : SortedTerm orderedFieldLanguage ℚ Var .vf)
    (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    (iotaRvGraphForm a b r s).realize realPuiseuxTCVFStructure v ↔
      rvComplexToRealPair (rvOfField (pairToComplexPuiseux
        (a.realize realPuiseuxTCVFStructure v, b.realize realPuiseuxTCVFStructure v))) =
      (r.realize realPuiseuxTCVFStructure v, s.realize realPuiseuxTCVFStructure v) := by
  simp only [iotaRvGraphForm, SortedFormula.realize_disjunction, SortedFormula.realize_conjunction,
    SortedFormula.realize_neg, SortedFormula.realize, realize_vfOrderLtForm, realize_rvOfVFTerm,
    realize_rvZeroTerm]
  generalize a.realize realPuiseuxTCVFStructure v = av
  generalize b.realize realPuiseuxTCVFStructure v = bv
  generalize r.realize realPuiseuxTCVFStructure v = rv_
  generalize s.realize realPuiseuxTCVFStructure v = sv
  rw [rvComplexToRealPair_rv_eq av bv]
  by_cases hlt : (av : HahnSeries ℚ ℝ).orderTop < (bv : HahnSeries ℚ ℝ).orderTop
  · have hngt : ¬ (bv : HahnSeries ℚ ℝ).orderTop < (av : HahnSeries ℚ ℝ).orderTop := not_lt_of_gt hlt
    simp [hlt, hngt, eq_comm]
  · by_cases hgt : (bv : HahnSeries ℚ ℝ).orderTop < (av : HahnSeries ℚ ℝ).orderTop
    · simp [hlt, hgt, eq_comm]
    · simp [hlt, hgt, eq_comm]

/-- Quantifier-free `L_RCF^RV`-formula expressing `(r, s) ∈ Set.range ι` on RV terms `r, s`. -/
def inRangeIotaForm {Var : TCsort → Type*}
    (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  (SortedFormula.equal r rvZeroTerm).disjunction
    ((SortedFormula.equal s rvZeroTerm).disjunction
      (residueNonzeroForm (rvMulTerm r (rvInvTerm s))))

theorem realize_inRangeIotaForm {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s)
    (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    (inRangeIotaForm r s).realize realPuiseuxTCVFStructure v ↔
      (r.realize realPuiseuxTCVFStructure v, s.realize realPuiseuxTCVFStructure v) ∈
        Set.range rvComplexToRealPair := by
  rw [mem_range_rvComplexToRealPair_iff]
  simp only [inRangeIotaForm, SortedFormula.realize_disjunction, SortedFormula.realize,
    realize_rvZeroTerm, realize_residueNonzeroForm, realize_rvMulTerm, realize_rvInvTerm]
  generalize r.realize realPuiseuxTCVFStructure v = x
  generalize s.realize realPuiseuxTCVFStructure v = y
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · simp only [hx, hy, false_or]
      rw [map_mul, map_inv₀ (unsignedValue realPuiseuxValuationRing) y]
      have huy : unsignedValue realPuiseuxValuationRing y ≠ 0 := by
        obtain ⟨b, rfl⟩ := rv_surjective realPuiseuxValuationRing y
        rw [unsignedValue_rv]
        exact (map_ne_zero _).mpr (fun h0 => hy (by rw [h0, map_zero]))
      exact mul_inv_eq_one₀ huy

end ComplexPairs

/-- **§4.2.2**: The composite `(a, b) ↦ ι(rv(a + √−1 b))` from `ℝ⟨⟨t⟩⟩²` to `RV_∞(ℝ⟨⟨t⟩⟩)²` is
`0`-definable (quantifier-free) in the `TCVF`-structure `realPuiseuxTCVFStructure` (hence also
definable over `realPuiseuxOrdFullBase`).

Formalizes §4.2.2. -/
theorem rvComplexToRealPair_comp_rv_definable_empty :
    SortedDefinableOver realPuiseuxTCVFStructure (fun _ => (∅ : Set _))
      {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables 2 (Fin 2)) |
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (x .vf 0, x .vf 1))) =
          (x .rv 0, x .rv 1)} := by
  refine ⟨ComplexPairs.iotaRvGraphForm (.var (.inr 0)) (.var (.inr 1))
    (.var (.inr 0)) (.var (.inr 1)), fun x => ?_⟩
  rw [Set.mem_ofPred_eq, ComplexPairs.realize_iotaRvGraphForm]
  rfl

/-- Definability of `(a, b) ↦ ι(rv(a + √−1 b))` over `realPuiseuxOrdFullBase`. -/
theorem rvComplexToRealPair_comp_rv_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables 2 (Fin 2)) |
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (x .vf 0, x .vf 1))) =
          (x .rv 0, x .rv 1)} :=
  rvComplexToRealPair_comp_rv_definable_empty.mono (fun _ => Set.empty_subset _)

/-- **§4.2.2**: The image `Set.range ι ⊆ RV_∞(ℝ⟨⟨t⟩⟩)²` is `0`-definable (quantifier-free) in
`realPuiseuxTCVFStructure`. -/
theorem range_rvComplexToRealPair_definable_empty :
    SortedDefinableOver realPuiseuxTCVFStructure (fun _ => (∅ : Set _))
      {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (RVVariables (Fin 2)) |
        (x .rv 0, x .rv 1) ∈ Set.range rvComplexToRealPair} := by
  refine ⟨ComplexPairs.inRangeIotaForm (.var (.inr 0)) (.var (.inr 1)), fun x => ?_⟩
  rw [Set.mem_ofPred_eq, ComplexPairs.realize_inRangeIotaForm]
  rfl

/-- The image `Set.range ι` is an RV-definable set (`isRVSet`) over `realPuiseuxOrdFullBase`. -/
theorem range_rvComplexToRealPair_isRVSet :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      {t : Fin 2 → RealPuiseuxRV0 | (t 0, t 1) ∈ Set.range rvComplexToRealPair} :=
  range_rvComplexToRealPair_definable_empty.mono (fun _ => Set.empty_subset _)

/-! ### Part 3: Example 4.21 -/

/-- Interleaved coordinate identification `(Fin n → ℂ⟨⟨t⟩⟩) ≃ (Fin (2 * n) → ℝ⟨⟨t⟩⟩)` sending
`c = (c₀, …, c_{n-1})` to `(Re c₀, Im c₀, …, Re c_{n-1}, Im c_{n-1})`. -/
def vfTupleEquiv (n : ℕ) : (Fin n → ComplexPuiseux) ≃ (Fin (2 * n) → RealPuiseux) where
  toFun c j :=
    if j.val % 2 = 0 then
      complexPuiseuxRe (c ⟨j.val / 2, by omega⟩)
    else
      complexPuiseuxIm (c ⟨j.val / 2, by omega⟩)
  invFun p i :=
    pairToComplexPuiseux (p ⟨2 * i.val, by omega⟩, p ⟨2 * i.val + 1, by omega⟩)
  left_inv c := by
    funext i
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have h1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * i.val) / 2 = i.val := by omega
    have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [h0, ↓reduceIte, h1, hd0, hd1, Fin.eta]
    exact (complexPuiseux_eq_re_add_I_mul_im (c i)).symm
  right_inv p := by
    funext j
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceIte, complexPuiseuxRe_pair]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceIte, complexPuiseuxIm_pair]
      congr 1; apply Fin.ext; dsimp only; omega

@[simp]
theorem vfTupleEquiv_re {n : ℕ} (c : Fin n → ComplexPuiseux) (i : Fin n) :
    vfTupleEquiv n c ⟨2 * i.val, by omega⟩ = complexPuiseuxRe (c i) := by
  have h0 : (2 * i.val) % 2 = 0 := by omega
  have hd0 : (2 * i.val) / 2 = i.val := by omega
  simp [vfTupleEquiv, h0, hd0]

@[simp]
theorem vfTupleEquiv_im {n : ℕ} (c : Fin n → ComplexPuiseux) (i : Fin n) :
    vfTupleEquiv n c ⟨2 * i.val + 1, by omega⟩ = complexPuiseuxIm (c i) := by
  have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
  simp [vfTupleEquiv, hd1]

namespace ComplexPairs

/-- Ring homomorphism `ℂ →+* GaussianPair (MvPolynomial (Fin (2 * n)) ℝ)` sending
`z ↦ (C z.re, C z.im)`. -/
def complexToGaussianPoly (n : ℕ) : ℂ →+* GaussianPair (MvPolynomial (Fin (2 * n)) ℝ) where
  toFun z := ⟨MvPolynomial.C z.re, MvPolynomial.C z.im⟩
  map_one' := by apply GaussianPair.ext <;> simp
  map_mul' z w := by apply GaussianPair.ext <;> simp
  map_zero' := by apply GaussianPair.ext <;> simp
  map_add' z w := by apply GaussianPair.ext <;> simp

/-- Ring homomorphism `ℂ[x₁, …, xₙ] →+* GaussianPair (ℝ[a₁, b₁, …, aₙ, bₙ])` substituting
`xᵢ ↦ (aᵢ, bᵢ)`. -/
def mvPolyToGaussian {n : ℕ} :
    MvPolynomial (Fin n) ℂ →+* GaussianPair (MvPolynomial (Fin (2 * n)) ℝ) :=
  MvPolynomial.eval₂Hom (complexToGaussianPoly n)
    (fun i => ⟨MvPolynomial.X ⟨2 * i.val, by omega⟩, MvPolynomial.X ⟨2 * i.val + 1, by omega⟩⟩)

/-- Ring homomorphism `GaussianPair (MvPolynomial (Fin (2 * n)) ℝ) →+* GaussianPair RealPuiseux`
evaluating both real polynomial components at `p : Fin (2 * n) → RealPuiseux`. -/
def evalGaussianPoly {n : ℕ} (p : Fin (2 * n) → RealPuiseux) :
    GaussianPair (MvPolynomial (Fin (2 * n)) ℝ) →+* GaussianPair RealPuiseux where
  toFun g := ⟨MvPolynomial.eval₂ realToRealPuiseux p g.re,
              MvPolynomial.eval₂ realToRealPuiseux p g.im⟩
  map_one' := by apply GaussianPair.ext <;> simp
  map_mul' g₁ g₂ := by apply GaussianPair.ext <;> simp
  map_zero' := by apply GaussianPair.ext <;> simp
  map_add' g₁ g₂ := by apply GaussianPair.ext <;> simp

/-- Power term `t ^ k` in `SortedTerm orderedFieldLanguage ℚ`. -/
def vfPowTerm {Var : TCsort → Type*} (t : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    ℕ → SortedTerm orderedFieldLanguage ℚ Var .vf
  | 0 => vfOneTerm
  | k + 1 => vfMulTerm (vfPowTerm t k) t

theorem realize_vfPowTerm {Var : TCsort → Type*}
    (v : ∀ s, Var s → PuiSort s) (t : SortedTerm orderedFieldLanguage ℚ Var .vf) (k : ℕ) :
    (vfPowTerm t k).realize realPuiseuxTCVFStructure v =
      (t.realize realPuiseuxTCVFStructure v) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vfPowTerm, realize_vfMulTerm, ih, pow_succ]

/-- Every real multivariate polynomial `P ∈ ℝ[x₁, …, x_m]` evaluates to an `L_RCF^RV`-term with
real constant parameters. -/
def mvPolyToSortedTerm {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ MixedVariables m (Fin 0) s) .vf :=
  P.support.toList.foldr
    (fun d acc =>
      let coeffTerm : SortedTerm orderedFieldLanguage ℚ
          (fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ MixedVariables m (Fin 0) s) .vf :=
        .var (.inl ⟨realToRealPuiseux (P.coeff d), Set.mem_univ _⟩)
      let monTerm : SortedTerm orderedFieldLanguage ℚ
          (fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ MixedVariables m (Fin 0) s) .vf :=
        d.support.toList.foldr
          (fun i mAcc => vfMulTerm (vfPowTerm (.var (.inr i)) (d i)) mAcc)
          vfOneTerm
      vfAddTerm (vfMulTerm coeffTerm monTerm) acc)
    vfZeroTerm

theorem realize_mvPolyToSortedTerm {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (x : SortedAssignment PuiSort (MixedVariables m (Fin 0))) :
    (mvPolyToSortedTerm P).realize realPuiseuxTCVFStructure
      (fun s => Sum.elim Subtype.val (x s)) =
      MvPolynomial.eval₂ realToRealPuiseux (x .vf) P := by
  unfold mvPolyToSortedTerm
  let v : ∀ s, ((realPuiseuxOrdFullBase.carrier s : Type) ⊕ MixedVariables m (Fin 0) s) → PuiSort s :=
    fun s => Sum.elim Subtype.val (x s)
  have hfold_add : ∀ (l : List (Fin m →₀ ℕ)),
      (l.foldr (fun d acc =>
        vfAddTerm (vfMulTerm
          (.var (.inl ⟨realToRealPuiseux (P.coeff d), Set.mem_univ _⟩))
          (d.support.toList.foldr (fun i mAcc =>
            vfMulTerm (vfPowTerm (.var (.inr i)) (d i)) mAcc) vfOneTerm)) acc)
        vfZeroTerm).realize realPuiseuxTCVFStructure v =
      (l.map fun d => realToRealPuiseux (P.coeff d) *
        ∏ i ∈ d.support, (x .vf i) ^ (d i)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, realize_vfAddTerm, realize_vfMulTerm, ih]
      congr 1
      have hfold_mul : ∀ (s : List (Fin m)),
          (s.foldr (fun i mAcc =>
            vfMulTerm (vfPowTerm (.var (.inr i)) (d i)) mAcc) vfOneTerm).realize
              realPuiseuxTCVFStructure v =
          (s.map fun i => (x .vf i) ^ (d i)).prod := by
        intro s
        induction s with
        | nil => rfl
        | cons i is ihs =>
          simp only [List.foldr_cons, List.map_cons, List.prod_cons, realize_vfMulTerm, ihs]
          rw [realize_vfPowTerm]
          rfl
      rw [hfold_mul]
      change realToRealPuiseux (P.coeff d) * _ = _
      congr 1
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
  rw [hfold_add]
  change (P.support.toList.map fun d => realToRealPuiseux (P.coeff d) *
    ∏ i ∈ d.support, (x .vf i) ^ (d i)).sum = _
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, MvPolynomial.eval₂_eq']
  change ∑ d ∈ P.support, realToRealPuiseux (P.coeff d) * ∏ i ∈ d.support, (x .vf i) ^ (d i) =
    ∑ d ∈ P.support, realToRealPuiseux (P.coeff d) * ∏ i : Fin m, (x .vf i) ^ (d i)
  refine Finset.sum_congr rfl fun d _ => congrArg _ ?_
  exact Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
    simp [Finsupp.notMem_support_iff.mp hi])

end ComplexPairs

/-- Real part `Re f ∈ ℝ[a₁, b₁, …, aₙ, bₙ]` of a complex polynomial `f ∈ ℂ[x₁, …, xₙ]`, obtained
by writing `xᵢ = aᵢ + √−1 bᵢ`. -/
def mvPolyRe {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (2 * n)) ℝ :=
  (ComplexPairs.mvPolyToGaussian f).re

/-- Imaginary part `Im f ∈ ℝ[a₁, b₁, …, aₙ, bₙ]` of a complex polynomial `f ∈ ℂ[x₁, …, xₙ]`,
obtained by writing `xᵢ = aᵢ + √−1 bᵢ`. -/
def mvPolyIm {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (2 * n)) ℝ :=
  (ComplexPairs.mvPolyToGaussian f).im

/-- Evaluation of a complex polynomial `f ∈ ℂ[x₁, …, xₙ]` at a tuple `c ∈ ℂ⟨⟨t⟩⟩ⁿ`. -/
def evalComplexPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (c : Fin n → ComplexPuiseux) :
    ComplexPuiseux :=
  MvPolynomial.eval₂ (puiseuxConstant (k := ℂ)) c f

/-- Evaluation of a real polynomial `P ∈ ℝ[x₁, …, x_m]` at a tuple `p ∈ ℝ⟨⟨t⟩⟩^m`. -/
def evalRealPoly {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (p : Fin m → RealPuiseux) : RealPuiseux :=
  MvPolynomial.eval₂ realToRealPuiseux p P

namespace ComplexPairs

theorem evalComplexPoly_gaussian {n : ℕ} (p : Fin (2 * n) → RealPuiseux) :
    complexPuiseuxRingEquivGaussian.toRingHom.comp
      (MvPolynomial.eval₂Hom (puiseuxConstant (k := ℂ)) ((vfTupleEquiv n).symm p)) =
      (evalGaussianPoly p).comp mvPolyToGaussian := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, mvPolyToGaussian,
      complexToGaussianPoly, evalGaussianPoly, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MvPolynomial.eval₂_C]
    apply GaussianPair.ext <;> apply Subtype.ext <;> ext q
    · change ((puiseuxConstant z : HahnSeries ℚ ℂ).coeff q).re =
        ((realToRealPuiseux z.re : RealPuiseux) : HahnSeries ℚ ℝ).coeff q
      rw [puiseuxConstant_coe, realToRealPuiseux_coe, HahnSeries.C_apply, HahnSeries.C_apply]
      by_cases hq : q = 0
      · subst hq; simp
      · simp [HahnSeries.coeff_single_of_ne hq]
    · change ((puiseuxConstant z : HahnSeries ℚ ℂ).coeff q).im =
        ((realToRealPuiseux z.im : RealPuiseux) : HahnSeries ℚ ℝ).coeff q
      rw [puiseuxConstant_coe, realToRealPuiseux_coe, HahnSeries.C_apply, HahnSeries.C_apply]
      by_cases hq : q = 0
      · subst hq; simp
      · simp [HahnSeries.coeff_single_of_ne hq]
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mvPolyToGaussian,
      evalGaussianPoly, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MvPolynomial.eval₂_X]
    apply GaussianPair.ext
    · change complexPuiseuxRe (pairToComplexPuiseux _) = p ⟨2 * i.val, _⟩
      exact complexPuiseuxRe_pair _ _
    · change complexPuiseuxIm (pairToComplexPuiseux _) = p ⟨2 * i.val + 1, _⟩
      exact complexPuiseuxIm_pair _ _

end ComplexPairs

theorem complexPuiseuxRe_evalComplexPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ)
    (p : Fin (2 * n) → RealPuiseux) :
    complexPuiseuxRe (evalComplexPoly f ((vfTupleEquiv n).symm p)) =
      evalRealPoly (mvPolyRe f) p :=
  congrArg (fun φ => (φ f).re) (ComplexPairs.evalComplexPoly_gaussian p)

theorem complexPuiseuxIm_evalComplexPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ)
    (p : Fin (2 * n) → RealPuiseux) :
    complexPuiseuxIm (evalComplexPoly f ((vfTupleEquiv n).symm p)) =
      evalRealPoly (mvPolyIm f) p :=
  congrArg (fun φ => (φ f).im) (ComplexPairs.evalComplexPoly_gaussian p)

/-- **Example 4.21**: For `f, g ∈ ℂ[x₁, …, xₙ]`, the set `{c ∈ ℂ⟨⟨t⟩⟩ⁿ : v f(c) ≤ v g(c)}`, viewed
as a subset of `ℝ⟨⟨t⟩⟩^{2n}` via `vfTupleEquiv`, equals the union of
`{v Re f ≤ v Re g} ∩ {v Re f ≤ v Im g}` and `{v Im f ≤ v Re g} ∩ {v Im f ≤ v Im g}`.

Formalizes Example 4.21.

Note on Lean form: the paper's additive valuation `v` is written as `HahnSeries.orderTop` into
`WithTop ℚ` (see `example_4_21_valuation` for the Krull multiplicative valuation counterpart). -/
theorem example_4_21 {n : ℕ} (f g : MvPolynomial (Fin n) ℂ) :
    {p : Fin (2 * n) → RealPuiseux |
      (evalComplexPoly f ((vfTupleEquiv n).symm p) : HahnSeries ℚ ℂ).orderTop ≤
        (evalComplexPoly g ((vfTupleEquiv n).symm p) : HahnSeries ℚ ℂ).orderTop} =
    ({p : Fin (2 * n) → RealPuiseux |
        (evalRealPoly (mvPolyRe f) p : HahnSeries ℚ ℝ).orderTop ≤
          (evalRealPoly (mvPolyRe g) p : HahnSeries ℚ ℝ).orderTop} ∩
     {p : Fin (2 * n) → RealPuiseux |
        (evalRealPoly (mvPolyRe f) p : HahnSeries ℚ ℝ).orderTop ≤
          (evalRealPoly (mvPolyIm g) p : HahnSeries ℚ ℝ).orderTop}) ∪
    ({p : Fin (2 * n) → RealPuiseux |
        (evalRealPoly (mvPolyIm f) p : HahnSeries ℚ ℝ).orderTop ≤
          (evalRealPoly (mvPolyRe g) p : HahnSeries ℚ ℝ).orderTop} ∩
     {p : Fin (2 * n) → RealPuiseux |
        (evalRealPoly (mvPolyIm f) p : HahnSeries ℚ ℝ).orderTop ≤
          (evalRealPoly (mvPolyIm g) p : HahnSeries ℚ ℝ).orderTop}) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  rw [complexPuiseux_orderTop_eq_min, complexPuiseux_orderTop_eq_min,
    complexPuiseuxRe_evalComplexPoly, complexPuiseuxIm_evalComplexPoly,
    complexPuiseuxRe_evalComplexPoly, complexPuiseuxIm_evalComplexPoly,
    min_le_iff, le_min_iff, le_min_iff]

/-- **Example 4.21 (multiplicative Krull valuation form)**: In terms of `puiseuxValuation ℂ` and
`realPuiseuxValuation`, the additive inequality `v f(c) ≤ v g(c)` corresponds to
`puiseuxValuation ℂ (g c) ≤ puiseuxValuation ℂ (f c)`. -/
theorem example_4_21_valuation {n : ℕ} (f g : MvPolynomial (Fin n) ℂ) :
    {p : Fin (2 * n) → RealPuiseux |
      puiseuxValuation ℂ (evalComplexPoly g ((vfTupleEquiv n).symm p)) ≤
        puiseuxValuation ℂ (evalComplexPoly f ((vfTupleEquiv n).symm p))} =
    ({p : Fin (2 * n) → RealPuiseux |
        realPuiseuxValuation (evalRealPoly (mvPolyRe g) p) ≤
          realPuiseuxValuation (evalRealPoly (mvPolyRe f) p)} ∩
     {p : Fin (2 * n) → RealPuiseux |
        realPuiseuxValuation (evalRealPoly (mvPolyIm g) p) ≤
          realPuiseuxValuation (evalRealPoly (mvPolyRe f) p)}) ∪
    ({p : Fin (2 * n) → RealPuiseux |
        realPuiseuxValuation (evalRealPoly (mvPolyRe g) p) ≤
          realPuiseuxValuation (evalRealPoly (mvPolyIm f) p)} ∩
     {p : Fin (2 * n) → RealPuiseux |
        realPuiseuxValuation (evalRealPoly (mvPolyIm g) p) ≤
          realPuiseuxValuation (evalRealPoly (mvPolyIm f) p)}) :=
  example_4_21 f g

/-- **Example 4.21 (definability in `puR`)**: The set `{c ∈ ℂ⟨⟨t⟩⟩ⁿ : v f(c) ≤ v g(c)}` viewed in
`ℝ⟨⟨t⟩⟩^{2n}` is quantifier-free definable in `realPuiseuxTCVFStructure` over
`realPuiseuxOrdFullBase`. -/
theorem example_4_21_definable {n : ℕ} (f g : MvPolynomial (Fin n) ℂ) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables (2 * n) (Fin 0)) |
        (evalComplexPoly f ((vfTupleEquiv n).symm (x .vf)) : HahnSeries ℚ ℂ).orderTop ≤
          (evalComplexPoly g ((vfTupleEquiv n).symm (x .vf)) : HahnSeries ℚ ℂ).orderTop} := by
  let rf := ComplexPairs.mvPolyToSortedTerm (mvPolyRe f)
  let imf := ComplexPairs.mvPolyToSortedTerm (mvPolyIm f)
  let rg := ComplexPairs.mvPolyToSortedTerm (mvPolyRe g)
  let img := ComplexPairs.mvPolyToSortedTerm (mvPolyIm g)
  refine ⟨((ComplexPairs.vfOrderLeForm rf rg).conjunction (ComplexPairs.vfOrderLeForm rf img)).disjunction
    ((ComplexPairs.vfOrderLeForm imf rg).conjunction (ComplexPairs.vfOrderLeForm imf img)), fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, SortedFormula.realize_disjunction, SortedFormula.realize_conjunction,
    ComplexPairs.realize_vfOrderLeForm]
  dsimp only [rf, imf, rg, img]
  rw [ComplexPairs.realize_mvPolyToSortedTerm, ComplexPairs.realize_mvPolyToSortedTerm,
    ComplexPairs.realize_mvPolyToSortedTerm, ComplexPairs.realize_mvPolyToSortedTerm]
  have h := congrArg (fun S : Set (Fin (2 * n) → RealPuiseux) => x .vf ∈ S) (example_4_21 f g)
  simpa only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, evalRealPoly] using Iff.of_eq h

/-! ### Part 4A: Model-theoretic interpretation of `(PuiseuxOriginal.Carrier, canonicalInterpret)` in `realPuiseuxTCVFStructure` -/

/-- Interleaved RV embedding `(Fin r → RV_∞(ℂ⟨⟨t⟩⟩)) → (Fin (2 * r) → RV_∞(ℝ⟨⟨t⟩⟩))` applying
`ι = rvComplexToRealPair` coordinatewise. -/
def rvTupleEmbed (r : ℕ) (t : Fin r → PuiseuxOriginal.RV) : Fin (2 * r) → RealPuiseuxRV0 :=
  fun j =>
    if j.val % 2 = 0 then
      (rvComplexToRealPair (t ⟨j.val / 2, by omega⟩)).1
    else
      (rvComplexToRealPair (t ⟨j.val / 2, by omega⟩)).2

@[simp]
theorem rvTupleEmbed_fst {r : ℕ} (t : Fin r → PuiseuxOriginal.RV) (i : Fin r) :
    rvTupleEmbed r t ⟨2 * i.val, by omega⟩ = (rvComplexToRealPair (t i)).1 := by
  have h0 : (2 * i.val) % 2 = 0 := by omega
  have hd0 : (2 * i.val) / 2 = i.val := by omega
  simp [rvTupleEmbed, h0, hd0]

@[simp]
theorem rvTupleEmbed_snd {r : ℕ} (t : Fin r → PuiseuxOriginal.RV) (i : Fin r) :
    rvTupleEmbed r t ⟨2 * i.val + 1, by omega⟩ = (rvComplexToRealPair (t i)).2 := by
  have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
  simp [rvTupleEmbed, hd1]

theorem rvTupleEmbed_injective (r : ℕ) : Function.Injective (rvTupleEmbed r) := by
  intro t₁ t₂ h
  funext i
  apply rvComplexToRealPair_injective
  exact Prod.ext
    ((rvTupleEmbed_fst t₁ i).symm.trans ((congrFun h ⟨2 * i.val, by omega⟩).trans (rvTupleEmbed_fst t₂ i)))
    ((rvTupleEmbed_snd t₁ i).symm.trans ((congrFun h ⟨2 * i.val + 1, by omega⟩).trans (rvTupleEmbed_snd t₂ i)))

namespace ComplexPairs

/-! #### Algebraic properties of `rvOfField`, `rvComplexToRealPair`, and `PuiseuxOriginal` operations -/

theorem rvComplexToRealPair_some_one : rvComplexToRealPair (some 1) = (1, 0) := by
  have h1 : pairToComplexPuiseux (1, 0) = 1 := by simp [pairToComplexPuiseux]
  have hrv : rvOfField (1 : ComplexPuiseux) = some 1 := by
    rw [rvOfField_eq_some_iff 1 one_ne_zero]
    congr 1
    apply Prod.ext
    · exact congrArg Multiplicative.ofAdd HahnSeries.order_one
    · exact Units.ext HahnSeries.leadingCoeff_one
  rw [← hrv, ← h1, rvComplexToRealPair_rv_eq]
  have hlt : ((1 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop <
      ((0 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := by
    change (1 : HahnSeries ℚ ℝ).orderTop < (0 : HahnSeries ℚ ℝ).orderTop
    rw [HahnSeries.orderTop_one, HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top 0
  rw [ite_eq_left hlt, map_one]

theorem value_rvOfField_eq_orderTop (c : ComplexPuiseux) :
    PuiseuxOriginal.value (rvOfField c) = (c : HahnSeries ℚ ℂ).orderTop := by
  by_cases hc : c = 0
  · subst hc
    rw [rvOfField_zero, Subfield.coe_zero, HahnSeries.orderTop_zero]
    rfl
  · have hc' : (c : HahnSeries ℚ ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
    rw [rvOfField_eq_some_iff c hc]
    exact HahnSeries.order_eq_orderTop_of_ne_zero hc'

theorem rvOfField_mul (x y : ComplexPuiseux) :
    rvOfField (x * y) = PuiseuxOriginal.rvMul (rvOfField x) (rvOfField y) := by
  by_cases hx : x = 0
  · subst hx; simp [rvOfField_zero, PuiseuxOriginal.rvMul]
  · by_cases hy : y = 0
    · subst hy
      simp only [mul_zero, rvOfField_zero]
      cases rvOfField x <;> rfl
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      have hx' : (x : HahnSeries ℚ ℂ) ≠ 0 := fun h => hx (Subtype.ext h)
      have hy' : (y : HahnSeries ℚ ℂ) ≠ 0 := fun h => hy (Subtype.ext h)
      rw [rvOfField_eq_some_iff (x * y) hxy, rvOfField_eq_some_iff x hx, rvOfField_eq_some_iff y hy]
      change some _ = some _
      congr 1
      apply Prod.ext
      · change Multiplicative.ofAdd ((x : HahnSeries ℚ ℂ) * (y : HahnSeries ℚ ℂ)).order =
          Multiplicative.ofAdd (x : HahnSeries ℚ ℂ).order * Multiplicative.ofAdd (y : HahnSeries ℚ ℂ).order
        rw [HahnSeries.order_mul hx' hy']
        rfl
      · apply Units.ext
        change ((x : HahnSeries ℚ ℂ) * (y : HahnSeries ℚ ℂ)).leadingCoeff =
          (x : HahnSeries ℚ ℂ).leadingCoeff * (y : HahnSeries ℚ ℂ).leadingCoeff
        exact HahnSeries.leadingCoeff_mul _ _

theorem rvOfField_inv (x : ComplexPuiseux) :
    rvOfField x⁻¹ = PuiseuxOriginal.rvInv (rvOfField x) := by
  by_cases hx : x = 0
  · subst hx; simp [rvOfField_zero, PuiseuxOriginal.rvInv]
  · have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx
    have hmul : PuiseuxOriginal.rvMul (rvOfField x⁻¹) (rvOfField x) = some 1 := by
      rw [← rvOfField_mul, inv_mul_cancel₀ hx]
      rw [rvOfField_eq_some_iff 1 one_ne_zero]
      congr 1
      apply Prod.ext
      · exact congrArg Multiplicative.ofAdd HahnSeries.order_one
      · exact Units.ext HahnSeries.leadingCoeff_one
    rw [rvOfField_eq_some_iff x⁻¹ hxinv, rvOfField_eq_some_iff x hx] at hmul ⊢
    change some _ = some _
    congr 1
    exact eq_inv_of_mul_eq_one_left (Option.some.inj hmul)

theorem unsignedValue_realPuiseuxRV_symm_eq_one_iff (q : Multiplicative ℚ) (c : ℝˣ) :
    unsignedValue realPuiseuxValuationRing (realPuiseuxRVEquiv.symm (q, c) : RealPuiseuxRV0) = 1 ↔
      q = 1 := by
  have h1 : (realPuiseuxRVEquiv.symm (q, c) : RealPuiseuxRV0) =
      rv realPuiseuxValuationRing (puiseuxMonomial q.toAdd (c : ℝ)) := by
    have hq : q = Multiplicative.ofAdd q.toAdd := rfl
    rw [hq, realPuiseuxRVEquiv_symm_apply]
    exact (rv_coe_unit realPuiseuxValuationRing _).symm
  rw [h1, unsignedValue_rv]
  have hle : realPuiseuxValuationRing.valuation (puiseuxMonomial q.toAdd (c : ℝ)) = 1 ↔
      (puiseuxMonomial q.toAdd (c : ℝ) : HahnSeries ℚ ℝ).orderTop = (0 : WithTop ℚ) := by
    rw [le_antisymm_iff, ← map_one realPuiseuxValuationRing.valuation,
      ← realPuiseux_orderTop_le_iff_valuation_le, ← realPuiseux_orderTop_le_iff_valuation_le,
      Subfield.coe_one, HahnSeries.orderTop_one, ← le_antisymm_iff, eq_comm]
  rw [hle]
  change (HahnSeries.single q.toAdd (c : ℝ)).orderTop = ((0 : ℚ) : WithTop ℚ) ↔ q = 1
  rw [HahnSeries.orderTop_single c.ne_zero, WithTop.coe_eq_coe]
  exact ⟨fun h => by change Multiplicative.ofAdd q.toAdd = Multiplicative.ofAdd 0; rw [h],
         fun h => congrArg Multiplicative.toAdd h⟩

theorem value_eq_zero_iff_rvComplexToRealPair (r : PuiseuxOriginal.RV) :
    PuiseuxOriginal.value r = 0 ↔
      unsignedValue realPuiseuxValuationRing (rvComplexToRealPair r).1 = 1 ∨
      unsignedValue realPuiseuxValuationRing (rvComplexToRealPair r).2 = 1 := by
  cases r with
  | none =>
    simp [PuiseuxOriginal.value, rvComplexToRealPair]
  | some p =>
    change (p.1.toAdd : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) ↔ _
    rw [WithTop.coe_eq_coe]
    have hp1 : p.1.toAdd = 0 ↔ p.1 = 1 :=
      ⟨fun h => by change Multiplicative.ofAdd p.1.toAdd = Multiplicative.ofAdd 0; rw [h],
       fun h => congrArg Multiplicative.toAdd h⟩
    rw [hp1]
    simp only [rvComplexToRealPair]
    by_cases hre : (p.2 : ℂ).re = 0
    · have him : (p.2 : ℂ).im ≠ 0 := fun hi => p.2.ne_zero (Complex.ext hre hi)
      rw [dite_eq_left hre, dite_eq_right him, map_zero,
        unsignedValue_realPuiseuxRV_symm_eq_one_iff]
      simp
    · by_cases him : (p.2 : ℂ).im = 0
      · rw [dite_eq_right hre, dite_eq_left him, map_zero,
          unsignedValue_realPuiseuxRV_symm_eq_one_iff]
        simp
      · rw [dite_eq_right hre, dite_eq_right him,
          unsignedValue_realPuiseuxRV_symm_eq_one_iff,
          unsignedValue_realPuiseuxRV_symm_eq_one_iff]
        simp

theorem inResidue_iff_rvComplexToRealPair (r : PuiseuxOriginal.RV) :
    PuiseuxOriginal.inResidue r ↔
      ((rvComplexToRealPair r).1 = 0 ∨
        unsignedValue realPuiseuxValuationRing (rvComplexToRealPair r).1 = 1) ∧
      ((rvComplexToRealPair r).2 = 0 ∨
        unsignedValue realPuiseuxValuationRing (rvComplexToRealPair r).2 = 1) := by
  cases r with
  | none =>
    simp [PuiseuxOriginal.inResidue, rvComplexToRealPair]
  | some p =>
    simp only [PuiseuxOriginal.inResidue, rvComplexToRealPair]
    by_cases hre : (p.2 : ℂ).re = 0
    · have him : (p.2 : ℂ).im ≠ 0 := fun hi => p.2.ne_zero (Complex.ext hre hi)
      rw [dite_eq_left hre, dite_eq_right him, unsignedValue_realPuiseuxRV_symm_eq_one_iff]
      simp [WithZero.coe_ne_zero]
    · by_cases him : (p.2 : ℂ).im = 0
      · rw [dite_eq_right hre, dite_eq_left him, unsignedValue_realPuiseuxRV_symm_eq_one_iff]
        simp [WithZero.coe_ne_zero]
      · rw [dite_eq_right hre, dite_eq_right him,
          unsignedValue_realPuiseuxRV_symm_eq_one_iff,
          unsignedValue_realPuiseuxRV_symm_eq_one_iff]
        simp [WithZero.coe_ne_zero]

theorem coeff_lt_zero_and_coeff_zero_of_inResidue {x : ComplexPuiseux}
    (hx : PuiseuxOriginal.inResidue (rvOfField x)) :
    (∀ q : ℚ, q < 0 → (x : HahnSeries ℚ ℂ).coeff q = 0) ∧
    (x : HahnSeries ℚ ℂ).coeff 0 = PuiseuxOriginal.residue (rvOfField x) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [rvOfField_zero, PuiseuxOriginal.residue]
  · have hx' : (x : HahnSeries ℚ ℂ) ≠ 0 := fun h => hx0 (Subtype.ext h)
    rw [rvOfField_eq_some_iff x hx0] at hx ⊢
    change Multiplicative.ofAdd (x : HahnSeries ℚ ℂ).order = 1 at hx
    have hord : (x : HahnSeries ℚ ℂ).order = 0 := congrArg Multiplicative.toAdd hx
    refine ⟨fun q hq => ?_, ?_⟩
    · apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx', hord]
      exact WithTop.coe_lt_coe.mpr hq
    · simp only [PuiseuxOriginal.residue, hx, ↓reduceIte, Units.val_mk0]
      rw [HahnSeries.leadingCoeff_eq, hord]

theorem kNeg_rvOfField_of_inResidue {x : ComplexPuiseux}
    (hx : PuiseuxOriginal.inResidue (rvOfField x)) :
    PuiseuxOriginal.kNeg (rvOfField x) = rvOfField (-x) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [rvOfField_zero, PuiseuxOriginal.kNeg, PuiseuxOriginal.inResidue,
      PuiseuxOriginal.residue, PuiseuxOriginal.residueLift]
  · have hx' : (x : HahnSeries ℚ ℂ) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hneg : -x ≠ 0 := neg_ne_zero.mpr hx0
    rw [PuiseuxOriginal.kNeg, ite_eq_left hx, rvOfField_eq_some_iff x hx0,
      rvOfField_eq_some_iff (-x) hneg]
    rw [rvOfField_eq_some_iff x hx0] at hx
    change Multiplicative.ofAdd (x : HahnSeries ℚ ℂ).order = 1 at hx
    have hord_neg : ((-x : ComplexPuiseux) : HahnSeries ℚ ℂ).order = (x : HahnSeries ℚ ℂ).order := by
      change (-(x : HahnSeries ℚ ℂ)).order = (x : HahnSeries ℚ ℂ).order
      exact HahnSeries.order_neg
    have hlc_neg : ((-x : ComplexPuiseux) : HahnSeries ℚ ℂ).leadingCoeff =
        -(x : HahnSeries ℚ ℂ).leadingCoeff := by
      change (-(x : HahnSeries ℚ ℂ)).leadingCoeff = -(x : HahnSeries ℚ ℂ).leadingCoeff
      exact HahnSeries.leadingCoeff_neg
    have hne_lc : -(x : HahnSeries ℚ ℂ).leadingCoeff ≠ 0 :=
      neg_ne_zero.mpr (HahnSeries.leadingCoeff_ne_zero.mpr hx')
    simp only [PuiseuxOriginal.residue, hx, ↓reduceIte, Units.val_mk0,
      PuiseuxOriginal.residueLift, dite_eq_right hne_lc]
    congr 1
    apply Prod.ext
    · change (1 : Multiplicative ℚ) = Multiplicative.ofAdd ((-x : ComplexPuiseux) : HahnSeries ℚ ℂ).order
      rw [hord_neg, hx]
    · apply Units.ext
      exact hlc_neg.symm

theorem kAdd_rvOfField_of_inResidue {x y : ComplexPuiseux}
    (hx : PuiseuxOriginal.inResidue (rvOfField x))
    (hy : PuiseuxOriginal.inResidue (rvOfField y)) :
    PuiseuxOriginal.kAdd (rvOfField x) (rvOfField y) =
      if PuiseuxOriginal.value (rvOfField (x + y)) = 0 then rvOfField (x + y) else none := by
  have hx' := coeff_lt_zero_and_coeff_zero_of_inResidue hx
  have hy' := coeff_lt_zero_and_coeff_zero_of_inResidue hy
  rw [PuiseuxOriginal.kAdd, ite_eq_left ⟨hx, hy⟩, PuiseuxOriginal.residueLift]
  have hneg_coeff : ∀ q : ℚ, q < 0 → ((x + y : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff q = 0 := by
    intro q hq
    rw [Subfield.coe_add, HahnSeries.coeff_add, hx'.1 q hq, hy'.1 q hq, add_zero]
  have h0_coeff : ((x + y : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff 0 =
      PuiseuxOriginal.residue (rvOfField x) + PuiseuxOriginal.residue (rvOfField y) := by
    rw [Subfield.coe_add, HahnSeries.coeff_add, hx'.2, hy'.2]
  by_cases hsum : PuiseuxOriginal.residue (rvOfField x) + PuiseuxOriginal.residue (rvOfField y) = 0
  · rw [dite_eq_left hsum]
    have hval_ne : PuiseuxOriginal.value (rvOfField (x + y)) ≠ 0 := by
      rw [value_rvOfField_eq_orderTop]
      intro h0
      have hxy : ((x + y : ComplexPuiseux) : HahnSeries ℚ ℂ) ≠ 0 := by
        intro hz
        rw [hz, HahnSeries.orderTop_zero] at h0
        exact WithTop.top_ne_coe h0
      have hord0 : ((x + y : ComplexPuiseux) : HahnSeries ℚ ℂ).order = 0 := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hxy] at h0
        exact WithTop.coe_inj.mp h0
      have hlc := HahnSeries.leadingCoeff_ne_zero.mpr hxy
      rw [HahnSeries.leadingCoeff_eq, hord0, h0_coeff] at hlc
      exact hlc hsum
    rw [ite_eq_right hval_ne]
  · rw [dite_eq_right hsum]
    have hxy0 : x + y ≠ 0 := by
      intro hz
      have := congrArg (fun u : ComplexPuiseux => (u : HahnSeries ℚ ℂ).coeff 0) hz
      rw [h0_coeff, Subfield.coe_zero, HahnSeries.coeff_zero] at this
      exact hsum this
    have hxy' : ((x + y : ComplexPuiseux) : HahnSeries ℚ ℂ) ≠ 0 := fun h => hxy0 (Subtype.ext h)
    have hord0 : ((x + y : ComplexPuiseux) : HahnSeries ℚ ℂ).order = 0 := by
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (h0_coeff.symm ▸ hsum)
      · by_contra hlt
        exact HahnSeries.leadingCoeff_ne_zero.mpr hxy'
          (HahnSeries.leadingCoeff_eq.trans (hneg_coeff _ (not_le.mp hlt)))
    have hval0 : PuiseuxOriginal.value (rvOfField (x + y)) = 0 := by
      rw [value_rvOfField_eq_orderTop, ← HahnSeries.order_eq_orderTop_of_ne_zero hxy', hord0]
      rfl
    rw [ite_eq_left hval0, rvOfField_eq_some_iff (x + y) hxy0]
    congr 1
    apply Prod.ext
    · exact congrArg Multiplicative.ofAdd hord0.symm
    · apply Units.ext
      rw [Units.val_mk0, Units.val_mk0, HahnSeries.leadingCoeff_eq, hord0, h0_coeff]

/-! #### General `SortedDefinableOver` pair-projection helpers -/

/-- Adjoin a pair `(y₀, y₁)` of variables of sort `s` to a variable family `Var`. -/
abbrev AddPair (Var : TCsort → Type) (s : TCsort) (t : TCsort) : Type :=
  Var t ⊕ (PLift (s = t) × Bool)

/-- Extend a sorted assignment by a pair `(y₀, y₁)` of sort `s`. -/
def extendPair {Var : TCsort → Type} {s : TCsort}
    (x : SortedAssignment PuiSort Var) (y₀ y₁ : PuiSort s) (t : TCsort) :
    AddPair Var s t → PuiSort t
  | .inl v => x t v
  | .inr (⟨h⟩, false) => h ▸ y₀
  | .inr (⟨h⟩, true) => h ▸ y₁

theorem SortedDefinableOver.project_pair {Var : TCsort → Type} {s : TCsort}
    {A : ∀ t, Set (PuiSort t)} {D : Set (SortedAssignment PuiSort (AddPair Var s))}
    (hD : SortedDefinableOver realPuiseuxTCVFStructure A D) :
    SortedDefinableOver realPuiseuxTCVFStructure A
      {x : SortedAssignment PuiSort Var | ∃ y₀ y₁ : PuiSort s, extendPair x y₀ y₁ ∈ D} := by
  let rename : ∀ t, AddPair Var s t → AddSortedVar (AddSortedVar Var s) s t := fun t w =>
    match w with
    | .inl v => .inl (.inl v)
    | .inr (h, false) => .inl (.inr h)
    | .inr (h, true) => .inr h
  have h1 := SortedDefinableOver.project_one s (hD.pullback_relabel rename)
  have h2 := SortedDefinableOver.project_one s h1
  convert h2 using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y₀ => exists_congr fun y₁ => ?_
  have heq : (fun t => extendSortedAssignment (extendSortedAssignment x y₀) y₁ t ∘ rename t) =
      extendPair x y₀ y₁ := by
    funext t w
    rcases w with v | ⟨⟨h⟩, b⟩
    · rfl
    · cases b <;> rfl
  rw [heq]

theorem SortedDefinableOver.forall_pair {Var : TCsort → Type} {s : TCsort}
    {A : ∀ t, Set (PuiSort t)} {D : Set (SortedAssignment PuiSort (AddPair Var s))}
    (hD : SortedDefinableOver realPuiseuxTCVFStructure A D) :
    SortedDefinableOver realPuiseuxTCVFStructure A
      {x : SortedAssignment PuiSort Var | ∀ y₀ y₁ : PuiSort s, extendPair x y₀ y₁ ∈ D} := by
  have h := (SortedDefinableOver.project_pair hD.compl).compl
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_not]

/-! #### Sort coding and structural translation of `LRV.Term` and `LRV.BoundedFormula` -/

/-- Convert `LRV.SortTag` to `GeneralizedEuler.Section2.TCsort`. -/
def toTCsort : SortTag → TCsort
  | .vf => .vf
  | .rv => .rv

/-- The sort of an element of `PuiseuxOriginal.Carrier = ComplexPuiseux ⊕ PuiseuxOriginal.RV`. -/
def carrierSort : PuiseuxOriginal.Carrier → SortTag
  | .inl _ => .vf
  | .inr _ => .rv

theorem sortEval_canonicalInterpret_iff (s : SortTag) (x : PuiseuxOriginal.Carrier) :
    @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret s x ↔
      carrierSort x = s := by
  cases x <;> cases s
  · exact ⟨fun _ => rfl, fun _ => trivial⟩
  · exact ⟨fun h => absurd trivial h, fun h => SortTag.noConfusion h⟩
  · exact ⟨fun h => False.elim h, fun h => SortTag.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => not_false⟩

/-- Encode an element of `PuiseuxOriginal.Carrier` as a pair in `PuiSort` of its sort. -/
def encodeCarrier : (x : PuiseuxOriginal.Carrier) →
    PuiSort (toTCsort (carrierSort x)) × PuiSort (toTCsort (carrierSort x))
  | .inl f => (complexPuiseuxRe f, complexPuiseuxIm f)
  | .inr r => rvComplexToRealPair r

/-- Encode an element of `PuiseuxOriginal.Carrier` with an explicit sort equality `carrierSort x = s`. -/
def encodeCarrierAt {s : SortTag} (x : PuiseuxOriginal.Carrier) (hx : carrierSort x = s) :
    PuiSort (toTCsort s) × PuiSort (toTCsort s) :=
  hx ▸ encodeCarrier x

theorem encodeCarrierAt_inl (f : ComplexPuiseux) :
    encodeCarrierAt (s := .vf) (.inl f) rfl = (complexPuiseuxRe f, complexPuiseuxIm f) := rfl

theorem encodeCarrierAt_inr (r : PuiseuxOriginal.RV) :
    encodeCarrierAt (s := .rv) (.inr r) rfl = rvComplexToRealPair r := rfl

theorem encodeCarrierAt_eq_of_eq {s : SortTag} {x y : PuiseuxOriginal.Carrier}
    (hx : carrierSort x = s) (hy : carrierSort y = s) (h : x = y) :
    encodeCarrierAt x hx = encodeCarrierAt y hy := by
  subst h; rfl

theorem encodeCarrierAt_injective {s : SortTag} {x y : PuiseuxOriginal.Carrier}
    (hx : carrierSort x = s) (hy : carrierSort y = s)
    (h : encodeCarrierAt x hx = encodeCarrierAt y hy) : x = y := by
  cases x with
  | inl f =>
    cases y with
    | inl g =>
      cases hx
      have h' : (complexPuiseuxRe f, complexPuiseuxIm f) = (complexPuiseuxRe g, complexPuiseuxIm g) := h
      exact congrArg Sum.inl (complexPuiseuxEquivPair.injective h')
    | inr r => exact SortTag.noConfusion (hx.trans hy.symm)
  | inr r =>
    cases y with
    | inl f => exact SortTag.noConfusion (hx.trans hy.symm)
    | inr r' =>
      cases hx
      exact congrArg Sum.inr (rvComplexToRealPair_injective h)

/-- Deterministic syntactic sort of any `LRV.Term (α ⊕ Fin n)` under `canonicalInterpret`. -/
def termSort {α : Type} {n : ℕ} (sα : α → SortTag) (sn : Fin n → SortTag) :
    LRV.Term (α ⊕ Fin n) → SortTag
  | .var (.inl a) => sα a
  | .var (.inr i) => sn i
  | .func f _ => Fn.resSort f

theorem carrierSort_realize_term {α : Type} {n : ℕ} (v : α → PuiseuxOriginal.Carrier)
    (sn : Fin n → SortTag) (xs : Fin n → PuiseuxOriginal.Carrier)
    (hxs : ∀ i, carrierSort (xs i) = sn i) (t : LRV.Term (α ⊕ Fin n)) :
    carrierSort (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
      (α ⊕ Fin n) (Sum.elim v xs) t) = termSort (carrierSort ∘ v) sn t := by
  cases t with
  | var w =>
    cases w with
    | inl a => rfl
    | inr i => exact hxs i
  | func f ts =>
    change carrierSort (if ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret
        (Fn.argSort f i) _ then PuiseuxOriginal.function f _
      else @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.resSort f)) =
      Fn.resSort f
    split_ifs
    · cases f <;> rfl
    · cases Fn.resSort f <;> rfl

/-- Sorted variable family in `L_RCF^RV` representing a tuple of `n` `Carrier` variables with
declared sorts `sn : Fin n → SortTag`. -/
def InterpVar {n : ℕ} (sn : Fin n → SortTag) : TCsort → Type
  | .vf => { i : Fin n // sn i = .vf } × Bool
  | .rv => { i : Fin n // sn i = .rv } × Bool

/-- Validity condition: every `.rv`-sorted variable pair lies in `Set.range ι`. -/
def ValidAssign {n : ℕ} (sn : Fin n → SortTag) (x : SortedAssignment PuiSort (InterpVar sn)) : Prop :=
  ∀ (i : Fin n) (hi : sn i = .rv),
    (x .rv (⟨i, hi⟩, false), x .rv (⟨i, hi⟩, true)) ∈ Set.range rvComplexToRealPair

/-- Decode a valid `SortedAssignment` back to a tuple `Fin n → PuiseuxOriginal.Carrier`. -/
def decodeTuple {n : ℕ} (sn : Fin n → SortTag) (x : SortedAssignment PuiSort (InterpVar sn))
    (hx : ValidAssign sn x) (i : Fin n) : PuiseuxOriginal.Carrier :=
  match h : sn i with
  | .vf => .inl (pairToComplexPuiseux (x .vf (⟨i, h⟩, false), x .vf (⟨i, h⟩, true)))
  | .rv => .inr (Classical.choose (hx i h))

theorem decodeTuple_sort {n : ℕ} (sn : Fin n → SortTag)
    (x : SortedAssignment PuiSort (InterpVar sn)) (hx : ValidAssign sn x) (i : Fin n) :
    carrierSort (decodeTuple sn x hx i) = sn i := by
  unfold decodeTuple
  split <;> simp_all [carrierSort]

theorem decodeTuple_encode_vf {n : ℕ} (sn : Fin n → SortTag)
    (x : SortedAssignment PuiSort (InterpVar sn)) (hx : ValidAssign sn x)
    (i : Fin n) (hi : sn i = .vf) :
    encodeCarrierAt (s := .vf) (decodeTuple sn x hx i) ((decodeTuple_sort sn x hx i).trans hi) =
      (x .vf (⟨i, hi⟩, false), x .vf (⟨i, hi⟩, true)) := by
  have hdec : decodeTuple sn x hx i =
      .inl (pairToComplexPuiseux (x .vf (⟨i, hi⟩, false), x .vf (⟨i, hi⟩, true))) := by
    unfold decodeTuple
    split
    · rfl
    · next h => exact SortTag.noConfusion (hi.symm.trans h)
  have henc : encodeCarrierAt (s := .vf) (decodeTuple sn x hx i) ((decodeTuple_sort sn x hx i).trans hi) =
      encodeCarrierAt (s := .vf)
        (.inl (pairToComplexPuiseux (x .vf (⟨i, hi⟩, false), x .vf (⟨i, hi⟩, true)))) rfl := by
    congr 1
  rw [henc, encodeCarrierAt_inl]
  exact Prod.ext (complexPuiseuxRe_pair _ _) (complexPuiseuxIm_pair _ _)

theorem decodeTuple_encode_rv {n : ℕ} (sn : Fin n → SortTag)
    (x : SortedAssignment PuiSort (InterpVar sn)) (hx : ValidAssign sn x)
    (i : Fin n) (hi : sn i = .rv) :
    encodeCarrierAt (s := .rv) (decodeTuple sn x hx i) ((decodeTuple_sort sn x hx i).trans hi) =
      (x .rv (⟨i, hi⟩, false), x .rv (⟨i, hi⟩, true)) := by
  have hdec : decodeTuple sn x hx i = .inr (Classical.choose (hx i hi)) := by
    unfold decodeTuple
    split
    · next h => exact SortTag.noConfusion (hi.symm.trans h)
    · rfl
  have henc : encodeCarrierAt (s := .rv) (decodeTuple sn x hx i) ((decodeTuple_sort sn x hx i).trans hi) =
      encodeCarrierAt (s := .rv) (.inr (Classical.choose (hx i hi))) rfl := by
    congr 1
  rw [henc, encodeCarrierAt_inr]
  exact Classical.choose_spec (hx i hi)

theorem validAssign_definable {n : ℕ} (sn : Fin n → SortTag) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (InterpVar sn) | ValidAssign sn x} := by
  have hi (i : { i : Fin n // sn i = .rv }) :
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {x : SortedAssignment PuiSort (InterpVar sn) |
          (x .rv (i, false), x .rv (i, true)) ∈ Set.range rvComplexToRealPair} := by
    have h := (range_rvComplexToRealPair_definable_empty.mono
      (B := realPuiseuxOrdFullBase.carrier) (fun _ => Set.empty_subset _)).pullback_relabel
      (W := InterpVar sn)
      (fun s => match s with
        | .vf => PEmpty.elim
        | .rv => fun j => match j with | ⟨0, _⟩ => (i, false) | ⟨1, _⟩ => (i, true))
    convert h using 1
    ext x; rfl
  have hall := SortedDefinableOver.iInter hi
  convert hall using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, ValidAssign]
  exact ⟨fun h ⟨i, hi⟩ => h i hi, fun h i hi => h ⟨i, hi⟩⟩

/-- Every constant pair `(c₀, c₁)` of sort `s` is definable over `realPuiseuxOrdFullBase`. -/
theorem constPair_definable {Var : TCsort → Type} {s : TCsort} (c₀ c₁ : PuiSort s) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (AddPair Var s) |
        x s (.inr (⟨rfl⟩, false)) = c₀ ∧ x s (.inr (⟨rfl⟩, true)) = c₁} :=
  (SortedDefinableOver.coordinate_eq_parameter (Var := AddPair Var s)
    (A := realPuiseuxOrdFullBase.carrier) s (.inr (⟨rfl⟩, false)) ⟨c₀, Set.mem_univ _⟩).inter
    (SortedDefinableOver.coordinate_eq_parameter (Var := AddPair Var s)
      (A := realPuiseuxOrdFullBase.carrier) s (.inr (⟨rfl⟩, true)) ⟨c₁, Set.mem_univ _⟩)

/-- Helper: definable graph of unary `rv`-pullback operations on `RV`:
`rvMul`, `rvInv`, `kNeg`, `kAdd`, and `rvLe`. -/
private theorem vfAddOp_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (MixedVariables 6 (Fin 0)) |
        x .vf 4 = x .vf 0 + x .vf 2 ∧ x .vf 5 = x .vf 1 + x .vf 3} := by
  refine ⟨(SortedFormula.equal (.var (.inr 4)) (vfAddTerm (.var (.inr 0)) (.var (.inr 2)))).conjunction
    (SortedFormula.equal (.var (.inr 5)) (vfAddTerm (.var (.inr 1)) (.var (.inr 3)))), fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, SortedFormula.realize_conjunction, SortedFormula.realize,
    realize_vfAddTerm, SortedTerm.realize, Sum.elim_inr]

private theorem vfNegOp_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (MixedVariables 4 (Fin 0)) |
        x .vf 2 = -x .vf 0 ∧ x .vf 3 = -x .vf 1} := by
  refine ⟨(SortedFormula.equal (.var (.inr 2)) (vfNegTerm (.var (.inr 0)))).conjunction
    (SortedFormula.equal (.var (.inr 3)) (vfNegTerm (.var (.inr 1)))), fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, SortedFormula.realize_conjunction, SortedFormula.realize,
    realize_vfNegTerm, SortedTerm.realize, Sum.elim_inr]

private theorem vfMulOp_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (MixedVariables 6 (Fin 0)) |
        x .vf 4 = x .vf 0 * x .vf 2 - x .vf 1 * x .vf 3 ∧
        x .vf 5 = x .vf 0 * x .vf 3 + x .vf 1 * x .vf 2} := by
  refine ⟨(SortedFormula.equal (.var (.inr 4))
      (vfSubTerm (vfMulTerm (.var (.inr 0)) (.var (.inr 2)))
        (vfMulTerm (.var (.inr 1)) (.var (.inr 3))))).conjunction
    (SortedFormula.equal (.var (.inr 5))
      (vfAddTerm (vfMulTerm (.var (.inr 0)) (.var (.inr 3)))
        (vfMulTerm (.var (.inr 1)) (.var (.inr 2))))), fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, SortedFormula.realize_conjunction, SortedFormula.realize,
    realize_vfSubTerm, realize_vfAddTerm, realize_vfMulTerm, SortedTerm.realize, Sum.elim_inr]

private theorem rvMulOp_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (RVVariables (Fin 6)) |
        ∃ r₁ r₂ : PuiseuxOriginal.RV,
          rvComplexToRealPair r₁ = (x .rv 0, x .rv 1) ∧
          rvComplexToRealPair r₂ = (x .rv 2, x .rv 3) ∧
          rvComplexToRealPair (PuiseuxOriginal.rvMul r₁ r₂) = (x .rv 4, x .rv 5)} := by
  let W := MixedVariables 4 (Fin 6)
  let tmulRe : SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s) .vf :=
    vfSubTerm (vfMulTerm (.var (.inr 0)) (.var (.inr 2)))
      (vfMulTerm (.var (.inr 1)) (.var (.inr 3)))
  let tmulIm : SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s) .vf :=
    vfAddTerm (vfMulTerm (.var (.inr 0)) (.var (.inr 3)))
      (vfMulTerm (.var (.inr 1)) (.var (.inr 2)))
  have hBody : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort W |
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 0, y .vf 1))) = (y .rv 0, y .rv 1) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 2, y .vf 3))) = (y .rv 2, y .rv 3) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux
          (y .vf 0 * y .vf 2 - y .vf 1 * y .vf 3, y .vf 0 * y .vf 3 + y .vf 1 * y .vf 2))) =
            (y .rv 4, y .rv 5)} := by
    refine ⟨(iotaRvGraphForm (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 1))).conjunction
      ((iotaRvGraphForm (.var (.inr 2)) (.var (.inr 3)) (.var (.inr 2)) (.var (.inr 3))).conjunction
        (iotaRvGraphForm tmulRe tmulIm (.var (.inr 4)) (.var (.inr 5)))), fun y => ?_⟩
    simp only [Set.mem_ofPred_eq, SortedFormula.realize_conjunction, realize_iotaRvGraphForm,
      tmulRe, tmulIm, realize_vfSubTerm, realize_vfAddTerm, realize_vfMulTerm, SortedTerm.realize,
      Sum.elim_inr]
  let rename1 : ∀ s, W s → AddPair (AddPair (RVVariables (Fin 6)) .vf) .vf s
    | .vf => fun
      | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
      | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
      | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
      | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
    | .rv => fun i => .inl (.inl i)
  have hProj := SortedDefinableOver.project_pair (SortedDefinableOver.project_pair
    (hBody.pullback_relabel rename1))
  convert hProj using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r₁, r₂, h1, h2, h3⟩
    obtain ⟨c₁, rfl⟩ := RealGround.rvOfField_surjective r₁
    obtain ⟨c₂, rfl⟩ := RealGround.rvOfField_surjective r₂
    refine ⟨complexPuiseuxRe c₁, complexPuiseuxIm c₁, complexPuiseuxRe c₂, complexPuiseuxIm c₂, ?_⟩
    have hc₁ : pairToComplexPuiseux (complexPuiseuxRe c₁, complexPuiseuxIm c₁) = c₁ :=
      (complexPuiseux_eq_re_add_I_mul_im c₁).symm
    have hc₂ : pairToComplexPuiseux (complexPuiseuxRe c₂, complexPuiseuxIm c₂) = c₂ :=
      (complexPuiseux_eq_re_add_I_mul_im c₂).symm
    have hcmul : pairToComplexPuiseux
        (complexPuiseuxRe c₁ * complexPuiseuxRe c₂ - complexPuiseuxIm c₁ * complexPuiseuxIm c₂,
         complexPuiseuxRe c₁ * complexPuiseuxIm c₂ + complexPuiseuxIm c₁ * complexPuiseuxRe c₂) =
        c₁ * c₂ := by
      rw [← complexPuiseuxRe_mul, ← complexPuiseuxIm_mul]
      exact (complexPuiseux_eq_re_add_I_mul_im (c₁ * c₂)).symm
    dsimp only [Function.comp_apply, rename1, extendPair]
    rw [hc₁, hc₂, hcmul, rvOfField_mul]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨a₁, b₁, a₂, b₂, h1, h2, h3⟩
    dsimp only [Function.comp_apply, rename1, extendPair] at h1 h2 h3
    refine ⟨rvOfField (pairToComplexPuiseux (a₁, b₁)), rvOfField (pairToComplexPuiseux (a₂, b₂)),
      h1, h2, ?_⟩
    rw [← rvOfField_mul]
    have hmul_eq : pairToComplexPuiseux (a₁, b₁) * pairToComplexPuiseux (a₂, b₂) =
        pairToComplexPuiseux (a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂) := by
      rw [complexPuiseux_eq_re_add_I_mul_im (_ * _), complexPuiseuxRe_mul, complexPuiseuxIm_mul,
        complexPuiseuxRe_pair, complexPuiseuxIm_pair, complexPuiseuxRe_pair, complexPuiseuxIm_pair]
    rw [hmul_eq]
    exact h3

private theorem rvInvOp_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (RVVariables (Fin 4)) |
        ∃ r : PuiseuxOriginal.RV,
          rvComplexToRealPair r = (x .rv 0, x .rv 1) ∧
          rvComplexToRealPair (PuiseuxOriginal.rvInv r) = (x .rv 2, x .rv 3)} := by
  let W := MixedVariables 2 (Fin 4)
  let tnorm : SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s) .vf :=
    vfInvTerm (vfAddTerm (vfMulTerm (.var (.inr 0)) (.var (.inr 0)))
      (vfMulTerm (.var (.inr 1)) (.var (.inr 1))))
  let tinvRe := vfMulTerm (.var (.inr 0)) tnorm
  let tinvIm := vfMulTerm (vfNegTerm (.var (.inr 1))) tnorm
  have hBody : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort W |
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 0, y .vf 1))) = (y .rv 0, y .rv 1) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux
          (y .vf 0 * (y .vf 0 * y .vf 0 + y .vf 1 * y .vf 1)⁻¹,
           -y .vf 1 * (y .vf 0 * y .vf 0 + y .vf 1 * y .vf 1)⁻¹))) = (y .rv 2, y .rv 3)} := by
    refine ⟨(iotaRvGraphForm (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 1))).conjunction
      (iotaRvGraphForm tinvRe tinvIm (.var (.inr 2)) (.var (.inr 3))), fun y => ?_⟩
    simp only [Set.mem_ofPred_eq, SortedFormula.realize_conjunction, realize_iotaRvGraphForm,
      tinvRe, tinvIm, tnorm, realize_vfMulTerm, realize_vfNegTerm, realize_vfInvTerm,
      realize_vfAddTerm, SortedTerm.realize, Sum.elim_inr]
  let rename1 : ∀ s, W s → AddPair (RVVariables (Fin 4)) .vf s
    | .vf => fun | ⟨0, _⟩ => .inr (⟨rfl⟩, false) | ⟨1, _⟩ => .inr (⟨rfl⟩, true)
    | .rv => fun i => .inl i
  have hProj := SortedDefinableOver.project_pair (hBody.pullback_relabel rename1)
  convert hProj using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, h1, h2⟩
    obtain ⟨c, rfl⟩ := RealGround.rvOfField_surjective r
    refine ⟨complexPuiseuxRe c, complexPuiseuxIm c, ?_⟩
    have hc : pairToComplexPuiseux (complexPuiseuxRe c, complexPuiseuxIm c) = c :=
      (complexPuiseux_eq_re_add_I_mul_im c).symm
    have hcinv : pairToComplexPuiseux
        (complexPuiseuxRe c * (complexPuiseuxRe c * complexPuiseuxRe c +
            complexPuiseuxIm c * complexPuiseuxIm c)⁻¹,
         -complexPuiseuxIm c * (complexPuiseuxRe c * complexPuiseuxRe c +
            complexPuiseuxIm c * complexPuiseuxIm c)⁻¹) = c⁻¹ := by
      rw [← complexPuiseuxRe_inv, ← complexPuiseuxIm_inv]
      exact (complexPuiseux_eq_re_add_I_mul_im c⁻¹).symm
    dsimp only [Function.comp_apply, rename1, extendPair]
    rw [hc, hcinv, rvOfField_inv]
    exact ⟨h1, h2⟩
  · rintro ⟨a, b, h1, h2⟩
    dsimp only [Function.comp_apply, rename1, extendPair] at h1 h2
    refine ⟨rvOfField (pairToComplexPuiseux (a, b)), h1, ?_⟩
    rw [← rvOfField_inv]
    have hinv_eq : (pairToComplexPuiseux (a, b))⁻¹ =
        pairToComplexPuiseux (a * (a * a + b * b)⁻¹, -b * (a * a + b * b)⁻¹) := by
      rw [complexPuiseux_eq_re_add_I_mul_im _⁻¹, complexPuiseuxRe_inv, complexPuiseuxIm_inv,
        complexPuiseuxRe_pair, complexPuiseuxIm_pair]
    rw [hinv_eq]
    exact h2

/-- Quantifier-free formula expressing `inResidue` on a pair of RV terms `(r, s)`. -/
def inResiduePairForm {Var : TCsort → Type*}
    (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  ((SortedFormula.equal r rvZeroTerm).disjunction (residueNonzeroForm r)).conjunction
    ((SortedFormula.equal s rvZeroTerm).disjunction (residueNonzeroForm s))

/-- Quantifier-free formula expressing `value = 0` (`memUnits`) on a pair of RV terms `(r, s)`. -/
def memUnitsPairForm {Var : TCsort → Type*}
    (r s : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  (residueNonzeroForm r).disjunction (residueNonzeroForm s)

private theorem kNegOp_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (RVVariables (Fin 4)) |
        ∃ r : PuiseuxOriginal.RV,
          rvComplexToRealPair r = (x .rv 0, x .rv 1) ∧
          rvComplexToRealPair (PuiseuxOriginal.kNeg r) = (x .rv 2, x .rv 3)} := by
  let W := MixedVariables 2 (Fin 4)
  have hInRes : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort W |
        ((y .rv 0 = 0 ∨ unsignedValue realPuiseuxValuationRing (y .rv 0) = 1) ∧
         (y .rv 1 = 0 ∨ unsignedValue realPuiseuxValuationRing (y .rv 1) = 1)) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 0, y .vf 1))) = (y .rv 0, y .rv 1) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (-y .vf 0, -y .vf 1))) = (y .rv 2, y .rv 3)} := by
    refine ⟨(inResiduePairForm (.var (.inr 0)) (.var (.inr 1))).conjunction
      ((iotaRvGraphForm (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 1))).conjunction
        (iotaRvGraphForm (vfNegTerm (.var (.inr 0))) (vfNegTerm (.var (.inr 1)))
          (.var (.inr 2)) (.var (.inr 3)))), fun y => ?_⟩
    simp only [Set.mem_ofPred_eq, inResiduePairForm, SortedFormula.realize_conjunction,
      SortedFormula.realize_disjunction, SortedFormula.realize, realize_rvZeroTerm,
      realize_residueNonzeroForm, realize_iotaRvGraphForm, realize_vfNegTerm, SortedTerm.realize,
      Sum.elim_inr]
  let rename1 : ∀ s, W s → AddPair (RVVariables (Fin 4)) .vf s
    | .vf => fun | ⟨0, _⟩ => .inr (⟨rfl⟩, false) | ⟨1, _⟩ => .inr (⟨rfl⟩, true)
    | .rv => fun i => .inl i
  have hBranch1 := SortedDefinableOver.project_pair (hInRes.pullback_relabel rename1)
  have hBranch2 : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (RVVariables (Fin 4)) |
        (x .rv 0, x .rv 1) ∈ Set.range rvComplexToRealPair ∧
        ¬ ((x .rv 0 = 0 ∨ unsignedValue realPuiseuxValuationRing (x .rv 0) = 1) ∧
           (x .rv 1 = 0 ∨ unsignedValue realPuiseuxValuationRing (x .rv 1) = 1)) ∧
        x .rv 2 = 0 ∧ x .rv 3 = 0} := by
    refine ⟨(inRangeIotaForm (.var (.inr 0)) (.var (.inr 1))).conjunction
      ((inResiduePairForm (.var (.inr 0)) (.var (.inr 1))).neg.conjunction
        ((SortedFormula.equal (.var (.inr 2)) rvZeroTerm).conjunction
          (SortedFormula.equal (.var (.inr 3)) rvZeroTerm))), fun x => ?_⟩
    simp only [Set.mem_ofPred_eq, inResiduePairForm, SortedFormula.realize_conjunction,
      SortedFormula.realize_neg, SortedFormula.realize_disjunction, SortedFormula.realize,
      realize_inRangeIotaForm, realize_rvZeroTerm, realize_residueNonzeroForm, SortedTerm.realize,
      Sum.elim_inr]
  convert hBranch1.union hBranch2 using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨r, h1, h2⟩
    by_cases hres : PuiseuxOriginal.inResidue r
    · left
      obtain ⟨c, rfl⟩ := RealGround.rvOfField_surjective r
      refine ⟨complexPuiseuxRe c, complexPuiseuxIm c, ?_, ?_, ?_⟩
      · dsimp only [Function.comp_apply, rename1, extendPair]
        have h := (inResidue_iff_rvComplexToRealPair (rvOfField c)).mp hres
        rwa [h1] at h
      · dsimp only [Function.comp_apply, rename1, extendPair]
        rw [← complexPuiseux_eq_re_add_I_mul_im c]; exact h1
      · dsimp only [Function.comp_apply, rename1, extendPair]
        rw [← complexPuiseuxRe_neg, ← complexPuiseuxIm_neg, ← complexPuiseux_eq_re_add_I_mul_im (-c),
          ← kNeg_rvOfField_of_inResidue hres]
        exact h2
    · right
      refine ⟨⟨r, h1⟩, ?_, ?_⟩
      · intro h
        have h1a : (rvComplexToRealPair r).1 = x .rv 0 := congrArg Prod.fst h1
        have h1b : (rvComplexToRealPair r).2 = x .rv 1 := congrArg Prod.snd h1
        rw [← h1a, ← h1b] at h
        exact hres ((inResidue_iff_rvComplexToRealPair r).mpr h)
      · rw [PuiseuxOriginal.kNeg, ite_eq_right hres, rvComplexToRealPair_zero] at h2
        exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
  · rintro (⟨a, b, hres, h1, h2⟩ | ⟨⟨r, h1⟩, hnres, hz2, hz3⟩)
    · dsimp only [Function.comp_apply, rename1, extendPair] at hres h1 h2
      refine ⟨rvOfField (pairToComplexPuiseux (a, b)), h1, ?_⟩
      have hres' : PuiseuxOriginal.inResidue (rvOfField (pairToComplexPuiseux (a, b))) := by
        rw [inResidue_iff_rvComplexToRealPair, h1]; exact hres
      rw [kNeg_rvOfField_of_inResidue hres']
      have hneg : -pairToComplexPuiseux (a, b) = pairToComplexPuiseux (-a, -b) := by
        rw [complexPuiseux_eq_re_add_I_mul_im (-_), complexPuiseuxRe_neg, complexPuiseuxIm_neg,
          complexPuiseuxRe_pair, complexPuiseuxIm_pair]
      rw [hneg]; exact h2
    · refine ⟨r, h1, ?_⟩
      have hnres' : ¬ PuiseuxOriginal.inResidue r := fun hr => by
        have h := (inResidue_iff_rvComplexToRealPair r).mp hr
        rw [h1] at h; exact hnres h
      rw [PuiseuxOriginal.kNeg, ite_eq_right hnres', rvComplexToRealPair_zero, hz2, hz3]

private theorem kAddOp_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (RVVariables (Fin 6)) |
        ∃ r₁ r₂ : PuiseuxOriginal.RV,
          rvComplexToRealPair r₁ = (x .rv 0, x .rv 1) ∧
          rvComplexToRealPair r₂ = (x .rv 2, x .rv 3) ∧
          rvComplexToRealPair (PuiseuxOriginal.kAdd r₁ r₂) = (x .rv 4, x .rv 5)} := by
  let W := MixedVariables 4 (Fin 8)
  have hInner : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort W |
        ((y .rv 0 = 0 ∨ unsignedValue realPuiseuxValuationRing (y .rv 0) = 1) ∧
         (y .rv 1 = 0 ∨ unsignedValue realPuiseuxValuationRing (y .rv 1) = 1)) ∧
        ((y .rv 2 = 0 ∨ unsignedValue realPuiseuxValuationRing (y .rv 2) = 1) ∧
         (y .rv 3 = 0 ∨ unsignedValue realPuiseuxValuationRing (y .rv 3) = 1)) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 0, y .vf 1))) = (y .rv 0, y .rv 1) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 2, y .vf 3))) = (y .rv 2, y .rv 3) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 0 + y .vf 2, y .vf 1 + y .vf 3))) =
          (y .rv 6, y .rv 7) ∧
        (((unsignedValue realPuiseuxValuationRing (y .rv 6) = 1 ∨
           unsignedValue realPuiseuxValuationRing (y .rv 7) = 1) ∧
          y .rv 4 = y .rv 6 ∧ y .rv 5 = y .rv 7) ∨
         (¬ (unsignedValue realPuiseuxValuationRing (y .rv 6) = 1 ∨
             unsignedValue realPuiseuxValuationRing (y .rv 7) = 1) ∧
          y .rv 4 = 0 ∧ y .rv 5 = 0))} := by
    let f1 := inResiduePairForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (.var (.inr 0)) (.var (.inr 1))
    let f2 := inResiduePairForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (.var (.inr 2)) (.var (.inr 3))
    let g1 := iotaRvGraphForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 1))
    let g2 := iotaRvGraphForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (.var (.inr 2)) (.var (.inr 3)) (.var (.inr 2)) (.var (.inr 3))
    let g3 := iotaRvGraphForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (vfAddTerm (.var (.inr 0)) (.var (.inr 2))) (vfAddTerm (.var (.inr 1)) (.var (.inr 3)))
      (.var (.inr 6)) (.var (.inr 7))
    let mu := memUnitsPairForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (.var (.inr 6)) (.var (.inr 7))
    let outCase :=
      (mu.conjunction ((SortedFormula.equal (s := .rv) (.var (.inr 4)) (.var (.inr 6))).conjunction
        (SortedFormula.equal (s := .rv) (.var (.inr 5)) (.var (.inr 7))))).disjunction
      (mu.neg.conjunction ((SortedFormula.equal (s := .rv) (.var (.inr 4)) rvZeroTerm).conjunction
        (SortedFormula.equal (s := .rv) (.var (.inr 5)) rvZeroTerm)))
    refine ⟨f1.conjunction (f2.conjunction (g1.conjunction (g2.conjunction (g3.conjunction outCase)))),
      fun y => ?_⟩
    simp only [Set.mem_ofPred_eq, f1, f2, g1, g2, g3, mu, outCase, inResiduePairForm,
      memUnitsPairForm, SortedFormula.realize_conjunction, SortedFormula.realize_disjunction,
      SortedFormula.realize_neg, SortedFormula.realize, realize_rvZeroTerm,
      realize_residueNonzeroForm, realize_iotaRvGraphForm, realize_vfAddTerm, SortedTerm.realize,
      Sum.elim_inr]
  let rename1 : ∀ s, W s → AddPair (AddPair (AddPair (RVVariables (Fin 6)) .rv) .vf) .vf s
    | .vf => fun
      | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
      | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
      | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
      | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
    | .rv => fun k =>
        if hk : k.val < 6 then .inl (.inl (.inl ⟨k.val, hk⟩))
        else if k.val = 6 then .inl (.inl (.inr (⟨rfl⟩, false)))
        else .inl (.inl (.inr (⟨rfl⟩, true)))
  have hBranch1 := SortedDefinableOver.project_pair
    (SortedDefinableOver.project_pair
      (SortedDefinableOver.project_pair (hInner.pullback_relabel rename1)))
  have hBranch2 : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (RVVariables (Fin 6)) |
        (x .rv 0, x .rv 1) ∈ Set.range rvComplexToRealPair ∧
        (x .rv 2, x .rv 3) ∈ Set.range rvComplexToRealPair ∧
        ¬ (((x .rv 0 = 0 ∨ unsignedValue realPuiseuxValuationRing (x .rv 0) = 1) ∧
            (x .rv 1 = 0 ∨ unsignedValue realPuiseuxValuationRing (x .rv 1) = 1)) ∧
           ((x .rv 2 = 0 ∨ unsignedValue realPuiseuxValuationRing (x .rv 2) = 1) ∧
            (x .rv 3 = 0 ∨ unsignedValue realPuiseuxValuationRing (x .rv 3) = 1))) ∧
        x .rv 4 = 0 ∧ x .rv 5 = 0} := by
    let f1 := inResiduePairForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ RVVariables (Fin 6) s)
      (.var (.inr 0)) (.var (.inr 1))
    let f2 := inResiduePairForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ RVVariables (Fin 6) s)
      (.var (.inr 2)) (.var (.inr 3))
    refine ⟨(inRangeIotaForm (.var (.inr 0)) (.var (.inr 1))).conjunction
      ((inRangeIotaForm (.var (.inr 2)) (.var (.inr 3))).conjunction
        ((f1.conjunction f2).neg.conjunction
          ((SortedFormula.equal (.var (.inr 4)) rvZeroTerm).conjunction
            (SortedFormula.equal (.var (.inr 5)) rvZeroTerm)))), fun x => ?_⟩
    simp only [Set.mem_ofPred_eq, f1, f2, inResiduePairForm, SortedFormula.realize_conjunction,
      SortedFormula.realize_neg, SortedFormula.realize_disjunction, SortedFormula.realize,
      realize_inRangeIotaForm, realize_rvZeroTerm, realize_residueNonzeroForm, SortedTerm.realize,
      Sum.elim_inr]
  convert hBranch1.union hBranch2 using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨r₁, r₂, h1, h2, h3⟩
    by_cases hres : PuiseuxOriginal.inResidue r₁ ∧ PuiseuxOriginal.inResidue r₂
    · left
      obtain ⟨c₁, rfl⟩ := RealGround.rvOfField_surjective r₁
      obtain ⟨c₂, rfl⟩ := RealGround.rvOfField_surjective r₂
      refine ⟨(rvComplexToRealPair (rvOfField (c₁ + c₂))).1,
              (rvComplexToRealPair (rvOfField (c₁ + c₂))).2,
              complexPuiseuxRe c₁, complexPuiseuxIm c₁,
              complexPuiseuxRe c₂, complexPuiseuxIm c₂, ?_⟩
      have hc₁ : pairToComplexPuiseux (complexPuiseuxRe c₁, complexPuiseuxIm c₁) = c₁ :=
        (complexPuiseux_eq_re_add_I_mul_im c₁).symm
      have hc₂ : pairToComplexPuiseux (complexPuiseuxRe c₂, complexPuiseuxIm c₂) = c₂ :=
        (complexPuiseux_eq_re_add_I_mul_im c₂).symm
      have hcadd : pairToComplexPuiseux (complexPuiseuxRe c₁ + complexPuiseuxRe c₂,
          complexPuiseuxIm c₁ + complexPuiseuxIm c₂) = c₁ + c₂ := by
        rw [← complexPuiseuxRe_add, ← complexPuiseuxIm_add]
        exact (complexPuiseux_eq_re_add_I_mul_im (c₁ + c₂)).symm
      dsimp only [Function.comp_apply, rename1, extendPair]
      rw [hc₁, hc₂, hcadd]
      have hr1 := (inResidue_iff_rvComplexToRealPair (rvOfField c₁)).mp hres.1
      have hr2 := (inResidue_iff_rvComplexToRealPair (rvOfField c₂)).mp hres.2
      rw [h1] at hr1; rw [h2] at hr2
      refine ⟨hr1, hr2, h1, h2, rfl, ?_⟩
      rw [kAdd_rvOfField_of_inResidue hres.1 hres.2] at h3
      by_cases hv : PuiseuxOriginal.value (rvOfField (c₁ + c₂)) = 0
      · left
        rw [ite_eq_left hv] at h3
        exact ⟨(value_eq_zero_iff_rvComplexToRealPair _).mp hv,
          (congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
      · right
        rw [ite_eq_right hv, rvComplexToRealPair_zero] at h3
        exact ⟨fun hu => hv ((value_eq_zero_iff_rvComplexToRealPair _).mpr hu),
          (congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
    · right
      refine ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩, ?_, ?_⟩
      · intro h
        have h1a : (rvComplexToRealPair r₁).1 = x .rv 0 := congrArg Prod.fst h1
        have h1b : (rvComplexToRealPair r₁).2 = x .rv 1 := congrArg Prod.snd h1
        have h2a : (rvComplexToRealPair r₂).1 = x .rv 2 := congrArg Prod.fst h2
        have h2b : (rvComplexToRealPair r₂).2 = x .rv 3 := congrArg Prod.snd h2
        rw [← h1a, ← h1b, ← h2a, ← h2b] at h
        exact hres ⟨(inResidue_iff_rvComplexToRealPair r₁).mpr h.1,
                    (inResidue_iff_rvComplexToRealPair r₂).mpr h.2⟩
      · rw [PuiseuxOriginal.kAdd, ite_eq_right hres, rvComplexToRealPair_zero] at h3
        exact ⟨(congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
  · rintro (⟨u, v, a₁, b₁, a₂, b₂, hr1, hr2, h1, h2, hadd, hcases⟩ | ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩, hnres, hz4, hz5⟩)
    · dsimp only [Function.comp_apply, rename1, extendPair] at hr1 hr2 h1 h2 hadd hcases
      have h1' : rvComplexToRealPair (rvOfField (pairToComplexPuiseux (a₁, b₁))) = (x .rv 0, x .rv 1) := h1
      have h2' : rvComplexToRealPair (rvOfField (pairToComplexPuiseux (a₂, b₂))) = (x .rv 2, x .rv 3) := h2
      have hadd' : rvComplexToRealPair (rvOfField (pairToComplexPuiseux (a₁ + a₂, b₁ + b₂))) = (u, v) := hadd
      refine ⟨rvOfField (pairToComplexPuiseux (a₁, b₁)), rvOfField (pairToComplexPuiseux (a₂, b₂)),
        h1', h2', ?_⟩
      have hres1 : PuiseuxOriginal.inResidue (rvOfField (pairToComplexPuiseux (a₁, b₁))) := by
        rw [inResidue_iff_rvComplexToRealPair, h1']; exact hr1
      have hres2 : PuiseuxOriginal.inResidue (rvOfField (pairToComplexPuiseux (a₂, b₂))) := by
        rw [inResidue_iff_rvComplexToRealPair, h2']; exact hr2
      rw [kAdd_rvOfField_of_inResidue hres1 hres2]
      have hsum_eq : pairToComplexPuiseux (a₁, b₁) + pairToComplexPuiseux (a₂, b₂) =
          pairToComplexPuiseux (a₁ + a₂, b₁ + b₂) := by
        rw [complexPuiseux_eq_re_add_I_mul_im (_ + _), complexPuiseuxRe_add, complexPuiseuxIm_add,
          complexPuiseuxRe_pair, complexPuiseuxIm_pair, complexPuiseuxRe_pair, complexPuiseuxIm_pair]
      rw [hsum_eq]
      rcases hcases with ⟨hmu, hx4, hx5⟩ | ⟨hnmu, hx4, hx5⟩
      · have hv : PuiseuxOriginal.value (rvOfField (pairToComplexPuiseux (a₁ + a₂, b₁ + b₂))) = 0 := by
          rw [value_eq_zero_iff_rvComplexToRealPair, hadd']; exact hmu
        have hx4' : x .rv 4 = u := hx4
        have hx5' : x .rv 5 = v := hx5
        rw [ite_eq_left hv, hadd', hx4', hx5']
      · have hnv : PuiseuxOriginal.value (rvOfField (pairToComplexPuiseux (a₁ + a₂, b₁ + b₂))) ≠ 0 := by
          intro hv
          have hu := (value_eq_zero_iff_rvComplexToRealPair _).mp hv
          rw [hadd'] at hu
          exact hnmu hu
        have hx4' : x .rv 4 = 0 := hx4
        have hx5' : x .rv 5 = 0 := hx5
        rw [ite_eq_right hnv, rvComplexToRealPair_zero, hx4', hx5']
    · refine ⟨r₁, r₂, h1, h2, ?_⟩
      have hnres' : ¬ (PuiseuxOriginal.inResidue r₁ ∧ PuiseuxOriginal.inResidue r₂) := fun ⟨h1', h2'⟩ => by
        have h1'' := (inResidue_iff_rvComplexToRealPair r₁).mp h1'
        have h2'' := (inResidue_iff_rvComplexToRealPair r₂).mp h2'
        rw [h1] at h1''; rw [h2] at h2''
        exact hnres ⟨h1'', h2''⟩
      rw [PuiseuxOriginal.kAdd, ite_eq_right hnres', rvComplexToRealPair_zero, hz4, hz5]

private theorem rvLeRel_definable :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment PuiSort (RVVariables (Fin 4)) |
        ∃ r₁ r₂ : PuiseuxOriginal.RV,
          rvComplexToRealPair r₁ = (x .rv 0, x .rv 1) ∧
          rvComplexToRealPair r₂ = (x .rv 2, x .rv 3) ∧
          PuiseuxOriginal.value r₁ ≤ PuiseuxOriginal.value r₂} := by
  let W := MixedVariables 4 (Fin 4)
  have hBody : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort W |
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 0, y .vf 1))) = (y .rv 0, y .rv 1) ∧
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (y .vf 2, y .vf 3))) = (y .rv 2, y .rv 3) ∧
        (((y .vf 0 : HahnSeries ℚ ℝ).orderTop ≤ (y .vf 2 : HahnSeries ℚ ℝ).orderTop ∧
          (y .vf 0 : HahnSeries ℚ ℝ).orderTop ≤ (y .vf 3 : HahnSeries ℚ ℝ).orderTop) ∨
         ((y .vf 1 : HahnSeries ℚ ℝ).orderTop ≤ (y .vf 2 : HahnSeries ℚ ℝ).orderTop ∧
          (y .vf 1 : HahnSeries ℚ ℝ).orderTop ≤ (y .vf 3 : HahnSeries ℚ ℝ).orderTop))} := by
    let g1 := iotaRvGraphForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 1))
    let g2 := iotaRvGraphForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
      (.var (.inr 2)) (.var (.inr 3)) (.var (.inr 2)) (.var (.inr 3))
    let leF :=
      ((vfOrderLeForm (Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ W s)
          (.var (.inr 0)) (.var (.inr 2))).conjunction
        (vfOrderLeForm (.var (.inr 0)) (.var (.inr 3)))).disjunction
      ((vfOrderLeForm (.var (.inr 1)) (.var (.inr 2))).conjunction
        (vfOrderLeForm (.var (.inr 1)) (.var (.inr 3))))
    refine ⟨g1.conjunction (g2.conjunction leF), fun y => ?_⟩
    simp only [Set.mem_ofPred_eq, g1, g2, leF, SortedFormula.realize_conjunction,
      SortedFormula.realize_disjunction, realize_iotaRvGraphForm, realize_vfOrderLeForm,
      SortedTerm.realize, Sum.elim_inr]
  let rename1 : ∀ s, W s → AddPair (AddPair (RVVariables (Fin 4)) .vf) .vf s
    | .vf => fun
      | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
      | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
      | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
      | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
    | .rv => fun i => .inl (.inl i)
  have hProj := SortedDefinableOver.project_pair (SortedDefinableOver.project_pair
    (hBody.pullback_relabel rename1))
  convert hProj using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r₁, r₂, h1, h2, hle⟩
    obtain ⟨c₁, rfl⟩ := RealGround.rvOfField_surjective r₁
    obtain ⟨c₂, rfl⟩ := RealGround.rvOfField_surjective r₂
    refine ⟨complexPuiseuxRe c₁, complexPuiseuxIm c₁, complexPuiseuxRe c₂, complexPuiseuxIm c₂, ?_⟩
    have hc₁ : pairToComplexPuiseux (complexPuiseuxRe c₁, complexPuiseuxIm c₁) = c₁ :=
      (complexPuiseux_eq_re_add_I_mul_im c₁).symm
    have hc₂ : pairToComplexPuiseux (complexPuiseuxRe c₂, complexPuiseuxIm c₂) = c₂ :=
      (complexPuiseux_eq_re_add_I_mul_im c₂).symm
    dsimp only [Function.comp_apply, rename1, extendPair]
    rw [hc₁, hc₂]
    refine ⟨h1, h2, ?_⟩
    rw [value_rvOfField_eq_orderTop, value_rvOfField_eq_orderTop,
      complexPuiseux_orderTop_eq_min, complexPuiseux_orderTop_eq_min,
      min_le_iff, le_min_iff, le_min_iff] at hle
    exact hle
  · rintro ⟨a₁, b₁, a₂, b₂, h1, h2, hle⟩
    dsimp only [Function.comp_apply, rename1, extendPair] at h1 h2 hle
    refine ⟨rvOfField (pairToComplexPuiseux (a₁, b₁)), rvOfField (pairToComplexPuiseux (a₂, b₂)),
      h1, h2, ?_⟩
    rw [value_rvOfField_eq_orderTop, value_rvOfField_eq_orderTop,
      complexPuiseux_orderTop_pair, complexPuiseux_orderTop_pair,
      min_le_iff, le_min_iff, le_min_iff]
    exact hle

/-- Zero element of `PuiSort (toTCsort s)` for either sort tag. -/
private def sortPairZero : (s : SortTag) → PuiSort (toTCsort s)
  | .vf => (0 : RealPuiseux)
  | .rv => (0 : RealPuiseuxRV0)

private theorem encode_sortZero (s : SortTag)
    (hs : carrierSort (@CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret s) = s) :
    encodeCarrierAt (s := s)
      (@CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret s) hs =
      (sortPairZero s, sortPairZero s) := by
  cases s with
  | vf =>
    have hz : @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .vf =
        .inl (0 : ComplexPuiseux) := rfl
    have henc : encodeCarrierAt (s := .vf)
        (@CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .vf) hs =
        encodeCarrierAt (s := .vf) (.inl (0 : ComplexPuiseux)) rfl := by congr 1
    rw [henc, encodeCarrierAt_inl, complexPuiseuxRe_zero, complexPuiseuxIm_zero]; rfl
  | rv =>
    have hz : @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .rv =
        .inr none := rfl
    have henc : encodeCarrierAt (s := .rv)
        (@CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .rv) hs =
        encodeCarrierAt (s := .rv) (.inr none) rfl := by congr 1
    rw [henc, encodeCarrierAt_inr, rvComplexToRealPair_zero]; rfl

/-- Helper to transport the sort tag in `termGraph_definable`. -/
private theorem termGraph_cast_sort {α : Type} {n : ℕ} {v : α → PuiseuxOriginal.Carrier}
    {sn : Fin n → SortTag} {t : LRV.Term (α ⊕ Fin n)} {s' : SortTag}
    (hs : termSort (carrierSort ∘ v) sn t = s')
    (h : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort (AddPair (InterpVar sn) (toTCsort (termSort (carrierSort ∘ v) sn t))) |
        ∃ hx : ValidAssign sn (fun s => y s ∘ Sum.inl),
          (y (toTCsort (termSort (carrierSort ∘ v) sn t)) (.inr (⟨rfl⟩, false)),
           y (toTCsort (termSort (carrierSort ∘ v) sn t)) (.inr (⟨rfl⟩, true))) =
            encodeCarrierAt (s := termSort (carrierSort ∘ v) sn t)
              (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) t)
              (carrierSort_realize_term v sn _ (decodeTuple_sort sn _ hx) t)}) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort (AddPair (InterpVar sn) (toTCsort s')) |
        ∃ hx : ValidAssign sn (fun s => y s ∘ Sum.inl),
          (y (toTCsort s') (.inr (⟨rfl⟩, false)), y (toTCsort s') (.inr (⟨rfl⟩, true))) =
            encodeCarrierAt (s := s')
              (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) t)
              ((carrierSort_realize_term v sn _ (decodeTuple_sort sn _ hx) t).trans hs)} := by
  subst hs; exact h

/-- Definability of the graph of a bound variable `i : Fin n` of sort `s`. -/
private theorem varInr_definable {n : ℕ} (sn : Fin n → SortTag) (i : Fin n)
    (s : SortTag) (hi : sn i = s) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort (AddPair (InterpVar sn) (toTCsort s)) |
        ∃ hx : ValidAssign sn (fun t => y t ∘ Sum.inl),
          (y (toTCsort s) (.inr (⟨rfl⟩, false)), y (toTCsort s) (.inr (⟨rfl⟩, true))) =
            encodeCarrierAt (s := s) (decodeTuple sn (fun t => y t ∘ Sum.inl) hx i)
              ((decodeTuple_sort sn _ hx i).trans hi)} := by
  have hV := (validAssign_definable sn).pullback_relabel
    (W := AddPair (InterpVar sn) (toTCsort s)) (fun _ => Sum.inl)
  cases s with
  | vf =>
    have heq0 : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {y : SortedAssignment PuiSort (AddPair (InterpVar sn) .vf) |
          y .vf (.inr (⟨rfl⟩, false)) = y .vf (.inl (⟨i, hi⟩, false))} :=
      SortedDefinableOver.coordinate_eq (Var := AddPair (InterpVar sn) .vf)
        .vf (.inr (⟨rfl⟩, false)) (.inl (⟨i, hi⟩, false))
    have heq1 : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {y : SortedAssignment PuiSort (AddPair (InterpVar sn) .vf) |
          y .vf (.inr (⟨rfl⟩, true)) = y .vf (.inl (⟨i, hi⟩, true))} :=
      SortedDefinableOver.coordinate_eq (Var := AddPair (InterpVar sn) .vf)
        .vf (.inr (⟨rfl⟩, true)) (.inl (⟨i, hi⟩, true))
    convert (hV.inter (heq0.inter heq1)) using 1
    ext y
    constructor
    · rintro ⟨hx, hpair⟩
      refine ⟨hx, ?_⟩
      rw [decodeTuple_encode_vf sn (fun t => y t ∘ Sum.inl) hx i hi] at hpair
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · rintro ⟨hx, h0, h1'⟩
      refine ⟨hx, ?_⟩
      rw [decodeTuple_encode_vf sn (fun t => y t ∘ Sum.inl) hx i hi]
      exact Prod.ext h0 h1'
  | rv =>
    have heq0 : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {y : SortedAssignment PuiSort (AddPair (InterpVar sn) .rv) |
          y .rv (.inr (⟨rfl⟩, false)) = y .rv (.inl (⟨i, hi⟩, false))} :=
      SortedDefinableOver.coordinate_eq (Var := AddPair (InterpVar sn) .rv)
        .rv (.inr (⟨rfl⟩, false)) (.inl (⟨i, hi⟩, false))
    have heq1 : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {y : SortedAssignment PuiSort (AddPair (InterpVar sn) .rv) |
          y .rv (.inr (⟨rfl⟩, true)) = y .rv (.inl (⟨i, hi⟩, true))} :=
      SortedDefinableOver.coordinate_eq (Var := AddPair (InterpVar sn) .rv)
        .rv (.inr (⟨rfl⟩, true)) (.inl (⟨i, hi⟩, true))
    convert (hV.inter (heq0.inter heq1)) using 1
    ext y
    constructor
    · rintro ⟨hx, hpair⟩
      refine ⟨hx, ?_⟩
      rw [decodeTuple_encode_rv sn (fun t => y t ∘ Sum.inl) hx i hi] at hpair
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · rintro ⟨hx, h0, h1'⟩
      refine ⟨hx, ?_⟩
      rw [decodeTuple_encode_rv sn (fun t => y t ∘ Sum.inl) hx i hi]
      exact Prod.ext h0 h1'

/-- Definability of the graph of every `LRV.Term (α ⊕ Fin n)` on `(Carrier, canonicalInterpret)`. -/
theorem termGraph_definable {α : Type} {n : ℕ} (v : α → PuiseuxOriginal.Carrier)
    (sn : Fin n → SortTag) (t : LRV.Term (α ⊕ Fin n)) :
    let s := termSort (carrierSort ∘ v) sn t
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {y : SortedAssignment PuiSort (AddPair (InterpVar sn) (toTCsort s)) |
        ∃ hx : ValidAssign sn (fun s => y s ∘ Sum.inl),
          (y (toTCsort s) (.inr (⟨rfl⟩, false)), y (toTCsort s) (.inr (⟨rfl⟩, true))) =
            encodeCarrierAt (s := s)
              (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) t)
              (carrierSort_realize_term v sn _ (decodeTuple_sort sn _ hx) t)} := by
  induction t with
  | var w =>
    cases w with
    | inl a =>
      dsimp only [termSort, Function.comp_apply]
      let p := encodeCarrierAt (s := carrierSort (v a)) (v a) rfl
      have h1 := (validAssign_definable sn).pullback_relabel
        (W := AddPair (InterpVar sn) (toTCsort (carrierSort (v a)))) (fun _ => Sum.inl)
      have h2 := constPair_definable (Var := InterpVar sn) p.1 p.2
      convert h1.inter h2 using 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hx, heq⟩
        exact ⟨hx, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · rintro ⟨hx, h0, h1'⟩
        exact ⟨hx, Prod.ext h0 h1'⟩
    | inr i =>
      exact varInr_definable sn i (sn i) rfl
  | func f ts ih =>
    dsimp only [termSort]
    by_cases hargs : ∀ i, termSort (carrierSort ∘ v) sn (ts i) = Fn.argSort f i
    · -- Well-sorted arguments: dispatch on the 12 function symbols of `LRV`.
      have hnorm : ∀ (x : SortedAssignment PuiSort (InterpVar sn)) (hx : ValidAssign sn x),
          @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
            (α ⊕ Fin n) (Sum.elim v (decodeTuple sn x hx)) (.func f ts) =
          PuiseuxOriginal.function f
            (fun i => @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn x hx)) (ts i)) := by
        intro x hx
        letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.interpret
        apply CanonicalStructure.normalize_fun
        intro i
        have hsort := carrierSort_realize_term v sn (decodeTuple sn x hx)
          (decodeTuple_sort sn x hx) (ts i)
        rw [hargs i] at hsort
        exact (sortEval_canonicalInterpret_iff _ _).mpr hsort
      cases f with
      | vfZero =>
        dsimp only [Fn.resSort, toTCsort]
        have hV := (validAssign_definable sn).pullback_relabel
          (W := AddPair (InterpVar sn) .vf) (fun _ => Sum.inl)
        have hC := constPair_definable (Var := InterpVar sn) (s := .vf) 0 0
        convert hV.inter hC using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        have h00 : encodeCarrierAt (s := .vf) (.inl (0 : ComplexPuiseux)) rfl =
            ((0 : RealPuiseux), (0 : RealPuiseux)) := by
          change (complexPuiseuxRe 0, complexPuiseuxIm 0) = (0, 0); simp
        constructor
        · rintro ⟨hx, heq⟩
          have heq' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) = (0, 0) :=
            heq.trans ((encodeCarrierAt_eq_of_eq _ rfl (hnorm _ hx)).trans h00)
          exact ⟨hx, congrArg Prod.fst heq', congrArg Prod.snd heq'⟩
        · rintro ⟨hx, h0, h1⟩
          refine ⟨hx, ?_⟩
          exact (Prod.ext h0 h1).trans (h00.symm.trans (encodeCarrierAt_eq_of_eq rfl _ (hnorm _ hx).symm))
      | vfOne =>
        dsimp only [Fn.resSort, toTCsort]
        have hV := (validAssign_definable sn).pullback_relabel
          (W := AddPair (InterpVar sn) .vf) (fun _ => Sum.inl)
        have hC := constPair_definable (Var := InterpVar sn) (s := .vf) 1 0
        convert hV.inter hC using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        have h10 : encodeCarrierAt (s := .vf) (.inl (1 : ComplexPuiseux)) rfl =
            ((1 : RealPuiseux), (0 : RealPuiseux)) := by
          change (complexPuiseuxRe 1, complexPuiseuxIm 1) = (1, 0); simp
        constructor
        · rintro ⟨hx, heq⟩
          have heq' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) = (1, 0) :=
            heq.trans ((encodeCarrierAt_eq_of_eq _ rfl (hnorm _ hx)).trans h10)
          exact ⟨hx, congrArg Prod.fst heq', congrArg Prod.snd heq'⟩
        · rintro ⟨hx, h0, h1⟩
          refine ⟨hx, ?_⟩
          exact (Prod.ext h0 h1).trans (h10.symm.trans (encodeCarrierAt_eq_of_eq rfl _ (hnorm _ hx).symm))
      | rvZero =>
        dsimp only [Fn.resSort, toTCsort]
        have hV := (validAssign_definable sn).pullback_relabel
          (W := AddPair (InterpVar sn) .rv) (fun _ => Sum.inl)
        have hC := constPair_definable (Var := InterpVar sn) (s := .rv) 0 0
        convert hV.inter hC using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        have h00 : encodeCarrierAt (s := .rv) (.inr none) rfl =
            ((0 : RealPuiseuxRV0), (0 : RealPuiseuxRV0)) := rfl
        constructor
        · rintro ⟨hx, heq⟩
          have heq' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) = (0, 0) :=
            heq.trans ((encodeCarrierAt_eq_of_eq _ rfl (hnorm _ hx)).trans h00)
          exact ⟨hx, congrArg Prod.fst heq', congrArg Prod.snd heq'⟩
        · rintro ⟨hx, h0, h1⟩
          refine ⟨hx, ?_⟩
          exact (Prod.ext h0 h1).trans (h00.symm.trans (encodeCarrierAt_eq_of_eq rfl _ (hnorm _ hx).symm))
      | rvOne =>
        dsimp only [Fn.resSort, toTCsort]
        have hV := (validAssign_definable sn).pullback_relabel
          (W := AddPair (InterpVar sn) .rv) (fun _ => Sum.inl)
        have hC := constPair_definable (Var := InterpVar sn) (s := .rv) 1 0
        convert hV.inter hC using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        have h10 : encodeCarrierAt (s := .rv) (.inr (some 1)) rfl =
            ((1 : RealPuiseuxRV0), (0 : RealPuiseuxRV0)) :=
          rvComplexToRealPair_some_one
        constructor
        · rintro ⟨hx, heq⟩
          have heq' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) = (1, 0) :=
            heq.trans ((encodeCarrierAt_eq_of_eq _ rfl (hnorm _ hx)).trans h10)
          exact ⟨hx, congrArg Prod.fst heq', congrArg Prod.snd heq'⟩
        · rintro ⟨hx, h0, h1⟩
          refine ⟨hx, ?_⟩
          exact (Prod.ext h0 h1).trans (h10.symm.trans (encodeCarrierAt_eq_of_eq rfl _ (hnorm _ hx).symm))
      | vfNeg =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .vf := hargs 0
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        let W := AddPair (AddPair (InterpVar sn) .vf) .vf
        let ren0 : ∀ s, AddPair (InterpVar sn) .vf s → W s
          | s, .inl u => .inl (.inl u)
          | s, .inr p => .inr p
        let renOp : ∀ s, MixedVariables 4 (Fin 0) s → W s
          | .vf => fun
            | ⟨0, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨1, _⟩ => .inr (⟨rfl⟩, true)
            | ⟨2, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨3, _⟩ => .inl (.inr (⟨rfl⟩, true))
          | .rv => Fin.elim0
        have hProj := SortedDefinableOver.project_pair
          ((ih0.pullback_relabel ren0).inter (vfNegOp_definable.pullback_relabel renOp))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f =>
            refine ⟨complexPuiseuxRe f, complexPuiseuxIm f, ⟨hx, ?_⟩, ?_⟩
            · exact (encodeCarrierAt_eq_of_eq _ rfl hval0).symm
            · have hpair' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) =
                  (complexPuiseuxRe (-f), complexPuiseuxIm (-f)) := by
                refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inl (-f)) _ rfl ?_)
                rw [hnorm _ hx]
                change Sum.inl (-PuiseuxOriginal.vfPart _) = Sum.inl (-f)
                dsimp only; rw [hval0]; rfl
              rw [complexPuiseuxRe_neg, complexPuiseuxIm_neg] at hpair'
              exact ⟨congrArg Prod.fst hpair', congrArg Prod.snd hpair'⟩
        · rintro ⟨a₀, a₁, ⟨hx, h0⟩, hneg0, hneg1⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f =>
            have h0' : (a₀, a₁) = (complexPuiseuxRe f, complexPuiseuxIm f) :=
              h0.trans (encodeCarrierAt_eq_of_eq (y := .inl f) _ rfl hval0)
            have ha0 : a₀ = complexPuiseuxRe f := congrArg Prod.fst h0'
            have ha1 : a₁ = complexPuiseuxIm f := congrArg Prod.snd h0'
            have hpair' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) =
                (complexPuiseuxRe (-f), complexPuiseuxIm (-f)) := by
              rw [complexPuiseuxRe_neg, complexPuiseuxIm_neg, ← ha0, ← ha1]
              exact Prod.ext hneg0 hneg1
            refine hpair'.trans (encodeCarrierAt_eq_of_eq (x := .inl (-f)) rfl _ ?_)
            rw [hnorm _ hx']
            change Sum.inl (-f) = Sum.inl (-PuiseuxOriginal.vfPart _)
            dsimp only; rw [hval0]; rfl
      | vfAdd =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .vf := hargs 0
        have ht1 : termSort (carrierSort ∘ v) sn (ts 1) = .vf := hargs 1
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        have ih1 := termGraph_cast_sort ht1 (ih 1)
        let W := AddPair (AddPair (AddPair (InterpVar sn) .vf) .vf) .vf
        let ren0 : ∀ s, AddPair (InterpVar sn) .vf s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inl (.inr p)
        let ren1 : ∀ s, AddPair (InterpVar sn) .vf s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inr p
        let renOp : ∀ s, MixedVariables 6 (Fin 0) s → W s
          | .vf => fun
            | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
            | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
            | ⟨4, _⟩ => .inl (.inl (.inr (⟨rfl⟩, false)))
            | ⟨5, _⟩ => .inl (.inl (.inr (⟨rfl⟩, true)))
          | .rv => Fin.elim0
        have hProj := SortedDefinableOver.project_pair (SortedDefinableOver.project_pair
          (((ih0.pullback_relabel ren0).inter (ih1.pullback_relabel ren1)).inter
            (vfAddOp_definable.pullback_relabel renOp)))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 1) with
            | inr r => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inl f₁ =>
              refine ⟨complexPuiseuxRe f₀, complexPuiseuxIm f₀, complexPuiseuxRe f₁, complexPuiseuxIm f₁,
                ⟨⟨hx, ?_⟩, ⟨hx, ?_⟩⟩, ?_⟩
              · exact (encodeCarrierAt_eq_of_eq (y := .inl f₀) _ rfl hval0).symm
              · exact (encodeCarrierAt_eq_of_eq (y := .inl f₁) _ rfl hval1).symm
              · have hpair' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) =
                    (complexPuiseuxRe (f₀ + f₁), complexPuiseuxIm (f₀ + f₁)) := by
                  refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inl (f₀ + f₁)) _ rfl ?_)
                  rw [hnorm _ hx]
                  change Sum.inl (PuiseuxOriginal.vfPart _ + PuiseuxOriginal.vfPart _) = Sum.inl (f₀ + f₁)
                  dsimp only; rw [hval0, hval1]; rfl
                rw [complexPuiseuxRe_add, complexPuiseuxIm_add] at hpair'
                exact ⟨congrArg Prod.fst hpair', congrArg Prod.snd hpair'⟩
        · rintro ⟨a₀, a₁, b₀, b₁, ⟨⟨hx, h0⟩, ⟨_, h1⟩⟩, hadd0, hadd1⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 1) with
            | inr r => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inl f₁ =>
              have h0' : (a₀, a₁) = (complexPuiseuxRe f₀, complexPuiseuxIm f₀) :=
                h0.trans (encodeCarrierAt_eq_of_eq (y := .inl f₀) _ rfl hval0)
              have h1' : (b₀, b₁) = (complexPuiseuxRe f₁, complexPuiseuxIm f₁) :=
                h1.trans (encodeCarrierAt_eq_of_eq (y := .inl f₁) _ rfl hval1)
              have ha0 : a₀ = complexPuiseuxRe f₀ := congrArg Prod.fst h0'
              have ha1 : a₁ = complexPuiseuxIm f₀ := congrArg Prod.snd h0'
              have hb0 : b₀ = complexPuiseuxRe f₁ := congrArg Prod.fst h1'
              have hb1 : b₁ = complexPuiseuxIm f₁ := congrArg Prod.snd h1'
              have hpair' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) =
                  (complexPuiseuxRe (f₀ + f₁), complexPuiseuxIm (f₀ + f₁)) := by
                rw [complexPuiseuxRe_add, complexPuiseuxIm_add, ← ha0, ← ha1, ← hb0, ← hb1]
                exact Prod.ext hadd0 hadd1
              refine hpair'.trans (encodeCarrierAt_eq_of_eq (x := .inl (f₀ + f₁)) rfl _ ?_)
              rw [hnorm _ hx']
              change Sum.inl (f₀ + f₁) = Sum.inl (PuiseuxOriginal.vfPart _ + PuiseuxOriginal.vfPart _)
              dsimp only; rw [hval0, hval1]; rfl
      | vfMul =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .vf := hargs 0
        have ht1 : termSort (carrierSort ∘ v) sn (ts 1) = .vf := hargs 1
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        have ih1 := termGraph_cast_sort ht1 (ih 1)
        let W := AddPair (AddPair (AddPair (InterpVar sn) .vf) .vf) .vf
        let ren0 : ∀ s, AddPair (InterpVar sn) .vf s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inl (.inr p)
        let ren1 : ∀ s, AddPair (InterpVar sn) .vf s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inr p
        let renOp : ∀ s, MixedVariables 6 (Fin 0) s → W s
          | .vf => fun
            | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
            | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
            | ⟨4, _⟩ => .inl (.inl (.inr (⟨rfl⟩, false)))
            | ⟨5, _⟩ => .inl (.inl (.inr (⟨rfl⟩, true)))
          | .rv => Fin.elim0
        have hProj := SortedDefinableOver.project_pair (SortedDefinableOver.project_pair
          (((ih0.pullback_relabel ren0).inter (ih1.pullback_relabel ren1)).inter
            (vfMulOp_definable.pullback_relabel renOp)))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 1) with
            | inr r => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inl f₁ =>
              refine ⟨complexPuiseuxRe f₀, complexPuiseuxIm f₀, complexPuiseuxRe f₁, complexPuiseuxIm f₁,
                ⟨⟨hx, ?_⟩, ⟨hx, ?_⟩⟩, ?_⟩
              · exact (encodeCarrierAt_eq_of_eq (y := .inl f₀) _ rfl hval0).symm
              · exact (encodeCarrierAt_eq_of_eq (y := .inl f₁) _ rfl hval1).symm
              · have hpair' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) =
                    (complexPuiseuxRe (f₀ * f₁), complexPuiseuxIm (f₀ * f₁)) := by
                  refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inl (f₀ * f₁)) _ rfl ?_)
                  rw [hnorm _ hx]
                  change Sum.inl (PuiseuxOriginal.vfPart _ * PuiseuxOriginal.vfPart _) = Sum.inl (f₀ * f₁)
                  dsimp only; rw [hval0, hval1]; rfl
                rw [complexPuiseuxRe_mul, complexPuiseuxIm_mul] at hpair'
                exact ⟨congrArg Prod.fst hpair', congrArg Prod.snd hpair'⟩
        · rintro ⟨a₀, a₁, b₀, b₁, ⟨⟨hx, h0⟩, ⟨_, h1⟩⟩, hmul0, hmul1⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 1) with
            | inr r => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inl f₁ =>
              have h0' : (a₀, a₁) = (complexPuiseuxRe f₀, complexPuiseuxIm f₀) :=
                h0.trans (encodeCarrierAt_eq_of_eq (y := .inl f₀) _ rfl hval0)
              have h1' : (b₀, b₁) = (complexPuiseuxRe f₁, complexPuiseuxIm f₁) :=
                h1.trans (encodeCarrierAt_eq_of_eq (y := .inl f₁) _ rfl hval1)
              have ha0 : a₀ = complexPuiseuxRe f₀ := congrArg Prod.fst h0'
              have ha1 : a₁ = complexPuiseuxIm f₀ := congrArg Prod.snd h0'
              have hb0 : b₀ = complexPuiseuxRe f₁ := congrArg Prod.fst h1'
              have hb1 : b₁ = complexPuiseuxIm f₁ := congrArg Prod.snd h1'
              have hpair' : (y .vf (.inr (⟨rfl⟩, false)), y .vf (.inr (⟨rfl⟩, true))) =
                  (complexPuiseuxRe (f₀ * f₁), complexPuiseuxIm (f₀ * f₁)) := by
                rw [complexPuiseuxRe_mul, complexPuiseuxIm_mul, ← ha0, ← ha1, ← hb0, ← hb1]
                exact Prod.ext hmul0 hmul1
              refine hpair'.trans (encodeCarrierAt_eq_of_eq (x := .inl (f₀ * f₁)) rfl _ ?_)
              rw [hnorm _ hx']
              change Sum.inl (f₀ * f₁) = Sum.inl (PuiseuxOriginal.vfPart _ * PuiseuxOriginal.vfPart _)
              dsimp only; rw [hval0, hval1]; rfl
      | rvMap =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .vf := hargs 0
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        let W := AddPair (AddPair (InterpVar sn) .rv) .vf
        let ren0 : ∀ s, AddPair (InterpVar sn) .vf s → W s
          | s, .inl u => .inl (.inl u)
          | s, .inr p => .inr p
        let renOp : ∀ s, MixedVariables 2 (Fin 2) s → W s
          | .vf => fun | ⟨0, _⟩ => .inr (⟨rfl⟩, false) | ⟨1, _⟩ => .inr (⟨rfl⟩, true)
          | .rv => fun | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false)) | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
        have hProj := SortedDefinableOver.project_pair
          ((ih0.pullback_relabel ren0).inter (rvComplexToRealPair_comp_rv_definable.pullback_relabel renOp))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f =>
            refine ⟨complexPuiseuxRe f, complexPuiseuxIm f, ⟨hx, ?_⟩, ?_⟩
            · exact (encodeCarrierAt_eq_of_eq (y := .inl f) _ rfl hval0).symm
            · have hpair' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                  rvComplexToRealPair (rvOfField f) := by
                refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inr (rvOfField f)) _ rfl ?_)
                rw [hnorm _ hx]
                change Sum.inr (rvOfField (PuiseuxOriginal.vfPart _)) = Sum.inr (rvOfField f)
                dsimp only; rw [hval0]; rfl
              change rvComplexToRealPair (rvOfField (pairToComplexPuiseux (complexPuiseuxRe f, complexPuiseuxIm f))) = _
              rw [← complexPuiseux_eq_re_add_I_mul_im f]
              exact hpair'.symm
        · rintro ⟨a₀, a₁, ⟨hx, h0⟩, hop⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inr r => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inl f =>
            have h0' : (a₀, a₁) = (complexPuiseuxRe f, complexPuiseuxIm f) :=
              h0.trans (encodeCarrierAt_eq_of_eq (y := .inl f) _ rfl hval0)
            have hhop : rvComplexToRealPair (rvOfField (pairToComplexPuiseux (a₀, a₁))) =
                (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) := hop
            rw [h0', ← complexPuiseux_eq_re_add_I_mul_im f] at hhop
            refine hhop.symm.trans (encodeCarrierAt_eq_of_eq (x := .inr (rvOfField f)) rfl _ ?_)
            rw [hnorm _ hx']
            change Sum.inr (rvOfField f) = Sum.inr (rvOfField (PuiseuxOriginal.vfPart _))
            dsimp only; rw [hval0]; rfl
      | rvInv =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .rv := hargs 0
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        let W := AddPair (AddPair (InterpVar sn) .rv) .rv
        let ren0 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl u)
          | s, .inr p => .inr p
        let renOp : ∀ s, RVVariables (Fin 4) s → W s
          | .vf => PEmpty.elim
          | .rv => fun
            | ⟨0, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨1, _⟩ => .inr (⟨rfl⟩, true)
            | ⟨2, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨3, _⟩ => .inl (.inr (⟨rfl⟩, true))
        have hProj := SortedDefinableOver.project_pair
          ((ih0.pullback_relabel ren0).inter (rvInvOp_definable.pullback_relabel renOp))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r =>
            refine ⟨(rvComplexToRealPair r).1, (rvComplexToRealPair r).2, ⟨hx, ?_⟩, ?_⟩
            · exact (encodeCarrierAt_eq_of_eq (y := .inr r) _ rfl hval0).symm
            · have hpair' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                  rvComplexToRealPair (PuiseuxOriginal.rvInv r) := by
                refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inr (PuiseuxOriginal.rvInv r)) _ rfl ?_)
                rw [hnorm _ hx]
                change Sum.inr (PuiseuxOriginal.rvInv (PuiseuxOriginal.rvPart _)) =
                  Sum.inr (PuiseuxOriginal.rvInv r)
                dsimp only; rw [hval0]; rfl
              exact ⟨r, rfl, hpair'.symm⟩
        · rintro ⟨u₀, u₁, ⟨hx, h0⟩, r', hr', hout⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r =>
            have h0' : (u₀, u₁) = rvComplexToRealPair r :=
              h0.trans (encodeCarrierAt_eq_of_eq (y := .inr r) _ rfl hval0)
            have hrr : r' = r := rvComplexToRealPair_injective (hr'.trans h0')
            have hout' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                rvComplexToRealPair (PuiseuxOriginal.rvInv r) := hrr ▸ hout.symm
            refine hout'.trans (encodeCarrierAt_eq_of_eq (x := .inr (PuiseuxOriginal.rvInv r)) rfl _ ?_)
            rw [hnorm _ hx']
            change Sum.inr (PuiseuxOriginal.rvInv r) =
              Sum.inr (PuiseuxOriginal.rvInv (PuiseuxOriginal.rvPart _))
            dsimp only; rw [hval0]; rfl
      | kNeg =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .rv := hargs 0
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        let W := AddPair (AddPair (InterpVar sn) .rv) .rv
        let ren0 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl u)
          | s, .inr p => .inr p
        let renOp : ∀ s, RVVariables (Fin 4) s → W s
          | .vf => PEmpty.elim
          | .rv => fun
            | ⟨0, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨1, _⟩ => .inr (⟨rfl⟩, true)
            | ⟨2, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨3, _⟩ => .inl (.inr (⟨rfl⟩, true))
        have hProj := SortedDefinableOver.project_pair
          ((ih0.pullback_relabel ren0).inter (kNegOp_definable.pullback_relabel renOp))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r =>
            refine ⟨(rvComplexToRealPair r).1, (rvComplexToRealPair r).2, ⟨hx, ?_⟩, ?_⟩
            · exact (encodeCarrierAt_eq_of_eq (y := .inr r) _ rfl hval0).symm
            · have hpair' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                  rvComplexToRealPair (PuiseuxOriginal.kNeg r) := by
                refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inr (PuiseuxOriginal.kNeg r)) _ rfl ?_)
                rw [hnorm _ hx]
                change Sum.inr (PuiseuxOriginal.kNeg (PuiseuxOriginal.rvPart _)) =
                  Sum.inr (PuiseuxOriginal.kNeg r)
                dsimp only; rw [hval0]; rfl
              exact ⟨r, rfl, hpair'.symm⟩
        · rintro ⟨u₀, u₁, ⟨hx, h0⟩, r', hr', hout⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          rw [ht0] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r =>
            have h0' : (u₀, u₁) = rvComplexToRealPair r :=
              h0.trans (encodeCarrierAt_eq_of_eq (y := .inr r) _ rfl hval0)
            have hrr : r' = r := rvComplexToRealPair_injective (hr'.trans h0')
            have hout' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                rvComplexToRealPair (PuiseuxOriginal.kNeg r) := hrr ▸ hout.symm
            refine hout'.trans (encodeCarrierAt_eq_of_eq (x := .inr (PuiseuxOriginal.kNeg r)) rfl _ ?_)
            rw [hnorm _ hx']
            change Sum.inr (PuiseuxOriginal.kNeg r) =
              Sum.inr (PuiseuxOriginal.kNeg (PuiseuxOriginal.rvPart _))
            dsimp only; rw [hval0]; rfl
      | rvMul =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .rv := hargs 0
        have ht1 : termSort (carrierSort ∘ v) sn (ts 1) = .rv := hargs 1
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        have ih1 := termGraph_cast_sort ht1 (ih 1)
        let W := AddPair (AddPair (AddPair (InterpVar sn) .rv) .rv) .rv
        let ren0 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inl (.inr p)
        let ren1 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inr p
        let renOp : ∀ s, RVVariables (Fin 6) s → W s
          | .vf => PEmpty.elim
          | .rv => fun
            | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
            | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
            | ⟨4, _⟩ => .inl (.inl (.inr (⟨rfl⟩, false)))
            | ⟨5, _⟩ => .inl (.inl (.inr (⟨rfl⟩, true)))
        have hProj := SortedDefinableOver.project_pair (SortedDefinableOver.project_pair
          (((ih0.pullback_relabel ren0).inter (ih1.pullback_relabel ren1)).inter
            (rvMulOp_definable.pullback_relabel renOp)))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 1) with
            | inl f => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inr r₁ =>
              refine ⟨(rvComplexToRealPair r₀).1, (rvComplexToRealPair r₀).2,
                (rvComplexToRealPair r₁).1, (rvComplexToRealPair r₁).2, ⟨⟨hx, ?_⟩, ⟨hx, ?_⟩⟩, ?_⟩
              · exact (encodeCarrierAt_eq_of_eq (y := .inr r₀) _ rfl hval0).symm
              · exact (encodeCarrierAt_eq_of_eq (y := .inr r₁) _ rfl hval1).symm
              · have hpair' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                    rvComplexToRealPair (PuiseuxOriginal.rvMul r₀ r₁) := by
                  refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inr (PuiseuxOriginal.rvMul r₀ r₁)) _ rfl ?_)
                  rw [hnorm _ hx]
                  change Sum.inr (PuiseuxOriginal.rvMul (PuiseuxOriginal.rvPart _)
                    (PuiseuxOriginal.rvPart _)) = Sum.inr (PuiseuxOriginal.rvMul r₀ r₁)
                  dsimp only; rw [hval0, hval1]; rfl
                exact ⟨r₀, r₁, rfl, rfl, hpair'.symm⟩
        · rintro ⟨u₀, u₁, v₀, v₁, ⟨⟨hx, h0⟩, ⟨_, h1⟩⟩, r₀', r₁', hr₀, hr₁, hout⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 1) with
            | inl f => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inr r₁ =>
              have h0' : (u₀, u₁) = rvComplexToRealPair r₀ :=
                h0.trans (encodeCarrierAt_eq_of_eq (y := .inr r₀) _ rfl hval0)
              have h1' : (v₀, v₁) = rvComplexToRealPair r₁ :=
                h1.trans (encodeCarrierAt_eq_of_eq (y := .inr r₁) _ rfl hval1)
              have eq0 : r₀' = r₀ := rvComplexToRealPair_injective (hr₀.trans h0')
              have eq1 : r₁' = r₁ := rvComplexToRealPair_injective (hr₁.trans h1')
              have hout' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                  rvComplexToRealPair (PuiseuxOriginal.rvMul r₀ r₁) := eq0 ▸ eq1 ▸ hout.symm
              refine hout'.trans (encodeCarrierAt_eq_of_eq (x := .inr (PuiseuxOriginal.rvMul r₀ r₁)) rfl _ ?_)
              rw [hnorm _ hx']
              change Sum.inr (PuiseuxOriginal.rvMul r₀ r₁) =
                Sum.inr (PuiseuxOriginal.rvMul (PuiseuxOriginal.rvPart _) (PuiseuxOriginal.rvPart _))
              dsimp only; rw [hval0, hval1]; rfl
      | kAdd =>
        dsimp only [Fn.resSort, toTCsort]
        have ht0 : termSort (carrierSort ∘ v) sn (ts 0) = .rv := hargs 0
        have ht1 : termSort (carrierSort ∘ v) sn (ts 1) = .rv := hargs 1
        have ih0 := termGraph_cast_sort ht0 (ih 0)
        have ih1 := termGraph_cast_sort ht1 (ih 1)
        let W := AddPair (AddPair (AddPair (InterpVar sn) .rv) .rv) .rv
        let ren0 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inl (.inr p)
        let ren1 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl (.inl u))
          | s, .inr p => .inr p
        let renOp : ∀ s, RVVariables (Fin 6) s → W s
          | .vf => PEmpty.elim
          | .rv => fun
            | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
            | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
            | ⟨4, _⟩ => .inl (.inl (.inr (⟨rfl⟩, false)))
            | ⟨5, _⟩ => .inl (.inl (.inr (⟨rfl⟩, true)))
        have hProj := SortedDefinableOver.project_pair (SortedDefinableOver.project_pair
          (((ih0.pullback_relabel ren0).inter (ih1.pullback_relabel ren1)).inter
            (kAddOp_definable.pullback_relabel renOp)))
        convert hProj using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hpair⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)
            (decodeTuple_sort sn _ hx) (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx)) (ts 1) with
            | inl f => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inr r₁ =>
              refine ⟨(rvComplexToRealPair r₀).1, (rvComplexToRealPair r₀).2,
                (rvComplexToRealPair r₁).1, (rvComplexToRealPair r₁).2, ⟨⟨hx, ?_⟩, ⟨hx, ?_⟩⟩, ?_⟩
              · exact (encodeCarrierAt_eq_of_eq (y := .inr r₀) _ rfl hval0).symm
              · exact (encodeCarrierAt_eq_of_eq (y := .inr r₁) _ rfl hval1).symm
              · have hpair' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                    rvComplexToRealPair (PuiseuxOriginal.kAdd r₀ r₁) := by
                  refine hpair.trans (encodeCarrierAt_eq_of_eq (y := .inr (PuiseuxOriginal.kAdd r₀ r₁)) _ rfl ?_)
                  rw [hnorm _ hx]
                  change Sum.inr (PuiseuxOriginal.kAdd (PuiseuxOriginal.rvPart _)
                    (PuiseuxOriginal.rvPart _)) = Sum.inr (PuiseuxOriginal.kAdd r₀ r₁)
                  dsimp only; rw [hval0, hval1]; rfl
                exact ⟨r₀, r₁, rfl, rfl, hpair'.symm⟩
        · rintro ⟨u₀, u₁, v₀, v₁, ⟨⟨hx, h0⟩, ⟨_, h1⟩⟩, r₀', r₁', hr₀, hr₁, hout⟩
          have hx' : ValidAssign sn (fun s => y s ∘ Sum.inl) := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')
            (decodeTuple_sort sn _ hx') (ts 1)
          rw [ht0] at h0_sort; rw [ht1] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin n) (Sum.elim v (decodeTuple sn (fun s => y s ∘ Sum.inl) hx')) (ts 1) with
            | inl f => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inr r₁ =>
              have h0' : (u₀, u₁) = rvComplexToRealPair r₀ :=
                h0.trans (encodeCarrierAt_eq_of_eq (y := .inr r₀) _ rfl hval0)
              have h1' : (v₀, v₁) = rvComplexToRealPair r₁ :=
                h1.trans (encodeCarrierAt_eq_of_eq (y := .inr r₁) _ rfl hval1)
              have eq0 : r₀' = r₀ := rvComplexToRealPair_injective (hr₀.trans h0')
              have eq1 : r₁' = r₁ := rvComplexToRealPair_injective (hr₁.trans h1')
              have hout' : (y .rv (.inr (⟨rfl⟩, false)), y .rv (.inr (⟨rfl⟩, true))) =
                  rvComplexToRealPair (PuiseuxOriginal.kAdd r₀ r₁) := eq0 ▸ eq1 ▸ hout.symm
              refine hout'.trans (encodeCarrierAt_eq_of_eq (x := .inr (PuiseuxOriginal.kAdd r₀ r₁)) rfl _ ?_)
              rw [hnorm _ hx']
              change Sum.inr (PuiseuxOriginal.kAdd r₀ r₁) =
                Sum.inr (PuiseuxOriginal.kAdd (PuiseuxOriginal.rvPart _) (PuiseuxOriginal.rvPart _))
              dsimp only; rw [hval0, hval1]; rfl
    · -- Off-sort arguments: canonical totalization returns `sortZero (Fn.resSort f)` = `(0, 0)`.
      have hoff : ∀ (x : SortedAssignment PuiSort (InterpVar sn)) (hx : ValidAssign sn x),
          @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
            (α ⊕ Fin n) (Sum.elim v (decodeTuple sn x hx)) (.func f ts) =
          @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.resSort f) := by
        intro x hx
        change (if ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret
            (Fn.argSort f i) _ then _ else _) = _
        rw [ite_eq_right]
        intro hall
        apply hargs
        intro i
        have hi := hall i
        have hsort := carrierSort_realize_term v sn (decodeTuple sn x hx)
          (decodeTuple_sort sn x hx) (ts i)
        rw [← hsort]
        exact (sortEval_canonicalInterpret_iff _ _).mp hi
      have hV := (validAssign_definable sn).pullback_relabel
        (W := AddPair (InterpVar sn) (toTCsort (Fn.resSort f))) (fun _ => Sum.inl)
      have hC := constPair_definable (Var := InterpVar sn) (s := toTCsort (Fn.resSort f))
        (sortPairZero (Fn.resSort f)) (sortPairZero (Fn.resSort f))
      convert hV.inter hC using 1
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      have hzero_sort : carrierSort (@CanonicalStructure.sortZero PuiseuxOriginal.Carrier
          PuiseuxOriginal.interpret (Fn.resSort f)) = Fn.resSort f := by
        cases Fn.resSort f <;> rfl
      have hzero : encodeCarrierAt (s := Fn.resSort f)
          (@CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.resSort f))
          hzero_sort = (sortPairZero (Fn.resSort f), sortPairZero (Fn.resSort f)) :=
        encode_sortZero (Fn.resSort f) hzero_sort
      constructor
      · rintro ⟨hx, heq⟩
        have heq' : (y (toTCsort (Fn.resSort f)) (.inr (⟨rfl⟩, false)),
            y (toTCsort (Fn.resSort f)) (.inr (⟨rfl⟩, true))) =
            (sortPairZero (Fn.resSort f), sortPairZero (Fn.resSort f)) :=
          heq.trans ((encodeCarrierAt_eq_of_eq _ hzero_sort (hoff _ hx)).trans hzero)
        exact ⟨hx, congrArg Prod.fst heq', congrArg Prod.snd heq'⟩
      · rintro ⟨hx, h0, h1⟩
        refine ⟨hx, ?_⟩
        exact (Prod.ext h0 h1).trans (hzero.symm.trans (encodeCarrierAt_eq_of_eq hzero_sort _ (hoff _ hx).symm))

/-- Structural translation theorem: for every `LRV.BoundedFormula α n`, every parameter assignment
`v : α → PuiseuxOriginal.Carrier`, and every sort assignment `sn : Fin n → SortTag`, the set of
valid real-encoded tuples satisfying `φ` in `(PuiseuxOriginal.Carrier, canonicalInterpret)` is
definable in `realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`. -/
theorem boundedFormula_definable {α : Type} (v : α → PuiseuxOriginal.Carrier) :
    ∀ {n : ℕ} (φ : LRV.BoundedFormula α n) (sn : Fin n → SortTag),
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {x : SortedAssignment PuiSort (InterpVar sn) |
          ∃ hx : ValidAssign sn x,
            @BoundedFormula.Realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              α n φ v (decodeTuple sn x hx)} := by
  intro n φ
  refine BoundedFormula.rec (motive := fun k φ =>
    ∀ (sn : Fin k → SortTag),
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {x : SortedAssignment PuiSort (InterpVar sn) |
          ∃ hx : ValidAssign sn x,
            @BoundedFormula.Realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              α k φ v (decodeTuple sn x hx)})
    ?_ ?_ ?_ ?_ ?_ φ
  · -- falsum
    intro k sn
    refine ⟨.falsum, fun x => ?_⟩
    simp [BoundedFormula.Realize, SortedFormula.realize]
  · -- equal
    intro k t₁ t₂ sn
    by_cases hs : termSort (carrierSort ∘ v) sn t₁ = termSort (carrierSort ∘ v) sn t₂
    · have h1 := termGraph_definable v sn t₁
      have h2 := termGraph_cast_sort hs.symm (termGraph_definable v sn t₂)
      have hProj := SortedDefinableOver.project_pair (h1.inter h2)
      convert hProj using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hx, heq⟩
        let val1 := @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
          (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) t₁
        let p := encodeCarrierAt (s := termSort (carrierSort ∘ v) sn t₁) val1
          (carrierSort_realize_term v sn _ (decodeTuple_sort sn x hx) t₁)
        refine ⟨p.1, p.2, ⟨hx, rfl⟩, ⟨hx, ?_⟩⟩
        change p = _
        have heq' : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
            (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) t₁ =
          @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
            (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) t₂ := heq
        dsimp only [p, val1]
        congr 1
      · rintro ⟨a₀, a₁, ⟨hx, hp1⟩, ⟨_, hp2⟩⟩
        refine ⟨hx, ?_⟩
        have henc : encodeCarrierAt (s := termSort (carrierSort ∘ v) sn t₁)
            (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) t₁)
            (carrierSort_realize_term v sn _ (decodeTuple_sort sn x hx) t₁) =
          encodeCarrierAt (s := termSort (carrierSort ∘ v) sn t₁)
            (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) t₂)
            ((carrierSort_realize_term v sn _ (decodeTuple_sort sn x hx) t₂).trans hs.symm) :=
          hp1.symm.trans hp2
        exact encodeCarrierAt_injective _ _ henc
    · refine ⟨.falsum, fun x => ?_⟩
      simp only [Set.mem_ofPred_eq, SortedFormula.realize, iff_false, not_exists]
      intro hx heq
      have h1 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) t₁
      have h2 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) t₂
      have heq' : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
          (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) t₁ =
        @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
          (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) t₂ := heq
      rw [heq'] at h1
      exact hs (h1.symm.trans h2)
  · -- rel
    intro k l r ts sn
    cases r with
    | memVF =>
      by_cases hs : termSort (carrierSort ∘ v) sn (ts 0) = .vf
      · convert validAssign_definable sn using 1
        ext x; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, ?_⟩⟩
        have h0 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) (ts 0)
        rw [hs] at h0
        exact (sortEval_canonicalInterpret_iff .vf _).mpr h0
      · refine ⟨.falsum, fun x => ?_⟩
        simp only [Set.mem_ofPred_eq, SortedFormula.realize, iff_false, not_exists]
        intro hx hrel
        have h0 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) (ts 0)
        have hvf : carrierSort _ = .vf := (sortEval_canonicalInterpret_iff .vf _).mp hrel
        exact hs (h0.symm.trans hvf)
    | memRV =>
      by_cases hs : termSort (carrierSort ∘ v) sn (ts 0) = .rv
      · convert validAssign_definable sn using 1
        ext x; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, ?_⟩⟩
        have h0 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) (ts 0)
        rw [hs] at h0
        exact (sortEval_canonicalInterpret_iff .rv _).mpr h0
      · refine ⟨.falsum, fun x => ?_⟩
        simp only [Set.mem_ofPred_eq, SortedFormula.realize, iff_false, not_exists]
        intro hx hrel
        have h0 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) (ts 0)
        have hrv : carrierSort _ = .rv := (sortEval_canonicalInterpret_iff .rv _).mp hrel
        exact hs (h0.symm.trans hrv)
    | memUnits =>
      by_cases hs : termSort (carrierSort ∘ v) sn (ts 0) = .rv
      · have h0 := termGraph_cast_sort hs (termGraph_definable v sn (ts 0))
        have hU : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
            {y : SortedAssignment PuiSort (AddPair (InterpVar sn) .rv) |
              unsignedValue realPuiseuxValuationRing (y .rv (.inr (⟨rfl⟩, false))) = 1 ∨
              unsignedValue realPuiseuxValuationRing (y .rv (.inr (⟨rfl⟩, true))) = 1} := by
          refine ⟨memUnitsPairForm (.var (.inr (.inr (⟨rfl⟩, false))))
            (.var (.inr (.inr (⟨rfl⟩, true)))), fun y => ?_⟩
          simp only [Set.mem_ofPred_eq, memUnitsPairForm, SortedFormula.realize_disjunction,
            realize_residueNonzeroForm, SortedTerm.realize, Sum.elim_inr]
        have hProj := SortedDefinableOver.project_pair (h0.inter hU)
        convert hProj using 1
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hrel⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn x hx)
            (decodeTuple_sort sn x hx) (ts 0)
          rw [hs] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r =>
            refine ⟨(rvComplexToRealPair r).1, (rvComplexToRealPair r).2, ⟨hx, ?_⟩, ?_⟩
            · change encodeCarrierAt (s := .rv) (.inr r) rfl =
                encodeCarrierAt (s := .rv)
                  (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                    (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 0)) _
              congr 1
              exact hval0.symm
            · have hv0 : PuiseuxOriginal.value r = 0 := by
                change ¬ PuiseuxOriginal.inVF _ ∧ PuiseuxOriginal.value (PuiseuxOriginal.rvPart _) = 0 at hrel
                dsimp only at hrel
                rw [hval0] at hrel; exact hrel.2
              exact (value_eq_zero_iff_rvComplexToRealPair r).mp hv0
        · rintro ⟨u₀, u₁, ⟨hx, hp⟩, hu⟩
          have hx' : ValidAssign sn x := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn x hx')
            (decodeTuple_sort sn x hx') (ts 0)
          rw [hs] at h0_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r =>
            have hp' : (u₀, u₁) = rvComplexToRealPair r := by
              have h1 : (u₀, u₁) = encodeCarrierAt (s := .rv)
                  (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                    (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 0))
                  ((carrierSort_realize_term v sn _ (decodeTuple_sort sn x hx') (ts 0)).trans hs) := hp
              rw [h1, ← encodeCarrierAt_inr r]
              congr 1
            have hv0 : PuiseuxOriginal.value r = 0 :=
              (value_eq_zero_iff_rvComplexToRealPair r).mpr (by rw [← hp']; exact hu)
            change ¬ PuiseuxOriginal.inVF _ ∧ PuiseuxOriginal.value (PuiseuxOriginal.rvPart _) = 0
            dsimp only
            rw [hval0]; exact ⟨not_false, hv0⟩
      · refine ⟨.falsum, fun x => ?_⟩
        simp only [Set.mem_ofPred_eq, SortedFormula.realize, iff_false, not_exists]
        intro hx hrel
        have h0 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) (ts 0)
        change ¬ PuiseuxOriginal.inVF _ ∧ _ at hrel
        dsimp only at hrel
        cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
            (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 0) with
        | inl f => rw [hval0] at hrel; exact hrel.1 trivial
        | inr r => rw [hval0] at h0; exact hs h0.symm
    | rvLe =>
      by_cases hs : termSort (carrierSort ∘ v) sn (ts 0) = .rv ∧
          termSort (carrierSort ∘ v) sn (ts 1) = .rv
      · have h0 := termGraph_cast_sort hs.1 (termGraph_definable v sn (ts 0))
        have h1 := termGraph_cast_sort hs.2 (termGraph_definable v sn (ts 1))
        let W := AddPair (AddPair (InterpVar sn) .rv) .rv
        let ren0 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl u)
          | s, .inr p => .inl (.inr p)
        let ren1 : ∀ s, AddPair (InterpVar sn) .rv s → W s
          | s, .inl u => .inl (.inl u)
          | s, .inr p => .inr p
        let renRel : ∀ s, RVVariables (Fin 4) s → W s
          | .vf => PEmpty.elim
          | .rv => fun
            | ⟨0, _⟩ => .inl (.inr (⟨rfl⟩, false))
            | ⟨1, _⟩ => .inl (.inr (⟨rfl⟩, true))
            | ⟨2, _⟩ => .inr (⟨rfl⟩, false)
            | ⟨3, _⟩ => .inr (⟨rfl⟩, true)
        have hProj := SortedDefinableOver.project_pair (SortedDefinableOver.project_pair
          (((h0.pullback_relabel ren0).inter (h1.pullback_relabel ren1)).inter
            (rvLeRel_definable.pullback_relabel renRel)))
        convert hProj using 1
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hx, hrel⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn x hx)
            (decodeTuple_sort sn x hx) (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn x hx)
            (decodeTuple_sort sn x hx) (ts 1)
          rw [hs.1] at h0_sort; rw [hs.2] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 1) with
            | inl f => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inr r₁ =>
              refine ⟨(rvComplexToRealPair r₀).1, (rvComplexToRealPair r₀).2,
                (rvComplexToRealPair r₁).1, (rvComplexToRealPair r₁).2, ⟨⟨hx, ?_⟩, ⟨hx, ?_⟩⟩, ?_⟩
              · change encodeCarrierAt (s := .rv) (.inr r₀) rfl =
                  encodeCarrierAt (s := .rv)
                    (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                      (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 0)) _
                congr 1
                exact hval0.symm
              · change encodeCarrierAt (s := .rv) (.inr r₁) rfl =
                  encodeCarrierAt (s := .rv)
                    (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                      (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 1)) _
                congr 1
                exact hval1.symm
              · have hle : PuiseuxOriginal.value r₀ ≤ PuiseuxOriginal.value r₁ := by
                  change _ ∧ ¬ PuiseuxOriginal.inVF _ ∧ ¬ PuiseuxOriginal.inVF _ ∧
                    PuiseuxOriginal.value (PuiseuxOriginal.rvPart _) ≤
                    PuiseuxOriginal.value (PuiseuxOriginal.rvPart _) at hrel
                  dsimp only at hrel
                  rw [hval0, hval1] at hrel; exact hrel.2.2.2
                exact ⟨r₀, r₁, rfl, rfl, hle⟩
        · rintro ⟨u₀, u₁, v₀, v₁, ⟨⟨hx, hp0⟩, ⟨_, hp1⟩⟩, r₀', r₁', hr₀, hr₁, hle⟩
          have hx' : ValidAssign sn x := hx
          refine ⟨hx', ?_⟩
          have h0_sort := carrierSort_realize_term v sn (decodeTuple sn x hx')
            (decodeTuple_sort sn x hx') (ts 0)
          have h1_sort := carrierSort_realize_term v sn (decodeTuple sn x hx')
            (decodeTuple_sort sn x hx') (ts 1)
          rw [hs.1] at h0_sort; rw [hs.2] at h1_sort
          cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 0) with
          | inl f => rw [hval0] at h0_sort; exact SortTag.noConfusion h0_sort
          | inr r₀ =>
            cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 1) with
            | inl f => rw [hval1] at h1_sort; exact SortTag.noConfusion h1_sort
            | inr r₁ =>
              have hp0' : (u₀, u₁) = rvComplexToRealPair r₀ := by
                have h' : (u₀, u₁) = encodeCarrierAt (s := .rv)
                    (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                      (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 0))
                    ((carrierSort_realize_term v sn _ (decodeTuple_sort sn x hx') (ts 0)).trans hs.1) := hp0
                rw [h', ← encodeCarrierAt_inr r₀]
                congr 1
              have hp1' : (v₀, v₁) = rvComplexToRealPair r₁ := by
                have h' : (v₀, v₁) = encodeCarrierAt (s := .rv)
                    (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                      (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 1))
                    ((carrierSort_realize_term v sn _ (decodeTuple_sort sn x hx') (ts 1)).trans hs.2) := hp1
                rw [h', ← encodeCarrierAt_inr r₁]
                congr 1
              have eq0 : r₀' = r₀ := rvComplexToRealPair_injective (hr₀.trans hp0')
              have eq1 : r₁' = r₁ := rvComplexToRealPair_injective (hr₁.trans hp1')
              change (∀ i : Fin 2, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .rv _) ∧
                ¬ PuiseuxOriginal.inVF _ ∧ ¬ PuiseuxOriginal.inVF _ ∧
                PuiseuxOriginal.value (PuiseuxOriginal.rvPart _) ≤
                PuiseuxOriginal.value (PuiseuxOriginal.rvPart _)
              dsimp only
              refine ⟨fun i => by
                  fin_cases i
                  · change @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .rv
                      (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                        (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 0))
                    rw [hval0]; exact not_false
                  · change @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .rv
                      (@Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
                        (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx')) (ts 1))
                    rw [hval1]; exact not_false,
                by rw [hval0]; exact not_false, by rw [hval1]; exact not_false, ?_⟩
              rw [hval0, hval1, PuiseuxOriginal.rvPart, PuiseuxOriginal.rvPart, ← eq0, ← eq1]
              exact hle
      · refine ⟨.falsum, fun x => ?_⟩
        simp only [Set.mem_ofPred_eq, SortedFormula.realize, iff_false, not_exists]
        intro hx hrel
        have h0 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) (ts 0)
        have h1 := carrierSort_realize_term v sn (decodeTuple sn x hx) (decodeTuple_sort sn x hx) (ts 1)
        change _ ∧ ¬ PuiseuxOriginal.inVF _ ∧ ¬ PuiseuxOriginal.inVF _ ∧ _ at hrel
        dsimp only at hrel
        apply hs
        constructor
        · cases hval0 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 0) with
          | inl f => rw [hval0] at hrel; exact (hrel.2.1 trivial).elim
          | inr r => rw [hval0] at h0; exact h0.symm
        · cases hval1 : @Term.realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
              (α ⊕ Fin k) (Sum.elim v (decodeTuple sn x hx)) (ts 1) with
          | inl f => rw [hval1] at hrel; exact (hrel.2.2.1 trivial).elim
          | inr r => rw [hval1] at h1; exact h1.symm
  · -- imp
    intro k φ ψ ihφ ihψ sn
    have hV := validAssign_definable sn
    have h := hV.inter ((ihφ sn).compl.union (ihψ sn))
    convert h using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨hx, himp⟩
      refine ⟨hx, ?_⟩
      by_cases hφ : @BoundedFormula.Realize LRV PuiseuxOriginal.Carrier PuiseuxOriginal.canonicalInterpret
          α k φ v (decodeTuple sn x hx)
      · exact Or.inr ⟨hx, himp hφ⟩
      · exact Or.inl (fun ⟨_, h'⟩ => hφ h')
    · rintro ⟨hx, hnot | ⟨_, hψ⟩⟩
      · exact ⟨hx, fun hφ => (hnot ⟨hx, hφ⟩).elim⟩
      · exact ⟨hx, fun _ => hψ⟩
  · -- all
    intro k χ ih sn
    let snVF : Fin (k + 1) → SortTag := Fin.snoc (α := fun _ => SortTag) sn .vf
    let snRV : Fin (k + 1) → SortTag := Fin.snoc (α := fun _ => SortTag) sn .rv
    -- Branch 1: `∀ a b : puR, χ(snoc xs (.inl (a + i b)))`
    let renVF : ∀ s, InterpVar snVF s → AddPair (InterpVar sn) .vf s
      | .vf => fun ⟨⟨i, hi⟩, b⟩ =>
          if hlt : i.val < k then
            .inl (⟨⟨i.val, hlt⟩, by
              have hsn : snVF i = sn ⟨i.val, hlt⟩ := by
                change Fin.snoc (α := fun _ => SortTag) sn .vf (Fin.castSucc ⟨i.val, hlt⟩) = _
                exact Fin.snoc_castSucc _ _ _
              exact hsn.symm.trans hi⟩, b)
          else .inr (⟨rfl⟩, b)
      | .rv => fun ⟨⟨i, hi⟩, b⟩ =>
          have hlt : i.val < k := by
            by_contra hge
            have hlast : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
            rw [hlast] at hi
            simp [snVF] at hi
          .inl (⟨⟨i.val, hlt⟩, by
            have hsn : snVF i = sn ⟨i.val, hlt⟩ := by
              change Fin.snoc (α := fun _ => SortTag) sn .vf (Fin.castSucc ⟨i.val, hlt⟩) = _
              exact Fin.snoc_castSucc _ _ _
            exact hsn.symm.trans hi⟩, b)
    have hVF := SortedDefinableOver.forall_pair ((ih snVF).pullback_relabel renVF)
    -- Branch 2: `∀ r s : RV0, (r, s) ∈ Set.range ι → χ(snoc xs (.inr (ι⁻¹ (r, s))))`
    let renRV : ∀ s, InterpVar snRV s → AddPair (InterpVar sn) .rv s
      | .vf => fun ⟨⟨i, hi⟩, b⟩ =>
          have hlt : i.val < k := by
            by_contra hge
            have hlast : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
            rw [hlast] at hi
            simp [snRV] at hi
          .inl (⟨⟨i.val, hlt⟩, by
            have hsn : snRV i = sn ⟨i.val, hlt⟩ := by
              change Fin.snoc (α := fun _ => SortTag) sn .rv (Fin.castSucc ⟨i.val, hlt⟩) = _
              exact Fin.snoc_castSucc _ _ _
            exact hsn.symm.trans hi⟩, b)
      | .rv => fun ⟨⟨i, hi⟩, b⟩ =>
          if hlt : i.val < k then
            .inl (⟨⟨i.val, hlt⟩, by
              have hsn : snRV i = sn ⟨i.val, hlt⟩ := by
                change Fin.snoc (α := fun _ => SortTag) sn .rv (Fin.castSucc ⟨i.val, hlt⟩) = _
                exact Fin.snoc_castSucc _ _ _
              exact hsn.symm.trans hi⟩, b)
          else .inr (⟨rfl⟩, b)
    let renInRange : ∀ s, RVVariables (Fin 2) s → AddPair (InterpVar sn) .rv s
      | .vf => PEmpty.elim
      | .rv => fun | ⟨0, _⟩ => .inr (⟨rfl⟩, false) | ⟨1, _⟩ => .inr (⟨rfl⟩, true)
    have hInRange := (range_rvComplexToRealPair_definable_empty.mono
      (B := realPuiseuxOrdFullBase.carrier) (fun _ => Set.empty_subset _)).pullback_relabel renInRange
    have hRV := SortedDefinableOver.forall_pair (hInRange.compl.union ((ih snRV).pullback_relabel renRV))
    have hV := validAssign_definable sn
    convert hV.inter (hVF.inter hRV) using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    -- Helper equalities for decoding `extendPair` along `renVF` and `renRV`.
    have hdecVF : ∀ (hx : ValidAssign sn x) (a b : RealPuiseux),
        ∃ hx' : ValidAssign snVF (fun s => extendPair x a b s ∘ renVF s),
          decodeTuple snVF (fun s => extendPair x a b s ∘ renVF s) hx' =
            Fin.snoc (decodeTuple sn x hx) (.inl (pairToComplexPuiseux (a, b))) := by
      intro hx a b
      have hx' : ValidAssign snVF (fun s => extendPair x a b s ∘ renVF s) := by
        intro i hi
        have hlt : i.val < k := by
          by_contra hge
          have hlast : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hlast] at hi; simp [snVF] at hi
        exact hx ⟨i.val, hlt⟩ _
      refine ⟨hx', ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        have hlast : snVF (Fin.last k) = .vf := by simp [snVF]
        apply encodeCarrierAt_injective (s := .vf)
          ((decodeTuple_sort snVF _ hx' (Fin.last k)).trans hlast) rfl
        rw [decodeTuple_encode_vf snVF _ hx' (Fin.last k) hlast]
        have hnot : ¬ (Fin.last k).val < k := by simp
        simp only [Function.comp_apply, renVF, dite_eq_right hnot, extendPair, encodeCarrierAt_inl,
          complexPuiseuxRe_pair, complexPuiseuxIm_pair]
      · rw [Fin.snoc_castSucc]
        have hlt : (Fin.castSucc j).val < k := j.isLt
        cases hj : sn j with
        | vf =>
          have hsn : snVF (Fin.castSucc j) = .vf := by simp [snVF, hj]
          apply encodeCarrierAt_injective (s := .vf)
            ((decodeTuple_sort snVF _ hx' (Fin.castSucc j)).trans hsn)
            ((decodeTuple_sort sn x hx j).trans hj)
          rw [decodeTuple_encode_vf snVF _ hx' (Fin.castSucc j) hsn,
            decodeTuple_encode_vf sn x hx j hj]
          simp only [Function.comp_apply, renVF, dite_eq_left hlt, extendPair]
          rfl
        | rv =>
          have hsn : snVF (Fin.castSucc j) = .rv := by simp [snVF, hj]
          apply encodeCarrierAt_injective (s := .rv)
            ((decodeTuple_sort snVF _ hx' (Fin.castSucc j)).trans hsn)
            ((decodeTuple_sort sn x hx j).trans hj)
          rw [decodeTuple_encode_rv snVF _ hx' (Fin.castSucc j) hsn,
            decodeTuple_encode_rv sn x hx j hj]
          rfl
    have hdecRV : ∀ (hx : ValidAssign sn x) (r : PuiseuxOriginal.RV),
        ∃ hx' : ValidAssign snRV (fun s => extendPair x (rvComplexToRealPair r).1 (rvComplexToRealPair r).2 s ∘ renRV s),
          decodeTuple snRV (fun s => extendPair x (rvComplexToRealPair r).1 (rvComplexToRealPair r).2 s ∘ renRV s) hx' =
            Fin.snoc (decodeTuple sn x hx) (.inr r) := by
      intro hx r
      have hx' : ValidAssign snRV (fun s => extendPair x (rvComplexToRealPair r).1 (rvComplexToRealPair r).2 s ∘ renRV s) := by
        intro i hi
        by_cases hlt : i.val < k
        · simp only [Function.comp_apply, renRV, dite_eq_left hlt, extendPair]
          exact hx ⟨i.val, hlt⟩ _
        · simp only [Function.comp_apply, renRV, dite_eq_right hlt, extendPair]
          exact ⟨r, rfl⟩
      refine ⟨hx', ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        have hlast : snRV (Fin.last k) = .rv := by simp [snRV]
        apply encodeCarrierAt_injective (s := .rv)
          ((decodeTuple_sort snRV _ hx' (Fin.last k)).trans hlast) rfl
        rw [decodeTuple_encode_rv snRV _ hx' (Fin.last k) hlast]
        have hnot : ¬ (Fin.last k).val < k := by simp
        simp only [Function.comp_apply, renRV, dite_eq_right hnot, extendPair, encodeCarrierAt_inr]
      · rw [Fin.snoc_castSucc]
        have hlt : (Fin.castSucc j).val < k := j.isLt
        cases hj : sn j with
        | vf =>
          have hsn : snRV (Fin.castSucc j) = .vf := by simp [snRV, hj]
          apply encodeCarrierAt_injective (s := .vf)
            ((decodeTuple_sort snRV _ hx' (Fin.castSucc j)).trans hsn)
            ((decodeTuple_sort sn x hx j).trans hj)
          rw [decodeTuple_encode_vf snRV _ hx' (Fin.castSucc j) hsn,
            decodeTuple_encode_vf sn x hx j hj]
          rfl
        | rv =>
          have hsn : snRV (Fin.castSucc j) = .rv := by simp [snRV, hj]
          apply encodeCarrierAt_injective (s := .rv)
            ((decodeTuple_sort snRV _ hx' (Fin.castSucc j)).trans hsn)
            ((decodeTuple_sort sn x hx j).trans hj)
          rw [decodeTuple_encode_rv snRV _ hx' (Fin.castSucc j) hsn,
            decodeTuple_encode_rv sn x hx j hj]
          simp only [Function.comp_apply, renRV, dite_eq_left hlt, extendPair]
          rfl
    constructor
    · rintro ⟨hx, hall⟩
      refine ⟨hx, ?_, ?_⟩
      · intro a b
        obtain ⟨hx', hdeq⟩ := hdecVF hx a b
        exact ⟨hx', hdeq.symm ▸ hall (.inl (pairToComplexPuiseux (a, b)))⟩
      · intro u₀ u₁
        by_cases hr : (u₀, u₁) ∈ Set.range rvComplexToRealPair
        · right
          obtain ⟨r, hr_eq⟩ := hr
          obtain ⟨hx', hdeq⟩ := hdecRV hx r
          have hu0 : u₀ = (rvComplexToRealPair r).1 := (congrArg Prod.fst hr_eq).symm
          have hu1 : u₁ = (rvComplexToRealPair r).2 := (congrArg Prod.snd hr_eq).symm
          subst hu0; subst hu1
          exact ⟨hx', hdeq.symm ▸ hall (.inr r)⟩
        · exact Or.inl hr
    · rintro ⟨hx, hvf, hrv⟩
      refine ⟨hx, fun y => ?_⟩
      cases y with
      | inl c =>
        obtain ⟨hx', hdeq⟩ := hdecVF hx (complexPuiseuxRe c) (complexPuiseuxIm c)
        obtain ⟨_, hχ⟩ := hvf (complexPuiseuxRe c) (complexPuiseuxIm c)
        rw [hdeq, ← complexPuiseux_eq_re_add_I_mul_im c] at hχ
        exact hχ
      | inr r =>
        obtain ⟨hx', hdeq⟩ := hdecRV hx r
        rcases hrv (rvComplexToRealPair r).1 (rvComplexToRealPair r).2 with hnot | ⟨_, hχ⟩
        · exact (hnot ⟨r, rfl⟩).elim
        · rw [hdeq] at hχ
          exact hχ

end ComplexPairs

/-- **§4.2.2**: Every `LRV`-definable subset of `ℂ⟨⟨t⟩⟩ⁿ × RV_∞(ℂ⟨⟨t⟩⟩)^r` (in
`(PuiseuxOriginal.Carrier, canonicalInterpret)`, with arbitrary parameters `S ⊆ Carrier`, in
particular `S = ℂ((t))`) becomes, under `(vfTupleEquiv n, rvTupleEmbed r)`, a definable subset of
`ℝ⟨⟨t⟩⟩^{2n} × RV_∞(ℝ⟨⟨t⟩⟩)^{2r}` in `realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`.

Formalizes §4.2.2. -/
theorem complexDefinable_to_realDefinable_carrier {n r : ℕ} (S : Set PuiseuxOriginal.Carrier)
    {X : Set (Fin (n + r) → PuiseuxOriginal.Carrier)}
    (hX : letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
      S.Definable LRV X) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables (2 * n) (Fin (2 * r))) |
        ∃ (c : Fin n → ComplexPuiseux) (t : Fin r → PuiseuxOriginal.RV),
          x .vf = vfTupleEquiv n c ∧ x .rv = rvTupleEmbed r t ∧
          Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) ∈ X} := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  let sn : Fin (n + r) → SortTag := Fin.append (fun _ : Fin n => .vf) (fun _ : Fin r => .rv)
  let φ' : LRV.BoundedFormula (S : Type) (n + r) :=
    BoundedFormula.relabel
      (Sum.elim Sum.inl (fun i : Fin (n + r) => Sum.inr i)) φ
  have hdef := ComplexPairs.boundedFormula_definable
    (fun a : (S : Type) => a.val) φ' sn
  let ren : ∀ s, ComplexPairs.InterpVar sn s → MixedVariables (2 * n) (Fin (2 * r)) s
    | .vf => fun ⟨⟨i, hi⟩, b⟩ =>
        have hlt : i.val < n := by
          by_contra hge
          have hsn : sn i = .rv := by
            have heq : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]; exact Fin.append_right _ _ _
          exact absurd (hi.symm.trans hsn) (by decide)
        if b then ⟨2 * i.val + 1, by omega⟩ else ⟨2 * i.val, by omega⟩
    | .rv => fun ⟨⟨i, hi⟩, b⟩ =>
        have hge : n ≤ i.val := by
          by_contra hlt
          have hsn : sn i = .vf := by
            have heq : i = Fin.castAdd r ⟨i.val, by omega⟩ := Fin.ext rfl
            rw [heq]; exact Fin.append_left _ _ _
          exact absurd (hi.symm.trans hsn) (by decide)
        if b then ⟨2 * (i.val - n) + 1, by omega⟩ else ⟨2 * (i.val - n), by omega⟩
  convert hdef.pullback_relabel ren using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  have hφ_eval : ∀ (xs : Fin (n + r) → PuiseuxOriginal.Carrier),
      φ'.Realize (fun a : (S : Type) => a.val) xs ↔ xs ∈ X := by
    intro xs
    have h1 := congrArg (fun T : Set (Fin (n + r) → PuiseuxOriginal.Carrier) => xs ∈ T) hφ
    rw [h1]
    change (BoundedFormula.relabel _ φ).Realize _ xs ↔ φ.Realize (Sum.elim (fun a : (S : Type) => a.val) xs)
    rw [BoundedFormula.realize_relabel]
    have h0 : (xs ∘ Fin.natAdd (n.add r) : Fin 0 → PuiseuxOriginal.Carrier) = Fin.elim0 :=
      Subsingleton.elim _ _
    have hcomp : (Sum.elim (fun a : (S : Type) => a.val)
        (xs ∘ Fin.castAdd 0) ∘
        Sum.elim Sum.inl (fun i : Fin (n + r) => Sum.inr i)) =
        Sum.elim (fun a : (S : Type) => a.val) xs := by
      funext w; cases w <;> rfl
    rw [h0, hcomp]
    rfl
  constructor
  · rintro ⟨c, t, hvf, hrv, hmem⟩
    have hx : ComplexPairs.ValidAssign sn (fun s => x s ∘ ren s) := by
      intro i hi
      have hge : n ≤ i.val := by
        by_contra hlt
        have hsn : sn i = .vf := by
          have heq : i = Fin.castAdd r ⟨i.val, by omega⟩ := Fin.ext rfl
          rw [heq]; exact Fin.append_left _ _ _
        exact absurd (hi.symm.trans hsn) (by decide)
      refine ⟨t ⟨i.val - n, by omega⟩, ?_⟩
      apply Prod.ext
      · change _ = x .rv ⟨2 * (i.val - n), by omega⟩
        rw [hrv]; exact (rvTupleEmbed_fst t ⟨i.val - n, by omega⟩).symm
      · change _ = x .rv ⟨2 * (i.val - n) + 1, by omega⟩
        rw [hrv]; exact (rvTupleEmbed_snd t ⟨i.val - n, by omega⟩).symm
    refine ⟨hx, (hφ_eval _).mpr ?_⟩
    have hdec : ComplexPairs.decodeTuple sn (fun s => x s ∘ ren s) hx =
        Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        have hsn : sn (Fin.castAdd r j) = .vf := Fin.append_left _ _ j
        apply ComplexPairs.encodeCarrierAt_injective (s := .vf)
          ((ComplexPairs.decodeTuple_sort sn _ hx _).trans hsn) rfl
        rw [ComplexPairs.decodeTuple_encode_vf sn _ hx _ hsn]
        apply Prod.ext
        · change x .vf ⟨2 * j.val, by omega⟩ = complexPuiseuxRe (c j)
          rw [hvf]; exact vfTupleEquiv_re c j
        · change x .vf ⟨2 * j.val + 1, by omega⟩ = complexPuiseuxIm (c j)
          rw [hvf]; exact vfTupleEquiv_im c j
      · rw [Fin.append_right]
        have hsn : sn (Fin.natAdd n j) = .rv := Fin.append_right _ _ j
        apply ComplexPairs.encodeCarrierAt_injective (s := .rv)
          ((ComplexPairs.decodeTuple_sort sn _ hx _).trans hsn) rfl
        rw [ComplexPairs.decodeTuple_encode_rv sn _ hx _ hsn]
        have hsub : (Fin.natAdd n j).val - n = j.val := by simp
        apply Prod.ext
        · change x .rv ⟨2 * ((Fin.natAdd n j).val - n), by omega⟩ = (rvComplexToRealPair (t j)).1
          simp only [hsub, hrv]; exact rvTupleEmbed_fst t j
        · change x .rv ⟨2 * ((Fin.natAdd n j).val - n) + 1, by omega⟩ = (rvComplexToRealPair (t j)).2
          simp only [hsub, hrv]; exact rvTupleEmbed_snd t j
    rwa [hdec]
  · rintro ⟨hx, hreal⟩
    have hmem := (hφ_eval _).mp hreal
    let c : Fin n → ComplexPuiseux := (vfTupleEquiv n).symm (x .vf)
    let t : Fin r → PuiseuxOriginal.RV := fun j =>
      Classical.choose (hx (Fin.natAdd n j) (Fin.append_right _ _ j))
    have hrv : x .rv = rvTupleEmbed r t := by
      funext k
      let j : Fin r := ⟨k.val / 2, by omega⟩
      have hspec := Classical.choose_spec (hx (Fin.natAdd n j) (Fin.append_right _ _ j))
      have hsub : (Fin.natAdd n j).val - n = j.val := by simp
      by_cases hpar : k.val % 2 = 0
      · have hk : (⟨2 * j.val, by omega⟩ : Fin (2 * r)) = k := Fin.ext (by dsimp [j]; omega)
        have h1 : (rvComplexToRealPair (t j)).1 =
            x .rv ⟨2 * ((Fin.natAdd n j).val - n), by omega⟩ := congrArg Prod.fst hspec
        have hidx : (⟨2 * ((Fin.natAdd n j).val - n), by omega⟩ : Fin (2 * r)) = k := by
          apply Fin.ext; dsimp [j]; omega
        rw [hidx] at h1
        rw [rvTupleEmbed, ite_eq_left hpar]
        exact h1.symm
      · have h2 : (rvComplexToRealPair (t j)).2 =
            x .rv ⟨2 * ((Fin.natAdd n j).val - n) + 1, by omega⟩ := congrArg Prod.snd hspec
        have hidx : (⟨2 * ((Fin.natAdd n j).val - n) + 1, by omega⟩ : Fin (2 * r)) = k := by
          apply Fin.ext; dsimp [j]; omega
        rw [hidx] at h2
        rw [rvTupleEmbed, ite_eq_right hpar]
        exact h2.symm
    have hvf : x .vf = vfTupleEquiv n c := (vfTupleEquiv n).apply_symm_apply (x .vf) |>.symm
    refine ⟨c, t, hvf, hrv, ?_⟩
    have hdec : ComplexPairs.decodeTuple sn (fun s => x s ∘ ren s) hx =
        Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        have hsn : sn (Fin.castAdd r j) = .vf := Fin.append_left _ _ j
        apply ComplexPairs.encodeCarrierAt_injective (s := .vf)
          ((ComplexPairs.decodeTuple_sort sn _ hx _).trans hsn) rfl
        rw [ComplexPairs.decodeTuple_encode_vf sn _ hx _ hsn]
        apply Prod.ext
        · change x .vf ⟨2 * j.val, by omega⟩ = complexPuiseuxRe (c j)
          rw [hvf]; exact vfTupleEquiv_re c j
        · change x .vf ⟨2 * j.val + 1, by omega⟩ = complexPuiseuxIm (c j)
          rw [hvf]; exact vfTupleEquiv_im c j
      · rw [Fin.append_right]
        have hsn : sn (Fin.natAdd n j) = .rv := Fin.append_right _ _ j
        apply ComplexPairs.encodeCarrierAt_injective (s := .rv)
          ((ComplexPairs.decodeTuple_sort sn _ hx _).trans hsn) rfl
        rw [ComplexPairs.decodeTuple_encode_rv sn _ hx _ hsn]
        have hsub : (Fin.natAdd n j).val - n = j.val := by simp
        apply Prod.ext
        · change x .rv ⟨2 * ((Fin.natAdd n j).val - n), by omega⟩ = (rvComplexToRealPair (t j)).1
          simp only [hsub, hrv]; exact rvTupleEmbed_fst t j
        · change x .rv ⟨2 * ((Fin.natAdd n j).val - n) + 1, by omega⟩ = (rvComplexToRealPair (t j)).2
          simp only [hsub, hrv]; exact rvTupleEmbed_snd t j
    rwa [← hdec]

/-! #### Part 4B: Connecting saturated Puiseux ambients (`puiseuxPaperGround P`) to `puR` -/

namespace ComplexPairs

open MotivicMilnor.Section2 MotivicMilnor.Section3

/-- Embed a normal RV element of `PuiseuxOriginal.RV` into `CanonicalRV.RVSort P.N` via
`RealGround.ambientComplexPuiseuxRVEquiv`. -/
def ambientRVOfNormal (P : PuiseuxAmbient) (r : PuiseuxOriginal.RV) : CanonicalRV.RVSort P.N :=
  (RealGround.ambientComplexPuiseuxRVEquiv P r).val

theorem ambientRVOfNormal_val (P : PuiseuxAmbient) (r : PuiseuxOriginal.RV) :
    (ambientRVOfNormal P r).val = P.e (.inr r) := by
  let _ : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
  change (RealGround.ambientComplexPuiseuxRVEquiv P (rvOfField f)).val.val = _
  rw [RealGround.ambientComplexPuiseuxRVEquiv_rvOfField]
  exact ambientPuiseux_rv_val P.e f

theorem ambientRVOfNormal_injective (P : PuiseuxAmbient) :
    Function.Injective (ambientRVOfNormal P) := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  intro r₁ r₂ h
  have hval : P.e (.inr r₁) = P.e (.inr r₂) := by
    rw [← ambientRVOfNormal_val P r₁, ← ambientRVOfNormal_val P r₂]
    exact congrArg Subtype.val h
  exact Sum.inr_injective (P.e.injective hval)

/-- Embed a concrete mixed tuple `(c, t) ∈ puCⁿ × RV_∞(puC)^r` into the saturated ambient space
`rawMixedSpace (M := P.N) n r`. -/
def ambientMixedOfPuiseux (P : PuiseuxAmbient) {n r : ℕ}
    (c : Fin n → ComplexPuiseux) (t : Fin r → PuiseuxOriginal.RV) :
    (rawMixedSpace (M := P.N) n r).Carrier :=
  (ambientComplexPuiseuxHom P ∘ c, ambientRVOfNormal P ∘ t)

theorem ambientMixedOfPuiseux_injective (P : PuiseuxAmbient) {n r : ℕ} :
    Function.Injective (fun p : (Fin n → ComplexPuiseux) × (Fin r → PuiseuxOriginal.RV) =>
      ambientMixedOfPuiseux P p.1 p.2) := by
  rintro ⟨c₁, t₁⟩ ⟨c₂, t₂⟩ h
  have h1 : ambientComplexPuiseuxHom P ∘ c₁ = ambientComplexPuiseuxHom P ∘ c₂ := congrArg Prod.fst h
  have h2 : ambientRVOfNormal P ∘ t₁ = ambientRVOfNormal P ∘ t₂ := congrArg Prod.snd h
  exact Prod.ext
    (funext fun i => (ambientComplexPuiseuxHom P).injective (congrFun h1 i))
    (funext fun j => ambientRVOfNormal_injective P (congrFun h2 j))

theorem mixedValues_ambientMixedOfPuiseux (P : PuiseuxAmbient) {n r : ℕ}
    (c : Fin n → ComplexPuiseux) (t : Fin r → PuiseuxOriginal.RV) :
    mixedValues (ambientMixedOfPuiseux P c t) =
      P.e ∘ Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) ∘ finSumFinEquiv := by
  funext w
  cases w with
  | inl i =>
    change (ambientComplexPuiseuxHom P (c i)).val =
      P.e (Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) (Fin.castAdd r i))
    rw [Fin.append_left]
    rfl
  | inr j =>
    change (ambientRVOfNormal P (t j)).val =
      P.e (Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) (Fin.natAdd n j))
    rw [Fin.append_right, ambientRVOfNormal_val]
    rfl

/-- `puC` as a `TraceSubstructure` over `puiseuxPaperGround P` (`S = ℂ((t))`). -/
def ambientComplexPuiseuxTraceSubstructure (P : PuiseuxAmbient) :
    TraceSubstructure (puiseuxPaperGround P) :=
  TraceSubstructure.ofSubfield (puiseuxPaperGround P)
    (ambientComplexPuiseuxSubfield P) (ambientComplexLaurentSubfield_le_complexPuiseux P)

/-- `puC` as a `HenselianSubstructure` over `puiseuxPaperGround P` (`S = ℂ((t))`). -/
def ambientComplexPuiseuxHenselianSubstructure (P : PuiseuxAmbient) :
    HenselianSubstructure (puiseuxPaperGround P) where
  __ := ambientComplexPuiseuxTraceSubstructure P
  henselian := by
    let _ : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
    have hdcl : definableClosure ((ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N) =
        ((ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N) := by
      change definableClosure
        (vfFieldSubstructure P.hc (ambientComplexPuiseuxSubfield P) : Set P.N) =
        (vfFieldSubstructure P.hc (ambientComplexPuiseuxSubfield P) : Set P.N)
      rw [KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range P]
      exact KummerReal.definableClosure_range_elementary P.hc P.e
    exact (henselian_iff_dcl_closed_and_nontrivial_gamma (ambientComplexPuiseuxTraceSubstructure P)).mpr
      ⟨hdcl, (ambientComplexPuiseuxTraceSubstructure P).nontrivial_gamma⟩

theorem puiseuxPaperGround_S_subset_range (P : PuiseuxAmbient) :
    ((puiseuxPaperGround P).S : Set P.N) ⊆ Set.range P.e := by
  have hle : ((puiseuxPaperGround P).S : Set P.N) ⊆
      ((ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N) :=
    (ambientComplexPuiseuxTraceSubstructure P).S_subset
  have hr : ((ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N) = Set.range P.e :=
    KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range P
  rwa [← hr]

theorem mem_complexPuiseuxMixedPoints_iff (P : PuiseuxAmbient) {n r : ℕ}
    (p : (rawMixedSpace (M := P.N) n r).Carrier) :
    p ∈ (ambientComplexPuiseuxTraceSubstructure P).mixedPoints n r ↔
      ∃ (c : Fin n → ComplexPuiseux) (t : Fin r → PuiseuxOriginal.RV),
        ambientMixedOfPuiseux P c t = p := by
  have hsub : ((ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N) = Set.range P.e :=
    KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range P
  constructor
  · rintro ⟨hvf, hrv⟩
    have hc : ∀ i : Fin n, ∃ c : ComplexPuiseux, ambientComplexPuiseuxHom P c = p.1 i := by
      intro i
      have hmem : p.1 i ∈ ambientComplexPuiseuxSubfield P :=
        ((ambientComplexPuiseuxTraceSubstructure P).fieldBase.mem_iff (p.1 i)).mpr (hvf i)
      exact hmem
    have ht : ∀ j : Fin r, ∃ t : PuiseuxOriginal.RV, ambientRVOfNormal P t = p.2 j := by
      intro j
      obtain ⟨a, ha⟩ := (ambientComplexPuiseuxTraceSubstructure P).rv_surjective_field (p.2 j) (hrv j)
      obtain ⟨f, hf⟩ := a.property
      refine ⟨rvOfField f, ?_⟩
      change (RealGround.ambientComplexPuiseuxRVEquiv P (rvOfField f)).val = p.2 j
      rw [RealGround.ambientComplexPuiseuxRVEquiv_rvOfField, hf]
      exact ha
    exact ⟨fun i => Classical.choose (hc i), fun j => Classical.choose (ht j),
      Prod.ext (funext fun i => Classical.choose_spec (hc i))
        (funext fun j => Classical.choose_spec (ht j))⟩
  · rintro ⟨c, t, rfl⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · change (ambientComplexPuiseuxHom P (c i)).val ∈
        ((ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N)
      rw [hsub]; exact ⟨.inl (c i), rfl⟩
    · change (ambientRVOfNormal P (t j)).val ∈
        ((ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N)
      rw [hsub, ambientRVOfNormal_val]; exact ⟨.inr (t j), rfl⟩

/-- Pull back a definable set along an elementary `LRV`-embedding `e : M ↪ₑ[LRV] N` when the
parameter set lies in `Set.range e`. -/
theorem definable_preimage_elementary {M N : Type} [LRV.Structure M] [LRV.Structure N]
    (e : M ↪ₑ[LRV] N) {α : Type} {S : Set N} (hS : S ⊆ Set.range e)
    {X : Set (α → N)} (hX : S.Definable LRV X) :
    (e ⁻¹' S).Definable LRV {z : α → M | e ∘ z ∈ X} := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  let pre : ↥S → ↥(e ⁻¹' S) := fun s =>
    ⟨Classical.choose (hS s.property), by
      change e (Classical.choose (hS s.property)) ∈ S
      rw [Classical.choose_spec (hS s.property)]
      exact s.property⟩
  have hpre : ∀ s : ↥S, e (pre s).val = s.val := fun s =>
    Classical.choose_spec (hS s.property)
  let φ₀ : LRV.Formula (↥(e ⁻¹' S) ⊕ α) :=
    φ.relabel (Sum.map pre id)
  refine Set.definable_iff_exists_formula_sum.mpr ⟨φ₀, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  have hmem := congrArg (fun T : Set (α → N) => (e ∘ z) ∈ T) hφ
  rw [hmem]
  change φ.Realize (Sum.elim (fun s : ↥S => s.val) (e ∘ z)) ↔
    (φ.relabel (Sum.map pre id)).Realize (Sum.elim (fun s : ↥(e ⁻¹' S) => s.val) z)
  rw [Formula.realize_relabel]
  have heq : e ∘ (Sum.elim (fun s : ↥(e ⁻¹' S) => s.val) z ∘ Sum.map pre id) =
      Sum.elim (fun s : ↥S => s.val) (e ∘ z) := by
    funext w
    cases w with
    | inl s => exact hpre s
    | inr a => rfl
  rw [← heq]
  exact e.map_formula φ _

/-- Existentially quantify all `k` bound variables of a `BoundedFormula`. -/
def existsTuple {α : Type} : ∀ {k : ℕ}, LRV.BoundedFormula α k → LRV.Formula α
  | 0, φ => φ
  | _ + 1, φ => existsTuple φ.ex

theorem realize_existsTuple {M : Type} [LRV.Structure M] {α : Type} :
    ∀ {k : ℕ} (φ : LRV.BoundedFormula α k) (v : α → M),
      (existsTuple φ).Realize v ↔ ∃ xs : Fin k → M, φ.Realize v xs
  | 0, φ, v => by
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨xs, h⟩
      have h0 : xs = Fin.elim0 := Subsingleton.elim _ _
      rw [h0] at h
      exact h
  | k + 1, φ, v => by
    rw [existsTuple, realize_existsTuple]
    constructor
    · rintro ⟨xs, h⟩
      rw [BoundedFormula.realize_ex] at h
      obtain ⟨y, hy⟩ := h
      exact ⟨Fin.snoc xs y, hy⟩
    · rintro ⟨xs, h⟩
      refine ⟨Fin.init xs, ?_⟩
      rw [BoundedFormula.realize_ex]
      exact ⟨xs (Fin.last k), by simpa only [Fin.snoc_init_self] using h⟩

/-- Elementarity witness theorem: any nonempty `S`-definable subset of `Fin m → N` (with
`S ⊆ Set.range e`) contains a point in `Set.range e`. -/
theorem exists_in_range_of_nonempty_definable {M N : Type} [LRV.Structure M] [LRV.Structure N]
    (e : M ↪ₑ[LRV] N) {m : ℕ} {S : Set N} (hS : S ⊆ Set.range e)
    {X : Set (Fin m → N)} (hX : S.Definable LRV X) (hne : X.Nonempty) :
    ∃ z : Fin m → M, e ∘ z ∈ X := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  let pre : ↥S → M := fun s => Classical.choose (hS s.property)
  have hpre : ∀ s : ↥S, e (pre s) = s.val := fun s => Classical.choose_spec (hS s.property)
  let φ' : LRV.BoundedFormula ↥S m :=
    BoundedFormula.relabel (Sum.elim Sum.inl (fun i : Fin m => Sum.inr i)) φ
  have hφ_eval : ∀ (L : Type) [LRV.Structure L] (v : ↥S → L) (xs : Fin m → L),
      φ'.Realize v xs ↔ φ.Realize (Sum.elim v xs) := by
    intro L _ v xs
    change (BoundedFormula.relabel _ φ).Realize v xs ↔ _
    rw [BoundedFormula.realize_relabel]
    have h0 : (xs ∘ Fin.natAdd m : Fin 0 → L) = Fin.elim0 := Subsingleton.elim _ _
    have hcomp : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘
        Sum.elim Sum.inl (fun i : Fin m => Sum.inr i)) = Sum.elim v xs := by
      funext w; cases w <;> rfl
    rw [h0, hcomp]
    rfl
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀' : φ.Realize (Sum.elim (fun s : ↥S => s.val) x₀) := by
    rw [hφ] at hx₀; exact hx₀
  have hexN : (existsTuple φ').Realize (e ∘ pre) := by
    rw [realize_existsTuple]
    refine ⟨x₀, (hφ_eval N (e ∘ pre) x₀).mpr ?_⟩
    have hpe : (e ∘ pre : ↥S → N) = fun s => s.val := funext hpre
    rwa [hpe]
  have hexM : (existsTuple φ').Realize pre := (e.map_formula (existsTuple φ') pre).mp hexN
  rw [realize_existsTuple] at hexM
  obtain ⟨z, hz⟩ := hexM
  have hz' : φ.Realize (Sum.elim pre z) := (hφ_eval M pre z).mp hz
  have hN : φ.Realize (e ∘ Sum.elim pre z) := (e.map_formula φ (Sum.elim pre z)).mpr hz'
  have hcomp : e ∘ Sum.elim pre z = Sum.elim (fun s : ↥S => s.val) (e ∘ z) := by
    funext w; cases w with
    | inl s => exact hpre s
    | inr i => rfl
  rw [hcomp] at hN
  exact ⟨z, hφ.symm ▸ hN⟩

end ComplexPairs

/-- The real interpretation of a subset `A ⊆ VF(P.N)ⁿ × RV_∞(P.N)^r` as a subset of
`ℝ⟨⟨t⟩⟩^{2n} × RV_∞(ℝ⟨⟨t⟩⟩)^{2r}` (represented as `SortedAssignment` over `MixedVariables (2 * n)
(Fin (2 * r))`) via `vfTupleEquiv n` and `rvTupleEmbed r` on the `ℂ⟨⟨t⟩⟩`-trace of `A`.

Formalizes §4.2.2. -/
def interpMixedSet (P : PuiseuxAmbient) {n r : ℕ}
    (A : Set (rawMixedSpace (M := P.N) n r).Carrier) :
    Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables (2 * n) (Fin (2 * r)))) :=
  {x | ∃ (c : Fin n → ComplexPuiseux) (t : Fin r → PuiseuxOriginal.RV),
    x .vf = vfTupleEquiv n c ∧ x .rv = rvTupleEmbed r t ∧
    ComplexPairs.ambientMixedOfPuiseux P c t ∈ A}

namespace ComplexPairs

open MotivicMilnor.Section2 MotivicMilnor.Section3

/-- Canonical bijection between `interpMixedSet P A` and the `puC`-trace of `A`. -/
def interpMixedEquivTrace (P : PuiseuxAmbient) {n r : ℕ}
    (A : Set (rawMixedSpace (M := P.N) n r).Carrier) :
    interpMixedSet P A ≃ (ambientComplexPuiseuxTraceSubstructure P).trace A where
  toFun x :=
    let c := (vfTupleEquiv n).symm (x.val .vf)
    let t := Classical.choose (Classical.choose_spec x.property)
    ⟨ambientMixedOfPuiseux P c t, by
      have hspec := Classical.choose_spec (Classical.choose_spec x.property)
      have hc : Classical.choose x.property = c := by
        apply (vfTupleEquiv n).injective
        rw [← hspec.1]
        exact ((vfTupleEquiv n).apply_symm_apply _).symm
      rw [← hc]
      exact ⟨hspec.2.2, (mem_complexPuiseuxMixedPoints_iff P _).mpr ⟨_, _, rfl⟩⟩⟩
  invFun y :=
    let hpts := (mem_complexPuiseuxMixedPoints_iff P y.val).mp y.property.2
    let c := Classical.choose hpts
    let t := Classical.choose (Classical.choose_spec hpts)
    ⟨fun s => match s with
      | .vf => vfTupleEquiv n c
      | .rv => rvTupleEmbed r t,
      ⟨c, t, rfl, rfl, (Classical.choose_spec (Classical.choose_spec hpts)).symm ▸ y.property.1⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext s
    have hspec := Classical.choose_spec (Classical.choose_spec x.property)
    set c₀ := Classical.choose x.property
    set t₀ := Classical.choose (Classical.choose_spec x.property)
    have hc : (vfTupleEquiv n).symm (x.val .vf) = c₀ := by
      apply (vfTupleEquiv n).injective
      rw [Equiv.apply_symm_apply, hspec.1]
    set y_val := ambientMixedOfPuiseux P ((vfTupleEquiv n).symm (x.val .vf)) t₀
    have hpts := (mem_complexPuiseuxMixedPoints_iff P y_val).mp
      ((mem_complexPuiseuxMixedPoints_iff P _).mpr ⟨_, _, rfl⟩)
    have hpair : (Classical.choose hpts, Classical.choose (Classical.choose_spec hpts)) =
        ((vfTupleEquiv n).symm (x.val .vf), t₀) :=
      ambientMixedOfPuiseux_injective P (Classical.choose_spec (Classical.choose_spec hpts))
    have hc' : Classical.choose hpts = c₀ := (congrArg Prod.fst hpair).trans hc
    have ht' : Classical.choose (Classical.choose_spec hpts) = t₀ := congrArg Prod.snd hpair
    cases s with
    | vf => change vfTupleEquiv n (Classical.choose hpts) = x.val .vf; rw [hc', hspec.1]
    | rv => change rvTupleEmbed r (Classical.choose (Classical.choose_spec hpts)) = x.val .rv; rw [ht', hspec.2.1]
  right_inv y := by
    apply Subtype.ext
    have hpts := (mem_complexPuiseuxMixedPoints_iff P y.val).mp y.property.2
    set c₀ := Classical.choose hpts
    set t₀ := Classical.choose (Classical.choose_spec hpts)
    have hct : ambientMixedOfPuiseux P c₀ t₀ = y.val := Classical.choose_spec (Classical.choose_spec hpts)
    let x_val : SortedAssignment PuiSort (MixedVariables (2 * n) (Fin (2 * r))) :=
      fun s => match s with | .vf => vfTupleEquiv n c₀ | .rv => rvTupleEmbed r t₀
    have hx : x_val ∈ interpMixedSet P A := ⟨c₀, t₀, rfl, rfl, hct.symm ▸ y.property.1⟩
    have hspec := Classical.choose_spec (Classical.choose_spec hx)
    have hc1 : (vfTupleEquiv n).symm (x_val .vf) = c₀ := (vfTupleEquiv n).symm_apply_apply c₀
    have ht1 : Classical.choose (Classical.choose_spec hx) = t₀ :=
      rvTupleEmbed_injective r hspec.2.1.symm
    change ambientMixedOfPuiseux P ((vfTupleEquiv n).symm (x_val .vf))
      (Classical.choose (Classical.choose_spec hx)) = y.val
    rw [hc1, ht1, hct]

theorem interpMixedEquivTrace_apply (P : PuiseuxAmbient) {n r : ℕ}
    {A : Set (rawMixedSpace (M := P.N) n r).Carrier}
    (x : interpMixedSet P A) (c : Fin n → ComplexPuiseux) (t : Fin r → PuiseuxOriginal.RV)
    (hvf : x.val .vf = vfTupleEquiv n c) (hrv : x.val .rv = rvTupleEmbed r t) :
    (interpMixedEquivTrace P A x).val = ambientMixedOfPuiseux P c t := by
  have hspec := Classical.choose_spec (Classical.choose_spec x.property)
  have hc : (vfTupleEquiv n).symm (x.val .vf) = c := by rw [hvf, Equiv.symm_apply_apply]
  have ht : Classical.choose (Classical.choose_spec x.property) = t :=
    rvTupleEmbed_injective r (hspec.2.1.symm.trans hrv)
  change ambientMixedOfPuiseux P ((vfTupleEquiv n).symm (x.val .vf))
    (Classical.choose (Classical.choose_spec x.property)) = _
  rw [hc, ht]

end ComplexPairs

/-- **§4.2.2**: Every set definable over `ℂ((t))` in the Section 2 ACVF ambient `puiseuxPaperGround P`
(`GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ (rawMixedSpace n r)`)
becomes, under the real-pair interpretation `interpMixedSet P`, a definable subset of
`ℝ⟨⟨t⟩⟩^{2n} × RV_∞(ℝ⟨⟨t⟩⟩)^{2r}` in the `TCVF`-structure `realPuiseuxTCVFStructure` over
`realPuiseuxOrdFullBase`.

Formalizes §4.2.2. -/
theorem complexDefinable_to_realDefinable (P : PuiseuxAmbient) {n r : ℕ}
    (A : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n r)) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (interpMixedSet P A.carrier) := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  have hreal : ((MotivicMilnor.Section2.puiseuxPaperGround P).S : Set P.N).Definable LRV
      ((rawMixedSpace (M := P.N) n r).preimage A.carrier) :=
    MotivicMilnor.Section3.Trace.gammaGroundDefinable_to_real (MotivicMilnor.Section2.puiseuxPaperGround P)
      A.definable
  have hpre : (P.e ⁻¹' ((MotivicMilnor.Section2.puiseuxPaperGround P).S : Set P.N)).Definable LRV
      {z : Fin n ⊕ Fin r → PuiseuxOriginal.Carrier |
        P.e ∘ z ∈ (rawMixedSpace (M := P.N) n r).preimage A.carrier} :=
    ComplexPairs.definable_preimage_elementary P.e (ComplexPairs.puiseuxPaperGround_S_subset_range P) hreal
  have hfin : (P.e ⁻¹' ((MotivicMilnor.Section2.puiseuxPaperGround P).S : Set P.N)).Definable LRV
      {z : Fin (n + r) → PuiseuxOriginal.Carrier |
        P.e ∘ (z ∘ finSumFinEquiv) ∈ (rawMixedSpace (M := P.N) n r).preimage A.carrier} :=
    hpre.preimage_comp finSumFinEquiv
  have hdef := complexDefinable_to_realDefinable_carrier (n := n) (r := r)
    (P.e ⁻¹' ((MotivicMilnor.Section2.puiseuxPaperGround P).S : Set P.N)) hfin
  convert hdef using 1
  ext x
  simp only [interpMixedSet, Set.mem_ofPred_eq]
  refine exists_congr fun c => exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hmv := ComplexPairs.mixedValues_ambientMixedOfPuiseux P c t
  change ComplexPairs.ambientMixedOfPuiseux P c t ∈ A.carrier ↔
    P.e ∘ (Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) ∘ finSumFinEquiv) ∈
      (rawMixedSpace (M := P.N) n r).preimage A.carrier
  rw [← hmv]
  constructor
  · intro hmem
    exact ⟨mixedValues_mem_domain _, by simpa only [decode_mixedValues] using hmem⟩
  · rintro ⟨_, hmem⟩
    simpa only [decode_mixedValues] using hmem

/-- **Finite RV-fibers transfer**: if a complex mixed set `A ⊆ VF(P.N)ⁿ × RV_∞(P.N)^r` has finite
RV-fibers over every VF-tuple, then its real interpretation `interpMixedSet P A` has finite
RV-fibers over every VF-tuple in `ℝ⟨⟨t⟩⟩^{2n}`. -/
theorem interpMixedSet_finiteFibers (P : PuiseuxAmbient) {n r : ℕ}
    (A : Set (rawMixedSpace (M := P.N) n r).Carrier)
    (hfin : ∀ a : Fin n → VF P.N, {t | (a, t) ∈ A}.Finite) :
    ∀ b : Fin (2 * n) → RealPuiseux,
      {s : Fin (2 * r) → RealPuiseuxRV0 | (b, s) ∈ mixedTuple '' interpMixedSet P A}.Finite := by
  intro b
  let c : Fin n → ComplexPuiseux := (vfTupleEquiv n).symm b
  let a : Fin n → VF P.N := ambientComplexPuiseuxHom P ∘ c
  have hfib : {t : Fin r → CanonicalRV.RVSort P.N | (a, t) ∈ A}.Finite := hfin a
  have hpre : {t : Fin r → PuiseuxOriginal.RV |
      ComplexPairs.ambientMixedOfPuiseux P c t ∈ A}.Finite := by
    refine hfib.preimage ?_
    intro t₁ _ t₂ _ h
    funext j
    exact ComplexPairs.ambientRVOfNormal_injective P (congrFun h j)
  refine (hpre.image (rvTupleEmbed r)).subset ?_
  rintro s ⟨x, ⟨c', t', hvf, hrv, hmem⟩, hpair⟩
  have hb : x .vf = b := congrArg Prod.fst hpair
  have hs : x .rv = s := congrArg Prod.snd hpair
  have hcc : c' = c := by
    dsimp only [c]
    rw [← hb, hvf, Equiv.symm_apply_apply]
  subst hcc
  exact ⟨t', hmem, hrv.symm.trans hs⟩

/-- **§4.2.2 (Definable bijections)**: Every definable bijection `F : GammaGroundBijection A B`
over `ℂ((t))` in `puiseuxPaperGround P` induces a `realPuiseuxOrdFullBase`-definable bijection
`ModelTransfer.MixedDefBij` between `interpMixedSet P A.carrier` and `interpMixedSet P B.carrier`.

Formalizes §4.2.2. -/
def complexBijection_to_realDefBij (P : PuiseuxAmbient) {n₁ r₁ n₂ r₂ : ℕ}
    {A : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n₁ r₁)}
    {B : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n₂ r₂)}
    (F : GammaGroundBijection A B) :
    ModelTransfer.MixedDefBij realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (interpMixedSet P A.carrier) (interpMixedSet P B.carrier) where
  equiv :=
    (ComplexPairs.interpMixedEquivTrace P A.carrier).trans
      (((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection F).trans
        (ComplexPairs.interpMixedEquivTrace P B.carrier).symm)
  graph := by
    letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
    let PG := MotivicMilnor.Section2.puiseuxPaperGround P
    let G_set : Set ((rawMixedSpace (M := P.N) n₁ r₁).prod (rawMixedSpace (M := P.N) n₂ r₂)).Carrier :=
      {z | ∃ a : A, a.val = z.1 ∧ (F.map a).val = z.2}
    have hG_real : (PG.S : Set P.N).Definable LRV
        (((rawMixedSpace (M := P.N) n₁ r₁).prod (rawMixedSpace (M := P.N) n₂ r₂)).preimage G_set) :=
      MotivicMilnor.Section3.Trace.gammaGroundDefinable_to_real PG F.map.graph_definable
    have hG_pre : (P.e ⁻¹' (PG.S : Set P.N)).Definable LRV
        {z : (Fin n₁ ⊕ Fin r₁) ⊕ (Fin n₂ ⊕ Fin r₂) → PuiseuxOriginal.Carrier |
          P.e ∘ z ∈ ((rawMixedSpace (M := P.N) n₁ r₁).prod (rawMixedSpace (M := P.N) n₂ r₂)).preimage G_set} :=
      ComplexPairs.definable_preimage_elementary P.e (ComplexPairs.puiseuxPaperGround_S_subset_range P) hG_real
    -- Reindex `(Fin n₁ ⊕ Fin r₁) ⊕ (Fin n₂ ⊕ Fin r₂) ≃ Fin ((n₁ + n₂) + (r₁ + r₂))`.
    let idxEquiv : (Fin n₁ ⊕ Fin r₁) ⊕ (Fin n₂ ⊕ Fin r₂) ≃ Fin ((n₁ + n₂) + (r₁ + r₂)) :=
      ((Equiv.sumSumSumComm (Fin n₁) (Fin r₁) (Fin n₂) (Fin r₂)).trans
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)).trans finSumFinEquiv
    have hG_fin : (P.e ⁻¹' (PG.S : Set P.N)).Definable LRV
        {z : Fin ((n₁ + n₂) + (r₁ + r₂)) → PuiseuxOriginal.Carrier |
          P.e ∘ (z ∘ idxEquiv) ∈
            ((rawMixedSpace (M := P.N) n₁ r₁).prod (rawMixedSpace (M := P.N) n₂ r₂)).preimage G_set} :=
      hG_pre.preimage_comp idxEquiv
    have hdef := complexDefinable_to_realDefinable_carrier (n := n₁ + n₂) (r := r₁ + r₂)
      (P.e ⁻¹' (PG.S : Set P.N)) hG_fin
    -- Relabel `MixedVariables (2 * (n₁ + n₂)) (Fin (2 * (r₁ + r₂)))` into `SumVariables`.
    let ren : ∀ s, MixedVariables (2 * (n₁ + n₂)) (Fin (2 * (r₁ + r₂))) s →
        SumVariables (MixedVariables (2 * n₁) (Fin (2 * r₁)))
          (MixedVariables (2 * n₂) (Fin (2 * r₂))) s
      | .vf => fun k =>
          if h : k.val < 2 * n₁ then .inl ⟨k.val, h⟩
          else .inr ⟨k.val - 2 * n₁, by omega⟩
      | .rv => fun k =>
          if h : k.val < 2 * r₁ then .inl ⟨k.val, h⟩
          else .inr ⟨k.val - 2 * r₁, by omega⟩
    unfold DefinableRelation
    convert hdef.pullback_relabel ren using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    have hren_vf : ∀ (c₁ : Fin n₁ → ComplexPuiseux) (c₂ : Fin n₂ → ComplexPuiseux),
        (x .vf ∘ ren .vf = vfTupleEquiv (n₁ + n₂) (Fin.append c₁ c₂)) ↔
          (x .vf ∘ Sum.inl = vfTupleEquiv n₁ c₁ ∧ x .vf ∘ Sum.inr = vfTupleEquiv n₂ c₂) := by
      intro c₁ c₂
      constructor
      · intro h
        constructor
        · funext k
          have hk := congrFun h ⟨k.val, by omega⟩
          have hlt : k.val < 2 * n₁ := k.isLt
          have hkeq : (⟨k.val, hlt⟩ : Fin (2 * n₁)) = k := Fin.ext rfl
          simp only [Function.comp_apply, ren, dite_eq_left hlt, hkeq] at hk
          dsimp only [Function.comp_apply]
          rw [hk]
          have hdiv : k.val / 2 < n₁ := by omega
          have harg : (⟨k.val / 2, by omega⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨k.val / 2, hdiv⟩ :=
            Fin.ext rfl
          by_cases hp : k.val % 2 = 0
          · simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_left hp, harg, Fin.append_left]
          · simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_right hp, harg, Fin.append_left]
        · funext k
          have hk := congrFun h ⟨2 * n₁ + k.val, by omega⟩
          have hge : ¬ (2 * n₁ + k.val < 2 * n₁) := by omega
          have hsub : (⟨2 * n₁ + k.val - 2 * n₁, by omega⟩ : Fin (2 * n₂)) = k := Fin.ext (by dsimp; omega)
          simp only [Function.comp_apply, ren, dite_eq_right hge, hsub] at hk
          dsimp only [Function.comp_apply]
          rw [hk]
          have harg : (⟨(2 * n₁ + k.val) / 2, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.natAdd n₁ ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
          by_cases hp : k.val % 2 = 0
          · have hp' : (2 * n₁ + k.val) % 2 = 0 := by omega
            simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_left hp, ite_eq_left hp', harg,
              Fin.append_right]
          · have hp' : ¬ (2 * n₁ + k.val) % 2 = 0 := by omega
            simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_right hp, ite_eq_right hp', harg,
              Fin.append_right]
      · rintro ⟨h1, h2⟩
        funext k
        by_cases hlt : k.val < 2 * n₁
        · simp only [Function.comp_apply, ren, dite_eq_left hlt]
          have h1k := congrFun h1 ⟨k.val, hlt⟩
          dsimp only [Function.comp_apply] at h1k
          rw [h1k]
          have harg : (⟨k.val / 2, by omega⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨k.val / 2, by omega⟩ :=
            Fin.ext rfl
          by_cases hp : k.val % 2 = 0
          · simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_left hp, harg, Fin.append_left]
          · simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_right hp, harg, Fin.append_left]
        · simp only [Function.comp_apply, ren, dite_eq_right hlt]
          have h2k := congrFun h2 ⟨k.val - 2 * n₁, by omega⟩
          dsimp only [Function.comp_apply] at h2k
          rw [h2k]
          have harg : (⟨k.val / 2, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.natAdd n₁ ⟨(k.val - 2 * n₁) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
          by_cases hp : k.val % 2 = 0
          · have hp' : (k.val - 2 * n₁) % 2 = 0 := by omega
            simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_left hp, ite_eq_left hp', harg,
              Fin.append_right]
          · have hp' : ¬ (k.val - 2 * n₁) % 2 = 0 := by omega
            simp only [vfTupleEquiv, Equiv.coe_fn_mk, ite_eq_right hp, ite_eq_right hp', harg,
              Fin.append_right]
    have hren_rv : ∀ (t₁ : Fin r₁ → PuiseuxOriginal.RV) (t₂ : Fin r₂ → PuiseuxOriginal.RV),
        (x .rv ∘ ren .rv = rvTupleEmbed (r₁ + r₂) (Fin.append t₁ t₂)) ↔
          (x .rv ∘ Sum.inl = rvTupleEmbed r₁ t₁ ∧ x .rv ∘ Sum.inr = rvTupleEmbed r₂ t₂) := by
      intro t₁ t₂
      constructor
      · intro h
        constructor
        · funext k
          have hk := congrFun h ⟨k.val, by omega⟩
          have hlt : k.val < 2 * r₁ := k.isLt
          have hkeq : (⟨k.val, hlt⟩ : Fin (2 * r₁)) = k := Fin.ext rfl
          simp only [Function.comp_apply, ren, dite_eq_left hlt, hkeq] at hk
          dsimp only [Function.comp_apply]
          rw [hk]
          have harg : (⟨k.val / 2, by omega⟩ : Fin (r₁ + r₂)) = Fin.castAdd r₂ ⟨k.val / 2, by omega⟩ :=
            Fin.ext rfl
          by_cases hp : k.val % 2 = 0
          · simp only [rvTupleEmbed, ite_eq_left hp, harg, Fin.append_left]
          · simp only [rvTupleEmbed, ite_eq_right hp, harg, Fin.append_left]
        · funext k
          have hk := congrFun h ⟨2 * r₁ + k.val, by omega⟩
          have hge : ¬ (2 * r₁ + k.val < 2 * r₁) := by omega
          have hsub : (⟨2 * r₁ + k.val - 2 * r₁, by omega⟩ : Fin (2 * r₂)) = k := Fin.ext (by dsimp; omega)
          simp only [Function.comp_apply, ren, dite_eq_right hge, hsub] at hk
          dsimp only [Function.comp_apply]
          rw [hk]
          have harg : (⟨(2 * r₁ + k.val) / 2, by omega⟩ : Fin (r₁ + r₂)) =
              Fin.natAdd r₁ ⟨k.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
          by_cases hp : k.val % 2 = 0
          · have hp' : (2 * r₁ + k.val) % 2 = 0 := by omega
            simp only [rvTupleEmbed, ite_eq_left hp, ite_eq_left hp', harg, Fin.append_right]
          · have hp' : ¬ (2 * r₁ + k.val) % 2 = 0 := by omega
            simp only [rvTupleEmbed, ite_eq_right hp, ite_eq_right hp', harg, Fin.append_right]
      · rintro ⟨h1, h2⟩
        funext k
        by_cases hlt : k.val < 2 * r₁
        · simp only [Function.comp_apply, ren, dite_eq_left hlt]
          have h1k := congrFun h1 ⟨k.val, hlt⟩
          dsimp only [Function.comp_apply] at h1k
          rw [h1k]
          have harg : (⟨k.val / 2, by omega⟩ : Fin (r₁ + r₂)) = Fin.castAdd r₂ ⟨k.val / 2, by omega⟩ :=
            Fin.ext rfl
          by_cases hp : k.val % 2 = 0
          · simp only [rvTupleEmbed, ite_eq_left hp, harg, Fin.append_left]
          · simp only [rvTupleEmbed, ite_eq_right hp, harg, Fin.append_left]
        · simp only [Function.comp_apply, ren, dite_eq_right hlt]
          have h2k := congrFun h2 ⟨k.val - 2 * r₁, by omega⟩
          dsimp only [Function.comp_apply] at h2k
          rw [h2k]
          have harg : (⟨k.val / 2, by omega⟩ : Fin (r₁ + r₂)) =
              Fin.natAdd r₁ ⟨(k.val - 2 * r₁) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
          by_cases hp : k.val % 2 = 0
          · have hp' : (k.val - 2 * r₁) % 2 = 0 := by omega
            simp only [rvTupleEmbed, ite_eq_left hp, ite_eq_left hp', harg, Fin.append_right]
          · have hp' : ¬ (k.val - 2 * r₁) % 2 = 0 := by omega
            simp only [rvTupleEmbed, ite_eq_right hp, ite_eq_right hp', harg, Fin.append_right]
    -- Compatibility of `idxEquiv` with `Sum.elim (mixedValues p₁) (mixedValues p₂)`.
    have hidx_val : ∀ (c₁ : Fin n₁ → ComplexPuiseux) (c₂ : Fin n₂ → ComplexPuiseux)
        (t₁ : Fin r₁ → PuiseuxOriginal.RV) (t₂ : Fin r₂ → PuiseuxOriginal.RV),
        P.e ∘ (Fin.append (Sum.inl ∘ Fin.append c₁ c₂) (Sum.inr ∘ Fin.append t₁ t₂) ∘ idxEquiv) =
          Sum.elim (mixedValues (ComplexPairs.ambientMixedOfPuiseux P c₁ t₁))
            (mixedValues (ComplexPairs.ambientMixedOfPuiseux P c₂ t₂)) := by
      intro c₁ c₂ t₁ t₂
      funext w
      rcases w with (i | j) | (i | j)
      · change P.e (Fin.append (Sum.inl ∘ Fin.append c₁ c₂) (Sum.inr ∘ Fin.append t₁ t₂)
          (Fin.castAdd (r₁ + r₂) (Fin.castAdd n₂ i))) = (ambientComplexPuiseuxHom P (c₁ i)).val
        rw [Fin.append_left]; dsimp only [Function.comp_apply]; rw [Fin.append_left]; rfl
      · change P.e (Fin.append (Sum.inl ∘ Fin.append c₁ c₂) (Sum.inr ∘ Fin.append t₁ t₂)
          (Fin.natAdd (n₁ + n₂) (Fin.castAdd r₂ j))) = (ComplexPairs.ambientRVOfNormal P (t₁ j)).val
        rw [Fin.append_right]; dsimp only [Function.comp_apply]
        rw [Fin.append_left, ComplexPairs.ambientRVOfNormal_val]
      · change P.e (Fin.append (Sum.inl ∘ Fin.append c₁ c₂) (Sum.inr ∘ Fin.append t₁ t₂)
          (Fin.castAdd (r₁ + r₂) (Fin.natAdd n₁ i))) = (ambientComplexPuiseuxHom P (c₂ i)).val
        rw [Fin.append_left]; dsimp only [Function.comp_apply]; rw [Fin.append_right]; rfl
      · change P.e (Fin.append (Sum.inl ∘ Fin.append c₁ c₂) (Sum.inr ∘ Fin.append t₁ t₂)
          (Fin.natAdd (n₁ + n₂) (Fin.natAdd r₁ j))) = (ComplexPairs.ambientRVOfNormal P (t₂ j)).val
        rw [Fin.append_right]; dsimp only [Function.comp_apply]
        rw [Fin.append_right, ComplexPairs.ambientRVOfNormal_val]
    have hmem_G : ∀ (c₁ : Fin n₁ → ComplexPuiseux) (c₂ : Fin n₂ → ComplexPuiseux)
        (t₁ : Fin r₁ → PuiseuxOriginal.RV) (t₂ : Fin r₂ → PuiseuxOriginal.RV),
        (P.e ∘ (Fin.append (Sum.inl ∘ Fin.append c₁ c₂) (Sum.inr ∘ Fin.append t₁ t₂) ∘ idxEquiv) ∈
            ((rawMixedSpace (M := P.N) n₁ r₁).prod (rawMixedSpace (M := P.N) n₂ r₂)).preimage G_set) ↔
          ∃ ha : ComplexPairs.ambientMixedOfPuiseux P c₁ t₁ ∈ A.carrier,
            (F.map ⟨ComplexPairs.ambientMixedOfPuiseux P c₁ t₁, ha⟩).val =
              ComplexPairs.ambientMixedOfPuiseux P c₂ t₂ := by
      intro c₁ c₂ t₁ t₂
      rw [hidx_val]
      constructor
      · rintro ⟨hdom, a, ha1, ha2⟩
        have hdec : ((rawMixedSpace (M := P.N) n₁ r₁).prod (rawMixedSpace (M := P.N) n₂ r₂)).decode
            ⟨Sum.elim (mixedValues (ComplexPairs.ambientMixedOfPuiseux P c₁ t₁))
              (mixedValues (ComplexPairs.ambientMixedOfPuiseux P c₂ t₂)), hdom⟩ =
            (ComplexPairs.ambientMixedOfPuiseux P c₁ t₁, ComplexPairs.ambientMixedOfPuiseux P c₂ t₂) := by
          exact Prod.ext (decode_mixedValues _) (decode_mixedValues _)
        rw [hdec] at ha1 ha2
        have h1 : a.val = ComplexPairs.ambientMixedOfPuiseux P c₁ t₁ := ha1
        refine ⟨h1 ▸ a.property, ?_⟩
        have ha_eq : (⟨ComplexPairs.ambientMixedOfPuiseux P c₁ t₁, h1 ▸ a.property⟩ : A) = a :=
          Subtype.ext h1.symm
        rw [ha_eq]; exact ha2
      · rintro ⟨ha, hfa⟩
        have hdom : Sum.elim (mixedValues (ComplexPairs.ambientMixedOfPuiseux P c₁ t₁))
            (mixedValues (ComplexPairs.ambientMixedOfPuiseux P c₂ t₂)) ∈
            ((rawMixedSpace (M := P.N) n₁ r₁).prod (rawMixedSpace (M := P.N) n₂ r₂)).domain :=
          ⟨mixedValues_mem_domain _, mixedValues_mem_domain _⟩
        refine ⟨hdom, ⟨ComplexPairs.ambientMixedOfPuiseux P c₁ t₁, ha⟩, ?_, ?_⟩
        · exact (decode_mixedValues _).symm
        · exact hfa.trans (decode_mixedValues _).symm
    constructor
    · rintro ⟨ha, hfeq⟩
      have ⟨c₁, t₁, hvf₁, hrv₁, hmem₁⟩ := ha
      have hb : (fun s => x s ∘ Sum.inr) ∈ interpMixedSet P B.carrier :=
        hfeq ▸ ((ComplexPairs.interpMixedEquivTrace P B.carrier).symm _).property
      have ⟨c₂, t₂, hvf₂, hrv₂, hmem₂⟩ := hb
      refine ⟨Fin.append c₁ c₂, Fin.append t₁ t₂,
        (hren_vf c₁ c₂).mpr ⟨hvf₁, hvf₂⟩, (hren_rv t₁ t₂).mpr ⟨hrv₁, hrv₂⟩, ?_⟩
      refine (hmem_G c₁ c₂ t₁ t₂).mpr ⟨hmem₁, ?_⟩
      have htr1 := ComplexPairs.interpMixedEquivTrace_apply P ⟨fun s => x s ∘ Sum.inl, ha⟩ c₁ t₁ hvf₁ hrv₁
      have htr2 := ComplexPairs.interpMixedEquivTrace_apply P ⟨fun s => x s ∘ Sum.inr, hb⟩ c₂ t₂ hvf₂ hrv₂
      have heq_sub : ((ComplexPairs.interpMixedEquivTrace P B.carrier).symm
          ((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection F
            (ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩))) =
          ⟨fun s => x s ∘ Sum.inr, hb⟩ := Subtype.ext hfeq
      have happ := congrArg (ComplexPairs.interpMixedEquivTrace P B.carrier) heq_sub
      rw [Equiv.apply_symm_apply] at happ
      have hval := congrArg Subtype.val happ
      rw [htr2] at hval
      change (F.map ⟨(ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩).val, _⟩).val = _ at hval
      have hsub1 : (⟨(ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩).val,
          (ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩).property.1⟩ : A) =
          ⟨ComplexPairs.ambientMixedOfPuiseux P c₁ t₁, hmem₁⟩ := Subtype.ext htr1
      rwa [hsub1] at hval
    · rintro ⟨c, t, hvf, hrv, hmemG⟩
      let c₁ : Fin n₁ → ComplexPuiseux := c ∘ Fin.castAdd n₂
      let c₂ : Fin n₂ → ComplexPuiseux := c ∘ Fin.natAdd n₁
      let t₁ : Fin r₁ → PuiseuxOriginal.RV := t ∘ Fin.castAdd r₂
      let t₂ : Fin r₂ → PuiseuxOriginal.RV := t ∘ Fin.natAdd r₁
      have hc : Fin.append c₁ c₂ = c := Fin.append_castAdd_natAdd
      have ht : Fin.append t₁ t₂ = t := Fin.append_castAdd_natAdd
      rw [← hc] at hvf hmemG
      rw [← ht] at hrv hmemG
      obtain ⟨hvf₁, hvf₂⟩ := (hren_vf c₁ c₂).mp hvf
      obtain ⟨hrv₁, hrv₂⟩ := (hren_rv t₁ t₂).mp hrv
      obtain ⟨hmem₁, hfa⟩ := (hmem_G c₁ c₂ t₁ t₂).mp hmemG
      have ha : (fun s => x s ∘ Sum.inl) ∈ interpMixedSet P A.carrier := ⟨c₁, t₁, hvf₁, hrv₁, hmem₁⟩
      have hmem₂ : ComplexPairs.ambientMixedOfPuiseux P c₂ t₂ ∈ B.carrier :=
        hfa ▸ (F.map ⟨ComplexPairs.ambientMixedOfPuiseux P c₁ t₁, hmem₁⟩).property
      have hb : (fun s => x s ∘ Sum.inr) ∈ interpMixedSet P B.carrier := ⟨c₂, t₂, hvf₂, hrv₂, hmem₂⟩
      refine ⟨ha, ?_⟩
      have htr1 := ComplexPairs.interpMixedEquivTrace_apply P ⟨fun s => x s ∘ Sum.inl, ha⟩ c₁ t₁ hvf₁ hrv₁
      have htr2 := ComplexPairs.interpMixedEquivTrace_apply P ⟨fun s => x s ∘ Sum.inr, hb⟩ c₂ t₂ hvf₂ hrv₂
      have heq_tr : (ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection F
          (ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩) =
          ComplexPairs.interpMixedEquivTrace P B.carrier ⟨fun s => x s ∘ Sum.inr, hb⟩ := by
        apply Subtype.ext
        rw [htr2]
        change (F.map ⟨(ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩).val, _⟩).val = _
        have hsub1 : (⟨(ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩).val,
            (ComplexPairs.interpMixedEquivTrace P A.carrier ⟨fun s => x s ∘ Sum.inl, ha⟩).property.1⟩ : A) =
            ⟨ComplexPairs.ambientMixedOfPuiseux P c₁ t₁, hmem₁⟩ := Subtype.ext htr1
        rw [hsub1]
        exact hfa
      exact congrArg Subtype.val
        ((congrArg (ComplexPairs.interpMixedEquivTrace P B.carrier).symm heq_tr).trans
          ((ComplexPairs.interpMixedEquivTrace P B.carrier).symm_apply_apply _))

theorem complexBijection_to_realDefBij_id (P : PuiseuxAmbient) {n r : ℕ}
    (A : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n r)) :
    complexBijection_to_realDefBij P (GammaGroundBijection.id A) =
      ModelTransfer.MixedDefBij.refl realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (complexDefinable_to_realDefinable P A) := by
  apply ModelTransfer.MixedDefBij.ext
  intro x
  dsimp only [complexBijection_to_realDefBij, ModelTransfer.MixedDefBij.refl,
    Equiv.trans_apply, Equiv.refl_apply]
  have hid : ((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection
      (GammaGroundBijection.id A)) (ComplexPairs.interpMixedEquivTrace P A.carrier x) =
      ComplexPairs.interpMixedEquivTrace P A.carrier x :=
    Subtype.ext rfl
  exact (congrArg (ComplexPairs.interpMixedEquivTrace P A.carrier).symm hid).trans
    ((ComplexPairs.interpMixedEquivTrace P A.carrier).symm_apply_apply x)

theorem complexBijection_to_realDefBij_comp (P : PuiseuxAmbient) {n₁ r₁ n₂ r₂ n₃ r₃ : ℕ}
    {A : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n₁ r₁)}
    {B : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n₂ r₂)}
    {C : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n₃ r₃)}
    (F : GammaGroundBijection A B) (G : GammaGroundBijection B C) :
    complexBijection_to_realDefBij P (G.comp F) =
      (complexBijection_to_realDefBij P F).trans realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (complexBijection_to_realDefBij P G) := by
  apply ModelTransfer.MixedDefBij.ext
  intro x
  dsimp only [complexBijection_to_realDefBij, ModelTransfer.MixedDefBij.trans, Equiv.trans_apply]
  congr 1
  apply Subtype.ext
  have hmid : (ComplexPairs.interpMixedEquivTrace P B.carrier)
      ((ComplexPairs.interpMixedEquivTrace P B.carrier).symm
        (((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection F)
          ((ComplexPairs.interpMixedEquivTrace P A.carrier) x))) =
      ((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection F)
        ((ComplexPairs.interpMixedEquivTrace P A.carrier) x) :=
    (ComplexPairs.interpMixedEquivTrace P B.carrier).apply_symm_apply _
  exact congrArg (fun z : B => (G.map z).val)
    (Subtype.ext (congrArg Subtype.val hmid).symm)

/-- **Faithfulness at the morphism level**: two `ℂ((t))`-definable bijections `F, G : A ⟶ B`
that induce the same real definable bijection on `interpMixedSet P A.carrier → interpMixedSet P B.carrier`
are equal (by elementarity of `P.e : Carrier ↪ₑ[LRV] P.N`). -/
theorem complexBijection_to_realDefBij_injective (P : PuiseuxAmbient) {n₁ r₁ n₂ r₂ : ℕ}
    {A : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n₁ r₁)}
    {B : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ (rawMixedSpace (M := P.N) n₂ r₂)}
    {F G : GammaGroundBijection A B}
    (h : complexBijection_to_realDefBij P F = complexBijection_to_realDefBij P G) : F = G := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  let PG := MotivicMilnor.Section2.puiseuxPaperGround P
  have htrace : ∀ y : (ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).trace A.carrier,
      (F.map ⟨y.val, y.property.1⟩).val = (G.map ⟨y.val, y.property.1⟩).val := by
    intro y
    have hx := congrArg (fun m => m.equiv ((ComplexPairs.interpMixedEquivTrace P A.carrier).symm y)) h
    have happ := congrArg (ComplexPairs.interpMixedEquivTrace P B.carrier) hx
    dsimp only [complexBijection_to_realDefBij, Equiv.trans_apply] at happ
    have hL := (ComplexPairs.interpMixedEquivTrace P B.carrier).apply_symm_apply
      (((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection F)
        ((ComplexPairs.interpMixedEquivTrace P A.carrier)
          ((ComplexPairs.interpMixedEquivTrace P A.carrier).symm y)))
    have hR := (ComplexPairs.interpMixedEquivTrace P B.carrier).apply_symm_apply
      (((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection G)
        ((ComplexPairs.interpMixedEquivTrace P A.carrier)
          ((ComplexPairs.interpMixedEquivTrace P A.carrier).symm y)))
    have hA := (ComplexPairs.interpMixedEquivTrace P A.carrier).apply_symm_apply y
    have happ' : ((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection F) y =
        ((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfMixedBijection G) y := by
      have h1 := hL.symm.trans (happ.trans hR)
      rwa [hA] at h1
    exact congrArg (fun z : (ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).trace B.carrier => z.val) happ'
  -- Equalizer of `F` and `G` is `PG.S`-definable; if its complement in `A` were nonempty,
  -- elementarity of `P.e` would yield a `puC`-point where `F ≠ G`.
  have hEq_def : (PG.S : Set P.N).Definable LRV
      ((rawMixedSpace (M := P.N) n₁ r₁).preimage (F.map.equalizer G.map).carrier) :=
    MotivicMilnor.Section3.Trace.gammaGroundDefinable_to_real PG (F.map.equalizer G.map).definable
  have hA_def : (PG.S : Set P.N).Definable LRV
      ((rawMixedSpace (M := P.N) n₁ r₁).preimage A.carrier) :=
    MotivicMilnor.Section3.Trace.gammaGroundDefinable_to_real PG A.definable
  have hDiff_def : (PG.S : Set P.N).Definable LRV
      ((rawMixedSpace (M := P.N) n₁ r₁).preimage A.carrier \
        (rawMixedSpace (M := P.N) n₁ r₁).preimage (F.map.equalizer G.map).carrier) :=
    hA_def.sdiff hEq_def
  apply GammaGroundBijection.ext
  apply GammaGroundMap.ext
  intro a
  apply Subtype.ext
  by_contra hne
  have hDiff_fin : (PG.S : Set P.N).Definable LRV
      {w : Fin (n₁ + r₁) → P.N | w ∘ finSumFinEquiv ∈
        (rawMixedSpace (M := P.N) n₁ r₁).preimage A.carrier \
        (rawMixedSpace (M := P.N) n₁ r₁).preimage (F.map.equalizer G.map).carrier} :=
    hDiff_def.preimage_comp finSumFinEquiv
  have hne_fin : {w : Fin (n₁ + r₁) → P.N | w ∘ finSumFinEquiv ∈
        (rawMixedSpace (M := P.N) n₁ r₁).preimage A.carrier \
        (rawMixedSpace (M := P.N) n₁ r₁).preimage (F.map.equalizer G.map).carrier}.Nonempty := by
    refine ⟨mixedValues a.val ∘ finSumFinEquiv.symm, ?_⟩
    have hcomp : (mixedValues a.val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = mixedValues a.val := by
      funext u; simp
    rw [Set.mem_ofPred_eq, hcomp]
    refine ⟨⟨mixedValues_mem_domain a.val, by simpa only [decode_mixedValues] using a.property⟩, ?_⟩
    rintro ⟨_, a', ha', hfg⟩
    simp only [decode_mixedValues] at ha'
    have haa : a' = a := Subtype.ext ha'
    rw [haa] at hfg
    exact hne hfg
  obtain ⟨z, hz⟩ := ComplexPairs.exists_in_range_of_nonempty_definable P.e
    (ComplexPairs.puiseuxPaperGround_S_subset_range P) hDiff_fin hne_fin
  obtain ⟨⟨hdom, ha_mem⟩, hnot_eq⟩ := hz
  let p := (rawMixedSpace (M := P.N) n₁ r₁).decode ⟨(P.e ∘ z) ∘ finSumFinEquiv, hdom⟩
  have hp_mem : p ∈ A.carrier := ha_mem
  have hp_pts : p ∈ (ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).mixedPoints n₁ r₁ := by
    have hsub : ((ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N) = Set.range P.e :=
      KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range P
    have hmv : mixedValues p = (P.e ∘ z) ∘ finSumFinEquiv := mixedValues_decode _
    refine ⟨fun i => ?_, fun j => ?_⟩
    · change (p.1 i).val ∈ ((ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N)
      rw [hsub]
      exact ⟨z (finSumFinEquiv (.inl i)), (congrFun hmv (.inl i)).symm⟩
    · change (p.2 j).val ∈ ((ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).sub : Set P.N)
      rw [hsub]
      exact ⟨z (finSumFinEquiv (.inr j)), (congrFun hmv (.inr j)).symm⟩
  exact hnot_eq ⟨hdom, ⟨p, hp_mem⟩, rfl, htrace ⟨p, hp_mem, hp_pts⟩⟩

/-! #### Part 4C: VF-dimension doubling (`VF[k] → TVF[2k]`) -/

namespace ComplexPairs

open MotivicMilnor.Section2 MotivicMilnor.Section3

/-- A multivariate polynomial over a field `K` that vanishes on a Cartesian product of infinite
sets `∏ᵢ Sᵢ` is identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_zero_on_pi_infinite {K : Type*} [Field K] :
    ∀ {m : ℕ} (S : Fin m → Set K) (_ : ∀ i, (S i).Infinite) (q : MvPolynomial (Fin m) K),
      (∀ x ∈ Set.pi Set.univ S, MvPolynomial.eval x q = 0) → q = 0
  | 0, _, _, q, h => by
    have h0 := h Fin.elim0 (fun i => i.elim0)
    rw [MvPolynomial.eval_eq'] at h0
    ext d
    have hd : d = 0 := by ext i; exact i.elim0
    subst hd
    change q.coeff 0 = 0
    by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ q.support
    · have hsupp : q.support = {0} := by
        ext e
        simp only [Finset.mem_singleton]
        exact ⟨fun _ => by ext i; exact i.elim0, fun he => he ▸ hmem⟩
      rw [hsupp, Finset.sum_singleton] at h0
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h0
    · exact MvPolynomial.notMem_support_iff.mp hmem
  | m + 1, S, hS, q, h => by
    let P : Polynomial (MvPolynomial (Fin m) K) := MvPolynomial.finSuccEquiv K m q
    have hP0 : P = 0 := by
      apply Polynomial.ext
      intro d
      rw [Polynomial.coeff_zero]
      apply mvPolynomial_eq_zero_of_eval_zero_on_pi_infinite (fun i => S i.succ) (fun i => hS i.succ)
      intro y hy
      let u : Polynomial K := P.map (MvPolynomial.eval y)
      have hu_roots : ∀ a ∈ S 0, u.eval a = 0 := fun a ha => by
        change Polynomial.eval a (Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv K m q)) = 0
        rw [← MvPolynomial.eval_eq_eval_mv_eval']
        apply h (Fin.cons a y)
        intro i _
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using ha
        · simpa only [Fin.cons_succ] using hy j (Set.mem_univ j)
      have hu0 : u = 0 := by
        by_contra hne
        have hsub : S 0 ⊆ (u.roots.toFinset : Set K) := by
          intro a ha
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hne).mpr (hu_roots a ha)))
        exact (hS 0) ((u.roots.toFinset.finite_toSet).subset hsub)
      have hcd := congrArg (fun r : Polynomial K => r.coeff d) hu0
      simpa only [u, Polynomial.coeff_map, Polynomial.coeff_zero] using hcd
    exact (MvPolynomial.finSuccEquiv K m).injective (hP0.trans (map_zero _).symm)

/-- A nonempty open subset (equivalently nonempty interior) in `Fin m → RealPuiseux` with the
order topology contains an open box `∏ᵢ (lᵢ, uᵢ)` with `lᵢ < uᵢ`. -/
theorem exists_open_box_of_interior_nonempty {m : ℕ} {U : Set (Fin m → RealPuiseux)}
    (hne : letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
      (interior U).Nonempty) :
    ∃ (l u : Fin m → RealPuiseux), (∀ i, l i < u i) ∧
      Set.pi Set.univ (fun i => Set.Ioo (l i) (u i)) ⊆ U := by
  letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
  haveI : OrderTopology RealPuiseux := ⟨rfl⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hnhds : U ∈ nhds x₀ := mem_interior_iff_mem_nhds.mp hx₀
  rw [nhds_pi] at hnhds
  obtain ⟨I, _, t, ht, hpi⟩ := Filter.mem_pi.mp hnhds
  have hbox : ∀ i : Fin m, ∃ lu : RealPuiseux × RealPuiseux,
      lu.1 < lu.2 ∧ (i ∈ I → Set.Ioo lu.1 lu.2 ⊆ t i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨l, u, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht i)
      exact ⟨(l, u), hmem.1.trans hmem.2, fun _ => hsub⟩
    · exact ⟨(0, 1), zero_lt_one, fun h => (hi h).elim⟩
  refine ⟨fun i => (Classical.choose (hbox i)).1, fun i => (Classical.choose (hbox i)).2,
    fun i => (Classical.choose_spec (hbox i)).1, ?_⟩
  intro x hx
  apply hpi
  intro i hi
  exact (Classical.choose_spec (hbox i)).2 hi (hx i (Set.mem_univ i))

/-- Every element of `vfParameterField ((puiseuxPaperGround P).S : Set P.N)` lies in
`ambientComplexPuiseuxSubfield P`. -/
theorem vfParameterField_puiseuxPaperGround_le_complexPuiseux (P : PuiseuxAmbient) :
    vfParameterField ((puiseuxPaperGround P).S : Set P.N) ≤ ambientComplexPuiseuxSubfield P := by
  apply Subfield.closure_le.mpr
  intro x hx
  have hmem : x ∈ (puiseuxPaperGround P).field :=
    ((puiseuxPaperGround P).B₀.mem_iff x).mpr hx
  exact ambientComplexLaurentSubfield_le_complexPuiseux P hmem

/-- Ring homomorphism pulling back elements of `vfParameterField ((puiseuxPaperGround P).S : Set P.N)`
into `ComplexPuiseux` along `ambientComplexPuiseuxHom P`. -/
def paramFieldToComplexPuiseux (P : PuiseuxAmbient) :
    vfParameterField ((puiseuxPaperGround P).S : Set P.N) →+* ComplexPuiseux :=
  let hle := vfParameterField_puiseuxPaperGround_le_complexPuiseux P
  { toFun := fun a => Classical.choose (hle a.property)
    map_one' := by
      apply (ambientComplexPuiseuxHom P).injective
      rw [Classical.choose_spec (hle (1 : vfParameterField _).property), map_one]
      rfl
    map_mul' := fun a b => by
      apply (ambientComplexPuiseuxHom P).injective
      rw [Classical.choose_spec (hle (a * b).property), map_mul,
        Classical.choose_spec (hle a.property), Classical.choose_spec (hle b.property)]
      rfl
    map_zero' := by
      apply (ambientComplexPuiseuxHom P).injective
      rw [Classical.choose_spec (hle (0 : vfParameterField _).property), map_zero]
      rfl
    map_add' := fun a b => by
      apply (ambientComplexPuiseuxHom P).injective
      rw [Classical.choose_spec (hle (a + b).property), map_add,
        Classical.choose_spec (hle a.property), Classical.choose_spec (hle b.property)]
      rfl }

theorem ambientComplexPuiseuxHom_paramFieldToComplexPuiseux (P : PuiseuxAmbient)
    (a : vfParameterField ((puiseuxPaperGround P).S : Set P.N)) :
    ambientComplexPuiseuxHom P (paramFieldToComplexPuiseux P a) = a.val :=
  Classical.choose_spec (vfParameterField_puiseuxPaperGround_le_complexPuiseux P a.property)

theorem paramFieldToComplexPuiseux_injective (P : PuiseuxAmbient) :
    Function.Injective (paramFieldToComplexPuiseux P) := by
  intro a b h
  apply Subtype.ext
  rw [← ambientComplexPuiseuxHom_paramFieldToComplexPuiseux P a,
    ← ambientComplexPuiseuxHom_paramFieldToComplexPuiseux P b, h]

/-- If `A : GammaGroundVFObject (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ k`, then for
every `(k + 1)`-coordinate selection `v : Fin (k + 1) → Fin n`, there exist nonzero polynomials
`p_C, p̄_C ∈ MvPolynomial (Fin (k + 1)) ComplexPuiseux` vanishing on `c ∘ v` and
`puiseuxConj ∘ c ∘ v` for every `puC`-point `(c, t)` of `A`. -/
theorem exists_complex_and_conj_poly_vanishing (P : PuiseuxAmbient) {k : ℕ} :
    letI := (puiseuxPaperGround P).valued
    ∀ (A : GammaGroundVFObject (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ k)
      (v : Fin (k + 1) → Fin A.vfArity),
      (∃ p : MvPolynomial (Fin (k + 1)) ComplexPuiseux, p ≠ 0 ∧
        ∀ (c : Fin A.vfArity → ComplexPuiseux) (t : Fin A.rvArity → PuiseuxOriginal.RV),
          ambientMixedOfPuiseux P c t ∈ A.domain.carrier → MvPolynomial.eval (c ∘ v) p = 0) ∧
      (∃ q : MvPolynomial (Fin (k + 1)) ComplexPuiseux, q ≠ 0 ∧
        ∀ (c : Fin A.vfArity → ComplexPuiseux) (t : Fin A.rvArity → PuiseuxOriginal.RV),
          ambientMixedOfPuiseux P c t ∈ A.domain.carrier →
            MvPolynomial.eval (fun i => puiseuxConj (c (v i))) q = 0) := by
  let PG := puiseuxPaperGround P
  letI := PG.valued
  intro A v
  let A_real : DefSet (rawMixedSpace (M := P.N) A.vfArity A.rvArity) (PG.S : Set P.N) :=
    ⟨A.domain.carrier, Trace.gammaGroundDefinable_to_real PG A.domain.definable⟩
  have hdim : vfDim (rawRVSpace 1) A_real ≤ k :=
    (vfDimension_le_iff_companion PG.hc PG.hs PG.hsmall PG.hv A_real k).mp A.dimension
  have hlt : vfDim (rawRVSpace 1) A_real < k + 1 := Nat.lt_succ_of_le hdim
  obtain ⟨p₀, hp₀, hp₀_eval⟩ := exists_polynomial_vanishing_on_selection PG.hs PG.hsmall A_real v
    (selection_dependent_of_arity_gt_vfDim PG.hc (rawRVSpace 1) (rawRVSpace_rvCoded 1) A_real v hlt)
  let p : MvPolynomial (Fin (k + 1)) ComplexPuiseux := p₀.map (paramFieldToComplexPuiseux P)
  have hp_ne : p ≠ 0 := by
    intro h0
    exact hp₀ (MvPolynomial.map_injective (paramFieldToComplexPuiseux P)
      (paramFieldToComplexPuiseux_injective P) (h0.trans (map_zero _).symm))
  have hp_eval : ∀ (c : Fin A.vfArity → ComplexPuiseux) (t : Fin A.rvArity → PuiseuxOriginal.RV),
      ambientMixedOfPuiseux P c t ∈ A.domain.carrier → MvPolynomial.eval (c ∘ v) p = 0 := by
    intro c t hmem
    apply (ambientComplexPuiseuxHom P).injective
    rw [map_zero]
    change ambientComplexPuiseuxHom P (MvPolynomial.eval₂ (RingHom.id ComplexPuiseux) (c ∘ v) p) = 0
    rw [MvPolynomial.hom_eval₂, RingHom.comp_id, MvPolynomial.eval₂_map]
    have hcomp : (ambientComplexPuiseuxHom P).comp (paramFieldToComplexPuiseux P) =
        (vfParameterField (PG.S : Set P.N)).subtype := by
      ext a; exact ambientComplexPuiseuxHom_paramFieldToComplexPuiseux P a
    rw [hcomp]
    exact hp₀_eval ⟨ambientMixedOfPuiseux P c t, hmem⟩
  let q : MvPolynomial (Fin (k + 1)) ComplexPuiseux := p.map puiseuxConj.toRingHom
  have hq_ne : q ≠ 0 := by
    intro h0
    exact hp_ne (MvPolynomial.map_injective puiseuxConj.toRingHom puiseuxConj.injective
      (h0.trans (map_zero _).symm))
  have hq_eval : ∀ (c : Fin A.vfArity → ComplexPuiseux) (t : Fin A.rvArity → PuiseuxOriginal.RV),
      ambientMixedOfPuiseux P c t ∈ A.domain.carrier →
        MvPolynomial.eval (fun i => puiseuxConj (c (v i))) q = 0 := by
    intro c t hmem
    change MvPolynomial.eval (puiseuxConj.toRingHom ∘ (c ∘ v)) (p.map puiseuxConj.toRingHom) = 0
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ puiseuxConj.toRingHom
      (fun i => puiseuxConj.toRingHom ((c ∘ v) i)) p = 0
    have h := MvPolynomial.hom_eval₂ p (RingHom.id ComplexPuiseux) puiseuxConj.toRingHom (c ∘ v)
    rw [RingHom.comp_id] at h
    rw [← h]
    change puiseuxConj.toRingHom (MvPolynomial.eval (c ∘ v) p) = 0
    rw [hp_eval c t hmem, map_zero]
  exact ⟨⟨p, hp_ne, hp_eval⟩, ⟨q, hq_ne, hq_eval⟩⟩

set_option backward.isDefEq.respectTransparency true in
/-- Matroid rank bound in an abstract field extension `L / K` (with `I_K^2 = -1`, `2 ≠ 0`):
if `x ∘ e'` is algebraically independent over `K` while every `(k + 1)`-subset of
`z_i = x_{2i} + I_K x_{2i+1}` and every `(k + 1)`-subset of `w_i = x_{2i} - I_K x_{2i+1}`
is algebraically dependent over `K`, then `m ≤ 2 * k`. -/
theorem matroid_pair_rank_bound {K L : Type} [Field K] [Field L] [Algebra K L]
    (I_K : K) (hI2 : I_K * I_K = -1) (h2K : (2 : K) ≠ 0)
    {n m k : ℕ} (e' : Fin m ↪ Fin (2 * n)) (x : Fin (2 * n) → L)
    (hind_x : AlgebraicIndependent K (x ∘ e'))
    (hz_dep : ∀ v : Fin (k + 1) → Fin n,
      ¬ AlgebraicIndependent K (fun i => x ⟨2 * (v i).val, by omega⟩ +
          algebraMap K L I_K * x ⟨2 * (v i).val + 1, by omega⟩))
    (hw_dep : ∀ v : Fin (k + 1) → Fin n,
      ¬ AlgebraicIndependent K (fun i => x ⟨2 * (v i).val, by omega⟩ -
          algebraMap K L I_K * x ⟨2 * (v i).val + 1, by omega⟩)) :
    m ≤ 2 * k := by
  let I_L : L := algebraMap K L I_K
  let z : Fin n → L := fun i => x ⟨2 * i.val, by omega⟩ + I_L * x ⟨2 * i.val + 1, by omega⟩
  let w : Fin n → L := fun i => x ⟨2 * i.val, by omega⟩ - I_L * x ⟨2 * i.val + 1, by omega⟩
  let N := AlgebraicIndependent.matroid K L
  obtain ⟨Bz, hBz⟩ := N.exists_isBasis (Set.range z) (Set.subset_univ _)
  obtain ⟨Bw, hBw⟩ := N.exists_isBasis (Set.range w) (Set.subset_univ _)
  have hBz_fin : Bz.Finite := (Set.finite_range z).subset hBz.subset
  have hBw_fin : Bw.Finite := (Set.finite_range w).subset hBw.subset
  have hBz_card : Cardinal.mk Bz ≤ (k : Cardinal) := by
    by_contra hgt_z
    letI : Fintype Bz := hBz_fin.fintype
    rw [Cardinal.mk_fintype] at hgt_z
    have hlt' : k < Fintype.card Bz := by exact_mod_cast lt_of_not_ge hgt_z
    let f : Fin (k + 1) ↪ Bz :=
      (Fin.castLEEmb (Nat.succ_le_of_lt hlt')).trans (Fintype.equivFin Bz).symm.toEmbedding
    let v : Fin (k + 1) → Fin n := fun i => Classical.choose (hBz.subset (f i).property)
    have hv : ∀ i, z (v i) = (f i).val := fun i => Classical.choose_spec (hBz.subset (f i).property)
    have hzv_ind : AlgebraicIndependent K (z ∘ v) := by
      have h1 : AlgebraicIndependent K (fun b : Bz => b.val) :=
        AlgebraicIndependent.matroid_indep_iff.mp hBz.indep
      have hcomp : z ∘ v = (fun b : Bz => b.val) ∘ f := funext hv
      rw [hcomp]
      exact h1.comp f f.injective
    exact hz_dep v hzv_ind
  have hBw_card : Cardinal.mk Bw ≤ (k : Cardinal) := by
    by_contra hgt_w
    letI : Fintype Bw := hBw_fin.fintype
    rw [Cardinal.mk_fintype] at hgt_w
    have hlt' : k < Fintype.card Bw := by exact_mod_cast lt_of_not_ge hgt_w
    let f : Fin (k + 1) ↪ Bw :=
      (Fin.castLEEmb (Nat.succ_le_of_lt hlt')).trans (Fintype.equivFin Bw).symm.toEmbedding
    let v : Fin (k + 1) → Fin n := fun i => Classical.choose (hBw.subset (f i).property)
    have hv : ∀ i, w (v i) = (f i).val := fun i => Classical.choose_spec (hBw.subset (f i).property)
    have hwv_ind : AlgebraicIndependent K (w ∘ v) := by
      have h1 : AlgebraicIndependent K (fun b : Bw => b.val) :=
        AlgebraicIndependent.matroid_indep_iff.mp hBw.indep
      have hcomp : w ∘ v = (fun b : Bw => b.val) ∘ f := funext hv
      rw [hcomp]
      exact h1.comp f f.injective
    exact hw_dep v hwv_ind
  let Cl : Subalgebra K L :=
    (Subalgebra.algebraicClosure (Algebra.adjoin K (Bz ∪ Bw)) L).restrictScalars K
  have hCl_eq : (Cl : Set L) = N.closure (Bz ∪ Bw) :=
    (AlgebraicIndependent.matroid_closure_eq (R := K) (A := L)).symm
  have hz_cl : ∀ i : Fin n, z i ∈ Cl := fun i => by
    rw [← SetLike.mem_coe, hCl_eq]
    exact N.closure_subset_closure Set.subset_union_left (hBz.subset_closure (Set.mem_range_self i))
  have hw_cl : ∀ i : Fin n, w i ∈ Cl := fun i => by
    rw [← SetLike.mem_coe, hCl_eq]
    exact N.closure_subset_closure Set.subset_union_right (hBw.subset_closure (Set.mem_range_self i))
  have hI2L : I_L * I_L = -1 := by
    change algebraMap K L I_K * algebraMap K L I_K = -1
    rw [← map_mul, hI2, map_neg, map_one]
  have h2L_inv : algebraMap K L (2⁻¹ : K) * 2 = 1 := by
    rw [← map_ofNat (algebraMap K L) 2, ← map_mul, inv_mul_cancel₀ h2K, map_one]
  have hx_cl : ∀ j : Fin (2 * n), x j ∈ N.closure (Bz ∪ Bw) := by
    intro j
    rw [← hCl_eq]
    let i : Fin n := ⟨j.val / 2, by omega⟩
    by_cases hpar : j.val % 2 = 0
    · have hj : j = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hj]
      have hre_eq : x ⟨2 * i.val, by omega⟩ =
          algebraMap K L (2⁻¹ : K) * (z i + w i) := by
        calc x ⟨2 * i.val, by omega⟩
          _ = (algebraMap K L (2⁻¹ : K) * 2) * x ⟨2 * i.val, by omega⟩ := by rw [h2L_inv, one_mul]
          _ = algebraMap K L (2⁻¹ : K) * (x ⟨2 * i.val, by omega⟩ + I_L * x ⟨2 * i.val + 1, by omega⟩ +
                (x ⟨2 * i.val, by omega⟩ - I_L * x ⟨2 * i.val + 1, by omega⟩)) := by ring
      rw [hre_eq]
      exact Cl.mul_mem (Cl.algebraMap_mem _) (Cl.add_mem (hz_cl i) (hw_cl i))
    · have hj : j = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hj]
      have him_eq : x ⟨2 * i.val + 1, by omega⟩ =
          algebraMap K L (-(2⁻¹ * I_K)) * (z i - w i) := by
        rw [map_neg, map_mul]
        change x ⟨2 * i.val + 1, by omega⟩ = -(algebraMap K L (2⁻¹ : K) * I_L) * _
        calc x ⟨2 * i.val + 1, by omega⟩
          _ = (algebraMap K L (2⁻¹ : K) * 2) * (-(I_L * I_L)) * x ⟨2 * i.val + 1, by omega⟩ := by
            rw [h2L_inv, hI2L, neg_neg, one_mul, one_mul]
          _ = -(algebraMap K L (2⁻¹ : K) * I_L) *
                (x ⟨2 * i.val, by omega⟩ + I_L * x ⟨2 * i.val + 1, by omega⟩ -
                  (x ⟨2 * i.val, by omega⟩ - I_L * x ⟨2 * i.val + 1, by omega⟩)) := by ring
      rw [him_eq]
      exact Cl.mul_mem (Cl.algebraMap_mem _) (Cl.sub_mem (hz_cl i) (hw_cl i))
  obtain ⟨B₀, hB₀⟩ := N.exists_isBasis (Bz ∪ Bw) (Set.subset_univ _)
  have hX_ind : N.Indep (Set.range (x ∘ e')) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    let e_range : Fin m ≃ Set.range (x ∘ e') :=
      Equiv.ofBijective (fun i => ⟨(x ∘ e') i, Set.mem_range_self i⟩)
        ⟨fun i j h => hind_x.injective (congrArg Subtype.val h),
         fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
    have hcomp : ((↑) : Set.range (x ∘ e') → L) = (x ∘ e') ∘ e_range.symm := by
      funext y
      exact (congrArg Subtype.val (e_range.apply_symm_apply y)).symm
    change AlgebraicIndependent K ((↑) : Set.range (x ∘ e') → L)
    rw [hcomp]
    exact hind_x.comp e_range.symm e_range.symm.injective
  have hX_sub : Set.range (x ∘ e') ⊆ N.closure (Bz ∪ Bw) := by
    rintro _ ⟨i, rfl⟩; exact hx_cl (e' i)
  obtain ⟨B₁, hB₁, hX_B₁⟩ := hX_ind.subset_isBasis_of_subset hX_sub (Set.subset_univ _)
  have hcard_eq : Cardinal.mk B₁ = Cardinal.mk B₀ :=
    hB₁.cardinalMk_eq hB₀.isBasis_closure_right
  have hcard_X : Cardinal.mk (Set.range (x ∘ e')) = (m : Cardinal) := by
    rw [Cardinal.mk_range_eq _ hind_x.injective, Cardinal.mk_fin]
  have hcard_bound : (m : Cardinal) ≤ ((2 * k : ℕ) : Cardinal) := by
    calc (m : Cardinal)
      _ = Cardinal.mk (Set.range (x ∘ e')) := hcard_X.symm
      _ ≤ Cardinal.mk B₁ := Cardinal.mk_le_mk_of_subset hX_B₁
      _ = Cardinal.mk B₀ := hcard_eq
      _ ≤ Cardinal.mk (Bz ∪ Bw : Set _) := Cardinal.mk_le_mk_of_subset hB₀.subset
      _ ≤ Cardinal.mk Bz + Cardinal.mk Bw := Cardinal.mk_union_le Bz Bw
      _ ≤ (k : Cardinal) + (k : Cardinal) := add_le_add hBz_card hBw_card
      _ = ((2 * k : ℕ) : Cardinal) := by push_cast; ring
  exact_mod_cast hcard_bound

set_option backward.isDefEq.respectTransparency true in
/-- Purely algebraic transcendence-degree bound over an arbitrary field `K` with a square root
`I_K` of `-1` and `2 ≠ 0`: if a prime ideal `𝔓 ⊆ K[x₀, …, x_{2n-1}]` contains no nonzero
polynomial in the `m` coordinates selected by `e'`, while every `(k + 1)`-subset of
`z_i = x_{2i} + I_K x_{2i+1}` and every `(k + 1)`-subset of `w_i = x_{2i} - I_K x_{2i+1}`
satisfies a nonzero polynomial relation modulo `𝔓`, then `m ≤ 2 * k`. -/
theorem complex_pair_trdeg_bound {K : Type} [Field K]
    (I_K : K) (hI2 : I_K * I_K = -1) (h2K : (2 : K) ≠ 0)
    {n m k : ℕ} (e' : Fin m ↪ Fin (2 * n))
    (𝔓 : Ideal (MvPolynomial (Fin (2 * n)) K)) [𝔓.IsPrime]
    (hP_disj : Disjoint (𝔓 : Set (MvPolynomial (Fin (2 * n)) K))
      (((nonZeroDivisors (MvPolynomial (Fin m) K)).map (MvPolynomial.rename e').toMonoidHom) : Set _))
    (hz : ∀ v : Fin (k + 1) → Fin n, ∃ p : MvPolynomial (Fin (k + 1)) K, p ≠ 0 ∧
      MvPolynomial.bind₁ (fun i => MvPolynomial.X ⟨2 * (v i).val, by omega⟩ +
        MvPolynomial.C I_K * MvPolynomial.X ⟨2 * (v i).val + 1, by omega⟩) p ∈ 𝔓)
    (hw : ∀ v : Fin (k + 1) → Fin n, ∃ q : MvPolynomial (Fin (k + 1)) K, q ≠ 0 ∧
      MvPolynomial.bind₁ (fun i => MvPolynomial.X ⟨2 * (v i).val, by omega⟩ -
        MvPolynomial.C I_K * MvPolynomial.X ⟨2 * (v i).val + 1, by omega⟩) q ∈ 𝔓) :
    m ≤ 2 * k := by
  let R := MvPolynomial (Fin (2 * n)) K
  let L := FractionRing (R ⧸ 𝔓)
  let φ : R →ₐ[K] L :=
    (IsScalarTower.toAlgHom K (R ⧸ 𝔓) L).comp (Ideal.Quotient.mkₐ K 𝔓)
  let x : Fin (2 * n) → L := fun j => φ (MvPolynomial.X j)
  have hφ_aeval : ∀ r : R, φ r = MvPolynomial.aeval x r := fun r => by
    have h : φ = MvPolynomial.aeval x := by
      apply MvPolynomial.algHom_ext; intro j
      rw [MvPolynomial.aeval_X]
    exact congrFun (congrArg DFunLike.coe h) r
  have hind_x : AlgebraicIndependent K (x ∘ e') := by
    rw [algebraicIndependent_iff]
    intro q hq
    by_contra hq_ne
    have hren : MvPolynomial.aeval (x ∘ e') q = φ (MvPolynomial.rename e' q) := by
      rw [hφ_aeval, MvPolynomial.aeval_rename]
    rw [hren] at hq
    have hmk : Ideal.Quotient.mk 𝔓 (MvPolynomial.rename e' q) = 0 := by
      apply IsFractionRing.injective (R ⧸ 𝔓) L
      simpa only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
        map_zero] using hq
    have hmemP : MvPolynomial.rename e' q ∈ 𝔓 := Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hmemM : MvPolynomial.rename e' q ∈
        (((nonZeroDivisors (MvPolynomial (Fin m) K)).map (MvPolynomial.rename e').toMonoidHom) : Set R) :=
      ⟨q, mem_nonZeroDivisors_of_ne_zero hq_ne, rfl⟩
    exact Set.disjoint_left.mp hP_disj hmemP hmemM
  have hφC : φ (MvPolynomial.C I_K) = algebraMap K L I_K := AlgHom.commutes φ I_K
  let Z_poly : Fin n → R := fun i =>
    MvPolynomial.X ⟨2 * i.val, by omega⟩ + MvPolynomial.C I_K * MvPolynomial.X ⟨2 * i.val + 1, by omega⟩
  let W_poly : Fin n → R := fun i =>
    MvPolynomial.X ⟨2 * i.val, by omega⟩ - MvPolynomial.C I_K * MvPolynomial.X ⟨2 * i.val + 1, by omega⟩
  apply matroid_pair_rank_bound (L := L) I_K hI2 h2K e' x hind_x
  · intro v hind
    obtain ⟨p, hp_ne, hbind_P⟩ := hz v
    change MvPolynomial.bind₁ (Z_poly ∘ v) p ∈ 𝔓 at hbind_P
    have hzero : MvPolynomial.aeval (fun i => x ⟨2 * (v i).val, by omega⟩ +
        algebraMap K L I_K * x ⟨2 * (v i).val + 1, by omega⟩) p = 0 := by
      have hcomp : MvPolynomial.aeval (fun i => x ⟨2 * (v i).val, by omega⟩ +
          algebraMap K L I_K * x ⟨2 * (v i).val + 1, by omega⟩) =
          φ.comp (MvPolynomial.bind₁ (Z_poly ∘ v)) := by
        apply MvPolynomial.algHom_ext; intro i
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.bind₁_X_right]
        simp only [Function.comp_apply, Z_poly, map_add, map_mul, x, hφC]
      rw [congrFun (congrArg DFunLike.coe hcomp) p]
      change algebraMap (R ⧸ 𝔓) L (Ideal.Quotient.mk 𝔓 (MvPolynomial.bind₁ (Z_poly ∘ v) p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hbind_P, map_zero]
    exact hp_ne (hind.eq_zero_of_aeval_eq_zero p hzero)
  · intro v hind
    obtain ⟨q, hq_ne, hbind_P⟩ := hw v
    change MvPolynomial.bind₁ (W_poly ∘ v) q ∈ 𝔓 at hbind_P
    have hzero : MvPolynomial.aeval (fun i => x ⟨2 * (v i).val, by omega⟩ -
        algebraMap K L I_K * x ⟨2 * (v i).val + 1, by omega⟩) q = 0 := by
      have hcomp : MvPolynomial.aeval (fun i => x ⟨2 * (v i).val, by omega⟩ -
          algebraMap K L I_K * x ⟨2 * (v i).val + 1, by omega⟩) =
          φ.comp (MvPolynomial.bind₁ (W_poly ∘ v)) := by
        apply MvPolynomial.algHom_ext; intro i
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.bind₁_X_right]
        simp only [Function.comp_apply, W_poly, map_sub, map_mul, x, hφC]
      rw [congrFun (congrArg DFunLike.coe hcomp) q]
      change algebraMap (R ⧸ 𝔓) L (Ideal.Quotient.mk 𝔓 (MvPolynomial.bind₁ (W_poly ∘ v) q)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hbind_P, map_zero]
    exact hq_ne (hind.eq_zero_of_aeval_eq_zero q hzero)

end ComplexPairs

/-- **§4.2.2 (VF-dimension doubling `VF[k] → TVF[2k]`)**: If `A` is an object of `VF[k]` over
`S = ℂ((t))` in `puiseuxPaperGround P`, then its real-pair interpretation `interpMixedSet P
A.domain.carrier` has VF-dimension at most `2 * k` in `ℝ⟨⟨t⟩⟩` (with the order topology
`Preorder.topology RealPuiseux`).

This justifies the degree doubling required to send `VF[k]` into `TVF[2k]` under `puC ≅ puR²`. -/
theorem complexVF_interp_vfDimension_le_two_mul (P : PuiseuxAmbient) {k : ℕ} :
    letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
    ∀ (A : GammaGroundVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
        (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ k),
      letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
      GeneralizedEuler.Section2.vfDimension
        (GeneralizedEuler.Section2.mixedTuple '' interpMixedSet P A.domain.carrier) ≤ 2 * k := by
  letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
  intro A
  letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
  let n := A.vfArity
  let D := GeneralizedEuler.Section2.mixedTuple '' interpMixedSet P A.domain.carrier
  -- Unfold `vfDimension` via `Finset.sup_le`: no `y`-fiber has a nonempty-interior projection
  -- of dimension `m > 2 * k`.
  change ((Finset.range (2 * n + 1)).filter
    (fun m => ∃ y, GeneralizedEuler.Section2.HasInteriorProjection (k := m)
      (GeneralizedEuler.Section2.sortedFiber D y))).sup id ≤ 2 * k
  apply Finset.sup_le
  intro m hm
  obtain ⟨_, y, e', he'_int⟩ := Finset.mem_filter.mp hm
  -- Extract an open box `∏ᵢ (lᵢ, uᵢ)` inside `coordinateProjection e' '' sortedFiber D y`.
  obtain ⟨l, u, hlu, hbox⟩ := ComplexPairs.exists_open_box_of_interior_nonempty he'_int
  -- Embed `Prod.fst '' D ⊆ RealPuiseux^{2n}` into `ComplexPuiseux^{2n}` via `realPuiseuxToComplexPuiseux`.
  let E_set : Set (Fin (2 * n) → ComplexPuiseux) :=
    (fun a : Fin (2 * n) → RealPuiseux => realPuiseuxToComplexPuiseux ∘ a) '' (Prod.fst '' D)
  let J : Ideal (MvPolynomial (Fin (2 * n)) ComplexPuiseux) :=
    MvPolynomial.vanishingIdeal ComplexPuiseux E_set
  let M_sub : Submonoid (MvPolynomial (Fin (2 * n)) ComplexPuiseux) :=
    (nonZeroDivisors (MvPolynomial (Fin m) ComplexPuiseux)).map (MvPolynomial.rename e').toMonoidHom
  -- `J` is disjoint from `M_sub` because no nonzero polynomial vanishes on the infinite product box.
  have hdisj : Disjoint (J : Set (MvPolynomial (Fin (2 * n)) ComplexPuiseux))
      (M_sub : Set (MvPolynomial (Fin (2 * n)) ComplexPuiseux)) := by
    rw [Set.disjoint_left]
    rintro _ hJ ⟨q, hq_nzd, rfl⟩
    have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq_nzd
    have hq_zero : ∀ w ∈ Set.pi Set.univ (fun i => realPuiseuxToComplexPuiseux '' Set.Ioo (l i) (u i)),
        MvPolynomial.eval w q = 0 := by
      intro w hw
      have hw' : ∀ i : Fin m, ∃ a ∈ Set.Ioo (l i) (u i), realPuiseuxToComplexPuiseux a = w i :=
        fun i => hw i (Set.mem_univ i)
      let b : Fin m → RealPuiseux := fun i => Classical.choose (hw' i)
      have hb_mem : b ∈ Set.pi Set.univ (fun i => Set.Ioo (l i) (u i)) :=
        fun i _ => (Classical.choose_spec (hw' i)).1
      have hb_eq : realPuiseuxToComplexPuiseux ∘ b = w :=
        funext fun i => (Classical.choose_spec (hw' i)).2
      obtain ⟨a, ha_fib, ha_proj⟩ := hbox hb_mem
      have ha_E : realPuiseuxToComplexPuiseux ∘ a ∈ E_set :=
        ⟨a, ⟨(a, y), ha_fib, rfl⟩, rfl⟩
      have hvan := (MvPolynomial.mem_vanishingIdeal_iff.mp hJ) (realPuiseuxToComplexPuiseux ∘ a) ha_E
      change MvPolynomial.eval (realPuiseuxToComplexPuiseux ∘ a) (MvPolynomial.rename e' q) = 0 at hvan
      rw [MvPolynomial.eval_rename] at hvan
      have hcomp : (realPuiseuxToComplexPuiseux ∘ a) ∘ e' = w := by
        rw [← hb_eq]; funext i; exact congrArg realPuiseuxToComplexPuiseux (congrFun ha_proj i)
      rwa [hcomp] at hvan
    have hinf : ∀ i : Fin m, (realPuiseuxToComplexPuiseux '' Set.Ioo (l i) (u i)).Infinite :=
      fun i => (Set.Ioo_infinite (hlu i)).image
        (fun a _ b _ h => realPuiseuxToComplexPuiseux.injective h)
    exact hq_ne (ComplexPairs.mvPolynomial_eq_zero_of_eval_zero_on_pi_infinite _ hinf q hq_zero)
  -- Pick a prime ideal `𝔓 ≥ J` disjoint from `M_sub` and apply `complex_pair_trdeg_bound`.
  obtain ⟨𝔓, hP_prime, hJP, hP_disj⟩ := Ideal.exists_le_prime_disjoint J M_sub hdisj
  letI : 𝔓.IsPrime := hP_prime
  have heval_bind : ∀ (f : Fin (k + 1) → MvPolynomial (Fin (2 * n)) ComplexPuiseux)
      (y : Fin (2 * n) → ComplexPuiseux) (r : MvPolynomial (Fin (k + 1)) ComplexPuiseux),
      MvPolynomial.eval y (MvPolynomial.bind₁ f r) =
        MvPolynomial.eval (fun i => MvPolynomial.eval y (f i)) r := by
    intro f y r
    have h : (MvPolynomial.eval y).comp (MvPolynomial.bind₁ f).toRingHom =
        MvPolynomial.eval (fun i => MvPolynomial.eval y (f i)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.bind₁_C_right, MvPolynomial.eval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
    exact congrFun (congrArg DFunLike.coe h) r
  apply ComplexPairs.complex_pair_trdeg_bound (puiseuxConstant Complex.I)
    (by rw [← map_mul, Complex.I_mul_I, map_neg, map_one])
    (by
      intro h0
      exact (two_ne_zero : (2 : ℂ) ≠ 0) (puiseuxConstant.injective
        (by simpa only [map_ofNat, map_zero] using h0)))
    e' 𝔓 hP_disj
  · intro v
    obtain ⟨⟨p, hp_ne, hp_eval⟩, _⟩ := ComplexPairs.exists_complex_and_conj_poly_vanishing P A v
    refine ⟨p, hp_ne, hJP ?_⟩
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨a, ⟨_, ⟨w, ⟨c, t, hvf, _, hmem⟩, rfl⟩, rfl⟩, rfl⟩
    change MvPolynomial.eval (realPuiseuxToComplexPuiseux ∘ w .vf) _ = 0
    rw [hvf, heval_bind]
    have hZ : (fun i : Fin (k + 1) =>
        MvPolynomial.eval (realPuiseuxToComplexPuiseux ∘ vfTupleEquiv n c)
          (MvPolynomial.X ⟨2 * (v i).val, by omega⟩ +
            MvPolynomial.C (puiseuxConstant Complex.I) * MvPolynomial.X ⟨2 * (v i).val + 1, by omega⟩)) =
        c ∘ v := by
      funext i
      rw [RingHom.map_add, RingHom.map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X]
      dsimp only [Function.comp_apply]
      rw [vfTupleEquiv_re, vfTupleEquiv_im]
      exact (complexPuiseux_eq_re_add_I_mul_im (c (v i))).symm
    rw [hZ]
    exact hp_eval c t hmem
  · intro v
    obtain ⟨_, ⟨q, hq_ne, hq_eval⟩⟩ := ComplexPairs.exists_complex_and_conj_poly_vanishing P A v
    refine ⟨q, hq_ne, hJP ?_⟩
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨a, ⟨_, ⟨w, ⟨c, t, hvf, _, hmem⟩, rfl⟩, rfl⟩, rfl⟩
    change MvPolynomial.eval (realPuiseuxToComplexPuiseux ∘ w .vf) _ = 0
    rw [hvf, heval_bind]
    have hW : (fun i : Fin (k + 1) =>
        MvPolynomial.eval (realPuiseuxToComplexPuiseux ∘ vfTupleEquiv n c)
          (MvPolynomial.X ⟨2 * (v i).val, by omega⟩ -
            MvPolynomial.C (puiseuxConstant Complex.I) * MvPolynomial.X ⟨2 * (v i).val + 1, by omega⟩)) =
        (fun i => puiseuxConj (c (v i))) := by
      funext i
      rw [RingHom.map_sub, RingHom.map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X]
      dsimp only [Function.comp_apply]
      rw [vfTupleEquiv_re, vfTupleEquiv_im]
      have hre := complexPuiseuxRe_conj (c (v i))
      have him := complexPuiseuxIm_conj (c (v i))
      have hconj := complexPuiseux_eq_re_add_I_mul_im (puiseuxConj (c (v i)))
      rw [hre, him] at hconj
      unfold pairToComplexPuiseux at hconj
      rw [map_neg] at hconj
      rw [hconj]; ring
    rw [hW]
    exact hq_eval c t hmem

/-! #### Part 4D: Faithful functors `VF[k] ⥤ TVF[2k]`, `VF_* ⥤ TVF_*`, and `D_VF : K VF_* →+* K TVF_*` -/

namespace ComplexPairs

open MotivicMilnor.Section2 MotivicMilnor.Section3

/-- The VF-dimension of any mixed set in `2 * n` VF coordinates is at most `2 * n`. -/
theorem vfDimension_le_arity {n r : ℕ}
    (S : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin r)))) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    GeneralizedEuler.Section2.vfDimension (GeneralizedEuler.Section2.mixedTuple '' S) ≤ n := by
  letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
  change ((Finset.range (n + 1)).filter _).sup id ≤ n
  apply Finset.sup_le
  intro m hm
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

/-- Convert an object of `VF[k]` over `ℂ((t))` (`puiseuxPaperGround P`) into a `FieldObject` of
VF-dimension at most `2 * k` over `realPuiseuxTCVFStructure` (`realPuiseuxOrdFullBase`). -/
def complexVFObjToFieldObject (P : PuiseuxAmbient) {k : ℕ} :
    letI := (puiseuxPaperGround P).valued
    GammaGroundVFObject (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ k →
      letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
      FieldObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase (2 * k) := by
  letI := (puiseuxPaperGround P).valued
  intro U
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  exact
    { vfArity := 2 * U.vfArity
      rvArity := 2 * U.rvArity
      carrier := interpMixedSet P U.domain.carrier
      definable := complexDefinable_to_realDefinable P U.domain
      dimension := complexVF_interp_vfDimension_le_two_mul P U
      finiteFibers := interpMixedSet_finiteFibers P U.domain.carrier U.finite }

/-- Convert an object of `VF_*` (`GammaGroundFiniteVFObject`) over `ℂ((t))` (`puiseuxPaperGround P`)
into a `VFObject` (`Σ k, FieldObject ... k`) over `realPuiseuxTCVFStructure` with doubled arity
bound `2 * U.vfArity`. -/
def complexFiniteVFObjToVFObject (P : PuiseuxAmbient)
    (U : GammaGroundFiniteVFObject (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    GeneralizedEuler.Section5.VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  exact
    ⟨2 * U.vfArity,
      { vfArity := 2 * U.vfArity
        rvArity := 2 * U.rvArity
        carrier := interpMixedSet P U.domain.carrier
        definable := complexDefinable_to_realDefinable P U.domain
        dimension := vfDimension_le_arity (interpMixedSet P U.domain.carrier)
        finiteFibers := interpMixedSet_finiteFibers P U.domain.carrier U.finite }⟩

/-- `interpMixedSet P` sends `∅` to `∅`. -/
theorem interpMixedSet_empty (P : PuiseuxAmbient) {n r : ℕ} :
    interpMixedSet P (∅ : Set ((rawMixedSpace (M := P.N) n r).Carrier)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, _, hmem⟩ => hmem

/-- `interpMixedSet P` sends the unit space `Set.univ` in arity `(0, 0)` to a singleton. -/
theorem interpMixedSet_unit (P : PuiseuxAmbient) :
    ∃ a₀, interpMixedSet P (Set.univ : Set ((rawMixedSpace (M := P.N) 0 0).Carrier)) = {a₀} := by
  let a₀ : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables 0 (Fin 0)) :=
    fun s => match s with | .vf => Fin.elim0 | .rv => Fin.elim0
  refine ⟨a₀, Set.ext fun w => ?_⟩
  constructor
  · intro _
    rw [Set.mem_singleton_iff]
    funext s i
    cases s <;> exact i.elim0
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, Set.mem_univ _⟩
    · funext i; exact i.elim0
    · funext i; exact i.elim0

/-- `interpMixedSet P` preserves unions. -/
theorem interpMixedSet_union (P : PuiseuxAmbient) {n r : ℕ}
    (A B : Set ((rawMixedSpace (M := P.N) n r).Carrier)) :
    interpMixedSet P (A ∪ B) = interpMixedSet P A ∪ interpMixedSet P B := by
  ext w
  constructor
  · rintro ⟨c, t, hvf, hrv, hA | hB⟩
    · exact Or.inl ⟨c, t, hvf, hrv, hA⟩
    · exact Or.inr ⟨c, t, hvf, hrv, hB⟩
  · rintro (⟨c, t, hvf, hrv, hA⟩ | ⟨c, t, hvf, hrv, hB⟩)
    · exact ⟨c, t, hvf, hrv, Or.inl hA⟩
    · exact ⟨c, t, hvf, hrv, Or.inr hB⟩

/-- `interpMixedSet P` preserves intersections (by injectivity of `vfTupleEquiv` and `rvTupleEmbed`). -/
theorem interpMixedSet_inter (P : PuiseuxAmbient) {n r : ℕ}
    (A B : Set ((rawMixedSpace (M := P.N) n r).Carrier)) :
    interpMixedSet P (A ∩ B) = interpMixedSet P A ∩ interpMixedSet P B := by
  ext w
  constructor
  · rintro ⟨c, t, hvf, hrv, hA, hB⟩
    exact ⟨⟨c, t, hvf, hrv, hA⟩, ⟨c, t, hvf, hrv, hB⟩⟩
  · rintro ⟨⟨c₁, t₁, hvf₁, hrv₁, hA⟩, ⟨c₂, t₂, hvf₂, hrv₂, hB⟩⟩
    have hc : c₁ = c₂ := (vfTupleEquiv n).injective (hvf₁.symm.trans hvf₂)
    have ht : t₁ = t₂ := rvTupleEmbed_injective r (hrv₁.symm.trans hrv₂)
    subst hc; subst ht
    exact ⟨c₁, t₁, hvf₁, hrv₁, hA, hB⟩

/-- `interpMixedSet P` preserves disjointness. -/
theorem interpMixedSet_disjoint (P : PuiseuxAmbient) {n r : ℕ}
    {A B : Set ((rawMixedSpace (M := P.N) n r).Carrier)} (h : Disjoint A B) :
    Disjoint (interpMixedSet P A) (interpMixedSet P B) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interpMixedSet_inter,
    Set.disjoint_iff_inter_eq_empty.mp h, interpMixedSet_empty]

/-- `interpMixedSet P` preserves set differences. -/
theorem interpMixedSet_sdiff (P : PuiseuxAmbient) {n r : ℕ}
    (A B : Set ((rawMixedSpace (M := P.N) n r).Carrier)) :
    interpMixedSet P (A \ B) = interpMixedSet P A \ interpMixedSet P B := by
  ext w
  constructor
  · rintro ⟨c, t, hvf, hrv, hA, hB⟩
    refine ⟨⟨c, t, hvf, hrv, hA⟩, ?_⟩
    rintro ⟨c', t', hvf', hrv', hB'⟩
    have hc : c = c' := (vfTupleEquiv n).injective (hvf.symm.trans hvf')
    have ht : t = t' := rvTupleEmbed_injective r (hrv.symm.trans hrv')
    subst hc; subst ht
    exact hB hB'
  · rintro ⟨⟨c, t, hvf, hrv, hA⟩, hnotB⟩
    exact ⟨c, t, hvf, hrv, hA, fun hB => hnotB ⟨c, t, hvf, hrv, hB⟩⟩

/-- Coordinate reindexing equivalence `Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin (2 * (a + b))`. -/
def finTwoAddEquiv (a b : ℕ) : Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin (2 * (a + b)) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem finTwoAddEquiv_inl_val (a b : ℕ) (j : Fin (2 * a)) :
    (finTwoAddEquiv a b (.inl j)).val = j.val := rfl

theorem finTwoAddEquiv_inr_val (a b : ℕ) (j : Fin (2 * b)) :
    (finTwoAddEquiv a b (.inr j)).val = 2 * a + j.val := rfl

theorem vfTupleEquiv_append_inl {n₁ n₂ : ℕ} (c : Fin (n₁ + n₂) → ComplexPuiseux) (j : Fin (2 * n₁)) :
    vfTupleEquiv (n₁ + n₂) c (finTwoAddEquiv n₁ n₂ (.inl j)) =
      vfTupleEquiv n₁ (c ∘ Fin.castAdd n₂) j := by
  have hval : (finTwoAddEquiv n₁ n₂ (.inl j)).val = j.val := rfl
  simp only [vfTupleEquiv, Equiv.coe_fn_mk, hval, Function.comp_apply]
  split_ifs <;> rfl

theorem vfTupleEquiv_append_inr {n₁ n₂ : ℕ} (c : Fin (n₁ + n₂) → ComplexPuiseux) (j : Fin (2 * n₂)) :
    vfTupleEquiv (n₁ + n₂) c (finTwoAddEquiv n₁ n₂ (.inr j)) =
      vfTupleEquiv n₂ (c ∘ Fin.natAdd n₁) j := by
  have hval : (finTwoAddEquiv n₁ n₂ (.inr j)).val = 2 * n₁ + j.val := rfl
  have hmod : (2 * n₁ + j.val) % 2 = j.val % 2 := by omega
  have hdiv : (⟨(2 * n₁ + j.val) / 2, by omega⟩ : Fin (n₁ + n₂)) =
      Fin.natAdd n₁ ⟨j.val / 2, by omega⟩ := Fin.ext (by rw [Fin.val_natAdd]; dsimp only; omega)
  simp only [vfTupleEquiv, Equiv.coe_fn_mk, hval, hmod, hdiv, Function.comp_apply]

theorem rvTupleEmbed_append_inl {r₁ r₂ : ℕ} (t : Fin (r₁ + r₂) → PuiseuxOriginal.RV) (j : Fin (2 * r₁)) :
    rvTupleEmbed (r₁ + r₂) t (finTwoAddEquiv r₁ r₂ (.inl j)) =
      rvTupleEmbed r₁ (t ∘ Fin.castAdd r₂) j := by
  have hval : (finTwoAddEquiv r₁ r₂ (.inl j)).val = j.val := rfl
  simp only [rvTupleEmbed, hval, Function.comp_apply]
  split_ifs <;> rfl

theorem rvTupleEmbed_append_inr {r₁ r₂ : ℕ} (t : Fin (r₁ + r₂) → PuiseuxOriginal.RV) (j : Fin (2 * r₂)) :
    rvTupleEmbed (r₁ + r₂) t (finTwoAddEquiv r₁ r₂ (.inr j)) =
      rvTupleEmbed r₂ (t ∘ Fin.natAdd r₁) j := by
  have hval : (finTwoAddEquiv r₁ r₂ (.inr j)).val = 2 * r₁ + j.val := rfl
  have hmod : (2 * r₁ + j.val) % 2 = j.val % 2 := by omega
  have hdiv : (⟨(2 * r₁ + j.val) / 2, by omega⟩ : Fin (r₁ + r₂)) =
      Fin.natAdd r₁ ⟨j.val / 2, by omega⟩ := Fin.ext (by rw [Fin.val_natAdd]; dsimp only; omega)
  simp only [rvTupleEmbed, hval, hmod, hdiv, Function.comp_apply]

/-- Explicit `realPuiseuxTCVFStructure`-definable bijection between the real Cartesian product
`mixedProduct (interpMixedSet P U.domain.carrier) (interpMixedSet P V.domain.carrier)` and the
real interpretation `interpMixedSet P (U.product V).domain.carrier` of the complex product. -/
theorem interpMixedSet_product_equiv (P : PuiseuxAmbient)
    (U V : GammaGroundFiniteVFObject (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ) :
    MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (mixedProduct (interpMixedSet P U.domain.carrier) (interpMixedSet P V.domain.carrier))
      (interpMixedSet P (U.product V).domain.carrier) := by
  let n₁ := U.vfArity; let r₁ := U.rvArity
  let n₂ := V.vfArity; let r₂ := V.rvArity
  let VU := SumVariables (MixedVariables (2 * n₁) (Fin (2 * r₁)))
    (MixedVariables (2 * n₂) (Fin (2 * r₂)))
  let W := MixedVariables (2 * (n₁ + n₂)) (Fin (2 * (r₁ + r₂)))
  let e_sort : ∀ s : TCsort, VU s ≃ W s
    | .vf => finTwoAddEquiv n₁ n₂
    | .rv => finTwoAddEquiv r₁ r₂
  let fwd : SortedAssignment (CanonicalSort realPuiseuxValuationRing) VU →
      SortedAssignment (CanonicalSort realPuiseuxValuationRing) W :=
    fun a s i => a s ((e_sort s).symm i)
  let bwd : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W →
      SortedAssignment (CanonicalSort realPuiseuxValuationRing) VU :=
    fun b s i => b s (e_sort s i)
  have hmem_iff : ∀ b : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W,
      b ∈ interpMixedSet P (U.product V).domain.carrier ↔
        bwd b ∈ mixedProduct (interpMixedSet P U.domain.carrier) (interpMixedSet P V.domain.carrier) := by
    intro b
    constructor
    · rintro ⟨c, t, hvf, hrv, hmem⟩
      have hprod := (mem_gammaGroundMixedProductDomain U.domain V.domain _).mp hmem
      refine ⟨⟨c ∘ Fin.castAdd n₂, t ∘ Fin.castAdd r₂, ?_, ?_, hprod.1⟩,
              ⟨c ∘ Fin.natAdd n₁, t ∘ Fin.natAdd r₁, ?_, ?_, hprod.2⟩⟩
      · funext j
        change b .vf (finTwoAddEquiv n₁ n₂ (.inl j)) = vfTupleEquiv n₁ (c ∘ Fin.castAdd n₂) j
        rw [hvf]; exact vfTupleEquiv_append_inl c j
      · funext j
        change b .rv (finTwoAddEquiv r₁ r₂ (.inl j)) = rvTupleEmbed r₁ (t ∘ Fin.castAdd r₂) j
        rw [hrv]; exact rvTupleEmbed_append_inl t j
      · funext j
        change b .vf (finTwoAddEquiv n₁ n₂ (.inr j)) = vfTupleEquiv n₂ (c ∘ Fin.natAdd n₁) j
        rw [hvf]; exact vfTupleEquiv_append_inr c j
      · funext j
        change b .rv (finTwoAddEquiv r₁ r₂ (.inr j)) = rvTupleEmbed r₂ (t ∘ Fin.natAdd r₁) j
        rw [hrv]; exact rvTupleEmbed_append_inr t j
    · rintro ⟨⟨c₁, t₁, hvf₁, hrv₁, hU⟩, ⟨c₂, t₂, hvf₂, hrv₂, hV⟩⟩
      let c : Fin (n₁ + n₂) → ComplexPuiseux := Fin.append c₁ c₂
      let t : Fin (r₁ + r₂) → PuiseuxOriginal.RV := Fin.append t₁ t₂
      have hcL : c ∘ Fin.castAdd n₂ = c₁ := funext fun i => Fin.append_left c₁ c₂ i
      have hcR : c ∘ Fin.natAdd n₁ = c₂ := funext fun i => Fin.append_right c₁ c₂ i
      have htL : t ∘ Fin.castAdd r₂ = t₁ := funext fun i => Fin.append_left t₁ t₂ i
      have htR : t ∘ Fin.natAdd r₁ = t₂ := funext fun i => Fin.append_right t₁ t₂ i
      refine ⟨c, t, ?_, ?_, ?_⟩
      · funext j
        obtain ⟨u, rfl⟩ := (finTwoAddEquiv n₁ n₂).surjective j
        cases u with
        | inl j₁ =>
          change b .vf (finTwoAddEquiv n₁ n₂ (.inl j₁)) = vfTupleEquiv (n₁ + n₂) c (finTwoAddEquiv n₁ n₂ (.inl j₁))
          rw [vfTupleEquiv_append_inl, hcL]
          exact congrFun hvf₁ j₁
        | inr j₂ =>
          change b .vf (finTwoAddEquiv n₁ n₂ (.inr j₂)) = vfTupleEquiv (n₁ + n₂) c (finTwoAddEquiv n₁ n₂ (.inr j₂))
          rw [vfTupleEquiv_append_inr, hcR]
          exact congrFun hvf₂ j₂
      · funext j
        obtain ⟨u, rfl⟩ := (finTwoAddEquiv r₁ r₂).surjective j
        cases u with
        | inl j₁ =>
          change b .rv (finTwoAddEquiv r₁ r₂ (.inl j₁)) = rvTupleEmbed (r₁ + r₂) t (finTwoAddEquiv r₁ r₂ (.inl j₁))
          rw [rvTupleEmbed_append_inl, htL]
          exact congrFun hrv₁ j₁
        | inr j₂ =>
          change b .rv (finTwoAddEquiv r₁ r₂ (.inr j₂)) = rvTupleEmbed (r₁ + r₂) t (finTwoAddEquiv r₁ r₂ (.inr j₂))
          rw [rvTupleEmbed_append_inr, htR]
          exact congrFun hrv₂ j₂
      · change ambientMixedOfPuiseux P c t ∈ (gammaGroundMixedProductDomain U.domain V.domain).carrier
        rw [mem_gammaGroundMixedProductDomain]
        constructor
        · have h1 : (ambientMixedOfPuiseux P c t).1 ∘ Fin.castAdd V.vfArity =
              (ambientMixedOfPuiseux P c₁ t₁).1 :=
            funext fun i => congrArg (ambientComplexPuiseuxHom P) (Fin.append_left c₁ c₂ i)
          have h2 : (ambientMixedOfPuiseux P c t).2 ∘ Fin.castAdd V.rvArity =
              (ambientMixedOfPuiseux P c₁ t₁).2 :=
            funext fun i => congrArg (ambientRVOfNormal P) (Fin.append_left t₁ t₂ i)
          rw [h1, h2]; exact hU
        · have h1 : (ambientMixedOfPuiseux P c t).1 ∘ Fin.natAdd U.vfArity =
              (ambientMixedOfPuiseux P c₂ t₂).1 :=
            funext fun i => congrArg (ambientComplexPuiseuxHom P) (Fin.append_right c₁ c₂ i)
          have h2 : (ambientMixedOfPuiseux P c t).2 ∘ Fin.natAdd U.rvArity =
              (ambientMixedOfPuiseux P c₂ t₂).2 :=
            funext fun i => congrArg (ambientRVOfNormal P) (Fin.append_right t₁ t₂ i)
          rw [h1, h2]; exact hV
  have hfb : ∀ a, bwd (fwd a) = a := fun a => by
    funext s i; simp only [bwd, fwd, Equiv.symm_apply_apply]
  have hbf : ∀ b, fwd (bwd b) = b := fun b => by
    funext s i; simp only [bwd, fwd, Equiv.apply_symm_apply]
  let e : mixedProduct (interpMixedSet P U.domain.carrier) (interpMixedSet P V.domain.carrier) ≃
      interpMixedSet P (U.product V).domain.carrier :=
    { toFun := fun a => ⟨fwd a.val, (hmem_iff (fwd a.val)).mpr (by rw [hfb]; exact a.property)⟩
      invFun := fun b => ⟨bwd b.val, (hmem_iff b.val).mp b.property⟩
      left_inv := fun a => Subtype.ext (hfb a.val)
      right_inv := fun b => Subtype.ext (hbf b.val) }
  refine ⟨e, ?_⟩
  -- Definability of the graph: `b ∈ interpMixedSet P (U.product V).domain.carrier` and `a s i = b s (e_sort s i)`.
  let Z := SumVariables VU W
  have hB : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        (fun s => z s ∘ Sum.inr) ∈ interpMixedSet P (U.product V).domain.carrier} :=
    (complexDefinable_to_realDefinable P (U.product V).domain).pullback_relabel
      (W := Z) (fun _ => Sum.inr)
  have hVF : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (⋂ i : VU .vf, {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        z .vf (.inl i) = z .vf (.inr (e_sort .vf i))}) :=
    SortedDefinableOver.iInter fun i =>
      SortedDefinableOver.coordinate_eq (M := realPuiseuxTCVFStructure)
        (A := realPuiseuxOrdFullBase.carrier) (Var := Z) .vf (.inl i) (.inr (e_sort .vf i))
  have hRV : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (⋂ j : VU .rv, {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        z .rv (.inl j) = z .rv (.inr (e_sort .rv j))}) :=
    SortedDefinableOver.iInter fun j =>
      SortedDefinableOver.coordinate_eq (M := realPuiseuxTCVFStructure)
        (A := realPuiseuxOrdFullBase.carrier) (Var := Z) .rv (.inl j) (.inr (e_sort .rv j))
  have hEq :
      ({z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        ∃ ha : (fun s => z s ∘ Sum.inl) ∈
            mixedProduct (interpMixedSet P U.domain.carrier) (interpMixedSet P V.domain.carrier),
          (e ⟨fun s => z s ∘ Sum.inl, ha⟩).val = (fun s => z s ∘ Sum.inr)} :
        Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z)) =
      {z | (fun s => z s ∘ Sum.inr) ∈ interpMixedSet P (U.product V).domain.carrier} ∩
        ((⋂ i : VU .vf, {z | z .vf (.inl i) = z .vf (.inr (e_sort .vf i))}) ∩
         (⋂ j : VU .rv, {z | z .rv (.inl j) = z .rv (.inr (e_sort .rv j))})) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨ha, hfeq⟩
      have hb : (fun s => z s ∘ Sum.inr) ∈ interpMixedSet P (U.product V).domain.carrier :=
        hfeq ▸ (e ⟨fun s => z s ∘ Sum.inl, ha⟩).property
      have heq_coord : ∀ (s : TCsort) (i : VU s), z s (.inl i) = z s (.inr (e_sort s i)) := by
        intro s i
        have h := congrFun (congrFun hfeq s) (e_sort s i)
        simpa only [e, fwd, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Function.comp_apply] using h
      exact ⟨hb, heq_coord .vf, heq_coord .rv⟩
    · rintro ⟨hb, hv, hr⟩
      have hbwd : bwd (fun s => z s ∘ Sum.inr) = (fun s => z s ∘ Sum.inl) := by
        funext s i
        cases s
        · exact (hv i).symm
        · exact (hr i).symm
      have ha : (fun s => z s ∘ Sum.inl) ∈
          mixedProduct (interpMixedSet P U.domain.carrier) (interpMixedSet P V.domain.carrier) := by
        rw [← hbwd]; exact (hmem_iff _).mp hb
      refine ⟨ha, ?_⟩
      change fwd (fun s => z s ∘ Sum.inl) = (fun s => z s ∘ Sum.inr)
      rw [← hbwd, hbf]
  change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
    ({z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
      ∃ ha : (fun s => z s ∘ Sum.inl) ∈
          mixedProduct (interpMixedSet P U.domain.carrier) (interpMixedSet P V.domain.carrier),
        (e ⟨fun s => z s ∘ Sum.inl, ha⟩).val = (fun s => z s ∘ Sum.inr)})
  rw [hEq]
  exact hB.inter (hVF.inter hRV)

end ComplexPairs

/-! #### Paper-level functors `VF[k] ⥤ TVF[2k]`, `VF_* ⥤ TVF_*`, preservation properties, and `D_VF` -/

/-- **§4.2.2 (Graded complex-to-real functor `VF[k] ⥤ TVF[2k]`)**: Interpreting `ℂ⟨⟨t⟩⟩` in
`ℝ⟨⟨t⟩⟩` induces a functor from `VF[k]` over `S = ℂ((t))` (`puiseuxPaperGround P`) to
`TVF[2k]` over `ℝ⟨⟨t⟩⟩`, doubling VF-dimension and VF/RV arities.

Formalizes §4.2.2.

Note on Lean form: formulated at each fixed degree `k` (`VF[k] ⥤ TVF[2 * k]`), sending an object
`U` of `GammaGroundVFObject ... k` to `interpMixedSet P U.domain.carrier` (with VF-arity
`2 * U.vfArity`, RV-arity `2 * U.rvArity`, and VF-dimension `≤ 2 * k` via
`complexVF_interp_vfDimension_le_two_mul`) and a `ℂ((t))`-definable bijection `F` to
`complexBijection_to_realDefBij P F`. -/
def complexVFGradedFunctor (P : PuiseuxAmbient) (k : ℕ) :
    (letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
     GammaGroundVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
       (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ k) ⥤ TVF (2 * k) := by
  letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  exact
    { obj := fun U => ⟨ComplexPairs.complexVFObjToFieldObject P U⟩
      map := fun {U V} F => complexBijection_to_realDefBij P F
      map_id := fun U => complexBijection_to_realDefBij_id P U.domain
      map_comp := fun {U V W} F G => complexBijection_to_realDefBij_comp P F G }

/-- **§4.2.2 (Faithfulness of `VF[k] ⥤ TVF[2k]`)**: The graded interpretation functor
`complexVFGradedFunctor P k : VF[k] ⥤ TVF[2k]` is faithful.

Formalizes §4.2.2. -/
instance complexVFGradedFunctor_faithful (P : PuiseuxAmbient) (k : ℕ) :
    (complexVFGradedFunctor P k).Faithful where
  map_injective h := complexBijection_to_realDefBij_injective P h

/-- **§4.2.2 (Faithful functor `VF_* ⥤ TVF_*`)**: Interpreting `ℂ⟨⟨t⟩⟩` in `ℝ⟨⟨t⟩⟩` induces a
functor from the total complex VF category `VF_*` (`GammaGroundFiniteVFObject` over `S = ℂ((t))` in
`puiseuxPaperGround P`) to the total T-convex VF category `TVF_*` (`TVFStar` over `ℝ⟨⟨t⟩⟩`).

Formalizes §4.2.2.

Note on Lean form: sends `U : GammaGroundFiniteVFObject ...` to the `TVFStar` object with carrier
`interpMixedSet P U.domain.carrier`, VF-arity `2 * U.vfArity`, RV-arity `2 * U.rvArity`, and
degree bound `2 * U.vfArity`; sends a `ℂ((t))`-definable bijection `F` to
`complexBijection_to_realDefBij P F`. -/
def complexVFFunctor (P : PuiseuxAmbient) :
    GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ ⥤ TVFStar := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  exact
    { obj := fun U => ⟨ComplexPairs.complexFiniteVFObjToVFObject P U⟩
      map := fun {U V} F => complexBijection_to_realDefBij P F
      map_id := fun U => complexBijection_to_realDefBij_id P U.domain
      map_comp := fun {U V W} F G => complexBijection_to_realDefBij_comp P F G }

/-- **§4.2.2 (Faithfulness of `VF_* ⥤ TVF_*`)**: The interpretation functor
`complexVFFunctor P : VF_* ⥤ TVF_*` is faithful, meaning its action on definable bijections
(`complexBijection_to_realDefBij P`) is injective.

Formalizes §4.2.2. -/
instance complexVFFunctor_faithful (P : PuiseuxAmbient) :
    (complexVFFunctor P).Faithful where
  map_injective h := complexBijection_to_realDefBij_injective P h

/-- **§4.2.2 (Object-condition preservation for `VF[k] ⥤ TVF[2k]`)**: For every `U ∈ VF[k]`,
the image `(complexVFGradedFunctor P k).obj U` in `TVF[2k]` has doubled VF/RV arities, is
definable in `realPuiseuxTCVFStructure`, has finite RV-fibers over every VF-tuple, and has
real VF-dimension at most `2 * k`.

Formalizes §4.2.2. -/
theorem complexVFGradedFunctor_obj_conditions (P : PuiseuxAmbient) {k : ℕ} :
    letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ∀ U : GammaGroundVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
        (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ k,
      let A := ((complexVFGradedFunctor P k).obj U).obj
      A.vfArity = 2 * U.vfArity ∧
      A.rvArity = 2 * U.rvArity ∧
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier A.carrier ∧
      GeneralizedEuler.Section2.vfDimension (GeneralizedEuler.Section2.mixedTuple '' A.carrier) ≤ 2 * k ∧
      ∀ b : Fin A.vfArity → RealPuiseux,
        {r : Fin A.rvArity → RealPuiseuxRV0 |
          (b, r) ∈ GeneralizedEuler.Section2.mixedTuple '' A.carrier}.Finite := by
  letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  intro U
  exact ⟨rfl, rfl, ((complexVFGradedFunctor P k).obj U).obj.definable,
    ((complexVFGradedFunctor P k).obj U).obj.dimension,
    ((complexVFGradedFunctor P k).obj U).obj.finiteFibers⟩

/-- **§4.2.2 (Object-condition preservation for `VF_* ⥤ TVF_*`)**: For every `U ∈ VF_*`, the image
`(complexVFFunctor P).obj U` in `TVF_*` has doubled VF/RV arities, is definable in
`realPuiseuxTCVFStructure`, has finite RV-fibers over every VF-tuple, and has real VF-dimension at
most `2 * U.vfArity`.

Formalizes §4.2.2. -/
theorem complexVFFunctor_obj_conditions (P : PuiseuxAmbient)
    (U : GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    let A := ((complexVFFunctor P).obj U).obj.2
    ((complexVFFunctor P).obj U).obj.1 = 2 * U.vfArity ∧
    A.vfArity = 2 * U.vfArity ∧
    A.rvArity = 2 * U.rvArity ∧
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier A.carrier ∧
    GeneralizedEuler.Section2.vfDimension (GeneralizedEuler.Section2.mixedTuple '' A.carrier) ≤ 2 * U.vfArity ∧
    ∀ b : Fin A.vfArity → RealPuiseux,
      {r : Fin A.rvArity → RealPuiseuxRV0 |
        (b, r) ∈ GeneralizedEuler.Section2.mixedTuple '' A.carrier}.Finite := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  exact ⟨rfl, rfl, rfl, ((complexVFFunctor P).obj U).obj.2.definable,
    ((complexVFFunctor P).obj U).obj.2.dimension,
    ((complexVFFunctor P).obj U).obj.2.finiteFibers⟩

/-- **§4.2.2 (Preservation of the empty object)**: `complexVFFunctor P` sends the empty object of
`VF_*` to an object of `TVF_*` with empty carrier.

Formalizes §4.2.2. -/
theorem complexVFFunctor_empty (P : PuiseuxAmbient) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ((complexVFFunctor P).obj
      (GammaGroundFiniteVFObject.empty (MotivicMilnor.Section2.puiseuxPaperGround P).hc
        (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ)).obj.2.carrier = ∅ :=
  ComplexPairs.interpMixedSet_empty P

/-- **§4.2.2 (Preservation of the unit object)**: `complexVFFunctor P` sends the unit object of
`VF_*` to a singleton object of `TVF_*`.

Formalizes §4.2.2. -/
theorem complexVFFunctor_unit (P : PuiseuxAmbient) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ∃ a₀, ((complexVFFunctor P).obj
      (GammaGroundFiniteVFObject.unit (MotivicMilnor.Section2.puiseuxPaperGround P).hc
        (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ)).obj.2.carrier = {a₀} :=
  ComplexPairs.interpMixedSet_unit P

/-- **§4.2.2 (Preservation of disjoint unions / scissor decompositions)**: For any `U ∈ VF_*` and
any `ℂ((t))`-definable subset `X ⊆ U.domain`, the interpreted carriers of `U.restrict X` and
`U.restrict (U.domain \ X)` are definable, disjoint, and partition the interpreted carrier of `U`.

Formalizes §4.2.2. -/
theorem complexVFFunctor_disjoint_union (P : PuiseuxAmbient)
    (U : GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ)
    (X : GammaGroundDefSet (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ
      (rawMixedSpace (M := P.N) U.vfArity U.rvArity))
    (hX : X.carrier ⊆ U.domain.carrier) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    let D := ((complexVFFunctor P).obj (U.restrict X hX)).obj.2.carrier
    let E := ((complexVFFunctor P).obj (U.restrict (U.domain.sdiff X) (fun _ h => h.1))).obj.2.carrier
    Disjoint D E ∧ D ∪ E = ((complexVFFunctor P).obj U).obj.2.carrier := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  refine ⟨ComplexPairs.interpMixedSet_disjoint P disjoint_sdiff_self_right, ?_⟩
  change interpMixedSet P X.carrier ∪ interpMixedSet P (U.domain.carrier \ X.carrier) =
    interpMixedSet P U.domain.carrier
  rw [← ComplexPairs.interpMixedSet_union, Set.union_sdiff_cancel hX]

/-- **§4.2.2 (Preservation of Cartesian products)**: For any `U, V ∈ VF_*`, the interpreted carrier
of the complex product `U.product V` is `puR`-definably equivalent to the real Cartesian product
`mixedProduct` of the interpreted carriers of `U` and `V`.

Formalizes §4.2.2. -/
theorem complexVFFunctor_product (P : PuiseuxAmbient)
    (U V : GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (mixedProduct ((complexVFFunctor P).obj U).obj.2.carrier
        ((complexVFFunctor P).obj V).obj.2.carrier)
      ((complexVFFunctor P).obj (U.product V)).obj.2.carrier :=
  ComplexPairs.interpMixedSet_product_equiv P U V

/-- **§4.2.2 (Per-degree Grothendieck semigroup homomorphism `K₊ VF[k] →+ K₊ TVF[2k]`)**:
The degree-doubling functor `complexVFGradedFunctor P k : VF[k] ⥤ TVF[2k]` descends to an additive
homomorphism of positive Grothendieck semigroups `K₊ VF[k] →+ K₊ TVF[2k]`.

Formalizes §4.2.2.

Note on Lean form: lifts the graded scissor invariant via `PositiveAdditiveGrothendieck.lift` into
`KPlusTVF (2 * k) = vfDimensionAtMost realPuiseuxOrdFullBase (2 * k)`. -/
def complexVFGradedKPlusHom (P : PuiseuxAmbient) (k : ℕ) :
    (letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
     GammaGroundVFKPlus (MotivicMilnor.Section2.puiseuxPaperGround P).hc
       (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ k) →+ KPlusTVF (2 * k) := by
  letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let PG := MotivicMilnor.Section2.puiseuxPaperGround P
  refine PositiveAdditiveGrothendieck.lift (gammaGroundVFPresentation PG.hc PG.B_Γ k)
    { toFun := fun U =>
        ⟨fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            ⟨2 * k, ((complexVFGradedFunctor P k).obj U).obj⟩,
          fieldClass_mem_vfDimensionAtMost realPuiseuxOrdFullBase (le_refl (2 * k))⟩
      iso := fun {U V} h => by
        obtain ⟨e⟩ := h
        apply Subtype.ext
        apply fieldClass_of_iso
        have hbij := (complexVFGradedFunctor P k).map e.hom
        exact ⟨hbij.equiv, hbij.graph⟩
      empty := by
        apply Subtype.ext
        exact field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.zero _ (ComplexPairs.interpMixedSet_empty P))
      scissor := fun {A B D E} h => by
        rcases h with ⟨U, X, hX, rfl, rfl, rfl, rfl⟩
        apply Subtype.ext
        have hE : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            ⟨2 * k, ((complexVFGradedFunctor P k).obj
              (GammaGroundVFObject.empty PG.hc PG.B_Γ k)).obj⟩ = 0 :=
          field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            (.zero _ (ComplexPairs.interpMixedSet_empty P))
        have hcut : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ⟨2 * k, ((complexVFGradedFunctor P k).obj D).obj⟩ =
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ⟨2 * k, ((complexVFGradedFunctor P k).obj (D.restrict X hX)).obj⟩ +
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ⟨2 * k, ((complexVFGradedFunctor P k).obj
                (D.restrict (D.domain.sdiff X) (fun _ h => h.1))).obj⟩ :=
          field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            (.cut ⟨2 * k, ((complexVFGradedFunctor P k).obj D).obj⟩
              ⟨2 * k, ((complexVFGradedFunctor P k).obj (D.restrict X hX)).obj⟩
              ⟨2 * k, ((complexVFGradedFunctor P k).obj
                (D.restrict (D.domain.sdiff X) (fun _ h => h.1))).obj⟩
              (interpMixedSet P X.carrier)
              (interpMixedSet P (D.domain.sdiff X).carrier)
              (complexDefinable_to_realDefinable P X)
              (complexDefinable_to_realDefinable P (D.domain.sdiff X))
              (ComplexPairs.interpMixedSet_disjoint P disjoint_sdiff_self_right)
              (by
                change interpMixedSet P X.carrier ∪ interpMixedSet P (D.domain.carrier \ X.carrier) =
                  interpMixedSet P D.domain.carrier
                rw [← ComplexPairs.interpMixedSet_union, Set.union_sdiff_cancel hX])
              (MixedDefinablyEquivalent.refl (complexDefinable_to_realDefinable P X))
              (MixedDefinablyEquivalent.refl (complexDefinable_to_realDefinable P (D.domain.sdiff X))))
        change fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase _ +
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase _ =
          fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase _ +
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase _
        rw [hE, add_zero, hcut] }

/-- **§4.2.2 (Action of `complexVFGradedKPlusHom` on object classes)**: `complexVFGradedKPlusHom P k`
sends `[U] ∈ K₊ VF[k]` to `[interpMixedSet P U.domain.carrier] ∈ K₊ TVF[2k]`. -/
theorem complexVFGradedKPlusHom_class (P : PuiseuxAmbient) (k : ℕ) :
    letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
    ∀ U : GammaGroundVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
        (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ k,
      letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
      (complexVFGradedKPlusHom P k (gammaGroundVFClass U)).val =
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          ⟨2 * k, ((complexVFGradedFunctor P k).obj U).obj⟩ := by
  letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  intro U
  exact congrArg Subtype.val (PositiveAdditiveGrothendieck.lift_of
    (gammaGroundVFPresentation (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ k) _ U)

/-- **§4.2.2 (Positive Grothendieck semiring homomorphism `D_VF₊ : K₊ VF_* →+* K₊ TVF_*`)**:
The faithful functor `complexVFFunctor P : VF_* ⥤ TVF_*` respects definable isomorphisms, empty,
unit, disjoint-union/scissor decompositions, and Cartesian products, hence induces a semiring
homomorphism `K₊ VF_* →+* K₊ TVF_*`.

Formalizes §4.2.2. -/
def D_VF_positive (P : PuiseuxAmbient) :
    GammaGroundVFPositiveSemiring (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ →+* KPlusTVFStar := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  let PG := MotivicMilnor.Section2.puiseuxPaperGround P
  refine PositiveGrothendieck.lift (gammaGroundVFSemiringPresentation PG.hc PG.B_Γ)
    { toFun := fun U =>
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase ((complexVFFunctor P).obj U).obj
      iso := fun {U V} h => by
        obtain ⟨e⟩ := h
        apply fieldClass_of_iso
        have hbij := (complexVFFunctor P).map e.hom
        exact ⟨hbij.equiv, hbij.graph⟩
      empty :=
        field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.zero _ (complexVFFunctor_empty P))
      unit :=
        field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.one _ (complexVFFunctor_unit P))
      product := fun U V =>
        field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.product _ _ _ (complexVFFunctor_product P U V))
      scissor := fun {A B D E} h => by
        rcases h with ⟨U, X, hX, rfl, rfl, rfl, rfl⟩
        have hE : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            ((complexVFFunctor P).obj (GammaGroundFiniteVFObject.empty PG.hc PG.B_Γ)).obj = 0 :=
          field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            (.zero _ (complexVFFunctor_empty P))
        have hpart := complexVFFunctor_disjoint_union P D X hX
        have hcut : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ((complexVFFunctor P).obj D).obj =
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ((complexVFFunctor P).obj (D.restrict X hX)).obj +
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ((complexVFFunctor P).obj
                (D.restrict (D.domain.sdiff X) (fun _ h => h.1))).obj :=
          field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            (.cut ((complexVFFunctor P).obj D).obj
              ((complexVFFunctor P).obj (D.restrict X hX)).obj
              ((complexVFFunctor P).obj (D.restrict (D.domain.sdiff X) (fun _ h => h.1))).obj
              (interpMixedSet P X.carrier)
              (interpMixedSet P (D.domain.sdiff X).carrier)
              (complexDefinable_to_realDefinable P X)
              (complexDefinable_to_realDefinable P (D.domain.sdiff X))
              hpart.1
              hpart.2
              (MixedDefinablyEquivalent.refl (complexDefinable_to_realDefinable P X))
              (MixedDefinablyEquivalent.refl (complexDefinable_to_realDefinable P (D.domain.sdiff X))))
        rw [hE, add_zero, hcut] }

/-- **§4.2.2 (Action of `D_VF_positive` on object classes)**: `D_VF_positive P` sends `[U] ∈ K₊ VF_*`
to `[((complexVFFunctor P).obj U).obj] ∈ K₊ TVF_*`. -/
@[simp] theorem D_VF_positive_class (P : PuiseuxAmbient)
    (U : GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    D_VF_positive P (gammaGroundVFSemiringClass U) =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase ((complexVFFunctor P).obj U).obj :=
  PositiveGrothendieck.lift_of _ _ U

/-- **§4.2.2 (Compatibility of graded and total positive homomorphisms)**: For every `U ∈ VF[k]`,
the class `complexVFGradedKPlusHom P k [U] ∈ K₊ TVF[2k] ⊆ K₊ TVF_*` agrees with
`D_VF_positive P [ofBound U]`. -/
theorem complexVFGradedKPlusHom_compat_D_VF_positive (P : PuiseuxAmbient) (k : ℕ) :
    letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
    ∀ U : GammaGroundVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
        (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ k,
      (complexVFGradedKPlusHom P k (gammaGroundVFClass U)).val =
        D_VF_positive P (gammaGroundVFSemiringClass (GammaGroundFiniteVFObject.ofBound U)) := by
  letI := (MotivicMilnor.Section2.puiseuxPaperGround P).valued
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  intro U
  rw [complexVFGradedKPlusHom_class, D_VF_positive_class]
  exact fieldClass_of_iso realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (MixedDefinablyEquivalent.refl (complexDefinable_to_realDefinable P U.domain))

/-- **§4.2.2 (The Grothendieck ring homomorphism `D_VF : K VF_* →+* K TVF_*`)**:
Passing from `D_VF_positive : K₊ VF_* →+* K₊ TVF_*` to the Grothendieck rings yields the ring
homomorphism `D_VF : K VF_* →+* K TVF_*`.

Formalizes §4.2.2. -/
def D_VF (P : PuiseuxAmbient) :
    GammaGroundVFGrothendieckRing (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ →+* KTVFStar :=
  Algebra.GrothendieckAddGroup.liftRingHom
    ((SemiringGroupification.of KPlusTVFStar).comp (D_VF_positive P))

/-- **§4.2.2 (Action of `D_VF` on object classes)**: For every `U ∈ VF_*`, `D_VF P` sends the class
`[U] ∈ K VF_*` to the class `[((complexVFFunctor P).obj U).obj] ∈ K TVF_*`.

Formalizes §4.2.2. -/
@[simp] theorem D_VF_class (P : PuiseuxAmbient)
    (U : GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
      (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    D_VF P (Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass U)) =
      SemiringGroupification.of KPlusTVFStar
        (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          ((complexVFFunctor P).obj U).obj) := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  unfold D_VF
  rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
  simp only [RingHom.comp_apply, D_VF_positive_class]

/-! #### Specializations to Section 2's concrete complex ground `closedPuiseuxPaperGround` -/

/-- **§4.2.2 (Concrete graded functor over `closedPuiseuxPaperGround`)**: Specialization of
`complexVFGradedFunctor` to Section 2's fixed ambient `closedPuiseuxPaperGround`
(`= closedPuiseuxKummerGround.toPaperGround`, over `S = ℂ((t))`).

Formalizes §4.2.2. -/
def closedComplexVFGradedFunctor (k : ℕ) :
    (letI := MotivicMilnor.Section2.closedPuiseuxPaperGround.valued
     GammaGroundVFObject MotivicMilnor.Section2.closedPuiseuxPaperGround.hc
       MotivicMilnor.Section2.closedPuiseuxPaperGround.B_Γ k) ⥤ TVF (2 * k) :=
  complexVFGradedFunctor DiamondIntegral.Section8.Closed.ambient k

/-- Faithfulness of `closedComplexVFGradedFunctor k`. -/
instance closedComplexVFGradedFunctor_faithful (k : ℕ) :
    (closedComplexVFGradedFunctor k).Faithful :=
  complexVFGradedFunctor_faithful DiamondIntegral.Section8.Closed.ambient k

/-- **§4.2.2 (Concrete faithful functor `VF_* ⥤ TVF_*` over `closedPuiseuxPaperGround`)**:
Specialization of `complexVFFunctor` to Section 2's fixed complex ground `closedPuiseuxPaperGround`
(`= closedPuiseuxKummerGround.toPaperGround`, over `S = ℂ((t))`).

Formalizes §4.2.2. -/
def closedComplexVFFunctor :
    GammaGroundFiniteVFObject MotivicMilnor.Section2.closedPuiseuxPaperGround.hc
      MotivicMilnor.Section2.closedPuiseuxPaperGround.B_Γ ⥤ TVFStar :=
  complexVFFunctor DiamondIntegral.Section8.Closed.ambient

/-- Faithfulness of `closedComplexVFFunctor`. -/
instance closedComplexVFFunctor_faithful :
    closedComplexVFFunctor.Faithful :=
  complexVFFunctor_faithful DiamondIntegral.Section8.Closed.ambient

/-- **§4.2.2 (Concrete per-degree positive homomorphism over `closedPuiseuxPaperGround`)**:
`K₊ VF[k] →+ K₊ TVF[2k]` specialized to `closedPuiseuxPaperGround`. -/
def closedComplexVFGradedKPlusHom (k : ℕ) :
    (letI := MotivicMilnor.Section2.closedPuiseuxPaperGround.valued
     GammaGroundVFKPlus MotivicMilnor.Section2.closedPuiseuxPaperGround.hc
       MotivicMilnor.Section2.closedPuiseuxPaperGround.B_Γ k) →+ KPlusTVF (2 * k) :=
  complexVFGradedKPlusHom DiamondIntegral.Section8.Closed.ambient k

/-- **§4.2.2 (Concrete positive semiring homomorphism `D_VF₊ : K₊ VF_* →+* K₊ TVF_*` over
`closedPuiseuxPaperGround`)**: Specialization of `D_VF_positive` to `closedPuiseuxPaperGround`
(`= closedPuiseuxKummerGround.toPaperGround`). -/
def closedD_VF_positive :
    GammaGroundVFPositiveSemiring MotivicMilnor.Section2.closedPuiseuxPaperGround.hc
      MotivicMilnor.Section2.closedPuiseuxPaperGround.B_Γ →+* KPlusTVFStar :=
  D_VF_positive DiamondIntegral.Section8.Closed.ambient

/-- **§4.2.2 (Concrete Grothendieck ring homomorphism `D_VF : K VF_* →+* K TVF_*` over
`closedPuiseuxPaperGround`)**: Specialization of `D_VF` to Section 2's fixed complex ground
`closedPuiseuxPaperGround` (`= closedPuiseuxKummerGround.toPaperGround`, over `S = ℂ((t))`).

Formalizes §4.2.2. -/
def closedD_VF :
    GammaGroundVFGrothendieckRing MotivicMilnor.Section2.closedPuiseuxPaperGround.hc
      MotivicMilnor.Section2.closedPuiseuxPaperGround.B_Γ →+* KTVFStar :=
  D_VF DiamondIntegral.Section8.Closed.ambient

end MotivicMilnor.Section4
