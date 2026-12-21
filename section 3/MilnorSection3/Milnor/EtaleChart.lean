import MilnorSection3.Milnor.PowerSeriesHensel
import «section 8».MilnorSmoothJets

/-!
# Section 3 · Multivariate Hensel's lemma and the reduction-fiber bijection

Formalization of Hensel's lemma for an étale chart in §3.4 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin):

In the paper, the nonarchimedean Milnor fiber (3.12) is the set `𝒳` of the points `x ∈ X(𝒪)` with
`rv(f(x)) = rv(t)` that reduce to `z` under the reduction map `π : X(𝒪) → X(𝕂)`. An étale chart `q`
over `ℝ` near `z` with `q(z) = 0` identifies, by Hensel's lemma, the points reducing to `z` with
`ℳ^d`, and hence `𝒳` with a subset of `ℳ^d`.

Whereas `diamond_integral` Section 8 (`MilnorSmooth.EtaleChart` and `MilnorSmoothJets.EtaleCoords`)
assumed the surjectivity and `1`-Lipschitz conclusions of Hensel's lemma as unproved hypotheses,
this file **proves** both conclusions completely from the invertible Jacobian `C.EtaleAtOrigin`,
with no unproved hypotheses or axioms:

1. **Real polynomial embedding (`ambientRealFieldHom`, `realPolyN`)**: embeds `ℝ` into `VF P.N`
   inside `(realLaurentKummerGround P).S` and agrees with `ambientComplexFieldHom P.e ∘ (ℝ → ℂ)`.
2. **Higher-order valuation estimate and `1`-Lipschitz / injectivity (`GermChart.etale_lipschitz`,
   `GermChart.etale_inj`)**: using the decomposition `Φ = linPart Φ + highPart Φ` from
   `PowerSeriesHensel` and the inverse real Jacobian `J⁻¹`, we prove directly in `VF P.N` that
   `(F, q)` is `1`-Lipschitz-invertible (in fact an isometry) and injective on `ℳ^N`.
3. **Surjectivity by formal inversion + elementary transfer (`GermChart.etale_surj`)**: using
   `GermChart.puiseux_hensel_and_powerSeries` on `ℂ⟨⟨t⟩⟩` and `TraceProjection.trace_exists` along
   `P.e : Carrier ↪ₑ[LRV] P.N`, we prove that `q` maps `realTube P C` onto `ℳ^d` in every
   `P : PuiseuxAmbient`. This constructs genuine proofs of `EtaleCoords`, `EtaleChart`, and the
   bijection `GermChart.tubeEquivMaxBall : realTube P C ≃ realMaxBall P C.dim`.
4. **Scheme-theoretic `X(𝒪)`, reduction map `π : X(𝒪) → X(𝕂)`, and (3.12)**:
   for any `g : SmoothGerm` and `PresentsGerm g C`, every `𝒪`-point reducing to `z` factors
   uniquely through the affine neighborhood `W` (since `Spec 𝒪` is local), giving a bijection
   `PresentsGerm.reductionFiberEquivTube : reductionFiber P g.X g.z ≃ realTube P C`, hence
   `PresentsGerm.hensel_reductionFiber_equiv : reductionFiber P g.X g.z ≃ realMaxBall P C.dim`,
   which identifies the scheme-theoretic Milnor fiber `schemeMilnorFiber P g` of (3.12) with the
   coordinate Milnor fiber in `ℳ^d`.

## Namespace conventions

* Auxiliary valuation, transfer, and scheme-point lemmas live in `MotivicMilnor.Section3.EtaleChart`.
* Paper-level statements (`realTube`, `realChartMap`, `realMaxBall`, `ValuationRingPoint`,
  `ResidueFieldPoint`, `reductionMap`, `reductionFiber`, `schemeMilnorFiber`,
  `GermChart.etale_lipschitz`, `GermChart.etale_surj`, `GermChart.tubeEquivMaxBall`,
  `PresentsGerm.hensel_reductionFiber_equiv`, ...) live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2 MotivicMilnor.Section3.Variety.RealPointComparison
open scoped Matrix

namespace MotivicMilnor.Section3

attribute [local instance] Variety.RealPointComparison.coordinateAlgebra
attribute [local instance] Variety.RealPointComparison.affineSpace_isAffine

/-! ### 1. Real field embedding and real polynomial evaluation in `VF P.N` -/

namespace EtaleChart

/-- The canonical embedding `ℝ →+* VF P.N` via `ℝ ↪ ℝ((t)) ↪ VF P.N`. -/
def ambientRealFieldHom (P : PuiseuxAmbient) : ℝ →+* VFType (M := P.N) :=
  (ambientRealLaurentHom P).comp (HahnSeries.C : ℝ →+* RealLaurent)

/-- `ambientRealFieldHom P` agrees with `ambientComplexFieldHom P.e ∘ (ℝ → ℂ)`. -/
theorem ambientRealFieldHom_eq_complex (P : PuiseuxAmbient) (r : ℝ) :
    ambientRealFieldHom P r = ambientComplexFieldHom P.e (algebraMap ℝ ℂ r) := by
  change ambientRealLaurentHom P (HahnSeries.C r) =
    ambientPuiseuxFieldHom P.e (puiseuxConstant ((r : ℝ) : ℂ))
  rw [ambientRealLaurentHom_eq_comp_complexLaurent, RingHom.comp_apply,
    ambientComplexLaurentHom_eq_comp_complexPuiseux, RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  ext q
  rw [puiseuxConstant_coe]
  change (laurentToRational (n := 1) (by omega)
    (realLaurentToComplexLaurent (HahnSeries.C r))).coeff q =
      (HahnSeries.C (r : ℂ) : HahnSeries ℚ ℂ).coeff q
  by_cases hq : q = 0
  · subst hq
    have h0 : (0 : ℚ) = rationalExponentMap 1 0 := by simp [rationalExponentMap]
    rw [h0, PowerSeriesHensel.laurentToRational_coeff_map, realLaurentToComplexLaurent,
      RealGround.hahnMapRingHom_coeff, Complex.ofRealHom_eq_coe, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, ← h0, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  · conv_rhs => rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hq]
    by_cases hmem : q ∈ Set.range (rationalExponentMap 1)
    · obtain ⟨z, rfl⟩ := hmem
      have hz0 : z ≠ 0 := fun h => hq (by simp [h, rationalExponentMap])
      rw [PowerSeriesHensel.laurentToRational_coeff_map, realLaurentToComplexLaurent,
        RealGround.hahnMapRingHom_coeff, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hz0,
        map_zero]
    · exact HahnSeries.embDomain_of_notMem_range (by simpa using hmem)

/-- Every real constant lies in the embedded real Laurent subfield `ℝ((t)) ⊆ VF P.N`. -/
theorem ambientRealFieldHom_mem_realLaurent (P : PuiseuxAmbient) (r : ℝ) :
    ambientRealFieldHom P r ∈ ambientRealLaurentSubfield P :=
  ⟨HahnSeries.C r, rfl⟩

/-- Every real constant lies in the real parameter substructure `(realLaurentKummerGround P).S`. -/
theorem ambientRealFieldHom_mem_S (P : PuiseuxAmbient) (r : ℝ) :
    (ambientRealFieldHom P r).val ∈ ((realLaurentKummerGround P).S : Set P.N) :=
  ((realLaurentKummerGround P).B₀.mem_iff (ambientRealFieldHom P r)).mp
    (ambientRealFieldHom_mem_realLaurent P r)

/-- Real polynomial mapped into `VF P.N` via `ambientRealFieldHom P`. -/
abbrev realPolyN (P : PuiseuxAmbient) {n : ℕ} (g : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) (VFType (M := P.N)) :=
  MvPolynomial.map (ambientRealFieldHom P) g

/-- Complexification of a real polynomial in `n` variables. -/
abbrev complexifyPoly {n : ℕ} (g : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) g

theorem realPolyN_eq_fN (P : PuiseuxAmbient) {n : ℕ} (g : MvPolynomial (Fin n) ℝ) :
    realPolyN P g = fN P (complexifyPoly g) := by
  rw [realPolyN, fN, complexifyPoly, MvPolynomial.map_map]
  exact congrArg (fun φ => MvPolynomial.map φ g) (RingHom.ext (ambientRealFieldHom_eq_complex P))

theorem realPolyN_coeff_mem_S (P : PuiseuxAmbient) {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (k : Fin n →₀ ℕ) :
    ((realPolyN P g).coeff k).val ∈ ((realLaurentKummerGround P).S : Set P.N) := by
  rw [realPolyN, MvPolynomial.coeff_map]
  exact ambientRealFieldHom_mem_S P (g.coeff k)

theorem real_value_ge (P : PuiseuxAmbient) (r : ℝ) :
    1 ≤ Values.vfValueHom (ambientRealFieldHom P r) := by
  rw [ambientRealFieldHom_eq_complex]
  exact complex_value_ge P (algebraMap ℝ ℂ r)

theorem real_value_eq_one (P : PuiseuxAmbient) {r : ℝ} (hr : r ≠ 0) :
    Values.vfValueHom (ambientRealFieldHom P r) = 1 := by
  rw [ambientRealFieldHom_eq_complex]
  exact complex_value P (algebraMap ℝ ℂ r) (by simpa using hr)

end EtaleChart

open MotivicMilnor.Section3.EtaleChart

/-! ### 2. Real tube, chart map, and maximal-ideal polydisc `ℳ^d` -/

/-- The maximal-ideal polydisc `ℳ^d = {x ∈ VF^d | ∀ i, v(x_i) > 0}`. -/
def realMaxBall (P : PuiseuxAmbient) (d : ℕ) : Set (Fin d → VFType (M := P.N)) :=
  {x | ∀ i, 1 < Values.vfValueHom (x i)}

/-- The real-chart tube `{y ∈ ℳ^N | F(y) = 0}` inside `VF^N`. -/
def realTube (P : PuiseuxAmbient) (C : GermChart) : Set (Fin C.ambient → VFType (M := P.N)) :=
  {y | (∀ l, 1 < Values.vfValueHom (y l)) ∧ ∀ j, MvPolynomial.eval y (realPolyN P (C.F j)) = 0}

/-- The chart map `q : VF^N → VF^d` evaluated on ambient points. -/
def realChartMap (P : PuiseuxAmbient) (C : GermChart) (y : Fin C.ambient → VFType (M := P.N)) :
    Fin C.dim → VFType (M := P.N) :=
  fun i => MvPolynomial.eval y (realPolyN P (C.q i))

theorem realTube_eq_complex (P : PuiseuxAmbient) (C : GermChart) :
    realTube P C = tube P (fun j => complexifyPoly (C.F j)) := by
  ext y
  simp only [realTube, tube, Set.mem_ofPred_eq, realPolyN_eq_fN]

theorem realChartMap_eq_complex (P : PuiseuxAmbient) (C : GermChart)
    (y : Fin C.ambient → VFType (M := P.N)) :
    realChartMap P C y = chartMap P (fun i => complexifyPoly (C.q i)) y := by
  funext i
  simp only [realChartMap, chartMap, realPolyN_eq_fN]

theorem realChartMap_mem_maxBall (P : PuiseuxAmbient) (C : GermChart)
    {y : Fin C.ambient → VFType (M := P.N)} (hy : ∀ l, 1 < Values.vfValueHom (y l)) :
    realChartMap P C y ∈ realMaxBall P C.dim := by
  intro i
  rw [realChartMap, realPolyN_eq_fN]
  apply poly_maximal P (complexifyPoly (C.q i))
  · rw [complexifyPoly, MvPolynomial.constantCoeff_map, C.origin_q i, map_zero]
  · exact hy

/-! ### 3. Auxiliary valuation estimates and elementary transfer (`MotivicMilnor.Section3.EtaleChart`) -/

namespace EtaleChart

section ValuationEstimates

variable (P : PuiseuxAmbient)

/-- Multiplying an element of value `≥ γ` by an element of value `> 1` yields value `> γ`. -/
theorem mul_gt_of_ge_of_one_lt {γ : Values.Gamma (M := P.N)} {a b : VFType (M := P.N)}
    (ha : γ.val ≤ Values.vfValueHom a) (hb : 1 < Values.vfValueHom b) :
    γ.val < Values.vfValueHom (a * b) := by
  rw [map_mul Values.vfValueHom]
  by_cases ha0 : Values.vfValueHom a = Values.infinity
  · have hinf : Values.infinity * Values.vfValueHom b = Values.infinity := by
      rw [Values.infinity_eq_zero, zero_mul, ← Values.infinity_eq_zero]
    rw [ha0, hinf]
    exact lt_of_le_of_ne (Values.le_infinity _) γ.property
  · by_cases hb0 : Values.vfValueHom b = Values.infinity
    · have hinf : Values.vfValueHom a * Values.infinity = Values.infinity := by
        rw [Values.infinity_eq_zero, mul_zero, ← Values.infinity_eq_zero]
      rw [hb0, hinf]
      exact lt_of_le_of_ne (Values.le_infinity _) γ.property
    · let α : Values.Gamma (M := P.N) := ⟨Values.vfValueHom a, ha0⟩
      let β : Values.Gamma (M := P.N) := ⟨Values.vfValueHom b, hb0⟩
      change γ.val < α.val * β.val
      rw [← Values.gamma_val_mul]
      change γ < α * β
      have hγα : γ ≤ α := ha
      have h1β : (1 : Values.Gamma (M := P.N)) < β := hb
      exact lt_of_le_of_lt hγα (lt_mul_of_one_lt_right' α h1β)

/-- Multiplying an element of value `> 1` by an element of value `≥ γ` yields value `> γ`. -/
theorem mul_gt_of_one_lt_of_ge {γ : Values.Gamma (M := P.N)} {a b : VFType (M := P.N)}
    (ha : 1 < Values.vfValueHom a) (hb : γ.val ≤ Values.vfValueHom b) :
    γ.val < Values.vfValueHom (a * b) := by
  rw [mul_comm]
  exact mul_gt_of_ge_of_one_lt P hb ha

/-- Multiplying an element of value `≥ 1` by an element of value `> γ` yields value `> γ`. -/
theorem mul_gt_of_one_le_of_gt {γ : Values.Gamma (M := P.N)} {a b : VFType (M := P.N)}
    (ha : 1 ≤ Values.vfValueHom a) (hb : γ.val < Values.vfValueHom b) :
    γ.val < Values.vfValueHom (a * b) := by
  rw [map_mul Values.vfValueHom]
  exact hb.trans_le (le_mul_of_one_le_left' ha)

/-- Multiplying an element of value `≥ γ` by an element of value `≥ 1` yields value `≥ γ`. -/
theorem mul_ge_of_ge_of_one_le {γ : Values.Gamma (M := P.N)} {a b : VFType (M := P.N)}
    (ha : γ.val ≤ Values.vfValueHom a) (hb : 1 ≤ Values.vfValueHom b) :
    γ.val ≤ Values.vfValueHom (a * b) := by
  rw [map_mul Values.vfValueHom]
  exact ha.trans (le_mul_of_one_le_right' hb)

/-- Powers of elements of value `≥ 1` have value `≥ 1`. -/
theorem one_le_vfValue_pow {a : VFType (M := P.N)} (ha : 1 ≤ Values.vfValueHom a) (k : ℕ) :
    1 ≤ Values.vfValueHom (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, map_one]
  | succ k ih =>
    rw [pow_succ, map_mul Values.vfValueHom]
    exact one_le_mul ih ha

/-- Finite products of elements of value `≥ 1` have value `≥ 1`. -/
theorem one_le_vfValue_prod {ι : Type*} (s : Finset ι) {f : ι → VFType (M := P.N)}
    (hf : ∀ i ∈ s, 1 ≤ Values.vfValueHom (f i)) :
    1 ≤ Values.vfValueHom (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul Values.vfValueHom]
    exact one_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite sum of elements of value `> γ` has value `> γ`. -/
theorem sum_gt_of_forall_gt {ι : Type*} (s : Finset ι) {γ : Values.Gamma (M := P.N)}
    {f : ι → VFType (M := P.N)} (hf : ∀ i ∈ s, γ.val < Values.vfValueHom (f i)) :
    γ.val < Values.vfValueHom (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact gamma_lt_value_zero γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact value_add_gt P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Difference of two elements of value `> γ` has value `> γ`. -/
theorem sub_gt_of_gt {γ : Values.Gamma (M := P.N)} {a b : VFType (M := P.N)}
    (ha : γ.val < Values.vfValueHom a) (hb : γ.val < Values.vfValueHom b) :
    γ.val < Values.vfValueHom (a - b) :=
  (lt_min ha hb).trans_le (vfValue_min_le_sub a b)

/-- Only `0` has valuation `Values.infinity`. -/
theorem eq_zero_of_vfValue_eq_infinity {a : VFType (M := P.N)}
    (h : Values.vfValueHom a = Values.infinity) : a = 0 := by
  by_contra ha
  have h1 : Values.vfValueHom (a * a⁻¹) = 1 := by
    rw [mul_inv_cancel₀ ha, map_one]
  rw [map_mul Values.vfValueHom, h, Values.infinity_eq_zero, zero_mul,
    ← Values.infinity_eq_zero] at h1
  exact (1 : Values.Gamma (M := P.N)).property h1.symm

/-- A monomial of positive degree evaluated on `ℳ^N` lies in `ℳ`. -/
theorem monomial_maximal_of_pos_deg {N : ℕ} {y : Fin N → VFType (M := P.N)}
    (hy : ∀ l, 1 < Values.vfValueHom (y l)) {s : Fin N →₀ ℕ} (hs : 1 ≤ s.degree) :
    1 < Values.vfValueHom (MvPolynomial.eval y (MvPolynomial.monomial s (1 : VFType (M := P.N)))) := by
  rw [MvPolynomial.eval_monomial, one_mul]
  have hne : s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs
    omega
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hjpos : 1 ≤ s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  rw [Finsupp.prod, ← Finset.mul_prod_erase s.support _ hj, map_mul Values.vfValueHom]
  have hpow : 1 < Values.vfValueHom (y j ^ s j) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s j ≠ 0)
    rw [hm, pow_succ, map_mul Values.vfValueHom]
    exact (hy j).trans_le (le_mul_of_one_le_left' (one_le_vfValue_pow P (hy j).le m))
  have hrest : 1 ≤ Values.vfValueHom (∏ x ∈ s.support.erase j, y x ^ s x) :=
    one_le_vfValue_prod P (s.support.erase j) fun x _ => one_le_vfValue_pow P (hy x).le (s x)
  exact hpow.trans_le (le_mul_of_one_le_right' hrest)

/-- A monomial evaluated on `𝒪^N` is non-expanding with respect to any `γ : Gamma`. -/
theorem monomial_nonexpanding {N : ℕ} {y y' : Fin N → VFType (M := P.N)}
    (hy : ∀ l, 1 ≤ Values.vfValueHom (y l)) (hy' : ∀ l, 1 ≤ Values.vfValueHom (y' l))
    {γ : Values.Gamma (M := P.N)} (hdiff : ∀ l, γ.val ≤ Values.vfValueHom (y l - y' l))
    (s : Fin N →₀ ℕ) :
    γ.val ≤ Values.vfValueHom
      (MvPolynomial.eval y (MvPolynomial.monomial s (1 : VFType (M := P.N))) -
        MvPolynomial.eval y' (MvPolynomial.monomial s (1 : VFType (M := P.N)))) := by
  induction s using Finsupp.induction with
  | zero =>
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one, sub_self]
    exact (gamma_lt_value_zero γ).le
  | single_add l n s _hln _hn ih =>
    have hsplit : MvPolynomial.monomial (Finsupp.single l n + s) (1 : VFType (M := P.N)) =
        MvPolynomial.X l ^ n * MvPolynomial.monomial s 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial,
        one_mul]
      simp [Finsupp.smul_single]
    have hpow : ∀ k : ℕ, γ.val ≤ Values.vfValueHom (y l ^ k - y' l ^ k) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, sub_self]
        exact (gamma_lt_value_zero γ).le
      | succ k ihk =>
        have heq : y l ^ (k + 1) - y' l ^ (k + 1) =
            (y l ^ k - y' l ^ k) * y l + y' l ^ k * (y l - y' l) := by ring
        rw [heq]
        refine value_add_ge P (mul_ge_of_ge_of_one_le P ihk (hy l)) ?_
        rw [mul_comm]
        exact mul_ge_of_ge_of_one_le P (hdiff l) (one_le_vfValue_pow P (hy' l) k)
    rw [hsplit, map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X]
    set u := MvPolynomial.eval y (MvPolynomial.monomial s (1 : VFType (M := P.N)))
    set w := MvPolynomial.eval y' (MvPolynomial.monomial s (1 : VFType (M := P.N)))
    have heq : y l ^ n * u - y' l ^ n * w =
        (y l ^ n - y' l ^ n) * u + y' l ^ n * (u - w) := by ring
    rw [heq]
    have hu : 1 ≤ Values.vfValueHom u := by
      dsimp only [u]
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
      exact one_le_vfValue_prod P s.support fun x _ => one_le_vfValue_pow P (hy x) (s x)
    refine value_add_ge P (mul_ge_of_ge_of_one_le P (hpow n) hu) ?_
    rw [mul_comm]
    exact mul_ge_of_ge_of_one_le P ih (one_le_vfValue_pow P (hy' l) n)

/-- On `ℳ^N`, every monomial of degree `≥ 2` is strictly contracting on differences of value `≥ γ`. -/
theorem monomial_high_strict {N : ℕ} {y y' : Fin N → VFType (M := P.N)}
    (hy : ∀ l, 1 < Values.vfValueHom (y l)) (hy' : ∀ l, 1 < Values.vfValueHom (y' l))
    {γ : Values.Gamma (M := P.N)} (hdiff : ∀ l, γ.val ≤ Values.vfValueHom (y l - y' l))
    {s : Fin N →₀ ℕ} (hs : 2 ≤ s.degree) :
    γ.val < Values.vfValueHom
      (MvPolynomial.eval y (MvPolynomial.monomial s (1 : VFType (M := P.N))) -
        MvPolynomial.eval y' (MvPolynomial.monomial s (1 : VFType (M := P.N)))) := by
  have hne : s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs
    omega
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hjpos : 1 ≤ s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  let s' : Fin N →₀ ℕ := s - Finsupp.single j 1
  have hs_eq : Finsupp.single j 1 + s' = s := by
    ext i
    simp only [Finsupp.add_apply, s', Finsupp.tsub_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne hij]
  have hs'_deg : 1 ≤ s'.degree := by
    have hsum : (Finsupp.single j 1).degree + s'.degree = s.degree := by
      rw [← PowerSeriesHensel.degree_add, hs_eq]
    have h1 : (Finsupp.single j 1).degree = 1 := by simp [Finsupp.degree]
    omega
  have hfac : MvPolynomial.monomial s (1 : VFType (M := P.N)) =
      MvPolynomial.X j * MvPolynomial.monomial s' 1 := by
    rw [← hs_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hfac, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
  set u := MvPolynomial.eval y (MvPolynomial.monomial s' (1 : VFType (M := P.N)))
  set w := MvPolynomial.eval y' (MvPolynomial.monomial s' (1 : VFType (M := P.N)))
  have heq : y j * u - y' j * w = (y j - y' j) * u + y' j * (u - w) := by ring
  rw [heq]
  exact value_add_gt P
    (mul_gt_of_ge_of_one_lt P (hdiff j) (monomial_maximal_of_pos_deg P hy hs'_deg))
    (mul_gt_of_one_lt_of_ge P (hy' j)
      (monomial_nonexpanding P (fun l => (hy l).le) (fun l => (hy' l).le) hdiff s'))

private theorem eval_realPolyN_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℝ) (y : Fin N → VFType (M := P.N)) :
    MvPolynomial.eval y (realPolyN P (∑ i ∈ s, f i)) =
      ∑ i ∈ s, MvPolynomial.eval y (realPolyN P (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [realPolyN]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, realPolyN,
      RingHom.map_add (MvPolynomial.map (ambientRealFieldHom P)),
      RingHom.map_add (MvPolynomial.eval y), ← realPolyN, ← realPolyN, ih]

/-- On `ℳ^N`, the higher-order part `highPart p` of any real polynomial `p` with `p(0) = 0`
strictly increases the valuation of differences. -/
theorem highPart_strict {N : ℕ} {p : MvPolynomial (Fin N) ℝ}
    (hp0 : MvPolynomial.constantCoeff p = 0)
    {y y' : Fin N → VFType (M := P.N)}
    (hy : ∀ l, 1 < Values.vfValueHom (y l)) (hy' : ∀ l, 1 < Values.vfValueHom (y' l))
    {γ : Values.Gamma (M := P.N)} (hdiff : ∀ l, γ.val ≤ Values.vfValueHom (y l - y' l)) :
    γ.val < Values.vfValueHom
      (MvPolynomial.eval y (realPolyN P (PowerSeriesHensel.highPart p)) -
        MvPolynomial.eval y' (realPolyN P (PowerSeriesHensel.highPart p))) := by
  let h := PowerSeriesHensel.highPart p
  have heq :
      MvPolynomial.eval y (realPolyN P h) - MvPolynomial.eval y' (realPolyN P h) =
        ∑ s ∈ h.support,
          ambientRealFieldHom P (h.coeff s) *
            (MvPolynomial.eval y (MvPolynomial.monomial s (1 : VFType (M := P.N))) -
              MvPolynomial.eval y' (MvPolynomial.monomial s (1 : VFType (M := P.N)))) := by
    conv_lhs => rw [h.as_sum]
    rw [eval_realPolyN_sum P, eval_realPolyN_sum P, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [realPolyN, MvPolynomial.map_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, one_mul, mul_sub]
  rw [heq]
  apply sum_gt_of_forall_gt P
  intro s hs
  exact mul_gt_of_one_le_of_gt P (real_value_ge P (h.coeff s))
    (monomial_high_strict P hy hy' hdiff (PowerSeriesHensel.highPart_support_degree_ge_two hp0 hs))

/-- Core Jacobian contradiction: for distinct `y, y' ∈ ℳ^N`, letting `γ = min_l v(y_l - y'_l)`,
some coordinate of `(F, q)` satisfies `v(Φ_i(y) - Φ_i(y')) ≤ γ`. -/
theorem exists_combined_le_min_diff (C : GermChart) (hC : C.EtaleAtOrigin)
    {y y' : Fin C.ambient → VFType (M := P.N)}
    (hy : ∀ l, 1 < Values.vfValueHom (y l)) (hy' : ∀ l, 1 < Values.vfValueHom (y' l))
    {γ : Values.Gamma (M := P.N)} (hdiff : ∀ l, γ.val ≤ Values.vfValueHom (y l - y' l))
    {l₀ : Fin C.ambient} (hl₀ : Values.vfValueHom (y l₀ - y' l₀) = γ.val) :
    ∃ i : Fin C.ambient,
      Values.vfValueHom
        (MvPolynomial.eval y (realPolyN P (C.squareCombined hC i)) -
          MvPolynomial.eval y' (realPolyN P (C.squareCombined hC i))) ≤ γ.val := by
  by_contra hlt
  push Not at hlt
  let Φ := C.squareCombined hC
  let J : Matrix (Fin C.ambient) (Fin C.ambient) ℝ := PowerSeriesHensel.jacMatrix Φ
  have hJdet : J.det ≠ 0 := by
    dsimp only [J, Φ]
    rw [C.jacMatrix_squareCombined hC]
    exact hC.det_ne_zero
  let ΔΦ : Fin C.ambient → VFType (M := P.N) :=
    fun i => MvPolynomial.eval y (realPolyN P (Φ i)) - MvPolynomial.eval y' (realPolyN P (Φ i))
  let ΔH : Fin C.ambient → VFType (M := P.N) :=
    fun i => MvPolynomial.eval y (realPolyN P (PowerSeriesHensel.highPart (Φ i))) -
      MvPolynomial.eval y' (realPolyN P (PowerSeriesHensel.highPart (Φ i)))
  have hlin_eq : ∀ i : Fin C.ambient,
      ΔΦ i - ΔH i = ∑ l : Fin C.ambient, ambientRealFieldHom P (J i l) * (y l - y' l) := by
    intro i
    have hsplit := PowerSeriesHensel.eq_linPart_add_highPart (Φ i)
    have hdiff_split :
        ΔΦ i - ΔH i =
          MvPolynomial.eval y (realPolyN P (PowerSeriesHensel.linPart (Φ i))) -
            MvPolynomial.eval y' (realPolyN P (PowerSeriesHensel.linPart (Φ i))) := by
      dsimp only [ΔΦ, ΔH]
      have h1 : MvPolynomial.eval y (realPolyN P (Φ i)) =
          MvPolynomial.eval y (realPolyN P (PowerSeriesHensel.linPart (Φ i))) +
            MvPolynomial.eval y (realPolyN P (PowerSeriesHensel.highPart (Φ i))) := by
        conv_lhs => rw [hsplit]
        rw [realPolyN, RingHom.map_add (MvPolynomial.map (ambientRealFieldHom P)),
          RingHom.map_add (MvPolynomial.eval y)]
      have h2 : MvPolynomial.eval y' (realPolyN P (Φ i)) =
          MvPolynomial.eval y' (realPolyN P (PowerSeriesHensel.linPart (Φ i))) +
            MvPolynomial.eval y' (realPolyN P (PowerSeriesHensel.highPart (Φ i))) := by
        conv_lhs => rw [hsplit]
        rw [realPolyN, RingHom.map_add (MvPolynomial.map (ambientRealFieldHom P)),
          RingHom.map_add (MvPolynomial.eval y')]
      rw [h1, h2]
      ring
    rw [hdiff_split]
    dsimp only [PowerSeriesHensel.linPart]
    rw [eval_realPolyN_sum P, eval_realPolyN_sum P, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [realPolyN, RingHom.map_mul (MvPolynomial.map (ambientRealFieldHom P)),
      MvPolynomial.map_C, MvPolynomial.map_X,
      RingHom.map_mul (MvPolynomial.eval y), RingHom.map_mul (MvPolynomial.eval y'),
      MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X,
      ← mul_sub]
    rfl
  have hinv_eq :
      y l₀ - y' l₀ =
        ∑ i : Fin C.ambient, ambientRealFieldHom P (J⁻¹ l₀ i) * (ΔΦ i - ΔH i) := by
    simp_rw [hlin_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin C.ambient,
        (∑ i : Fin C.ambient,
            ambientRealFieldHom P (J⁻¹ l₀ i) * (ambientRealFieldHom P (J i l) * (y l - y' l))) =
          ambientRealFieldHom P ((J⁻¹ * J) l₀ l) * (y l - y' l) := by
      intro l
      have hterm : ∀ i : Fin C.ambient,
          ambientRealFieldHom P (J⁻¹ l₀ i) * (ambientRealFieldHom P (J i l) * (y l - y' l)) =
            ambientRealFieldHom P (J⁻¹ l₀ i * J i l) * (y l - y' l) := fun i => by
        rw [← mul_assoc, ← RingHom.map_mul (ambientRealFieldHom P)]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum (ambientRealFieldHom P)]
      rfl
    simp_rw [hinner, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJdet)]
    rw [Finset.sum_eq_single l₀]
    · simp
    · intro l _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ l₀) h
  have hgt : γ.val < Values.vfValueHom (y l₀ - y' l₀) := by
    rw [hinv_eq]
    apply sum_gt_of_forall_gt P
    intro i _
    apply mul_gt_of_one_le_of_gt P (real_value_ge P (J⁻¹ l₀ i))
    exact sub_gt_of_gt P (hlt i)
      (highPart_strict P (C.squareCombined_origin hC i) hy hy' hdiff)
  rw [hl₀] at hgt
  exact lt_irrefl _ hgt

/-- Pick a coordinate minimizing `v(y l - y' l)` when `y ≠ y'`. -/
theorem exists_min_diff_coord {N : ℕ} {y y' : Fin N → VFType (M := P.N)} (hne : y ≠ y') :
    ∃ (l₀ : Fin N) (γ : Values.Gamma (M := P.N)),
      Values.vfValueHom (y l₀ - y' l₀) = γ.val ∧
      ∀ l : Fin N, γ.val ≤ Values.vfValueHom (y l - y' l) := by
  have hex : ∃ l : Fin N, y l ≠ y' l := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨l₁, hl₁⟩ := hex
  have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨l₁, Finset.mem_univ l₁⟩
  obtain ⟨l₀, _, hl₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun l : Fin N => Values.vfValueHom (y l - y' l)) hnonempty
  have hne_inf : Values.vfValueHom (y l₀ - y' l₀) ≠ Values.infinity := by
    intro hinf
    have hle1 : Values.vfValueHom (y l₀ - y' l₀) ≤ Values.vfValueHom (y l₁ - y' l₁) :=
      hl₀_min l₁ (Finset.mem_univ l₁)
    rw [hinf] at hle1
    have hinf1 : Values.vfValueHom (y l₁ - y' l₁) = Values.infinity :=
      le_antisymm (Values.le_infinity _) hle1
    exact hl₁ (sub_eq_zero.mp (eq_zero_of_vfValue_eq_infinity P hinf1))
  exact ⟨l₀, ⟨Values.vfValueHom (y l₀ - y' l₀), hne_inf⟩, rfl,
    fun l => hl₀_min l (Finset.mem_univ l)⟩

end ValuationEstimates

section SurjectivityTransfer

variable (P : PuiseuxAmbient) (C : GermChart)

/-- Raw codes of `realTube P C` in `Fin C.ambient ⊕ Fin 0 → P.N`. -/
def tubeCodes : Set (Fin C.ambient ⊕ Fin 0 → P.N) :=
  {z | (∀ l, z (.inl l) ∈ SpecialTransformations.Section8.rawOpenBall
      (0 : VFType (M := P.N)).val (1 : VFType (M := P.N)).val) ∧
    ∀ j, SpecialTransformations.Section5.mvPolynomialCode
      (fN P (complexifyPoly (C.F j))) z = (0 : VFType (M := P.N)).val}

theorem tubeCodes_definable : (P.G.real : Set P.N).Definable LRV (tubeCodes P C) := by
  have hF : (P.G.real : Set P.N).Definable LRV {z : Fin C.ambient ⊕ Fin 0 → P.N | ∀ j,
      SpecialTransformations.Section5.mvPolynomialCode
        (fN P (complexifyPoly (C.F j))) z = (0 : VFType (M := P.N)).val} := by
    convert Set.definable_iInter_of_finite
      (fun j => polyCode_zero_definable P (complexifyPoly (C.F j))) using 1
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  convert (ballCodes_definable P C.ambient).inter hF using 1
  ext z
  simp only [tubeCodes, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- `realTube P C` as a `DefSet` over `P.G.real`. -/
def tubeDefSet : DefSet (rawMixedSpace (M := P.N) C.ambient 0) (P.G.real : Set P.N) :=
  ⟨{p | p.1 ∈ realTube P C}, by
    convert mixedValues_preimage_definable (tubeCodes P C) (tubeCodes_definable P C) using 1
    ext p
    have hcode (g : MvPolynomial (Fin C.ambient) ℂ) :=
      SpecialTransformations.Section5.mvPolynomialCode_eq (fN P g) (mixedValues p) p.1 (fun _ => rfl)
    simp only [tubeCodes, realTube, Set.mem_ofPred_eq, realPolyN_eq_fN, hcode]
    constructor
    · rintro ⟨hb, hz⟩
      exact ⟨fun l => (mem_ball_iff P (p.1 l)).mpr (hb l), fun j => congrArg Subtype.val (hz j)⟩
    · rintro ⟨hb, hz⟩
      exact ⟨fun l => (mem_ball_iff P (p.1 l)).mp (hb l), fun j => Subtype.ext (hz j)⟩⟩

/-- The chart map `q` as a definable map on `tubeDefSet P C`. -/
def tubeChartDefMap :
    Map (tubeDefSet P C)
      (DefSet.univ (rawMixedSpace (M := P.N) C.dim 0) (P.G.real : Set P.N)) :=
  (universalVFPolynomialMap P.hc (P.G.real : Set P.N)
    (fun i => fN P (complexifyPoly (C.q i)))
    (fun i c => fN_coeff_mem P (complexifyPoly (C.q i)) c)).comp
    (Map.inclusion (fun _ _ => Set.mem_univ _))

/-- Raw codes of points in `ℳ^d` that fail to lie in the image of `q` on `realTube P C`. -/
def missedBallCodes : Set (Fin (0 + C.dim) → P.N) :=
  {z | (∀ i : Fin C.dim, z (Fin.natAdd 0 i) ∈
      SpecialTransformations.Section8.rawOpenBall (0 : VFType (M := P.N)).val
        (1 : VFType (M := P.N)).val) ∧
    (fun a : Fin C.dim ⊕ Fin 0 => Sum.elim (fun i => z (Fin.natAdd 0 i)) Fin.elim0 a) ∉
      (rawMixedSpace (M := P.N) C.dim 0).preimage
        (Set.range fun a : tubeDefSet P C => (tubeChartDefMap P C a).val)}

theorem missedBallCodes_definable :
    (Set.range (P.e ∘ laurentCoefficientEnumeration)).Definable LRV (missedBallCodes P C) := by
  have hB : ((P.G.real : Set P.N)) = Set.range (P.e ∘ laurentCoefficientEnumeration) := P.hB
  rw [← hB]
  let reidx : Fin C.dim ⊕ Fin 0 → Fin (0 + C.dim) := Sum.elim (fun i => Fin.natAdd 0 i) Fin.elim0
  have hball : (P.G.real : Set P.N).Definable LRV {z : Fin (0 + C.dim) → P.N |
      ∀ i : Fin C.dim, z (Fin.natAdd 0 i) ∈
        SpecialTransformations.Section8.rawOpenBall (0 : VFType (M := P.N)).val
          (1 : VFType (M := P.N)).val} := by
    have h := (ballCodes_definable P C.dim).preimage_comp reidx
    convert h using 1
    ext z
    simp [reidx]
  have him : (P.G.real : Set P.N).Definable LRV {z : Fin (0 + C.dim) → P.N |
      (fun a : Fin C.dim ⊕ Fin 0 => Sum.elim (fun i => z (Fin.natAdd 0 i)) Fin.elim0 a) ∈
        (rawMixedSpace (M := P.N) C.dim 0).preimage
          (Set.range fun a : tubeDefSet P C => (tubeChartDefMap P C a).val)} := by
    let imgSet : Set (Fin C.dim ⊕ Fin 0 → P.N) :=
      (rawMixedSpace (M := P.N) C.dim 0).preimage
        (Set.range fun a : tubeDefSet P C => (tubeChartDefMap P C a).val)
    have h : (P.G.real : Set P.N).Definable LRV
        ((fun z : Fin (0 + C.dim) → P.N => z ∘ reidx) ⁻¹' imgSet) :=
      (tubeChartDefMap P C).definable_image.preimage_comp reidx
    convert h using 1
    ext z
    have hfun : (fun a : Fin C.dim ⊕ Fin 0 => Sum.elim (fun i => z (Fin.natAdd 0 i)) Fin.elim0 a) =
        z ∘ reidx := by
      funext a
      cases a with
      | inl i => rfl
      | inr j => exact j.elim0
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hfun, imgSet]
  exact hball.inter him.compl

end SurjectivityTransfer

end EtaleChart

/-! ### 4. Multivariate Hensel's lemma in `PuiseuxAmbient` (§3.4) -/

/-- **`1`-Lipschitz property (isometry) of `(F, q)` on `ℳ^N`**:
derived directly from the invertible real Jacobian at the origin (`C.EtaleAtOrigin`), with no
unproved hypotheses. -/
theorem GermChart.etale_lipschitz (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin)
    {y y' : Fin C.ambient → VFType (M := P.N)}
    (hy : ∀ l, 1 < Values.vfValueHom (y l)) (hy' : ∀ l, 1 < Values.vfValueHom (y' l))
    (γ : Values.Gamma (M := P.N))
    (hF : ∀ j, γ.val < Values.vfValueHom
      (MvPolynomial.eval y (realPolyN P (C.F j)) - MvPolynomial.eval y' (realPolyN P (C.F j))))
    (hq : ∀ i, γ.val < Values.vfValueHom (realChartMap P C y i - realChartMap P C y' i)) :
    ∀ l, γ.val < Values.vfValueHom (y l - y' l) := by
  by_cases heq : y = y'
  · intro l
    rw [heq, sub_self]
    exact gamma_lt_value_zero γ
  · obtain ⟨l₀, γ₀, hl₀, hmin⟩ := EtaleChart.exists_min_diff_coord P heq
    obtain ⟨idx, hidx⟩ := EtaleChart.exists_combined_le_min_diff P C hC hy hy' hmin hl₀
    have hγ_lt : γ.val < γ₀.val := by
      refine lt_of_lt_of_le ?_ hidx
      dsimp only [GermChart.squareCombined, GermChart.combined]
      refine Fin.addCases (fun j => ?_) (fun i => ?_) (Fin.cast hC.dim_eq.symm idx)
      · simpa only [Fin.append_left] using hF j
      · simpa only [Fin.append_right, realChartMap] using hq i
    intro l
    exact lt_of_lt_of_le hγ_lt (hmin l)

/-- **Injectivity of `(F, q)` on `ℳ^N`** (and in particular injectivity of `q` on `realTube P C`). -/
theorem GermChart.etale_inj (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin)
    {y y' : Fin C.ambient → VFType (M := P.N)}
    (hy : ∀ l, 1 < Values.vfValueHom (y l)) (hy' : ∀ l, 1 < Values.vfValueHom (y' l))
    (hF : ∀ j, MvPolynomial.eval y (realPolyN P (C.F j)) =
      MvPolynomial.eval y' (realPolyN P (C.F j)))
    (hq : realChartMap P C y = realChartMap P C y') :
    y = y' := by
  by_contra hne
  obtain ⟨l₀, γ₀, hl₀, hmin⟩ := EtaleChart.exists_min_diff_coord P hne
  obtain ⟨idx, hidx⟩ := EtaleChart.exists_combined_le_min_diff P C hC hy hy' hmin hl₀
  have hzero : MvPolynomial.eval y (realPolyN P (C.squareCombined hC idx)) -
      MvPolynomial.eval y' (realPolyN P (C.squareCombined hC idx)) = 0 := by
    dsimp only [GermChart.squareCombined, GermChart.combined]
    refine Fin.addCases (fun j => ?_) (fun i => ?_) (Fin.cast hC.dim_eq.symm idx)
    · simp only [Fin.append_left, hF j, sub_self]
    · simp only [Fin.append_right]
      exact sub_eq_zero.mpr (congrFun hq i)
  rw [hzero] at hidx
  exact not_lt_of_ge hidx (gamma_lt_value_zero γ₀)

/-- **Surjectivity of `q : realTube P C → ℳ^d` (Multivariate Hensel's Lemma in `P.N`)**:
proved from the formal power-series inverse on `ℂ⟨⟨t⟩⟩` (`GermChart.puiseux_hensel_and_powerSeries`)
and elementary transfer (`TraceProjection.trace_exists`) along `P.e : Carrier ↪ₑ[LRV] P.N`, with
no unproved hypotheses. -/
theorem GermChart.etale_surj (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin)
    (x : Fin C.dim → VFType (M := P.N)) (hx : x ∈ realMaxBall P C.dim) :
    ∃ y ∈ realTube P C, realChartMap P C y = x := by
  by_contra hno
  let rawX : Fin C.dim → P.N := fun i => (x i).val
  have hbadX : Fin.append (P.e ∘ (Fin.elim0 : Fin 0 → Carrier)) rawX ∈
      EtaleChart.missedBallCodes P C := by
    refine ⟨fun i => ?_, fun him => hno ?_⟩
    · rw [Fin.append_right]
      exact (mem_ball_iff P (x i)).mpr (hx i)
    · obtain ⟨hdom, a, ha⟩ := him
      have hcode_eq :
          (fun b : Fin C.dim ⊕ Fin 0 =>
            Sum.elim (fun i => Fin.append (P.e ∘ (Fin.elim0 : Fin 0 → Carrier)) rawX (Fin.natAdd 0 i))
              Fin.elim0 b) =
            mixedValues (x, (Fin.elim0 : Fin 0 → RVInfinity P.N)) := by
        funext b
        cases b with
        | inl i =>
          simp only [Sum.elim_inl, Fin.append_right]
          rfl
        | inr j => exact j.elim0
      have hdec : (rawMixedSpace (M := P.N) C.dim 0).decode ⟨_, hdom⟩ =
          (x, (Fin.elim0 : Fin 0 → RVInfinity P.N)) := by
        rw [← decode_mixedValues (x, (Fin.elim0 : Fin 0 → RVInfinity P.N))]
        congr 1
        exact Subtype.ext hcode_eq
      rw [hdec] at ha
      have hpair : (realChartMap P C a.val.1, (Fin.elim0 : Fin 0 → RVInfinity P.N)) =
          (x, Fin.elim0) := by
        rw [realChartMap_eq_complex]
        exact ha
      exact ⟨a.val.1, a.property, congrArg Prod.fst hpair⟩
  -- Transfer the counterexample down to the concrete Puiseux model `Carrier`.
  let _ : LRV.Structure Carrier := canonicalInterpret
  obtain ⟨z₀, hz₀⟩ := DiamondIntegral.Section8.TraceProjection.trace_exists
    P.e laurentCoefficientEnumeration (EtaleChart.missedBallCodes_definable P C)
    (Fin.elim0 : Fin 0 → Carrier) ⟨rawX, hbadX⟩
  have hvf₀ : ∀ i : Fin C.dim, sortEval .vf (z₀ i) := by
    intro i
    have hball_i : P.e (z₀ i) ∈ SpecialTransformations.Section8.rawOpenBall
        (0 : VFType (M := P.N)).val (1 : VFType (M := P.N)).val := by
      have h := hz₀.1 i
      rw [Fin.append_right] at h
      exact h
    have hvfN : sortEval .vf (P.e (z₀ i)) := hball_i.2.1
    exact (e_sort P .vf (z₀ i)).mp hvfN
  -- Extract the concrete Puiseux tuple `x₀ : Fin C.dim → Ser` with `z₀ i = Sum.inl (x₀ i)`.
  have hsum : ∀ i : Fin C.dim, ∃ s : Ser, z₀ i = Sum.inl s := by
    intro i
    cases h : z₀ i with
    | inl s => exact ⟨s, rfl⟩
    | inr r =>
      have hv := hvf₀ i
      rw [h] at hv
      exact hv.elim
  choose x₀ hx₀_eq using hsum
  have hx₀_ord : ∀ i : Fin C.dim, (0 : WithTop ℚ) < (x₀ i : HahnSeries ℚ ℂ).orderTop := by
    intro i
    change (0 : WithTop ℚ) < ordS (x₀ i)
    rw [← one_lt_value_eVF_iff P (x₀ i)]
    have hball_i : (eVF P (x₀ i)).val ∈ SpecialTransformations.Section8.rawOpenBall
        (0 : VFType (M := P.N)).val (1 : VFType (M := P.N)).val := by
      have h := hz₀.1 i
      rw [Fin.append_right] at h
      change P.e (Sum.inl (x₀ i)) ∈ _
      rw [← hx₀_eq i]
      exact h
    exact (mem_ball_iff P (eVF P (x₀ i))).mp hball_i
  -- Solve `(F, q)(y₀) = (0, x₀)` in `ℂ⟨⟨t⟩⟩` via the formal power-series inverse.
  obtain ⟨_n, _hn, _u, y₀, _hu0, _hux, hy₀_ord, hy₀_F, hy₀_q, _hy₀_f⟩ :=
    C.puiseux_hensel_and_powerSeries (K := ℂ) hC x₀ hx₀_ord
  -- Push `y₀` into `P.N` via `eVF P` and contradict `hz₀.2`.
  let y : Fin C.ambient → VFType (M := P.N) := fun l => eVF P (y₀ l)
  have heval_push : ∀ p : MvPolynomial (Fin C.ambient) ℝ,
      MvPolynomial.eval y (realPolyN P p) =
        eVF P (MvPolynomial.eval y₀ (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ ℂ)) p)) := by
    intro p
    rw [realPolyN_eq_fN]
    have h := eval_eVF P (complexifyPoly p) y₀
    rw [← MvPolynomial.map_map]
    exact h
  have hy_tube : y ∈ realTube P C := by
    refine ⟨fun l => (one_lt_value_eVF_iff P (y₀ l)).mpr (hy₀_ord l), fun j => ?_⟩
    rw [heval_push (C.F j), hy₀_F j, eVF_zero]
  have hy_q : realChartMap P C y = fun i => eVF P (x₀ i) := by
    funext i
    rw [realChartMap, heval_push (C.q i), hy₀_q i]
  apply hz₀.2
  have hcode_eq :
      (fun a : Fin C.dim ⊕ Fin 0 =>
        Sum.elim (fun i => Fin.append (P.e ∘ (Fin.elim0 : Fin 0 → Carrier)) (P.e ∘ z₀) (Fin.natAdd 0 i))
          Fin.elim0 a) =
        mixedValues (fun i => eVF P (x₀ i), (Fin.elim0 : Fin 0 → RVInfinity P.N)) := by
    funext a
    cases a with
    | inl i =>
      simp only [Sum.elim_inl, Fin.append_right, Function.comp_apply, hx₀_eq i]
      rfl
    | inr j => exact j.elim0
  rw [hcode_eq]
  refine ⟨mixedValues_mem_domain _, ?_⟩
  rw [decode_mixedValues]
  refine ⟨⟨(y, Fin.elim0), hy_tube⟩, ?_⟩
  change (chartMap P (fun i => complexifyPoly (C.q i)) y, (Fin.elim0 : Fin 0 → RVInfinity P.N)) = _
  rw [← realChartMap_eq_complex, hy_q]

/-- Proved `DiamondIntegral.Section8.Truncation.EtaleCoords` for any real `GermChart` with
invertible Jacobian at the origin. -/
theorem GermChart.etaleCoords (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin) :
    EtaleCoords P (fun j => complexifyPoly (C.F j)) (fun i => complexifyPoly (C.q i)) where
  zero i := by rw [complexifyPoly, MvPolynomial.constantCoeff_map, C.origin_q i, map_zero]
  surj x hx := by
    obtain ⟨y, hy, hq⟩ := C.etale_surj P hC x hx
    exact ⟨y, (realTube_eq_complex P C) ▸ hy, (realChartMap_eq_complex P C y) ▸ hq⟩
  lipschitz y y' hy hy' γ hF hq :=
    C.etale_lipschitz P hC hy hy' γ
      (fun j => by simpa only [realPolyN_eq_fN] using hF j)
      (fun i => by simpa only [realChartMap_eq_complex] using hq i)

/-- Proved `DiamondIntegral.Section8.Milnor.EtaleChart` for any real `GermChart` with invertible
Jacobian at the origin. -/
theorem GermChart.etaleChart (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin) :
    DiamondIntegral.Section8.Milnor.EtaleChart P
      (fun j => complexifyPoly (C.F j)) (fun i => complexifyPoly (C.q i)) :=
  (C.etaleCoords P hC).chart

/-- **Hensel bijection on the tube**: `q` induces a bijection `realTube P C ≃ realMaxBall P C.dim`. -/
def GermChart.tubeEquivMaxBall (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin) :
    realTube P C ≃ realMaxBall P C.dim :=
  Equiv.ofBijective
    (fun y => ⟨realChartMap P C y.val, realChartMap_mem_maxBall P C y.property.1⟩)
    ⟨fun y y' h => by
      apply Subtype.ext
      exact C.etale_inj P hC y.property.1 y'.property.1
        (fun j => by rw [y.property.2 j, y'.property.2 j])
        (congrArg Subtype.val h),
     fun x => by
      obtain ⟨y, hy, hq⟩ := C.etale_surj P hC x.val x.property
      exact ⟨⟨y, hy⟩, Subtype.ext hq⟩⟩

@[simp]
theorem GermChart.tubeEquivMaxBall_apply (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin)
    (y : realTube P C) :
    (C.tubeEquivMaxBall P hC y).val = realChartMap P C y.val := rfl

/-! ### 5. Scheme-theoretic `X(𝒪)`, reduction map `π : X(𝒪) → X(𝕂)`, and (3.12) -/

section SchemeReduction

variable (P : PuiseuxAmbient)

/-- The valuation ring `𝒪` of the ambient valued field `VF P.N`. -/
abbrev ambientValuationRing : Type :=
  (Values.presentationValuation (M := P.N)).valuationSubring

/-- The residue field `𝕂` of the ambient valuation ring `𝒪`. -/
abbrev ambientResidueField : Type :=
  IsLocalRing.ResidueField (ambientValuationRing P)

theorem presentationValuation_le_one_iff (x : VFType (M := P.N)) :
    Values.presentationValuation (M := P.N) x ≤ 1 ↔ 1 ≤ Values.vfValueHom x := by
  have h1 : (1 : Values.presentationType (M := P.N)) =
      Values.presentationValuation (M := P.N) (1 : VFType (M := P.N)) := (map_one _).symm
  rw [h1, ← Values.presentation_compatible, Values.vf_pred_iff_gamma_le, map_one]

theorem presentationValuation_lt_one_iff (x : VFType (M := P.N)) :
    Values.presentationValuation (M := P.N) x < 1 ↔ 1 < Values.vfValueHom x := by
  rw [← not_le, ← not_le]
  have h1 : (1 : Values.presentationType (M := P.N)) =
      Values.presentationValuation (M := P.N) (1 : VFType (M := P.N)) := (map_one _).symm
  rw [h1, ← Values.presentation_compatible, Values.vf_pred_iff_gamma_le, map_one]

theorem mem_maximalIdeal_ambientValuationRing_iff (a : ambientValuationRing P) :
    a ∈ IsLocalRing.maximalIdeal (ambientValuationRing P) ↔ 1 < Values.vfValueHom a.val := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← presentationValuation_lt_one_iff]
  constructor
  · intro hnu
    have hle : Values.presentationValuation (M := P.N) a.val ≤ 1 := a.property
    refine lt_of_le_of_ne hle fun heq => hnu ?_
    have ha0 : a.val ≠ 0 := by
      intro h0
      rw [h0, map_zero] at heq
      exact zero_ne_one heq
    have hinv_mem : a.val⁻¹ ∈ (Values.presentationValuation (M := P.N)).valuationSubring := by
      change Values.presentationValuation (M := P.N) a.val⁻¹ ≤ 1
      rw [map_inv₀, heq, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨a.val⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  · intro hlt hu
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    have hmul : Values.presentationValuation (M := P.N) a.val *
        Values.presentationValuation (M := P.N) b.val = 1 := by
      rw [← map_mul]
      have h1 : a.val * b.val = 1 := congrArg Subtype.val hb
      rw [h1, map_one]
    have hle : Values.presentationValuation (M := P.N) a.val *
        Values.presentationValuation (M := P.N) b.val ≤
        Values.presentationValuation (M := P.N) a.val * 1 :=
      mul_le_mul_of_nonneg_left b.property zero_le
    rw [hmul, mul_one] at hle
    exact not_lt_of_ge hle hlt

theorem residue_eq_zero_iff (a : ambientValuationRing P) :
    IsLocalRing.residue (ambientValuationRing P) a = 0 ↔ 1 < Values.vfValueHom a.val := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_residue, mem_maximalIdeal_ambientValuationRing_iff]

/-- The `ℝ`-algebra structure on `𝒪 = ambientValuationRing P` induced by `ambientRealFieldHom P`. -/
def ambientRealToValuationRing : ℝ →+* ambientValuationRing P where
  toFun r := ⟨ambientRealFieldHom P r,
    (presentationValuation_le_one_iff P _).mpr (real_value_ge P r)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[instance_reducible]
def ambientValuationRingAlgebra : Algebra ℝ (ambientValuationRing P) :=
  (ambientRealToValuationRing P).toAlgebra

@[instance_reducible]
def ambientResidueFieldAlgebra : Algebra ℝ (ambientResidueField P) :=
  ((IsLocalRing.residue (ambientValuationRing P)).comp (ambientRealToValuationRing P)).toAlgebra

attribute [local instance] ambientValuationRingAlgebra ambientResidueFieldAlgebra

/-- The set `X(𝒪)` of `𝒪`-valued points of a variety `X` over `ℝ`:
morphisms `Spec 𝒪 ⟶ X` over `Spec ℝ`. -/
abbrev ValuationRingPoint (X : Variety.Object ℝ) : Type :=
  {x : Spec (.of (ambientValuationRing P)) ⟶ X.scheme //
    x ≫ X.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientValuationRing P)))}

/-- The set `X(𝕂)` of `𝕂`-valued points of a variety `X` over `ℝ`:
morphisms `Spec 𝕂 ⟶ X` over `Spec ℝ`. -/
abbrev ResidueFieldPoint (X : Variety.Object ℝ) : Type :=
  {x : Spec (.of (ambientResidueField P)) ⟶ X.scheme //
    x ≫ X.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientResidueField P)))}

/-- Pushforward of `𝒪`-points along a morphism of varieties over `ℝ`. -/
def valuationRingPointMap {X Y : Variety.Object ℝ} (f : Variety.Morphism X Y)
    (x : ValuationRingPoint P X) : ValuationRingPoint P Y :=
  ⟨x.val ≫ f.hom, by rw [Category.assoc, f.overBase, x.property]⟩

/-- The reduction map `π : X(𝒪) → X(𝕂)` of §3.4: precomposition with `Spec 𝕂 ⟶ Spec 𝒪`. -/
def reductionMap (X : Variety.Object ℝ) (x : ValuationRingPoint P X) :
    ResidueFieldPoint P X :=
  ⟨Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P))) ≫ x.val, by
    rw [Category.assoc, x.property, ← Spec.map_comp]
    rfl⟩

/-- The image of an `ℝ`-rational point `z ∈ X(ℝ)` in `X(𝕂)`. -/
def residuePointOfReal {X : Variety.Object ℝ} (z : Variety.Point X) :
    ResidueFieldPoint P X :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientResidueField P))) ≫ z.val, by
    rw [Category.assoc, z.property, Category.comp_id]⟩

/-- The reduction fiber `{x ∈ X(𝒪) | π(x) = z}` at an `ℝ`-rational point `z ∈ X(ℝ)`. -/
abbrev reductionFiber (X : Variety.Object ℝ) (z : Variety.Point X) : Type :=
  {x : ValuationRingPoint P X // reductionMap P X x = residuePointOfReal P z}

/-- Evaluate an `A`-point of an affine variety `W` as an `ℝ`-algebra homomorphism `Γ(W, ⊤) →ₐ[ℝ] A`. -/
def affineRingPointEquiv (W : Variety.Object ℝ) [IsAffine W.scheme]
    (A : Type) [CommRing A] [Algebra ℝ A] :
    {x : Spec (.of A) ⟶ W.scheme //
      x ≫ W.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ A))} ≃
      (Γ(W.scheme, ⊤) →ₐ[ℝ] A) where
  toFun x :=
    { toRingHom := (x.val.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom).hom
      commutes' := fun c => by
        have hcomp :
            ((Scheme.ΓSpecIso (.of ℝ)).inv ≫ W.toBase.appTop) ≫
                (x.val.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) =
              CommRingCat.ofHom (algebraMap ℝ A) := by
          rw [Category.assoc, ← Category.assoc W.toBase.appTop, ← Scheme.Hom.comp_appTop,
            x.property, ← Category.assoc]
          have hnat := Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (algebraMap ℝ A))
          rw [← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact congrArg (fun m : CommRingCat.of ℝ ⟶ CommRingCat.of A => m c) hcomp }
  invFun α :=
    ⟨Spec.map (CommRingCat.ofHom α.toRingHom) ≫ W.scheme.isoSpec.inv, by
      rw [Category.assoc, ← Variety.RealPointComparison.coordinateSpec_toBase W, ← Spec.map_comp]
      have hmap :
          CommRingCat.ofHom (algebraMap ℝ Γ(W.scheme, ⊤)) ≫ CommRingCat.ofHom α.toRingHom =
            CommRingCat.ofHom (algebraMap ℝ A) := by
        ext c
        exact α.commutes c
      rw [hmap]⟩
  left_inv x := by
    apply Subtype.ext
    change Spec.map (x.val.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) ≫ W.scheme.isoSpec.inv = x.val
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom (.of A),
      Scheme.isoSpec_hom_naturality x.val, Category.assoc,
      W.scheme.isoSpec.hom_inv_id, Category.comp_id]
  right_inv α := by
    apply Variety.RealPointComparison.specMapAlgHom_injective
    let xval : Spec (.of A) ⟶ W.scheme :=
      Spec.map (CommRingCat.ofHom α.toRingHom) ≫ W.scheme.isoSpec.inv
    change Spec.map (xval.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) =
      Spec.map (CommRingCat.ofHom α.toRingHom)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom (.of A), Scheme.isoSpec_hom_naturality xval]
    dsimp only [xval]
    rw [Category.assoc, W.scheme.isoSpec.inv_hom_id]
    exact Category.comp_id _

/-- Naturality of `affineRingPointEquiv` with respect to morphisms of affine varieties. -/
theorem affineRingPointEquiv_map {W Y : Variety.Object ℝ} [IsAffine W.scheme] [IsAffine Y.scheme]
    (A : Type) [CommRing A] [Algebra ℝ A] (f : Variety.Morphism W Y)
    (x : {x : Spec (.of A) ⟶ W.scheme //
      x ≫ W.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ A))}) :
    affineRingPointEquiv Y A ⟨x.val ≫ f.hom, by rw [Category.assoc, f.overBase, x.property]⟩ =
      (affineRingPointEquiv W A x).comp (Variety.RealPointComparison.affineAlgebraMap f) := by
  ext a
  change ((x.val ≫ f.hom).appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) a =
    (x.val.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) (f.hom.appTop a)
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Naturality of `affineRingPointEquiv` with respect to an `ℝ`-algebra homomorphism `φ : A →ₐ[ℝ] B`. -/
theorem affineRingPointEquiv_baseChange (W : Variety.Object ℝ) [IsAffine W.scheme]
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₐ[ℝ] B)
    (x : {x : Spec (.of A) ⟶ W.scheme //
      x ≫ W.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ A))}) :
    affineRingPointEquiv W B
      ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.val, by
        rw [Category.assoc, x.property, ← Spec.map_comp]
        congr 1
        ext c
        exact φ.commutes c⟩ =
      φ.comp (affineRingPointEquiv W A x) := by
  ext a
  change ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.val).appTop ≫
      (Scheme.ΓSpecIso (.of B)).hom) a =
    φ ((x.val.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom) a)
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)
  rw [hnat]
  rfl

/-- The ambient field value `f(x) ∈ VF P.N` of a morphism `f : X → 𝔸¹_ℝ` at `x ∈ X(𝒪)`. -/
def evalMorphismAtPoint (g : SmoothGerm) (x : ValuationRingPoint P g.X) : VFType (M := P.N) :=
  ((affineRingPointEquiv (affineLine ℝ) (ambientValuationRing P)
      (valuationRingPointMap P g.f x))
    (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ 1 (MvPolynomial.X 0))).val

/-- **Equation (3.12): the nonarchimedean Milnor fiber of `f`**:
the set `𝒳 = {x ∈ X(𝒪) | rv(f(x)) = rv(t), π(x) = z}` of (3.12), where `π` is the reduction map
`X(𝒪) → X(𝕂)`. -/
def schemeMilnorFiber (g : SmoothGerm) : Set (ValuationRingPoint P g.X) :=
  {x | rv P.N (evalMorphismAtPoint P g x) = rv P.N (tN P) ∧
    reductionMap P g.X x = residuePointOfReal P g.z}

/-- Every `𝒪`-point of `X` reducing to `z` factors uniquely through any open neighborhood `V` of `z`
(because `Spec 𝒪` is local, so every prime ideal specializes to the closed point). -/
theorem reductionFiber_range_subset_open {X : Variety.Object ℝ} {z : Variety.Point X}
    {V : X.scheme.Opens} (hzV : z.val.base (default : PrimeSpectrum ℝ) ∈ V)
    (x : reductionFiber P X z) :
    Set.range x.val.val.base ⊆ (V : Set X.scheme) := by
  rintro _ ⟨𝔭, rfl⟩
  let 𝔪 : PrimeSpectrum (ambientValuationRing P) :=
    IsLocalRing.closedPoint (ambientValuationRing P)
  have hclosed_img :
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P)))).base
        (default : PrimeSpectrum (ambientResidueField P)) = 𝔪 := by
    apply PrimeSpectrum.ext
    have hbot : (default : PrimeSpectrum (ambientResidueField P)).asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top (default : PrimeSpectrum (ambientResidueField P)).asIdeal with h | h
      · exact h
      · exact absurd h (default : PrimeSpectrum (ambientResidueField P)).isPrime.ne_top
    change Ideal.comap (IsLocalRing.residue (ambientValuationRing P))
        (default : PrimeSpectrum (ambientResidueField P)).asIdeal =
      IsLocalRing.maximalIdeal (ambientValuationRing P)
    rw [hbot, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
  have hclosed_mem : x.val.val.base 𝔪 ∈ V := by
    rw [← hclosed_img]
    have hcomp : x.val.val.base
        ((Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P)))).base
          (default : PrimeSpectrum (ambientResidueField P))) =
        (reductionMap P X x.val).val.base (default : PrimeSpectrum (ambientResidueField P)) := rfl
    rw [hcomp, x.property]
    change z.val.base
      ((Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientResidueField P)))).base
        (default : PrimeSpectrum (ambientResidueField P))) ∈ V
    have huniq :
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientResidueField P)))).base
          (default : PrimeSpectrum (ambientResidueField P)) = (default : PrimeSpectrum ℝ) :=
      Subsingleton.elim _ _
    rw [huniq]
    exact hzV
  exact (IsLocalRing.specializes_closedPoint 𝔭).mem_open
    (V.isOpen.preimage x.val.val.base.hom.continuous) hclosed_mem

/-- Lift a point of the reduction fiber `{x ∈ X(𝒪) | π(x) = z}` into the open affine neighborhood
`W` of a chart presenting the germ. -/
private def PresentsGerm.liftToOpen {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (x : reductionFiber P g.X g.z) :
    ValuationRingPoint P (Variety.openObject g.X hP.openNeigh) :=
  letI : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let hsub : Set.range x.val.val.base ⊆ Set.range (Variety.openInclusion g.X hP.openNeigh).hom := by
    rw [Variety.openInclusion_range]
    exact reductionFiber_range_subset_open P hP.mem_open x
  ⟨IsOpenImmersion.lift (Variety.openInclusion g.X hP.openNeigh).hom x.val.val hsub, by
    change IsOpenImmersion.lift (Variety.openInclusion g.X hP.openNeigh).hom x.val.val hsub ≫
        (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.X.toBase = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact x.val.property⟩

private theorem PresentsGerm.liftToOpen_fac {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (x : reductionFiber P g.X g.z) :
    (hP.liftToOpen P x).val ≫ (Variety.openInclusion g.X hP.openNeigh).hom = x.val.val := by
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  exact IsOpenImmersion.lift_fac _ _ _

/-- The forward coordinate map `{x ∈ X(𝒪) | π(x) = z} → realTube P C` of a certified chart. -/
private def PresentsGerm.reductionFiberToTube {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (x : reductionFiber P g.X g.z) : realTube P C :=
  let W := Variety.openObject g.X hP.openNeigh
  letI : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  letI : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let α : Γ(W.scheme, ⊤) →ₐ[ℝ] ambientValuationRing P :=
    affineRingPointEquiv W (ambientValuationRing P) (hP.liftToOpen P x)
  let yO : Fin C.ambient → ambientValuationRing P := fun l => α (hP.coordMap (MvPolynomial.X l))
  let y : Fin C.ambient → VFType (M := P.N) := fun l => (yO l).val
  have hcomp_eval : ∀ p : MvPolynomial (Fin C.ambient) ℝ,
      MvPolynomial.eval y (realPolyN P p) = (α (hP.coordMap p)).val := by
    intro p
    have hα_eq : α.comp hP.coordMap = MvPolynomial.aeval yO := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
    have h1 : α (hP.coordMap p) = MvPolynomial.aeval yO p := AlgHom.congr_fun hα_eq p
    rw [h1, MvPolynomial.aeval_def, realPolyN, MvPolynomial.eval_map]
    let coeHom : ambientValuationRing P →+* VFType (M := P.N) :=
      (Values.presentationValuation (M := P.N)).valuationSubring.subtype
    change MvPolynomial.eval₂ (coeHom.comp (ambientRealToValuationRing P)) (coeHom ∘ yO) p =
      coeHom (MvPolynomial.eval₂ (ambientRealToValuationRing P) yO p)
    exact (MvPolynomial.eval₂_comp_left coeHom (ambientRealToValuationRing P) yO p).symm
  have hyM : ∀ l, 1 < Values.vfValueHom (y l) := by
    intro l
    rw [← residue_eq_zero_iff P (yO l)]
    let resAlg : ambientValuationRing P →ₐ[ℝ] ambientResidueField P :=
      { toRingHom := IsLocalRing.residue (ambientValuationRing P)
        commutes' := fun _ => rfl }
    let zWF := Variety.pointEquivFieldPoint W hP.pointInOpen
    have hredW : reductionMap P W (hP.liftToOpen P x) = residuePointOfReal P hP.pointInOpen := by
      apply Subtype.ext
      apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
      change (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P))) ≫
          (hP.liftToOpen P x).val) ≫ (Variety.openInclusion g.X hP.openNeigh).hom =
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientResidueField P))) ≫
          hP.pointInOpen.val) ≫ (Variety.openInclusion g.X hP.openNeigh).hom
      rw [Category.assoc, hP.liftToOpen_fac P x, Category.assoc]
      have hpt : hP.pointInOpen.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom = g.z.val :=
        congrArg Subtype.val hP.pointInOpen_map
      rw [hpt]
      exact congrArg Subtype.val x.property
    have hbc := affineRingPointEquiv_baseChange W resAlg (hP.liftToOpen P x)
    have hbc_z := affineRingPointEquiv_baseChange W
      (Algebra.ofId ℝ (ambientResidueField P)) zWF
    have heq_alg : resAlg.comp α =
        (Algebra.ofId ℝ (ambientResidueField P)).comp
          (Variety.RealPointComparison.affinePointEquiv W hP.pointInOpen) := by
      rw [← hbc]
      have hl :
          (⟨Spec.map (CommRingCat.ofHom resAlg.toRingHom) ≫ (hP.liftToOpen P x).val, _⟩ :
            ResidueFieldPoint P W) =
          (⟨Spec.map (CommRingCat.ofHom (Algebra.ofId ℝ (ambientResidueField P)).toRingHom) ≫
              zWF.val, _⟩ : ResidueFieldPoint P W) := hredW
      rw [hl, hbc_z]
      rfl
    have hval := AlgHom.congr_fun heq_alg (hP.coordMap (MvPolynomial.X l))
    simp only [AlgHom.comp_apply, Algebra.ofId_apply] at hval
    rw [hP.point_at_origin, MvPolynomial.constantCoeff_X, map_zero] at hval
    exact hval
  have hyF : ∀ j, MvPolynomial.eval y (realPolyN P (C.F j)) = 0 := by
    intro j
    rw [hcomp_eval (C.F j)]
    have h0 : hP.coordMap (C.F j) = 0 := by
      have hmem : C.F j ∈ RingHom.ker hP.coordMap.toRingHom := by
        rw [hP.coordMap_ker]
        exact Ideal.subset_span ⟨j, rfl⟩
      exact hmem
    rw [h0, map_zero]
    rfl
  ⟨y, hyM, hyF⟩

/-- The `ℝ`-algebra homomorphism `Γ(W, ⊤) →ₐ[ℝ] 𝒪` corresponding to a point `y` of `realTube P C`. -/
private def PresentsGerm.tubeToAlgHom {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (y : realTube P C) :
    Γ((Variety.openObject g.X hP.openNeigh).scheme, ⊤) →ₐ[ℝ] ambientValuationRing P :=
  let yO : Fin C.ambient → ambientValuationRing P :=
    fun l => ⟨y.val l, (presentationValuation_le_one_iff P _).mpr (y.property.1 l).le⟩
  have hF_O : ∀ j, MvPolynomial.aeval yO (C.F j) = 0 := by
    intro j
    apply Subtype.ext
    let coeHom : ambientValuationRing P →+* VFType (M := P.N) :=
      (Values.presentationValuation (M := P.N)).valuationSubring.subtype
    change coeHom (MvPolynomial.eval₂ (ambientRealToValuationRing P) yO (C.F j)) = 0
    rw [MvPolynomial.eval₂_comp_left coeHom (ambientRealToValuationRing P) yO (C.F j)]
    have hcomp : coeHom.comp (ambientRealToValuationRing P) = ambientRealFieldHom P := rfl
    have hvars : (coeHom ∘ yO) = y.val := rfl
    rw [hcomp, hvars, ← MvPolynomial.eval_map]
    exact y.property.2 j
  have hker_le : RingHom.ker hP.coordMap.toRingHom ≤
      RingHom.ker (MvPolynomial.aeval yO : MvPolynomial (Fin C.ambient) ℝ →ₐ[ℝ]
        ambientValuationRing P).toRingHom := by
    rw [hP.coordMap_ker, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hF_O j
  { toRingHom :=
      hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective
        ⟨(MvPolynomial.aeval yO).toRingHom, hker_le⟩
    commutes' := fun r => by
      have h1 : hP.coordMap.toRingHom (MvPolynomial.C r) =
          algebraMap ℝ Γ((Variety.openObject g.X hP.openNeigh).scheme, ⊤) r :=
        hP.coordMap.commutes r
      rw [← h1]
      change (hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective
          ⟨(MvPolynomial.aeval yO).toRingHom, hker_le⟩)
        (hP.coordMap.toRingHom (MvPolynomial.C r)) = algebraMap ℝ (ambientValuationRing P) r
      rw [RingHom.liftOfSurjective_comp_apply]
      exact MvPolynomial.aeval_C yO r }

private theorem PresentsGerm.tubeToAlgHom_coord {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (y : realTube P C) (p : MvPolynomial (Fin C.ambient) ℝ) :
    hP.tubeToAlgHom P y (hP.coordMap p) =
      MvPolynomial.aeval (fun l => (⟨y.val l,
        (presentationValuation_le_one_iff P _).mpr (y.property.1 l).le⟩ :
        ambientValuationRing P)) p :=
  RingHom.liftOfSurjective_comp_apply hP.coordMap.toRingHom hP.coordMap_surjective _ p

/-- For any certified chart `PresentsGerm g C`, the reduction fiber `{x ∈ X(𝒪) | π(x) = z}` is
canonically in bijection with the coordinate tube `realTube P C = {y ∈ ℳ^N | F(y) = 0}`. -/
def PresentsGerm.reductionFiberEquivTube {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) :
    reductionFiber P g.X g.z ≃ realTube P C :=
  let W := Variety.openObject g.X hP.openNeigh
  letI : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  letI : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let resAlg : ambientValuationRing P →ₐ[ℝ] ambientResidueField P :=
    { toRingHom := IsLocalRing.residue (ambientValuationRing P)
      commutes' := fun _ => rfl }
  let zWF := Variety.pointEquivFieldPoint W hP.pointInOpen
  let fromTube (y : realTube P C) : reductionFiber P g.X g.z :=
    let yO : Fin C.ambient → ambientValuationRing P :=
      fun l => ⟨y.val l, (presentationValuation_le_one_iff P _).mpr (y.property.1 l).le⟩
    let α : Γ(W.scheme, ⊤) →ₐ[ℝ] ambientValuationRing P := hP.tubeToAlgHom P y
    let xW : ValuationRingPoint P W := (affineRingPointEquiv W (ambientValuationRing P)).symm α
    let xX : ValuationRingPoint P g.X :=
      valuationRingPointMap P (Variety.openInclusion g.X hP.openNeigh) xW
    have hx_red : reductionMap P g.X xX = residuePointOfReal P g.z := by
      have hredW : reductionMap P W xW = residuePointOfReal P hP.pointInOpen := by
        apply (affineRingPointEquiv W (ambientResidueField P)).injective
        have hbc := affineRingPointEquiv_baseChange W resAlg xW
        have hbc_z := affineRingPointEquiv_baseChange W
          (Algebra.ofId ℝ (ambientResidueField P)) zWF
        have hxW_eq : affineRingPointEquiv W (ambientValuationRing P) xW = α :=
          (affineRingPointEquiv W (ambientValuationRing P)).apply_symm_apply α
        apply AlgHom.ext
        intro s
        obtain ⟨p, rfl⟩ := hP.coordMap_surjective s
        have hL := AlgHom.congr_fun hbc (hP.coordMap p)
        have hR := AlgHom.congr_fun hbc_z (hP.coordMap p)
        change (affineRingPointEquiv W (ambientResidueField P)
            (reductionMap P W xW)) (hP.coordMap p) =
          (affineRingPointEquiv W (ambientResidueField P)
            (residuePointOfReal P hP.pointInOpen)) (hP.coordMap p)
        rw [show reductionMap P W xW =
          ⟨Spec.map (CommRingCat.ofHom resAlg.toRingHom) ≫ xW.val, _⟩ from rfl]
        rw [show residuePointOfReal P hP.pointInOpen =
          ⟨Spec.map (CommRingCat.ofHom (Algebra.ofId ℝ (ambientResidueField P)).toRingHom) ≫
            zWF.val, _⟩ from rfl]
        rw [hL, hR, AlgHom.comp_apply, AlgHom.comp_apply, hxW_eq, hP.tubeToAlgHom_coord P y p,
          show affineRingPointEquiv W ℝ zWF (hP.coordMap p) = MvPolynomial.constantCoeff p from
            hP.point_at_origin p]
        have hcomp0 : resAlg.comp (MvPolynomial.aeval yO) =
            (Algebra.ofId ℝ (ambientResidueField P)).comp
              (MvPolynomial.aeval (0 : Fin C.ambient → ℝ)) := by
          apply MvPolynomial.algHom_ext
          intro l
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.zero_apply, map_zero]
          exact (residue_eq_zero_iff P (yO l)).mpr (y.property.1 l)
        have hp0 := AlgHom.congr_fun hcomp0 p
        simp only [AlgHom.comp_apply, Algebra.ofId_apply] at hp0
        rw [hp0]
        change algebraMap ℝ (ambientResidueField P)
            ((MvPolynomial.aeval (0 : Fin C.ambient → ℝ)) p) =
          algebraMap ℝ (ambientResidueField P) (MvPolynomial.constantCoeff p)
        congr 1
        change MvPolynomial.eval₂Hom (RingHom.id ℝ) 0 p = MvPolynomial.constantCoeff p
        rw [MvPolynomial.eval₂Hom_zero_apply]
        rfl
      apply Subtype.ext
      change Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P))) ≫
          xW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientResidueField P))) ≫ g.z.val
      have hredW_val :
          Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P))) ≫ xW.val =
            Spec.map (CommRingCat.ofHom (algebraMap ℝ (ambientResidueField P))) ≫ hP.pointInOpen.val :=
        congrArg Subtype.val hredW
      rw [← Category.assoc, hredW_val, Category.assoc]
      have hpt : hP.pointInOpen.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom = g.z.val :=
        congrArg Subtype.val hP.pointInOpen_map
      rw [hpt]
    ⟨xX, hx_red⟩
  { toFun := hP.reductionFiberToTube P
    invFun := fromTube
    left_inv := by
      intro x
      apply Subtype.ext
      apply Subtype.ext
      dsimp only [fromTube, valuationRingPointMap]
      let α := affineRingPointEquiv W (ambientValuationRing P) (hP.liftToOpen P x)
      have hα : hP.tubeToAlgHom P (hP.reductionFiberToTube P x) = α := by
        apply AlgHom.ext
        intro s
        obtain ⟨p, rfl⟩ := hP.coordMap_surjective s
        rw [hP.tubeToAlgHom_coord P (hP.reductionFiberToTube P x) p]
        have heq : α.comp hP.coordMap =
            MvPolynomial.aeval (fun l => (⟨(hP.reductionFiberToTube P x).val l,
              (presentationValuation_le_one_iff P _).mpr
                ((hP.reductionFiberToTube P x).property.1 l).le⟩ :
              ambientValuationRing P)) := by
          apply MvPolynomial.algHom_ext
          intro l
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
          exact Subtype.ext rfl
        exact (AlgHom.congr_fun heq p).symm
      rw [hα, (affineRingPointEquiv W (ambientValuationRing P)).symm_apply_apply]
      exact hP.liftToOpen_fac P x
    right_inv := by
      intro y
      apply Subtype.ext
      funext l
      dsimp only [PresentsGerm.reductionFiberToTube, fromTube]
      have hlift : hP.liftToOpen P
          ⟨valuationRingPointMap P (Variety.openInclusion g.X hP.openNeigh)
            ((affineRingPointEquiv W (ambientValuationRing P)).symm (hP.tubeToAlgHom P y)),
            (fromTube y).property⟩ =
          (affineRingPointEquiv W (ambientValuationRing P)).symm (hP.tubeToAlgHom P y) := by
        apply Subtype.ext
        apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
        exact hP.liftToOpen_fac P _
      rw [hlift, (affineRingPointEquiv W (ambientValuationRing P)).apply_symm_apply,
        hP.tubeToAlgHom_coord P y (MvPolynomial.X l), MvPolynomial.aeval_X] }

/-- **Hensel's lemma for an étale chart on a smooth real germ (§3.4)**:
the étale chart `q` maps the points of `X(𝒪)` reducing to `z` bijectively onto `ℳ^d`.

Constructed as the composition of `PresentsGerm.reductionFiberEquivTube` and
`GermChart.tubeEquivMaxBall`, with no unproved hypotheses. -/
def PresentsGerm.hensel_reductionFiber_equiv {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) :
    reductionFiber P g.X g.z ≃ realMaxBall P C.dim :=
  (hP.reductionFiberEquivTube P).trans (C.tubeEquivMaxBall P hP.etaleAtOrigin)

/-- Under `PresentsGerm.reductionFiberEquivTube`, the scheme-theoretic value `f(x)` agrees with the
polynomial evaluation `C.f(y)` on the tube. -/
theorem PresentsGerm.evalMorphismAtPoint_eq_eval {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (x : reductionFiber P g.X g.z) :
    evalMorphismAtPoint P g x.val =
      MvPolynomial.eval (hP.reductionFiberEquivTube P x).val (realPolyN P C.f) := by
  let W := Variety.openObject g.X hP.openNeigh
  let _ : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let xW : ValuationRingPoint P W := hP.liftToOpen P x
  have hfac : valuationRingPointMap P g.f x.val =
      valuationRingPointMap P (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) xW := by
    apply Subtype.ext
    change x.val.val ≫ g.f.hom =
      xW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.f.hom
    rw [← Category.assoc, hP.liftToOpen_fac P x]
  rw [evalMorphismAtPoint, hfac]
  rw [show valuationRingPointMap P (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) xW =
    ⟨xW.val ≫ (g.f.comp (Variety.openInclusion g.X hP.openNeigh)).hom, _⟩ from rfl]
  rw [affineRingPointEquiv_map (ambientValuationRing P)
      (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) xW,
    AlgHom.comp_apply, ← hP.f_presented]
  let α := affineRingPointEquiv W (ambientValuationRing P) xW
  let yO : Fin C.ambient → ambientValuationRing P := fun l => α (hP.coordMap (MvPolynomial.X l))
  have hα_eq : α.comp hP.coordMap = MvPolynomial.aeval yO := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  have h1 : α (hP.coordMap C.f) = MvPolynomial.aeval yO C.f := AlgHom.congr_fun hα_eq C.f
  change (α (hP.coordMap C.f)).val = _
  rw [h1, MvPolynomial.aeval_def, realPolyN, MvPolynomial.eval_map]
  let coeHom : ambientValuationRing P →+* VFType (M := P.N) :=
    (Values.presentationValuation (M := P.N)).valuationSubring.subtype
  have hcomp : coeHom.comp (ambientRealToValuationRing P) = ambientRealFieldHom P := rfl
  have hvars : (coeHom ∘ yO) = (hP.reductionFiberEquivTube P x).val := rfl
  rw [← hcomp, ← hvars]
  exact MvPolynomial.eval₂_comp_left coeHom (ambientRealToValuationRing P) yO C.f

/-- **Identification of the scheme-theoretic Milnor fiber (3.12) with its image in `ℳ^d`**:
an `𝒪`-point `x ∈ {x ∈ X(𝒪) | π(x) = z}` lies in `schemeMilnorFiber P g` if and only if its
image `u = q(x) ∈ ℳ^d` under `hensel_reductionFiber_equiv` lies in the coordinate Milnor set
`∃ y ∈ realTube P C, rv(f(y)) = rv(t) ∧ q(y) = u`. -/
theorem PresentsGerm.mem_schemeMilnorFiber_iff {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (x : reductionFiber P g.X g.z) :
    x.val ∈ schemeMilnorFiber P g ↔
      ∃ y ∈ realTube P C,
        rv P.N (MvPolynomial.eval y (realPolyN P C.f)) = rv P.N (tN P) ∧
        realChartMap P C y = (hP.hensel_reductionFiber_equiv P x).val := by
  constructor
  · intro hx
    refine ⟨(hP.reductionFiberEquivTube P x).val, (hP.reductionFiberEquivTube P x).property, ?_, rfl⟩
    rw [← hP.evalMorphismAtPoint_eq_eval P x]
    exact hx.1
  · rintro ⟨y, hy, hfy, hqy⟩
    refine ⟨?_, x.property⟩
    have hy_eq : y = (hP.reductionFiberEquivTube P x).val :=
      C.etale_inj P hP.etaleAtOrigin hy.1 (hP.reductionFiberEquivTube P x).property.1
        (fun j => by rw [hy.2 j, (hP.reductionFiberEquivTube P x).property.2 j]) hqy
    rw [hP.evalMorphismAtPoint_eq_eval P x, ← hy_eq]
    exact hfy

end SchemeReduction

end MotivicMilnor.Section3
