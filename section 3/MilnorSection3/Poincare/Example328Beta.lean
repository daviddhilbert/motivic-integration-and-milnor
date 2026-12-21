import MilnorSection3.Poincare.CircleValues
import MilnorSection3.Poincare.RealPuiseuxClosed
import MilnorSection3.Dihedral
import HilbertMathlib.Foundation.Series.PuiseuxAlgebraicClosedness

/-!
# Section 3 · Example 3.28: real closedness of `ℝ⟨⟨t⟩⟩` and `β^{ℝ⟨⟨t⟩⟩}([X]) = 1 + u`

This file formalizes the virtual Poincaré polynomial computation over the field `ℝ⟨⟨t⟩⟩`
(`RealPuiseux`) of real Puiseux series in Example 3.28 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin):

* `RealPuiseux` carries the order topology (`OrderTopology RealPuiseux`) and is proved to be a
  real closed field (`IsRealClosed RealPuiseux`) from the algebraic closedness of `ComplexPuiseux`
  (`DiamondIntegral.Section5.puiseuxAlgebraicallyClosed`), coefficientwise complex conjugation
  (`puiseuxConj`), and the square characterization of nonnegativity
  (`realPuiseux_nonneg_iff_isSquare`);
* for the plane curve `X = {(x, y) ∈ ℝ⟨⟨t⟩⟩² | x⁶ + x²y² + y⁶ = t}` (`example328PuiseuxCurve`):
  - `X ⊆ M(ℝ⟨⟨t⟩⟩)²`, where `M(ℝ⟨⟨t⟩⟩)` is the maximal ideal of the valuation ring of `ℝ⟨⟨t⟩⟩`,
    and hence `X` is closed and coordinate-bounded;
  - the polynomial `x⁶ + x²y² + y⁶ - t` is irreducible over `ℝ⟨⟨t⟩⟩` (since `t ≠ 0, 1/27`) and
    generates the vanishing ideal `I(X)`;
  - `X` is nonsingular of dimension `1` (its gradient never vanishes on `X`, so the Jacobian rank
    is `1` at every point of `X`);
  - `X` is semialgebraically homeomorphic to the unit circle `S¹ ⊆ ℝ⟨⟨t⟩⟩²` via radial projection
    (along each ray from the origin, the defining polynomial is strictly increasing in the radius
    and its graph is quantifier-free semialgebraic);
* consequently, from `Theorem323Hypothesis RealPuiseux`, `Semialgebraic.TarskiSeidenberg
  RealPuiseux`, and `SemialgebraicCircleHomologyHypothesis RealPuiseux`, we obtain
  `β^{ℝ⟨⟨t⟩⟩}([X]) = 1 + u`.

## Namespace conventions

* Auxiliary algebraic, valuation, irreducibility, and semialgebraic radial-homeomorphism lemmas
  live in `MotivicMilnor.Section3.Example328Beta`.
* The `RealPuiseux` real-closed/order-topology instances, `realPuiseuxUniformizer`,
  `realPuiseuxMaximalIdeal`, `example328PuiseuxCurve`, and the paper statements for Example 3.28 live
  in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false

noncomputable section

open Classical HahnSeries
open DiamondIntegral.Section5
open scoped BigOperators

open scoped MotivicMilnor.Section3.RealPuiseuxClosed

namespace MotivicMilnor.Section3

/-! ### Order topology, real closedness, uniformizer, and maximal ideal on `RealPuiseux` -/

/-- The distinguished uniformizer `t ∈ ℝ⟨⟨t⟩⟩` (`RealPuiseux`). -/
def realPuiseuxUniformizer : RealPuiseux :=
  (puiseuxBaseUniformizer (k := ℝ)).val

/-- The maximal ideal `M(ℝ⟨⟨t⟩⟩) = {x ∈ ℝ⟨⟨t⟩⟩ | v(x) < 1}` of the valuation ring of `ℝ⟨⟨t⟩⟩`.
While the paper writes the value group additively (where the maximal ideal is `{v(x) > 0}`),
`puiseuxValuation` takes values in the multiplicative value group, so the maximal ideal is
`{puiseuxValuation ℝ x < 1}`. -/
def realPuiseuxMaximalIdeal : Set RealPuiseux :=
  {x | puiseuxValuation ℝ x < 1}

/-- The plane curve `X = {(x, y) ∈ ℝ⟨⟨t⟩⟩² | x⁶ + x²y² + y⁶ = t}` from Example 3.28 of the
paper. -/
def example328PuiseuxCurve : Set (Fin 2 → RealPuiseux) :=
  {p | p 0 ^ 6 + p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 6 = realPuiseuxUniformizer}

namespace Example328Beta

/-! #### Proof that `RealPuiseux` is real closed -/

/-- Every odd-degree polynomial over `RealPuiseux` has a root in `RealPuiseux`, proved via the
algebraic closedness of `ComplexPuiseux` and complex conjugation `puiseuxConj`. -/
theorem realPuiseux_exists_isRoot_of_odd_natDegree :
    ∀ {f : Polynomial RealPuiseux}, Odd f.natDegree → ∃ x : RealPuiseux, f.IsRoot x := by
  suffices h : ∀ n : ℕ, ∀ f : Polynomial RealPuiseux,
      f.natDegree = n → Odd n → ∃ x : RealPuiseux, f.IsRoot x by
    intro f hf
    exact h f.natDegree f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hfn hn
    let ι : RealPuiseux →+* ComplexPuiseux := realPuiseuxToComplexPuiseux
    have hι : Function.Injective ι := ι.injective
    let fC : Polynomial ComplexPuiseux := f.map ι
    have hfC_deg : fC.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective hι, hfn]
    have hfC_ne0 : fC ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hfC_deg
      rcases hn with ⟨k, hk⟩
      omega
    have hfC_deg_ne0 : fC.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hfC_ne0, hfC_deg]
      intro h0
      have : n = 0 := by exact_mod_cast h0
      rcases hn with ⟨k, hk⟩
      omega
    have : IsAlgClosed ComplexPuiseux := puiseuxAlgebraicallyClosed ℂ
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root fC hfC_deg_ne0
    have hz_eval : fC.eval z = 0 := hz
    by_cases hfix : puiseuxConj z = z
    · have hmem : z ∈ realPuiseuxInPuiseux := (puiseuxConj_fixed_iff z).mp hfix
      obtain ⟨r, hr⟩ := hmem
      refine ⟨r, ?_⟩
      apply hι
      have hr' : ι r = z := hr
      have hev : ι (f.eval r) = fC.eval (ι r) := by
        simp [fC]
      rw [map_zero, hev, hr']
      exact hz_eval
    · -- Conjugate root `puiseuxConj z ≠ z` gives a real quadratic factor `q ∣ f`
      have hconj_comp : puiseuxConj.toRingHom.comp ι = ι :=
        RingHom.ext fun x => puiseuxConj_apply_realPuiseux x
      have hfC_conj : fC.map puiseuxConj.toRingHom = fC := by
        dsimp only [fC]
        rw [Polynomial.map_map, hconj_comp]
      have hzbar : fC.eval (puiseuxConj z) = 0 := by
        have h1 : (fC.map puiseuxConj.toRingHom).eval (puiseuxConj z) =
            puiseuxConj (fC.eval z) := by
          rw [Polynomial.eval_map]
          change Polynomial.eval₂ puiseuxConj.toRingHom (puiseuxConj.toRingHom z) fC =
            puiseuxConj.toRingHom (fC.eval z)
          exact Polynomial.eval₂_hom puiseuxConj.toRingHom z
        rw [hfC_conj, hz_eval, map_zero] at h1
        exact h1
      have hs_fix : puiseuxConj (z + puiseuxConj z) = z + puiseuxConj z := by
        rw [map_add, puiseuxConj_involutive z, add_comm]
      have hp_fix : puiseuxConj (z * puiseuxConj z) = z * puiseuxConj z := by
        rw [map_mul, puiseuxConj_involutive z, mul_comm]
      obtain ⟨s, hs⟩ := (puiseuxConj_fixed_iff _).mp hs_fix
      obtain ⟨p, hp⟩ := (puiseuxConj_fixed_iff _).mp hp_fix
      let q : Polynomial RealPuiseux :=
        Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p
      have hq_monic : q.Monic := by
        have hlt0 : (Polynomial.C s * Polynomial.X : Polynomial RealPuiseux).degree <
            (Polynomial.X ^ 2 : Polynomial RealPuiseux).degree := by
          calc (Polynomial.C s * Polynomial.X).degree
              ≤ (Polynomial.C s).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
            _ < 2 := by norm_num
            _ = (Polynomial.X ^ 2 : Polynomial RealPuiseux).degree := by
                rw [Polynomial.degree_X_pow]; rfl
        have hlt1 : (Polynomial.C p : Polynomial RealPuiseux).degree <
            (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X : Polynomial RealPuiseux).degree := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt0, Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
        exact ((Polynomial.monic_X_pow 2).sub_of_left hlt0).add_of_left hlt1
      have hq_deg : q.natDegree = 2 := by
        have hlt0 : (Polynomial.C s * Polynomial.X : Polynomial RealPuiseux).natDegree <
            (Polynomial.X ^ 2 : Polynomial RealPuiseux).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          calc (Polynomial.C s * Polynomial.X).natDegree
              ≤ (Polynomial.C s).natDegree + Polynomial.X.natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 := by simp
            _ < 2 := by decide
        have hsub : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X :
            Polynomial RealPuiseux).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt0, Polynomial.natDegree_X_pow]
        have hlt1 : (Polynomial.C p : Polynomial RealPuiseux).natDegree <
            (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X :
              Polynomial RealPuiseux).natDegree := by
          rw [hsub, Polynomial.natDegree_C]
          decide
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, hsub]
      let qC : Polynomial ComplexPuiseux := q.map ι
      have hqC_eq : qC = (Polynomial.X - Polynomial.C z) *
          (Polynomial.X - Polynomial.C (puiseuxConj z)) := by
        simp only [qC, q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        change Polynomial.X ^ 2 - Polynomial.C (ι s) * Polynomial.X + Polynomial.C (ι p) = _
        have hs' : ι s = z + puiseuxConj z := hs
        have hp' : ι p = z * puiseuxConj z := hp
        rw [hs', hp', map_add, map_mul]
        ring
      have hqC_dvd : qC ∣ fC := by
        obtain ⟨h₁, hh₁⟩ := Polynomial.dvd_iff_isRoot.mpr hz_eval
        have hh₁_root : h₁.IsRoot (puiseuxConj z) := by
          have hev := congrArg (Polynomial.eval (puiseuxConj z)) hh₁
          rw [hzbar, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hfix)
        obtain ⟨h₂, hh₂⟩ := Polynomial.dvd_iff_isRoot.mpr hh₁_root
        refine ⟨h₂, ?_⟩
        rw [hqC_eq, hh₁, hh₂, mul_assoc]
      have hrem : f %ₘ q = 0 := by
        by_contra hrem0
        have hdiv := Polynomial.modByMonic_add_div f q
        have hrem_dvd : qC ∣ (f %ₘ q).map ι := by
          have h1 := congrArg (Polynomial.map ι) hdiv
          rw [Polynomial.map_add, Polynomial.map_mul] at h1
          have hmul : qC ∣ qC * (f /ₘ q).map ι := dvd_mul_right _ _
          have hsum : (f %ₘ q).map ι = fC - qC * (f /ₘ q).map ι :=
            eq_sub_of_add_eq h1
          rw [hsum]
          exact dvd_sub hqC_dvd hmul
        have hremC_ne0 : (f %ₘ q).map ι ≠ 0 := by
          intro h0
          exact hrem0 (Polynomial.map_injective ι hι (h0.trans (Polynomial.map_zero ι).symm))
        have hle : qC.natDegree ≤ ((f %ₘ q).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd hrem_dvd hremC_ne0
        have hlt : (f %ₘ q).natDegree < q.natDegree := by
          have hlt' := Polynomial.degree_modByMonic_lt f hq_monic
          rw [Polynomial.degree_eq_natDegree hrem0,
            Polynomial.degree_eq_natDegree hq_monic.ne_zero] at hlt'
          exact WithBot.coe_lt_coe.mp hlt'
        have hrem_deg : ((f %ₘ q).map ι).natDegree = (f %ₘ q).natDegree :=
          Polynomial.natDegree_map_eq_of_injective hι (f %ₘ q)
        have hqC_deg : qC.natDegree = q.natDegree :=
          Polynomial.natDegree_map_eq_of_injective hι q
        omega
      let g : Polynomial RealPuiseux := f /ₘ q
      have hfg : q * g = f := by
        have hdiv := Polynomial.modByMonic_add_div f q
        rwa [hrem, zero_add] at hdiv
      have hf0 : f ≠ 0 := by
        intro h0
        apply hfC_ne0
        simp [fC, h0]
      have hg0 : g ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hfg
        exact hf0 hfg.symm
      have hdeg_sum : q.natDegree + g.natDegree = n := by
        rw [← hq_monic.natDegree_mul' hg0, hfg, hfn]
      have hg_lt : g.natDegree < n := by omega
      have hg_odd : Odd g.natDegree := by
        rcases hn with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        omega
      obtain ⟨r, hr⟩ := ih g.natDegree hg_lt g rfl hg_odd
      refine ⟨r, ?_⟩
      rw [← hfg, Polynomial.IsRoot.def, Polynomial.eval_mul, hr, mul_zero]

end Example328Beta


namespace Example328Beta

open AlgebraicSets MvPolynomial CircleValues

/-! #### Valuation, uniformizer, and `X ⊆ M(ℝ⟨⟨t⟩⟩)²` -/

theorem realPuiseuxUniformizer_coe :
    (realPuiseuxUniformizer : HahnSeries ℚ ℝ) = HahnSeries.single (1 : ℚ) (1 : ℝ) := by
  have h1 : puiseuxRoot (k := ℝ) 1 = realPuiseuxUniformizer := by
    have hpow := puiseuxRoot_pow (k := ℝ) (1 : ℕ+)
    rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one] at hpow
    exact hpow
  rw [← h1, puiseuxRoot_coe]
  simp

theorem realPuiseuxUniformizer_pos : (0 : RealPuiseux) < realPuiseuxUniformizer := by
  rw [realPuiseux_pos_iff, realPuiseuxUniformizer_coe, HahnSeries.leadingCoeff_of_single]
  exact zero_lt_one

theorem realPuiseuxUniformizer_ne_inv27 :
    realPuiseuxUniformizer ≠ (1 : RealPuiseux) / 27 := by
  intro heq
  have h1 := congrArg (fun x : RealPuiseux => (x : HahnSeries ℚ ℝ).coeff 1) heq
  have hlhs : (realPuiseuxUniformizer : HahnSeries ℚ ℝ).coeff 1 = 1 := by
    rw [realPuiseuxUniformizer_coe, HahnSeries.coeff_single_same]
  have hrhs : (((1 : RealPuiseux) / 27 : RealPuiseux) : HahnSeries ℚ ℝ).coeff 1 = 0 := by
    have hdiv : (1 : RealPuiseux) / 27 = puiseuxConstant ((1 : ℝ) / 27) := by
      rw [map_div₀, map_one, map_ofNat]
    rw [hdiv, puiseuxConstant_coe]
    simp [HahnSeries.C, HahnSeries.coeff_single_of_ne (by norm_num : (1 : ℚ) ≠ 0)]
  rw [hlhs, hrhs] at h1
  norm_num at h1

theorem mem_realPuiseuxMaximalIdeal_iff_orderTop_pos (x : RealPuiseux) :
    x ∈ realPuiseuxMaximalIdeal ↔ (0 : WithTop ℚ) < (x : HahnSeries ℚ ℝ).orderTop := by
  change puiseuxValuation ℝ x < 1 ↔ _
  change Multiplicative.ofAdd (OrderDual.toDual (x : HahnSeries ℚ ℝ).orderTop) <
      Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℚ)) ↔ _
  exact Iff.rfl

theorem orderTop_pos_of_pow_six_le_uniformizer {z : RealPuiseux}
    (hz : z ^ 6 ≤ realPuiseuxUniformizer) :
    (0 : WithTop ℚ) < (z : HahnSeries ℚ ℝ).orderTop := by
  by_cases hz0 : z = 0
  · subst hz0
    change (0 : WithTop ℚ) < (0 : HahnSeries ℚ ℝ).orderTop
    rw [HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top 0
  · have hzc : (z : HahnSeries ℚ ℝ) ≠ 0 := fun h => hz0 (Subtype.ext h)
    have hord_eq : (z : HahnSeries ℚ ℝ).orderTop = ((z : HahnSeries ℚ ℝ).order : WithTop ℚ) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hzc).symm
    rw [hord_eq]
    change ((0 : ℚ) : WithTop ℚ) < ((z : HahnSeries ℚ ℝ).order : WithTop ℚ)
    rw [WithTop.coe_lt_coe]
    by_contra hle
    push Not at hle
    let q : ℚ := (z : HahnSeries ℚ ℝ).order
    have hq_le : q ≤ 0 := hle
    have hz6_coe : ((z ^ 6 : RealPuiseux) : HahnSeries ℚ ℝ) = (z : HahnSeries ℚ ℝ) ^ 6 := by
      simp [pow_succ]
    have hz6_ne : (z : HahnSeries ℚ ℝ) ^ 6 ≠ 0 := pow_ne_zero 6 hzc
    have hz6_ord : ((z : HahnSeries ℚ ℝ) ^ 6).order = 6 * q := by
      have hpow6 : (z : HahnSeries ℚ ℝ) ^ 6 =
          ((z : HahnSeries ℚ ℝ) * (z : HahnSeries ℚ ℝ)) *
          ((z : HahnSeries ℚ ℝ) * (z : HahnSeries ℚ ℝ)) *
          ((z : HahnSeries ℚ ℝ) * (z : HahnSeries ℚ ℝ)) := by ring
      have htop : ((z : HahnSeries ℚ ℝ) ^ 6).orderTop = ((6 * q : ℚ) : WithTop ℚ) := by
        simp only [hpow6, HahnSeries.orderTop_mul, hord_eq]
        change ((((q + q) + (q + q)) + (q + q) : ℚ) : WithTop ℚ) = ((6 * q : ℚ) : WithTop ℚ)
        congr 1
        ring
      have h1 := HahnSeries.order_eq_orderTop_of_ne_zero hz6_ne
      rw [htop] at h1
      exact WithTop.coe_inj.mp h1
    have hz6_lead : ((z : HahnSeries ℚ ℝ) ^ 6).leadingCoeff = (z : HahnSeries ℚ ℝ).leadingCoeff ^ 6 := by
      have hpow6 : (z : HahnSeries ℚ ℝ) ^ 6 =
          ((z : HahnSeries ℚ ℝ) * (z : HahnSeries ℚ ℝ)) *
          ((z : HahnSeries ℚ ℝ) * (z : HahnSeries ℚ ℝ)) *
          ((z : HahnSeries ℚ ℝ) * (z : HahnSeries ℚ ℝ)) := by ring
      simp only [hpow6, HahnSeries.leadingCoeff_mul]
      ring
    have hlead_pos : 0 < (z : HahnSeries ℚ ℝ).leadingCoeff ^ 6 := by
      have hne : (z : HahnSeries ℚ ℝ).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hzc
      have hsq : 0 < (z : HahnSeries ℚ ℝ).leadingCoeff ^ 2 := sq_pos_of_ne_zero hne
      have h6 : (z : HahnSeries ℚ ℝ).leadingCoeff ^ 6 = ((z : HahnSeries ℚ ℝ).leadingCoeff ^ 2) ^ 3 :=
        by ring
      rw [h6]
      exact pow_pos hsq 3
    let d : HahnSeries ℚ ℝ := ((z ^ 6 - realPuiseuxUniformizer : RealPuiseux) : HahnSeries ℚ ℝ)
    have hd_eq : d = (z : HahnSeries ℚ ℝ) ^ 6 - HahnSeries.single (1 : ℚ) (1 : ℝ) := by
      change ((z ^ 6 : RealPuiseux) : HahnSeries ℚ ℝ) -
          (realPuiseuxUniformizer : HahnSeries ℚ ℝ) = _
      rw [hz6_coe, realPuiseuxUniformizer_coe]
    have hd_coeff_lt : ∀ r : ℚ, r < 6 * q → d.coeff r = 0 := by
      intro r hr
      rw [hd_eq, HahnSeries.coeff_sub]
      have h1 : ((z : HahnSeries ℚ ℝ) ^ 6).coeff r = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (hz6_ord ▸ hr)
      have h2 : (HahnSeries.single (1 : ℚ) (1 : ℝ)).coeff r = 0 :=
        HahnSeries.coeff_single_of_ne (by linarith : r ≠ 1)
      rw [h1, h2, sub_self]
    have hd_coeff_at : d.coeff (6 * q) = (z : HahnSeries ℚ ℝ).leadingCoeff ^ 6 := by
      rw [hd_eq, HahnSeries.coeff_sub]
      have h1 : ((z : HahnSeries ℚ ℝ) ^ 6).coeff (6 * q) =
          (z : HahnSeries ℚ ℝ).leadingCoeff ^ 6 := by
        rw [← hz6_ord, ← HahnSeries.leadingCoeff_eq, hz6_lead]
      have h2 : (HahnSeries.single (1 : ℚ) (1 : ℝ)).coeff (6 * q) = 0 :=
        HahnSeries.coeff_single_of_ne (by linarith : 6 * q ≠ 1)
      rw [h1, h2, sub_zero]
    have hd_ne : d ≠ 0 := by
      intro h0
      have := congrArg (fun s : HahnSeries ℚ ℝ => s.coeff (6 * q)) h0
      rw [hd_coeff_at, HahnSeries.coeff_zero] at this
      linarith
    have hd_ord : d.order = 6 * q := by
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [hd_coeff_at]; exact hlead_pos.ne')
      · by_contra hlt
        push Not at hlt
        exact HahnSeries.leadingCoeff_ne_zero.mpr hd_ne
          (by rw [HahnSeries.leadingCoeff_eq]; exact hd_coeff_lt d.order hlt)
    have hd_pos : 0 < d.leadingCoeff := by
      rw [HahnSeries.leadingCoeff_eq, hd_ord, hd_coeff_at]
      exact hlead_pos
    have hgt : (0 : RealPuiseux) < z ^ 6 - realPuiseuxUniformizer :=
      (realPuiseux_pos_iff _).mpr hd_pos
    linarith

theorem abs_lt_one_of_mem_maximalIdeal {x : RealPuiseux}
    (hx : x ∈ realPuiseuxMaximalIdeal) : |x| < 1 := by
  rw [mem_realPuiseuxMaximalIdeal_iff_orderTop_pos] at hx
  have hcoeff : ∀ r : ℚ, r ≤ 0 → (x : HahnSeries ℚ ℝ).coeff r = 0 := by
    intro r hr
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr) hx)
  have hone_sub : (0 : RealPuiseux) < 1 - x := by
    rw [realPuiseux_pos_iff]
    let d : HahnSeries ℚ ℝ := ((1 - x : RealPuiseux) : HahnSeries ℚ ℝ)
    have hd_lt : ∀ r : ℚ, r < 0 → d.coeff r = 0 := by
      intro r hr
      change (1 : HahnSeries ℚ ℝ).coeff r - (x : HahnSeries ℚ ℝ).coeff r = 0
      simp only [HahnSeries.coeff_one, hr.ne, ↓reduceIte, hcoeff r hr.le, sub_self]
    have hd_0 : d.coeff 0 = 1 := by
      change (1 : HahnSeries ℚ ℝ).coeff 0 - (x : HahnSeries ℚ ℝ).coeff 0 = 1
      simp only [HahnSeries.coeff_one, ↓reduceIte, hcoeff 0 le_rfl, sub_zero]
    have hd_ne : d ≠ 0 := by
      intro h0
      have := congrArg (fun s : HahnSeries ℚ ℝ => s.coeff 0) h0
      rw [hd_0, HahnSeries.coeff_zero] at this
      norm_num at this
    have hd_ord : d.order = 0 := by
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [hd_0]; norm_num)
      · by_contra hlt
        push Not at hlt
        exact HahnSeries.leadingCoeff_ne_zero.mpr hd_ne
          (by rw [HahnSeries.leadingCoeff_eq]; exact hd_lt d.order hlt)
    rw [HahnSeries.leadingCoeff_eq, hd_ord, hd_0]
    exact zero_lt_one
  have hone_add : (0 : RealPuiseux) < 1 + x := by
    rw [realPuiseux_pos_iff]
    let d : HahnSeries ℚ ℝ := ((1 + x : RealPuiseux) : HahnSeries ℚ ℝ)
    have hd_lt : ∀ r : ℚ, r < 0 → d.coeff r = 0 := by
      intro r hr
      change (1 : HahnSeries ℚ ℝ).coeff r + (x : HahnSeries ℚ ℝ).coeff r = 0
      simp only [HahnSeries.coeff_one, hr.ne, ↓reduceIte, hcoeff r hr.le, add_zero]
    have hd_0 : d.coeff 0 = 1 := by
      change (1 : HahnSeries ℚ ℝ).coeff 0 + (x : HahnSeries ℚ ℝ).coeff 0 = 1
      simp only [HahnSeries.coeff_one, ↓reduceIte, hcoeff 0 le_rfl, add_zero]
    have hd_ne : d ≠ 0 := by
      intro h0
      have := congrArg (fun s : HahnSeries ℚ ℝ => s.coeff 0) h0
      rw [hd_0, HahnSeries.coeff_zero] at this
      norm_num at this
    have hd_ord : d.order = 0 := by
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [hd_0]; norm_num)
      · by_contra hlt
        push Not at hlt
        exact HahnSeries.leadingCoeff_ne_zero.mpr hd_ne
          (by rw [HahnSeries.leadingCoeff_eq]; exact hd_lt d.order hlt)
    rw [HahnSeries.leadingCoeff_eq, hd_ord, hd_0]
    exact zero_lt_one
  rw [abs_lt]
  constructor <;> linarith

/-! #### Defining polynomial, irreducibility, vanishing ideal, and nonsingularity -/

/-- The defining polynomial `X₀⁶ + X₀²X₁² + X₁⁶ - t` of `example328PuiseuxCurve`. -/
def curvePoly : MvPolynomial (Fin 2) RealPuiseux :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 6 -
    MvPolynomial.C realPuiseuxUniformizer

theorem curve_eq_zeroLocus :
    example328PuiseuxCurve = MvPolynomial.zeroLocus RealPuiseux (Ideal.span {curvePoly}) := by
  ext p
  simp [example328PuiseuxCurve, curvePoly, MvPolynomial.zeroLocus_span, sub_eq_zero]

theorem curve_isAlgebraicSet : AlgebraicSets.IsAlgebraicSet example328PuiseuxCurve := by
  rw [AlgebraicSets.IsAlgebraicSet]
  apply le_antisymm
  · rw [curve_eq_zeroLocus]
    exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus _)
  · exact MvPolynomial.zeroLocus_vanishingIdeal_le _

section IrreducibilityBase

variable {R : Type} [Field R]

private theorem weight_one_fin2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

/-- Evaluation `X₀ ↦ 1, X₁ ↦ X` from `R[X₀, X₁]` to `R[X]`. -/
def evalAtOne : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval ![1, Polynomial.X]

@[simp]
theorem evalAtOne_X0 : evalAtOne (R := R) (MvPolynomial.X 0) = 1 := by
  simp [evalAtOne]

@[simp]
theorem evalAtOne_X1 : evalAtOne (R := R) (MvPolynomial.X 1) = Polynomial.X := by
  simp [evalAtOne]

@[simp]
theorem evalAtOne_C (c : R) : evalAtOne (R := R) (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalAtOne]

theorem evalAtOne_monomial (m : Fin 2 →₀ ℕ) (c : R) :
    evalAtOne (R := R) (MvPolynomial.monomial m c) = Polynomial.monomial (m 1) c := by
  rw [MvPolynomial.monomial_eq, map_mul, evalAtOne_C, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, map_mul, map_pow, map_pow, evalAtOne_X0, evalAtOne_X1, one_pow, one_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_evalAtOne_of_isHomogeneous {h : MvPolynomial (Fin 2) R} {d : ℕ}
    (hh : h.IsHomogeneous d) (k : ℕ) :
    (evalAtOne h).coeff k =
      if k ≤ d then h.coeff (Finsupp.single 0 (d - k) + Finsupp.single 1 k) else 0 := by
  conv_lhs => rw [h.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ h.support,
      (evalAtOne (MvPolynomial.monomial m (h.coeff m))).coeff k =
        if m 1 = k then h.coeff m else 0 := by
    intro m _
    rw [evalAtOne_monomial, Polynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hk
  · let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k) + Finsupp.single 1 k
    have hm₀_eq : ∀ m ∈ h.support, m 1 = k ↔ m = m₀ := by
      intro m hm
      have hdeg : m 0 + m 1 = d := by
        have h1 := hh (MvPolynomial.mem_support_iff.mp hm)
        rwa [weight_one_fin2] at h1
      constructor
      · intro h1
        ext i
        fin_cases i
        · simp [m₀]; omega
        · simp [m₀, h1]
      · rintro rfl
        simp [m₀]
    by_cases hm₀ : m₀ ∈ h.support
    · rw [Finset.sum_eq_single m₀]
      · simp [m₀]
      · intro m hm hne
        exact ite_eq_right_iff.mpr fun h1 => absurd ((hm₀_eq m hm).mp h1) hne
      · intro hnot
        exact absurd hm₀ hnot
    · change (∑ x ∈ h.support, if x 1 = k then h.coeff x else 0) = h.coeff m₀
      rw [MvPolynomial.notMem_support_iff.mp hm₀]
      apply Finset.sum_eq_zero
      intro m hm
      exact ite_eq_right_iff.mpr fun h1 => absurd ((hm₀_eq m hm).mp h1 ▸ hm) hm₀
  · apply Finset.sum_eq_zero
    intro m hm
    have hdeg : m 0 + m 1 = d := by
      have h1 := hh (MvPolynomial.mem_support_iff.mp hm)
      rwa [weight_one_fin2] at h1
    exact ite_eq_right_iff.mpr fun h1 => by omega

theorem eq_zero_of_isHomogeneous_of_evalAtOne_eq_zero {h : MvPolynomial (Fin 2) R} {d : ℕ}
    (hh : h.IsHomogeneous d) (he : evalAtOne h = 0) : h = 0 := by
  ext m
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hdeg : m 0 + m 1 = d
  · have hm : m = Finsupp.single 0 (d - m 1) + Finsupp.single 1 (m 1) := by
      ext i
      fin_cases i
      · simp; omega
      · simp
    have h1 := congrArg (fun q : Polynomial R => q.coeff (m 1)) he
    have hle : m 1 ≤ d := by omega
    rw [coeff_evalAtOne_of_isHomogeneous hh, ite_eq_left_iff.mpr (fun hnot => absurd hle hnot),
      Polynomial.coeff_zero] at h1
    rwa [hm]
  · by_contra hne
    have h1 := hh hne
    rw [weight_one_fin2] at h1
    exact hdeg h1

theorem natDegree_evalAtOne_le_of_isHomogeneous {h : MvPolynomial (Fin 2) R} {d : ℕ}
    (hh : h.IsHomogeneous d) : (evalAtOne h).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_evalAtOne_of_isHomogeneous hh]
  exact ite_eq_right_iff.mpr fun hle => by omega

theorem isHomogeneous_six :
    (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 2) R).IsHomogeneous 6 :=
  ((MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow 6).add
    ((MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow 6)

theorem isHomogeneous_four :
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) R).IsHomogeneous 4 :=
  ((MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow 2).mul
    ((MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow 2)

theorem homogeneousComponent_poly (t : R) (k : ℕ) :
    MvPolynomial.homogeneousComponent k
      (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 1 ^ 6 - MvPolynomial.C t : MvPolynomial (Fin 2) R) =
      (if k = 6 then MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 else 0) +
      (if k = 4 then MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 else 0) -
      (if k = 0 then MvPolynomial.C t else 0) := by
  have heq : (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 1 ^ 6 - MvPolynomial.C t : MvPolynomial (Fin 2) R) =
      (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6) +
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) - MvPolynomial.C t := by ring
  rw [heq, map_sub, map_add,
    MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_six (R := R)),
    MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_four (R := R)),
    MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin 2) t)]

theorem totalDegree_poly (t : R) :
    (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 1 ^ 6 - MvPolynomial.C t : MvPolynomial (Fin 2) R).totalDegree = 6 := by
  let p : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 1 ^ 6 - MvPolynomial.C t
  change p.totalDegree = 6
  apply le_antisymm
  · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    have hsum : (m.sum fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    rw [hsum]
    by_contra hgt
    push Not at hgt
    have hcomp0 : MvPolynomial.homogeneousComponent (m 0 + m 1) p = 0 := by
      dsimp only [p]
      rw [homogeneousComponent_poly]
      have h6 : m 0 + m 1 ≠ 6 := by omega
      have h4 : m 0 + m 1 ≠ 4 := by omega
      have h0 : m 0 + m 1 ≠ 0 := by omega
      simp only [h6, h4, h0, ↓reduceIte, add_zero, sub_zero]
    have hc := congrArg (fun q : MvPolynomial (Fin 2) R => q.coeff m) hcomp0
    have hdeg_m : m.degree = m 0 + m 1 := by
      change (m.sum fun _ e => e) = m 0 + m 1
      exact hsum
    rw [MvPolynomial.coeff_homogeneousComponent, hdeg_m] at hc
    simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  · by_contra hlt
    push Not at hlt
    have hcomp0 : MvPolynomial.homogeneousComponent 6 p = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero 6 p hlt
    dsimp only [p] at hcomp0
    rw [homogeneousComponent_poly] at hcomp0
    simp only [↓reduceIte, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 0 by decide, add_zero,
      sub_zero] at hcomp0
    have h1 := congrArg (MvPolynomial.eval ![1, 0]) hcomp0
    simp at h1

theorem homogeneousComponent_mul_top {f g : MvPolynomial (Fin 2) R} :
    MvPolynomial.homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) =
      MvPolynomial.homogeneousComponent f.totalDegree f *
        MvPolynomial.homogeneousComponent g.totalDegree g := by
  let df := f.totalDegree
  let dg := g.totalDegree
  have hf : f = ∑ i ∈ Finset.range (df + 1), MvPolynomial.homogeneousComponent i f :=
    (MvPolynomial.sum_homogeneousComponent f).symm
  have hg : g = ∑ j ∈ Finset.range (dg + 1), MvPolynomial.homogeneousComponent j g :=
    (MvPolynomial.sum_homogeneousComponent g).symm
  change MvPolynomial.homogeneousComponent (df + dg) (f * g) =
    MvPolynomial.homogeneousComponent df f * MvPolynomial.homogeneousComponent dg g
  conv_lhs => rw [hf, hg]
  rw [Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single df]
  · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single dg]
    · rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous df f).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous dg g))]
      simp
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous df f).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j g))]
      exact ite_eq_right_iff.mpr fun heq => by omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  · intro i hi hne
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hi hj
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j g))]
    exact ite_eq_right_iff.mpr fun heq => by omega
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

end IrreducibilityBase

section Irreducibility

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

theorem no_odd_homogeneous_dvd_x6_add_y6 {h k : MvPolynomial (Fin 2) R} {d : ℕ}
    (hh : h.IsHomogeneous d) (hd : Odd d)
    (hmul : h * k = MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6) : False := by
  have heval := congrArg evalAtOne hmul
  rw [map_mul, map_add, map_pow, map_pow, evalAtOne_X0, evalAtOne_X1, one_pow] at heval
  have hcoeff_d : (evalAtOne h).coeff d ≠ 0 := by
    intro hc0
    rw [coeff_evalAtOne_of_isHomogeneous hh, ite_eq_left_iff.mpr (fun h => absurd le_rfl h),
      Nat.sub_self, Finsupp.single_zero, zero_add] at hc0
    have h01 : MvPolynomial.eval ![0, 1] h = 0 := by
      rw [h.as_sum, map_sum]
      apply Finset.sum_eq_zero
      intro m hm
      have hdeg : m 0 + m 1 = d := by
        have h1 := hh (MvPolynomial.mem_support_iff.mp hm)
        rwa [weight_one_fin2] at h1
      by_cases hm0 : m 0 = 0
      · have hmeq : m = Finsupp.single 1 d := by
          ext i; fin_cases i <;> simp [hm0]; omega
        rw [hmeq, hc0, map_zero, map_zero]
      · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
          Matrix.cons_val_zero, zero_pow hm0, zero_mul, mul_zero]
    have h01_mul := congrArg (MvPolynomial.eval ![0, 1]) hmul
    rw [map_mul, h01, zero_mul] at h01_mul
    simp at h01_mul
  have hnatDeg : (evalAtOne h).natDegree = d :=
    le_antisymm (natDegree_evalAtOne_le_of_isHomogeneous hh)
      (Polynomial.le_natDegree_of_ne_zero hcoeff_d)
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hnatDeg.symm ▸ hd)
  have h1 := congrArg (Polynomial.eval r) heval
  rw [Polynomial.eval_mul, hr, zero_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h1
  have hr6 : 0 ≤ r ^ 6 := by
    have : r ^ 6 = (r ^ 3) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith

/-- For any real closed ordered field `R` and any `t ∈ R` with `t ≠ 0` and `t ≠ 1/27`, the
polynomial `X₀⁶ + X₀²X₁² + X₁⁶ - t` is irreducible in `R[X₀, X₁]`. -/
theorem irreducible_example328Poly {t : R} (ht0 : t ≠ 0) (ht27 : t ≠ 1 / 27) :
    Irreducible (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 1 ^ 6 - MvPolynomial.C t : MvPolynomial (Fin 2) R) := by
  let p : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 1 ^ 6 - MvPolynomial.C t
  change Irreducible p
  have hp_deg : p.totalDegree = 6 := totalDegree_poly t
  have hp_not_unit : ¬ IsUnit p := by
    rintro ⟨u, hu⟩
    have hmul : (u : MvPolynomial (Fin 2) R) * ((u⁻¹ : (MvPolynomial (Fin 2) R)ˣ) : MvPolynomial (Fin 2) R) = 1 :=
      u.mul_inv
    have hne1 : (u : MvPolynomial (Fin 2) R) ≠ 0 := u.ne_zero
    have hne2 : ((u⁻¹ : (MvPolynomial (Fin 2) R)ˣ) : MvPolynomial (Fin 2) R) ≠ 0 := (u⁻¹).ne_zero
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hne1 hne2
    rw [hmul, MvPolynomial.totalDegree_one, hu, hp_deg] at hsum
    omega
  refine ⟨hp_not_unit, ?_⟩
  intro a b hab
  by_contra hboth
  push Not at hboth
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; rw [hab, MvPolynomial.totalDegree_zero] at hp_deg; omega
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; rw [hab, MvPolynomial.totalDegree_zero] at hp_deg; omega
  have ha_pos : 1 ≤ a.totalDegree := by
    by_contra hlt
    have h0 : a.totalDegree = 0 := by omega
    have haC : a = MvPolynomial.C (a.coeff 0) := by
      have := MvPolynomial.sum_homogeneousComponent a
      rw [h0, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero] at this
      exact this.symm
    have hc0 : a.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at haC; exact ha0 haC
    exact hboth.1 (haC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  have hb_pos : 1 ≤ b.totalDegree := by
    by_contra hlt
    have h0 : b.totalDegree = 0 := by omega
    have hbC : b = MvPolynomial.C (b.coeff 0) := by
      have := MvPolynomial.sum_homogeneousComponent b
      rw [h0, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero] at this
      exact this.symm
    have hc0 : b.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hbC; exact hb0 hbC
    exact hboth.2 (hbC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  have hsum : a.totalDegree + b.totalDegree = 6 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, hp_deg]
  -- Reduce to the case `f.totalDegree = 2`, `g.totalDegree = 4`, `f * g = p`
  suffices h24 : ∀ f g : MvPolynomial (Fin 2) R,
      f * g = p → f.totalDegree = 2 → g.totalDegree = 4 → False by
    have htop : MvPolynomial.homogeneousComponent a.totalDegree a *
        MvPolynomial.homogeneousComponent b.totalDegree b =
        MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 := by
      rw [← homogeneousComponent_mul_top, hsum, ← hab]
      dsimp only [p]
      rw [homogeneousComponent_poly]
      simp [show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 0 by decide]
    have ha_even : Even a.totalDegree := by
      by_contra hnot
      exact no_odd_homogeneous_dvd_x6_add_y6
        (MvPolynomial.homogeneousComponent_isHomogeneous a.totalDegree a)
        (Nat.not_even_iff_odd.mp hnot) htop
    rcases ha_even with ⟨k, hk⟩
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact h24 a b hab.symm (by omega) (by omega)
    · exact h24 b a (by rw [mul_comm, ← hab]) (by omega) (by omega)
  intro f g hfg hf_deg hg_deg
  let f₀ := MvPolynomial.homogeneousComponent 0 f
  let f₁ := MvPolynomial.homogeneousComponent 1 f
  let f₂ := MvPolynomial.homogeneousComponent 2 f
  let g₀ := MvPolynomial.homogeneousComponent 0 g
  let g₁ := MvPolynomial.homogeneousComponent 1 g
  let g₂ := MvPolynomial.homogeneousComponent 2 g
  let g₃ := MvPolynomial.homogeneousComponent 3 g
  let g₄ := MvPolynomial.homogeneousComponent 4 g
  have hf_sum : f = f₀ + f₁ + f₂ := by
    have h := MvPolynomial.sum_homogeneousComponent f
    rw [hf_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h.symm
  have hg_sum : g = g₀ + g₁ + g₂ + g₃ + g₄ := by
    have h := MvPolynomial.sum_homogeneousComponent g
    rw [hg_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h.symm
  have hcomp_eq : ∀ k : ℕ, MvPolynomial.homogeneousComponent k (f * g) =
      MvPolynomial.homogeneousComponent k p := fun k => congrArg _ hfg
  have hhom_f : ∀ i, (MvPolynomial.homogeneousComponent i f).IsHomogeneous i :=
    fun i => MvPolynomial.homogeneousComponent_isHomogeneous i f
  have hhom_g : ∀ j, (MvPolynomial.homogeneousComponent j g).IsHomogeneous j :=
    fun j => MvPolynomial.homogeneousComponent_isHomogeneous j g
  -- Helper to extract degree-k homogeneous component of `f * g`
  have hcomp_fg : ∀ k : ℕ, MvPolynomial.homogeneousComponent k (f * g) =
      (if k = 0 then f₀ * g₀ else 0) + (if k = 1 then f₀ * g₁ + f₁ * g₀ else 0) +
      (if k = 2 then f₀ * g₂ + f₁ * g₁ + f₂ * g₀ else 0) +
      (if k = 3 then f₀ * g₃ + f₁ * g₂ + f₂ * g₁ else 0) +
      (if k = 4 then f₀ * g₄ + f₁ * g₃ + f₂ * g₂ else 0) +
      (if k = 5 then f₁ * g₄ + f₂ * g₃ else 0) +
      (if k = 6 then f₂ * g₄ else 0) := by
    intro k
    have hexp : f * g = (f₀ * g₀) + (f₀ * g₁ + f₁ * g₀) + (f₀ * g₂ + f₁ * g₁ + f₂ * g₀) +
        (f₀ * g₃ + f₁ * g₂ + f₂ * g₁) + (f₀ * g₄ + f₁ * g₃ + f₂ * g₂) +
        (f₁ * g₄ + f₂ * g₃) + (f₂ * g₄) := by rw [hf_sum, hg_sum]; ring
    rw [hexp, map_add, map_add, map_add, map_add, map_add, map_add,
      MvPolynomial.homogeneousComponent_of_mem ((hhom_f 0).mul (hhom_g 0)),
      MvPolynomial.homogeneousComponent_of_mem
        (((hhom_f 0).mul (hhom_g 1)).add ((hhom_f 1).mul (hhom_g 0))),
      MvPolynomial.homogeneousComponent_of_mem
        ((((hhom_f 0).mul (hhom_g 2)).add ((hhom_f 1).mul (hhom_g 1))).add
          ((hhom_f 2).mul (hhom_g 0))),
      MvPolynomial.homogeneousComponent_of_mem
        ((((hhom_f 0).mul (hhom_g 3)).add ((hhom_f 1).mul (hhom_g 2))).add
          ((hhom_f 2).mul (hhom_g 1))),
      MvPolynomial.homogeneousComponent_of_mem
        ((((hhom_f 0).mul (hhom_g 4)).add ((hhom_f 1).mul (hhom_g 3))).add
          ((hhom_f 2).mul (hhom_g 2))),
      MvPolynomial.homogeneousComponent_of_mem
        (((hhom_f 1).mul (hhom_g 4)).add ((hhom_f 2).mul (hhom_g 3))),
      MvPolynomial.homogeneousComponent_of_mem ((hhom_f 2).mul (hhom_g 4))]
  have heq6 : f₂ * g₄ = MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 := by
    have h := (hcomp_fg 6).symm.trans (hcomp_eq 6)
    dsimp only [p] at h
    rw [homogeneousComponent_poly] at h
    simpa using h
  have heq5 : f₁ * g₄ + f₂ * g₃ = 0 := by
    have h := (hcomp_fg 5).symm.trans (hcomp_eq 5)
    dsimp only [p] at h
    rw [homogeneousComponent_poly] at h
    simpa using h
  have heq4 : f₀ * g₄ + f₁ * g₃ + f₂ * g₂ = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 := by
    have h := (hcomp_fg 4).symm.trans (hcomp_eq 4)
    dsimp only [p] at h
    rw [homogeneousComponent_poly] at h
    simpa using h
  have heq3 : f₀ * g₃ + f₁ * g₂ + f₂ * g₁ = 0 := by
    have h := (hcomp_fg 3).symm.trans (hcomp_eq 3)
    dsimp only [p] at h
    rw [homogeneousComponent_poly] at h
    simpa using h
  have heq2 : f₀ * g₂ + f₁ * g₁ + f₂ * g₀ = 0 := by
    have h := (hcomp_fg 2).symm.trans (hcomp_eq 2)
    dsimp only [p] at h
    rw [homogeneousComponent_poly] at h
    simpa using h
  have heq0 : f₀ * g₀ = -MvPolynomial.C t := by
    have h := (hcomp_fg 0).symm.trans (hcomp_eq 0)
    dsimp only [p] at h
    rw [homogeneousComponent_poly] at h
    simpa using h
  -- Pass to univariate polynomials via `evalAtOne`
  let F₂ : Polynomial R := evalAtOne f₂
  let F₁ : Polynomial R := evalAtOne f₁
  let G₄ : Polynomial R := evalAtOne g₄
  let G₃ : Polynomial R := evalAtOne g₃
  let G₂ : Polynomial R := evalAtOne g₂
  let c : R := f.coeff 0
  let d : R := g.coeff 0
  have hf₀_eq : f₀ = MvPolynomial.C c := MvPolynomial.homogeneousComponent_zero f
  have hg₀_eq : g₀ = MvPolynomial.C d := MvPolynomial.homogeneousComponent_zero g
  have hcd : c * d = -t := by
    have h := congrArg (MvPolynomial.eval ![0, 0]) heq0
    rw [hf₀_eq, hg₀_eq, map_mul, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_C,
      MvPolynomial.eval_C] at h
    exact h
  have hc0 : c ≠ 0 := by intro hc; rw [hc, zero_mul] at hcd; exact ht0 (neg_eq_zero.mp hcd.symm)
  have hd0 : d ≠ 0 := by intro hd; rw [hd, mul_zero] at hcd; exact ht0 (neg_eq_zero.mp hcd.symm)
  have hF2G4 : F₂ * G₄ = 1 + Polynomial.X ^ 6 := by
    have h := congrArg evalAtOne heq6
    simpa [F₂, G₄] using h
  have hF2_le : F₂.natDegree ≤ 2 := natDegree_evalAtOne_le_of_isHomogeneous (hhom_f 2)
  have hG4_le : G₄.natDegree ≤ 4 := natDegree_evalAtOne_le_of_isHomogeneous (hhom_g 4)
  have hG3_le : G₃.natDegree ≤ 3 := natDegree_evalAtOne_le_of_isHomogeneous (hhom_g 3)
  have hF2_ne0 : F₂ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hF2G4
    have := congrArg (Polynomial.eval (0 : R)) hF2G4; simp at this
  have hG4_ne0 : G₄ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hF2G4
    have := congrArg (Polynomial.eval (0 : R)) hF2G4; simp at this
  have hG4_deg : G₄.natDegree = 4 := by
    have hsum6 : F₂.natDegree + G₄.natDegree = 6 := by
      rw [← Polynomial.natDegree_mul hF2_ne0 hG4_ne0, hF2G4]
      have hlt : (1 : Polynomial R).natDegree < (Polynomial.X ^ 6 : Polynomial R).natDegree := by
        simp
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    omega
  -- `F₂` and `G₄` are coprime since `1 + X⁶` is separable
  have hcop : IsCoprime F₂ G₄ := by
    -- Any common factor divides `1 + X⁶` and its derivative `6 X⁵`, hence divides `1`
    let g' := EuclideanDomain.gcd F₂ G₄
    have hgdvd1 : g' ∣ 1 + Polynomial.X ^ 6 :=
      hF2G4 ▸ dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left F₂ G₄) G₄
    have hgdvd_der : g' ∣ 6 * Polynomial.X ^ 5 := by
      have hder : Polynomial.derivative (F₂ * G₄) = 6 * Polynomial.X ^ 5 := by
        rw [hF2G4]
        simp [Polynomial.derivative_pow, map_ofNat]
      rw [← hder, Polynomial.derivative_mul]
      exact dvd_add
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right F₂ G₄) _)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left F₂ G₄) _)
    have hgdvd_one : g' ∣ 1 := by
      have hid : (1 : Polynomial R) = (1 + Polynomial.X ^ 6) -
          Polynomial.C ((6 : R)⁻¹) * Polynomial.X * (6 * Polynomial.X ^ 5) := by
        have h6 : (6 : R) ≠ 0 := by norm_num
        have h6' : Polynomial.C ((6 : R)⁻¹) * (6 : Polynomial R) = 1 := by
          rw [← map_ofNat Polynomial.C 6, ← map_mul, inv_mul_cancel₀ h6, map_one]
        calc (1 : Polynomial R)
            = (1 + Polynomial.X ^ 6) - 1 * Polynomial.X ^ 6 := by ring
          _ = (1 + Polynomial.X ^ 6) - (Polynomial.C ((6 : R)⁻¹) * 6) * Polynomial.X ^ 6 := by
              rw [h6']
          _ = (1 + Polynomial.X ^ 6) -
              Polynomial.C ((6 : R)⁻¹) * Polynomial.X * (6 * Polynomial.X ^ 5) := by ring
      rw [hid]
      exact dvd_sub hgdvd1 (dvd_mul_of_dvd_right hgdvd_der _)
    have hg_unit : IsUnit g' := isUnit_of_dvd_one hgdvd_one
    rw [EuclideanDomain.gcd_isUnit_iff] at hg_unit
    exact hg_unit
  -- Degree 5 gives `G₃ = 0` and `F₁ = 0`
  have hF1G4_add : F₁ * G₄ + F₂ * G₃ = 0 := by
    have h := congrArg evalAtOne heq5
    simpa [F₁, F₂, G₃, G₄] using h
  have hG4_dvd_G3 : G₄ ∣ G₃ := by
    have hdvd : G₄ ∣ F₂ * G₃ := by
      refine ⟨-F₁, ?_⟩
      linear_combination hF1G4_add
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have hG3_zero : G₃ = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hG4_dvd_G3 hne
    omega
  have hF1_zero : F₁ = 0 := by
    rw [hG3_zero, mul_zero, add_zero] at hF1G4_add
    exact (mul_eq_zero.mp hF1G4_add).resolve_right hG4_ne0
  -- Degree 2 gives `c * G₂ + d * F₂ = 0`
  have hdeg2_uni : Polynomial.C c * G₂ + Polynomial.C d * F₂ = 0 := by
    have h := congrArg evalAtOne heq2
    rw [hf₀_eq, hg₀_eq] at h
    simp only [map_add, map_mul, evalAtOne_C, map_zero] at h
    change Polynomial.C c * G₂ + F₁ * evalAtOne g₁ + F₂ * Polynomial.C d = 0 at h
    rw [hF1_zero, zero_mul, add_zero] at h
    linear_combination h
  -- Degree 4 gives `c * G₄ + F₂ * G₂ = X²`
  have hdeg4_uni : Polynomial.C c * G₄ + F₂ * G₂ = Polynomial.X ^ 2 := by
    have h := congrArg evalAtOne heq4
    rw [hf₀_eq] at h
    simp only [map_add, map_mul, map_pow, evalAtOne_C, evalAtOne_X0, evalAtOne_X1, one_pow,
      one_mul] at h
    change Polynomial.C c * G₄ + F₁ * G₃ + F₂ * G₂ = Polynomial.X ^ 2 at h
    rw [hF1_zero, zero_mul, add_zero] at h
    exact h
  -- Eliminate `G₂`: `c² * G₄ - d * F₂² = c * X²`
  have helim : Polynomial.C (c ^ 2) * G₄ - Polynomial.C d * F₂ ^ 2 =
      Polynomial.C c * Polynomial.X ^ 2 := by
    have h1 := congrArg (fun q => Polynomial.C c * q) hdeg4_uni
    have h2 : Polynomial.C c * (F₂ * G₂) = -Polynomial.C d * F₂ ^ 2 := by
      have hG2 : Polynomial.C c * G₂ = -Polynomial.C d * F₂ := by
        linear_combination hdeg2_uni
      calc Polynomial.C c * (F₂ * G₂) = F₂ * (Polynomial.C c * G₂) := by ring
        _ = F₂ * (-Polynomial.C d * F₂) := by rw [hG2]
        _ = -Polynomial.C d * F₂ ^ 2 := by ring
    rw [mul_add, ← mul_assoc, ← map_mul, ← sq, h2] at h1
    linear_combination h1
  -- Evaluate `helim` at `0`: let `a₀ = F₂.eval 0`, `b₀ = G₄.eval 0` (`a₀ * b₀ = 1`)
  let a₀ : R := F₂.coeff 0
  let a₁ : R := F₂.coeff 1
  let a₂ : R := F₂.coeff 2
  have hF2_eq : F₂ = Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₂ * Polynomial.X ^ 2 := by
    ext i
    rcases i with _ | _ | _ | i
    · simp [a₀, a₁, a₂]
    · simp [a₀, a₁, a₂]
    · simp [a₀, a₁, a₂]
    · have hi : F₂.natDegree < i + 3 := lt_of_le_of_lt hF2_le (by omega)
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
  have ha0_ne0 : a₀ ≠ 0 := by
    have h0 := congrArg (Polynomial.eval (0 : R)) hF2G4
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (by decide : 6 ≠ 0), add_zero] at h0
    intro ha0
    have hF20 : F₂.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact ha0
    rw [hF20, zero_mul] at h0
    norm_num at h0
  have hb0_eq : G₄.eval 0 = a₀⁻¹ := by
    have h0 := congrArg (Polynomial.eval (0 : R)) hF2G4
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (by decide : 6 ≠ 0), add_zero,
      ← Polynomial.coeff_zero_eq_eval_zero] at h0
    have h1 : a₀ * G₄.coeff 0 = 1 := h0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact eq_inv_of_mul_eq_one_right h1
  -- From `helim` at `0`: `c² * a₀⁻¹ = d * a₀²`, so `d = c² / a₀³`
  have hd_eq : d * a₀ ^ 3 = c ^ 2 := by
    have h0 := congrArg (Polynomial.eval (0 : R)) helim
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, zero_pow (by decide : 2 ≠ 0), mul_zero, hb0_eq,
      ← Polynomial.coeff_zero_eq_eval_zero] at h0
    change c ^ 2 * a₀⁻¹ - d * a₀ ^ 2 = 0 at h0
    have h1 : c ^ 2 * a₀⁻¹ = d * a₀ ^ 2 := sub_eq_zero.mp h0
    field_simp [ha0_ne0] at h1
    linarith
  -- Multiply `helim` by `F₂` and use `F₂ * G₄ = 1 + X⁶`:
  -- `c² (1 + X⁶) - d * F₂³ = c * X² * F₂`
  have hmain : Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 6) - Polynomial.C d * F₂ ^ 3 =
      Polynomial.C c * Polynomial.X ^ 2 * F₂ := by
    have h1 := congrArg (fun q => F₂ * q) helim
    rw [mul_sub] at h1
    have h2 : F₂ * (Polynomial.C (c ^ 2) * G₄) = Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 6) := by
      calc F₂ * (Polynomial.C (c ^ 2) * G₄) = Polynomial.C (c ^ 2) * (F₂ * G₄) := by ring
        _ = Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 6) := by rw [hF2G4]
    rw [h2] at h1
    linear_combination h1
  -- Extract coefficient of `X¹` in `hmain`: `-3 d a₀² a₁ = 0`, so `a₁ = 0`!
  have ha1 : a₁ = 0 := by
    have hlhs : Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 6) -
        Polynomial.C d * (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
          Polynomial.C a₂ * Polynomial.X ^ 2) ^ 3 =
        Polynomial.C (c ^ 2 - d * a₀ ^ 3) +
        Polynomial.C (-3 * d * a₀ ^ 2 * a₁) * Polynomial.X +
        Polynomial.C (-3 * d * a₀ * a₁ ^ 2 - 3 * d * a₀ ^ 2 * a₂) * Polynomial.X ^ 2 +
        Polynomial.C (-d * a₁ ^ 3 - 6 * d * a₀ * a₁ * a₂) * Polynomial.X ^ 3 +
        Polynomial.C (-3 * d * a₁ ^ 2 * a₂ - 3 * d * a₀ * a₂ ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (-3 * d * a₁ * a₂ ^ 2) * Polynomial.X ^ 5 +
        Polynomial.C (c ^ 2 - d * a₂ ^ 3) * Polynomial.X ^ 6 := by
      simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
      ring
    have hrhs : Polynomial.C c * Polynomial.X ^ 2 *
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
          Polynomial.C a₂ * Polynomial.X ^ 2) =
        Polynomial.C (c * a₀) * Polynomial.X ^ 2 +
        Polynomial.C (c * a₁) * Polynomial.X ^ 3 +
        Polynomial.C (c * a₂) * Polynomial.X ^ 4 := by
      simp only [map_mul]
      ring
    have hmain' := hmain
    rw [hF2_eq, hlhs, hrhs] at hmain'
    have hc1 := congrArg (fun q : Polynomial R => q.coeff 1) hmain'
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc1
    norm_num at hc1
    rcases hc1 with (h | h) | h
    · exact absurd h hd0
    · exact absurd h ha0_ne0
    · exact h
  -- Now `F₂ = a₀ + a₂ X²`! Extract coefficients of `X⁶` and `X²` in `hmain`!
  have hF2_simple : F₂ = Polynomial.C a₀ + Polynomial.C a₂ * Polynomial.X ^ 2 := by
    rw [hF2_eq, ha1, map_zero, zero_mul, add_zero]
  have hmain_simple :
      Polynomial.C (c ^ 2 - d * a₀ ^ 3) +
      Polynomial.C (-3 * d * a₀ ^ 2 * a₂) * Polynomial.X ^ 2 +
      Polynomial.C (-3 * d * a₀ * a₂ ^ 2) * Polynomial.X ^ 4 +
      Polynomial.C (c ^ 2 - d * a₂ ^ 3) * Polynomial.X ^ 6 =
      Polynomial.C (c * a₀) * Polynomial.X ^ 2 +
      Polynomial.C (c * a₂) * Polynomial.X ^ 4 := by
    have hlhs : Polynomial.C (c ^ 2) * (1 + Polynomial.X ^ 6) -
        Polynomial.C d * (Polynomial.C a₀ + Polynomial.C a₂ * Polynomial.X ^ 2) ^ 3 =
        Polynomial.C (c ^ 2 - d * a₀ ^ 3) +
        Polynomial.C (-3 * d * a₀ ^ 2 * a₂) * Polynomial.X ^ 2 +
        Polynomial.C (-3 * d * a₀ * a₂ ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (c ^ 2 - d * a₂ ^ 3) * Polynomial.X ^ 6 := by
      simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]
      ring
    have hrhs : Polynomial.C c * Polynomial.X ^ 2 *
        (Polynomial.C a₀ + Polynomial.C a₂ * Polynomial.X ^ 2) =
        Polynomial.C (c * a₀) * Polynomial.X ^ 2 +
        Polynomial.C (c * a₂) * Polynomial.X ^ 4 := by
      simp only [map_mul]
      ring
    have h := hmain
    rwa [hF2_simple, hlhs, hrhs] at h
  have ha2_cube : d * a₂ ^ 3 = c ^ 2 := by
    have hc6 := congrArg (fun q : Polynomial R => q.coeff 6) hmain_simple
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] at hc6
    norm_num at hc6
    linarith
  have ha2_eq : a₂ = a₀ := by
    have hcube : a₂ ^ 3 = a₀ ^ 3 := by
      apply mul_left_cancel₀ hd0
      rw [ha2_cube, hd_eq]
    rcases lt_trichotomy a₂ a₀ with hlt | heq | hgt
    · have hlt3 : a₂ ^ 3 < a₀ ^ 3 := (Odd.pow_lt_pow (by decide : Odd 3)).mpr hlt
      exact absurd hcube hlt3.ne
    · exact heq
    · have hgt3 : a₀ ^ 3 < a₂ ^ 3 := (Odd.pow_lt_pow (by decide : Odd 3)).mpr hgt
      exact absurd hcube.symm hgt3.ne
  have hc_coeff2 : -3 * d * a₀ ^ 2 * a₂ = c * a₀ := by
    have hc2 := congrArg (fun q : Polynomial R => q.coeff 2) hmain_simple
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] at hc2
    norm_num at hc2
    linarith
  rw [ha2_eq] at hc_coeff2
  -- Plug `d * a₀³ = c²` into `-3 * d * a₀³ = c * a₀`: `-3 * c² = c * a₀`, so `a₀ = -3 * c`!
  have ha0_eq : a₀ = -3 * c := by
    have h1 : -3 * c ^ 2 = c * a₀ := by
      calc -3 * c ^ 2 = -3 * (d * a₀ ^ 3) := by rw [hd_eq]
        _ = -3 * d * a₀ ^ 2 * a₀ := by ring
        _ = c * a₀ := hc_coeff2
    have h2 : c * (a₀ + 3 * c) = 0 := by linear_combination -h1
    have h3 : a₀ + 3 * c = 0 := (mul_eq_zero.mp h2).resolve_left hc0
    linarith
  -- Finally `d * (-3 c)³ = c²` ⇒ `-27 c d = 1` ⇒ `27 t = 1` ⇒ `t = 1 / 27`, contradiction!
  have h27t : 27 * t = 1 := by
    have h1 : d * (-3 * c) ^ 3 = c ^ 2 := ha0_eq ▸ hd_eq
    have h2 : c ^ 2 * (27 * (c * d) + 1) = 0 := by linear_combination -h1
    have h3 : 27 * (c * d) + 1 = 0 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hc0)
    rw [hcd] at h3
    linarith
  apply ht27
  field_simp
  linarith

end Irreducibility

/-- `curvePoly = X₀⁶ + X₀²X₁² + X₁⁶ - t` is irreducible over `RealPuiseux`. -/
theorem curvePoly_irreducible : Irreducible curvePoly :=
  irreducible_example328Poly realPuiseuxUniformizer_pos.ne' realPuiseuxUniformizer_ne_inv27

private theorem exists_y_on_curve_of_pow6_lt {x : RealPuiseux} (hx_pos : 0 < x)
    (hx6_lt : x ^ 6 < realPuiseuxUniformizer) :
    ∃ y : RealPuiseux, ![x, y] ∈ example328PuiseuxCurve := by
  let qcub : Polynomial RealPuiseux :=
    Polynomial.X ^ 3 + Polynomial.C (x ^ 2) * Polynomial.X +
      Polynomial.C (x ^ 6 - realPuiseuxUniformizer)
  have hqcub_deg : qcub.natDegree = 3 := by
    have h1 : (Polynomial.C (x ^ 2) * Polynomial.X : Polynomial RealPuiseux).natDegree <
        (Polynomial.X ^ 3 : Polynomial RealPuiseux).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (Polynomial.C (x ^ 2) * Polynomial.X).natDegree
          ≤ (Polynomial.C (x ^ 2)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
        _ = 1 := by simp
        _ < 3 := by decide
    have h2 : (Polynomial.X ^ 3 + Polynomial.C (x ^ 2) * Polynomial.X :
        Polynomial RealPuiseux).natDegree = 3 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have h3 : (Polynomial.C (x ^ 6 - realPuiseuxUniformizer) :
        Polynomial RealPuiseux).natDegree <
        (Polynomial.X ^ 3 + Polynomial.C (x ^ 2) * Polynomial.X :
          Polynomial RealPuiseux).natDegree := by
      rw [h2, Polynomial.natDegree_C]; decide
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h3, h2]
  obtain ⟨u, hu⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := qcub)
    (by rw [hqcub_deg]; decide)
  have hu_eq : u ^ 3 + x ^ 2 * u + (x ^ 6 - realPuiseuxUniformizer) = 0 := by
    simpa [qcub, Polynomial.IsRoot.def] using hu
  have hu_pos : 0 < u := by
    have hmul : u * (u ^ 2 + x ^ 2) = realPuiseuxUniformizer - x ^ 6 := by
      linear_combination hu_eq
    have hden : 0 < u ^ 2 + x ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hx_pos)
    have hnum : 0 < realPuiseuxUniformizer - x ^ 6 := sub_pos.mpr hx6_lt
    exact pos_of_mul_pos_left (hmul ▸ hnum) hden.le
  obtain ⟨y, hy⟩ := (realPuiseux_nonneg_iff_isSquare u).mp hu_pos.le
  refine ⟨y, ?_⟩
  change x ^ 6 + x ^ 2 * y ^ 2 + y ^ 6 = realPuiseuxUniformizer
  have hy2 : y ^ 2 = u := by rw [sq, ← hy]
  have hy6 : y ^ 6 = u ^ 3 := by
    calc y ^ 6 = (y ^ 2) ^ 3 := by ring
      _ = u ^ 3 := by rw [hy2]
  rw [hy2, hy6]
  linear_combination hu_eq

/-- The vanishing ideal of `example328PuiseuxCurve` over `RealPuiseux` is generated by `curvePoly`. -/
theorem vanishingIdeal_curve :
    AlgebraicSets.vanishingIdeal example328PuiseuxCurve = Ideal.span {curvePoly} := by
  have hp_mem : curvePoly ∈ AlgebraicSets.vanishingIdeal example328PuiseuxCurve := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro p hp
    change p 0 ^ 6 + p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 6 = realPuiseuxUniformizer at hp
    simp [curvePoly, hp]
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_span_singleton]
    let P : Polynomial (Polynomial RealPuiseux) := mvPolyFin2Equiv RealPuiseux curvePoly
    let F : Polynomial (Polynomial RealPuiseux) := mvPolyFin2Equiv RealPuiseux f
    have hP_eq : P = Polynomial.X ^ 6 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 6 - Polynomial.C realPuiseuxUniformizer) := by
      simp only [P, curvePoly, map_sub, map_add, map_mul, map_pow, mvPolyFin2Equiv_X0,
        mvPolyFin2Equiv_X1, mvPolyFin2Equiv_C]
      ring
    have hP_monic : P.Monic := by
      rw [hP_eq]
      have hdeg2 : (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux) *
          Polynomial.X ^ 2).degree <
          (Polynomial.X ^ 6 : Polynomial (Polynomial RealPuiseux)).degree := by
        calc (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux) * Polynomial.X ^ 2).degree
            ≤ (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux)).degree +
              (Polynomial.X ^ 2 : Polynomial (Polynomial RealPuiseux)).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; rfl)
          _ < 6 := by norm_num
          _ = (Polynomial.X ^ 6 : Polynomial (Polynomial RealPuiseux)).degree := by
              rw [Polynomial.degree_X_pow]; rfl
      have hdeg1 : (Polynomial.C (Polynomial.X ^ 6 - Polynomial.C realPuiseuxUniformizer :
          Polynomial RealPuiseux)).degree <
          (Polynomial.X ^ 6 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 :
            Polynomial (Polynomial RealPuiseux)).degree := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg2, Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      exact ((Polynomial.monic_X_pow 6).add_of_left hdeg2).add_of_left hdeg1
    have hP_irr : Irreducible P :=
      (MulEquiv.irreducible_iff (mvPolyFin2Equiv RealPuiseux).toMulEquiv).mpr curvePoly_irreducible
    let K := FractionRing (Polynomial RealPuiseux)
    let ιK : Polynomial RealPuiseux →+* K := algebraMap (Polynomial RealPuiseux) K
    have hιK : Function.Injective ιK := IsFractionRing.injective (Polynomial RealPuiseux) K
    have hPK_irr : Irreducible (P.map ιK) :=
      (hP_monic.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hP_irr
    -- Over `K[Y]`, either `P_K ∣ F_K` or `IsCoprime P_K F_K`
    by_cases hdvdK : P.map ιK ∣ F.map ιK
    · have hrem : F %ₘ P = 0 := by
        by_contra hrem0
        have hdiv := Polynomial.modByMonic_add_div F P
        have hrem_dvd : P.map ιK ∣ (F %ₘ P).map ιK := by
          have h1 := congrArg (Polynomial.map ιK) hdiv
          rw [Polynomial.map_add, Polynomial.map_mul] at h1
          have hsum : (F %ₘ P).map ιK = F.map ιK - P.map ιK * (F /ₘ P).map ιK :=
            eq_sub_of_add_eq h1
          rw [hsum]
          exact dvd_sub hdvdK (dvd_mul_right _ _)
        have hremK_ne0 : (F %ₘ P).map ιK ≠ 0 := fun h0 =>
          hrem0 (Polynomial.map_injective ιK hιK (h0.trans (Polynomial.map_zero ιK).symm))
        have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hremK_ne0
        have hlt : (F %ₘ P).natDegree < P.natDegree := by
          have hlt' := Polynomial.degree_modByMonic_lt F hP_monic
          rw [Polynomial.degree_eq_natDegree hrem0,
            Polynomial.degree_eq_natDegree hP_monic.ne_zero] at hlt'
          exact WithBot.coe_lt_coe.mp hlt'
        rw [Polynomial.natDegree_map_eq_of_injective hιK,
          Polynomial.natDegree_map_eq_of_injective hιK] at hle
        omega
      have hdiv : P * (F /ₘ P) = F := by
        have h := Polynomial.modByMonic_add_div F P
        rwa [hrem, zero_add] at h
      refine ⟨(mvPolyFin2Equiv RealPuiseux).symm (F /ₘ P), ?_⟩
      apply (mvPolyFin2Equiv RealPuiseux).injective
      rw [map_mul, AlgEquiv.apply_symm_apply]
      exact hdiv.symm
    · exfalso
      have hcop : IsCoprime (P.map ιK) (F.map ιK) := by
        let gK := EuclideanDomain.gcd (P.map ιK) (F.map ιK)
        have hg_unit : IsUnit gK := by
          obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (P.map ιK) (F.map ιK)
          rcases hPK_irr.isUnit_or_isUnit hq with hu | hu
          · exact hu
          · exfalso
            obtain ⟨u, hu'⟩ := hu
            have hP_dvd_g : P.map ιK ∣ gK := by
              refine ⟨(u⁻¹ : (Polynomial K)ˣ), ?_⟩
              rw [hq, ← hu', mul_assoc, Units.mul_inv, mul_one]
            exact hdvdK (hP_dvd_g.trans (EuclideanDomain.gcd_dvd_right (P.map ιK) (F.map ιK)))
        exact EuclideanDomain.gcd_isUnit_iff.mp hg_unit
      obtain ⟨u, v, huv⟩ := hcop
      -- Clear denominators of `u` and `v` in `Polynomial RealPuiseux`
      let S : Finset K :=
        (Finset.range (u.natDegree + 1)).image u.coeff ∪
        (Finset.range (v.natDegree + 1)).image v.coeff
      obtain ⟨⟨d, hd_mem⟩, hmult⟩ :=
        IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial RealPuiseux)) S id
      have hd_ne0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
      have hu_lift : ∃ U : Polynomial (Polynomial RealPuiseux),
          U.map ιK = Polynomial.C (ιK d) * u := by
        have hcoeff : ∀ i : ℕ, ∃ c : Polynomial RealPuiseux, ιK c = ιK d * u.coeff i := by
          intro i
          by_cases hi : i ≤ u.natDegree
          · have hmemS : u.coeff i ∈ S := Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
            obtain ⟨c, hc⟩ := hmult (u.coeff i) hmemS
            exact ⟨c, by simpa [Algebra.smul_def, ιK] using hc⟩
          · refine ⟨0, ?_⟩
            rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), mul_zero]
        choose c hc using hcoeff
        refine ⟨∑ i ∈ Finset.range (u.natDegree + 1), Polynomial.monomial i (c i), ?_⟩
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        by_cases hi : i ≤ u.natDegree
        · rw [Finset.sum_eq_single i]
          · simp [hc i]
          · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), mul_zero,
            Finset.sum_eq_zero]
          · exact map_zero ιK
          · intro j hj
            rw [Finset.mem_range] at hj
            simp [Polynomial.coeff_monomial, show j ≠ i by omega]
      have hv_lift : ∃ V : Polynomial (Polynomial RealPuiseux),
          V.map ιK = Polynomial.C (ιK d) * v := by
        have hcoeff : ∀ i : ℕ, ∃ c : Polynomial RealPuiseux, ιK c = ιK d * v.coeff i := by
          intro i
          by_cases hi : i ≤ v.natDegree
          · have hmemS : v.coeff i ∈ S := Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
            obtain ⟨c, hc⟩ := hmult (v.coeff i) hmemS
            exact ⟨c, by simpa [Algebra.smul_def, ιK] using hc⟩
          · refine ⟨0, ?_⟩
            rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), mul_zero]
        choose c hc using hcoeff
        refine ⟨∑ i ∈ Finset.range (v.natDegree + 1), Polynomial.monomial i (c i), ?_⟩
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        by_cases hi : i ≤ v.natDegree
        · rw [Finset.sum_eq_single i]
          · simp [hc i]
          · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), mul_zero,
            Finset.sum_eq_zero]
          · exact map_zero ιK
          · intro j hj
            rw [Finset.mem_range] at hj
            simp [Polynomial.coeff_monomial, show j ≠ i by omega]
      obtain ⟨U, hU⟩ := hu_lift
      obtain ⟨V, hV⟩ := hv_lift
      have hbezout : U * P + V * F = Polynomial.C d := by
        apply Polynomial.map_injective ιK hιK
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hU, hV]
        calc Polynomial.C (ιK d) * u * P.map ιK + Polynomial.C (ιK d) * v * F.map ιK
            = Polynomial.C (ιK d) * (u * P.map ιK + v * F.map ιK) := by ring
          _ = Polynomial.C (ιK d) := by rw [huv, mul_one]
      -- `d` vanishes at the `x`-coordinate of every point of `example328PuiseuxCurve`
      have hd_vanish : ∀ p ∈ example328PuiseuxCurve, d.eval (p 0) = 0 := by
        intro p hp
        have hP0 : (P.map (Polynomial.evalRingHom (p 0))).eval (p 1) = 0 := by
          rw [← eval_eq_eval_mvPolyFin2Equiv]
          simpa [MvPolynomial.aeval_eq_eval] using
            MvPolynomial.mem_vanishingIdeal_iff.mp hp_mem p hp
        have hF0 : (F.map (Polynomial.evalRingHom (p 0))).eval (p 1) = 0 := by
          rw [← eval_eq_eval_mvPolyFin2Equiv]
          simpa [MvPolynomial.aeval_eq_eval] using
            MvPolynomial.mem_vanishingIdeal_iff.mp hf p hp
        have h1 := congrArg (fun G : Polynomial (Polynomial RealPuiseux) =>
          (G.map (Polynomial.evalRingHom (p 0))).eval (p 1)) hbezout
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom] at h1
        rw [hP0, hF0, mul_zero, mul_zero, add_zero] at h1
        exact h1.symm
      -- Produce infinitely many `x`-coordinates of points on `example328PuiseuxCurve`
      let τ : RealPuiseux := puiseuxRoot (k := ℝ) 6
      have hτ_pos : 0 < τ := puiseuxRoot_real_pos 6
      have hτ_pow : τ ^ 6 = realPuiseuxUniformizer := puiseuxRoot_pow (k := ℝ) 6
      let xseq : ℕ → RealPuiseux := fun n => τ / ((n : RealPuiseux) + 2)
      have hxseq_inj : Function.Injective xseq := by
        intro m n hmn
        dsimp only [xseq] at hmn
        have hm : (0 : RealPuiseux) < (m : RealPuiseux) + 2 := by positivity
        have hn : (0 : RealPuiseux) < (n : RealPuiseux) + 2 := by positivity
        have h1 := (div_eq_div_iff hm.ne' hn.ne').mp hmn
        have h2 : (m : RealPuiseux) + 2 = (n : RealPuiseux) + 2 :=
          mul_left_cancel₀ hτ_pos.ne' (by linarith)
        exact Nat.cast_injective (by linarith : (m : RealPuiseux) = (n : RealPuiseux))
      have hxseq_roots : ∀ n : ℕ, d.IsRoot (xseq n) := by
        intro n
        have hden : (0 : RealPuiseux) < (n : RealPuiseux) + 2 := by positivity
        have hx_pos : 0 < xseq n := div_pos hτ_pos hden
        have hx_lt : xseq n < τ := by
          dsimp only [xseq]
          rw [div_lt_iff₀ hden]
          have h1 : (1 : RealPuiseux) < (n : RealPuiseux) + 2 := by
            have : (0 : RealPuiseux) ≤ (n : RealPuiseux) := Nat.cast_nonneg n
            linarith
          exact lt_mul_of_one_lt_right hτ_pos h1
        have hx6_lt : xseq n ^ 6 < realPuiseuxUniformizer := by
          rw [← hτ_pow]
          exact pow_lt_pow_left₀ hx_lt hx_pos.le (by decide)
        obtain ⟨y, hy⟩ := exists_y_on_curve_of_pow6_lt hx_pos hx6_lt
        exact hd_vanish ![xseq n, y] hy
      have hinf : (Set.range xseq).Infinite := Set.infinite_range_of_injective hxseq_inj
      exact hinf ((Finset.finite_toSet d.roots.toFinset).subset (by
        rintro _ ⟨n, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hd_ne0).mpr (hxseq_roots n)))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)

theorem curve_dim : AlgebraicSets.dim example328PuiseuxCurve = (1 : ℕ) := by
  rw [AlgebraicSets.dim]
  let e := Ideal.quotientEquivAlgOfEq RealPuiseux vanishingIdeal_curve
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  have himg : mvPolyFin2Equiv RealPuiseux curvePoly =
      Polynomial.X ^ 6 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 6 - Polynomial.C realPuiseuxUniformizer) := by
    simp only [curvePoly, map_sub, map_add, map_mul, map_pow, mvPolyFin2Equiv_X0,
      mvPolyFin2Equiv_X1, mvPolyFin2Equiv_C]
    ring
  refine ringKrullDim_quotient_monic_fin2 curvePoly ?_ ?_
  · rw [himg]
    have hdeg2 : (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux) *
        Polynomial.X ^ 2).degree <
        (Polynomial.X ^ 6 : Polynomial (Polynomial RealPuiseux)).degree := by
      calc (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux) * Polynomial.X ^ 2).degree
          ≤ (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux)).degree +
            (Polynomial.X ^ 2 : Polynomial (Polynomial RealPuiseux)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; rfl)
        _ < 6 := by norm_num
        _ = (Polynomial.X ^ 6 : Polynomial (Polynomial RealPuiseux)).degree := by
            rw [Polynomial.degree_X_pow]; rfl
    have hdeg1 : (Polynomial.C (Polynomial.X ^ 6 - Polynomial.C realPuiseuxUniformizer :
        Polynomial RealPuiseux)).degree <
        (Polynomial.X ^ 6 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 :
          Polynomial (Polynomial RealPuiseux)).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg2, Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact ((Polynomial.monic_X_pow 6).add_of_left hdeg2).add_of_left hdeg1
  · rw [himg]
    have hdeg2 : (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux) *
        Polynomial.X ^ 2).natDegree <
        (Polynomial.X ^ 6 : Polynomial (Polynomial RealPuiseux)).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux) *
            Polynomial.X ^ 2).natDegree
          ≤ (Polynomial.C (Polynomial.X ^ 2 : Polynomial RealPuiseux)).natDegree +
            (Polynomial.X ^ 2 : Polynomial (Polynomial RealPuiseux)).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 2 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
        _ < 6 := by decide
    have hsum : (Polynomial.X ^ 6 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 :
        Polynomial (Polynomial RealPuiseux)).natDegree = 6 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, Polynomial.natDegree_X_pow]
    have hdeg1 : (Polynomial.C (Polynomial.X ^ 6 - Polynomial.C realPuiseuxUniformizer :
        Polynomial RealPuiseux)).natDegree <
        (Polynomial.X ^ 6 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 :
          Polynomial (Polynomial RealPuiseux)).natDegree := by
      rw [hsum, Polynomial.natDegree_C]; decide
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg1, hsum]
    decide

/-! #### Square roots and radial homeomorphism over any real closed field -/

section RadialHomeomorph

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- The unique nonnegative square root of a nonnegative element in a real closed ordered field
(and `0` for negative inputs). -/
def rcSqrt (a : R) : R :=
  if h : 0 ≤ a then
    |Classical.choose (IsRealClosed.nonneg_iff_isSquare.mp h)|
  else 0

theorem rcSqrt_nonneg (a : R) : 0 ≤ rcSqrt a := by
  unfold rcSqrt
  split_ifs with h
  · exact abs_nonneg _
  · exact le_rfl

theorem rcSqrt_sq {a : R} (ha : 0 ≤ a) : rcSqrt a ^ 2 = a := by
  simp only [rcSqrt, ha, ↓reduceDIte]
  rw [sq_abs, sq]
  exact (Classical.choose_spec (IsRealClosed.nonneg_iff_isSquare.mp ha)).symm

theorem rcSqrt_pos {a : R} (ha : 0 < a) : 0 < rcSqrt a := by
  rcases eq_or_lt_of_le (rcSqrt_nonneg a) with h0 | hpos
  · have hsq := rcSqrt_sq ha.le
    rw [← h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    linarith
  · exact hpos

theorem rcSqrt_sq_eq_self {r : R} (hr : 0 ≤ r) : rcSqrt (r ^ 2) = r := by
  have hsq : rcSqrt (r ^ 2) ^ 2 = r ^ 2 := rcSqrt_sq (sq_nonneg r)
  have hnn : 0 ≤ rcSqrt (r ^ 2) := rcSqrt_nonneg _
  nlinarith

theorem continuous_of_isOpen_preimage_Ioi_Iio {X S : Type*} [TopologicalSpace X]
    [LinearOrder S] [TopologicalSpace S] [OrderTopology S] {f : X → S}
    (hgt : ∀ a : S, IsOpen (f ⁻¹' Set.Ioi a))
    (hlt : ∀ a : S, IsOpen (f ⁻¹' Set.Iio a)) : Continuous f := by
  rw [OrderTopology.topology_eq_generate_intervals (α := S), continuous_generateFrom_iff]
  rintro s ⟨a, rfl | rfl⟩
  · exact hgt a
  · exact hlt a

theorem continuous_rcSqrt_on_pos [TopologicalSpace R] [OrderTopology R] :
    Continuous (fun x : {a : R // 0 < a} => rcSqrt x.val) := by
  refine continuous_of_isOpen_preimage_Ioi_Iio ?_ ?_
  · intro c
    by_cases hc : c ≤ 0
    · have huniv : (fun x : {a : R // 0 < a} => rcSqrt x.val) ⁻¹' Set.Ioi c = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        exact lt_of_le_of_lt hc (rcSqrt_pos x.property)
      rw [huniv]
      exact isOpen_univ
    · push Not at hc
      have heq : (fun x : {a : R // 0 < a} => rcSqrt x.val) ⁻¹' Set.Ioi c =
          {x : {a : R // 0 < a} | c ^ 2 < x.val} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
        constructor
        · intro hlt
          rw [← rcSqrt_sq x.property.le]
          exact pow_lt_pow_left₀ hlt hc.le (by decide)
        · intro hlt
          by_contra hle
          push Not at hle
          have := pow_le_pow_left₀ (rcSqrt_nonneg x.val) hle 2
          rw [rcSqrt_sq x.property.le] at this
          linarith
      rw [heq]
      exact isOpen_lt continuous_const continuous_subtype_val
  · intro c
    by_cases hc : c ≤ 0
    · have hempty : (fun x : {a : R // 0 < a} => rcSqrt x.val) ⁻¹' Set.Iio c = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans hc (rcSqrt_pos x.property).le
      rw [hempty]
      exact isOpen_empty
    · push Not at hc
      have heq : (fun x : {a : R // 0 < a} => rcSqrt x.val) ⁻¹' Set.Iio c =
          {x : {a : R // 0 < a} | x.val < c ^ 2} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
        constructor
        · intro hlt
          rw [← rcSqrt_sq x.property.le]
          exact pow_lt_pow_left₀ hlt (rcSqrt_nonneg x.val) (by decide)
        · intro hlt
          by_contra hle
          push Not at hle
          have := pow_le_pow_left₀ hc.le hle 2
          rw [rcSqrt_sq x.property.le] at this
          linarith
      rw [heq]
      exact isOpen_lt continuous_subtype_val continuous_const

/-- The radial evaluation function `ρ ↦ ρ⁶ (c⁶ + s⁶) + ρ⁴ c²s²` along a unit vector
`u = (c, s) ∈ S¹(R)`. -/
def rayPoly328 (u : unitCircle R) (ρ : R) : R :=
  ρ ^ 6 * (u.val 0 ^ 6 + u.val 1 ^ 6) + ρ ^ 4 * (u.val 0 ^ 2 * u.val 1 ^ 2)

omit [IsRealClosed R] in
theorem rayCoeffA_pos (u : unitCircle R) : 0 < u.val 0 ^ 6 + u.val 1 ^ 6 := by
  have hu : u.val 0 ^ 2 + u.val 1 ^ 2 = 1 := u.property
  have h0 : 0 ≤ u.val 0 ^ 2 := sq_nonneg _
  have h1 : 0 ≤ u.val 1 ^ 2 := sq_nonneg _
  have h60 : u.val 0 ^ 6 = (u.val 0 ^ 2) ^ 3 := by ring
  have h61 : u.val 1 ^ 6 = (u.val 1 ^ 2) ^ 3 := by ring
  rw [h60, h61]
  by_cases hc : (1 / 2 : R) ≤ u.val 0 ^ 2
  · have ha : (1 / 8 : R) ≤ (u.val 0 ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : R) ≤ 1 / 2) hc 3
      linarith [show (1 / 2 : R) ^ 3 = 1 / 8 by norm_num]
    have hb : 0 ≤ (u.val 1 ^ 2) ^ 3 := pow_nonneg h1 3
    linarith
  · have hs : (1 / 2 : R) ≤ u.val 1 ^ 2 := by linarith
    have hb : (1 / 8 : R) ≤ (u.val 1 ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : R) ≤ 1 / 2) hs 3
      linarith [show (1 / 2 : R) ^ 3 = 1 / 8 by norm_num]
    have ha : 0 ≤ (u.val 0 ^ 2) ^ 3 := pow_nonneg h0 3
    linarith

omit [IsRealClosed R] in
theorem rayPoly328_strictMono (u : unitCircle R) :
    StrictMonoOn (rayPoly328 u) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold rayPoly328
  have hA : 0 < u.val 0 ^ 6 + u.val 1 ^ 6 := rayCoeffA_pos u
  have hB : 0 ≤ u.val 0 ^ 2 * u.val 1 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by decide)
  have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha hab.le 4
  nlinarith

theorem exists_unique_radialRadius328 {t : R} (ht : 0 < t) (u : unitCircle R) :
    ∃! r : R, 0 < r ∧ rayPoly328 u r = t := by
  let A : R := u.val 0 ^ 6 + u.val 1 ^ 6
  let B : R := u.val 0 ^ 2 * u.val 1 ^ 2
  have hA : 0 < A := rayCoeffA_pos u
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- First find a positive root `w > 0` of `A w³ + B w² - t = 0`
  have hw_exists : ∃ w : R, 0 < w ∧ A * w ^ 3 + B * w ^ 2 = t := by
    let Q : Polynomial R :=
      Polynomial.C A * Polynomial.X ^ 3 + Polynomial.C B * Polynomial.X ^ 2 - Polynomial.C t
    have hQ_deg : Q.natDegree = 3 := by
      have hdeg3 : (Polynomial.C A * Polynomial.X ^ 3 : Polynomial R).natDegree = 3 := by
        rw [Polynomial.natDegree_C_mul hA.ne', Polynomial.natDegree_X_pow]
      have hdeg2 : (Polynomial.C B * Polynomial.X ^ 2 : Polynomial R).natDegree <
          (Polynomial.C A * Polynomial.X ^ 3 : Polynomial R).natDegree := by
        rw [hdeg3]
        calc (Polynomial.C B * Polynomial.X ^ 2).natDegree
            ≤ (Polynomial.C B).natDegree + (Polynomial.X ^ 2 : Polynomial R).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 2 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
          _ < 3 := by decide
      have hadd : (Polynomial.C A * Polynomial.X ^ 3 + Polynomial.C B * Polynomial.X ^ 2 :
          Polynomial R).natDegree = 3 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg3]
      have hdeg0 : (Polynomial.C t : Polynomial R).natDegree <
          (Polynomial.C A * Polynomial.X ^ 3 + Polynomial.C B * Polynomial.X ^ 2 :
            Polynomial R).natDegree := by
        rw [hadd, Polynomial.natDegree_C]; decide
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg0, hadd]
    obtain ⟨w₁, hw₁⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := Q)
      (by rw [hQ_deg]; decide)
    have hw₁_eq : A * w₁ ^ 3 + B * w₁ ^ 2 = t := by
      have h1 : A * w₁ ^ 3 + B * w₁ ^ 2 - t = 0 := by simpa [Q, Polynomial.IsRoot.def] using hw₁
      linarith
    by_cases hw₁_pos : 0 < w₁
    · exact ⟨w₁, hw₁_pos, hw₁_eq⟩
    · have hw₁_neg : w₁ < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hw₁_pos) with hlt | rfl
        · exact hlt
        · simp at hw₁_eq; linarith
      -- Factor out `(w - w₁)` and take the positive root of the quadratic `A w² + p₁ w + q₁ = 0`
      let p₁ : R := A * w₁ + B
      let q₁ : R := t / w₁
      have hq₁_neg : q₁ < 0 := div_neg_of_pos_of_neg ht hw₁_neg
      let Δ : R := p₁ ^ 2 - 4 * A * q₁
      have hΔ_gt : p₁ ^ 2 < Δ := by
        dsimp only [Δ]
        have : 0 < -4 * A * q₁ := by nlinarith
        linarith
      have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg p₁) hΔ_gt
      let δ : R := rcSqrt Δ
      have hδ_pos : 0 < δ := rcSqrt_pos hΔ_pos
      have hδ_sq : δ ^ 2 = Δ := rcSqrt_sq hΔ_pos.le
      have hp₁_lt_δ : p₁ < δ := by
        by_contra hle
        push Not at hle
        have h1 : δ ^ 2 ≤ p₁ ^ 2 := by nlinarith
        linarith
      let w₂ : R := (-p₁ + δ) / (2 * A)
      have hw₂_pos : 0 < w₂ := div_pos (by linarith) (by linarith)
      have hquad : A * w₂ ^ 2 + p₁ * w₂ + q₁ = 0 := by
        dsimp only [w₂]
        have h2A : (2 : R) * A ≠ 0 := by positivity
        field_simp [h2A]
        have hΔ' : δ ^ 2 = p₁ ^ 2 - 4 * A * q₁ := hδ_sq
        linear_combination hΔ'
      have hcub : A * w₂ ^ 3 + B * w₂ ^ 2 - t =
          (w₂ - w₁) * (A * w₂ ^ 2 + p₁ * w₂ + q₁) := by
        have hq₁_mul : q₁ * w₁ = t := div_mul_cancel₀ t hw₁_neg.ne
        have hrel : A * w₁ ^ 2 + B * w₁ = q₁ := by
          apply mul_right_cancel₀ hw₁_neg.ne
          calc (A * w₁ ^ 2 + B * w₁) * w₁ = A * w₁ ^ 3 + B * w₁ ^ 2 := by ring
            _ = t := hw₁_eq
            _ = q₁ * w₁ := hq₁_mul.symm
        dsimp only [p₁]
        linear_combination w₂ * hrel + hq₁_mul
      refine ⟨w₂, hw₂_pos, ?_⟩
      rw [hquad, mul_zero] at hcub
      linarith
  obtain ⟨w, hw_pos, hw_eq⟩ := hw_exists
  let r : R := rcSqrt w
  have hr_pos : 0 < r := rcSqrt_pos hw_pos
  have hr_sq : r ^ 2 = w := rcSqrt_sq hw_pos.le
  have hr_eq : rayPoly328 u r = t := by
    unfold rayPoly328
    have h6 : r ^ 6 = w ^ 3 := by rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr_sq]
    have h4 : r ^ 4 = w ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
    rw [h6, h4]
    dsimp only [A, B] at hw_eq
    linear_combination hw_eq
  refine ⟨r, ⟨hr_pos, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_pos, hr'_eq⟩
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · exact absurd (hr'_eq.trans hr_eq.symm) (rayPoly328_strictMono u hr'_pos.le hr_pos.le hlt).ne
  · rfl
  · exact absurd (hr_eq.trans hr'_eq.symm) (rayPoly328_strictMono u hr_pos.le hr'_pos.le hgt).ne

/-- The unique positive radial scaling factor sending `u ∈ S¹(R)` onto `{x⁶ + x²y² + y⁶ = t}`. -/
def radialRadius328 {t : R} (ht : 0 < t) (u : unitCircle R) : R :=
  Classical.choose (exists_unique_radialRadius328 ht u).exists

theorem radialRadius328_pos {t : R} (ht : 0 < t) (u : unitCircle R) :
    0 < radialRadius328 ht u :=
  (Classical.choose_spec (exists_unique_radialRadius328 ht u).exists).1

theorem rayPoly328_radialRadius328 {t : R} (ht : 0 < t) (u : unitCircle R) :
    rayPoly328 u (radialRadius328 ht u) = t :=
  (Classical.choose_spec (exists_unique_radialRadius328 ht u).exists).2

theorem radialRadius328_eq_of_rayPoly328 {t : R} (ht : 0 < t) (u : unitCircle R) {r : R}
    (hr : 0 < r) (heq : rayPoly328 u r = t) : radialRadius328 ht u = r :=
  (exists_unique_radialRadius328 ht u).unique
    ⟨radialRadius328_pos ht u, rayPoly328_radialRadius328 ht u⟩ ⟨hr, heq⟩

theorem continuous_radialRadius328 [TopologicalSpace R] [OrderTopology R] {t : R} (ht : 0 < t) :
    Continuous (radialRadius328 ht) := by
  refine continuous_of_isOpen_preimage_Ioi_Iio ?_ ?_
  · intro a
    by_cases ha : a ≤ 0
    · have huniv : radialRadius328 ht ⁻¹' Set.Ioi a = Set.univ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        exact lt_of_le_of_lt ha (radialRadius328_pos ht u)
      rw [huniv]
      exact isOpen_univ
    · push Not at ha
      have heq : radialRadius328 ht ⁻¹' Set.Ioi a = {u : unitCircle R | rayPoly328 u a < t} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
        have hrt := rayPoly328_radialRadius328 ht u
        calc a < radialRadius328 ht u
            ↔ rayPoly328 u a < rayPoly328 u (radialRadius328 ht u) :=
              ((rayPoly328_strictMono u).lt_iff_lt ha.le (radialRadius328_pos ht u).le).symm
          _ ↔ rayPoly328 u a < t := by rw [hrt]
      rw [heq]
      have hc0 : Continuous (fun u : unitCircle R => u.val 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hc1 : Continuous (fun u : unitCircle R => u.val 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      have hcont : Continuous (fun u : unitCircle R => rayPoly328 u a) :=
        (continuous_const.mul ((hc0.pow 6).add (hc1.pow 6))).add
          (continuous_const.mul ((hc0.pow 2).mul (hc1.pow 2)))
      exact isOpen_lt hcont continuous_const
  · intro a
    by_cases ha : a ≤ 0
    · have hempty : radialRadius328 ht ⁻¹' Set.Iio a = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans ha (radialRadius328_pos ht u).le
      rw [hempty]
      exact isOpen_empty
    · push Not at ha
      have heq : radialRadius328 ht ⁻¹' Set.Iio a = {u : unitCircle R | t < rayPoly328 u a} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
        have hrt := rayPoly328_radialRadius328 ht u
        calc radialRadius328 ht u < a
            ↔ rayPoly328 u (radialRadius328 ht u) < rayPoly328 u a :=
              ((rayPoly328_strictMono u).lt_iff_lt (radialRadius328_pos ht u).le ha.le).symm
          _ ↔ t < rayPoly328 u a := by rw [hrt]
      rw [heq]
      have hc0 : Continuous (fun u : unitCircle R => u.val 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hc1 : Continuous (fun u : unitCircle R => u.val 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      have hcont : Continuous (fun u : unitCircle R => rayPoly328 u a) :=
        (continuous_const.mul ((hc0.pow 6).add (hc1.pow 6))).add
          (continuous_const.mul ((hc0.pow 2).mul (hc1.pow 2)))
      exact isOpen_lt continuous_const hcont

end RadialHomeomorph

/-- Quantifier-free characterization of positive radial collinearity with a unit vector: for a
nonzero point `(x, y)` and `(c, s) ∈ S¹`, `(c, s) = (x / √(x²+y²), y / √(x²+y²))` if and only if
`x * s - y * c = 0` and `0 < x * c + y * s`. -/
theorem radial_eq_iff {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {x y c s : R} (hpos : 0 < x ^ 2 + y ^ 2) (hcirc : c ^ 2 + s ^ 2 = 1) :
    (x / rcSqrt (x ^ 2 + y ^ 2) = c ∧ y / rcSqrt (x ^ 2 + y ^ 2) = s) ↔
      (x * s - y * c = 0 ∧ 0 < x * c + y * s) := by
  let r : R := rcSqrt (x ^ 2 + y ^ 2)
  have hr_pos : 0 < r := rcSqrt_pos hpos
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := rcSqrt_sq hpos.le
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hr_pos.ne']
      ring
    · have heq : x * (x / r) + y * (y / r) = r := by
        field_simp [hr_pos.ne']
        linarith
      rw [heq]
      exact hr_pos
  · rintro ⟨hcross, hdot⟩
    let ρ : R := x * c + y * s
    have hx : ρ * c = x := by
      calc (x * c + y * s) * c = x * c ^ 2 + (y * c) * s := by ring
        _ = x * c ^ 2 + (x * s) * s := by rw [← sub_eq_zero.mp hcross]
        _ = x * (c ^ 2 + s ^ 2) := by ring
        _ = x := by rw [hcirc, mul_one]
    have hy : ρ * s = y := by
      calc (x * c + y * s) * s = (x * s) * c + y * s ^ 2 := by ring
        _ = (y * c) * c + y * s ^ 2 := by rw [sub_eq_zero.mp hcross]
        _ = y * (c ^ 2 + s ^ 2) := by ring
        _ = y := by rw [hcirc, mul_one]
    have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 := by
      calc ρ ^ 2 = ρ ^ 2 * (c ^ 2 + s ^ 2) := by rw [hcirc, mul_one]
        _ = (ρ * c) ^ 2 + (ρ * s) ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [hx, hy]
    have hρ_eq : ρ = r := by
      have hnn : 0 ≤ ρ := hdot.le
      nlinarith
    change x / r = c ∧ y / r = s
    rw [← hρ_eq]
    constructor
    · rw [← hx, mul_div_cancel_left₀ c hdot.ne']
    · rw [← hy, mul_div_cancel_left₀ s hdot.ne']

private theorem curve_norm_pos (p : example328PuiseuxCurve) : 0 < p.val 0 ^ 2 + p.val 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : p.val 0 = 0 := by nlinarith [sq_nonneg (p.val 0), sq_nonneg (p.val 1)]
  have h1 : p.val 1 = 0 := by nlinarith [sq_nonneg (p.val 0), sq_nonneg (p.val 1)]
  have hp : p.val 0 ^ 6 + p.val 0 ^ 2 * p.val 1 ^ 2 + p.val 1 ^ 6 = realPuiseuxUniformizer :=
    p.property
  rw [h0, h1] at hp
  simp only [zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
    add_zero] at hp
  linarith [realPuiseuxUniformizer_pos]

private def curveToCircle (p : example328PuiseuxCurve) : unitCircle RealPuiseux :=
  ⟨fun i => p.val i / rcSqrt (p.val 0 ^ 2 + p.val 1 ^ 2), by
    have hpos := curve_norm_pos p
    change (p.val 0 / rcSqrt (p.val 0 ^ 2 + p.val 1 ^ 2)) ^ 2 +
      (p.val 1 / rcSqrt (p.val 0 ^ 2 + p.val 1 ^ 2)) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, rcSqrt_sq hpos.le, div_self hpos.ne']⟩

private def circleToCurve (u : unitCircle RealPuiseux) : example328PuiseuxCurve :=
  ⟨fun i => radialRadius328 realPuiseuxUniformizer_pos u * u.val i, by
    change (radialRadius328 realPuiseuxUniformizer_pos u * u.val 0) ^ 6 +
      (radialRadius328 realPuiseuxUniformizer_pos u * u.val 0) ^ 2 *
        (radialRadius328 realPuiseuxUniformizer_pos u * u.val 1) ^ 2 +
      (radialRadius328 realPuiseuxUniformizer_pos u * u.val 1) ^ 6 = realPuiseuxUniformizer
    have hray := rayPoly328_radialRadius328 realPuiseuxUniformizer_pos u
    unfold rayPoly328 at hray
    linear_combination hray⟩

private theorem circleToCurve_leftInverse :
    Function.LeftInverse circleToCurve curveToCircle := by
  intro p
  apply Subtype.ext
  have hpos := curve_norm_pos p
  let ρ : RealPuiseux := rcSqrt (p.val 0 ^ 2 + p.val 1 ^ 2)
  have hρ : 0 < ρ := rcSqrt_pos hpos
  have hray : rayPoly328 (curveToCircle p) ρ = realPuiseuxUniformizer := by
    unfold rayPoly328
    change ρ ^ 6 * ((p.val 0 / ρ) ^ 6 + (p.val 1 / ρ) ^ 6) +
      ρ ^ 4 * ((p.val 0 / ρ) ^ 2 * (p.val 1 / ρ) ^ 2) = realPuiseuxUniformizer
    have hne : ρ ≠ 0 := hρ.ne'
    field_simp [hne]
    have hp : p.val 0 ^ 6 + p.val 0 ^ 2 * p.val 1 ^ 2 + p.val 1 ^ 6 = realPuiseuxUniformizer :=
      p.property
    linear_combination hp
  have hr := radialRadius328_eq_of_rayPoly328 realPuiseuxUniformizer_pos (curveToCircle p) hρ hray
  funext i
  change radialRadius328 realPuiseuxUniformizer_pos (curveToCircle p) * (p.val i / ρ) = p.val i
  rw [hr, mul_div_cancel₀ _ hρ.ne']

private theorem circleToCurve_rightInverse :
    Function.RightInverse circleToCurve curveToCircle := by
  intro u
  apply Subtype.ext
  have hr := radialRadius328_pos realPuiseuxUniformizer_pos u
  have hsq : (radialRadius328 realPuiseuxUniformizer_pos u * u.val 0) ^ 2 +
      (radialRadius328 realPuiseuxUniformizer_pos u * u.val 1) ^ 2 =
      radialRadius328 realPuiseuxUniformizer_pos u ^ 2 := by
    have hu : u.val 0 ^ 2 + u.val 1 ^ 2 = 1 := u.property
    calc _ = radialRadius328 realPuiseuxUniformizer_pos u ^ 2 * (u.val 0 ^ 2 + u.val 1 ^ 2) := by
          ring
      _ = _ := by rw [hu, mul_one]
  funext i
  change radialRadius328 realPuiseuxUniformizer_pos u * u.val i /
    rcSqrt ((radialRadius328 realPuiseuxUniformizer_pos u * u.val 0) ^ 2 +
      (radialRadius328 realPuiseuxUniformizer_pos u * u.val 1) ^ 2) = u.val i
  rw [hsq, rcSqrt_sq_eq_self hr.le, mul_div_cancel_left₀ _ hr.ne']

private theorem continuous_curveToCircle : Continuous curveToCircle := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  let normPos : example328PuiseuxCurve → {a : RealPuiseux // 0 < a} :=
    fun p => ⟨p.val 0 ^ 2 + p.val 1 ^ 2, curve_norm_pos p⟩
  have hcont_normPos : Continuous normPos := by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).pow 2).add
      (((continuous_apply 1).comp continuous_subtype_val).pow 2)
  have hcont_r : Continuous (fun p : example328PuiseuxCurve => rcSqrt (p.val 0 ^ 2 + p.val 1 ^ 2)) :=
    continuous_rcSqrt_on_pos.comp hcont_normPos
  exact ((continuous_apply i).comp continuous_subtype_val).div hcont_r
    (fun p => (rcSqrt_pos (curve_norm_pos p)).ne')

private theorem continuous_circleToCurve : Continuous circleToCurve := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_radialRadius328 realPuiseuxUniformizer_pos).mul
    ((continuous_apply i).comp continuous_subtype_val)

private theorem semialgebraic_graph_curveToCircle :
    Semialgebraic.IsSemialgebraic
      (Semialgebraic.graph (X := curve_isAlgebraicSet.toSemialgebraic)
        (Y := (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic)
        curveToCircle) := by
  let g : Set (Fin (2 + 2) → RealPuiseux) :=
    Semialgebraic.graph (X := curve_isAlgebraicSet.toSemialgebraic)
      (Y := (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic)
      curveToCircle
  change Semialgebraic.IsSemialgebraic g
  have heq : g =
      (((fun z : Fin (2 + 2) → RealPuiseux => z ∘ Fin.castAdd 2) ⁻¹' example328PuiseuxCurve) ∩
       ((fun z : Fin (2 + 2) → RealPuiseux => z ∘ Fin.natAdd 2) ⁻¹' unitCircle RealPuiseux)) ∩
      ({z : Fin (2 + 2) → RealPuiseux |
          MvPolynomial.eval z
            (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2) = 0} ∩
       {z : Fin (2 + 2) → RealPuiseux |
          0 < MvPolynomial.eval z
            (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3)}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, map_sub, map_add, map_mul,
      MvPolynomial.eval_X]
    change (∃ hx : z ∘ Fin.castAdd 2 ∈ example328PuiseuxCurve,
        (curveToCircle ⟨z ∘ Fin.castAdd 2, hx⟩).val = z ∘ Fin.natAdd 2) ↔ _
    have hz0 : (z ∘ Fin.castAdd 2) 0 = z 0 := rfl
    have hz1 : (z ∘ Fin.castAdd 2) 1 = z 1 := rfl
    have hz2 : (z ∘ Fin.natAdd 2) 0 = z 2 := rfl
    have hz3 : (z ∘ Fin.natAdd 2) 1 = z 3 := rfl
    constructor
    · rintro ⟨hx, hval⟩
      have hS : z ∘ Fin.natAdd 2 ∈ unitCircle RealPuiseux :=
        hval ▸ (curveToCircle ⟨_, hx⟩).property
      refine ⟨⟨hx, hS⟩, ?_⟩
      have hpos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
        have h : 0 < (z ∘ Fin.castAdd 2) 0 ^ 2 + (z ∘ Fin.castAdd 2) 1 ^ 2 :=
          curve_norm_pos ⟨z ∘ Fin.castAdd 2, hx⟩
        rwa [hz0, hz1] at h
      have hS' : z 2 ^ 2 + z 3 ^ 2 = 1 := by
        have h : (z ∘ Fin.natAdd 2) 0 ^ 2 + (z ∘ Fin.natAdd 2) 1 ^ 2 = 1 := hS
        rwa [hz2, hz3] at h
      have h0 : (z ∘ Fin.castAdd 2) 0 / rcSqrt ((z ∘ Fin.castAdd 2) 0 ^ 2 +
          (z ∘ Fin.castAdd 2) 1 ^ 2) = (z ∘ Fin.natAdd 2) 0 := congrFun hval 0
      have h1 : (z ∘ Fin.castAdd 2) 1 / rcSqrt ((z ∘ Fin.castAdd 2) 0 ^ 2 +
          (z ∘ Fin.castAdd 2) 1 ^ 2) = (z ∘ Fin.natAdd 2) 1 := congrFun hval 1
      rw [hz0, hz1, hz2] at h0
      rw [hz0, hz1, hz3] at h1
      exact (radial_eq_iff hpos hS').mp ⟨h0, h1⟩
    · rintro ⟨⟨hx, hS⟩, hcross, hdot⟩
      refine ⟨hx, ?_⟩
      have hpos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
        have h : 0 < (z ∘ Fin.castAdd 2) 0 ^ 2 + (z ∘ Fin.castAdd 2) 1 ^ 2 :=
          curve_norm_pos ⟨z ∘ Fin.castAdd 2, hx⟩
        rwa [hz0, hz1] at h
      have hS' : z 2 ^ 2 + z 3 ^ 2 = 1 := by
        have h : (z ∘ Fin.natAdd 2) 0 ^ 2 + (z ∘ Fin.natAdd 2) 1 ^ 2 = 1 := hS
        rwa [hz2, hz3] at h
      obtain ⟨h0, h1⟩ := (radial_eq_iff hpos hS').mpr ⟨hcross, hdot⟩
      funext i
      fin_cases i
      · change (z ∘ Fin.castAdd 2) 0 / rcSqrt ((z ∘ Fin.castAdd 2) 0 ^ 2 +
            (z ∘ Fin.castAdd 2) 1 ^ 2) = (z ∘ Fin.natAdd 2) 0
        rw [hz0, hz1, hz2]
        exact h0
      · change (z ∘ Fin.castAdd 2) 1 / rcSqrt ((z ∘ Fin.castAdd 2) 0 ^ 2 +
            (z ∘ Fin.castAdd 2) 1 ^ 2) = (z ∘ Fin.natAdd 2) 1
        rw [hz0, hz1, hz3]
        exact h1
  rw [heq]
  exact ((curve_isAlgebraicSet.toSemialgebraic.semialgebraic.preimage_coordinates _).inter
      ((CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic.semialgebraic.preimage_coordinates _)).inter
    ((Semialgebraic.isSemialgebraic_eq_zero _).inter
      (Semialgebraic.isSemialgebraic_pos _))

private theorem semialgebraic_graph_circleToCurve :
    Semialgebraic.IsSemialgebraic
      (Semialgebraic.graph
        (X := (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic)
        (Y := curve_isAlgebraicSet.toSemialgebraic)
        circleToCurve) := by
  let g : Set (Fin (2 + 2) → RealPuiseux) :=
    Semialgebraic.graph
      (X := (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic)
      (Y := curve_isAlgebraicSet.toSemialgebraic)
      circleToCurve
  change Semialgebraic.IsSemialgebraic g
  have heq : g =
      (((fun z : Fin (2 + 2) → RealPuiseux => z ∘ Fin.castAdd 2) ⁻¹' unitCircle RealPuiseux) ∩
       ((fun z : Fin (2 + 2) → RealPuiseux => z ∘ Fin.natAdd 2) ⁻¹' example328PuiseuxCurve)) ∩
      ({z : Fin (2 + 2) → RealPuiseux |
          MvPolynomial.eval z
            (MvPolynomial.X 2 * MvPolynomial.X 1 - MvPolynomial.X 3 * MvPolynomial.X 0) = 0} ∩
       {z : Fin (2 + 2) → RealPuiseux |
          0 < MvPolynomial.eval z
            (MvPolynomial.X 2 * MvPolynomial.X 0 + MvPolynomial.X 3 * MvPolynomial.X 1)}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, map_sub, map_add, map_mul,
      MvPolynomial.eval_X]
    change (∃ hu : z ∘ Fin.castAdd 2 ∈ unitCircle RealPuiseux,
        (circleToCurve ⟨z ∘ Fin.castAdd 2, hu⟩).val = z ∘ Fin.natAdd 2) ↔ _
    have hz0 : (z ∘ Fin.castAdd 2) 0 = z 0 := rfl
    have hz1 : (z ∘ Fin.castAdd 2) 1 = z 1 := rfl
    have hz2 : (z ∘ Fin.natAdd 2) 0 = z 2 := rfl
    have hz3 : (z ∘ Fin.natAdd 2) 1 = z 3 := rfl
    constructor
    · rintro ⟨hu, hval⟩
      have hX : z ∘ Fin.natAdd 2 ∈ example328PuiseuxCurve := hval ▸ (circleToCurve ⟨_, hu⟩).property
      refine ⟨⟨hu, hX⟩, ?_⟩
      have hback : curveToCircle ⟨_, hX⟩ = ⟨_, hu⟩ := by
        have : (⟨_, hX⟩ : example328PuiseuxCurve) = circleToCurve ⟨_, hu⟩ := Subtype.ext hval.symm
        rw [this]
        exact circleToCurve_rightInverse ⟨_, hu⟩
      have hpos : 0 < z 2 ^ 2 + z 3 ^ 2 := by
        have h : 0 < (z ∘ Fin.natAdd 2) 0 ^ 2 + (z ∘ Fin.natAdd 2) 1 ^ 2 :=
          curve_norm_pos ⟨z ∘ Fin.natAdd 2, hX⟩
        rwa [hz2, hz3] at h
      have hu' : z 0 ^ 2 + z 1 ^ 2 = 1 := by
        have h : (z ∘ Fin.castAdd 2) 0 ^ 2 + (z ∘ Fin.castAdd 2) 1 ^ 2 = 1 := hu
        rwa [hz0, hz1] at h
      have h0 : (z ∘ Fin.natAdd 2) 0 / rcSqrt ((z ∘ Fin.natAdd 2) 0 ^ 2 +
          (z ∘ Fin.natAdd 2) 1 ^ 2) = (z ∘ Fin.castAdd 2) 0 :=
        congrFun (congrArg Subtype.val hback) 0
      have h1 : (z ∘ Fin.natAdd 2) 1 / rcSqrt ((z ∘ Fin.natAdd 2) 0 ^ 2 +
          (z ∘ Fin.natAdd 2) 1 ^ 2) = (z ∘ Fin.castAdd 2) 1 :=
        congrFun (congrArg Subtype.val hback) 1
      rw [hz2, hz3, hz0] at h0
      rw [hz2, hz3, hz1] at h1
      exact (radial_eq_iff hpos hu').mp ⟨h0, h1⟩
    · rintro ⟨⟨hu, hX⟩, hcross, hdot⟩
      refine ⟨hu, ?_⟩
      have hpos : 0 < z 2 ^ 2 + z 3 ^ 2 := by
        have h : 0 < (z ∘ Fin.natAdd 2) 0 ^ 2 + (z ∘ Fin.natAdd 2) 1 ^ 2 :=
          curve_norm_pos ⟨z ∘ Fin.natAdd 2, hX⟩
        rwa [hz2, hz3] at h
      have hu' : z 0 ^ 2 + z 1 ^ 2 = 1 := by
        have h : (z ∘ Fin.castAdd 2) 0 ^ 2 + (z ∘ Fin.castAdd 2) 1 ^ 2 = 1 := hu
        rwa [hz0, hz1] at h
      obtain ⟨h0, h1⟩ := (radial_eq_iff hpos hu').mpr ⟨hcross, hdot⟩
      have hto : curveToCircle ⟨_, hX⟩ = ⟨_, hu⟩ := by
        apply Subtype.ext
        funext i
        fin_cases i
        · change (z ∘ Fin.natAdd 2) 0 / rcSqrt ((z ∘ Fin.natAdd 2) 0 ^ 2 +
              (z ∘ Fin.natAdd 2) 1 ^ 2) = (z ∘ Fin.castAdd 2) 0
          rw [hz2, hz3, hz0]
          exact h0
        · change (z ∘ Fin.natAdd 2) 1 / rcSqrt ((z ∘ Fin.natAdd 2) 0 ^ 2 +
              (z ∘ Fin.natAdd 2) 1 ^ 2) = (z ∘ Fin.castAdd 2) 1
          rw [hz2, hz3, hz1]
          exact h1
      have hinv : circleToCurve ⟨_, hu⟩ = ⟨_, hX⟩ := by
        rw [← hto]
        exact circleToCurve_leftInverse ⟨_, hX⟩
      exact congrArg Subtype.val hinv
  rw [heq]
  exact (((CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic.semialgebraic.preimage_coordinates _).inter
      (curve_isAlgebraicSet.toSemialgebraic.semialgebraic.preimage_coordinates _)).inter
    ((Semialgebraic.isSemialgebraic_eq_zero _).inter
      (Semialgebraic.isSemialgebraic_pos _))

/-- Semialgebraic radial homeomorphism from `X = {x⁶ + x²y² + y⁶ = t} ⊆ ℝ⟨⟨t⟩⟩²` onto the unit
circle `S¹(ℝ⟨⟨t⟩⟩)`. -/
def curveHomeomorphCircle :
    Semialgebraic.Homeomorph
      curve_isAlgebraicSet.toSemialgebraic
      (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic where
  hom := ⟨curveToCircle, continuous_curveToCircle, semialgebraic_graph_curveToCircle⟩
  inv := ⟨circleToCurve, continuous_circleToCurve, semialgebraic_graph_circleToCurve⟩
  left_inv := circleToCurve_leftInverse
  right_inv := circleToCurve_rightInverse

end Example328Beta

/-! ### Paper-level results for Example 3.28 -/

/-- **Example 3.28** (containment in `M(ℝ⟨⟨t⟩⟩)²`): every point `(x, y)` of
`X = {x⁶ + x²y² + y⁶ = t} ⊆ ℝ⟨⟨t⟩⟩²` has both coordinates in the maximal ideal `M(ℝ⟨⟨t⟩⟩)` of the
valuation ring of `ℝ⟨⟨t⟩⟩`. -/
theorem example328_subset_maximalIdeal :
    ∀ p ∈ example328PuiseuxCurve, ∀ i : Fin 2, p i ∈ realPuiseuxMaximalIdeal := by
  intro p hp i
  rw [Example328Beta.mem_realPuiseuxMaximalIdeal_iff_orderTop_pos]
  have hp' : p 0 ^ 6 + p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 6 = realPuiseuxUniformizer := hp
  have hmid : 0 ≤ p 0 ^ 2 * p 1 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h06 : 0 ≤ p 0 ^ 6 := by rw [show p 0 ^ 6 = (p 0 ^ 3) ^ 2 by ring]; exact sq_nonneg _
  have h16 : 0 ≤ p 1 ^ 6 := by rw [show p 1 ^ 6 = (p 1 ^ 3) ^ 2 by ring]; exact sq_nonneg _
  apply Example328Beta.orderTop_pos_of_pow_six_le_uniformizer
  fin_cases i
  · change p 0 ^ 6 ≤ realPuiseuxUniformizer; linarith
  · change p 1 ^ 6 ≤ realPuiseuxUniformizer; linarith

/-- **Example 3.28** (closedness): `X = {x⁶ + x²y² + y⁶ = t}` is closed in `ℝ⟨⟨t⟩⟩²` for the
product order topology. -/
theorem example328_isClosed : IsClosed example328PuiseuxCurve :=
  Example328Beta.curve_isAlgebraicSet.isClosed

/-- **Example 3.28** (boundedness): since `X ⊆ M(ℝ⟨⟨t⟩⟩)²`, `X` is coordinate-bounded in
`ℝ⟨⟨t⟩⟩²` (with bound `1`). -/
theorem example328_isCoordinateBounded :
    AlgebraicSets.IsCoordinateBounded example328PuiseuxCurve := by
  refine ⟨1, zero_le_one, fun p hp i => ?_⟩
  exact (Example328Beta.abs_lt_one_of_mem_maximalIdeal (example328_subset_maximalIdeal p hp i)).le

/-- **Example 3.28** (nonvanishing gradient): the gradient of `x⁶ + x²y² + y⁶ - t` does not
vanish at any point of `X`. -/
theorem example328_gradient_ne_zero :
    ∀ p ∈ example328PuiseuxCurve, AlgebraicSets.gradient Example328Beta.curvePoly p ≠ 0 := by
  intro p hp h0
  have hp0_eq : MvPolynomial.pderiv 0 Example328Beta.curvePoly =
      6 * MvPolynomial.X 0 ^ 5 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
    simp only [Example328Beta.curvePoly, map_sub, map_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hp1_eq : MvPolynomial.pderiv 1 Example328Beta.curvePoly =
      2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 6 * MvPolynomial.X 1 ^ 5 := by
    simp only [Example328Beta.curvePoly, map_sub, map_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  have h00 : 6 * p 0 ^ 5 + 2 * p 0 * p 1 ^ 2 = 0 := by
    have h := congrFun h0 0
    simp only [AlgebraicSets.gradient, Pi.zero_apply, hp0_eq, map_add, map_mul, map_pow,
      map_ofNat, MvPolynomial.eval_X] at h
    exact h
  have h01 : 2 * p 0 ^ 2 * p 1 + 6 * p 1 ^ 5 = 0 := by
    have h := congrFun h0 1
    simp only [AlgebraicSets.gradient, Pi.zero_apply, hp1_eq, map_add, map_mul, map_pow,
      map_ofNat, MvPolynomial.eval_X] at h
    exact h
  have hp0 : p 0 = 0 := by
    by_contra hne
    have hfac : p 0 * (6 * p 0 ^ 4 + 2 * p 1 ^ 2) = 0 := by linear_combination h00
    have hpos : 0 < 6 * p 0 ^ 4 + 2 * p 1 ^ 2 := by
      have h4 : 0 < p 0 ^ 4 := by
        rw [show p 0 ^ 4 = (p 0 ^ 2) ^ 2 by ring]
        exact sq_pos_of_pos (sq_pos_of_ne_zero hne)
      nlinarith [sq_nonneg (p 1)]
    exact hne ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  have hp1 : p 1 = 0 := by
    by_contra hne
    have hfac : p 1 * (2 * p 0 ^ 2 + 6 * p 1 ^ 4) = 0 := by linear_combination h01
    have hpos : 0 < 2 * p 0 ^ 2 + 6 * p 1 ^ 4 := by
      have h4 : 0 < p 1 ^ 4 := by
        rw [show p 1 ^ 4 = (p 1 ^ 2) ^ 2 by ring]
        exact sq_pos_of_pos (sq_pos_of_ne_zero hne)
      nlinarith [sq_nonneg (p 0)]
    exact hne ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  have hp' : p 0 ^ 6 + p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 6 = realPuiseuxUniformizer := hp
  rw [hp0, hp1] at hp'
  simp only [zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
    add_zero] at hp'
  linarith [Example328Beta.realPuiseuxUniformizer_pos]

/-- **Example 3.28** (closed bounded nonsingular algebraic set): `X = {x⁶ + x²y² + y⁶ = t}` is a
closed, bounded, pure-dimensional nonsingular algebraic subset of `ℝ⟨⟨t⟩⟩²` of dimension `1`. -/
theorem example328_isClosedBoundedNonsingular :
    AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet example328PuiseuxCurve where
  algebraic := Example328Beta.curve_isAlgebraicSet
  isClosed := example328_isClosed
  isBounded := example328_isCoordinateBounded
  pureDim := ⟨1, Example328Beta.curve_dim, fun p hp => by
    rw [CircleValues.jacobianRank_eq_one_of_principal Example328Beta.vanishingIdeal_curve hp
      (example328_gradient_ne_zero p hp)]⟩

/-- **Example 3.28** (semialgebraic homeomorphism to `S¹`): `X = {x⁶ + x²y² + y⁶ = t}` is
semialgebraically homeomorphic to the unit circle `S¹ ⊆ ℝ⟨⟨t⟩⟩²` via radial projection. -/
def example328_homeomorph_unitCircle :
    Semialgebraic.Homeomorph
      Example328Beta.curve_isAlgebraicSet.toSemialgebraic
      (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic :=
  Example328Beta.curveHomeomorphCircle

/-- **Example 3.28** (`β^{ℝ⟨⟨t⟩⟩}([X]) = 1 + u`): the curve `X = {x⁶ + x²y² + y⁶ = t} ⊆ ℝ⟨⟨t⟩⟩²`
is contained in `M(ℝ⟨⟨t⟩⟩)²`, hence closed and bounded, and is nonsingular of dimension `1`.
Where the paper notes that `X` has a single connected component and deduces `β^{ℝ⟨⟨t⟩⟩}([X]) = 1 + u`,
the Lean proof establishes an explicit semialgebraic radial homeomorphism from `X` onto the unit
circle `S¹(ℝ⟨⟨t⟩⟩)` (`example328_homeomorph_unitCircle`) and applies homeomorphism invariance of
semialgebraic homology (`Theorem323Hypothesis RealPuiseux`, `Semialgebraic.TarskiSeidenberg
RealPuiseux`, and `SemialgebraicCircleHomologyHypothesis RealPuiseux`), writing `Polynomial.X` for
the indeterminate `u`. -/
theorem example328_betaPuR (h : Theorem323Hypothesis RealPuiseux)
    [Semialgebraic.TarskiSeidenberg RealPuiseux]
    (hS1 : SemialgebraicCircleHomologyHypothesis RealPuiseux) :
    betaR h (AlgebraicSets.algebraicSetClass example328PuiseuxCurve) = 1 + Polynomial.X := by
  rw [betaR_poincare h example328PuiseuxCurve example328_isClosedBoundedNonsingular]
  have hpoinc : Theorem323.poincareF2 Example328Beta.curve_isAlgebraicSet.toSemialgebraic =
      Theorem323.poincareF2 (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic := by
    unfold Theorem323.poincareF2
    apply Finset.sum_congr rfl
    intro i _
    rw [SemialgebraicHomology.bettiF2_eq_of_homeomorph example328_homeomorph_unitCircle i]
  rw [hpoinc, semialgebraic_poincareF2_unitCircle hS1]

end MotivicMilnor.Section3
