import MilnorSection3.Milnor.Germ

/-!
# Section 3 · Formal inverse function theorem and Puiseux convergence

Purely algebraic power-series core for Hensel's lemma and the coordinate expansion of `f` in §3.4
of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin):

Via Hensel's lemma, an étale chart identifies the residue tube of `z` with `ℳ^d`, so `f` is
represented in chart coordinates by a vanishing-constant-term real formal power series that
converges at every point of `ℳ^d` (after lifting coordinates into `t^{1/n} ℂ[[t^{1/n}]]`).

This file proves, without any unproved hypotheses or axioms:

1. **Linear/higher-order polynomial decomposition (`linPart`, `highPart`)**: every polynomial
   `p ∈ ℝ[X_1, ..., X_N]` with `p(0) = 0` splits as `p = linPart p + highPart p`, where `linPart p`
   uses the Jacobian entries `∂p/∂X_l (0)` and every monomial of `highPart p` has total degree
   `≥ 2`.
2. **Formal Inverse Function Theorem (`formalInverse`)**: for any real polynomial map
   `Φ : Fin N → ℝ[X_1, ..., X_N]` with `Φ(0) = 0` and invertible Jacobian matrix `DΦ(0) ∈ GL_N(ℝ)`,
   there is a formal power-series inverse `Ψ : Fin N → ℝ[[X_1, ..., X_N]]` with zero constant term
   satisfying `Φ(Ψ(X)) = X`.
3. **Chart inverse and coordinate power series (`chartInverseSeries`, `chartFunctionSeries`)**:
   for any `C : GermChart` with `hC : C.EtaleAtOrigin`, setting the equation coordinates to `0`
   in `formalInverse` yields `ψ : Fin C.ambient → ℝ[[X_1, ..., X_d]]` with `ψ(0) = 0`,
   `F(ψ) = 0`, and `q(ψ) = X`, together with the real power series
   `chartFunctionSeries C hC = f(ψ) ∈ ℝ[[X_1, ..., X_d]]` having no constant term.
4. **Convergence at every point of `ℳ(ℂ⟨⟨t⟩⟩)^d` (and `ℳ(ℝ⟨⟨t⟩⟩)^d`)**:
   every tuple `x ∈ ℳ(K⟨⟨t⟩⟩)^d` (`K = ℂ` or `ℝ`) lies in `(t^{1/n} K[[t^{1/n}]])^d` for a common
   `n > 0`; substituting into `chartInverseSeries C hC` produces a point `y ∈ ℳ(K⟨⟨t⟩⟩)^N` with
   `F(y) = 0`, `q(y) = x`, and `f(y)` equal to the convergent substitution of
   `chartFunctionSeries C hC` at `x`.

## Namespace conventions

* Auxiliary constructions and lemmas live in `MotivicMilnor.Section3.PowerSeriesHensel`.
* Chart-level power series and Puiseux convergence statements live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical HahnSeries DiamondIntegral.Section5
open scoped Matrix

namespace MotivicMilnor.Section3

namespace PowerSeriesHensel

private theorem mv_coeff_add {N : ℕ} (p q : MvPolynomial (Fin N) ℝ) (d : Fin N →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d :=
  map_add (MvPolynomial.lcoeff ℝ d) p q

/-! ### 1. Linear and higher-order decomposition of real polynomials vanishing at `0` -/

/-- The `l`-th linear coefficient `∂p/∂X_l (0)` of `p ∈ ℝ[X_1, ..., X_N]`. -/
def linCoeff {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (l : Fin N) : ℝ :=
  MvPolynomial.constantCoeff (MvPolynomial.pderiv l p)

/-- `∂p/∂X_l (0)` equals the coefficient of `X_l` in `p`. -/
theorem linCoeff_eq_coeff_single {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (l : Fin N) :
    linCoeff p l = p.coeff (Finsupp.single l 1) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [linCoeff, MvPolynomial.pderiv_C, map_zero, MvPolynomial.coeff_C]
    have hne : (0 : Fin N →₀ ℕ) ≠ Finsupp.single l 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [hne]
  | add p q hp hq =>
    dsimp only [linCoeff] at hp hq ⊢
    rw [Derivation.map_add, RingHom.map_add, hp, hq, mv_coeff_add]
  | mul_X p j _ =>
    rw [linCoeff, Derivation.leibniz, RingHom.map_add, MvPolynomial.pderiv_X]
    simp only [smul_eq_mul, map_mul, MvPolynomial.constantCoeff_X, zero_mul, add_zero]
    rw [MvPolynomial.coeff_mul_X']
    by_cases hjl : j = l
    · subst hjl
      simp only [Pi.single_eq_same, map_one, mul_one, Finsupp.mem_support_iff,
        Finsupp.single_eq_same, tsub_self]
      exact MvPolynomial.constantCoeff_eq p
    · simp [hjl]

/-- The linear part `∑ l, (∂p/∂X_l (0)) X_l` of `p ∈ ℝ[X_1, ..., X_N]`. -/
def linPart {N : ℕ} (p : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  ∑ l : Fin N, MvPolynomial.C (linCoeff p l) * MvPolynomial.X l

/-- The higher-order part `p - linPart p` of `p ∈ ℝ[X_1, ..., X_N]`. -/
def highPart {N : ℕ} (p : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  p - linPart p

theorem eq_linPart_add_highPart {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    p = linPart p + highPart p := by
  simp [highPart]

theorem coeff_linPart_zero {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    (linPart p).coeff 0 = 0 := by
  simp only [linPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  apply Finset.sum_eq_zero
  intro l _
  have hne : (Finsupp.single l 1 : Fin N →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  simp [MvPolynomial.coeff_X, hne]

theorem coeff_linPart_single {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (l : Fin N) :
    (linPart p).coeff (Finsupp.single l 1) = linCoeff p l := by
  simp only [linPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  rw [Finset.sum_eq_single l]
  · simp [MvPolynomial.coeff_X]
  · intro j _ hjl
    have hne : (Finsupp.single j 1 : Fin N →₀ ℕ) ≠ Finsupp.single l 1 := fun h =>
      hjl ((Finsupp.single_left_inj one_ne_zero).mp h)
    simp [MvPolynomial.coeff_X, hne]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- A multi-index of degree `0` is `0`. -/
theorem eq_zero_of_degree_eq_zero {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree = 0) : d = 0 := by
  ext i
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra h
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr h
  have hle : d i ≤ d.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  omega

/-- A multi-index of degree `1` is `Finsupp.single l 1` for some `l`. -/
theorem exists_single_of_degree_eq_one {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ l : σ, d = Finsupp.single l 1 := by
  have hne : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    omega
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.mpr hne
  refine ⟨l, ?_⟩
  have hpos : 0 < d l := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl)
  have hle : d l ≤ d.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl
  have hdl : d l = 1 := by omega
  ext j
  by_cases hjl : j = l
  · subst hjl
    simp [hdl]
  · rw [Finsupp.single_eq_of_ne hjl]
    by_contra hj
    have hjmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hj
    have hsum : d l + d j ≤ d.degree := by
      have hpair : ({l, j} : Finset σ) ⊆ d.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => d x) hpair
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hjl)] at hsub
      exact hsub
    have hjpos : 0 < d j := Nat.pos_of_ne_zero hj
    omega

/-- Every monomial in `highPart p` has total degree at least `2` when `p(0) = 0`. -/
theorem highPart_support_degree_ge_two {N : ℕ} {p : MvPolynomial (Fin N) ℝ}
    (hp0 : MvPolynomial.constantCoeff p = 0) {s : Fin N →₀ ℕ}
    (hs : s ∈ (highPart p).support) : 2 ≤ s.degree := by
  have hne : (highPart p).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  by_contra hlt
  push Not at hlt
  interval_cases hdeg : s.degree
  · have hs0 : s = 0 := eq_zero_of_degree_eq_zero hdeg
    subst hs0
    apply hne
    rw [highPart, MvPolynomial.coeff_sub, coeff_linPart_zero, sub_zero,
      ← MvPolynomial.constantCoeff_eq, hp0]
  · obtain ⟨l, rfl⟩ := exists_single_of_degree_eq_one hdeg
    apply hne
    rw [highPart, MvPolynomial.coeff_sub, coeff_linPart_single, linCoeff_eq_coeff_single, sub_self]

/-! ### 2. Degree cutoff invariance for monomials of degree `≥ 2` in `MvPowerSeries` -/

/-- The degree of a sum of multi-indices is the sum of their degrees. -/
theorem degree_add {σ : Type*} (u v : σ →₀ ℕ) : (u + v).degree = u.degree + v.degree :=
  map_add Finsupp.degree u v

/-- If two power-series tuples have zero constant term and agree through total degree `m`, then
any monomial of degree `≥ 1` evaluated at them has zero constant term and agrees through degree `m`. -/
theorem aeval_monomial_agree_le {N : ℕ} {m : ℕ}
    {a b : Fin N → MvPowerSeries (Fin N) ℝ}
    (ha0 : ∀ l, MvPowerSeries.constantCoeff (a l) = 0)
    (hb0 : ∀ l, MvPowerSeries.constantCoeff (b l) = 0)
    (hab : ∀ l (e : Fin N →₀ ℕ), e.degree ≤ m →
      MvPowerSeries.coeff e (a l) = MvPowerSeries.coeff e (b l))
    (s : Fin N →₀ ℕ) :
    (∀ (e : Fin N →₀ ℕ), e.degree ≤ m →
      MvPowerSeries.coeff e (MvPolynomial.aeval a (MvPolynomial.monomial s (1 : ℝ))) =
        MvPowerSeries.coeff e (MvPolynomial.aeval b (MvPolynomial.monomial s (1 : ℝ)))) ∧
    (1 ≤ s.degree →
      MvPowerSeries.constantCoeff (MvPolynomial.aeval a (MvPolynomial.monomial s (1 : ℝ))) = 0 ∧
      MvPowerSeries.constantCoeff (MvPolynomial.aeval b (MvPolynomial.monomial s (1 : ℝ))) = 0) := by
  induction s using Finsupp.induction with
  | zero =>
    constructor
    · intro e _
      simp
    · intro h
      simp at h
  | single_add l n s _hln hn ih =>
    have hsplit : MvPolynomial.monomial (Finsupp.single l n + s) (1 : ℝ) =
        MvPolynomial.X l ^ n * MvPolynomial.monomial s (1 : ℝ) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial,
        one_mul]
      simp [Finsupp.smul_single]
    have hpow : ∀ (k : ℕ),
        (∀ e : Fin N →₀ ℕ, e.degree ≤ m →
          MvPowerSeries.coeff e (a l ^ k) = MvPowerSeries.coeff e (b l ^ k)) ∧
        (1 ≤ k → MvPowerSeries.constantCoeff (a l ^ k) = 0 ∧
          MvPowerSeries.constantCoeff (b l ^ k) = 0) := by
      intro k
      induction k with
      | zero =>
        exact ⟨fun _ _ => rfl, fun h => by omega⟩
      | succ k ihk =>
        constructor
        · intro e he
          rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun uv huv => ?_
          have hsum : uv.1 + uv.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
          have hdeg : uv.1.degree + uv.2.degree = e.degree := by rw [← degree_add, hsum]
          rw [ihk.1 uv.1 (by omega), hab l uv.2 (by omega)]
        · intro _
          rw [pow_succ, pow_succ, map_mul, map_mul, ha0 l, hb0 l, mul_zero, mul_zero]
          exact ⟨rfl, rfl⟩
    rw [hsplit, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    constructor
    · intro e he
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      have hsum : uv.1 + uv.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      have hdeg : uv.1.degree + uv.2.degree = e.degree := by rw [← degree_add, hsum]
      rw [(hpow n).1 uv.1 (by omega), ih.1 uv.2 (by omega)]
    · intro _
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      rw [map_mul, map_mul, ((hpow n).2 hn1).1, ((hpow n).2 hn1).2, zero_mul, zero_mul]
      exact ⟨rfl, rfl⟩

/-- If `a, b : Fin N → ℝ[[X_1, ..., X_N]]` have zero constant term and agree on all multi-indices
of degree `≤ m`, then evaluating any polynomial `h` supported in degree `≥ 2` yields the SAME
coefficient at every multi-index `d` of degree `m + 1`. -/
theorem coeff_aeval_high_agree {N m : ℕ}
    {a b : Fin N → MvPowerSeries (Fin N) ℝ}
    (ha0 : ∀ l, MvPowerSeries.constantCoeff (a l) = 0)
    (hb0 : ∀ l, MvPowerSeries.constantCoeff (b l) = 0)
    (hab : ∀ l (e : Fin N →₀ ℕ), e.degree ≤ m →
      MvPowerSeries.coeff e (a l) = MvPowerSeries.coeff e (b l))
    {h : MvPolynomial (Fin N) ℝ}
    (hh : ∀ s ∈ h.support, 2 ≤ s.degree)
    {d : Fin N →₀ ℕ} (hd : d.degree = m + 1) :
    MvPowerSeries.coeff d (MvPolynomial.aeval a h) =
      MvPowerSeries.coeff d (MvPolynomial.aeval b h) := by
  rw [h.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs2 : 2 ≤ s.degree := hh s hs
  have hmon : MvPolynomial.monomial s (h.coeff s) =
      MvPolynomial.C (h.coeff s) * MvPolynomial.monomial s (1 : ℝ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul (MvPolynomial.aeval a), map_mul (MvPolynomial.aeval b),
    MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  change MvPowerSeries.coeff d (MvPowerSeries.C (h.coeff s) * _) =
    MvPowerSeries.coeff d (MvPowerSeries.C (h.coeff s) * _)
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
  congr 1
  have hne : s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs2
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
      rw [← degree_add, hs_eq]
    have h1 : (Finsupp.single j 1).degree = 1 := by simp [Finsupp.degree]
    omega
  have hfac : MvPolynomial.monomial s (1 : ℝ) =
      MvPolynomial.X j * MvPolynomial.monomial s' (1 : ℝ) := by
    rw [← hs_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hfac, map_mul (MvPolynomial.aeval a), map_mul (MvPolynomial.aeval b),
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  have hih := aeval_monomial_agree_le ha0 hb0 hab s'
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hsum : uv.1 + uv.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have hdeg : uv.1.degree + uv.2.degree = m + 1 := by rw [← degree_add, hsum, hd]
  by_cases hu0 : uv.1 = 0
  · rw [hu0, MvPowerSeries.coeff_zero_eq_constantCoeff, ha0 j, hb0 j, zero_mul, zero_mul]
  · by_cases hv0 : uv.2 = 0
    · rw [hv0, MvPowerSeries.coeff_zero_eq_constantCoeff, (hih.2 hs'_deg).1, (hih.2 hs'_deg).2,
        mul_zero, mul_zero]
    · have hu_pos : 1 ≤ uv.1.degree := by
        by_contra h
        exact hu0 (eq_zero_of_degree_eq_zero (by omega))
      have hv_pos : 1 ≤ uv.2.degree := by
        by_contra h
        exact hv0 (eq_zero_of_degree_eq_zero (by omega))
      rw [hab j uv.1 (by omega), hih.1 uv.2 (by omega)]

/-! ### 3. Recursive construction of the formal power-series inverse -/

section FormalInverse

variable {N : ℕ} (Φ : Fin N → MvPolynomial (Fin N) ℝ)

/-- The `N × N` Jacobian matrix `DΦ(0)` of `Φ : Fin N → ℝ[X_1, ..., X_N]` at the origin. -/
def jacMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => linCoeff (Φ i) j

/-- The `m`-th polynomial truncation of the formal inverse of `Φ`, defined by recursion on `m`. -/
def formalInvTrunc : ℕ → (Fin N → MvPolynomial (Fin N) ℝ)
  | 0 => fun _ => 0
  | m + 1 =>
    let T := formalInvTrunc m
    let Jinv := (jacMatrix Φ)⁻¹
    let S : Finset (Fin N →₀ ℕ) :=
      (Finset.univ.biUnion fun i : Fin N =>
        (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).support ∪
          (MvPolynomial.aeval T (highPart (Φ i))).support).filter
        (fun d => d.degree = m + 1)
    let c (d : Fin N →₀ ℕ) : Fin N → ℝ :=
      Jinv.mulVec fun i =>
        (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).coeff d -
          (MvPolynomial.aeval T (highPart (Φ i))).coeff d
    fun l => T l + ∑ d ∈ S, MvPolynomial.monomial d (c d l)

theorem formalInvTrunc_coeff_of_gt :
    ∀ (m : ℕ) (l : Fin N) (d : Fin N →₀ ℕ), m < d.degree →
      (formalInvTrunc Φ m l).coeff d = 0
  | 0, l, d, _ => by simp [formalInvTrunc]
  | m + 1, l, d, hd => by
    change (formalInvTrunc Φ m l + ∑ e ∈ _, MvPolynomial.monomial e _).coeff d = 0
    rw [mv_coeff_add, formalInvTrunc_coeff_of_gt m l d (by omega), zero_add, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro e he
    have hed : e.degree = m + 1 := (Finset.mem_filter.mp he).2
    have hne : e ≠ d := fun h => by subst h; omega
    simp [MvPolynomial.coeff_monomial, hne]

theorem formalInvTrunc_coeff_zero (m : ℕ) (l : Fin N) :
    (formalInvTrunc Φ m l).coeff 0 = 0 := by
  induction m with
  | zero => simp [formalInvTrunc]
  | succ m ih =>
    change (formalInvTrunc Φ m l + ∑ e ∈ _, MvPolynomial.monomial e _).coeff 0 = 0
    rw [mv_coeff_add, ih, zero_add, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro e he
    have hed : e.degree = m + 1 := (Finset.mem_filter.mp he).2
    have hne : e ≠ 0 := fun h => by rw [h, map_zero] at hed; omega
    simp [MvPolynomial.coeff_monomial, hne]

theorem formalInvTrunc_coeff_lt (m : ℕ) (l : Fin N) (d : Fin N →₀ ℕ) (hd : d.degree ≤ m) :
    (formalInvTrunc Φ (m + 1) l).coeff d = (formalInvTrunc Φ m l).coeff d := by
  change (formalInvTrunc Φ m l + ∑ e ∈ _, MvPolynomial.monomial e _).coeff d = _
  rw [mv_coeff_add, MvPolynomial.coeff_sum]
  have hsum0 :
      ∑ e ∈ (Finset.univ.biUnion fun i : Fin N =>
          (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).support ∪
            (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).support).filter
          (fun e => e.degree = m + 1),
        (MvPolynomial.monomial e
          (((jacMatrix Φ)⁻¹.mulVec fun i =>
            (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).coeff e -
              (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).coeff e) l)).coeff d =
        0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hed : e.degree = m + 1 := (Finset.mem_filter.mp he).2
    have hne : e ≠ d := fun h => by subst h; omega
    simp [MvPolynomial.coeff_monomial, hne]
  rw [hsum0, add_zero]

theorem formalInvTrunc_coeff_le {m n : ℕ} (hmn : m ≤ n) (l : Fin N) (d : Fin N →₀ ℕ)
    (hd : d.degree ≤ m) :
    (formalInvTrunc Φ n l).coeff d = (formalInvTrunc Φ m l).coeff d := by
  induction hmn with
  | refl => rfl
  | step h ih =>
    rw [formalInvTrunc_coeff_lt Φ _ l d (le_trans hd h), ih]

theorem formalInvTrunc_coeff_succ (m : ℕ) (l : Fin N) (d : Fin N →₀ ℕ) (hd : d.degree = m + 1) :
    (formalInvTrunc Φ (m + 1) l).coeff d =
      ((jacMatrix Φ)⁻¹.mulVec fun i =>
        (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).coeff d -
          (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).coeff d) l := by
  let S : Finset (Fin N →₀ ℕ) :=
    (Finset.univ.biUnion fun i : Fin N =>
      (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).support ∪
        (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).support).filter
      (fun e => e.degree = m + 1)
  change (formalInvTrunc Φ m l + ∑ e ∈ S, MvPolynomial.monomial e _).coeff d = _
  rw [mv_coeff_add, formalInvTrunc_coeff_of_gt Φ m l d (by omega), zero_add, MvPolynomial.coeff_sum]
  by_cases hdS : d ∈ S
  · rw [Finset.sum_eq_single d]
    · simp [MvPolynomial.coeff_monomial]
    · intro e _ hed
      simp [MvPolynomial.coeff_monomial, hed]
    · intro h
      exact absurd hdS h
  · have hsum0 :
        ∑ e ∈ S,
          (MvPolynomial.monomial e
            (((jacMatrix Φ)⁻¹.mulVec fun i =>
              (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).coeff e -
                (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).coeff e) l)).coeff d =
          0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hed : e ≠ d := fun h => hdS (h ▸ he)
      simp [MvPolynomial.coeff_monomial, hed]
    rw [hsum0]
    have hvec0 : (fun i : Fin N =>
        (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).coeff d -
          (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).coeff d) = 0 := by
      funext i
      have hnot : d ∉ (MvPolynomial.X i : MvPolynomial (Fin N) ℝ).support ∪
          (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).support := by
        intro hmem
        apply hdS
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩, hd⟩
      rw [Finset.mem_union, not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff,
        not_not, not_not] at hnot
      rw [hnot.1, hnot.2, sub_self]
      rfl
    rw [hvec0, Matrix.mulVec_zero, Pi.zero_apply]

/-- The formal power-series inverse `Ψ : Fin N → ℝ[[X_1, ..., X_N]]` of `Φ`. -/
def formalInverse : Fin N → MvPowerSeries (Fin N) ℝ :=
  fun l d => (formalInvTrunc Φ d.degree l).coeff d

theorem formalInverse_coeff (l : Fin N) (d : Fin N →₀ ℕ) :
    MvPowerSeries.coeff d (formalInverse Φ l) = (formalInvTrunc Φ d.degree l).coeff d := rfl

theorem formalInverse_constantCoeff (l : Fin N) :
    MvPowerSeries.constantCoeff (formalInverse Φ l) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, formalInverse_coeff]
  exact formalInvTrunc_coeff_zero Φ _ l

theorem formalInverse_hasSubst : MvPowerSeries.HasSubst (formalInverse Φ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (formalInverse_constantCoeff Φ)

theorem formalInverse_coeff_eq_trunc (m : ℕ) (l : Fin N) (d : Fin N →₀ ℕ) (hd : d.degree ≤ m) :
    MvPowerSeries.coeff d (formalInverse Φ l) = (formalInvTrunc Φ m l).coeff d := by
  rw [formalInverse_coeff]
  exact (formalInvTrunc_coeff_le Φ hd l d le_rfl).symm

/-- **Formal Inverse Function Theorem in `ℝ[[X_1, ..., X_N]]`**: if `Φ(0) = 0` and `det DΦ(0) ≠ 0`,
then `Φ(formalInverse Φ) = X`. -/
theorem aeval_formalInverse
    (h0 : ∀ i, MvPolynomial.constantCoeff (Φ i) = 0)
    (hJ : (jacMatrix Φ).det ≠ 0) (i : Fin N) :
    MvPolynomial.aeval (formalInverse Φ) (Φ i) = MvPowerSeries.X i := by
  ext d
  by_cases hd0 : d = 0
  · subst hd0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_X,
      ← MvPowerSeries.subst_coe,
      MvPowerSeries.constantCoeff_subst_eq_zero (formalInverse_hasSubst Φ)
        (formalInverse_constantCoeff Φ)]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq]
    exact h0 i
  · have hdeg_pos : 0 < d.degree := by
      by_contra h
      exact hd0 (eq_zero_of_degree_eq_zero (by omega))
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg_pos.ne'
    rw [eq_linPart_add_highPart (Φ i), map_add, map_add]
    have hlin : MvPowerSeries.coeff d (MvPolynomial.aeval (formalInverse Φ) (linPart (Φ i))) =
        ∑ l : Fin N, jacMatrix Φ i l * MvPowerSeries.coeff d (formalInverse Φ l) := by
      simp only [linPart, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul (MvPolynomial.aeval (formalInverse Φ)), MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change MvPowerSeries.coeff d (MvPowerSeries.C (linCoeff (Φ i) l) * formalInverse Φ l) = _
      rw [MvPowerSeries.coeff_C_mul]
      rfl
    let b : Fin N → MvPowerSeries (Fin N) ℝ :=
      fun l => (formalInvTrunc Φ m l : MvPowerSeries (Fin N) ℝ)
    have hb0 : ∀ l, MvPowerSeries.constantCoeff (b l) = 0 := fun l => by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
      exact formalInvTrunc_coeff_zero Φ m l
    have hab : ∀ l (e : Fin N →₀ ℕ), e.degree ≤ m →
        MvPowerSeries.coeff e (formalInverse Φ l) = MvPowerSeries.coeff e (b l) := fun l e he => by
      rw [formalInverse_coeff_eq_trunc Φ m l e he, MvPolynomial.coeff_coe]
    have hhigh : MvPowerSeries.coeff d (MvPolynomial.aeval (formalInverse Φ) (highPart (Φ i))) =
        (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i))).coeff d := by
      rw [coeff_aeval_high_agree (formalInverse_constantCoeff Φ) hb0 hab
        (fun _ hs => highPart_support_degree_ge_two (h0 i) hs) hm]
      have hcoe : MvPolynomial.aeval b (highPart (Φ i)) =
          ((MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ i)) : MvPolynomial (Fin N) ℝ) :
            MvPowerSeries (Fin N) ℝ) := by
        let coeHom : MvPolynomial (Fin N) ℝ →ₐ[ℝ] MvPowerSeries (Fin N) ℝ :=
          MvPolynomial.coeToMvPowerSeries.algHom ℝ
        have hcomp : MvPolynomial.aeval b =
            coeHom.comp (MvPolynomial.aeval (formalInvTrunc Φ m)) := by
          apply MvPolynomial.algHom_ext
          intro l
          simp [coeHom, b]
        exact AlgHom.congr_fun hcomp (highPart (Φ i))
      rw [hcoe, MvPolynomial.coeff_coe]
    rw [hlin, hhigh]
    have hcoeff_d : (fun l : Fin N => MvPowerSeries.coeff d (formalInverse Φ l)) =
        (jacMatrix Φ)⁻¹.mulVec (fun k =>
          (MvPolynomial.X k : MvPolynomial (Fin N) ℝ).coeff d -
            (MvPolynomial.aeval (formalInvTrunc Φ m) (highPart (Φ k))).coeff d) := by
      funext l
      rw [formalInverse_coeff, hm]
      exact formalInvTrunc_coeff_succ Φ m l d hm
    have hmul : (∑ l : Fin N, jacMatrix Φ i l * MvPowerSeries.coeff d (formalInverse Φ l)) =
        (jacMatrix Φ *ᵥ (fun l => MvPowerSeries.coeff d (formalInverse Φ l))) i := rfl
    rw [hmul, hcoeff_d, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ),
      Matrix.one_mulVec]
    simp only [sub_add_cancel]
    rw [← MvPolynomial.coe_X, MvPolynomial.coeff_coe]

end FormalInverse

/-! ### 4. Embedding `PowerSeries K` into `PuiseuxSeries K` and common denominator extraction -/

section PuiseuxPowerSeries

/-- The ring homomorphism `K⟦X⟧ →+* PuiseuxSeries K` at level `n > 0`, sending `X ↦ t^{1/n}`. -/
def powerSeriesToPuiseux {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    PowerSeries K →+* DiamondIntegral.Section5.PuiseuxSeries K :=
  (laurentToPuiseux hn).comp (HahnSeries.ofPowerSeries ℤ K)

theorem laurentToRational_coeff_map {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (g : HahnSeries ℤ K) (z : ℤ) :
    (laurentToRational hn g).coeff (rationalExponentMap n z) = g.coeff z :=
  HahnSeries.embDomain_coeff (a := z)

theorem powerSeriesToPuiseux_C {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (c : K) :
    powerSeriesToPuiseux hn (PowerSeries.C c) = puiseuxConstant c := by
  apply Subtype.ext
  ext q
  rw [puiseuxConstant_coe]
  change (laurentToRational hn (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c))).coeff q =
    (HahnSeries.C c : HahnSeries ℚ K).coeff q
  by_cases hq : q = 0
  · subst hq
    have h0 : (0 : ℚ) = rationalExponentMap n 0 := by simp [rationalExponentMap]
    rw [h0, laurentToRational_coeff_map]
    change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff ((0 : ℕ) : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_C, ← h0]
    simp [HahnSeries.C]
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hq]
    by_cases hmem : q ∈ Set.range (rationalExponentMap n)
    · obtain ⟨z, rfl⟩ := hmem
      have hz0 : z ≠ 0 := fun h => hq (by simp [h, rationalExponentMap])
      rw [laurentToRational_coeff_map]
      cases z with
      | ofNat k =>
        have hk0 : k ≠ 0 := fun h => hz0 (by simp [h])
        change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff (k : ℤ) = 0
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C]
        simp [hk0]
      | negSucc k =>
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨m, hm⟩
        exact (Int.negSucc_lt_zero k).not_ge (hm ▸ Int.natCast_nonneg m)
    · exact HahnSeries.embDomain_of_notMem_range (by simpa using hmem)

/-- Every power series with zero constant term maps into the maximal ideal of `PuiseuxSeries K`
(strictly positive `orderTop`). -/
theorem powerSeriesToPuiseux_orderTop_pos {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (u : PowerSeries K) (hu0 : PowerSeries.constantCoeff u = 0) :
    (0 : WithTop ℚ) < (powerSeriesToPuiseux hn u : HahnSeries ℚ K).orderTop := by
  by_cases hzero : (powerSeriesToPuiseux hn u : HahnSeries ℚ K) = 0
  · rw [hzero, HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top 0
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hzero, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hcoeff_ne : (powerSeriesToPuiseux hn u : HahnSeries ℚ K).coeff
        (powerSeriesToPuiseux hn u : HahnSeries ℚ K).order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hzero
    have hmem : (powerSeriesToPuiseux hn u : HahnSeries ℚ K).order ∈
        (powerSeriesToPuiseux hn u : HahnSeries ℚ K).support :=
      hcoeff_ne
    have hrange := (laurentToRational_range_iff hn _).mp
      ⟨HahnSeries.ofPowerSeries ℤ K u, rfl⟩ hmem
    obtain ⟨z, hz⟩ := hrange
    rw [← hz] at hcoeff_ne ⊢
    change 0 < (z : ℚ) / n
    have hz_pos : (0 : ℤ) < z := by
      cases z with
      | ofNat k =>
        cases k with
        | zero =>
          exfalso
          apply hcoeff_ne
          change (laurentToRational hn (HahnSeries.ofPowerSeries ℤ K u)).coeff
            (rationalExponentMap n (0 : ℤ)) = 0
          rw [laurentToRational_coeff_map]
          change (HahnSeries.ofPowerSeries ℤ K u).coeff ((0 : ℕ) : ℤ) = 0
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            hu0]
        | succ k => exact Int.natCast_pos.mpr (Nat.succ_pos k)
      | negSucc k =>
        exfalso
        apply hcoeff_ne
        change (laurentToRational hn (HahnSeries.ofPowerSeries ℤ K u)).coeff
          (rationalExponentMap n (Int.negSucc k)) = 0
        rw [laurentToRational_coeff_map]
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨m, hm⟩
        exact (Int.negSucc_lt_zero k).not_ge (hm ▸ Int.natCast_nonneg m)
    exact div_pos (by exact_mod_cast hz_pos) (by exact_mod_cast hn)

/-- Every finite tuple `x : Fin d → PuiseuxSeries K` with strictly positive valuation lies in the
image of `(t^{1/n} K[[t^{1/n}]])^d` for a common positive integer `n`. -/
theorem exists_common_powerSeries {K : Type*} [Field K] {d : ℕ}
    (x : Fin d → DiamondIntegral.Section5.PuiseuxSeries K)
    (hx : ∀ i, (0 : WithTop ℚ) < (x i : HahnSeries ℚ K).orderTop) :
    ∃ (n : ℕ) (hn : 0 < n) (u : Fin d → PowerSeries K),
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      ∀ i, powerSeriesToPuiseux hn (u i) = x i := by
  let ni : Fin d → ℕ := fun i => (x i).property.choose
  have hni : ∀ i, 0 < ni i := fun i => (x i).property.choose_spec.choose
  have hmem : ∀ i, (x i : HahnSeries ℚ K) ∈ (laurentToRational (k := K) (hni i)).fieldRange :=
    fun i => (x i).property.choose_spec.choose_spec
  let n : ℕ := ∏ i : Fin d, ni i
  have hn : 0 < n := Finset.prod_pos fun i _ => hni i
  have hmem_n : ∀ i : Fin d,
      (x i : HahnSeries ℚ K) ∈ (laurentToRational (k := K) hn).fieldRange := fun i =>
    laurentToRational_level_mono (hni i) hn
      (Finset.dvd_prod_of_mem ni (Finset.mem_univ i)) (hmem i)
  choose g hg using hmem_n
  have hg_nonpos : ∀ (i : Fin d) (z : ℤ), z ≤ 0 → (g i).coeff z = 0 := by
    intro i z hz
    by_contra hne
    have hcoeff : (x i : HahnSeries ℚ K).coeff (rationalExponentMap n z) ≠ 0 := by
      rw [← hg i, laurentToRational_coeff_map]
      exact hne
    have hle : (x i : HahnSeries ℚ K).orderTop ≤ (rationalExponentMap n z : ℚ) :=
      HahnSeries.orderTop_le_of_coeff_ne_zero hcoeff
    have hlt : (0 : WithTop ℚ) < (rationalExponentMap n z : ℚ) := lt_of_lt_of_le (hx i) hle
    rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt
    have hnonpos : (z : ℚ) / n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hz) (by exact_mod_cast hn.le)
    exact not_lt_of_ge hnonpos hlt
  let u : Fin d → PowerSeries K := fun i => PowerSeries.mk fun k : ℕ => (g i).coeff (k : ℤ)
  refine ⟨n, hn, u, ?_, ?_⟩
  · intro i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact hg_nonpos i 0 le_rfl
  · intro i
    apply Subtype.ext
    change laurentToRational hn (HahnSeries.ofPowerSeries ℤ K (u i)) = (x i : HahnSeries ℚ K)
    rw [← hg i]
    congr 1
    ext z
    cases z with
    | ofNat k =>
      change (HahnSeries.ofPowerSeries ℤ K (u i)).coeff (k : ℤ) = (g i).coeff (k : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    | negSucc k =>
      rw [hg_nonpos i (Int.negSucc k) (Int.negSucc_lt_zero k).le]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨m, hm⟩
      exact (Int.negSucc_lt_zero k).not_ge (hm ▸ Int.natCast_nonneg m)

end PuiseuxPowerSeries

end PowerSeriesHensel

/-! ### Chart formal power series and Puiseux convergence (§3.4) -/

section ChartSeries

/-- For an étale chart `C` at the origin, the combined square polynomial map
`Φ : Fin C.ambient → ℝ[X_1, ..., X_N]` obtained from `(F, q)` via `hC.dim_eq`. -/
def GermChart.squareCombined (C : GermChart) (hC : C.EtaleAtOrigin) :
    Fin C.ambient → MvPolynomial (Fin C.ambient) ℝ :=
  fun i => C.combined (Fin.cast hC.dim_eq.symm i)

theorem GermChart.squareCombined_origin (C : GermChart) (hC : C.EtaleAtOrigin) (i : Fin C.ambient) :
    MvPolynomial.constantCoeff (C.squareCombined hC i) = 0 := by
  dsimp only [GermChart.squareCombined, GermChart.combined]
  refine Fin.addCases (fun j => ?_) (fun r => ?_) (Fin.cast hC.dim_eq.symm i)
  · simp [C.origin_F j]
  · simp [C.origin_q r]

theorem GermChart.jacMatrix_squareCombined (C : GermChart) (hC : C.EtaleAtOrigin) :
    PowerSeriesHensel.jacMatrix (C.squareCombined hC) = C.squareJacobian hC.dim_eq := by
  ext i j
  rfl

/-- Auxiliary embedding `Fin C.ambient → ℝ[[X_1, ..., X_d]]` sending the equation slots to `0` and
the chart coordinate slots to `X_r`. -/
def GermChart.chartZeroInj (C : GermChart) (hC : C.EtaleAtOrigin) :
    Fin C.ambient → MvPowerSeries (Fin C.dim) ℝ :=
  fun i =>
    Fin.addCases (fun _ => (0 : MvPowerSeries (Fin C.dim) ℝ)) (fun r => MvPowerSeries.X r)
      (Fin.cast hC.dim_eq.symm i)

theorem GermChart.chartZeroInj_constantCoeff (C : GermChart) (hC : C.EtaleAtOrigin)
    (i : Fin C.ambient) :
    MvPowerSeries.constantCoeff (C.chartZeroInj hC i) = 0 := by
  dsimp only [GermChart.chartZeroInj]
  refine Fin.addCases (fun _ => ?_) (fun r => ?_) (Fin.cast hC.dim_eq.symm i)
  · simp only [Fin.addCases_left, map_zero]
  · simp only [Fin.addCases_right, MvPowerSeries.constantCoeff_X]

theorem GermChart.chartZeroInj_hasSubst (C : GermChart) (hC : C.EtaleAtOrigin) :
    MvPowerSeries.HasSubst (C.chartZeroInj hC) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (C.chartZeroInj_constantCoeff hC)

/-- The formal power-series inverse `ψ : Fin C.ambient → ℝ[[X_1, ..., X_d]]` of the étale chart `q`
on `F = 0`, satisfying `ψ(0) = 0`, `F(ψ) = 0`, and `q(ψ) = X`. -/
def GermChart.chartInverseSeries (C : GermChart) (hC : C.EtaleAtOrigin) :
    Fin C.ambient → MvPowerSeries (Fin C.dim) ℝ :=
  fun l =>
    MvPowerSeries.subst (C.chartZeroInj hC) (PowerSeriesHensel.formalInverse (C.squareCombined hC) l)

theorem GermChart.chartInverseSeries_constantCoeff (C : GermChart) (hC : C.EtaleAtOrigin)
    (l : Fin C.ambient) :
    MvPowerSeries.constantCoeff (C.chartInverseSeries hC l) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (C.chartZeroInj_hasSubst hC)
    (C.chartZeroInj_constantCoeff hC)
    (PowerSeriesHensel.formalInverse_constantCoeff (C.squareCombined hC) l)

theorem GermChart.chartInverseSeries_hasSubst (C : GermChart) (hC : C.EtaleAtOrigin) :
    MvPowerSeries.HasSubst (C.chartInverseSeries hC) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (C.chartInverseSeries_constantCoeff hC)

theorem GermChart.aeval_chartInverseSeries_F (C : GermChart) (hC : C.EtaleAtOrigin)
    (j : Fin C.equations) :
    MvPolynomial.aeval (C.chartInverseSeries hC) (C.F j) = 0 := by
  let idx : Fin C.ambient := Fin.cast hC.dim_eq (Fin.castAdd C.dim j)
  have hF : C.squareCombined hC idx = C.F j := by
    simp [GermChart.squareCombined, GermChart.combined, idx]
  have hinv := PowerSeriesHensel.aeval_formalInverse (C.squareCombined hC)
    (C.squareCombined_origin hC)
    (by rw [C.jacMatrix_squareCombined hC]; exact hC.det_ne_zero) idx
  rw [hF] at hinv
  have hsubst := congrArg (MvPowerSeries.substAlgHom (C.chartZeroInj_hasSubst hC)) hinv
  rw [MvPowerSeries.substAlgHom_X (C.chartZeroInj_hasSubst hC) idx] at hsubst
  have hlhs :
      MvPowerSeries.substAlgHom (C.chartZeroInj_hasSubst hC)
        (MvPolynomial.aeval (PowerSeriesHensel.formalInverse (C.squareCombined hC)) (C.F j)) =
      MvPolynomial.aeval (C.chartInverseSeries hC) (C.F j) := by
    rw [← MvPowerSeries.substAlgHom_coe
      (PowerSeriesHensel.formalInverse_hasSubst (C.squareCombined hC)),
      MvPowerSeries.substAlgHom_comp_substAlgHom_apply
        (PowerSeriesHensel.formalInverse_hasSubst (C.squareCombined hC))
        (C.chartZeroInj_hasSubst hC),
      MvPowerSeries.substAlgHom_coe]
    simp only [MvPowerSeries.substAlgHom_apply]
    rfl
  rw [hlhs] at hsubst
  rw [hsubst]
  simp [GermChart.chartZeroInj, idx]

theorem GermChart.aeval_chartInverseSeries_q (C : GermChart) (hC : C.EtaleAtOrigin)
    (r : Fin C.dim) :
    MvPolynomial.aeval (C.chartInverseSeries hC) (C.q r) = MvPowerSeries.X r := by
  let idx : Fin C.ambient := Fin.cast hC.dim_eq (Fin.natAdd C.equations r)
  have hq : C.squareCombined hC idx = C.q r := by
    simp [GermChart.squareCombined, GermChart.combined, idx]
  have hinv := PowerSeriesHensel.aeval_formalInverse (C.squareCombined hC)
    (C.squareCombined_origin hC)
    (by rw [C.jacMatrix_squareCombined hC]; exact hC.det_ne_zero) idx
  rw [hq] at hinv
  have hsubst := congrArg (MvPowerSeries.substAlgHom (C.chartZeroInj_hasSubst hC)) hinv
  rw [MvPowerSeries.substAlgHom_X (C.chartZeroInj_hasSubst hC) idx] at hsubst
  have hlhs :
      MvPowerSeries.substAlgHom (C.chartZeroInj_hasSubst hC)
        (MvPolynomial.aeval (PowerSeriesHensel.formalInverse (C.squareCombined hC)) (C.q r)) =
      MvPolynomial.aeval (C.chartInverseSeries hC) (C.q r) := by
    rw [← MvPowerSeries.substAlgHom_coe
      (PowerSeriesHensel.formalInverse_hasSubst (C.squareCombined hC)),
      MvPowerSeries.substAlgHom_comp_substAlgHom_apply
        (PowerSeriesHensel.formalInverse_hasSubst (C.squareCombined hC))
        (C.chartZeroInj_hasSubst hC),
      MvPowerSeries.substAlgHom_coe]
    simp only [MvPowerSeries.substAlgHom_apply]
    rfl
  rw [hlhs] at hsubst
  rw [hsubst]
  simp [GermChart.chartZeroInj, idx]

/-- The real formal power series `f̃ ∈ ℝ[[X_1, ..., X_d]]` representing `f` in the chart
coordinates, obtained by substituting `C.chartInverseSeries hC` into `C.f` (§3.4). Its constant
term vanishes and it converges at every point of `ℳ^d` via lifting to `t^{1/n} ℂ⟦t^{1/n}⟧`. -/
def GermChart.chartFunctionSeries (C : GermChart) (hC : C.EtaleAtOrigin) :
    MvPowerSeries (Fin C.dim) ℝ :=
  MvPolynomial.aeval (C.chartInverseSeries hC) C.f

/-- The coordinate power series `chartFunctionSeries C hC` has no constant term. -/
theorem GermChart.chartFunctionSeries_constantCoeff (C : GermChart) (hC : C.EtaleAtOrigin) :
    MvPowerSeries.constantCoeff (C.chartFunctionSeries hC) = 0 := by
  rw [GermChart.chartFunctionSeries, ← MvPowerSeries.subst_coe]
  apply MvPowerSeries.constantCoeff_subst_eq_zero (C.chartInverseSeries_hasSubst hC)
    (C.chartInverseSeries_constantCoeff hC)
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq]
  exact C.origin_f

/-- **Hensel lifting and convergent power-series evaluation over `K⟨⟨t⟩⟩` (`K = ℂ` or `ℝ`)**:
for every `x ∈ ℳ(K⟨⟨t⟩⟩)^d`, choosing a common `n > 0` with `x ∈ (t^{1/n} K[[t^{1/n}]])^d`,
substituting into `chartInverseSeries C hC` yields `y ∈ ℳ(K⟨⟨t⟩⟩)^N` satisfying `F(y) = 0`,
`q(y) = x`, and `f(y) = (chartFunctionSeries C hC)(x)`. -/
theorem GermChart.puiseux_hensel_and_powerSeries {K : Type*} [Field K] [Algebra ℝ K]
    (C : GermChart) (hC : C.EtaleAtOrigin)
    (x : Fin C.dim → DiamondIntegral.Section5.PuiseuxSeries K)
    (hx : ∀ i, (0 : WithTop ℚ) < (x i : HahnSeries ℚ K).orderTop) :
    ∃ (n : ℕ) (hn : 0 < n) (u : Fin C.dim → PowerSeries K)
      (y : Fin C.ambient → DiamondIntegral.Section5.PuiseuxSeries K),
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      (∀ i, PowerSeriesHensel.powerSeriesToPuiseux hn (u i) = x i) ∧
      (∀ l, (0 : WithTop ℚ) < (y l : HahnSeries ℚ K).orderTop) ∧
      (∀ j, MvPolynomial.eval y (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ K)) (C.F j)) = 0) ∧
      (∀ i, MvPolynomial.eval y (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ K)) (C.q i)) = x i) ∧
      MvPolynomial.eval y (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ K)) C.f) =
        PowerSeriesHensel.powerSeriesToPuiseux hn
          (MvPowerSeries.subst u (C.chartFunctionSeries hC)) := by
  obtain ⟨n, hn, u, hu0, hux⟩ := PowerSeriesHensel.exists_common_powerSeries x hx
  have hu_subst : MvPowerSeries.HasSubst u :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hu0
  let yPS : Fin C.ambient → PowerSeries K :=
    fun l => MvPowerSeries.subst u (C.chartInverseSeries hC l)
  have hyPS0 : ∀ l, PowerSeries.constantCoeff (yPS l) = 0 := fun l =>
    MvPowerSeries.constantCoeff_subst_eq_zero hu_subst hu0
      (C.chartInverseSeries_constantCoeff hC l)
  let φ : PowerSeries K →+* DiamondIntegral.Section5.PuiseuxSeries K :=
    PowerSeriesHensel.powerSeriesToPuiseux hn
  let y : Fin C.ambient → DiamondIntegral.Section5.PuiseuxSeries K := fun l => φ (yPS l)
  have hcomp_eval : ∀ p : MvPolynomial (Fin C.ambient) ℝ,
      MvPolynomial.eval y (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ K)) p) =
        φ (MvPowerSeries.subst u (MvPolynomial.aeval (C.chartInverseSeries hC) p)) := by
    intro p
    have hps_subst :
        MvPowerSeries.subst u (MvPolynomial.aeval (C.chartInverseSeries hC) p) =
          MvPolynomial.aeval yPS p := by
      rw [← MvPowerSeries.substAlgHom_apply hu_subst,
        ← MvPowerSeries.substAlgHom_coe (C.chartInverseSeries_hasSubst hC),
        MvPowerSeries.substAlgHom_comp_substAlgHom_apply (C.chartInverseSeries_hasSubst hC) hu_subst,
        MvPowerSeries.substAlgHom_coe]
      simp only [MvPowerSeries.substAlgHom_apply]
      rfl
    rw [hps_subst, MvPolynomial.eval_map, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left φ (algebraMap ℝ (PowerSeries K)) yPS p]
    congr 1
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, φ]
    rw [IsScalarTower.algebraMap_apply ℝ K (PowerSeries K) r]
    exact (PowerSeriesHensel.powerSeriesToPuiseux_C hn (algebraMap ℝ K r)).symm
  refine ⟨n, hn, u, y, hu0, hux, ?_, ?_, ?_, ?_⟩
  · intro l
    exact PowerSeriesHensel.powerSeriesToPuiseux_orderTop_pos hn (yPS l) (hyPS0 l)
  · intro j
    rw [hcomp_eval, C.aeval_chartInverseSeries_F hC j,
      ← MvPowerSeries.substAlgHom_apply hu_subst, map_zero, map_zero]
  · intro i
    rw [hcomp_eval, C.aeval_chartInverseSeries_q hC i, MvPowerSeries.subst_X hu_subst]
    exact hux i
  · exact hcomp_eval C.f

end ChartSeries

end MotivicMilnor.Section3
