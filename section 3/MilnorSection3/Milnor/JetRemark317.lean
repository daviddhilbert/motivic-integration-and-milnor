import MilnorSection3.Milnor.Jets

/-!
# Section 3 · Examples of truncated arcs and Remark 3.17 (§3.4)

Formalization of the concrete examples of truncated-arc spaces and Remark 3.17 from Section 3.4 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin):

1. **Nonempty complex arc space with empty real points** (`f = -x^2` on `𝔸^1` at `0`, `m = 2`):
   - `negSquareChart : GermChart` and `negSquareChart_etaleAtOrigin`;
   - `isJetAt_negSquareChart_two_iff`: over any commutative `ℝ`-algebra `K`, a 2-jet satisfies the
     positive jet equations iff `a_0 = 0` and `a_1^2 = -1`;
   - `negSquareChart_realJets_two_isEmpty`, `negSquareChart_positiveJetReal_two_isEmpty`,
     `negSquareChart_positiveJet_two_realPoints_isEmpty`, and
     `negSquareChart_positiveJet_two_Xi_eq_zero`: `𝒳_2^1 = ∅` and `Ξ([𝒳_2]) = 0`;
   - `negSquareChart_complexJets_two_nonempty`,
     `negSquareChart_positiveJet_two_complexPoints_nonempty`, and
     `negSquareChart_positiveJet_two_nonempty`: `𝒳_2 ≠ ∅`.

2. **The quadratic example `f = x^2` on `𝔸^1` at `0`**:
   - `squareChart : GermChart` and `squareChart_etaleAtOrigin`;
   - `squareChart_jets_odd_isEmpty`, `squareChart_positiveJetReal_odd_isEmpty`, and
     `squareChart_positiveJet_odd_realPoints_isEmpty`: for odd `m`, `𝒳_m` and `𝒳_m^1` are empty;
   - `isJetAt_squareChart_even_iff`: for even `m = 2k` (`k : ℕ+`), a `2k`-jet over an integral
     domain `K` satisfies the positive jet equations iff `a_j = 0` for `j < k` and `a_k^2 = 1`;
   - `squareRealJetsEvenEquiv`, `squarePositiveJetRealPointsEvenEquiv`, and
     `squareRealJetVarietyPointsEvenEquiv`: explicit bijections identifying `𝒳_{2k}^1` with
     `{±1} × ℝ^k`, together with the explicit formula for the `t ↦ -t` involution
     (`a_j ↦ (-1)^j a_j`) on `{±1} × ℝ^k` (`squareRealJetsEvenEquiv_negInvolution`).

3. **Remark 3.17** (the `μ_2`-action on `𝒳_m^1` for even `m`, and forgetting `μ̂`-actions under `Ξ`):
   - `complexNegOneRootOfUnity m hm`, `complexNegOneRootOfUnity_orderOf`, and
     `eq_complexNegOneRootOfUnity_of_orderOf_eq_two`: `-1` is the unique element of order `2` in
     `μ_m` for even `m`, with explicit lift `negOneMuHatLift m hm = windingRootSystem ^ (m / 2)`
     in `μ̂`;
   - `realJetNegInvolution`, `realJetPointNegInvolution`, and `realJetMu2Action`: for even `m`,
     the involution `a_{i,k} ↦ (-1)^k a_{i,k}` of `𝒳_m^1` induced by `t ↦ -t` and its `μ_2`-action,
     compatible with scheme-theoretic scaling `t ↦ -t` under any certified chart
     (`PresentsGerm.schemeTruncatedArcsRealEquiv_neg`);
   - `remark_3_17_involution_eq_orderTwo_action`: for every `σ ∈ μ̂` whose image in `μ_m` has
     order `2`, the `μ̂`-action of `σ` on `𝒳_m` preserves real points and restricts to the `t ↦ -t`
     involution on `𝒳_m^1`;
   - `remark_3_17_Xi_eq_trivialAction`, `remark_3_17_Xi_eq_of_realFormIso`, and
     `remark_3_17_Xi_positiveJet_eq_trivialAction`: `Ξ([𝐗])` depends only on the underlying real
     form and coincides with `Ξ` applied to the same real form equipped with the trivial
     `μ̂`-action, reflecting that `Ξ` forgets `μ̂`-actions.

Remark 3.17 of the paper also discusses Fichou's `μ_2`-equivariant motivic zeta function `Z^G(T)`
and the behavior of its limit as `T → ∞` (in particular for `f = x^2`); since `Z^G(T)` is not
constructed in the paper itself, those remarks are not formalized here.

## Namespace conventions

* Auxiliary lemmas live in `MotivicMilnor.Section3.JetRemark317`.
* Paper-level examples and Remark 3.17 statements live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

/-! ### Auxiliary lemmas (`MotivicMilnor.Section3.JetRemark317`) -/

namespace JetRemark317

theorem evalJetPoly_X_zero {K : Type*} [CommRing K] [Algebra ℝ K]
    (m : ℕ+) (a : JetTuple K 1 m) :
    evalJetPoly (MvPolynomial.X (0 : Fin 1)) a = jetArcPoly a 0 := by
  unfold evalJetPoly
  exact MvPolynomial.eval₂_X _ _ 0

theorem evalJetPoly_sq {K : Type*} [CommRing K] [Algebra ℝ K]
    (m : ℕ+) (a : JetTuple K 1 m) :
    evalJetPoly (MvPolynomial.X (0 : Fin 1) ^ 2) a = jetArcPoly a 0 ^ 2 := by
  unfold evalJetPoly
  rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

theorem evalJetPoly_neg_sq {K : Type*} [CommRing K] [Algebra ℝ K]
    (m : ℕ+) (a : JetTuple K 1 m) :
    evalJetPoly (-(MvPolynomial.X (0 : Fin 1) ^ 2)) a = -(jetArcPoly a 0 ^ 2) := by
  unfold evalJetPoly
  rw [MvPolynomial.eval₂_neg, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

theorem coeff_sq_eq_sum {K : Type*} [CommRing K] (p : Polynomial K) (n : ℕ) :
    (p ^ 2).coeff n = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff x.1 * p.coeff x.2 := by
  rw [sq, Polynomial.coeff_mul]

/-- If `(p ^ 2).coeff l = 0` for all `l < m` over an integral domain, then `p.coeff j = 0` for
every `j` with `2 * j < m`. -/
theorem poly_sq_leading_vanish {K : Type*} [CommRing K] [IsDomain K]
    (p : Polynomial K) {m : ℕ} (hlow : ∀ l < m, (p ^ 2).coeff l = 0) :
    ∀ j : ℕ, 2 * j < m → p.coeff j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hcoeff : (p ^ 2).coeff (2 * j) = 0 := hlow (2 * j) hj
    rw [coeff_sq_eq_sum] at hcoeff
    have hsum :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * j), p.coeff x.1 * p.coeff x.2 =
          p.coeff j * p.coeff j := by
      rw [Finset.sum_eq_single (j, j)]
      · intro x hx hne
        have hxadd : x.1 + x.2 = 2 * j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases h1 : x.1 < j
        · rw [ih x.1 h1 (by omega), zero_mul]
        · have h2 : x.2 < j := by
            by_contra hnot
            apply hne
            apply Prod.ext <;> omega
          rw [ih x.2 h2 (by omega), mul_zero]
      · intro hnot
        exfalso
        exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))
    rw [hsum] at hcoeff
    exact mul_self_eq_zero.mp hcoeff

/-- If `p.coeff j = 0` for all `j < k`, then `(p ^ 2).coeff l = 0` for all `l < 2 * k`. -/
theorem coeff_sq_eq_zero_of_leading_vanish {K : Type*} [CommRing K]
    (p : Polynomial K) {k : ℕ} (hvan : ∀ j < k, p.coeff j = 0)
    {l : ℕ} (hl : l < 2 * k) :
    (p ^ 2).coeff l = 0 := by
  rw [coeff_sq_eq_sum]
  apply Finset.sum_eq_zero
  intro x hx
  have hxadd : x.1 + x.2 = l := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < k
  · rw [hvan x.1 h1, zero_mul]
  · have h2 : x.2 < k := by omega
    rw [hvan x.2 h2, mul_zero]

/-- If `p.coeff j = 0` for all `j < k`, then `(p ^ 2).coeff (2 * k) = (p.coeff k) ^ 2`. -/
theorem coeff_sq_double_of_leading_vanish {K : Type*} [CommRing K]
    (p : Polynomial K) {k : ℕ} (hvan : ∀ j < k, p.coeff j = 0) :
    (p ^ 2).coeff (2 * k) = p.coeff k ^ 2 := by
  rw [coeff_sq_eq_sum, sq]
  rw [Finset.sum_eq_single (k, k)]
  · intro x hx hne
    have hxadd : x.1 + x.2 = 2 * k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < k
    · rw [hvan x.1 h1, zero_mul]
    · have h2 : x.2 < k := by
        by_contra hnot
        apply hne
        apply Prod.ext <;> omega
      rw [hvan x.2 h2, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))

/-- For a polynomial `p` whose constant term vanishes, `(p ^ 2).coeff 2 = (p.coeff 1) ^ 2`. -/
theorem coeff_sq_two_of_coeff_zero {K : Type*} [CommRing K]
    (p : Polynomial K) (h0 : p.coeff 0 = 0) :
    (p ^ 2).coeff 2 = p.coeff 1 ^ 2 := by
  have hvan : ∀ j < 1, p.coeff j = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    exact h0
  simpa using coeff_sq_double_of_leading_vanish p hvan

/-- For a polynomial `p` whose constant term vanishes, `(p ^ 2).coeff l = 0` for `l < 2`. -/
theorem coeff_sq_lt_two_of_coeff_zero {K : Type*} [CommRing K]
    (p : Polynomial K) (h0 : p.coeff 0 = 0) {l : ℕ} (hl : l < 2) :
    (p ^ 2).coeff l = 0 := by
  have hvan : ∀ j < 1, p.coeff j = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    exact h0
  exact coeff_sq_eq_zero_of_leading_vanish p hvan (by omega)

end JetRemark317

/-! ### 1. Example `f = -x^2` on `𝔸^1` at `0`, `m = 2`: `𝒳_2^1 = ∅` while `𝒳_2 ≠ ∅` -/

/-- The polynomial chart for `f(x) = -x^2` on the affine line `𝔸^1` at `0`. -/
def negSquareChart : GermChart where
  ambient := 1
  dim := 1
  equations := 0
  F := Fin.elim0
  f := -(MvPolynomial.X (0 : Fin 1) ^ 2)
  q := fun i => MvPolynomial.X i
  origin_F := fun j => Fin.elim0 j
  origin_f := by
    rw [RingHom.map_neg, RingHom.map_pow, MvPolynomial.constantCoeff_X,
      zero_pow (by norm_num), neg_zero]
  origin_q := fun i => MvPolynomial.constantCoeff_X (R := ℝ) i

/-- The chart `negSquareChart` is étale at the origin (the coordinate map is the identity). -/
theorem negSquareChart_etaleAtOrigin : negSquareChart.EtaleAtOrigin where
  dim_eq := by decide
  det_ne_zero := by
    have hmat : negSquareChart.squareJacobian (by decide) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      change MvPolynomial.constantCoeff
        (MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)) = 1
      rw [MvPolynomial.pderiv_X_self, RingHom.map_one]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero

/-- Explicit jet equations for `f(x) = -x^2` on `𝔸^1` at `0` with `m = 2` and `ε = 1`:
a truncated arc `a_0 + a_1 t + a_2 t^2` satisfies `a(0) = 0` and `-a(t)^2 ≡ t^2 mod t^3` iff
`a_0 = 0` and `a_1^2 = -1` (leaving `a_2` free). -/
theorem isJetAt_negSquareChart_two_iff {K : Type*} [CommRing K] [Algebra ℝ K]
    (a : JetTuple K 1 2) :
    IsJetAt negSquareChart 2 1 a ↔ a 0 0 = 0 ∧ (a 0 1) ^ 2 = -1 := by
  constructor
  · rintro ⟨h0, _, _, htop⟩
    have ha0 : a 0 0 = 0 := h0 (0 : Fin 1)
    have hp0 : (jetArcPoly a 0).coeff 0 = 0 := by
      simpa only [Fin.val_zero] using (Jets.jetArcPoly_coeff_fin a 0 0).trans ha0
    have htop' : (evalJetPoly (-(MvPolynomial.X (0 : Fin 1) ^ 2)) a).coeff 2 =
        algebraMap ℝ K 1 := htop
    rw [JetRemark317.evalJetPoly_neg_sq, Polynomial.coeff_neg,
      JetRemark317.coeff_sq_two_of_coeff_zero _ hp0, RingHom.map_one (algebraMap ℝ K)] at htop'
    have h1 : (jetArcPoly a 0).coeff 1 = a 0 1 := by
      simpa using Jets.jetArcPoly_coeff_fin a 0 (1 : Fin 3)
    rw [h1] at htop'
    exact ⟨ha0, neg_eq_iff_eq_neg.mp htop'⟩
  · rintro ⟨ha0, ha1⟩
    have hp0 : (jetArcPoly a 0).coeff 0 = 0 := by
      simpa only [Fin.val_zero] using (Jets.jetArcPoly_coeff_fin a 0 0).trans ha0
    refine ⟨fun i => by fin_cases i; exact ha0, fun j => Fin.elim0 j, ?_, ?_⟩
    · intro l
      change (evalJetPoly (-(MvPolynomial.X (0 : Fin 1) ^ 2)) a).coeff (l : ℕ) = 0
      rw [JetRemark317.evalJetPoly_neg_sq, Polynomial.coeff_neg,
        JetRemark317.coeff_sq_lt_two_of_coeff_zero _ hp0 l.isLt, neg_zero]
    · change (evalJetPoly (-(MvPolynomial.X (0 : Fin 1) ^ 2)) a).coeff 2 = algebraMap ℝ K 1
      rw [JetRemark317.evalJetPoly_neg_sq, Polynomial.coeff_neg,
        JetRemark317.coeff_sq_two_of_coeff_zero _ hp0]
      have h1 : (jetArcPoly a 0).coeff 1 = a 0 1 := by
        simpa using Jets.jetArcPoly_coeff_fin a 0 (1 : Fin 3)
      rw [h1, ha1, neg_neg, map_one]

/-- **Section 3.4 (example where `𝒳_m^1 = ∅` while `𝒳_m ≠ ∅`)**:
for `f = -x^2` on `𝔸^1` at `0` and `m = 2`, there are no real 2-jets (since `a_1^2 = -1` has no
real solution). -/
theorem negSquareChart_realJets_two_isEmpty :
    IsEmpty {a : JetTuple ℝ 1 2 // IsRealJet negSquareChart 2 1 a} := by
  refine ⟨fun a => ?_⟩
  have h := (isJetAt_negSquareChart_two_iff a.val).mp a.property
  nlinarith [sq_nonneg (a.val 0 1), h.2]

/-- The real jet variety `positiveJetVarietyReal negSquareChart 2` has no `ℝ`-rational points. -/
theorem negSquareChart_positiveJetReal_two_isEmpty :
    IsEmpty (Variety.Point (positiveJetVarietyReal negSquareChart 2)) :=
  ⟨fun p => negSquareChart_realJets_two_isEmpty.false (jetVarietyRealPointEquiv negSquareChart 2 1 p)⟩

/-- The dihedral jet variety `𝒳_2 = positiveJetVariety negSquareChart 2` has no real points
(`𝒳_2^1 = ∅`). -/
theorem negSquareChart_positiveJet_two_realPoints_isEmpty :
    IsEmpty (RealForm.Point (positiveJetVariety negSquareChart 2).toRealForm) :=
  ⟨fun p => negSquareChart_realJets_two_isEmpty.false (jetDihedralRealPointEquiv negSquareChart 2 1 p)⟩

/-- Since `𝒳_2^1 = ∅`, the class of `𝒳_2` vanishes under `Ξ : K^{δ̂} Var_ℝ →+* K RVar`. -/
theorem negSquareChart_positiveJet_two_Xi_eq_zero :
    Xi (DihedralVariety.clsK (positiveJetVariety negSquareChart 2)) = 0 := by
  rw [jetDihedralVariety_Xi_clsK]
  exact XiR_cls_eq_zero_of_isEmpty_point _ negSquareChart_positiveJetReal_two_isEmpty

/-- For `f = -x^2` on `𝔸^1` at `0` and `m = 2`, the complex 2-jet space is nonempty (witnessed by
`a(t) = i t`, where `a_1^2 = -1`). -/
theorem negSquareChart_complexJets_two_nonempty :
    Nonempty {a : JetTuple ℂ 1 2 // IsComplexJet negSquareChart 2 1 a} := by
  let a : JetTuple ℂ 1 2 := fun _ k => if (k : ℕ) = 1 then Complex.I else 0
  refine ⟨⟨a, (isJetAt_negSquareChart_two_iff a).mpr ⟨?_, ?_⟩⟩⟩
  · simp [a]
  · simp [a, Complex.I_sq]

/-- The complex points of `𝒳_2 = positiveJetVariety negSquareChart 2` form a nonempty set. -/
theorem negSquareChart_positiveJet_two_complexPoints_nonempty :
    Nonempty ((positiveJetVariety negSquareChart 2).toRealForm.X.Point (K := ℂ)) := by
  obtain ⟨a⟩ := negSquareChart_complexJets_two_nonempty
  exact ⟨(jetDihedralComplexPointEquiv negSquareChart 2 1).symm a⟩

/-- The underlying scheme of `𝒳_2 = positiveJetVariety negSquareChart 2` is nonempty, showing that
`𝒳_m^1` may be empty while `𝒳_m` is not. -/
theorem negSquareChart_positiveJet_two_nonempty :
    Nonempty (positiveJetVariety negSquareChart 2).rot.scheme := by
  obtain ⟨p⟩ := negSquareChart_positiveJet_two_complexPoints_nonempty
  let pt : Spec (.of ℂ) := Nonempty.some inferInstance
  exact ⟨p.val.base pt⟩

/-! ### 2. Example `f = x^2` on `𝔸^1` at `0` -/

/-- The polynomial chart for `f(x) = x^2` on the affine line `𝔸^1` at `0`. -/
def squareChart : GermChart where
  ambient := 1
  dim := 1
  equations := 0
  F := Fin.elim0
  f := MvPolynomial.X (0 : Fin 1) ^ 2
  q := fun i => MvPolynomial.X i
  origin_F := fun j => Fin.elim0 j
  origin_f := by
    rw [RingHom.map_pow, MvPolynomial.constantCoeff_X, zero_pow (by norm_num)]
  origin_q := fun i => MvPolynomial.constantCoeff_X (R := ℝ) i

/-- The chart `squareChart` is étale at the origin (the coordinate map is the identity). -/
theorem squareChart_etaleAtOrigin : squareChart.EtaleAtOrigin where
  dim_eq := by decide
  det_ne_zero := by
    have hmat : squareChart.squareJacobian (by decide) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      change MvPolynomial.constantCoeff
        (MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)) = 1
      rw [MvPolynomial.pderiv_X_self, RingHom.map_one]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero

/-- For `f = x^2` on `𝔸^1` at `0` and any odd `m ∈ ℤ^+`, there are no `m`-jets over any integral
domain `K` over `ℝ` satisfying `a(t)^2 ≡ t^m mod t^{m+1}`. -/
theorem squareChart_jets_odd_isEmpty {K : Type*} [CommRing K] [IsDomain K] [Algebra ℝ K]
    (m : ℕ+) (hm : Odd (m : ℕ)) :
    IsEmpty {a : JetTuple K 1 m // IsJetAt squareChart m 1 a} := by
  refine ⟨fun a => ?_⟩
  rcases hm with ⟨k, hk⟩
  have hlow : ∀ l < (m : ℕ), (jetArcPoly a.val 0 ^ 2).coeff l = 0 := by
    intro l hl
    have h := a.property.2.2.1 ⟨l, hl⟩
    change (evalJetPoly (MvPolynomial.X (0 : Fin 1) ^ 2) a.val).coeff l = 0 at h
    rwa [JetRemark317.evalJetPoly_sq] at h
  have hvan : ∀ j < k + 1, (jetArcPoly a.val 0).coeff j = 0 := fun j hj =>
    JetRemark317.poly_sq_leading_vanish (jetArcPoly a.val 0) hlow j (by omega)
  have htop_zero : (jetArcPoly a.val 0 ^ 2).coeff (m : ℕ) = 0 :=
    JetRemark317.coeff_sq_eq_zero_of_leading_vanish (jetArcPoly a.val 0) hvan (by omega)
  have htop := a.property.2.2.2
  change (evalJetPoly (MvPolynomial.X (0 : Fin 1) ^ 2) a.val).coeff (m : ℕ) =
    algebraMap ℝ K 1 at htop
  rw [JetRemark317.evalJetPoly_sq, htop_zero, map_one] at htop
  exact zero_ne_one htop

/-- For `f = x^2` on `𝔸^1` at `0` and odd `m`, `positiveJetVarietyReal squareChart m` has no
`ℝ`-points (`𝒳_m^1 = ∅`). -/
theorem squareChart_positiveJetReal_odd_isEmpty (m : ℕ+) (hm : Odd (m : ℕ)) :
    IsEmpty (Variety.Point (positiveJetVarietyReal squareChart m)) :=
  ⟨fun p => (squareChart_jets_odd_isEmpty (K := ℝ) m hm).false
    (jetVarietyRealPointEquiv squareChart m 1 p)⟩

/-- For `f = x^2` on `𝔸^1` at `0` and odd `m`, the real points of `𝒳_m` are empty (`𝒳_m^1 = ∅`). -/
theorem squareChart_positiveJet_odd_realPoints_isEmpty (m : ℕ+) (hm : Odd (m : ℕ)) :
    IsEmpty (RealForm.Point (positiveJetVariety squareChart m).toRealForm) :=
  ⟨fun p => (squareChart_jets_odd_isEmpty (K := ℝ) m hm).false
    (jetDihedralRealPointEquiv squareChart m 1 p)⟩

/-- For `f = x^2` on `𝔸^1` at `0` and even `m = 2k` (`k ∈ ℤ^+`), a truncated arc over an integral
domain `K` satisfies `a(0) = 0` and `a(t)^2 ≡ t^{2k} mod t^{2k+1}` iff `a_j = 0` for all `j < k`
and `a_k^2 = 1` (leaving `a_{k+1}, …, a_{2k}` arbitrary). -/
theorem isJetAt_squareChart_even_iff {K : Type*} [CommRing K] [IsDomain K] [Algebra ℝ K]
    (k : ℕ+) (a : JetTuple K 1 (2 * k)) :
    IsJetAt squareChart (2 * k) 1 a ↔
      (∀ j : Fin (((2 * k : ℕ+) : ℕ) + 1), (j : ℕ) < (k : ℕ) → a 0 j = 0) ∧
        a 0 ⟨(k : ℕ), by have := k.pos; change (k : ℕ) < 2 * (k : ℕ) + 1; omega⟩ ^ 2 = 1 := by
  have hk_lt : (k : ℕ) < ((2 * k : ℕ+) : ℕ) + 1 := by
    have := k.pos
    change (k : ℕ) < 2 * (k : ℕ) + 1
    omega
  constructor
  · rintro ⟨_, _, hlow, htop⟩
    have hlow' : ∀ l < ((2 * k : ℕ+) : ℕ), (jetArcPoly a 0 ^ 2).coeff l = 0 := by
      intro l hl
      have h := hlow ⟨l, hl⟩
      change (evalJetPoly (MvPolynomial.X (0 : Fin 1) ^ 2) a).coeff l = 0 at h
      rwa [JetRemark317.evalJetPoly_sq] at h
    have hvan_nat : ∀ j < (k : ℕ), (jetArcPoly a 0).coeff j = 0 := fun j hj =>
      JetRemark317.poly_sq_leading_vanish (jetArcPoly a 0) hlow' j (by
        change 2 * j < 2 * (k : ℕ)
        omega)
    have hvan_fin : ∀ j : Fin (((2 * k : ℕ+) : ℕ) + 1), (j : ℕ) < (k : ℕ) → a 0 j = 0 := by
      intro j hj
      rw [← Jets.jetArcPoly_coeff_fin a 0 j]
      exact hvan_nat j.val hj
    refine ⟨hvan_fin, ?_⟩
    have htop' : (jetArcPoly a 0 ^ 2).coeff (2 * (k : ℕ)) = 1 := by
      change (evalJetPoly (MvPolynomial.X (0 : Fin 1) ^ 2) a).coeff (2 * (k : ℕ)) =
        algebraMap ℝ K 1 at htop
      rwa [JetRemark317.evalJetPoly_sq, map_one] at htop
    rw [JetRemark317.coeff_sq_double_of_leading_vanish (jetArcPoly a 0) hvan_nat] at htop'
    rwa [Jets.jetArcPoly_coeff_fin a 0 ⟨(k : ℕ), hk_lt⟩] at htop'
  · rintro ⟨hvan_fin, hsq⟩
    have hvan_nat : ∀ j < (k : ℕ), (jetArcPoly a 0).coeff j = 0 := by
      intro j hj
      have hj_lt : j < ((2 * k : ℕ+) : ℕ) + 1 := by
        change j < 2 * (k : ℕ) + 1
        omega
      rw [Jets.jetArcPoly_coeff_fin a 0 ⟨j, hj_lt⟩]
      exact hvan_fin ⟨j, hj_lt⟩ hj
    refine ⟨fun i => by fin_cases i; exact hvan_fin 0 k.pos, fun j => Fin.elim0 j, ?_, ?_⟩
    · intro l
      change (evalJetPoly (MvPolynomial.X (0 : Fin 1) ^ 2) a).coeff (l : ℕ) = 0
      rw [JetRemark317.evalJetPoly_sq]
      exact JetRemark317.coeff_sq_eq_zero_of_leading_vanish (jetArcPoly a 0) hvan_nat l.isLt
    · change (evalJetPoly (MvPolynomial.X (0 : Fin 1) ^ 2) a).coeff (2 * (k : ℕ)) =
        algebraMap ℝ K 1
      rw [JetRemark317.evalJetPoly_sq,
        JetRemark317.coeff_sq_double_of_leading_vanish (jetArcPoly a 0) hvan_nat,
        Jets.jetArcPoly_coeff_fin a 0 ⟨(k : ℕ), hk_lt⟩, hsq, map_one]

/-- Explicit bijection identifying the real `2k`-jets of `f = x^2` on `𝔸^1` at `0` with
`{±1} × ℝ^k`: `a ↦ (a_k, (a_{k+1}, …, a_{2k}))`. -/
def squareRealJetsEvenEquiv (k : ℕ+) :
    {a : JetTuple ℝ 1 (2 * k) // IsRealJet squareChart (2 * k) 1 a} ≃
      ({s : ℝ // s = 1 ∨ s = -1} × (Fin (k : ℕ) → ℝ)) where
  toFun a :=
    let hk_lt : (k : ℕ) < ((2 * k : ℕ+) : ℕ) + 1 := by
      have := k.pos
      change (k : ℕ) < 2 * (k : ℕ) + 1
      omega
    have ha := (isJetAt_squareChart_even_iff k a.val).mp a.property
    (⟨a.val 0 ⟨(k : ℕ), hk_lt⟩, sq_eq_one_iff.mp ha.2⟩,
      fun j => a.val 0 ⟨(k : ℕ) + 1 + (j : ℕ), by
        change (k : ℕ) + 1 + (j : ℕ) < 2 * (k : ℕ) + 1
        omega⟩)
  invFun p :=
    let a : JetTuple ℝ 1 (2 * k) := fun _ j =>
      if hlt : (j : ℕ) < (k : ℕ) then 0
      else if heq : (j : ℕ) = (k : ℕ) then p.1.val
      else p.2 ⟨(j : ℕ) - ((k : ℕ) + 1), by
        have hj := j.isLt
        change (j : ℕ) < 2 * (k : ℕ) + 1 at hj
        omega⟩
    ⟨a, (isJetAt_squareChart_even_iff k a).mpr ⟨fun j hj => by
        simp [a, hj], by
        have hnotlt : ¬ ((k : ℕ) < (k : ℕ)) := lt_irrefl _
        simp only [a, hnotlt, ↓reduceDIte]
        exact sq_eq_one_iff.mpr p.1.property⟩⟩
  left_inv a := by
    apply Subtype.ext
    funext i j
    fin_cases i
    have ha := (isJetAt_squareChart_even_iff k a.val).mp a.property
    dsimp only
    split_ifs with hlt heq
    · exact (ha.1 j hlt).symm
    · exact congrArg (a.val 0) (Fin.ext heq.symm)
    · exact congrArg (a.val 0) (Fin.ext (by dsimp only; omega))
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · funext j
      have h1 : ¬ ((k : ℕ) + 1 + (j : ℕ) < (k : ℕ)) := by omega
      have h2 : ¬ ((k : ℕ) + 1 + (j : ℕ) = (k : ℕ)) := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

/-- Explicit bijection `𝒳_{2k}^1 ≃ {±1} × ℝ^k` for `f = x^2` on `𝔸^1` at `0` on the real points
of the dihedral jet variety `positiveJetVariety squareChart (2 * k)`. -/
def squarePositiveJetRealPointsEvenEquiv (k : ℕ+) :
    RealForm.Point (positiveJetVariety squareChart (2 * k)).toRealForm ≃
      ({s : ℝ // s = 1 ∨ s = -1} × (Fin (k : ℕ) → ℝ)) :=
  (jetDihedralRealPointEquiv squareChart (2 * k) 1).trans (squareRealJetsEvenEquiv k)

/-- Explicit bijection `𝒳_{2k}^1 ≃ {±1} × ℝ^k` for `f = x^2` on `𝔸^1` at `0` on the `ℝ`-points
of `positiveJetVarietyReal squareChart (2 * k)`. -/
def squareRealJetVarietyPointsEvenEquiv (k : ℕ+) :
    Variety.Point (positiveJetVarietyReal squareChart (2 * k)) ≃
      ({s : ℝ // s = 1 ∨ s = -1} × (Fin (k : ℕ) → ℝ)) :=
  (jetVarietyRealPointEquiv squareChart (2 * k) 1).trans (squareRealJetsEvenEquiv k)

/-! ### 3. Remark 3.17: the `μ_2`-action on `𝒳_m^1` for even `m`, and forgetting `μ̂`-actions -/

/-- For even `m ∈ ℤ^+`, the element `-1` in `μ_m = rootsOfUnity m ℂ`. -/
def complexNegOneRootOfUnity (m : ℕ+) (hm : Even (m : ℕ)) : rootsOfUnity (m : ℕ) ℂ :=
  ⟨(-1 : ℂˣ), (mem_rootsOfUnity (m : ℕ) (-1 : ℂˣ)).mpr (by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact hm.neg_one_pow)⟩

@[simp]
theorem complexNegOneRootOfUnity_val (m : ℕ+) (hm : Even (m : ℕ)) :
    ((complexNegOneRootOfUnity m hm).val : ℂ) = -1 := by
  change ((-1 : ℂˣ) : ℂ) = -1
  rw [Units.val_neg, Units.val_one]

theorem complexNegOneRootOfUnity_sq (m : ℕ+) (hm : Even (m : ℕ)) :
    complexNegOneRootOfUnity m hm ^ 2 = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp [sq]

theorem complexNegOneRootOfUnity_ne_one (m : ℕ+) (hm : Even (m : ℕ)) :
    complexNegOneRootOfUnity m hm ≠ 1 := by
  intro h
  have hval := congrArg (fun ζ : rootsOfUnity (m : ℕ) ℂ => (ζ.val : ℂ)) h
  simp only [complexNegOneRootOfUnity_val, OneMemClass.coe_one, Units.val_one] at hval
  norm_num at hval

/-- For even `m ∈ ℤ^+`, `-1 ∈ μ_m` has exact order `2`. -/
theorem complexNegOneRootOfUnity_orderOf (m : ℕ+) (hm : Even (m : ℕ)) :
    orderOf (complexNegOneRootOfUnity m hm) = 2 := by
  rw [orderOf_eq_prime_iff (p := 2)]
  exact ⟨complexNegOneRootOfUnity_sq m hm, complexNegOneRootOfUnity_ne_one m hm⟩

/-- For even `m ∈ ℤ^+`, `-1` is the unique element of order `2` in `μ_m`. -/
theorem eq_complexNegOneRootOfUnity_of_orderOf_eq_two (m : ℕ+) (hm : Even (m : ℕ))
    {ζ : rootsOfUnity (m : ℕ) ℂ} (hζ : orderOf ζ = 2) :
    ζ = complexNegOneRootOfUnity m hm := by
  have hsq : ζ ^ 2 = 1 := by
    rw [← hζ]
    exact pow_orderOf_eq_one ζ
  have hval_sq : (ζ.val : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun ξ : rootsOfUnity (m : ℕ) ℂ => (ξ.val : ℂ)) hsq
    simpa [sq] using h
  rcases sq_eq_one_iff.mp hval_sq with h1 | hneg
  · exfalso
    have hζ1 : ζ = 1 := by
      apply Subtype.ext
      apply Units.ext
      simpa using h1
    rw [hζ1, orderOf_one] at hζ
    norm_num at hζ
  · apply Subtype.ext
    apply Units.ext
    simpa [complexNegOneRootOfUnity_val] using hneg

/-- An explicit element of `μ̂` projecting to `-1 ∈ μ_m` for even `m`:
`windingRootSystem ^ (m / 2)`. -/
def negOneMuHatLift (m : ℕ+) (_hm : Even (m : ℕ)) : muHat :=
  windingRootSystem ^ ((m : ℕ) / 2)

/-- `negOneMuHatLift m hm` projects to `complexNegOneRootOfUnity m hm` in `μ_m`. -/
theorem muHatProj_negOneMuHatLift (m : ℕ+) (hm : Even (m : ℕ)) :
    muHatProj m (negOneMuHatLift m hm) = complexNegOneRootOfUnity m hm := by
  apply Subtype.ext
  apply Units.ext
  rw [complexNegOneRootOfUnity_val, negOneMuHatLift, map_pow, SubmonoidClass.coe_pow,
    Units.val_pow_eq_pow_val, windingRootSystem_proj_eq_exp, ← Complex.exp_nat_mul]
  rcases hm with ⟨k, hk⟩
  have hdiv : (m : ℕ) / 2 = k := by omega
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have hm_eq : ((m : ℕ) : ℂ) = 2 * (k : ℂ) := by
    exact_mod_cast (show (m : ℕ) = 2 * k by omega)
  have harg : (((m : ℕ) / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℕ)) =
      Real.pi * Complex.I := by
    rw [hdiv, hm_eq]
    have hk0 : (k : ℂ) ≠ 0 := by
      intro hkz
      apply hm0
      rw [hm_eq, hkz, mul_zero]
    field_simp [hk0]
  rw [harg, Complex.exp_pi_mul_I]

/-- **Remark 3.17** (the `t ↦ -t` involution on real jet tuples):
for even `m ∈ ℤ^+`, scaling the parameter by `t ↦ -t` defines an involution
`a_{i,k} ↦ (-1)^k a_{i,k}` on real jets `{a : JetTuple ℝ C.ambient m // IsRealJet C m ε a}`. -/
def realJetNegInvolution (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ) :
    Equiv.Perm {a : JetTuple ℝ C.ambient m // IsRealJet C m ε a} where
  toFun a := ⟨scaleJet (-1 : ℝ) a.val,
    Jets.isJetAt_scale_of_pow_eq_one (lam := (-1 : ℝ)) hm.neg_one_pow a.property⟩
  invFun a := ⟨scaleJet (-1 : ℝ) a.val,
    Jets.isJetAt_scale_of_pow_eq_one (lam := (-1 : ℝ)) hm.neg_one_pow a.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i k
    simp only [scaleJet, ← mul_assoc, ← mul_pow, mul_neg, mul_one, neg_neg, one_pow, one_mul]
  right_inv a := by
    apply Subtype.ext
    funext i k
    simp only [scaleJet, ← mul_assoc, ← mul_pow, mul_neg, mul_one, neg_neg, one_pow, one_mul]

@[simp]
theorem realJetNegInvolution_apply (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ)
    (a : {a : JetTuple ℝ C.ambient m // IsRealJet C m ε a})
    (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    (realJetNegInvolution C m hm ε a).val i k = (-1 : ℝ) ^ (k : ℕ) * a.val i k :=
  rfl

theorem realJetNegInvolution_sq (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ) :
    realJetNegInvolution C m hm ε ^ 2 = 1 := by
  ext a : 1
  simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact (realJetNegInvolution C m hm ε).left_inv a

/-- For `f = x^2` on `𝔸^1` at `0` and even `m = 2k`, under `squareRealJetsEvenEquiv k`, the
involution induced by `t ↦ -t` (`a_j ↦ (-1)^j a_j`) acts on `(s, v) ∈ {±1} × ℝ^k` by
`(s, v) ↦ ((-1)^k s, j ↦ (-1)^{k + 1 + j} v_j)`. -/
theorem squareRealJetsEvenEquiv_negInvolution (k : ℕ+)
    (a : {a : JetTuple ℝ 1 (2 * k) // IsRealJet squareChart (2 * k) 1 a}) :
    let hm : Even ((2 * k : ℕ+) : ℕ) := ⟨(k : ℕ), by change 2 * (k : ℕ) = (k : ℕ) + (k : ℕ); omega⟩
    let p := squareRealJetsEvenEquiv k a
    (squareRealJetsEvenEquiv k (realJetNegInvolution squareChart (2 * k) hm 1 a)).1.val =
        (-1 : ℝ) ^ (k : ℕ) * p.1.val ∧
      ∀ j : Fin (k : ℕ),
        (squareRealJetsEvenEquiv k (realJetNegInvolution squareChart (2 * k) hm 1 a)).2 j =
          (-1 : ℝ) ^ ((k : ℕ) + 1 + (j : ℕ)) * p.2 j := by
  exact ⟨rfl, fun _ => rfl⟩

/-- **Remark 3.17** (the `t ↦ -t` involution on `𝒳_m^1`):
the involution on `RealForm.Point (jetDihedralVariety C m ε).toRealForm` transported from
`realJetNegInvolution C m hm ε` via `jetDihedralRealPointEquiv`. -/
def realJetPointNegInvolution (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ) :
    Equiv.Perm (RealForm.Point (jetDihedralVariety C m ε).toRealForm) :=
  (jetDihedralRealPointEquiv C m ε).permCongr.symm (realJetNegInvolution C m hm ε)

@[simp]
theorem jetDihedralRealPointEquiv_realJetPointNegInvolution
    (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ)
    (p : RealForm.Point (jetDihedralVariety C m ε).toRealForm)
    (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    (jetDihedralRealPointEquiv C m ε (realJetPointNegInvolution C m hm ε p)).val i k =
      (-1 : ℝ) ^ (k : ℕ) * (jetDihedralRealPointEquiv C m ε p).val i k := by
  simp [realJetPointNegInvolution]

theorem realJetPointNegInvolution_sq (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ) :
    realJetPointNegInvolution C m hm ε ^ 2 = 1 := by
  ext p : 1
  simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, realJetPointNegInvolution,
    Equiv.permCongr_symm_apply, Equiv.apply_symm_apply]
  have hsq : realJetNegInvolution C m hm ε (realJetNegInvolution C m hm ε
      (jetDihedralRealPointEquiv C m ε p)) = jetDihedralRealPointEquiv C m ε p :=
    (realJetNegInvolution C m hm ε).left_inv _
  rw [hsq, Equiv.symm_apply_apply]

/-- **Remark 3.17** (the `μ_2`-action on `𝒳_m^1` for even `m`):
group homomorphism `μ_2 →* Equiv.Perm (RealForm.Point (jetDihedralVariety C m ε).toRealForm)`
sending `1 ↦ id` and `-1 ↦ realJetPointNegInvolution C m hm ε`.

Remark 3.17 of the paper also remarks on Fichou's `μ_2`-equivariant zeta function `Z^G(T)` built
from these actions and its limit for `f = x^2`; those external constructions are not formalized
here. -/
def realJetMu2Action (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ) :
    rootsOfUnity 2 ℂ →* Equiv.Perm (RealForm.Point (jetDihedralVariety C m ε).toRealForm) where
  toFun ζ := if ζ = 1 then 1 else realJetPointNegInvolution C m hm ε
  map_one' := by simp
  map_mul' ζ₁ ζ₂ := by
    have hcases : ∀ ζ : rootsOfUnity 2 ℂ, ζ = 1 ∨ ζ = complexNegOneRootOfUnity 2 ⟨1, rfl⟩ := by
      intro ζ
      have hsq : (ζ.val : ℂ) ^ 2 = 1 := (mem_rootsOfUnity' 2 ζ.val).mp ζ.property
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · left
        apply Subtype.ext; apply Units.ext; simpa using h1
      · right
        apply Subtype.ext; apply Units.ext; simpa [complexNegOneRootOfUnity_val] using hneg
    have hne : complexNegOneRootOfUnity 2 ⟨1, rfl⟩ ≠ 1 :=
      complexNegOneRootOfUnity_ne_one 2 ⟨1, rfl⟩
    have hsq2 : complexNegOneRootOfUnity 2 ⟨1, rfl⟩ * complexNegOneRootOfUnity 2 ⟨1, rfl⟩ = 1 := by
      simpa [sq] using complexNegOneRootOfUnity_sq 2 ⟨1, rfl⟩
    have hinv_sq :
        realJetPointNegInvolution C m hm ε * realJetPointNegInvolution C m hm ε = 1 := by
      simpa [sq] using realJetPointNegInvolution_sq C m hm ε
    rcases hcases ζ₁ with rfl | rfl <;> rcases hcases ζ₂ with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · simp [hne, hsq2, hinv_sq]

@[simp]
theorem realJetMu2Action_negOne (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ) :
    realJetMu2Action C m hm ε (complexNegOneRootOfUnity 2 ⟨1, rfl⟩) =
      realJetPointNegInvolution C m hm ε := by
  simp [realJetMu2Action, complexNegOneRootOfUnity_ne_one 2 ⟨1, rfl⟩]

/-- Under a certified chart `PresentsGerm g C`, the scheme-theoretic scaling `t ↦ -t` on real
truncated arcs `SchemeTruncatedArcs g ℝ m ε` (for even `m`) corresponds to
`realJetPointNegInvolution C m hm ε`. -/
theorem PresentsGerm.schemeTruncatedArcsRealEquiv_neg {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (hm : Even (m : ℕ)) (ε : ℝ)
    (φ : SchemeTruncatedArcs g ℝ m ε) :
    hP.schemeTruncatedArcsRealEquiv m ε
        (schemeTruncatedArcScale g ℝ m ε (-1 : ℝˣ)
          (by rw [Units.val_neg, Units.val_one]; exact hm.neg_one_pow) φ) =
      realJetPointNegInvolution C m hm ε (hP.schemeTruncatedArcsRealEquiv m ε φ) := by
  apply (jetDihedralRealPointEquiv C m ε).injective
  apply Subtype.ext
  funext i k
  rw [jetDihedralRealPointEquiv_realJetPointNegInvolution]
  simp only [PresentsGerm.schemeTruncatedArcsRealEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hsc := hP.schemeTruncatedArcsEquiv_scale ℝ m ε (-1 : ℝˣ)
    (by rw [Units.val_neg, Units.val_one]; exact hm.neg_one_pow) φ
  have hsc' := congrFun (congrFun hsc i) k
  simpa [scaleJet] using hsc'

/-- **Remark 3.17 (restriction of the order-2 element of `μ_m` to `𝒳_m^1`)**:
for even `m ∈ ℤ^+` and any `σ ∈ μ̂` whose image in `μ_m` has order `2` (equivalently
`muHatProj m σ = -1`), the action of `σ` on `jetDihedralVariety C m ε` preserves real points, and
its restriction to `RealForm.Point (jetDihedralVariety C m ε).toRealForm` equals the `t ↦ -t`
involution `realJetPointNegInvolution C m hm ε`. -/
theorem remark_3_17_involution_eq_orderTwo_action (C : GermChart) (m : ℕ+) (hm : Even (m : ℕ))
    (ε : ℝ) (σ : muHat) (hσ : orderOf (muHatProj m σ) = 2)
    (p : RealForm.Point (jetDihedralVariety C m ε).toRealForm) :
    (jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p.val =
      (realJetPointNegInvolution C m hm ε p).val := by
  have hproj : muHatProj m σ = complexNegOneRootOfUnity m hm :=
    eq_complexNegOneRootOfUnity_of_orderOf_eq_two m hm hσ
  apply (jetDihedralComplexPointEquiv C m ε).injective
  apply Subtype.ext
  funext i k
  rw [jetDihedralComplexPointEquiv_actionPoint_inl, hproj, complexNegOneRootOfUnity_val]
  dsimp only [scaleJet]
  rw [jetDihedralComplexPointEquiv_of_realPoint, jetDihedralComplexPointEquiv_of_realPoint,
    jetDihedralRealPointEquiv_realJetPointNegInvolution]
  push_cast
  rfl

/-- Corollary: for even `m`, the action of `negOneMuHatLift m hm ∈ μ̂` on `𝒳_m` preserves real
points and restricts to `realJetPointNegInvolution C m hm ε`. -/
theorem remark_3_17_involution_eq_negOneMuHatLift_action (C : GermChart) (m : ℕ+)
    (hm : Even (m : ℕ)) (ε : ℝ)
    (p : RealForm.Point (jetDihedralVariety C m ε).toRealForm) :
    (jetDihedralVariety C m ε).actionPoint (deltaHatInl (negOneMuHatLift m hm)) p.val =
      (realJetPointNegInvolution C m hm ε p).val :=
  remark_3_17_involution_eq_orderTwo_action C m hm ε (negOneMuHatLift m hm)
    (by rw [muHatProj_negOneMuHatLift]; exact complexNegOneRootOfUnity_orderOf m hm) p

/-- **Remark 3.17 (`Ξ` forgets the `μ̂`-action)**:
for every dihedral variety `𝐗`, `Ξ([𝐗])` equals `Ξ` of the same underlying real form equipped with
the trivial `μ̂`-action.

Remark 3.17 of the paper observes that the `μ_2`-actions on `𝒳_m^1` (for even `m`) are not carried
through `Θ`, because `Ξ` forgets `μ̂`-actions; the further remarks on Fichou's `Z^G(T)` and its
limit for `f = x^2` lie outside the constructions in the paper and are not formalized. -/
theorem remark_3_17_Xi_eq_trivialAction (X : DihedralVariety.Object) :
    Xi (DihedralVariety.clsK X) =
      Xi (DihedralVariety.clsK (DihedralVariety.trivialAction X.toRealForm)) := by
  rw [Xi_clsK, Xi_clsK, DihedralVariety.trivialAction_toRealForm]

/-- If `X.toRealForm` and `Y.toRealForm` are isomorphic real forms, then `Ξ([X]) = Ξ([Y])`. -/
theorem remark_3_17_Xi_eq_of_realFormIso {X Y : DihedralVariety.Object}
    (e : RealForm.Iso X.toRealForm Y.toRealForm) :
    Xi (DihedralVariety.clsK X) = Xi (DihedralVariety.clsK Y) := by
  rw [Xi_clsK, Xi_clsK, RealForm.cls_iso e]

/-- **Remark 3.17 (for `𝒳_m`)**: `Ξ([𝒳_m])` coincides with `Ξ` of `𝒳_m` equipped with the trivial
`μ̂`-action. -/
theorem remark_3_17_Xi_positiveJet_eq_trivialAction (C : GermChart) (m : ℕ+) :
    Xi (DihedralVariety.clsK (positiveJetVariety C m)) =
      Xi (DihedralVariety.clsK (DihedralVariety.trivialAction (positiveJetVariety C m).toRealForm)) :=
  remark_3_17_Xi_eq_trivialAction (positiveJetVariety C m)

end MotivicMilnor.Section3
