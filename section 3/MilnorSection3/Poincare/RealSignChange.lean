import MilnorSection3.Poincare.Semialgebraic

/-!
# Polynomial sign changes over real closed fields

Adjoining a square root of minus one to a real closed field accounts for the roots in
each finite splitting field. This bounds the degrees of the irreducible factors and
yields the intermediate value property for polynomial evaluation.
-/

set_option autoImplicit false

namespace MotivicMilnor.Section3.RealPointDensity

open Polynomial
open scoped IntermediateField

private theorem quadratic_form {K : Type*} [Field K] (p : Polynomial K)
    (hp : p.natDegree ≤ 2) :
    p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp
  ac_rfl

private theorem odd_finrank_eq_one {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] (L : Type*) [Field L] [Algebra R L] [FiniteDimensional R L]
    (h : Odd (Module.finrank R L)) : Module.finrank R L = 1 := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element R L
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq R x).mp hx
  obtain ⟨z, hz⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg.symm ▸ h)
  rw [← hdeg, natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible (IsIntegral.of_finite R x)) hz)]
  rfl

private theorem galois_isPGroup {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] (L : Type*) [Field L] [Algebra R L] [FiniteDimensional R L] [IsGalois R L] :
    IsPGroup 2 Gal(L/R) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Gal(L/R) := default
  let H : Subgroup Gal(L/R) := P
  have hindex : Module.finrank R (IntermediateField.fixedField H) = H.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
  have hodd : Odd H.index := by
    have h := P.not_dvd_index
    change ¬ 2 ∣ H.index at h
    simpa only [← Nat.not_even_iff_odd, even_iff_two_dvd] using h
  have htop : H = ⊤ := by
    apply Subgroup.index_eq_one.mp
    rw [← hindex]
    exact odd_finrank_eq_one (IntermediateField.fixedField H) (hindex.symm ▸ hodd)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup'
  exact IsPGroup.of_card (n := n)
    (by simpa [show (P : Subgroup Gal(L/R)) = ⊤ from htop] using hn)

private theorem isSquare_complex {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] (z : QuadraticAlgebra R (-1) 0) : IsSquare z := by
  obtain ⟨a, b⟩ := z
  by_cases hb : b = 0
  · subst b
    rcases IsRealClosed.isSquare_or_isSquare_neg a with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine ⟨⟨c, 0⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · simpa using hc
      · simp
    · refine ⟨⟨0, c⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · simpa using congrArg Neg.neg hc
      · simp
  · obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq _).mp
      (IsSquare.of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)))
    let r := |u|
    have hr : r ^ 2 = a ^ 2 + b ^ 2 := by simpa [r] using hu.symm
    have hr₀ : 0 ≤ r := abs_nonneg _
    have hra : 0 < r + a := by
      by_contra! h
      have hsq : r ^ 2 ≤ (-a) ^ 2 := pow_le_pow_left₀ hr₀ (by linarith) 2
      nlinarith [sq_pos_of_ne_zero hb]
    obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp
      (IsSquare.of_nonneg (div_nonneg hra.le (by norm_num : (0 : R) ≤ 2)))
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at hc
      linarith
    let d := b / (2 * c)
    have hd : 2 * c * d = b := by
      dsimp [d]
      field_simp
    have hd₂ : d ^ 2 = (r - a) / 2 := by
      apply mul_left_cancel₀ (show (2 * c) ^ 2 ≠ 0 by positivity)
      calc
        (2 * c) ^ 2 * d ^ 2 = b ^ 2 := by rw [← mul_pow, hd]
        _ = (r + a) * (r - a) := by nlinarith
        _ = (2 * c) ^ 2 * ((r - a) / 2) := by
          calc
            (r + a) * (r - a) = (2 * c ^ 2) * (r - a) := by rw [← hc]; ring
            _ = _ := by ring
    refine ⟨⟨c, d⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · simp only [QuadraticAlgebra.re_mul]
      calc
        a = c ^ 2 - d ^ 2 := by linarith
        _ = _ := by ring
    · simp only [QuadraticAlgebra.im_mul]
      calc
        b = 2 * c * d := hd.symm
        _ = _ := by ring

private theorem no_quadratic_extension {K : Type*} [Field K] [CharZero K]
    (h : ∀ x : K, IsSquare x) (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] : Module.finrank K L ≠ 2 := by
  intro hdim
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K L
  let p := minpoly K x
  have hdeg : p.natDegree = 2 :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq K x).mp hx).trans hdim
  have hp : Irreducible p := minpoly.irreducible (IsIntegral.of_finite K x)
  have hlead : p.coeff 2 ≠ 0 := by
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hp.ne_zero
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero hlead (h (discrim (p.coeff 2) (p.coeff 1) (p.coeff 0)))
  have hr : p.IsRoot z := by
    change p.eval z = 0
    rw [congrArg (eval z) (quadratic_form p hdeg.le)]
    simpa [pow_two] using hz
  have h₁ : p.natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hp hr)
  omega

private theorem finrank_eq_one_of_galois_isPGroup {K : Type*} [Field K] [CharZero K]
    (h : ∀ x : K, IsSquare x) (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (hG : IsPGroup 2 Gal(L/K)) : Module.finrank K L = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  have hdim := IsGalois.card_aut_eq_finrank K L
  cases n with
  | zero => simpa only [← hdim, pow_zero] using hn
  | succ n =>
      obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card Nat.prime_two hG
        (n := n) (by rw [hn, pow_succ]; omega)
      let M := IntermediateField.fixedField H
      have hML : Module.finrank M L = 2 ^ n :=
        (IntermediateField.finrank_fixedField_eq_card H).trans hH
      have htower := Module.finrank_mul_finrank K M L
      rw [hML, ← hdim, hn, pow_succ, mul_comm (2 ^ n) 2] at htower
      have hKM : Module.finrank K M = 2 :=
        Nat.eq_of_mul_eq_mul_right (by positivity) htower
      exact (no_quadratic_extension h M hKM).elim

private theorem finrank_eq_two_of_galois_of_sq_eq_neg_one {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (L : Type*) [Field L] [Algebra R L]
    [FiniteDimensional R L] [IsGalois R L] {i : L} (hi : i ^ 2 = -1) :
    Module.finrank R L = 2 := by
  let : Fact (¬ IsSquare (-1 : R)) := ⟨fun h => (by norm_num : ¬ (0 : R) ≤ -1) h.nonneg⟩
  let E := QuadraticAlgebra R (-1) 0
  let f : E →ₐ[R] L := QuadraticAlgebra.lift ⟨i, by simpa [pow_two] using hi⟩
  let K := f.fieldRange
  let e : E ≃ₐ[R] K := AlgEquiv.ofInjectiveField f
  have hK : ∀ z : K, IsSquare z := by
    intro z
    obtain ⟨w, hw⟩ := isSquare_complex (e.symm z)
    refine ⟨e w, ?_⟩
    rw [← map_mul, ← hw, e.apply_symm_apply]
  have hG : IsPGroup 2 Gal(L/K) :=
    ((galois_isPGroup L).to_subgroup K.fixingSubgroup).of_equiv K.fixingSubgroupEquiv
  have hLK := finrank_eq_one_of_galois_isPGroup hK L hG
  have hKR : Module.finrank R K = 2 :=
    e.toLinearEquiv.finrank_eq.symm.trans (QuadraticAlgebra.finrank_eq_two _ _)
  simpa [hKR, hLK] using (Module.finrank_mul_finrank R K L).symm

private theorem natDegree_le_two_of_irreducible {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {p : Polynomial R} (hp : Irreducible p) :
    p.natDegree ≤ 2 := by
  let q : Polynomial R := X ^ 2 + 1
  let L := (p * q).SplittingField
  have hqdeg : q.natDegree = 2 := natDegree_X_pow_add_C
  have hq : q ≠ 0 := by
    intro h
    simp [h] at hqdeg
  have : IsGalois R L := ⟨⟩
  have hs := SplittingField.splits (p * q)
  rw [Polynomial.map_mul, splits_mul (map_ne_zero hp.ne_zero) (map_ne_zero hq)] at hs
  obtain ⟨i, hi⟩ := hs.2.exists_eval_eq_zero (by
    rw [degree_map]
    exact (natDegree_pos_iff_degree_pos.mp (by rw [hqdeg]; decide)).ne')
  have hi' : i ^ 2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [q] using hi
  have hL := finrank_eq_two_of_galois_of_sq_eq_neg_one (R := R) L hi'
  obtain ⟨x, hx⟩ := hs.1.exists_eval_eq_zero (by
    rw [degree_map]
    exact (degree_pos_of_irreducible hp).ne')
  have hx' : aeval x p = 0 := by simpa [aeval_def, eval_map] using hx
  have heq := minpoly.eq_of_irreducible hp hx'
  have hC : C p.leadingCoeff⁻¹ ≠ 0 := by simp [hp.ne_zero]
  calc
    p.natDegree = (minpoly R x).natDegree := by
      rw [← heq, natDegree_mul hp.ne_zero hC, natDegree_C, add_zero]
    _ ≤ 2 := (minpoly.natDegree_le x).trans hL.le

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private theorem eval_mul_pos_of_irreducible {q : Polynomial R} (hq : Irreducible q)
    (hdeg : q.natDegree ≤ 2) {a b : R} (hab : a ≤ b)
    (hroot : ∀ x, a ≤ x → x ≤ b → q.eval x ≠ 0) : 0 < q.eval a * q.eval b := by
  by_cases h₁ : q.natDegree = 1
  · obtain ⟨c, hc, d, hqeq⟩ := Polynomial.natDegree_eq_one.mp h₁
    let r := -d / c
    have hcr : c * r = -d := by
      dsimp [r]
      field_simp
    have heval (x : R) : q.eval x = c * (x - r) := by
      rw [← hqeq, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_sub, hcr, sub_neg_eq_add]
    have hr (ha : a ≤ r) (hb : r ≤ b) : False :=
      hroot r ha hb (by rw [heval, sub_self, mul_zero])
    have hpos : 0 < (a - r) * (b - r) := by
      by_cases har : a ≤ r
      · have hbr : b < r := lt_of_not_ge (fun hb ↦ hr har hb)
        exact mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans_lt hbr)) (sub_neg.mpr hbr)
      · have hra : r < a := lt_of_not_ge har
        have hrb : r < b := hra.trans_le hab
        exact mul_pos (sub_pos.mpr hra) (sub_pos.mpr hrb)
    rw [heval, heval]
    convert mul_pos (sq_pos_of_ne_zero hc) hpos using 1
    ring
  · have hpos := hq.natDegree_pos
    have h₂ : q.natDegree = 2 := by omega
    have hc : q.coeff 2 ≠ 0 := by
      rw [← h₂, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hq.ne_zero
    let A := q.coeff 2
    let B := q.coeff 1
    let C₀ := q.coeff 0
    have heval (x : R) : q.eval x = A * (x * x) + B * x + C₀ := by
      conv_lhs => rw [quadratic_form q hdeg]
      simp [A, B, C₀, pow_two]
    have hdisc : discrim A B C₀ < 0 := by
      by_contra! hn
      obtain ⟨x, hx⟩ := exists_quadratic_eq_zero hc (IsSquare.of_nonneg hn)
      exact hq.not_isRoot_of_natDegree_ne_one h₁ (show q.eval x = 0 by rw [heval, hx])
    have hsign (x : R) : 0 < A * q.eval x := by
      have heq : 4 * (A * q.eval x) = (2 * A * x + B) ^ 2 - discrim A B C₀ := by
        rw [heval, discrim]
        ring
      linarith [sq_nonneg (2 * A * x + B)]
    apply pos_of_mul_pos_right _ (sq_nonneg A)
    convert mul_pos (hsign a) (hsign b) using 1
    ring

/-- A polynomial whose endpoint values bracket zero has a root in the closed interval. -/
theorem exists_root_of_sign_change (p : Polynomial R)
    {a b : R} (hab : a ≤ b) (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ p.eval x = 0 := by
  by_contra! h
  have hpos (q : Polynomial R) (hq : ∀ x, a ≤ x → x ≤ b → q.eval x ≠ 0) :
      0 < q.eval a * q.eval b := by
    induction q using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hq a le_rfl hab (by simp)).elim
    | unit q hu =>
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
      simpa [← pow_two] using sq_pos_of_ne_zero hc.ne_zero
    | mul q i _ hi ih =>
      have hq' (x : R) (hax : a ≤ x) (hxb : x ≤ b) : q.eval x ≠ 0 :=
        fun hz ↦ hq x hax hxb (by simp [hz])
      have hi' (x : R) (hax : a ≤ x) (hxb : x ≤ b) : i.eval x ≠ 0 :=
        fun hz ↦ hq x hax hxb (by simp [hz])
      simp only [eval_mul]
      rw [mul_mul_mul_comm]
      exact mul_pos (eval_mul_pos_of_irreducible hi (natDegree_le_two_of_irreducible hi) hab hi') (ih hq')
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha hb)) (hpos p h)

end MotivicMilnor.Section3.RealPointDensity
