import MilnorSection3.Poincare.Theorem323
import MilnorSection3.Variety.RealPointComparison
import HilbertMathlib.Foundation.FieldTheory.AffineKrullDimension

/-!
# Section 3 · Homology of the unit circle and basic virtual Poincaré polynomial values

This file isolates the single homology computation not present in Mathlib—that the mod-two
homology of the unit circle `S¹` is `𝔽₂` in degrees `0` and `1` and `0` in degrees `≥ 2`—as
two named literature hypotheses:

* `RealCircleHomologyHypothesis`, for the singular homology `VirtualPoincare.homologyF2` of
  `S¹ ⊆ ℝ²`;
* `SemialgebraicCircleHomologyHypothesis`, for the semialgebraic homology
  `SemialgebraicHomology.homologyF2` of `S¹ ⊆ R²` over a real closed field `R`.

From these hypotheses and the statements `McCroryParusinskiTheorem` (Remark 3.11) and
`Theorem323Statement` (Theorem 3.23), this file proves:

* homeomorphism invariance of real singular homology (`VirtualPoincare.homologyF2`,
  `VirtualPoincare.bettiF2`, and `VirtualPoincare.poincareF2`) by functoriality;
* plane-curve tools for vanishing ideals, Krull dimension, and Jacobian rank, showing that the
  unit circle is a closed bounded (over `ℝ`, compact) nonsingular algebraic set of dimension `1`;
* principal closed-open scissors and isomorphism lemmas for spectra of reduced finite-type
  algebras, applied to stereographic projection on the unit circle;
* the Grothendieck ring identities `[S¹] = [𝔸¹] + 1`, `[𝔸¹] = [𝔾_m] + 1`, and `[{x² = 1}] = 2`
  in `RealVariety.K k` (for any ordered field `k`, in particular `KRVar`);
* the virtual Poincaré polynomial values over `ℝ` (`β(1) = 1`, `β([S¹]) = 1 + u`, `β([𝔸¹]) = u`,
  `β([𝔾_m]) = u - 1`, `β([{x² = 1}]) = 2`) and their semialgebraic counterparts over a real
  closed field `R`.

## Namespace conventions

* Auxiliary plane-curve, affine-variety, and homology lemmas live in
  `MotivicMilnor.Section3.CircleValues`.
* The named hypotheses, standard variety classes, and virtual Poincaré polynomial values live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace MotivicMilnor.Section3

/-! ### Standard subsets and algebraic varieties -/

/-- The unit circle `S¹ = {(x, y) ∈ k² | x² + y² = 1}` over a field `k`. -/
def unitCircle (k : Type) [Field k] : Set (Fin 2 → k) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = 1}

/-- The two-point algebraic set `{x ∈ k¹ | x² = 1}` over a field `k`. -/
def twoPointSet (k : Type) [Field k] : Set (Fin 1 → k) :=
  {x | x 0 ^ 2 = 1}

/-- The multiplicative group `𝔾_m = Spec k[t, t⁻¹]` as a variety over a field `k`. -/
def gmVariety (k : Type) [Field k] : Variety.Object k :=
  AlgebraicSets.specVarietyOfAlgebra (Localization.Away (Polynomial.X : Polynomial k))

/-- The class `[S¹]` of the real unit circle in `KRVar`. -/
def unitCircleClass : KRVar :=
  VirtualPoincare.algebraicSetClass (unitCircle ℝ)

/-- The class `[𝔸¹]` of the real affine line in `KRVar`. -/
def affineLineClass : KRVar :=
  RealVariety.cls (Variety.RealPointComparison.affineSpace ℝ 1)

/-- The class `[𝔾_m]` of the real multiplicative group in `KRVar`. -/
def gmClass : KRVar :=
  RealVariety.cls (gmVariety ℝ)

/-- The class `[{x² = 1}]` of the two-point set `{x² = 1}` in `KRVar`. -/
def twoPointClass : KRVar :=
  VirtualPoincare.algebraicSetClass (twoPointSet ℝ)

/-! ### Auxiliary lemmas (`MotivicMilnor.Section3.CircleValues`) -/

namespace CircleValues

open AlgebraicSets MvPolynomial

/-! #### Homeomorphism invariance of real singular homology -/

/-- A homeomorphism between subsets of Euclidean spaces induces an isomorphism on mod-two
singular homology in every degree, by functoriality of `AlgebraicTopology.singularHomologyFunctor`. -/
def realHomologyF2IsoOfHomeomorph {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (e : V ≃ₜ W) (i : ℕ) :
    VirtualPoincare.homologyF2 V i ≅ VirtualPoincare.homologyF2 W i :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) i).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso (TopCat.isoOfHomeo e)

/-- Homeomorphic subsets of Euclidean spaces have the same mod-two singular Betti numbers. -/
theorem realBettiF2_eq_of_homeomorph {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (e : V ≃ₜ W) (i : ℕ) :
    VirtualPoincare.bettiF2 V i = VirtualPoincare.bettiF2 W i :=
  (realHomologyF2IsoOfHomeomorph e i).toLinearEquiv.finrank_eq

/-- Homeomorphic subsets of the same ambient Euclidean space have the same truncated mod-two
Poincaré polynomial. -/
theorem realPoincareF2_eq_of_homeomorph {n : ℕ} {V W : Set (Fin n → ℝ)} (e : V ≃ₜ W) :
    VirtualPoincare.poincareF2 V = VirtualPoincare.poincareF2 W := by
  unfold VirtualPoincare.poincareF2
  apply Finset.sum_congr rfl
  intro i _
  rw [realBettiF2_eq_of_homeomorph e i]

/-! #### Polynomial equivalences and plane-curve algebra -/

/-- The `k`-algebra isomorphism `k[X₀] ≃ₐ[k] k[X]`. -/
def mvPolyFin1Equiv (k : Type) [Field k] :
    MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
  MvPolynomial.uniqueAlgEquiv k (Fin 1)

@[simp]
theorem mvPolyFin1Equiv_X0 (k : Type) [Field k] :
    mvPolyFin1Equiv k (MvPolynomial.X 0) = Polynomial.X := by
  simp [mvPolyFin1Equiv]

@[simp]
theorem mvPolyFin1Equiv_C (k : Type) [Field k] (c : k) :
    mvPolyFin1Equiv k (MvPolynomial.C c) = Polynomial.C c := by
  simp [mvPolyFin1Equiv]

/-- Evaluating `p ∈ k[X₀]` at `x : Fin 1 → k` agrees with univariate evaluation of
`mvPolyFin1Equiv k p` at `x 0`. -/
theorem eval_eq_eval_mvPolyFin1Equiv {k : Type} [Field k]
    (p : MvPolynomial (Fin 1) k) (x : Fin 1 → k) :
    MvPolynomial.eval x p = (mvPolyFin1Equiv k p).eval (x 0) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    simp [map_mul, hp]

/-- The `k`-algebra isomorphism `k[X₀, X₁] ≃ₐ[k] (k[X])[Y]` sending `X₀ ↦ C X` and `X₁ ↦ Y`. -/
def mvPolyFin2Equiv (k : Type) [Field k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv k 1)).trans
    (Polynomial.mapAlgEquiv (mvPolyFin1Equiv k))

@[simp]
theorem mvPolyFin2Equiv_X0 (k : Type) [Field k] :
    mvPolyFin2Equiv k (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp only [mvPolyFin2Equiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.swap_apply_left]
  have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  rw [h1, MvPolynomial.finSuccEquiv_X_succ]
  change Polynomial.map (mvPolyFin1Equiv k).toRingHom (Polynomial.C (MvPolynomial.X 0)) = _
  rw [Polynomial.map_C]
  exact congrArg Polynomial.C (mvPolyFin1Equiv_X0 k)

@[simp]
theorem mvPolyFin2Equiv_X1 (k : Type) [Field k] :
    mvPolyFin2Equiv k (MvPolynomial.X 1) = Polynomial.X := by
  simp only [mvPolyFin2Equiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]
  change Polynomial.map (mvPolyFin1Equiv k).toRingHom Polynomial.X = Polynomial.X
  exact Polynomial.map_X _

@[simp]
theorem mvPolyFin2Equiv_C (k : Type) [Field k] (c : k) :
    mvPolyFin2Equiv k (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

/-- Evaluating `p ∈ k[X₀, X₁]` at `(x, y)` agrees with nested univariate evaluation of
`mvPolyFin2Equiv k p` at `x` then `y`. -/
theorem eval_eq_eval_mvPolyFin2Equiv {k : Type} [Field k]
    (p : MvPolynomial (Fin 2) k) (x : Fin 2 → k) :
    MvPolynomial.eval x p =
      ((mvPolyFin2Equiv k p).map (Polynomial.evalRingHom (x 0))).eval (x 1) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [map_mul, hp]
    · simp [map_mul, hp]

/-- Evaluating `mvPolyFin2Equiv k` on a polynomial in `X₀` yields a constant polynomial in `Y`. -/
theorem mvPolyFin2Equiv_aeval_X0 {k : Type} [Field k] (q : Polynomial k) :
    mvPolyFin2Equiv k (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) q) =
      Polynomial.C q := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, mvPolyFin2Equiv_X0,
      MvPolynomial.algebraMap_eq, mvPolyFin2Equiv_C,
      ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

/-- If `p ∈ k[X₀, X₁]` is monic of positive degree in `X₁` over `k[X₀]`, then the quotient
`k[X₀, X₁] / (p)` is a finite integral extension of `k[X₀]` and therefore has Krull dimension `1`. -/
theorem ringKrullDim_quotient_monic_fin2 {k : Type} [Field k]
    (p : MvPolynomial (Fin 2) k)
    (hmonic : (mvPolyFin2Equiv k p).Monic)
    (hdeg : 0 < (mvPolyFin2Equiv k p).natDegree) :
    ringKrullDim (MvPolynomial (Fin 2) k ⧸ Ideal.span {p}) = (1 : ℕ) := by
  let P : Polynomial (Polynomial k) := mvPolyFin2Equiv k p
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {p}
  let ι0 : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X 0)
  let ι : Polynomial k →+* (MvPolynomial (Fin 2) k ⧸ I) :=
    (Ideal.Quotient.mk I).comp ι0.toRingHom
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : ι0 a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    have hmul : Polynomial.C a = P * mvPolyFin2Equiv k r := by
      have h1 := congrArg (mvPolyFin2Equiv k) hr
      rw [map_mul] at h1
      have h2 : mvPolyFin2Equiv k (ι0 a) = Polynomial.C a := mvPolyFin2Equiv_aeval_X0 a
      exact h2.symm.trans h1
    by_contra ha0
    have hr0 : mvPolyFin2Equiv k r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact ha0 (Polynomial.C_eq_zero.mp hmul)
    have hd1 : (Polynomial.C a).natDegree = 0 := Polynomial.natDegree_C a
    have hd2 : (P * mvPolyFin2Equiv k r).natDegree =
        P.natDegree + (mvPolyFin2Equiv k r).natDegree := hmonic.natDegree_mul' hr0
    rw [hmul, hd2] at hd1
    have hPdeg : 0 < P.natDegree := hdeg
    omega
  have hint : ι.IsIntegral := by
    intro z
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hY : RingHom.IsIntegralElem ι (Ideal.Quotient.mk I (MvPolynomial.X 1)) := by
      refine ⟨P, hmonic, ?_⟩
      have heval : ∀ G : Polynomial (Polynomial k),
          Polynomial.eval₂ ι (Ideal.Quotient.mk I (MvPolynomial.X 1)) G =
            Ideal.Quotient.mk I ((mvPolyFin2Equiv k).symm G) := by
        intro G
        induction G using Polynomial.induction_on' with
        | add f g hf hg => simp [Polynomial.eval₂_add, map_add, hf, hg]
        | monomial n a =>
          rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            map_mul, map_pow, map_mul, map_pow]
          have hCa : (mvPolyFin2Equiv k).symm (Polynomial.C a) = ι0 a := by
            apply (mvPolyFin2Equiv k).injective
            rw [AlgEquiv.apply_symm_apply]
            exact (mvPolyFin2Equiv_aeval_X0 a).symm
          have hX : (mvPolyFin2Equiv k).symm Polynomial.X = MvPolynomial.X 1 := by
            apply (mvPolyFin2Equiv k).injective
            rw [AlgEquiv.apply_symm_apply, mvPolyFin2Equiv_X1]
          rw [hCa, hX]
          rfl
      rw [heval P, AlgEquiv.symm_apply_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hX0 : ∀ a : Polynomial k, RingHom.IsIntegralElem ι (Ideal.Quotient.mk I (ι0 a)) := fun a =>
      ⟨Polynomial.X - Polynomial.C a, Polynomial.monic_X_sub_C a, by simp [ι]⟩
    have hYpow : ∀ n : ℕ, RingHom.IsIntegralElem ι ((Ideal.Quotient.mk I (MvPolynomial.X 1)) ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        exact ⟨Polynomial.X - 1, Polynomial.monic_X_sub_C 1, by simp⟩
      | succ n ih =>
        rw [pow_succ]
        exact RingHom.IsIntegralElem.mul ι ih hY
    have hgen : ∀ G : Polynomial (Polynomial k),
        RingHom.IsIntegralElem ι (Ideal.Quotient.mk I ((mvPolyFin2Equiv k).symm G)) := by
      intro G
      induction G using Polynomial.induction_on' with
      | add f g hf hg =>
        rw [map_add, map_add]
        exact RingHom.IsIntegralElem.add ι hf hg
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hCa : (mvPolyFin2Equiv k).symm (Polynomial.C a) = ι0 a := by
          apply (mvPolyFin2Equiv k).injective
          rw [AlgEquiv.apply_symm_apply]
          exact (mvPolyFin2Equiv_aeval_X0 a).symm
        have hX : (mvPolyFin2Equiv k).symm Polynomial.X = MvPolynomial.X 1 := by
          apply (mvPolyFin2Equiv k).injective
          rw [AlgEquiv.apply_symm_apply, mvPolyFin2Equiv_X1]
        rw [hCa, hX]
        exact RingHom.IsIntegralElem.mul ι (hX0 a) (hYpow n)
    simpa only [AlgEquiv.symm_apply_apply] using hgen (mvPolyFin2Equiv k F)
  have hdim : ringKrullDim (Polynomial k) = ringKrullDim (MvPolynomial (Fin 2) k ⧸ I) := by
    convert hint.ringKrullDim_eq_of_injective hinj
  rw [← hdim]
  have hpol : ringKrullDim (Polynomial k) = ringKrullDim (MvPolynomial (Fin 1) k) :=
    ringKrullDim_eq_of_ringEquiv (mvPolyFin1Equiv k).symm.toRingEquiv
  rw [hpol]
  simp

/-- If `V ⊆ k²` is contained in the zero locus of `X₁² + q(X₀)` and has pairs `(x, ±y)` with
`y ≠ 0` over infinitely many values of `x`, then `I(V) = (X₁² + q(X₀))` (for any field `k` of
characteristic zero). -/
theorem vanishingIdeal_eq_span_of_monic_quadratic {k : Type} [Field k] [CharZero k]
    (V : Set (Fin 2 → k)) (q : Polynomial k)
    (hsub : ∀ x ∈ V, x 1 ^ 2 + q.eval (x 0) = 0)
    (hinf : {a : k | ∃ y : k, y ≠ 0 ∧ ![a, y] ∈ V ∧ ![a, -y] ∈ V}.Infinite) :
    vanishingIdeal V =
      Ideal.span {MvPolynomial.X 1 ^ 2 + Polynomial.aeval (MvPolynomial.X 0) q} := by
  let p : MvPolynomial (Fin 2) k := MvPolynomial.X 1 ^ 2 + Polynomial.aeval (MvPolynomial.X 0) q
  have hp_img : mvPolyFin2Equiv k p = Polynomial.X ^ 2 + Polynomial.C q := by
    simp only [p, map_add, map_pow, mvPolyFin2Equiv_X1, mvPolyFin2Equiv_aeval_X0]
  have hp_monic : (mvPolyFin2Equiv k p).Monic := by
    rw [hp_img]
    have hdegC : (Polynomial.C q).degree < (Polynomial.X ^ 2 : Polynomial (Polynomial k)).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact (Polynomial.monic_X_pow 2).add_of_left hdegC
  have hp_deg : (mvPolyFin2Equiv k p).natDegree = 2 := by
    rw [hp_img]
    have hdegC : (Polynomial.C q).natDegree < (Polynomial.X ^ 2 : Polynomial (Polynomial k)).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      decide
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdegC, Polynomial.natDegree_X_pow]
  have hp_mem : p ∈ vanishingIdeal V := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.aeval_eq_eval, eval_eq_eval_mvPolyFin2Equiv, hp_img]
    simpa [Polynomial.map_add, Polynomial.map_pow] using hsub x hx
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_span_singleton]
    let F := mvPolyFin2Equiv k f
    let P := mvPolyFin2Equiv k p
    let Q := F /ₘ P
    let R := F %ₘ P
    have hdiv : R + P * Q = F := Polynomial.modByMonic_add_div F P
    have hRdeg : R.natDegree < 2 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hlt := Polynomial.degree_modByMonic_lt F hp_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hp_monic.ne_zero,
          hp_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    let a : Polynomial k := R.coeff 0
    let b : Polynomial k := R.coeff 1
    have hR_eq : R = Polynomial.C a + Polynomial.C b * Polynomial.X := by
      ext i
      rcases i with _ | _ | i
      · simp [a, b]
      · simp [a, b]
      · have hi : R.natDegree < i + 2 := lt_of_lt_of_le hRdeg (by omega)
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
    have hR_zero_on : ∀ x ∈ V, a.eval (x 0) + b.eval (x 0) * x 1 = 0 := by
      intro x hx
      have hf0 : MvPolynomial.eval x f = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hf x hx
      have hp0 : MvPolynomial.eval x p = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hp_mem x hx
      rw [eval_eq_eval_mvPolyFin2Equiv] at hf0 hp0
      have hR0 : (R.map (Polynomial.evalRingHom (x 0))).eval (x 1) = 0 := by
        have := congrArg (fun G : Polynomial (Polynomial k) =>
          (G.map (Polynomial.evalRingHom (x 0))).eval (x 1)) hdiv
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul] at this
        change _ + ((mvPolyFin2Equiv k p).map (Polynomial.evalRingHom (x 0))).eval (x 1) * _ =
          ((mvPolyFin2Equiv k f).map (Polynomial.evalRingHom (x 0))).eval (x 1) at this
        rw [hp0, hf0, zero_mul, add_zero] at this
        exact this
      rw [hR_eq] at hR0
      simpa using hR0
    have ha_roots : ∀ t ∈ {t : k | ∃ y : k, y ≠ 0 ∧ ![t, y] ∈ V ∧ ![t, -y] ∈ V}, a.IsRoot t := by
      rintro t ⟨y, hy0, hpos, hneg⟩
      have h1 := hR_zero_on ![t, y] hpos
      have h2 := hR_zero_on ![t, -y] hneg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h2a : (2 : k) * a.eval t = 0 := by linear_combination h1 + h2
      have h2ne : (2 : k) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h2a).resolve_left h2ne
    have hb_roots : ∀ t ∈ {t : k | ∃ y : k, y ≠ 0 ∧ ![t, y] ∈ V ∧ ![t, -y] ∈ V}, b.IsRoot t := by
      rintro t ⟨y, hy0, hpos, hneg⟩
      have h1 := hR_zero_on ![t, y] hpos
      have h2 := hR_zero_on ![t, -y] hneg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h2by : (2 : k) * b.eval t * y = 0 := by linear_combination h1 - h2
      have h2ne : (2 : k) ≠ 0 := by norm_num
      have h2b : (2 : k) * b.eval t = 0 := (mul_eq_zero.mp h2by).resolve_right hy0
      exact (mul_eq_zero.mp h2b).resolve_left h2ne
    have ha0 : a = 0 := by
      by_contra hne
      exact hinf ((Finset.finite_toSet a.roots.toFinset).subset (fun t ht => by
        rw [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hne).mpr (ha_roots t ht)))
    have hb0 : b = 0 := by
      by_contra hne
      exact hinf ((Finset.finite_toSet b.roots.toFinset).subset (fun t ht => by
        rw [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hne).mpr (hb_roots t ht)))
    have hR0 : R = 0 := by rw [hR_eq, ha0, hb0]; simp
    rw [hR0, zero_add] at hdiv
    refine ⟨(mvPolyFin2Equiv k).symm Q, ?_⟩
    apply (mvPolyFin2Equiv k).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hdiv.symm
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)

/-- At a point of a hypersurface with principal vanishing ideal `I(V) = (p)` and nonvanishing
gradient `∇p(x) ≠ 0`, the Jacobian rank is `1`. -/
theorem jacobianRank_eq_one_of_principal {k : Type} [Field k] {n : ℕ}
    {V : Set (Fin n → k)} {p : MvPolynomial (Fin n) k}
    (hI : vanishingIdeal V = Ideal.span {p}) {x : Fin n → k} (hx : x ∈ V)
    (hgrad : AlgebraicSets.gradient p x ≠ 0) :
    AlgebraicSets.jacobianRank V x = 1 := by
  have hp_mem : p ∈ vanishingIdeal V := by
    rw [hI]
    exact Ideal.subset_span rfl
  have hp0 : MvPolynomial.eval x p = 0 := by
    simpa [MvPolynomial.aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hp_mem x hx
  have hspan : Submodule.span k ((fun q => AlgebraicSets.gradient q x) ''
      (vanishingIdeal V : Set (MvPolynomial (Fin n) k))) =
      Submodule.span k {AlgebraicSets.gradient p x} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      rw [hI] at hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      have hgr : AlgebraicSets.gradient (p * r) x =
          MvPolynomial.eval x r • AlgebraicSets.gradient p x := by
        ext j
        simp [AlgebraicSets.gradient, hp0]
      change AlgebraicSets.gradient (p * r) x ∈ _
      rw [hgr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨p, hp_mem, rfl⟩
  rw [AlgebraicSets.jacobianRank, hspan]
  exact finrank_span_singleton hgrad

/-! #### Geometry of the unit circle `S¹` over any ordered field -/

/-- The defining polynomial `X₀² + X₁² - 1` of the unit circle. -/
def unitCirclePoly (k : Type) [Field k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1

theorem unitCircle_eq_zeroLocus (k : Type) [Field k] :
    unitCircle k = MvPolynomial.zeroLocus k (Ideal.span {unitCirclePoly k}) := by
  ext x
  simp [unitCircle, unitCirclePoly, MvPolynomial.zeroLocus_span, sub_eq_zero]

/-- The unit circle is an algebraic set over any field `k`. -/
theorem unitCircle_isAlgebraicSet (k : Type) [Field k] :
    AlgebraicSets.IsAlgebraicSet (unitCircle k) := by
  rw [AlgebraicSets.IsAlgebraicSet]
  have h := unitCircle_eq_zeroLocus k
  apply le_antisymm
  · rw [h]
    exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus _)
  · exact MvPolynomial.zeroLocus_vanishingIdeal_le _

/-- Over any ordered field `k`, the vanishing ideal of the unit circle is generated by
`X₀² + X₁² - 1`. -/
theorem vanishingIdeal_unitCircle (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] :
    vanishingIdeal (unitCircle k) = Ideal.span {unitCirclePoly k} := by
  let q : Polynomial k := Polynomial.X ^ 2 - 1
  have hpoly : unitCirclePoly k =
      MvPolynomial.X 1 ^ 2 + Polynomial.aeval (MvPolynomial.X 0) q := by
    simp only [unitCirclePoly, q, map_sub, map_pow, map_one, Polynomial.aeval_X]
    ring
  rw [hpoly]
  refine vanishingIdeal_eq_span_of_monic_quadratic (unitCircle k) q ?_ ?_
  · intro x hx
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
    linear_combination hx'
  · let f : ℕ → k := fun n =>
      let t : k := (n : k) + 1
      (1 - t ^ 2) / (1 + t ^ 2)
    have hf_inj : Function.Injective f := by
      intro m n hmn
      dsimp only [f] at hmn
      have hm_pos : (0 : k) < (m : k) + 1 := by positivity
      have hn_pos : (0 : k) < (n : k) + 1 := by positivity
      have hdm : (0 : k) < 1 + ((m : k) + 1) ^ 2 := by positivity
      have hdn : (0 : k) < 1 + ((n : k) + 1) ^ 2 := by positivity
      have hcross : (1 - ((m : k) + 1) ^ 2) * (1 + ((n : k) + 1) ^ 2) =
          (1 - ((n : k) + 1) ^ 2) * (1 + ((m : k) + 1) ^ 2) :=
        (div_eq_div_iff hdm.ne' hdn.ne').mp hmn
      have hsq : ((m : k) + 1) ^ 2 = ((n : k) + 1) ^ 2 := by linarith
      have heq : (m : k) + 1 = (n : k) + 1 := by nlinarith
      exact Nat.cast_injective (by linarith : (m : k) = (n : k))
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    let t : k := (n : k) + 1
    have ht_pos : (0 : k) < t := by positivity
    have hd_pos : (0 : k) < 1 + t ^ 2 := by positivity
    refine ⟨2 * t / (1 + t ^ 2), by positivity, ?_, ?_⟩
    · change ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1
      have hdne : 1 + t ^ 2 ≠ 0 := hd_pos.ne'
      field_simp [hdne]
      ring
    · change ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (-(2 * t / (1 + t ^ 2))) ^ 2 = 1
      have hdne : 1 + t ^ 2 ≠ 0 := hd_pos.ne'
      field_simp [hdne]
      ring

/-- Over any ordered field `k`, the unit circle is coordinate-bounded (with bound `1`). -/
theorem unitCircle_isCoordinateBounded (k : Type) [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] :
    AlgebraicSets.IsCoordinateBounded (unitCircle k) := by
  refine ⟨1, zero_le_one, fun x hx j => ?_⟩
  have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
  have hsq : x j ^ 2 ≤ 1 := by
    fin_cases j
    · change x 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (x 1)]
    · change x 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (x 0)]
  rw [abs_le]
  constructor <;> nlinarith

/-- Over any ordered field `k` with the order topology, the unit circle is a closed bounded
nonsingular algebraic set of dimension `1`. -/
theorem unitCircle_isClosedBoundedNonsingular (k : Type) [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] :
    AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet (unitCircle k) where
  algebraic := unitCircle_isAlgebraicSet k
  isClosed := (unitCircle_isAlgebraicSet k).isClosed
  isBounded := unitCircle_isCoordinateBounded k
  pureDim := by
    refine ⟨1, ?_, ?_⟩
    · rw [AlgebraicSets.dim]
      have hI := vanishingIdeal_unitCircle k
      let e := Ideal.quotientEquivAlgOfEq k hI
      rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
      have himg : mvPolyFin2Equiv k (unitCirclePoly k) =
          Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 - 1) := by
        simp only [unitCirclePoly, map_sub, map_add, map_pow, map_one, mvPolyFin2Equiv_X0,
          mvPolyFin2Equiv_X1]
        ring
      refine ringKrullDim_quotient_monic_fin2 (unitCirclePoly k) ?_ ?_
      · rw [himg]
        have hlt : (Polynomial.C (Polynomial.X ^ 2 - 1 : Polynomial k)).degree <
            (Polynomial.X ^ 2 : Polynomial (Polynomial k)).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
        exact (Polynomial.monic_X_pow 2).add_of_left hlt
      · rw [himg]
        have hlt : (Polynomial.C (Polynomial.X ^ 2 - 1 : Polynomial k)).natDegree <
            (Polynomial.X ^ 2 : Polynomial (Polynomial k)).natDegree := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          decide
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        omega
    · intro x hx
      have hgrad : AlgebraicSets.gradient (unitCirclePoly k) x ≠ 0 := by
        intro h0
        have h00 := congrFun h0 0
        have h01 := congrFun h0 1
        simp only [AlgebraicSets.gradient, unitCirclePoly, Pi.zero_apply, map_sub, map_add,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_one,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01
        norm_num at h00 h01
        have hx0 : x 0 = 0 := by linarith
        have hx1 : x 1 = 0 := by linarith
        have hx1' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
        rw [hx0, hx1] at hx1'
        norm_num at hx1'
      rw [jacobianRank_eq_one_of_principal (vanishingIdeal_unitCircle k) hx hgrad]

/-- Over `ℝ`, the unit circle is a compact nonsingular real algebraic set. -/
theorem unitCircle_isCompactNonsingular_real :
    VirtualPoincare.IsCompactNonsingularAlgebraicSet (unitCircle ℝ) :=
  (AlgebraicSets.isClosedBoundedNonsingularAlgebraicSet_real_iff (unitCircle ℝ)).mp
    (unitCircle_isClosedBoundedNonsingular ℝ)

/-! #### Affine variety isomorphisms and principal closed-open scissors -/

/-- A `k`-algebra isomorphism `B ≃ₐ[k] C` induces an isomorphism of affine varieties
`Spec C ≅ Spec B` over `Spec k`. -/
def specVarietyIsoOfAlgEquiv {k : Type} [Field k] {B C : Type}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    [CommRing C] [Algebra k C] [Algebra.FiniteType k C] [IsReduced C]
    (e : B ≃ₐ[k] C) :
    Variety.Iso (specVarietyOfAlgebra (k := k) C) (specVarietyOfAlgebra (k := k) B) where
  iso := Scheme.Spec.mapIso
    (Variety.AffineRealDescent.ringEquivToCommRingCatIso e.toRingEquiv).op
  overBase := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k B)) =
      Spec.map (CommRingCat.ofHom (algebraMap k C))
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact e.commutes x

/-- Isomorphic reduced finite-type `k`-algebras define the same class in `RealVariety.K k`. -/
theorem cls_specVariety_of_algEquiv {k : Type} [Field k] {B C : Type}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    [CommRing C] [Algebra k C] [Algebra.FiniteType k C] [IsReduced C]
    (e : B ≃ₐ[k] C) :
    RealVariety.cls (specVarietyOfAlgebra (k := k) B) =
      RealVariety.cls (specVarietyOfAlgebra (k := k) C) :=
  (RealVariety.cls_iso (specVarietyIsoOfAlgEquiv e)).symm

/-- Principal closed-open decomposition of `Spec B`: if `I ⊆ B` is a radical ideal with the same
zero locus in `Spec B` as a single element `f : B`, then `Spec (B / I)` and `Spec (B_f)` form a
`ClosedOpen` decomposition of `Spec B`. -/
theorem closedOpen_specVariety_principal {k : Type} [Field k] {B : Type}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (f : B) (I : Ideal B) [IsReduced (B ⧸ I)]
    (hI : ∀ p : PrimeSpectrum B, I ≤ p.asIdeal ↔ f ∈ p.asIdeal) :
    letI : Algebra.FiniteType k (B ⧸ I) :=
      Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    Variety.ClosedOpen
      (specVarietyOfAlgebra (k := k) B)
      (specVarietyOfAlgebra (k := k) (B ⧸ I))
      (specVarietyOfAlgebra (k := k) (Localization.Away f)) := by
  have : Algebra.FiniteType k (B ⧸ I) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  let i : Variety.Morphism (specVarietyOfAlgebra (k := k) (B ⧸ I))
      (specVarietyOfAlgebra (k := k) B) :=
    { hom := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      overBase := by
        change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k B)) =
          Spec.map (CommRingCat.ofHom (algebraMap k (B ⧸ I)))
        rw [← Spec.map_comp]
        rfl }
  let j : Variety.Morphism (specVarietyOfAlgebra (k := k) (Localization.Away f))
      (specVarietyOfAlgebra (k := k) B) :=
    { hom := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f)))
      overBase := by
        change Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k B)) =
          Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))
        rw [← Spec.map_comp]
        rfl }
  refine ⟨i, j, ?_, ?_, ?_⟩
  · exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  · change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f))))
    infer_instance
  · ext p
    change (p : PrimeSpectrum B) ∈ Set.range j.hom ↔ (p : PrimeSpectrum B) ∈ (Set.range i.hom)ᶜ
    have hrj : Set.range j.hom = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum B)) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
    have hri : (p : PrimeSpectrum B) ∈ Set.range i.hom ↔ I ≤ (p : PrimeSpectrum B).asIdeal := by
      constructor
      · rintro ⟨q, hq⟩ b hb
        have hq' : (PrimeSpectrum.comap (Ideal.Quotient.mk I) q) = (p : PrimeSpectrum B) := hq
        rw [← hq']
        change Ideal.Quotient.mk I b ∈ q.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
        exact q.asIdeal.zero_mem
      · intro hle
        have hpPrime : (p : PrimeSpectrum B).asIdeal.IsPrime := (p : PrimeSpectrum B).isPrime
        have hmapPrime : (Ideal.map (Ideal.Quotient.mk I) (p : PrimeSpectrum B).asIdeal).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa)
        refine ⟨⟨Ideal.map (Ideal.Quotient.mk I) (p : PrimeSpectrum B).asIdeal, hmapPrime⟩, ?_⟩
        apply PrimeSpectrum.ext
        ext b
        change Ideal.Quotient.mk I b ∈
            Ideal.map (Ideal.Quotient.mk I) (p : PrimeSpectrum B).asIdeal ↔
          b ∈ (p : PrimeSpectrum B).asIdeal
        constructor
        · intro hb
          have hmem : b ∈ Ideal.comap (Ideal.Quotient.mk I)
              (Ideal.map (Ideal.Quotient.mk I) (p : PrimeSpectrum B).asIdeal) := hb
          rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
            at hmem
          have hker : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := by
            ext x
            simp [Ideal.Quotient.eq_zero_iff_mem]
          rw [hker] at hmem
          exact (sup_eq_left.mpr hle) ▸ hmem
        · intro hb
          exact Ideal.mem_map_of_mem _ hb
    rw [hrj, Set.mem_compl_iff, hri, hI p]
    rfl

/-- Scissor identity in `RealVariety.K k` associated to `closedOpen_specVariety_principal`. -/
theorem cls_specVariety_principal {k : Type} [Field k] {B : Type}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (f : B) (I : Ideal B) [IsReduced (B ⧸ I)]
    (hI : ∀ p : PrimeSpectrum B, I ≤ p.asIdeal ↔ f ∈ p.asIdeal) :
    letI : Algebra.FiniteType k (B ⧸ I) :=
      Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    RealVariety.cls (specVarietyOfAlgebra (k := k) B) =
      RealVariety.cls (specVarietyOfAlgebra (k := k) (B ⧸ I)) +
      RealVariety.cls (specVarietyOfAlgebra (k := k) (Localization.Away f)) := by
  have : Algebra.FiniteType k (B ⧸ I) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact RealVariety.cls_scissor (closedOpen_specVariety_principal f I hI)

/-- `Spec k` as `specVarietyOfAlgebra k` has class `1` in `RealVariety.K k`. -/
theorem cls_specVariety_self (k : Type) [Field k] :
    RealVariety.cls (specVarietyOfAlgebra (k := k) k) = 1 := by
  have hiso : IsIso (specVarietyOfAlgebra (k := k) k).toBase := by
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [Variety.Basic.specMap_algebraMap_self]
    infer_instance
  exact RealVariety.cls_unit (specVarietyOfAlgebra (k := k) k)

/-- The class of any singleton `{a} ⊆ k^n` in `RealVariety.K k` is `1`. -/
theorem algebraicSetClass_singleton {k : Type} [Field k] {n : ℕ} (a : Fin n → k) :
    AlgebraicSets.algebraicSetClass ({a} : Set (Fin n → k)) = 1 := by
  have hker : RingHom.ker (MvPolynomial.aeval (R := k) a).toRingHom =
      vanishingIdeal ({a} : Set (Fin n → k)) := by
    ext p
    simp [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := k) a) := fun c =>
    ⟨MvPolynomial.C c, MvPolynomial.aeval_C a c⟩
  let e : coordinateRing ({a} : Set (Fin n → k)) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  exact (cls_specVariety_of_algEquiv e).trans (cls_specVariety_self k)

/-- `Variety.RealPointComparison.affineSpace k 1` is isomorphic to `specVarietyOfAlgebra (Polynomial k)`. -/
theorem cls_affineSpace_one_eq_polynomial (k : Type) [Field k] :
    RealVariety.cls (Variety.RealPointComparison.affineSpace k 1) =
      RealVariety.cls (specVarietyOfAlgebra (k := k) (Polynomial k)) := by
  have hdef : Variety.RealPointComparison.affineSpace k 1 =
      specVarietyOfAlgebra (k := k) (MvPolynomial (Fin 1) k) := rfl
  rw [hdef]
  exact cls_specVariety_of_algEquiv (mvPolyFin1Equiv k)

/-- The algebraic set `Set.univ ⊆ k¹` has the same class in `RealVariety.K k` as
`Variety.RealPointComparison.affineSpace k 1` (for any infinite field `k`). -/
theorem algebraicSetClass_univ_fin1 (k : Type) [Field k] [Infinite k] :
    AlgebraicSets.algebraicSetClass (Set.univ : Set (Fin 1 → k)) =
      RealVariety.cls (Variety.RealPointComparison.affineSpace k 1) := by
  have hbot : vanishingIdeal (Set.univ : Set (Fin 1 → k)) = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    have h0 : ∀ t : k, (mvPolyFin1Equiv k p).eval t = 0 := fun t => by
      have hpt := MvPolynomial.mem_vanishingIdeal_iff.mp hp (fun _ => t) (Set.mem_univ _)
      rw [MvPolynomial.aeval_eq_eval, eval_eq_eval_mvPolyFin1Equiv] at hpt
      exact hpt
    have hpol0 : mvPolyFin1Equiv k p = 0 := Polynomial.funext fun t => by simp [h0 t]
    exact (mvPolyFin1Equiv k).injective (hpol0.trans (map_zero _).symm)
  let e : coordinateRing (Set.univ : Set (Fin 1 → k)) ≃ₐ[k] MvPolynomial (Fin 1) k :=
    AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ _ (AlgHom.id k _) (fun p hp => by rw [hbot] at hp; exact hp))
      (Ideal.Quotient.mkₐ k _)
      (AlgHom.ext fun p => rfl)
      (Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ => rfl))
  exact cls_specVariety_of_algEquiv e

/-! #### Class identities in `RealVariety.K k` over any ordered field `k` -/

/-- `[𝔸¹_k] = [𝔾_m,k] + 1` in `RealVariety.K k`. -/
theorem cls_affineLine_eq_gm_add_one (k : Type) [Field k] :
    RealVariety.cls (Variety.RealPointComparison.affineSpace k 1) =
      RealVariety.cls (gmVariety k) + 1 := by
  rw [cls_affineSpace_one_eq_polynomial k]
  let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  have hker : RingHom.ker (Polynomial.aeval (R := k) (0 : k)).toRingHom = I := by
    ext p
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id,
      ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot, Ideal.mem_span_singleton]
    simp
  have hsurj : Function.Surjective (Polynomial.aeval (R := k) (0 : k)) := fun c =>
    ⟨Polynomial.C c, Polynomial.aeval_C 0 c⟩
  let e0 : (Polynomial k ⧸ I) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have : IsReduced (Polynomial k ⧸ I) :=
    isReduced_of_injective e0.toRingHom e0.injective
  have hsc := cls_specVariety_principal (k := k) (B := Polynomial k) Polynomial.X I
    (fun p => by simp [I])
  have hgm : RealVariety.cls (specVarietyOfAlgebra (k := k)
      (Localization.Away (Polynomial.X : Polynomial k))) = RealVariety.cls (gmVariety k) := rfl
  rw [hsc, cls_specVariety_of_algEquiv e0, cls_specVariety_self k, hgm, add_comm]

/-- `t² + 1` is irreducible over any ordered field `k`. -/
theorem irreducible_tSqAddOne (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] :
    Irreducible (Polynomial.X ^ 2 + 1 : Polynomial k) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial k).natDegree = 2 := by
      have hlt : (1 : Polynomial k).natDegree < (Polynomial.X ^ 2 : Polynomial k).natDegree := by
        simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [hdeg]
    decide
  · intro r hr
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hr
    nlinarith [sq_nonneg r]

/-- `Spec (k[t] / (t² + 1))` has no `k`-points over an ordered field `k`. -/
theorem spec_tSqAddOne_no_points (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] :
    let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ 2 + 1}
    haveI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_tSqAddOne k)
    letI : Field (Polynomial k ⧸ I) := Ideal.Quotient.field I
    letI : Algebra.FiniteType k (Polynomial k ⧸ I) :=
      Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
    IsEmpty (Variety.Point (specVarietyOfAlgebra (k := k) (Polynomial k ⧸ I))) := by
  let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ 2 + 1}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_tSqAddOne k)
  let : Field (Polynomial k ⧸ I) := Ideal.Quotient.field I
  have : Algebra.FiniteType k (Polynomial k ⧸ I) :=
    Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
  refine ⟨fun p => ?_⟩
  let φ : (Polynomial k ⧸ I) →+* k := (Spec.preimage p.val).hom
  let a : k := φ (Ideal.Quotient.mk I Polynomial.X)
  have hzero : Ideal.Quotient.mk I (Polynomial.X ^ 2 + 1 : Polynomial k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have ha : a ^ 2 + 1 = 0 := by
    have := congrArg φ hzero
    simpa only [RingHom.map_add, RingHom.map_pow, RingHom.map_one, RingHom.map_zero, a] using this
  nlinarith [sq_nonneg a]

/-- Stereographic projection isomorphism between the coordinate ring of the punctured unit circle
`(k[x, y] / (x² + y² - 1))_{x+1}` and `k[t]_{t²+1}` over any ordered field `k`. -/
def stereographicAlgEquiv (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] :
    Localization.Away
      (Ideal.Quotient.mkₐ k (Ideal.span {unitCirclePoly k}) (MvPolynomial.X 0) + 1) ≃ₐ[k]
    Localization.Away (Polynomial.X ^ 2 + 1 : Polynomial k) := by
  let B := MvPolynomial (Fin 2) k ⧸ Ideal.span {unitCirclePoly k}
  let qB : MvPolynomial (Fin 2) k →ₐ[k] B := Ideal.Quotient.mkₐ k (Ideal.span {unitCirclePoly k})
  let xB : B := qB (MvPolynomial.X 0)
  let yB : B := qB (MvPolynomial.X 1)
  let L1 := Localization.Away (xB + 1)
  let L2 := Localization.Away (Polynomial.X ^ 2 + 1 : Polynomial k)
  let t2 : L2 := algebraMap (Polynomial k) L2 Polynomial.X
  let invT2 : L2 := IsLocalization.Away.invSelf (Polynomial.X ^ 2 + 1 : Polynomial k)
  have hinvT2 : (t2 ^ 2 + 1) * invT2 = 1 := by
    have h := IsLocalization.Away.mul_invSelf (S := L2) (Polynomial.X ^ 2 + 1 : Polynomial k)
    simpa only [t2, invT2, RingHom.map_add, RingHom.map_pow, RingHom.map_one] using h
  have h2uL2 : IsUnit (2 : L2) := by
    have h2k : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr (by norm_num)
    have h2eq : (algebraMap k L2) 2 = 2 := by
      rw [show (2 : k) = 1 + 1 from one_add_one_eq_two.symm, RingHom.map_add, RingHom.map_one,
        one_add_one_eq_two]
    rw [← h2eq]
    exact h2k.map (algebraMap k L2)
  have h2uL1 : IsUnit (2 : L1) := by
    have h2k : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr (by norm_num)
    have h2eq : (algebraMap k L1) 2 = 2 := by
      rw [show (2 : k) = 1 + 1 from one_add_one_eq_two.symm, RingHom.map_add, RingHom.map_one,
        one_add_one_eq_two]
    rw [← h2eq]
    exact h2k.map (algebraMap k L1)
  let φ0 : MvPolynomial (Fin 2) k →ₐ[k] L2 :=
    MvPolynomial.aeval ![(1 - t2 ^ 2) * invT2, (2 * t2) * invT2]
  have hφ0_ker : Ideal.span {unitCirclePoly k} ≤ RingHom.ker φ0.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change φ0 (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = 0
    simp only [φ0, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : ((1 - t2 ^ 2) * invT2) ^ 2 + (2 * t2 * invT2) ^ 2 =
        ((t2 ^ 2 + 1) * invT2) ^ 2 := by ring
    rw [h1, hinvT2, one_pow, sub_self]
  let φB : B →ₐ[k] L2 := Ideal.Quotient.liftₐ (Ideal.span {unitCirclePoly k}) φ0
    (fun p hp => hφ0_ker hp)
  have hφB_x : φB xB = (1 - t2 ^ 2) * invT2 := by
    change φ0 (MvPolynomial.X 0) = _; simp [φ0]
  have hφB_y : φB yB = (2 * t2) * invT2 := by
    change φ0 (MvPolynomial.X 1) = _; simp [φ0]
  have hφB_unit : IsUnit (φB (xB + 1)) := by
    rw [map_add, map_one, hφB_x]
    have heq : (1 - t2 ^ 2) * invT2 + 1 = 2 * invT2 := by
      linear_combination -hinvT2
    rw [heq]
    have hinvU : IsUnit invT2 :=
      ⟨⟨invT2, t2 ^ 2 + 1, mul_comm (t2 ^ 2 + 1) invT2 ▸ hinvT2, hinvT2⟩, rfl⟩
    exact h2uL2.mul hinvU
  let φ : L1 →ₐ[k] L2 := IsLocalization.Away.liftAlgHom (xB + 1) hφB_unit
  let x1 : L1 := algebraMap B L1 xB
  let y1 : L1 := algebraMap B L1 yB
  let invX1 : L1 := IsLocalization.Away.invSelf (xB + 1)
  have hinvX1 : (x1 + 1) * invX1 = 1 := by
    have h := IsLocalization.Away.mul_invSelf (S := L1) (xB + 1)
    simpa only [x1, invX1, RingHom.map_add, RingHom.map_one] using h
  have hcircB : xB ^ 2 + yB ^ 2 = 1 := by
    have h0 : qB (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_add, map_pow, map_pow, map_one] at h0
    exact sub_eq_zero.mp h0
  have hcirc1 : x1 ^ 2 + y1 ^ 2 = 1 := by
    have h1 := congrArg (algebraMap B L1) hcircB
    simpa only [RingHom.map_add, RingHom.map_pow, RingHom.map_one, x1, y1] using h1
  let ψ0 : Polynomial k →ₐ[k] L1 := Polynomial.aeval (y1 * invX1)
  have hψ0_val : ψ0 (Polynomial.X ^ 2 + 1) = 2 * invX1 := by
    simp only [ψ0, map_add, map_pow, map_one, Polynomial.aeval_X]
    have hsq : y1 ^ 2 = 1 - x1 ^ 2 := eq_sub_of_add_eq' hcirc1
    calc (y1 * invX1) ^ 2 + 1
        = (1 - x1 ^ 2) * invX1 ^ 2 + ((x1 + 1) * invX1) ^ 2 := by
            rw [mul_pow, hsq, hinvX1, one_pow]
      _ = 2 * ((x1 + 1) * invX1) * invX1 := by ring
      _ = 2 * invX1 := by rw [hinvX1, mul_one]
  have hψ0_unit : IsUnit (ψ0 (Polynomial.X ^ 2 + 1)) := by
    rw [hψ0_val]
    have hinvU : IsUnit invX1 :=
      ⟨⟨invX1, x1 + 1, mul_comm (x1 + 1) invX1 ▸ hinvX1, hinvX1⟩, rfl⟩
    exact h2uL1.mul hinvU
  let ψ : L2 →ₐ[k] L1 := IsLocalization.Away.liftAlgHom (Polynomial.X ^ 2 + 1) hψ0_unit
  have hψt : ψ t2 = y1 * invX1 := by
    change IsLocalization.Away.liftAlgHom (Polynomial.X ^ 2 + 1) hψ0_unit
      (algebraMap (Polynomial k) L2 Polynomial.X) = _
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [ψ0]
  have hφx1 : φ x1 = (1 - t2 ^ 2) * invT2 := by
    change IsLocalization.Away.liftAlgHom (xB + 1) hφB_unit (algebraMap B L1 xB) = _
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact hφB_x
  have hφy1 : φ y1 = (2 * t2) * invT2 := by
    change IsLocalization.Away.liftAlgHom (xB + 1) hφB_unit (algebraMap B L1 yB) = _
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact hφB_y
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X ^ 2 + 1 : Polynomial k))
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change φ (ψ t2) = t2
    rw [hψt, map_mul]
    have hφx1_add : φ (x1 + 1) = 2 * invT2 := by
      rw [map_add, map_one, hφx1]
      linear_combination -hinvT2
    have hφinv : φ invX1 * (2 * invT2) = 1 := by
      rw [← hφx1_add, ← map_mul, mul_comm, hinvX1, map_one]
    rw [hφy1]
    calc (2 * t2) * invT2 * φ invX1
        = t2 * (φ invX1 * (2 * invT2)) := by ring
      _ = t2 := by rw [hφinv, mul_one]
  · apply IsLocalization.algHom_ext (Submonoid.powers (xB + 1))
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    have hψinv : ψ invT2 * (2 * invX1) = 1 := by
      have h1 : ψ (t2 ^ 2 + 1) = 2 * invX1 := by
        have h2 : ψ (algebraMap (Polynomial k) L2 (Polynomial.X ^ 2 + 1)) =
            ψ0 (Polynomial.X ^ 2 + 1) := by
          change IsLocalization.Away.liftAlgHom (Polynomial.X ^ 2 + 1) hψ0_unit _ = _
          rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          rfl
        rw [RingHom.map_add, RingHom.map_pow, RingHom.map_one] at h2
        exact h2.trans hψ0_val
      rw [← h1, ← map_mul, mul_comm, hinvT2, map_one]
    fin_cases i
    · dsimp only
      change ψ (φ x1) = x1
      rw [hφx1, map_mul, map_sub, map_one, map_pow, hψt]
      have hsq : y1 ^ 2 = 1 - x1 ^ 2 := eq_sub_of_add_eq' hcirc1
      have hnum : 1 - (y1 * invX1) ^ 2 = x1 * (2 * invX1) := by
        calc 1 - (y1 * invX1) ^ 2
            = ((x1 + 1) * invX1) ^ 2 - (1 - x1 ^ 2) * invX1 ^ 2 := by
                rw [hinvX1, one_pow, mul_pow, hsq]
          _ = x1 * (2 * ((x1 + 1) * invX1) * invX1) := by ring
          _ = x1 * (2 * invX1) := by rw [hinvX1, mul_one]
      rw [hnum]
      calc x1 * (2 * invX1) * ψ invT2
          = x1 * (ψ invT2 * (2 * invX1)) := by ring
        _ = x1 := by rw [hψinv, mul_one]
    · dsimp only
      change ψ (φ y1) = y1
      rw [hφy1, map_mul, map_mul, map_ofNat, hψt]
      calc 2 * (y1 * invX1) * ψ invT2
          = y1 * (ψ invT2 * (2 * invX1)) := by ring
        _ = y1 := by rw [hψinv, mul_one]

/-- Over any ordered field `k`, `[S¹] = [𝔸¹] + 1` in `RealVariety.K k`, by stereographic
projection from `(-1, 0)` onto `𝔸¹ \ {t² + 1 = 0}` together with `{t² + 1 = 0}(k) = ∅`. -/
theorem cls_unitCircle_eq_affineLine_add_one (k : Type) [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] :
    AlgebraicSets.algebraicSetClass (unitCircle k) =
      RealVariety.cls (Variety.RealPointComparison.affineSpace k 1) + 1 := by
  let J : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {unitCirclePoly k}
  let B := MvPolynomial (Fin 2) k ⧸ J
  have hI : vanishingIdeal (unitCircle k) = J := vanishingIdeal_unitCircle k
  let eB : coordinateRing (unitCircle k) ≃ₐ[k] B := Ideal.quotientEquivAlgOfEq k hI
  have : IsReduced B := isReduced_of_injective eB.symm.toRingHom eB.symm.injective
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin 2) k) inferInstance inferInstance
  let qB : MvPolynomial (Fin 2) k →ₐ[k] B := Ideal.Quotient.mkₐ k J
  let xB : B := qB (MvPolynomial.X 0)
  let yB : B := qB (MvPolynomial.X 1)
  let evNeg1 : B →ₐ[k] k := Ideal.Quotient.liftₐ J (MvPolynomial.aeval ![-1, 0]) (by
    intro p hp
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [unitCirclePoly])
  let M : Ideal B := RingHom.ker evNeg1.toRingHom
  have hsurjM : Function.Surjective evNeg1 := fun c => ⟨qB (MvPolynomial.C c), by
    change MvPolynomial.aeval ![-1, 0] (MvPolynomial.C c) = c; simp⟩
  let eM : (B ⧸ M) ≃ₐ[k] k := Ideal.quotientKerAlgEquivOfSurjective hsurjM
  have : IsReduced (B ⧸ M) := isReduced_of_injective eM.toRingHom eM.injective
  have hMI : ∀ p : PrimeSpectrum B, M ≤ p.asIdeal ↔ xB + 1 ∈ p.asIdeal := by
    intro p
    constructor
    · intro hle
      apply hle
      change evNeg1 (xB + 1) = 0
      rw [map_add, map_one]
      change MvPolynomial.aeval ![-1, 0] (MvPolynomial.X 0) + 1 = 0
      simp
    · intro hmem
      have hy2 : yB ^ 2 ∈ p.asIdeal := by
        have hcirc : xB ^ 2 + yB ^ 2 = 1 := by
          have h0 : qB (unitCirclePoly k) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          have h1 : xB ^ 2 + yB ^ 2 - 1 = 0 := by
            simpa only [qB, unitCirclePoly, map_sub, map_add, map_pow, map_one, xB, yB] using h0
          exact sub_eq_zero.mp h1
        have heq : yB ^ 2 = (1 - xB) * (xB + 1) := by linear_combination hcirc
        rw [heq]
        exact p.asIdeal.mul_mem_left (1 - xB) hmem
      have hy : yB ∈ p.asIdeal := p.isPrime.mem_of_pow_mem 2 hy2
      intro b hb
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hF0 : MvPolynomial.eval ![-1, 0] F = 0 := by
        change MvPolynomial.aeval ![-1, 0] F = 0 at hb
        rwa [MvPolynomial.aeval_eq_eval] at hb
      have hind : ∀ G : MvPolynomial (Fin 2) k,
          qB G - qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] G)) ∈ p.asIdeal := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C c => simp
        | add g₁ g₂ h₁ h₂ =>
          have : qB (g₁ + g₂) - qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] (g₁ + g₂))) =
              (qB g₁ - qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] g₁))) +
              (qB g₂ - qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] g₂))) := by
            simp [map_add]; ring
          rw [this]
          exact p.asIdeal.add_mem h₁ h₂
        | mul_X g i hg =>
          fin_cases i
          · change qB (g * MvPolynomial.X 0) -
                qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] (g * MvPolynomial.X 0))) ∈ p.asIdeal
            have : qB (g * MvPolynomial.X 0) -
                qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] (g * MvPolynomial.X 0))) =
              (qB g - qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] g))) * xB +
              qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] g)) * (xB + 1) := by
              simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, xB, map_neg, map_one]
              ring
            rw [this]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_right xB hg)
              (p.asIdeal.mul_mem_left _ hmem)
          · change qB (g * MvPolynomial.X 1) -
                qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] (g * MvPolynomial.X 1))) ∈ p.asIdeal
            have : qB (g * MvPolynomial.X 1) -
                qB (MvPolynomial.C (MvPolynomial.eval ![-1, 0] (g * MvPolynomial.X 1))) =
              qB g * yB := by
              simp [map_mul, yB]
            rw [this]
            exact p.asIdeal.mul_mem_left _ hy
      have hspan := hind F
      rw [hF0, map_zero, map_zero, sub_zero] at hspan
      exact hspan
  have hcirc_sc := cls_specVariety_principal (k := k) (B := B) (xB + 1) M hMI
  let I2 : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ 2 + 1}
  have : I2.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_tSqAddOne k)
  let : Field (Polynomial k ⧸ I2) := Ideal.Quotient.field I2
  have : Algebra.FiniteType k (Polynomial k ⧸ I2) :=
    Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
  have : Algebra.FiniteType k (B ⧸ M) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hline_sc := cls_specVariety_principal (k := k) (B := Polynomial k)
    (Polynomial.X ^ 2 + 1) I2 (fun p => by simp [I2])
  have hno_pt : RealVariety.cls (specVarietyOfAlgebra (k := k) (Polynomial k ⧸ I2)) = 0 :=
    RealVariety.cls_eq_zero_of_isEmpty_point _ (spec_tSqAddOne_no_points k)
  calc AlgebraicSets.algebraicSetClass (unitCircle k)
      = RealVariety.cls (specVarietyOfAlgebra (k := k) B) := cls_specVariety_of_algEquiv eB
    _ = RealVariety.cls (specVarietyOfAlgebra (k := k) (B ⧸ M)) +
          RealVariety.cls (specVarietyOfAlgebra (k := k) (Localization.Away (xB + 1))) := hcirc_sc
    _ = 1 + RealVariety.cls (specVarietyOfAlgebra (k := k)
          (Localization.Away (Polynomial.X ^ 2 + 1 : Polynomial k))) := by
        rw [cls_specVariety_of_algEquiv eM, cls_specVariety_self k,
          cls_specVariety_of_algEquiv (stereographicAlgEquiv k)]
    _ = RealVariety.cls (specVarietyOfAlgebra (k := k) (Polynomial k)) + 1 := by
        rw [hline_sc, hno_pt, zero_add, add_comm]
    _ = RealVariety.cls (Variety.RealPointComparison.affineSpace k 1) + 1 := by
        rw [cls_affineSpace_one_eq_polynomial k]

/-- Over any ordered field `k`, the vanishing ideal of `{x² = 1} ⊆ k¹` is `(X₀² - 1)`. -/
theorem vanishingIdeal_twoPointSet (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] :
    vanishingIdeal (twoPointSet k) = Ideal.span {MvPolynomial.X 0 ^ 2 - 1} := by
  let p : MvPolynomial (Fin 1) k := MvPolynomial.X 0 ^ 2 - 1
  have hp_mem : p ∈ vanishingIdeal (twoPointSet k) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    change x 0 ^ 2 = 1 at hx
    simp [p, hx]
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_span_singleton]
    let F : Polynomial k := mvPolyFin1Equiv k f
    let P : Polynomial k := Polynomial.X ^ 2 - 1
    have hP_monic : P.Monic := by
      have hlt : (1 : Polynomial k).degree < (Polynomial.X ^ 2 : Polynomial k).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_X_pow]; norm_num
      exact (Polynomial.monic_X_pow 2).sub_of_left hlt
    have hP_deg : P.natDegree = 2 := by
      have hlt : (1 : Polynomial k).natDegree < (Polynomial.X ^ 2 : Polynomial k).natDegree := by
        simp
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    let Q := F /ₘ P
    let R := F %ₘ P
    have hdiv : R + P * Q = F := Polynomial.modByMonic_add_div F P
    have hRdeg : R.natDegree < 2 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hlt := Polynomial.degree_modByMonic_lt F hP_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hP_monic.ne_zero,
          hP_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp
      · have hi : R.natDegree < i + 2 := lt_of_lt_of_le hRdeg (by omega)
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
    have hF1 : F.eval 1 = 0 := by
      have h1 := MvPolynomial.mem_vanishingIdeal_iff.mp hf (fun _ => (1 : k)) (by simp [twoPointSet])
      rw [MvPolynomial.aeval_eq_eval, eval_eq_eval_mvPolyFin1Equiv] at h1
      exact h1
    have hFm1 : F.eval (-1) = 0 := by
      have h2 := MvPolynomial.mem_vanishingIdeal_iff.mp hf (fun _ => (-1 : k)) (by simp [twoPointSet])
      rw [MvPolynomial.aeval_eq_eval, eval_eq_eval_mvPolyFin1Equiv] at h2
      exact h2
    have hR1 : R.eval 1 = 0 := by
      have := congrArg (Polynomial.eval (1 : k)) hdiv
      simp [P, hF1] at this
      exact this
    have hRm1 : R.eval (-1) = 0 := by
      have := congrArg (Polynomial.eval (-1 : k)) hdiv
      simp [P, hFm1] at this
      exact this
    rw [hR_eq] at hR1 hRm1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one, mul_neg] at hR1 hRm1
    have hc0 : R.coeff 0 = 0 := by linarith
    have hc1 : R.coeff 1 = 0 := by linarith
    have hR0 : R = 0 := by rw [hR_eq, hc0, hc1]; simp
    rw [hR0, zero_add] at hdiv
    refine ⟨(mvPolyFin1Equiv k).symm Q, ?_⟩
    apply (mvPolyFin1Equiv k).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    have hp_img : mvPolyFin1Equiv k p = P := by simp [p, P]
    rw [hp_img]
    exact hdiv.symm
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)

/-- Over any ordered field `k`, `[{x² = 1}] = 2` in `RealVariety.K k`. -/
theorem cls_twoPointSet_eq_two (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] :
    AlgebraicSets.algebraicSetClass (twoPointSet k) = 2 := by
  let p1 : Polynomial k := Polynomial.X ^ 2 - 1
  let e1 : coordinateRing (twoPointSet k) ≃ₐ[k] (Polynomial k ⧸ Ideal.span {p1}) :=
    (Ideal.quotientEquivAlgOfEq k (vanishingIdeal_twoPointSet k)).trans
      (Ideal.quotientEquivAlg (Ideal.span {MvPolynomial.X 0 ^ 2 - 1})
        (Ideal.span {p1}) (mvPolyFin1Equiv k) (by
          rw [Ideal.map_span, Set.image_singleton]
          simp [p1]))
  let B := Polynomial k ⧸ Ideal.span {p1}
  have : IsReduced B := isReduced_of_injective e1.symm.toRingHom e1.symm.injective
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
  let q : Polynomial k →ₐ[k] B := Ideal.Quotient.mkₐ k (Ideal.span {p1})
  let xB : B := q Polynomial.X
  let ev1 : B →ₐ[k] k := Ideal.Quotient.liftₐ _ (Polynomial.aeval (1 : k)) (by
    intro p hp; obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [p1])
  let I1 : Ideal B := RingHom.ker ev1.toRingHom
  have hsurj1 : Function.Surjective ev1 := fun c => ⟨q (Polynomial.C c), by
    change Polynomial.aeval (1 : k) (Polynomial.C c) = c; simp⟩
  let eI1 : (B ⧸ I1) ≃ₐ[k] k := Ideal.quotientKerAlgEquivOfSurjective hsurj1
  have : IsReduced (B ⧸ I1) := isReduced_of_injective eI1.toRingHom eI1.injective
  have hI1 : ∀ p : PrimeSpectrum B, I1 ≤ p.asIdeal ↔ xB - 1 ∈ p.asIdeal := by
    intro p
    constructor
    · intro hle
      apply hle
      change ev1 (xB - 1) = 0
      rw [map_sub, map_one]
      change Polynomial.aeval (1 : k) Polynomial.X - 1 = 0
      simp
    · intro hmem b hb
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hF1 : F.eval 1 = 0 := by
        change Polynomial.aeval (1 : k) F = 0 at hb
        simpa [Polynomial.aeval_def] using hb
      obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr hF1
      have hqF : Ideal.Quotient.mk (Ideal.span {p1}) F =
          (xB - 1) * q G := by
        change q F = _
        rw [hG, map_mul, map_sub, Polynomial.C_1, map_one]
      rw [hqF]
      exact p.asIdeal.mul_mem_right (q G) hmem
  let evNeg1 : B →ₐ[k] k := Ideal.Quotient.liftₐ _ (Polynomial.aeval (-1 : k)) (by
    intro p hp; obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [p1])
  have hevNeg1_x : evNeg1 xB = -1 := by
    change Polynomial.aeval (-1 : k) Polynomial.X = -1
    simp
  have hevNeg1_unit : IsUnit (evNeg1 (xB - 1)) := by
    rw [map_sub, map_one, hevNeg1_x]
    have hval : (-1 : k) - 1 = -2 := by ring
    rw [hval]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let φ : Localization.Away (xB - 1) →ₐ[k] k :=
    IsLocalization.Away.liftAlgHom (xB - 1) hevNeg1_unit
  let ψ : k →ₐ[k] Localization.Away (xB - 1) := Algebra.ofId k _
  let eLoc : Localization.Away (xB - 1) ≃ₐ[k] k := AlgEquiv.ofAlgHom φ ψ
    (AlgHom.ext fun c => φ.commutes c)
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (xB - 1))
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change ψ (φ (algebraMap B (Localization.Away (xB - 1)) xB)) =
        algebraMap B (Localization.Away (xB - 1)) xB
      have hφx : φ (algebraMap B (Localization.Away (xB - 1)) xB) = -1 := by
        change IsLocalization.Away.liftAlgHom (xB - 1) hevNeg1_unit _ = _
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        exact hevNeg1_x
      rw [hφx, map_neg, map_one]
      have hprod : (algebraMap B (Localization.Away (xB - 1)) (xB - 1)) *
          (algebraMap B (Localization.Away (xB - 1)) (xB + 1)) = 0 := by
        rw [← RingHom.map_mul]
        have h0 : (xB - 1) * (xB + 1) = 0 := by
          have : q p1 = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          have hsq : xB ^ 2 - 1 = 0 := by
            simpa only [q, p1, map_sub, map_pow, map_one, xB] using this
          linear_combination hsq
        rw [h0, RingHom.map_zero]
      have hu : IsUnit (algebraMap B (Localization.Away (xB - 1)) (xB - 1)) :=
        IsLocalization.Away.algebraMap_isUnit (xB - 1)
      have hxplus : algebraMap B (Localization.Away (xB - 1)) (xB + 1) = 0 :=
        hu.mul_right_eq_zero.mp hprod
      rw [RingHom.map_add, RingHom.map_one] at hxplus
      linear_combination -hxplus)
  have : Algebra.FiniteType k (B ⧸ I1) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hsc := cls_specVariety_principal (k := k) (B := B) (xB - 1) I1 hI1
  calc AlgebraicSets.algebraicSetClass (twoPointSet k)
      = RealVariety.cls (specVarietyOfAlgebra (k := k) B) := cls_specVariety_of_algEquiv e1
    _ = RealVariety.cls (specVarietyOfAlgebra (k := k) (B ⧸ I1)) +
          RealVariety.cls (specVarietyOfAlgebra (k := k) (Localization.Away (xB - 1))) := hsc
    _ = 1 + 1 := by
        rw [cls_specVariety_of_algEquiv eI1, cls_specVariety_of_algEquiv eLoc,
          cls_specVariety_self k]
    _ = 2 := one_add_one_eq_two

end CircleValues

/-! ### Named literature hypotheses for the mod-two homology of `S¹` -/

/-- **Named literature hypothesis** for the mod-two singular homology of the real unit circle
`S¹ ⊆ ℝ²` (standard algebraic topology, e.g., A. Hatcher, *Algebraic Topology*, Example 2.16 /
Corollary 2.14): `H₀(S¹; 𝔽₂) ≅ 𝔽₂`, `H₁(S¹; 𝔽₂) ≅ 𝔽₂`, and `Hᵢ(S¹; 𝔽₂) = 0` for all `i ≥ 2`. -/
structure RealCircleHomologyHypothesis : Prop where
  /-- Degree-zero singular homology of `S¹` over `𝔽₂` is one-dimensional. -/
  h0 : Nonempty (VirtualPoincare.homologyF2 (unitCircle ℝ) 0 ≃ₗ[ZMod 2] ZMod 2)
  /-- Degree-one singular homology of `S¹` over `𝔽₂` is one-dimensional. -/
  h1 : Nonempty (VirtualPoincare.homologyF2 (unitCircle ℝ) 1 ≃ₗ[ZMod 2] ZMod 2)
  /-- Singular homology of `S¹` over `𝔽₂` vanishes in degrees `≥ 2`. -/
  hge : ∀ i : ℕ, 2 ≤ i → Subsingleton (VirtualPoincare.homologyF2 (unitCircle ℝ) i)

/-- **Named literature hypothesis** for the mod-two semialgebraic homology of the unit circle
`S¹ ⊆ R²` over a real closed field `R` (H. Delfs and M. Knebusch, *On the homology of algebraic
varieties over real closed fields*, J. Reine Angew. Math. 335 (1982), and J. Bochnak, M. Coste,
and M.-F. Roy, *Real Algebraic Geometry*, §11.7): `H₀ˢᵃ(S¹; 𝔽₂) ≅ 𝔽₂`, `H₁ˢᵃ(S¹; 𝔽₂) ≅ 𝔽₂`, and
`Hᵢˢᵃ(S¹; 𝔽₂) = 0` for all `i ≥ 2`. -/
structure SemialgebraicCircleHomologyHypothesis (R : Type) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [TopologicalSpace R] [OrderTopology R] : Prop where
  /-- Degree-zero semialgebraic homology of `S¹(R)` over `𝔽₂` is one-dimensional. -/
  h0 : Nonempty (SemialgebraicHomology.homologyF2
    (CircleValues.unitCircle_isAlgebraicSet R).toSemialgebraic 0 ≃ₗ[ZMod 2] ZMod 2)
  /-- Degree-one semialgebraic homology of `S¹(R)` over `𝔽₂` is one-dimensional. -/
  h1 : Nonempty (SemialgebraicHomology.homologyF2
    (CircleValues.unitCircle_isAlgebraicSet R).toSemialgebraic 1 ≃ₗ[ZMod 2] ZMod 2)
  /-- Semialgebraic homology of `S¹(R)` over `𝔽₂` vanishes in degrees `≥ 2`. -/
  hge : ∀ i : ℕ, 2 ≤ i → Subsingleton (SemialgebraicHomology.homologyF2
    (CircleValues.unitCircle_isAlgebraicSet R).toSemialgebraic i)

/-! ### Betti numbers and Poincaré polynomial of `S¹` -/

theorem bettiF2_unitCircle_real_zero (hS1 : RealCircleHomologyHypothesis) :
    VirtualPoincare.bettiF2 (unitCircle ℝ) 0 = 1 := by
  obtain ⟨e⟩ := hS1.h0
  simpa [VirtualPoincare.bettiF2] using e.finrank_eq

theorem bettiF2_unitCircle_real_one (hS1 : RealCircleHomologyHypothesis) :
    VirtualPoincare.bettiF2 (unitCircle ℝ) 1 = 1 := by
  obtain ⟨e⟩ := hS1.h1
  simpa [VirtualPoincare.bettiF2] using e.finrank_eq

theorem bettiF2_unitCircle_real_of_two_le (hS1 : RealCircleHomologyHypothesis) {i : ℕ}
    (hi : 2 ≤ i) :
    VirtualPoincare.bettiF2 (unitCircle ℝ) i = 0 := by
  have := hS1.hge i hi
  exact Module.finrank_zero_of_subsingleton

/-- The mod-two Poincaré polynomial of the real unit circle `S¹ ⊆ ℝ²` is `1 + u`. -/
theorem poincareF2_unitCircle_real (hS1 : RealCircleHomologyHypothesis) :
    VirtualPoincare.poincareF2 (unitCircle ℝ) = 1 + Polynomial.X := by
  unfold VirtualPoincare.poincareF2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, bettiF2_unitCircle_real_zero hS1, bettiF2_unitCircle_real_one hS1,
    bettiF2_unitCircle_real_of_two_le hS1 le_rfl]
  ext i
  rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_monomial]

/-! ### Class identities and virtual Poincaré polynomial values over `ℝ` -/

/-- In `KRVar`, the class of the real unit circle satisfies `[S¹] = [𝔸¹] + 1` by stereographic
projection, since the non-real locus `t² + 1 = 0` in `𝔸¹` has no real points. -/
theorem unitCircleClass_eq_affineLineClass_add_one :
    unitCircleClass = affineLineClass + 1 :=
  CircleValues.cls_unitCircle_eq_affineLine_add_one ℝ

/-- In `KRVar`, the class of the real affine line satisfies `[𝔸¹] = [𝔾_m] + 1`. -/
theorem affineLineClass_eq_gmClass_add_one :
    affineLineClass = gmClass + 1 :=
  CircleValues.cls_affineLine_eq_gm_add_one ℝ

/-- In `KRVar`, the class of the two-point set `{x² = 1}` equals `2`. -/
theorem twoPointClass_eq_two : twoPointClass = 2 :=
  CircleValues.cls_twoPointSet_eq_two ℝ

/-- Virtual Poincaré polynomial of a point: `β(1) = 1`. -/
theorem beta_point (h : McCroryParusinskiTheorem) : beta h 1 = 1 :=
  (beta h).map_one

/-- Virtual Poincaré polynomial of any singleton `{a} ⊆ ℝⁿ`: `β([{a}]) = 1`. -/
theorem beta_singleton (h : McCroryParusinskiTheorem) {n : ℕ} (a : Fin n → ℝ) :
    beta h (VirtualPoincare.algebraicSetClass ({a} : Set (Fin n → ℝ))) = 1 := by
  rw [← AlgebraicSets.algebraicSetClass_real, CircleValues.algebraicSetClass_singleton a]
  exact (beta h).map_one

/-- Virtual Poincaré polynomial of the real unit circle: `β([S¹]) = 1 + u`. -/
theorem beta_unitCircle (h : McCroryParusinskiTheorem) (hS1 : RealCircleHomologyHypothesis) :
    beta h unitCircleClass = 1 + Polynomial.X := by
  rw [unitCircleClass,
    beta_normalizes h 2 (unitCircle ℝ) CircleValues.unitCircle_isCompactNonsingular_real,
    poincareF2_unitCircle_real hS1]

/-- Virtual Poincaré polynomial of the real affine line: `β([𝔸¹]) = u`. -/
theorem beta_affineLine (h : McCroryParusinskiTheorem) (hS1 : RealCircleHomologyHypothesis) :
    beta h affineLineClass = Polynomial.X := by
  have h1 := congrArg (beta h) unitCircleClass_eq_affineLineClass_add_one
  rw [beta_unitCircle h hS1, RingHom.map_add, RingHom.map_one] at h1
  linear_combination -h1

/-- Virtual Poincaré polynomial of the real multiplicative group `𝔾_m`: `β([𝔾_m]) = u - 1`. -/
theorem beta_gm (h : McCroryParusinskiTheorem) (hS1 : RealCircleHomologyHypothesis) :
    beta h gmClass = Polynomial.X - 1 := by
  have h1 := congrArg (beta h) affineLineClass_eq_gmClass_add_one
  rw [beta_affineLine h hS1, RingHom.map_add, RingHom.map_one] at h1
  linear_combination -h1

/-- Virtual Poincaré polynomial of the two-point set `{x² = 1}`: `β([{x² = 1}]) = 2`. -/
theorem beta_twoPointSet (h : McCroryParusinskiTheorem) :
    beta h twoPointClass = 2 := by
  rw [twoPointClass_eq_two, show (2 : KRVar) = 1 + 1 from one_add_one_eq_two.symm,
    RingHom.map_add, RingHom.map_one, one_add_one_eq_two]

/-! ### Semialgebraic Betti numbers and `βᴿ` values over a real closed field `R` -/

section RealClosedField

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

theorem semialgebraic_bettiF2_unitCircle_zero
    (hS1 : SemialgebraicCircleHomologyHypothesis R) :
    SemialgebraicHomology.bettiF2
      (CircleValues.unitCircle_isAlgebraicSet R).toSemialgebraic 0 = 1 := by
  obtain ⟨e⟩ := hS1.h0
  simpa [SemialgebraicHomology.bettiF2] using e.finrank_eq

theorem semialgebraic_bettiF2_unitCircle_one
    (hS1 : SemialgebraicCircleHomologyHypothesis R) :
    SemialgebraicHomology.bettiF2
      (CircleValues.unitCircle_isAlgebraicSet R).toSemialgebraic 1 = 1 := by
  obtain ⟨e⟩ := hS1.h1
  simpa [SemialgebraicHomology.bettiF2] using e.finrank_eq

theorem semialgebraic_bettiF2_unitCircle_of_two_le
    (hS1 : SemialgebraicCircleHomologyHypothesis R) {i : ℕ} (hi : 2 ≤ i) :
    SemialgebraicHomology.bettiF2
      (CircleValues.unitCircle_isAlgebraicSet R).toSemialgebraic i = 0 := by
  have := hS1.hge i hi
  exact Module.finrank_zero_of_subsingleton

/-- The mod-two semialgebraic Poincaré polynomial of the unit circle `S¹ ⊆ R²` is `1 + u`. -/
theorem semialgebraic_poincareF2_unitCircle
    (hS1 : SemialgebraicCircleHomologyHypothesis R) :
    Theorem323.poincareF2 (CircleValues.unitCircle_isAlgebraicSet R).toSemialgebraic =
      1 + Polynomial.X := by
  unfold Theorem323.poincareF2
  change ∑ i ∈ Finset.range 3, Polynomial.monomial i _ = 1 + Polynomial.X
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, semialgebraic_bettiF2_unitCircle_zero hS1,
    semialgebraic_bettiF2_unitCircle_one hS1,
    semialgebraic_bettiF2_unitCircle_of_two_le hS1 le_rfl]
  ext i
  rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_monomial]

/-- Over a real closed field `R`, `βᴿ([S¹]) = 1 + u`. -/
theorem betaR_unitCircle (h : Theorem323Statement R)
    (hS1 : SemialgebraicCircleHomologyHypothesis R) :
    betaR h (AlgebraicSets.algebraicSetClass (unitCircle R)) = 1 + Polynomial.X := by
  rw [betaR_poincare h (unitCircle R) (CircleValues.unitCircle_isClosedBoundedNonsingular R),
    semialgebraic_poincareF2_unitCircle hS1]

/-- Over a real closed field `R`, `βᴿ([𝔸¹]) = u`. -/
theorem betaR_affineLine (h : Theorem323Statement R)
    (hS1 : SemialgebraicCircleHomologyHypothesis R) :
    betaR h (RealVariety.cls (Variety.RealPointComparison.affineSpace R 1)) = Polynomial.X := by
  have h1 := congrArg (betaR h) (CircleValues.cls_unitCircle_eq_affineLine_add_one R)
  rw [betaR_unitCircle h hS1, RingHom.map_add, RingHom.map_one] at h1
  linear_combination -h1

/-- Over a real closed field `R`, `βᴿ([𝔾_m]) = u - 1`. -/
theorem betaR_gm (h : Theorem323Statement R)
    (hS1 : SemialgebraicCircleHomologyHypothesis R) :
    betaR h (RealVariety.cls (gmVariety R)) = Polynomial.X - 1 := by
  have h1 := congrArg (betaR h) (CircleValues.cls_affineLine_eq_gm_add_one R)
  rw [betaR_affineLine h hS1, RingHom.map_add, RingHom.map_one] at h1
  linear_combination -h1

end RealClosedField

end MotivicMilnor.Section3
