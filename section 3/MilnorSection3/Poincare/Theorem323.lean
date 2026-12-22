import MilnorSection3.Poincare.AlgebraicSets
import MilnorSection3.Poincare.SemialgebraicHomology
import HilbertMathlib.Foundation.FiniteCoordinates.RectangleImages

/-!
# Section 3.5 · The virtual Poincaré polynomial over a real closed field

Theorem 3.23 of the paper extends the virtual Poincaré polynomial to the real-point
Grothendieck ring of a real closed field. The normalization uses semialgebraic homology
with mod-two coefficients on closed and bounded nonsingular algebraic sets. This file
states the theorem (`Theorem323Statement`) and draws its consequences. The proof, from
published theorems, is in `Theorem323Proof.lean`. Remark 3.11, the theorem of McCrory and
Parusiński over `ℝ`, is the case `R = ℝ`, through a comparison of semialgebraic with singular
homology.

The Grothendieck ring is used in its real-point quotient presentation. The normalization
uses affine, pure-dimensional algebraic sets, as in the formalization of Remark 3.11.
The polynomial is represented by a finite sum through the ambient dimension, with the
vanishing bound as part of the statement.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace MotivicMilnor.Section3

namespace Theorem323

open AlgebraicSets SemialgebraicHomology

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderTopology R]

/-- The mod-two semialgebraic Poincaré polynomial for the normalization in Theorem 3.23.
In ambient dimension `n` the sum runs through degree `n`. The homology vanishing bound
in `Theorem323Statement` identifies this finite sum with the sum over all degrees on
the closed and bounded nonsingular algebraic sets of the theorem. -/
def poincareF2 (X : Semialgebraic.Object R) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (X.arity + 1), Polynomial.monomial i (bettiF2 X i : ℤ)

/-- For the ambient-dimension sum, only the coefficient in the given degree contributes. -/
theorem coeff_poincareF2 (X : Semialgebraic.Object R) (i : ℕ) :
    (poincareF2 X).coeff i = if i ≤ X.arity then (bettiF2 X i : ℤ) else 0 := by
  simp [poincareF2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

/-- The normalization of Theorem 3.23 on closed and bounded pure-dimensional nonsingular
affine models, using the class of `Spec R[x]/I(V)` in the real-point quotient. In every
degree the coefficient is the corresponding Betti number. -/
def Normalizes (β : RealVariety.K R →+* Polynomial ℤ) : Prop :=
  ∀ (n : ℕ) (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V) (i : ℕ),
    (β (algebraicSetClass V)).coeff i = (bettiF2 hV.algebraic.toSemialgebraic i : ℤ)

open Filter Polynomial in
private theorem existsRealRoot_of_odd_natDegree {p : Polynomial ℝ} (hp : Odd p.natDegree) :
    ∃ x, p.IsRoot x := by
  suffices positive : ∀ q : Polynomial ℝ, Odd q.natDegree → 0 ≤ q.leadingCoeff →
      ∃ x, q.IsRoot x by
    rcases le_total 0 p.leadingCoeff with h | h
    · exact positive p hp h
    · simpa [Polynomial.IsRoot] using positive (-p) (by simpa using hp)
        (by simpa using h)
  intro q hq hlead
  have hdeg : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hq.pos
  have hpos : ∀ᶠ x : ℝ in atTop, 0 ≤ q.eval x :=
    (q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead).eventually_ge_atTop 0
  have hneg : ∀ᶠ x : ℝ in atTop, q.eval (-x) ≤ 0 := by
    have hneg' : 0 < (q.comp (-X)).degree := by simpa using hdeg
    have hlead' : (q.comp (-X)).leadingCoeff ≤ 0 := by
      simp [hq.neg_one_pow, hlead]
    simpa [Polynomial.eval_comp] using
      ((q.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos hneg' hlead').eventually_le_atBot 0
  obtain ⟨a, ha⟩ := hneg.exists
  obtain ⟨b, hb⟩ := hpos.exists
  exact intermediate_value_univ₂ q.continuous continuous_const ha hb

/-- The real numbers meet Mathlib's real-closedness criterion for ordered fields. -/
instance real_isRealClosed : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField
    (fun hx => ⟨Real.sqrt _, (Real.mul_self_sqrt hx).symm⟩)
    existsRealRoot_of_odd_natDegree

end Theorem323

open AlgebraicSets SemialgebraicHomology

/-- The statement of **Theorem 3.23** over a real closed field `R`. It is proved in
`Theorem323Proof.lean` (`theorem323_of_presentation`), following the argument of McCrory and
Parusiński over `ℝ`.

The fields assert finite-dimensional semialgebraic homology and vanishing above the
ambient dimension on the normalizing sets, and the unique unital ring homomorphism
with the resulting Poincaré polynomial as its value on each of those sets. The domain
is the real-point quotient `RealVariety.K R`. The affine, pure-dimensional normalization
is the one used in Remark 3.11, with compactness expressed by closedness and boundedness
in the order topology. -/
structure Theorem323Statement (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [TopologicalSpace R] [OrderTopology R] : Prop where
  /-- The mod-two homology modules of the normalizing sets are finite-dimensional. -/
  finiteHomology : ∀ (n : ℕ) (V : Set (Fin n → R))
    (hV : IsClosedBoundedNonsingularAlgebraicSet V) (i : ℕ),
    Module.Finite (ZMod 2) (homologyF2 hV.algebraic.toSemialgebraic i)
  /-- Homology of the normalizing sets vanishes in degrees larger than the ambient dimension. -/
  vanishesAboveAmbient : ∀ (n : ℕ) (V : Set (Fin n → R))
    (hV : IsClosedBoundedNonsingularAlgebraicSet V) (i : ℕ), n < i →
    Subsingleton (homologyF2 hV.algebraic.toSemialgebraic i)
  /-- Existence and uniqueness with the normalization of Theorem 3.23. -/
  existsUnique : ∃! β : RealVariety.K R →+* Polynomial ℤ, Theorem323.Normalizes β

section RealClosedField

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

namespace Theorem323

/-- The ambient-dimension sum on a normalizing set has the required coefficients in all degrees. -/
theorem coeff_poincareF2_of_nonsingular (h : Theorem323Statement R) {n : ℕ}
    (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V) (i : ℕ) :
    (poincareF2 hV.algebraic.toSemialgebraic).coeff i =
      (bettiF2 hV.algebraic.toSemialgebraic i : ℤ) := by
  rw [coeff_poincareF2]
  change (if i ≤ n then _ else 0) = _
  split_ifs with hi
  · rfl
  · let := h.vanishesAboveAmbient n V hV i (Nat.lt_of_not_ge hi)
    simp [bettiF2, Module.finrank_zero_of_subsingleton]

end Theorem323

/-- **Theorem 3.23** over `R`: the uniquely normalized virtual Poincaré homomorphism
given by the theorem in the real-point quotient presentation. -/
def betaR (h : Theorem323Statement R) : RealVariety.K R →+* Polynomial ℤ :=
  Classical.choose h.existsUnique.exists

/-- **Theorem 3.23**, normalization: on the closed and bounded nonsingular affine models
the virtual polynomial agrees with the mod-two semialgebraic Poincaré polynomial. -/
theorem betaR_normalizes (h : Theorem323Statement R) : Theorem323.Normalizes (betaR h) :=
  Classical.choose_spec h.existsUnique.exists

/-- **Theorem 3.23**, uniqueness: agreement on the normalizing affine models determines
the virtual polynomial on the real-point quotient. -/
theorem betaR_unique (h : Theorem323Statement R) {β : RealVariety.K R →+* Polynomial ℤ}
    (hβ : Theorem323.Normalizes β) : β = betaR h :=
  h.existsUnique.unique hβ (betaR_normalizes h)

/-- **Theorem 3.23**, coefficient form of the normalization. Every degree gives the
dimension of the corresponding mod-two homology module. -/
theorem betaR_coeff (h : Theorem323Statement R) {n : ℕ} (V : Set (Fin n → R))
    (hV : IsClosedBoundedNonsingularAlgebraicSet V) (i : ℕ) :
    (betaR h (algebraicSetClass V)).coeff i =
      (bettiF2 hV.algebraic.toSemialgebraic i : ℤ) :=
  betaR_normalizes h n V hV i

/-- **Theorem 3.23**, polynomial form of the normalization: vanishing above the
ambient dimension identifies the finite sum in Lean with the paper's sum over all degrees. -/
theorem betaR_poincare (h : Theorem323Statement R) {n : ℕ} (V : Set (Fin n → R))
    (hV : IsClosedBoundedNonsingularAlgebraicSet V) :
    betaR h (algebraicSetClass V) = Theorem323.poincareF2 hV.algebraic.toSemialgebraic := by
  ext i
  rw [betaR_coeff h V hV, Theorem323.coeff_poincareF2_of_nonsingular h V hV]

/-- **Theorem 3.23** in the quotient presentation: exactly one ring homomorphism agrees
with the semialgebraic Poincaré polynomial on the closed and bounded nonsingular models.
The Lean normalization uses pure-dimensional affine models, as in Remark 3.11. -/
theorem theorem_3_23 (h : Theorem323Statement R) :
    ∃! β : RealVariety.K R →+* Polynomial ℤ,
      ∀ (n : ℕ) (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V),
        β (algebraicSetClass V) = Theorem323.poincareF2 hV.algebraic.toSemialgebraic := by
  refine ⟨betaR h, fun _ V hV => betaR_poincare h V hV, ?_⟩
  intro β hβ
  apply betaR_unique h
  intro n V hV i
  rw [hβ n V hV, Theorem323.coeff_poincareF2_of_nonsingular h V hV]

end RealClosedField

/-- The homology comparison used in the real specialization of **Theorem 3.23**.
The semialgebraic comparison of Delfs–Knebusch and Bochnak–Coste–Roy, §11.7, is taken as
a named hypothesis: the inclusion of continuous semialgebraic singular simplices into
continuous singular simplices induces an isomorphism on mod-two homology in every
degree on closed bounded semialgebraic subsets of `ℝⁿ`. -/
structure RealSemialgebraicHomologyComparison : Prop where
  /-- The comparison map is an isomorphism in every degree. -/
  isIso_comparison : ∀ (X : Semialgebraic.Object ℝ), IsClosed X.domain →
    IsCoordinateBounded X.domain → ∀ i : ℕ, IsIso (comparisonF2 X i)

namespace Theorem323

/-- The comparison identifies the mod-two Betti numbers of a closed bounded semialgebraic set. -/
theorem bettiF2_real (h : RealSemialgebraicHomologyComparison) (X : Semialgebraic.Object ℝ)
    (hc : IsClosed X.domain) (hb : IsCoordinateBounded X.domain) (i : ℕ) :
    bettiF2 X i = VirtualPoincare.bettiF2 X.domain i := by
  let := h.isIso_comparison X hc hb i
  exact (asIso (comparisonF2 X i)).toLinearEquiv.finrank_eq

end Theorem323

/-- Over `ℝ` the semialgebraic and the singular Poincaré polynomials of a compact nonsingular
algebraic set agree, by the comparison of the two homology theories. -/
theorem Theorem323.poincareF2_real (hcompare : RealSemialgebraicHomologyComparison) {n : ℕ}
    {V : Set (Fin n → ℝ)} (hV : IsClosedBoundedNonsingularAlgebraicSet V) :
    Theorem323.poincareF2 hV.algebraic.toSemialgebraic = VirtualPoincare.poincareF2 V := by
  unfold Theorem323.poincareF2 VirtualPoincare.poincareF2
  apply Finset.sum_congr rfl
  intro i _
  rw [Theorem323.bettiF2_real hcompare hV.algebraic.toSemialgebraic hV.isClosed hV.isBounded i]
  rfl

/-- **Remark 3.11** as the case `R = ℝ` of **Theorem 3.23**: with the comparison of semialgebraic
and singular homology, the existence and uniqueness of the virtual Poincaré polynomial over `ℝ`
follow from those over a real closed field. Over `ℝ` closed and bounded means compact, so the
two normalizations are over the same algebraic sets. -/
theorem mcCroryParusinskiTheorem_of_theorem323 (h : Theorem323Statement ℝ)
    (hcompare : RealSemialgebraicHomologyComparison) : McCroryParusinskiTheorem := by
  refine ⟨betaR h, fun n V hc => ?_, fun β hβ => betaR_unique h fun n V hV i => ?_⟩
  · have hV := (isClosedBoundedNonsingularAlgebraicSet_real_iff V).mpr hc
    rw [← algebraicSetClass_real, betaR_poincare h V hV, Theorem323.poincareF2_real hcompare hV]
  · rw [← Theorem323.coeff_poincareF2_of_nonsingular h V hV i,
      Theorem323.poincareF2_real hcompare hV, algebraicSetClass_real]
    exact congrArg (Polynomial.coeff · i)
      (hβ n V ((isClosedBoundedNonsingularAlgebraicSet_real_iff V).mp hV))

/-- The real specialization of **Theorem 3.23** agrees with `beta` of **Remark 3.11**.
The order-topological closed and bounded condition over `ℝ` is equivalent to compactness.
The comparison identifies the two Poincaré polynomials on the common normalizing sets,
so the uniqueness of the normalized ring homomorphism gives equality. -/
theorem betaR_real_eq_beta (h : Theorem323Statement ℝ) (hℝ : McCroryParusinskiTheorem)
    (hcompare : RealSemialgebraicHomologyComparison) : betaR h = beta hℝ := by
  apply beta_unique hℝ
  intro n V hc
  have hV := (isClosedBoundedNonsingularAlgebraicSet_real_iff V).mpr hc
  rw [← algebraicSetClass_real, betaR_poincare h V hV, Theorem323.poincareF2_real hcompare hV]

end MotivicMilnor.Section3
