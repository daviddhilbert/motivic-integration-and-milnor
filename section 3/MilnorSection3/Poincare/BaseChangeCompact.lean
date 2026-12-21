import MilnorSection3.Poincare.BaseChangeDimension
import MilnorSection3.Poincare.BaseChangeRank

/-!
# Normalizing algebraic sets under extension of real closed fields

For Remark 3.24 the normalizing sets for the virtual Poincaré polynomial are closed bounded
nonsingular affine algebraic sets. The extended equations define a closed set and any ground-field
coordinate bound still applies by semialgebraic transfer. Krull dimension is invariant under
scalar extension, and finite Jacobian matrices preserve their rank on the extended zero locus.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3

open AlgebraicSets Semialgebraic

variable {R S : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S] [Algebra R S] {n : ℕ}

namespace BaseChangeCompact

open BaseChangeReal MvPolynomial

/-- A polynomial nonpositivity condition on an algebraic set extends to the zero locus over
the larger real closed field. A violating point would solve a finite system of ground-field
equations together with a strict positivity test. -/
theorem aeval_nonpos [RealClosedFieldTransfer R S] {V : Set (Fin n → R)}
    (hV : IsAlgebraicSet V) (p : MvPolynomial (Fin n) R)
    (hp : ∀ x ∈ V, eval x p ≤ 0) (x : Fin n → S) (hx : x ∈ zeroLocus S (vanishingIdeal V)) :
    aeval x p ≤ 0 := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (vanishingIdeal V)
  let φ := (equationsFormula s.toList).and (.pos p)
  by_contra! hxpos
  have hφ : (φ.baseChange S).holds x := by
    change ((equationsFormula s.toList).baseChange S).holds x ∧
      0 < eval x (MvPolynomial.map (algebraMap R S) p)
    refine ⟨(holds_baseChange_equationsFormula s.toList x).mpr ?_, ?_⟩
    · intro q hq
      apply hx q
      rw [← hs]
      exact Ideal.subset_span (Finset.mem_toList.mp hq)
    · simpa only [← MvPolynomial.eval₂_eq_eval_map, MvPolynomial.aeval_def] using hxpos
  obtain ⟨y, hy⟩ := RealClosedFieldTransfer.reflect_nonempty φ ⟨x, hφ⟩
  change (equationsFormula s.toList).holds y ∧ 0 < eval y p at hy
  have hyV : y ∈ V := by
    rw [← hV, ← hs, zeroLocus_span]
    exact fun q hq => aeval_eq_eval y ▸
      (holds_equationsFormula s.toList y).mp hy.1 q (Finset.mem_toList.mpr hq)
  exact (not_lt_of_ge (hp y hyV)) hy.2

variable {k : Type} [Field k] {n : ℕ}

/-- At a common zero of a system of generators, its gradients span all gradients of the ideal. -/
theorem span_gradient_ideal_span (s : Set (MvPolynomial (Fin n) k)) (x : Fin n → k)
    (hx : x ∈ zeroLocus k (Ideal.span s)) :
    Submodule.span k (Set.image (fun p => AlgebraicSets.gradient p x)
      (Ideal.span s : Set (MvPolynomial (Fin n) k))) =
      Submodule.span k ((fun p => AlgebraicSets.gradient p x) '' s) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    induction hp using Submodule.span_induction with
    | mem p hp => exact Submodule.subset_span ⟨p, hp, rfl⟩
    | zero =>
      change AlgebraicSets.gradient 0 x ∈ _
      have h : AlgebraicSets.gradient 0 x = 0 := by
        funext j
        simp [AlgebraicSets.gradient]
      rw [h]
      exact Submodule.zero_mem _
    | add p q _ _ hp hq =>
      have h : AlgebraicSets.gradient (p + q) x = AlgebraicSets.gradient p x + AlgebraicSets.gradient q x := by
        ext j
        simp [AlgebraicSets.gradient, map_add]
      change AlgebraicSets.gradient (p + q) x ∈ _
      rw [h]
      exact Submodule.add_mem _ hp hq
    | smul a p hp ih =>
      have hpzero : eval x p = 0 := (aeval_eq_eval x) ▸ hx p hp
      have h : AlgebraicSets.gradient (a * p) x = eval x a • AlgebraicSets.gradient p x := by
        ext j
        simp [AlgebraicSets.gradient, hpzero]
      change AlgebraicSets.gradient (a * p) x ∈ _
      rw [h]
      exact Submodule.smul_mem _ _ ih
  · exact Submodule.span_mono (Set.image_mono Ideal.subset_span)

variable {L : Type} [Field L] [Algebra k L]

/-- The polynomial matrix whose rows are the gradients of the listed equations. -/
def jacobianMatrix (s : Finset (MvPolynomial (Fin n) k)) :
    Matrix s (Fin n) (MvPolynomial (Fin n) k) :=
  Matrix.of fun p j => pderiv j p.val

/-- A finite system of equations generating the vanishing ideal computes the Jacobian rank. -/
theorem jacobianRank_eq_matrixRank (s : Finset (MvPolynomial (Fin n) k))
    {V : Set (Fin n → L)} (hs : vanishingIdeal V =
      Ideal.span (Set.image (MvPolynomial.map (algebraMap k L)) (s : Set (MvPolynomial (Fin n) k))))
    (x : Fin n → L) (hx : x ∈ V) :
    jacobianRank V x = ((jacobianMatrix s).map (aeval (R := k) x)).rank := by
  classical
  have hxzero : x ∈ zeroLocus L
      (Ideal.span (Set.image (MvPolynomial.map (algebraMap k L)) (s : Set (MvPolynomial (Fin n) k)))) := by
    rw [← hs]
    exact zeroLocus_vanishingIdeal_le V hx
  rw [jacobianRank, hs, span_gradient_ideal_span _ _ hxzero, Matrix.rank_eq_finrank_span_row]
  have hrows : Set.image (fun p => AlgebraicSets.gradient p x)
      (Set.image (MvPolynomial.map (algebraMap k L)) (s : Set (MvPolynomial (Fin n) k))) =
      Set.range ((jacobianMatrix s).map (aeval (R := k) x)).row := by
    apply Set.ext
    intro f
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      funext j
      change aeval x (pderiv j p) = eval x (pderiv j (MvPolynomial.map (algebraMap k L) p))
      rw [pderiv_map, ← MvPolynomial.eval₂_eq_eval_map, MvPolynomial.aeval_def]
    · rintro ⟨p, rfl⟩
      refine ⟨MvPolynomial.map (algebraMap k L) p.val, ⟨p.val, p.property, rfl⟩, ?_⟩
      funext j
      change eval x (pderiv j (MvPolynomial.map (algebraMap k L) p.val)) = aeval x (pderiv j p.val)
      rw [pderiv_map, ← MvPolynomial.eval₂_eq_eval_map, MvPolynomial.aeval_def]
  rw [hrows]

end BaseChangeCompact

namespace AlgebraicSets

/-- Boundedness in **Remark 3.24** transfers to the extended equations. The image of the
original coordinate bound serves as a bound over the extension field. -/
theorem extend_isCoordinateBounded [RealClosedFieldTransfer R S] {V : Set (Fin n → R)}
    (hV : IsAlgebraicSet V) (hb : IsCoordinateBounded V) : IsCoordinateBounded (extend S V) := by
  obtain ⟨B, hB, hb⟩ := hb
  refine ⟨algebraMap R S B, ?_, ?_⟩
  · simpa only [map_zero] using (BaseChangeReal.strictMono_algebraMap (R := R) (S := S)).monotone hB
  intro x hx j
  have hx' : x ∈ MvPolynomial.zeroLocus S (vanishingIdeal V) := hx
  rw [abs_le]
  constructor
  · have h := BaseChangeCompact.aeval_nonpos hV (MvPolynomial.C (-B) - MvPolynomial.X j)
      (fun y hy => by simpa using (abs_le.mp (hb y hy j)).1) x hx'
    simpa using h
  · have h := BaseChangeCompact.aeval_nonpos hV (MvPolynomial.X j - MvPolynomial.C B)
      (fun y hy => by simpa using (abs_le.mp (hb y hy j)).2) x hx'
    simpa using h

end AlgebraicSets

namespace AlgebraicSets

variable [TopologicalSpace R] [TopologicalSpace S] [OrderTopology S]

/-- The extended affine model in **Remark 3.24** satisfies the normalization conditions
of Theorem 3.23. Closedness follows from the extended equations, boundedness follows from the
named real closed field transfer principle, and nonsingularity follows from preservation of
Krull dimension and constant rank of the finite Jacobian matrix. -/
theorem extend_closedBoundedNonsingular [RealClosedFieldTransfer R S]
    {V : Set (Fin n → R)} (hV : IsClosedBoundedNonsingularAlgebraicSet V) :
    IsClosedBoundedNonsingularAlgebraicSet (extend S V) where
  algebraic := extend_isAlgebraic S V
  isClosed := extend_isClosed S V
  isBounded := extend_isCoordinateBounded hV.algebraic hV.isBounded
  pureDim := by
    classical
    obtain ⟨d, hd, hr⟩ := hV.pureDim
    refine ⟨d, (extend_dim S V).trans hd, ?_⟩
    intro x hx
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (vanishingIdeal V)
    have hS : vanishingIdeal (extend S V) = Ideal.span
        (Set.image (MvPolynomial.map (algebraMap R S)) (s : Set (MvPolynomial (Fin n) R))) := by
      rw [vanishingIdeal_extend, ← hs]
      exact Ideal.map_span _ _
    have hR : vanishingIdeal V = Ideal.span
        (Set.image (MvPolynomial.map (algebraMap R R)) (s : Set (MvPolynomial (Fin n) R))) := by
      rw [Algebra.algebraMap_self]
      convert hs.symm using 2
      exact (Set.image_congr fun p _ => MvPolynomial.map_id p).trans (Set.image_id _)
    let A := BaseChangeCompact.jacobianMatrix s
    have hRank (y : Fin n → R) (hy : ∀ p ∈ s, MvPolynomial.eval y p = 0) :
        (A.map (MvPolynomial.eval y)).rank = n - d := by
      have hyV : y ∈ V := by
        rw [← hV.algebraic, ← hs, MvPolynomial.zeroLocus_span]
        exact fun p hp => (MvPolynomial.aeval_eq_eval y).symm ▸ hy p hp
      have hrV := hr y hyV
      rw [BaseChangeCompact.jacobianRank_eq_matrixRank s hR y hyV] at hrV
      exact Nat.eq_sub_of_add_eq hrV
    have hEq (p : MvPolynomial (Fin n) R) (hp : p ∈ s) : MvPolynomial.aeval x p = 0 :=
      hx p (hs ▸ Ideal.subset_span hp)
    have hrS := BaseChangeRank.rank_aeval_eq_of_rank_eval_eq A s (n - d) hRank x hEq
    have hdle : d ≤ n := by
      by_contra! hdn
      have hone := BaseChangeCompact.aeval_nonpos hV.algebraic (1 : MvPolynomial (Fin n) R)
        (fun y hy => by have := hr y hy; omega) x hx
      exact (not_le.mpr (zero_lt_one (α := S))) (by simpa using hone)
    rw [BaseChangeCompact.jacobianRank_eq_matrixRank s hS x hx, hrS]
    exact Nat.sub_add_cancel hdle

end AlgebraicSets

end MotivicMilnor.Section3
