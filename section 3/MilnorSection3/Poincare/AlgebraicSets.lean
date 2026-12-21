import MilnorSection3.Poincare.Semialgebraic
import MilnorSection3.Variety.VirtualPoincare

/-!
# The algebraic sets used to normalize the virtual Poincaré polynomial

Theorem 3.23 uses the Poincaré polynomial on compact nonsingular varieties over a real closed field.
Here the affine algebraic sets used for normalization have the vanishing ideal, Krull dimension,
and Jacobian rank from Remark 3.11, with coefficients in the ground field. The order topology
on the ground field gives the product topology on the ambient affine space. Compactness in the
semialgebraic sense is expressed by closedness and boundedness in these coordinates.

The class of an algebraic set is the real-point quotient class of the spectrum of its reduced
coordinate ring. Over `ℝ`, the normalizing sets and their classes agree with those in Remark 3.11.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3.AlgebraicSets

section Field

variable {k : Type} [Field k] {n : ℕ}

/-- The ideal of polynomials over `k` that vanish on `V ⊆ k^n`. -/
abbrev vanishingIdeal (V : Set (Fin n → k)) : Ideal (MvPolynomial (Fin n) k) :=
  MvPolynomial.vanishingIdeal k V

/-- An algebraic set in `k^n` is the common zero locus of its vanishing ideal. -/
def IsAlgebraicSet (V : Set (Fin n → k)) : Prop :=
  MvPolynomial.zeroLocus k (vanishingIdeal V) = V

/-- Every algebraic set is algebraically constructible, since its vanishing ideal is finitely
generated. -/
theorem IsAlgebraicSet.isAlgConstructible {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    RealConstructible.IsAlgConstructible V := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (vanishingIdeal V)
  change MvPolynomial.zeroLocus k (vanishingIdeal V) = V at hV
  change Ideal.span (s : Set (MvPolynomial (Fin n) k)) = vanishingIdeal V at hs
  have heq : MvPolynomial.zeroLocus k (Ideal.span (s : Set (MvPolynomial (Fin n) k))) = V := by
    rw [hs, hV]
  rw [← heq, MvPolynomial.zeroLocus_span]
  simpa only [SetLike.mem_coe, Finset.mem_coe, MvPolynomial.aeval_eq_eval] using
    RealConstructible.isAlgConstructible_finset_zeroSet s

/-- The vanishing ideal of any subset of `k^n` is radical. -/
theorem vanishingIdeal_isRadical (V : Set (Fin n → k)) : (vanishingIdeal V).IsRadical := by
  intro p ⟨m, hm⟩
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hm ⊢
  intro x hx
  have h := hm x hx
  rw [map_pow] at h
  exact pow_eq_zero_iff (by rintro rfl; simp at h) |>.mp h

/-- The coordinate ring `k[x]/I(V)` of `V`. -/
abbrev coordinateRing (V : Set (Fin n → k)) : Type :=
  MvPolynomial (Fin n) k ⧸ vanishingIdeal V

instance (V : Set (Fin n → k)) : IsReduced (coordinateRing V) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (vanishingIdeal_isRadical V)

instance (V : Set (Fin n → k)) : Algebra.FiniteType k (coordinateRing V) :=
  Algebra.FiniteType.trans (S := MvPolynomial (Fin n) k) inferInstance inferInstance

/-- The dimension of `V`, given by the Krull dimension of its coordinate ring. -/
def dim (V : Set (Fin n → k)) : WithBot ℕ∞ :=
  ringKrullDim (coordinateRing V)

/-- The gradient of a polynomial over `k`, evaluated at `x`. -/
def gradient (p : MvPolynomial (Fin n) k) (x : Fin n → k) : Fin n → k :=
  fun j => MvPolynomial.eval x (MvPolynomial.pderiv j p)

/-- The dimension of the span of the gradients at `x` of all polynomials that vanish on `V`. -/
def jacobianRank (V : Set (Fin n → k)) (x : Fin n → k) : ℕ :=
  Module.finrank k (Submodule.span k ((fun p => gradient p x) ''
    (vanishingIdeal V : Set (MvPolynomial (Fin n) k))))

/-- The spectrum of a reduced finitely generated `k`-algebra as a variety over `k`. -/
def specVarietyOfAlgebra (B : Type) [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [IsReduced B] : Variety.Object k where
  scheme := Spec (.of B)
  toBase := Spec.map (CommRingCat.ofHom (algebraMap k B))
  locally_finite_type := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  compact := inferInstance
  separated := inferInstance
  reduced := inferInstance

/-- The affine variety associated to `V` through the spectrum of its reduced coordinate ring. -/
def algebraicSetVariety (V : Set (Fin n → k)) : Variety.Object k :=
  specVarietyOfAlgebra (coordinateRing V)

/-- The `k`-rational points of the affine variety associated to an algebraic set are its points
in `k^n`. A rational point acts by evaluation on each coordinate function. -/
def algebraicSetPointEquiv {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    Variety.Point (algebraicSetVariety V) ≃ V := by
  let q := Ideal.Quotient.mkₐ k (vanishingIdeal V)
  change {f : Spec (.of k) ⟶ Spec (.of (coordinateRing V)) //
    f ≫ Spec.algebraMap k (coordinateRing V) = 𝟙 _} ≃ V
  have hk : Spec.algebraMap k k = 𝟙 _ := by
    exact Spec.map_eq_id.mpr (congrArg CommRingCat.ofHom Algebra.algebraMap_self)
  rw [← hk]
  refine (Spec.homEquivAlgHom (R := k) (A := coordinateRing V) (B := k)).trans ?_
  · let coord (f : coordinateRing V →ₐ[k] k) := fun i : Fin n => f (q (MvPolynomial.X i))
    have eval_eq (f : coordinateRing V →ₐ[k] k) : MvPolynomial.aeval (coord f) = f.comp q :=
      (MvPolynomial.aeval_unique (f.comp q)).symm
    refine
      { toFun := fun f => ⟨coord f, ?_⟩
        invFun := fun x => Ideal.Quotient.liftₐ (vanishingIdeal V) (MvPolynomial.aeval x.val)
          (fun p hp => (MvPolynomial.mem_vanishingIdeal_iff.mp hp) _ x.property)
        left_inv := ?_
        right_inv := ?_ }
    · rw [← hV, MvPolynomial.mem_zeroLocus_iff, eval_eq]
      intro p hp
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
        map_zero]
    · intro f
      apply Ideal.Quotient.algHom_ext
      exact (Ideal.Quotient.liftₐ_comp _ _ _).trans (eval_eq f)
    · intro x
      apply Subtype.ext
      funext i
      exact MvPolynomial.aeval_X _ _

/-- The class used in the normalization in Theorem 3.23, given by `Spec k[x]/I(V)` in the
real-point quotient presentation of the Grothendieck ring. -/
def algebraicSetClass (V : Set (Fin n → k)) : RealVariety.K k :=
  RealVariety.cls (algebraicSetVariety V)

end Field

section OrderedField

variable {k : Type} [Field k] [LinearOrder k] {n : ℕ}

/-- An algebraic subset over an ordered field is semialgebraic. -/
theorem IsAlgebraicSet.isSemialgebraic {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    Semialgebraic.IsSemialgebraic V :=
  Semialgebraic.IsSemialgebraic.of_isAlgConstructible hV.isAlgConstructible

/-- An algebraic set with its ambient coordinates, as an object for semialgebraic homology. -/
def IsAlgebraicSet.toSemialgebraic {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) :
    Semialgebraic.Object k :=
  ⟨n, V, hV.isSemialgebraic⟩

variable [IsStrictOrderedRing k]

/-- Boundedness in `k^n` means that a single nonnegative bound controls the absolute values of
all coordinates of all points of the set. -/
def IsCoordinateBounded (V : Set (Fin n → k)) : Prop :=
  ∃ B : k, 0 ≤ B ∧ ∀ x ∈ V, ∀ j, |x j| ≤ B

variable [TopologicalSpace k] [OrderTopology k]

/-- An algebraic subset of `k^n` is closed in the product order topology. -/
theorem IsAlgebraicSet.isClosed {V : Set (Fin n → k)} (hV : IsAlgebraicSet V) : IsClosed V := by
  rw [← hV]
  have heq : MvPolynomial.zeroLocus k (vanishingIdeal V) =
      ⋂ p : vanishingIdeal V, {x : Fin n → k | MvPolynomial.eval x p.val = 0} := by
    ext x
    simp [MvPolynomial.aeval_eq_eval]
  rw [heq]
  exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const

/-- The normalizing sets in Theorem 3.23, in the affine presentation of Remark 3.11. These are
pure-dimensional nonsingular algebraic sets, with closedness and coordinate boundedness replacing
topological compactness. The dimension is that of `k[x]/I(V)`, and the rank at every point is its
codimension. The definitions apply to ordered fields and are used for real closed fields in the
theorem. -/
structure IsClosedBoundedNonsingularAlgebraicSet (V : Set (Fin n → k)) : Prop where
  algebraic : IsAlgebraicSet V
  isClosed : IsClosed V
  isBounded : IsCoordinateBounded V
  pureDim : ∃ d : ℕ, dim V = d ∧ ∀ x ∈ V, jacobianRank V x + d = n

end OrderedField

/-- Coordinate boundedness in `ℝ^n` is equivalent to boundedness for its usual metric. -/
theorem isCoordinateBounded_real_iff {n : ℕ} (V : Set (Fin n → ℝ)) :
    IsCoordinateBounded V ↔ Bornology.IsBounded V := by
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨B, hB, h⟩
    exact ⟨B, fun x hx => (pi_norm_le_iff_of_nonneg hB).mpr (fun j => by
      simpa only [Real.norm_eq_abs] using h x hx j)⟩
  · rintro ⟨B, hB⟩
    refine ⟨max 0 B, le_max_left _ _, fun x hx j => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x j).trans ((hB x hx).trans (le_max_right _ _))

/-- The normalizing predicate at `k = ℝ` agrees with the one in Remark 3.11 by Heine–Borel. -/
theorem isClosedBoundedNonsingularAlgebraicSet_real_iff {n : ℕ} (V : Set (Fin n → ℝ)) :
    IsClosedBoundedNonsingularAlgebraicSet V ↔
      VirtualPoincare.IsCompactNonsingularAlgebraicSet V := by
  constructor
  · intro h
    exact ⟨h.algebraic, Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨h.isClosed, (isCoordinateBounded_real_iff V).mp h.isBounded⟩, h.pureDim⟩
  · intro h
    exact ⟨h.algebraic, h.compact.isClosed,
      (isCoordinateBounded_real_iff V).mpr h.compact.isBounded, h.pureDim⟩

/-- The class of a normalizing set at `k = ℝ` agrees with the one in Remark 3.11. -/
theorem algebraicSetClass_real {n : ℕ} (V : Set (Fin n → ℝ)) :
    algebraicSetClass V = VirtualPoincare.algebraicSetClass V := rfl

end MotivicMilnor.Section3.AlgebraicSets
