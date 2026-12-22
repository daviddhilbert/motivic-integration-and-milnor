import MilnorSection3.Poincare.ModificationPolynomials
import MilnorSection3.Poincare.NonsingularCompletions
import MilnorSection3.Poincare.NonsingularProducts
import MilnorSection3.Poincare.AdditiveInvariants
import MilnorSection3.Poincare.CircleValues
import MilnorSection3.Poincare.Corollary327

/-!
# Section 3.5 · Proof of Theorem 3.23

Theorem 3.23 of the paper: over a real closed field `R` there is exactly one ring homomorphism
`β^R : K RVar_R → ℤ[u]` whose value on a closed bounded nonsingular real algebraic set of pure
dimension is its Poincaré polynomial for semialgebraic homology modulo two. By additivity this
extends to nonsingular sets whose components have different dimensions (`betaR_iUnion`). This file proves it from published
theorems, stated in `PresentationInputs.lean`:

* the presentation of the Grothendieck group of varieties by smooth projective varieties and
  blow-ups (`BlowupPresentation`);
* smooth projective compactifications (`SmoothCompactification`);
* the theorems on semialgebraic homology (`SemialgebraicHomology.HomologyTheorems`), among them
  Poincaré duality;
* closedness and boundedness of images (`SemialgebraicHomology.ClosedBoundedImages`).

It also uses the Tarski–Seidenberg theorem, which composes semialgebraic maps and which the library
derives from quantifier elimination.

The argument is the one of McCrory and Parusiński over `ℝ`. The Poincaré polynomials of the real points
of smooth projective varieties satisfy the relation of a blow-up, by Poincaré duality
(`ModificationPolynomials.lean`), so they extend to an additive map on the Grothendieck group of
varieties. This map vanishes on varieties without real points (`AdditiveInvariants.lean`) and
descends to `K RVar_R`. It has the required values since every closed bounded nonsingular real algebraic set
is a disjoint union of sets of real points of smooth projective varieties
(`NonsingularCompletions.lean`). The Künneth formula makes it multiplicative
(`NonsingularProducts.lean`), and it is unique because these sets generate `K RVar_R`.

The generation statements used in Remark 3.24 and Corollary 3.27 follow from the same inputs.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3

open AlgebraicGeometry CategoryTheory
open AlgebraicSets SemialgebraicHomology SmoothProjectiveModels

namespace Theorem323

section Point

variable {R : Type} [Field R]

private theorem vanishingIdeal_zero : vanishingIdeal ({0} : Set (Fin 0 → R)) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hp) 0 rfl
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
  simpa using h

private theorem dim_zero : dim ({0} : Set (Fin 0 → R)) = 0 := by
  unfold dim coordinateRing
  rw [vanishingIdeal_zero, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    ringKrullDim_eq_of_ringEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0))]
  exact ringKrullDim_eq_zero_of_field R

variable [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R]

omit [IsStrictOrderedRing R] in
/-- The one-point set `R^0` is a closed bounded nonsingular algebraic set. -/
theorem isClosedBoundedNonsingular_zero :
    IsClosedBoundedNonsingularAlgebraicSet ({0} : Set (Fin 0 → R)) where
  algebraic := by
    unfold IsAlgebraicSet
    ext x
    simp [Subsingleton.elim x 0]
  isClosed := isClosed_singleton
  isBounded := ⟨0, le_rfl, fun _ _ j => j.elim0⟩
  pureDim := ⟨0, dim_zero, fun _ _ => Nat.add_zero _ ▸ Module.finrank_zero_of_subsingleton⟩

end Point

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

omit [IsRealClosed R] in
/-- The Poincaré polynomial of a point is `1`. -/
theorem poincareF2_zero : poincareF2
    (isClosedBoundedNonsingular_zero (R := R)).algebraic.toSemialgebraic = 1 := by
  ext i
  rw [coeff_poincareF2, bettiF2_point _ 0 rfl]
  rcases i with _ | i
  · simp
  · simp [Polynomial.coeff_one]

/-- An additive map on the real-point Grothendieck ring with the Poincaré polynomials as values on the
closed bounded nonsingular algebraic sets gives Theorem 3.23, when these sets generate the ring and
the Poincaré polynomial is multiplicative on products. -/
theorem of_additive [Semialgebraic.TarskiSeidenberg R] (H : HomologyTheorems R)
    (hgen : ClosedBoundedNonsingularGeneration R) (β : RealVariety.K R →+ Polynomial ℤ)
    (hβ : ∀ (n : ℕ) (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V),
      β (algebraicSetClass V) = poincareF2 hV.algebraic.toSemialgebraic)
    (hmul : ∀ x ∈ Remark324.normalizingClasses R, ∀ y ∈ Remark324.normalizingClasses R,
      β (x * y) = β x * β y) : Theorem323Statement R := by
  have hvanish (n : ℕ) (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V)
      (i : ℕ) (hi : n < i) : Subsingleton (homologyF2 hV.algebraic.toSemialgebraic i) :=
    H.vanishesAboveAmbient _ ⟨hV.isClosed, hV.isBounded⟩ i hi
  have hcoeff (n : ℕ) (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V)
      (i : ℕ) : (poincareF2 hV.algebraic.toSemialgebraic).coeff i =
        (bettiF2 hV.algebraic.toSemialgebraic i : ℤ) := by
    rw [coeff_poincareF2]
    change (if i ≤ n then _ else 0) = _
    split_ifs with hi
    · rfl
    · let := hvanish n V hV i (Nat.lt_of_not_ge hi)
      simp [bettiF2, Module.finrank_zero_of_subsingleton]
  have hone : β 1 = 1 := by
    rw [← CircleValues.algebraicSetClass_singleton (0 : Fin 0 → R),
      hβ 0 _ isClosedBoundedNonsingular_zero, poincareF2_zero]
  obtain ⟨F, hF⟩ := AdditiveInvariants.ringHom_of_generators _ hgen β hone hmul
  refine ⟨fun n V hV i => H.finite _ ⟨hV.isClosed, hV.isBounded⟩ i, hvanish, F, ?_, fun G hG => ?_⟩
  · intro n V hV i
    rw [hF, hβ n V hV, hcoeff n V hV]
  · have h : G.toAddMonoidHom = F.toAddMonoidHom := by
      refine AddMonoidHom.eq_of_eqOn_dense hgen ?_
      rintro _ ⟨n, V, hV, rfl⟩
      ext i
      change (G (algebraicSetClass V)).coeff i = (F (algebraicSetClass V)).coeff i
      rw [hG n V hV i, hF, hβ n V hV, hcoeff n V hV]
    exact RingHom.ext fun x => DFunLike.congr_fun h x

end Theorem323

section Generation

variable (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

/-- The classes of the closed bounded nonsingular algebraic sets generate `K RVar_R` additively: the
smooth projective varieties generate, and the real points of each of them form such a set or are
empty. -/
theorem closedBoundedNonsingularGeneration_of_presentation (hB : BlowupPresentation R) :
    ClosedBoundedNonsingularGeneration R := by
  refine top_le_iff.mp ((AdditiveInvariants.closure_cls_eq_top hB.generate).symm.le.trans
    (AddSubgroup.closure_mono ?_))
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨_, (model X).carrier,
    isClosedBoundedNonsingular (model X) (model_isClosedBounded X).isBounded hX, (model X).cls_eq⟩

end Generation

/-- The classes of the real points of smooth projective real varieties generate `K RVar`. -/
theorem smoothProjectiveRealPointGeneration_of_presentation (hB : BlowupPresentation ℝ) :
    SmoothProjectiveRealPointGeneration := by
  refine top_le_iff.mp ((AdditiveInvariants.closure_cls_eq_top hB.generate).symm.le.trans
    (AddSubgroup.closure_mono ?_))
  rintro _ ⟨X, _, rfl⟩
  obtain ⟨n, i, hi, hbase⟩ := X.projective
  refine ⟨⟨X.X, X.smooth, n, i, hi, ?_⟩, rfl⟩
  have h : (SmoothProjectiveGeometry.projectiveDegreeZero n).symm.toRingHom =
      ProjectiveVariety.constants ℝ n := by
    refine RingHom.ext fun r => ?_
    exact (SmoothProjectiveGeometry.projectiveDegreeZero n).symm_apply_eq.mpr
      (MvPolynomial.constantCoeff_C (Fin (n + 1)) r).symm
  rw [← hbase]
  unfold SmoothProjectiveGeometry.projectiveToBase ProjectiveVariety.spaceToBase
  rw [h]

/-- **Theorem 3.23**, existence and uniqueness of the virtual Poincaré polynomial over a real closed
field `R`, from the blow-up presentation of the Grothendieck group, smooth projective
compactifications, the theorems on semialgebraic homology and the closedness of images. -/
theorem theorem323_of_presentation {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [TopologicalSpace R] [OrderTopology R] [Semialgebraic.TarskiSeidenberg R]
    (hB : BlowupPresentation R) (hC : SmoothCompactification R) (H : HomologyTheorems R)
    (hI : ClosedBoundedImages R) : Theorem323Statement R := by
  obtain ⟨φ, hφ⟩ := hB.extend (Polynomial ℤ) polynomial
    (fun _ _ h => polynomial_eq_of_iso H h) (polynomial_modification H hI)
  obtain ⟨β, hβ⟩ := AdditiveInvariants.exists_descent φ
    (AdditiveInvariants.map_eq_zero_of_isEmpty_point hC φ
      (fun X hX => (hφ X).trans (polynomial_eq_zero X hX)) isEmpty_point_of_openObject)
  have hvalue (n : ℕ) (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V) :
      β (algebraicSetClass V) = Theorem323.poincareF2 hV.algebraic.toSemialgebraic :=
    mem_and_poincare H hI hC β (fun X => (hβ X.X).trans (hφ X)) hV
  refine Theorem323.of_additive H (closedBoundedNonsingularGeneration_of_presentation R hB) β hvalue ?_
  rintro _ ⟨n, V, hV, rfl⟩ _ ⟨m, V', hV', rfl⟩
  rw [← algebraicSetClass_productSet, hvalue n V hV, hvalue m V' hV',
    hvalue _ _ (hV.productSet hV'), Theorem323.poincareF2_productSet H hV hV']

/-- The normalization of **Theorem 3.23** on nonsingular sets whose components have different
dimensions. A closed bounded algebraic set `V` that is a finite disjoint union of closed bounded
nonsingular algebraic sets, each of pure dimension, has its Poincaré polynomial as the value of
`β^R`. -/
theorem betaR_iUnion {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [TopologicalSpace R] [OrderTopology R] [Semialgebraic.TarskiSeidenberg R]
    (h : Theorem323Statement R) (H : HomologyTheorems R) {n s : ℕ} {V : Set (Fin n → R)}
    (hV : IsAlgebraicSet V) (hb : IsCoordinateBounded V) (C : Fin s → Set (Fin n → R))
    (hC : ∀ j, IsClosedBoundedNonsingularAlgebraicSet (C j))
    (hdisj : Pairwise fun j k => Disjoint (C j) (C k)) (hUnion : (⋃ j, C j) = V) :
    betaR h (algebraicSetClass V) = Theorem323.poincareF2 hV.toSemialgebraic := by
  have hsum : betaR h (∑ j, algebraicSetClass (C j)) = ∑ j, betaR h (algebraicSetClass (C j)) :=
    map_sum (betaR h).toAddMonoidHom (fun j => algebraicSetClass (C j)) Finset.univ
  rw [AlgebraicSetUnions.algebraicSetClass_iUnion C hV (fun j => (hC j).algebraic) hdisj hUnion,
    hsum, AlgebraicSetUnions.poincareF2_iUnion H C hV (fun j => (hC j).algebraic) hdisj hUnion hb
      fun j => (hC j).isBounded]
  exact Finset.sum_congr rfl fun j _ => betaR_poincare h (C j) (hC j)

end MotivicMilnor.Section3
