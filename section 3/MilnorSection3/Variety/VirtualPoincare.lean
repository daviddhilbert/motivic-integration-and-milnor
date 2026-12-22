import MilnorSection3.Variety.RealPointQuotient
import MilnorSection3.Variety.AffineRealDescent
import HilbertMathlib.Foundation.Valuation.CoordinateDerivations
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Section 3 · Remark 3.11: the virtual Poincaré polynomial

Formalization of Remark 3.11 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file states the theorem of McCrory and Parusiński and draws its consequences. The theorem is
derived in `Poincare/Theorem323.lean` as the case `R = ℝ` of Theorem 3.23, which is proved in
`Poincare/Theorem323Proof.lean`. The statement uses:

* compact nonsingular real algebraic sets `V ⊆ ℝ^n` in the sense of Bochnak–Coste–Roy
  (`IsCompactNonsingularAlgebraicSet`): `V` is the zero set of its vanishing ideal `I(V)`, compact for
  the Euclidean topology, and at every point `x ∈ V` the gradients at `x` of the polynomials of `I(V)`
  span a space of dimension `n − dim V`, where `dim V` is the Krull dimension of `ℝ[x]/I(V)`
  ([BCR, Definition 3.3.9, Proposition 3.3.10]);
* their class `algebraicSetClass V ∈ K RVar`: the class of the reduced affine variety
  `Spec ℝ[x]/I(V)` over `ℝ`, whose real points are `V`, in the quotient presentation `KRVar` of
  `K RVar` (`Variety/RealPointQuotient.lean`);
* the mod-2 Betti numbers `bettiF2 V i = dim_{𝔽₂} H_i(V; 𝔽₂)` of `V` with its subspace topology,
  through Mathlib's singular homology functor (`AlgebraicTopology.singularHomologyFunctor`), and the
  Poincaré polynomial `poincareF2 V = ∑_{i ≤ n} bettiF2 V i · u^i`;
* `McCroryParusinskiTheorem : Prop`, the existence and uniqueness statement of the remark, and from it the homomorphism `beta h : KRVar →+* ℤ[u]` with its normalization and
  uniqueness (`remark_3_11`).

Differences from the paper's wording, recorded in the docstrings:

* Compact nonsingular real varieties are taken as pure-dimensional compact nonsingular real
  algebraic subsets of some `ℝ^n` (quasi-projective real algebraic varieties are affine,
  [BCR, Theorem 3.4.4]; a compact nonsingular real algebraic set is the disjoint union of its
  pure-dimensional parts, which are algebraic, so the normalization on all compact nonsingular sets
  is equivalent to the normalization on the pure-dimensional ones, by additivity);
* the Poincaré polynomial is summed over `i ≤ n`: `H_i(V; 𝔽₂) = 0` for `i > dim V` since `V` is a
  compact manifold of dimension `dim V ≤ n`, so this is the paper's sum over `i ∈ ℕ`.

## Namespace conventions

* Auxiliary definitions and lemmas live in `MotivicMilnor.Section3.VirtualPoincare`.
* The named hypothesis, `beta` and `remark_3_11` live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical CategoryTheory

namespace MotivicMilnor.Section3

namespace VirtualPoincare

variable {n : ℕ}

/-- The vanishing ideal `I(V) ⊆ ℝ[x_0, …, x_{n-1}]` of a subset `V ⊆ ℝ^n`. -/
abbrev vanishingIdealR (V : Set (Fin n → ℝ)) : Ideal (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.vanishingIdeal ℝ V

/-- `V ⊆ ℝ^n` is a real algebraic set: the zero set of its vanishing ideal (equivalently, of some set
of real polynomials). -/
def IsAlgebraicSet (V : Set (Fin n → ℝ)) : Prop :=
  MvPolynomial.zeroLocus ℝ (vanishingIdealR V) = V

theorem isAlgebraicSet_iff_exists (V : Set (Fin n → ℝ)) :
    IsAlgebraicSet V ↔ ∃ I : Ideal (MvPolynomial (Fin n) ℝ), MvPolynomial.zeroLocus ℝ I = V := by
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨I, rfl⟩
    apply le_antisymm
    · exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus I)
    · exact MvPolynomial.zeroLocus_vanishingIdeal_le _

/-- The vanishing ideal of any set is radical. -/
theorem vanishingIdealR_isRadical (V : Set (Fin n → ℝ)) : (vanishingIdealR V).IsRadical := by
  intro p ⟨k, hk⟩
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hk ⊢
  intro x hx
  have h := hk x hx
  rw [map_pow] at h
  exact pow_eq_zero_iff (by rintro rfl; simp at h) |>.mp h

/-- The coordinate ring `ℝ[x]/I(V)` of `V`. -/
abbrev coordinateRing (V : Set (Fin n → ℝ)) : Type :=
  MvPolynomial (Fin n) ℝ ⧸ vanishingIdealR V

instance (V : Set (Fin n → ℝ)) : IsReduced (coordinateRing V) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (vanishingIdealR_isRadical V)

instance (V : Set (Fin n → ℝ)) : Algebra.FiniteType ℝ (coordinateRing V) :=
  Algebra.FiniteType.trans (S := MvPolynomial (Fin n) ℝ) inferInstance inferInstance

/-- The dimension of `V`: the Krull dimension of its coordinate ring `ℝ[x]/I(V)`. -/
def dim (V : Set (Fin n → ℝ)) : WithBot ℕ∞ :=
  ringKrullDim (coordinateRing V)

/-- The gradient at `x` of a real polynomial. -/
def gradient (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => MvPolynomial.eval x (MvPolynomial.pderiv j p)

/-- The rank at `x` of the Jacobian matrix of (generators of) `I(V)`: the dimension of the span of the
gradients at `x` of all polynomials vanishing on `V`. -/
def jacobianRank (V : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ ((fun p => gradient p x) '' (vanishingIdealR V : Set (MvPolynomial (Fin n) ℝ))))

/-- **Compact nonsingular real algebraic sets** (pure-dimensional), in the sense of
Bochnak–Coste–Roy: `V ⊆ ℝ^n` is algebraic, compact for the Euclidean topology, of dimension `d`, and
nonsingular at each of its points: the gradients at `x` of the polynomials vanishing on `V` span a space
of dimension `n − d` ([BCR, Definition 3.3.9]). -/
structure IsCompactNonsingularAlgebraicSet (V : Set (Fin n → ℝ)) : Prop where
  algebraic : IsAlgebraicSet V
  compact : IsCompact V
  pureDim : ∃ d : ℕ, dim V = d ∧ ∀ x ∈ V, jacobianRank V x + d = n

/-- The reduced affine variety `Spec ℝ[x]/I(V)` over `ℝ`, whose real points are `V`. -/
def algebraicSetVariety (V : Set (Fin n → ℝ)) : Variety.Object ℝ :=
  Variety.AffineRealDescent.specVarietyOfRealAlgebra (coordinateRing V)

/-- The class of a real algebraic set `V ⊆ ℝ^n` in `K RVar` (in the quotient presentation `KRVar`):
the class of the real variety `Spec ℝ[x]/I(V)`, whose real points are `V`. -/
def algebraicSetClass (V : Set (Fin n → ℝ)) : KRVar :=
  XiR (Variety.cls (algebraicSetVariety V))

/-- The mod-2 singular homology `H_i(V; 𝔽₂)` of `V ⊆ ℝ^n` with its subspace topology, as an
`𝔽₂`-module (Mathlib's singular homology functor with coefficients in `𝔽₂`). -/
def homologyF2 (V : Set (Fin n → ℝ)) (i : ℕ) : ModuleCat.{0} (ZMod 2) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) i).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of V)

/-- The mod-2 Betti number `dim_{𝔽₂} H_i(V; 𝔽₂)`. -/
def bettiF2 (V : Set (Fin n → ℝ)) (i : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (homologyF2 V i)

/-- The Poincaré polynomial `∑_{i ≤ n} dim H_i(V; 𝔽₂) u^i` of `V ⊆ ℝ^n` (for compact nonsingular `V`
the homology vanishes above `dim V ≤ n`, so this is the sum over all `i ∈ ℕ`). -/
def poincareF2 (V : Set (Fin n → ℝ)) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (bettiF2 V i : ℤ)

/-- A ring homomorphism `K RVar → ℤ[u]` coincides with the Poincaré polynomial on compact nonsingular
real algebraic sets. -/
def Normalizes (β : KRVar →+* Polynomial ℤ) : Prop :=
  ∀ (n : ℕ) (V : Set (Fin n → ℝ)), IsCompactNonsingularAlgebraicSet V →
    β (algebraicSetClass V) = poincareF2 V

end VirtualPoincare

open VirtualPoincare

/-- The statement of **Remark 3.11** (McCrory–Parusiński, *Virtual Betti numbers of
real algebraic varieties*, C. R. Math. Acad. Sci. Paris 336 (2003), no. 9, 763–768, Theorem 1.1).

Stated with `K RVar` in the quotient presentation `KRVar` and the normalization on pure-dimensional
compact nonsingular real algebraic subsets of `ℝ^n` (see the module docstring). It is derived from
Theorem 3.23 in `Poincare/Theorem323.lean` (`mcCroryParusinskiTheorem_of_theorem323`). -/
structure McCroryParusinskiTheorem : Prop where
  /-- Existence and uniqueness of the virtual Poincaré polynomial. -/
  existsUnique : ∃! β : KRVar →+* Polynomial ℤ, Normalizes β

/-- **Remark 3.11**: the virtual Poincaré polynomial `β : K RVar → ℤ[u]`, given by the theorem. -/
def beta (h : McCroryParusinskiTheorem) : KRVar →+* Polynomial ℤ :=
  Classical.choose h.existsUnique.exists

/-- **Remark 3.11**: `β` coincides with the Poincaré polynomial on compact nonsingular real algebraic
sets. -/
theorem beta_normalizes (h : McCroryParusinskiTheorem) : Normalizes (beta h) :=
  Classical.choose_spec h.existsUnique.exists

/-- **Remark 3.11**: uniqueness of `β`. -/
theorem beta_unique (h : McCroryParusinskiTheorem) {β : KRVar →+* Polynomial ℤ}
    (hβ : Normalizes β) : β = beta h :=
  h.existsUnique.unique hβ (beta_normalizes h)

/-- **Remark 3.11** in the paper's form. -/
theorem remark_3_11 (h : McCroryParusinskiTheorem) :
    ∃! β : KRVar →+* Polynomial ℤ, Normalizes β :=
  h.existsUnique

end MotivicMilnor.Section3
