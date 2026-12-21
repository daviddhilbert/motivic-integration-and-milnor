import MilnorSection3.Poincare.Theorem323
import MilnorSection3.Poincare.BaseChange
import MilnorSection3.Variety.RealPointComparison

/-!
# Remark 3.24 · Real points under real closed field extension

The extension of a variety induces a map on the real-point quotient Grothendieck rings.
To descend the scheme-theoretic base change, it suffices to reflect the existence of rational
points. An extension-valued point lies in an affine chart, whose points are solutions to a
finite system of polynomial equations. The needed reflection is the semialgebraic transfer
principle for real closed fields ([BCR, Proposition 5.2.3]), stated as a named hypothesis.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3

section Coefficients

variable {R : Type} (S : Type) [Field R] [Field S] [Algebra R S] {n : ℕ}

/-- The defining semialgebraic formula after extension of coefficients, as used for scalar
extension in Remark 3.24. The formula keeps the number and order of its free coordinates. -/
def Semialgebraic.Formula.baseChange : Semialgebraic.Formula R n → Semialgebraic.Formula S n
  | .zero p => .zero (MvPolynomial.map (algebraMap R S) p)
  | .pos p => .pos (MvPolynomial.map (algebraMap R S) p)
  | .and φ ψ => .and (baseChange φ) (baseChange ψ)
  | .neg φ => .neg (baseChange φ)

end Coefficients

/-- The nonemptiness transfer needed in Remark 3.24, stated as a named hypothesis
([BCR, Proposition 5.2.3]). If a finite Boolean combination of equations and strict inequalities
over `R` has a solution after extension to `S`, it has a solution over `R`. The existing
`TarskiSeidenberg` hypothesis expresses closure under projection within one field, and supplies
no compatibility of its projections with coefficient extension. -/
class Semialgebraic.RealClosedFieldTransfer (R S : Type) [Field R] [Field S]
    [LinearOrder R] [LinearOrder S] [IsStrictOrderedRing R] [IsStrictOrderedRing S]
    [IsRealClosed R] [IsRealClosed S] [Algebra R S] : Prop where
  /-- A witness over the larger real closed field implies existence of a witness over the base
  field for the same formula. -/
  reflect_nonempty {n : ℕ} (φ : Semialgebraic.Formula R n) :
    (∃ x, (φ.baseChange S).holds x) → ∃ x, φ.holds x

namespace BaseChangeReal

open Semialgebraic

variable {R S : Type} [Field R] [Field S] [Algebra R S]

/-- The algebra map of ordered fields with real closed source preserves the given order. -/
theorem strictMono_algebraMap [LinearOrder R] [LinearOrder S] [IsStrictOrderedRing R]
    [IsStrictOrderedRing S] [IsRealClosed R] : StrictMono (algebraMap R S) := by
  have hmono : Monotone (algebraMap R S) := by
    intro x y hxy
    have h : IsSquare (algebraMap R S (y - x)) :=
      (IsRealClosed.nonneg_iff_isSquare.mp (sub_nonneg.mpr hxy)).map _
    exact sub_nonneg.mp (by simpa only [map_sub] using h.nonneg)
  exact hmono.strictMono_of_injective (algebraMap R S).injective

/-- A finite conjunction of vanishing tests on a list of polynomials. -/
def equationsFormula {n : ℕ} : List (MvPolynomial (Fin n) R) → Formula R n
  | [] => .zero 0
  | p :: ps => .and (.zero p) (equationsFormula ps)

theorem holds_equationsFormula [LinearOrder R] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) R)) (x : Fin n → R) :
    (equationsFormula ps).holds x ↔ ∀ p ∈ ps, MvPolynomial.eval x p = 0 := by
  induction ps with
  | nil => simp [equationsFormula]
  | cons p ps ih => simp [equationsFormula, ih]

theorem holds_baseChange_equationsFormula [LinearOrder S] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) R))
    (x : Fin n → S) :
    ((equationsFormula ps).baseChange S).holds x ↔ ∀ p ∈ ps, MvPolynomial.aeval x p = 0 := by
  induction ps with
  | nil => simp [equationsFormula, Formula.baseChange]
  | cons p ps ih =>
    simp [equationsFormula, Formula.baseChange, MvPolynomial.aeval_def, ih]

open Variety.RealPointComparison

variable [LinearOrder R] [LinearOrder S] [IsStrictOrderedRing R] [IsStrictOrderedRing S]
  [IsRealClosed R] [IsRealClosed S]

theorem exists_algHom_of_exists_algHom [RealClosedFieldTransfer R S]
    (A : Type) [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (f : A →ₐ[R] S) : Nonempty (A →ₐ[R] R) := by
  classical
  let P := defaultFiniteAffinePresentation (k := R) A
  let φ := equationsFormula P.equations.toList
  let x (i : Fin P.arity) := f (P.quotient (MvPolynomial.X i))
  have hEval : MvPolynomial.aeval x = f.comp P.quotient :=
    (MvPolynomial.aeval_unique (f.comp P.quotient)).symm
  have hx : (φ.baseChange S).holds x := by
    apply (holds_baseChange_equationsFormula P.equations.toList x).mpr
    intro p hp
    have hp' : p ∈ RingHom.ker P.quotient.toRingHom := by
      rw [P.kernel]
      exact Ideal.subset_span (Finset.mem_toList.mp hp)
    rw [hEval, AlgHom.comp_apply, show P.quotient p = 0 from hp', map_zero]
  obtain ⟨y, hy⟩ := RealClosedFieldTransfer.reflect_nonempty φ ⟨x, hx⟩
  exact ⟨P.pointEquiv.symm ⟨y, fun p hp =>
    (holds_equationsFormula P.equations.toList y).mp hy p (Finset.mem_toList.mpr hp)⟩⟩

theorem exists_point_of_affine_fieldPoint [RealClosedFieldTransfer R S]
    (X : Variety.Object R) [IsAffine X.scheme] (p : Variety.FieldPoint X S) :
    Nonempty (Variety.Point X) := by
  let := coordinateAlgebra X
  let := coordinateAlgebra_finiteType X
  let p' : {q : Spec (.of S) ⟶ Spec (.of Γ(X.scheme, ⊤)) //
      q ≫ Spec.algebraMap R Γ(X.scheme, ⊤) = Spec.algebraMap R S} :=
    ⟨p.val ≫ X.scheme.isoSpec.hom, by
      rw [Category.assoc, coordinateIso_overBase X]
      exact p.property⟩
  obtain ⟨f⟩ := exists_algHom_of_exists_algHom Γ(X.scheme, ⊤) (Spec.homEquivAlgHom p')
  exact ⟨(affinePointEquiv X).symm f⟩

end BaseChangeReal

namespace Variety

variable {R S : Type} [Field R] [Field S] [LinearOrder R] [LinearOrder S]
  [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S] [Algebra R S]
  [Semialgebraic.RealClosedFieldTransfer R S]

/-- The point transfer used in Remark 3.24. An extension-valued point factors through an affine
chart. The finite equations of that chart have a solution over the ground field by the named
real closed field transfer principle, giving a ground-field point on the original variety. -/
theorem nonempty_point_of_fieldPoint (X : Object R) (p : FieldPoint X S) :
    Nonempty (Point X) := by
  let x : X.scheme := p.val (default : PrimeSpectrum S)
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := X.scheme) (x := x) (U := ⊤) (by trivial)
  let := openObject_isAffine X U hU
  let := openInclusion_isOpenImmersion X U
  let p' : FieldPoint (openObject X U) S :=
    (fieldPointImmersionEquiv (openInclusion X U) S).symm
      ⟨p, by rw [openInclusion_range]; exact hx⟩
  obtain ⟨q⟩ := BaseChangeReal.exists_point_of_affine_fieldPoint (openObject X U) p'
  exact ⟨pointMap (openInclusion X U) q⟩

/-- For the scalar extension in Remark 3.24, a variety with no ground-field points has no
extension-field points. The point equivalence for the reduced pullback identifies the latter
with extension-valued points of the original variety, to which transfer applies. -/
theorem isEmpty_point_baseChange (X : Object R) (hX : IsEmpty (Point X)) :
    IsEmpty (Point (baseChange S X)) :=
  ⟨fun p => (nonempty_point_of_fieldPoint X (baseChangePointEquiv S X p)).elim hX.false⟩

end Variety

namespace RealVariety

variable {R : Type} (S : Type) [Field R] [Field S] [LinearOrder R] [LinearOrder S]
  [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S] [Algebra R S]
  [Semialgebraic.RealClosedFieldTransfer R S]

/-- The scalar extension on the real-point Grothendieck rings in Remark 3.24. The ordinary
scalar-extension map descends to the real-point quotient since a class represented by a variety
without real points still has no real points after extension. -/
def baseChange : K R →+* K S :=
  lift ((realPoints S).comp (Variety.baseChangeHom S)) fun X hX => by
    rw [RingHom.comp_apply, Variety.baseChangeHom_cls, realPoints_cls]
    exact cls_eq_zero_of_isEmpty_point _ (Variety.isEmpty_point_baseChange X hX)

/-- The scalar extension on the quotient rings in Remark 3.24 commutes with the maps from
the ordinary Grothendieck rings. -/
theorem baseChange_comp_realPoints :
    (baseChange S).comp (realPoints R) = (realPoints S).comp (Variety.baseChangeHom S) := by
  ext x
  rfl

/-- The scalar extension on a class in Remark 3.24 is represented by the reduced base change
of the variety. -/
@[simp]
theorem baseChange_cls (X : Variety.Object R) :
    baseChange S (cls X) = cls (Variety.baseChange S X) := by
  change ((realPoints S).comp (Variety.baseChangeHom S)) (Variety.cls X) = _
  rw [RingHom.comp_apply, Variety.baseChangeHom_cls, realPoints_cls]

end RealVariety

end MotivicMilnor.Section3
