import MilnorSection3.Poincare.BaseChangeReal
import MilnorSection3.Poincare.RealClosedQELanguage
import HilbertMathlib.Foundation.ModelTheory.PolynomialTerms

/-!
# Semialgebraic formulas in the language of ordered rings

The polynomial sign conditions in Section 3.5 become equalities and order comparisons of
first-order terms. Coefficients are represented by free variables, with an assignment that
interprets them either in the ground field or in an extension.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3.RealClosedQESemialgebraic

open FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 (polynomialTerm polynomialTerm_realize)
open Semialgebraic

private abbrev includeRing : Language.ring →ᴸ orderedRingLanguage := LHom.sumInl

private def orderedPolynomialTerm {R : Type} [Field R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) : orderedRingLanguage.Term (R ⊕ Fin n) :=
  includeRing.onTerm (polynomialTerm p)

private def zeroTerm {α : Type} : orderedRingLanguage.Term α :=
  includeRing.onTerm (0 : Language.ring.Term α)

private def leFormula {α : Type} (t u : orderedRingLanguage.Term α) :
    orderedRingLanguage.Formula α :=
  Relations.formula₂ (L := orderedRingLanguage) Language.leSymb t u

/-- Express a semialgebraic formula from Section 3.5 in the ordered-ring language used in
[BCR, Theorem 2.2.1]. Left-hand free variables name coefficients and right-hand free variables
are coordinates. Strict positivity is expressed as the negation of a weak inequality. -/
def toFirstOrder {R : Type} [Field R] {n : ℕ} :
    Formula R n → orderedRingLanguage.Formula (R ⊕ Fin n)
  | .zero p => (orderedPolynomialTerm p).equal zeroTerm
  | .pos p => (leFormula (orderedPolynomialTerm p) zeroTerm).not
  | .and φ ψ => toFirstOrder φ ⊓ toFirstOrder ψ
  | .neg φ => (toFirstOrder φ).not

/-- The ordered-ring formula representing a semialgebraic formula has no quantifiers. -/
theorem toFirstOrder_isQF {R : Type} [Field R] {n : ℕ} (φ : Formula R n) :
    (toFirstOrder φ).IsQF := by
  induction φ with
  | zero p => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | pos p => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  | and φ ψ hφ hψ => exact hφ.inf hψ
  | neg φ hφ => exact hφ.not

private theorem realize_orderedPolynomialTerm {R : Type} [Field R] {n : ℕ} (S : Type)
    [Field S] [LinearOrder S] (p : MvPolynomial (Fin n) R) (f : R →+* S) (x : Fin n → S) :
    (orderedPolynomialTerm p).realize (Sum.elim f x) = p.eval₂ f x := by
  let := FirstOrder.Ring.compatibleRingOfRing S
  let := Language.orderStructure S
  rw [orderedPolynomialTerm, LHom.realize_onTerm]
  exact polynomialTerm_realize p S f x

private theorem realize_zeroTerm {α S : Type} [Field S] [LinearOrder S] (v : α → S) :
    (zeroTerm (α := α)).realize v = 0 := by
  let := FirstOrder.Ring.compatibleRingOfRing S
  let := Language.orderStructure S
  rw [zeroTerm, LHom.realize_onTerm, FirstOrder.Ring.realize_zero]

private theorem realize_leFormula {α S : Type} [Field S] [LinearOrder S]
    (t u : orderedRingLanguage.Term α) (v : α → S) :
    (leFormula t u).Realize v ↔ t.realize v ≤ u.realize v := by
  simp [leFormula]

/-- Under coefficient extension as used in Remark 3.24, realizing the ordered-ring translation
interprets the parameters through the algebra map and gives the extended semialgebraic set. -/
theorem realize_toFirstOrder {R : Type} [Field R] {n : ℕ} (φ : Formula R n) (S : Type)
    [Field S] [LinearOrder S] [Algebra R S] (x : Fin n → S) :
    (toFirstOrder φ).Realize (Sum.elim (algebraMap R S) x) ↔ (φ.baseChange S).holds x := by
  induction φ with
  | zero p =>
    simp [toFirstOrder, Formula.baseChange, realize_orderedPolynomialTerm, realize_zeroTerm,
      MvPolynomial.eval_map]
  | pos p =>
    simp [toFirstOrder, Formula.baseChange, realize_leFormula, realize_orderedPolynomialTerm,
      realize_zeroTerm, MvPolynomial.eval_map]
  | and φ ψ hφ hψ => simp [toFirstOrder, Formula.baseChange, hφ, hψ]
  | neg φ hφ => simp [toFirstOrder, Formula.baseChange, hφ]

/-- Over the original coefficient field the interpretation of the ordered-ring translation
recovers the given semialgebraic formula. -/
theorem realize_toFirstOrder_self {R : Type} [Field R] [LinearOrder R] {n : ℕ}
    (φ : Formula R n) (x : Fin n → R) :
    (toFirstOrder φ).Realize (Sum.elim id x) ↔ φ.holds x := by
  have hbase : (φ.baseChange R).holds x ↔ φ.holds x := by
    induction φ <;> simp [Formula.baseChange, Algebra.algebraMap_self, MvPolynomial.map_id, *]
  exact (realize_toFirstOrder φ R x).trans hbase

end MotivicMilnor.Section3.RealClosedQESemialgebraic
