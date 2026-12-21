import MilnorSection3.Poincare.RealClosedQELanguage
import MilnorSection3.Poincare.Semialgebraic

/-!
# Quantifier-free ordered-ring formulas as semialgebraic formulas

The semialgebraic sets used in §3.5 can be described by quantifier-free ordered-ring
formulas with parameters. In this direction of the dictionary, terms give polynomials,
and an order atom is expressed by the negation of a strict polynomial inequality.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3

open FirstOrder FirstOrder.Language

namespace RealClosedQEDictionary

variable {R : Type} [Field R] [LinearOrder R] {n : ℕ} {α : Type}

/-- Interpret the ring operations of a term in the polynomial ring, starting from polynomial
values for its variables. -/
private def termPolynomial (v : α → MvPolynomial (Fin n) R) :
    orderedRingLanguage.Term α → MvPolynomial (Fin n) R
  | .var i => v i
  | .func (.inl .add) ts => termPolynomial v (ts 0) + termPolynomial v (ts 1)
  | .func (.inl .mul) ts => termPolynomial v (ts 0) * termPolynomial v (ts 1)
  | .func (.inl .neg) ts => -termPolynomial v (ts 0)
  | .func (.inl .zero) _ => 0
  | .func (.inl .one) _ => 1
  | .func (.inr f) _ => nomatch f

/-- Evaluating a term's polynomial agrees with realizing the term at the evaluated variables. -/
private theorem eval_termPolynomial (v : α → MvPolynomial (Fin n) R)
    (t : orderedRingLanguage.Term α) (x : Fin n → R) :
    MvPolynomial.eval x (termPolynomial v t) =
      t.realize (fun i => MvPolynomial.eval x (v i)) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rcases f with f | f
    · cases f <;>
        simp only [termPolynomial, map_add, map_mul, map_neg, map_zero, map_one, ih] <;>
        rfl
    · cases f

/-- Polynomial assignments to all variables of a quantifier-free formula give a semialgebraic
formula with the same truth set. -/
private theorem exists_formula [IsStrictOrderedRing R] {l : ℕ}
    {φ : orderedRingLanguage.BoundedFormula α l} (hφ : φ.IsQF)
    (v : α → MvPolynomial (Fin n) R) (w : Fin l → MvPolynomial (Fin n) R) :
    ∃ ψ : Semialgebraic.Formula R n, ∀ x, ψ.holds x ↔
      φ.Realize (fun i => MvPolynomial.eval x (v i)) (fun i => MvPolynomial.eval x (w i)) := by
  have eval_term (t : orderedRingLanguage.Term (α ⊕ Fin l)) (x : Fin n → R) :
      MvPolynomial.eval x (termPolynomial (Sum.elim v w) t) =
        t.realize (Sum.elim (fun i => MvPolynomial.eval x (v i))
          (fun i => MvPolynomial.eval x (w i))) := by
    rw [eval_termPolynomial]
    congr 1
    exact funext (fun i => by cases i <;> rfl)
  induction hφ with
  | falsum =>
    exact ⟨.neg (.zero 0), fun x => by simp [BoundedFormula.Realize]⟩
  | of_isAtomic h =>
    cases h with
    | equal t u =>
      refine ⟨.zero (termPolynomial (Sum.elim v w) t - termPolynomial (Sum.elim v w) u), ?_⟩
      intro x
      simp [eval_term, sub_eq_zero]
    | rel r ts =>
      rcases r with r | r
      · cases r
      · cases r
        refine ⟨.neg (.pos (termPolynomial (Sum.elim v w) (ts 0) -
          termPolynomial (Sum.elim v w) (ts 1))), ?_⟩
        intro x
        simp only [Semialgebraic.Formula.holds, map_sub, eval_term, not_lt, sub_nonpos]
        rfl
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁⟩ := ih₁
    obtain ⟨ψ₂, h₂⟩ := ih₂
    refine ⟨.neg (.and ψ₁ (.neg ψ₂)), fun x => ?_⟩
    simp [h₁, h₂, not_and]

end RealClosedQEDictionary

namespace Semialgebraic.Formula

/-- A quantifier-free ordered-ring formula with parameters describes a semialgebraic set in
the sense used in Theorem 3.23. Its truth set is expressed by a Boolean combination of
polynomial equations and strict inequalities. Parameter values and affine coordinates occupy
the left and right summands of the free variables. The translation works over every ordered
field. -/
theorem exists_of_isQF {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (φ : orderedRingLanguage.Formula (R ⊕ Fin n)) (hφ : φ.IsQF) :
    ∃ ψ : Semialgebraic.Formula R n, ∀ x, ψ.holds x ↔ φ.Realize (Sum.elim id x) := by
  obtain ⟨ψ, hψ⟩ := RealClosedQEDictionary.exists_formula hφ
    (Sum.elim MvPolynomial.C MvPolynomial.X) Fin.elim0
  refine ⟨ψ, fun x => (hψ x).trans ?_⟩
  have hv : (fun i => MvPolynomial.eval x (Sum.elim MvPolynomial.C MvPolynomial.X i)) =
      Sum.elim id x := by
    funext i
    cases i <;> simp
  rw [hv, Language.Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end Semialgebraic.Formula

end MotivicMilnor.Section3
