import MilnorSection4.PuiseuxEuler
import MilnorSection3.Poincare.RealClosedQELanguage

/-!
# Equivalence of two quantifier-elimination hypotheses for real closed fields

This module proves that the two formulations of quantifier elimination for real closed fields used
in Sections 3 and 4 are logically equivalent:

1. `MotivicMilnor.Section3.RealClosedQuantifierElimination`: every formula in the ordered-ring
   language (`+`, `*`, `-`, `0`, `1`, `≤`) over an arbitrary free-variable type `α : Type` is
   uniformly equivalent across all real closed fields in `Type` to a quantifier-free formula.
2. `GeneralizedEuler.Section2.EliminatesQuantifiers rcfTheory`: every formula with `Fin n`-indexed
   free variables in the ordered-field language (`0`, `1`, `⁻¹`, `-`, `*`, `≤`, with `0⁻¹ = 0`) is
   equivalent modulo `rcfTheory` to a quantifier-free formula.

The proof rests on two syntactic translations between the two languages:
* Ordered-ring terms and formulas translate directly into `orderedFieldLanguage`, expressing
  negation and addition via `0` and subtraction.
* Every `orderedFieldLanguage` term admits a finite quantifier-free piecewise representation as a
  quotient of ordered-ring terms with nonzero denominator (handling `0⁻¹ = 0` explicitly). Clearing
  denominators converts equality and order atoms into quantifier-free ordered-ring formulas, giving
  a quantifier-free-preserving translation of all `orderedFieldLanguage` formulas into
  `orderedRingLanguage`.

Combined with the correspondence between models of `rcfTheory` in `Type` and Mathlib's
`IsRealClosed` ordered fields (via `PuiseuxEuler`'s field and order reconstruction and
`isRealClosed_of_models_rcfTheory` / `models_rcfTheory_of_isRealClosed`), this yields both
implications.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open GeneralizedEuler.Section2
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4

namespace QEComparison

/-! ### Term and formula builders in `orderedRingLanguage` -/

/-- Constant `0` in `orderedRingLanguage`. -/
def ringZeroTerm {α : Type*} : orderedRingLanguage.Term α :=
  .func (.inl .zero) Fin.elim0

/-- Constant `1` in `orderedRingLanguage`. -/
def ringOneTerm {α : Type*} : orderedRingLanguage.Term α :=
  .func (.inl .one) Fin.elim0

/-- Negation `-u` in `orderedRingLanguage`. -/
def ringNegTerm {α : Type*} (u : orderedRingLanguage.Term α) : orderedRingLanguage.Term α :=
  .func (.inl .neg) ![u]

/-- Addition `u + v` in `orderedRingLanguage`. -/
def ringAddTerm {α : Type*} (u v : orderedRingLanguage.Term α) : orderedRingLanguage.Term α :=
  .func (.inl .add) ![u, v]

/-- Multiplication `u * v` in `orderedRingLanguage`. -/
def ringMulTerm {α : Type*} (u v : orderedRingLanguage.Term α) : orderedRingLanguage.Term α :=
  .func (.inl .mul) ![u, v]

/-- Subtraction `u - v`, expressed as `u + (-v)`, in `orderedRingLanguage`. -/
def ringSubTerm {α : Type*} (u v : orderedRingLanguage.Term α) : orderedRingLanguage.Term α :=
  ringAddTerm u (ringNegTerm v)

/-- Atomic order formula `u ≤ v` in `orderedRingLanguage`. -/
def ringLeForm {α : Type*} (u v : orderedRingLanguage.Term α) : orderedRingLanguage.Formula α :=
  Relations.formula (L := orderedRingLanguage) (.inr .le) ![u, v]

/-- Finite disjunction of a list of formulas in `orderedRingLanguage`. -/
def orListForm {α : Type*} : List (orderedRingLanguage.Formula α) → orderedRingLanguage.Formula α
  | [] => ⊥
  | φ :: l => φ ⊔ orListForm l

section RingTermRealize

variable {K : Type*} [Ring K] [LE K]

theorem realize_ringZeroTerm {α : Type*} (v : α → K) :
    (ringZeroTerm (α := α)).realize v = 0 := rfl

theorem realize_ringOneTerm {α : Type*} (v : α → K) :
    (ringOneTerm (α := α)).realize v = 1 := rfl

theorem realize_ringNegTerm {α : Type*} (u : orderedRingLanguage.Term α) (v : α → K) :
    (ringNegTerm u).realize v = -(u.realize v) := rfl

theorem realize_ringAddTerm {α : Type*} (u w : orderedRingLanguage.Term α) (v : α → K) :
    (ringAddTerm u w).realize v = u.realize v + w.realize v := rfl

theorem realize_ringMulTerm {α : Type*} (u w : orderedRingLanguage.Term α) (v : α → K) :
    (ringMulTerm u w).realize v = u.realize v * w.realize v := rfl

theorem realize_ringSubTerm {α : Type*} (u w : orderedRingLanguage.Term α) (v : α → K) :
    (ringSubTerm u w).realize v = u.realize v - w.realize v := by
  rw [ringSubTerm, realize_ringAddTerm, realize_ringNegTerm, sub_eq_add_neg]

theorem realize_ringLeForm {α : Type*} (u w : orderedRingLanguage.Term α) (v : α → K) :
    (ringLeForm u w).Realize v ↔ u.realize v ≤ w.realize v := by
  change Structure.RelMap (L := orderedRingLanguage) (.inr .le)
      (fun i => ((![u, w] i).relabel Sum.inl).realize (Sum.elim v default)) ↔ _
  simp only [Term.realize_relabel, Sum.elim_comp_inl]
  rfl

theorem ringLeForm_isQF {α : Type*} (u w : orderedRingLanguage.Term α) :
    (ringLeForm u w).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem orListForm_isQF {α : Type*} {l : List (orderedRingLanguage.Formula α)}
    (hl : ∀ φ ∈ l, φ.IsQF) : (orListForm l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons φ l ih =>
    exact (hl φ List.mem_cons_self).sup (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem realize_orListForm {α : Type*} (l : List (orderedRingLanguage.Formula α)) (v : α → K) :
    (orListForm l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil =>
    simp [orListForm]
  | cons φ l ih =>
    simp [orListForm, ih]

end RingTermRealize

/-- Relabeling a formula in `α ⊕ Fin k` by the identity produces a `k`-bounded formula in `α`
with the same realization on `(v, xs)`. -/
theorem realize_relabel_id_formula {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (φ : L.Formula (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (BoundedFormula.relabel (id : α ⊕ Fin k → α ⊕ Fin k) φ).Realize v xs ↔
      φ.Realize (Sum.elim v xs) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ id = Sum.elim v xs := by
    funext x
    cases x with
    | inl a => rfl
    | inr i => rfl
  have h2 : xs ∘ Fin.natAdd k = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [h1, h2]

/-! ### Translation from `orderedRingLanguage` to `orderedFieldLanguage` -/

/-- Translates a term of `orderedRingLanguage` into `orderedFieldLanguage`, rewriting negation and
addition in terms of `0` and subtraction. -/
def ringToFieldTerm {α : Type*} :
    orderedRingLanguage.Term α → orderedFieldLanguage.Term α
  | .var a => .var a
  | .func (.inl .add) ts => OrderedPuiseux.addTerm (ringToFieldTerm (ts 0)) (ringToFieldTerm (ts 1))
  | .func (.inl .mul) ts => OrderedPuiseux.mulTerm (ringToFieldTerm (ts 0)) (ringToFieldTerm (ts 1))
  | .func (.inl .neg) ts => OrderedPuiseux.negTerm (ringToFieldTerm (ts 0))
  | .func (.inl .zero) _ => OrderedPuiseux.zeroTerm
  | .func (.inl .one) _ => OrderedPuiseux.oneTerm
  | .func (.inr f) _ => nomatch f

theorem realize_ringToFieldTerm {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    [orderedFieldLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) terms)
    (t : orderedRingLanguage.Term α) (v : α → K) :
    (ringToFieldTerm t).realize v = t.realize v := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | add =>
        simp only [ringToFieldTerm, OrderedPuiseux.realize_addTerm hF, ih]
        rfl
      | mul =>
        simp only [ringToFieldTerm, OrderedPuiseux.realize_mulTerm hF, ih]
        rfl
      | neg =>
        simp only [ringToFieldTerm, OrderedPuiseux.realize_negTerm hF, ih]
        rfl
      | zero =>
        simp only [ringToFieldTerm, OrderedPuiseux.realize_zeroTerm hF]
        rfl
      | one =>
        simp only [ringToFieldTerm, OrderedPuiseux.realize_oneTerm hF]
        rfl
    · cases f

/-- Translates a bounded formula of `orderedRingLanguage` into `orderedFieldLanguage`. -/
def ringToFieldBoundedFormula {α : Type*} :
    ∀ {k : ℕ}, orderedRingLanguage.BoundedFormula α k → orderedFieldLanguage.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (ringToFieldTerm t₁) (ringToFieldTerm t₂)
  | _, .rel (.inl r) _ => nomatch r
  | _, .rel (.inr .le) ts => .rel Rel.le ![ringToFieldTerm (ts 0), ringToFieldTerm (ts 1)]
  | _, .imp φ₁ φ₂ => (ringToFieldBoundedFormula φ₁).imp (ringToFieldBoundedFormula φ₂)
  | _, .all φ => (ringToFieldBoundedFormula φ).all

theorem ringToFieldBoundedFormula_isQF {α : Type*} {k : ℕ}
    {φ : orderedRingLanguage.BoundedFormula α k} (hφ : φ.IsQF) :
    (ringToFieldBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel r ts =>
      rcases r with r | r
      · cases r
      · cases r
        exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem realize_ringToFieldBoundedFormula {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    [orderedFieldLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {k : ℕ} (φ : orderedRingLanguage.BoundedFormula α k) (v : α → K) (xs : Fin k → K) :
    (ringToFieldBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp [ringToFieldBoundedFormula, BoundedFormula.Realize, realize_ringToFieldTerm hF]
  | rel r ts =>
    rcases r with r | r
    · cases r
    · cases r
      change Structure.RelMap (L := orderedFieldLanguage) Rel.le
          (fun i => (![ringToFieldTerm (ts 0), ringToFieldTerm (ts 1)] i).realize (Sum.elim v xs)) ↔
        (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs)
      have hle := hF.le
        (fun i => (![ringToFieldTerm (ts 0), ringToFieldTerm (ts 1)] i).realize (Sum.elim v xs))
      simpa only [terms, Matrix.cons_val_zero, Matrix.cons_val_one,
        realize_ringToFieldTerm hF] using hle
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp [ringToFieldBoundedFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [ringToFieldBoundedFormula, BoundedFormula.Realize]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

/-! ### Piecewise rational elimination of `inv` and translation to `orderedRingLanguage` -/

/-- One branch of a piecewise rational presentation of an `orderedFieldLanguage` term:
whenever `cond` holds, the denominator `den` is nonzero and the term equals `num / den`. -/
structure TermBranch (α : Type*) where
  cond : orderedRingLanguage.Formula α
  num : orderedRingLanguage.Term α
  den : orderedRingLanguage.Term α

/-- Decomposes any `orderedFieldLanguage` term into a finite exhaustive list of quantifier-free
branches on which the term evaluates to a quotient `num / den` of ordered-ring terms with
`den ≠ 0`. In the `inv` case, the zero-numerator branch explicitly accounts for `0⁻¹ = 0`. -/
def termCases {α : Type*} : orderedFieldLanguage.Term α → List (TermBranch α)
  | .var a => [⟨⊤, .var a, ringOneTerm⟩]
  | .func .zero _ => [⟨⊤, ringZeroTerm, ringOneTerm⟩]
  | .func .one _ => [⟨⊤, ringOneTerm, ringOneTerm⟩]
  | .func .sub ts =>
      (termCases (ts 0)).flatMap fun b₁ =>
        (termCases (ts 1)).map fun b₂ =>
          ⟨b₁.cond ⊓ b₂.cond,
            ringSubTerm (ringMulTerm b₁.num b₂.den) (ringMulTerm b₂.num b₁.den),
            ringMulTerm b₁.den b₂.den⟩
  | .func .mul ts =>
      (termCases (ts 0)).flatMap fun b₁ =>
        (termCases (ts 1)).map fun b₂ =>
          ⟨b₁.cond ⊓ b₂.cond,
            ringMulTerm b₁.num b₂.num,
            ringMulTerm b₁.den b₂.den⟩
  | .func .inv ts =>
      (termCases (ts 0)).flatMap fun b =>
        [⟨b.cond ⊓ b.num.equal ringZeroTerm, ringZeroTerm, ringOneTerm⟩,
         ⟨b.cond ⊓ (b.num.equal ringZeroTerm).not, b.den, b.num⟩]

theorem termCases_isQF {α : Type*} (t : orderedFieldLanguage.Term α) :
    ∀ b ∈ termCases t, b.cond.IsQF := by
  induction t with
  | var a =>
    intro b hb
    simp only [termCases, List.mem_singleton] at hb
    subst hb
    exact BoundedFormula.IsQF.top
  | func f ts ih =>
    cases f with
    | zero =>
      intro b hb
      simp only [termCases, List.mem_singleton] at hb
      subst hb
      exact BoundedFormula.IsQF.top
    | one =>
      intro b hb
      simp only [termCases, List.mem_singleton] at hb
      subst hb
      exact BoundedFormula.IsQF.top
    | sub =>
      intro b hb
      simp only [termCases, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
      exact (ih 0 b₁ hb₁).inf (ih 1 b₂ hb₂)
    | mul =>
      intro b hb
      simp only [termCases, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
      exact (ih 0 b₁ hb₁).inf (ih 1 b₂ hb₂)
    | inv =>
      intro b hb
      simp only [termCases, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
      obtain ⟨b₀, hb₀, rfl | rfl⟩ := hb
      · exact (ih 0 b₀ hb₀).inf (BoundedFormula.IsAtomic.equal _ _).isQF
      · exact (ih 0 b₀ hb₀).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not

theorem termCases_exhaustive {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    (t : orderedFieldLanguage.Term α) (v : α → K) :
    ∃ b ∈ termCases t, b.cond.Realize v := by
  induction t with
  | var a =>
    exact ⟨⟨⊤, .var a, ringOneTerm⟩, by simp [termCases], by simp⟩
  | func f ts ih =>
    cases f with
    | zero =>
      exact ⟨⟨⊤, ringZeroTerm, ringOneTerm⟩, by simp [termCases], by simp⟩
    | one =>
      exact ⟨⟨⊤, ringOneTerm, ringOneTerm⟩, by simp [termCases], by simp⟩
    | sub =>
      obtain ⟨b₁, hb₁, h₁⟩ := ih 0
      obtain ⟨b₂, hb₂, h₂⟩ := ih 1
      refine ⟨⟨b₁.cond ⊓ b₂.cond,
          ringSubTerm (ringMulTerm b₁.num b₂.den) (ringMulTerm b₂.num b₁.den),
          ringMulTerm b₁.den b₂.den⟩, ?_, ?_⟩
      · simp only [termCases, List.mem_flatMap, List.mem_map]
        exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      · exact Formula.realize_inf.mpr ⟨h₁, h₂⟩
    | mul =>
      obtain ⟨b₁, hb₁, h₁⟩ := ih 0
      obtain ⟨b₂, hb₂, h₂⟩ := ih 1
      refine ⟨⟨b₁.cond ⊓ b₂.cond, ringMulTerm b₁.num b₂.num, ringMulTerm b₁.den b₂.den⟩, ?_, ?_⟩
      · simp only [termCases, List.mem_flatMap, List.mem_map]
        exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      · exact Formula.realize_inf.mpr ⟨h₁, h₂⟩
    | inv =>
      obtain ⟨b₀, hb₀, h₀⟩ := ih 0
      by_cases hnum : b₀.num.realize v = 0
      · refine ⟨⟨b₀.cond ⊓ b₀.num.equal ringZeroTerm, ringZeroTerm, ringOneTerm⟩, ?_, ?_⟩
        · simp only [termCases, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨b₀, hb₀, Or.inl rfl⟩
        · simp [h₀, hnum, realize_ringZeroTerm]
      · refine ⟨⟨b₀.cond ⊓ (b₀.num.equal ringZeroTerm).not, b₀.den, b₀.num⟩, ?_, ?_⟩
        · simp only [termCases, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨b₀, hb₀, Or.inr rfl⟩
        · simp [h₀, hnum, realize_ringZeroTerm]

theorem termCases_sound {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    [orderedFieldLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) terms)
    (t : orderedFieldLanguage.Term α) (v : α → K) :
    ∀ b ∈ termCases t, b.cond.Realize v →
      b.den.realize v ≠ 0 ∧ t.realize v = b.num.realize v / b.den.realize v := by
  induction t with
  | var a =>
    intro b hb _
    simp only [termCases, List.mem_singleton] at hb
    subst hb
    simp [realize_ringOneTerm]
  | func f ts ih =>
    cases f with
    | zero =>
      intro b hb _
      simp only [termCases, List.mem_singleton] at hb
      subst hb
      have h0 : (Term.func (L := orderedFieldLanguage) Func.zero ts).realize v = 0 := by
        have hz := hF.zero
        simp only [terms, Term.realize] at hz ⊢
        convert hz using 1
        congr 1
        funext i
        exact i.elim0
      simp [h0, realize_ringZeroTerm, realize_ringOneTerm]
    | one =>
      intro b hb _
      simp only [termCases, List.mem_singleton] at hb
      subst hb
      have h1 : (Term.func (L := orderedFieldLanguage) Func.one ts).realize v = 1 := by
        have ho := hF.one
        simp only [terms, Term.realize] at ho ⊢
        convert ho using 1
        congr 1
        funext i
        exact i.elim0
      simp [h1, realize_ringOneTerm]
    | sub =>
      intro b hb hcond
      simp only [termCases, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
      simp only [Formula.realize_inf] at hcond
      obtain ⟨hd₁, hv₁⟩ := ih 0 b₁ hb₁ hcond.1
      obtain ⟨hd₂, hv₂⟩ := ih 1 b₂ hb₂ hcond.2
      have hsub : (Term.func (L := orderedFieldLanguage) Func.sub ts).realize v =
          (ts 0).realize v - (ts 1).realize v := hF.sub (fun i => (ts i).realize v)
      refine ⟨?_, ?_⟩
      · rw [realize_ringMulTerm]
        exact mul_ne_zero hd₁ hd₂
      · rw [hsub, hv₁, hv₂, realize_ringSubTerm, realize_ringMulTerm, realize_ringMulTerm,
          realize_ringMulTerm, div_sub_div _ _ hd₁ hd₂, mul_comm (b₁.den.realize v) (b₂.num.realize v)]
    | mul =>
      intro b hb hcond
      simp only [termCases, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
      simp only [Formula.realize_inf] at hcond
      obtain ⟨hd₁, hv₁⟩ := ih 0 b₁ hb₁ hcond.1
      obtain ⟨hd₂, hv₂⟩ := ih 1 b₂ hb₂ hcond.2
      have hmul : (Term.func (L := orderedFieldLanguage) Func.mul ts).realize v =
          (ts 0).realize v * (ts 1).realize v := hF.mul (fun i => (ts i).realize v)
      refine ⟨?_, ?_⟩
      · rw [realize_ringMulTerm]
        exact mul_ne_zero hd₁ hd₂
      · rw [hmul, hv₁, hv₂, realize_ringMulTerm, realize_ringMulTerm, div_mul_div_comm]
    | inv =>
      intro b hb hcond
      simp only [termCases, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
      obtain ⟨b₀, hb₀, rfl | rfl⟩ := hb
      · simp only [Formula.realize_inf, Formula.realize_equal, realize_ringZeroTerm] at hcond
        obtain ⟨_, hv₀⟩ := ih 0 b₀ hb₀ hcond.1
        have hinv : (Term.func (L := orderedFieldLanguage) Func.inv ts).realize v =
            ((ts 0).realize v)⁻¹ := hF.inv (fun i => (ts i).realize v)
        simp [hinv, hv₀, hcond.2, realize_ringZeroTerm, realize_ringOneTerm]
      · simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
          realize_ringZeroTerm] at hcond
        obtain ⟨_, hv₀⟩ := ih 0 b₀ hb₀ hcond.1
        have hinv : (Term.func (L := orderedFieldLanguage) Func.inv ts).realize v =
            ((ts 0).realize v)⁻¹ := hF.inv (fun i => (ts i).realize v)
        refine ⟨hcond.2, ?_⟩
        rw [hinv, hv₀, inv_div]

/-- Quantifier-free ordered-ring formula expressing `t₁ = t₂` for `orderedFieldLanguage` terms. -/
def elimInvEqual {α : Type*} (t₁ t₂ : orderedFieldLanguage.Term α) :
    orderedRingLanguage.Formula α :=
  orListForm ((termCases t₁).flatMap fun b₁ =>
    (termCases t₂).map fun b₂ =>
      (b₁.cond ⊓ b₂.cond) ⊓
        (ringMulTerm b₁.num b₂.den).equal (ringMulTerm b₂.num b₁.den))

theorem elimInvEqual_isQF {α : Type*} (t₁ t₂ : orderedFieldLanguage.Term α) :
    (elimInvEqual t₁ t₂).IsQF := by
  apply orListForm_isQF
  intro φ hφ
  simp only [List.mem_flatMap, List.mem_map] at hφ
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hφ
  exact ((termCases_isQF t₁ b₁ hb₁).inf (termCases_isQF t₂ b₂ hb₂)).inf
    (BoundedFormula.IsAtomic.equal _ _).isQF

theorem realize_elimInvEqual {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    [orderedFieldLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) terms)
    (t₁ t₂ : orderedFieldLanguage.Term α) (v : α → K) :
    (elimInvEqual t₁ t₂).Realize v ↔ t₁.realize v = t₂.realize v := by
  rw [elimInvEqual, realize_orListForm]
  constructor
  · rintro ⟨φ, hφ, hreal⟩
    simp only [List.mem_flatMap, List.mem_map] at hφ
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hφ
    simp only [Formula.realize_inf, Formula.realize_equal, realize_ringMulTerm] at hreal
    obtain ⟨hd₁, hv₁⟩ := termCases_sound hF t₁ v b₁ hb₁ hreal.1.1
    obtain ⟨hd₂, hv₂⟩ := termCases_sound hF t₂ v b₂ hb₂ hreal.1.2
    rw [hv₁, hv₂, div_eq_div_iff hd₁ hd₂]
    exact hreal.2
  · intro heq
    obtain ⟨b₁, hb₁, h₁⟩ := termCases_exhaustive (K := K) t₁ v
    obtain ⟨b₂, hb₂, h₂⟩ := termCases_exhaustive (K := K) t₂ v
    obtain ⟨hd₁, hv₁⟩ := termCases_sound hF t₁ v b₁ hb₁ h₁
    obtain ⟨hd₂, hv₂⟩ := termCases_sound hF t₂ v b₂ hb₂ h₂
    refine ⟨(b₁.cond ⊓ b₂.cond) ⊓
        (ringMulTerm b₁.num b₂.den).equal (ringMulTerm b₂.num b₁.den), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    · simp only [Formula.realize_inf, Formula.realize_equal, realize_ringMulTerm]
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      rw [hv₁, hv₂, div_eq_div_iff hd₁ hd₂] at heq
      exact heq

/-- Quantifier-free ordered-ring formula expressing `t₁ ≤ t₂` for `orderedFieldLanguage` terms,
clearing denominators via `n₁ / d₁ ≤ n₂ / d₂ ↔ (n₁ * d₁) * (d₂ * d₂) ≤ (n₂ * d₂) * (d₁ * d₁)`. -/
def elimInvLe {α : Type*} (t₁ t₂ : orderedFieldLanguage.Term α) :
    orderedRingLanguage.Formula α :=
  orListForm ((termCases t₁).flatMap fun b₁ =>
    (termCases t₂).map fun b₂ =>
      (b₁.cond ⊓ b₂.cond) ⊓
        ringLeForm
          (ringMulTerm (ringMulTerm b₁.num b₁.den) (ringMulTerm b₂.den b₂.den))
          (ringMulTerm (ringMulTerm b₂.num b₂.den) (ringMulTerm b₁.den b₁.den)))

theorem elimInvLe_isQF {α : Type*} (t₁ t₂ : orderedFieldLanguage.Term α) :
    (elimInvLe t₁ t₂).IsQF := by
  apply orListForm_isQF
  intro φ hφ
  simp only [List.mem_flatMap, List.mem_map] at hφ
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hφ
  exact ((termCases_isQF t₁ b₁ hb₁).inf (termCases_isQF t₂ b₂ hb₂)).inf (ringLeForm_isQF _ _)

private theorem div_le_div_iff_mul_self {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n₁ d₁ n₂ d₂ : K} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    n₁ / d₁ ≤ n₂ / d₂ ↔ (n₁ * d₁) * (d₂ * d₂) ≤ (n₂ * d₂) * (d₁ * d₁) := by
  have hd₁_pos : (0 : K) < d₁ * d₁ := mul_self_pos.mpr hd₁
  have hd₂_pos : (0 : K) < d₂ * d₂ := mul_self_pos.mpr hd₂
  have h1 : n₁ / d₁ = (n₁ * d₁) / (d₁ * d₁) := by field_simp
  have h2 : n₂ / d₂ = (n₂ * d₂) / (d₂ * d₂) := by field_simp
  rw [h1, h2, div_le_div_iff₀ hd₁_pos hd₂_pos]

theorem realize_elimInvLe {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms)
    (t₁ t₂ : orderedFieldLanguage.Term α) (v : α → K) :
    (elimInvLe t₁ t₂).Realize v ↔ t₁.realize v ≤ t₂.realize v := by
  rw [elimInvLe, realize_orListForm]
  constructor
  · rintro ⟨φ, hφ, hreal⟩
    simp only [List.mem_flatMap, List.mem_map] at hφ
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hφ
    simp only [Formula.realize_inf, realize_ringLeForm, realize_ringMulTerm] at hreal
    obtain ⟨hd₁, hv₁⟩ := termCases_sound hF t₁ v b₁ hb₁ hreal.1.1
    obtain ⟨hd₂, hv₂⟩ := termCases_sound hF t₂ v b₂ hb₂ hreal.1.2
    rw [hv₁, hv₂, div_le_div_iff_mul_self hd₁ hd₂]
    exact hreal.2
  · intro hle
    obtain ⟨b₁, hb₁, h₁⟩ := termCases_exhaustive (K := K) t₁ v
    obtain ⟨b₂, hb₂, h₂⟩ := termCases_exhaustive (K := K) t₂ v
    obtain ⟨hd₁, hv₁⟩ := termCases_sound hF t₁ v b₁ hb₁ h₁
    obtain ⟨hd₂, hv₂⟩ := termCases_sound hF t₂ v b₂ hb₂ h₂
    refine ⟨(b₁.cond ⊓ b₂.cond) ⊓
        ringLeForm
          (ringMulTerm (ringMulTerm b₁.num b₁.den) (ringMulTerm b₂.den b₂.den))
          (ringMulTerm (ringMulTerm b₂.num b₂.den) (ringMulTerm b₁.den b₁.den)), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    · simp only [Formula.realize_inf, realize_ringLeForm, realize_ringMulTerm]
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      rw [hv₁, hv₂, div_le_div_iff_mul_self hd₁ hd₂] at hle
      exact hle

/-- Translates any bounded formula of `orderedFieldLanguage` into `orderedRingLanguage`,
eliminating all occurrences of `inv` from atomic formulas while preserving quantifier structure. -/
def fieldToRingBoundedFormula {α : Type*} :
    ∀ {k : ℕ}, orderedFieldLanguage.BoundedFormula α k → orderedRingLanguage.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => BoundedFormula.relabel (id : α ⊕ Fin _ → α ⊕ Fin _) (elimInvEqual t₁ t₂)
  | _, .rel r ts =>
      match r with
      | .le => BoundedFormula.relabel (id : α ⊕ Fin _ → α ⊕ Fin _) (elimInvLe (ts 0) (ts 1))
  | _, .imp φ₁ φ₂ => (fieldToRingBoundedFormula φ₁).imp (fieldToRingBoundedFormula φ₂)
  | _, .all φ => (fieldToRingBoundedFormula φ).all

theorem fieldToRingBoundedFormula_isQF {α : Type*} {k : ℕ}
    {φ : orderedFieldLanguage.BoundedFormula α k} (hφ : φ.IsQF) :
    (fieldToRingBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      exact (elimInvEqual_isQF t₁ t₂).relabel id
    | rel r ts =>
      cases r
      exact (elimInvLe_isQF (ts 0) (ts 1)).relabel id
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem realize_fieldToRingBoundedFormula {α : Type*} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {k : ℕ} (φ : orderedFieldLanguage.BoundedFormula α k) (v : α → K) (xs : Fin k → K) :
    (fieldToRingBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [fieldToRingBoundedFormula, BoundedFormula.Realize]
    rw [realize_relabel_id_formula, realize_elimInvEqual hF]
  | rel r ts =>
    cases r
    change (BoundedFormula.relabel (id : α ⊕ Fin _ → α ⊕ Fin _)
        (elimInvLe (ts 0) (ts 1))).Realize v xs ↔
      Structure.RelMap (L := orderedFieldLanguage) Rel.le
        (fun i => (ts i).realize (Sum.elim v xs))
    rw [realize_relabel_id_formula, realize_elimInvLe hF]
    exact (hF.le (fun i => (ts i).realize (Sum.elim v xs))).symm
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp [fieldToRingBoundedFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [fieldToRingBoundedFormula, BoundedFormula.Realize]
    exact forall_congr' fun a => ih (Fin.snoc xs a)

end QEComparison

/-! ### Equivalence of the two quantifier-elimination hypotheses -/

/-- Quantifier elimination for `rcfTheory` in `orderedFieldLanguage` implies uniform quantifier
elimination for ordered-ring formulas over all real closed fields in `Type`. -/
theorem realClosedQE_of_eliminatesQuantifiers_rcfTheory
    (hQE : EliminatesQuantifiers rcfTheory) :
    MotivicMilnor.Section3.RealClosedQuantifierElimination where
  eliminate := by
    classical
    intro α φ
    let φF : orderedFieldLanguage.Formula α := QEComparison.ringToFieldBoundedFormula φ
    let e : ↥φF.freeVarFinset ≃ Fin (Fintype.card ↥φF.freeVarFinset) :=
      Fintype.equivFin ↥φF.freeVarFinset
    let φFin : orderedFieldLanguage.Formula (Fin (Fintype.card ↥φF.freeVarFinset)) :=
      φF.restrictFreeVar e
    obtain ⟨ψFin, hψFin_qf, hEnt⟩ := hQE (Fintype.card ↥φF.freeVarFinset) φFin
    let g : Fin (Fintype.card ↥φF.freeVarFinset) → α := fun i => (e.symm i).val
    let ψF : orderedFieldLanguage.Formula α := Formula.relabel g ψFin
    have hψF_qf : ψF.IsQF := hψFin_qf.relabel (Sum.inl ∘ g)
    let ψ : orderedRingLanguage.Formula α := QEComparison.fieldToRingBoundedFormula ψF
    refine ⟨ψ, QEComparison.fieldToRingBoundedFormula_isQF hψF_qf, ?_⟩
    intro R _ _ _ _ x
    let _ : orderedFieldLanguage.Structure R := standardStructure R
    have _ : R ⊨ rcfTheory := models_rcfTheory_of_isRealClosed R
    have _ : Nonempty R := ⟨0⟩
    have hF : InterpretsOrderedFieldTerms (A := R) terms := interprets_standardStructure R
    have h1 : φF.Realize x ↔ φ.Realize x :=
      QEComparison.realize_ringToFieldBoundedFormula hF φ x default
    have h2 : φFin.Realize (x ∘ g) ↔ φF.Realize x := by
      apply BoundedFormula.realize_restrictFreeVar
      intro t
      simp [g]
    have h3 : φFin.Realize (x ∘ g) ↔ ψFin.Realize (x ∘ g) :=
      realizes_iff_of_entails hEnt (x ∘ g)
    have h4 : ψF.Realize x ↔ ψFin.Realize (x ∘ g) :=
      Formula.realize_relabel
    have h5 : ψ.Realize x ↔ ψF.Realize x :=
      QEComparison.realize_fieldToRingBoundedFormula hF ψF x default
    exact h1.symm.trans (h2.symm.trans (h3.trans (h4.symm.trans h5.symm)))

/-- Uniform quantifier elimination for ordered-ring formulas over all real closed fields in `Type`
implies quantifier elimination for `rcfTheory` in `orderedFieldLanguage`. -/
theorem eliminatesQuantifiers_rcfTheory_of_realClosedQE
    (h : MotivicMilnor.Section3.RealClosedQuantifierElimination) :
    EliminatesQuantifiers rcfTheory := by
  intro n φ
  let φR : orderedRingLanguage.Formula (Fin n) := QEComparison.fieldToRingBoundedFormula φ
  obtain ⟨ψR, hψR_qf, hEquiv⟩ := h.eliminate φR
  let ψ : orderedFieldLanguage.Formula (Fin n) := QEComparison.ringToFieldBoundedFormula ψR
  refine ⟨ψ, QEComparison.ringToFieldBoundedFormula_isQF hψR_qf, ?_⟩
  rw [Theory.models_formula_iff]
  intro M v
  rw [Formula.realize_iff]
  have hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms :=
    Theory.Model.mono (inferInstance : M ⊨ rcfTheory) (fun _ hmem => Or.inl (Or.inl hmem))
  let _ : Field M := PuiseuxEuler.fieldOfOrderedFieldAxioms hOrd
  let _ : LinearOrder M := PuiseuxEuler.linearOrderOfOrderedFieldAxioms hOrd
  have hle : ∀ x : Fin 2 → M,
      Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1 := fun x => by
    change Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔
      Structure.RelMap (L := orderedFieldLanguage) Rel.le ![x 0, x 1]
    have hx : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [← hx]
  have _ : IsStrictOrderedRing M := PuiseuxEuler.isStrictOrderedRingOfOrderedFieldAxioms hOrd hle
  have hF : InterpretsOrderedFieldTerms (A := M) terms :=
    PuiseuxEuler.interpretsTermsOfOrderedFieldAxioms hOrd hle
  have _ : IsRealClosed M := isRealClosed_of_models_rcfTheory M hF inferInstance
  have h1 : φR.Realize v ↔ φ.Realize v :=
    QEComparison.realize_fieldToRingBoundedFormula hF φ v default
  have h2 : φR.Realize v ↔ ψR.Realize v := hEquiv M v
  have h3 : ψ.Realize v ↔ ψR.Realize v :=
    QEComparison.realize_ringToFieldBoundedFormula hF ψR v default
  exact h1.symm.trans (h2.trans h3.symm)

/-- The ordered-ring and ordered-field quantifier-elimination hypotheses for real closed fields
are equivalent. -/
theorem realClosedQE_iff_eliminatesQuantifiers_rcfTheory :
    MotivicMilnor.Section3.RealClosedQuantifierElimination ↔ EliminatesQuantifiers rcfTheory :=
  ⟨eliminatesQuantifiers_rcfTheory_of_realClosedQE,
    realClosedQE_of_eliminatesQuantifiers_rcfTheory⟩

end MotivicMilnor.Section4
