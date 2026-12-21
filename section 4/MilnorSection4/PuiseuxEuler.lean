import MilnorSection4.OrderedPuiseux
import Section5.HeadlineTheorem

/-!
# Section 4 · Tarski o-minimality from QE, universal RCF, and generalized-Euler's main theorem over `puR`

This module formalizes the setup of Section 4.1 and Example 4.2 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin):

* Passing to a conservative definitional extension `rcfUnivTheory` of `RCF` that has quantifier
  elimination and a universal axiomatization so that its `T`-convex expansion also eliminates
  quantifiers.
* Working over the `TCVF`-model `puR = (ℝ⟨⟨t⟩⟩, O)` for `T = RCF` with the full parameter base.
* Example 4.2: showing that `puR`, equipped with the convex hull `O` of `ℝ`, satisfies the `TCVF`
  axioms.

## Contents

1. **Single Tarski hypothesis**:
   * Completeness of `rcfTheory` under `hQE : EliminatesQuantifiers rcfTheory`, and exact semantic
     and model-theoretic equivalence between `rcfTheory` and `generalized-Euler`'s
     `realTheory = orderedFieldLanguage.completeTheory ℝ`.
   * Derivation of `GeneralizedEuler.Section2.OMinimalFieldTheoryExample.RealFieldTheoryIsOMinimal`,
     `IsOMinimalFieldTheory realTheory`, and `IsOMinimalFieldTheory rcfTheory` from the single
     hypothesis `hQE : EliminatesQuantifiers rcfTheory`.
   * Derivation of definable-closure exchange (`HasDefinableClosureExchange`) for every model of
     `rcfTheory` from `hQE`.
2. **Universal definitional extension of `RCF` (`rcfUnivLanguage`, `rcfUnivTheory`)**:
   * Proof that neither `realTheory` nor `rcfTheory` (nor any theory in `orderedFieldLanguage`
     axiomatizing real closed fields) can satisfy `Theory.IsUniversal`.
   * Explicit conservative definitional extension `rcfUnivLanguage` (adding `sqrt` and least-root
     Skolem functions `oddRoot k`) and `rcfUnivTheory` with `[rcfUnivTheory.IsUniversal]`, proving
     quantifier elimination, completeness, o-minimality (`IsOMinimalFieldTheory`), definable-closure
     exchange, continuous field presentation (`ContinuousFieldPresentation`), continuous rational
     powers (`NamedFieldPowers`) and their strict monotonicity, and the explicit universal
     axiomatization `rcfUnivConvexUniversalTheory` / `rcfUnivConvexTheory` of proper `T`-convex
     pairs—all from `hQE` alone.
3. **Generalized-Euler's headline theorem over `puR`**:
   * Expansion of `(RealPuiseux, realPuiseuxValuationRing)` to `rcfUnivLanguage`, verification of
     `TCVFAxioms` and `CanonicalQEModel.satisfiesTCVF`, and verification that the full concrete
     base `realPuiseuxFullBase` (all parameters allowed) satisfies Hypothesis 5.11 (`IsVFGenerated`
     and nontrivial value).
   * Full instantiation of `GeneralizedEuler.Section5.generalized_euler_main` and
     `GeneralizedEuler.Section5.generalized_euler_main_canonical` for `(puR, O)` over
     `realPuiseuxFullBase` (and arbitrary bases satisfying Hypothesis 5.11), yielding
     Theorems 5.40, 5.41, and 5.42 with only `hQE` and `generalized-Euler`'s named literature
     inputs remaining.

## Namespace conventions

* Paper-level statements live in `MotivicMilnor.Section4`.
* Auxiliary lemmas and constructions live in `MotivicMilnor.Section4.PuiseuxEuler`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language Polynomial
open GeneralizedEuler.Section2
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open GeneralizedEuler.Section5
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4

universe z

/-! ### Auxiliary lemmas (`MotivicMilnor.Section4.PuiseuxEuler`) -/

namespace PuiseuxEuler

/-! #### Part 1A: Reconstructing an ordered field from `orderedFieldAxioms` -/

section OrderedFieldReconstruction

variable {M : Type z} [orderedFieldLanguage.Structure M]

/-- Helper unpacking each of the 18 axioms in `OrderedPuiseux.orderedFieldAxioms`. -/
private theorem orderedFieldAxioms_spec (hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms) :
    let zero : M := Structure.funMap (L := orderedFieldLanguage) Func.zero Fin.elim0
    let one : M := Structure.funMap (L := orderedFieldLanguage) Func.one Fin.elim0
    let sub : M → M → M := fun a b => Structure.funMap (L := orderedFieldLanguage) Func.sub ![a, b]
    let mul : M → M → M := fun a b => Structure.funMap (L := orderedFieldLanguage) Func.mul ![a, b]
    let inv : M → M := fun a => Structure.funMap (L := orderedFieldLanguage) Func.inv ![a]
    let neg : M → M := fun a => sub zero a
    let add : M → M → M := fun a b => sub a (neg b)
    let le : M → M → Prop := fun a b => Structure.RelMap (L := orderedFieldLanguage) Rel.le ![a, b]
    (∀ a b c, add (add a b) c = add a (add b c)) ∧
    (∀ a, add a zero = a) ∧
    (∀ a, add a (neg a) = zero) ∧
    (∀ a b, add a b = add b a) ∧
    (∀ a b, sub a b = add a (neg b)) ∧
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a, mul a one = a) ∧
    (∀ a b, mul a b = mul b a) ∧
    (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) ∧
    (zero ≠ one) ∧
    (∀ a, a ≠ zero → mul a (inv a) = one) ∧
    (inv zero = zero) ∧
    (∀ a, le a a) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b ∨ le b a) ∧
    (∀ a b c, le a b → le (add a c) (add b c)) ∧
    (∀ a b, le zero a → le zero b → le zero (mul a b)) := by
  have hmem := fun φ (hφ : φ ∈ OrderedPuiseux.orderedFieldAxioms) => hOrd.realize_of_mem φ hφ
  have h01 : ∀ {α : Type} (u v : orderedFieldLanguage.Term α) (w : α → M),
      (OrderedPuiseux.subTerm u v).realize w =
        Structure.funMap (L := orderedFieldLanguage) Func.sub ![u.realize w, v.realize w] := by
    intro α u v w
    change Structure.funMap (L := orderedFieldLanguage) Func.sub (fun i => (![u, v] i).realize w) = _
    congr 1; funext i; fin_cases i <;> rfl
  have h02 : ∀ {α : Type} (u v : orderedFieldLanguage.Term α) (w : α → M),
      (OrderedPuiseux.mulTerm u v).realize w =
        Structure.funMap (L := orderedFieldLanguage) Func.mul ![u.realize w, v.realize w] := by
    intro α u v w
    change Structure.funMap (L := orderedFieldLanguage) Func.mul (fun i => (![u, v] i).realize w) = _
    congr 1; funext i; fin_cases i <;> rfl
  have h03 : ∀ {α : Type} (u : orderedFieldLanguage.Term α) (w : α → M),
      (OrderedPuiseux.invTerm u).realize w =
        Structure.funMap (L := orderedFieldLanguage) Func.inv ![u.realize w] := by
    intro α u w
    change Structure.funMap (L := orderedFieldLanguage) Func.inv (fun i => (![u] i).realize w) = _
    congr 1; funext i; fin_cases i; rfl
  have h04 : ∀ {α : Type} (w : α → M),
      (OrderedPuiseux.zeroTerm (α := α)).realize w =
        Structure.funMap (L := orderedFieldLanguage) Func.zero Fin.elim0 := by
    intro α w
    simp only [OrderedPuiseux.zeroTerm, Term.realize]
    congr 1; funext i; exact i.elim0
  have h05 : ∀ {α : Type} (w : α → M),
      (OrderedPuiseux.oneTerm (α := α)).realize w =
        Structure.funMap (L := orderedFieldLanguage) Func.one Fin.elim0 := by
    intro α w
    simp only [OrderedPuiseux.oneTerm, Term.realize]
    congr 1; funext i; exact i.elim0
  have h06 : ∀ {α : Type} (u v : orderedFieldLanguage.Term α) (w : α → M),
      (OrderedPuiseux.leForm u v).Realize w ↔
        Structure.RelMap (L := orderedFieldLanguage) Rel.le ![u.realize w, v.realize w] := by
    intro α u v w
    simp only [OrderedPuiseux.leForm, Formula.realize_rel]
    have : (fun i => (![u, v] i).realize w) = ![u.realize w, v.realize w] := by
      funext i; fin_cases i <;> rfl
    rw [this]
  have hneg : ∀ {α : Type} (u : orderedFieldLanguage.Term α) (w : α → M),
      (OrderedPuiseux.negTerm u).realize w =
        Structure.funMap (L := orderedFieldLanguage) Func.sub
          ![Structure.funMap (L := orderedFieldLanguage) Func.zero Fin.elim0, u.realize w] := by
    intro α u w
    rw [OrderedPuiseux.negTerm, h01, h04]
  have hadd : ∀ {α : Type} (u v : orderedFieldLanguage.Term α) (w : α → M),
      (OrderedPuiseux.addTerm u v).realize w =
        Structure.funMap (L := orderedFieldLanguage) Func.sub
          ![u.realize w,
            Structure.funMap (L := orderedFieldLanguage) Func.sub
              ![Structure.funMap (L := orderedFieldLanguage) Func.zero Fin.elim0, v.realize w] ] := by
    intro α u v w
    rw [OrderedPuiseux.addTerm, h01, hneg]
  have hax : ∀ φ ∈ OrderedPuiseux.orderedFieldAxioms, M ⊨ φ := hmem
  simp only [OrderedPuiseux.orderedFieldAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at hax
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    have h := hax _ (Or.inl rfl)
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, hadd,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b, c]
  · intro a
    have h := hax _ (Or.inr (Or.inl rfl))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, hadd, h04,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a]
  · intro a
    have h := hax _ (Or.inr (Or.inr (Or.inl rfl)))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, hadd, hneg, h04,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a]
  · intro a b
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, hadd,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b]
  · intro a b
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, h01, hadd, hneg,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b]
  · intro a b c
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, h02,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b, c]
  · intro a
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, h02, h05,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a]
  · intro a b
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, h02,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b]
  · intro a b c
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal, h02, hadd,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b, c]
  · have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    simp only [Sentence.Realize, Formula.realize_not, Formula.realize_equal, h04, h05] at h
    exact h
  · intro a ha
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
      Formula.realize_equal, h02, h03, h04, h05, Term.realize_var, Sum.elim_inr] at h
    exact h ![a] ha
  · have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
    simp only [Sentence.Realize, Formula.realize_equal, h03, h04] at h
    exact h
  · intro a
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, h06, Term.realize_var, Sum.elim_inr] at h
    exact h ![a]
  · intro a b hab hba
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_equal,
      h06, Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b] hab hba
  · intro a b c hab hbc
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, h06,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b, c] hab hbc
  · intro a b
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_sup, h06,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b]
  · intro a b c hab
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, h06, hadd,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b, c] hab
  · intro a b ha hb
    have h := hax _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, h06, h04, h02,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![a, b] ha hb

/-- Any `orderedFieldLanguage`-structure modeling `orderedFieldAxioms` carries a canonical
`Field` structure whose operations are literally the interpretations of `0, 1, sub, mul, inv`. -/
@[instance_reducible]
def fieldOfOrderedFieldAxioms (hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms) : Field M :=
  let zero : M := Structure.funMap (L := orderedFieldLanguage) Func.zero Fin.elim0
  let one : M := Structure.funMap (L := orderedFieldLanguage) Func.one Fin.elim0
  let sub : M → M → M := fun a b => Structure.funMap (L := orderedFieldLanguage) Func.sub ![a, b]
  let mul : M → M → M := fun a b => Structure.funMap (L := orderedFieldLanguage) Func.mul ![a, b]
  let inv : M → M := fun a => Structure.funMap (L := orderedFieldLanguage) Func.inv ![a]
  let neg : M → M := fun a => sub zero a
  let add : M → M → M := fun a b => sub a (neg b)
  letI : Zero M := ⟨zero⟩
  letI : One M := ⟨one⟩
  letI : Add M := ⟨add⟩
  letI : Neg M := ⟨neg⟩
  letI : Sub M := ⟨sub⟩
  letI : Mul M := ⟨mul⟩
  letI : Inv M := ⟨inv⟩
  let commRing : CommRing M :=
    { add := add
      add_assoc := (orderedFieldAxioms_spec hOrd).1
      zero := zero
      zero_add := fun a => ((orderedFieldAxioms_spec hOrd).2.2.2.1 zero a).trans
        ((orderedFieldAxioms_spec hOrd).2.1 a)
      add_zero := (orderedFieldAxioms_spec hOrd).2.1
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := neg
      sub := sub
      sub_eq_add_neg := (orderedFieldAxioms_spec hOrd).2.2.2.2.1
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := fun a => ((orderedFieldAxioms_spec hOrd).2.2.2.1 (neg a) a).trans
        ((orderedFieldAxioms_spec hOrd).2.2.1 a)
      add_comm := (orderedFieldAxioms_spec hOrd).2.2.2.1
      mul := mul
      left_distrib := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.1
      right_distrib := fun a b c => by
        obtain ⟨_, _, _, _, _, _, _, hmc, hma, _, _, _, _, _, _, _, _, _⟩ :=
          orderedFieldAxioms_spec hOrd
        exact (hmc _ c).trans ((hma c a b).trans (congrArg₂ add (hmc c a) (hmc c b)))
      zero_mul := fun a => by
        obtain ⟨haa, haz, han, _, _, _, _, hmc, hma, _, _, _, _, _, _, _, _, _⟩ :=
          orderedFieldAxioms_spec hOrd
        have h1 : add (mul a zero) (mul a zero) = mul a zero :=
          (hma a zero zero).symm.trans (congrArg (mul a) (haz zero))
        have h2 := congrArg (fun t => add t (neg (mul a zero))) h1
        calc mul zero a = mul a zero := hmc zero a
          _ = add (mul a zero) zero := (haz _).symm
          _ = add (mul a zero) (add (mul a zero) (neg (mul a zero))) :=
              congrArg (add (mul a zero)) (han (mul a zero)).symm
          _ = add (add (mul a zero) (mul a zero)) (neg (mul a zero)) := (haa _ _ _).symm
          _ = add (mul a zero) (neg (mul a zero)) := h2
          _ = zero := han _
      mul_zero := fun a => by
        obtain ⟨haa, haz, han, _, _, _, _, _, hma, _, _, _, _, _, _, _, _, _⟩ :=
          orderedFieldAxioms_spec hOrd
        have h1 : add (mul a zero) (mul a zero) = mul a zero :=
          (hma a zero zero).symm.trans (congrArg (mul a) (haz zero))
        have h2 := congrArg (fun t => add t (neg (mul a zero))) h1
        calc mul a zero = add (mul a zero) zero := (haz _).symm
          _ = add (mul a zero) (add (mul a zero) (neg (mul a zero))) :=
              congrArg (add (mul a zero)) (han (mul a zero)).symm
          _ = add (add (mul a zero) (mul a zero)) (neg (mul a zero)) := (haa _ _ _).symm
          _ = add (mul a zero) (neg (mul a zero)) := h2
          _ = zero := han _
      mul_assoc := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.1
      one := one
      one_mul := fun a => ((orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.1 one a).trans
        ((orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.1 a)
      mul_one := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.1
      npow := npowRec
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      mul_comm := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.1 }
  { commRing with
    inv := inv
    exists_pair_ne := ⟨zero, one, (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.2.1⟩
    mul_inv_cancel := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.2.2.1
    inv_zero := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.2.2.2.1
    nnqsmul := _
    qsmul := _ }

/-- Any `orderedFieldLanguage`-structure modeling `orderedFieldAxioms` carries a canonical
`LinearOrder` whose `≤` is `RelMap Rel.le`. -/
@[instance_reducible]
def linearOrderOfOrderedFieldAxioms (hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms) :
    LinearOrder M :=
  { le := fun a b => Structure.RelMap (L := orderedFieldLanguage) Rel.le ![a, b]
    le_refl := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.2.2.2.2.1
    le_trans := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    le_antisymm := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    le_total := (orderedFieldAxioms_spec hOrd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    toDecidableLE := Classical.decRel _ }

/-- Given an existing `LinearOrder M` agreeing with `Rel.le`, the reconstructed `Field M` makes `M`
a `IsStrictOrderedRing M`. -/
theorem isStrictOrderedRingOfOrderedFieldAxioms [LinearOrder M]
    (hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms)
    (hle : ∀ x : Fin 2 → M, Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1) :
    letI := fieldOfOrderedFieldAxioms hOrd
    IsStrictOrderedRing M := by
  letI : Field M := fieldOfOrderedFieldAxioms hOrd
  obtain ⟨_, _, _, _, _, _, _, _, _, hzero_ne_one, _, _, _, _, _, _, hadd_le, hmul_nonneg⟩ :=
    orderedFieldAxioms_spec hOrd
  have hle_iff (a b : M) : Structure.RelMap (L := orderedFieldLanguage) Rel.le ![a, b] ↔ a ≤ b :=
    hle ![a, b]
  have hadd_le' : ∀ a b : M, a ≤ b → ∀ c : M, a + c ≤ b + c := fun a b hab c =>
    (hle_iff (a + c) (b + c)).mp (hadd_le a b c ((hle_iff a b).mpr hab))
  have hmul_nonneg' : ∀ a b : M, (0 : M) ≤ a → (0 : M) ≤ b → (0 : M) ≤ a * b := fun a b ha hb =>
    (hle_iff 0 (a * b)).mp (hmul_nonneg a b ((hle_iff 0 a).mpr ha) ((hle_iff 0 b).mpr hb))
  haveI : IsOrderedAddMonoid M := { add_le_add_left := hadd_le' }
  haveI : IsOrderedCancelAddMonoid M :=
    { add_le_add_left := hadd_le'
      le_of_add_le_add_left := fun a b c h => by
        have h' := hadd_le' (a + b) (a + c) h (-a)
        simpa [add_assoc, add_comm] using h' }
  have h01 : (0 : M) ≤ 1 := by
    rcases le_total (0 : M) 1 with h | h
    · exact h
    · have hneg1 : (0 : M) ≤ -1 := by
        have h' := hadd_le' 1 0 h (-1)
        simpa using h'
      have hsq := hmul_nonneg' (-1) (-1) hneg1 hneg1
      simpa using hsq
  haveI : ZeroLEOneClass M := ⟨h01⟩
  haveI : Nontrivial M := ⟨⟨0, 1, hzero_ne_one⟩⟩
  haveI : PosMulStrictMono M :=
    ⟨fun a ha b c hbc => by
      have hsub_pos : (0 : M) < c - b := sub_pos.mpr hbc
      have hprod_nonneg : (0 : M) ≤ a * (c - b) := hmul_nonneg' a (c - b) ha.le hsub_pos.le
      have hprod_ne : a * (c - b) ≠ 0 := mul_ne_zero ha.ne' hsub_pos.ne'
      have hprod_pos : (0 : M) < a * (c - b) := lt_of_le_of_ne hprod_nonneg hprod_ne.symm
      rw [mul_sub] at hprod_pos
      exact sub_pos.mp hprod_pos⟩
  haveI : MulPosStrictMono M :=
    ⟨fun a ha b c hbc => by
      rw [mul_comm b a, mul_comm c a]
      exact mul_lt_mul_of_pos_left hbc ha⟩
  exact {}

/-- The reconstructed `Field M` and any matching `LinearOrder M` interpret `terms`. -/
theorem interpretsTermsOfOrderedFieldAxioms [LinearOrder M]
    (hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms)
    (hle : ∀ x : Fin 2 → M, Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1) :
    letI := fieldOfOrderedFieldAxioms hOrd
    InterpretsOrderedFieldTerms (A := M) terms := by
  letI := fieldOfOrderedFieldAxioms hOrd
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hle⟩
  · simp only [terms, Term.realize]
    change Structure.funMap (L := orderedFieldLanguage) Func.zero _ =
      Structure.funMap (L := orderedFieldLanguage) Func.zero Fin.elim0
    congr 1; funext i; exact i.elim0
  · intro x
    simp only [terms, Term.realize]
    change Structure.funMap (L := orderedFieldLanguage) Func.sub x =
      Structure.funMap (L := orderedFieldLanguage) Func.sub ![x 0, x 1]
    congr 1; funext i; fin_cases i <;> rfl
  · intro x
    simp only [terms, Term.realize]
    change Structure.funMap (L := orderedFieldLanguage) Func.mul x =
      Structure.funMap (L := orderedFieldLanguage) Func.mul ![x 0, x 1]
    congr 1; funext i; fin_cases i <;> rfl
  · intro x
    simp only [terms, Term.realize]
    change Structure.funMap (L := orderedFieldLanguage) Func.inv x =
      Structure.funMap (L := orderedFieldLanguage) Func.inv ![x 0]
    congr 1; funext i; fin_cases i; rfl
  · simp only [terms, Term.realize]
    change Structure.funMap (L := orderedFieldLanguage) Func.one _ =
      Structure.funMap (L := orderedFieldLanguage) Func.one Fin.elim0
    congr 1; funext i; exact i.elim0

/-- Canonical `orderedFieldLanguage`-embedding of `ℚ` into any ordered field interpreting `terms`. -/
def ratToOrderedFieldEmb (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [orderedFieldLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) terms) :
    letI := standardStructure ℚ
    ℚ ↪[orderedFieldLanguage] K :=
  letI := standardStructure ℚ
  { toFun := fun q => (q : K)
    inj' := Rat.cast_injective
    map_fun' := by
      intro n f x
      cases f with
      | zero =>
        change ((0 : ℚ) : K) =
          Structure.funMap (L := orderedFieldLanguage) Func.zero (fun i => ((x i : ℚ) : K))
        rw [Rat.cast_zero]
        have hz := hF.zero
        simp only [terms, Term.realize] at hz
        convert hz.symm using 1
        congr 1; funext i; exact i.elim0
      | one =>
        change ((1 : ℚ) : K) =
          Structure.funMap (L := orderedFieldLanguage) Func.one (fun i => ((x i : ℚ) : K))
        rw [Rat.cast_one]
        have ho := hF.one
        simp only [terms, Term.realize] at ho
        convert ho.symm using 1
        congr 1; funext i; exact i.elim0
      | inv =>
        change (((x 0)⁻¹ : ℚ) : K) =
          Structure.funMap (L := orderedFieldLanguage) Func.inv (fun i => ((x i : ℚ) : K))
        rw [Rat.cast_inv]
        exact (hF.inv (fun i => ((x i : ℚ) : K))).symm
      | sub =>
        change ((x 0 - x 1 : ℚ) : K) =
          Structure.funMap (L := orderedFieldLanguage) Func.sub (fun i => ((x i : ℚ) : K))
        rw [Rat.cast_sub]
        exact (hF.sub (fun i => ((x i : ℚ) : K))).symm
      | mul =>
        change ((x 0 * x 1 : ℚ) : K) =
          Structure.funMap (L := orderedFieldLanguage) Func.mul (fun i => ((x i : ℚ) : K))
        rw [Rat.cast_mul]
        exact (hF.mul (fun i => ((x i : ℚ) : K))).symm
    map_rel' := by
      intro n r x
      cases r with
      | le =>
        change Structure.RelMap terms.le (fun i => ((x i : ℚ) : K)) ↔ x 0 ≤ x 1
        rw [hF.le]
        exact Rat.cast_le }

end OrderedFieldReconstruction

/-! #### Part 1B: Polynomial IVT in any model of `realTheory` -/

section PolynomialIVT

/-- Polynomial term `∑_{i : Fin n} c_i * x^i` in `orderedFieldLanguage`. -/
def polyTerm {α : Type*} : ∀ {n : ℕ}, (Fin n → orderedFieldLanguage.Term α) →
    orderedFieldLanguage.Term α → orderedFieldLanguage.Term α
  | 0, _, _ => OrderedPuiseux.zeroTerm
  | _ + 1, c, x =>
    OrderedPuiseux.addTerm
      (OrderedPuiseux.mulTerm (polyTerm (fun i => c i.succ) x) x)
      (c 0)

theorem realize_polyTerm {K : Type*} [Field K] [LinearOrder K] [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms) {α : Type*} :
    ∀ {n : ℕ} (c : Fin n → orderedFieldLanguage.Term α)
      (x : orderedFieldLanguage.Term α) (v : α → K),
      (polyTerm c x).realize v = ∑ i : Fin n, (c i).realize v * (x.realize v) ^ (i : ℕ)
  | 0, _, _, _ => by
    simp [polyTerm, OrderedPuiseux.realize_zeroTerm hF]
  | n + 1, c, x, v => by
    simp only [polyTerm, OrderedPuiseux.realize_addTerm hF, OrderedPuiseux.realize_mulTerm hF,
      realize_polyTerm hF]
    rw [Fin.sum_univ_succ, Finset.sum_mul, Fin.val_zero, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_assoc]

/-- First-order sentence expressing the intermediate value theorem for polynomials of degree `< n`:
`∀ c a b, a < b → p(a) * p(b) < 0 → ∃ z, a < z ∧ z < b ∧ p(z) = 0`. -/
def polyIVTSentence (n : ℕ) : orderedFieldLanguage.Sentence :=
  let c : Fin n → orderedFieldLanguage.Term (Empty ⊕ (Fin n ⊕ Fin 2)) :=
    fun i => .var (.inr (.inl i))
  let a : orderedFieldLanguage.Term (Empty ⊕ (Fin n ⊕ Fin 2)) := .var (.inr (.inr 0))
  let b : orderedFieldLanguage.Term (Empty ⊕ (Fin n ⊕ Fin 2)) := .var (.inr (.inr 1))
  let c' : Fin n → orderedFieldLanguage.Term ((Empty ⊕ (Fin n ⊕ Fin 2)) ⊕ Fin 1) :=
    fun i => .var (.inl (.inr (.inl i)))
  let a' : orderedFieldLanguage.Term ((Empty ⊕ (Fin n ⊕ Fin 2)) ⊕ Fin 1) :=
    .var (.inl (.inr (.inr 0)))
  let b' : orderedFieldLanguage.Term ((Empty ⊕ (Fin n ⊕ Fin 2)) ⊕ Fin 1) :=
    .var (.inl (.inr (.inr 1)))
  let z' : orderedFieldLanguage.Term ((Empty ⊕ (Fin n ⊕ Fin 2)) ⊕ Fin 1) := .var (.inr 0)
  Formula.iAlls (Fin n ⊕ Fin 2)
    ((OrderedPuiseux.ltForm a b).imp
      ((OrderedPuiseux.ltForm (OrderedPuiseux.mulTerm (polyTerm c a) (polyTerm c b))
          OrderedPuiseux.zeroTerm).imp
        (Formula.iExs (Fin 1)
          (OrderedPuiseux.ltForm a' z' ⊓ OrderedPuiseux.ltForm z' b' ⊓
            (polyTerm c' z').equal OrderedPuiseux.zeroTerm))))

theorem realize_polyIVTSentence {K : Type*} [Field K] [LinearOrder K]
    [orderedFieldLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) terms)
    (n : ℕ) :
    K ⊨ polyIVTSentence n ↔
      ∀ (c : Fin n → K) (a b : K), a < b →
        (∑ i : Fin n, c i * a ^ (i : ℕ)) * (∑ i : Fin n, c i * b ^ (i : ℕ)) < 0 →
        ∃ z : K, a < z ∧ z < b ∧ ∑ i : Fin n, c i * z ^ (i : ℕ) = 0 := by
  simp only [polyIVTSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_equal,
    OrderedPuiseux.realize_ltForm hF, OrderedPuiseux.realize_mulTerm hF,
    OrderedPuiseux.realize_zeroTerm hF, realize_polyTerm hF, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h c a b hab hprod
    obtain ⟨z, hz⟩ := h (Sum.elim c ![a, b]) hab hprod
    exact ⟨z 0, hz.1.1, hz.1.2, hz.2⟩
  · intro h w hab hprod
    obtain ⟨z, hza, hzb, hroot⟩ :=
      h (fun i => w (.inl i)) (w (.inr 0)) (w (.inr 1)) hab hprod
    exact ⟨fun _ => z, ⟨hza, hzb⟩, hroot⟩

theorem real_models_polyIVTSentence (n : ℕ) :
    letI := standardStructure ℝ
    ℝ ⊨ polyIVTSentence n := by
  letI := standardStructure ℝ
  rw [realize_polyIVTSentence (interprets_standardStructure ℝ)]
  intro c a b hab hprod
  let p : ℝ[X] := ∑ i : Fin n, Polynomial.C (c i) * X ^ (i : ℕ)
  have heval (x : ℝ) : p.eval x = ∑ i : Fin n, c i * x ^ (i : ℕ) := by
    simp [p, Polynomial.eval_finsetSum]
  rw [← heval a, ← heval b] at hprod
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  have hzero : ∃ z ∈ Set.Icc a b, p.eval z = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
  obtain ⟨z, ⟨haz, hzb⟩, hz0⟩ := hzero
  have hza : a < z := lt_of_le_of_ne haz (fun h => by
    rw [h, hz0, zero_mul] at hprod; exact lt_irrefl _ hprod)
  have hzb' : z < b := lt_of_le_of_ne hzb (fun h => by
    rw [← h, hz0, mul_zero] at hprod; exact lt_irrefl _ hprod)
  exact ⟨z, hza, hzb', by rwa [← heval z]⟩

/-- Intermediate value theorem for polynomials in any model of `realTheory`. -/
theorem poly_ivt_of_models_realTheory {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [orderedFieldLanguage.Structure K] [K ⊨ realTheory]
    (hF : InterpretsOrderedFieldTerms (A := K) terms)
    (p : K[X]) {a b : K} (hab : a < b) (hprod : p.eval a * p.eval b < 0) :
    ∃ z : K, a < z ∧ z < b ∧ p.eval z = 0 := by
  have hmem : polyIVTSentence (p.natDegree + 1) ∈ realTheory :=
    real_models_polyIVTSentence (p.natDegree + 1)
  have hK := (realize_polyIVTSentence hF (p.natDegree + 1)).mp
    (Theory.Model.realize_of_mem _ hmem)
  have heval (x : K) : p.eval x = ∑ i : Fin (p.natDegree + 1), p.coeff i * x ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  rw [heval a, heval b] at hprod
  obtain ⟨z, hza, hzb, hz0⟩ := hK (fun i => p.coeff i) a b hab hprod
  exact ⟨z, hza, hzb, by rwa [heval z]⟩

end PolynomialIVT

/-! #### Part 1C: Rational-function representation of terms, cut-constancy, and cell decomposition -/

section CellDecomposition

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Predicate asserting that `a : K` is a root of a nonzero polynomial with coefficients in the
subfield `F₀`. -/
def IsPolyRootOver (F₀ : Subfield K) (a : K) : Prop :=
  ∃ R : K[X], R ≠ 0 ∧ (∀ i, R.coeff i ∈ F₀) ∧ R.eval a = 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem isPolyRootOver_of_mem {F₀ : Subfield K} {a : K} (ha : a ∈ F₀) :
    IsPolyRootOver F₀ a := by
  refine ⟨X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  exact F₀.sub_mem (by split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem])
    (by split_ifs <;> [exact ha; exact F₀.zero_mem])

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem poly_coeff_mem_mul {F₀ : Subfield K} {P Q : K[X]}
    (hP : ∀ i, P.coeff i ∈ F₀) (hQ : ∀ i, Q.coeff i ∈ F₀) (i : ℕ) :
    (P * Q).coeff i ∈ F₀ := by
  rw [Polynomial.coeff_mul]
  exact F₀.toSubring.sum_mem fun p _ => F₀.mul_mem (hP p.1) (hQ p.2)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem poly_coeff_mem_sub {F₀ : Subfield K} {P Q : K[X]}
    (hP : ∀ i, P.coeff i ∈ F₀) (hQ : ∀ i, Q.coeff i ∈ F₀) (i : ℕ) :
    (P - Q).coeff i ∈ F₀ := by
  rw [Polynomial.coeff_sub]
  exact F₀.sub_mem (hP i) (hQ i)

/-- Every `orderedFieldLanguage`-term in `(x, p)` agrees with a rational function `P(x) / Q(x)`
(with `P, Q` over `Subfield.closure (Set.range p)` and `Q ≠ 0`) outside a finite set `F` of
elements algebraic over `Subfield.closure (Set.range p)`. -/
theorem term_eq_div_poly_off_finset [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms) {m : ℕ} (p : Fin m → K)
    (t : orderedFieldLanguage.Term (Fin (m + 1))) :
    ∃ (P Q : K[X]) (F : Finset K),
      Q ≠ 0 ∧
      (∀ i, P.coeff i ∈ Subfield.closure (Set.range p)) ∧
      (∀ i, Q.coeff i ∈ Subfield.closure (Set.range p)) ∧
      (∀ a ∈ F, IsPolyRootOver (Subfield.closure (Set.range p)) a) ∧
      ∀ x : K, x ∉ F → Q.eval x ≠ 0 ∧ t.realize (Fin.cons x p) = P.eval x / Q.eval x := by
  let F₀ := Subfield.closure (Set.range p)
  have hzero_coeff : ∀ i, (0 : K[X]).coeff i ∈ F₀ := fun i => by simp [F₀.zero_mem]
  have hone_coeff : ∀ i, (1 : K[X]).coeff i ∈ F₀ := fun i => by
    rw [Polynomial.coeff_one]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem]
  induction t with
  | var j =>
    refine Fin.cases ?_ ?_ j
    · refine ⟨X, 1, ∅, one_ne_zero, fun i => ?_, hone_coeff, fun _ h => absurd h (by simp),
        fun x _ => by simp⟩
      rw [Polynomial.coeff_X]
      split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem]
    · intro i
      refine ⟨Polynomial.C (p i), 1, ∅, one_ne_zero, fun k => ?_, hone_coeff,
        fun _ h => absurd h (by simp), fun x _ => by simp⟩
      rw [Polynomial.coeff_C]
      split_ifs
      · exact Subfield.subset_closure ⟨i, rfl⟩
      · exact F₀.zero_mem
  | func f ts ih =>
    cases f with
    | zero =>
      refine ⟨0, 1, ∅, one_ne_zero, hzero_coeff, hone_coeff, fun _ h => absurd h (by simp),
        fun x _ => ⟨by simp, ?_⟩⟩
      have hz := hF.zero
      simp only [terms, Term.realize] at hz
      have : Term.realize (Fin.cons x p) (Term.func Func.zero ts) =
          Structure.funMap (L := orderedFieldLanguage) Func.zero Fin.elim0 := by
        change Structure.funMap (L := orderedFieldLanguage) Func.zero _ = _
        congr 1; funext i; exact i.elim0
      rw [this, Polynomial.eval_zero, Polynomial.eval_one, zero_div]
      convert hz using 1
      congr 1; funext i; exact i.elim0
    | one =>
      refine ⟨1, 1, ∅, one_ne_zero, hone_coeff, hone_coeff, fun _ h => absurd h (by simp),
        fun x _ => ⟨by simp, ?_⟩⟩
      have ho := hF.one
      simp only [terms, Term.realize] at ho
      have : Term.realize (Fin.cons x p) (Term.func Func.one ts) =
          Structure.funMap (L := orderedFieldLanguage) Func.one Fin.elim0 := by
        change Structure.funMap (L := orderedFieldLanguage) Func.one _ = _
        congr 1; funext i; exact i.elim0
      rw [this, Polynomial.eval_one, div_one]
      convert ho using 1
      congr 1; funext i; exact i.elim0
    | sub =>
      obtain ⟨P₁, Q₁, F₁, hQ₁, hP₁c, hQ₁c, hF₁, heq₁⟩ := ih 0
      obtain ⟨P₂, Q₂, F₂, hQ₂, hP₂c, hQ₂c, hF₂, heq₂⟩ := ih 1
      refine ⟨P₁ * Q₂ - P₂ * Q₁, Q₁ * Q₂, F₁ ∪ F₂, mul_ne_zero hQ₁ hQ₂,
        poly_coeff_mem_sub (poly_coeff_mem_mul hP₁c hQ₂c) (poly_coeff_mem_mul hP₂c hQ₁c),
        poly_coeff_mem_mul hQ₁c hQ₂c,
        fun a ha => (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a), fun x hx => ?_⟩
      have hx₁ : x ∉ F₁ := fun h => hx (Finset.mem_union_left _ h)
      have hx₂ : x ∉ F₂ := fun h => hx (Finset.mem_union_right _ h)
      obtain ⟨hq₁, hr₁⟩ := heq₁ x hx₁
      obtain ⟨hq₂, hr₂⟩ := heq₂ x hx₂
      refine ⟨by rw [Polynomial.eval_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
      have hsub := hF.sub (fun i => (ts i).realize (Fin.cons x p))
      simp only [terms, Term.realize] at hsub ⊢
      rw [hsub, hr₁, hr₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_mul, div_sub_div _ _ hq₁ hq₂, mul_comm (Q₁.eval x) (P₂.eval x)]
    | mul =>
      obtain ⟨P₁, Q₁, F₁, hQ₁, hP₁c, hQ₁c, hF₁, heq₁⟩ := ih 0
      obtain ⟨P₂, Q₂, F₂, hQ₂, hP₂c, hQ₂c, hF₂, heq₂⟩ := ih 1
      refine ⟨P₁ * P₂, Q₁ * Q₂, F₁ ∪ F₂, mul_ne_zero hQ₁ hQ₂,
        poly_coeff_mem_mul hP₁c hP₂c, poly_coeff_mem_mul hQ₁c hQ₂c,
        fun a ha => (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a), fun x hx => ?_⟩
      have hx₁ : x ∉ F₁ := fun h => hx (Finset.mem_union_left _ h)
      have hx₂ : x ∉ F₂ := fun h => hx (Finset.mem_union_right _ h)
      obtain ⟨hq₁, hr₁⟩ := heq₁ x hx₁
      obtain ⟨hq₂, hr₂⟩ := heq₂ x hx₂
      refine ⟨by rw [Polynomial.eval_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
      have hmul := hF.mul (fun i => (ts i).realize (Fin.cons x p))
      simp only [terms, Term.realize] at hmul ⊢
      rw [hmul, hr₁, hr₂, Polynomial.eval_mul, Polynomial.eval_mul, div_mul_div_comm]
    | inv =>
      obtain ⟨P₁, Q₁, F₁, hQ₁, hP₁c, hQ₁c, hF₁, heq₁⟩ := ih 0
      by_cases hP₁ : P₁ = 0
      · refine ⟨0, 1, F₁, one_ne_zero, hzero_coeff, hone_coeff, hF₁, fun x hx => ?_⟩
        obtain ⟨_, hr₁⟩ := heq₁ x hx
        refine ⟨by simp, ?_⟩
        have hinv := hF.inv (fun i => (ts i).realize (Fin.cons x p))
        simp only [terms, Term.realize] at hinv ⊢
        rw [hinv, hr₁, hP₁]
        simp
      · refine ⟨Q₁, P₁, F₁ ∪ P₁.roots.toFinset, hP₁, hQ₁c, hP₁c, ?_, fun x hx => ?_⟩
        · intro a ha
          rcases Finset.mem_union.mp ha with ha | ha
          · exact hF₁ a ha
          · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP₁] at ha
            exact ⟨P₁, hP₁, hP₁c, ha⟩
        · have hx₁ : x ∉ F₁ := fun h => hx (Finset.mem_union_left _ h)
          have hxp : P₁.eval x ≠ 0 := by
            intro h0
            exact hx (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₁).mpr h0)))
          obtain ⟨hq₁, hr₁⟩ := heq₁ x hx₁
          refine ⟨hxp, ?_⟩
          have hinv := hF.inv (fun i => (ts i).realize (Fin.cons x p))
          simp only [terms, Term.realize] at hinv ⊢
          rw [hinv, hr₁, inv_div]

/-- A subset `s ⊆ K` is cut-constant relative to a finite set `F` if no membership change can occur
between two points `x < y` with no element of `F` lying in `[x, y]`. -/
def CutConstant (F : Finset K) (s : Set K) : Prop :=
  ∀ x y : K, x < y → (∀ a ∈ F, ¬(x ≤ a ∧ a ≤ y)) → (x ∈ s ↔ y ∈ s)

omit [Field K] [IsStrictOrderedRing K] in
theorem cutConstant_mono {F₁ F₂ : Finset K} (h : F₁ ⊆ F₂) {s : Set K}
    (hs : CutConstant F₁ s) : CutConstant F₂ s :=
  fun x y hxy hno => hs x y hxy (fun a ha => hno a (h ha))

/-- A unary cell `c` is open if it is `Set.univ`, `Iio a`, `Ioi a`, or `Ioo a b`. -/
def IsOpenUnaryCell (c : Set K) : Prop :=
  c = Set.univ ∨ (∃ a, c = Set.Iio a) ∨ (∃ a, c = Set.Ioi a) ∨ (∃ a b, c = Set.Ioo a b)

omit [Field K] [IsStrictOrderedRing K] in
theorem isOpenUnaryCell_isUnaryCell {c : Set K} (h : IsOpenUnaryCell c) : IsUnaryCell c := by
  rcases h with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))

omit [Field K] [IsStrictOrderedRing K] in
theorem isOpenUnaryCell_convex {c : Set K} (hc : IsOpenUnaryCell c)
    {x y a : K} (hx : x ∈ c) (hy : y ∈ c) (hxa : x ≤ a) (hay : a ≤ y) : a ∈ c := by
  rcases hc with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b₁, b₂, rfl⟩
  · trivial
  · exact lt_of_le_of_lt hay hy
  · exact lt_of_lt_of_le hx hxa
  · exact ⟨lt_of_lt_of_le hx.1 hxa, lt_of_le_of_lt hay hy.2⟩

/-- Splitting a single open unary cell at a point `x` produces at most 3 cells (open or `{x}`). -/
private def splitOpenCell (x : K) (c : Set K) : Finset (Set K) :=
  if x ∈ c then
    {c ∩ Set.Iio x, {x}, c ∩ Set.Ioi x}
  else
    {c}

omit [Field K] [IsStrictOrderedRing K] in
private theorem splitOpenCell_mem_isOpen_inter_Iio (x : K) {c : Set K} (hc : IsOpenUnaryCell c) :
    IsOpenUnaryCell (c ∩ Set.Iio x) := by
  rcases hc with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · right; left; exact ⟨x, by simp⟩
  · right; left; exact ⟨min a x, by ext y; simp [lt_min_iff]⟩
  · right; right; right; exact ⟨a, x, rfl⟩
  · right; right; right; exact ⟨a, min b x, by ext y; simp [Set.Ioo, lt_min_iff, and_assoc]⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem splitOpenCell_mem_isOpen_inter_Ioi (x : K) {c : Set K} (hc : IsOpenUnaryCell c) :
    IsOpenUnaryCell (c ∩ Set.Ioi x) := by
  rcases hc with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · right; right; left; exact ⟨x, by simp⟩
  · right; right; right; exact ⟨x, a, by ext y; simp [Set.Ioo, and_comm]⟩
  · right; right; left; exact ⟨max a x, by ext y; simp [max_lt_iff]⟩
  · right; right; right; exact ⟨max a x, b, by ext y; simp [Set.Ioo, max_lt_iff, and_assoc, and_comm]⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- Any finite set `F : Finset K` induces a finite partition of `Set.univ` into unary cells, each
of which is either `{a}` with `a ∈ F` or an open unary cell disjoint from `F`. -/
theorem exists_cell_partition_of_finset (F : Finset K) :
    ∃ cells : Finset (Set K),
      (∀ c ∈ cells, (∃ a ∈ F, c = {a}) ∨ (IsOpenUnaryCell c ∧ ∀ a ∈ F, a ∉ c)) ∧
      Set.univ = ⋃ c ∈ cells, c := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨{Set.univ}, fun c hc => ?_, by simp⟩
    rw [Finset.mem_singleton] at hc
    subst hc
    exact Or.inr ⟨Or.inl rfl, fun _ h => absurd h (by simp)⟩
  | @insert x F hx ih =>
    obtain ⟨cells, hcells, hcov⟩ := ih
    let step (c : Set K) : Finset (Set K) :=
      if IsOpenUnaryCell c then splitOpenCell x c else {c}
    refine ⟨cells.biUnion step, ?_, ?_⟩
    · intro d hd
      obtain ⟨c, hc, hd'⟩ := Finset.mem_biUnion.mp hd
      rcases hcells c hc with ⟨a, haF, rfl⟩ | ⟨hopen, hdisj⟩
      · by_cases hopen' : IsOpenUnaryCell ({a} : Set K)
        · simp only [step, ite_eq_left hopen', splitOpenCell] at hd'
          split_ifs at hd' with hxa
          · have hxa_eq : x = a := by simpa using hxa
            exact absurd (hxa_eq ▸ haF) hx
          · rw [Finset.mem_singleton] at hd'
            subst hd'
            exact Or.inl ⟨a, Finset.mem_insert_of_mem haF, rfl⟩
        · simp only [step, ite_eq_right hopen', Finset.mem_singleton] at hd'
          subst hd'
          exact Or.inl ⟨a, Finset.mem_insert_of_mem haF, rfl⟩
      · simp only [step, ite_eq_left hopen, splitOpenCell] at hd'
        split_ifs at hd' with hxc
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
          rcases hd' with rfl | rfl | rfl
          · right
            refine ⟨splitOpenCell_mem_isOpen_inter_Iio x hopen, fun a ha => ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | haF
            · exact fun h => lt_irrefl _ h.2
            · exact fun h => hdisj a haF h.1
          · exact Or.inl ⟨x, Finset.mem_insert_self x F, rfl⟩
          · right
            refine ⟨splitOpenCell_mem_isOpen_inter_Ioi x hopen, fun a ha => ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | haF
            · exact fun h => lt_irrefl _ h.2
            · exact fun h => hdisj a haF h.1
        · rw [Finset.mem_singleton] at hd'
          subst hd'
          right
          refine ⟨hopen, fun a ha => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | haF
          · exact hxc
          · exact hdisj a haF
    · ext y
      simp only [Set.mem_univ, true_iff, Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
      have hy : y ∈ ⋃ c ∈ cells, c := hcov ▸ Set.mem_univ y
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
      by_cases hopen : IsOpenUnaryCell c
      · by_cases hxc : x ∈ c
        · rcases lt_trichotomy y x with hlt | rfl | hgt
          · exact ⟨c ∩ Set.Iio x, ⟨c, hc, by simp [step, hopen, splitOpenCell, hxc]⟩, hyc, hlt⟩
          · exact ⟨{y}, ⟨c, hc, by simp [step, hopen, splitOpenCell, hxc]⟩, rfl⟩
          · exact ⟨c ∩ Set.Ioi x, ⟨c, hc, by simp [step, hopen, splitOpenCell, hxc]⟩, hyc, hgt⟩
        · exact ⟨c, ⟨c, hc, by simp [step, hopen, splitOpenCell, hxc]⟩, hyc⟩
      · exact ⟨c, ⟨c, hc, by simp [step, hopen]⟩, hyc⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- Every cut-constant set relative to a finite set `F` is a finite union of unary cells. -/
theorem isFiniteUnionOfCells_of_cutConstant {F : Finset K} {s : Set K} (hs : CutConstant F s) :
    ∃ cells : Finset (Set K), (∀ c ∈ cells, IsUnaryCell c) ∧ s = ⋃ c ∈ cells, c := by
  obtain ⟨cells, hcells, hcov⟩ := exists_cell_partition_of_finset F
  refine ⟨cells.filter (fun c => ∃ x ∈ c, x ∈ s), ?_, ?_⟩
  · intro c hc
    rcases hcells c (Finset.mem_filter.mp hc).1 with ⟨a, _, rfl⟩ | ⟨hopen, _⟩
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact isOpenUnaryCell_isUnaryCell hopen
  · ext y
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro hy
      have hy' : y ∈ ⋃ c ∈ cells, c := hcov ▸ Set.mem_univ y
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy'
      exact ⟨c, ⟨hc, y, hyc, hy⟩, hyc⟩
    · rintro ⟨c, ⟨hc, x, hxc, hxs⟩, hyc⟩
      rcases hcells c hc with ⟨a, _, rfl⟩ | ⟨hopen, hdisj⟩
      · rw [Set.mem_singleton_iff] at hxc hyc
        rwa [hyc, ← hxc]
      · rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact (hs x y hlt fun a ha ⟨hxa, hay⟩ =>
            hdisj a ha (isOpenUnaryCell_convex hopen hxc hyc hxa hay)).mp hxs
        · exact hxs
        · exact (hs y x hgt fun a ha ⟨hya, hax⟩ =>
            hdisj a ha (isOpenUnaryCell_convex hopen hyc hxc hya hax)).mpr hxs

/-- Any nonempty open unary cell in an ordered field contains at least two distinct points. -/
theorem exists_ne_of_mem_isOpenUnaryCell {c : Set K} (hc : IsOpenUnaryCell c) {q : K} (hq : q ∈ c) :
    ∃ y ∈ c, y ≠ q := by
  rcases hc with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨q + 1, Set.mem_univ _, by linarith⟩
  · exact ⟨q - 1, by change q - 1 < a; linarith [show q < a from hq], by linarith⟩
  · exact ⟨q + 1, by change a < q + 1; linarith [show a < q from hq], by linarith⟩
  · have h2 : (0 : K) < 2 := by norm_num
    refine ⟨(q + b) / 2, ⟨?_, ?_⟩, ?_⟩
    · have hqb : q < b := hq.2
      have haq : a < q := hq.1
      have : 2 * a < q + b := by linarith
      exact (lt_div_iff₀ h2).mpr (by linarith)
    · have hqb : q < b := hq.2
      exact (div_lt_iff₀ h2).mpr (by linarith)
    · intro heq
      have : q + b = 2 * q := by
        have := (div_eq_iff h2.ne').mp heq
        linarith
      linarith [hq.2]

/-- If a singleton `{q}` is cut-constant relative to `F`, then `q ∈ F`. -/
theorem mem_finset_of_cutConstant_singleton {F : Finset K} {q : K} (hs : CutConstant F {q}) :
    q ∈ F := by
  obtain ⟨cells, hcells, hcov⟩ := exists_cell_partition_of_finset F
  have hq : q ∈ ⋃ c ∈ cells, c := hcov ▸ Set.mem_univ q
  obtain ⟨c, hc, hqc⟩ := Set.mem_iUnion₂.mp hq
  rcases hcells c hc with ⟨a, haF, rfl⟩ | ⟨hopen, hdisj⟩
  · rw [Set.mem_singleton_iff] at hqc
    rwa [hqc]
  · obtain ⟨y, hyc, hyq⟩ := exists_ne_of_mem_isOpenUnaryCell hopen hqc
    have hy_mem : y ∈ ({q} : Set K) := by
      rcases lt_trichotomy q y with hlt | hEq | hgt
      · exact (hs q y hlt fun a ha ⟨hqa, hay⟩ =>
          hdisj a ha (isOpenUnaryCell_convex hopen hqc hyc hqa hay)).mp rfl
      · exact absurd hEq.symm hyq
      · exact (hs y q hgt fun a ha ⟨hya, haq⟩ =>
          hdisj a ha (isOpenUnaryCell_convex hopen hyc hqc hya haq)).mpr rfl
    exact absurd hy_mem hyq

/-- Every quantifier-free `orderedFieldLanguage`-formula in `(x, p)` defines a cut-constant set
relative to a finite set `F` of elements algebraic over `Subfield.closure (Set.range p)`. -/
theorem qf_formula_cutConstant [orderedFieldLanguage.Structure K] [K ⊨ realTheory]
    (hF : InterpretsOrderedFieldTerms (A := K) terms) {m : ℕ} (p : Fin m → K)
    {φ : orderedFieldLanguage.Formula (Fin (m + 1))} (hφ : φ.IsQF) :
    ∃ F : Finset K,
      (∀ a ∈ F, IsPolyRootOver (Subfield.closure (Set.range p)) a) ∧
      CutConstant F {x : K | φ.Realize (Fin.cons x p)} := by
  let F₀ := Subfield.closure (Set.range p)
  induction hφ with
  | falsum =>
    exact ⟨∅, fun _ h => absurd h (by simp), fun _ _ _ _ => Iff.rfl⟩
  | of_isAtomic hAt =>
    let drop0 : Fin (m + 1) ⊕ Fin 0 → Fin (m + 1) := Sum.elim id Fin.elim0
    have hdrop0 (t : orderedFieldLanguage.Term (Fin (m + 1) ⊕ Fin 0)) (z : K) :
        (t.relabel drop0).realize (Fin.cons z p) = t.realize (Sum.elim (Fin.cons z p) default) := by
      rw [Term.realize_relabel]
      congr 1; funext u
      cases u with
      | inl i => rfl
      | inr i => exact i.elim0
    cases hAt with
    | equal t₁ t₂ =>
      obtain ⟨P₁, Q₁, F₁, hQ₁, hP₁c, hQ₁c, hF₁, heq₁⟩ :=
        term_eq_div_poly_off_finset hF p (t₁.relabel drop0)
      obtain ⟨P₂, Q₂, F₂, hQ₂, hP₂c, hQ₂c, hF₂, heq₂⟩ :=
        term_eq_div_poly_off_finset hF p (t₂.relabel drop0)
      let R : K[X] := P₁ * Q₂ - P₂ * Q₁
      have hRc : ∀ i, R.coeff i ∈ F₀ :=
        poly_coeff_mem_sub (poly_coeff_mem_mul hP₁c hQ₂c) (poly_coeff_mem_mul hP₂c hQ₁c)
      by_cases hR : R = 0
      · refine ⟨F₁ ∪ F₂, fun a ha => (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a), ?_⟩
        intro x y hxy hno
        have hx₁ : x ∉ F₁ := fun h => hno x (Finset.mem_union_left _ h) ⟨le_rfl, hxy.le⟩
        have hx₂ : x ∉ F₂ := fun h => hno x (Finset.mem_union_right _ h) ⟨le_rfl, hxy.le⟩
        have hy₁ : y ∉ F₁ := fun h => hno y (Finset.mem_union_left _ h) ⟨hxy.le, le_rfl⟩
        have hy₂ : y ∉ F₂ := fun h => hno y (Finset.mem_union_right _ h) ⟨hxy.le, le_rfl⟩
        obtain ⟨hqx₁, hrx₁⟩ := heq₁ x hx₁
        obtain ⟨hqx₂, hrx₂⟩ := heq₂ x hx₂
        obtain ⟨hqy₁, hry₁⟩ := heq₁ y hy₁
        obtain ⟨hqy₂, hry₂⟩ := heq₂ y hy₂
        rw [hdrop0] at hrx₁ hrx₂ hry₁ hry₂
        have heval_zero (z : K) : P₁.eval z * Q₂.eval z = P₂.eval z * Q₁.eval z := by
          have := congrArg (Polynomial.eval z) hR
          simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero] at this
          exact sub_eq_zero.mp this
        change t₁.realize (Sum.elim (Fin.cons x p) default) =
            t₂.realize (Sum.elim (Fin.cons x p) default) ↔
          t₁.realize (Sum.elim (Fin.cons y p) default) =
            t₂.realize (Sum.elim (Fin.cons y p) default)
        rw [hrx₁, hrx₂, hry₁, hry₂, div_eq_div_iff hqx₁ hqx₂, div_eq_div_iff hqy₁ hqy₂]
        exact ⟨fun _ => heval_zero y, fun _ => heval_zero x⟩
      · refine ⟨F₁ ∪ F₂ ∪ R.roots.toFinset, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_union.mp ha with ha | ha
          · exact (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a)
          · rw [Multiset.mem_toFinset, Polynomial.mem_roots hR] at ha
            exact ⟨R, hR, hRc, ha⟩
        · intro x y hxy hno
          have hxF : x ∉ F₁ ∪ F₂ ∪ R.roots.toFinset :=
            fun h => hno x h ⟨le_rfl, hxy.le⟩
          have hyF : y ∉ F₁ ∪ F₂ ∪ R.roots.toFinset :=
            fun h => hno y h ⟨hxy.le, le_rfl⟩
          have hx₁ : x ∉ F₁ := fun h => hxF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hx₂ : x ∉ F₂ := fun h => hxF (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hxR : R.eval x ≠ 0 := fun h0 =>
            hxF (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h0)))
          have hy₁ : y ∉ F₁ := fun h => hyF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hy₂ : y ∉ F₂ := fun h => hyF (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hyR : R.eval y ≠ 0 := fun h0 =>
            hyF (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h0)))
          obtain ⟨hqx₁, hrx₁⟩ := heq₁ x hx₁
          obtain ⟨hqx₂, hrx₂⟩ := heq₂ x hx₂
          obtain ⟨hqy₁, hry₁⟩ := heq₁ y hy₁
          obtain ⟨hqy₂, hry₂⟩ := heq₂ y hy₂
          rw [hdrop0] at hrx₁ hrx₂ hry₁ hry₂
          change t₁.realize (Sum.elim (Fin.cons x p) default) =
              t₂.realize (Sum.elim (Fin.cons x p) default) ↔
            t₁.realize (Sum.elim (Fin.cons y p) default) =
              t₂.realize (Sum.elim (Fin.cons y p) default)
          rw [hrx₁, hrx₂, hry₁, hry₂, div_eq_div_iff hqx₁ hqx₂, div_eq_div_iff hqy₁ hqy₂]
          have hfx : P₁.eval x * Q₂.eval x ≠ P₂.eval x * Q₁.eval x := by
            intro h; apply hxR
            simp [R, h]
          have hfy : P₁.eval y * Q₂.eval y ≠ P₂.eval y * Q₁.eval y := by
            intro h; apply hyR
            simp [R, h]
          exact ⟨fun h => absurd h hfx, fun h => absurd h hfy⟩
    | rel r ts =>
      cases r with
      | le =>
        obtain ⟨P₁, Q₁, F₁, hQ₁, hP₁c, hQ₁c, hF₁, heq₁⟩ :=
          term_eq_div_poly_off_finset hF p ((ts 0).relabel drop0)
        obtain ⟨P₂, Q₂, F₂, hQ₂, hP₂c, hQ₂c, hF₂, heq₂⟩ :=
          term_eq_div_poly_off_finset hF p ((ts 1).relabel drop0)
        let R : K[X] := (P₂ * Q₁ - P₁ * Q₂) * (Q₁ * Q₂)
        have hRc : ∀ i, R.coeff i ∈ F₀ :=
          poly_coeff_mem_mul
            (poly_coeff_mem_sub (poly_coeff_mem_mul hP₂c hQ₁c) (poly_coeff_mem_mul hP₁c hQ₂c))
            (poly_coeff_mem_mul hQ₁c hQ₂c)
        have hdiv_le (z : K) (hz₁ : z ∉ F₁) (hz₂ : z ∉ F₂) :
            (BoundedFormula.rel Rel.le ts).Realize (Fin.cons z p) default ↔ 0 ≤ R.eval z := by
          obtain ⟨hq₁, hr₁⟩ := heq₁ z hz₁
          obtain ⟨hq₂, hr₂⟩ := heq₂ z hz₂
          rw [hdrop0] at hr₁ hr₂
          change Structure.RelMap terms.le (fun i => (ts i).realize (Sum.elim (Fin.cons z p) default)) ↔ _
          rw [hF.le, hr₁, hr₂]
          have hq12 : Q₁.eval z * Q₂.eval z ≠ 0 := mul_ne_zero hq₁ hq₂
          have hsq : 0 < (Q₁.eval z * Q₂.eval z) * (Q₁.eval z * Q₂.eval z) :=
            mul_self_pos.mpr hq12
          have hsub : P₂.eval z / Q₂.eval z - P₁.eval z / Q₁.eval z =
              (P₂.eval z * Q₁.eval z - P₁.eval z * Q₂.eval z) / (Q₁.eval z * Q₂.eval z) := by
            rw [div_sub_div _ _ hq₂ hq₁, mul_comm (Q₂.eval z) (Q₁.eval z), mul_comm (Q₂.eval z) (P₁.eval z)]
          rw [← sub_nonneg, hsub, ← mul_nonneg_iff_of_pos_right hsq]
          have hmul : (P₂.eval z * Q₁.eval z - P₁.eval z * Q₂.eval z) / (Q₁.eval z * Q₂.eval z) *
              ((Q₁.eval z * Q₂.eval z) * (Q₁.eval z * Q₂.eval z)) = R.eval z := by
            simp only [R, Polynomial.eval_mul, Polynomial.eval_sub]
            field_simp [hq12]
          rw [hmul]
        by_cases hR : R = 0
        · refine ⟨F₁ ∪ F₂, fun a ha => (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a), ?_⟩
          intro x y hxy hno
          have hx₁ : x ∉ F₁ := fun h => hno x (Finset.mem_union_left _ h) ⟨le_rfl, hxy.le⟩
          have hx₂ : x ∉ F₂ := fun h => hno x (Finset.mem_union_right _ h) ⟨le_rfl, hxy.le⟩
          have hy₁ : y ∉ F₁ := fun h => hno y (Finset.mem_union_left _ h) ⟨hxy.le, le_rfl⟩
          have hy₂ : y ∉ F₂ := fun h => hno y (Finset.mem_union_right _ h) ⟨hxy.le, le_rfl⟩
          change (BoundedFormula.rel Rel.le ts).Realize (Fin.cons x p) default ↔
            (BoundedFormula.rel Rel.le ts).Realize (Fin.cons y p) default
          rw [hdiv_le x hx₁ hx₂, hdiv_le y hy₁ hy₂, hR]
          simp
        · refine ⟨F₁ ∪ F₂ ∪ R.roots.toFinset, ?_, ?_⟩
          · intro a ha
            rcases Finset.mem_union.mp ha with ha | ha
            · exact (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a)
            · rw [Multiset.mem_toFinset, Polynomial.mem_roots hR] at ha
              exact ⟨R, hR, hRc, ha⟩
          · intro x y hxy hno
            have hxF : x ∉ F₁ ∪ F₂ ∪ R.roots.toFinset := fun h => hno x h ⟨le_rfl, hxy.le⟩
            have hyF : y ∉ F₁ ∪ F₂ ∪ R.roots.toFinset := fun h => hno y h ⟨hxy.le, le_rfl⟩
            have hx₁ : x ∉ F₁ := fun h => hxF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            have hx₂ : x ∉ F₂ := fun h => hxF (Finset.mem_union_left _ (Finset.mem_union_right _ h))
            have hy₁ : y ∉ F₁ := fun h => hyF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
            have hy₂ : y ∉ F₂ := fun h => hyF (Finset.mem_union_left _ (Finset.mem_union_right _ h))
            have hxR : R.eval x ≠ 0 := fun h0 =>
              hxF (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h0)))
            have hyR : R.eval y ≠ 0 := fun h0 =>
              hyF (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h0)))
            change (BoundedFormula.rel Rel.le ts).Realize (Fin.cons x p) default ↔
              (BoundedFormula.rel Rel.le ts).Realize (Fin.cons y p) default
            rw [hdiv_le x hx₁ hx₂, hdiv_le y hy₁ hy₂]
            have hprod_nonneg : 0 ≤ R.eval x * R.eval y := by
              by_contra hneg
              rw [not_le] at hneg
              obtain ⟨z, hxz, hzy, hz0⟩ := poly_ivt_of_models_realTheory hF R hxy hneg
              exact hno z (Finset.mem_union_right _
                (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr hz0))) ⟨hxz.le, hzy.le⟩
            constructor
            · intro hxpos
              have hxpos' : 0 < R.eval x := lt_of_le_of_ne hxpos hxR.symm
              exact nonneg_of_mul_nonneg_right hprod_nonneg hxpos'
            · intro hypos
              have hypos' : 0 < R.eval y := lt_of_le_of_ne hypos hyR.symm
              exact nonneg_of_mul_nonneg_left hprod_nonneg hypos'
  | imp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hc₁⟩ := ih₁
    obtain ⟨F₂, hF₂, hc₂⟩ := ih₂
    refine ⟨F₁ ∪ F₂, fun a ha => (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a), ?_⟩
    intro x y hxy hno
    have h1 := hc₁ x y hxy (fun a ha => hno a (Finset.mem_union_left _ ha))
    have h2 := hc₂ x y hxy (fun a ha => hno a (Finset.mem_union_right _ ha))
    change ( _ → _ ) ↔ ( _ → _ )
    simp only [Formula.Realize] at h1 h2 ⊢
    exact imp_congr h1 h2

/-- Unpack `A.Definable₁ L s` into a formula in `Fin (m + 1)` with finitely many parameters
from `A`. -/
theorem definable₁_exists_fin_formula {L : FirstOrder.Language.{0, 0}} {M : Type z} [L.Structure M]
    {A : Set M} {s : Set M} (h : A.Definable₁ L s) :
    ∃ (m : ℕ) (p : Fin m → A) (φ : L.Formula (Fin (m + 1))),
      ∀ x : M, x ∈ s ↔ φ.Realize (Fin.cons x (fun i => (p i : M))) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at h
  obtain ⟨ψ, hψ⟩ := h
  let S : Finset A := ψ.freeVarFinset.biUnion (fun
    | Sum.inl a => {a}
    | Sum.inr _ => ∅)
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let p : Fin (Fintype.card S) → A := fun i => (e.symm i).val
  let ρ : ψ.freeVarFinset → Fin (Fintype.card S + 1) := fun v =>
    match v.val, v.property with
    | Sum.inl a, hv => (e ⟨a, Finset.mem_biUnion.mpr ⟨Sum.inl a, hv, Finset.mem_singleton_self a⟩⟩).succ
    | Sum.inr _, _ => 0
  refine ⟨Fintype.card S, p, ψ.restrictFreeVar ρ, fun x => ?_⟩
  have hmem : x ∈ s ↔ (fun _ : Fin 1 => x) ∈ {v | ψ.Realize (Sum.elim (↑) v)} := by
    change (fun _ : Fin 1 => x) ∈ {v : Fin 1 → M | v 0 ∈ s} ↔ _
    rw [hψ]
  rw [hmem, Set.mem_ofPred_eq]
  exact (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := ρ)
    (v := Fin.cons x (fun i => (p i : M)))
    (v' := Sum.elim Subtype.val (fun _ : Fin 1 => x)) (fun v => by
      rcases v with ⟨a | i, hv⟩
      · simp only [ρ, Fin.cons_succ, p, Equiv.symm_apply_apply, Sum.elim_inl]
      · simp only [ρ, Fin.cons_zero, Sum.elim_inr])).symm

end CellDecomposition

/-! #### Part 1D: Definable closure exchange in `orderedFieldLanguage` -/

section DefinableExchange

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [orderedFieldLanguage.Structure K]

/-- Finite disjunction of a `Fin m`-indexed family of `orderedFieldLanguage`-formulas. -/
def orFinFormula {α : Type*} : ∀ {m : ℕ}, (Fin m → orderedFieldLanguage.Formula α) →
    orderedFieldLanguage.Formula α
  | 0, _ => ⊥
  | _ + 1, fs => fs 0 ⊔ orFinFormula (fun i => fs i.succ)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem realize_orFinFormula {α : Type*} {m : ℕ}
    (fs : Fin m → orderedFieldLanguage.Formula α) (env : α → K) :
    (orFinFormula fs).Realize env ↔ ∃ i : Fin m, (fs i).Realize env := by
  induction m with
  | zero => simp [orFinFormula]
  | succ m ih =>
    simp only [orFinFormula, Formula.realize_sup, ih]
    refine ⟨fun h => h.elim (fun h0 => ⟨0, h0⟩) (fun ⟨i, hi⟩ => ⟨i.succ, hi⟩), ?_⟩
    rintro ⟨i, hi⟩
    refine Fin.cases (motive := fun i => (fs i).Realize env → _) Or.inl (fun j hj => Or.inr ⟨j, hj⟩) i hi

omit [IsStrictOrderedRing K] in
/-- Every element of `Subfield.closure A` is the realization of an `orderedFieldLanguage`-term
with variables in `A`. -/
theorem exists_term_of_mem_subfield_closure (hF : InterpretsOrderedFieldTerms (A := K) terms)
    (A : Set K) {x : K} (hx : x ∈ Subfield.closure A) :
    ∃ t : orderedFieldLanguage.Term A, t.realize Subtype.val = x := by
  let S : Subfield K :=
    { carrier := {y : K | ∃ t : orderedFieldLanguage.Term A, t.realize Subtype.val = y}
      zero_mem' := ⟨OrderedPuiseux.zeroTerm, OrderedPuiseux.realize_zeroTerm hF _⟩
      one_mem' := ⟨OrderedPuiseux.oneTerm, OrderedPuiseux.realize_oneTerm hF _⟩
      add_mem' := by
        rintro a b ⟨ta, rfl⟩ ⟨tb, rfl⟩
        exact ⟨OrderedPuiseux.addTerm ta tb, OrderedPuiseux.realize_addTerm hF ta tb _⟩
      neg_mem' := by
        rintro a ⟨ta, rfl⟩
        exact ⟨OrderedPuiseux.negTerm ta, OrderedPuiseux.realize_negTerm hF ta _⟩
      mul_mem' := by
        rintro a b ⟨ta, rfl⟩ ⟨tb, rfl⟩
        exact ⟨OrderedPuiseux.mulTerm ta tb, OrderedPuiseux.realize_mulTerm hF ta tb _⟩
      inv_mem' := by
        rintro a ⟨ta, rfl⟩
        exact ⟨OrderedPuiseux.invTerm ta, OrderedPuiseux.realize_invTerm hF ta _⟩ }
  have hAS : A ⊆ S := fun a ha => ⟨.var ⟨a, ha⟩, rfl⟩
  exact (Subfield.closure_le.mpr hAS) hx

omit [IsStrictOrderedRing K] in
/-- If `q` is a root of a nonzero polynomial with coefficients in `Subfield.closure A`, then `{q}`
is `A`-definable in `orderedFieldLanguage` (as the `k`-th root of that polynomial in the order). -/
theorem definable₁_singleton_of_isPolyRootOver (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {A : Set K} {q : K} (hq : IsPolyRootOver (Subfield.closure A) q) :
    A.Definable₁ orderedFieldLanguage {q} := by
  obtain ⟨R, hR, hRc, hRq⟩ := hq
  let n := R.natDegree + 1
  have hterm (i : Fin n) : ∃ t : orderedFieldLanguage.Term A, t.realize Subtype.val = R.coeff i :=
    exists_term_of_mem_subfield_closure hF A (hRc i)
  choose ct hct using hterm
  let rootsBelow : Finset K := R.roots.toFinset.filter (· < q)
  let k := rootsBelow.card
  let rootAt {α : Type z} (embed : A → α) (v : orderedFieldLanguage.Term α) :
      orderedFieldLanguage.Formula α :=
    (polyTerm (fun i : Fin n => (ct i).relabel embed) v).equal OrderedPuiseux.zeroTerm
  have hrootAt {α : Type z} (embed : A → α) (v : orderedFieldLanguage.Term α) (env : α → K)
      (henv : ∀ a : A, env (embed a) = a) :
      (rootAt embed v).Realize env ↔ R.eval (v.realize env) = 0 := by
    simp only [rootAt, Formula.realize_equal, realize_polyTerm hF,
      OrderedPuiseux.realize_zeroTerm hF, Term.realize_relabel]
    have hcomp : env ∘ embed = Subtype.val := funext henv
    rw [hcomp]
    simp only [hct]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  let xVar : orderedFieldLanguage.Term ((A ⊕ Fin 1) ⊕ Fin k) := .var (.inl (.inr 0))
  let yVar (i : Fin k) : orderedFieldLanguage.Term ((A ⊕ Fin 1) ⊕ Fin k) := .var (.inr i)
  let xVar' : orderedFieldLanguage.Term (((A ⊕ Fin 1) ⊕ Fin k) ⊕ Fin 1) :=
    .var (.inl (.inl (.inr 0)))
  let yVar' (i : Fin k) : orderedFieldLanguage.Term (((A ⊕ Fin 1) ⊕ Fin k) ⊕ Fin 1) :=
    .var (.inl (.inr i))
  let zVar' : orderedFieldLanguage.Term (((A ⊕ Fin 1) ⊕ Fin k) ⊕ Fin 1) := .var (.inr 0)
  let distinctForm : orderedFieldLanguage.Formula ((A ⊕ Fin 1) ⊕ Fin k) :=
    OrderedPuiseux.allFinFormula fun i : Fin k =>
      OrderedPuiseux.allFinFormula fun j : Fin k =>
        if (i : ℕ) < (j : ℕ) then OrderedPuiseux.ltForm (yVar i) (yVar j) else ⊤
  let allBelowForm : orderedFieldLanguage.Formula ((A ⊕ Fin 1) ⊕ Fin k) :=
    Formula.iAlls (Fin 1)
      ((rootAt (fun a => .inl (.inl (.inl a))) zVar').imp
        ((OrderedPuiseux.ltForm zVar' xVar').imp
          (orFinFormula fun i : Fin k => zVar'.equal (yVar' i))))
  let ψ : orderedFieldLanguage.Formula (A ⊕ Fin 1) :=
    rootAt Sum.inl (.var (.inr 0)) ⊓
      Formula.iExs (Fin k)
        (OrderedPuiseux.allFinFormula (fun i : Fin k =>
            rootAt (fun a => .inl (.inl a)) (yVar i) ⊓ OrderedPuiseux.ltForm (yVar i) xVar) ⊓
          distinctForm ⊓ allBelowForm)
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨ψ, ?_⟩
  ext v
  change v 0 = q ↔ ψ.Realize (Sum.elim Subtype.val v)
  have hreal : ψ.Realize (Sum.elim Subtype.val v) ↔
      R.eval (v 0) = 0 ∧
      ∃ y : Fin k → K,
        (∀ i, R.eval (y i) = 0 ∧ y i < v 0) ∧
        (∀ i j : Fin k, (i : ℕ) < (j : ℕ) → y i < y j) ∧
        (∀ z : K, R.eval z = 0 → z < v 0 → ∃ i, z = y i) := by
    simp only [ψ, Formula.realize_inf, Formula.realize_iExs, OrderedPuiseux.realize_allFinFormula,
      OrderedPuiseux.realize_ltForm hF, xVar, yVar]
    refine and_congr (by simpa using hrootAt Sum.inl (.var (.inr 0)) (Sum.elim Subtype.val v) (fun _ => rfl)) ?_
    refine exists_congr fun y => ?_
    rw [and_assoc]
    refine and_congr ?_ ?_
    · refine forall_congr' fun i => ?_
      have hi_root := hrootAt (fun a => Sum.inl (Sum.inl a)) (.var (.inr i))
        (Sum.elim (Sum.elim Subtype.val v) y) (fun _ => rfl)
      exact and_congr (by simpa using hi_root) (by simp)
    · refine and_congr ?_ ?_
      · simp only [distinctForm, OrderedPuiseux.realize_allFinFormula]
        constructor
        · intro h i j hij
          have hij' := h i j
          rw [ite_eq_left hij] at hij'
          simpa only [OrderedPuiseux.realize_ltForm hF, yVar, Term.realize_var, Sum.elim_inr] using hij'
        · intro h i j
          split_ifs with hij
          · simpa only [OrderedPuiseux.realize_ltForm hF, yVar, Term.realize_var, Sum.elim_inr] using h i j hij
          · simp
      · simp only [allBelowForm, Formula.realize_iAlls, Formula.realize_imp,
          OrderedPuiseux.realize_ltForm hF, realize_orFinFormula,
          Formula.realize_equal, zVar', xVar', yVar', Term.realize_var, Sum.elim_inr, Sum.elim_inl]
        constructor
        · intro h z hrz hzv
          have h' := h ![z]
          rw [hrootAt (fun a => Sum.inl (Sum.inl (Sum.inl a))) (.var (.inr 0))
            (Sum.elim (Sum.elim (Sum.elim Subtype.val v) y) ![z]) (fun _ => rfl)] at h'
          exact h' hrz hzv
        · intro h w hrw hwv
          rw [hrootAt (fun a => Sum.inl (Sum.inl (Sum.inl a))) (.var (.inr 0))
            (Sum.elim (Sum.elim (Sum.elim Subtype.val v) y) w) (fun _ => rfl)] at hrw
          exact h (w 0) hrw hwv
  rw [hreal]
  constructor
  · rintro rfl
    refine ⟨hRq, ?_⟩
    let e : Fin k ≃o rootsBelow := rootsBelow.orderIsoOfFin rfl
    refine ⟨fun i => (e i).val, fun i => ?_, fun i j hij => e.strictMono hij, fun z hrz hzq => ?_⟩
    · have hm := Finset.mem_filter.mp (e i).property
      exact ⟨(Polynomial.mem_roots hR).mp (Multiset.mem_toFinset.mp hm.1), hm.2⟩
    · have hzm : z ∈ rootsBelow :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr hrz), hzq⟩
      exact ⟨e.symm ⟨z, hzm⟩, (congrArg Subtype.val (e.apply_symm_apply ⟨z, hzm⟩)).symm⟩
  · rintro ⟨hvR, y, hy, hystrict, hcov⟩
    -- The set `{r ∈ R.roots.toFinset | r < v 0}` has cardinality `k`, equal to `rootsBelow.card`.
    let belowV : Finset K := R.roots.toFinset.filter (· < v 0)
    have hcard : belowV.card = k := by
      have hinj : Function.Injective y := fun i j hij => by
        rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
        · exact absurd hij (hystrict i j h).ne
        · exact Fin.ext h
        · exact absurd hij.symm (hystrict j i h).ne
      have himg : Finset.univ.image y = belowV := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, belowV, Finset.mem_filter,
          Multiset.mem_toFinset, Polynomial.mem_roots hR]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ hy i, fun ⟨hr, hl⟩ =>
          let ⟨i, hi⟩ := hcov z hr hl; ⟨i, hi.symm⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rcases lt_trichotomy (v 0) q with hlt | heq | hgt
    · have hsub : belowV ⊂ rootsBelow := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun hEq => ?_⟩
        · have hz' := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.trans hlt⟩
        · have hv_in : v 0 ∈ rootsBelow :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr hvR), hlt⟩
          rw [← hEq] at hv_in
          exact lt_irrefl _ (Finset.mem_filter.mp hv_in).2
      exact absurd hcard (Finset.card_lt_card hsub).ne
    · exact heq
    · have hsub : rootsBelow ⊂ belowV := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun hEq => ?_⟩
        · have hz' := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.trans hgt⟩
        · have hq_in : q ∈ belowV :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr hRq), hgt⟩
          rw [← hEq] at hq_in
          exact lt_irrefl _ (Finset.mem_filter.mp hq_in).2
      exact absurd hcard.symm (Finset.card_lt_card hsub).ne

omit [orderedFieldLanguage.Structure K] in
/-- Bivariate algebraic exchange: if `q` is a root of a nonzero polynomial over `Subfield.closure (insert r A)`
and `q` is not a root of any nonzero polynomial over `Subfield.closure A`, then `r` is a root of a
nonzero polynomial over `Subfield.closure (insert q A)`. -/
theorem isPolyRootOver_exchange {A : Set K} {r q : K}
    (hq_not : ¬ IsPolyRootOver (Subfield.closure A) q)
    (hq : IsPolyRootOver (Subfield.closure (insert r A)) q) :
    IsPolyRootOver (Subfield.closure (insert q A)) r := by
  let F₀ : Subfield K := Subfield.closure A
  let Fq : Subfield K := Subfield.closure (insert q A)
  have hF0_le_Fq : F₀ ≤ Fq := Subfield.closure_mono (Set.subset_insert q A)
  -- Every element of `Subfield.closure (insert r A)` is a ratio `P(r) / Q(r)` with `P, Q ∈ F₀[X]`, `Q(r) ≠ 0`.
  have hrat : ∀ x ∈ Subfield.closure (insert r A),
      ∃ P Q : K[X], (∀ i, P.coeff i ∈ F₀) ∧ (∀ i, Q.coeff i ∈ F₀) ∧
        Q.eval r ≠ 0 ∧ x = P.eval r / Q.eval r := by
    let S : Subfield K :=
      { carrier := {x | ∃ P Q : K[X], (∀ i, P.coeff i ∈ F₀) ∧ (∀ i, Q.coeff i ∈ F₀) ∧
          Q.eval r ≠ 0 ∧ x = P.eval r / Q.eval r}
        zero_mem' := ⟨0, 1, fun _ => by simp [F₀.zero_mem], fun i => by
          rw [Polynomial.coeff_one]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem],
          by simp, by simp⟩
        one_mem' := ⟨1, 1, fun i => by
          rw [Polynomial.coeff_one]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem],
          fun i => by rw [Polynomial.coeff_one]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem],
          by simp, by simp⟩
        add_mem' := by
          rintro a b ⟨P₁, Q₁, hP₁, hQ₁, hq₁, rfl⟩ ⟨P₂, Q₂, hP₂, hQ₂, hq₂, rfl⟩
          refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, fun i => ?_, poly_coeff_mem_mul hQ₁ hQ₂,
            by rw [Polynomial.eval_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
          · rw [Polynomial.coeff_add]
            exact F₀.add_mem (poly_coeff_mem_mul hP₁ hQ₂ i) (poly_coeff_mem_mul hP₂ hQ₁ i)
          · rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
              div_add_div _ _ hq₁ hq₂, mul_comm (Q₁.eval r) (P₂.eval r)]
        neg_mem' := by
          rintro a ⟨P, Q, hP, hQ, hq0, rfl⟩
          refine ⟨-P, Q, fun i => by rw [Polynomial.coeff_neg]; exact F₀.neg_mem (hP i), hQ,
            hq0, by rw [Polynomial.eval_neg, neg_div]⟩
        mul_mem' := by
          rintro a b ⟨P₁, Q₁, hP₁, hQ₁, hq₁, rfl⟩ ⟨P₂, Q₂, hP₂, hQ₂, hq₂, rfl⟩
          exact ⟨P₁ * P₂, Q₁ * Q₂, poly_coeff_mem_mul hP₁ hP₂, poly_coeff_mem_mul hQ₁ hQ₂,
            by rw [Polynomial.eval_mul]; exact mul_ne_zero hq₁ hq₂,
            by rw [Polynomial.eval_mul, Polynomial.eval_mul, div_mul_div_comm]⟩
        inv_mem' := by
          rintro a ⟨P, Q, hP, hQ, hq0, rfl⟩
          by_cases hp : P.eval r = 0
          · refine ⟨0, 1, fun _ => by simp [F₀.zero_mem], fun i => by
              rw [Polynomial.coeff_one]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem],
              by simp, by simp [hp]⟩
          · exact ⟨Q, P, hQ, hP, hp, by rw [inv_div]⟩ }
    have hsub : insert r A ⊆ S := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxA
      · refine ⟨X, 1, fun i => ?_, fun i => ?_, by simp, by simp⟩
        · rw [Polynomial.coeff_X]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem]
        · rw [Polynomial.coeff_one]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem]
      · refine ⟨Polynomial.C x, 1, fun i => ?_, fun i => ?_, by simp, by simp⟩
        · rw [Polynomial.coeff_C]; split_ifs <;> [exact Subfield.subset_closure hxA; exact F₀.zero_mem]
        · rw [Polynomial.coeff_one]; split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem]
    exact fun x hx => (Subfield.closure_le.mpr hsub) hx
  obtain ⟨R, hR, hRc, hRq⟩ := hq
  let d := R.natDegree + 1
  choose P Q hPc hQc hQne hRcoeff using fun i : Fin d => hrat (R.coeff i) (hRc i)
  -- Clear denominators using `D := ∏ j : Fin d, Q j`
  let D : K[X] := ∏ j : Fin d, Q j
  have hDne : D.eval r ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQne j
  let coeffPoly (i : Fin d) : K[X] := P i * ∏ j ∈ Finset.univ.erase i, Q j
  have hcoeffPoly_coeff (i : Fin d) (k : ℕ) : (coeffPoly i).coeff k ∈ F₀ := by
    have hprod_mem : ∀ (s : Finset (Fin d)), ∀ k, (∏ j ∈ s, Q j).coeff k ∈ F₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro k; rw [Finset.prod_empty, Polynomial.coeff_one]
        split_ifs <;> [exact F₀.one_mem; exact F₀.zero_mem]
      | insert a s ha ih =>
        intro k; rw [Finset.prod_insert ha]
        exact poly_coeff_mem_mul (hQc a) ih k
    exact poly_coeff_mem_mul (hPc i) (hprod_mem _) k
  have hcoeffPoly_eval (i : Fin d) : (coeffPoly i).eval r = D.eval r * R.coeff i := by
    rw [hRcoeff i]
    have hDsplit : D.eval r = (Q i).eval r * (∏ j ∈ Finset.univ.erase i, Q j).eval r := by
      simp only [D, Polynomial.eval_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun j => (Q j).eval r) (Finset.mem_univ i)).symm
    rw [hDsplit, Polynomial.eval_mul]
    field_simp [hQne i]
  -- Build polynomial `S(U) = ∑ i : Fin d, C (q ^ i) * coeffPoly i` in `Fq[U]`.
  let S : K[X] := ∑ i : Fin d, Polynomial.C (q ^ (i : ℕ)) * coeffPoly i
  refine ⟨S, ?_, ?_, ?_⟩
  · intro hS0
    -- Pick `i₀` with `R.coeff i₀ ≠ 0`; then `coeffPoly i₀ ≠ 0` (its eval at `r` is nonzero).
    have hcoeff_ne : (coeffPoly ⟨R.natDegree, Nat.lt_succ_self _⟩).eval r ≠ 0 := by
      rw [hcoeffPoly_eval]
      exact mul_ne_zero hDne (Polynomial.leadingCoeff_ne_zero.mpr hR)
    have hpoly_ne : coeffPoly ⟨R.natDegree, Nat.lt_succ_self _⟩ ≠ 0 := fun h0 => by
      rw [h0, Polynomial.eval_zero] at hcoeff_ne; exact hcoeff_ne rfl
    -- Pick some `k` where `(coeffPoly i₀).coeff k ≠ 0`.
    obtain ⟨k, hk⟩ : ∃ k, (coeffPoly ⟨R.natDegree, Nat.lt_succ_self _⟩).coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hpoly_ne (Polynomial.ext fun k => by simpa using hall k)
    let T : K[X] := ∑ i : Fin d, Polynomial.C ((coeffPoly i).coeff k) * X ^ (i : ℕ)
    have hT_coeff (j : ℕ) : T.coeff j = if hj : j < d then (coeffPoly ⟨j, hj⟩).coeff k else 0 := by
      simp only [T, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro b _ hb
          have : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun b _ => ?_
        have : j ≠ (b : ℕ) := fun h => hj (h ▸ b.isLt)
        simp [this]
    have hT_ne : T ≠ 0 := fun h0 => by
      have := congrArg (fun f : K[X] => f.coeff R.natDegree) h0
      rw [hT_coeff, dite_eq_left (Nat.lt_succ_self _), Polynomial.coeff_zero] at this
      exact hk this
    have hT_mem (j : ℕ) : T.coeff j ∈ F₀ := by
      rw [hT_coeff]
      split_ifs with hj
      · exact hcoeffPoly_coeff ⟨j, hj⟩ k
      · exact F₀.zero_mem
    have hT_eval : T.eval q = 0 := by
      have hSk := congrArg (fun f : K[X] => f.coeff k) hS0
      simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hSk
      simpa only [T, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_comm] using hSk
    exact hq_not ⟨T, hT_ne, hT_mem, hT_eval⟩
  · intro k
    simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    exact Fq.toSubring.sum_mem fun i _ =>
      Fq.mul_mem (Fq.pow_mem (Subfield.subset_closure (Set.mem_insert q A)) _)
        (hF0_le_Fq (hcoeffPoly_coeff i k))
  · simp only [S, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      hcoeffPoly_eval]
    have hsum : ∑ i : Fin d, q ^ (i : ℕ) * (D.eval r * R.coeff i) =
        D.eval r * ∑ i : Fin d, R.coeff i * q ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Fin.sum_univ_eq_sum_range (fun i => R.coeff i * q ^ i), ← Polynomial.eval_eq_sum_range,
      hRq, mul_zero]

end DefinableExchange

end PuiseuxEuler

/-! ### Part 1: Completeness of `rcfTheory`, equivalence with `realTheory`, and o-minimality from `hQE` -/

/-- `rcfTheory` is contained in `realTheory = orderedFieldLanguage.completeTheory ℝ` (since `ℝ` is
a real closed ordered field). -/
theorem rcfTheory_subset_realTheory : rcfTheory ⊆ realTheory := by
  intro φ hφ
  letI := standardStructure ℝ
  exact real_models_rcfTheory.realize_of_mem φ hφ

/-- Every model of `realTheory` is a model of `rcfTheory`. -/
theorem models_rcfTheory_of_models_realTheory {M : Type*} [orderedFieldLanguage.Structure M]
    (hM : M ⊨ realTheory) : M ⊨ rcfTheory :=
  Theory.Model.mono hM rcfTheory_subset_realTheory

/-- Under Tarski–Seidenberg quantifier elimination (`hQE : EliminatesQuantifiers rcfTheory`),
the models of `realTheory` and `rcfTheory` coincide in every universe.

Formalizes the completeness / identification of `RCF` with `Th(ℝ)` in §4.1.

Note on Lean form: `realTheory` is `GeneralizedEuler.Section2.OMinimalFieldTheoryExample.realTheory`
(`orderedFieldLanguage.completeTheory ℝ`), while `rcfTheory` is the explicit real-closed-field
axiomatization in `MilnorSection4.OrderedPuiseux`. -/
theorem models_realTheory_iff_models_rcfTheory (hQE : EliminatesQuantifiers rcfTheory)
    (M : Type*) [orderedFieldLanguage.Structure M] :
    M ⊨ realTheory ↔ M ⊨ rcfTheory := by
  constructor
  · exact models_rcfTheory_of_models_realTheory
  · intro hM
    have hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms :=
      Theory.Model.mono hM (fun _ h => Or.inl (Or.inl h))
    letI : Field M := PuiseuxEuler.fieldOfOrderedFieldAxioms hOrd
    letI : LinearOrder M := PuiseuxEuler.linearOrderOfOrderedFieldAxioms hOrd
    haveI : IsStrictOrderedRing M :=
      PuiseuxEuler.isStrictOrderedRingOfOrderedFieldAxioms hOrd (fun x => by
        change Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔
          Structure.RelMap (L := orderedFieldLanguage) Rel.le ![x 0, x 1]
        have : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        rw [← this])
    have hFM : InterpretsOrderedFieldTerms (A := M) terms :=
      PuiseuxEuler.interpretsTermsOfOrderedFieldAxioms hOrd (fun x => by
        change Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔
          Structure.RelMap (L := orderedFieldLanguage) Rel.le ![x 0, x 1]
        have : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        rw [← this])
    letI : orderedFieldLanguage.Structure ℚ := standardStructure ℚ
    letI : orderedFieldLanguage.Structure ℝ := standardStructure ℝ
    haveI : ℝ ⊨ rcfTheory := real_models_rcfTheory
    haveI : M ⊨ rcfTheory := hM
    haveI : Nonempty M := ⟨0⟩
    let i : ℚ ↪[orderedFieldLanguage] M := PuiseuxEuler.ratToOrderedFieldEmb M hFM
    let j : ℚ ↪[orderedFieldLanguage] ℝ :=
      PuiseuxEuler.ratToOrderedFieldEmb ℝ (interprets_standardStructure ℝ)
    refine ⟨fun φ hφ => ?_⟩
    have heq := partialElementaryOfQE_anyVar hQE i j φ default
    have h1 : i ∘ (default : Empty → ℚ) = default := funext fun e => e.elim
    have h2 : j ∘ (default : Empty → ℚ) = default := funext fun e => e.elim
    rw [h1, h2] at heq
    have hφ' : Formula.Realize φ (default : Empty → ℝ) := by
      have hreal : ℝ ⊨ φ := hφ
      rw [Sentence.Realize] at hreal
      convert hreal
    exact heq.mpr hφ'

/-- Under Tarski–Seidenberg quantifier elimination (`hQE : EliminatesQuantifiers rcfTheory`),
`rcfTheory` is a complete theory.

Formalizes completeness of `T = RCF` in §4.1. -/
theorem rcfTheory_isComplete (hQE : EliminatesQuantifiers rcfTheory) :
    rcfTheory.IsComplete := by
  letI := standardStructure ℝ
  haveI : ℝ ⊨ rcfTheory := real_models_rcfTheory
  refine ⟨Theory.Model.isSatisfiable ℝ, fun φ => ?_⟩
  by_cases hφ : ℝ ⊨ φ
  · left
    intro M v xs
    have hMr : M ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE M).mpr M.is_model
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact hMr.realize_of_mem φ hφ
  · right
    intro M v xs
    have hMr : M ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE M).mpr M.is_model
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact hMr.realize_of_mem φ.not hφ

/-- Under `hQE : EliminatesQuantifiers rcfTheory`, `rcfTheory` and `realTheory` have the exact same
semantic consequences for all bounded formulas. -/
theorem rcfTheory_modelsBoundedFormula_iff_realTheory (hQE : EliminatesQuantifiers rcfTheory)
    {α : Type*} {n : ℕ} (φ : orderedFieldLanguage.BoundedFormula α n) :
    rcfTheory ⊨ᵇ φ ↔ realTheory ⊨ᵇ φ := by
  constructor
  · intro h M v xs
    haveI : M ⊨ rcfTheory := models_rcfTheory_of_models_realTheory M.is_model
    exact h.realize_boundedFormula M
  · intro h M v xs
    haveI : M ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE M).mpr M.is_model
    exact h.realize_boundedFormula M

/-- Under `hQE : EliminatesQuantifiers rcfTheory`, the deductive closure of `rcfTheory` is
precisely `realTheory = orderedFieldLanguage.completeTheory ℝ`. -/
theorem consequences_rcfTheory_eq_realTheory (hQE : EliminatesQuantifiers rcfTheory) :
    {φ : orderedFieldLanguage.Sentence | rcfTheory ⊨ᵇ φ} = realTheory := by
  letI := standardStructure ℝ
  haveI : ℝ ⊨ rcfTheory := real_models_rcfTheory
  ext φ
  constructor
  · intro h
    exact h.realize_sentence ℝ
  · intro hφ M v xs
    have hMr : M ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE M).mpr M.is_model
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact hMr.realize_of_mem φ hφ

/-- Under `hQE : EliminatesQuantifiers rcfTheory`, `realTheory` also eliminates quantifiers. -/
theorem realTheory_eliminatesQuantifiers (hQE : EliminatesQuantifiers rcfTheory) :
    EliminatesQuantifiers realTheory := by
  intro n φ
  obtain ⟨ψ, hψ, hiff⟩ := hQE n φ
  exact ⟨ψ, hψ, (rcfTheory_modelsBoundedFormula_iff_realTheory hQE (φ.iff ψ)).mp hiff⟩

/-- **Tarski o-minimality from QE**: `GeneralizedEuler.Section2.OMinimalFieldTheoryExample.RealFieldTheoryIsOMinimal`
follows from `hQE : EliminatesQuantifiers rcfTheory`, unifying the Tarski literature inputs of
`MilnorSection4` and `generalized-Euler` into the single hypothesis `hQE`.

Formalizes the o-minimality of `T = RCF` in §4.1.

Note on Lean form: `RealFieldTheoryIsOMinimal.{z}` is generalized-Euler's textbook formulation of
Tarski's o-minimality theorem (`Section2/OMinimalFieldTheoryExample.lean`), proved here in every
universe `z` from `hQE : EliminatesQuantifiers rcfTheory`. -/
theorem realFieldTheoryIsOMinimal_of_qe (hQE : EliminatesQuantifiers rcfTheory) :
    RealFieldTheoryIsOMinimal.{z} := by
  intro M _ _ hM hle
  have hRcf : M ⊨ rcfTheory := models_rcfTheory_of_models_realTheory hM
  have hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms :=
    Theory.Model.mono hRcf (fun _ h => Or.inl (Or.inl h))
  letI : Field M := PuiseuxEuler.fieldOfOrderedFieldAxioms hOrd
  haveI : IsStrictOrderedRing M :=
    PuiseuxEuler.isStrictOrderedRingOfOrderedFieldAxioms hOrd hle
  have hF : InterpretsOrderedFieldTerms (A := M) terms :=
    PuiseuxEuler.interpretsTermsOfOrderedFieldAxioms hOrd hle
  haveI : Nonempty M := ⟨0⟩
  intro s hs
  obtain ⟨m, p, φ, hφ⟩ := PuiseuxEuler.definable₁_exists_fin_formula hs
  obtain ⟨ψ, hψ, hiff⟩ := hQE (m + 1) φ
  have hreal (x : M) : x ∈ s ↔ ψ.Realize (Fin.cons x (fun i => (p i : M))) := by
    rw [hφ x]
    exact realizes_iff_of_entails hiff (Fin.cons x (fun i => (p i : M)))
  obtain ⟨F, _, hcut⟩ := PuiseuxEuler.qf_formula_cutConstant hF (fun i => (p i : M)) hψ
  have hs_eq : s = {x : M | ψ.Realize (Fin.cons x (fun i => (p i : M)))} := Set.ext hreal
  rw [hs_eq]
  exact PuiseuxEuler.isFiniteUnionOfCells_of_cutConstant hcut

/-- `IsOMinimalFieldTheory realTheory` follows from `hQE : EliminatesQuantifiers rcfTheory`.

Formalizes o-minimality of `T = RCF` (`Th(ℝ)`) in generalized-Euler's `IsOMinimalFieldTheory`
interface. -/
theorem isOMinimalFieldTheory_realTheory_of_qe (hQE : EliminatesQuantifiers rcfTheory) :
    IsOMinimalFieldTheory.{0, 0, z} realTheory :=
  isOMinimalFieldTheory_realTheory (realFieldTheoryIsOMinimal_of_qe hQE)

/-- `IsOMinimalFieldTheory rcfTheory` follows from `hQE : EliminatesQuantifiers rcfTheory`.

Formalizes o-minimality of `T = RCF` in generalized-Euler's `IsOMinimalFieldTheory` interface. -/
theorem isOMinimalFieldTheory_rcfTheory_of_qe (hQE : EliminatesQuantifiers rcfTheory) :
    IsOMinimalFieldTheory.{0, 0, z} rcfTheory := by
  intro A _ _ _ _ hA F hF
  haveI : A ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE A).mpr hA
  exact isOMinimalFieldTheory_realTheory_of_qe hQE A F hF

/-- Definable-closure exchange (`HasDefinableClosureExchange`) holds in every model of `rcfTheory`
under `hQE : EliminatesQuantifiers rcfTheory`. -/
theorem hasDefinableClosureExchange_rcfTheory (hQE : EliminatesQuantifiers rcfTheory)
    (M : Type z) [orderedFieldLanguage.Structure M] [hM : M ⊨ rcfTheory] :
    HasDefinableClosureExchange orderedFieldLanguage M := by
  have hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms :=
    Theory.Model.mono hM (fun _ h => Or.inl (Or.inl h))
  letI : Field M := PuiseuxEuler.fieldOfOrderedFieldAxioms hOrd
  letI : LinearOrder M := PuiseuxEuler.linearOrderOfOrderedFieldAxioms hOrd
  have hle : ∀ x : Fin 2 → M, Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1 := by
    intro x
    change Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔
      Structure.RelMap (L := orderedFieldLanguage) Rel.le ![x 0, x 1]
    have : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [← this]
  haveI : IsStrictOrderedRing M :=
    PuiseuxEuler.isStrictOrderedRingOfOrderedFieldAxioms hOrd hle
  have hF : InterpretsOrderedFieldTerms (A := M) terms :=
    PuiseuxEuler.interpretsTermsOfOrderedFieldAxioms hOrd hle
  haveI : M ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE M).mpr hM
  haveI : Nonempty M := ⟨0⟩
  intro A r q hq_not hq_def
  have hq_root : PuiseuxEuler.IsPolyRootOver (Subfield.closure (insert r A)) q := by
    obtain ⟨m, p, φ, hφ⟩ := PuiseuxEuler.definable₁_exists_fin_formula hq_def
    obtain ⟨ψ, hψ, hiff⟩ := hQE (m + 1) φ
    have hreal (x : M) : x ∈ ({q} : Set M) ↔ ψ.Realize (Fin.cons x (fun i => (p i : M))) := by
      rw [hφ x]
      exact realizes_iff_of_entails hiff (Fin.cons x (fun i => (p i : M)))
    obtain ⟨F, hFroot, hcut⟩ := PuiseuxEuler.qf_formula_cutConstant hF (fun i => (p i : M)) hψ
    have hcut' : PuiseuxEuler.CutConstant F ({q} : Set M) := by
      intro x y hxy hno
      rw [hreal x, hreal y]
      exact hcut x y hxy hno
    have hqF : q ∈ F := PuiseuxEuler.mem_finset_of_cutConstant_singleton hcut'
    obtain ⟨R, hR, hRc, hRq⟩ := hFroot q hqF
    refine ⟨R, hR, fun i => ?_, hRq⟩
    exact Subfield.closure_mono (by rintro _ ⟨j, rfl⟩; exact (p j).property) (hRc i)
  have hq_not_root : ¬ PuiseuxEuler.IsPolyRootOver (Subfield.closure A) q := fun hr =>
    hq_not (PuiseuxEuler.definable₁_singleton_of_isPolyRootOver hF hr)
  exact PuiseuxEuler.definable₁_singleton_of_isPolyRootOver hF
    (PuiseuxEuler.isPolyRootOver_exchange hq_not_root hq_root)

/-! ### Part 2: Universal definitional extension `rcfUnivLanguage` / `rcfUnivTheory` -/

/-- `realTheory = orderedFieldLanguage.completeTheory ℝ` is not syntactically universal
(`Theory.IsUniversal`), since no complete theory of a nonempty structure is universal. -/
theorem not_isUniversal_realTheory : ¬ realTheory.IsUniversal := by
  letI := standardStructure ℝ
  exact not_isUniversal_completeTheory orderedFieldLanguage ℝ

/-- No universal theory in `orderedFieldLanguage` satisfied by `ℝ` can exclude `ℚ` (which is not
real closed), because universal theories are preserved under substructures. -/
theorem not_exists_universal_rcf_in_orderedFieldLanguage
    (T : orderedFieldLanguage.Theory) [T.IsUniversal]
    (hR : letI := standardStructure ℝ; ℝ ⊨ T) :
    letI := standardStructure ℚ
    ℚ ⊨ T := by
  letI := standardStructure ℝ
  letI := standardStructure ℚ
  exact Theory.IsUniversal.models_of_embedding
    (PuiseuxEuler.ratToOrderedFieldEmb ℝ (interprets_standardStructure ℝ))

/-- `rcfTheory` in `orderedFieldLanguage` is not universally axiomatizable (`¬ rcfTheory.IsUniversal`):
if it were, `ℚ ⊆ ℝ` would model `rcfTheory` and hence `2` would be a rational square. -/
theorem not_isUniversal_rcfTheory : ¬ rcfTheory.IsUniversal := by
  intro hU
  letI := standardStructure ℚ
  have hQ : ℚ ⊨ rcfTheory :=
    not_exists_universal_rcf_in_orderedFieldLanguage rcfTheory real_models_rcfTheory
  have hRC : IsRealClosed ℚ :=
    isRealClosed_of_models_rcfTheory ℚ (interprets_standardStructure ℚ) hQ
  obtain ⟨q, hq⟩ := IsRealClosed.nonneg_iff_isSquare.mp (show (0 : ℚ) ≤ 2 by norm_num)
  have hreal : ((|q| : ℚ) : ℝ) = Real.sqrt 2 := by
    have hsq : ((|q| : ℚ) : ℝ) ^ 2 = 2 := by
      rw [sq, ← Rat.cast_mul, abs_mul_abs_self, ← hq]
      norm_num
    have hnonneg : (0 : ℝ) ≤ (|q| : ℚ) := by exact_mod_cast abs_nonneg q
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hnonneg] at hsqrt
  exact irrational_sqrt_two ⟨|q|, hreal⟩

/-- Function symbols of the universal definitional extension `rcfUnivLanguage` of
`orderedFieldLanguage`: the ordered-field primitives `0, 1, inv, sub, mul` together with the
definable Skolem functions `sqrt` (nonnegative square root, `0` on negative inputs) and
`oddRoot k` (least root of the monic degree-`(2k+1)` polynomial).

Formalizes the definitional extension in §4.1. -/
inductive RcfUnivFunc : ℕ → Type
  | zero : RcfUnivFunc 0
  | one : RcfUnivFunc 0
  | inv : RcfUnivFunc 1
  | sub : RcfUnivFunc 2
  | mul : RcfUnivFunc 2
  | sqrt : RcfUnivFunc 1
  | oddRoot (k : ℕ) : RcfUnivFunc (2 * k + 1)

/-- The universal definitional-extension language of `RCF`, with the order symbol `Rel.le` as its
sole relation symbol. -/
abbrev rcfUnivLanguage : FirstOrder.Language.{0, 0} := ⟨RcfUnivFunc, Rel⟩

/-- Language inclusion `orderedFieldLanguage →ᴸ rcfUnivLanguage`. -/
def orderedFieldToRcfUniv : orderedFieldLanguage →ᴸ rcfUnivLanguage where
  onFunction
    | _, .zero => .zero
    | _, .one => .one
    | _, .inv => .inv
    | _, .sub => .sub
    | _, .mul => .mul
  onRelation
    | _, .le => .le

/-- The ordered-field terms in `rcfUnivLanguage` (the same primitive symbols `0, 1, inv, sub, mul, ≤`). -/
def rcfUnivTerms : OrderedFieldTerms rcfUnivLanguage where
  zero := .func RcfUnivFunc.zero Fin.elim0
  sub := .func RcfUnivFunc.sub .var
  mul := .func RcfUnivFunc.mul .var
  inv := .func RcfUnivFunc.inv .var
  one := .func RcfUnivFunc.one Fin.elim0
  le := Rel.le

/-- `Rel.le` is the sole relation symbol of `rcfUnivLanguage` (discharging `only` in
`generalized-Euler`). -/
theorem rcfUniv_only {n : ℕ} (r : rcfUnivLanguage.Relations n) :
    ∃ e : n = 2, e ▸ r = rcfUnivTerms.le := by
  cases r
  exact ⟨rfl, rfl⟩

/-- The continuous ring function symbols `{0, 1, -, *}` used for `ContinuousFieldPresentation`
of `rcfUnivTheory` (Remark 2.3 of `generalized-Euler`). -/
inductive ContinuousRingFunc : ℕ → Type
  | zero : ContinuousRingFunc 0
  | one : ContinuousRingFunc 0
  | sub : ContinuousRingFunc 2
  | mul : ContinuousRingFunc 2

namespace PuiseuxEuler

/-! #### Part 2A: Canonical Skolem functions and `rcfUnivStandardStructure` -/

section RcfSkolem

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- The unique nonnegative square root on `0 ≤ x`, extended by `0` on `x < 0`. -/
def rcfSqrt (x : K) : K :=
  if hx : 0 ≤ x then |Classical.choose (IsRealClosed.nonneg_iff_isSquare.mp hx)| else 0

theorem rcfSqrt_nonneg_of_nonneg {x : K} (hx : 0 ≤ x) : 0 ≤ rcfSqrt K x := by
  simp only [rcfSqrt, dite_eq_left hx]
  exact abs_nonneg _

theorem rcfSqrt_mul_self {x : K} (hx : 0 ≤ x) : rcfSqrt K x * rcfSqrt K x = x := by
  simp only [rcfSqrt, dite_eq_left hx, abs_mul_abs_self]
  exact (Classical.choose_spec (IsRealClosed.nonneg_iff_isSquare.mp hx)).symm

theorem rcfSqrt_of_not_nonneg {x : K} (hx : ¬ 0 ≤ x) : rcfSqrt K x = 0 := by
  simp only [rcfSqrt, dite_eq_right hx]

theorem rcfSqrt_unique {x y : K} (h : (0 ≤ x ∧ 0 ≤ y ∧ y * y = x) ∨ (¬ 0 ≤ x ∧ y = 0)) :
    y = rcfSqrt K x := by
  rcases h with ⟨hx, hy, hsq⟩ | ⟨hx, rfl⟩
  · have h1 := rcfSqrt_nonneg_of_nonneg K hx
    have h2 := rcfSqrt_mul_self K hx
    have hdiff : (y - rcfSqrt K x) * (y + rcfSqrt K x) = 0 := by
      have : y * y = rcfSqrt K x * rcfSqrt K x := hsq.trans h2.symm
      linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact sub_eq_zero.mp h0
    · have hy0 : y = 0 := by linarith
      have hs0 : rcfSqrt K x = 0 := by linarith
      exact hy0.trans hs0.symm
  · exact (rcfSqrt_of_not_nonneg K hx).symm

/-- The monic odd-degree polynomial `X^(2k+1) + ∑_{i < 2k+1} a_i X^i`. -/
def monicOddPoly {k : ℕ} (a : Fin (2 * k + 1) → K) : K[X] :=
  X ^ (2 * k + 1) + ∑ i : Fin (2 * k + 1), Polynomial.C (a i) * X ^ (i : ℕ)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
theorem monicOddPoly_natDegree {k : ℕ} (a : Fin (2 * k + 1) → K) :
    (monicOddPoly K a).natDegree = 2 * k + 1 := by
  have hlt : (∑ i : Fin (2 * k + 1), Polynomial.C (a i) * X ^ (i : ℕ)).degree <
      (X ^ (2 * k + 1) : K[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    calc (Polynomial.C (a i)).degree + (X ^ (i : ℕ)).degree
        ≤ 0 + (i : ℕ) :=
          add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
      _ < (2 * k + 1 : ℕ) := by
          rw [zero_add]
          exact WithBot.coe_lt_coe.mpr i.isLt
  have hp_eq : (monicOddPoly K a).degree = (X ^ (2 * k + 1) : K[X]).degree :=
    Polynomial.degree_add_eq_left_of_degree_lt hlt
  rw [Polynomial.natDegree, hp_eq, Polynomial.degree_X_pow]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
theorem monicOddPoly_ne_zero {k : ℕ} (a : Fin (2 * k + 1) → K) :
    monicOddPoly K a ≠ 0 := by
  intro h0
  have hd := monicOddPoly_natDegree K a
  rw [h0, Polynomial.natDegree_zero] at hd
  omega

omit [IsStrictOrderedRing K] in
theorem monicOddPoly_roots_nonempty {k : ℕ} (a : Fin (2 * k + 1) → K) :
    (monicOddPoly K a).roots.toFinset.Nonempty := by
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := monicOddPoly K a)
    ⟨k, monicOddPoly_natDegree K a⟩
  exact ⟨r, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (monicOddPoly_ne_zero K a)).mpr hr)⟩

/-- The least root of `X^(2k+1) + ∑_{i < 2k+1} a_i X^i` in a real closed ordered field `K`. -/
def rcfOddRoot (k : ℕ) (a : Fin (2 * k + 1) → K) : K :=
  (monicOddPoly K a).roots.toFinset.min' (monicOddPoly_roots_nonempty K a)

omit [IsStrictOrderedRing K] in
theorem rcfOddRoot_eval_eq_zero (k : ℕ) (a : Fin (2 * k + 1) → K) :
    (monicOddPoly K a).eval (rcfOddRoot K k a) = 0 := by
  have hm := Finset.min'_mem _ (monicOddPoly_roots_nonempty K a)
  exact (Polynomial.mem_roots (monicOddPoly_ne_zero K a)).mp (Multiset.mem_toFinset.mp hm)

omit [IsStrictOrderedRing K] in
theorem rcfOddRoot_le_of_eval_eq_zero (k : ℕ) (a : Fin (2 * k + 1) → K) {y : K}
    (hy : (monicOddPoly K a).eval y = 0) :
    rcfOddRoot K k a ≤ y :=
  Finset.min'_le _ y (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (monicOddPoly_ne_zero K a)).mpr hy))

omit [IsStrictOrderedRing K] in
theorem rcfOddRoot_unique (k : ℕ) (a : Fin (2 * k + 1) → K) {r : K}
    (hroot : (monicOddPoly K a).eval r = 0)
    (hmin : ∀ y, (monicOddPoly K a).eval y = 0 → r ≤ y) :
    r = rcfOddRoot K k a :=
  le_antisymm (hmin _ (rcfOddRoot_eval_eq_zero K k a)) (rcfOddRoot_le_of_eval_eq_zero K k a hroot)

end RcfSkolem

/-! #### Part 2B: `IsUniversal` and `IsQF` preservation helpers -/

section ComplexityHelpers

theorem isUniversal_alls {L : FirstOrder.Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal
  | 0, _, h => h
  | n + 1, φ, h => isUniversal_alls (n := n) (φ := φ.all) h.all

theorem isUniversal_iAlls {L : FirstOrder.Language} {α β : Type*} [Finite β]
    {φ : L.Formula (α ⊕ β)} (hφ : φ.IsQF) :
    (Formula.iAlls β φ).IsUniversal := by
  unfold Formula.iAlls
  exact isUniversal_alls (hφ.relabel _).isUniversal

theorem isQF_onBoundedFormula {L L' : FirstOrder.Language} (g : L →ᴸ L') {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsQF → (g.onBoundedFormula φ).IsQF
  | _, _, .falsum => .falsum
  | _, _, .of_isAtomic h => by
    cases h with
    | equal _ _ => exact BoundedFormula.IsQF.of_isAtomic (.equal _ _)
    | rel _ _ => exact BoundedFormula.IsQF.of_isAtomic (.rel _ _)
  | _, _, .imp h₁ h₂ => .imp (isQF_onBoundedFormula g h₁) (isQF_onBoundedFormula g h₂)

theorem isUniversal_onBoundedFormula {L L' : FirstOrder.Language} (g : L →ᴸ L') {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → (g.onBoundedFormula φ).IsUniversal
  | _, _, .of_isQF h => (isQF_onBoundedFormula g h).isUniversal
  | _, _, .all h => (isUniversal_onBoundedFormula g h).all

theorem isQF_leForm {α : Type*} (u v : orderedFieldLanguage.Term α) :
    (OrderedPuiseux.leForm u v).IsQF :=
  BoundedFormula.IsQF.of_isAtomic (.rel _ _)

theorem orderedFieldAxioms_isUniversal : OrderedPuiseux.orderedFieldAxioms.IsUniversal := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact isUniversal_iAlls (BoundedFormula.IsQF.of_isAtomic (.equal _ _))
    | exact isUniversal_iAlls (isQF_leForm _ _)
    | exact isUniversal_iAlls ((isQF_leForm _ _).imp ((isQF_leForm _ _).imp (BoundedFormula.IsQF.of_isAtomic (.equal _ _))))
    | exact isUniversal_iAlls ((isQF_leForm _ _).imp ((isQF_leForm _ _).imp (isQF_leForm _ _)))
    | exact isUniversal_iAlls ((isQF_leForm _ _).imp (isQF_leForm _ _))
    | exact isUniversal_iAlls ((isQF_leForm _ _).sup (isQF_leForm _ _))
    | exact isUniversal_iAlls ((BoundedFormula.IsQF.of_isAtomic (.equal _ _)).not.imp (BoundedFormula.IsQF.of_isAtomic (.equal _ _)))
    | exact (BoundedFormula.IsQF.of_isAtomic (.equal _ _)).not.isUniversal
    | exact (BoundedFormula.IsQF.of_isAtomic (.equal _ _)).isUniversal

end ComplexityHelpers

/-! #### Part 2C: Universal axioms for `sqrt` and `oddRoot` in `rcfUnivLanguage` -/

def univZeroTerm {α : Type*} : rcfUnivLanguage.Term α := .func RcfUnivFunc.zero Fin.elim0
def univOneTerm {α : Type*} : rcfUnivLanguage.Term α := .func RcfUnivFunc.one Fin.elim0
def univSubTerm {α : Type*} (u v : rcfUnivLanguage.Term α) : rcfUnivLanguage.Term α :=
  .func RcfUnivFunc.sub ![u, v]
def univMulTerm {α : Type*} (u v : rcfUnivLanguage.Term α) : rcfUnivLanguage.Term α :=
  .func RcfUnivFunc.mul ![u, v]
def univInvTerm {α : Type*} (u : rcfUnivLanguage.Term α) : rcfUnivLanguage.Term α :=
  .func RcfUnivFunc.inv ![u]
def univSqrtTerm {α : Type*} (u : rcfUnivLanguage.Term α) : rcfUnivLanguage.Term α :=
  .func RcfUnivFunc.sqrt ![u]
def univOddRootTerm {α : Type*} {k : ℕ} (a : Fin (2 * k + 1) → rcfUnivLanguage.Term α) :
    rcfUnivLanguage.Term α :=
  .func (RcfUnivFunc.oddRoot k) a
def univNegTerm {α : Type*} (u : rcfUnivLanguage.Term α) : rcfUnivLanguage.Term α :=
  univSubTerm univZeroTerm u
def univAddTerm {α : Type*} (u v : rcfUnivLanguage.Term α) : rcfUnivLanguage.Term α :=
  univSubTerm u (univNegTerm v)
def univLeForm {α : Type*} (u v : rcfUnivLanguage.Term α) : rcfUnivLanguage.Formula α :=
  Relations.formula Rel.le ![u, v]
def univMonicPolyTerm {α : Type*} : ∀ {n : ℕ}, (Fin n → rcfUnivLanguage.Term α) →
    rcfUnivLanguage.Term α → rcfUnivLanguage.Term α
  | 0, _, _ => univOneTerm
  | _ + 1, a, x => univAddTerm (univMulTerm (univMonicPolyTerm (fun i => a i.succ) x) x) (a 0)

theorem onTerm_monicPolyTerm {α : Type*} : ∀ {n : ℕ} (a : Fin n → orderedFieldLanguage.Term α)
    (x : orderedFieldLanguage.Term α),
    orderedFieldToRcfUniv.onTerm (OrderedPuiseux.monicPolyTerm a x) =
      univMonicPolyTerm (fun i => orderedFieldToRcfUniv.onTerm (a i)) (orderedFieldToRcfUniv.onTerm x)
  | 0, _, _ => by
    simp only [OrderedPuiseux.monicPolyTerm, OrderedPuiseux.oneTerm, univMonicPolyTerm, univOneTerm,
      LHom.onTerm, orderedFieldToRcfUniv]
    congr 1; funext i; exact i.elim0
  | n + 1, a, x => by
    have hsub (u v : orderedFieldLanguage.Term α) :
        orderedFieldToRcfUniv.onTerm (OrderedPuiseux.subTerm u v) =
          univSubTerm (orderedFieldToRcfUniv.onTerm u) (orderedFieldToRcfUniv.onTerm v) := by
      simp only [OrderedPuiseux.subTerm, univSubTerm, LHom.onTerm, orderedFieldToRcfUniv]
      congr 1; funext i; fin_cases i <;> rfl
    have hmul (u v : orderedFieldLanguage.Term α) :
        orderedFieldToRcfUniv.onTerm (OrderedPuiseux.mulTerm u v) =
          univMulTerm (orderedFieldToRcfUniv.onTerm u) (orderedFieldToRcfUniv.onTerm v) := by
      simp only [OrderedPuiseux.mulTerm, univMulTerm, LHom.onTerm, orderedFieldToRcfUniv]
      congr 1; funext i; fin_cases i <;> rfl
    have hzero : orderedFieldToRcfUniv.onTerm (OrderedPuiseux.zeroTerm (α := α)) = univZeroTerm := by
      simp only [OrderedPuiseux.zeroTerm, univZeroTerm, LHom.onTerm, orderedFieldToRcfUniv]
      congr 1; funext i; exact i.elim0
    simp only [OrderedPuiseux.monicPolyTerm, OrderedPuiseux.addTerm, OrderedPuiseux.negTerm,
      univMonicPolyTerm, univAddTerm, univNegTerm, hsub, hmul, hzero, onTerm_monicPolyTerm]

/-- Universal defining axiom for `sqrt`:
`∀ x, (0 ≤ x → 0 ≤ sqrt x ∧ sqrt x * sqrt x = x) ∧ (¬(0 ≤ x) → sqrt x = 0)`. -/
def sqrtAxiom : rcfUnivLanguage.Sentence :=
  let x : rcfUnivLanguage.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  let s : rcfUnivLanguage.Term (Empty ⊕ Fin 1) := univSqrtTerm x
  Formula.iAlls (Fin 1)
    (((univLeForm univZeroTerm x).imp
        (univLeForm univZeroTerm s ⊓ (univMulTerm s s).equal x)) ⊓
     (((univLeForm univZeroTerm x).not).imp (s.equal univZeroTerm)))

theorem sqrtAxiom_isUniversal : sqrtAxiom.IsUniversal := by
  refine isUniversal_iAlls ?_
  exact BoundedFormula.IsQF.inf
    ((BoundedFormula.IsQF.of_isAtomic (.rel _ _)).imp
      ((BoundedFormula.IsQF.of_isAtomic (.rel _ _)).inf (BoundedFormula.IsQF.of_isAtomic (.equal _ _))))
    ((BoundedFormula.IsQF.of_isAtomic (.rel _ _)).not.imp (BoundedFormula.IsQF.of_isAtomic (.equal _ _)))

/-- Universal defining axiom for `oddRoot k`:
`∀ a y, monicPoly(a, oddRoot k a) = 0 ∧ (monicPoly(a, y) = 0 → oddRoot k a ≤ y)`. -/
def oddRootAxiom (k : ℕ) : rcfUnivLanguage.Sentence :=
  let a : Fin (2 * k + 1) → rcfUnivLanguage.Term (Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1)) :=
    fun i => .var (.inr (.inl i))
  let y : rcfUnivLanguage.Term (Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1)) := .var (.inr (.inr 0))
  let r : rcfUnivLanguage.Term (Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1)) := univOddRootTerm a
  Formula.iAlls (Fin (2 * k + 1) ⊕ Fin 1)
    (((univMonicPolyTerm a r).equal univZeroTerm) ⊓
     (((univMonicPolyTerm a y).equal univZeroTerm).imp (univLeForm r y)))

theorem oddRootAxiom_isUniversal (k : ℕ) : (oddRootAxiom k).IsUniversal := by
  refine isUniversal_iAlls ?_
  exact BoundedFormula.IsQF.inf
    (BoundedFormula.IsQF.of_isAtomic (.equal _ _))
    ((BoundedFormula.IsQF.of_isAtomic (.equal _ _)).imp (BoundedFormula.IsQF.of_isAtomic (.rel _ _)))

end PuiseuxEuler

/-- The canonical `rcfUnivLanguage`-structure on any real closed ordered field `K`, extending
`standardStructure K` with `sqrt` (`rcfSqrt K`) and `oddRoot k` (`rcfOddRoot K k`). -/
@[instance_reducible]
def rcfUnivStandardStructure (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] : rcfUnivLanguage.Structure K where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .inv, x => (x 0)⁻¹
    | .sub, x => x 0 - x 1
    | .mul, x => x 0 * x 1
    | .sqrt, x => PuiseuxEuler.rcfSqrt K (x 0)
    | .oddRoot k, a => PuiseuxEuler.rcfOddRoot K k a
  RelMap
    | .le, x => x 0 ≤ x 1

theorem rcfUnivStandardStructure_isExpansion (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] :
    letI := standardStructure K
    letI := rcfUnivStandardStructure K
    orderedFieldToRcfUniv.IsExpansionOn K := by
  letI := standardStructure K
  letI := rcfUnivStandardStructure K
  refine ⟨fun f x => ?_, fun r x => ?_⟩
  · cases f <;> rfl
  · cases r; rfl

theorem interprets_rcfUnivStandardStructure (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] :
    letI := rcfUnivStandardStructure K
    InterpretsOrderedFieldTerms (A := K) rcfUnivTerms := by
  letI := rcfUnivStandardStructure K
  exact
    { zero := rfl
      sub := fun _ => rfl
      mul := fun _ => rfl
      inv := fun _ => rfl
      one := rfl
      le := fun _ => Iff.rfl }

/-- The universal theory `rcfUnivTheory` of real closed fields in `rcfUnivLanguage`: the lifted
universal ordered-field axioms together with the universal defining axioms for `sqrt` and
`oddRoot k`.

Formalizes the universal definitional extension of `T = RCF` in §4.1. -/
def rcfUnivTheory : rcfUnivLanguage.Theory :=
  orderedFieldToRcfUniv.onTheory OrderedPuiseux.orderedFieldAxioms ∪
    {PuiseuxEuler.sqrtAxiom} ∪
    Set.range PuiseuxEuler.oddRootAxiom

/-- `rcfUnivTheory` is syntactically universal (`Theory.IsUniversal`). -/
instance rcfUnivTheory_isUniversal : rcfUnivTheory.IsUniversal := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with (⟨ψ, hψ, rfl⟩ | rfl) | ⟨k, rfl⟩
  · exact PuiseuxEuler.isUniversal_onBoundedFormula orderedFieldToRcfUniv
      (PuiseuxEuler.orderedFieldAxioms_isUniversal.isUniversal_of_mem hψ)
  · exact PuiseuxEuler.sqrtAxiom_isUniversal
  · exact PuiseuxEuler.oddRootAxiom_isUniversal k

namespace PuiseuxEuler

section RcfUnivModels

theorem interprets_terms_of_rcfUniv {K : Type*} [Field K] [LinearOrder K]
    [rcfUnivLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) rcfUnivTerms) :
    letI := orderedFieldToRcfUniv.reduct K
    InterpretsOrderedFieldTerms (A := K) terms := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  refine ⟨⟨?_, hF.sub, hF.mul, hF.inv⟩, ?_, hF.le⟩
  · have hz := hF.zero
    simp only [terms, rcfUnivTerms, Term.realize] at hz ⊢
    change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.zero _ = 0
    convert hz using 1; congr 1; funext i; exact i.elim0
  · have ho := hF.one
    simp only [terms, rcfUnivTerms, Term.realize] at ho ⊢
    change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.one _ = 1
    convert ho using 1; congr 1; funext i; exact i.elim0

theorem interprets_rcfUniv_of_terms {K : Type*} [Field K] [LinearOrder K]
    [rcfUnivLanguage.Structure K]
    (hF0 : letI := orderedFieldToRcfUniv.reduct K; InterpretsOrderedFieldTerms (A := K) terms) :
    InterpretsOrderedFieldTerms (A := K) rcfUnivTerms := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  refine ⟨⟨?_, hF0.sub, hF0.mul, hF0.inv⟩, ?_, hF0.le⟩
  · have hz := hF0.zero
    simp only [terms, rcfUnivTerms, Term.realize] at hz ⊢
    convert hz using 1; congr 1; funext i; exact i.elim0
  · have ho := hF0.one
    simp only [terms, rcfUnivTerms, Term.realize] at ho ⊢
    convert ho using 1; congr 1; funext i; exact i.elim0

theorem realize_univMonicPolyTerm {K : Type*} [Field K] [LinearOrder K] [rcfUnivLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) rcfUnivTerms) {α : Type*} :
    ∀ {n : ℕ} (a : Fin n → rcfUnivLanguage.Term α) (x : rcfUnivLanguage.Term α) (v : α → K),
      (univMonicPolyTerm a x).realize v =
        (x.realize v) ^ n + ∑ i : Fin n, (a i).realize v * (x.realize v) ^ (i : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro a x v
    have h1 : (univOneTerm (α := α)).realize v = 1 := by
      have ho := hF.one
      simp only [univOneTerm, rcfUnivTerms, Term.realize] at ho ⊢
      convert ho using 1; congr 1; funext i; exact i.elim0
    simp [univMonicPolyTerm, h1]
  | succ n ih =>
    intro a x v
    have hzero (w : α → K) : (univZeroTerm (α := α)).realize w = 0 := by
      have hz := hF.zero
      simp only [univZeroTerm, rcfUnivTerms, Term.realize] at hz ⊢
      convert hz using 1; congr 1; funext i; exact i.elim0
    have hsub (u w : rcfUnivLanguage.Term α) :
        (univSubTerm u w).realize v = u.realize v - w.realize v := by
      have hs := hF.sub ![u.realize v, w.realize v]
      simp only [univSubTerm, rcfUnivTerms, Term.realize] at hs ⊢
      have harg : (fun i => (![u, w] i).realize v) = ![u.realize v, w.realize v] := by
        funext i; fin_cases i <;> rfl
      rw [harg]; exact hs
    have hmul (u w : rcfUnivLanguage.Term α) :
        (univMulTerm u w).realize v = u.realize v * w.realize v := by
      have hm := hF.mul ![u.realize v, w.realize v]
      simp only [univMulTerm, rcfUnivTerms, Term.realize] at hm ⊢
      have harg : (fun i => (![u, w] i).realize v) = ![u.realize v, w.realize v] := by
        funext i; fin_cases i <;> rfl
      rw [harg]; exact hm
    have hadd (u w : rcfUnivLanguage.Term α) :
        (univAddTerm u w).realize v = u.realize v + w.realize v := by
      rw [univAddTerm, hsub, univNegTerm, hsub, hzero, zero_sub, sub_neg_eq_add]
    simp only [univMonicPolyTerm, hadd, hmul, ih]
    rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul, Fin.val_zero, pow_zero, mul_one, pow_succ]
    have hsum : ∑ i : Fin n, (a i.succ).realize v * (x.realize v) ^ (i : ℕ) * x.realize v =
        ∑ i : Fin n, (a i.succ).realize v * (x.realize v) ^ (i.succ : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ, mul_assoc]
    rw [hsum]
    ring

theorem realize_univLeForm {K : Type*} [Field K] [LinearOrder K] [rcfUnivLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) rcfUnivTerms) {α : Type*}
    (u w : rcfUnivLanguage.Term α) (v : α → K) :
    (univLeForm u w).Realize v ↔ u.realize v ≤ w.realize v := by
  have h := hF.le ![u.realize v, w.realize v]
  simp only [univLeForm, rcfUnivTerms, Formula.realize_rel] at h ⊢
  have harg : (fun i => (![u, w] i).realize v) = ![u.realize v, w.realize v] := by
    funext i; fin_cases i <;> rfl
  rw [harg]
  exact h

/-- In any model of `rcfUnivTheory`, the `orderedFieldLanguage`-reduct satisfies `rcfTheory`. -/
theorem reduct_models_rcfTheory {M : Type*} [rcfUnivLanguage.Structure M]
    (hM : M ⊨ rcfUnivTheory) :
    letI := orderedFieldToRcfUniv.reduct M
    M ⊨ rcfTheory := by
  letI : orderedFieldLanguage.Structure M := orderedFieldToRcfUniv.reduct M
  haveI : orderedFieldToRcfUniv.IsExpansionOn M := orderedFieldToRcfUniv.isExpansionOn_reduct M
  have hOrd : M ⊨ OrderedPuiseux.orderedFieldAxioms := by
    refine ⟨fun φ hφ => ?_⟩
    have h1 := hM.realize_of_mem (orderedFieldToRcfUniv.onSentence φ)
      (Or.inl (Or.inl ⟨φ, hφ, rfl⟩))
    exact (orderedFieldToRcfUniv.realize_onSentence M φ).mp h1
  letI : Field M := fieldOfOrderedFieldAxioms hOrd
  letI : LinearOrder M := linearOrderOfOrderedFieldAxioms hOrd
  have hle : ∀ x : Fin 2 → M, Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1 := by
    intro x
    change Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔
      Structure.RelMap (L := orderedFieldLanguage) Rel.le ![x 0, x 1]
    have : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [← this]
  haveI : IsStrictOrderedRing M := isStrictOrderedRingOfOrderedFieldAxioms hOrd hle
  have hF0 : InterpretsOrderedFieldTerms (A := M) terms :=
    interpretsTermsOfOrderedFieldAxioms hOrd hle
  have hF : InterpretsOrderedFieldTerms (A := M) rcfUnivTerms := interprets_rcfUniv_of_terms hF0
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with (hφ | rfl) | ⟨k, rfl⟩
  · exact hOrd.realize_of_mem φ hφ
  · have hsq := hM.realize_of_mem sqrtAxiom (Or.inl (Or.inr rfl))
    simp only [sqrtAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_equal, realize_univLeForm hF] at hsq
    simp only [OrderedPuiseux.posSquareSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_imp, Formula.realize_iExs, Formula.realize_equal,
      OrderedPuiseux.realize_leForm hF0, OrderedPuiseux.realize_zeroTerm hF0,
      OrderedPuiseux.realize_mulTerm hF0, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    intro w hw
    have h1 := (hsq w).1
    have hzero : (univZeroTerm (α := Empty ⊕ Fin 1)).realize (Sum.elim default w) = 0 := by
      have hz := hF.zero; simp only [univZeroTerm, rcfUnivTerms, Term.realize] at hz ⊢
      convert hz using 1; congr 1; funext i; exact i.elim0
    have hmul : (univMulTerm (univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1)))
        (univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1)))).realize
        (Sum.elim default w) =
        Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![w 0] *
        Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![w 0] := by
      have hm := hF.mul ![Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![w 0],
        Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![w 0] ]
      simp only [univMulTerm, univSqrtTerm, rcfUnivTerms, Term.realize] at hm ⊢
      have harg : (fun i : Fin 2 => ((![Term.func (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![Term.var (.inr 0)],
          Term.func (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![Term.var (.inr 0)] ] :
            Fin 2 → rcfUnivLanguage.Term (Empty ⊕ Fin 1)) i).realize (Sum.elim default w)) =
          ![Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![w 0],
            Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![w 0] ] := by
        funext i; fin_cases i <;>
        · change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt _ = _
          congr 1; funext j; fin_cases j; rfl
      rw [harg]; exact hm
    rw [hzero, Term.realize_var, Sum.elim_inr] at h1
    have ⟨_, hprod⟩ := h1 hw
    rw [hmul] at hprod
    exact ⟨fun _ => Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt ![w 0], hprod⟩
  · have hodd := hM.realize_of_mem (oddRootAxiom k) (Or.inr ⟨k, rfl⟩)
    simp only [oddRootAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_equal, realize_univMonicPolyTerm hF] at hodd
    simp only [OrderedPuiseux.oddPolyRootSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_iExs, Formula.realize_equal, OrderedPuiseux.realize_monicPolyTerm hF0,
      OrderedPuiseux.realize_zeroTerm hF0, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    intro a
    have h1 := (hodd (Sum.elim a (fun _ => 0))).1
    have hzero : (univZeroTerm (α := Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1))).realize
        (Sum.elim default (Sum.elim a (fun _ => 0))) = 0 := by
      have hz := hF.zero; simp only [univZeroTerm, rcfUnivTerms, Term.realize] at hz ⊢
      convert hz using 1; congr 1; funext i; exact i.elim0
    rw [hzero] at h1
    refine ⟨fun _ => Structure.funMap (L := rcfUnivLanguage) (RcfUnivFunc.oddRoot k) a, ?_⟩
    simpa only [univOddRootTerm, Term.realize, Term.realize_var, Sum.elim_inr, Sum.elim_inl] using h1

/-- Any ordered field interpreting `rcfUnivTerms` and modeling `rcfUnivTheory` is `IsRealClosed`
and its `rcfUnivLanguage`-structure coincides with `rcfUnivStandardStructure`. -/
theorem isRealClosed_and_structure_eq_of_models_rcfUnivTheory {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [S : rcfUnivLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) rcfUnivTerms) (hK : K ⊨ rcfUnivTheory) :
    ∃ hRC : IsRealClosed K, S = @rcfUnivStandardStructure K _ _ _ hRC := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  have hF0 : InterpretsOrderedFieldTerms (A := K) terms := interprets_terms_of_rcfUniv hF
  have hRcf : K ⊨ rcfTheory := reduct_models_rcfTheory hK
  haveI hRC : IsRealClosed K := isRealClosed_of_models_rcfTheory K hF0 hRcf
  refine ⟨hRC, ?_⟩
  ext n f x
  · cases f with
    | zero =>
      have hz := hF.zero; simp only [rcfUnivTerms, Term.realize] at hz
      convert hz using 1; congr 1; funext i; exact i.elim0
    | one =>
      have ho := hF.one; simp only [rcfUnivTerms, Term.realize] at ho
      convert ho using 1; congr 1; funext i; exact i.elim0
    | inv => exact hF.inv x
    | sub => exact hF.sub x
    | mul => exact hF.mul x
    | sqrt =>
      have hsq := hK.realize_of_mem sqrtAxiom (Or.inl (Or.inr rfl))
      simp only [sqrtAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
        Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
        realize_univLeForm hF] at hsq
      have hspec := hsq ![x 0]
      have hzero : (univZeroTerm (α := Empty ⊕ Fin 1)).realize (Sum.elim default ![x 0]) = 0 := by
        have hz := hF.zero; simp only [univZeroTerm, rcfUnivTerms, Term.realize] at hz ⊢
        convert hz using 1; congr 1; funext i; exact i.elim0
      have hsqrt_val : (univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1))).realize
          (Sum.elim default ![x 0]) = Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x := by
        change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt _ = _
        congr 1; funext i; fin_cases i; rfl
      have hmul_val : (univMulTerm (univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1)))
          (univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1)))).realize
          (Sum.elim default ![x 0]) =
          Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x *
          Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x := by
        have hm := hF.mul ![Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x,
          Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x]
        simp only [univMulTerm, rcfUnivTerms, Term.realize] at hm ⊢
        have harg : (fun i : Fin 2 => (![univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1)),
            univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1))] i).realize (Sum.elim default ![x 0])) =
            ![Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x,
              Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x] := by
          funext i; fin_cases i <;> exact hsqrt_val
        rw [harg]; exact hm
      rw [hzero, hsqrt_val, hmul_val, Term.realize_var, Sum.elim_inr] at hspec
      change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt x = rcfSqrt K (x 0)
      apply rcfSqrt_unique K
      by_cases hx : 0 ≤ x 0
      · exact Or.inl ⟨hx, hspec.1 hx⟩
      · exact Or.inr ⟨hx, hspec.2 hx⟩
    | oddRoot k =>
      have hodd := hK.realize_of_mem (oddRootAxiom k) (Or.inr ⟨k, rfl⟩)
      simp only [oddRootAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
        Formula.realize_imp, Formula.realize_equal, realize_univMonicPolyTerm hF,
        realize_univLeForm hF] at hodd
      change Structure.funMap (L := rcfUnivLanguage) (RcfUnivFunc.oddRoot k) x = rcfOddRoot K k x
      apply rcfOddRoot_unique K k x
      · have h1 := (hodd (Sum.elim x (fun _ => 0))).1
        have hzero : (univZeroTerm (α := Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1))).realize
            (Sum.elim default (Sum.elim x (fun _ => 0))) = 0 := by
          have hz := hF.zero; simp only [univZeroTerm, rcfUnivTerms, Term.realize] at hz ⊢
          convert hz using 1; congr 1; funext i; exact i.elim0
        rw [hzero] at h1
        simpa only [monicOddPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          univOddRootTerm, Term.realize, Term.realize_var, Sum.elim_inr, Sum.elim_inl] using h1
      · intro y hy
        have h2 := (hodd (Sum.elim x (fun _ => y))).2
        have hzero : (univZeroTerm (α := Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1))).realize
            (Sum.elim default (Sum.elim x (fun _ => y))) = 0 := by
          have hz := hF.zero; simp only [univZeroTerm, rcfUnivTerms, Term.realize] at hz ⊢
          convert hz using 1; congr 1; funext i; exact i.elim0
        rw [hzero] at h2
        have hy' : (Term.realize (L := rcfUnivLanguage) (Sum.elim (default : Empty → K) (Sum.elim x (fun _ : Fin 1 => y))) (Term.var (Sum.inr (Sum.inr 0)))) ^ (2 * k + 1) +
            ∑ i : Fin (2 * k + 1),
              Term.realize (L := rcfUnivLanguage) (Sum.elim (default : Empty → K) (Sum.elim x (fun _ : Fin 1 => y))) (Term.var (Sum.inr (Sum.inl i))) *
                Term.realize (L := rcfUnivLanguage) (Sum.elim (default : Empty → K) (Sum.elim x (fun _ : Fin 1 => y))) (Term.var (Sum.inr (Sum.inr 0))) ^ (i : ℕ) = 0 := by
          simpa only [monicOddPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Term.realize_var, Sum.elim_inr, Sum.elim_inl] using hy
        simpa only [univOddRootTerm, Term.realize, Term.realize_var, Sum.elim_inr, Sum.elim_inl] using h2 hy'
  · cases f with
    | le => exact hF.le x

end RcfUnivModels

end PuiseuxEuler

/-- Every real closed ordered field, equipped with `rcfUnivStandardStructure`, models `rcfUnivTheory`. -/
theorem models_rcfUnivTheory_of_isRealClosed (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] :
    letI := rcfUnivStandardStructure K
    K ⊨ rcfUnivTheory := by
  letI : rcfUnivLanguage.Structure K := rcfUnivStandardStructure K
  have hF : InterpretsOrderedFieldTerms (A := K) rcfUnivTerms :=
    interprets_rcfUnivStandardStructure K
  have hOrd : (letI := standardStructure K; K ⊨ OrderedPuiseux.orderedFieldAxioms) :=
    letI := standardStructure K
    OrderedPuiseux.models_orderedFieldAxioms (interprets_standardStructure K)
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with (⟨ψ, hψ, rfl⟩ | rfl) | ⟨k, rfl⟩
  · letI := standardStructure K
    haveI : orderedFieldToRcfUniv.IsExpansionOn K := rcfUnivStandardStructure_isExpansion K
    exact (orderedFieldToRcfUniv.realize_onSentence K ψ).mpr (hOrd.realize_of_mem ψ hψ)
  · simp only [PuiseuxEuler.sqrtAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
      PuiseuxEuler.realize_univLeForm hF]
    intro w
    have hzero : (PuiseuxEuler.univZeroTerm (α := Empty ⊕ Fin 1)).realize (Sum.elim default w) = 0 := rfl
    have hsqrt : (PuiseuxEuler.univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1))).realize
        (Sum.elim default w) = PuiseuxEuler.rcfSqrt K (w 0) := rfl
    have hmul : (PuiseuxEuler.univMulTerm
        (PuiseuxEuler.univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1)))
        (PuiseuxEuler.univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1)))).realize (Sum.elim default w) =
        PuiseuxEuler.rcfSqrt K (w 0) * PuiseuxEuler.rcfSqrt K (w 0) := by
      change (PuiseuxEuler.univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1))).realize (Sum.elim default w) *
        (PuiseuxEuler.univSqrtTerm (.var (.inr 0) : rcfUnivLanguage.Term (Empty ⊕ Fin 1))).realize (Sum.elim default w) = _
      rw [hsqrt]
    rw [hzero, hsqrt, hmul, Term.realize_var, Sum.elim_inr]
    exact ⟨fun hw => ⟨PuiseuxEuler.rcfSqrt_nonneg_of_nonneg K hw, PuiseuxEuler.rcfSqrt_mul_self K hw⟩,
      fun hw => PuiseuxEuler.rcfSqrt_of_not_nonneg K hw⟩
  · simp only [PuiseuxEuler.oddRootAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_inf,
      Formula.realize_imp, Formula.realize_equal, PuiseuxEuler.realize_univMonicPolyTerm hF,
      PuiseuxEuler.realize_univLeForm hF]
    intro w
    let a : Fin (2 * k + 1) → K := fun i => w (.inl i)
    let y : K := w (.inr 0)
    have hzero : (PuiseuxEuler.univZeroTerm (α := Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1))).realize
        (Sum.elim default w) = 0 := rfl
    have hroot : (PuiseuxEuler.univOddRootTerm (fun i : Fin (2 * k + 1) =>
        Term.var (.inr (.inl i)) : Fin (2 * k + 1) → rcfUnivLanguage.Term (Empty ⊕ (Fin (2 * k + 1) ⊕ Fin 1)))).realize
        (Sum.elim default w) = PuiseuxEuler.rcfOddRoot K k a := rfl
    rw [hzero, hroot]
    constructor
    · simpa only [PuiseuxEuler.monicOddPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Term.realize_var, Sum.elim_inr, a] using PuiseuxEuler.rcfOddRoot_eval_eq_zero K k a
    · intro hy
      have hy' : (PuiseuxEuler.monicOddPoly K a).eval y = 0 := by
        simpa only [PuiseuxEuler.monicOddPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Term.realize_var, Sum.elim_inr, a, y] using hy
      simpa only [Term.realize_var, Sum.elim_inr, a, y] using
        PuiseuxEuler.rcfOddRoot_le_of_eval_eq_zero K k a hy'

namespace PuiseuxEuler

/-! #### Part 2D: Continuous field presentation (`ContinuousFieldPresentation`) for `rcfUnivTheory` -/

section ContinuousPresentation

/-- Map from `ContinuousRingFunc` (`0, 1, -, *`) into `RcfUnivFunc`. -/
def continuousRingName : ∀ {n : ℕ}, ContinuousRingFunc n → RcfUnivFunc n
  | _, .zero => .zero
  | _, .one => .one
  | _, .sub => .sub
  | _, .mul => .mul

/-- Language inclusion `OrderedFunctionalLanguage ContinuousRingFunc →ᴸ orderedFieldLanguage`. -/
def continuousRingToOrderedField :
    OrderedFunctionalLanguage ContinuousRingFunc →ᴸ orderedFieldLanguage where
  onFunction
    | _, .zero => .zero
    | _, .one => .one
    | _, .sub => .sub
    | _, .mul => .mul
  onRelation
    | _, .le => .le

private def cZero {α : Type*} : (OrderedFunctionalLanguage ContinuousRingFunc).Term α :=
  .func ContinuousRingFunc.zero Fin.elim0
private def cOne {α : Type*} : (OrderedFunctionalLanguage ContinuousRingFunc).Term α :=
  .func ContinuousRingFunc.one Fin.elim0
private def cSub {α : Type*} (u v : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) :
    (OrderedFunctionalLanguage ContinuousRingFunc).Term α :=
  .func ContinuousRingFunc.sub ![u, v]
private def cMul {α : Type*} (u v : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) :
    (OrderedFunctionalLanguage ContinuousRingFunc).Term α :=
  .func ContinuousRingFunc.mul ![u, v]
private def cNeg {α : Type*} (u : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) :
    (OrderedFunctionalLanguage ContinuousRingFunc).Term α :=
  cSub cZero u
private def cAdd {α : Type*} (u v : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) :
    (OrderedFunctionalLanguage ContinuousRingFunc).Term α :=
  cSub u (cNeg v)
private def cLe {α : Type*} (u v : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) :
    (OrderedFunctionalLanguage ContinuousRingFunc).Formula α :=
  Relations.formula FunctionalOrder.le ![u, v]
private def cMonicPoly {α : Type*} : ∀ {n : ℕ},
    (Fin n → (OrderedFunctionalLanguage ContinuousRingFunc).Term α) →
    (OrderedFunctionalLanguage ContinuousRingFunc).Term α →
    (OrderedFunctionalLanguage ContinuousRingFunc).Term α
  | 0, _, _ => cOne
  | _ + 1, a, x => cAdd (cMul (cMonicPoly (fun i => a i.succ) x) x) (a 0)

/-- Defining formula of every function symbol of `rcfUnivLanguage` in the continuous ring language
`OrderedFunctionalLanguage ContinuousRingFunc` (using only `0, 1, -, *, ≤`). -/
def rcfUnivFuncDef : ∀ {n : ℕ}, RcfUnivFunc n →
    (OrderedFunctionalLanguage ContinuousRingFunc).Formula (Option (Fin n))
  | _, .zero => (Term.var none).equal cZero
  | _, .one => (Term.var none).equal cOne
  | _, .sub => (Term.var none).equal (cSub (Term.var (some 0)) (Term.var (some 1)))
  | _, .mul => (Term.var none).equal (cMul (Term.var (some 0)) (Term.var (some 1)))
  | _, .inv =>
      (((Term.var (some 0)).equal cZero) ⊓ ((Term.var none).equal cZero)) ⊔
      ((cMul (Term.var (some 0)) (Term.var none)).equal cOne)
  | _, .sqrt =>
      ((cLe cZero (Term.var (some 0)) ⊓ cLe cZero (Term.var none) ⊓
          (cMul (Term.var none) (Term.var none)).equal (Term.var (some 0))) ⊔
       ((cLe cZero (Term.var (some 0))).not ⊓ (Term.var none).equal cZero))
  | _, .oddRoot k =>
      ((cMonicPoly (fun i => Term.var (some i)) (Term.var none)).equal cZero) ⊓
      Formula.iAlls (Fin 1)
        (((cMonicPoly (fun i => Term.var (.inl (some i))) (Term.var (.inr 0))).equal cZero).imp
          (cLe (Term.var (.inl none)) (Term.var (.inr 0))))

/-- In any model of `rcfUnivTheory`, `rcfUnivFuncDef f` defines the graph of `Structure.funMap f`
in the continuous ring reduct `continuousReduct continuousRingName rcfUnivTerms.le K`. -/
theorem rcfUnivFuncDef_defines {K : Type*} [rcfUnivLanguage.Structure K] (hK : K ⊨ rcfUnivTheory) :
    letI := continuousReduct continuousRingName rcfUnivTerms.le K
    ∀ {n : ℕ} (f : RcfUnivFunc n),
      DefinesTotalFunction (rcfUnivFuncDef f) (Structure.funMap (L := rcfUnivLanguage) f : (Fin n → K) → K) := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  have hRcf : K ⊨ rcfTheory := reduct_models_rcfTheory hK
  have hOrd : K ⊨ OrderedPuiseux.orderedFieldAxioms :=
    Theory.Model.mono hRcf (fun _ h => Or.inl (Or.inl h))
  letI : Field K := fieldOfOrderedFieldAxioms hOrd
  letI : LinearOrder K := linearOrderOfOrderedFieldAxioms hOrd
  have hle : ∀ x : Fin 2 → K, Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1 := by
    intro x
    change Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔
      Structure.RelMap (L := orderedFieldLanguage) Rel.le ![x 0, x 1]
    have : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [← this]
  haveI : IsStrictOrderedRing K := isStrictOrderedRingOfOrderedFieldAxioms hOrd hle
  have hF0 : InterpretsOrderedFieldTerms (A := K) terms :=
    interpretsTermsOfOrderedFieldAxioms hOrd hle
  have hF : InterpretsOrderedFieldTerms (A := K) rcfUnivTerms := interprets_rcfUniv_of_terms hF0
  obtain ⟨hRC, hSeq⟩ := isRealClosed_and_structure_eq_of_models_rcfUnivTheory hF hK
  letI := hRC
  letI : (OrderedFunctionalLanguage ContinuousRingFunc).Structure K :=
    continuousReduct continuousRingName rcfUnivTerms.le K
  have hcZero {α : Type} (v : α → K) : (cZero (α := α)).realize v = 0 := by
    have hz := hF.zero; simp only [cZero, rcfUnivTerms, Term.realize] at hz ⊢
    change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.zero _ = 0
    convert hz using 1; congr 1; funext i; exact i.elim0
  have hcOne {α : Type} (v : α → K) : (cOne (α := α)).realize v = 1 := by
    have ho := hF.one; simp only [cOne, rcfUnivTerms, Term.realize] at ho ⊢
    change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.one _ = 1
    convert ho using 1; congr 1; funext i; exact i.elim0
  have hcSub {α : Type} (u w : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) (v : α → K) :
      (cSub u w).realize v = u.realize v - w.realize v := by
    have hs := hF.sub ![u.realize v, w.realize v]
    simp only [cSub, rcfUnivTerms, Term.realize] at hs ⊢
    change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sub _ = _
    have harg : (fun i => (![u, w] i).realize v) = ![u.realize v, w.realize v] := by
      funext i; fin_cases i <;> rfl
    rw [harg]; exact hs
  have hcMul {α : Type} (u w : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) (v : α → K) :
      (cMul u w).realize v = u.realize v * w.realize v := by
    have hm := hF.mul ![u.realize v, w.realize v]
    simp only [cMul, rcfUnivTerms, Term.realize] at hm ⊢
    change Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.mul _ = _
    have harg : (fun i => (![u, w] i).realize v) = ![u.realize v, w.realize v] := by
      funext i; fin_cases i <;> rfl
    rw [harg]; exact hm
  have hcAdd {α : Type} (u w : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) (v : α → K) :
      (cAdd u w).realize v = u.realize v + w.realize v := by
    rw [cAdd, hcSub, cNeg, hcSub, hcZero, zero_sub, sub_neg_eq_add]
  have hcLe {α : Type} (u w : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) (v : α → K) :
      (cLe u w).Realize v ↔ u.realize v ≤ w.realize v := by
    have hl := hF.le ![u.realize v, w.realize v]
    simp only [cLe, rcfUnivTerms, Formula.realize_rel] at hl ⊢
    change Structure.RelMap (L := rcfUnivLanguage) Rel.le _ ↔ _
    have harg : (fun i => (![u, w] i).realize v) = ![u.realize v, w.realize v] := by
      funext i; fin_cases i <;> rfl
    rw [harg]; exact hl
  have hcMonic : ∀ {n : ℕ} {α : Type}
      (a : Fin n → (OrderedFunctionalLanguage ContinuousRingFunc).Term α)
      (x : (OrderedFunctionalLanguage ContinuousRingFunc).Term α) (v : α → K),
      (cMonicPoly a x).realize v =
        (x.realize v) ^ n + ∑ i : Fin n, (a i).realize v * (x.realize v) ^ (i : ℕ) := by
    intro n
    induction n with
    | zero => intro α a x v; simp [cMonicPoly, hcOne]
    | succ n ih =>
      intro α a x v
      simp only [cMonicPoly, hcAdd, hcMul, ih]
      rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul, Fin.val_zero, pow_zero, mul_one, pow_succ]
      have hsum : ∑ i : Fin n, (a i.succ).realize v * (x.realize v) ^ (i : ℕ) * x.realize v =
          ∑ i : Fin n, (a i.succ).realize v * (x.realize v) ^ (i.succ : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ, mul_assoc]
      rw [hsum]; ring
  intro n f a
  cases f with
  | zero =>
    simp only [rcfUnivFuncDef, Formula.realize_equal, Term.realize_var, hcZero]
    have hz : Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.zero (a ∘ some) = 0 := by
      have h1 := hF.zero; simp only [rcfUnivTerms, Term.realize] at h1
      convert h1 using 1; congr 1; funext i; exact i.elim0
    rw [hz, eq_comm]
  | one =>
    simp only [rcfUnivFuncDef, Formula.realize_equal, Term.realize_var, hcOne]
    have ho : Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.one (a ∘ some) = 1 := by
      have h1 := hF.one; simp only [rcfUnivTerms, Term.realize] at h1
      convert h1 using 1; congr 1; funext i; exact i.elim0
    rw [ho, eq_comm]
  | sub =>
    simp only [rcfUnivFuncDef, Formula.realize_equal, Term.realize_var, hcSub]
    have hs : Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sub (a ∘ some) =
        a (some 0) - a (some 1) := by
      have h1 := hF.sub (a ∘ some)
      simp only [rcfUnivTerms, Term.realize] at h1
      exact h1
    rw [hs, eq_comm]
  | mul =>
    simp only [rcfUnivFuncDef, Formula.realize_equal, Term.realize_var, hcMul]
    have hm : Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.mul (a ∘ some) =
        a (some 0) * a (some 1) := by
      have h1 := hF.mul (a ∘ some)
      simp only [rcfUnivTerms, Term.realize] at h1
      exact h1
    rw [hm, eq_comm]
  | inv =>
    simp only [rcfUnivFuncDef, Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var, hcZero, hcOne, hcMul]
    have hi : Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.inv (a ∘ some) =
        (a (some 0))⁻¹ := by
      have h1 := hF.inv (a ∘ some)
      simp only [rcfUnivTerms, Term.realize] at h1
      exact h1
    rw [hi]
    by_cases hx : a (some 0) = 0
    · simp [hx, eq_comm]
    · simp only [hx, false_and, false_or]
      constructor
      · intro h
        have h1 := congrArg (fun t => (a (some 0))⁻¹ * t) h
        simpa [← mul_assoc, inv_mul_cancel₀ hx] using h1.symm
      · intro h
        rw [← h, mul_inv_cancel₀ hx]
  | sqrt =>
    simp only [rcfUnivFuncDef, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
      Formula.realize_equal, Term.realize_var, hcZero, hcMul, hcLe]
    have hs : Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sqrt (a ∘ some) =
        rcfSqrt K (a (some 0)) := by
      rw [hSeq]; rfl
    rw [hs]
    constructor
    · intro h
      exact (rcfSqrt_unique K (by simpa [and_assoc] using h)).symm
    · intro h
      rw [← h]
      by_cases hx : 0 ≤ a (some 0)
      · exact Or.inl ⟨⟨hx, rcfSqrt_nonneg_of_nonneg K hx⟩, rcfSqrt_mul_self K hx⟩
      · exact Or.inr ⟨hx, rcfSqrt_of_not_nonneg K hx⟩
  | oddRoot k =>
    simp only [rcfUnivFuncDef, Formula.realize_inf, Formula.realize_equal, Formula.realize_iAlls,
      Formula.realize_imp, hcMonic, hcZero, hcLe, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    have hr : Structure.funMap (L := rcfUnivLanguage) (RcfUnivFunc.oddRoot k) (a ∘ some) =
        rcfOddRoot K k (a ∘ some) := by
      rw [hSeq]; rfl
    rw [hr]
    have heval (y : K) :
        y ^ (2 * k + 1) + ∑ i : Fin (2 * k + 1), a (some i) * y ^ (i : ℕ) =
          (monicOddPoly K (a ∘ some)).eval y := by
      simp [monicOddPoly, Polynomial.eval_finsetSum, Function.comp_apply]
    constructor
    · rintro ⟨hroot, hmin⟩
      rw [heval] at hroot
      exact (rcfOddRoot_unique K k (a ∘ some) hroot fun y hy => by
        have h' := hmin ![y]
        rw [heval] at h'
        exact h' hy).symm
    · intro h
      rw [← h, heval]
      refine ⟨rcfOddRoot_eval_eq_zero K k (a ∘ some), fun w hw => ?_⟩
      rw [heval] at hw
      exact rcfOddRoot_le_of_eval_eq_zero K k (a ∘ some) hw

end ContinuousPresentation

end PuiseuxEuler

/-- Unconditional continuous field presentation (`ContinuousFieldPresentation`) of `rcfUnivTheory`
over the continuous ring operations `{0, 1, -, *}` (Remark 2.3 of `generalized-Euler`). -/
def rcfUnivContinuousPresentation :
    ContinuousFieldPresentation.{0, 0, 0, 0} rcfUnivTheory rcfUnivTerms ContinuousRingFunc where
  name := PuiseuxEuler.continuousRingName
  definition := PuiseuxEuler.rcfUnivFuncDef
  defines := fun _ _ _ hK => PuiseuxEuler.rcfUnivFuncDef_defines hK
  continuous := by
    intro K _ _ _ _ hF _ n f
    letI : TopologicalSpace K := Preorder.topology K
    haveI : OrderTopology K := ⟨rfl⟩
    cases f with
    | zero =>
      dsimp only [PuiseuxEuler.continuousRingName]
      have h : (Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.zero : (Fin 0 → K) → K) =
          fun _ => 0 := by
        funext x
        have hz := hF.zero; simp only [rcfUnivTerms, Term.realize] at hz
        convert hz using 1; congr 1; funext i; exact i.elim0
      rw [h]; exact continuous_const
    | one =>
      dsimp only [PuiseuxEuler.continuousRingName]
      have h : (Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.one : (Fin 0 → K) → K) =
          fun _ => 1 := by
        funext x
        have ho := hF.one; simp only [rcfUnivTerms, Term.realize] at ho
        convert ho using 1; congr 1; funext i; exact i.elim0
      rw [h]; exact continuous_const
    | sub =>
      dsimp only [PuiseuxEuler.continuousRingName]
      have h : (Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.sub : (Fin 2 → K) → K) =
          fun x => x 0 - x 1 := funext hF.sub
      rw [h]; exact (continuous_apply 0).sub (continuous_apply 1)
    | mul =>
      dsimp only [PuiseuxEuler.continuousRingName]
      have h : (Structure.funMap (L := rcfUnivLanguage) RcfUnivFunc.mul : (Fin 2 → K) → K) =
          fun x => x 0 * x 1 := funext hF.mul
      rw [h]; exact (continuous_apply 0).mul (continuous_apply 1)

namespace PuiseuxEuler

/-! #### Part 2E: Conservative formula translation from `rcfUnivLanguage` to `orderedFieldLanguage` -/

section FormulaTranslation

/-- Defining `orderedFieldLanguage`-formula for each function symbol of `rcfUnivLanguage`. -/
def rcfUnivFuncDefOF {n : ℕ} (f : RcfUnivFunc n) :
    orderedFieldLanguage.Formula (Option (Fin n)) :=
  continuousRingToOrderedField.onFormula (rcfUnivFuncDef f)

theorem realize_rcfUnivFuncDefOF {K : Type*} [rcfUnivLanguage.Structure K] (hK : K ⊨ rcfUnivTheory)
    {n : ℕ} (f : RcfUnivFunc n) (a : Option (Fin n) → K) :
    letI := orderedFieldToRcfUniv.reduct K
    (rcfUnivFuncDefOF f).Realize a ↔
      Structure.funMap (L := rcfUnivLanguage) f (a ∘ some) = a none := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  letI : (OrderedFunctionalLanguage ContinuousRingFunc).Structure K :=
    continuousReduct continuousRingName rcfUnivTerms.le K
  haveI : continuousRingToOrderedField.IsExpansionOn K :=
    ⟨fun g x => by cases g <;> rfl, fun r x => by cases r; rfl⟩
  rw [rcfUnivFuncDefOF, LHom.realize_onFormula]
  exact rcfUnivFuncDef_defines hK f a

/-- `orderedFieldLanguage`-formula defining the graph `y = t(v)` of an arbitrary
`rcfUnivLanguage`-term `t`. -/
def termGraphFormula {α : Type*} : rcfUnivLanguage.Term α → orderedFieldLanguage.Formula (Option α)
  | .var a => (Term.var none).equal (Term.var (some a))
  | .func (l := m) f ts =>
    Formula.iExs (Fin m)
      (OrderedPuiseux.allFinFormula (fun i : Fin m =>
          (termGraphFormula (ts i)).relabel (Option.elim' (Sum.inr i) (fun a => Sum.inl (some a)))) ⊓
        (rcfUnivFuncDefOF f).relabel (Option.elim' (Sum.inl none) Sum.inr))

theorem realize_termGraphFormula {K : Type*} [rcfUnivLanguage.Structure K] (hK : K ⊨ rcfUnivTheory)
    {α : Type*} (t : rcfUnivLanguage.Term α) (y : K) (v : α → K) :
    letI := orderedFieldToRcfUniv.reduct K
    (termGraphFormula t).Realize (Option.elim' y v) ↔ t.realize v = y := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  induction t generalizing y with
  | var a =>
    simp only [termGraphFormula, Formula.realize_equal, Term.realize_var, Option.elim'_none,
      Option.elim'_some, eq_comm]
  | @func m f ts ih =>
    simp only [termGraphFormula, Formula.realize_iExs, Formula.realize_inf,
      OrderedPuiseux.realize_allFinFormula, Formula.realize_relabel]
    constructor
    · rintro ⟨z, hargs, hfun⟩
      have hz : ∀ i : Fin m, (ts i).realize v = z i := by
        intro i
        have hi := hargs i
        have hcomp : Sum.elim (Option.elim' y v) z ∘
            Option.elim' (Sum.inr i) (fun a => Sum.inl (some a)) =
            Option.elim' (z i) v := by
          funext u; cases u <;> rfl
        rw [hcomp] at hi
        exact (ih i (z i)).mp hi
      have hcomp2 : Sum.elim (Option.elim' y v) z ∘ Option.elim' (Sum.inl none) Sum.inr =
          Option.elim' y z := by
        funext u; cases u <;> rfl
      rw [hcomp2, realize_rcfUnivFuncDefOF hK f] at hfun
      change Structure.funMap (L := rcfUnivLanguage) f (fun i => (ts i).realize v) = y
      have heq : (fun i => (ts i).realize v) = z := funext hz
      rw [heq]
      simpa [Function.comp_def] using hfun
    · intro heq
      refine ⟨fun i => (ts i).realize v, fun i => ?_, ?_⟩
      · have hcomp : Sum.elim (Option.elim' y v) (fun i => (ts i).realize v) ∘
            Option.elim' (Sum.inr i) (fun a => Sum.inl (some a)) =
            Option.elim' ((ts i).realize v) v := by
          funext u; cases u <;> rfl
        rw [hcomp]
        exact (ih i ((ts i).realize v)).mpr rfl
      · have hcomp2 : Sum.elim (Option.elim' y v) (fun i => (ts i).realize v) ∘
            Option.elim' (Sum.inl none) Sum.inr =
            Option.elim' y (fun i => (ts i).realize v) := by
          funext u; cases u <;> rfl
        rw [hcomp2, realize_rcfUnivFuncDefOF hK f]
        exact heq

/-- Translate any `rcfUnivLanguage.BoundedFormula α n` into an equivalent
`orderedFieldLanguage.Formula (α ⊕ Fin n)`. -/
def toOrderedFieldFormula {α : Type*} :
    ∀ {n : ℕ}, rcfUnivLanguage.BoundedFormula α n → orderedFieldLanguage.Formula (α ⊕ Fin n)
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ =>
    Formula.iExs (Fin 1)
      ((termGraphFormula t₁).relabel (Option.elim' (Sum.inr 0) Sum.inl) ⊓
       (termGraphFormula t₂).relabel (Option.elim' (Sum.inr 0) Sum.inl))
  | _, .rel r ts =>
    match r with
    | .le =>
      Formula.iExs (Fin 2)
        ((termGraphFormula (ts 0)).relabel (Option.elim' (Sum.inr 0) Sum.inl) ⊓
         (termGraphFormula (ts 1)).relabel (Option.elim' (Sum.inr 1) Sum.inl) ⊓
         OrderedPuiseux.leForm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
  | _, .imp φ ψ => (toOrderedFieldFormula φ).imp (toOrderedFieldFormula ψ)
  | _, .all φ =>
    Formula.iAlls (Fin 1)
      ((toOrderedFieldFormula φ).relabel (fun u =>
        match u with
        | .inl a => .inl (.inl a)
        | .inr i => Fin.lastCases (.inr 0) (fun j => .inl (.inr j)) i))

theorem realize_toOrderedFieldFormula {K : Type*} [rcfUnivLanguage.Structure K]
    (hK : K ⊨ rcfUnivTheory) {α : Type*} :
    ∀ {n : ℕ} (φ : rcfUnivLanguage.BoundedFormula α n) (v : α → K) (xs : Fin n → K),
      letI := orderedFieldToRcfUniv.reduct K
      (toOrderedFieldFormula φ).Realize (Sum.elim v xs) ↔ φ.Realize v xs := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  intro n φ
  induction φ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro v xs
    simp only [toOrderedFieldFormula, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel]
    have h1 (w : Fin 1 → K) :
        Sum.elim (Sum.elim v xs) w ∘ Option.elim' (Sum.inr 0) Sum.inl =
          Option.elim' (w 0) (Sum.elim v xs) := by
      funext u; cases u <;> rfl
    constructor
    · rintro ⟨w, hw1, hw2⟩
      rw [h1, realize_termGraphFormula hK] at hw1 hw2
      exact hw1.trans hw2.symm
    · intro heq
      refine ⟨fun _ => t₁.realize (Sum.elim v xs), ?_, ?_⟩
      · rw [h1, realize_termGraphFormula hK]
      · rw [h1, realize_termGraphFormula hK]; exact heq.symm
  | rel r ts =>
    intro v xs
    cases r with
    | le =>
      simp only [toOrderedFieldFormula, Formula.realize_iExs, Formula.realize_inf,
        Formula.realize_relabel, OrderedPuiseux.leForm, Formula.realize_rel]
      have h0 (w : Fin 2 → K) :
          Sum.elim (Sum.elim v xs) w ∘ Option.elim' (Sum.inr 0) Sum.inl =
            Option.elim' (w 0) (Sum.elim v xs) := by
        funext u; cases u <;> rfl
      have h1 (w : Fin 2 → K) :
          Sum.elim (Sum.elim v xs) w ∘ Option.elim' (Sum.inr 1) Sum.inl =
            Option.elim' (w 1) (Sum.elim v xs) := by
        funext u; cases u <;> rfl
      have hrel (w : Fin 2 → K) :
          (fun i : Fin 2 => Term.realize (L := orderedFieldLanguage) (Sum.elim (Sum.elim v xs) w)
            ((![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] :
              Fin 2 → orderedFieldLanguage.Term _) i)) = w := by
        funext i; fin_cases i <;> rfl
      constructor
      · rintro ⟨w, ⟨hw0, hw1⟩, hle⟩
        rw [h0, realize_termGraphFormula hK] at hw0
        rw [h1, realize_termGraphFormula hK] at hw1
        rw [hrel] at hle
        have hts : (fun i : Fin 2 => (ts i).realize (Sum.elim v xs)) = w := by
          funext i; fin_cases i; exact hw0; exact hw1
        change Structure.RelMap (L := rcfUnivLanguage) Rel.le (fun i => (ts i).realize (Sum.elim v xs))
        rw [hts]
        exact hle
      · intro hle
        change Structure.RelMap (L := rcfUnivLanguage) Rel.le (fun i => (ts i).realize (Sum.elim v xs)) at hle
        refine ⟨fun i => (ts i).realize (Sum.elim v xs), ⟨?_, ?_⟩, ?_⟩
        · rw [h0, realize_termGraphFormula hK]
        · rw [h1, realize_termGraphFormula hK]
        · rw [hrel]; exact hle
  | imp φ ψ ihφ ihψ =>
    intro v xs
    simp only [toOrderedFieldFormula, Formula.realize_imp, BoundedFormula.realize_imp, ihφ, ihψ]
  | @all n φ ih =>
    intro v xs
    simp only [toOrderedFieldFormula, Formula.realize_iAlls, Formula.realize_relabel,
      BoundedFormula.realize_all]
    constructor
    · intro h x
      have hx := h ![x]
      have hcomp : Sum.elim (Sum.elim v xs) ![x] ∘
          (fun u => match u with
            | .inl a => .inl (.inl a)
            | .inr i => Fin.lastCases (.inr 0) (fun j => .inl (.inr j)) i) =
          Sum.elim v (Fin.snoc xs x) := by
        funext u
        cases u with
        | inl a => rfl
        | inr i =>
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc]
      rw [hcomp, ih] at hx
      exact hx
    · intro h w
      have hcomp : Sum.elim (Sum.elim v xs) w ∘
          (fun u => match u with
            | .inl a => .inl (.inl a)
            | .inr i => Fin.lastCases (.inr 0) (fun j => .inl (.inr j)) i) =
          Sum.elim v (Fin.snoc xs (w 0)) := by
        funext u
        cases u with
        | inl a => rfl
        | inr i =>
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc]
      rw [hcomp, ih]
      exact h (w 0)

/-- Translate any `rcfUnivLanguage.Formula α` into an equivalent `orderedFieldLanguage.Formula α`. -/
def translateFormula {α : Type*} (φ : rcfUnivLanguage.Formula α) :
    orderedFieldLanguage.Formula α :=
  (toOrderedFieldFormula φ).relabel (Sum.elim id Fin.elim0)

theorem realize_translateFormula {K : Type*} [rcfUnivLanguage.Structure K] (hK : K ⊨ rcfUnivTheory)
    {α : Type*} (φ : rcfUnivLanguage.Formula α) (v : α → K) :
    letI := orderedFieldToRcfUniv.reduct K
    (translateFormula φ).Realize v ↔ φ.Realize v := by
  letI : orderedFieldLanguage.Structure K := orderedFieldToRcfUniv.reduct K
  rw [translateFormula, Formula.realize_relabel]
  have hcomp : v ∘ Sum.elim id Fin.elim0 = Sum.elim v (default : Fin 0 → K) := by
    funext u
    cases u with
    | inl a => rfl
    | inr i => exact i.elim0
  rw [hcomp]
  exact realize_toOrderedFieldFormula hK φ v default

end FormulaTranslation

end PuiseuxEuler

/-- Under `hQE : EliminatesQuantifiers rcfTheory`, the universal definitional extension
`rcfUnivTheory` eliminates quantifiers.

Formalizes the quantifier elimination assumed in §4.1. -/
theorem rcfUnivTheory_eliminatesQuantifiers (hQE : EliminatesQuantifiers rcfTheory) :
    EliminatesQuantifiers rcfUnivTheory := by
  intro n φ
  obtain ⟨ψ₀, hψ₀, hiff₀⟩ := hQE n (PuiseuxEuler.translateFormula φ)
  refine ⟨orderedFieldToRcfUniv.onFormula ψ₀,
    PuiseuxEuler.isQF_onBoundedFormula orderedFieldToRcfUniv hψ₀, ?_⟩
  intro M v xs
  letI : orderedFieldLanguage.Structure M := orderedFieldToRcfUniv.reduct M
  haveI : orderedFieldToRcfUniv.IsExpansionOn M := orderedFieldToRcfUniv.isExpansionOn_reduct M
  haveI : M ⊨ rcfTheory := PuiseuxEuler.reduct_models_rcfTheory M.is_model
  rw [Subsingleton.elim xs default]
  change (φ.iff (orderedFieldToRcfUniv.onFormula ψ₀)).Realize v
  rw [Formula.realize_iff, LHom.realize_onFormula, ← PuiseuxEuler.realize_translateFormula M.is_model]
  exact realizes_iff_of_entails hiff₀ v

/-- Under `hQE : EliminatesQuantifiers rcfTheory`, `rcfUnivTheory` is complete. -/
theorem rcfUnivTheory_isComplete (hQE : EliminatesQuantifiers rcfTheory) :
    rcfUnivTheory.IsComplete := by
  letI := real_isRealClosed
  letI := rcfUnivStandardStructure ℝ
  haveI : ℝ ⊨ rcfUnivTheory := models_rcfUnivTheory_of_isRealClosed ℝ
  refine ⟨Theory.Model.isSatisfiable ℝ, fun φ => ?_⟩
  let φ₀ : orderedFieldLanguage.Sentence := PuiseuxEuler.translateFormula φ
  rcases (rcfTheory_isComplete hQE).2 φ₀ with h | h
  · left
    intro M v xs
    letI : orderedFieldLanguage.Structure M := orderedFieldToRcfUniv.reduct M
    haveI : M ⊨ rcfTheory := PuiseuxEuler.reduct_models_rcfTheory M.is_model
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact (PuiseuxEuler.realize_translateFormula M.is_model φ default).mp (h.realize_sentence M)
  · right
    intro M v xs
    letI : orderedFieldLanguage.Structure M := orderedFieldToRcfUniv.reduct M
    haveI : M ⊨ rcfTheory := PuiseuxEuler.reduct_models_rcfTheory M.is_model
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    change ¬ Formula.Realize φ (default : Empty → M)
    rw [← PuiseuxEuler.realize_translateFormula M.is_model φ (default : Empty → M)]
    exact h.realize_sentence M

/-- **For `rcfUnivTheory`**: `IsOMinimalFieldTheory rcfUnivTheory` follows from the single
Tarski hypothesis `hQE : EliminatesQuantifiers rcfTheory`. -/
theorem isOMinimalFieldTheory_rcfUnivTheory (hQE : EliminatesQuantifiers rcfTheory) :
    IsOMinimalFieldTheory.{0, 0, z} rcfUnivTheory := by
  intro A _ _ _ _ hA F hF s hs
  letI : orderedFieldLanguage.Structure A := orderedFieldToRcfUniv.reduct A
  have hRcf : A ⊨ rcfTheory := PuiseuxEuler.reduct_models_rcfTheory hA
  haveI : A ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE A).mpr hRcf
  have hle : ∀ x : Fin 2 → A, Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1 := by
    intro x
    have hl := hF.le x
    cases h : F.le
    rw [h] at hl
    exact hl
  have hs0 : (Set.univ : Set A).Definable₁ orderedFieldLanguage s := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hs ⊢
    obtain ⟨φ, hφ⟩ := hs
    refine ⟨PuiseuxEuler.translateFormula φ, ?_⟩
    rw [hφ]
    ext v
    simp only [Set.mem_ofPred_eq, PuiseuxEuler.realize_translateFormula hA]
  exact realFieldTheoryIsOMinimal_of_qe hQE A hle s hs0

/-- Definable-closure exchange (`HasDefinableClosureExchange`) holds in every model of
`rcfUnivTheory` under `hQE : EliminatesQuantifiers rcfTheory`. -/
theorem hasDefinableClosureExchange_rcfUnivTheory (hQE : EliminatesQuantifiers rcfTheory)
    (A : Type z) [rcfUnivLanguage.Structure A] [hA : A ⊨ rcfUnivTheory] :
    HasDefinableClosureExchange rcfUnivLanguage A := by
  letI : orderedFieldLanguage.Structure A := orderedFieldToRcfUniv.reduct A
  haveI : orderedFieldToRcfUniv.IsExpansionOn A := orderedFieldToRcfUniv.isExpansionOn_reduct A
  haveI : A ⊨ rcfTheory := PuiseuxEuler.reduct_models_rcfTheory hA
  intro P r q hq_not hq_def
  have hdef_iff : ∀ (B : Set A) (s : Set A),
      B.Definable₁ rcfUnivLanguage s ↔ B.Definable₁ orderedFieldLanguage s := by
    intro B s
    constructor
    · intro h
      rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at h ⊢
      obtain ⟨φ, hφ⟩ := h
      refine ⟨PuiseuxEuler.translateFormula φ, ?_⟩
      rw [hφ]; ext v
      simp only [Set.mem_ofPred_eq, PuiseuxEuler.realize_translateFormula hA]
    · intro h
      exact h.map_expansion orderedFieldToRcfUniv
  rw [hdef_iff] at hq_not hq_def ⊢
  exact hasDefinableClosureExchange_rcfTheory hQE A P r q hq_not hq_def

/-! #### Part 2F: Continuous rational powers and monotonicity in every model of `rcfUnivTheory` -/

/-- Parameter-free quantifier-free formula in `rcfUnivLanguage` defining the rational power `x ↦ x^q`
(extended by `0` on `x ≤ 0`). -/
def rcfUnivRationalPowerGraph (q : ℚ) : rcfUnivLanguage.Formula (Fin 2) :=
  orderedFieldToRcfUniv.onFormula (rationalPowerGraph q)

namespace PuiseuxEuler

theorem rcfRatPow_continuous {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    [IsRealClosed A] (e : ℚ) :
    letI := Preorder.topology A
    Continuous (fun x : PositiveField A => (OrderedPuiseux.rcfRatPow A e x : A)) := by
  letI : TopologicalSpace A := Preorder.topology A
  haveI : OrderTopology A := ⟨rfl⟩
  rcases lt_trichotomy e 0 with he | rfl | he
  · -- Negative exponent: `x ^ e = (x ^ (-e))⁻¹`
    have hpos : 0 < -e := neg_pos.mpr he
    have hcont_pos : Continuous (fun x : PositiveField A =>
        (OrderedPuiseux.rcfRatPow A (-e) x : A)) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [ContinuousAt, tendsto_order]
      constructor
      · intro a ha
        by_cases ha0 : 0 < a
        · let a' : PositiveField A := OrderedPuiseux.rcfRatPow A (-e)⁻¹ ⟨a, ha0⟩
          have hax : a' < x₀ := by
            by_contra hle
            rw [not_lt] at hle
            have h1 := (OrderedPuiseux.rcfRatPow_strictMono hpos).monotone hle
            have h2 : OrderedPuiseux.rcfRatPow A (-e) a' = ⟨a, ha0⟩ := by
              rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ hpos.ne', OrderedPuiseux.rcfRatPow_one]
            rw [h2] at h1
            exact not_lt.mpr h1 ha
          have hopen : IsOpen {x : PositiveField A | (a' : A) < (x : A)} :=
            isOpen_Ioi.preimage continuous_subtype_val
          filter_upwards [hopen.mem_nhds hax] with x hx
          have h1 : OrderedPuiseux.rcfRatPow A (-e) a' < OrderedPuiseux.rcfRatPow A (-e) x :=
            OrderedPuiseux.rcfRatPow_strictMono hpos hx
          have h2 : OrderedPuiseux.rcfRatPow A (-e) a' = ⟨a, ha0⟩ := by
            rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ hpos.ne', OrderedPuiseux.rcfRatPow_one]
          rw [h2] at h1
          exact h1
        · exact Filter.Eventually.of_forall fun x =>
            (not_lt.mp ha0).trans_lt (OrderedPuiseux.rcfRatPow A (-e) x).property
      · intro b hb
        have hb0 : 0 < b := (OrderedPuiseux.rcfRatPow A (-e) x₀).property.trans hb
        let b' : PositiveField A := OrderedPuiseux.rcfRatPow A (-e)⁻¹ ⟨b, hb0⟩
        have hxb : x₀ < b' := by
          by_contra hle
          rw [not_lt] at hle
          have h1 := (OrderedPuiseux.rcfRatPow_strictMono hpos).monotone hle
          have h2 : OrderedPuiseux.rcfRatPow A (-e) b' = ⟨b, hb0⟩ := by
            rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ hpos.ne', OrderedPuiseux.rcfRatPow_one]
          rw [h2] at h1
          exact not_lt.mpr h1 hb
        have hopen : IsOpen {x : PositiveField A | (x : A) < (b' : A)} :=
          isOpen_Iio.preimage continuous_subtype_val
        filter_upwards [hopen.mem_nhds hxb] with x hx
        have h1 : OrderedPuiseux.rcfRatPow A (-e) x < OrderedPuiseux.rcfRatPow A (-e) b' :=
          OrderedPuiseux.rcfRatPow_strictMono hpos hx
        have h2 : OrderedPuiseux.rcfRatPow A (-e) b' = ⟨b, hb0⟩ := by
          rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ hpos.ne', OrderedPuiseux.rcfRatPow_one]
        rw [h2] at h1
        exact h1
    have hinv_eq : (fun x : PositiveField A => (OrderedPuiseux.rcfRatPow A e x : A)) =
        fun x : PositiveField A => ((OrderedPuiseux.rcfRatPow A (-e) x : A))⁻¹ := by
      funext x
      have hmul : OrderedPuiseux.rcfRatPow A e x * OrderedPuiseux.rcfRatPow A (-e) x = 1 := by
        rw [← OrderedPuiseux.rcfRatPow_add, add_neg_cancel, OrderedPuiseux.rcfRatPow_zero]
      have hval : (OrderedPuiseux.rcfRatPow A e x : A) * (OrderedPuiseux.rcfRatPow A (-e) x : A) = 1 :=
        congrArg Subtype.val hmul
      exact eq_inv_of_mul_eq_one_left hval
    rw [hinv_eq]
    exact hcont_pos.inv₀ fun x => (OrderedPuiseux.rcfRatPow A (-e) x).property.ne'
  · -- Zero exponent: constant `1`
    have hconst : (fun x : PositiveField A => (OrderedPuiseux.rcfRatPow A 0 x : A)) = fun _ => 1 := by
      funext x; exact congrArg Subtype.val (OrderedPuiseux.rcfRatPow_zero x)
    rw [hconst]
    exact continuous_const
  · -- Positive exponent: strictly monotone bijection
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, tendsto_order]
    constructor
    · intro a ha
      by_cases ha0 : 0 < a
      · let a' : PositiveField A := OrderedPuiseux.rcfRatPow A e⁻¹ ⟨a, ha0⟩
        have hax : a' < x₀ := by
          by_contra hle
          rw [not_lt] at hle
          have h1 := (OrderedPuiseux.rcfRatPow_strictMono he).monotone hle
          have h2 : OrderedPuiseux.rcfRatPow A e a' = ⟨a, ha0⟩ := by
            rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ he.ne', OrderedPuiseux.rcfRatPow_one]
          rw [h2] at h1
          exact not_lt.mpr h1 ha
        have hopen : IsOpen {x : PositiveField A | (a' : A) < (x : A)} :=
          isOpen_Ioi.preimage continuous_subtype_val
        filter_upwards [hopen.mem_nhds hax] with x hx
        have h1 : OrderedPuiseux.rcfRatPow A e a' < OrderedPuiseux.rcfRatPow A e x :=
          OrderedPuiseux.rcfRatPow_strictMono he hx
        have h2 : OrderedPuiseux.rcfRatPow A e a' = ⟨a, ha0⟩ := by
          rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ he.ne', OrderedPuiseux.rcfRatPow_one]
        rw [h2] at h1
        exact h1
      · exact Filter.Eventually.of_forall fun x =>
          (not_lt.mp ha0).trans_lt (OrderedPuiseux.rcfRatPow A e x).property
    · intro b hb
      have hb0 : 0 < b := (OrderedPuiseux.rcfRatPow A e x₀).property.trans hb
      let b' : PositiveField A := OrderedPuiseux.rcfRatPow A e⁻¹ ⟨b, hb0⟩
      have hxb : x₀ < b' := by
        by_contra hle
        rw [not_lt] at hle
        have h1 := (OrderedPuiseux.rcfRatPow_strictMono he).monotone hle
        have h2 : OrderedPuiseux.rcfRatPow A e b' = ⟨b, hb0⟩ := by
          rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ he.ne', OrderedPuiseux.rcfRatPow_one]
        rw [h2] at h1
        exact not_lt.mpr h1 hb
      have hopen : IsOpen {x : PositiveField A | (x : A) < (b' : A)} :=
        isOpen_Iio.preimage continuous_subtype_val
      filter_upwards [hopen.mem_nhds hxb] with x hx
      have h1 : OrderedPuiseux.rcfRatPow A e x < OrderedPuiseux.rcfRatPow A e b' :=
        OrderedPuiseux.rcfRatPow_strictMono he hx
      have h2 : OrderedPuiseux.rcfRatPow A e b' = ⟨b, hb0⟩ := by
        rw [← OrderedPuiseux.rcfRatPow_mul, mul_inv_cancel₀ he.ne', OrderedPuiseux.rcfRatPow_one]
      rw [h2] at h1
      exact h1

end PuiseuxEuler

/-- Every model of `rcfUnivTheory` interpreting `rcfUnivTerms` admits continuous named rational
field powers (discharging `powers` in `generalized-Euler` unconditionally). -/
theorem rcfUniv_powers (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    [rcfUnivLanguage.Structure A] (hF : InterpretsOrderedFieldTerms (A := A) rcfUnivTerms)
    (hA : A ⊨ rcfUnivTheory) :
    letI := Preorder.topology A
    ∃ g : NamedFieldPowers A rcfUnivRationalPowerGraph,
      ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A)) := by
  letI : orderedFieldLanguage.Structure A := orderedFieldToRcfUniv.reduct A
  haveI : orderedFieldToRcfUniv.IsExpansionOn A := orderedFieldToRcfUniv.isExpansionOn_reduct A
  have hF0 : InterpretsOrderedFieldTerms (A := A) terms :=
    PuiseuxEuler.interprets_terms_of_rcfUniv hF
  obtain ⟨hRC, _⟩ := PuiseuxEuler.isRealClosed_and_structure_eq_of_models_rcfUnivTheory hF hA
  letI := hRC
  refine ⟨
    { pow := OrderedPuiseux.rcfRatPow A
      defines := fun q v => by
        rw [rcfUnivRationalPowerGraph, LHom.realize_onFormula]
        exact OrderedPuiseux.realize_rationalPowerGraph hF0 q v
      zero := OrderedPuiseux.rcfRatPow_zero
      one := OrderedPuiseux.rcfRatPow_one
      add := OrderedPuiseux.rcfRatPow_add
      mul := OrderedPuiseux.rcfRatPow_mul },
    PuiseuxEuler.rcfRatPow_continuous⟩

/-- Positive rational field powers are strictly monotone in every model of `rcfUnivTheory`
(discharging `hmono` in `generalized-Euler` unconditionally). -/
theorem rcfUniv_hmono (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    [rcfUnivLanguage.Structure A] (hF : InterpretsOrderedFieldTerms (A := A) rcfUnivTerms)
    (hA : A ⊨ rcfUnivTheory) (g : NamedFieldPowers A rcfUnivRationalPowerGraph)
    (e : ℚ) (he : 0 < e) : StrictMono (g.pow e) := by
  obtain ⟨hRC, _⟩ := PuiseuxEuler.isRealClosed_and_structure_eq_of_models_rcfUnivTheory hF hA
  letI := hRC
  have hEq : g.pow e = OrderedPuiseux.rcfRatPow A e := by
    ext x
    exact congrArg Subtype.val
      (OrderedPuiseux.rcfRatPow_eq_of_pow_den e x (g.pow e x) (g.pow_den_eq_zpow_num e x)).symm
  rw [hEq]
  exact OrderedPuiseux.rcfRatPow_strictMono he

/-! #### Part 2G: Explicit universal `T_convex^-` and `T_convex` for `rcfUnivTheory` -/

namespace PuiseuxEuler

/-- In any strictly ordered field with the order topology, ε-δ continuity implies topological
continuity. -/
theorem continuous_of_epsDelta {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    (f : A → A)
    (h : ∀ (x ε : A), 0 < ε → ∃ δ : A, 0 < δ ∧ ∀ y : A, |y - x| < δ → |f y - f x| < ε) :
    letI := Preorder.topology A
    Continuous f := by
  letI : TopologicalSpace A := Preorder.topology A
  haveI : OrderTopology A := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨δ, hδ, hδf⟩ := h x (f x - a) (sub_pos.mpr ha)
    filter_upwards [Ioo_mem_nhds (sub_lt_self x hδ) (lt_add_of_pos_right x hδ)] with y hy
    have habs : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith [(abs_lt.mp (hδf y habs)).1]
  · intro b hb
    obtain ⟨δ, hδ, hδf⟩ := h x (b - f x) (sub_pos.mpr hb)
    filter_upwards [Ioo_mem_nhds (sub_lt_self x hδ) (lt_add_of_pos_right x hδ)] with y hy
    have habs : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith [(abs_lt.mp (hδf y habs)).2]

/-- The canonical embedding `rcfUnivLanguage →ᴸ convexLanguage rcfUnivLanguage`. -/
abbrev convInl : rcfUnivLanguage →ᴸ convexLanguage rcfUnivLanguage := LHom.sumInl

/-- Atomic formula `t ∈ O` in `convexLanguage rcfUnivLanguage`. -/
def convMemForm {α : Type*} (t : (convexLanguage rcfUnivLanguage).Term α) :
    (convexLanguage rcfUnivLanguage).Formula α :=
  Relations.formula (L := convexLanguage rcfUnivLanguage)
    ((.inr RingPredicate.mem) : (convexLanguage rcfUnivLanguage).Relations 1) ![t]

theorem convMemForm_isQF {α : Type*} (t : (convexLanguage rcfUnivLanguage).Term α) :
    (convMemForm t).IsQF :=
  BoundedFormula.IsQF.of_isAtomic (.rel _ _)

theorem realize_convMemForm {A : Type*} [(convexLanguage rcfUnivLanguage).Structure A]
    {α : Type*} (t : (convexLanguage rcfUnivLanguage).Term α) (v : α → A) :
    (convMemForm t).Realize v ↔
      Structure.RelMap (L := convexLanguage rcfUnivLanguage) (.inr RingPredicate.mem) ![t.realize v] := by
  simp only [convMemForm, Formula.realize_rel]
  have harg : (fun i : Fin 1 => (![t] i).realize v) = ![t.realize v] := by
    funext i; fin_cases i; rfl
  rw [harg]

/-- Universal axioms stating that the unary predicate `O` defines an order-convex valuation subring. -/
def convexValRingAxioms : (convexLanguage rcfUnivLanguage).Theory :=
  { convMemForm (convInl.onTerm univZeroTerm),
    convMemForm (convInl.onTerm univOneTerm),
    Formula.iAlls (Fin 2)
      ((convMemForm (.var (.inr 0)) ⊓ convMemForm (.var (.inr 1))).imp
        (convMemForm (convInl.onTerm (univSubTerm (.var (.inr 0)) (.var (.inr 1)))))),
    Formula.iAlls (Fin 2)
      ((convMemForm (.var (.inr 0)) ⊓ convMemForm (.var (.inr 1))).imp
        (convMemForm (convInl.onTerm (univMulTerm (.var (.inr 0)) (.var (.inr 1)))))),
    Formula.iAlls (Fin 1)
      (convMemForm (.var (.inr 0)) ⊔
        convMemForm (convInl.onTerm (univInvTerm (.var (.inr 0))))),
    Formula.iAlls (Fin 3)
      ((convMemForm (.var (.inr 0)) ⊓ convMemForm (.var (.inr 2)) ⊓
          convInl.onFormula (univLeForm (.var (.inr 0)) (.var (.inr 1))) ⊓
          convInl.onFormula (univLeForm (.var (.inr 1)) (.var (.inr 2)))).imp
        (convMemForm (.var (.inr 1)))) }

theorem convexValRingAxioms_isUniversal : convexValRingAxioms.IsUniversal := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (convMemForm_isQF _).isUniversal
  · exact (convMemForm_isQF _).isUniversal
  · exact isUniversal_iAlls (BoundedFormula.IsQF.imp
      ((convMemForm_isQF _).inf (convMemForm_isQF _)) (convMemForm_isQF _))
  · exact isUniversal_iAlls (BoundedFormula.IsQF.imp
      ((convMemForm_isQF _).inf (convMemForm_isQF _)) (convMemForm_isQF _))
  · exact isUniversal_iAlls (BoundedFormula.IsQF.sup (convMemForm_isQF _) (convMemForm_isQF _))
  · exact isUniversal_iAlls (BoundedFormula.IsQF.imp
      ((((convMemForm_isQF _).inf (convMemForm_isQF _)).inf
        (isQF_onBoundedFormula convInl (BoundedFormula.IsQF.of_isAtomic (.rel _ _)))).inf
        (isQF_onBoundedFormula convInl (BoundedFormula.IsQF.of_isAtomic (.rel _ _))))
      (convMemForm_isQF _))

/-- Given a graph formula `ψ(x, y)` in `rcfUnivLanguage`, the sentence
`∀ x y, x ∈ O → ψ(x, y) → y ∈ O` in `convexLanguage rcfUnivLanguage`. -/
def tConvexClosedSentence (ψ : rcfUnivLanguage.Formula (Option (Fin 1))) :
    (convexLanguage rcfUnivLanguage).Sentence :=
  Formula.iAlls (Fin 2)
    ((convMemForm (.var (.inr 0)) ⊓
        (convInl.onFormula ψ).relabel (Option.elim' (.inr 1) (fun _ => .inr 0))).imp
      (convMemForm (.var (.inr 1))))

theorem tConvexClosedSentence_isUniversal {ψ : rcfUnivLanguage.Formula (Option (Fin 1))}
    (hψ : ψ.IsQF) : (tConvexClosedSentence ψ).IsUniversal :=
  isUniversal_iAlls (BoundedFormula.IsQF.imp
    ((convMemForm_isQF _).inf ((isQF_onBoundedFormula convInl hψ).relabel _))
    (convMemForm_isQF _))

theorem realize_tConvexClosedSentence {A : Type*} [V : (convexLanguage rcfUnivLanguage).Structure A]
    (ψ : rcfUnivLanguage.Formula (Option (Fin 1))) :
    letI := convInl.reduct A
    A ⊨ tConvexClosedSentence ψ ↔
      ∀ x y : A,
        Structure.RelMap (L := convexLanguage rcfUnivLanguage) (.inr RingPredicate.mem) ![x] →
        ψ.Realize (Option.elim' y (fun _ => x)) →
        Structure.RelMap (L := convexLanguage rcfUnivLanguage) (.inr RingPredicate.mem) ![y] := by
  letI : rcfUnivLanguage.Structure A := convInl.reduct A
  haveI : convInl.IsExpansionOn A := convInl.isExpansionOn_reduct A
  simp only [tConvexClosedSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, realize_convMemForm, Formula.realize_relabel, LHom.realize_onFormula,
    Term.realize_var, Sum.elim_inr]
  have hcomp (w : Fin 2 → A) :
      Sum.elim (default : Empty → A) w ∘ Option.elim' (.inr 1) (fun _ : Fin 1 => .inr 0) =
        Option.elim' (w 1) (fun _ : Fin 1 => w 0) := by
    funext u; cases u <;> rfl
  simp only [hcomp]
  constructor
  · intro h x y hx hψ
    exact h ![x, y] ⟨hx, hψ⟩
  · intro h w ⟨hx, hψ⟩
    exact h (w 0) (w 1) hx hψ

/-- Sentence in `orderedFieldLanguage` stating that two binary formulas are equivalent everywhere. -/
def formulaEquivSentence (φ ψ : orderedFieldLanguage.Formula (Option (Fin 1))) :
    orderedFieldLanguage.Sentence :=
  Formula.iAlls (Fin 2)
    ((φ.relabel (Option.elim' (.inr 1) (fun _ : Fin 1 => .inr 0))).iff
     (ψ.relabel (Option.elim' (.inr 1) (fun _ : Fin 1 => .inr 0))))

theorem realize_formulaEquivSentence {A : Type*} [orderedFieldLanguage.Structure A]
    (φ ψ : orderedFieldLanguage.Formula (Option (Fin 1))) :
    A ⊨ formulaEquivSentence φ ψ ↔
      ∀ v : Option (Fin 1) → A, φ.Realize v ↔ ψ.Realize v := by
  simp only [formulaEquivSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_relabel]
  have hcomp (w : Fin 2 → A) :
      Sum.elim (default : Empty → A) w ∘ Option.elim' (.inr 1) (fun _ : Fin 1 => .inr 0) =
        Option.elim' (w 1) (fun _ : Fin 1 => w 0) := by
    funext u; cases u <;> rfl
  simp only [hcomp]
  constructor
  · intro h v
    have hv : v = Option.elim' (v none) (fun _ => v (some 0)) := by
      funext u; cases u with
      | none => rfl
      | some i => fin_cases i; rfl
    rw [hv]
    exact h ![v (some 0), v none]
  · intro h w
    exact h (Option.elim' (w 1) (fun _ => w 0))

/-- In any model of `rcfTheory` (in any universe), `orderedFieldLanguage`-sentences have the same
truth value as in `ℝ`. -/
theorem realize_sentence_iff_real (hQE : EliminatesQuantifiers rcfTheory)
    {A : Type*} [orderedFieldLanguage.Structure A] (hA : A ⊨ rcfTheory)
    (σ : orderedFieldLanguage.Sentence) :
    A ⊨ σ ↔ (letI := standardStructure ℝ; ℝ ⊨ σ) := by
  have hReal : A ⊨ realTheory := (models_realTheory_iff_models_rcfTheory hQE A).mpr hA
  constructor
  · intro hσ
    by_contra hnot
    have hneg : (letI := standardStructure ℝ; ℝ ⊨ ∼σ) := hnot
    have hmem : ∼σ ∈ realTheory := hneg
    have hAneg : A ⊨ ∼σ := hReal.realize_of_mem (∼σ) hmem
    exact hAneg hσ
  · intro hσ
    exact hReal.realize_of_mem σ hσ

theorem reduct_rcfUnivStandardStructure_eq (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] :
    (letI := rcfUnivStandardStructure K; orderedFieldToRcfUniv.reduct K) = standardStructure K := by
  ext n f x
  · cases f <;> rfl
  · cases f; rfl

end PuiseuxEuler

/-- The universal theory `T_convex^-` for `rcfUnivTheory` in `convexLanguage rcfUnivLanguage`:
`rcfUnivTheory` on the field sort, universal axioms for an order-convex valuation subring `O`,
and universal closure axioms `∀ x y, x ∈ O → ψ(x, y) → y ∈ O` for every quantifier-free formula `ψ`
equivalent in `ℝ` to the graph of a continuous parameter-free unary function. -/
def rcfUnivConvexUniversalTheory : (convexLanguage rcfUnivLanguage).Theory :=
  PuiseuxEuler.convInl.onTheory rcfUnivTheory ∪
  PuiseuxEuler.convexValRingAxioms ∪
  { s | ∃ (φ ψ : rcfUnivLanguage.Formula (Option (Fin 1))),
      (letI := real_isRealClosed
       letI := rcfUnivStandardStructure ℝ
       ∃ f : (Fin 1 → ℝ) → ℝ, DefinesTotalFunction φ f ∧ Continuous (fun x : ℝ => f (fun _ => x))) ∧
      ψ.IsQF ∧
      (letI := real_isRealClosed
       letI := rcfUnivStandardStructure ℝ
       ∀ v : Option (Fin 1) → ℝ, φ.Realize v ↔ ψ.Realize v) ∧
      s = PuiseuxEuler.tConvexClosedSentence ψ }

/-- `rcfUnivConvexUniversalTheory` is a universal theory (`Theory.IsUniversal`). -/
instance rcfUnivConvexUniversalTheory_isUniversal :
    rcfUnivConvexUniversalTheory.IsUniversal := by
  refine ⟨fun s hs => ?_⟩
  rcases hs with (⟨φ, hφ, rfl⟩ | hval) | ⟨_, ψ, _, hψ, _, rfl⟩
  · exact PuiseuxEuler.isUniversal_onBoundedFormula PuiseuxEuler.convInl
      (rcfUnivTheory_isUniversal.isUniversal_of_mem hφ)
  · exact PuiseuxEuler.convexValRingAxioms_isUniversal.isUniversal_of_mem hval
  · exact PuiseuxEuler.tConvexClosedSentence_isUniversal hψ

/-- The theory `T_convex` for `rcfUnivTheory` in `convexLanguage rcfUnivLanguage`, obtained by
adjoining `properValuationSentence rcfUnivLanguage` to the universal theory
`rcfUnivConvexUniversalTheory`.

Formalizes §4.1. -/
def rcfUnivConvexTheory : (convexLanguage rcfUnivLanguage).Theory :=
  insert (properValuationSentence rcfUnivLanguage) rcfUnivConvexUniversalTheory

/-- Every model of `rcfUnivConvexTheory` (in any universe) is a `ProperTConvexPair` for
`rcfUnivTheory` and `rcfUnivTerms` (discharging `pair` in `generalized-Euler` from `hQE` alone). -/
theorem rcfUnivConvexTheory_pair (hQE : EliminatesQuantifiers rcfTheory)
    (A : Type z) (V : (convexLanguage rcfUnivLanguage).Structure A) :
    letI := V
    A ⊨ rcfUnivConvexTheory → Nonempty (ProperTConvexPair rcfUnivTheory rcfUnivTerms A V) := by
  letI : (convexLanguage rcfUnivLanguage).Structure A := V
  intro hTV
  have hProperSent : A ⊨ properValuationSentence rcfUnivLanguage :=
    hTV.realize_of_mem _ (Set.mem_insert _ _)
  have hUniv : A ⊨ rcfUnivConvexUniversalTheory :=
    ⟨fun s hs => hTV.realize_of_mem s (Set.mem_insert_of_mem _ hs)⟩
  letI : rcfUnivLanguage.Structure A := PuiseuxEuler.convInl.reduct A
  haveI : PuiseuxEuler.convInl.IsExpansionOn A := PuiseuxEuler.convInl.isExpansionOn_reduct A
  have hA_rcfUniv : A ⊨ rcfUnivTheory := by
    refine ⟨fun φ hφ => ?_⟩
    have h1 : A ⊨ PuiseuxEuler.convInl.onSentence φ :=
      hUniv.realize_of_mem _ (Or.inl (Or.inl ⟨φ, hφ, rfl⟩))
    exact (PuiseuxEuler.convInl.realize_onSentence A φ).mp h1
  letI : orderedFieldLanguage.Structure A := orderedFieldToRcfUniv.reduct A
  haveI : orderedFieldToRcfUniv.IsExpansionOn A := orderedFieldToRcfUniv.isExpansionOn_reduct A
  have hA_rcf : A ⊨ rcfTheory := PuiseuxEuler.reduct_models_rcfTheory hA_rcfUniv
  have hOrd : A ⊨ OrderedPuiseux.orderedFieldAxioms :=
    Theory.Model.mono hA_rcf (fun _ h => Or.inl (Or.inl h))
  letI : Field A := PuiseuxEuler.fieldOfOrderedFieldAxioms hOrd
  letI : LinearOrder A := PuiseuxEuler.linearOrderOfOrderedFieldAxioms hOrd
  have hle : ∀ x : Fin 2 → A, Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1 := by
    intro x
    change Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔
      Structure.RelMap (L := orderedFieldLanguage) Rel.le ![x 0, x 1]
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [← hx]
  haveI : IsStrictOrderedRing A := PuiseuxEuler.isStrictOrderedRingOfOrderedFieldAxioms hOrd hle
  have hF0 : InterpretsOrderedFieldTerms (A := A) terms :=
    PuiseuxEuler.interpretsTermsOfOrderedFieldAxioms hOrd hle
  have hF : InterpretsOrderedFieldTerms (A := A) rcfUnivTerms :=
    PuiseuxEuler.interprets_rcfUniv_of_terms hF0
  -- Extract valuation subring `O` from `convexValRingAxioms`
  have hMem : ∀ φ ∈ PuiseuxEuler.convexValRingAxioms, A ⊨ φ :=
    fun φ hφ => hUniv.realize_of_mem φ (Or.inl (Or.inr hφ))
  let P : Set A := {x | Structure.RelMap (L := convexLanguage rcfUnivLanguage) (.inr RingPredicate.mem) ![x]}
  have h0P : (0 : A) ∈ P := by
    have h := hMem _ (Or.inl rfl)
    rw [Sentence.Realize, PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm] at h
    have hz : (PuiseuxEuler.univZeroTerm (α := Empty)).realize (default : Empty → A) = 0 := by
      have h1 := hF.zero; simp only [PuiseuxEuler.univZeroTerm, rcfUnivTerms, Term.realize] at h1 ⊢
      convert h1 using 1; congr 1; funext i; exact i.elim0
    rwa [hz] at h
  have h1P : (1 : A) ∈ P := by
    have h := hMem _ (Or.inr (Or.inl rfl))
    rw [Sentence.Realize, PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm] at h
    have ho : (PuiseuxEuler.univOneTerm (α := Empty)).realize (default : Empty → A) = 1 := by
      have h1 := hF.one; simp only [PuiseuxEuler.univOneTerm, rcfUnivTerms, Term.realize] at h1 ⊢
      convert h1 using 1; congr 1; funext i; exact i.elim0
    rwa [ho] at h
  have hSubP : ∀ x y : A, x ∈ P → y ∈ P → x - y ∈ P := by
    intro x y hx hy
    have h := hMem _ (Or.inr (Or.inr (Or.inl rfl)))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
      PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, Term.realize_var, Sum.elim_inr] at h
    have hsub : (PuiseuxEuler.univSubTerm (.var (.inr 0)) (.var (.inr 1))).realize
        (Sum.elim (default : Empty → A) ![x, y]) = x - y := by
      have hs := hF.sub ![x, y]; simp only [PuiseuxEuler.univSubTerm, rcfUnivTerms, Term.realize] at hs ⊢
      have harg : (fun i : Fin 2 => (![Term.var (.inr 0), Term.var (.inr 1)] :
          Fin 2 → rcfUnivLanguage.Term (Empty ⊕ Fin 2)) i |>.realize (Sum.elim (default : Empty → A) ![x, y])) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [harg]; exact hs
    have hxy := h ![x, y] ⟨hx, hy⟩
    rwa [hsub] at hxy
  have hMulP : ∀ x y : A, x ∈ P → y ∈ P → x * y ∈ P := by
    intro x y hx hy
    have h := hMem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
      PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, Term.realize_var, Sum.elim_inr] at h
    have hmul : (PuiseuxEuler.univMulTerm (.var (.inr 0)) (.var (.inr 1))).realize
        (Sum.elim (default : Empty → A) ![x, y]) = x * y := by
      have hm := hF.mul ![x, y]; simp only [PuiseuxEuler.univMulTerm, rcfUnivTerms, Term.realize] at hm ⊢
      have harg : (fun i : Fin 2 => (![Term.var (.inr 0), Term.var (.inr 1)] :
          Fin 2 → rcfUnivLanguage.Term (Empty ⊕ Fin 2)) i |>.realize (Sum.elim (default : Empty → A) ![x, y])) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [harg]; exact hm
    have hxy := h ![x, y] ⟨hx, hy⟩
    rwa [hmul] at hxy
  have hValP : ∀ x : A, x ∈ P ∨ x⁻¹ ∈ P := by
    intro x
    have h := hMem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_sup,
      PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, Term.realize_var, Sum.elim_inr] at h
    have hinv : (PuiseuxEuler.univInvTerm (.var (.inr 0))).realize
        (Sum.elim (default : Empty → A) ![x]) = x⁻¹ := by
      have hi := hF.inv ![x]; simp only [PuiseuxEuler.univInvTerm, rcfUnivTerms, Term.realize] at hi ⊢
      have harg : (fun i : Fin 1 => (![Term.var (.inr 0)] :
          Fin 1 → rcfUnivLanguage.Term (Empty ⊕ Fin 1)) i |>.realize (Sum.elim (default : Empty → A) ![x])) = ![x] := by
        funext i; fin_cases i; rfl
      rw [harg]; exact hi
    have hx := h ![x]
    rwa [hinv] at hx
  let O : ValuationSubring A :=
    { carrier := P
      zero_mem' := h0P
      one_mem' := h1P
      neg_mem' := fun hx => by simpa only [zero_sub] using hSubP 0 _ h0P hx
      add_mem' := fun hx hy => by
        have hny := by simpa only [zero_sub] using hSubP 0 _ h0P hy
        simpa only [sub_neg_eq_add] using hSubP _ _ hx hny
      mul_mem' := fun hx hy => hMulP _ _ hx hy
      mem_or_inv_mem' := hValP }
  have hConvO : IsOrderConvex O := by
    constructor
    intro x hx z hz y ⟨hxy, hyz⟩
    have h := hMem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
      PuiseuxEuler.realize_convMemForm, LHom.realize_onFormula, PuiseuxEuler.realize_univLeForm hF,
      Term.realize_var, Sum.elim_inr] at h
    exact h ![x, y, z] ⟨⟨⟨hx, hz⟩, hxy⟩, hyz⟩
  have hProperO : O.valuation.IsNontrivial := by
    rw [realize_properValuationSentence] at hProperSent
    obtain ⟨a, ha⟩ := hProperSent
    have haO : a ∉ O := by
      intro hmem
      apply ha
      have heq : (fun _ : Fin 1 => a) = ![a] := by funext i; fin_cases i; rfl
      rw [heq]; exact hmem
    have ha0 : a ≠ 0 := fun h0 => haO (h0 ▸ O.zero_mem)
    have hainv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left haO
    rw [Valuation.isNontrivial_iff_exists_lt_one]
    refine ⟨a⁻¹, inv_ne_zero ha0, lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hainv) ?_⟩
    intro heq
    have h1 : O.valuation a = 1 := by
      rw [← inv_inv a, map_inv₀, heq, inv_one]
    exact haO ((O.valuation_le_one_iff a).mp h1.le)
  have hStructEq : V = convexStructure O rcfUnivLanguage := by
    ext n f x
    · cases f with
      | inl f => rfl
      | inr f => exact f.elim
    · cases f with
      | inl r => rfl
      | inr r =>
        cases r
        have hx : x = ![x 0] := by funext i; fin_cases i; rfl
        rw [convexStructure_mem]
        change Structure.RelMap (L := convexLanguage rcfUnivLanguage) (.inr RingPredicate.mem) x ↔
          Structure.RelMap (L := convexLanguage rcfUnivLanguage) (.inr RingPredicate.mem) ![x 0]
        rw [← hx]
  have hTConv : letI := Preorder.topology A; IsTConvex rcfUnivLanguage O := by
    letI := Preorder.topology A
    refine ⟨hConvO, fun φ f hf hcont x hx => ?_⟩
    -- Translate `φ` to `orderedFieldLanguage`, transfer totality & continuity to `ℝ`, use QE
    let φ₀ : orderedFieldLanguage.Formula (Option (Fin 1)) := PuiseuxEuler.translateFormula φ
    have hφ₀_def : DefinesTotalFunction φ₀ f := by
      intro a
      rw [PuiseuxEuler.realize_translateFormula hA_rcfUniv]
      exact hf a
    have hcont_pi : Continuous f := by
      have heq : f = (fun y : A => f (fun _ => y)) ∘ (fun v : Fin 1 → A => v 0) := by
        funext v; congr 1; funext i; fin_cases i; rfl
      rw [heq]
      exact hcont.comp (continuous_apply 0)
    have htotA : A ⊨ OrderedPuiseux.totalFunctionSentence φ₀ := by
      rw [OrderedPuiseux.realize_totalFunctionSentence]
      intro u
      exact ⟨f u, (hφ₀_def _).mpr rfl, fun z hz => ((hφ₀_def _).mp hz).symm⟩
    have hcontA : A ⊨ OrderedPuiseux.epsDeltaContinuousSentence φ₀ :=
      (OrderedPuiseux.realize_epsDeltaContinuousSentence hF0 φ₀ f hφ₀_def).mpr
        (OrderedPuiseux.epsDelta_of_continuous f hcont_pi)
    have htotR : (letI := standardStructure ℝ; ℝ ⊨ OrderedPuiseux.totalFunctionSentence φ₀) :=
      (PuiseuxEuler.realize_sentence_iff_real hQE hA_rcf _).mp htotA
    have hcontR : (letI := standardStructure ℝ; ℝ ⊨ OrderedPuiseux.epsDeltaContinuousSentence φ₀) :=
      (PuiseuxEuler.realize_sentence_iff_real hQE hA_rcf _).mp hcontA
    have hR_rcfUniv : (letI := real_isRealClosed; letI := rcfUnivStandardStructure ℝ; ℝ ⊨ rcfUnivTheory) :=
      letI := real_isRealClosed
      models_rcfUnivTheory_of_isRealClosed ℝ
    -- Build the corresponding total continuous unary function `f₀` on `ℝ`
    have htotR' : ∀ u : Fin 1 → ℝ, ∃ y : ℝ,
        (letI := standardStructure ℝ; φ₀.Realize (Option.elim' y u)) ∧
        ∀ z : ℝ, (letI := standardStructure ℝ; φ₀.Realize (Option.elim' z u)) → z = y := by
      letI := standardStructure ℝ
      rw [OrderedPuiseux.realize_totalFunctionSentence] at htotR
      exact htotR
    let f₀ : (Fin 1 → ℝ) → ℝ := fun u => Classical.choose (htotR' u)
    have hf₀_0 : (letI := standardStructure ℝ; DefinesTotalFunction φ₀ f₀) := by
      letI := standardStructure ℝ
      intro a
      have ha : a = Option.elim' (a none) (a ∘ some) := by funext i; cases i <;> rfl
      have hspec := Classical.choose_spec (htotR' (a ∘ some))
      constructor
      · intro hφ; rw [ha] at hφ; exact (hspec.2 (a none) hφ).symm
      · intro heq; rw [ha, ← heq]; exact hspec.1
    have hf₀_univ : (letI := real_isRealClosed; letI := rcfUnivStandardStructure ℝ;
        DefinesTotalFunction φ f₀) := by
      letI := real_isRealClosed
      letI := rcfUnivStandardStructure ℝ
      intro a
      have htr := PuiseuxEuler.realize_translateFormula (K := ℝ) hR_rcfUniv φ a
      rw [PuiseuxEuler.reduct_rcfUnivStandardStructure_eq ℝ] at htr
      exact htr.symm.trans (hf₀_0 a)
    have hf₀_cont : Continuous (fun r : ℝ => f₀ (fun _ => r)) := by
      letI := standardStructure ℝ
      have hcont_f₀ : Continuous f₀ :=
        OrderedPuiseux.continuous_real_of_epsDelta f₀
          ((OrderedPuiseux.realize_epsDeltaContinuousSentence (interprets_standardStructure ℝ)
            φ₀ f₀ hf₀_0).mp hcontR)
      exact hcont_f₀.comp (continuous_pi fun _ => continuous_id)
    -- Apply QE for `rcfUnivTheory` to find QF `ψ` equivalent to `φ`
    let idxEquiv : Option (Fin 1) ≃ Fin 2 :=
      { toFun := Option.elim' 1 (fun _ => 0)
        invFun := fun i => if i = 0 then some 0 else none
        left_inv := fun o => by cases o with | none => rfl | some i => fin_cases i; rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    obtain ⟨ψ₂, hψ₂_qf, hψ₂_equiv⟩ :=
      rcfUnivTheory_eliminatesQuantifiers hQE 2 (φ.relabel idxEquiv)
    let ψ : rcfUnivLanguage.Formula (Option (Fin 1)) := ψ₂.relabel idxEquiv.symm
    have hψ_qf : ψ.IsQF := hψ₂_qf.relabel _
    have hR_iff : (letI := real_isRealClosed; letI := rcfUnivStandardStructure ℝ;
        ∀ v : Option (Fin 1) → ℝ, φ.Realize v ↔ ψ.Realize v) := by
      letI := real_isRealClosed
      letI := rcfUnivStandardStructure ℝ
      haveI : ℝ ⊨ rcfUnivTheory := hR_rcfUniv
      intro v
      have h := realizes_iff_of_entails hψ₂_equiv (v ∘ idxEquiv.symm)
      rw [Formula.realize_relabel] at h
      have hcomp : (v ∘ idxEquiv.symm) ∘ idxEquiv = v := by funext u; simp
      rw [hcomp] at h
      simpa only [ψ, Formula.realize_relabel] using h
    -- Transfer `φ ↔ ψ` from `ℝ` to `A` via `formulaEquivSentence`
    let ψ₀ : orderedFieldLanguage.Formula (Option (Fin 1)) := PuiseuxEuler.translateFormula ψ
    have heqR : (letI := standardStructure ℝ; ℝ ⊨ PuiseuxEuler.formulaEquivSentence φ₀ ψ₀) := by
      letI := real_isRealClosed
      letI := rcfUnivStandardStructure ℝ
      have h1_all (v : Option (Fin 1) → ℝ) :
          (letI := standardStructure ℝ; φ₀.Realize v) ↔ φ.Realize v := by
        have htr := PuiseuxEuler.realize_translateFormula (K := ℝ) hR_rcfUniv φ v
        rwa [PuiseuxEuler.reduct_rcfUnivStandardStructure_eq ℝ] at htr
      have h2_all (v : Option (Fin 1) → ℝ) :
          (letI := standardStructure ℝ; ψ₀.Realize v) ↔ ψ.Realize v := by
        have htr := PuiseuxEuler.realize_translateFormula (K := ℝ) hR_rcfUniv ψ v
        rwa [PuiseuxEuler.reduct_rcfUnivStandardStructure_eq ℝ] at htr
      letI := standardStructure ℝ
      rw [PuiseuxEuler.realize_formulaEquivSentence]
      intro v
      exact (h1_all v).trans ((hR_iff v).trans (h2_all v).symm)
    have heqA : A ⊨ PuiseuxEuler.formulaEquivSentence φ₀ ψ₀ :=
      (PuiseuxEuler.realize_sentence_iff_real hQE hA_rcf _).mpr heqR
    rw [PuiseuxEuler.realize_formulaEquivSentence] at heqA
    have hA_iff : ∀ v : Option (Fin 1) → A, φ.Realize v ↔ ψ.Realize v := by
      intro v
      have h1 := PuiseuxEuler.realize_translateFormula hA_rcfUniv φ v
      have h2 := PuiseuxEuler.realize_translateFormula hA_rcfUniv ψ v
      exact h1.symm.trans ((heqA v).trans h2)
    -- Apply `tConvexClosedSentence ψ ∈ rcfUnivConvexUniversalTheory`
    have hClosed : A ⊨ PuiseuxEuler.tConvexClosedSentence ψ :=
      hUniv.realize_of_mem _ (Or.inr ⟨φ, ψ, ⟨f₀, hf₀_univ, hf₀_cont⟩, hψ_qf, hR_iff, rfl⟩)
    rw [PuiseuxEuler.realize_tConvexClosedSentence] at hClosed
    have hφ_xy : φ.Realize (Option.elim' (f (fun _ => x)) (fun _ => x)) :=
      (hf (Option.elim' (f (fun _ => x)) (fun _ => x))).mpr rfl
    exact hClosed x (f (fun _ => x)) hx ((hA_iff _).mp hφ_xy)
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, hA_rcfUniv, hF, O,
    hProperO, hTConv, hStructEq⟩⟩

/-- Every proper `T`-convex pair for `rcfUnivTheory` (in any universe) models `rcfUnivConvexTheory`
(discharging `pairModels` in `generalized-Euler` from `hQE` alone). -/
theorem rcfUnivConvexTheory_pairModels (hQE : EliminatesQuantifiers rcfTheory)
    (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [rcfUnivLanguage.Structure A]
    (O : ValuationSubring A) (hF : InterpretsOrderedFieldTerms (A := A) rcfUnivTerms)
    (hA : A ⊨ rcfUnivTheory)
    (hTConv : letI := Preorder.topology A; IsTConvex rcfUnivLanguage O)
    (hProper : O.valuation.IsNontrivial) :
    letI := convexStructure O rcfUnivLanguage
    A ⊨ rcfUnivConvexTheory := by
  letI : (convexLanguage rcfUnivLanguage).Structure A := convexStructure O rcfUnivLanguage
  haveI : PuiseuxEuler.convInl.IsExpansionOn A := convexStructure_expansion O
  letI : orderedFieldLanguage.Structure A := orderedFieldToRcfUniv.reduct A
  haveI : orderedFieldToRcfUniv.IsExpansionOn A := orderedFieldToRcfUniv.isExpansionOn_reduct A
  have hF0 : InterpretsOrderedFieldTerms (A := A) terms :=
    PuiseuxEuler.interprets_terms_of_rcfUniv hF
  have hA_rcf : A ⊨ rcfTheory := PuiseuxEuler.reduct_models_rcfTheory hA
  have hR_rcfUniv : (letI := real_isRealClosed; letI := rcfUnivStandardStructure ℝ; ℝ ⊨ rcfUnivTheory) :=
    letI := real_isRealClosed
    models_rcfUnivTheory_of_isRealClosed ℝ
  refine ⟨fun s hs => ?_⟩
  rcases Set.mem_insert_iff.mp hs with rfl | hs
  · -- `properValuationSentence`
    rw [realize_properValuationSentence]
    obtain ⟨x, hx0, hxlt⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp hProper
    refine ⟨x⁻¹, fun hmem => ?_⟩
    have hO : x⁻¹ ∈ O := (convexStructure_mem O (fun _ => x⁻¹)).mp hmem
    have hle : O.valuation x⁻¹ ≤ 1 := (O.valuation_le_one_iff _).mpr hO
    rw [map_inv₀] at hle
    exact (not_le_of_gt hxlt)
      ((inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hx0))).mp hle)
  · rcases hs with (⟨φ, hφ, rfl⟩ | hval) | ⟨φ, ψ, ⟨f₀, hf₀, hcont₀⟩, _, hR_iff, rfl⟩
    · -- `rcfUnivTheory`
      exact (PuiseuxEuler.convInl.realize_onSentence A φ).mpr (hA.realize_of_mem φ hφ)
    · -- `convexValRingAxioms`
      have hmem_iff (x : A) :
          Structure.RelMap (L := convexLanguage rcfUnivLanguage) (.inr RingPredicate.mem) ![x] ↔
            x ∈ O :=
        convexStructure_mem O ![x]
      rcases hval with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Sentence.Realize, PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, hmem_iff]
        have hz : (PuiseuxEuler.univZeroTerm (α := Empty)).realize (default : Empty → A) = 0 := by
          have h1 := hF.zero; simp only [PuiseuxEuler.univZeroTerm, rcfUnivTerms, Term.realize] at h1 ⊢
          convert h1 using 1; congr 1; funext i; exact i.elim0
        rw [hz]; exact O.zero_mem
      · rw [Sentence.Realize, PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, hmem_iff]
        have ho : (PuiseuxEuler.univOneTerm (α := Empty)).realize (default : Empty → A) = 1 := by
          have h1 := hF.one; simp only [PuiseuxEuler.univOneTerm, rcfUnivTerms, Term.realize] at h1 ⊢
          convert h1 using 1; congr 1; funext i; exact i.elim0
        rw [ho]; exact O.one_mem
      · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
          PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, hmem_iff,
          Term.realize_var, Sum.elim_inr]
        intro w ⟨hw0, hw1⟩
        have hsub : (PuiseuxEuler.univSubTerm (.var (.inr 0)) (.var (.inr 1))).realize
            (Sum.elim (default : Empty → A) w) = w 0 - w 1 := by
          have hs := hF.sub w; simp only [PuiseuxEuler.univSubTerm, rcfUnivTerms, Term.realize] at hs ⊢
          have harg : (fun i : Fin 2 => (![Term.var (.inr 0), Term.var (.inr 1)] :
              Fin 2 → rcfUnivLanguage.Term (Empty ⊕ Fin 2)) i |>.realize (Sum.elim (default : Empty → A) w)) = w := by
            funext i; fin_cases i <;> rfl
          rw [harg]; exact hs
        rw [hsub]; exact O.sub_mem hw0 hw1
      · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
          PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, hmem_iff,
          Term.realize_var, Sum.elim_inr]
        intro w ⟨hw0, hw1⟩
        have hmul : (PuiseuxEuler.univMulTerm (.var (.inr 0)) (.var (.inr 1))).realize
            (Sum.elim (default : Empty → A) w) = w 0 * w 1 := by
          have hm := hF.mul w; simp only [PuiseuxEuler.univMulTerm, rcfUnivTerms, Term.realize] at hm ⊢
          have harg : (fun i : Fin 2 => (![Term.var (.inr 0), Term.var (.inr 1)] :
              Fin 2 → rcfUnivLanguage.Term (Empty ⊕ Fin 2)) i |>.realize (Sum.elim (default : Empty → A) w)) = w := by
            funext i; fin_cases i <;> rfl
          rw [harg]; exact hm
        rw [hmul]; exact mul_mem hw0 hw1
      · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_sup,
          PuiseuxEuler.realize_convMemForm, LHom.realize_onTerm, hmem_iff,
          Term.realize_var, Sum.elim_inr]
        intro w
        have hinv : (PuiseuxEuler.univInvTerm (.var (.inr 0))).realize
            (Sum.elim (default : Empty → A) w) = (w 0)⁻¹ := by
          have hi := hF.inv w; simp only [PuiseuxEuler.univInvTerm, rcfUnivTerms, Term.realize] at hi ⊢
          have harg : (fun i : Fin 1 => (![Term.var (.inr 0)] :
              Fin 1 → rcfUnivLanguage.Term (Empty ⊕ Fin 1)) i |>.realize (Sum.elim (default : Empty → A) w)) = w := by
            funext i; fin_cases i; rfl
          rw [harg]; exact hi
        rw [hinv]; exact O.mem_or_inv_mem (w 0)
      · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
          PuiseuxEuler.realize_convMemForm, LHom.realize_onFormula, PuiseuxEuler.realize_univLeForm hF,
          hmem_iff, Term.realize_var, Sum.elim_inr]
        intro w ⟨⟨⟨hw0, hw2⟩, h01⟩, h12⟩
        letI := Preorder.topology A
        exact hTConv.isOrderConvex.out hw0 hw2 ⟨h01, h12⟩
    · -- `tConvexClosedSentence ψ`
      have hreduct : PuiseuxEuler.convInl.reduct A = ‹rcfUnivLanguage.Structure A› := by
        ext n f x <;> rfl
      rw [PuiseuxEuler.realize_tConvexClosedSentence, hreduct]
      intro x y hx hψ
      have hxO : x ∈ O := (convexStructure_mem O ![x]).mp hx
      -- Transfer totality, ε-δ continuity, and `φ ↔ ψ` from `ℝ` to `A`
      let φ₀ : orderedFieldLanguage.Formula (Option (Fin 1)) := PuiseuxEuler.translateFormula φ
      let ψ₀ : orderedFieldLanguage.Formula (Option (Fin 1)) := PuiseuxEuler.translateFormula ψ
      have hf₀_0 : (letI := standardStructure ℝ; DefinesTotalFunction φ₀ f₀) := by
        letI := real_isRealClosed
        letI := rcfUnivStandardStructure ℝ
        intro a
        have htr := PuiseuxEuler.realize_translateFormula (K := ℝ) hR_rcfUniv φ a
        rw [PuiseuxEuler.reduct_rcfUnivStandardStructure_eq ℝ] at htr
        exact htr.trans (hf₀ a)
      have htotR : (letI := standardStructure ℝ; ℝ ⊨ OrderedPuiseux.totalFunctionSentence φ₀) := by
        letI := standardStructure ℝ
        rw [OrderedPuiseux.realize_totalFunctionSentence]
        intro u
        exact ⟨f₀ u, (hf₀_0 _).mpr rfl, fun z hz => ((hf₀_0 _).mp hz).symm⟩
      have hepsR : ∀ (u : Fin 1 → ℝ) (ε : ℝ), 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin 1 → ℝ, (∀ i, |w i - u i| < δ) → |f₀ w - f₀ u| < ε := by
        intro u ε hε
        obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.mp hcont₀ (u 0) ε hε
        refine ⟨δ, hδ, fun w hw => ?_⟩
        have hu : u = fun _ => u 0 := by funext i; fin_cases i; rfl
        have hw' : w = fun _ => w 0 := by funext i; fin_cases i; rfl
        rw [hu, hw']
        simpa only [Real.dist_eq] using hδf (w 0) (by simpa only [Real.dist_eq] using hw 0)
      have hcontR : (letI := standardStructure ℝ; ℝ ⊨ OrderedPuiseux.epsDeltaContinuousSentence φ₀) := by
        letI := standardStructure ℝ
        exact (OrderedPuiseux.realize_epsDeltaContinuousSentence (interprets_standardStructure ℝ)
          φ₀ f₀ hf₀_0).mpr hepsR
      have heqR : (letI := standardStructure ℝ; ℝ ⊨ PuiseuxEuler.formulaEquivSentence φ₀ ψ₀) := by
        letI := real_isRealClosed
        letI := rcfUnivStandardStructure ℝ
        have h1_all (v : Option (Fin 1) → ℝ) :
            (letI := standardStructure ℝ; φ₀.Realize v) ↔ φ.Realize v := by
          have htr := PuiseuxEuler.realize_translateFormula (K := ℝ) hR_rcfUniv φ v
          rwa [PuiseuxEuler.reduct_rcfUnivStandardStructure_eq ℝ] at htr
        have h2_all (v : Option (Fin 1) → ℝ) :
            (letI := standardStructure ℝ; ψ₀.Realize v) ↔ ψ.Realize v := by
          have htr := PuiseuxEuler.realize_translateFormula (K := ℝ) hR_rcfUniv ψ v
          rwa [PuiseuxEuler.reduct_rcfUnivStandardStructure_eq ℝ] at htr
        letI := standardStructure ℝ
        rw [PuiseuxEuler.realize_formulaEquivSentence]
        intro v
        exact (h1_all v).trans ((hR_iff v).trans (h2_all v).symm)
      have htotA : A ⊨ OrderedPuiseux.totalFunctionSentence φ₀ :=
        (PuiseuxEuler.realize_sentence_iff_real hQE hA_rcf _).mpr htotR
      have hcontA : A ⊨ OrderedPuiseux.epsDeltaContinuousSentence φ₀ :=
        (PuiseuxEuler.realize_sentence_iff_real hQE hA_rcf _).mpr hcontR
      have heqA : A ⊨ PuiseuxEuler.formulaEquivSentence φ₀ ψ₀ :=
        (PuiseuxEuler.realize_sentence_iff_real hQE hA_rcf _).mpr heqR
      rw [OrderedPuiseux.realize_totalFunctionSentence] at htotA
      let f : (Fin 1 → A) → A := fun u => Classical.choose (htotA u)
      have hf_0 : DefinesTotalFunction φ₀ f := by
        intro a
        have ha : a = Option.elim' (a none) (a ∘ some) := by funext i; cases i <;> rfl
        have hspec := Classical.choose_spec (htotA (a ∘ some))
        constructor
        · intro hφ; rw [ha] at hφ; exact (hspec.2 (a none) hφ).symm
        · intro heq; rw [ha, ← heq]; exact hspec.1
      have hf_univ : DefinesTotalFunction φ f := by
        intro a
        exact (PuiseuxEuler.realize_translateFormula hA φ a).symm.trans (hf_0 a)
      have hepsA := (OrderedPuiseux.realize_epsDeltaContinuousSentence hF0 φ₀ f hf_0).mp hcontA
      have hf_cont : letI := Preorder.topology A; Continuous (fun a : A => f (fun _ => a)) :=
        PuiseuxEuler.continuous_of_epsDelta (fun a => f (fun _ => a)) (fun a ε hε => by
          obtain ⟨δ, hδ, hδf⟩ := hepsA (fun _ => a) ε hε
          exact ⟨δ, hδ, fun b hb => hδf (fun _ => b) (fun _ => hb)⟩)
      rw [PuiseuxEuler.realize_formulaEquivSentence] at heqA
      have hφ_xy : φ.Realize (Option.elim' y (fun _ => x)) := by
        have h1 := PuiseuxEuler.realize_translateFormula hA φ (Option.elim' y (fun _ => x))
        have h2 := PuiseuxEuler.realize_translateFormula hA ψ (Option.elim' y (fun _ => x))
        exact h1.mp ((heqA _).mpr (h2.mpr hψ))
      have hy_eq : f (fun _ => x) = y := (hf_univ (Option.elim' y (fun _ => x))).mp hφ_xy
      rw [convexStructure_mem, ← hy_eq]
      exact hTConv.2 φ f hf_univ hf_cont x hxO

/-! ### Part 3: `(puR, O)` in `rcfUnivLanguage`, full concrete base, and generalized-Euler's headline theorem -/

namespace PuiseuxEuler

/-- `Residue realPuiseuxValuationRing` is a strictly ordered ring under `residueLinearOrder`. -/
theorem realPuiseuxResidueStrictOrderedRing :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    IsStrictOrderedRing (Residue realPuiseuxValuationRing) :=
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  @IsOrderedRing.toIsStrictOrderedRing (Residue realPuiseuxValuationRing) _ _
    (residue_isOrderedRing realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex) _ _

/-- `Residue realPuiseuxValuationRing` is a real closed ordered field. -/
theorem realPuiseuxResidueIsRealClosed :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    IsRealClosed (Residue realPuiseuxValuationRing) :=
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := realPuiseuxResidueStrictOrderedRing
  letI := standardStructure (Residue realPuiseuxValuationRing)
  isRealClosed_of_models_rcfTheory (Residue realPuiseuxValuationRing)
    (interprets_standardStructure _) realPuiseuxResidue_models_rcfTheory

/-- The standard `rcfUnivLanguage`-structure on `Residue realPuiseuxValuationRing`. -/
@[instance_reducible]
def realPuiseuxResidueUnivStructure :
    rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := realPuiseuxResidueStrictOrderedRing
  letI := realPuiseuxResidueIsRealClosed
  rcfUnivStandardStructure (Residue realPuiseuxValuationRing)

theorem realPuiseuxResidue_models_rcfUnivTheory :
    letI := realPuiseuxResidueUnivStructure
    Residue realPuiseuxValuationRing ⊨ rcfUnivTheory :=
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := realPuiseuxResidueStrictOrderedRing
  letI := realPuiseuxResidueIsRealClosed
  models_rcfUnivTheory_of_isRealClosed (Residue realPuiseuxValuationRing)

/-- **(Ax. 7)** for `(RealPuiseux, O)` in the universal definitional extension `rcfUnivLanguage`. -/
theorem realPuiseux_isTConvex_rcfUniv (hQE : EliminatesQuantifiers rcfTheory) :
    letI := rcfUnivStandardStructure RealPuiseux
    letI := Preorder.topology RealPuiseux
    IsTConvex rcfUnivLanguage realPuiseuxValuationRing := by
  letI := rcfUnivStandardStructure RealPuiseux
  letI := Preorder.topology RealPuiseux
  have hMod : RealPuiseux ⊨ rcfUnivTheory := models_rcfUnivTheory_of_isRealClosed RealPuiseux
  refine ⟨realPuiseuxValuationRing_isOrderConvex, fun φ f hf hcont x hx => ?_⟩
  have hf₀ : (letI := standardStructure RealPuiseux; DefinesTotalFunction (translateFormula φ) f) := by
    intro a
    have htr := realize_translateFormula hMod φ a
    rw [reduct_rcfUnivStandardStructure_eq RealPuiseux] at htr
    exact htr.trans (hf a)
  exact (realPuiseux_isTConvex hQE).2 (translateFormula φ) f hf₀ hcont x hx

/-- **(Ax. 8)** for `(RealPuiseux, O)` in the universal definitional extension `rcfUnivLanguage`. -/
theorem realPuiseux_matchesContinuousFunctions_rcfUniv (hQE : EliminatesQuantifiers rcfTheory) :
    letI := rcfUnivStandardStructure RealPuiseux
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := realPuiseuxResidueUnivStructure
    letI := Preorder.topology RealPuiseux
    letI := Preorder.topology (Residue realPuiseuxValuationRing)
    MatchesContinuousFunctions rcfUnivLanguage realPuiseuxValuationRing := by
  letI := rcfUnivStandardStructure RealPuiseux
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := realPuiseuxResidueStrictOrderedRing
  letI := realPuiseuxResidueIsRealClosed
  letI := realPuiseuxResidueUnivStructure
  letI := Preorder.topology RealPuiseux
  letI := Preorder.topology (Residue realPuiseuxValuationRing)
  have hModP : RealPuiseux ⊨ rcfUnivTheory := models_rcfUnivTheory_of_isRealClosed RealPuiseux
  have hModK : Residue realPuiseuxValuationRing ⊨ rcfUnivTheory :=
    realPuiseuxResidue_models_rcfUnivTheory
  intro n φ f hf hcont
  have hf₀ : (letI := standardStructure RealPuiseux; DefinesTotalFunction (translateFormula φ) f) := by
    intro a
    have htr := realize_translateFormula hModP φ a
    rw [reduct_rcfUnivStandardStructure_eq RealPuiseux] at htr
    exact htr.trans (hf a)
  obtain ⟨g, hg₀, hg_cont, hres⟩ :=
    realPuiseux_matchesContinuousFunctions hQE n (translateFormula φ) f hf₀ hcont
  refine ⟨g, fun a => ?_, hg_cont, hres⟩
  have htr := realize_translateFormula hModK φ a
  rw [show orderedFieldToRcfUniv.reduct (Residue realPuiseuxValuationRing) =
      standardStructure (Residue realPuiseuxValuationRing) from
    reduct_rcfUnivStandardStructure_eq (Residue realPuiseuxValuationRing)] at htr
  exact htr.symm.trans (hg₀ a)

/-- Named rational field powers on `RealPuiseux` in `rcfUnivLanguage`. -/
def realPuiseuxUnivNamedFieldPowers :
    letI := rcfUnivStandardStructure RealPuiseux
    NamedFieldPowers RealPuiseux rcfUnivRationalPowerGraph :=
  letI := rcfUnivStandardStructure RealPuiseux
  { pow := OrderedPuiseux.rcfRatPow RealPuiseux
    defines := fun q v => by
      letI := standardStructure RealPuiseux
      haveI : orderedFieldToRcfUniv.IsExpansionOn RealPuiseux :=
        rcfUnivStandardStructure_isExpansion RealPuiseux
      rw [rcfUnivRationalPowerGraph, LHom.realize_onFormula]
      exact realPuiseuxNamedFieldPowers.defines q v
    zero := OrderedPuiseux.rcfRatPow_zero
    one := OrderedPuiseux.rcfRatPow_one
    add := OrderedPuiseux.rcfRatPow_add
    mul := OrderedPuiseux.rcfRatPow_mul }

end PuiseuxEuler

/-- The canonical two-sorted `L_T^RV`-structure on `(ℝ⟨⟨t⟩⟩, RV₀(ℝ⟨⟨t⟩⟩))` in the universal
definitional extension `rcfUnivLanguage` of `RCF`.

Formalizes §4.1 and Example 4.2. -/
def realPuiseuxUnivTCVFStructure :
    SortedStructure rcfUnivLanguage ℚ (CanonicalSort realPuiseuxValuationRing) :=
  letI := rcfUnivStandardStructure RealPuiseux
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := PuiseuxEuler.realPuiseuxResidueUnivStructure
  canonicalStructure realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow

/-- **Example 4.2** (in the universal definitional extension `rcfUnivTheory`): `(ℝ⟨⟨t⟩⟩, O)` with
`realPuiseuxUnivTCVFStructure` satisfies all axioms (Ax. 1)–(Ax. 10) of
`GeneralizedEuler.Section2.TCVFAxioms` under the single Tarski–Seidenberg hypothesis
`hQE : EliminatesQuantifiers rcfTheory`.

Formalizes Example 4.2. -/
theorem realPuiseux_tcvfAxioms_rcfUniv (hQE : EliminatesQuantifiers rcfTheory) :
    letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : rcfUnivLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
      rcfUnivStandardStructure RealPuiseux
    letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) := realPuiseuxRV0LinearOrder
    TCVFAxioms rcfUnivTheory rcfUnivTerms rcfUnivRationalPowerGraph
      realPuiseuxUnivTCVFStructure realPuiseuxValuationRing := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : IsStrictOrderedRing (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueStrictOrderedRing
  letI : IsRealClosed (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueIsRealClosed
  letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueUnivStructure
  letI : LinearOrder RealPuiseuxRV0 := realPuiseuxRV0LinearOrder
  letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
  letI : TopologicalSpace (Residue realPuiseuxValuationRing) :=
    Preorder.topology (Residue realPuiseuxValuationRing)
  have hBase := realPuiseux_tcvfAxioms hQE
  have hO := realPuiseuxValuationRing_isOrderConvex
  let ι : Residue realPuiseuxValuationRing ↪ RealPuiseuxRV0 :=
    ⟨residueRV realPuiseuxValuationRing, residueRV_injective realPuiseuxValuationRing⟩
  have hunitIff (t : RealPuiseuxRV0) :
      unsignedValue realPuiseuxValuationRing t = 1 ↔ t ∈ Set.range ι ∧ t ≠ 0 := by
    change unsignedValue realPuiseuxValuationRing t = 1 ↔
      t ∈ Set.range (residueRV realPuiseuxValuationRing) ∧ t ≠ 0
    rw [range_residueRV]
    constructor
    · intro ht
      refine ⟨Or.inr ht, fun h0 => ?_⟩
      rw [h0, map_zero] at ht
      exact zero_ne_one ht
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
  have hred (x : realPuiseuxValuationRing) (hx : IsLocalRing.residue realPuiseuxValuationRing x ≠ 0) :
      ι (IsLocalRing.residue realPuiseuxValuationRing x) =
        realPuiseuxUnivTCVFStructure.rvMap (x : RealPuiseux) :=
    (residueRV_residue_of_ne_zero realPuiseuxValuationRing x hx).trans
      (canonicalStructure_rvMap realPuiseuxValuationRing hO realPuiseuxRVPow x).symm
  have hleIff (r s : Residue realPuiseuxValuationRing) :
      Structure.RelMap (L := rcfUnivLanguage) rcfUnivTerms.le ![r, s] ↔ ι r ≤ ι s :=
    (residueRV_strictMono realPuiseuxValuationRing hO).le_iff_le.symm
  have hpowRes (e : ℚ) (r s : Residue realPuiseuxValuationRing) (hr : 0 < ι r)
      (hrs : (rcfUnivRationalPowerGraph e).Realize ![r, s]) :
      realPuiseuxRVPow e (ι r) = ι s := by
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    haveI : orderedFieldToRcfUniv.IsExpansionOn (Residue realPuiseuxValuationRing) :=
      rcfUnivStandardStructure_isExpansion (Residue realPuiseuxValuationRing)
    rw [rcfUnivRationalPowerGraph, LHom.realize_onFormula] at hrs
    have hr_pos : 0 < r := by
      have : residueRV realPuiseuxValuationRing 0 < residueRV realPuiseuxValuationRing r := by
        rw [residueRV_zero]; exact hr
      exact (residueRV_strictMono realPuiseuxValuationRing hO).lt_iff_lt.mp this
    have hrR_pos : 0 < realPuiseuxResidueEquiv r := by
      rw [← map_zero realPuiseuxResidueEquiv]
      exact realPuiseuxResidueOrderIso.lt_iff_lt.mpr hr_pos
    have hrsR : letI := standardStructure ℝ
        (rationalPowerGraph e).Realize ![realPuiseuxResidueEquiv r, realPuiseuxResidueEquiv s] := by
      letI := standardStructure ℝ
      have hmap := realPuiseuxResidueLEquiv.toElementaryEmbedding.map_formula (rationalPowerGraph e) ![r, s]
      have hcomp : (realPuiseuxResidueLEquiv : Residue realPuiseuxValuationRing → ℝ) ∘ ![r, s] =
          ![realPuiseuxResidueEquiv r, realPuiseuxResidueEquiv s] := by
        funext i; fin_cases i <;> rfl
      change (rationalPowerGraph e).Realize
        ((realPuiseuxResidueLEquiv : Residue realPuiseuxValuationRing → ℝ) ∘ ![r, s]) ↔ _ at hmap
      rw [hcomp] at hmap
      exact hmap.mpr hrs
    have hsR : realPuiseuxResidueEquiv s = (realPuiseuxResidueEquiv r) ^ (e : ℝ) := by
      letI := standardStructure ℝ
      letI := real_isRealClosed
      have hdef := (OrderedPuiseux.realize_rationalPowerGraph (interprets_standardStructure ℝ) e
        ![realPuiseuxResidueEquiv r, realPuiseuxResidueEquiv s]).mp hrsR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdef
      rw [totalFieldPower_positive (OrderedPuiseux.rcfRatPow ℝ e) ⟨realPuiseuxResidueEquiv r, hrR_pos⟩,
        OrderedPuiseux.rcfRatPow_real] at hdef
      exact hdef.symm
    have hLiftR : realPuiseuxResidueEquiv.symm (realPuiseuxResidueEquiv r) = r :=
      realPuiseuxResidueEquiv.symm_apply_apply r
    have hιr : ι r = rv realPuiseuxValuationRing (realToRealPuiseux (realPuiseuxResidueEquiv r)) := by
      have hres := realPuiseuxResidueEquiv_symm_eq_residue (realPuiseuxResidueEquiv r)
      rw [hLiftR] at hres
      have h1 := residueRV_residue_of_ne_zero realPuiseuxValuationRing
        ⟨realToRealPuiseux (realPuiseuxResidueEquiv r),
          realToRealPuiseux_mem_valuationRing (realPuiseuxResidueEquiv r)⟩
        (hres ▸ hr_pos.ne')
      change residueRV realPuiseuxValuationRing r = _
      simpa only [← hres] using h1
    have hιs : ι s = rv realPuiseuxValuationRing (realToRealPuiseux (realPuiseuxResidueEquiv s)) := by
      have hs_pos : 0 < realPuiseuxResidueEquiv s := by
        rw [hsR]; exact Real.rpow_pos_of_pos hrR_pos _
      have hs0 : s ≠ 0 := by
        intro h0; rw [h0, map_zero] at hs_pos; exact lt_irrefl _ hs_pos
      have hres := realPuiseuxResidueEquiv_symm_eq_residue (realPuiseuxResidueEquiv s)
      rw [realPuiseuxResidueEquiv.symm_apply_apply] at hres
      have h1 := residueRV_residue_of_ne_zero realPuiseuxValuationRing
        ⟨realToRealPuiseux (realPuiseuxResidueEquiv s),
          realToRealPuiseux_mem_valuationRing (realPuiseuxResidueEquiv s)⟩
        (hres ▸ hs0)
      change residueRV realPuiseuxValuationRing s = _
      simpa only [← hres] using h1
    rw [hιr, hιs, hsR]
    let x : PositiveField RealPuiseux :=
      ⟨realToRealPuiseux (realPuiseuxResidueEquiv r),
        by rw [← map_zero realToRealPuiseux]; exact (realToRealPuiseux_lt_iff _ _).mpr hrR_pos⟩
    change realPuiseuxNamedRVPowers.pow e (rv realPuiseuxValuationRing x.val) = _
    rw [realPuiseuxNamedRVPowers.agrees e x]
    have hrcf_eq : (OrderedPuiseux.rcfRatPow RealPuiseux e x : RealPuiseux) =
        realToRealPuiseux ((realPuiseuxResidueEquiv r) ^ (e : ℝ)) := by
      let y : PositiveField RealPuiseux :=
        ⟨realToRealPuiseux ((realPuiseuxResidueEquiv r) ^ (e : ℝ)),
          by rw [← map_zero realToRealPuiseux]
             exact (realToRealPuiseux_lt_iff _ _).mpr (Real.rpow_pos_of_pos hrR_pos _)⟩
      have heq := OrderedPuiseux.rcfRatPow_eq_of_pow_den e x y (by
        change (realToRealPuiseux ((realPuiseuxResidueEquiv r) ^ (e : ℝ))) ^ e.den =
          (realToRealPuiseux (realPuiseuxResidueEquiv r)) ^ e.num
        rw [← map_pow, ← map_zpow₀]
        congr 1
        letI := real_isRealClosed
        have h1 := OrderedPuiseux.rcfRatPow_pow_den e ⟨realPuiseuxResidueEquiv r, hrR_pos⟩
        rwa [OrderedPuiseux.rcfRatPow_real] at h1)
      exact congrArg Subtype.val heq
    rw [hrcf_eq]
  exact
    { funMap_vf := fun _ _ => rfl
      relMap_vf := fun _ _ => Iff.rfl
      funMap_rvZero := fun _ => rfl
      funMap_rvOne := fun _ => rfl
      funMap_rvMul := fun _ _ => rfl
      funMap_rvInv := fun _ => rfl
      relMap_rvLE := fun _ _ => Iff.rfl
      orderedTerms := interprets_rcfUnivStandardStructure RealPuiseux
      fieldModel := models_rcfUnivTheory_of_isRealClosed RealPuiseux
      rv_mul := hBase.rv_mul
      rv_eq_zero := hBase.rv_eq_zero
      rv_surjective := hBase.rv_surjective
      rv_lt := hBase.rv_lt
      unit_one := hBase.unit_one
      unit_mul := hBase.unit_mul
      unit_inv := hBase.unit_inv
      not_unit_zero := hBase.not_unit_zero
      unit_nontrivial := hBase.unit_nontrivial
      unit_convex := hBase.unit_convex
      mem_ring := hBase.mem_ring
      nontrivial := hBase.nontrivial
      tConvex := PuiseuxEuler.realPuiseux_isTConvex_rcfUniv hQE
      residueSort := ⟨PuiseuxEuler.realPuiseuxResidueUnivStructure, ι,
        residueRV_zero realPuiseuxValuationRing, hunitIff, hred,
        PuiseuxEuler.realPuiseuxResidue_models_rcfUnivTheory,
        interprets_rcfUnivStandardStructure (Residue realPuiseuxValuationRing),
        hleIff,
        fun f a r har => by
          change extendResidueOperation realPuiseuxValuationRing (Structure.funMap f)
            (homogeneousArgs a) = residueRV realPuiseuxValuationRing (Structure.funMap f r)
          rw [har]
          exact extendResidueOperation_on_residue realPuiseuxValuationRing _ r,
        fun f a hex => by
          change extendResidueOperation realPuiseuxValuationRing (Structure.funMap f)
            (homogeneousArgs a) = 0
          exact extendResidueOperation_off_residue realPuiseuxValuationRing _ hex,
        PuiseuxEuler.realPuiseux_matchesContinuousFunctions_rcfUniv hQE,
        hpowRes⟩
      power_pos := fun e x y hx hxy => by
        letI := standardStructure RealPuiseux
        haveI : orderedFieldToRcfUniv.IsExpansionOn RealPuiseux :=
          rcfUnivStandardStructure_isExpansion RealPuiseux
        rw [rcfUnivRationalPowerGraph, LHom.realize_onFormula] at hxy
        exact hBase.power_pos e x y hx hxy
      power_nonpos := hBase.power_nonpos
      power_pos_of_pos := hBase.power_pos_of_pos
      power_zero := hBase.power_zero
      power_one := hBase.power_one
      power_mul := hBase.power_mul
      power_add := hBase.power_add
      power_comp := hBase.power_comp
      power_strictMono := hBase.power_strictMono }

/-- The full concrete base substructure of `realPuiseuxUnivTCVFStructure`, allowing every element
of `puR` and `RV₀(puR)` as a parameter.

Formalizes §4.1. -/
def realPuiseuxFullBase : SortedSubstructure realPuiseuxUnivTCVFStructure where
  carrier _ := Set.univ
  closed _ _ _ := Set.mem_univ _

/-- Hypothesis 5.11 (first part): the full concrete base `realPuiseuxFullBase` is VF-generated. -/
theorem realPuiseuxFullBase_isVFGenerated :
    realPuiseuxFullBase.structureOn.IsVFGenerated := by
  rintro ⟨t, _⟩
  obtain ⟨x, hx⟩ := rv_surjective realPuiseuxValuationRing t
  exact ⟨⟨x, Set.mem_univ x⟩, Subtype.ext hx⟩

/-- Hypothesis 5.11 (second part): the full concrete base `realPuiseuxFullBase` contains an RV
element of nontrivial value (neither `0` nor a residue unit). -/
theorem realPuiseuxFullBase_nontrivial :
    ∃ t : realPuiseuxFullBase.carrier .rv,
      t.val ≠ 0 ∧ ¬realPuiseuxUnivTCVFStructure.IsResidueUnit t.val := by
  obtain ⟨x, hx0, hxlt⟩ :=
    (Valuation.isNontrivial_iff_exists_lt_one realPuiseuxValuationRing.valuation).mp
      realPuiseuxValuationRing_nontrivial
  refine ⟨⟨rv realPuiseuxValuationRing x, Set.mem_univ _⟩,
    (rv_eq_zero_iff realPuiseuxValuationRing).not.mpr hx0, ?_⟩
  change ¬unsignedValue realPuiseuxValuationRing (rv realPuiseuxValuationRing x) = 1
  rw [unsignedValue_rv]
  exact hxlt.ne

/-- The same nontriviality witness phrased directly with `unsignedValue ≠ 1` for
`generalized_euler_main_canonical`. -/
theorem realPuiseuxFullBase_nontrivial_unsignedValue :
    ∃ t : realPuiseuxFullBase.carrier .rv,
      t.val ≠ 0 ∧ unsignedValue realPuiseuxValuationRing t.val ≠ 1 :=
  realPuiseuxFullBase_nontrivial

/-- **Example 4.2 and §4.1**: Packages `(RealPuiseux, realPuiseuxValuationRing)` as a
`CanonicalQEModel` for `rcfUnivTheory`, `rcfUnivConvexTheory`, `rcfUnivTerms`, and
`rcfUnivRationalPowerGraph` assuming `hQE : EliminatesQuantifiers rcfTheory`, equipping it with
`rcfUnivStandardStructure RealPuiseux`, `PuiseuxEuler.realPuiseuxResidueUnivStructure`, and the
named field and `RV` rational powers. -/
def realPuiseuxCanonicalQEModel (hQE : EliminatesQuantifiers rcfTheory) :
    CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms rcfUnivRationalPowerGraph
      RealPuiseux where
  field := inferInstance
  order := inferInstance
  orderedRing := inferInstance
  languageStructure := rcfUnivStandardStructure RealPuiseux
  models := models_rcfUnivTheory_of_isRealClosed RealPuiseux
  orderedTerms := interprets_rcfUnivStandardStructure RealPuiseux
  ring := realPuiseuxValuationRing
  convex := realPuiseuxValuationRing_isOrderConvex
  modelsValued :=
    letI := rcfUnivStandardStructure RealPuiseux
    rcfUnivConvexTheory_pairModels hQE RealPuiseux realPuiseuxValuationRing
      (interprets_rcfUnivStandardStructure RealPuiseux)
      (models_rcfUnivTheory_of_isRealClosed RealPuiseux)
      (PuiseuxEuler.realPuiseux_isTConvex_rcfUniv hQE)
      realPuiseuxValuationRing_nontrivial
  residueStructure := PuiseuxEuler.realPuiseuxResidueUnivStructure
  powers := PuiseuxEuler.realPuiseuxUnivNamedFieldPowers
  rvPowers := realPuiseuxNamedRVPowers

theorem realPuiseuxCanonicalQEModel_structureOn (hQE : EliminatesQuantifiers rcfTheory) :
    (realPuiseuxCanonicalQEModel hQE).structureOn = realPuiseuxUnivTCVFStructure := rfl

/-- `realPuiseuxCanonicalQEModel hQE` satisfies `CanonicalQEModel.satisfiesTCVF` using `hQE` and
`generalized-Euler`'s named literature input `residueModel` (van den Dries–Lewenberg, Remark 2.16). -/
theorem realPuiseuxCanonicalQEModel_satisfiesTCVF (hQE : EliminatesQuantifiers rcfTheory)
    (residueModel : ∀ (A : Type 0) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [rcfUnivLanguage.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := A) rcfUnivTerms → A ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex)) :
    (realPuiseuxCanonicalQEModel hQE).satisfiesTCVF := by
  letI := rcfUnivStandardStructure RealPuiseux
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := PuiseuxEuler.realPuiseuxResidueStrictOrderedRing
  letI := PuiseuxEuler.realPuiseuxResidueIsRealClosed
  letI := PuiseuxEuler.realPuiseuxResidueUnivStructure
  letI := Preorder.topology RealPuiseux
  letI := Preorder.topology (Residue realPuiseuxValuationRing)
  change CanonicalTCVFModel realPuiseuxValuationRing rcfUnivTheory
      (OrderedPuiseux.rcfRatPow RealPuiseux) realPuiseuxRVPow ∧
    (∀ x : Fin 2 → Residue realPuiseuxValuationRing,
      Structure.RelMap rcfUnivTerms.le x ↔ x 0 ≤ x 1) ∧
    (letI := PuiseuxEuler.realPuiseuxResidueUnivStructure
     HasResidueSections (L := rcfUnivLanguage) realPuiseuxValuationRing)
  refine ⟨⟨models_rcfUnivTheory_of_isRealClosed RealPuiseux,
      PuiseuxEuler.realPuiseuxResidue_models_rcfUnivTheory,
      realPuiseuxValuationRing_nontrivial,
      PuiseuxEuler.realPuiseux_isTConvex_rcfUniv hQE,
      PuiseuxEuler.realPuiseux_matchesContinuousFunctions_rcfUniv hQE,
      fun e => ⟨realPuiseuxNamedRVPowers.agrees e, realPuiseuxNamedRVPowers.offPositive e⟩⟩,
    fun _ => Iff.rfl, ?_⟩
  obtain ⟨R⟩ := residueModel RealPuiseux realPuiseuxValuationRing
    (PuiseuxEuler.realPuiseux_isTConvex_rcfUniv hQE)
    (interprets_rcfUnivStandardStructure RealPuiseux)
    (models_rcfUnivTheory_of_isRealClosed RealPuiseux)
    realPuiseuxValuationRing_nontrivial
  have hEq : PuiseuxEuler.realPuiseuxResidueUnivStructure = R.structureOn :=
    residueStructure_eq_of_continuousPresentation rcfUnivContinuousPresentation rcfUniv_only
      (interprets_rcfUnivStandardStructure RealPuiseux)
      (models_rcfUnivTheory_of_isRealClosed RealPuiseux)
      realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      PuiseuxEuler.realPuiseuxResidueUnivStructure R.structureOn
      PuiseuxEuler.realPuiseuxResidue_models_rcfUnivTheory R.models
      (fun _ => Iff.rfl) R.order
      (PuiseuxEuler.realPuiseux_matchesContinuousFunctions_rcfUniv hQE) R.matching
  exact hEq ▸ R.sections

/-- **Headline theorem `generalized_euler_main` over `puR`, with all parameters allowed**:
Instantiation of `GeneralizedEuler.Section5.generalized_euler_main` for the two-sorted TCVF-model
`(ℝ⟨⟨t⟩⟩, O)` (`realPuiseuxUnivTCVFStructure`) over the full concrete base `realPuiseuxFullBase`
(all parameters allowed), yielding Theorems 5.40, 5.41, and 5.42 of `generalized-Euler` from the
single Tarski–Seidenberg input `hQE` and `generalized-Euler`'s remaining named literature inputs.

Formalizes §4.1 and Example 4.2.

Note on Lean form:
* Because `generalized_euler_main` requires `[T.IsUniversal]` (impossible in `orderedFieldLanguage`
  alone, see `not_isUniversal_rcfTheory`), we work in the conservative universal definitional
  extension `rcfUnivTheory` in `rcfUnivLanguage`, exactly as prescribed in §4.1.
* The full concrete base `realPuiseuxFullBase` (`carrier _ := Set.univ`, allowing all parameters
  from `puR` and `RV₀(puR)`) satisfies Hypothesis 5.11 unconditionally (`realPuiseuxFullBase_isVFGenerated`
  and `realPuiseuxFullBase_nontrivial`), and `generalized_euler_main` automatically passes to a
  saturated canonical elementary extension `c` of cardinality larger than `puR`.
* The hypotheses `[T.IsUniversal]`, `h : TCVFAxioms`, `gen`, `nontrivial`, `hQE` (for `rcfUnivTheory`),
  `U`, `[U.IsUniversal]`, `axioms`, `hOM`, `presentation`, `pair`, `pairModels`, `powers`,
  `exchange`, `only`, and `hmono` are all discharged here; every remaining parameter is either
  `hQE : EliminatesQuantifiers rcfTheory` or one of `generalized-Euler`'s named literature inputs
  (`hQEv`, `residueModel`, `pullback`, `wilkie`, `tyne`, `geometry'`, `vanDenDries`, `euler'`,
  `mms44`, `mms47`, `mms412`). -/
theorem realPuiseux_generalized_euler_main
    (hQE : EliminatesQuantifiers rcfTheory)
    (hQEv : EliminatesQuantifiers rcfUnivConvexTheory)
    (residueModel : ∀ (A : Type 0) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [rcfUnivLanguage.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := A) rcfUnivTerms → A ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex))
    (pullback : ResidueSectionsOnElementaryPullbacks.{0, 0, 0} rcfUnivTheory)
    (wilkie : OneGeneratorWilkieBounds.{0, 0, 0, 0} (rcfUnivTheory_eliminatesQuantifiers hQE)
      rcfUnivTerms rcfUnivRationalPowerGraph)
    (tyne : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties rcfUnivTerms c.orderedTerms c.ring)
    (geometry' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms)
    (euler' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (mms44 : MMSFiniteUnionDimension.{0}) (mms47 : MMSBijectionDimension.{0})
    (mms412 : MMSRankDimension.{0}) :
    letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : rcfUnivLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
      rcfUnivStandardStructure RealPuiseux
    letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) := realPuiseuxRV0LinearOrder
    TwoPointEulerFacts ∧
    ∃ d : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms
        rcfUnivRationalPowerGraph RealPuiseux, d.satisfiesTCVF ∧
      d.field = (inferInstance : Field RealPuiseux) ∧
      d.order = (inferInstance : LinearOrder RealPuiseux) ∧
      d.languageStructure = rcfUnivStandardStructure RealPuiseux ∧
      (letI := d.field; ∀ x : RealPuiseux, x ∈ d.ring ↔ x ∈ realPuiseuxValuationRing) ∧
      ∃ i : SortedIsomorphism realPuiseuxUnivTCVFStructure d.structureOn,
        (∀ x, i.toEmbedding .vf x = x) ∧
        (∀ x, i.toEmbedding .rv (realPuiseuxUnivTCVFStructure.rvMap x) =
          (letI := d.field; rv d.ring x)) ∧
        GeneralizedEulerConclusion d
          (i.toSortedEmbedding.comp realPuiseuxFullBase.inclusion).rangeSubstructure :=
  letI : rcfUnivLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
    rcfUnivStandardStructure RealPuiseux
  letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) := realPuiseuxRV0LinearOrder
  generalized_euler_main
    (realPuiseux_tcvfAxioms_rcfUniv hQE)
    realPuiseuxFullBase
    realPuiseuxFullBase_isVFGenerated
    realPuiseuxFullBase_nontrivial
    (rcfUnivTheory_eliminatesQuantifiers hQE)
    hQEv
    rcfUnivConvexUniversalTheory
    (fun _ _ => Iff.rfl)
    (isOMinimalFieldTheory_rcfUnivTheory hQE)
    rcfUnivContinuousPresentation
    (rcfUnivConvexTheory_pair hQE)
    residueModel
    rcfUniv_powers
    pullback
    wilkie
    (hasDefinableClosureExchange_rcfUnivTheory hQE)
    tyne
    rcfUniv_only
    geometry'
    vanDenDries
    euler'
    rcfUniv_hmono
    mms44
    mms47
    mms412
    (rcfUnivConvexTheory_pairModels hQE)

/-- **Canonical headline theorem `generalized_euler_main_canonical` over `puR`, for every base
satisfying Hypothesis 5.11**:
Direct instantiation of `GeneralizedEuler.Section5.generalized_euler_main_canonical` on
`realPuiseuxCanonicalQEModel hQE`, yielding Theorems 5.40, 5.41, and 5.42 of `generalized-Euler`
for every VF-generated base of `(ℝ⟨⟨t⟩⟩, O)` with nontrivial value.

Formalizes §4.1 and Example 4.2. -/
theorem realPuiseux_generalized_euler_main_canonical
    (hQE : EliminatesQuantifiers rcfTheory)
    (hQEv : EliminatesQuantifiers rcfUnivConvexTheory)
    (residueModel : ∀ (A : Type 0) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [rcfUnivLanguage.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := A) rcfUnivTerms → A ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex))
    (pullback : ResidueSectionsOnElementaryPullbacks.{0, 0, 0} rcfUnivTheory)
    (wilkie : OneGeneratorWilkieBounds.{0, 0, 0, 0} (rcfUnivTheory_eliminatesQuantifiers hQE)
      rcfUnivTerms rcfUnivRationalPowerGraph)
    (tyne : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties rcfUnivTerms c.orderedTerms c.ring)
    (geometry' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms)
    (euler' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (mms44 : MMSFiniteUnionDimension.{0}) (mms47 : MMSBijectionDimension.{0})
    (mms412 : MMSRankDimension.{0}) :
    TwoPointEulerFacts ∧
    ∀ (base : SortedSubstructure (realPuiseuxCanonicalQEModel hQE).structureOn),
      base.structureOn.IsVFGenerated →
      (∃ t : base.carrier .rv, t.val ≠ 0 ∧ unsignedValue realPuiseuxValuationRing t.val ≠ 1) →
      GeneralizedEulerConclusion (realPuiseuxCanonicalQEModel hQE) base :=
  generalized_euler_main_canonical
    (realPuiseuxCanonicalQEModel hQE)
    (realPuiseuxCanonicalQEModel_satisfiesTCVF hQE residueModel)
    (rcfUnivTheory_eliminatesQuantifiers hQE)
    hQEv
    rcfUnivConvexUniversalTheory
    (fun _ _ => Iff.rfl)
    (isOMinimalFieldTheory_rcfUnivTheory hQE)
    rcfUnivContinuousPresentation
    (rcfUnivConvexTheory_pair hQE)
    residueModel
    rcfUniv_powers
    pullback
    wilkie
    (hasDefinableClosureExchange_rcfUnivTheory hQE)
    tyne
    rcfUniv_only
    geometry'
    vanDenDries
    euler'
    rcfUniv_hmono
    mms44
    mms47
    mms412

/-- **Canonical headline theorem specialized to the full concrete base of `puR`, all
parameters allowed**:
Specializes `realPuiseux_generalized_euler_main_canonical` directly to `realPuiseuxFullBase`,
yielding `TwoPointEulerFacts` and `GeneralizedEulerConclusion` (Theorems 5.40, 5.41, and 5.42 of
`generalized-Euler` in a saturated canonical elementary extension of `puR`, over the image of all
of `puR` and every finite field-tuple extension thereof).

Formalizes §4.1. -/
theorem realPuiseux_generalized_euler_fullBase
    (hQE : EliminatesQuantifiers rcfTheory)
    (hQEv : EliminatesQuantifiers rcfUnivConvexTheory)
    (residueModel : ∀ (A : Type 0) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [rcfUnivLanguage.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := A) rcfUnivTerms → A ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex))
    (pullback : ResidueSectionsOnElementaryPullbacks.{0, 0, 0} rcfUnivTheory)
    (wilkie : OneGeneratorWilkieBounds.{0, 0, 0, 0} (rcfUnivTheory_eliminatesQuantifiers hQE)
      rcfUnivTerms rcfUnivRationalPowerGraph)
    (tyne : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties rcfUnivTerms c.orderedTerms c.ring)
    (geometry' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms)
    (euler' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (mms44 : MMSFiniteUnionDimension.{0}) (mms47 : MMSBijectionDimension.{0})
    (mms412 : MMSRankDimension.{0}) :
    TwoPointEulerFacts ∧
    GeneralizedEulerConclusion (realPuiseuxCanonicalQEModel hQE) realPuiseuxFullBase :=
  let h := realPuiseux_generalized_euler_main_canonical hQE hQEv residueModel pullback wilkie
    tyne geometry' vanDenDries euler' mms44 mms47 mms412
  ⟨h.1, h.2 realPuiseuxFullBase realPuiseuxFullBase_isVFGenerated
    realPuiseuxFullBase_nontrivial_unsignedValue⟩

end MotivicMilnor.Section4
